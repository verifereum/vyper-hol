Theory makeSsaOrderDecodeWindow
Ancestors
  makeSsaOrderFrame makeSsaOrderCtx makeSsaOrderCuts makeSsaOrderExec
  makeSsaOrderRf o1PassLift frameRawProjection decodeAbortDefs decodeAbortProps
  contextCodegenRel stateFrame dftIndexedExec venomExecSemantics
  venomExecProofs venomInst venomWf venomState list rich_list
  readWindowTransport passSharedProps sorting arithmetic
  makeSsaOrderBasic[qualified] fmpStepContract[qualified]

Theorem make_ssa_order_two_filters:
  bb_well_formed bb ==>
  (make_ssa_order_block bb).bb_instructions =
    FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++
    FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions
Proof
  strip_tac >> drule make_ssa_order_block_parts >> strip_tac >>
  `FILTER (\i. is_pseudo i.inst_opcode) phis = phis` by
    fs[FILTER_EQ_ID, EVERY_MEM, is_pseudo_def] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode) phis = []` by
    fs[FILTER_EQ_NIL, EVERY_MEM, is_pseudo_def] >>
  `FILTER (\i. is_pseudo i.inst_opcode) rest =
     FILTER (\i. is_param_opcode i.inst_opcode) rest` by
    fs[rich_listTheory.FILTER_EQ, EVERY_MEM, fmpStepContractTheory.is_pseudo_param_or_phi] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode) rest =
     FILTER (\i. ~is_param_opcode i.inst_opcode) rest` by
    fs[rich_listTheory.FILTER_EQ, EVERY_MEM, fmpStepContractTheory.is_pseudo_param_or_phi] >>
  simp[FILTER_APPEND_DISTRIB, APPEND_ASSOC]
QED

Theorem make_ssa_filter_count_mono[local]:
  !xs (P:'a -> bool) i j. i <= j ==>
    LENGTH (FILTER P (TAKE i xs)) <= LENGTH (FILTER P (TAKE j xs))
Proof
  rpt strip_tac >> drule rich_listTheory.take_drop_partition >>
  disch_then (qspec_then `xs` (mp_tac o Q.AP_TERM `\l. LENGTH (FILTER P l)`)) >>
  simp[FILTER_APPEND_DISTRIB]
QED

Theorem make_ssa_filter_count_strict[local]:
  !xs (P:'a -> bool) i j. i < j /\ i < LENGTH xs /\ P (EL i xs) ==>
    LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P (TAKE j xs))
Proof
  rpt strip_tac >>
  `SUC i <= j` by decide_tac >>
  drule make_ssa_filter_count_mono >>
  disch_then (qspecl_then [`xs`, `P`] mp_tac) >>
  drule_all filter_take_keep >> simp[]
QED

Theorem make_ssa_filter_index_back[local]:
  !xs (P:'a -> bool) j. j < LENGTH (FILTER P xs) ==>
    ?i. i < LENGTH xs /\ P (EL i xs) /\
        LENGTH (FILTER P (TAKE i xs)) = j
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `P h` >> simp[]
  >- (Cases_on `j` >> simp[]
      >- (qexists_tac `0` >> simp[]) >>
      strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac `SUC i` >> simp[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `SUC i` >> simp[]
QED

Theorem make_ssa_filter_index_forward[local]:
  !xs (P:instruction -> bool) pre i.
    i < LENGTH xs /\ P (EL i xs) ==>
    LENGTH pre + LENGTH (FILTER P (TAKE i xs)) < LENGTH (pre ++ FILTER P xs) /\
    EL (LENGTH pre + LENGTH (FILTER P (TAKE i xs))) (pre ++ FILTER P xs) = EL i xs /\
    LENGTH pre + LENGTH (FILTER P (TAKE (SUC i) xs)) =
      SUC (LENGTH pre + LENGTH (FILTER P (TAKE i xs)))
Proof
  simp[EL_APPEND2] >> rpt gen_tac >> strip_tac >>
  conj_tac >- (irule filter_take_lt >> simp[]) >>
  conj_tac >- (irule filter_take_el >> simp[]) >>
  drule_all filter_take_keep >> simp[]
QED

(* An interval in the retained tail pulls back into the source interval,
   even if one of the endpoints itself was not retained. *)
Theorem make_ssa_filter_no_write[local]:
  pos = (\j. LENGTH pre + LENGTH (FILTER keep (TAKE j xs))) /\
  ys = pre ++ FILTER keep xs /\
  ~writes_between xs v lo hi ==>
  ~writes_between ys v (pos lo) (pos hi)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  strip_tac >>
  qpat_x_assum `writes_between ys _ _ _`
    (strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  rename1 `pos lo <= j` >>
  `LENGTH pre <= j /\ j - LENGTH pre < LENGTH (FILTER keep xs)` by
    gvs[] >>
  qspecl_then [`xs`, `keep`, `j - LENGTH pre`] mp_tac make_ssa_filter_index_back >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `pos i = j` by simp[] >>
  `lo <= i` by
    (CCONTR_TAC >> `i < lo` by decide_tac >>
     `pos i < pos lo` by (drule_all make_ssa_filter_count_strict >> gvs[]) >>
     decide_tac) >>
  `i < hi` by
    (CCONTR_TAC >> `hi <= i` by decide_tac >>
     `pos hi <= pos i` by
       (qspecl_then [`xs`, `keep`, `hi`, `i`] mp_tac make_ssa_filter_count_mono >> gvs[]) >>
     decide_tac) >>
  `EL (pos i) ys = EL i xs` by
    (qspecl_then [`xs`, `keep`, `pre`, `i`] mp_tac make_ssa_filter_index_forward >> simp[]) >>
  qpat_x_assum `~writes_between xs v lo hi` mp_tac >>
  simp[writes_between_def] >> qexists_tac `i` >> gvs[]
QED

Theorem make_ssa_decode_window_ready:
  read_window_anchored xs k m ==> !i. k <= i /\ i <= m ==>
    i < LENGTH xs /\ (pure_decode_opcode (EL i xs).inst_opcode \/
                     MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])
Proof
  disch_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
  rpt gen_tac >> strip_tac >>
  `i < LENGTH xs` by decide_tac >>
  Cases_on `i = k` >- gvs[] >>
  `k < i` by decide_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem make_ssa_decode_window_segment[local]:
  k < m /\ m < LENGTH xs /\ pos m < LENGTH ys /\
  (!i. k <= i /\ i <= m ==> pos i = pos k + (i - k) /\ EL (pos i) ys = EL i xs) ==>
  pos m - pos k = m - k /\
  TAKE (pos m - pos k) (DROP (SUC (pos k)) ys) = TAKE (m - k) (DROP (SUC k) xs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `pos m = pos k + (m - k)` by (first_x_assum (qspec_then `m` mp_tac) >> simp[]) >>
  `pos m - pos k = m - k` by decide_tac >>
  `m - k <= LENGTH (DROP (SUC (pos k)) ys) /\
   m - k <= LENGTH (DROP (SUC k) xs)` by (pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
  qpat_x_assum `pos m - pos k = m - k` (fn th => REWRITE_TAC[th]) >>
  pure_rewrite_tac[LIST_EQ_REWRITE] >>
  `LENGTH (TAKE (m - k) (DROP (SUC (pos k)) ys)) = m - k /\
   LENGTH (TAKE (m - k) (DROP (SUC k) xs)) = m - k` by
    metis_tac[LENGTH_TAKE] >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  rename1 `j < m - k` >>
  `j + SUC (pos k) < LENGTH ys /\ j + SUC k < LENGTH xs` by decide_tac >>
  first_x_assum (qspec_then `j + SUC k` mp_tac) >>
  `k <= j + SUC k /\ j + SUC k <= m /\ pos k + (j + SUC k - k) = j + SUC (pos k)` by
    decide_tac >>
  simp[EL_TAKE, EL_DROP] >> metis_tac[]
QED

Theorem make_ssa_filter_decode_window[local]:
  read_window_anchored xs k m /\
  (!i. i < LENGTH xs /\ (pure_decode_opcode (EL i xs).inst_opcode \/
                        MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
        keep (EL i xs)) /\
  pos = (\j. LENGTH pre + LENGTH (FILTER keep (TAKE j xs))) /\
  ys = pre ++ FILTER keep xs ==>
  read_window_anchored ys (pos k) (pos m) /\
  pos k < LENGTH ys /\ EL (pos k) ys = EL k xs /\
  pos m - pos k = m - k /\
  TAKE (pos m - pos k) (DROP (SUC (pos k)) ys) = TAKE (m - k) (DROP (SUC k) xs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `ready = \i. i < LENGTH xs /\
    (pure_decode_opcode (EL i xs).inst_opcode \/
     MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` >>
  `!i. ready i ==> i < LENGTH xs /\ keep (EL i xs)` by
    (simp[Abbr `ready`] >> fs[] >> metis_tac[]) >>
  `!i. ready i ==> pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\
         pos (SUC i) = SUC (pos i)` by
    (rpt strip_tac >> qspecl_then [`xs`, `keep`, `pre`, `i`] mp_tac make_ssa_filter_index_forward >>
     `i < LENGTH xs /\ keep (EL i xs)` by metis_tac[] >> simp[]) >>
  conj_tac
  >- (mp_tac (Q.INST [`protected` |-> `FLAT (MAP inst_uses xs)`] read_window_kept_positions) >>
      impl_tac
      >- (rpt conj_tac
          >- first_assum ACCEPT_TAC
          >- simp[Abbr `ready`]
          >- (rpt strip_tac >> rename1 `i < j` >>
              `i < LENGTH xs /\ keep (EL i xs)` by metis_tac[] >>
              simp[] >> irule make_ssa_filter_count_strict >> simp[])
          >- first_assum ACCEPT_TAC
          >- (rpt strip_tac >> rename1 `ready i` >>
              `i < LENGTH xs` by metis_tac[] >>
              simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, inst_uses_def, MEM_operand_vars_eq_Var] >>
              metis_tac[EL_MEM]) >>
          rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
          irule make_ssa_filter_no_write >> metis_tac[]) >>
      disch_then ACCEPT_TAC) >>
  `!i. k <= i /\ i <= m ==> ready i` by
    metis_tac[Abbr `ready`, make_ssa_decode_window_ready] >>
  `k < m /\ m < LENGTH xs` by fs[read_window_anchored_def] >>
  `ready k /\ ready m` by metis_tac[LESS_IMP_LESS_OR_EQ, LESS_EQ_REFL] >>
  `pos k < LENGTH ys /\ EL (pos k) ys = EL k xs /\ pos m < LENGTH ys` by metis_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule make_ssa_decode_window_segment >>
  `!i. k <= i /\ i <= m ==> pos i = pos k + (i - k)` by
    (mp_tac read_window_kept_offsets >>
     impl_tac >- (rpt strip_tac >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     disch_then ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem make_ssa_order_kept_decode_window:
  !bb i k k' m. bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
    get_instruction bb k = SOME i /\ get_instruction (make_ssa_order_block bb) k' = SOME i /\
    read_window_anchored bb.bb_instructions k m ==>
    ?m'. read_window_anchored (make_ssa_order_block bb).bb_instructions k' m' /\
         m' - k' = m - k /\
         TAKE (m' - k') (DROP (SUC k') (make_ssa_order_block bb).bb_instructions) =
         TAKE (m - k) (DROP (SUC k) bb.bb_instructions)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule make_ssa_order_two_filters >> strip_tac >>
  `ALL_DISTINCT (make_ssa_order_block bb).bb_instructions` by
    metis_tac[makeSsaOrderBasicTheory.make_ssa_order_block_insts_perm, ALL_DISTINCT_PERM] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  qabbrev_tac `xs = bb.bb_instructions` >>
  qabbrev_tac `ys = (make_ssa_order_block bb).bb_instructions` >>
  qabbrev_tac `keep = \i:instruction. ~is_pseudo i.inst_opcode` >>
  qabbrev_tac `pre = FILTER (\i. is_pseudo i.inst_opcode) xs` >>
  qabbrev_tac `pos = \j. LENGTH pre + LENGTH (FILTER keep (TAKE j xs))` >>
  mp_tac make_ssa_filter_decode_window >> impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (simp_tac bool_ss [Abbr `keep`] >> metis_tac[read_window_opcode_facts])
      >- simp[Abbr `pos`]
      >- fs[Abbr `keep`, Abbr `pre`]) >>
  strip_tac >>
  `k' < LENGTH ys /\ EL k' ys = i` by simp[] >>
  `pos k = k'` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  qexists_tac `pos m` >> metis_tac[]
QED

(* Successful steps can be pulled back through the PARAM ordering even when
   the entry has too few arguments to execute every possible block. *)
