(* Structural transport at singleton expansion boundaries. *)
Theory lowerDloadSafetyLocations
Ancestors
  lowerDloadSafetyRelation lowerDloadConfiguredOrigins lowerDloadDefs
  venomExecSemantics venomExecProofs venomWf venomInst contextCodegenRel o1ContractLowerDload list rich_list arithmetic

Triviality ld_pure_decode_run_supply:
  !ins u xs v s.
    lower_dload_insts_supply u ins = (xs,v) /\ pure_decode_run ins s ==>
    pure_decode_run xs s
Proof

  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `\is js s t. (?u v. lower_dload_insts_supply u is = (js,v)) /\ t = s`
    (Q.GEN `R` decodeAbortDefsTheory.pure_decode_run_rel_transport)) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac >>
      `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
        (fs[decodeAbortDefsTheory.decode_fault_at_def,
            decodeAbortDefsTheory.pure_decode_opcode_def,
            decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
      fs[Once lower_dload_insts_supply_def, lower_dload_inst_supply_def, AllCaseEqs()] >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem ld_pure_decode_suffix_supply[local]:
  lower_dload_insts_supply u ins = (xs,v) /\
  lower_dload_insts_supply u (TAKE k ins) = (pre,w) /\
  pure_decode_run (DROP k ins) s ==>
  pure_decode_run (DROP (LENGTH pre) xs) s
Proof
  strip_tac >>
  Cases_on `lower_dload_insts_supply w (DROP k ins)` >>
  rename1 `lower_dload_insts_supply w (DROP k ins) = (post,w')` >>
  `lower_dload_insts_supply u (TAKE k ins ++ DROP k ins) =
    (pre ++ post,w')` by
    (irule lower_dload_insts_supply_append_eq >> metis_tac[]) >>
  gvs[TAKE_DROP, DROP_APPEND2] >>
  irule ld_pure_decode_run_supply >> goal_assum (drule_at Any) >> simp[]
QED

Triviality ld_expanded_pos_mono:
  j <= k /\ k <= LENGTH ins ==>
  LENGTH (FST (lower_dload_insts_supply u (TAKE j ins))) <=
  LENGTH (FST (lower_dload_insts_supply u (TAKE k ins)))
Proof
  strip_tac >>
  Cases_on `lower_dload_insts_supply u (TAKE j ins)` >>
  Cases_on `lower_dload_insts_supply u (TAKE k ins)` >>
  drule_all lower_dload_insts_supply_prefix_mono >> simp[]
QED

Triviality ld_expand_no_write_between:
  lower_dload_insts_supply u ins = (xs,w) /\
  lo <= hi /\ hi < LENGTH ins /\ MEM v u.irs_used_vars /\
  ~writes_between ins v lo hi ==>
  ~writes_between xs v
    (LENGTH (FST (lower_dload_insts_supply u (TAKE lo ins))))
    (LENGTH (FST (lower_dload_insts_supply u (TAKE hi ins))))
Proof
  simp[decodeAbortDefsTheory.writes_between_def] >> strip_tac >>
  CCONTR_TAC >> fs[] >>
  rename1 `MEM v (EL i xs).inst_outputs` >>
  drule_all lower_dload_insts_supply_envelope >> strip_tac >>
  `LENGTH pre <= i /\ i < LENGTH pre + LENGTH X` by decide_tac >>
  drule_all lower_dload_insts_supply_next >> strip_tac >>
  `lo <= j` by
    (CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
     `SUC j <= lo /\ lo <= LENGTH ins` by decide_tac >>
     mp_tac (Q.INST [`j` |-> `SUC j`, `k` |-> `lo`] ld_expanded_pos_mono) >>
     asm_rewrite_tac[] >> simp[] >> decide_tac) >>
  `j < hi` by
    (CCONTR_TAC >> fs[NOT_LESS] >>
     mp_tac (Q.INST [`j` |-> `hi`, `k` |-> `j`] ld_expanded_pos_mono) >>
     asm_rewrite_tac[] >> simp[] >> decide_tac) >>
  `EL i xs = EL k X` by
    (asm_rewrite_tac[] >> simp[EL_APPEND2, EL_APPEND1]) >>
  `MEM v u0.irs_used_vars` by
    metis_tac[lower_dload_insts_supply_used_vars_mono] >>
  `MEM v (EL j ins).inst_outputs` by
    (irule (cj 1 lower_dload_inst_supply_reserved_output) >>
     qexistsl_tac [`EL k X`,`u0`,`u1`,`X`] >>
     asm_rewrite_tac[] >> conj_tac >- metis_tac[MEM_EL] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality ld_decode_kept_index:
  lower_dload_insts_supply u ins = (xs,w) /\ i < LENGTH ins /\
  (pure_decode_opcode (EL i ins).inst_opcode \/
   MEM (EL i ins).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  LENGTH (FST (lower_dload_insts_supply u (TAKE i ins))) < LENGTH xs /\
  EL (LENGTH (FST (lower_dload_insts_supply u (TAKE i ins)))) xs = EL i ins /\
  LENGTH (FST (lower_dload_insts_supply u (TAKE (SUC i) ins))) =
    SUC (LENGTH (FST (lower_dload_insts_supply u (TAKE i ins))))
Proof
  strip_tac >>
  `(EL i ins).inst_opcode <> DLOAD /\ (EL i ins).inst_opcode <> DLOADBYTES` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  drule_all lower_dload_insts_supply_at >> strip_tac >>
  `lower_dload_inst_supply u0 (EL i ins) = ([EL i ins],u0)` by
    (irule lower_dload_inst_supply_special >> simp[]) >>
  `X = [EL i ins] /\ u1 = u0` by metis_tac[pairTheory.PAIR_EQ] >>
  drule_all lower_dload_insts_supply_next >> strip_tac >>
  gvs[EL_APPEND]
QED

Theorem ld_read_window_anchored_supply[local]:
  lower_dload_insts_supply u ins = (xs,w) /\
  (!i v. i < LENGTH ins /\ MEM (Var v) (EL i ins).inst_operands ==>
         MEM v u.irs_used_vars) /\
  read_window_anchored ins k m ==>
  !pos. pos = (\i. LENGTH (FST (lower_dload_insts_supply u (TAKE i ins)))) ==>
    read_window_anchored xs (pos k) (pos m) /\
    pos m = pos k + (m - k) /\ EL (pos k) xs = EL k ins /\
    TAKE (m - k) (DROP (SUC (pos k)) xs) =
      TAKE (m - k) (DROP (SUC k) ins)
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  `read_window_anchored xs
     (LENGTH (FST (lower_dload_insts_supply u (TAKE k ins))))
     (LENGTH (FST (lower_dload_insts_supply u (TAKE m ins))))` by (
  mp_tac (BETA_RULE (Q.INST [
    `xs` |-> `ins`, `ys` |-> `xs`, `protected` |-> `u.irs_used_vars`,
    `pos` |-> `\i. LENGTH (FST (lower_dload_insts_supply u (TAKE i ins)))`,
    `ready` |-> `\i. i < LENGTH ins /\
      (pure_decode_opcode (EL i ins).inst_opcode \/
        MEM (EL i ins).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`]
    readWindowTransportTheory.read_window_kept_positions)) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- (rpt strip_tac >>
          Cases_on `lower_dload_insts_supply u (TAKE i ins)` >>
          Cases_on `lower_dload_insts_supply u (TAKE j ins)` >>
          simp[] >>
          `j <= LENGTH ins` by decide_tac >>
          drule_all lower_dload_insts_supply_prefix_strict >> simp[])
      >- (gen_tac >> strip_tac >> irule ld_decode_kept_index >> metis_tac[])
      >- metis_tac[]
      >> metis_tac[ld_expand_no_write_between]) >>
  simp[]) >>

  qpat_assum `read_window_anchored ins k m`
    (strip_assume_tac o REWRITE_RULE [decodeAbortDefsTheory.read_window_anchored_def]) >>
  `!i. k <= i /\ i <= m ==>
    pos i < LENGTH xs /\ EL (pos i) xs = EL i ins /\ pos (SUC i) = SUC (pos i)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `pos = _` (fn th => pure_once_rewrite_tac [th]) >>
     BETA_TAC >> irule ld_decode_kept_index >>
     `i < LENGTH ins` by decide_tac >>
     Cases_on `i = k`
     >- metis_tac[MEM] >>
     `k < i` by decide_tac >> metis_tac[MEM]) >>
  `!i. k <= i /\ i <= m ==> pos i = pos k + (i - k)` by
    (mp_tac readWindowTransportTheory.read_window_kept_offsets >> impl_tac
     >- (rpt strip_tac >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     disch_then ACCEPT_TAC) >>
  `pos m = pos k + (m-k) /\ pos m < LENGTH xs /\ EL (pos k) xs = EL k ins` by
    metis_tac[LESS_EQ_REFL, LESS_IMP_LESS_OR_EQ] >>
  conj_tac >- (qpat_assum `pos = _` (pure_once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `pos = _` kall_tac >> asm_rewrite_tac[] >>
  irule readWindowTransportTheory.read_window_slice >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `k <= k + j /\ k + j <= m /\ k + j - k = j` by decide_tac >>
      metis_tac[]) >>
  decide_tac
QED

Theorem ld_decode_abort_prefix_supply:
  lower_dload_insts_supply u bb.bb_instructions = (bb'.bb_instructions,v) /\
  lower_dload_insts_supply u (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,w) /\
  t.vs_inst_idx = LENGTH pre /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  (!i x. i < LENGTH bb.bb_instructions /\
    MEM (Var x) (EL i bb.bb_instructions).inst_operands ==>
    MEM x (fn_ir_vars fn) /\ MEM x u.irs_used_vars) /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  get_instruction bb' t.vs_inst_idx = SOME inst /\
  decode_abort_prefix_at bb (probe with vs_inst_idx := s.vs_inst_idx) /\
  execution_equiv (COMPL (set (fn_ir_vars fn))) (probe with vs_inst_idx := s.vs_inst_idx) t ==>
  decode_abort_prefix_at bb' t
Proof
  strip_tac >>
  qpat_x_assum `decode_abort_prefix_at bb (probe with vs_inst_idx := _)` mp_tac >>
  simp_tac bool_ss [decodeAbortDefsTheory.decode_abort_prefix_at_def,
                    venomStateTheory.venom_state_accfupds, combinTheory.K_THM] >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = inst /\
   EL t.vs_inst_idx bb'.bb_instructions = inst` by fs[get_instruction_def] >>
  asm_rewrite_tac[] >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` >> asm_rewrite_tac[] >> strip_tac
  >- (qabbrev_tac `pos = \i. LENGTH (FST (lower_dload_insts_supply u (TAKE i bb.bb_instructions)))` >>
      `pos s.vs_inst_idx = t.vs_inst_idx` by simp[Abbr `pos`] >>
      mp_tac (Q.INST [`ins` |-> `bb.bb_instructions`, `xs` |-> `bb'.bb_instructions`,
            `w` |-> `v`, `k` |-> `s.vs_inst_idx`, `m` |-> `m`]
            ld_read_window_anchored_supply) >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      disch_then (qspec_then `pos` mp_tac) >>
      impl_tac >- simp[Abbr `pos`] >>
      asm_rewrite_tac[] >> strip_tac >>
      mp_tac (Q.INST [`inst` |-> `inst`,
          `s` |-> `probe with vs_inst_idx := s.vs_inst_idx`,
          `s'` |-> `s'`, `t` |-> `t`, `out` |-> `out`,
          `mask` |-> `COMPL (set (fn_ir_vars fn))`,
          `code` |-> `TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`]
        readWindowTransportTheory.decode_read_prefix_at_transport_same_window) >>
      impl_tac
      >- (simp[] >> rpt strip_tac >>
          metis_tac[MEM_EL, EL_MEM, rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP]) >>
      disch_then (qx_choose_then `post` strip_assume_tac) >>
      qexistsl_tac [`pos m`, `post`, `out`] >>
      `pos m - t.vs_inst_idx = m - s.vs_inst_idx` by decide_tac >>
      simp[] >> metis_tac[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) t` by
    (irule readWindowTransportTheory.pure_decode_run_execution_equiv >>
     qexistsl_tac [`COMPL (set (fn_ir_vars fn))`, `probe with vs_inst_idx := s.vs_inst_idx`] >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM inst' bb.bb_instructions` by metis_tac[rich_listTheory.MEM_DROP_IMP] >>
     metis_tac[MEM_EL]) >>
  irule ld_pure_decode_suffix_supply >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

Theorem ld_block_supply_operands:
  bi < LENGTH fn.fn_blocks /\ bb = EL bi fn.fn_blocks /\
  lower_dload_blocks_supply u (TAKE bi fn.fn_blocks) = (pre,v) /\
  ir_supply_covers_fn u fn /\ i < LENGTH bb.bb_instructions /\
  MEM (Var x) (EL i bb.bb_instructions).inst_operands ==>
  MEM x (fn_ir_vars fn) /\ MEM x v.irs_used_vars
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\
   MEM (EL i bb.bb_instructions) bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
    (pure_rewrite_tac [fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
     qexists_tac `bb` >> asm_rewrite_tac[]) >>
  `MEM x (fn_ir_vars fn)` by metis_tac[lowerDloadPtrStaticTheory.fn_ir_vars_operand] >>
  asm_rewrite_tac[] >>
  `MEM x u.irs_used_vars` by
    (fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono]
QED

Theorem ld_decode_supplement:
  (!v b z. ~MEM v (fn_ir_vars fn) /\ FLOOKUP G v = SOME (b,z) ==> reloc v = b) /\
  (!v. MEM v (fn_ir_vars fn) /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
  (!v. MEM v (fn_ir_vars fn) /\ ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
      IS_SOME (lookup_var v t)) ==>
  ?u.
    execution_equiv (COMPL (set (fn_ir_vars fn))) u t /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
         lookup_var v u = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v u)) /\
    u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
    u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
    u.vs_data_section = t.vs_data_section
Proof
  strip_tac >>
  qabbrev_tac `u = t with vs_vars :=
    FUNION (DRESTRICT t.vs_vars (set (fn_ir_vars fn)))
           (DRESTRICT s.vs_vars (COMPL (set (fn_ir_vars fn))))` >>
  `!v. lookup_var v u =
       if MEM v (fn_ir_vars fn) then lookup_var v t else lookup_var v s` by
    (simp[Abbr `u`, venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_FUNION,
          finite_mapTheory.FLOOKUP_DRESTRICT] >>
     gen_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
     Cases_on `FLOOKUP t.vs_vars v` >> simp[]) >>
  `execution_frame u = execution_frame t` by simp[Abbr `u`] >>
  qexists_tac `u` >> conj_tac
  >- (asm_simp_tac bool_ss [stateEquivTheory.execution_equiv_def] >> simp[]) >>
  `u.vs_labels = t.vs_labels /\ u.vs_call_ctx = t.vs_call_ctx /\
   u.vs_returndata = t.vs_returndata /\ u.vs_code = t.vs_code /\
   u.vs_data_section = t.vs_data_section` by simp[Abbr `u`] >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >>
      Cases_on `lookup_var v s` >> simp[] >>
      Cases_on `FLOOKUP G v` >> simp[ptrDisciplineTheory.reloc_var_val_def] >>
      rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
      `reloc v = site0` by metis_tac[] >> simp[wordsTheory.WORD_ADD_SUB]) >>
  rpt strip_tac >> Cases_on `MEM v (fn_ir_vars fn)` >> simp[] >> metis_tac[]
QED

Theorem ld_block_label_unique:
  ALL_DISTINCT (MAP (\b. b.bb_label) bs) /\
  MEM x bs /\ MEM y bs /\ x.bb_label = y.bb_label ==> x = y
Proof
  Induct_on `bs` >> simp[] >> rpt strip_tac >> gvs[] >>
  metis_tac[MEM_MAP]
QED

Theorem lower_dload_insts_supply_expansion_next:
  j < LENGTH ins /\
  lower_dload_insts_supply u (TAKE j ins) = (pre,u0) /\
  lower_dload_inst_supply u0 (EL j ins) = (X,u1) /\
  LENGTH pre + LENGTH X < LENGTH (FST (lower_dload_insts_supply u ins)) ==>
  SUC j < LENGTH ins /\
  LENGTH (FST (lower_dload_insts_supply u (TAKE (SUC j) ins))) =
    LENGTH pre + LENGTH X
Proof
  rpt strip_tac >>
  `lower_dload_insts_supply u (TAKE (SUC j) ins) = (pre ++ X,u1)` by
    (irule lower_dload_insts_supply_next >> simp[] >> metis_tac[]) >>
  gvs[] >>
  Cases_on `SUC j < LENGTH ins` >> simp[] >>
  `TAKE (SUC j) ins = ins` by (irule TAKE_LENGTH_TOO_LONG >> decide_tac) >>
  gvs[]
QED

Theorem ld_envelope_expansion_next:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  ld_envelope u fn s j X p /\
  t.vs_current_bb = s.vs_current_bb /\
  active_inst (FST (lower_dload_function_supply u fn)) ti
    (t with vs_inst_idx := p + LENGTH X) ==>
  ?next Y. active_inst fn next (s with vs_inst_idx := SUC j) /\
    ld_envelope u fn (s with vs_inst_idx := SUC j) (SUC j) Y (p + LENGTH X)
Proof
  simp[ld_envelope_def, active_inst_def] >> rpt strip_tac >>
  qabbrev_tac `g = FST (lower_dload_function_supply u fn)` >>
  `lower_dload_function_supply u fn =
    (g,SND (lower_dload_function_supply u fn))` by simp[Abbr `g`] >>
  drule lower_dload_function_supply_block_at >>
  disch_then (qspec_then `bi` mp_tac) >> simp[] >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) g.fn_blocks)` by
    (drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  `MEM (EL bi fn.fn_blocks with bb_instructions := is) g.fn_blocks` by simp[] >>
  `bb = (EL bi fn.fn_blocks with bb_instructions := is)` by
    (irule ld_block_label_unique >> conj_tac >- simp[] >>
     qexists_tac `g.fn_blocks` >> asm_rewrite_tac[]) >>
  gvs[] >>
  qmatch_asmsub_abbrev_tac `j < LENGTH src` >>
  qabbrev_tac `X = FST (lower_dload_inst_supply
    (SND (lower_dload_insts_supply u0 (TAKE j src))) (EL j src))` >>
  `lower_dload_insts_supply u0 (TAKE j src) =
    (FST (lower_dload_insts_supply u0 (TAKE j src)),
     SND (lower_dload_insts_supply u0 (TAKE j src)))` by simp[] >>
  `lower_dload_inst_supply
     (SND (lower_dload_insts_supply u0 (TAKE j src))) (EL j src) =
     (X, SND (lower_dload_inst_supply
       (SND (lower_dload_insts_supply u0 (TAKE j src))) (EL j src)))` by
     (Cases_on `lower_dload_inst_supply
       (SND (lower_dload_insts_supply u0 (TAKE j src))) (EL j src)` >> gvs[Abbr `X`]) >>
  `LENGTH (FST (lower_dload_insts_supply u0 (TAKE j src))) + LENGTH X <
    LENGTH (FST (lower_dload_insts_supply u0 src))` by simp[] >>
  drule_all lower_dload_insts_supply_expansion_next >> strip_tac >>
  qexists_tac `EL (SUC j) src` >>
  qexists_tac `FST (lower_dload_inst_supply
    (SND (lower_dload_insts_supply u0 (TAKE (SUC j) src))) (EL (SUC j) src))` >>
  conj_tac
  >- (qexists_tac `EL (LENGTH pre) fn.fn_blocks` >>
      simp[Abbr `src`, MEM_EL] >> metis_tac[]) >>
  qexists_tac `LENGTH pre` >> simp[Abbr `src`]
QED

Theorem ld_envelope_ordinary:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  active_inst fn inst s /\ ld_envelope u fn s s.vs_inst_idx X p /\
  inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES ==>
  X = [inst]
Proof
  simp[active_inst_def, ld_envelope_def] >> rpt strip_tac >>
  `bb = EL bi fn.fn_blocks` by
    (irule ld_block_label_unique >> conj_tac >- simp[] >>
     qexists_tac `fn.fn_blocks` >> simp[MEM_EL] >> metis_tac[]) >>
  gvs[] >> simp[lower_dload_inst_supply_def]
QED

Theorem ld_sync_ordinary_envelope:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES ==>
  ?p. ld_envelope f.lf_supply fn s s.vs_inst_idx [inst] p /\
      t.vs_inst_idx = p
Proof
  strip_tac >>
  drule ld_sync_source >> strip_tac >>
  `?X p. ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
         t.vs_inst_idx = p` by
    (qpat_assum `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[ld_sync_def] >> simp[] >> strip_tac >>
     qpat_x_assum `!j. _ ==> ?X. ld_envelope _ _ _ _ X _`
       (qspec_then `0` mp_tac) >> simp[]) >>
  `X = [inst]` by (irule ld_envelope_ordinary >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ld_envelope_active_head:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  ld_envelope u fn s j X p /\ t.vs_current_bb = s.vs_current_bb /\
  t.vs_inst_idx = p /\
  active_inst (FST (lower_dload_function_supply u fn)) ti t ==>
  0 < LENGTH X /\ ti = EL 0 X
Proof
  simp[ld_envelope_def, active_inst_def] >> strip_tac >>
  qabbrev_tac `g = FST (lower_dload_function_supply u fn)` >>
  `lower_dload_function_supply u fn =
    (g,SND (lower_dload_function_supply u fn))` by simp[Abbr `g`] >>
  drule lower_dload_function_supply_block_at >>
  disch_then (qspec_then `bi` mp_tac) >> simp[] >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) g.fn_blocks)` by
    (drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  `bb = (EL bi fn.fn_blocks with bb_instructions := is)` by
    (irule ld_block_label_unique >> conj_tac >- simp[] >>
     qexists_tac `g.fn_blocks` >> simp[]) >>
  gvs[] >>
  drule_all lower_dload_insts_supply_at >> strip_tac >>
  `X <> []` by metis_tac[lower_dload_inst_supply_nonempty] >>
  gvs[] >> Cases_on `X` >> gvs[EL_APPEND]
QED

(* Source activity suffices for forward expansion-boundary transport. *)
Theorem ld_envelope_source_next:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  ld_envelope u fn s j X p /\
  s'.vs_current_bb = s.vs_current_bb /\
  active_inst fn next (s' with vs_inst_idx := SUC j) ==>
  ?Y. ld_envelope u fn (s' with vs_inst_idx := SUC j)
        (SUC j) Y (p + LENGTH X)
Proof
  simp[ld_envelope_def, active_inst_def] >> rpt strip_tac >>
  `bb = EL bi fn.fn_blocks` by
    (irule ld_block_label_unique >> conj_tac >- simp[] >>
     qexists_tac `fn.fn_blocks` >> simp[MEM_EL] >> metis_tac[]) >>
  gvs[] >> qexists_tac `bi` >> simp[] >>
  qmatch_goalsub_abbrev_tac `lower_dload_insts_supply ub (TAKE j ins)` >>
  Cases_on `lower_dload_insts_supply ub (TAKE j ins)` >>
  rename1 `lower_dload_insts_supply ub (TAKE j ins) = (pre,ui)` >>
  Cases_on `lower_dload_inst_supply ui (EL j ins)` >>
  rename1 `lower_dload_inst_supply ui (EL j ins) = (out,un)` >>
  `j < LENGTH ins` by (gvs[Abbr `ins`]) >>
  drule_all lower_dload_insts_supply_next >> simp[]
QED

(* Reverse expansion at a fetched target successor, in post-step coordinates. *)
Theorem ld_envelope_successor_location:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  ld_envelope supply fn s j X p /\
  fn' = FST (lower_dload_function_supply supply fn) /\
  q.vs_current_bb = s.vs_current_bb /\ q.vs_inst_idx = p + LENGTH X /\
  ss.vs_current_bb = s.vs_current_bb /\
  lookup_block q.vs_current_bb fn'.fn_blocks = SOME bb /\
  get_instruction bb q.vs_inst_idx = SOME ti ==>
  ?next Y. active_inst fn next (ss with vs_inst_idx := SUC j) /\
    ld_envelope supply fn (ss with vs_inst_idx := SUC j) (SUC j) Y (p + LENGTH X)
Proof
  strip_tac >>
  `active_inst fn' ti (q with vs_inst_idx := p + LENGTH X)` by
    (simp[active_inst_def] >> qexists_tac `bb` >>
     fs[get_instruction_def] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM,
               venomExecProofsTheory.lookup_block_label]) >>
  `?next Y. active_inst fn next (s with vs_inst_idx := SUC j) /\
     ld_envelope supply fn (s with vs_inst_idx := SUC j) (SUC j) Y (p + LENGTH X)` by
    (irule ld_envelope_expansion_next >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`q`,`ti`] >> metis_tac[]) >>
  fs[active_inst_def, ld_envelope_def] >> metis_tac[]
QED

Theorem ld_envelope_successor_head:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  ld_envelope supply fn s j X p /\
  fn' = FST (lower_dload_function_supply supply fn) /\
  q.vs_current_bb = s.vs_current_bb /\ q.vs_inst_idx = p + LENGTH X /\
  ss.vs_current_bb = s.vs_current_bb /\ active_inst fn' ti q ==>
  ?next Y. active_inst fn next (ss with vs_inst_idx := SUC j) /\
    ld_envelope supply fn (ss with vs_inst_idx := SUC j) (SUC j) Y (p + LENGTH X) /\
    0 < LENGTH Y /\ ti = EL 0 Y
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (Cases_on `lower_dload_function_supply supply fn` >> gvs[] >>
     drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  drule_all lowerDloadSafetyAmbientTheory.ld_active_lookup >> strip_tac >>
  `get_instruction bb q.vs_inst_idx = SOME ti` by simp[get_instruction_def] >>
  drule_all ld_envelope_successor_location >> strip_tac >>
  `0 < LENGTH Y /\ ti = EL 0 Y` by
    (irule ld_envelope_active_head >> goal_assum (drule_at Any) >> simp[] >>
     qexists_tac `q` >> gvs[]) >>
  qexistsl_tac [`next`,`Y`] >> simp[]
QED
