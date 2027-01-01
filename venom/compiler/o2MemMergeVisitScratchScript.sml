(*
 * Scratch, statements only: row 42's MemMerge visit step against the weak
 * simulation.
 *)
Theory o2MemMergeVisitScratch
Ancestors
  o2DynSepGuards o2DynSepTransport o2TraceFrameReach mmTransformSupply mmTransform mmScan
  mmLocalPayloadExecutionProofs o2DynRootsDefs o1FrameLockstep memLocDefs list arithmetic
  mmTraceProofs unitMemInv mmLocalZeroWindowProofs mmLocalSafeExecutionProofs

Overload dyn_kept[local] = ``\kept v u. v = u /\ u IN kept``


Overload dyn_visit_map_V[local] = ``\V R0' R0 us ws St m.
  dyn_visit_sim_roots V R0' R0 St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)``


(* Source variables the target keeps: the inserted loads' and CALLDATASIZE
   outputs are not source variables, and a NOPed load's output is not a
   target variable. *)
Overload mm_kept[local] = ``\f f'. set (fn_ir_vars f) INTER set (fn_ir_vars f')``

(* Memzero retains every existing producer, so source operand variables
   stay in the intersection used by the phase relation. *)
Triviality mm_zero_kept_operand:
  wf_ssa fn0 /\ wf_function fn0 /\ fn_inst_wf fn0 /\
  index < LENGTH fn0.fn_blocks /\
  transform_block_memzero_supply (dfg_build_function fn0) supply
    (EL index fn0.fn_blocks) = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  MEM b fn0.fn_blocks /\ MEM i b.bb_instructions /\ MEM (Var v) i.inst_operands ==>
  v IN mm_kept fn0 fn'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?db di. MEM db fn0.fn_blocks /\ MEM di db.bb_instructions /\ MEM v di.inst_outputs` by
    (qpat_assum `wf_ssa fn0` (mp_tac o CONJUNCT2 o REWRITE_RULE[venomWfTheory.wf_ssa_def]) >>
     simp[venomWfTheory.def_dominates_uses_def] >>
     disch_then (qspecl_then [`b`,`i`] mp_tac) >>
     impl_tac >- simp[] >>
     Cases_on `i.inst_opcode = PHI` >> simp[]
     >- (strip_tac >> fs[venomWfTheory.phi_edge_uses_wf_def] >>
         drule_all venomWfTheory.phi_well_formed_var_pair >> strip_tac >>
         metis_tac[venomWfTheory.def_available_at_def]) >>
     metis_tac[venomWfTheory.def_available_at_def]) >>
  `MEM v (fn_ir_vars fn0)` by metis_tac[irSupplyTheory.fn_ir_vars_member] >>
  simp[] >>
  qpat_assum `MEM db fn0.fn_blocks` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  rename1 `db = EL j fn0.fn_blocks` >>
  Cases_on `j = index`
  >- (qpat_x_assum `j = index` SUBST_ALL_TAC >>
      `mm_local_phase (dfg_build_function fn0) NONE (db,supply) = (bb',supply')` by
        simp[mmLocalPrefixTheory.mm_local_phase_def] >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) db.bb_instructions)` by
        metis_tac[venomWfTheory.wf_function_def,mmWfProofsTheory.fn_inst_ids_distinct_block,EL_MEM] >>
      `EVERY inst_wf db.bb_instructions` by
        metis_tac[venomWfTheory.fn_inst_wf_def,EVERY_MEM,EL_MEM] >>
      drule_all mmLocalStructureProofsTheory.mm_local_zero_uses_transport >> strip_tac >>
      `MEM di bb'.bb_instructions` by metis_tac[] >>
      irule (iffRL irSupplyTheory.fn_ir_vars_member) >> qexistsl_tac [`bb'`,`di`] >>
      simp[MEM_LUPDATE]) >>
  `MEM db fn'.fn_blocks` by
    (simp[MEM_EL] >> qexists_tac `j` >> simp[EL_LUPDATE]) >>
  metis_tac[irSupplyTheory.fn_ir_vars_member]
QED

(* ===== Runs that end in Error ===== *)

(* Both phase sims' mm_mem_ok supply, any fuel and any end: no offset plus
   length passes 2 * dimword (inst_mem_ranges_word_ceiling), so L = {}. *)
Theorem mm_mem_ok_trace_any:
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok {} (2 * dimword (:256)) ctx f i t)
    (trace_function fuel ctx fn s)
Proof
  simp[EVERY_MEM, pairTheory.FORALL_PROD, mmTraceProofsTheory.mm_mem_ok_def,
       mmTraceProofsTheory.mm_static_mem_ok_def] >> rpt strip_tac >>
  metis_tac[SRULE [EVERY_MEM,pairTheory.FORALL_PROD]
    unitMemInvTheory.inst_mem_ranges_word_ceiling]
QED

(* ===== Per-case steps ===== *)

Triviality mm_untracked_visit_pair:
  dyn_alloc_site i' t = NONE /\ dyn_alloc_site i s = NONE /\
  (!v u. V v u ==> ~MEM v i'.inst_outputs /\ ~MEM u i.inst_outputs) /\
  (!ops v. mem_write_ops i' = SOME ops \/ mem_read_ops i' = SOME ops ==>
           ops.iao_ofst <> Var v) ==>
  visit_pair_ok V (e',g,i',t) (e,f,i,s)
Proof
  simp[visit_pair_ok_def] >> strip_tac >> conj_tac
  >- (simp[env_corr_def,FLOOKUP_set_prov] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality mm_split_gap:
  dyn_alloc_site ld t = NONE /\
  (!v u. V v u ==> ~MEM v ld.inst_outputs) /\
  visit_gap_ok V [] (el,g,ld,t) [] (ei,f,i,s) /\ ~block_entry_visit g u ==>
  visit_gap_ok V [(el,g,ld,t)] (es,g,st,u) [] (ei,f,i,s)
Proof
  strip_tac >> simp[visit_gap_ok_def,visit_step_def] >> rpt strip_tac >>
  `visit_roots (gen_step ld t (visit_roots R' (el,g,ld,t))) (es,g,st,u) =
     gen_step ld t (visit_roots R' (el,g,ld,t))` by simp[visit_roots_def] >>
  `env_corr V G (visit_roots R' (el,g,ld,t)).re_vars (visit_roots R (ei,f,i,s)).re_vars` by
    (fs[visit_gap_ok_def] >> metis_tac[]) >>
  qpat_x_assum `visit_roots (gen_step _ _ _) _ = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[gen_step_def,env_corr_def,FLOOKUP_set_prov] >>
  fs[env_corr_def] >> metis_tac[]
QED

Triviality mm_split_visit_map:
  visit_pair_ok V w' w /\ ~visit_stutter_ok w /\
  (visit_stutter_ok l \/ dyn_stutter_weak R0' (\j. j = 0) [l;w'] 0) /\
  visit_gap_ok V [l] w' [] w ==>
  dyn_visit_map_V V R0' R0 [w] [l;w'] (\j. j = 0) (K 0)
Proof
  strip_tac >> simp[dyn_visit_sim_roots_def,combinTheory.K_DEF,
    DECIDE ``!j:num. j < 2 <=> j = 0 \/ j = 1``,DISJ_IMP_THM,FORALL_AND_THM] >>
  rpt strip_tac >> gvs[] >> metis_tac[visit_pair_roots_of,DECIDE ``!j:num. j < 1 ==> j = 0``]
QED

(* Inserted load: a 32-byte copy becomes a load at the literal source and a
   store of it at the literal destination.  The load is the stutter: no
   allocation, no write, and its one read is at a literal, so
   dyn_stutter_weak's read conjunct holds vacuously (Mem2Mem, MLOAD);
   CALLDATALOAD (CalldataMerge) reads no memory, visit_stutter_ok. *)
Theorem mm_word_split_visit_map:
  apply_groups_inst_supply mode nop_set rep_map su i = ([ld; st], su') /\
  i.inst_opcode = mode_copy_opcode mode /\
  IS_SOME (mem_write_ops i) /\
  (!v u. V v u ==> ~MEM v ld.inst_outputs /\ ~MEM u i.inst_outputs) /\
  visit_gap_ok V [] (el,g,ld,t) [] (ei,f,i,s) /\
  ~block_entry_visit g u ==>
  dyn_visit_map_V V R0' R0 [(ei,f,i,s)] [(el,g,ld,t); (es,g,st,u)]
    (\j. j = 0) (K 0)
Proof
  strip_tac >> irule mm_split_visit_map >> simp[] >>
  `~visit_stutter_ok (ei,f,i,s)` by (Cases_on `mem_write_ops i` >> fs[visit_stutter_ok_def]) >> simp[] >>
  fs[apply_groups_inst_supply_def,AllCaseEqs()] >> gvs[] >>
  Cases_on `mode` >> gvs[mode_copy_opcode_def,mode_load_opcode_def,
    mk_load_inst_def,mk_mstore_from_load_def] >>
  rpt conj_tac >> simp[visit_stutter_ok_def,dyn_stutter_weak_def,dyn_alloc_site_def,
    mem_write_ops_def,mem_read_ops_def] >>
  FIRST [irule mm_untracked_visit_pair,irule mm_split_gap] >>
  simp[dyn_alloc_site_def,mem_write_ops_def,mem_read_ops_def] >> metis_tac[]
QED

(* Merged copy, representative: one bulk copy at literal operands. *)
Theorem mm_merged_rep_visit_pair:
  MEM i.inst_opcode [MSTORE; mode_copy_opcode mode] /\
  IS_SOME (mem_write_ops i) /\
  (!v u. V v u ==> ~MEM u i.inst_outputs) ==>
  visit_pair_ok V (e',g,mk_bulk_copy_inst mode i cg,t) (e,f,i,s) /\
  (visit_stutter_ok (e,f,i,s) ==>
   visit_stutter_ok (e',g,mk_bulk_copy_inst mode i cg,t))
Proof
  strip_tac >> conj_tac
  >- (irule mm_untracked_visit_pair >> Cases_on `mode` >>
      fs[mode_copy_opcode_def] >>
      simp[mk_bulk_copy_inst_def,mode_copy_opcode_def,dyn_alloc_site_def,
           mem_write_ops_def,mem_read_ops_def] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  Cases_on `mem_write_ops i` >> fs[visit_stutter_ok_def]
QED

(* Merged copy, other members: NOP. *)
Theorem mm_merged_member_visit_pair:
  dyn_alloc_site i s = NONE /\
  (!v u. V v u ==> ~MEM u i.inst_outputs) ==>
  visit_pair_ok V (e',g,mk_nop_from i,t) (e,f,i,s) /\
  (visit_stutter_ok (e,f,i,s) ==> visit_stutter_ok (e',g,mk_nop_from i,t))
Proof
  strip_tac >> conj_tac
  >- (irule mm_untracked_visit_pair >>
      simp[mk_nop_from_def,dyn_alloc_site_def,mem_write_ops_def,mem_read_ops_def] >>
      fs[dyn_alloc_site_def] >> metis_tac[]) >>
  simp[visit_stutter_ok_def,mk_nop_from_def,dyn_alloc_site_def,mem_write_ops_def,mem_read_ops_def]
QED

(* Memzero, 32 bytes: one MSTORE of zero at a literal. *)
Theorem mm_memzero_store_visit_pair:
  MEM i.inst_opcode [MSTORE; CALLDATACOPY] /\
  IS_SOME (mem_write_ops i) /\
  (!v u. V v u ==> ~MEM u i.inst_outputs) ==>
  visit_pair_ok V (e',g,mk_zero_store_inst i dst,t) (e,f,i,s) /\
  (visit_stutter_ok (e,f,i,s) ==>
   visit_stutter_ok (e',g,mk_zero_store_inst i dst,t))
Proof
  strip_tac >> conj_tac
  >- (irule mm_untracked_visit_pair >>
      fs[mk_zero_store_inst_def,dyn_alloc_site_def,mem_write_ops_def,mem_read_ops_def] >> metis_tac[]) >>
  Cases_on `mem_write_ops i` >> fs[visit_stutter_ok_def]
QED

(* Memzero, longer: an inserted CALLDATASIZE (the stutter, by
   visit_stutter_ok) and a CALLDATACOPY writing at a literal. *)
Theorem mm_memzero_split_visit_map:
  apply_memzero_inst_supply nop_set rep_map su i = ([cds; cc], su') /\
  MEM i.inst_opcode [MSTORE; CALLDATACOPY] /\
  IS_SOME (mem_write_ops i) /\
  (!v u. V v u ==> ~MEM v cds.inst_outputs /\ ~MEM u i.inst_outputs) /\
  visit_gap_ok V [] (ec,g,cds,t) [] (ei,f,i,s) /\
  ~block_entry_visit g u ==>
  dyn_visit_map_V V R0' R0 [(ei,f,i,s)] [(ec,g,cds,t); (ew,g,cc,u)]
    (\j. j = 0) (K 0)
Proof
  strip_tac >> irule mm_split_visit_map >> simp[] >>
  `~visit_stutter_ok (ei,f,i,s)` by (Cases_on `mem_write_ops i` >> fs[visit_stutter_ok_def]) >> simp[] >>
  fs[apply_memzero_inst_supply_def,AllCaseEqs()] >> gvs[mk_memzero_calldatacopy_def] >>
  rpt conj_tac >> simp[visit_stutter_ok_def,dyn_alloc_site_def,mem_write_ops_def,mem_read_ops_def] >>
  FIRST [irule mm_untracked_visit_pair,irule mm_split_gap] >>
  fs[dyn_alloc_site_def,mem_write_ops_def,mem_read_ops_def] >> metis_tac[]
QED

Theorem mm_unchanged_block_shifts:
  !f f' bb i s t.
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb f'.fn_blocks = SOME bb /\
  state_equiv (COMPL (mm_kept f f')) s t ==>
  (decode_read_at f i s ==> decode_read_at f' i t) /\
  (in_revert_forward f s ==> in_revert_forward f' t)
Proof
  rpt gen_tac >> strip_tac >>
  `execution_equiv (COMPL (mm_kept f f')) s t /\
   s.vs_inst_idx = t.vs_inst_idx` by fs[stateEquivTheory.state_equiv_def] >>
  conj_tac
  >- (strip_tac >> irule readWindowTransportTheory.decode_read_at_transport_same_window >>
      qexistsl_tac [`bb`,`bb`,`f`,`COMPL (mm_kept f f')`,`s`] >> simp[] >>
      conj_tac
      >- (rpt strip_tac >>
          metis_tac[venomExecProofsTheory.lookup_block_MEM,
                    irSupplyTheory.fn_ir_vars_member,venomInstTheory.operand_var_in_inst_uses]) >>
      gen_tac >> strip_tac >>
      `t.vs_inst_idx < m` by fs[decodeAbortDefsTheory.read_window_anchored_def] >>
      `t.vs_inst_idx + (m - t.vs_inst_idx) = m` by decide_tac >> simp[]) >>
  simp[contextCodegenRelTheory.in_revert_forward_def]

QED

Triviality mm_visit_chunk_position:
  n < LENGTH xs /\ m < LENGTH ys /\ EL m ys = EL n xs /\
  ys = FLAT (MAP chunk xs) /\ chunk (EL n xs) = [EL n xs] /\
  ALL_DISTINCT (MAP (\i. i.inst_id) ys) ==>
  m = LENGTH (FLAT (MAP chunk (TAKE n xs)))
Proof
  strip_tac >>
  `ys = FLAT (MAP chunk (TAKE n xs)) ++ [EL n xs] ++
        FLAT (MAP chunk (DROP (SUC n) xs))` by
    metis_tac[mmSupplySsaProofsTheory.mm_flat_projection_split] >>
  qabbrev_tac `q = LENGTH (FLAT (MAP chunk (TAKE n xs)))` >>
  `q < LENGTH ys /\ EL q ys = EL n xs` by
    (qpat_assum `ys = _ ++ _` (fn th => simp[Once th,Abbr `q`,EL_APPEND_EQN])) >>
  `EL m (MAP (\i. i.inst_id) ys) = EL q (MAP (\i. i.inst_id) ys)` by simp[EL_MAP] >>
  metis_tac[ALL_DISTINCT_EL_IMP,LENGTH_MAP]
QED

Triviality mm_visit_chunk_interval:
  ys = FLAT (MAP chunk xs) /\ pos = (\n. LENGTH (FLAT (MAP chunk (TAKE n xs)))) /\
  lo <= hi /\ hi <= LENGTH xs /\
  (!i j. MEM i xs /\ MEM j (chunk i) /\ MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
  ~writes_between xs v lo hi ==>
  ~writes_between ys v (pos lo) (pos hi)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `TAKE hi xs = TAKE lo xs ++ TAKE (hi-lo) (DROP lo xs)` by metis_tac[TAKE_SUM, SUB_ADD, ADD_COMM] >>
  `ys = FLAT (MAP chunk (TAKE lo xs)) ++ FLAT (MAP chunk (TAKE (hi-lo) (DROP lo xs))) ++
    FLAT (MAP chunk (DROP hi xs))` by
    (`xs = TAKE hi xs ++ DROP hi xs` by simp[] >>
     `FLAT (MAP chunk xs) = FLAT (MAP chunk (TAKE hi xs)) ++ FLAT (MAP chunk (DROP hi xs))` by
       (qpat_assum `xs = _ ++ _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >> simp[]) >>
     simp[MAP_APPEND,FLAT_APPEND]) >>
  `pos hi = pos lo + LENGTH (FLAT (MAP chunk (TAKE (hi-lo) (DROP lo xs))))` by simp[MAP_APPEND] >>
  PURE_REWRITE_TAC [decodeAbortDefsTheory.writes_between_def] >> strip_tac >>
  `MEM (EL i ys) (FLAT (MAP chunk (TAKE (hi-lo) (DROP lo xs))))` by
    (qpat_assum `ys = _ ++ _` (fn th => PURE_REWRITE_TAC [th,EL_APPEND_EQN,LENGTH_APPEND]) >>
     `~(i < LENGTH (FLAT (MAP chunk (TAKE lo xs)))) /\
      i - LENGTH (FLAT (MAP chunk (TAKE lo xs))) < LENGTH (FLAT (MAP chunk (TAKE (hi-lo) (DROP lo xs))))` by (qpat_assum `pos = _` (fn th => FULL_SIMP_TAC std_ss [th]) >> decide_tac) >>
     simp[] >> irule EL_MEM >> simp[]) >>
  fs[MEM_FLAT,MEM_MAP] >>
  `MEM y xs` by metis_tac[rich_listTheory.MEM_TAKE,rich_listTheory.MEM_DROP_IMP] >>
  `MEM v y.inst_outputs` by metis_tac[] >>
  qpat_x_assum `MEM y (TAKE _ _)` (qx_choose_then `n` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `n < hi-lo /\ lo+n < hi /\ lo+n < LENGTH xs /\ lo <= lo+n` by
    (fs[LENGTH_TAKE_EQ,MIN_DEF,LENGTH_DROP] >> decide_tac) >>
  `y = EL (lo+n) xs` by fs[EL_TAKE,EL_DROP] >>
  `writes_between xs v lo hi` by
    (PURE_REWRITE_TAC [decodeAbortDefsTheory.writes_between_def] >> qexists_tac `lo+n` >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality mm_visit_chunk_monotone:
  !xs i j. (!q. MEM q xs ==> chunk q <> []) /\ i < j /\ j <= LENGTH xs ==>
    LENGTH (FLAT (MAP chunk (TAKE i xs))) < LENGTH (FLAT (MAP chunk (TAKE j xs)))
Proof
  Induct >> simp[] >> Cases_on `i` >> Cases_on `j` >> simp[] >> rpt strip_tac
  >- (`chunk h <> []` by metis_tac[] >> Cases_on `chunk h` >> fs[]) >>
  first_x_assum irule >> metis_tac[]
QED

Triviality mm_visit_chunk_window:
  ys = FLAT (MAP chunk xs) /\ pos = (\n. LENGTH (FLAT (MAP chunk (TAKE n xs)))) /\
  read_window_anchored xs k m /\ chunk (EL k xs) = [EL k xs] /\
  (!i. MEM i xs ==> chunk i <> []) /\
  (!i. MEM i xs /\ (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [ASSERT; NOP]) ==> chunk i = [i]) /\
  (!i v. MEM i xs /\ MEM (Var v) i.inst_operands ==> MEM v protected) /\
  (!i j v. MEM i xs /\ MEM j (chunk i) /\ MEM v protected /\ MEM v j.inst_outputs ==> MEM v i.inst_outputs) ==>
  read_window_anchored ys (pos k) (pos k + (m-k)) /\
  !j. j <= m-k ==> EL (pos k+j) ys = EL (k+j) xs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `ready = \n. n < LENGTH xs /\ chunk (EL n xs) = [EL n xs]` >>
  `!i. ready i ==> pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\ pos (SUC i) = SUC (pos i)` by
    (gen_tac >> strip_tac >>
     `i < LENGTH xs /\ chunk (EL i xs) = [EL i xs]` by fs[Abbr `ready`] >>
     `ys = FLAT (MAP chunk (TAKE i xs)) ++ [EL i xs] ++ FLAT (MAP chunk (DROP (SUC i) xs))` by
       metis_tac[mmSupplySsaProofsTheory.mm_flat_projection_split] >>
     `TAKE (SUC i) xs = SNOC (EL i xs) (TAKE i xs)` by simp[rich_listTheory.TAKE_EL_SNOC,ADD1] >>
     qpat_x_assum `ys = FLAT (MAP chunk xs)` kall_tac >>
     qpat_assum `pos = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `ys = _ ++ _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `TAKE (SUC i) xs = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[EL_APPEND_EQN,MAP_SNOC,rich_listTheory.FLAT_SNOC]) >>
  `k < m /\ m < LENGTH xs /\ (!i. k <= i /\ i <= m ==> ready i)` by
    (fs[decodeAbortDefsTheory.read_window_anchored_def,Abbr `ready`] >> rpt strip_tac >>
     Cases_on `i = k` >> fs[] >> `i < LENGTH xs /\ k < i` by decide_tac >> metis_tac[EL_MEM]) >>
  `!i. k <= i /\ i <= m ==> pos i = pos k + (i-k)` by
    (mp_tac (Q.INST [`pos` |-> `pos`, `k` |-> `k`, `m` |-> `m`] readWindowTransportTheory.read_window_kept_offsets) >>
     impl_tac >- metis_tac[LESS_IMP_LESS_OR_EQ] >> simp[]) >>
  `pos m = pos k + (m-k)` by metis_tac[LESS_EQ_REFL,LESS_IMP_LESS_OR_EQ] >>
  conj_tac
  >- (qpat_assum `pos m = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      irule readWindowTransportTheory.read_window_kept_intervals >>
      qexistsl_tac [`protected`,`ready`,`xs`] >> simp[Abbr `ready`] >> rpt conj_tac >>
      rpt strip_tac >> fs[] >>
      metis_tac[EL_MEM,mm_visit_chunk_monotone,mm_visit_chunk_interval,LESS_IMP_LESS_OR_EQ]) >>
  rpt strip_tac >> `k <= k+j /\ k+j <= m` by decide_tac >>
  `ready (k+j)` by metis_tac[] >>
  `pos (k+j) = pos k+j` by metis_tac[DECIDE ``k+j-k=j``] >>
  metis_tac[]
QED

Triviality decode_read_at_transport_same_window_projected:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  execution_equiv mask (s with vs_memory := []) (t with vs_memory := []) /\ decode_read_at fn inst s /\
  (!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
    !j v. j <= m - s.vs_inst_idx /\
      MEM (Var v) (EL (s.vs_inst_idx + j) bb.bb_instructions).inst_operands ==> v NOTIN mask) /\
  (!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
    read_window_anchored bb'.bb_instructions t.vs_inst_idx
      (t.vs_inst_idx + (m - s.vs_inst_idx)) /\
    !j. j <= m - s.vs_inst_idx ==>
      EL (t.vs_inst_idx + j) bb'.bb_instructions =
      EL (s.vs_inst_idx + j) bb.bb_instructions) ==>
  decode_read_at fn' inst t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[decodeAbortDefsTheory.decode_read_at_def, optionTheory.SOME_11] >>
  drule_all decodeAbortDefsTheory.decode_read_at_window >>
  disch_then (fn th => qpat_assum `decode_read_at fn inst s`
    (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`m`, `s'`, `out`] strip_assume_tac) o
     REWRITE_RULE [th])) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = inst` by fs[venomInstTheory.get_instruction_def] >>
  qpat_x_assum `!m. read_window_anchored _ _ m ==> read_window_anchored _ _ _ /\ _`
    (qspec_then `m` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `s.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions /\
   t.vs_inst_idx + (m - s.vs_inst_idx) < LENGTH bb'.bb_instructions /\
   t.vs_inst_idx < LENGTH bb'.bb_instructions` by fs[decodeAbortDefsTheory.read_window_anchored_def] >>
  `EL t.vs_inst_idx bb'.bb_instructions = inst` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by simp[venomInstTheory.get_instruction_def] >>
  drule_all (Q.INST [`s` |-> `t`, `bb` |-> `bb'`, `fn` |-> `fn'`]
    decodeAbortDefsTheory.decode_read_at_window) >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  qpat_x_assum `!m. read_window_anchored _ _ m ==> !j v. _`
    (qspec_then `m` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `!v. MEM (Var v) inst.inst_operands ==> v NOTIN mask` by
    (rpt strip_tac >> first_x_assum (qspecl_then [`0`,`v`] mp_tac) >> simp[]) >>
  `!i v. MEM i (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)) /\
      MEM (Var v) i.inst_operands ==> v NOTIN mask` by
    (rpt strip_tac >> fs[MEM_EL] >> rename1 `n < LENGTH (TAKE _ _)` >>
     `n < m - s.vs_inst_idx /\ SUC s.vs_inst_idx + n < LENGTH bb.bb_instructions` by
       (fs[LENGTH_TAKE_EQ,LENGTH_DROP] >> decide_tac) >>
     `i = EL (s.vs_inst_idx + SUC n) bb.bb_instructions` by
       fs[EL_TAKE,EL_DROP,ADD_CLAUSES] >>
     `SUC n <= m - s.vs_inst_idx` by decide_tac >>
     qpat_assum `!j v. j <= m - s.vs_inst_idx /\ _ ==> v NOTIN mask`
       (qspecl_then [`SUC n`,`v`] mp_tac) >> simp[ADD_COMM] >>
     qexists_tac `n'` >>
     `SUC n + s.vs_inst_idx = s.vs_inst_idx + SUC n` by decide_tac >> metis_tac[]) >>
  `TAKE (m - s.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb'.bb_instructions) =
   TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (irule readWindowTransportTheory.read_window_slice >> simp[]) >>
  mp_tac (Q.INST [`code` |-> `TAKE (m - s.vs_inst_idx)
      (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`]
     readWindowTransportTheory.decode_read_prefix_at_transport_same_window_projected) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `t'` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`t.vs_inst_idx + (m - s.vs_inst_idx)`, `t'`, `out`] >>
  simp[]
QED

Triviality mm_visit_decode_chunks:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb f'.fn_blocks = SOME tb /\
  mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
  (!v. v IN mm_kept f f' ==> lookup_var v s = lookup_var v t) /\ decode_read_at f i s /\
  get_instruction bb s.vs_inst_idx = SOME i /\ get_instruction tb t.vs_inst_idx = SOME i /\
  tb.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\ chunk i = [i] /\
  ALL_DISTINCT (MAP (\i. i.inst_id) tb.bb_instructions) /\
  (!i. MEM i bb.bb_instructions ==> chunk i <> []) /\
  (!i. MEM i bb.bb_instructions /\ (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [ASSERT; NOP]) ==> chunk i = [i]) /\
  (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==> MEM v protected) /\
  (!i j v. MEM i bb.bb_instructions /\ MEM j (chunk i) /\ MEM v protected /\ MEM v j.inst_outputs ==> MEM v i.inst_outputs) ==>
  decode_read_at f' i t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ t.vs_inst_idx < LENGTH tb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx tb.bb_instructions = i` by fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >>
  `t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE s.vs_inst_idx bb.bb_instructions)))` by
    (irule mm_visit_chunk_position >> simp[] >> metis_tac[]) >>
  `!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
    read_window_anchored tb.bb_instructions t.vs_inst_idx (t.vs_inst_idx + (m-s.vs_inst_idx)) /\
    !j. j <= m-s.vs_inst_idx ==> EL (t.vs_inst_idx+j) tb.bb_instructions = EL (s.vs_inst_idx+j) bb.bb_instructions` by
    (rpt gen_tac >> strip_tac >> mp_tac (Q.INST [`pos` |-> `\n. LENGTH (FLAT (MAP chunk (TAKE n bb.bb_instructions)))`,
       `xs` |-> `bb.bb_instructions`,`ys` |-> `tb.bb_instructions`,`k` |-> `s.vs_inst_idx`, `m` |-> `m`] mm_visit_chunk_window) >>
     impl_tac >- (simp[] >> metis_tac[MEM]) >> simp[]) >>
  `execution_equiv (COMPL (mm_kept f f')) (s with vs_memory := []) (t with vs_memory := [])` by
    fs[mmLocalMem2MemProofsTheory.mm_local_nonmemory_frame_def,stateFrameTheory.state_frame_execution_frame,
       stateEquivTheory.execution_equiv_def,stateFrameTheory.execution_frame_def,venomStateTheory.lookup_var_def] >>
  irule decode_read_at_transport_same_window_projected >>
  qexistsl_tac [`bb`,`tb`,`f`,`COMPL (mm_kept f f')`,`s`] >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qpat_assum `!m. read_window_anchored _ _ m ==> _` (qspec_then `m` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC  >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions /\
   t.vs_inst_idx + (m-s.vs_inst_idx) < LENGTH tb.bb_instructions` by
    metis_tac[decodeAbortDefsTheory.read_window_anchored_def] >>
  `s.vs_inst_idx+j < LENGTH bb.bb_instructions /\ t.vs_inst_idx+j < LENGTH tb.bb_instructions` by decide_tac >>
  `EL (t.vs_inst_idx+j) tb.bb_instructions = EL (s.vs_inst_idx+j) bb.bb_instructions` by metis_tac[] >>
  `MEM bb f.fn_blocks /\ MEM tb f'.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM (EL (s.vs_inst_idx+j) bb.bb_instructions) bb.bb_instructions /\
   MEM (EL (t.vs_inst_idx+j) tb.bb_instructions) tb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM v (venomInst$inst_uses (EL (s.vs_inst_idx+j) bb.bb_instructions))` by metis_tac[venomInstTheory.operand_var_in_inst_uses] >>
  `MEM v (fn_ir_vars f) /\ MEM v (fn_ir_vars f')` by metis_tac[irSupplyTheory.fn_ir_vars_member] >>
  fs[pred_setTheory.IN_COMPL,pred_setTheory.IN_INTER]
QED

Triviality mm_visit_mode_chunk_retained:
  apply_groups_inst_supply mode ns rs es i = (out,es') /\ MEM i out /\
  i.inst_id < es.irs_next_inst /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  out = [i]
Proof
  strip_tac >> Cases_on `mode` >>
  fs[apply_groups_inst_supply_def,AllCaseEqs(),mk_nop_from_def,mk_bulk_copy_inst_def,
    mk_mstore_from_load_def,mk_load_inst_def,mode_copy_opcode_def,mode_load_opcode_def,
    irSupplyTheory.fresh_inst_id_def] >> gvs[venomInstTheory.instruction_component_equality]
QED

Triviality mm_visit_mode_chunks:
  wf_ssa f /\ fn_inst_wf f /\ wf_function f /\ ir_supply_covers_fn su f /\
  index < LENGTH f.fn_blocks /\ bb = EL index f.fn_blocks /\
  mm_dfg_matches dfg (fn_insts f) /\ transform_block_mode_supply dfg mode su bb = (tb,su') /\
  MEM i bb.bb_instructions /\ MEM i tb.bb_instructions /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ALL_DISTINCT (MAP (\q. q.inst_id) bb.bb_instructions) /\
  EVERY (\q. q.inst_id < su.irs_next_inst) bb.bb_instructions ==>
  ?chunk. tb.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\ chunk i = [i] /\
    (!q. MEM q bb.bb_instructions ==> chunk q <> []) /\
    (!q. MEM q bb.bb_instructions /\ (pure_decode_opcode q.inst_opcode \/ MEM q.inst_opcode [ASSERT; NOP]) ==> chunk q = [q]) /\
    (!q j v. MEM q bb.bb_instructions /\ MEM j (chunk q) /\ MEM v su.irs_used_vars /\ MEM v j.inst_outputs ==> MEM v q.inst_outputs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `f with fn_blocks := LUPDATE bb index f.fn_blocks = f` by
    (`LUPDATE bb index f.fn_blocks = f.fn_blocks` by metis_tac[LUPDATE_SAME] >> simp[]) >>
  `mm_local_prefix f su index 0 = (bb,su)` by simp[mmLocalPrefixTheory.mm_local_prefix_zero] >>
  qabbrev_tac `gs = (scan_block dfg mode bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups bb.bb_instructions gs` >>
  mp_tac (Q.INST [`fn0` |-> `f`,`supply` |-> `su`,`k` |-> `0`,`sk` |-> `su`,
    `phase_dfg` |-> `dfg`,`is` |-> `bb.bb_instructions`,`cc` |-> `tb`,`sk'` |-> `su'`,
    `deleted` |-> `{v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
                ~(?q. MEM q tb.bb_instructions /\ MEM v q.inst_outputs)}`,
    `excluded` |-> `{v | ~MEM v su.irs_used_vars \/ v IN {v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
                ~(?q. MEM q tb.bb_instructions /\ MEM v q.inst_outputs)}}`]
     mmLocalMem2MemProofsTheory.mm_local_copy_execution_chunks) >>
  impl_tac >- simp[Abbr `gs`,Abbr `rs`] >> disch_then (qx_choosel_then [`ns`,`chunk`] strip_assume_tac) >>
  `?q. MEM q bb.bb_instructions /\ MEM i (chunk q)` by
    (qpat_assum `tb.bb_instructions = _` (fn th =>
       qpat_assum `MEM i tb.bb_instructions` (mp_tac o REWRITE_RULE [th,MEM_FLAT,MEM_MAP])) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[PULL_EXISTS] >> metis_tac[]) >>
  `q = i` by
    (qpat_assum `!i. MEM i bb.bb_instructions ==> ?es es'. _` (qspec_then `q` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `q.inst_id < su.irs_next_inst /\ i.inst_id < su.irs_next_inst` by
       (qpat_assum `EVERY _ _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[] >> metis_tac[]) >>
     `su.irs_next_inst <= es.irs_next_inst` by fs[venomFnScheduleRunnerTheory.ir_supply_extends_def] >>
     `q.inst_id < es.irs_next_inst /\ i.inst_id < es.irs_next_inst` by decide_tac >>
     drule_all mmSupplySsaProofsTheory.apply_groups_inst_supply_ids >> strip_tac >>
     `i.inst_id = q.inst_id` by metis_tac[NOT_LESS] >> metis_tac[mmWfProofsTheory.all_distinct_map_inv]) >>
  qpat_x_assum `q = i` SUBST_ALL_TAC >>
  qexists_tac `chunk` >> asm_rewrite_tac[] >> rpt conj_tac
  >- (qpat_assum `!i. MEM i bb.bb_instructions ==> ?es es'. _` (qspec_then `i` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      irule mm_visit_mode_chunk_retained >> simp[] >> qexistsl_tac [`es`,`es'`,`mode`,`ns`,`rs`] >> simp[] >>
      `i.inst_id < su.irs_next_inst` by fs[EVERY_MEM] >>
      fs[venomFnScheduleRunnerTheory.ir_supply_extends_def] >> decide_tac)
  >- (rpt strip_tac >> qpat_assum `!i. MEM i bb.bb_instructions ==> ?es es'. _` (qspec_then `q` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >> simp[apply_groups_inst_supply_def,AllCaseEqs()])
  >- (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `q.inst_opcode <> MSTORE /\ q.inst_opcode <> mode_copy_opcode mode /\ q.inst_opcode <> mode_load_opcode mode` by
        (Cases_on `mode` >> fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def,mode_copy_opcode_def,mode_load_opcode_def]) >>
      irule mmLocalSafeExecutionProofsTheory.mm_local_copy_chunk_other_opcode >> simp[] >>
      qexistsl_tac [`bb`,`f`,`index`,`0`,`mode`,`ns`,`dfg`,`su`,`su`] >> simp[Abbr `gs`,Abbr `rs`]) >>
  rpt strip_tac >> qpat_assum `!i. MEM i bb.bb_instructions ==> ?es es'. _` (qspec_then `q` mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
  drule mmLocalStructureProofsTheory.mm_local_mode_old_output_var >>
  fs[venomFnScheduleRunnerTheory.ir_supply_extends_def,venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >> metis_tac[]
QED

(* Kept instruction: dyn_kept_visit_pair (o2DynSepSharedScratch) with these
   two at the shifted position. *)
Theorem mm_decode_read_shift:
  fn_inst_wf f /\ wf_function f /\ wf_ssa f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  ir_supply_covers_fn su f /\
  ((?index. index < LENGTH f.fn_blocks /\ bb = EL index f.fn_blocks /\
      f' = f with fn_blocks := LUPDATE tb index f.fn_blocks /\
      dfg = dfg_build_function f /\
      transform_block_memzero_supply dfg su bb = (tb,su')) \/
   (?fn0 supply index k mode.
      index < LENGTH fn0.fn_blocks /\ k < 4 /\
      mm_local_prefix fn0 supply index k = (bb,su) /\
      f = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
      f' = fn0 with fn_blocks := LUPDATE tb index fn0.fn_blocks /\
      dfg = mm_local_prefix_dfg fn0 supply index k /\
      mm_dfg_matches dfg (fn_insts f) /\
      EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\
      transform_block_mode_supply dfg mode su bb = (tb,su'))) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) bb.bb_instructions /\
  t.vs_current_bb = s.vs_current_bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME i /\
  mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
  (!v. v IN mm_kept f f' ==> lookup_var v s = lookup_var v t) /\
  decode_read_at f i s ==>
  decode_read_at f' i t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[decodeAbortDefsTheory.decode_read_at_opcode] >>
  `MEM bb f.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM i bb.bb_instructions /\ MEM i tb.bb_instructions` by
    (conj_tac >| [qpat_assum `get_instruction bb _ = _` mp_tac,qpat_assum `get_instruction tb _ = _` mp_tac] >>
     simp[NoAsms,venomInstTheory.get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
    metis_tac[venomWfTheory.wf_function_def,mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  `EVERY (mmLocalStructureProofs$mm_local_inst_covered su) bb.bb_instructions` by fs[mmLocalStructureProofsTheory.mm_local_supply_coverage] >>
  `EVERY (\j. j.inst_id < su.irs_next_inst) bb.bb_instructions /\
   (!q v. MEM q bb.bb_instructions /\ MEM (Var v) q.inst_operands ==> MEM v su.irs_used_vars)` by
    (qpat_assum `EVERY (mmLocalStructureProofs$mm_local_inst_covered su) _` mp_tac >>
     simp[NoAsms,EVERY_MEM,mmLocalStructureProofsTheory.mm_local_inst_covered_def,irSupplyTheory.inst_ir_vars_def,
       venomFnScheduleRunnerTheory.list_subset_def] >> metis_tac[venomInstTheory.operand_var_in_inst_uses]) >>
  qpat_x_assum `(?index. _) \/ (?fn0. _)` strip_assume_tac
  >- (drule_all mmSupplySsaProofsTheory.transform_block_memzero_supply_ids >> strip_tac >>
      Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >> rename1 `memzero_group_edits _ = (ns,rs)` >>
      qabbrev_tac `apply = apply_memzero_inst_supply ns rs` >>
      Cases_on `mm_flat_map_supply apply su bb.bb_instructions` >>
      `mm_flat_map_supply apply su bb.bb_instructions = (tb.bb_instructions,su')` by
        (fs[transform_block_memzero_supply_def,Abbr `apply`] >>
         qpat_assum `_ with bb_instructions := _ = tb` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[]) >>
      `!r x v. MEM v r.irs_used_vars ==> MEM v (SND (apply r x)).irs_used_vars` by
        (rpt strip_tac >> rename1 `MEM v (SND (apply cursor x)).irs_used_vars` >>
         Cases_on `apply cursor x` >> qpat_x_assum `apply cursor x = _` mp_tac >>
         simp[Abbr`apply`] >> strip_tac >>
         drule mmLocalStructureProofsTheory.mm_local_memzero_old_output_var >> simp[]) >>
      `ALL_DISTINCT bb.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
      mp_tac (Q.INST [`R` |-> `\a b. !v. MEM v a.irs_used_vars ==> MEM v b.irs_used_vars`,`f` |-> `apply`]
        (INST_TYPE [alpha |-> ``:ir_supply``, beta |-> ``:instruction``,gamma |-> ``:instruction``] mm_zero_window_threaded_chunks)) >>
      impl_tac >- simp[] >>
      disch_then (qspecl_then [`bb.bb_instructions`,`su`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `chunk` strip_assume_tac) >>
      `tb.bb_instructions = FLAT (MAP chunk bb.bb_instructions)` by
        (qpat_assum `!k. FST _ = _` (qspec_then `LENGTH bb.bb_instructions` mp_tac) >> simp[NoAsms] >> metis_tac[pairTheory.FST]) >>
      `!q. MEM q bb.bb_instructions /\ (MEM q.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP] \/ pure_decode_opcode q.inst_opcode) ==> chunk q = [q]` by
        (qx_gen_tac `inst` >> disch_then (map_every assume_tac o CONJUNCTS) >>
         qpat_assum `!i. MEM i bb.bb_instructions ==> ?es. _` (qspec_then `inst` mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
         `apply es inst = ([inst],es)` by (simp[Abbr `apply`] >> irule mm_zero_window_retains >>
           conj_tac >- fs[is_zero_store_def,decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def] >>
           qexistsl_tac [`bb`,`dfg`] >> fs[is_calldatasize_copy_def,decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def]) >> metis_tac[pairTheory.FST]) >>
      `!inst. MEM inst bb.bb_instructions ==> chunk inst <> []` by
        (gen_tac >> strip_tac >> qpat_assum `!i. MEM i bb.bb_instructions ==> ?es. _` (qspec_then `inst` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
         Cases_on `apply es inst` >> gvs[Abbr `apply`] >> qpat_x_assum `apply_memzero_inst_supply _ _ _ _ = _` mp_tac >> rw[apply_memzero_inst_supply_def,AllCaseEqs()] >>
         qpat_assum `_ = chunk inst` (SUBST1_TAC o SYM) >> simp[]) >>
      `!inst j v. MEM inst bb.bb_instructions /\ MEM j (chunk inst) /\ MEM v su.irs_used_vars /\ MEM v j.inst_outputs ==> MEM v inst.inst_outputs` by
        (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> qpat_assum `!i. MEM i bb.bb_instructions ==> ?es. _` (qspec_then `inst` mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
         Cases_on `apply es inst` >> gvs[Abbr `apply`] >>
         drule mmLocalStructureProofsTheory.mm_local_memzero_old_output_var >>
         metis_tac[]) >>
      irule mm_visit_decode_chunks >> qexistsl_tac [`bb`,`chunk`,`f`,`su.irs_used_vars`,`s`,`tb`] >> asm_rewrite_tac[] >> metis_tac[MEM]) >>
  `index < LENGTH f.fn_blocks /\ bb = EL index f.fn_blocks` by simp[EL_LUPDATE,LUPDATE_LENGTH] >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) tb.bb_instructions)` by metis_tac[mmSupplySsaProofsTheory.transform_block_mode_supply_ids] >>
  drule_all mm_visit_mode_chunks >> strip_tac >>
  `lookup_block t.vs_current_bb f'.fn_blocks = SOME tb` by metis_tac[] >>
  irule mm_visit_decode_chunks >> qexistsl_tac [`bb`,`chunk`,`f`,`su.irs_used_vars`,`s`,`tb`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality mm_visit_revert_opcode:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ in_revert_forward f s ==>
  i.inst_opcode IN {RETURNDATACOPY; REVERT}
Proof
  simp[contextCodegenRelTheory.in_revert_forward_def,
       contextCodegenRelTheory.revert_forward_at_def,
       contextCodegenRelTheory.revert_forward_pair_def] >> strip_tac >> gvs[]
QED

(* Statement only: nothing reads toward a run at a revert-forward visit. *)
Theorem mm_revert_forward_shift:
  fn_inst_wf f /\ wf_function f /\ wf_ssa f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  ir_supply_covers_fn su f /\
  ((?index. index < LENGTH f.fn_blocks /\ bb = EL index f.fn_blocks /\
      f' = f with fn_blocks := LUPDATE tb index f.fn_blocks /\
      dfg = dfg_build_function f /\
      transform_block_memzero_supply dfg su bb = (tb,su')) \/
   (?fn0 supply index k mode.
      index < LENGTH fn0.fn_blocks /\ k < 4 /\
      mm_local_prefix fn0 supply index k = (bb,su) /\
      f = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
      f' = fn0 with fn_blocks := LUPDATE tb index fn0.fn_blocks /\
      dfg = mm_local_prefix_dfg fn0 supply index k /\
      mm_dfg_matches dfg (fn_insts f) /\
      EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\
      transform_block_mode_supply dfg mode su bb = (tb,su'))) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) bb.bb_instructions /\
  t.vs_current_bb = s.vs_current_bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME i /\
  in_revert_forward f s ==>
  in_revert_forward f' t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `i.inst_opcode IN {RETURNDATACOPY; REVERT}` by metis_tac[mm_visit_revert_opcode] >>
  `MEM bb f.fn_blocks /\ s.vs_current_bb = bb.bb_label /\
   t.vs_current_bb = bb.bb_label` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,venomExecProofsTheory.lookup_block_label] >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
    metis_tac[venomWfTheory.wf_function_def,mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  `EVERY (mmLocalStructureProofs$mm_local_inst_covered su) bb.bb_instructions` by
    fs[mmLocalStructureProofsTheory.mm_local_supply_coverage] >>
  `EVERY (\j. j.inst_id < su.irs_next_inst) bb.bb_instructions` by
    fs[EVERY_MEM,mmLocalStructureProofsTheory.mm_local_inst_covered_def] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ t.vs_inst_idx < LENGTH tb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx tb.bb_instructions = i` by
    fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  qpat_x_assum `(?index. _) \/ (?fn0. _)` strip_assume_tac
  >- (drule_all mmSupplySsaProofsTheory.transform_block_memzero_supply_ids >> strip_tac >>
      Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
      rename1 `memzero_group_edits _ = (ns,rs)` >>
      qabbrev_tac `apply = apply_memzero_inst_supply ns rs` >>
      Cases_on `mm_flat_map_supply apply su bb.bb_instructions` >>
      `mm_flat_map_supply apply su bb.bb_instructions = (tb.bb_instructions,su') /\
       tb.bb_label = bb.bb_label` by
        (fs[transform_block_memzero_supply_def,Abbr `apply`] >>
         qpat_assum `_ with bb_instructions := _ = tb` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[]) >>
      `!r. apply r i = ([i],r)` by
        (simp[Abbr `apply`] >> gen_tac >> irule mm_zero_window_retains >>
         conj_tac >- fs[is_zero_store_def] >>
         qexistsl_tac [`bb`,`dfg`] >> fs[is_calldatasize_copy_def]) >>
      `ALL_DISTINCT bb.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
      mp_tac (Q.INST [`R` |-> `\a b. T`,`f` |-> `apply`] (INST_TYPE [alpha |-> ``:ir_supply``, beta |-> ``:instruction``,
             gamma |-> ``:instruction``] mm_zero_window_threaded_chunks)) >> simp[NoAsms] >>
      disch_then (qspecl_then [`bb.bb_instructions`,`su`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `chunk` strip_assume_tac) >>
      `FST (mm_flat_map_supply apply su bb.bb_instructions) = FLAT (MAP chunk bb.bb_instructions)` by
        (qpat_assum `!k. FST (mm_flat_map_supply _ _ (TAKE k _)) = _`
           (qspec_then `LENGTH bb.bb_instructions` mp_tac) >> simp[NoAsms] >>
         metis_tac[pairTheory.FST]) >>
      `chunk i = [i]` by metis_tac[pairTheory.FST] >>
      `t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE s.vs_inst_idx bb.bb_instructions)))` by
        (irule mm_visit_chunk_position >> simp[] >> metis_tac[pairTheory.FST]) >>
      Cases_on `mm_flat_map_supply apply su (TAKE s.vs_inst_idx bb.bb_instructions)` >>
      PURE_REWRITE_TAC [ASSUME ``f' = (f:ir_function) with fn_blocks := LUPDATE tb index f.fn_blocks``] >>
      irule mm_zero_window_revert_forward >>
      rename1 `mm_flat_map_supply apply su (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,es)` >>
      conj_tac >- fs[venomWfTheory.wf_function_def,venomInstTheory.fn_labels_def] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      `pre = FLAT (MAP chunk (TAKE s.vs_inst_idx bb.bb_instructions))` by
        (qpat_assum `!k. FST (mm_flat_map_supply _ _ (TAKE k _)) = _`
          (qspec_then `s.vs_inst_idx` mp_tac) >>
         qpat_assum `mm_flat_map_supply apply su (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,es)`
           (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
      qexistsl_tac [`bb`,`dfg`,`es`,`apply`,`s.vs_inst_idx`,`ns`,`pre`,`rs`,`s`,`su`,`su'`] >>
      fs[venomWfTheory.wf_function_def,venomInstTheory.fn_labels_def,Abbr `apply`,venomWfTheory.fn_inst_wf_def,EVERY_MEM,
         mmLocalStructureProofsTheory.mm_local_inst_covered_def,
         irSupplyTheory.inst_ir_vars_def,venomFnScheduleRunnerTheory.list_subset_def,venomInstTheory.operand_var_in_inst_uses] >>
      metis_tac[EL_MEM,venomInstTheory.operand_var_in_inst_uses]) >>
  `index < LENGTH f.fn_blocks /\ bb = EL index f.fn_blocks /\
   f' = f with fn_blocks := LUPDATE tb index f.fn_blocks` by
    (`LUPDATE tb index (LUPDATE bb index fn0.fn_blocks) = LUPDATE tb index fn0.fn_blocks` by
       simp[LIST_EQ_REWRITE,EL_LUPDATE,LUPDATE_LENGTH] >>
     simp[EL_LUPDATE,LUPDATE_LENGTH]) >>
  POP_ASSUM_LIST (map_every ASSUME_TAC o filter (not o free_in ``fn0:ir_function`` o concl)) >>
  `f with fn_blocks := LUPDATE bb index f.fn_blocks = f` by
    (`LUPDATE bb index f.fn_blocks = f.fn_blocks` by metis_tac[LUPDATE_SAME] >>
     simp[NoAsms, ASSUME ``LUPDATE bb index f.fn_blocks = f.fn_blocks``]) >>
  `mm_local_prefix f su index 0 = (bb,su)` by (simp[NoAsms,mmLocalPrefixTheory.mm_local_prefix_zero] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) tb.bb_instructions)` by
    metis_tac[mmSupplySsaProofsTheory.transform_block_mode_supply_ids] >>
  qabbrev_tac `gs = (scan_block dfg mode bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups bb.bb_instructions gs` >>
  mp_tac (Q.INST [`fn0` |-> `f`,`supply` |-> `su`,`k` |-> `0`,`sk` |-> `su`,
    `phase_dfg` |-> `dfg`,`is` |-> `bb.bb_instructions`,`cc` |-> `tb`,`sk'` |-> `su'`,
    `deleted` |-> `{v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
                ~(?q. MEM q tb.bb_instructions /\ MEM v q.inst_outputs)}`,
    `excluded` |-> `{v | ~MEM v su.irs_used_vars \/ v IN {v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
                ~(?q. MEM q tb.bb_instructions /\ MEM v q.inst_outputs)}}`]
     mmLocalMem2MemProofsTheory.mm_local_copy_execution_chunks) >>
  impl_tac >- simp[Abbr `gs`,Abbr `rs`] >>
  disch_then (qx_choosel_then [`ns`,`chunk`] strip_assume_tac) >>
  `chunk i = [i]` by
    (irule mmLocalSafeExecutionProofsTheory.mm_local_copy_chunk_other_opcode >>
     conj_tac >- fs[] >>
     qexistsl_tac [`bb`,`f`,`gs`,`index`,`0`,`mode`,`ns`,`dfg`,`rs`,`su`,`su`] >>
     simp[Abbr `gs`,Abbr `rs`] >> Cases_on `mode` >>
     fs[mode_copy_opcode_def,mode_load_opcode_def]) >>
  `t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE s.vs_inst_idx bb.bb_instructions)))` by
    (irule mm_visit_chunk_position >> simp[] >> metis_tac[]) >>
  PURE_REWRITE_TAC [ASSUME ``f' = (f:ir_function) with fn_blocks := LUPDATE tb index f.fn_blocks``] >>
  irule mmLocalSafeExecutionProofsTheory.mm_local_prefix_in_revert_forward >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`bb`,`chunk`,`gs`,`0`,`mode`,`s.vs_inst_idx`,`ns`,`dfg`,
    `FLAT (MAP chunk (TAKE s.vs_inst_idx bb.bb_instructions))`,`rs`,`s`,`su`,`su'`,`su`] >>
  simp[Abbr `gs`,Abbr `rs`]
QED

(* At a non-variable memory offset the pair's memory obligation is empty.
   The allocation and provenance obligations are independent of the cursor. *)
Triviality mm_kept_no_var_access_pair:
  dyn_alloc_site i t = dyn_alloc_site i s /\
  set i.inst_outputs SUBSET kept /\
  (!x. MEM (Var x) i.inst_operands ==> x IN kept) /\
  (!ops v. mem_write_ops i = SOME ops \/ mem_read_ops i = SOME ops ==>
    ops.iao_ofst <> Var v) ==>
  visit_pair_ok (dyn_kept kept) (e',g,i,t) (e,f,i,s)
Proof
  strip_tac >>
  `visit_pair_ok (dyn_kept kept) (e',g,i,t) (e',g,i,t)` by
    (irule dyn_kept_visit_pair >> simp[]) >>
  `!R. gen_step i t R = gen_step i s R` by simp[gen_step_def] >>
  fs[visit_pair_ok_def] >> rpt strip_tac >> metis_tac[]
QED

(* The common retained visit at a projected cut. The held-window
   implications are supplied by the existing shift theorems. *)
Triviality mm_kept_cut_visit_pair:
  MEM i (fn_insts f) /\ MEM i (fn_insts g) /\
  mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
  (!v. v IN mm_kept f g ==> lookup_var v s = lookup_var v t) /\
  (decode_read_at f i s ==> decode_read_at g i t) /\
  (in_revert_forward f s ==> in_revert_forward g t) ==>
  visit_pair_ok (dyn_kept (mm_kept f g)) (e',g,i,t) (e,f,i,s) /\
  (visit_stutter_ok (e,f,i,s) ==> visit_stutter_ok (e',g,i,t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v. MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs ==> v IN mm_kept f g` by
    (simp[] >> metis_tac[irSupplyTheory.fn_ir_vars_member,venomFnInstsProofsTheory.fn_insts_mem_block,
      venomInstTheory.operand_var_in_inst_uses]) >>
  `s.vs_fmp = t.vs_fmp /\ s.vs_call_entry_fmp = t.vs_call_entry_fmp /\ s.vs_labels = t.vs_labels` by
    fs[mmLocalMem2MemProofsTheory.mm_local_nonmemory_frame_def,stateFrameTheory.state_frame_def,
      venomStateTheory.venom_state_component_equality] >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (Cases >> simp[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  `dyn_alloc_site i t = dyn_alloc_site i s` by
    (Cases_on `i.inst_opcode = BUMP` >> Cases_on `i.inst_opcode = DALLOCA` >>
     fs[dyn_alloc_site_def] >> namedCases_on `i.inst_operands` ["","a rest"] >> fs[] >>
     namedCases_on `rest` ["","b tail"] >> fs[] >> Cases_on `tail` >> fs[]) >>
  conj_tac >- (irule dyn_kept_visit_pair >>
    simp[o1ContractCfgNormTheory.supply_read_ranges_cong,o1ContractCfgNormTheory.supply_write_ranges_cong,
      pred_setTheory.SUBSET_DEF] >> fs[] >> metis_tac[]) >>
  simp[visit_stutter_ok_def]
QED

Triviality mm_phi_roots_prefix:
  !is. phis_roots prev E is = phis_roots prev E (TAKE (phi_prefix_length is) is)
Proof
  Induct >> rw[phis_roots_def,venomExecSemanticsTheory.phi_prefix_length_def]
QED

Triviality mm_kept_phi_roots_corr:
  !ps.
    EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN kept) ps /\
    env_corr (dyn_kept kept) G E' E ==>
    env_corr (dyn_kept kept) G (phis_roots prev E' ps) (phis_roots prev E ps)
Proof
  Induct >> simp[phis_roots_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_roots_def] >>
  `phi_root prev E h = OPTION_MAP G (phi_root prev E' h)` by
    (Cases_on `prev` >> simp[phi_root_def] >>
     Cases_on `resolve_phi x h.inst_operands` >> simp[] >>
     Cases_on `x'` >> fs[op_root_def,env_corr_def] >>
     metis_tac[phiDefsTheory.resolve_phi_in_operands,o2LatePhiElimTheory.phi_var_operands_member]) >>
  `env_corr (dyn_kept kept) G (phis_roots prev E' ps) (phis_roots prev E ps)` by metis_tac[] >>
  fs[env_corr_def,FLOOKUP_set_prov] >> rw[] >> simp[]
QED

Triviality mm_kept_visit_gap:
  lookup_block u.vs_current_bb f.fn_blocks = SOME cb /\
  lookup_block v.vs_current_bb g.fn_blocks = SOME tb /\
  u.vs_prev_bb = v.vs_prev_bb /\
  (u.vs_inst_idx = phi_prefix_length cb.bb_instructions <=>
   v.vs_inst_idx = phi_prefix_length tb.bb_instructions) /\
  TAKE (phi_prefix_length cb.bb_instructions) cb.bb_instructions =
    TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN kept)
    (TAKE (phi_prefix_length cb.bb_instructions) cb.bb_instructions) ==>
  visit_gap_ok (dyn_kept kept) [] (e',g,j,v) [] (e,f,i,u)
Proof
  simp[visit_gap_ok_def,visit_roots_def,block_entry_visit_def,entry_roots_def] >>
  strip_tac >> rpt strip_tac >>
  Cases_on `u.vs_inst_idx = phi_prefix_length cb.bb_instructions` >> fs[] >>
  once_rewrite_tac[mm_phi_roots_prefix] >>
  metis_tac[mm_kept_phi_roots_corr]
QED

Triviality mm_singleton_visit_map:
  visit_pair_ok V w' w /\ visit_gap_ok V [] w' [] w /\
  (visit_stutter_ok w ==> visit_stutter_ok w') ==>
  dyn_visit_map_V V R0' R0 [w] [w'] (K F) (K 0)
Proof
  strip_tac >> simp[dyn_visit_sim_roots_def,DECIDE ``!j:num. j < 1 <=> j = 0``] >>
  metis_tac[visit_pair_roots_of]
QED

(* Each fragment matches its source visit at its final index. *)
Triviality mm_visit_chunk_fold:
  !vs fragments R' R.
    LIST_REL (\w ws. ws <> [] /\
      ?St. ~St (LENGTH ws - 1) /\
         !E' E. dyn_visit_map_V V E' E [w] ws St (K 0)) vs fragments ==>
    ?St m. dyn_visit_map_V V R' R vs (FLAT fragments) St m /\
      (vs <> [] ==> FLAT fragments <> [] /\ ~St (LENGTH (FLAT fragments) - 1) /\
        m (LENGTH (FLAT fragments) - 1) = LENGTH vs - 1)
Proof
  Induct >> Cases_on `fragments` >> simp[] >> rpt strip_tac
  >- (qexistsl_tac [`K F`,`K 0`] >> simp[dyn_visit_sim_roots_def]) >>
  rename1 `LIST_REL _ vs fragments` >>
  rename1 `h <> []` >> rename1 `visit_stutter_ok w` >>
  qpat_assum `!fragments R' R. _ ==> _`
    (qspecl_then [`fragments`,`FOLDL visit_step R' h`,`visit_step R w`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `dyn_visit_sim_roots V _ _ St2 m2 vs (FLAT fragments)` >>
  rename1 `~St1 (LENGTH h - 1)` >>
  qexistsl_tac [`\j. if j < LENGTH h then St1 j else St2 (j - LENGTH h)`,
    `\j. if j < LENGTH h then 0 else SUC (m2 (j - LENGTH h))`] >>
  conj_tac
  >- (mp_tac (Q.INST [`us` |-> `[w]`,`xs` |-> `h`,`vs` |-> `vs`,`ys` |-> `FLAT fragments`,
       `V` |-> `V`,`R0'` |-> `R'`,`R0` |-> `R`,`St1` |-> `St1`,`St2` |-> `St2`,`m` |-> `K 0`,`n` |-> `m2`] dyn_visit_map_V_append) >>
      simp[NoAsms,ADD1] >> impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  Cases_on `vs = []` >> fs[]
  >- (`0 < LENGTH h` by (Cases_on `h` >> fs[]) >> simp[] >> decide_tac) >>
  `0 < LENGTH vs` by (Cases_on `vs` >> fs[]) >>
  `0 < LENGTH (FLAT fragments)` by (Cases_on `FLAT fragments` >> fs[]) >>
  `~(LENGTH h + LENGTH (FLAT fragments) - 1 < LENGTH h) /\
   LENGTH h + LENGTH (FLAT fragments) - 1 - LENGTH h = LENGTH (FLAT fragments) - 1` by decide_tac >>
  simp[] >> decide_tac
QED

(* The block fold carries the same generation numbers and sites because
   only a matched visit can allocate, and each chunk ends at its match. *)
Triviality mm_visit_roots_frame:
  (visit_roots R w).re_counts = R.re_counts /\
  (visit_roots R w).re_sites = R.re_sites
Proof
  PairCases_on `w` >> rw[visit_roots_def,entry_roots_def] >>
  Cases_on `lookup_block w5.vs_current_bb w3.fn_blocks` >> simp[]
QED

Triviality mm_noalloc_fold_frame:
  !ws R. EVERY (\w. case w of (e,f,i,s) => dyn_alloc_site i s = NONE) ws ==>
  (FOLDL visit_step R ws).re_counts = R.re_counts /\
  (FOLDL visit_step R ws).re_sites = R.re_sites
Proof
  Induct >> simp[] >> rpt strip_tac >>
  PairCases_on `h` >> fs[] >>
  simp[visit_step_def,gen_step_def,mm_visit_roots_frame]
QED

Triviality mm_visit_fragment_roots:
  ws <> [] /\ ~St (LENGTH ws - 1) /\
  dyn_visit_sim_roots V R' R St (K 0) [w] ws /\
  R'.re_counts = R.re_counts /\ R'.re_sites = R.re_sites /\
  env_corr V I R'.re_vars R.re_vars ==>
  (FOLDL visit_step R' ws).re_counts = (visit_step R w).re_counts /\
  (FOLDL visit_step R' ws).re_sites = (visit_step R w).re_sites /\
  env_corr V I (FOLDL visit_step R' ws).re_vars (visit_step R w).re_vars
Proof
  strip_tac >> qabbrev_tac `j = LENGTH ws - 1` >>
  `j < LENGTH ws /\ SUC j = LENGTH ws` by (Cases_on `ws` >> fs[Abbr `j`]) >>
  qpat_assum `dyn_visit_sim_roots _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE[dyn_visit_sim_roots_def]) >>
  `~St j` by metis_tac[markerTheory.Abbrev_def] >>
  `!k. k < j ==> St k` by
    (rpt strip_tac >> CCONTR_TAC >>
     qpat_assum `!i j'. i < j' /\ j' < LENGTH ws /\ ~St i /\ ~St j' ==> K 0 i < K 0 j'`
       (qspecl_then [`k`,`j`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[NoAsms,combinTheory.K_DEF]) >>
  `EVERY (\w. case w of (e,f,i,s) => dyn_alloc_site i s = NONE) (TAKE j ws)` by
    (simp[EVERY_EL,LENGTH_TAKE,EL_TAKE] >> qx_gen_tac `k` >> strip_tac >>
     `k < LENGTH ws` by decide_tac >>
     `visit_stutter_ok (EL k ws) \/ dyn_stutter_weak R' St ws k` by metis_tac[] >>
     qabbrev_tac `x = EL k ws` >> PairCases_on `x` >>
     fs[visit_stutter_ok_def,dyn_stutter_weak_def]) >>
  `ws = TAKE j ws ++ [EL j ws]` by
    (`TAKE (SUC j) ws = SNOC (EL j ws) (TAKE j ws)` by
       (irule rich_listTheory.TAKE_SUC_BY_TAKE >> decide_tac) >>
     qpat_x_assum `TAKE (SUC j) ws = _` mp_tac >>
     qpat_assum `SUC j = LENGTH ws` (fn th => pure_rewrite_tac[th]) >>
     simp[NoAsms,rich_listTheory.SNOC_APPEND]) >>
  qabbrev_tac `A' = visit_roots (FOLDL visit_step R' (TAKE j ws)) (EL j ws)` >>
  qabbrev_tac `A = visit_roots R w` >>
  `A'.re_counts = A.re_counts /\ A'.re_sites = A.re_sites` by
    metis_tac[mm_visit_roots_frame,mm_noalloc_fold_frame] >>
  `env_corr V I A'.re_vars A.re_vars` by
    (qpat_assum `!j. j < LENGTH ws /\ ~St j /\ _ ==> visit_gap_ok _ _ _ _ _`
      (qspec_then `j` mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[NoAsms,visit_gap_ok_def,combinTheory.K_DEF] >>
     disch_then (qspecl_then [`I`,`R'`,`R`] mp_tac) >>
     simp[NoAsms,Abbr `A`,Abbr `A'`] >> metis_tac[]) >>
  `visit_pair_roots_ok V A' A (EL j ws) w` by
    (qpat_assum `!j. j < LENGTH ws /\ ~St j ==> visit_pair_roots_ok _ _ _ _ _`
       (qspec_then `j` mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     simp[NoAsms,combinTheory.K_DEF,Abbr `A`,Abbr `A'`]) >>
  `FOLDL visit_step R' ws = visit_step (FOLDL visit_step R' (TAKE j ws)) (EL j ws)` by
    (qpat_assum `ws = TAKE j ws ++ [EL j ws]` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >> simp[rich_listTheory.FOLDL_APPEND]) >>
  qpat_x_assum `FOLDL visit_step R' ws = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_x_assum `ws = TAKE j ws ++ [EL j ws]` (K ALL_TAC) >>
  qabbrev_tac `v = EL j ws` >> PairCases_on `v` >> PairCases_on `w` >>
  simp[NoAsms,visit_step_def] >>
  qpat_assum `Abbrev (A' = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (A = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum `visit_pair_roots_ok V A' A _ _` mp_tac >>
  simp[visit_pair_roots_ok_def] >> strip_tac >>
  Cases_on `dyn_alloc_site w4 w5` >> fs[gen_step_def] >>
  qpat_assum `!G R1' R1. env_corr V G R1'.re_vars R1.re_vars /\ _ ==> _`
    (qspecl_then [`I`,`A'`,`A`] mp_tac) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> asm_simp_tac bool_ss [combinTheory.I_THM]) >>
  qpat_assum `dyn_alloc_site v4 v5 = SOME x`
    (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `v4.inst_id = w4.inst_id` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `A'.re_counts = A.re_counts` (fn th => pure_rewrite_tac[th]) >>
  simp[NoAsms]
QED

Triviality mm_visit_chunks_roots:
  !vs fragments R' R.
    LIST_REL (\w ws. ws <> [] /\
      ?St. ~St (LENGTH ws - 1) /\
         !E' E. dyn_visit_map_V V E' E [w] ws St (K 0)) vs fragments /\
    R'.re_counts = R.re_counts /\ R'.re_sites = R.re_sites /\
    env_corr V I R'.re_vars R.re_vars ==>
    (FOLDL visit_step R' (FLAT fragments)).re_counts = (FOLDL visit_step R vs).re_counts /\
    (FOLDL visit_step R' (FLAT fragments)).re_sites = (FOLDL visit_step R vs).re_sites /\
    env_corr V I (FOLDL visit_step R' (FLAT fragments)).re_vars (FOLDL visit_step R vs).re_vars
Proof
  Induct >> Cases_on `fragments` >> simp[rich_listTheory.FOLDL_APPEND] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!fragments R' R. _ ==> _`
    (qspecl_then [`t`,`FOLDL visit_step R' h`,`visit_step R h'`] mp_tac) >>
  impl_tac
  >- (conj_tac >- (fs[markerTheory.Abbrev_def] >> first_assum ACCEPT_TAC) >>
      irule mm_visit_fragment_roots >> asm_rewrite_tac[] >>
      qexists_tac `St` >> simp[] >>
      qpat_assum `!E' E. dyn_visit_sim_roots _ _ _ _ _ _ _ /\ _`
        (qspecl_then [`R'`,`R`] (ACCEPT_TAC o CONJUNCT1))) >>
  simp[]
QED

Triviality mm_mode_kept_mask:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  transform_block_mode_supply phase_dfg mode sk bb = (cc,t) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE cc index fn0.fn_blocks /\
  deleted = {v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
                 ~(?q. MEM q cc.bb_instructions /\ MEM v q.inst_outputs)} ==>
  !v. v IN mm_kept fn fn' ==> MEM v sk.irs_used_vars /\ v NOTIN deleted
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn sk fn` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  drule_all mmLocalReplayProofsTheory.mm_local_mode_demands_exclude_deleted >> strip_tac >>
  simp[NoAsms] >> gen_tac >> strip_tac >> conj_tac
  >- fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >>
  spose_not_then assume_tac >>
  `(?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
   (!q. MEM q cc.bb_instructions ==> ~MEM v q.inst_outputs)` by
    (qpat_assum `v IN deleted` mp_tac >> qpat_assum `deleted = _` (fn th => PURE_REWRITE_TAC[th,pred_setTheory.GSPECIFICATION]) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `MEM v (fn_ir_vars fn')` (mp_tac o REWRITE_RULE[irSupplyTheory.fn_ir_vars_member]) >>
  disch_then (qx_choose_then `b` (qx_choose_then `inst` (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `MEM b fn'.fn_blocks` (mp_tac o REWRITE_RULE[MEM_EL]) >>
  disch_then (qx_choose_then `j` (map_every assume_tac o CONJUNCTS)) >>
  `j < LENGTH fn0.fn_blocks` by (qpat_assum `fn' = _` (fn th => fs[th,LUPDATE_LENGTH])) >>
  Cases_on `j = index`
  >- (qpat_assum `fn' = _` (fn th => fs[th,EL_LUPDATE]) >> fs[] >> metis_tac[]) >>
  `b = EL j fn0.fn_blocks /\ b = EL j fn.fn_blocks` by
    (qpat_assum `fn' = _` (fn th => fs[th,EL_LUPDATE]) >> qpat_assum `fn = _` (fn th => fs[th,EL_LUPDATE])) >>
  `LENGTH fn.fn_blocks = LENGTH fn0.fn_blocks /\ bb = EL index fn.fn_blocks` by
    (qpat_assum `fn = _` (fn th => simp[th,EL_LUPDATE,LUPDATE_LENGTH])) >>
  `MEM b fn0.fn_blocks /\ MEM b fn.fn_blocks /\ MEM bb fn.fn_blocks` by metis_tac[EL_MEM] >>
  `ALL_DISTINCT fn0.fn_blocks /\ ALL_DISTINCT fn.fn_blocks` by
    metis_tac[venomWfTheory.wf_function_def,venomInstTheory.fn_labels_def,ALL_DISTINCT_MAP] >>
  `b <> bb /\ b <> EL index fn0.fn_blocks` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  `MEM inst (fn_insts fn0) /\ ~MEM inst (EL index fn0.fn_blocks).bb_instructions` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,venomWfPropsTheory.wf_function_instruction_block,EL_MEM] >>
  `MEM v inst.inst_outputs` by metis_tac[] >>
  `ssa_form fn` by fs[venomWfTheory.wf_ssa_def] >>
  metis_tac[venomWfPropsTheory.ssa_form_output_unique,venomWfPropsTheory.wf_function_instruction_block]
QED

(* Pointwise replay of the unchanged block, before map assembly. *)
Triviality mm_same_block_visit_replay:
  (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) ==>
  !n s t. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\ state_equiv excluded s t /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME bb ==>
    LIST_REL (\(e,fn,i,u) (e',gn,j,v).
      fn = f /\ gn = g /\ i = j /\ MEM i bb.bb_instructions /\
      lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
      lookup_block v.vs_current_bb g.fn_blocks = SOME bb /\
      state_equiv excluded u v)
      (frame_visits [] (trace_block [] d fuel ctx f bb s))
      (frame_visits [] (trace_block [] d' fuel ctx g bb t))
Proof
  strip_tac >> completeInduct_on `n` >>
  rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[stateEquivTheory.state_equiv_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (`get_instruction bb t.vs_inst_idx = NONE` by metis_tac[] >>
      PURE_ONCE_REWRITE_TAC[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >> asm_rewrite_tac[] >> simp[frame_visits_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `get_instruction bb t.vs_inst_idx = SOME i` by metis_tac[] >>
  `MEM i bb.bb_instructions` by (fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i`
    (fn th => PURE_REWRITE_TAC[MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  qpat_assum `get_instruction bb t.vs_inst_idx = SOME i`
    (fn th => PURE_REWRITE_TAC[MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  simp[] >>
  `result_equiv excluded (step_inst fuel ctx i s) (step_inst fuel ctx i t)` by
    (irule execEquivProofsTheory.step_inst_result_equiv_full >> metis_tac[]) >>
  Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx i t` >>
  gvs[stateEquivTheory.result_equiv_def] >> rename1 `step_inst fuel ctx i s = OK u` >>
  rename1 `step_inst fuel ctx i t = OK v` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  first_x_assum (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  (impl_tac >- (gvs[venomInstTheory.get_instruction_def,AllCaseEqs()] >> decide_tac)) >>
  disch_then (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
                          `v with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> disch_then irule >> simp[] >>
  fs[stateEquivTheory.state_equiv_def,stateEquivTheory.execution_equiv_def,stateFrameTheory.execution_frame_def,venomStateTheory.lookup_var_def]
QED

Triviality mm_same_block_kept_pairs:
  state_equiv (COMPL (mm_kept f g)) s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bb ==>
  LIST_REL (\w v. visit_pair_ok (dyn_kept (mm_kept f g)) w v /\
    visit_gap_ok (dyn_kept (mm_kept f g)) [] w [] v /\
    (visit_stutter_ok v ==> visit_stutter_ok w))
    (frame_visits [] (trace_block [] d' fuel ctx g bb t))
    (frame_visits [] (trace_block [] d fuel ctx f bb s))
Proof
  strip_tac >>
  `MEM bb f.fn_blocks /\ MEM bb g.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `!i v. MEM i bb.bb_instructions /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
     v IN mm_kept f g` by
    (simp[] >> metis_tac[irSupplyTheory.fn_ir_vars_member,venomInstTheory.operand_var_in_inst_uses]) >>
  qabbrev_tac `vs = frame_visits [] (trace_block [] d fuel ctx f bb s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_block [] d' fuel ctx g bb t)` >>
  `LIST_REL (\(e,fn,i,u) (e',gn,j,v).
      fn = f /\ gn = g /\ i = j /\ MEM i bb.bb_instructions /\
      lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
      lookup_block v.vs_current_bb g.fn_blocks = SOME bb /\
      state_equiv (COMPL (mm_kept f g)) u v) vs ws` by
    (simp[Abbr `vs`,Abbr `ws`] >> irule mm_same_block_visit_replay >> fs[] >> metis_tac[]) >>
  `LIST_REL (\w v. visit_pair_ok (dyn_kept (mm_kept f g)) w v /\
    visit_gap_ok (dyn_kept (mm_kept f g)) [] w [] v /\
    (visit_stutter_ok v ==> visit_stutter_ok w)) ws vs` by
    (fs[LIST_REL_EL_EQN] >> rpt gen_tac >> strip_tac >>
     qpat_assum `!n. n < LENGTH vs ==> _` (qspec_then `n` mp_tac) >> impl_tac >- decide_tac >>
     qabbrev_tac `a = EL n vs` >> qabbrev_tac `b = EL n ws` >>
     PairCases_on `a` >> PairCases_on `b` >> simp[] >> strip_tac >> gvs[] >>
     `!op. MEM op a4.inst_operands ==> eval_operand op a5 = eval_operand op b5` by
       (Cases >> fs[stateEquivTheory.state_equiv_def,stateEquivTheory.execution_equiv_def,venomStateTheory.eval_operand_def] >> metis_tac[]) >>
     `a5.vs_fmp = b5.vs_fmp /\ a5.vs_call_entry_fmp = b5.vs_call_entry_fmp /\
      a5.vs_prev_bb = b5.vs_prev_bb /\ a5.vs_inst_idx = b5.vs_inst_idx` by
       fs[stateEquivTheory.state_equiv_def,stateEquivTheory.execution_equiv_def,stateFrameTheory.execution_frame_def] >>
     `dyn_alloc_site a4 a5 = dyn_alloc_site a4 b5` by
       (Cases_on `a4.inst_opcode = BUMP` >> Cases_on `a4.inst_opcode = DALLOCA` >>
        fs[dyn_alloc_site_def] >>
        namedCases_on `a4.inst_operands` ["","a rest"] >> fs[] >>
        namedCases_on `rest` ["","b tail"] >> fs[] >> Cases_on `tail` >> fs[]) >>
     conj_tac
     >- (irule (SRULE [] (Q.INST [`kept` |-> `mm_kept a3 b3`] dyn_kept_visit_pair)) >> simp[o1ContractCfgNormTheory.supply_read_ranges_cong,
           o1ContractCfgNormTheory.supply_write_ranges_cong] >>
         drule_all mm_unchanged_block_shifts >> simp[pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
     conj_tac
     >- (irule (SRULE [] (Q.INST [`kept` |-> `mm_kept a3 b3`] mm_kept_visit_gap)) >> simp[EVERY_MEM] >> metis_tac[rich_listTheory.MEM_TAKE]) >>
     simp[visit_stutter_ok_def]) >>
  fs[Abbr `vs`,Abbr `ws`]
QED

Triviality mm_same_block_kept_map:
  state_equiv (COMPL (mm_kept f g)) s t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bb ==>
  dyn_visit_map_V (dyn_kept (mm_kept f g)) R' R
    (frame_visits [] (trace_block [] d fuel ctx f bb s))
    (frame_visits [] (trace_block [] d' fuel ctx g bb t)) (K F) I
Proof
  strip_tac >>
  qabbrev_tac `vs = frame_visits [] (trace_block [] d fuel ctx f bb s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_block [] d' fuel ctx g bb t)` >>
  `LIST_REL (\w v. visit_pair_ok (dyn_kept (mm_kept f g)) w v /\
    visit_gap_ok (dyn_kept (mm_kept f g)) [] w [] v /\
    (visit_stutter_ok v ==> visit_stutter_ok w)) ws vs` by
    (simp[Abbr `vs`,Abbr `ws`] >> irule (SRULE [] mm_same_block_kept_pairs) >> simp[]) >>
  `dyn_visit_sim (dyn_kept (mm_kept f g)) (K F) I vs ws` by
    (irule dyn_visit_sim_no_stutter >> fs[LIST_REL_EL_EQN]) >>
  conj_tac >- metis_tac[dyn_visit_sim_roots_of] >>
  fs[LIST_REL_EL_EQN] >> rw[] >> metis_tac[]
QED


Triviality mm_identity_pairs_roots:
  !ws vs R' R.
    LIST_REL (\w v. visit_pair_ok V w v /\ visit_gap_ok V [] w [] v /\
      (visit_stutter_ok v ==> visit_stutter_ok w)) ws vs /\
    R'.re_counts = R.re_counts /\ R'.re_sites = R.re_sites /\
    env_corr V I R'.re_vars R.re_vars ==>
    (FOLDL visit_step R' ws).re_counts = (FOLDL visit_step R vs).re_counts /\
    (FOLDL visit_step R' ws).re_sites = (FOLDL visit_step R vs).re_sites /\
    env_corr V I (FOLDL visit_step R' ws).re_vars (FOLDL visit_step R vs).re_vars
Proof
  Induct >> Cases_on `vs` >> simp[] >> rpt gen_tac >> strip_tac >>
  `dyn_visit_map_V V R' R [h] [h'] (K F) (K 0)` by
    (irule mm_singleton_visit_map >> simp[]) >>
  qpat_assum `!vs R' R. _ ==> _`
    (qspecl_then [`t`,`visit_step R' h'`,`visit_step R h`] mp_tac) >>
  impl_tac >- (simp[] >> mp_tac (Q.INST [`ws` |-> `[h']`,`w` |-> `h`,
    `St` |-> `K F`,`R'` |-> `R'`,`R` |-> `R`] mm_visit_fragment_roots) >> simp[]) >>
  simp[]
QED

(* The block-entry relation the fold carries for one phase: roots agree on
   kept variables with the same generations, states agree off the
   non-kept variables, and the calldata stays addressable. *)
Overload mm_phase_rel[local] = ``\K (R0':root_env) (R0:root_env) u v.
  R0'.re_counts = R0.re_counts /\ R0'.re_sites = R0.re_sites /\
  env_corr (dyn_kept K) I R0'.re_vars R0.re_vars /\
  state_equiv (COMPL K) u v /\
  LENGTH u.vs_call_ctx.cc_calldata < dimword (:256)``

Overload zero_cds_inv[local] = ``\(cd:word8 list) (C:venom_context) f (i:instruction) t.
  t.vs_call_ctx.cc_calldata = cd /\
  (fn_inst_wf f /\ ssa_form f ==>
    !v producer w.
      dfg_get_def (dfg_build_function f) v = SOME producer /\
      producer.inst_opcode = CALLDATASIZE /\ lookup_var v t = SOME w ==>
      w = n2w (LENGTH cd))``

Overload zero_Q[local] = ``\ctx ((p,d,id),f,i,t):list_visit.
  p = [] ==>
  mm_mem_ok {} (2 * dimword (:256)) ctx f i t /\
  LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v t)) /\
  (fn_inst_wf f /\ ssa_form f ==>
    !v producer w.
      dfg_get_def (dfg_build_function f) v = SOME producer /\
      producer.inst_opcode = CALLDATASIZE /\ lookup_var v t = SOME w ==>
      w = n2w (LENGTH t.vs_call_ctx.cc_calldata))``

(* A: an entry assertion beside the existing phase relation. The two
   entry invariants give Q at every fuel; they are independent of depth. *)
Overload zero_source_entry[local] = ``\ctx fn s0 u.
  fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u /\
  fn_entry_inv (zero_cds_inv s0.vs_call_ctx.cc_calldata) ctx fn u``

Overload zero_phase_rel[local] = ``\ctx fn s0 K R0' R0 u v.
  mm_phase_rel K R0' R0 u v /\ zero_source_entry ctx fn s0 u``

Triviality zero_phase_rel_init:
  fn_entry_state fn s0 /\ LENGTH s0.vs_call_ctx.cc_calldata < dimword (:256) ==>
  zero_phase_rel ctx fn s0 kept empty_roots empty_roots s0 s0
Proof
  strip_tac >>
  simp[empty_roots_def,env_corr_def,finite_mapTheory.FLOOKUP_EMPTY,
       stateEquivProofsTheory.state_equiv_refl] >>
  conj_tac >- (simp[contextCodegenRelTheory.fn_entry_inv_def] >> rpt strip_tac >>
    irule (cj 1 o1PassLiftTheory.frame_reach_rules) >> simp[]) >>
  irule venomExecutionReplayPropsTheory.cds_entry >> fs[o1PassLiftTheory.fn_entry_state_def]
QED

Triviality zero_source_entry_Q:
  fn_entry_state fn s0 /\ wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  LENGTH s0.vs_call_ctx.cc_calldata < dimword (:256) /\
  zero_source_entry ctx fn s0 u ==>
  EVERY (zero_Q ctx) (trace_blocks [] d fuel ctx fn u)
Proof
  strip_tac >>
  `EVERY (\((p,d,id),f,i,t). p = [] ==> f = fn /\
     frame_reach ctx fn s0 i t /\ (wf_function fn ==> i.inst_opcode <> PHI))
    (trace_blocks [] d fuel ctx fn u)` by
    (irule o2TraceFrameReachTheory.trace_blocks_frame_reach >>
     fs[contextCodegenRelTheory.fn_entry_inv_def]) >>
  `EVERY (\((p,d,id),f,i,t). p = [] ==> f = fn /\ zero_cds_inv s0.vs_call_ctx.cc_calldata ctx fn i t)
    (trace_blocks [] d fuel ctx fn u)` by
    (mp_tac (Q.INST [`Inv` |-> `zero_cds_inv s0.vs_call_ctx.cc_calldata`]
      (cj 3 mmTraceProofsTheory.mm_trace_root_inv)) >>
     simp[venomExecutionReplayPropsTheory.cds_closed] >>
     disch_then (qspecl_then [`[]`,`d`,`fuel`,`ctx`,`fn`,`u`] mp_tac) >> simp[]) >>
  fs[EVERY_MEM,pairTheory.FORALL_PROD] >> rpt strip_tac >> gvs[]
  >- (simp[mmTraceProofsTheory.mm_mem_ok_def,mmTraceProofsTheory.mm_static_mem_ok_def,EVERY_MEM,pairTheory.FORALL_PROD] >>
      disj2_tac >> rpt strip_tac >>
      metis_tac[SRULE[EVERY_MEM,pairTheory.FORALL_PROD] unitMemInvTheory.inst_mem_ranges_word_ceiling])
  >- metis_tac[]
  >- metis_tac[venomWfPropsTheory.wf_ssa_defs_reach_uses,simplifyCfgAvailabilityTheory.scfg_frame_operand_defined]
  >> metis_tac[venomWfTheory.wf_ssa_def]
QED

Triviality mm_source_entry_step:
  fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  run_block fuel ctx bb u = OK u' /\ ~u'.vs_halted ==>
  fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u'
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`u`,`bb.bb_instructions`] venomExecSemanticsTheory.eval_phis_ok_or_error_defs) >>
  strip_tac >> fs[venomExecSemanticsTheory.run_block_def] >>
  rename1 `eval_phis u bb.bb_instructions = OK sp` >>
  qabbrev_tac `v = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `lookup_block v.vs_current_bb fn.fn_blocks = SOME bb` by
    (simp[Abbr`v`] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `enters_block fn u v` by (simp[contextCodegenRelTheory.enters_block_def,Abbr`v`] >> metis_tac[]) >>
  `!i. active_inst fn i v ==> frame_reach ctx fn s0 i v` by
    (qpat_x_assum `fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u`
       (mp_tac o REWRITE_RULE [contextCodegenRelTheory.fn_entry_inv_def]) >>
     simp[] >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  `?i t. frame_reach ctx fn s0 i t /\ is_terminator i.inst_opcode /\ step_inst fuel ctx i t = OK u'` by
    (mp_tac (Q.INST [`s0` |-> `s0`,`bb` |-> `bb`,`fn` |-> `fn`,`ctx` |-> `ctx`,`fuel` |-> `fuel`]
      o2TraceFrameReachTheory.trace_block_frame_reach) >>
     disch_then (qspecl_then [`LENGTH bb.bb_instructions - v.vs_inst_idx`,`v`] mp_tac) >>
     `v.vs_inst_idx = phi_prefix_length bb.bb_instructions` by simp[Abbr`v`] >>
     impl_tac >-
       (simp[] >> rpt strip_tac >> first_x_assum irule >>
        irule contextCodegenRelPropsTheory.lookup_instruction_active >> qexists_tac `bb` >> simp[]) >>
     metis_tac[]) >>
  simp[contextCodegenRelTheory.fn_entry_inv_def] >> metis_tac[cj 3 o1PassLiftTheory.frame_reach_rules]
QED

Triviality zero_source_entry_step:
  zero_source_entry ctx fn s0 u /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  run_block fuel ctx bb u = OK u' /\ ~u'.vs_halted ==>
  zero_source_entry ctx fn s0 u'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- (irule mm_source_entry_step >> metis_tac[]) >>
  mp_tac (Q.SPECL [`u`,`bb.bb_instructions`] venomExecSemanticsTheory.eval_phis_ok_or_error_defs) >>
  strip_tac >> fs[venomExecSemanticsTheory.run_block_def] >>
  rename1 `eval_phis u bb.bb_instructions = OK sp` >>
  qabbrev_tac `v = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `lookup_block v.vs_current_bb fn.fn_blocks = SOME bb` by
    (simp[Abbr`v`] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `enters_block fn u v` by (simp[contextCodegenRelTheory.enters_block_def,Abbr`v`] >> metis_tac[]) >>
  irule mmTraceProofsTheory.mm_exec_block_entry >>
  simp[venomExecutionReplayPropsTheory.cds_closed] >>
  qexistsl_tac [`bb`,`fuel`,`v`] >> simp[] >>
  qpat_x_assum `fn_entry_inv (\C f i t. zero_cds_inv _ _ f _ t) ctx fn u`
    (mp_tac o REWRITE_RULE [contextCodegenRelTheory.fn_entry_inv_def]) >>
  simp[] >> disch_then (qspec_then `v` mp_tac) >> simp[]
QED


Triviality frame_visits_block_fuel:
  n <= m ==>
  (?tail. frame_visits p (trace_block p d m ctx fn bb s) =
    frame_visits p (trace_block p d n ctx fn bb s) ++ tail) /\
  (!u. exec_block n ctx bb s = OK u ==>
    exec_block m ctx bb s = OK u /\
    frame_visits p (trace_block p d m ctx fn bb s) =
      frame_visits p (trace_block p d n ctx fn bb s))
Proof
  strip_tac >> conj_tac
  >- (mp_tac (Q.SPECL [`p`, `d`, `n`, `ctx`, `fn`, `bb`, `s`, `m`]
        (cj 2 dftGasFromListTracePrefixTheory.trace_prefix)) >> simp[] >> metis_tac[o2FmpHandoffDynTraceTheory.fmp_dyn_frame_visits_append]) >>
  `!k s u. k = LENGTH bb.bb_instructions - s.vs_inst_idx /\
      exec_block n ctx bb s = OK u ==>
      frame_visits p (trace_block p d m ctx fn bb s) =
      frame_visits p (trace_block p d n ctx fn bb s)` suffices_by
    metis_tac[o1PassLiftTheory.exec_block_terminates_mono,o1PassLiftTheory.terminates_not_error,venomExecSemanticsTheory.exec_result_distinct] >>
  completeInduct_on `k` >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
     simp[Once venomExecSemanticsTheory.exec_block_def,venomInstTheory.get_instruction_def,AllCaseEqs()]) >>
  `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
    simp[venomInstTheory.get_instruction_def] >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME _`
    (fn th => PURE_REWRITE_TAC[MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
  simp[Once venomExecSemanticsTheory.exec_block_def] >>
  Cases_on `step_inst n ctx (EL s.vs_inst_idx bb.bb_instructions) s` >>
  simp[] >> rename1 `step_inst _ _ _ _ = OK t` >>
  `step_inst m ctx (EL s.vs_inst_idx bb.bb_instructions) s = OK t` by
    metis_tac[o1PassLiftTheory.step_inst_terminates_mono,o1PassLiftTheory.terminates_not_error,venomExecSemanticsTheory.exec_result_distinct] >>
  Cases_on `is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` >> simp[]
QED

Triviality mm_entered_block_fuel_split:
  n <= k /\ lookup_block u.vs_current_bb f.fn_blocks = SOME b /\
  lookup_block v.vs_current_bb g.fn_blocks = SOME c /\
  eval_phis u b.bb_instructions = OK sp /\ eval_phis v c.bb_instructions = OK tp /\
  s = sp with vs_inst_idx := phi_prefix_length b.bb_instructions /\
  t = tp with vs_inst_idx := phi_prefix_length c.bb_instructions /\
  us = frame_visits [] (trace_block [] (SUC d) n ctx f b s) /\
  xs = frame_visits [] (trace_block [] (SUC d') n ctx g c t) /\
  (!v'. exec_block n ctx c t = OK v' /\ ~v'.vs_halted ==>
    ?u'. exec_block n ctx b s = OK u' /\ ~u'.vs_halted /\ A u' v') ==>
  ?ws. frame_visits [] (trace_blocks [] d (SUC k) ctx f u) = us ++ ws /\
    (frame_visits [] (trace_blocks [] d' (SUC n) ctx g v) = xs \/
     ?u' v'. A u' v' /\
       ws = frame_visits [] (trace_blocks [] (SUC d) k ctx f u') /\
       frame_visits [] (trace_blocks [] d' (SUC n) ctx g v) =
         xs ++ frame_visits [] (trace_blocks [] (SUC d') n ctx g v'))
Proof
  strip_tac >>
  `frame_visits [] (trace_blocks [] d (SUC k) ctx f u) =
    frame_visits [] (trace_block [] (SUC d) k ctx f b s) ++
    (case exec_block k ctx b s of OK w => if w.vs_halted then [] else
      frame_visits [] (trace_blocks [] (SUC d) k ctx f w) | _ => [])` by
    metis_tac[o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered] >>
  `frame_visits [] (trace_blocks [] d' (SUC n) ctx g v) = xs ++
    (case exec_block n ctx c t of OK w => if w.vs_halted then [] else
      frame_visits [] (trace_blocks [] (SUC d') n ctx g w) | _ => [])` by
    metis_tac[o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered] >>
  mp_tac (Q.INST [`n` |-> `n`,`m` |-> `k`,`p` |-> `[]`,`d` |-> `SUC d`,
    `ctx` |-> `ctx`,`fn` |-> `f`,`bb` |-> `b`,`s` |-> `s`]
    frame_visits_block_fuel) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `tail` assume_tac) assume_tac) >>
  Cases_on `?v'. exec_block n ctx c t = OK v' /\ ~v'.vs_halted`
  >- (fs[] >> rename1 `exec_block n ctx c t = OK v'` >>
      `?u'. exec_block n ctx b s = OK u' /\ ~u'.vs_halted /\ A u' v'` by metis_tac[] >>
      `exec_block k ctx b s = OK u' /\ tail = []` by
        (first_x_assum (qspec_then `u'` mp_tac) >> simp[] >>
         gvs[APPEND_EQ_SELF]) >>
      gvs[] >> metis_tac[]) >>
  qexists_tac `tail ++ (case exec_block k ctx b s of OK w => if w.vs_halted then [] else
    frame_visits [] (trace_blocks [] (SUC d) k ctx f w) | _ => [])` >>
  Cases_on `exec_block n ctx c t` >> gvs[APPEND_ASSOC]
QED

Theorem mm_same_entered_block_fold:
  n <= k /\ lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block v.vs_current_bb g.fn_blocks = SOME bb /\
  eval_phis u bb.bb_instructions = OK sp /\ eval_phis v bb.bb_instructions = OK tp /\
  s = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions /\
  t = tp with vs_inst_idx := phi_prefix_length bb.bb_instructions /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bb /\
  mm_phase_rel (mm_kept f g) R' R s t /\
  us = frame_visits [] (trace_block [] (SUC d) n ctx f bb s) /\
  xs = frame_visits [] (trace_block [] (SUC d') n ctx g bb t) ==>
  dyn_visit_map_V (dyn_kept (mm_kept f g)) R' R us xs (K F) I /\
  ?ws. frame_visits [] (trace_blocks [] d (SUC k) ctx f u) = us ++ ws /\
    (frame_visits [] (trace_blocks [] d' (SUC n) ctx g v) = xs \/
     ?u' v'. mm_phase_rel (mm_kept f g) (FOLDL visit_step R' xs) (FOLDL visit_step R us) u' v' /\
       ws = frame_visits [] (trace_blocks [] (SUC d) k ctx f u') /\
       frame_visits [] (trace_blocks [] d' (SUC n) ctx g v) =
         xs ++ frame_visits [] (trace_blocks [] (SUC d') n ctx g v') /\
       xs <> [] /\ LENGTH us = LENGTH xs)
Proof
  strip_tac >> conj_tac
  >- (mp_tac (Q.INST [`fuel` |-> `n`,`d` |-> `SUC d`,`d'` |-> `SUC d'`]
        mm_same_block_kept_map) >> simp[]) >>
  `LENGTH sp.vs_call_ctx.cc_calldata < dimword (:256)` by
    (qpat_x_assum `LENGTH s.vs_call_ctx.cc_calldata < _` mp_tac >> simp[]) >>
  `MEM bb f.fn_blocks /\ MEM bb g.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `!i x. MEM i bb.bb_instructions /\ MEM (Var x) i.inst_operands ==> x IN mm_kept f g` by
    (simp[] >> metis_tac[irSupplyTheory.fn_ir_vars_member,venomInstTheory.operand_var_in_inst_uses]) >>
  `LIST_REL (\w v. visit_pair_ok (dyn_kept (mm_kept f g)) w v /\
    visit_gap_ok (dyn_kept (mm_kept f g)) [] w [] v /\
    (visit_stutter_ok v ==> visit_stutter_ok w)) xs us` by
    (gvs[] >> irule (SRULE [] mm_same_block_kept_pairs) >> simp[]) >>
  `result_equiv (COMPL (mm_kept f g)) (exec_block n ctx bb s) (exec_block n ctx bb t)` by
    (irule venomExecutionReplayPropsTheory.same_block_exec_result >> gvs[] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`xs`,`us`,`R'`,`R`]
    (Q.INST [`V` |-> `dyn_kept (mm_kept f g)`] mm_identity_pairs_roots)) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `bb`,`c` |-> `bb`,`A` |-> `\u' v'.
      mm_phase_rel (mm_kept f g) (FOLDL visit_step R' xs) (FOLDL visit_step R us) u' v' /\
      xs <> [] /\ LENGTH us = LENGTH xs`] mm_entered_block_fuel_split) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt strip_tac >> Cases_on `exec_block n ctx bb s` >>
      fs[stateEquivTheory.result_equiv_def] >> rename1 `exec_block n ctx bb t = OK v'` >>
      rename1 `exec_block n ctx bb s = OK u'` >> simp[] >>
      rpt conj_tac
      >- metis_tac[venomExecProofsTheory.exec_block_OK_not_halted]
      >- (qpat_assum `exec_block n ctx bb _ = OK u'`
          (mp_tac o MATCH_MP venomExecProofsTheory.exec_block_preserves_call_ctx) >> fs[])
      >- (`?i. get_instruction bb t.vs_inst_idx = SOME i` by
          (Cases_on `get_instruction bb t.vs_inst_idx` >> simp[] >>
           qpat_x_assum `exec_block n ctx bb t = OK v'` mp_tac >> simp[Once venomExecSemanticsTheory.exec_block_def]) >>
          gvs[] >> mp_tac (Q.INST [`s` |-> `tp with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
            `p` |-> `[]`,`d` |-> `SUC d'`,`fuel` |-> `n`,`fn` |-> `g`,`inst` |-> `i`]
            o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >> simp[]) >>
      metis_tac[LIST_REL_LENGTH]) >>
  simp[] >> metis_tac[]
QED

Theorem mm_local_exec_prefix_frame_visits:
  mm_local_exec_prefix fuel ctx code s t /\
  DROP s.vs_inst_idx bb.bb_instructions = code ++ rest ==>
  ?pre. LENGTH pre = LENGTH code /\
    frame_visits p (trace_block p d fuel ctx fn bb s) =
      pre ++ frame_visits p (trace_block p d fuel ctx fn bb t) /\
    (!j. j < LENGTH code ==>
      ?e u. EL j pre = (e,fn,EL j code,u) /\
        mm_local_exec_prefix fuel ctx (TAKE j code) s u)
Proof
  qid_spec_tac `rest` >> qid_spec_tac `t` >> qid_spec_tac `s` >>
  Induct_on `code` >- simp[venomExecutionReplayPropsTheory.mm_local_exec_prefix_def] >>
  rpt gen_tac >>
  simp[Once venomExecutionReplayPropsTheory.mm_local_exec_prefix_def] >>
  strip_tac >> rename1 `step_inst fuel ctx i s = OK u` >>
  drule fragExecTheory.DROP_EQ_CONS >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    simp[venomInstTheory.get_instruction_def] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,`t`,`rest`] mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `((p,d,i.inst_id),fn,i,s)::pre` >> simp[] >>
  conj_tac
  >- (drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >> simp[]) >>
  gen_tac >> Cases_on `j` >> simp[venomExecutionReplayPropsTheory.mm_local_exec_prefix_def] >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  metis_tac[]
QED

Triviality mm_chunk_suffix_at:
  q < LENGTH is ==>
  DROP (LENGTH (FLAT (MAP chunk (TAKE q is)))) (FLAT (MAP chunk is)) =
    chunk (EL q is) ++ FLAT (MAP chunk (DROP (SUC q) is))
Proof
  strip_tac >>
  `FLAT (MAP chunk is) = FLAT (MAP chunk (TAKE q is)) ++ FLAT (MAP chunk (DROP q is))` by
    metis_tac[TAKE_DROP,MAP_APPEND,FLAT_APPEND] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  simp[DROP_APPEND,rich_listTheory.DROP_BY_DROP_SUC]
QED

Triviality mm_frame_visits_stop:
  get_instruction b s.vs_inst_idx = SOME i /\
  (is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i s = OK u)) ==>
  frame_visits p (trace_block p d fuel ctx f b s) = [((p,d,i.inst_id),f,i,s)]
Proof
  strip_tac >> drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  Cases_on `step_inst fuel ctx i s` >> fs[]
QED

Theorem mm_stopping_prefix_chunk_visits:
  is = bb.bb_instructions /\ cc.bb_instructions = FLAT (MAP chunk is) /\
  h <= n /\ n < LENGTH is /\
  (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
  (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q t. h <= q /\ q <= n /\ P q t ==>
    t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is)))) /\
  (!q t. h <= q /\ q < n /\ P q t ==>
    ?t'. mm_local_exec_prefix fuel ctx (chunk (EL q is)) t t' /\ P (SUC q) t') /\
  chunk (EL n is) = [EL n is] /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
  (!t. P n t ==> is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u)) ==>
  !r q t. h <= q /\ q + r = n /\ P q t ==>
    ?fragments. LENGTH fragments = SUC r /\
      frame_visits p (trace_block p d fuel ctx f bb (H q)) =
        GENLIST (\j. ((p,d,(EL (q+j) is).inst_id),f,EL (q+j) is,H (q+j))) (SUC r) /\
      frame_visits p (trace_block p d' fuel ctx g cc t) = FLAT fragments /\
      (!j. j < LENGTH fragments ==> ?tj. P (q+j) tj /\
        LENGTH (EL j fragments) = LENGTH (chunk (EL (q+j) is)) /\
        (!l. l < LENGTH (EL j fragments) ==>
          ?e z. EL l (EL j fragments) = (e,g,EL l (chunk (EL (q+j) is)),z) /\
            mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (q+j) is))) tj z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!q. h <= q /\ q <= n ==> get_instruction bb (H q).vs_inst_idx = SOME (EL q is)` by
    (rpt strip_tac >> gvs[venomInstTheory.get_instruction_def] >> decide_tac) >>
  `!q t. h <= q /\ q <= n /\ P q t ==>
    DROP t.vs_inst_idx cc.bb_instructions = chunk (EL q is) ++ FLAT (MAP chunk (DROP (SUC q) is))` by
    (rpt strip_tac >> `q < LENGTH is` by decide_tac >>
     qpat_x_assum `!q t. _ ==> t.vs_inst_idx = _` (qspecl_then [`q`,`t`] mp_tac) >>
     simp[] >> strip_tac >> gvs[mm_chunk_suffix_at]) >>
  Induct_on `r` >> rpt gen_tac >> strip_tac
  >- (`q = n` by decide_tac >> pop_assum SUBST_ALL_TAC >>
      `get_instruction bb (H n).vs_inst_idx = SOME (EL n is)` by
        (qpat_x_assum `!q. _ ==> get_instruction _ _ = _` (qspec_then `n` mp_tac) >> simp[]) >>
      `get_instruction cc t.vs_inst_idx = SOME (EL n is)` by
        (qpat_x_assum `!q t. _ ==> DROP _ _ = _` (qspecl_then [`n`,`t`] mp_tac) >>
         simp[] >> strip_tac >> drule fragExecTheory.DROP_EQ_CONS >>
         simp[venomInstTheory.get_instruction_def]) >>
      `frame_visits p (trace_block p d fuel ctx f bb (H n)) =
        [((p,d,(EL n is).inst_id),f,EL n is,H n)]` by metis_tac[mm_frame_visits_stop] >>
      `frame_visits p (trace_block p d' fuel ctx g cc t) =
        [((p,d',(EL n is).inst_id),g,EL n is,t)]` by metis_tac[mm_frame_visits_stop] >>
      qexists_tac `[[((p,d',(EL n is).inst_id),g,EL n is,t)]]` >>
      gvs[GENLIST_CONS,venomExecutionReplayPropsTheory.mm_local_exec_prefix_def]) >>
  rename1 `q + SUC r = n` >>
  `q < n /\ SUC q + r = n /\ h <= SUC q` by decide_tac >>
  `~is_terminator (EL q is).inst_opcode /\ ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q` by metis_tac[] >>
  `get_instruction bb (H q).vs_inst_idx = SOME (EL q is)` by metis_tac[LESS_IMP_LESS_OR_EQ] >>
  `DROP t.vs_inst_idx cc.bb_instructions = chunk (EL q is) ++ FLAT (MAP chunk (DROP (SUC q) is))` by
    metis_tac[LESS_IMP_LESS_OR_EQ] >>
  `?t'. mm_local_exec_prefix fuel ctx (chunk (EL q is)) t t' /\ P (SUC q) t'` by metis_tac[] >>
  mp_tac (Q.INST [`p` |-> `p`,`d` |-> `d'`,`fn` |-> `g`,`bb` |-> `cc`,
     `s` |-> `t`,`t` |-> `t'`,`code` |-> `chunk (EL q (is:instruction list))`,
     `rest` |-> `FLAT (MAP chunk (DROP (SUC q) (is:instruction list)))`] mm_local_exec_prefix_frame_visits) >>
  fs[] >> strip_tac >>
  qpat_x_assum `!q t. _ ==> ?fragments. _` (qspecl_then [`SUC q`,`t'`] mp_tac) >>
  simp[] >> strip_tac >>
  `frame_visits p (trace_block p d fuel ctx f bb (H q)) =
    ((p,d,(EL q is).inst_id),f,EL q is,H q)::
      frame_visits p (trace_block p d fuel ctx f bb (H (SUC q)))` by
    (mp_tac (Q.INST [`p` |-> `p`,`d` |-> `d`,`fn` |-> `f`,`s` |-> `H (q:num)`,
       `inst` |-> `EL q (is:instruction list)`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
     `q <= n` by decide_tac >>
     `(H q).vs_inst_idx = q` by
       (qpat_x_assum `!q. _ ==> (H q).vs_inst_idx = q` (qspec_then `q` mp_tac) >> simp[]) >> fs[]) >>
  qexists_tac `pre::fragments` >> fs[] >>
  (conj_tac
   >- (fs[LIST_EQ_REWRITE] >> gen_tac >> Cases_on `x` >> simp[ADD_CLAUSES]) >>
   gen_tac >> Cases_on `j` >> simp[]
   >- (qexists_tac `t` >> simp[]) >>
   strip_tac >> rename1 `j < _` >>
   qpat_x_assum `!j. _ ==> ?tj. _` (qspec_then `j` mp_tac) >>
   simp[ADD_CLAUSES])
QED

(* The payload stopping certificate supplies the generic cut predicate. *)
Theorem mm_payload_stopping_chunk_visits:
  is = bb.bb_instructions /\ cc.bb_instructions = FLAT (MAP chunk is) /\
  h <= n /\ n < LENGTH is /\ H h = s /\
  (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
  (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\ H (SUC q) = u with vs_inst_idx := SUC q) /\
  mm_local_payload_cut cap is gs H h excluded h t0 /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\ h <= LENGTH is /\
  (!j tj. h <= j /\ j < n /\ mm_local_payload_cut cap is gs H j excluded
      (LENGTH (FLAT (MAP chunk (TAKE j is)))) tj ==>
    ?tj'. mm_local_safe_exec_prefix (mm_mem_ok L eom ctx g) fuel ctx (chunk (EL j is)) tj tj' /\
      mm_local_payload_cut cap is gs H (SUC j) excluded (LENGTH (FLAT (MAP chunk (TAKE (SUC j) is)))) tj') /\
  chunk (EL n is) = [EL n is] /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
  (!t. mm_local_payload_cut cap is gs H n excluded (LENGTH (FLAT (MAP chunk (TAKE n is)))) t ==>
    is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u)) ==>
  ?fragments. LENGTH fragments = SUC (n-h) /\
    frame_visits p (trace_block p d fuel ctx f bb s) =
      GENLIST (\j. ((p,d,(EL (h+j) is).inst_id),f,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
    frame_visits p (trace_block p d' fuel ctx g cc t0) = FLAT fragments /\
    (!j. j < LENGTH fragments ==> ?tj. mm_local_payload_cut cap is gs H (h+j) excluded
      (LENGTH (FLAT (MAP chunk (TAKE (h+j) is)))) tj /\
      LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
      (!l. l < LENGTH (EL j fragments) ==> ?e z.
        EL l (EL j fragments) = (e,g,EL l (chunk (EL (h+j) is)),z) /\
        mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) tj z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`P` |-> `\j tj. mm_local_payload_cut cap is gs H j excluded
    (LENGTH (FLAT (MAP (chunk:instruction -> instruction list) (TAKE j is)))) tj`] mm_stopping_prefix_chunk_visits) >>
  BETA_TAC >> impl_tac
  >- (simp[] >> rpt strip_tac >> gvs[mmLocalPayloadReplayProofsTheory.mm_local_payload_cut_def] >>
      metis_tac[venomExecutionReplayPropsTheory.mm_local_safe_exec_prefix_erase]) >>
  `LENGTH (TAKE h is) = h` by simp[LENGTH_TAKE] >>
  disch_then (qspecl_then [`n-h`,`h`,`t0`] mp_tac) >> gvs[]
QED

Theorem mm_stopping_prefix_certificate_visits:
  is = bb.bb_instructions /\ cc.bb_instructions = FLAT (MAP chunk is) /\
  h <= n /\ n < LENGTH is /\ H h = s /\
  t0.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE h is))) /\
  (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
  (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\ H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q. h <= q /\ q <= n ==> ?t. Q q t /\
     mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 t) /\
  chunk (EL n is) = [EL n is] /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
  mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0 tn /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) tn = OK u)) ==>
  ?fragments. LENGTH fragments = SUC (n-h) /\
    frame_visits p (trace_block p d fuel ctx f bb s) =
      GENLIST (\j. ((p,d,(EL (h+j) is).inst_id),f,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
    frame_visits p (trace_block p d' fuel ctx g cc t0) = FLAT fragments /\
    (!j. j < LENGTH fragments ==> ?tj. Q (h+j) tj /\
      LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
      (!l. l < LENGTH (EL j fragments) ==> ?e z.
        EL l (EL j fragments) = (e,g,EL l (chunk (EL (h+j) is)),z) /\
        mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) tj z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!q. h <= q /\ q <= n ==> FLAT (MAP chunk (TAKE q is)) =
     FLAT (MAP chunk (TAKE h is)) ++ FLAT (MAP chunk (TAKE (q-h) (DROP h is)))` by
    (rpt strip_tac >> `TAKE q is = TAKE h is ++ TAKE (q-h) (DROP h is)` by
       metis_tac[TAKE_SUM, SUB_ADD, ADD_COMM] >> simp[MAP_APPEND,FLAT_APPEND]) >>
  `!q t. h <= q /\ q <= n /\ mm_local_exec_prefix fuel ctx
      (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 t ==>
      t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is)))` by
    (rpt strip_tac >> drule venomExecutionReplayPropsTheory.mm_local_exec_prefix_cursor >>
     qpat_x_assum `!q. _ ==> FLAT _ = _` (qspec_then `q` mp_tac) >> simp[]) >>
  `!q t. h <= q /\ q < n /\ mm_local_exec_prefix fuel ctx
      (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 t ==>
      ?t'. mm_local_exec_prefix fuel ctx (chunk (EL q is)) t t' /\ Q (SUC q) t' /\
        mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (SUC q-h) (DROP h is)))) t0 t'` by
    (rpt strip_tac >> `h <= SUC q /\ SUC q <= n` by decide_tac >>
     qpat_x_assum `!q. _ ==> ?t. Q q t /\ _` (qspec_then `SUC q` mp_tac) >> simp[] >>
     strip_tac >> qexists_tac `t'` >> simp[] >>
     `TAKE (SUC q-h) (DROP h is) = TAKE (q-h) (DROP h is) ++ [EL q is]` by
       (`SUC q-h = SUC (q-h) /\ q-h < LENGTH (DROP h is) /\ q-h+h = q` by
          (pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
        qpat_x_assum `is = bb.bb_instructions` kall_tac >>
        simp[rich_listTheory.TAKE_SUC_BY_TAKE,rich_listTheory.SNOC_APPEND,rich_listTheory.EL_DROP]) >>
     qpat_x_assum `is = bb.bb_instructions` (SUBST_ALL_TAC o SYM) >>
     qpat_x_assum `mm_local_exec_prefix _ _ (FLAT (MAP _ (TAKE (SUC q-h) _))) _ _` mp_tac >>
     simp[MAP_APPEND,FLAT_APPEND,venomExecutionReplayPropsTheory.mm_local_exec_prefix_append] >>
     metis_tac[mmLocalSafeExecutionProofsTheory.mm_local_exec_prefix_deterministic]) >>
  `Q h t0` by
    (qpat_x_assum `!q. _ ==> ?t. Q q t /\ _` (qspec_then `h` mp_tac) >>
     simp[venomExecutionReplayPropsTheory.mm_local_exec_prefix_def]) >>
  mp_tac (Q.INST [`P` |-> `\q t. Q q t /\ mm_local_exec_prefix fuel ctx
       (FLAT (MAP (chunk:instruction -> instruction list) (TAKE (q-h) (DROP h is)))) t0 t`]
    mm_stopping_prefix_chunk_visits) >> BETA_TAC >> impl_tac
  >- (simp[] >> rpt strip_tac >> metis_tac[mmLocalSafeExecutionProofsTheory.mm_local_exec_prefix_deterministic]) >>
  disch_then (qspecl_then [`n-h`,`h`,`t0`] mp_tac) >>
  simp[venomExecutionReplayPropsTheory.mm_local_exec_prefix_def] >>
  strip_tac >> qexists_tac `fragments` >> simp[] >> metis_tac[]
QED

Theorem mm_mem2mem_stopping_chunk_visits:
  is = bb.bb_instructions /\ cc.bb_instructions = FLAT (MAP chunk is) /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\ t0.vs_inst_idx = h /\
  h <= n /\ n < LENGTH is /\ H h = s /\
  (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
  (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\ H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q. h <= q /\ q <= n ==> ?t.
     mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 t /\
     mm_local_cut is gs H q excluded (h + LENGTH (FLAT (MAP chunk (TAKE (q-h) (DROP h is))))) t) /\
  chunk (EL n is) = [EL n is] /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
  mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0 tn /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) tn = OK u)) ==>
  ?fragments. LENGTH fragments = SUC (n-h) /\
    frame_visits p (trace_block p d fuel ctx f bb s) =
      GENLIST (\j. ((p,d,(EL (h+j) is).inst_id),f,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
    frame_visits p (trace_block p d' fuel ctx g cc t0) = FLAT fragments /\
    (!j. j < LENGTH fragments ==> ?tj.
      mm_local_cut is gs H (h+j) excluded (h + LENGTH (FLAT (MAP chunk (TAKE j (DROP h is))))) tj /\
      LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
      (!l. l < LENGTH (EL j fragments) ==> ?e z.
        EL l (EL j fragments) = (e,g,EL l (chunk (EL (h+j) is)),z) /\
        mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) tj z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `h <= LENGTH is` by decide_tac >>
  `LENGTH (TAKE h is) = h` by simp[LENGTH_TAKE] >>
  mp_tac (Q.INST [`Q` |-> `\q t. mm_local_cut is gs H q excluded
     (h + LENGTH (FLAT (MAP (chunk:instruction -> instruction list) (TAKE (q-h) (DROP h is))))) t`]
    mm_stopping_prefix_certificate_visits) >> BETA_TAC >> impl_tac
  >- (simp[] >> metis_tac[]) >> simp[]
QED

Theorem mm_zero_stopping_chunk_visits:
  is = bb.bb_instructions /\ cc.bb_instructions = FLAT (MAP chunk is) /\
  h <= n /\ n < LENGTH is /\ H h = s /\ t0.vs_inst_idx = h /\
  (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
  (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\ H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q. FST (mm_flat_map_supply xfm supply (TAKE q is)) = FLAT (MAP chunk (TAKE q is))) /\
  (!i. MEM i is ==> ?es. chunk i = FST (xfm es i)) /\
  mm_flat_map_supply xfm supply (TAKE h is) = (TAKE h is,supply) /\
  (!q. h <= q /\ q <= n ==> ?out es t.
    mm_flat_map_supply xfm supply (TAKE q is) = (TAKE h is ++ out,es) /\
    mm_local_safe_exec_prefix Safe fuel ctx out t0 t /\
    state_equiv excluded ((H q) with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t) /\
  (!es. xfm es (EL n is) = ([EL n is],es)) /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
  mm_flat_map_supply xfm supply (TAKE n is) = (TAKE h is ++ out,es) /\
  mm_local_safe_exec_prefix Safe fuel ctx out t0 tn /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) tn = OK u)) ==>
  ?fragments. LENGTH fragments = SUC (n-h) /\
    frame_visits p (trace_block p d fuel ctx f bb s) =
      GENLIST (\j. ((p,d,(EL (h+j) is).inst_id),f,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
    frame_visits p (trace_block p d' fuel ctx g cc t0) = FLAT fragments /\
    (!j. j < LENGTH fragments ==> ?tj.
      state_equiv excluded ((H (h+j)) with <|vs_memory := tj.vs_memory; vs_inst_idx := tj.vs_inst_idx|>) tj /\
      LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
      (!l. l < LENGTH (EL j fragments) ==> ?e z.
        EL l (EL j fragments) = (e,g,EL l (chunk (EL (h+j) is)),z) /\
        mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) tj z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `FLAT (MAP chunk (TAKE h is)) = TAKE h is` by metis_tac[pairTheory.FST] >>
  `!q u es. h <= q /\ q <= n /\ mm_flat_map_supply xfm supply (TAKE q is) = (TAKE h is ++ u,es) ==>
     u = FLAT (MAP chunk (TAKE (q-h) (DROP h is)))` by
    (rpt strip_tac >>
     `TAKE q is = TAKE h is ++ TAKE (q-h) (DROP h is)` by metis_tac[TAKE_SUM,SUB_ADD,ADD_COMM] >>
     `FLAT (MAP chunk (TAKE q is)) = TAKE h is ++ FLAT (MAP chunk (TAKE (q-h) (DROP h is)))` by
       (qpat_x_assum `TAKE q is = _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
        qpat_x_assum `is = bb.bb_instructions` kall_tac >> simp[MAP_APPEND,FLAT_APPEND]) >>
     metis_tac[pairTheory.FST,APPEND_11]) >>
  `chunk (EL n is) = [EL n is]` by metis_tac[EL_MEM,pairTheory.FST] >>
  `h <= LENGTH is` by decide_tac >> `LENGTH (TAKE h is) = h` by simp[LENGTH_TAKE] >>
  `!q. h <= q /\ q <= n ==> ?t.
     state_equiv excluded ((H q) with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t /\
     mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 t` by
    (rpt strip_tac >> qpat_x_assum `!q. _ ==> ?out es t. _` (qspec_then `q` mp_tac) >>
     simp[NoAsms] >> strip_tac >> metis_tac[venomExecutionReplayPropsTheory.mm_local_safe_exec_prefix_erase]) >>
  `out = FLAT (MAP chunk (TAKE (n-h) (DROP h is)))` by
    (qpat_x_assum `!q u es. _ ==> u = _` (qspecl_then [`n`,`out`,`es`] mp_tac) >> simp[NoAsms] >> metis_tac[]) >>
  `mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0 tn` by
    metis_tac[venomExecutionReplayPropsTheory.mm_local_safe_exec_prefix_erase] >>
  mp_tac (Q.INST [`Q` |-> `\q t. state_equiv excluded
    ((H q) with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t`]
    mm_stopping_prefix_certificate_visits) >> BETA_TAC >> impl_tac
  >- (simp[] >> metis_tac[]) >>
  simp[]
QED

Triviality mm_local_exec_prefix_block:
  !is s t. mm_local_exec_prefix fuel ctx is s t ==> t.vs_current_bb = s.vs_current_bb
Proof
  Induct >> simp[venomExecutionReplayPropsTheory.mm_local_exec_prefix_def] >>
  rpt strip_tac >> first_x_assum drule >> simp[] >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> simp[]
QED

(* A symbolic chunk's first visit has entry exactly when its source does. *)
Triviality mm_chunk_cut_gap:
  is = bb.bb_instructions /\ cb.bb_instructions = FLAT (MAP chunk is) /\
  h = phi_prefix_length is /\ phi_prefix_length cb.bb_instructions = h /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  h <= q /\ q < LENGTH is /\ i = EL q is /\
  (!i. MEM i is ==> chunk i <> []) /\
  s.vs_inst_idx = q /\ t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is))) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\
  s.vs_prev_bb = t.vs_prev_bb /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN kept) (TAKE h is) ==>
  visit_gap_ok (dyn_kept kept) [] (e',g,HD (chunk i),t) [] (e,f,i,s) /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction cb t.vs_inst_idx = SOME (HD (chunk i))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `h <= LENGTH is` by decide_tac >>
  `LENGTH (FLAT (MAP chunk (TAKE h is))) = h` by simp[LENGTH_TAKE,venomExecProofsTheory.phi_prefix_length_le] >>
  `(q = h <=> LENGTH (FLAT (MAP chunk (TAKE q is))) = h)` by
    (Cases_on `q = h` >- metis_tac[] >> `h < q /\ q <= LENGTH is` by decide_tac >>
     drule_all (Q.SPECL [`is`,`h`,`q`] mm_visit_chunk_monotone) >> decide_tac) >>
  `TAKE h cb.bb_instructions = TAKE h is` by
    (`cb.bb_instructions = TAKE h is ++ FLAT (MAP chunk (DROP h is))` by
      metis_tac[TAKE_DROP,MAP_APPEND,FLAT_APPEND] >> simp[rich_listTheory.TAKE_APPEND,LENGTH_TAKE,venomExecProofsTheory.phi_prefix_length_le]) >>
  conj_tac >- (irule mm_kept_visit_gap >> simp[] >> metis_tac[]) >>
  conj_tac >- gvs[venomInstTheory.get_instruction_def] >>
  `chunk i <> []` by metis_tac[EL_MEM] >>
  mp_tac (Q.INST [`q` |-> `q`,`is` |-> `is`,`chunk` |-> `chunk`]
    (INST_TYPE [alpha |-> ``:instruction``, beta |-> ``:instruction``] mm_chunk_suffix_at)) >>
  simp[NoAsms] >> impl_tac >- first_assum ACCEPT_TAC >>
  `chunk (EL q is) <> []` by metis_tac[] >>
  Cases_on `chunk (EL q is)` >> fs[NoAsms] >> strip_tac >>
  drule fragExecTheory.DROP_EQ_CONS >>
  gvs[venomInstTheory.get_instruction_def]
QED

Triviality mm_chunk_phi_entry:
  h = phi_prefix_length is /\ h <= LENGTH is /\
  js = FLAT (MAP chunk is) /\ FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  EVERY (\i. i.inst_opcode <> PHI) (DROP h is) /\
  (!i j. MEM i is /\ MEM j (chunk i) /\ j.inst_opcode = PHI ==> j = i) ==>
  phi_prefix_length js = h /\ (!s. eval_phis s js = eval_phis s is)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP chunk (DROP h is)))` by
    (simp[NoAsms,EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
     rpt strip_tac >> fs[EVERY_MEM] >>
     metis_tac[rich_listTheory.MEM_DROP_IMP]) >>
  `js = TAKE h is ++ FLAT (MAP chunk (DROP h is))` by
    metis_tac[TAKE_DROP,MAP_APPEND,FLAT_APPEND] >>
  `phi_prefix_length (TAKE h is) = h` by
    (mp_tac (Q.SPECL [`TAKE h is`,`DROP h is`] dftIndexedExecTheory.dft_phi_prefix_append) >>
     simp[NoAsms,TAKE_DROP] >> metis_tac[]) >>
  conj_tac
  >- (qpat_x_assum `js = TAKE h is ++ _` SUBST1_TAC >>
      metis_tac[dftIndexedExecTheory.dft_phi_prefix_append]) >>
  gen_tac >> qpat_x_assum `js = TAKE h is ++ _` SUBST1_TAC >>
  mp_tac (Q.SPECL [`TAKE h is`,`DROP h is`,`s`] dftIndexedExecTheory.dft_eval_phis_append) >>
  simp[NoAsms,TAKE_DROP] >> metis_tac[dftIndexedExecTheory.dft_eval_phis_append]
QED

Triviality mm_chunk_fragment_geometry:
  is = bb.bb_instructions /\ cb.bb_instructions = FLAT (MAP chunk is) /\
  h = phi_prefix_length is /\ phi_prefix_length cb.bb_instructions = h /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  h <= q /\ q < LENGTH is /\ i = EL q is /\
  (!i. MEM i is ==> chunk i <> []) /\
  s.vs_inst_idx = q /\ t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is))) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\
  s.vs_prev_bb = t.vs_prev_bb /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN kept) (TAKE h is) /\
  LENGTH xs = LENGTH (chunk i) /\
  (!l. l < LENGTH xs ==> ?e z. EL l xs = (e,g,EL l (chunk i),z) /\
    mm_local_exec_prefix fuel ctx (TAKE l (chunk i)) t z) ==>
  xs <> [] /\ (?e. HD xs = (e,g,HD (chunk i),t)) /\
  visit_gap_ok (dyn_kept kept) [] (HD xs) [] (e0,f,i,s) /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction cb t.vs_inst_idx = SOME (HD (chunk i)) /\
  (1 < LENGTH xs ==> !e j z. EL 1 xs = (e,g,j,z) ==> ~block_entry_visit g z)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `chunk i <> []` by metis_tac[EL_MEM] >>
  `xs <> [] /\ 0 < LENGTH xs` by (Cases_on `xs` >> Cases_on `chunk i` >> gvs[]) >>
  `?e. HD xs = (e,g,HD (chunk i),t)` by
    (qpat_assum `!l. l < LENGTH xs ==> _` (qspec_then `0` mp_tac) >>
     simp[NoAsms] >> impl_tac >- first_assum ACCEPT_TAC >>
     Cases_on `xs` >> Cases_on `chunk i` >> fs[venomExecutionReplayPropsTheory.mm_local_exec_prefix_def]) >>
  mp_tac (Q.INST [`e` |-> `e0`,`e'` |-> `e`] mm_chunk_cut_gap) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexists_tac `e` >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `HD xs = _` (fn th => pure_rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> qpat_assum `!l. l < LENGTH xs ==> _` (qspec_then `1` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `1 <= LENGTH (chunk i)` by decide_tac >>
  `LENGTH (TAKE 1 (chunk i)) = 1` by simp[LENGTH_TAKE] >>
  `z.vs_inst_idx = t.vs_inst_idx + 1 /\ z.vs_current_bb = t.vs_current_bb` by
    (drule venomExecutionReplayPropsTheory.mm_local_exec_prefix_cursor >>
     drule mm_local_exec_prefix_block >> gvs[]) >>
  `h <= LENGTH is` by decide_tac >>
  `LENGTH (FLAT (MAP chunk (TAKE h is))) = h` by simp[LENGTH_TAKE,venomExecProofsTheory.phi_prefix_length_le] >>
  `h <= LENGTH (FLAT (MAP chunk (TAKE q is)))` by
    (Cases_on `q = h` >- metis_tac[] >>
     `h < q /\ q <= LENGTH is` by decide_tac >>
     drule_all (Q.SPECL [`is`,`h`,`q`] mm_visit_chunk_monotone) >>
     simp[LENGTH_TAKE] >> decide_tac) >>
  qpat_x_assum `block_entry_visit g z` mp_tac >>
  simp[NoAsms,block_entry_visit_def] >>
  qpat_assum `z.vs_current_bb = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `lookup_block t.vs_current_bb g.fn_blocks = _` (fn th => pure_rewrite_tac[th]) >>
  simp[NoAsms] >> decide_tac
QED

(* The changed fragments need only the syntactic group origin, the
   freshness mask and the entry gap. No concrete copy is interpreted. *)
Triviality mm_mode_changed_fragment_map:
  apply_groups_inst_supply mode ns rs es i = (code,es') /\ code <> [i] /\
  inst_wf i /\ mode <> DloadMerge /\
  (!cg. ALOOKUP rs i.inst_id = SOME cg ==> MEM i.inst_opcode [MSTORE; mode_copy_opcode mode]) /\
  (MEM i.inst_id ns ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode;mode_load_opcode mode] /\
    !v. MEM v i.inst_outputs ==> v NOTIN kept) /\
  (!v. v IN kept ==> MEM v es.irs_used_vars) /\
  LENGTH xs = LENGTH code /\
  (!j. j < LENGTH xs ==> ?e t. EL j xs = (e,g,EL j code,t)) /\
  visit_gap_ok (dyn_kept kept) [] (HD xs) [] (ei,f,i,s) /\
  (1 < LENGTH xs ==> !e j t. EL 1 xs = (e,g,j,t) ==> ~block_entry_visit g t) ==>
  xs <> [] /\ ?St. ~St (LENGTH xs - 1) /\
    !R' R. dyn_visit_map_V (dyn_kept kept) R' R [(ei,f,i,s)] xs St (K 0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(code = [mk_nop_from i] /\ MEM i.inst_id ns) \/
   (?cg. ALOOKUP rs i.inst_id = SOME cg /\ code = [mk_bulk_copy_inst mode i cg]) \/
   (?ld st. code = [ld;st] /\ i.inst_opcode = mode_copy_opcode mode /\ ld <> i)` by
    (qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >>
     simp[NoAsms,mmTransformSupplyTheory.apply_groups_inst_supply_def,AllCaseEqs()] >>
     rpt strip_tac >> gvs[mmTransformTheory.mk_load_inst_def] >>
     CCONTR_TAC >> gvs[] >> Cases_on `mode` >> gvs[mode_copy_opcode_def,mode_load_opcode_def,venomInstTheory.instruction_component_equality])
  >- (`?e t. EL 0 xs = (e,g,HD code,t)` by
        (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `0` mp_tac) >> fs[]) >>
      Cases_on `xs` >> gvs[] >>
      `visit_pair_ok (dyn_kept kept) (e,g,mk_nop_from i,t) (ei,f,i,s) /\
       (visit_stutter_ok (ei,f,i,s) ==> visit_stutter_ok (e,g,mk_nop_from i,t))` by
       (irule mm_merged_member_visit_pair >>
        fs[dyn_alloc_site_def,mode_copy_opcode_def,mode_load_opcode_def] >>
        Cases_on `mode` >> fs[mode_copy_opcode_def,mode_load_opcode_def] >> metis_tac[]) >>
      qexists_tac `K F` >> simp[] >> rpt gen_tac >>
      mp_tac (Q.INST [`R0'` |-> `R'`,`R0` |-> `R`,`V` |-> `dyn_kept kept`,`w'` |-> `(e,g,mk_nop_from i,t)`,`w` |-> `(ei,f,i,s)`] mm_singleton_visit_map) >> simp[])
  >- (`?e t. EL 0 xs = (e,g,HD code,t)` by
        (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `0` mp_tac) >> fs[]) >>
      Cases_on `xs` >> gvs[] >>
      `i.inst_outputs = [] /\ IS_SOME (mem_write_ops i)` by
       (Cases_on `mode` >> fs[mmScanTheory.mode_copy_opcode_def] >>
        gvs[venomWfTheory.inst_wf_def,mem_write_ops_def,LENGTH_EQ_NUM_compute]) >>
      `visit_pair_ok (dyn_kept kept) (e,g,mk_bulk_copy_inst mode i cg,t) (ei,f,i,s) /\
       (visit_stutter_ok (ei,f,i,s) ==> visit_stutter_ok (e,g,mk_bulk_copy_inst mode i cg,t))` by
       (irule mm_merged_rep_visit_pair >> simp[] >> metis_tac[]) >>
      qexists_tac `K F` >> simp[] >> rpt gen_tac >>
      mp_tac (Q.INST [`R0'` |-> `R'`,`R0` |-> `R`,`V` |-> `dyn_kept kept`,`w'` |-> `(e,g,mk_bulk_copy_inst mode i cg,t)`,`w` |-> `(ei,f,i,s)`] mm_singleton_visit_map) >> simp[]) >>
  `?e t. EL 0 xs = (e,g,ld,t)` by
    (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `0` mp_tac) >> fs[]) >>
  `?e t. EL 1 xs = (e,g,st,t)` by
    (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `1` mp_tac) >> fs[]) >>
  `?x y. xs = [x;y]` by (Cases_on `xs` >> fs[] >> rename1 `LENGTH tail = 1` >> Cases_on `tail` >> fs[]) >>
  gvs[] >>
  `i.inst_outputs = [] /\ IS_SOME (mem_write_ops i)` by
    (Cases_on `mode` >> fs[mmScanTheory.mode_copy_opcode_def,venomWfTheory.inst_wf_def,
      mem_write_ops_def,LENGTH_EQ_NUM_compute]) >>
  `!v. v IN kept ==> ~MEM v ld.inst_outputs` by
    (drule mmLocalStructureProofsTheory.mm_local_mode_old_output_var >> simp[] >> metis_tac[]) >>
  qexists_tac `\j. j = 0` >> simp[] >> rpt gen_tac >>
  rename1 `apply_groups_inst_supply mode ns rs supply0 i = ([ld;st],supply1)` >>
  mp_tac (Q.INST [`V` |-> `dyn_kept kept`,`R0'` |-> `R'`,`R0` |-> `R`,
    `el` |-> `e`,`es` |-> `e'`,`ei` |-> `ei`,`i` |-> `i`,`ld` |-> `ld`,`st` |-> `st`,
    `g` |-> `g`,`f` |-> `f`,`s` |-> `s`,`t` |-> `t`,`u` |-> `t'`,
    `mode` |-> `mode`,`nop_set` |-> `ns`,`rep_map` |-> `rs`,`su` |-> `supply0`,`su'` |-> `supply1`] mm_word_split_visit_map) >>
  simp[] >> metis_tac[]
QED

Triviality mm_mode_cut_fragment_map:
  is = bb.bb_instructions /\ cb.bb_instructions = FLAT (MAP chunk is) /\
  h = phi_prefix_length is /\ phi_prefix_length cb.bb_instructions = h /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  h <= q /\ q < LENGTH is /\ i = EL q is /\
  (!i. MEM i is ==> chunk i <> []) /\
  s.vs_inst_idx = q /\ t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is))) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\ s.vs_prev_bb = t.vs_prev_bb /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN mm_kept f g) (TAKE h is) /\
  LENGTH xs = LENGTH (chunk i) /\
  (!l. l < LENGTH xs ==> ?e z. EL l xs = (e,g,EL l (chunk i),z) /\
    mm_local_exec_prefix fuel ctx (TAKE l (chunk i)) t z) /\
  mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
  (!v. v IN mm_kept f g ==> lookup_var v s = lookup_var v t) /\
  (chunk i = [i] /\ get_instruction bb s.vs_inst_idx = SOME i /\
    get_instruction cb t.vs_inst_idx = SOME i ==>
      (decode_read_at f i s ==> decode_read_at g i t) /\
      (in_revert_forward f s ==> in_revert_forward g t)) /\
  apply_groups_inst_supply mode ns rs es i = (chunk i,es') /\ inst_wf i /\ mode <> DloadMerge /\
  (!cg. ALOOKUP rs i.inst_id = SOME cg ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode]) /\
  (MEM i.inst_id ns ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode;mode_load_opcode mode] /\
    !v. MEM v i.inst_outputs ==> v NOTIN mm_kept f g) /\
  (!v. v IN mm_kept f g ==> MEM v es.irs_used_vars) ==>
  xs <> [] /\ ?St. ~St (LENGTH xs - 1) /\
      !R' R. dyn_visit_map_V (dyn_kept (mm_kept f g)) R' R [(e0,f,i,s)] xs St (K 0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`kept` |-> `mm_kept f g`] mm_chunk_fragment_geometry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `chunk i = [i]` >- (
    `MEM i (fn_insts f) /\ MEM i (fn_insts g)` by
      (`MEM i is` by metis_tac[EL_MEM] >>
       `MEM i cb.bb_instructions` by (simp[MEM_FLAT,MEM_MAP] >> qexists_tac `[i]` >> simp[] >> metis_tac[]) >>
       metis_tac[venomExecProofsTheory.lookup_block_MEM,venomFnInstsProofsTheory.MEM_fn_insts]) >>
    `get_instruction cb t.vs_inst_idx = SOME i /\ HD xs = (e,g,i,t)` by fs[] >>
    `visit_pair_ok (dyn_kept (mm_kept f g)) (e,g,i,t) (e0,f,i,s) /\
      (visit_stutter_ok (e0,f,i,s) ==> visit_stutter_ok (e,g,i,t))` by
        (irule mm_kept_cut_visit_pair >> metis_tac[]) >>
    `xs = [(e,g,i,t)]` by (Cases_on `xs` >> fs[] >> rename1 `LENGTH tail = 0` >> Cases_on `tail` >> gvs[]) >>
    conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `K F` >> simp[NoAsms] >> rpt gen_tac >>
    mp_tac (Q.INST [`V` |-> `dyn_kept (mm_kept f g)`,`w` |-> `(e0,f,i,s)`,
      `w'` |-> `(e,g,i,t)`,`R0'` |-> `R'`,`R0` |-> `R`] mm_singleton_visit_map) >>
    impl_tac >- metis_tac[] >> qpat_assum `xs = [_]` (fn th => pure_rewrite_tac[th]) >> simp[NoAsms]) >>
  mp_tac (Q.INST [`code` |-> `chunk i`,`kept` |-> `mm_kept f g`,`ei` |-> `e0`] mm_mode_changed_fragment_map) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >> simp[NoAsms]
QED

Triviality mm_mode_group_opcodes:
  mm_dfg_matches dfg insts /\ EVERY (\i. MEM i insts) bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  gs = (scan_block dfg mode bb).ss_flushed /\ rs = rep_map_of_groups bb.bb_instructions gs /\
  (!id. MEM id ns ==> ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\ MEM i bb.bb_instructions ==>
  (MEM i.inst_id ns ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode;mode_load_opcode mode]) /\
  (!cg. ALOOKUP rs i.inst_id = SOME cg ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!a b. MEM a bb.bb_instructions /\ MEM b bb.bb_instructions /\ a.inst_id = b.inst_id ==> a = b` by
    (mp_tac (Q.SPEC `bb.bb_instructions` (Q.ISPEC `\i:instruction. i.inst_id` mmWfProofsTheory.all_distinct_map_inv)) >>
     simp[NoAsms] >> metis_tac[]) >>
  `!cg. MEM cg gs /\ MEM i.inst_id cg.cg_inst_ids ==>
     MEM i.inst_opcode [MSTORE;mode_copy_opcode mode;mode_load_opcode mode]` by
    (rpt strip_tac >> mp_tac (Q.INST [`id` |-> `i.inst_id`] mmLocalStructureProofsTheory.mm_local_prefix_group_roles_elim) >>
     impl_tac >- (qpat_assum `gs = _` (fn th => pure_rewrite_tac[GSYM th]) >> simp[]) >> strip_tac >>
     metis_tac[MEM_APPEND,MEM]) >>
  conj_tac >- metis_tac[] >> rpt strip_tac >>
  `MEM cg gs /\ rep_of_group bb.bb_instructions cg = SOME (i.inst_id,cg)` by
    metis_tac[mmLocalMem2MemProofsTheory.mm_local_copy_rep_lookup] >>
  `MEM i.inst_id cg.cg_inst_ids` by metis_tac[mmLocalStructureProofsTheory.mm_local_rep_member] >>
  `i.inst_opcode <> mode_load_opcode mode` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_load_not_rep] >>
  fs[] >> metis_tac[]
QED

Triviality mm_zero_group_opcodes:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) /\
  MEM i bb.bb_instructions /\ (MEM i.inst_id ns \/ IS_SOME (ALOOKUP rs i.inst_id)) ==>
  MEM i.inst_opcode [MSTORE;CALLDATACOPY]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!a b. MEM a bb.bb_instructions /\ MEM b bb.bb_instructions /\ a.inst_id = b.inst_id ==> a = b` by
    (mp_tac (Q.SPEC `bb.bb_instructions` (Q.ISPEC `\i:instruction. i.inst_id` mmWfProofsTheory.all_distinct_map_inv)) >>
     simp[NoAsms] >> metis_tac[]) >>
  spose_not_then assume_tac >>
  `!cg. MEM cg (scan_block_memzero dfg bb).mz_flushed ==> ~MEM i.inst_id cg.cg_inst_ids` by
    (rpt strip_tac >> drule_all_then (qx_choose_then `origin` strip_assume_tac)
       mmLocalStructureProofsTheory.mm_local_memzero_group_roles >>
     `origin = i` by metis_tac[] >> fs[is_zero_store_def,is_calldatasize_copy_def]) >>
  drule_all mmWfProofsTheory.mm_memzero_group_edits_avoids >> strip_tac >> fs[]
QED

Triviality mm_mode_copy_chunks_kept:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  transform_block_mode_supply phase_dfg mode sk bb = (cc,t) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE cc index fn0.fn_blocks /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\ rs = rep_map_of_groups bb.bb_instructions gs ==>
  ?ns chunk.
    cc.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
    (!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
      apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
    (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
    (!i. MEM i bb.bb_instructions /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
      (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
    (!i v. MEM i bb.bb_instructions /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v NOTIN mm_kept fn fn') /\
    (!i v. MEM i bb.bb_instructions /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v IN mm_kept fn fn') /\
    (!v. v IN mm_kept fn fn' ==> MEM v sk.irs_used_vars) /\
    (!i. MEM i bb.bb_instructions ==> chunk i <> [] /\ inst_wf i) /\
    FLAT (MAP chunk (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) =
      TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `deleted = {v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
    ~(?q. MEM q cc.bb_instructions /\ MEM v q.inst_outputs)}` >>
  qabbrev_tac `excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted}` >>
  `!v. v IN mm_kept fn fn' ==> MEM v sk.irs_used_vars /\ v NOTIN deleted` by
    (mp_tac mm_mode_kept_mask >> simp[Abbr `deleted`]) >>
  mp_tac (Q.INST [`is` |-> `bb.bb_instructions`,`sk'` |-> `t`]
     mmLocalMem2MemProofsTheory.mm_local_copy_execution_chunks) >>
  impl_tac >- simp[Abbr `excluded`,Abbr `deleted`] >>
  disch_then (qx_choosel_then [`ns`,`chunk`] strip_assume_tac) >>
  `MEM bb fn.fn_blocks /\ MEM cc fn'.fn_blocks` by simp[MEM_LUPDATE] >>
  `fn_inst_wf fn` by metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  qexistsl_tac [`ns`,`chunk`] >> asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt strip_tac >> `v IN excluded` by metis_tac[] >>
      fs[Abbr `excluded`] >> metis_tac[])
  >- (rpt strip_tac >> `MEM i cc.bb_instructions` by (simp[MEM_FLAT,MEM_MAP] >> qexists_tac `[i]` >> simp[] >> metis_tac[]) >>
      simp[] >> metis_tac[irSupplyTheory.fn_ir_vars_member,venomInstTheory.operand_var_in_inst_uses])
  >- metis_tac[]
  >- (gen_tac >> strip_tac >> conj_tac
      >- (qpat_assum `!i. MEM i bb.bb_instructions ==> ?es es'. _` (qspec_then `i` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
          qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >> simp[apply_groups_inst_supply_def,AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
      gvs[venomWfTheory.fn_inst_wf_def,EVERY_MEM] >> metis_tac[]) >>
  irule mmLocalMem2MemProofsTheory.mm_local_copy_chunk_phi_prefix >> simp[] >>
  qexistsl_tac [`fn0`,`index`,`k`,`mode`,`ns`,`phase_dfg`,`sk`,`supply`] >> simp[] >>
  qpat_assum `gs = _` (fn th => REWRITE_TAC [GSYM th]) >>
  qpat_assum `rs = _` (fn th => REWRITE_TAC [GSYM th]) >> asm_rewrite_tac[]
QED

Triviality mm_mode_fragment_fold:
  is = bb.bb_instructions /\ cb.bb_instructions = FLAT (MAP chunk is) /\
  h = phi_prefix_length is /\ phi_prefix_length cb.bb_instructions = h /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  h <= n /\ n < LENGTH is /\ LENGTH fragments = SUC (n-h) /\
  us = GENLIST (\j. (([],d,(EL (h+j) is).inst_id),f,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
  (!i. MEM i is ==> chunk i <> [] /\ inst_wf i /\
    ?es es'. apply_groups_inst_supply mode ns rs es i = (chunk i,es') /\
      !v. v IN mm_kept f g ==> MEM v es.irs_used_vars) /\
  mode <> DloadMerge /\
  (!i cg. MEM i is /\ ALOOKUP rs i.inst_id = SOME cg ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode]) /\
  (!i. MEM i is /\ MEM i.inst_id ns ==> MEM i.inst_opcode [MSTORE;mode_copy_opcode mode;mode_load_opcode mode] /\
    !v. MEM v i.inst_outputs ==> v NOTIN mm_kept f g) /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN mm_kept f g) (TAKE h is) /\
  (!j. j < LENGTH fragments ==> ?t.
    (H (h+j)).vs_inst_idx = h+j /\ t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE (h+j) is))) /\
    lookup_block (H (h+j)).vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\
    (H (h+j)).vs_prev_bb = t.vs_prev_bb /\
    mm_local_nonmemory_frame (H (h+j)) = mm_local_nonmemory_frame t /\
    (!v. v IN mm_kept f g ==> lookup_var v (H (h+j)) = lookup_var v t) /\
    LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
    (!l. l < LENGTH (EL j fragments) ==> ?e z.
      EL l (EL j fragments) = (e,g,EL l (chunk (EL (h+j) is)),z) /\
      mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) t z)) /\
  (!i s t. get_instruction bb s.vs_inst_idx = SOME i /\ get_instruction cb t.vs_inst_idx = SOME i /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\
    mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
    (!v. v IN mm_kept f g ==> lookup_var v s = lookup_var v t) ==>
    (decode_read_at f i s ==> decode_read_at g i t) /\ (in_revert_forward f s ==> in_revert_forward g t)) ==>
  LIST_REL (\w ws. ws <> [] /\ ?St. ~St (LENGTH ws - 1) /\
    !R' R. dyn_visit_map_V (dyn_kept (mm_kept f g)) R' R [w] ws St (K 0)) us fragments
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `us = _` SUBST_ALL_TAC >>
  simp[NoAsms,LIST_REL_EL_EQN,LENGTH_GENLIST,EL_GENLIST] >> conj_tac
  >- simp[] >> qx_gen_tac `j` >> strip_tac >>
  `j < LENGTH fragments /\ h <= h+j /\ h+j < LENGTH is` by decide_tac >>
  `MEM (EL (h+j) is) is` by simp[EL_MEM] >>
  qpat_assum `!j. j < LENGTH fragments ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_assum `!i. MEM i is ==> _` (qspec_then `EL (h+j) is` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  mp_tac (Q.INST [`q` |-> `h+j`,`i` |-> `EL (h+j) is`,`s` |-> `H (h+j)`,
    `xs` |-> `EL j fragments`,`e0` |-> `([],d,(EL (h+j) is).inst_id)`] mm_mode_cut_fragment_map) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >> simp[NoAsms]
QED

(* A copy phase's step of dyn_visit_run_fold_V at A = mm_phase_rel: from
   related block entries, the source run's visits up to the target's next
   block entry map onto that block's visits, and the runs continue from
   related entries.  The changed block pairs its chunks; every other block
   is the same block. *)
Triviality mm_phase_entry_dispatch:
  index < LENGTH bbs /\ ALL_DISTINCT (MAP (\b. b.bb_label) bbs) /\
  bb.bb_label = (EL index bbs).bb_label /\ cb.bb_label = bb.bb_label /\
  f.fn_blocks = LUPDATE bb index bbs /\ g.fn_blocks = LUPDATE cb index bbs /\
  phi_prefix_length cb.bb_instructions = phi_prefix_length bb.bb_instructions /\
  (!s. eval_phis s cb.bb_instructions = eval_phis s bb.bb_instructions) /\
  EVERY (\i. i.inst_opcode = PHI ==>
    !z. MEM (Var z) i.inst_operands ==> z IN mm_kept f g) bb.bb_instructions /\
  mm_phase_rel (mm_kept f g) R' R u v ==>
  ((!n. frame_visits [] (trace_blocks [] d n ctx f u) = []) /\
   (!n. frame_visits [] (trace_blocks [] d' n ctx g v) = [])) \/
  ?b c sp tp s t.
    (b = c \/ b = bb /\ c = cb) /\
    lookup_block u.vs_current_bb f.fn_blocks = SOME b /\
    lookup_block v.vs_current_bb g.fn_blocks = SOME c /\
    eval_phis u b.bb_instructions = OK sp /\ eval_phis v c.bb_instructions = OK tp /\
    s = sp with vs_inst_idx := phi_prefix_length b.bb_instructions /\
    t = tp with vs_inst_idx := phi_prefix_length c.bb_instructions /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME c /\
    mm_phase_rel (mm_kept f g) R' R s t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `u.vs_current_bb = v.vs_current_bb` by fs[stateEquivTheory.state_equiv_def] >>
  `!lbl. lookup_block lbl f.fn_blocks = if lbl = bb.bb_label then SOME bb else lookup_block lbl bbs` by
    metis_tac[venomTransformStructurePropsTheory.lookup_block_lupdate] >>
  `!lbl. lookup_block lbl g.fn_blocks = if lbl = bb.bb_label then SOME cb else lookup_block lbl bbs` by
    metis_tac[venomTransformStructurePropsTheory.lookup_block_lupdate] >>
  qpat_x_assum `!lbl. lookup_block lbl f.fn_blocks = _` (qspec_then `u.vs_current_bb` assume_tac) >>
  qpat_x_assum `!lbl. lookup_block lbl g.fn_blocks = _` (qspec_then `v.vs_current_bb` assume_tac) >>
  Cases_on `lookup_block u.vs_current_bb f.fn_blocks`
  >- (`lookup_block v.vs_current_bb g.fn_blocks = NONE` by
        (Cases_on `v.vs_current_bb = bb.bb_label` >> fs[] >> metis_tac[]) >>
      disj1_tac >> conj_tac >> Cases >>
      qpat_assum `lookup_block u.vs_current_bb f.fn_blocks = NONE`
        (fn th => simp[NoAsms,Once dftGasFromListTraceDefsTheory.trace_defs,th,frame_visits_def]) >>
      qpat_assum `lookup_block v.vs_current_bb g.fn_blocks = NONE`
        (fn th => simp[NoAsms,Once dftGasFromListTraceDefsTheory.trace_defs,th,frame_visits_def])) >>
  rename1 `lookup_block u.vs_current_bb f.fn_blocks = SOME b` >>
  `?c. lookup_block v.vs_current_bb g.fn_blocks = SOME c /\ (b <> c ==> b = bb /\ c = cb)` by
    (Cases_on `v.vs_current_bb = bb.bb_label` >> gvs[] >> metis_tac[]) >>
  qpat_x_assum `f.fn_blocks = _` kall_tac >> qpat_x_assum `g.fn_blocks = _` kall_tac >>
  qpat_x_assum `SOME b = if _ then _ else _` kall_tac >>
  qpat_x_assum `lookup_block v.vs_current_bb g.fn_blocks = if _ then _ else _` kall_tac >>
  `phi_prefix_length c.bb_instructions = phi_prefix_length b.bb_instructions /\
   (!s. eval_phis s c.bb_instructions = eval_phis s b.bb_instructions)` by metis_tac[] >>
  `EVERY (\i. i.inst_opcode = PHI ==> !z. MEM (Var z) i.inst_operands ==>
       z NOTIN COMPL (mm_kept f g)) b.bb_instructions` by
    (simp[EVERY_MEM] >> Cases_on `b = c` >> fs[EVERY_MEM] >> rpt strip_tac >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM,irSupplyTheory.fn_ir_vars_member,
       venomInstTheory.operand_var_in_inst_uses]) >>
  `state_equiv (COMPL (mm_kept f g)) (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)` by
    metis_tac[execEquivProofsTheory.state_equiv_inst_idx] >>
  qspecl_then [`u`,`b.bb_instructions`] strip_assume_tac venomExecSemanticsTheory.eval_phis_ok_or_error_defs
  >- (rename1 `eval_phis u b.bb_instructions = OK sp` >>
      `?tp. eval_phis v b.bb_instructions = OK tp /\
        state_equiv (COMPL (mm_kept f g)) (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)
          (tp with vs_inst_idx := phi_prefix_length b.bb_instructions)` by
        metis_tac[venomExecutionReplayPropsTheory.phi_entry_pair] >>
      disj2_tac >> qexistsl_tac [`b`,`c`,`sp`,`tp`,
        `sp with vs_inst_idx := phi_prefix_length b.bb_instructions`,
        `tp with vs_inst_idx := phi_prefix_length c.bb_instructions`] >>
      `sp.vs_call_ctx = u.vs_call_ctx` by
        (qpat_assum `eval_phis u b.bb_instructions = OK sp`
           (mp_tac o MATCH_MP venomExecProofsTheory.eval_phis_only_updates_vs_vars) >>
         disch_then (mp_tac o AP_TERM ``\st:venom_state. st.vs_call_ctx``) >> simp[]) >>
      `sp.vs_current_bb = u.vs_current_bb /\ tp.vs_current_bb = v.vs_current_bb` by
        metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
      qpat_x_assum `!s. eval_phis s c.bb_instructions = _` (qspec_then `v` assume_tac) >>
      gvs[] >> metis_tac[]) >>
  `?e. eval_phis v c.bb_instructions = Error e` by
    (qspecl_then [`v`,`b.bb_instructions`] strip_assume_tac
       venomExecSemanticsTheory.eval_phis_ok_or_error_defs >> simp[] >>
     `state_equiv (COMPL (mm_kept f g)) (v with vs_inst_idx := 0) (u with vs_inst_idx := 0)` by
       metis_tac[stateEquivProofsTheory.state_equiv_sym] >>
     `?sp. eval_phis u b.bb_instructions = OK sp` by metis_tac[venomExecutionReplayPropsTheory.phi_entry_pair] >> gvs[]) >>
  disj1_tac >> conj_tac >> Cases >> simp[Once dftGasFromListTraceDefsTheory.trace_defs,frame_visits_def]
QED

Triviality mm_zero_phase_stopping_prefix:
  wf_ssa fn0 /\ wf_function fn0 /\ fn_inst_wf fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  bb = EL index fn0.fn_blocks /\ is = bb.bb_instructions /\ h = phi_prefix_length is /\
  transform_block_memzero_supply (dfg_build_function fn0) supply bb = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn0 s0 /\ LENGTH s0.vs_call_ctx.cc_calldata < dimword (:256) /\
  zero_source_entry ctx fn0 s0 u /\ lookup_block u.vs_current_bb fn0.fn_blocks = SOME bb /\
  eval_phis u is = OK sp /\ s = sp with vs_inst_idx := h /\ t0.vs_inst_idx = h /\
  state_equiv (COMPL (mm_kept fn0 fn')) s t0 ==>
  ?n H ns rs xfm out es tn.
    h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label) /\
    (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
      ?w. step_inst fuel ctx (EL q is) (H q) = OK w /\ H (SUC q) = w with vs_inst_idx := SUC q) /\
    (is_terminator (EL n is).inst_opcode \/ ~(?w. step_inst fuel ctx (EL n is) (H n) = OK w)) /\
    memzero_group_edits (scan_block_memzero (dfg_build_function fn0) bb).mz_flushed = (ns,rs) /\
    xfm = apply_memzero_inst_supply ns rs /\
    mm_flat_map_supply xfm supply (TAKE h is) = (TAKE h is,supply) /\
    mm_flat_map_supply xfm supply is = (bb'.bb_instructions,supply') /\
    (!q. h <= q /\ q <= n ==> ?out es t.
      mm_flat_map_supply xfm supply (TAKE q is) = (TAKE h is ++ out,es) /\
      mm_local_safe_exec_prefix (mm_mem_ok {bb.bb_label} (2 * dimword (:256)) ctx fn') fuel ctx out t0 t /\
      t.vs_inst_idx = LENGTH (TAKE h is ++ out) /\
      state_equiv (COMPL (mm_kept fn0 fn'))
        ((H q) with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t) /\
    mm_flat_map_supply xfm supply (TAKE n is) = (TAKE h is ++ out,es) /\
    mm_local_safe_exec_prefix (mm_mem_ok {bb.bb_label} (2 * dimword (:256)) ctx fn') fuel ctx out t0 tn /\
    (!es. xfm es (EL n is) = ([EL n is],es)) /\
    (is_terminator (EL n is).inst_opcode \/ ~(?w. step_inst fuel ctx (EL n is) tn = OK w)) /\
    lift_result
      (\a b. state_equiv (COMPL (mm_kept fn0 fn')) (a with vs_inst_idx := 0) (b with vs_inst_idx := 0))
      (execution_equiv (COMPL (mm_kept fn0 fn'))) revert_equiv
      (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn0` by fs[venomWfTheory.wf_ssa_def] >>
  `s.vs_current_bb = bb.bb_label /\ lookup_block bb.bb_label fn0.fn_blocks = SOME bb` by
    (simp[] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb,venomExecProofsTheory.lookup_block_label]) >>
  `EVERY (zero_Q ctx) (trace_blocks [] d (SUC fuel) ctx fn0 u)` by
    metis_tac[zero_source_entry_Q] >>
  `EVERY (zero_Q ctx) (trace_block [] (SUC d) fuel ctx fn0 bb s)` by
    (mp_tac (Q.INST [`s` |-> `u`,`p` |-> `[]`,`fn` |-> `fn0`] dftGasFromListTraceDefsTheory.trace_blocks_enter) >>
     impl_tac >- gvs[] >> disch_then (fn th => qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ _ _)`
       (mp_tac o REWRITE_RULE [th])) >> simp[EVERY_APPEND]) >>
  `EVERY (\((p,d',id),f,i,t). p = [] ==> mmTraceProofs$mm_static_mem_ok (2 * dimword (:256)) ctx f i t)
    (trace_block [] (SUC d) fuel ctx fn0 bb s)` by
    (fs[EVERY_MEM,pairTheory.FORALL_PROD,mmTraceProofsTheory.mm_mem_ok_def] >> metis_tac[]) >>
  `EVERY (\((p,d',id),f,i,t). p = [] ==>
    LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
    (fn_inst_wf f /\ ssa_form f ==> !v producer w.
      dfg_get_def (dfg_build_function f) v = SOME producer /\ producer.inst_opcode = CALLDATASIZE /\
      lookup_var v t = SOME w ==> w = n2w (LENGTH t.vs_call_ctx.cc_calldata)))
    (trace_blocks [] d (SUC fuel) ctx fn0 u)` by
      (fs[EVERY_MEM,pairTheory.FORALL_PROD] >> metis_tac[]) >>
  mp_tac (Q.INST [`s` |-> `u`,`dfg` |-> `dfg_build_function fn0`,`eom` |-> `2 * dimword (:256)`]
    mmLocalPayloadExecutionProofsTheory.mm_local_zero_trace_history_producer) >>
  impl_tac >- simp[] >> disch_then assume_tac >>
  `!v. v IN mm_kept fn0 fn' ==> MEM v supply.irs_used_vars` by
    fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >>
  `!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v IN mm_kept fn0 fn'` by
    (rpt strip_tac >> irule mm_zero_kept_operand >> simp[] >> metis_tac[EL_MEM]) >>
  `MEM bb fn0.fn_blocks` by metis_tac[EL_MEM] >>
  `bb_well_formed bb` by metis_tac[venomWfTheory.wf_function_def] >>
  `h < LENGTH is` by metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
  `enters_block fn0 u s` by (simp[contextCodegenRelTheory.enters_block_def] >> metis_tac[]) >>
  `active_inst fn0 (EL h is) s` by
    (simp[contextCodegenRelTheory.active_inst_def] >> qexists_tac `bb` >>
     simp[] >> metis_tac[]) >>
  `frame_reach ctx fn0 s0 (EL h is) s` by
    (qpat_assum `fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn0 u`
       (mp_tac o REWRITE_RULE[contextCodegenRelTheory.fn_entry_inv_def]) >>
     disch_then (qspecl_then [`s`,`EL h is`] mp_tac) >> simp[]) >>
  `?oes. le_occ_prefix ctx fn0 s0 oes (EL h is) s` by
    metis_tac[loadElimOccurrenceTheory.le_occ_prefix_annotate] >>
  rename1 `le_occ_prefix ctx fn0 s0 oes (EL h is) s` >>
  `!n H. h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
      ?w. step_inst fuel ctx (EL q is) (H q) = OK w /\ H (SUC q) = w with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==> mmTraceProofs$mm_static_mem_ok (2 * dimword (:256)) ctx fn0 (EL q is) (H q)) /\
    (is_terminator (EL n is).inst_opcode \/ ~(?w. step_inst fuel ctx (EL n is) (H n) = OK w)) /\
    exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [EL n is] (H n) ==>
    (!j. h <= j /\ j <= n ==> LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
    (!j dst v len. h <= j /\ (j < n \/ (j = n /\ (?err. exec_block fuel ctx bb s = Error err))) /\
      is_calldatasize_copy (dfg_build_function fn0) (EL j is) /\
      (EL j is).inst_operands = [Lit dst; Var v; Lit len] ==>
      lookup_var v (H j) = SOME (n2w (LENGTH (H j).vs_call_ctx.cc_calldata)) /\
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256))` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `!q. h <= q /\ q <= n ==> (H q).vs_current_bb = bb.bb_label` by
       (mp_tac (Q.INST [`H` |-> `H`,`n` |-> `n`,`h` |-> `h`,`is` |-> `is`,
         `ctx` |-> `ctx`,`fuel` |-> `fuel`] venomExecutionReplayPropsTheory.source_history_label) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then assume_tac >> rpt strip_tac >> metis_tac[]) >>
     `?es'. le_occ_prefix ctx fn0 s0 es' (EL n is) (H n)` by
       (mp_tac (Q.INST [`fn` |-> `fn0`,`root` |-> `s0`,`es` |-> `oes`] mmLocalMem2MemProofsTheory.mm_source_history_occ_prefix) >>
        impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >> simp[]) >>
     qpat_assum `!sp n H. _ ==> _` (qspecl_then [`sp`,`n`,`H`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     strip_tac >>
     `(H n).vs_current_bb = bb.bb_label` by
       (qpat_assum `!q. h <= q /\ q <= n ==> (H q).vs_current_bb = bb.bb_label`
          (qspec_then `n` mp_tac) >> impl_tac >- decide_tac >> simp[NoAsms]) >>
     qpat_assum `wf_function fn0 /\ wf_ssa fn0 /\ _ ==> !dst v len. _` mp_tac >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `j <= n` by (qpat_assum `j < n \/ j = n /\ _` mp_tac >>
       disch_then (DISJ_CASES_THEN2 assume_tac (assume_tac o CONJUNCT1)) >> decide_tac) >>
     conj_tac >-
       (Cases_on `j = n` >- (qpat_assum `!dst v len. is_calldatasize_copy _ _ /\ _ ==> _`
         (qspecl_then [`dst`,`v`,`len`] mp_tac) >> gvs[]) >>
        `j < n` by (qpat_assum `j < n \/ j = n /\ _` mp_tac >> simp[]) >>
        qpat_assum `!j dst v len. h <= j /\ j < n /\ _ ==> _`
          (qspecl_then [`j`,`dst`,`v`,`len`] mp_tac) >> simp[]) >>
     qpat_assum `!j. h <= j /\ j <= n ==> LENGTH (H j).vs_call_ctx.cc_calldata < _`
       (qspec_then `j` mp_tac) >> simp[]) >>
  `!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v NOTIN COMPL (mm_kept fn0 fn')` by
    (rpt gen_tac >> strip_tac >> simp[pred_setTheory.IN_COMPL] >>
     qpat_assum `!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> _`
       (qspecl_then [`i`,`v`] mp_tac) >> simp[NoAsms] >> metis_tac[]) >>
  mp_tac (Q.INST [`excluded` |-> `COMPL (mm_kept fn0 fn')`,`d` |-> `SUC d`,
    `dfg` |-> `dfg_build_function fn0`,`gs` |-> `(scan_block_memzero (dfg_build_function fn0) bb).mz_flushed`,
    `eom` |-> `2 * dimword (:256)`] (DISCH_ALL (CONJ (UNDISCH mmLocalZeroWindowProofsTheory.mm_local_zero_cut_certificate)
      (UNDISCH mmLocalZeroWindowProofsTheory.mm_local_zero_early_post_phi)))) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[] >> rpt conj_tac >>
    disj2_tac >> qexistsl_tac [`s0`,`oes`] >> gvs[]) >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`n`,`H`,`ns`,`rs`,`f`,`pre`,`out`,`es`,`t`] (map_every assume_tac o CONJUNCTS))
    (map_every assume_tac o CONJUNCTS)) >>
  `lift_result
      (\a b. state_equiv (COMPL (mm_kept fn0 fn')) (a with vs_inst_idx := 0) (b with vs_inst_idx := 0))
      (execution_equiv (COMPL (mm_kept fn0 fn'))) revert_equiv
      (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t0)` by
    (irule passSimulationProofsTheory.lift_result_mono_proof >>
     qexistsl [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
       `\u v. state_equiv (COMPL (mm_kept fn0 fn')) (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`,
       `execution_equiv (COMPL (mm_kept fn0 fn'))`] >> simp[stateEquivTheory.revert_equiv_def]) >>
  qpat_x_assum `pre = TAKE h is` SUBST_ALL_TAC >>
  qexistsl_tac [`n`,`H`,`ns`,`rs`,`f`,`out`,`es`,`t`] >>
  asm_rewrite_tac[] >> simp[] >> rpt conj_tac >> rpt strip_tac >>
  TRY (qpat_assum `!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q /\ _`
    (qspec_then `q` mp_tac) >> simp[]) >>
  qpat_assum `!j. h <= j /\ j <= n ==> ?out es tj. _` (qspec_then `q` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`oq`,`eq`,`tq`] strip_assume_tac) >>
  qexistsl_tac [`oq`,`eq`,`tq`] >>
  qpat_assum `bb = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `is = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `h = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `fn' = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `f = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  `LENGTH oq + LENGTH (TAKE h is) = tq.vs_inst_idx` by
    (qpat_assum `tq.vs_inst_idx = _` mp_tac >> simp[LENGTH_APPEND,ADD_COMM]) >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[LENGTH_APPEND,ADD_COMM]
QED


Triviality mm_zero_changed_fragment_map:
  apply_memzero_inst_supply ns rs es i = (code,es') /\ code <> [i] /\
  inst_wf i /\
  (MEM i.inst_id ns \/ IS_SOME (ALOOKUP rs i.inst_id) ==> MEM i.inst_opcode [MSTORE;CALLDATACOPY]) /\
  (!v. v IN kept ==> MEM v es.irs_used_vars) /\
  LENGTH xs = LENGTH code /\
  (!j. j < LENGTH xs ==> ?e t. EL j xs = (e,g,EL j code,t)) /\
  visit_gap_ok (dyn_kept kept) [] (HD xs) [] (ei,f,i,s) /\
  (1 < LENGTH xs ==> !e j t. EL 1 xs = (e,g,j,t) ==> ~block_entry_visit g t) ==>
  xs <> [] /\ ?St. ~St (LENGTH xs - 1) /\
    !R' R. dyn_visit_map_V (dyn_kept kept) R' R [(ei,f,i,s)] xs St (K 0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM i.inst_opcode [MSTORE;CALLDATACOPY]` by
    (qpat_x_assum `apply_memzero_inst_supply _ _ _ _ = _` mp_tac >>
     simp[NoAsms,apply_memzero_inst_supply_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `i.inst_outputs = [] /\ IS_SOME (mem_write_ops i) /\ dyn_alloc_site i s = NONE` by
    gvs[venomWfTheory.inst_wf_def,mem_write_ops_def,LENGTH_EQ_NUM_compute,dyn_alloc_site_def] >>
  `code = [mk_nop_from i] \/ (?dst. code = [mk_zero_store_inst i dst]) \/
     (?cds cc. code = [cds;cc] /\ cds.inst_opcode = CALLDATASIZE)` by
    (qpat_x_assum `apply_memzero_inst_supply _ _ _ _ = _` mp_tac >>
     simp[NoAsms,apply_memzero_inst_supply_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >> metis_tac[])
  >- (`?e t. EL 0 xs = (e,g,mk_nop_from i,t)` by
        (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `0` mp_tac) >> fs[]) >>
      Cases_on `xs` >> gvs[] >>
      qexists_tac `K F` >> simp[] >> rpt gen_tac >>
      `visit_pair_ok (dyn_kept kept) (e,g,mk_nop_from i,t) (ei,f,i,s) /\
        (visit_stutter_ok (ei,f,i,s) ==> visit_stutter_ok (e,g,mk_nop_from i,t))` by
        (irule mm_merged_member_visit_pair >> simp[]) >>
      mp_tac (Q.INST [`V` |-> `dyn_kept kept`,`w'` |-> `(e,g,mk_nop_from i,t)`,
        `w` |-> `(ei,f,i,s)`,`R0'` |-> `R'`,`R0` |-> `R`] mm_singleton_visit_map) >> simp[])
  >- (`?e t. EL 0 xs = (e,g,mk_zero_store_inst i dst,t)` by
        (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `0` mp_tac) >> fs[]) >>
      Cases_on `xs` >> gvs[] >>
      qexists_tac `K F` >> simp[] >> rpt gen_tac >>
      `visit_pair_ok (dyn_kept kept) (e,g,mk_zero_store_inst i dst,t) (ei,f,i,s) /\
        (visit_stutter_ok (ei,f,i,s) ==> visit_stutter_ok (e,g,mk_zero_store_inst i dst,t))` by
        (irule mm_memzero_store_visit_pair >> simp[]) >>
      mp_tac (Q.INST [`V` |-> `dyn_kept kept`,`w'` |-> `(e,g,mk_zero_store_inst i dst,t)`,
        `w` |-> `(ei,f,i,s)`,`R0'` |-> `R'`,`R0` |-> `R`] mm_singleton_visit_map) >> simp[]) >>
  `?e t. EL 0 xs = (e,g,cds,t)` by
    (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `0` mp_tac) >> fs[]) >>
  `?e t. EL 1 xs = (e,g,cc,t)` by
    (qpat_assum `!j. j < LENGTH xs ==> _` (qspec_then `1` mp_tac) >> fs[]) >>
  `?x y. xs = [x;y]` by (Cases_on `xs` >> fs[] >> rename1 `LENGTH tail = 1` >> Cases_on `tail` >> fs[]) >>
  gvs[] >>
  `cds <> i` by (CCONTR_TAC >> gvs[]) >>
  `!v. v IN kept ==> ~MEM v cds.inst_outputs` by
    (drule mmLocalStructureProofsTheory.mm_local_memzero_old_output_var >> simp[] >> metis_tac[]) >>
  qexists_tac `\j. j = 0` >> simp[] >> rpt gen_tac >>
  rename1 `apply_memzero_inst_supply ns rs supply0 i = ([cds;cc],supply1)` >>
  mp_tac (Q.INST [`V` |-> `dyn_kept kept`,`R0'` |-> `R'`,`R0` |-> `R`,
    `ec` |-> `e`,`ew` |-> `e'`,`ei` |-> `ei`,`i` |-> `i`,
    `cds` |-> `cds`,`cc` |-> `cc`,`g` |-> `g`,`f` |-> `f`,`s` |-> `s`,`t` |-> `t`,`u` |-> `t'`,
    `nop_set` |-> `ns`,`rep_map` |-> `rs`,`su` |-> `supply0`,`su'` |-> `supply1`] mm_memzero_split_visit_map) >>
  simp[] >> metis_tac[]
QED

Triviality mm_zero_cut_fragment_map:
  is = bb.bb_instructions /\ cb.bb_instructions = FLAT (MAP chunk is) /\
  h = phi_prefix_length is /\ phi_prefix_length cb.bb_instructions = h /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  h <= q /\ q < LENGTH is /\ i = EL q is /\
  (!i. MEM i is ==> chunk i <> []) /\
  s.vs_inst_idx = q /\ t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is))) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\ s.vs_prev_bb = t.vs_prev_bb /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN mm_kept f g) (TAKE h is) /\
  LENGTH xs = LENGTH (chunk i) /\
  (!l. l < LENGTH xs ==> ?e z. EL l xs = (e,g,EL l (chunk i),z) /\
    mm_local_exec_prefix fuel ctx (TAKE l (chunk i)) t z) /\
  mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
  (!v. v IN mm_kept f g ==> lookup_var v s = lookup_var v t) /\
  (chunk i = [i] /\ get_instruction bb s.vs_inst_idx = SOME i /\
    get_instruction cb t.vs_inst_idx = SOME i ==>
      (decode_read_at f i s ==> decode_read_at g i t) /\
      (in_revert_forward f s ==> in_revert_forward g t)) /\
  apply_memzero_inst_supply ns rs es i = (chunk i,es') /\ inst_wf i /\
  (MEM i.inst_id ns \/ IS_SOME (ALOOKUP rs i.inst_id) ==> MEM i.inst_opcode [MSTORE;CALLDATACOPY]) /\
  (!v. v IN mm_kept f g ==> MEM v es.irs_used_vars) ==>
  xs <> [] /\ ?St. ~St (LENGTH xs - 1) /\
      !R' R. dyn_visit_map_V (dyn_kept (mm_kept f g)) R' R [(e0,f,i,s)] xs St (K 0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`kept` |-> `mm_kept f g`] mm_chunk_fragment_geometry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `chunk i = [i]` >- (
    `MEM i (fn_insts f) /\ MEM i (fn_insts g)` by
      (`MEM i is` by metis_tac[EL_MEM] >>
       `MEM i cb.bb_instructions` by (simp[MEM_FLAT,MEM_MAP] >> qexists_tac `[i]` >> simp[] >> metis_tac[]) >>
       metis_tac[venomExecProofsTheory.lookup_block_MEM,venomFnInstsProofsTheory.MEM_fn_insts]) >>
    `get_instruction cb t.vs_inst_idx = SOME i /\ HD xs = (e,g,i,t)` by fs[] >>
    `visit_pair_ok (dyn_kept (mm_kept f g)) (e,g,i,t) (e0,f,i,s) /\
      (visit_stutter_ok (e0,f,i,s) ==> visit_stutter_ok (e,g,i,t))` by
        (irule mm_kept_cut_visit_pair >> metis_tac[]) >>
    `xs = [(e,g,i,t)]` by (Cases_on `xs` >> fs[] >> rename1 `LENGTH tail = 0` >> Cases_on `tail` >> gvs[]) >>
    conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `K F` >> simp[NoAsms] >> rpt gen_tac >>
    mp_tac (Q.INST [`V` |-> `dyn_kept (mm_kept f g)`,`w` |-> `(e0,f,i,s)`,
      `w'` |-> `(e,g,i,t)`,`R0'` |-> `R'`,`R0` |-> `R`] mm_singleton_visit_map) >>
    impl_tac >- metis_tac[] >> qpat_assum `xs = [_]` (fn th => pure_rewrite_tac[th]) >> simp[NoAsms]) >>
  mp_tac (Q.INST [`code` |-> `chunk i`,`kept` |-> `mm_kept f g`,`ei` |-> `e0`] mm_zero_changed_fragment_map) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >> simp[NoAsms]
QED

Triviality mm_zero_chunk_supply:
  ALL_DISTINCT is /\ mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply is = (out,supply') ==>
  ?chunk. out = FLAT (MAP chunk is) /\
    (!q. FST (mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply (TAKE q is)) =
      FLAT (MAP chunk (TAKE q is))) /\
    (!i. MEM i is ==> chunk i <> [] /\ ?es es'.
      apply_memzero_inst_supply ns rs es i = (chunk i,es') /\
      !v. MEM v supply.irs_used_vars ==> MEM v es.irs_used_vars)
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\a b. !v. MEM v a.irs_used_vars ==> MEM v b.irs_used_vars`,
    `f` |-> `apply_memzero_inst_supply ns rs`] (INST_TYPE [alpha |-> ``:ir_supply``,
    beta |-> ``:instruction``,gamma |-> ``:instruction``] mm_zero_window_threaded_chunks)) >>
  impl_tac >- (simp[] >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
    Cases_on `apply_memzero_inst_supply ns rs r i` >>
    metis_tac[mmLocalStructureProofsTheory.mm_local_memzero_old_output_var,pairTheory.SND]) >>
  disch_then (qspecl_then [`is`,`supply`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `chunk` strip_assume_tac) >> qexists_tac `chunk` >> simp[] >>
  conj_tac >- (qpat_assum `!q. FST _ = _` (qspec_then `LENGTH is` mp_tac) >> simp[NoAsms] >> metis_tac[pairTheory.FST]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> Cases_on `apply_memzero_inst_supply ns rs es i` >>
  metis_tac[pairTheory.FST,mmSupplyWfProofsTheory.apply_memzero_inst_supply_nonempty]
QED

Triviality mm_zero_fragment_fold:
  is = bb.bb_instructions /\ cb.bb_instructions = FLAT (MAP chunk is) /\
  h = phi_prefix_length is /\ phi_prefix_length cb.bb_instructions = h /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  h <= n /\ n < LENGTH is /\ LENGTH fragments = SUC (n-h) /\
  us = GENLIST (\j. (([],d,(EL (h+j) is).inst_id),f,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
  (!i. MEM i is ==> chunk i <> [] /\ inst_wf i /\
    ?es es'. apply_memzero_inst_supply ns rs es i = (chunk i,es') /\
      !v. v IN mm_kept f g ==> MEM v es.irs_used_vars) /\
  (!i. MEM i is /\ (MEM i.inst_id ns \/ IS_SOME (ALOOKUP rs i.inst_id)) ==>
    MEM i.inst_opcode [MSTORE;CALLDATACOPY]) /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN mm_kept f g) (TAKE h is) /\
  (!j. j < LENGTH fragments ==> ?t.
    (H (h+j)).vs_inst_idx = h+j /\ t.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE (h+j) is))) /\
    lookup_block (H (h+j)).vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\
    (H (h+j)).vs_prev_bb = t.vs_prev_bb /\
    mm_local_nonmemory_frame (H (h+j)) = mm_local_nonmemory_frame t /\
    (!v. v IN mm_kept f g ==> lookup_var v (H (h+j)) = lookup_var v t) /\
    LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
    (!l. l < LENGTH (EL j fragments) ==> ?e z.
      EL l (EL j fragments) = (e,g,EL l (chunk (EL (h+j) is)),z) /\
      mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) t z)) /\
  (!i s t. get_instruction bb s.vs_inst_idx = SOME i /\ get_instruction cb t.vs_inst_idx = SOME i /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME cb /\
    mm_local_nonmemory_frame s = mm_local_nonmemory_frame t /\
    (!v. v IN mm_kept f g ==> lookup_var v s = lookup_var v t) ==>
    (decode_read_at f i s ==> decode_read_at g i t) /\ (in_revert_forward f s ==> in_revert_forward g t)) ==>
  LIST_REL (\w ws. ws <> [] /\ ?St. ~St (LENGTH ws - 1) /\
    !R' R. dyn_visit_map_V (dyn_kept (mm_kept f g)) R' R [w] ws St (K 0)) us fragments
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `us = _` SUBST_ALL_TAC >>
  simp[NoAsms,LIST_REL_EL_EQN,LENGTH_GENLIST,EL_GENLIST] >> conj_tac
  >- simp[] >> qx_gen_tac `j` >> strip_tac >>
  `j < LENGTH fragments /\ h <= h+j /\ h+j < LENGTH is` by decide_tac >>
  `MEM (EL (h+j) is) is` by simp[EL_MEM] >>
  qpat_assum `!j. j < LENGTH fragments ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_assum `!i. MEM i is ==> _` (qspec_then `EL (h+j) is` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  mp_tac (Q.INST [`q` |-> `h+j`,`i` |-> `EL (h+j) is`,`s` |-> `H (h+j)`,
    `xs` |-> `EL j fragments`,`e0` |-> `([],d,(EL (h+j) is).inst_id)`] mm_zero_cut_fragment_map) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >> simp[NoAsms]
QED

Triviality mm_mode_phase_stopping_prefix:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\ mode <> DloadMerge /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  is = bb.bb_instructions /\ gs = (scan_block phase_dfg mode bb).ss_flushed /\ rs = rep_map_of_groups is gs /\
  h = phi_prefix_length is /\ s.vs_inst_idx = h /\ s.vs_current_bb = bb.bb_label /\
  fn_entry_state fn s0 /\
  fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis u is = OK sp /\ s = sp with vs_inst_idx := h /\
  state_equiv (COMPL (mm_kept fn fn')) s t0 /\
  bb'.bb_instructions = FLAT (MAP chunk is) /\ FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v NOTIN mm_kept fn fn') /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v IN mm_kept fn fn') /\
  (!v. v IN mm_kept fn fn' ==> MEM v sk.irs_used_vars) ==>
  (?n H fragments. h <= n /\ n < LENGTH is /\ LENGTH fragments = SUC (n-h) /\
    frame_visits [] (trace_block [] d fuel ctx fn bb s) =
      GENLIST (\j. (([],d,(EL (h+j) is).inst_id),fn,EL (h+j) is,H (h+j))) (SUC (n-h)) /\
    frame_visits [] (trace_block [] d' fuel ctx fn' bb' t0) = FLAT fragments /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label) /\
    (!j. j < LENGTH fragments ==> ?tj.
      tj.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE (h+j) is))) /\
      mm_local_nonmemory_frame (H (h+j)) = mm_local_nonmemory_frame tj /\
      (!v. v IN mm_kept fn fn' ==> lookup_var v (H (h+j)) = lookup_var v tj) /\
      LENGTH (EL j fragments) = LENGTH (chunk (EL (h+j) is)) /\
      (!l. l < LENGTH (EL j fragments) ==> ?e z.
        EL l (EL j fragments) = (e,fn',EL l (chunk (EL (h+j) is)),z) /\
        mm_local_exec_prefix fuel ctx (TAKE l (chunk (EL (h+j) is))) tj z))) /\
  lift_result
    (\u v. state_equiv (COMPL (mm_kept fn fn')) (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv (COMPL (mm_kept fn fn'))) revert_equiv
    (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k <= 4` by decide_tac >>
  `MEM (SOME mode) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])` by
    (`k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
  `t0.vs_inst_idx = h` by fs[stateEquivTheory.state_equiv_def] >>
  `EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok {} (2 * dimword (:256)) ctx f i t)
    (trace_block [] d fuel ctx fn bb s)` by
    (simp[EVERY_MEM,pairTheory.FORALL_PROD,mmTraceProofsTheory.mm_mem_ok_def,mmTraceProofsTheory.mm_static_mem_ok_def] >>
     metis_tac[SRULE [EVERY_MEM,pairTheory.FORALL_PROD] unitMemInvTheory.inst_mem_ranges_word_ceiling]) >>
  qabbrev_tac `excluded = COMPL (mm_kept fn fn')` >>
  `!v. v NOTIN excluded <=> v IN mm_kept fn fn'` by simp[Abbr`excluded`] >>
  `!v. v NOTIN excluded ==> MEM v sk.irs_used_vars` by metis_tac[] >>
  `!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded` by metis_tac[] >>
  `!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded` by metis_tac[] >>
  `!v. ~MEM v sk.irs_used_vars ==> v IN excluded` by metis_tac[] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  `MEM bb fn.fn_blocks` by simp[MEM_LUPDATE] >>
  `bb_well_formed bb` by metis_tac[venomWfTheory.wf_function_def] >>
  `h < LENGTH is` by metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `s = _` (fn th => pure_rewrite_tac[th]) >> simp[NoAsms] >>
     qpat_assum `eval_phis u is = OK sp`
       (fn th => pure_rewrite_tac[MATCH_MP venomExecProofsTheory.eval_phis_preserves_current_bb th]) >>
     first_assum ACCEPT_TAC) >>
  `enters_block fn u s` by (simp[contextCodegenRelTheory.enters_block_def] >> metis_tac[]) >>
  `active_inst fn (EL h is) s` by
    (simp[NoAsms,contextCodegenRelTheory.active_inst_def] >> qexists_tac `bb` >>
     qpat_assum `is = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     qpat_assum `s.vs_inst_idx = h` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `s.vs_current_bb = bb.bb_label` (fn th => pure_rewrite_tac[th]) >>
     asm_rewrite_tac[]) >>
  `frame_reach ctx fn s0 (EL h is) s` by
    (qpat_assum `fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u`
       (mp_tac o REWRITE_RULE[contextCodegenRelTheory.fn_entry_inv_def]) >>
     disch_then (qspecl_then [`s`,`EL h is`] mp_tac) >> simp[]) >>
  `?es. le_occ_prefix ctx fn s0 es (EL h is) s` by
    metis_tac[loadElimOccurrenceTheory.le_occ_prefix_annotate] >>
  Cases_on `mode = Mem2Mem`
  >- (qpat_x_assum `mode = _` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`L` |-> `{}`,`eom` |-> `2 * dimword (:256)`] mmLocalMem2MemProofsTheory.mm_local_mem2mem_stopping_cut) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
      disch_then (qx_choosel_then [`n`,`H`,`out`,`tn`] (map_every assume_tac o CONJUNCTS)) >>
      `!q. h <= q /\ q <= n ==> ?t. mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 t /\
        mm_local_cut is gs H q excluded (h + LENGTH (FLAT (MAP chunk (TAKE (q-h) (DROP h is))))) t` by
        (rpt strip_tac >> mp_tac (Q.INST [`phase_dfg` |-> `phase_dfg`] mmLocalMem2MemProofsTheory.mm_local_mem2mem_prefix_execution) >>
         disch_then (qspecl_then [`q`,`fn0`,`supply`,`index`,`k`,`bb`,`sk`,`is`,`gs`,`ns`,`rs`,`chunk`,`excluded`,`h`,`H`,`fuel`,`ctx`,`2 * dimword (:256)`,`{}`,`t0`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
           >- (rpt strip_tac >> `q' < n` by decide_tac >> `q' <= n` by decide_tac >>
               qpat_assum `!q. _ ==> (H q).vs_inst_idx = q /\ _` (qspec_then `q'` mp_tac) >>
               qpat_assum `!q. _ ==> ~is_terminator _ /\ _` (qspec_then `q'` mp_tac) >> simp[])
           >- (rpt strip_tac >> `q' <= n` by decide_tac >>
               qpat_assum `fn = _` (SUBST1_TAC o SYM) >> qpat_assum `is = _` (SUBST1_TAC o SYM) >>
               qpat_assum `!q. _ ==> (H q).vs_inst_idx = q /\ _` (qspec_then `q'` mp_tac) >> simp[NoAsms] >> metis_tac[]) >>
           `H h with vs_inst_idx := h = s` by simp[venomStateTheory.venom_state_component_equality] >> metis_tac[]) >> simp[]) >>
      mp_tac (Q.INST [`pc` |-> `h + LENGTH (out:instruction list)`,`t` |-> `tn`,
        `owner` |-> `fn.fn_name`] mmLocalMem2MemProofsTheory.mm_local_mem2mem_stopping_result) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      conj_tac
      >- (mp_tac (Q.INST [`p` |-> `[]`,`f` |-> `fn`,`g` |-> `fn'`,`cc` |-> `bb'`] mm_mem2mem_stopping_chunk_visits) >>
          impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
          qexistsl_tac [`n`,`H`,`fragments`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
          >- (rpt strip_tac >> qpat_assum `!q. _ ==> (H q).vs_inst_idx = q /\ _` (qspec_then `q` mp_tac) >> simp[]) >>
          gen_tac >> strip_tac >>
          qpat_assum `!j. j < LENGTH fragments ==> ?tj. _` (qspec_then `j` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> qexists_tac `tj` >>
          `TAKE (h+j) is = TAKE h is ++ TAKE j (DROP h is)` by simp[TAKE_SUM] >>
          `h <= LENGTH is /\ LENGTH (TAKE h is) = h` by (`h <= LENGTH is` by decide_tac >> simp[LENGTH_TAKE]) >>
          qpat_assum `mm_local_cut _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE[mmLocalMem2MemProofsTheory.mm_local_cut_def]) >>
          strip_tac >> asm_rewrite_tac[MAP_APPEND,FLAT_APPEND,LENGTH_APPEND] >> metis_tac[]) >>
      mp_tac (Q.INST [`L` |-> `{}`,`eom` |-> `2 * dimword (:256)`] mmLocalMem2MemProofsTheory.mm_local_mem2mem_chunk_post_phi_result) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
      strip_tac >>
      irule passSimulationProofsTheory.lift_result_mono_proof >>
    qexistsl [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
      `\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`,
      `execution_equiv excluded`] >> simp[stateEquivTheory.revert_equiv_def]) >>
  `mode = CalldataMerge` by (Cases_on `mode` >> gvs[]) >>
  qabbrev_tac `deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\ ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)}` >>
  `!j u v. u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j /\
     v.vs_current_bb = bb.bb_label /\ v.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE j is))) /\
     in_revert_forward fn u ==> in_revert_forward fn' v` by
    (qx_genl_tac [`j`,`su`,`tv`] >> strip_tac >> qpat_x_assum `fn = _` SUBST_ALL_TAC >> qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`n` |-> `j`,`pre` |-> `FLAT (MAP chunk (TAKE j is))`,`s` |-> `su:venom_state`,`t` |-> `tv:venom_state`]
       mmLocalSafeExecutionProofsTheory.mm_local_prefix_in_revert_forward) >>
     qpat_assum `!i. MEM i is ==> ?es es'. _` mp_tac >> simp[]) >>
  `!i. mm_zero_write fn i ==> mm_zero_write fn' i` by
    (rpt strip_tac >> qpat_x_assum `fn = _` SUBST_ALL_TAC >> qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
       mmLocalSafeExecutionProofsTheory.mm_local_copy_zero_write) >>
     qpat_assum `!i. MEM i is ==> ?es es'. _` mp_tac >> simp[]) >>
  mp_tac (Q.INST [`L` |-> `{}`,`eom` |-> `2 * dimword (:256)`] mmLocalPayloadReplayProofsTheory.mm_local_payload_cut_certificate) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr`deleted`] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`hc`,`n`,`H`,`cap`] (map_every assume_tac o CONJUNCTS)) >>
  `hc = h` by metis_tac[] >> qpat_x_assum `hc = h` SUBST_ALL_TAC >>
  `h <= LENGTH is` by simp[venomExecProofsTheory.phi_prefix_length_le] >>
  conj_tac
  >- (mp_tac (Q.INST [`p` |-> `[]`,`f` |-> `fn`,`g` |-> `fn'`,`cc` |-> `bb'`,`L` |-> `{}`,`eom` |-> `2 * dimword (:256)`] mm_payload_stopping_chunk_visits) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
        >- (rpt strip_tac >> qpat_assum `!q. _ ==> (H q).vs_inst_idx = q /\ _` (qspec_then `q` mp_tac) >> simp[]) >>
        rpt strip_tac >> qpat_assum `!t. mm_local_payload_cut _ _ _ _ _ _ _ t ==> _` (qspec_then `t` mp_tac) >> simp[]) >> strip_tac >>
      qexistsl_tac [`n`,`H`,`fragments`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rpt strip_tac >> qpat_assum `!q. _ ==> (H q).vs_inst_idx = q /\ _` (qspec_then `q` mp_tac) >> simp[]) >> gen_tac >> strip_tac >>
      qpat_assum `!j. j < LENGTH fragments ==> ?tj. _` (qspec_then `j` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> qexists_tac `tj` >>
      qpat_assum `mm_local_payload_cut _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE[mmLocalPayloadReplayProofsTheory.mm_local_payload_cut_def]) >>
      strip_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  mp_tac (Q.INST [`L` |-> `{}`,`eom` |-> `2 * dimword (:256)`] mmLocalPayloadReplayProofsTheory.mm_local_payload_post_phi_pair_if_forward) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr`deleted`]) >>
  disch_then (mp_tac o CONJUNCT2) >> impl_tac >- metis_tac[] >> strip_tac >>
  irule passSimulationProofsTheory.lift_result_mono_proof >>
    qexistsl [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
      `\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`,
      `execution_equiv excluded`] >> simp[stateEquivTheory.revert_equiv_def]
QED

Triviality mm_mode_entered_fragment_map:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\ mode <> DloadMerge /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  is = bb.bb_instructions /\ gs = (scan_block phase_dfg mode bb).ss_flushed /\ rs = rep_map_of_groups is gs /\
  h = phi_prefix_length is /\ h = phi_prefix_length bb'.bb_instructions /\ s.vs_inst_idx = h /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn) /\
  fn_entry_state fn s0 /\
  fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis u is = OK sp /\ s = sp with vs_inst_idx := h /\
  mm_phase_rel (mm_kept fn fn') R' R s t /\
  bb'.bb_instructions = FLAT (MAP chunk is) /\ FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\ apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v NOTIN mm_kept fn fn') /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v IN mm_kept fn fn') /\
  (!v. v IN mm_kept fn fn' ==> MEM v sk.irs_used_vars) /\ (!i. MEM i is ==> chunk i <> [] /\ inst_wf i) /\
  EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN mm_kept fn fn') (TAKE h is) /\
  us = frame_visits [] (trace_block [] d fuel ctx fn bb s) /\ xs = frame_visits [] (trace_block [] d' fuel ctx fn' bb' t) ==>
  (?St m. dyn_visit_map_V (dyn_kept (mm_kept fn fn')) R' R us xs St m /\
    xs <> [] /\ ~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1) /\
  (FOLDL visit_step R' xs).re_counts = (FOLDL visit_step R us).re_counts /\
  (FOLDL visit_step R' xs).re_sites = (FOLDL visit_step R us).re_sites /\
  env_corr (dyn_kept (mm_kept fn fn')) I (FOLDL visit_step R' xs).re_vars (FOLDL visit_step R us).re_vars /\
  (!v'. exec_block fuel ctx bb' t = OK v' ==> ?u'. exec_block fuel ctx bb s = OK u' /\ state_equiv (COMPL (mm_kept fn fn')) u' v')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k <= 4` by decide_tac >>
  `fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn sk fn` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  `s.vs_current_bb = bb.bb_label /\ t.vs_current_bb = bb'.bb_label` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mmSupplyWfProofsTheory.transform_block_mode_supply_label] >>
  mp_tac (Q.INST [`t0` |-> `t`] mm_mode_phase_stopping_prefix) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 (qx_choosel_then [`n`,`H`,`fragments`] (map_every assume_tac o CONJUNCTS)) assume_tac) >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) is)` by metis_tac[venomWfTheory.wf_function_def,venomFnInstsProofsTheory.fn_inst_ids_block_distinct] >>
  `EVERY (\i. MEM i (fn_insts fn)) is` by
    (simp[NoAsms,EVERY_MEM] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  `us = GENLIST (\j. (([],d,(EL (h+j) is).inst_id),fn,EL (h+j) is,H (h+j))) (SUC (n-h))` by metis_tac[] >>
  mp_tac (Q.INST [`f` |-> `fn`,`g` |-> `fn'`,`cb` |-> `bb'`] mm_mode_fragment_fold) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[]
    >- (rpt gen_tac >> strip_tac >> conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
        qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `i` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> qexistsl_tac [`es`,`es'`] >>
        fs[venomFnScheduleRunnerTheory.ir_supply_extends_def,venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> mp_tac (Q.INST [`dfg` |-> `phase_dfg`,`insts` |-> `fn_insts fn`] mm_mode_group_opcodes) >>
        impl_tac >- metis_tac[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >>
        mp_tac (Q.INST [`dfg` |-> `phase_dfg`,`insts` |-> `fn_insts fn`] mm_mode_group_opcodes) >>
        impl_tac >- metis_tac[EVERY_MEM] >> metis_tac[]) >>
    rpt strip_tac
    >- (qpat_assum `!j. j < LENGTH fragments ==> ?tj. _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qx_choose_then `tj` (map_every assume_tac o CONJUNCTS)) >> qexists_tac `tj` >>
        `h <= h+j /\ h+j <= n` by decide_tac >>
        `(H (h+j)).vs_current_bb = bb.bb_label /\ (H (h+j)).vs_inst_idx = h+j` by metis_tac[] >>
        `(H (h+j)).vs_current_bb = tj.vs_current_bb /\ (H (h+j)).vs_prev_bb = tj.vs_prev_bb` by
          (qpat_assum `mm_local_nonmemory_frame _ = mm_local_nonmemory_frame tj` mp_tac >>
           simp[NoAsms,mmLocalMem2MemProofsTheory.mm_local_nonmemory_frame_def,stateFrameTheory.state_frame_def,venomStateTheory.venom_state_component_equality]) >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
    `t'.vs_current_bb = s'.vs_current_bb` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
    `lookup_block s'.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
    `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) bb.bb_instructions` by
      (fs[EVERY_MEM] >> metis_tac[]) >>
    FIRST [MATCH_MP_TAC (Q.INST [`f` |-> `fn`,`f'` |-> `fn'`,`bb` |-> `bb`,`tb` |-> `bb'`,`su` |-> `sk`,`su'` |-> `sk'`,`dfg` |-> `phase_dfg`,`s` |-> `s'`,`i` |-> `i`] mm_decode_read_shift),
      MATCH_MP_TAC (Q.INST [`f` |-> `fn`,`f'` |-> `fn'`,`bb` |-> `bb`,`tb` |-> `bb'`,`su` |-> `sk`,`su'` |-> `sk'`,`dfg` |-> `phase_dfg`,`s` |-> `s'`,`i` |-> `i`] mm_revert_forward_shift)] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disj2_tac >> qexistsl_tac [`fn0`,`supply`,`index`,`k`,`mode`] >> asm_rewrite_tac[] >> metis_tac[]) >>
  strip_tac >>
  `LENGTH us = SUC (n-h)` by metis_tac[LENGTH_GENLIST] >> `us <> []` by (CCONTR_TAC >> fs[]) >> `xs = FLAT fragments` by metis_tac[] >>
  `?St m. dyn_visit_map_V (dyn_kept (mm_kept fn fn')) R' R us xs St m /\ xs <> [] /\ ~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1` by
    (mp_tac (Q.SPECL [`us`,`fragments`,`R'`,`R`] (Q.INST [`V` |-> `dyn_kept (mm_kept fn fn')`] mm_visit_chunk_fold)) >>
     impl_tac >- first_assum ACCEPT_TAC >> metis_tac[]) >>
  mp_tac (Q.SPECL [`us`,`fragments`,`R'`,`R`] (Q.INST [`V` |-> `dyn_kept (mm_kept fn fn')`] mm_visit_chunks_roots)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `xs = FLAT fragments` (assume_tac o SYM) >> qpat_assum `FLAT fragments = xs` (fn th => REWRITE_TAC[th]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qexistsl_tac [`St`,`m`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >> Cases_on `exec_block fuel ctx bb s` >> qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
  qpat_assum `exec_block fuel ctx bb' t = OK v'` (fn th => simp[NoAsms,th,stateEquivTheory.lift_result_def]) >>
  `v.vs_inst_idx = 0 /\ v'.vs_inst_idx = 0` by metis_tac[venomExecProofsTheory.exec_block_OK_inst_idx_0] >>
  `v with vs_inst_idx := 0 = v /\ v' with vs_inst_idx := 0 = v'` by simp[venomStateTheory.venom_state_component_equality] >> asm_rewrite_tac[]
QED

Theorem mm_mode_phase_block_pair:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn s0 /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn) ==>
  !n kf d d' u v R0' R0.
    2 * SUC n <= kf /\ mm_phase_rel (mm_kept fn fn') R0' R0 u v /\
    fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u ==>
    ?us xs ws St m.
      frame_visits [] (trace_blocks [] d kf ctx fn u) = us ++ ws /\
      dyn_visit_map_V (dyn_kept (mm_kept fn fn')) R0' R0 us xs St m /\
      (frame_visits [] (trace_blocks [] d' (SUC n) ctx fn' v) = xs \/
       ?k' ds u' v'.
         2 * n <= k' /\
         mm_phase_rel (mm_kept fn fn')
           (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u' v' /\
         fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u' /\
         ws = frame_visits [] (trace_blocks [] ds k' ctx fn u') /\
         frame_visits [] (trace_blocks [] d' (SUC n) ctx fn' v) =
           xs ++ frame_visits [] (trace_blocks [] (SUC d') n ctx fn' v') /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,f,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
  Cases_on `kf` >> fs[] >> rename1 `2 * SUC n <= SUC kfuel` >>
  qpat_assum `fn = _` (SUBST1_TAC o SYM) >> qpat_assum `fn' = _` (SUBST1_TAC o SYM) >>
  `k <= 4` by decide_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ir_supply_covers_fn sk fn` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  `MEM bb fn.fn_blocks` by simp[MEM_LUPDATE] >>
  `bb_well_formed bb` by metis_tac[venomWfTheory.wf_function_def] >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_wf_last,venomWfTheory.wf_ssa_def] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mmSupplyWfProofsTheory.transform_block_mode_supply_label] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn0.fn_blocks)` by fs[venomWfTheory.wf_function_def,venomInstTheory.fn_labels_def] >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) bb.bb_instructions` by
    metis_tac[ctxLookupAgreeHelpersTheory.EVERY_fn_block] >>
  `mode = DloadMerge ==> bb' = bb` by
    metis_tac[mmLocalPayloadExecutionProofsTheory.mm_dload_mode_identity,pairTheory.PAIR_EQ] >>
  qabbrev_tac `gs = (scan_block phase_dfg mode bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups bb.bb_instructions gs` >>
  mp_tac (Q.INST [`cc` |-> `bb'`,`t` |-> `sk'`] mm_mode_copy_chunks_kept) >>
  impl_tac >- (simp[Abbr`gs`,Abbr`rs`] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`ns`,`chunk`] (map_every assume_tac o CONJUNCTS)) >>
  `EVERY (\i. i.inst_opcode = PHI ==> !v. MEM (Var v) i.inst_operands ==> v IN mm_kept fn fn') bb.bb_instructions` by
    (simp[NoAsms,EVERY_MEM] >> rpt strip_tac >>
     `chunk i = [i]` by
       (mp_tac mmLocalSafeExecutionProofsTheory.mm_local_copy_chunk_other_opcode >>
        impl_tac >- (simp[Abbr`gs`,Abbr`rs`] >> Cases_on `mode` >> fs[mode_copy_opcode_def,mode_load_opcode_def]) >>
        simp[NoAsms]) >>
     `v' IN mm_kept fn fn'` by metis_tac[] >> fs[]) >>
  `EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v IN mm_kept fn fn')
     (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
    (simp[NoAsms,EVERY_MEM] >> rpt strip_tac >>
     `phi_prefix_length bb.bb_instructions <= LENGTH bb.bb_instructions` by simp[venomExecProofsTheory.phi_prefix_length_le] >>
     qpat_assum `MEM i (TAKE _ _)` (mp_tac o REWRITE_RULE [MEM_EL]) >> simp[NoAsms,LENGTH_TAKE,EL_TAKE] >>
     strip_tac >> `LENGTH (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by simp[LENGTH_TAKE] >>
     `n' < phi_prefix_length bb.bb_instructions /\ n' < LENGTH bb.bb_instructions` by decide_tac >>
     `i = EL n' bb.bb_instructions` by metis_tac[EL_TAKE] >>
     `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
       metis_tac[EL_MEM,venomExecProofsTheory.phi_prefix_length_el_phi] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`is` |-> `bb.bb_instructions`,`js` |-> `bb'.bb_instructions`,`h` |-> `phi_prefix_length bb.bb_instructions`] mm_chunk_phi_entry) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp[NoAsms,venomExecProofsTheory.phi_prefix_length_le] >> rpt conj_tac
    >- (irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[venomWfTheory.bb_well_formed_def]) >>
    metis_tac[mmSupplyWfProofsTheory.apply_groups_inst_supply_phi_origin]) >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `fn`,`g` |-> `fn'`,`cb` |-> `bb'`,`bbs` |-> `fn0.fn_blocks`,`R'` |-> `R0'`,`R` |-> `R0`] mm_phase_entry_dispatch) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
    qpat_assum `fn = _` (SUBST1_TAC o SYM) >> qpat_assum `fn' = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac (qx_choosel_then [`b`,`c`,`sp`,`tp`,`z`,`t`] (map_every assume_tac o CONJUNCTS)))
  >- (qexistsl_tac [`[]`,`[]`,`[]`,`K F`,`K 0`] >> simp[NoAsms,dyn_visit_sim_roots_def] >> metis_tac[]) >>
  qabbrev_tac `us = frame_visits [] (trace_block [] (SUC d) n ctx fn b z)` >>
  qabbrev_tac `xs = frame_visits [] (trace_block [] (SUC d') n ctx fn' c t)` >>
  `(?St m. dyn_visit_map_V (dyn_kept (mm_kept fn fn')) R0' R0 us xs St m /\
      (xs <> [] ==> ~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1 /\ us <> [])) /\
    (FOLDL visit_step R0' xs).re_counts = (FOLDL visit_step R0 us).re_counts /\
    (FOLDL visit_step R0' xs).re_sites = (FOLDL visit_step R0 us).re_sites /\
    env_corr (dyn_kept (mm_kept fn fn')) I (FOLDL visit_step R0' xs).re_vars (FOLDL visit_step R0 us).re_vars /\
    (!v'. exec_block n ctx c t = OK v' ==> ?u'. exec_block n ctx b z = OK u' /\ state_equiv (COMPL (mm_kept fn fn')) u' v')` by
    (Cases_on `b = c`
     >- (`LIST_REL (\w v. visit_pair_ok (dyn_kept (mm_kept fn fn')) w v /\ visit_gap_ok (dyn_kept (mm_kept fn fn')) [] w [] v /\ (visit_stutter_ok v ==> visit_stutter_ok w)) xs us` by
           (simp[NoAsms,Abbr`xs`,Abbr`us`] >> qpat_assum `b = c` SUBST1_TAC >>
            irule (SRULE [] mm_same_block_kept_pairs) >> rpt conj_tac >> metis_tac[]) >>
         `LENGTH us = LENGTH xs` by metis_tac[LIST_REL_LENGTH] >>
         `result_equiv (COMPL (mm_kept fn fn')) (exec_block n ctx b z) (exec_block n ctx c t)` by
           (qpat_assum `b = c` SUBST1_TAC >> irule venomExecutionReplayPropsTheory.same_block_exec_result >>
            rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            `MEM c fn.fn_blocks /\ MEM c fn'.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
            simp[NoAsms] >> metis_tac[irSupplyTheory.fn_ir_vars_member,venomInstTheory.operand_var_in_inst_uses]) >>
         mp_tac (Q.SPECL [`xs`,`us`,`R0'`,`R0`] (Q.INST [`V` |-> `dyn_kept (mm_kept fn fn')`] mm_identity_pairs_roots)) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >> conj_tac
         >- (mp_tac (Q.INST [`f` |-> `fn`,`g` |-> `fn'`,`s` |-> `z`,`bb` |-> `c`,`d` |-> `SUC d`,`d'` |-> `SUC d'`,`fuel` |-> `n`,`R'` |-> `R0'`,`R` |-> `R0`] mm_same_block_kept_map) >>
             impl_tac >- metis_tac[] >> qpat_assum `b = c` SUBST1_TAC >> simp[NoAsms,Abbr`xs`,Abbr`us`] >>
             strip_tac >> qexistsl_tac [`K F`,`I`] >> simp[NoAsms] >> metis_tac[LENGTH_NIL]) >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> Cases_on `exec_block n ctx b z` >>
         qpat_x_assum `result_equiv _ _ _` mp_tac >> simp[NoAsms,stateEquivTheory.result_equiv_def,ASSUME ``exec_block n ctx c t = OK v'``]) >>
     `b = bb /\ c = bb' /\ mode <> DloadMerge` by metis_tac[] >>
     mp_tac (Q.INST [`s` |-> `z`,`fuel` |-> `n`,`d` |-> `SUC d`,`d'` |-> `SUC d'`,
       `is` |-> `bb.bb_instructions`,`h` |-> `phi_prefix_length bb.bb_instructions`,`R'` |-> `R0'`,`R` |-> `R0`] mm_mode_entered_fragment_map) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr`us`,Abbr`xs`,Abbr`gs`,Abbr`rs`] >> metis_tac[]) >> strip_tac >>
     `0 < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
     `m 0 < LENGTH us` by
       (qpat_assum `dyn_visit_sim_roots _ _ _ _ _ _ _`
          (mp_tac o Q.SPEC `0` o CONJUNCT1 o REWRITE_RULE[dyn_visit_sim_roots_def]) >> simp[]) >>
     `us <> []` by (CCONTR_TAC >> fs[]) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qexistsl_tac [`St`,`m`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `fn`,`g` |-> `fn'`,`s` |-> `z`,`k` |-> `kfuel`,
    `A` |-> `\u' v'. mm_phase_rel (mm_kept fn fn') (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u' v' /\
      fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u' /\ xs <> []`] mm_entered_block_fuel_split) >> BETA_TAC >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
    >- simp[NoAsms,Abbr`us`]
    >- simp[NoAsms,Abbr`xs`] >>
    rpt strip_tac >> qpat_assum `!v'. exec_block n ctx c t = OK v' ==> _` (qspec_then `v'` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> disch_then (qx_choose_then `u'` strip_assume_tac) >>
    `~u'.vs_halted` by metis_tac[venomExecProofsTheory.exec_block_OK_not_halted] >>
    `run_block n ctx b u = OK u'` by metis_tac[venomExecProofsTheory.run_block_OK_eq_exec_block] >>
    `fn_entry_inv (\C f i t. frame_reach C f s0 i t) ctx fn u'` by
      (irule mm_source_entry_step >> metis_tac[]) >>
    `LENGTH u'.vs_call_ctx.cc_calldata < dimword (:256)` by metis_tac[venomExecProofsTheory.exec_block_preserves_call_ctx] >>
    `xs <> []` by
      (`?i. get_instruction c t.vs_inst_idx = SOME i` by
         (Cases_on `get_instruction c t.vs_inst_idx` >> simp[] >> qpat_x_assum `exec_block n ctx c t = OK v'` mp_tac >> simp[Once venomExecSemanticsTheory.exec_block_def]) >>
       mp_tac (Q.INST [`s` |-> `t`,`p` |-> `[]`,`d` |-> `SUC d'`,`fuel` |-> `n`,`fn` |-> `fn'`,`bb` |-> `c`,`inst` |-> `i`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
       impl_tac >- first_assum ACCEPT_TAC >> simp[NoAsms,Abbr`xs`]) >>
    qexists_tac `u'` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `ws` (CONJUNCTS_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac (qx_choosel_then [`u'`,`v'`] strip_assume_tac)))) >>
  qpat_assum `fn = _` (SUBST1_TAC o SYM) >> qpat_assum `fn' = _` (SUBST1_TAC o SYM) >>
  qexistsl_tac [`us`,`xs`,`ws`,`St`,`m`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `dyn_visit_sim_roots _ _ _ St m us xs` mp_tac >> simp[NoAsms])
  >- (disj1_tac >> first_assum ACCEPT_TAC)
  >- (qpat_assum `dyn_visit_sim_roots _ _ _ St m us xs` mp_tac >> simp[NoAsms]) >>
  disj2_tac >> qexistsl_tac [`kfuel`,`SUC d`,`u'`,`v'`] >>
  `~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1 /\ us <> []` by metis_tac[] >>
  `0 < LENGTH us` by (Cases_on `us` >> fs[]) >>
  `SUC (m (LENGTH xs - 1)) = LENGTH us` by decide_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
  >- (qpat_assum `env_corr _ I (FOLDL visit_step R0' xs).re_vars _` mp_tac >> simp[NoAsms]) >>
  qpat_assum `SUC (m (LENGTH xs - 1)) = LENGTH us` SUBST1_TAC >> simp[DROP_LENGTH_NIL]
QED

(* One block, a copy phase: mm_local_mode_function_correct's step.  Its
   block is mm_local_copy_execution_chunks' chunk map FLAT (MAP chunk is),
   each chunk an apply_groups_inst_supply output; the per-case steps below
   are its chunks. *)
Theorem mm_mode_phase_visit_sim:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn) ==>
  !fuel'. ?fuel St m.
    dyn_visit_sim_roots (dyn_kept (mm_kept fn fn')) empty_roots empty_roots St m
      (frame_visits [] (trace_function fuel ctx fn s))
      (frame_visits [] (trace_function fuel' ctx fn' s))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k <= 4` by decide_tac >>
  `fn_entry_label fn = fn_entry_label fn0` by metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  `mm_local_phase phase_dfg (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) (bb,sk) = (bb',sk')` by
    (qpat_assum `EL k _ = SOME mode` (fn th => simp[NoAsms,th,mmLocalPrefixTheory.mm_local_phase_def]) >> first_assum ACCEPT_TAC) >>
  `fn_entry_label fn' = fn_entry_label fn` by metis_tac[mmLocalStructureProofsTheory.mm_local_phase_structure] >>
  `fn_entry_inv (\C f i t. frame_reach C f s i t) ctx fn s` by
    (simp[contextCodegenRelTheory.fn_entry_inv_def] >> rpt strip_tac >>
     irule (cj 1 o1PassLiftTheory.frame_reach_rules) >> simp[]) >>
  `fn_entry_label fn = SOME s.vs_current_bb /\ s.vs_inst_idx = 0` by metis_tac[o1PassLiftTheory.fn_entry_state_def] >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def] >>
  gen_tac >> qexists_tac `2 * fuel'` >>
  mp_tac (Q.INST [`V` |-> `dyn_kept (mm_kept fn fn')`,`A` |-> `\R' R u v. mm_phase_rel (mm_kept fn fn') R' R u v /\
        fn_entry_inv (\C f i t. frame_reach C f s i t) ctx fn u`,
     `p` |-> `[]`,`C` |-> `ctx`,`f` |-> `fn`,`g` |-> `fn'`] dyn_visit_run_fold_V) >>
  impl_tac >- (BETA_TAC >> mp_tac (Q.INST [`fn0` |-> `fn0`,`supply` |-> `supply`,`index` |-> `index`,`k` |-> `k`,
       `bb` |-> `bb`,`sk` |-> `sk`,`bb'` |-> `bb'`,`sk'` |-> `sk'`,`phase_dfg` |-> `phase_dfg`,
       `mode` |-> `mode`,`fn` |-> `fn`,`fn'` |-> `fn'`,`ctx` |-> `ctx`,`s0` |-> `s`] mm_mode_phase_block_pair) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms,CONJ_ASSOC]) >>
  disch_then (qspecl_then [`fuel'`,`2 * fuel'`,`0`,`0`,`s`,`s`,`empty_roots`,`empty_roots`] mp_tac) >>
  simp[empty_roots_def,env_corr_def,finite_mapTheory.FLOOKUP_EMPTY,stateEquivProofsTheory.state_equiv_refl] >> BETA_TAC >> metis_tac[]
QED


Triviality mm_zero_entered_fragment_map:
  wf_ssa fn0 /\ wf_function fn0 /\ fn_inst_wf fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ bb = EL index fn0.fn_blocks /\ is = bb.bb_instructions /\
  transform_block_memzero_supply (dfg_build_function fn0) supply bb = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn0 s0 /\ LENGTH s0.vs_call_ctx.cc_calldata < dimword (:256) /\
  zero_source_entry ctx fn0 s0 u /\ lookup_block u.vs_current_bb fn0.fn_blocks = SOME bb /\
  eval_phis u is = OK sp /\ h = phi_prefix_length is /\ h = phi_prefix_length bb'.bb_instructions /\
  s = sp with vs_inst_idx := h /\ t.vs_inst_idx = h /\
  lookup_block s.vs_current_bb fn0.fn_blocks = SOME bb /\ lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn0) /\
  mm_phase_rel (mm_kept fn0 fn') R' R s t /\
  us = frame_visits [] (trace_block [] d fuel ctx fn0 bb s) /\
  xs = frame_visits [] (trace_block [] d' fuel ctx fn' bb' t) ==>
  (?St m. dyn_visit_map_V (dyn_kept (mm_kept fn0 fn')) R' R us xs St m /\
    xs <> [] /\ ~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1) /\
  (FOLDL visit_step R' xs).re_counts = (FOLDL visit_step R us).re_counts /\
  (FOLDL visit_step R' xs).re_sites = (FOLDL visit_step R us).re_sites /\
  env_corr (dyn_kept (mm_kept fn0 fn')) I (FOLDL visit_step R' xs).re_vars (FOLDL visit_step R us).re_vars /\
  (!v'. exec_block fuel ctx bb' t = OK v' ==> ?u'. exec_block fuel ctx bb s = OK u' /\
    state_equiv (COMPL (mm_kept fn0 fn')) u' v')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`t0` |-> `t`] mm_zero_phase_stopping_prefix) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`n`,`H`,`ns`,`rs`,`xfm`,`out`,`es`,`tn`] (map_every assume_tac o CONJUNCTS)) >>
  `MEM bb fn0.fn_blocks /\ ALL_DISTINCT (MAP (\i. i.inst_id) is)` by
    metis_tac[EL_MEM,venomWfTheory.wf_function_def,venomFnInstsProofsTheory.fn_inst_ids_block_distinct] >>
  `ALL_DISTINCT is` by metis_tac[ALL_DISTINCT_MAP] >>
  qpat_x_assum `xfm = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`out` |-> `bb'.bb_instructions`] mm_zero_chunk_supply) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `chunk` strip_assume_tac) >>
  `FLAT (MAP chunk (TAKE h is)) = TAKE h is` by metis_tac[pairTheory.FST] >>
  `h <= LENGTH is /\ LENGTH (TAKE h is) = h` by (`h <= LENGTH is` by decide_tac >> simp[LENGTH_TAKE]) >>
  `!q oq eq. h <= q /\ q <= n /\ mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply (TAKE q is) =
       (TAKE h is ++ oq,eq) ==> oq = FLAT (MAP chunk (TAKE (q-h) (DROP h is)))` by
    (rpt strip_tac >> `TAKE q is = TAKE h is ++ TAKE (q-h) (DROP h is)` by metis_tac[TAKE_SUM,SUB_ADD,ADD_COMM] >>
     `FLAT (MAP chunk (TAKE q is)) = TAKE h is ++ FLAT (MAP chunk (TAKE (q-h) (DROP h is)))` by
       (qpat_x_assum `TAKE q is = _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
        simp[NoAsms,MAP_APPEND,FLAT_APPEND] >> metis_tac[]) >>
     metis_tac[pairTheory.FST,APPEND_11]) >>
  mp_tac (Q.INST [`cc` |-> `bb'`,`f` |-> `fn0`,`g` |-> `fn'`,`p` |-> `[]`,`t0` |-> `t`,
    `Q` |-> `\q z. z.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE q is))) /\
       state_equiv (COMPL (mm_kept fn0 fn')) ((H q) with <|vs_memory := z.vs_memory; vs_inst_idx := z.vs_inst_idx|>) z`]
      mm_stopping_prefix_certificate_visits) >> BETA_TAC >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[]
    >- metis_tac[EL_MEM,pairTheory.FST]
    >- (rpt strip_tac >> qpat_assum `!q. h <= q /\ q <= n ==> ?out es t'. _` (qspec_then `q` mp_tac) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
        metis_tac[pairTheory.FST,venomExecutionReplayPropsTheory.mm_local_safe_exec_prefix_erase])
    >- (qpat_assum `!i. MEM i is ==> chunk i <> [] /\ _` (qspec_then `EL n is` mp_tac) >>
        impl_tac >- metis_tac[EL_MEM] >> strip_tac >> metis_tac[pairTheory.PAIR_EQ]) >>
    qpat_assum `!q oq eq. _ ==> oq = _` (qspecl_then [`n`,`out`,`es`] mp_tac) >>
    impl_tac >- (simp[NoAsms] >> metis_tac[]) >> strip_tac >>
    metis_tac[venomExecutionReplayPropsTheory.mm_local_safe_exec_prefix_erase]) >>
  disch_then (qx_choose_then `fragments` (map_every assume_tac o CONJUNCTS)) >>
  `!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v IN mm_kept fn0 fn'` by
    (rpt strip_tac >> irule mm_zero_kept_operand >> simp[] >> metis_tac[]) >>
  `!v. v IN mm_kept fn0 fn' ==> MEM v supply.irs_used_vars` by
    fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) is` by
    (qpat_assum `EVERY _ (fn_insts fn0)` mp_tac >> simp[NoAsms,EVERY_MEM] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  mp_tac (Q.INST [`f` |-> `fn0`,`g` |-> `fn'`,`cb` |-> `bb'`] mm_zero_fragment_fold) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[]
    >- (rpt strip_tac >> fs[venomWfTheory.fn_inst_wf_def,EVERY_MEM] >> metis_tac[])
    >- (rpt gen_tac >> strip_tac >>
        `inst_wf i` by (fs[venomWfTheory.fn_inst_wf_def,EVERY_MEM] >> metis_tac[]) >>
        qpat_assum `!i. MEM i is ==> chunk i <> [] /\ _` (qspec_then `i` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> asm_rewrite_tac[] >>
        metis_tac[])
    >- metis_tac[mm_zero_group_opcodes]
    >- (irule rich_listTheory.EVERY_TAKE >> simp[NoAsms,EVERY_MEM] >>
        fs[] >> metis_tac[]) >>
    rpt strip_tac
    >- (qpat_assum `!j. j < LENGTH fragments ==> ?tj. _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qx_choose_then `tj` (map_every assume_tac o CONJUNCTS)) >> qexists_tac `tj` >>
        `h <= h+j /\ h+j <= n` by decide_tac >>
        `(H (h+j)).vs_current_bb = bb.bb_label /\ (H (h+j)).vs_inst_idx = h+j` by metis_tac[] >>
        `s.vs_current_bb = bb.bb_label /\ t.vs_current_bb = bb'.bb_label` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
        `(H (h+j)).vs_current_bb = tj.vs_current_bb /\ (H (h+j)).vs_prev_bb = tj.vs_prev_bb` by
          fs[stateEquivTheory.state_equiv_def] >>
        `bb'.bb_label = bb.bb_label` by metis_tac[mmSupplyWfProofsTheory.transform_block_memzero_supply_label] >>
        `mm_local_nonmemory_frame (H (h+j)) = mm_local_nonmemory_frame tj` by
          (qpat_assum `state_equiv _ _ tj` (mp_tac o AP_TERM ``\z:venom_state. z with <|vs_memory := []; vs_inst_idx := 0|>`` o CONJUNCT2 o REWRITE_RULE [stateEquivTheory.state_equiv_frame]) >>
           simp[NoAsms,stateFrameTheory.state_frame_def,mmLocalMem2MemProofsTheory.mm_local_nonmemory_frame_def]) >>
        qpat_assum `state_equiv _ _ tj` (mp_tac o CONJUNCT1 o REWRITE_RULE [stateEquivTheory.state_equiv_frame]) >>
        simp[NoAsms,venomStateTheory.lookup_var_def] >> strip_tac >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
        >- metis_tac[]
        >- metis_tac[]) >>
    `t'.vs_current_bb = s'.vs_current_bb` by
      metis_tac[venomExecProofsTheory.lookup_block_label,mmSupplyWfProofsTheory.transform_block_memzero_supply_label] >>
    `lookup_block s'.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
    `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) bb.bb_instructions` by metis_tac[] >>
    FIRST [MATCH_MP_TAC (Q.INST [`f` |-> `fn0`,`bb` |-> `bb`,`tb` |-> `bb'`,`su` |-> `supply`,
      `su'` |-> `supply'`,`dfg` |-> `dfg_build_function fn0`,`s` |-> `s'`,`i` |-> `i`] mm_decode_read_shift),
      MATCH_MP_TAC (Q.INST [`f` |-> `fn0`,`bb` |-> `bb`,`tb` |-> `bb'`,`su` |-> `supply`,
      `su'` |-> `supply'`,`dfg` |-> `dfg_build_function fn0`,`s` |-> `s'`,`i` |-> `i`] mm_revert_forward_shift)] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    TRY (disj1_tac >> qexists_tac `index` >> rpt conj_tac) >>
    TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  strip_tac >>
  `LENGTH us = SUC (n-h)` by metis_tac[LENGTH_GENLIST] >>
  `us <> []` by (CCONTR_TAC >> fs[]) >>
  `xs = FLAT fragments` by metis_tac[] >>
  `?St m. dyn_visit_map_V (dyn_kept (mm_kept fn0 fn')) R' R us xs St m /\
      xs <> [] /\ ~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1` by
    (mp_tac (Q.SPECL [`us`,`fragments`,`R'`,`R`]
       (Q.INST [`V` |-> `dyn_kept (mm_kept fn0 fn')`] mm_visit_chunk_fold)) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `xs = FLAT fragments` (fn th => REWRITE_TAC[GSYM th]) >> qpat_assum `us <> []` (fn th => simp[NoAsms,th])) >>
  mp_tac (Q.SPECL [`us`,`fragments`,`R'`,`R`]
    (Q.INST [`V` |-> `dyn_kept (mm_kept fn0 fn')`] mm_visit_chunks_roots)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `xs = FLAT fragments` (assume_tac o SYM) >>
  qpat_assum `FLAT fragments = xs` (fn th => REWRITE_TAC[th]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qexistsl_tac [`St`,`m`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >> Cases_on `exec_block fuel ctx bb s` >>
  qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
  qpat_assum `exec_block fuel ctx bb' t = OK v'` (fn th => simp[NoAsms,th,stateEquivTheory.lift_result_def]) >>
  `v.vs_inst_idx = 0 /\ v'.vs_inst_idx = 0` by metis_tac[venomExecProofsTheory.exec_block_OK_inst_idx_0] >>
  `v with vs_inst_idx := 0 = v /\ v' with vs_inst_idx := 0 = v'` by simp[venomStateTheory.venom_state_component_equality] >>
  asm_rewrite_tac[]
QED

Theorem mm_zero_phase_block_pair:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  transform_block_memzero_supply (dfg_build_function fn0) supply
    (EL index fn0.fn_blocks) = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn0 s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn0) ==>
  !n kf d d' u v R0' R0.
    2 * SUC n <= kf /\ zero_phase_rel ctx fn0 s (mm_kept fn0 fn') R0' R0 u v ==>
    ?us xs ws St m.
      frame_visits [] (trace_blocks [] d kf ctx fn0 u) = us ++ ws /\
      dyn_visit_map_V (dyn_kept (mm_kept fn0 fn')) R0' R0 us xs St m /\
      (frame_visits [] (trace_blocks [] d' (SUC n) ctx fn' v) = xs \/
       ?k' ds u' v'.
         2 * n <= k' /\
         zero_phase_rel ctx fn0 s (mm_kept fn0 fn')
           (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u' v' /\
         ws = frame_visits [] (trace_blocks [] ds k' ctx fn0 u') /\
         frame_visits [] (trace_blocks [] d' (SUC n) ctx fn' v) =
           xs ++ frame_visits [] (trace_blocks [] (SUC d') n ctx fn' v') /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,f,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
  Cases_on `kf` >> fs[] >> rename1 `2 * SUC n <= SUC k` >>
  qabbrev_tac `bb = EL index fn0.fn_blocks` >>
  `MEM bb fn0.fn_blocks /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\ bb_well_formed bb` by
    metis_tac[EL_MEM,venomWfTheory.wf_function_def,venomFnInstsProofsTheory.fn_inst_ids_block_distinct] >>
  `ALL_DISTINCT bb.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
  Cases_on `memzero_group_edits (scan_block_memzero (dfg_build_function fn0) bb).mz_flushed` >> rename1 `_ = (ns,rs)` >>
  `mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply bb.bb_instructions = (bb'.bb_instructions,supply')` by
    (Cases_on `mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply bb.bb_instructions` >>
     rename1 `mm_flat_map_supply _ _ _ = (out,es)` >>
     `transform_block_memzero_supply (dfg_build_function fn0) supply bb = (bb',supply')` by metis_tac[markerTheory.Abbrev_def] >>
     qpat_assum `transform_block_memzero_supply _ _ bb = _` mp_tac >>
     qpat_assum `memzero_group_edits _ = _` (fn th => simp[NoAsms,transform_block_memzero_supply_def,th]) >>
     qpat_assum `mm_flat_map_supply _ _ _ = _` (fn th => simp[NoAsms,th]) >> strip_tac >> qpat_assum `_ = bb'` (fn th => simp[NoAsms,GSYM th])) >>
  `mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) =
    (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions,supply)` by metis_tac[mmLocalZeroWindowProofsTheory.mm_zero_window_phi_prefix] >>
  mp_tac (Q.INST [`is` |-> `bb.bb_instructions`,`out` |-> `bb'.bb_instructions`] mm_zero_chunk_supply) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `chunk` strip_assume_tac) >>
  mp_tac (Q.INST [`is` |-> `bb.bb_instructions`,`js` |-> `bb'.bb_instructions`,`h` |-> `phi_prefix_length bb.bb_instructions`] mm_chunk_phi_entry) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp[NoAsms,venomExecProofsTheory.phi_prefix_length_le] >> rpt conj_tac
    >- metis_tac[pairTheory.FST]
    >- (irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[venomWfTheory.bb_well_formed_def]) >>
    metis_tac[mmSupplyWfProofsTheory.apply_memzero_inst_supply_phi_origin]) >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn0.fn_blocks)` by fs[venomWfTheory.wf_function_def,venomInstTheory.fn_labels_def] >>
  `fn0.fn_blocks = LUPDATE bb index fn0.fn_blocks /\ bb'.bb_label = bb.bb_label` by
    (simp[Abbr`bb`,LUPDATE_SAME] >> metis_tac[mmSupplyWfProofsTheory.transform_block_memzero_supply_label]) >>
  mp_tac (Q.INST [`f` |-> `fn0`,`g` |-> `fn'`,`cb` |-> `bb'`,`bbs` |-> `fn0.fn_blocks`,`R'` |-> `R0'`,`R` |-> `R0`] mm_phase_entry_dispatch) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr`bb`] >>
    simp[NoAsms,EVERY_MEM] >> rpt strip_tac >>
    mp_tac (Q.INST [`b` |-> `EL index fn0.fn_blocks`,`v` |-> `z`] mm_zero_kept_operand) >>
    simp[] >> metis_tac[EL_MEM]) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac (qx_choosel_then [`b`,`c`,`sp`,`tp`,`z`,`t`] (map_every assume_tac o CONJUNCTS)))
  >- (qexistsl_tac [`[]`,`[]`,`[]`,`K F`,`K 0`] >> simp[NoAsms,dyn_visit_sim_roots_def] >> metis_tac[]) >>
  qpat_x_assum `fn0.fn_blocks = LUPDATE _ _ _` kall_tac >>
  qabbrev_tac `us = frame_visits [] (trace_block [] (SUC d) n ctx fn0 b z)` >>
  qabbrev_tac `xs = frame_visits [] (trace_block [] (SUC d') n ctx fn' c t)` >>
  `(?St m. dyn_visit_map_V (dyn_kept (mm_kept fn0 fn')) R0' R0 us xs St m /\
      (xs <> [] ==> ~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1 /\ us <> [])) /\
    (FOLDL visit_step R0' xs).re_counts = (FOLDL visit_step R0 us).re_counts /\
    (FOLDL visit_step R0' xs).re_sites = (FOLDL visit_step R0 us).re_sites /\
    env_corr (dyn_kept (mm_kept fn0 fn')) I (FOLDL visit_step R0' xs).re_vars (FOLDL visit_step R0 us).re_vars /\
    (!v'. exec_block n ctx c t = OK v' ==> ?u'. exec_block n ctx b z = OK u' /\ state_equiv (COMPL (mm_kept fn0 fn')) u' v')` by
    (Cases_on `b = c`
     >- (`LIST_REL (\w v. visit_pair_ok (dyn_kept (mm_kept fn0 fn')) w v /\ visit_gap_ok (dyn_kept (mm_kept fn0 fn')) [] w [] v /\ (visit_stutter_ok v ==> visit_stutter_ok w)) xs us` by
           (simp[NoAsms,Abbr`xs`,Abbr`us`] >> qpat_assum `b = c` SUBST1_TAC >>
            irule (SRULE [] mm_same_block_kept_pairs) >> rpt conj_tac >> metis_tac[]) >>
         `LENGTH us = LENGTH xs` by metis_tac[LIST_REL_LENGTH] >>
         `result_equiv (COMPL (mm_kept fn0 fn')) (exec_block n ctx b z) (exec_block n ctx c t)` by
           (qpat_assum `b = c` SUBST1_TAC >> irule venomExecutionReplayPropsTheory.same_block_exec_result >>
            rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            `MEM c fn0.fn_blocks /\ MEM c fn'.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
            simp[NoAsms] >> metis_tac[irSupplyTheory.fn_ir_vars_member,venomInstTheory.operand_var_in_inst_uses]) >>
         mp_tac (Q.SPECL [`xs`,`us`,`R0'`,`R0`] (Q.INST [`V` |-> `dyn_kept (mm_kept fn0 fn')`] mm_identity_pairs_roots)) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >> conj_tac
         >- (mp_tac (Q.INST [`f` |-> `fn0`,`g` |-> `fn'`,`s` |-> `z`,`bb` |-> `c`,`d` |-> `SUC d`,`d'` |-> `SUC d'`,`fuel` |-> `n`,`R'` |-> `R0'`,`R` |-> `R0`] mm_same_block_kept_map) >>
             impl_tac >- metis_tac[] >> qpat_assum `b = c` SUBST1_TAC >> simp[NoAsms,Abbr`xs`,Abbr`us`] >>
             strip_tac >> qexistsl_tac [`K F`,`I`] >> simp[NoAsms] >> metis_tac[LENGTH_NIL]) >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> Cases_on `exec_block n ctx b z` >>
         qpat_x_assum `result_equiv _ _ _` mp_tac >> simp[NoAsms,stateEquivTheory.result_equiv_def,ASSUME ``exec_block n ctx c t = OK v'``]) >>
     `b = bb /\ c = bb'` by metis_tac[] >>
     mp_tac (Q.INST [`s0` |-> `s`,`s` |-> `z`,`fuel` |-> `n`,`d` |-> `SUC d`,`d'` |-> `SUC d'`,
       `is` |-> `bb.bb_instructions`,`h` |-> `phi_prefix_length bb.bb_instructions`,`R'` |-> `R0'`,`R` |-> `R0`] mm_zero_entered_fragment_map) >>
     impl_tac >- (simp[Abbr`xs`,Abbr`us`,Abbr`bb`] >> metis_tac[]) >> strip_tac >>
     `0 < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
     `m 0 < LENGTH us` by
       (qpat_assum `dyn_visit_sim_roots _ _ _ _ _ _ _`
          (mp_tac o Q.SPEC `0` o CONJUNCT1 o REWRITE_RULE[dyn_visit_sim_roots_def]) >> simp[]) >>
     `us <> []` by (CCONTR_TAC >> fs[]) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qexistsl_tac [`St`,`m`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `fn0`,`g` |-> `fn'`,`s` |-> `z`,
    `A` |-> `\u' v'. zero_phase_rel ctx fn0 s (mm_kept fn0 fn') (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u' v' /\ xs <> []`] mm_entered_block_fuel_split) >> BETA_TAC >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
    >- simp[NoAsms,Abbr`us`]
    >- simp[NoAsms,Abbr`xs`] >>
    rpt strip_tac >> qpat_assum `!v'. exec_block n ctx c t = OK v' ==> _` (qspec_then `v'` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> disch_then (qx_choose_then `u'` strip_assume_tac) >>
    `~u'.vs_halted` by metis_tac[venomExecProofsTheory.exec_block_OK_not_halted] >>
    `run_block n ctx b u = OK u'` by metis_tac[venomExecProofsTheory.run_block_OK_eq_exec_block] >>
    `zero_source_entry ctx fn0 s u'` by
      (mp_tac (Q.INST [`fn` |-> `fn0`,`s0` |-> `s`,`u` |-> `u`,`u'` |-> `u'`,`bb` |-> `b`,`fuel` |-> `n`] zero_source_entry_step) >>
       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
    `LENGTH u'.vs_call_ctx.cc_calldata < dimword (:256)` by metis_tac[venomExecProofsTheory.exec_block_preserves_call_ctx] >>
    `xs <> []` by
      (`?i. get_instruction c t.vs_inst_idx = SOME i` by
         (Cases_on `get_instruction c t.vs_inst_idx` >> simp[] >> qpat_x_assum `exec_block n ctx c t = OK v'` mp_tac >> simp[Once venomExecSemanticsTheory.exec_block_def]) >>
       mp_tac (Q.INST [`s` |-> `t`,`p` |-> `[]`,`d` |-> `SUC d'`,`fuel` |-> `n`,`fn` |-> `fn'`,`bb` |-> `c`,`inst` |-> `i`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
       impl_tac >- first_assum ACCEPT_TAC >> simp[NoAsms,Abbr`xs`]) >>
    qexists_tac `u'` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `ws` (CONJUNCTS_THEN2 assume_tac
    (DISJ_CASES_THEN2 assume_tac (qx_choosel_then [`u'`,`v'`] strip_assume_tac)))) >>
  qpat_assum `fn' = _` (SUBST1_TAC o SYM) >>
  qexistsl_tac [`us`,`xs`,`ws`,`St`,`m`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `dyn_visit_sim_roots _ _ _ St m us xs` mp_tac >> simp[NoAsms])
  >- (disj1_tac >> first_assum ACCEPT_TAC)
  >- (qpat_assum `dyn_visit_sim_roots _ _ _ St m us xs` mp_tac >> simp[NoAsms]) >>
  disj2_tac >> qexistsl_tac [`k`,`SUC d`,`u'`,`v'`] >>
  `~St (LENGTH xs - 1) /\ m (LENGTH xs - 1) = LENGTH us - 1 /\ us <> []` by metis_tac[] >>
  `0 < LENGTH us` by (Cases_on `us` >> fs[]) >>
  `SUC (m (LENGTH xs - 1)) = LENGTH us` by decide_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
  >- (qpat_assum `env_corr _ I (FOLDL visit_step R0' xs).re_vars _` mp_tac >> simp[NoAsms]) >>
  qpat_assum `SUC (m (LENGTH xs - 1)) = LENGTH us` SUBST1_TAC >> simp[DROP_LENGTH_NIL]
QED


(* One block, the memzero phase: mm_local_zero_function_correct's step. *)
Theorem mm_zero_phase_visit_sim:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  transform_block_memzero_supply (dfg_build_function fn0) supply
    (EL index fn0.fn_blocks) = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn0 s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn0) ==>
  !fuel'. ?fuel St m.
    dyn_visit_sim_roots (dyn_kept (mm_kept fn0 fn')) empty_roots empty_roots St m
      (frame_visits [] (trace_function fuel ctx fn0 s))
      (frame_visits [] (trace_function fuel' ctx fn' s))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_local_prefix fn0 supply index 1 = (bb',supply')` by
    (mp_tac (Q.INST [`k` |-> `0`,`fn0` |-> `fn0`,`supply` |-> `supply`,`index` |-> `index`]
       mmLocalStructureProofsTheory.mm_local_prefix_suc) >>
     simp[mmLocalPrefixTheory.mm_local_prefix_zero,mmLocalPrefixTheory.mm_local_prefix_dfg_def,
          mmLocalPrefixTheory.mm_local_prefix_state_def,mmLocalPrefixTheory.mm_local_phase_def]) >>
  `fn_entry_label fn' = fn_entry_label fn0` by
    (mp_tac (Q.INST [`k` |-> `1`,`bb` |-> `bb'`,`sk` |-> `supply'`,`fn` |-> `fn'`]
        mmLocalStructureProofsTheory.mm_local_prefix_structure) >> simp[]) >>
  `fn_entry_label fn0 = SOME s.vs_current_bb /\ s.vs_inst_idx = 0` by
    fs[o1PassLiftTheory.fn_entry_state_def] >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def] >>
  gen_tac >> qexists_tac `2 * fuel'` >>
  mp_tac (Q.INST [`V` |-> `dyn_kept (mm_kept fn0 fn')`,`A` |-> `zero_phase_rel ctx fn0 s (mm_kept fn0 fn')`,
    `p` |-> `[]`,`C` |-> `ctx`,`f` |-> `fn0`,`g` |-> `fn'`] dyn_visit_run_fold_V) >>
  impl_tac >- (BETA_TAC >> mp_tac (Q.INST [`fn0` |-> `fn0`,`supply` |-> `supply`,`index` |-> `index`,
    `bb'` |-> `bb'`,`supply'` |-> `supply'`,`fn'` |-> `fn'`,`ctx` |-> `ctx`,`s` |-> `s`]
      mm_zero_phase_block_pair) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  disch_then (qspecl_then [`fuel'`,`2 * fuel'`,`0`,`0`,`s`,`s`,`empty_roots`,`empty_roots`] mp_tac) >>
  `zero_phase_rel ctx fn0 s (mm_kept fn0 fn') empty_roots empty_roots s s` by metis_tac[zero_phase_rel_init] >>
  BETA_TAC >> simp[] >> metis_tac[]
QED

Triviality mm_prefix_guard:
  !k fn0 supply index bb sk.
    k <= 4 /\ fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
    ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
    mm_local_prefix fn0 supply index k = (bb,sk) /\ fn_entry_state fn0 s /\
    LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn0) /\
    dyn_sep_guard ctx fn0 s ==>
    dyn_sep_guard ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s /\
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks))
Proof
  Induct >- simp[mmLocalPrefixTheory.mm_local_prefix_zero,LUPDATE_SAME] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < 4 /\ k <= 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >> rename1 `_ = (b,st)` >>
  first_x_assum (qspecl_then [`fn0`,`supply`,`index`,`b`,`st`] mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `mid = fn0 with fn_blocks := LUPDATE b index fn0.fn_blocks` >>
  qabbrev_tac `dst = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks` >>
  qabbrev_tac `phase_dfg = mm_local_prefix_dfg fn0 supply index k` >>
  `mm_dfg_matches phase_dfg (fn_insts mid)` by
    (simp[Abbr`phase_dfg`,Abbr`mid`] >> metis_tac[mmSupplySsaProofsTheory.mm_local_prefix_dfg_matches,venomWfTheory.wf_ssa_def]) >>
  `fn_entry_label mid = fn_entry_label fn0` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_structure] >>
  `fn_entry_state mid s` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `mm_local_phase phase_dfg (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) (b,st) = (bb,sk)` by
    metis_tac[mmLocalStructureProofsTheory.mm_local_prefix_suc] >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts mid)` by
    simp[Abbr`mid`] >>
  qsuff_tac `dyn_sep_guard ctx dst s /\
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts dst)` >- simp[Abbr`dst`] >>
  conj_tac >-
    (Cases_on `k = 0`
     >- (gvs[mmLocalPrefixTheory.mm_local_prefix_zero,mmLocalPrefixTheory.mm_local_phase_def,
             mmLocalPrefixTheory.mm_local_prefix_dfg_def,mmLocalPrefixTheory.mm_local_prefix_state_def,Abbr`phase_dfg`] >>
         metis_tac[mm_zero_phase_visit_sim,dyn_sep_guard_transport]) >>
     `?mode. EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode` by
       (`k = 1 \/ k = 2 \/ k = 3` by decide_tac >> fs[]) >>
     `transform_block_mode_supply phase_dfg mode st b = (bb,sk)` by fs[mmLocalPrefixTheory.mm_local_phase_def] >>
     metis_tac[mm_mode_phase_visit_sim,dyn_sep_guard_transport]) >>
  mp_tac (Q.INST [`bb` |-> `b`,`sk` |-> `st`,`bb'` |-> `bb`,`sk'` |-> `sk`,
    `fn` |-> `mid`,`fn'` |-> `dst`] mmLocalPayloadExecutionProofsTheory.mm_local_phase_no_dload) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr`mid`,Abbr`dst`,Abbr`phase_dfg`]) >>
  simp[NoAsms]
QED

Triviality mm_guard_supply_step:
  fn_inst_wf f /\ wf_function f /\ wf_ssa f /\ all_reachable f /\
  ir_supply_covers_fn su f /\ fn_entry_state f s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) /\
  dyn_sep_guard ctx f s /\ supply_step (f,su) n = (g,t) ==>
  fn_inst_wf g /\ wf_function g /\ wf_ssa g /\ all_reachable g /\
  ir_supply_covers_fn t g /\ fn_entry_state g s /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts g) /\ dyn_sep_guard ctx g s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `n < LENGTH f.fn_blocks`
  >- (`FILTER (\i. i.inst_opcode = DLOAD) (EL n f.fn_blocks).bb_instructions = []` by
       (`MEM (EL n f.fn_blocks) f.fn_blocks` by simp[EL_MEM] >>
        drule_all ctxLookupAgreeHelpersTheory.EVERY_fn_block >> simp[FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]) >>
      qpat_x_assum `supply_step _ _ = _` mp_tac >>
      simp[mmSupplyWfProofsTheory.supply_step_def] >>
      Cases_on `transform_block_supply (dfg_build_function f) su (EL n f.fn_blocks)` >>
      rename1 `_ = (cc,st)` >> simp[] >> strip_tac >>
      `mm_local_prefix f su n 4 = (cc,t)` by metis_tac[mmLocalPrefixTheory.mm_local_supply_prefix] >>
      mp_tac (Q.INST [`k` |-> `4`,`fn0` |-> `f`,`supply` |-> `su`,`index` |-> `n`,`bb` |-> `cc`,`sk` |-> `t`,`fn` |-> `g`]
        mmLocalStructureProofsTheory.mm_local_prefix_structure) >> simp[] >> strip_tac >>
      `fn_entry_state g s` by fs[o1PassLiftTheory.fn_entry_state_def] >>
      mp_tac (Q.SPECL [`4`,`f`,`su`,`n`,`cc`,`t`] mm_prefix_guard) >> simp[]) >>
  fs[mmSupplyWfProofsTheory.supply_step_def]
QED

(* ===== The guard through the landed transform's steps ===== *)

(* The landed proof (mm_visit_fold_correct, mm_local_prefix_correct) takes
   the pass one block and one phase at a time: memzero, then CalldataMerge,
   DloadMerge and Mem2Mem, each a function step changing one block.  The
   guard follows the same fold, transported over each step's visit
   simulation by dyn_sep_guard_transport. *)
Theorem mm_dyn_sep_guard_fold:
  fn_inst_wf f /\ wf_function f /\ wf_ssa f /\ all_reachable f /\
  ir_supply_covers_fn su f /\ fn_entry_state f s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) /\
  transform_function_supply su f = (f',su') /\
  dyn_sep_guard ctx f s ==>
  dyn_sep_guard ctx f' s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `P = \(g,t). fn_inst_wf g /\ wf_function g /\ wf_ssa g /\ all_reachable g /\
    ir_supply_covers_fn t g /\ fn_entry_state g s /\
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts g) /\ dyn_sep_guard ctx g s` >>
  `P (FOLDL supply_step (f,su) (COUNT_LIST (LENGTH f.fn_blocks)))` by
    (irule makeSsaCurrentPropsTheory.FOLDL_preserves >> simp[Abbr`P`,pairTheory.FORALL_PROD] >>
     rpt strip_tac >> rename1 `ir_supply_covers_fn st g` >> rename1 `supply_step (g,st) n` >>
     Cases_on `supply_step (g,st) n` >> simp[] >> drule_all mm_guard_supply_step >> simp[]) >>
  fs[mmSupplyWalkWfProofsTheory.transform_function_supply_fold] >>
  qpat_x_assum `FOLDL supply_step _ _ = _` SUBST_ALL_TAC >> fs[Abbr`P`]
QED

(* ===== The row's consumer, in ae_dyn_sep_guard's form ===== *)

(* No DLOAD or DLOADBYTES reaches position 42: the lockstep lane's
   o2_no_dload_memmerge_input (o2MemMergeDloadAbsenceTrialScript.sml). *)
Theorem mm_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_MemMerge F) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ all_reachable f /\ fn_entry_state f s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_inst_wf f /\ wf_function f` by fs[o2PassContractTheory.o1_fn_shape_at_def] >>
  `ir_supply_covers_fn sp f` by metis_tac[o1PassContractTheory.fn_pass_step_def,
     fmpStepBridgeTheory.ir_supply_covers_unit_member,venomFnScheduleRunnerPropsTheory.lookup_unique_function_member] >>
  Cases_on `transform_function_supply sp f` >> rename1 `_ = (g,st)` >>
  `f' = g` by (fs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def] >> gvs[]) >>
  `dyn_sep_guard X f' s` by metis_tac[mm_dyn_sep_guard_fold] >>
  fs[o2FmpLoweringHandoffDefsTheory.dyn_sep_guard_def] >>
  metis_tac[scfg_frame_trace_ctx_agree]
QED
