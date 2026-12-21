Theory o2FmpHandoffDynTail
Ancestors
  o2FmpHandoffDynBlock o2FmpHandoffDynTransfer o2FmpHandoffDynTrace
  o2FmpHandoffDynRoots o2FmpHandoffDynMap o2FmpHandoffDynSep
  o2FmpHandoffOrdinary o2FmpHandoffFrame o2FmpLoweringHandoffDefs[qualified]
  contextCodegenRel contextCodegenRelProps decodeAbortDefs decodeStopReach
  dftGasFromListTraceDefs
  lowerDloadPtrForward ptrDiscipline memLocDefs
  venomExecSemantics venomInstProps venomState venomInst
  finite_map arithmetic rich_list list pair

Triviality fmp_dyn_trace_block_index:
  !n s.
    n < LENGTH (o2DynRootsDefs$frame_visits p (trace_block p d fuel C fn bb s)) ==>
    ?i t. EL n (o2DynRootsDefs$frame_visits p (trace_block p d fuel C fn bb s)) =
            ((p,d,i.inst_id),fn,i,t) /\
          t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx + n /\
          get_instruction bb t.vs_inst_idx = SOME i /\ (n = 0 ==> t = s)
Proof
  Induct
  >- (gen_tac >> Cases_on `get_instruction bb s.vs_inst_idx`
      >- simp[Once trace_defs, o2DynRootsDefsTheory.frame_visits_def] >>
      drule_then (qspecl_then [`p`, `fuel`, `fn`, `d`, `C`] SUBST1_TAC)
        fmp_dyn_trace_block >> simp[]) >>
  gen_tac >> Cases_on `get_instruction bb s.vs_inst_idx`
  >- simp[Once trace_defs, o2DynRootsDefsTheory.frame_visits_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule_then (qspecl_then [`p`, `fuel`, `fn`, `d`, `C`] SUBST1_TAC)
    fmp_dyn_trace_block >>
  Cases_on `step_inst fuel C i s` >> simp[] >>
  rename1 `step_inst fuel C i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  disch_tac >>
  first_x_assum drule >> disch_then (qx_choosel_then [`i'`, `t`] strip_assume_tac) >>
  drule_all step_preserves_control_flow >> strip_tac >>
  qexistsl_tac [`i'`, `t`] >> simp[ADD_CLAUSES]
QED

Triviality fmp_dyn_tail_at:
  DROP k vs = o2DynRootsDefs$frame_visits p (trace_block p d fuel C fn bb s) /\
  k <= m /\ m < LENGTH vs ==>
  ?i t. EL m vs = ((p,d,i.inst_id),fn,i,t) /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx + (m-k) /\
    get_instruction bb t.vs_inst_idx = SOME i /\ (m = k ==> t = s)
Proof
  strip_tac >>
  `m-k < LENGTH (DROP k vs) /\ (m-k)+k = m` by simp[] >>
  mp_tac (Q.SPECL [`m-k`, `s`] fmp_dyn_trace_block_index) >>
  qpat_assum `DROP k vs = _` (SUBST1_TAC o SYM) >>
  simp[EL_DROP] >> metis_tac[]
QED

Triviality fmp_dyn_tail_sites:
  (!m. k <= m /\ m < LENGTH vs ==>
    o2DynRootsDefs$dyn_alloc_site (FST (SND (SND (EL m vs))))
      (SND (SND (SND (EL m vs)))) = NONE) ==>
  !m. k <= m /\ m < LENGTH vs ==>
    (o2DynRootsDefs$roots_at vs m).re_sites = (o2DynRootsDefs$roots_at vs k).re_sites
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  Cases_on `k = SUC m` >> simp[] >>
  `k <= m /\ m < LENGTH vs` by decide_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[fmp_dyn_roots_at_suc, o2DynRootsDefsTheory.gen_step_def]
QED

Triviality fmp_dyn_tail_certify:
  DROP k vs = o2DynRootsDefs$frame_visits []
    (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target) /\
  EVERY (fmp_dyn_visit fr D pt) (DROP k vs) /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap /\
  (!m. k <= m /\ m < LENGTH vs ==>
    o2DynRootsDefs$dyn_alloc_site (FST (SND (SND (EL m vs))))
      (SND (SND (SND (EL m vs)))) = NONE) /\
  (!m gen r. k <= m /\ m < LENGTH vs /\
    o2FmpLoweringHandoffDefs$gen_access (o2DynRootsDefs$roots_at vs m) (EL m vs) gen r ==>
    fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) gen) ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  strip_tac >> Cases_on `LENGTH vs <= k` >- simp[fmp_dyn_mapped_suffix_end] >>
  `k <= k` by simp[] >> `k < LENGTH vs` by decide_tac >>
  `SND (SND (SND (EL k vs))) = pt.fdp_target` by
    (drule_all (Q.INST [`m` |-> `k`] fmp_dyn_tail_at) >> strip_tac >> simp[]) >>
  `!m gen. k <= m /\ o2FmpLoweringHandoffDefs$gen_demanded vs m gen ==>
    fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) gen` by
    (simp[o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >>
     metis_tac[LESS_EQ_TRANS]) >>
  simp[fmp_dyn_mapped_suffix_def] >> qexists_tac `rmap` >> simp[] >>
  rpt strip_tac >| [
    simp[fmp_dyn_certified_visit_def] >> qexistsl_tac [`pt`, `k`] >>
    conj_tac
    >- (qpat_assum `EVERY _ (DROP k vs)`
          (qspec_then `m-k` mp_tac o REWRITE_RULE [EVERY_EL]) >>
        `(m-k)+k = m /\ m-k < LENGTH (DROP k vs)` by simp[] >>
        simp[EL_DROP]) >>
    conj_tac
    >- (simp[fmp_dyn_visit_map_def] >> metis_tac[fmp_dyn_tail_sites]) >>
    conj_tac
    >- (drule_all fmp_dyn_tail_at >> strip_tac >> simp[] >> disch_tac >>
        qpat_x_assum `pt.fdp_target = t` (SUBST_ALL_TAC o SYM) >> decide_tac) >>
    rpt gen_tac >> strip_tac >>
    qpat_assum `EL m vs = _` (fn visit_eq =>
      qpat_assum `!m. _ ==> o2DynRootsDefs$dyn_alloc_site _ _ = NONE`
        (qspec_then `m` (mp_tac o REWRITE_RULE [visit_eq, FST, SND]))) >>
    impl_tac >- simp[] >> metis_tac[optionTheory.NOT_NONE_SOME],
    metis_tac[LESS_EQ_REFL]]
QED

Triviality fmp_dyn_pure_tail_ops:
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  EVERY (\v. pure_decode_opcode (FST (SND (SND v))).inst_opcode \/
    (FST (SND (SND v))).inst_opcode = ASSERT \/
    (FST (SND (SND v))).inst_opcode = NOP)
    (o2DynRootsDefs$frame_visits p (trace_block p d fuel C fn bb s))
Proof
  strip_tac >> irule fmp_dyn_trace_block_ind >>
  qexists_tac `\t. pure_decode_run (DROP t.vs_inst_idx bb.bb_instructions) t` >>
  simp[] >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rename1 `get_instruction bb w.vs_inst_idx = SOME i` >>
  `DROP w.vs_inst_idx bb.bb_instructions =
    i :: DROP (SUC w.vs_inst_idx) bb.bb_instructions` by
    gvs[get_instruction_def, DROP_CONS_EL] >>
  fs[pure_decode_run_def, decode_fault_at_def, step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  `i.inst_opcode <> INVOKE` by metis_tac[read_window_opcode_facts, MEM] >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs]
QED

Triviality fmp_dyn_pure_tail_no_access:
  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/ i.inst_opcode = NOP ==>
  ~o2FmpLoweringHandoffDefs$gen_access R (ev,fn,i,t) gen r
Proof
  Cases_on `r` >> Cases_on `i.inst_opcode` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def,
    o2FmpLoweringHandoffDefsTheory.gen_access_def, mem_read_ops_def, mem_write_ops_def]
QED

Triviality fmp_dyn_decode_no_alloc:
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/ i.inst_opcode = NOP ==>
  o2DynRootsDefs$dyn_alloc_site i t = NONE
Proof
  Cases_on `i.inst_opcode` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, o2DynRootsDefsTheory.dyn_alloc_site_def]
QED

Triviality fmp_dyn_decode_tail:
  get_instruction bb pt.fdp_target.vs_inst_idx = SOME pt.fdp_inst /\
  decode_abort_prefix_at bb pt.fdp_target /\
  DROP k vs = o2DynRootsDefs$frame_visits []
    (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb pt.fdp_target) ==>
  (!m. k <= m /\ m < LENGTH vs ==>
    o2DynRootsDefs$dyn_alloc_site (FST (SND (SND (EL m vs))))
      (SND (SND (SND (EL m vs)))) = NONE) /\
  (!m gen r. k < m /\ m < LENGTH vs ==>
    ~o2FmpLoweringHandoffDefs$gen_access (o2DynRootsDefs$roots_at vs m) (EL m vs) gen r)
Proof
  strip_tac >>
  drule_all decode_abort_window >> DISCH_THEN (CONJUNCTS_THEN2 assume_tac kall_tac) >>
  `~is_terminator pt.fdp_inst.inst_opcode` by metis_tac[read_window_opcode_facts, MEM] >>
  `?xs. DROP k vs = (([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,pt.fdp_target)::xs /\
    EVERY (\v. pure_decode_opcode (FST (SND (SND v))).inst_opcode \/
      (FST (SND (SND v))).inst_opcode = ASSERT \/
      (FST (SND (SND v))).inst_opcode = NOP) xs` by
    (qpat_assum `DROP k vs = _` SUBST1_TAC >>
     drule_then (qspecl_then [`[]`, `fuel`, `fr.hfr_fn'`, `d`, `fr.hfr_target`] SUBST1_TAC)
       fmp_dyn_trace_block >>
     Cases_on `step_inst fuel fr.hfr_target pt.fdp_inst pt.fdp_target` >> simp[] >>
     rename1 `step_inst _ _ _ _ = OK u` >>
     drule_all decode_abort_prefix_step_ok >> strip_tac >>
     irule fmp_dyn_pure_tail_ops >> simp[]) >>
  `!m. k <= m /\ m < LENGTH vs ==>
    EL (m-k) ((([],d,pt.fdp_inst.inst_id),fr.hfr_fn',pt.fdp_inst,pt.fdp_target)::xs) =
    EL m vs` by
    (rpt strip_tac >> qpat_assum `DROP k vs = _::xs` (SUBST1_TAC o SYM) >>
     `(m-k)+k = m` by decide_tac >> simp[EL_DROP]) >>
  `!m. k < m /\ m < LENGTH vs ==>
    pure_decode_opcode (FST (SND (SND (EL m vs)))).inst_opcode \/
    (FST (SND (SND (EL m vs)))).inst_opcode = ASSERT \/
    (FST (SND (SND (EL m vs)))).inst_opcode = NOP` by
    (rpt gen_tac >> strip_tac >> Cases_on `m-k` >- fs[SUB_EQ_0, NOT_LESS] >>
     rename1 `m-k = SUC h` >>
     `k <= m` by decide_tac >>
     qpat_assum `!m. _ ==> EL _ _ = EL m vs` (qspec_then `m` mp_tac) >>
     impl_tac >- simp[] >>
     qpat_assum `m-k = SUC h` (fn eq =>
       disch_then (SUBST1_TAC o GSYM o REWRITE_RULE [eq, EL, HD, TL])) >>
     `h < LENGTH xs` by
       (`LENGTH vs - k = SUC (LENGTH xs)` by
          (PURE_REWRITE_TAC [GSYM LENGTH_DROP] >>
           qpat_assum `DROP k vs = _::xs` SUBST1_TAC >> simp[]) >>
        decide_tac) >>
     qpat_assum `EVERY _ xs` (qspec_then `h` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     simp[]) >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `m = k`
      >- (qpat_x_assum `m = k` SUBST_ALL_TAC >>
          qpat_assum `!m. _ ==> EL _ _ = EL m vs` (qspec_then `k` mp_tac) >>
          impl_tac >- simp[] >>
          disch_then (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) []) >>
          irule fmp_dyn_decode_no_alloc >> fs[MEM]) >>
      `k < m` by decide_tac >>
      irule fmp_dyn_decode_no_alloc >> metis_tac[]) >>
  rpt strip_tac >> `k <= m` by decide_tac >>
  drule_all (Q.INST [`m` |-> `m`] fmp_dyn_tail_at) >>
  disch_then (qx_choosel_then [`i`, `t`] strip_assume_tac) >>
  qpat_assum `!m. _ ==> pure_decode_opcode _ \/ _` (qspec_then `m` mp_tac) >>
  simp[] >> metis_tac[fmp_dyn_pure_tail_no_access]
QED

Theorem fmp_dyn_mapped_suffix_decode_stop:
  DROP k vs = o2DynRootsDefs$frame_visits []
    (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bt pt.fdp_target) /\
  fmp_dyn_block_point fr D bt pt /\
  decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  simp[fmp_dyn_block_point_def] >> strip_tac >>
  drule_all fmp_dyn_block_decode_layout >> strip_tac >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  drule_all fmp_dyn_decode_tail >> strip_tac >>
  `EVERY (fmp_dyn_visit fr D pt) (DROP k vs)` by
    (qpat_assum `DROP k vs = _` SUBST1_TAC >> irule fmp_dyn_trace_decode_stop >> simp[]) >>
  `!m gen r. k <= m /\ m < LENGTH vs /\
    o2FmpLoweringHandoffDefs$gen_access (o2DynRootsDefs$roots_at vs m) (EL m vs) gen r ==>
    fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) gen`
    suffices_by metis_tac[fmp_dyn_tail_certify] >>
  rpt strip_tac >>
  `m = k` by
    (spose_not_then assume_tac >> `k < m` by decide_tac >>
     qpat_assum `!m gen r. _ ==> ~o2FmpLoweringHandoffDefs$gen_access _ _ _ _`
       (qspecl_then [`m`, `gen`, `r`] mp_tac) >> simp[]) >>
  qpat_x_assum `m = k` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`pt` |-> `pt`, `fr` |-> `fr`, `D` |-> `D`] fmp_dyn_point_active) >>
  simp[] >> strip_tac >>
  `k <= k` by simp[] >>
  drule_all (Q.INST [`m` |-> `k`] fmp_dyn_tail_at) >>
  disch_then (qx_choosel_then [`i`, `t`] strip_assume_tac) >>
  gvs[] >> irule fmp_dyn_access_live >> metis_tac[]
QED

Triviality fmp_dyn_revert_trace_interval:
  revert_forward_pair bb s.vs_inst_idx last ==>
  EVERY (\v. (SND (SND (SND v))).vs_inst_idx <= last)
    (o2DynRootsDefs$frame_visits p (trace_block p d fuel C fn bb s))
Proof
  strip_tac >> irule fmp_dyn_trace_block_ind >>
  qexists_tac `\t. s.vs_inst_idx <= t.vs_inst_idx /\ t.vs_inst_idx <= last` >>
  `s.vs_inst_idx <= last` by fs[revert_forward_pair_def] >>
  simp[] >> rpt strip_tac >>
  rename1 `get_instruction bb w.vs_inst_idx = SOME i` >>
  Cases_on `w.vs_inst_idx = last` >- gvs[revert_forward_pair_def, is_terminator_def] >>
  decide_tac
QED

Triviality fmp_dyn_revert_tail_at:
  DROP k vs = o2DynRootsDefs$frame_visits p (trace_block p d fuel C fn bt t) /\
  revert_forward_pair bt t.vs_inst_idx (t.vs_inst_idx + n) /\
  (!h. h <= n ==> get_instruction bs (s.vs_inst_idx+h) = get_instruction bt (t.vs_inst_idx+h)) /\
  k <= m /\ m < LENGTH vs ==>
  ?i u. EL m vs = ((p,d,i.inst_id),fn,i,u) /\
    u.vs_current_bb = t.vs_current_bb /\ u.vs_inst_idx = t.vs_inst_idx + (m-k) /\
    get_instruction bt u.vs_inst_idx = SOME i /\
    get_instruction bs (s.vs_inst_idx + (m-k)) = SOME i /\
    MEM i.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]
Proof
  strip_tac >> drule_all fmp_dyn_tail_at >>
  disch_then (qx_choosel_then [`i`, `u`] strip_assume_tac) >>
  qexistsl_tac [`i`, `u`] >> simp[] >>
  `u.vs_inst_idx <= t.vs_inst_idx + n` by
    (mp_tac (Q.INST [`bb` |-> `bt`, `s` |-> `t`,
       `last` |-> `t.vs_inst_idx + n`, `p` |-> `p`, `fuel` |-> `fuel`,
       `fn` |-> `fn`, `d` |-> `d`, `C` |-> `C`] fmp_dyn_revert_trace_interval) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `DROP k vs = _` (SUBST1_TAC o SYM) >>
     disch_then (qspec_then `m-k` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     `m-k < LENGTH (DROP k vs) /\ (m-k)+k = m` by simp[] >>
     simp[EL_DROP]) >>
  `m-k <= n /\ t.vs_inst_idx <= u.vs_inst_idx` by decide_tac >>
  conj_tac
  >- (qpat_assum `u.vs_inst_idx = _` (fn eq =>
        qpat_assum `get_instruction bt u.vs_inst_idx = SOME i`
          (assume_tac o REWRITE_RULE [eq])) >>
      qpat_assum `!h. h <= n ==> _` (qspec_then `m-k` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (fn eq =>
        qpat_assum `get_instruction bt (t.vs_inst_idx + (m-k)) = SOME i`
          (assume_tac o TRANS eq)) >>
      `s.vs_inst_idx + (m-k) = m + s.vs_inst_idx - k` by decide_tac >>
      metis_tac[]) >>
  drule_all revert_forward_pair_interval_opcode >> simp[MEM] >> metis_tac[]
QED

(* A live target generation either survives an instruction or comes from one
   of its operands. The identical source instruction carries that liveness
   back across the forwarding interval. *)
Triviality fmp_dyn_revert_live_back:
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bs /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bt /\
  (!m. k <= m /\ m < LENGTH vs ==>
    ?i u. EL m vs = (([],d,i.inst_id),fr.hfr_fn',i,u) /\
      u.vs_current_bb = pt.fdp_target.vs_current_bb /\
      u.vs_inst_idx = pt.fdp_target.vs_inst_idx + (m-k) /\
      get_instruction bt u.vs_inst_idx = SOME i /\
      get_instruction bs (pt.fdp_source.vs_inst_idx + (m-k)) = SOME i /\
      MEM i.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]) ==>
  !m v gen. k <= m /\ m < LENGTH vs /\
    MEM v (fmp_dyn_live fr (pt with fdp_source :=
      pt.fdp_source with vs_inst_idx := pt.fdp_source.vs_inst_idx + (m-k))) /\
    FLOOKUP (o2DynRootsDefs$roots_at vs m).re_vars v = SOME gen ==>
    fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) gen
Proof
  strip_tac >> Induct_on `m` >> rpt gen_tac >> strip_tac
  >- (gvs[fmp_dyn_live_generation_def, venom_state_accfupds] >> metis_tac[]) >>
  Cases_on `k = SUC m`
  >- (gvs[fmp_dyn_live_generation_def, venom_state_accfupds] >> metis_tac[]) >>
  `k <= m /\ m < LENGTH vs` by decide_tac >>
  qpat_assum `!m. _ ==> ?i u. _`
    (qspec_then `m` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`i`, `u`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!m. _ ==> ?i u. _` (qspec_then `SUC m` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`j`, `w`] (map_every assume_tac o CONJUNCTS)) >>
  `o2DynRootsDefs$roots_at vs (SUC m) =
    o2DynRootsDefs$gen_step i u (o2DynRootsDefs$roots_at vs m)` by
    (`u.vs_current_bb = w.vs_current_bb /\ u.vs_inst_idx < w.vs_inst_idx` by
       (simp[] >> decide_tac) >>
     `i.inst_opcode <> PHI` by fs[MEM] >>
     metis_tac[fmp_dyn_roots_at_in_block]) >>
  `o2DynRootsDefs$dyn_alloc_site i u = NONE` by
    fs[o2DynRootsDefsTheory.dyn_alloc_site_def, MEM] >>
  qpat_assum `o2DynRootsDefs$roots_at vs (SUC m) = _` (fn eq =>
    qpat_x_assum `FLOOKUP (o2DynRootsDefs$roots_at vs (SUC m)).re_vars v = _`
      (assume_tac o REWRITE_RULE [eq])) >>
  drule fmp_dyn_gen_step_old_origin >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `x` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!v gen. _ ==> fmp_dyn_live_generation fr pt _ gen`
    (qspecl_then [`x`, `gen`] match_mp_tac) >> simp[] >>
  qabbrev_tac `here = pt with <|fdp_inst := i; fdp_source :=
    pt.fdp_source with vs_inst_idx := pt.fdp_source.vs_inst_idx + (m-k)|>` >>
  qabbrev_tac `next = pt with fdp_source :=
    pt.fdp_source with vs_inst_idx := pt.fdp_source.vs_inst_idx + (SUC m-k)` >>
  `active_inst fr.hfr_fn i here.fdp_source` by
    (irule lookup_instruction_active >> qexists_tac `bs` >>
     ASM_SIMP_TAC bool_ss [Abbr `here`, fmp_dyn_point_accfupds, venom_state_accfupds, combinTheory.K_THM]) >>
  `MEM x (fmp_dyn_live fr here)` suffices_by
    simp[Abbr `here`, fmp_dyn_live_def] >>
  `here.fdp_inst = i /\ next.fdp_source.vs_current_bb = here.fdp_source.vs_current_bb /\
    next.fdp_source.vs_inst_idx = SUC here.fdp_source.vs_inst_idx` by
    (simp[Abbr `here`, Abbr `next`] >> decide_tac) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `pt` |-> `here`,
    `next` |-> `next`, `v` |-> `v`, `u` |-> `x`] fmp_dyn_kept_origin_live) >>
  impl_tac >- fs[MEM] >> simp[]
QED

Theorem fmp_dyn_mapped_suffix_revert:
  DROP k vs = o2DynRootsDefs$frame_visits []
    (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bt pt.fdp_target) /\
  fmp_dyn_block_point fr D bt pt /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  in_revert_forward fr.hfr_fn pt.fdp_source /\
  fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs k) rmap ==>
  fmp_dyn_mapped_suffix fr D vs k pt rmap
Proof
  simp[fmp_dyn_block_point_def] >> strip_tac >>
  rename1 `fmp_handoff_point fr D _ _ _ _ _ _ _ bs bt _ _` >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  drule_all fmp_dyn_block_revert_layout >>
  disch_then (qx_choose_then `last` strip_assume_tac) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  mp_tac (Q.INST [`pt` |-> `pt`, `fr` |-> `fr`, `D` |-> `D`] fmp_dyn_point_active) >>
  simp[] >> strip_tac >>
  `!m. k <= m /\ m < LENGTH vs ==>
    ?i u. EL m vs = (([],d,i.inst_id),fr.hfr_fn',i,u) /\
      u.vs_current_bb = pt.fdp_target.vs_current_bb /\
      u.vs_inst_idx = pt.fdp_target.vs_inst_idx + (m-k) /\
      get_instruction bt u.vs_inst_idx = SOME i /\
      get_instruction bs (pt.fdp_source.vs_inst_idx + (m-k)) = SOME i /\
      MEM i.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (rpt strip_tac >> irule fmp_dyn_revert_tail_at >> simp[] >>
     conj_tac >- (qexistsl_tac [`fr.hfr_target`, `fuel`] >> simp[]) >>
     qexists_tac `last - pt.fdp_source.vs_inst_idx` >> simp[] >>
     conj_tac >- metis_tac[ADD_COMM] >> metis_tac[ADD_COMM]) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `pt` |-> `pt`, `bs` |-> `bs`,
    `bt` |-> `bt`, `vs` |-> `vs`, `k` |-> `k`, `d` |-> `d`] fmp_dyn_revert_live_back) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_tac >>
  `EVERY (fmp_dyn_visit fr D pt) (DROP k vs)` by
    (qpat_assum `DROP k vs = _` SUBST1_TAC >> irule fmp_dyn_trace_revert >> simp[] >>
     qexists_tac `pt.fdp_target.vs_inst_idx + (last - pt.fdp_source.vs_inst_idx)` >> simp[]) >>
  `!m. k <= m /\ m < LENGTH vs ==>
    o2DynRootsDefs$dyn_alloc_site (FST (SND (SND (EL m vs))))
      (SND (SND (SND (EL m vs)))) = NONE` by
    (rpt strip_tac >> res_tac >> gvs[o2DynRootsDefsTheory.dyn_alloc_site_def, MEM]) >>
  `!m gen r. k <= m /\ m < LENGTH vs /\
    o2FmpLoweringHandoffDefs$gen_access (o2DynRootsDefs$roots_at vs m) (EL m vs) gen r ==>
    fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs k) gen`
    suffices_by metis_tac[fmp_dyn_tail_certify] >>
  rpt strip_tac >>
  qpat_assum `!m. _ ==> ?i u. _` (qspec_then `m` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`i`, `u`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `here = pt with <|fdp_inst := i; fdp_source :=
    pt.fdp_source with vs_inst_idx := pt.fdp_source.vs_inst_idx + (m-k)|>` >>
  `active_inst fr.hfr_fn here.fdp_inst here.fdp_source` by
    (irule lookup_instruction_active >> qexists_tac `bs` >>
     ASM_SIMP_TAC bool_ss [Abbr `here`, fmp_dyn_point_accfupds, venom_state_accfupds, combinTheory.K_THM]) >>
  `here.fdp_inst = i` by simp[Abbr `here`] >>
  qpat_assum `EL m vs = _` (fn eq =>
    qpat_x_assum `o2FmpLoweringHandoffDefs$gen_access _ (EL m vs) gen r`
      (assume_tac o REWRITE_RULE [eq])) >>
  `fmp_dyn_live_generation fr here (o2DynRootsDefs$roots_at vs m) gen` by
    (mp_tac (Q.INST [`fr` |-> `fr`, `pt` |-> `here`,
       `R` |-> `o2DynRootsDefs$roots_at vs m`, `ev` |-> `([],d,i.inst_id)`,
       `fn` |-> `fr.hfr_fn'`, `t` |-> `u`, `gen` |-> `gen`, `r` |-> `r`]
       fmp_dyn_access_live) >>
     impl_tac >- ASM_REWRITE_TAC [] >> simp[]) >>
  qpat_x_assum `fmp_dyn_live_generation fr here _ gen`
    (qx_choose_then `x` strip_assume_tac o REWRITE_RULE [fmp_dyn_live_generation_def]) >>
  qpat_assum `!m v gen. _ ==> fmp_dyn_live_generation fr pt _ gen`
    (qspecl_then [`m`, `x`, `gen`] match_mp_tac) >> ASM_REWRITE_TAC [] >>
  qpat_x_assum `MEM x (fmp_dyn_live fr here)` mp_tac >>
  simp[fmp_dyn_live_def, Abbr `here`]
QED
