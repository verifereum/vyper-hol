Theory o2FmpSourceSites
Ancestors
  o2FmpCallEntry o2FmpLoweringHandoffDefs o2PassContract o1PassContract o1PassLift
  fmpStageRel fmpStageReclaimSound fmpSourceRestoreCertificate
  fmpRestoreCheck fmpRestoreErase fmpLowerDefs contextActiveInstProps
  fmpStageFocus fmpStageSourceRestore fmpSourceErasedPoint fmpStageFmpStepsDallocaExec
  fmpWfDefs fmpStageOpBase fmpStageOpBaseActual fmpLowerSequenceExec
  decodeAbortDefs decodeStopReach ptrStaticDiscipline ptrDiscipline pointerConfinedDefs
  unitShapeDefs o2UnitShapeDefs venomExecSemantics venomInst venomState list finite_map words
  fmpStageOpFrame fmpStageOpCode fmpStageOpSimPureScalar fmpStageOpSimPureAffine
  fmpStageOpSimPureCompare fmpStageOpSimPureShift fmpStageOpSimPureRead fmpStageOpSimPureCopy
  fmpStageOpSimMemReads fmpStageOpSimMemWrites fmpStageOpSimMemCopies
  fmpStageOpSimMemCalls fmpStageOpSimMemCreates fmpStageOpSimMemEffects
  fmpStagePointRanges[qualified]
  o2FmpLoweringContext venomWf
  o1LowerDloadRelocationKernel o1LowerDloadShared fmpStageOpSimMemSupport
  fmpStageDallocaMarks fmpStageRetpcMarks fmpStageFmpSteps
  fmpRestoreEraseShape cfgDefs unitMemInv passSimulationDefs
  pred_set arithmetic fmpReclaimDefs fmpSourceSiteCuts fmpRestoreEraseProps
  livenessDefs While

Theorem fmp_stretch_source_sites_static:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM fn X.ctx_functions ==>
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
  pre_fmp_syntax_ok fn /\ fn.fn_fmp_signature = NONE /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ?P. fn_static_o2_ptr_ok P fn
Proof
  strip_tac >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gr)` by fs[fmp_stretch_root_def] >>
  fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
     fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def] >>
  metis_tac[]
QED

Theorem fmp_stretch_source_analysis[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn.fn_fmp_signature = NONE ==>
  ?env states.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    erase_dalloca_restores infos fn = strip_dalloca_restores fn
Proof
  rw[fmp_stage_lowered_def] >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  drule_all unsealed_fmp_lowering_reclaim_analysis >> simp[]
QED

Theorem fmp_stretch_source_next_sites:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn i (s with vs_gas_readings := zs)) /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn i (s with vs_gas_readings := zs0)) /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst fuel X i s = OK u ==>
  source_frame_sites (w2n fmp) stk PG (step_prov PG G i u) fn
    (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stretch_saved_floor >> strip_tac >>
  qpat_assum `!zs. ?stk_zs. _` (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_stretch_source_analysis >> strip_tac >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (irule source_restore_sites_from_floor >> simp[] >> metis_tac[]) >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> ALLOCA /\ pre_fmp_opcode i.inst_opcode` by
    (fs[EVERY_MEM, pre_fmp_syntax_ok_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`stk` |-> `stk_zs`, `gs` |-> `p ++ s.vs_gas_readings`]
    fmp_stretch_source_no_wrap) >>
  impl_tac >- (simp[] >> qexists_tac `stk1` >>
    metis_tac[o2FmpSpliceTheory.fmp_stack_gas_variant_equiv]) >>
  strip_tac >>
  irule source_retained_sites >> simp[] >> metis_tac[]
QED

Theorem fmp_stretch_source_block_sites:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM fn X.ctx_functions /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst fuel X i s = OK u /\ ~u.vs_halted /\ enters_block fn u v ==>
  source_frame_sites (w2n fmp) stk PG (entry_prov fn u G) fn v
Proof
  strip_tac >> drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_stretch_source_analysis >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP` by
    (Cases_on `i.inst_opcode` >> gvs[is_terminator_def]) >>
  `i.inst_opcode <> ALLOCA /\ pre_fmp_opcode i.inst_opcode` by
    (fs[EVERY_MEM, pre_fmp_syntax_ok_def] >> metis_tac[]) >>
  drule_all fmp_source_nonalloc_frontier >> strip_tac >>
  irule source_block_sites >> simp[] >> metis_tac[]
QED

Theorem fmp_stretch_invoke_result_sites:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM fn X.ctx_functions /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ i.inst_opcode = INVOKE /\
  fmp_stretch_res D X vr eom sm fl callee_stk g r r' /\
  invoke_result i.inst_outputs s r = OK u ==>
  source_frame_sites (w2n fmp) stk PG (DRESTRICT G (COMPL (set i.inst_outputs)))
    fn (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[fmp_stretch_res_def, invoke_result_def, AllCaseEqs()] >>
  strip_tac >> drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  drule_all source_return_vars >> strip_tac >>
  `u.vs_fmp = s.vs_fmp` by
    (drule ptrDisciplineEmptyTaintTheory.bind_outputs_allocation_frame >>
     simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  irule source_resumed_sites >> simp[] >> metis_tac[]
QED


Theorem fmp_stretch_source_restore_sites:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn i (s with vs_gas_readings := zs)) /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn i (s with vs_gas_readings := zs0)) /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ i.inst_opcode = SETFMP /\ step_inst k X i s = OK u /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp) (w2n fmp)
    eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl ==>
  ?r sm1.
    i.inst_operands = [Var r.fr_mark] /\ i.inst_outputs = [] /\
    lookup_var r.fr_mark s = SOME u.vs_fmp /\
    sm1 = DRESTRICT sm {key | FST key + SND key <= w2n u.vs_fmp /\
                              sm ' key <> (r.fr_lo,r.fr_site)} /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fmp) stk} =
      DRESTRICT sm {key | FST key < fmp_frame_base (w2n fmp) stk} /\
    fmp_focus_rel_at infos ctx runner seed D sm1 (w2n vs'.vs_initial_fmp) (w2n fmp)
      eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G i u) (step_taint i s u tn)
      (u with vs_inst_idx := SUC s.vs_inst_idx) t fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G i u)
      fn (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!zs. ?stk_zs. _` (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >> drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `fmp_stage_lowered infos ctx runner fn fn'` by fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     strip_tac >> res_tac >> gvs[o1_fn_shape_at_def, fn_is_context_entry_def]) >>
  drule source_frame_sites_bounds >> strip_tac >>
  `!env states bb.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
     fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
     ?st. df_at NONE states s.vs_current_bb
            (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
          fmp_source_site_cuts (strip_dalloca_restores fn) env
            (fmp_frame_base (w2n fmp) stk)
            (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
              s.vs_current_bb
              (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s st.frs_stack` by
    (rpt strip_tac >> drule_all source_frame_sites_cuts >> simp[]) >>
  drule_all fmp_source_restore_focus >> strip_tac >>
  `i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  mp_tac (Q.INST [`fuel` |-> `k`] fmp_stretch_source_next_sites) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qexists_tac `r` >> fs[]
QED


Theorem fmp_stretch_dalloca_size[local]:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn i s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn i (s with vs_gas_readings := zs0)) /\
  active_inst fn i s /\ i.inst_opcode = DALLOCA /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  MEM op i.inst_operands /\ eval_operand op s = SOME sz ==>
  eval_operand op t = SOME sz
Proof
  strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gf) X stk1 PG G tn fn i (s with vs_gas_readings := zs0) /\
       ~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  `opaque_use_ok fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  rename1 `EVERY (fn_static_o2_ptr_ok ptrs) X.ctx_functions` >>
  `taint_ok fn tn i (s with vs_gas_readings := zs0)` by metis_tac[ptr_state_ok_def] >>
  `taint_ok fn tn i s` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def,contextCodegenRelTheory.source_memory_read_ranges_def]) >>
  `FDOM G SUBSET fn_pv ptrs fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `ptrs` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok ptrs (fn_pv ptrs fn) i` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM]) >>
  drule_all fmp_dalloca_size_agree_at >> simp[]
QED

Theorem fmp_stretch_dalloca_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  w2n vs'.vs_initial_fmp <= floor_seed /\ floor_seed <= lo /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp) (w2n fmp)
    eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t (SOME floor_seed) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1 sm1 z out size_op sz plus31 mask aligned bb' ai ni mi bi tail.
    r = OK s1 /\ (!k'. fmp_target_run k' X' fn.fn_name t 4 t1) /\
    s1.vs_current_bb = s.vs_current_bb /\ w2n s1.vs_fmp = w2n s.vs_fmp + z /\
    sm1 = (if z = 0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) /\
    DRESTRICT sm1 {key | FST key < (fmp_frame_base (w2n fmp) stk)} = DRESTRICT sm {key | FST key < (fmp_frame_base (w2n fmp) stk)} /\
    fmp_focus_rel_at infos ctx runner seed D sm1 (w2n vs'.vs_initial_fmp) (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo (lo+z)
      F fn fn' PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 (SOME floor_seed) /\
    inst.inst_outputs = [out] /\ inst.inst_operands = [size_op] /\
    eval_operand size_op t = SOME sz /\ z = venomLayout$ceil32 (w2n sz) /\
    w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
    lookup_var runner t1 = SOME (n2w (lo+z)) /\
    ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
    EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      [mk_inst ai ADD [size_op;Lit 31w] [plus31];
       mk_inst ni NOT [Lit 31w] [mask];
       mk_inst mi AND [Var plus31;Var mask] [aligned];
       mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!zs. ?stk_zs. _` (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule fmp_stretch_root_wf >> strip_tac >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `inst`, `stk` |-> `stk_zs`,
    `gs` |-> `p ++ s.vs_gas_readings`] fmp_stretch_source_no_wrap) >>
  impl_tac >- (simp[] >> qexists_tac `stk1` >>
    metis_tac[o2FmpSpliceTheory.fmp_stack_gas_variant_equiv]) >>
  strip_tac >>
  drule source_frame_sites_bounds >> strip_tac >>
  `w2n vs'.vs_initial_fmp <= lo /\ w2n fmp <= w2n s.vs_fmp` by decide_tac >>
  `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp) (w2n fmp)
     (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn.t_var s t` by
    fs[fmp_focus_rel_at_def] >>
  `!op sz. MEM op inst.inst_operands /\ eval_operand op s = SOME sz ==>
      eval_operand op t = SOME sz` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`i` |-> `inst`, `stk` |-> `stk_zs`,
       `gs` |-> `p ++ s.vs_gas_readings`, `fmp0` |-> `w2n vs'.vs_initial_fmp`,
       `raw0` |-> `w2n fmp`, `eb` |-> `fmp_frame_base (w2n fmp) stk`,
       `restored` |-> `T`] fmp_stretch_dalloca_size) >>
     simp[] >> metis_tac[o2FmpSpliceTheory.fmp_stack_gas_variant_equiv]) >>
  drule_all fmp_focus_dalloca_step >> strip_tac >>
  `fmp_stage_lowered infos ctx runner fn fn'` by fs[fmp_frame_rel_at_def] >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode` by simp[is_terminator_def] >>
  `step_inst k X inst s = OK s1` by fs[] >>
  mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `u` |-> `s1`]
    fmp_stretch_source_next_sites) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qexistsl_tac [`s1`, `t1`, `out`, `size_op`, `sz`, `plus31`, `mask`,
    `aligned`, `bb'`, `ai`, `ni`, `mi`, `bi`, `tail`] >> gvs[]
QED

Theorem fmp_stretch_target_restore:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM fn X.ctx_functions /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  (~fn_is_context_entry ctx fn ==>
    fmp_frontier_rel (case fl of NONE => w2n vs'.vs_initial_fmp | SOME n => n)
      (w2n fmp) elo (case stk of [] => fmp | h::_ => h.cf_state.vs_fmp) /\
    fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  (fn_is_context_entry ctx fn ==> fl = NONE \/ fl = SOME seed) /\
  (!n. fl = SOME n ==> n <= lo) ==>
  ?n t1 cut sm1.
    (!k. fmp_target_run k X' fn.fn_name t n t1) /\
    t1.vs_gas_readings = t.vs_gas_readings /\ cut <= lo /\
    sm1 = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut} /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base (w2n fmp) stk} =
      DRESTRICT sm {key | FST key < fmp_frame_base (w2n fmp) stk} /\
    fmp_focus_rel_at infos ctx runner seed D sm1 (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo cut T fn fn' PG G tn s t1 fl /\
    (~fn_is_context_entry ctx fn ==> fmp_stretch_floor sm1 (w2n fmp) cut eom stk s.vs_fmp fl) /\
    (!m. fl = SOME m ==> m <= cut) /\
    ((n = 0 /\ t1 = t /\ cut = lo /\ sm1 = sm) \/
     (n = 1 /\ ?dst id target.
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME dst /\
       t.vs_inst_idx < LENGTH dst.bb_instructions /\
       EL t.vs_inst_idx dst.bb_instructions = mk_inst id ASSIGN [Var target] [runner] /\
       lookup_var target t = SOME (n2w cut) /\
       t1 = (update_var runner (n2w cut) t) with vs_inst_idx := SUC t.vs_inst_idx))
Proof
  strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule source_frame_sites_bounds >> strip_tac >>
  `!b z. MEM (SOME (b,z)) PG /\ 0 < z ==> b + z <= fmp_frame_base (w2n fmp) stk` by
    fs[EVERY_MEM] >>
  drule_all fmp_focus_restore >> strip_tac >>
  qexistsl [`n`, `t1`, `cut`, `sm1`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- gvs[]
  >- gvs[]
  >- gvs[]
  >- gvs[]
  >- simp[update_var_def]
  >- (strip_tac >>
      qpat_assum `~fn_is_context_entry ctx fn ==> _` drule >> strip_tac >>
      qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm1 _ _ _ _ _ cut T _ _ _ _ tn s t1 fl`
        (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
      Cases_on `fl` >> gvs[fmp_stretch_floor_def, fmp_frontier_rel_def] >> decide_tac)
  >- (rpt strip_tac >>
      Cases_on `fn_is_context_entry ctx fn` >- (res_tac >> gvs[]) >>
      qpat_assum `~fn_is_context_entry ctx fn ==> _` drule >> strip_tac >>
      gvs[fmp_frontier_rel_def] >> decide_tac) >>
  DISJ2_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`dst`, `id`, `target`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem fmp_stretch_ordinary_frame_facts[local]:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\ active_inst fn inst s /\
  pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl ==>
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
  pre_fmp_syntax_ok fn /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  (!b z. MEM (SOME (b,z)) PG /\ 0 < z ==> b + z <= fmp_frame_base (w2n fmp) stk) /\
  opaque_use_ok fn /\ (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
  access_ok eom G fn inst s /\ taint_ok fn tn inst s /\ active_inst fn' inst t /\
  (elo < dimword (:256) ==> lo < dimword (:256)) /\
  ?P. fn_static_o2_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\
      ptr_use_static_o2_ok P (fn_pv P fn) inst
Proof
  strip_tac >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule fmp_stretch_root_wf >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  drule source_frame_sites_bounds >> strip_tac >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  `opaque_use_ok fn /\ (fn_is_context_entry ctx fn ==> entry_fn_no_params fn)` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_is_context_entry_def]) >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  rename1 `EVERY (fn_static_o2_ptr_ok ptrs) X.ctx_functions` >>
  `max_live_eom X = SOME eom` by fs[fmp_stretch_root_def] >>
  `~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    simp[frameContinuationReplayTheory.decode_stop_gas_readings] >>
  `access_ok eom G fn inst (s with vs_gas_readings := zs0) /\
   taint_ok fn tn inst (s with vs_gas_readings := zs0)` by
    metis_tac[ptr_state_ok_def, optionTheory.SOME_11] >>
  `contextCodegenRel$source_memory_read_ranges inst (s with vs_gas_readings := zs0) =
   contextCodegenRel$source_memory_read_ranges inst s /\
   codegenRel$source_memory_write_ranges inst (s with vs_gas_readings := zs0) =
   codegenRel$source_memory_write_ranges inst s` by
    simp[contextCodegenRelTheory.source_memory_read_ranges_def,
         codegenRelTheory.source_memory_write_ranges_def,
         contextCodegenRelTheory.memory_range_of_operands_def,
         contextCodegenRelTheory.dret_memory_read_ranges_def,
         codegenRelTheory.fixed_source_write_range_def,
         codegenRelTheory.sized_source_write_range_def] >>
  `access_ok eom G fn inst s /\ taint_ok fn tn inst s` by
    (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
     qpat_x_assum `taint_ok _ _ _ _` mp_tac >>
     simp[access_ok_def,taint_ok_def,contextCodegenRelTheory.in_revert_forward_def] >>
     metis_tac[]) >>
  `FDOM G SUBSET fn_pv ptrs fn` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `ptrs` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok ptrs (fn_pv ptrs fn) inst` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  qpat_x_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `active_inst fn' inst t` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `inst` |-> `inst`,
      `s` |-> `s`, `t` |-> `t`, `restored` |-> `F`, `tv` |-> `tn.t_var`,
      `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
      `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) stk`, `elo` |-> `elo`, `lo` |-> `lo`,
      `sm` |-> `sm`, `PG` |-> `PG`, `G` |-> `G`,
      `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `seed` |-> `seed`]
        fmp_frame_target_inst_at) >>
     simp[] >> fs[MEM]) >>
  `elo < dimword (:256) ==> lo < dimword (:256)` by (
    `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp)
       (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn.t_var s t` by
      (simp[fmp_frame_rel_at_iff] >> qexistsl [`infos`, `ctx`, `runner`, `seed`] >> simp[]) >>
    drule fmp_frame_frontier_bound >> metis_tac[]) >>
  fs[EVERY_MEM] >> qexists_tac `ptrs` >> simp[]
QED

Theorem fmp_stretch_ordinary_update_suc[local]:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  inst.inst_outputs = [out] /\
  s1 = update_var out x (s with vs_gas_readings := rs) /\
  t1 = update_var out y (t with vs_gas_readings := rs) /\
  step_taint inst s s1 tn = tn with t_var := tv /\
  (~retpc_var fn out ==>
    fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) out)
      (op_taint (step_taint inst s s1 tn) (Var out)) x y) /\
  step_inst k X inst s = OK s1 ==>
  active_inst fn' inst t /\ s1.vs_gas_readings = t1.vs_gas_readings /\
  s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >> drule_all fmp_stretch_ordinary_frame_facts >> strip_tac >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `fmp_stage_lowered infos ctx runner fn fn' /\ inst.inst_opcode <> INVOKE` by
    fs[fmp_frame_rel_at_def, MEM] >>
  mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `u` |-> `s1`]
    fmp_stretch_source_next_sites) >>
  impl_tac >- (simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
  strip_tac >>
  `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp) (w2n fmp)
     (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
     PG (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `inst` |-> `inst`,
       `s` |-> `s`, `t` |-> `t`, `s1` |-> `s1`, `t1` |-> `t1`, `tn` |-> `tn`,
       `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
       `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) stk`, `elo` |-> `elo`, `lo` |-> `lo`,
       `sm` |-> `sm`, `PG` |-> `PG`, `G` |-> `G`,
       `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `seed` |-> `seed`]
         fmp_frame_ordinary_suc) >>
     impl_tac >-
       (simp[update_var_def, FLOOKUP_UPDATE] >> rpt conj_tac
        >- metis_tac[] >>
        rpt strip_tac >> gvs[op_taint_def, FLOOKUP_UPDATE, update_var_def]) >>
     simp[]) >>
  simp[fmp_focus_rel_at_def] >>
  fs[update_var_def, ld_shared_agree_def] >> gvs[]
QED

Theorem fmp_stretch_scalar_step[local]:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET; SHL; SHR; SAR; LT; GT; EQ] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  (MEM inst.inst_opcode [LT; GT; EQ] ==> elo < dimword (:256)) /\
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
    elo < dimword (:256) /\ ~in_revert_forward fn s /\
    (stk = [] ==> !z. fl = SOME z ==>
      ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
    (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl)) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP]` by
    fs[MEM, is_terminator_def, pre_fmp_opcode_def] >>
  drule_all fmp_stretch_ordinary_frame_facts >> strip_tac >>
  rename1 `fn_static_o2_ptr_ok ptrs fn` >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `?out x y m. inst.inst_outputs = [out] /\
    r = OK (update_var out x s) /\ step_inst k X' inst t = OK (update_var out y t) /\
    step_taint inst s (update_var out x s) tn = tn with t_var := tn.t_var |+ (out,m) /\
    fmp_value_rel sm (FLOOKUP (step_prov PG G inst (update_var out x s)) out) m x y` by (
    Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
    >- (
      `elo < dimword (:256) /\ ~in_revert_forward fn s /\
       (stk = [] ==> !z. fl = SOME z ==>
         ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
       (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl)` by fs[] >>
      `lo < dimword (:256)` by simp[] >>
      `access_ok (fmp_memory_ceiling eom fl) G fn inst s` by
        (drule_all fmp_stretch_access_ceiling >> simp[]) >>
      drule_all fmp_focus_mem_reads_update >>
      disch_then (qspec_then `X'` strip_assume_tac) >>
      mp_tac (Q.INST [`PG` |-> `PG`, `G` |-> `G`, `w` |-> `a`, `s` |-> `s`,
        `tn` |-> `tn`, `out` |-> `out`] fmp_mem_read_ghost) >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl [`out`, `a`, `b`, `out_taint tn inst s`] >>
      simp[FLOOKUP_DRESTRICT, fmp_value_rel_def, ld_value_agree_scalar]) >>
    Cases_on `MEM inst.inst_opcode [ADD; SUB]`
    >- (
      drule_all fmp_focus_affine_update >>
      disch_then (qspec_then `X'` strip_assume_tac) >>
      qexistsl [`out`, `x`, `y`, `{}`] >> simp[] >>
      Cases_on `out_prov PG G inst (update_var out x s)` >>
      gvs[step_prov_def, set_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
    Cases_on `MEM inst.inst_opcode [LT; GT; EQ]`
    >- (
      `lo < dimword (:256)` by simp[] >>
      drule_all fmp_focus_compare_update >>
      disch_then (qspec_then `X'` strip_assume_tac) >>
      qexistsl [`out`, `x`, `x`, `{}`] >>
      simp[fmp_value_rel_def, ld_value_agree_scalar, word_agree_except_def]) >>
    Cases_on `MEM inst.inst_opcode [SHL; SHR; SAR]`
    >- (
      drule_all fmp_focus_shift_update >>
      disch_then (qspec_then `X'` strip_assume_tac) >>
      qexistsl [`out`, `x`, `y`, `out_taint tn inst s`] >>
      simp[fmp_value_rel_def, ld_value_agree_scalar]) >>
    `MEM inst.inst_opcode [MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
      SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET]` by fs[MEM] >>
    drule_all fmp_focus_clean_scalar_update >>
    disch_then (qspec_then `X'` strip_assume_tac) >>
    qexistsl [`out`, `x`, `y`, `m`] >>
    simp[fmp_value_rel_def, ld_value_agree_scalar]) >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  qabbrev_tac `s1 = update_var out x s` >>
  qabbrev_tac `t1 = update_var out y t` >>
  `s1 = update_var out x (s with vs_gas_readings := s.vs_gas_readings) /\
    t1 = update_var out y (t with vs_gas_readings := s.vs_gas_readings)` by
    simp[Abbr `s1`, Abbr `t1`, venom_state_component_equality, update_var_def] >>
  `~retpc_var fn out ==>
    fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) out)
      (op_taint (step_taint inst s s1 tn) (Var out)) x y` by
    (qpat_assum `step_taint inst s s1 tn = _` SUBST1_TAC >>
     simp_tac (srw_ss()) [op_taint_def, FLOOKUP_UPDATE] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  drule_all fmp_stretch_ordinary_update_suc >> strip_tac >>
  qexistsl_tac [`s1`, `t1`] >> simp_tac (srw_ss()) [] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val read_ops = ``[GAS; CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; CHAINID;
  COINBASE; TIMESTAMP; NUMBER; PREVRANDAO; GASLIMIT; BASEFEE; BLOBBASEFEE;
  CALLDATASIZE; CODESIZE; RETURNDATASIZE; SELFBALANCE; BLOCKHASH; BLOBHASH;
  BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD]``;

Theorem fmp_stretch_read_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  MEM inst.inst_opcode ^read_ops /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?out x rs s1 t1.
    inst.inst_outputs = [out] /\
    (if inst.inst_opcode = GAS
     then x = HD (s.vs_gas_readings ++ [0w]) /\ rs = DROP 1 s.vs_gas_readings
     else rs = s.vs_gas_readings) /\
    s1 = update_var out x (s with vs_gas_readings := rs) /\
    t1 = update_var out x (t with vs_gas_readings := rs) /\
    r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP]` by
    fs[MEM, is_terminator_def, pre_fmp_opcode_def] >>
  drule_all fmp_stretch_ordinary_frame_facts >> strip_tac >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  drule_all fmp_focus_read_update >>
  disch_then (qspec_then `X'` strip_assume_tac) >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  qabbrev_tac `s1 = update_var out x (s with vs_gas_readings := rs)` >>
  qabbrev_tac `t1 = update_var out x (t with vs_gas_readings := rs)` >>
  `~retpc_var fn out ==>
    fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) out)
      (op_taint (step_taint inst s s1 tn) (Var out)) x x` by
    simp[Abbr `s1`, op_taint_def, FLOOKUP_UPDATE,
         fmp_value_rel_def, ld_value_agree_scalar, word_agree_except_def] >>
  `s1 = update_var out x (s with vs_gas_readings := rs) /\
    t1 = update_var out x (t with vs_gas_readings := rs)` by
    simp_tac (srw_ss()) [Abbr `s1`, Abbr `t1`] >>
  `step_taint inst s s1 tn = tn with t_var := tn.t_var |+ (out,{})` by
    simp[Abbr `s1`] >>
  drule_all fmp_stretch_ordinary_update_suc >> strip_tac >>
  qexistsl_tac [`out`, `x`, `rs`, `s1`, `t1`] >> PURE_REWRITE_TAC [REFL_CLAUSE, AND_CLAUSES] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem fmp_stretch_clean_scalar_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET; SHL; SHR; SAR; LT; GT; EQ]` by fs[MEM] >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by (fs[MEM] >> gvs[]) >>
  `~MEM inst.inst_opcode [LT; GT; EQ]` by (fs[MEM] >> gvs[]) >>
  mp_tac (Q.INST [`X` |-> `X`, `gs` |-> `gs`, `p` |-> `p`] fmp_stretch_scalar_step) >>
  simp[]
QED

Theorem fmp_stretch_affine_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [ADD; SUB] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET; SHL; SHR; SAR; LT; GT; EQ]` by fs[MEM] >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by (fs[MEM] >> gvs[]) >>
  `~MEM inst.inst_opcode [LT; GT; EQ]` by (fs[MEM] >> gvs[]) >>
  mp_tac (Q.INST [`X` |-> `X`, `gs` |-> `gs`, `p` |-> `p`] fmp_stretch_scalar_step) >>
  simp[]
QED

Theorem fmp_stretch_memory_read_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
    SLT; SGT; ISZERO; AND; OR; XOR; NOT; SIGNEXTEND; BYTE; OFFSET; SHL; SHR; SAR; LT; GT; EQ]` by fs[MEM] >>
  `~MEM inst.inst_opcode [LT; GT; EQ]` by (fs[MEM] >> gvs[]) >>
  mp_tac (Q.INST [`X` |-> `X`, `gs` |-> `gs`, `p` |-> `p`] fmp_stretch_scalar_step) >>
  simp[]
QED

Theorem fmp_stretch_memory_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
      s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
      fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
        PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
      source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
        fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP]` by
    fs[MEM, is_terminator_def, pre_fmp_opcode_def] >>
  drule_all fmp_stretch_ordinary_frame_facts >> strip_tac >>
  `lo < dimword (:256)` by simp[] >>
  `inst.inst_outputs = []` by
    (`inst_wf inst` by
      (qpat_assum `active_inst fn inst s` (mp_tac o MATCH_MP active_inst_mem_fn_insts) >>
       fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
       metis_tac[]) >>
     fs[MEM] >> gvs[inst_wf_def]) >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `access_ok (fmp_memory_ceiling eom fl) G fn inst s` by
    (`stk = [] ==> !z. fl = SOME z ==>
       ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z` by metis_tac[] >>
     drule_all fmp_stretch_access_ceiling >> simp[]) >>
  `ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom fl)
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))` by
    (irule fmpStagePointRangesTheory.fmp_mem_geometry_numeric_floor >>
     qexistsl [`lo`, `w2n fmp`, `s.vs_fmp`] >> simp[] >>
     Cases_on `fl` >> fs[] >> Cases_on `stk = []` >> fs[fmp_stretch_floor_def]) >>
  Cases_on `?s1. r = OK s1`
  >- (pop_assum strip_assume_tac >>
      qpat_x_assum `r = OK _` SUBST_ALL_TAC >>
      `?t1. step_inst k X' inst t = OK t1 /\
        s1 = s with vs_memory := s1.vs_memory /\
        t1 = t with vs_memory := t1.vs_memory /\
        ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom fl)
          (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory /\
        step_taint inst s s1 tn = tn with t_mem := mem_taint tn inst s s1` by (
        Cases_on `MEM inst.inst_opcode [MSTORE; MSTORE8]`
        >- (drule_all fmp_focus_mem_store_step >>
            disch_then (qspec_then `X'` strip_assume_tac) >>
            qexists_tac `t1` >> simp[] >> irule fmp_mem_store_ghost >> simp[]) >>
        `MEM inst.inst_opcode [MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]` by fs[MEM] >>
        `?t1. step_inst k X' inst t = OK t1 /\
          ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom fl)
            (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory` by (
          Cases_on `inst.inst_opcode = MCOPY`
          >- (drule_all fmp_focus_mcopy_step >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
          `MEM inst.inst_opcode [CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]` by
            fs[MEM] >>
          drule_all fmp_focus_clean_copy_step >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
        `s1 with vs_memory := s.vs_memory = s` by metis_tac[fmp_mem_copy_frame] >>
        `t1 with vs_memory := t.vs_memory = t` by metis_tac[fmp_mem_copy_frame] >>
        qexists_tac `t1` >> simp[] >>
        conj_tac
        >- (qpat_assum `s1 with vs_memory := _ = s`
              (mp_tac o Q.AP_TERM `\u:venom_state. u with vs_memory := s1.vs_memory`) >>
            simp[]) >>
        conj_tac
        >- (qpat_assum `t1 with vs_memory := _ = t`
              (mp_tac o Q.AP_TERM `\u:venom_state. u with vs_memory := t1.vs_memory`) >>
            simp[]) >>
        irule fmp_mem_copy_taint >> simp[]) >>
      pop_assum strip_assume_tac >>
      `inst.inst_opcode <> INVOKE /\ fmp_stage_lowered infos ctx runner fn fn'` by
        fs[MEM, fmp_frame_rel_at_def] >>
      mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `u` |-> `s1`]
        fmp_stretch_source_next_sites) >>
      impl_tac >- (simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
      strip_tac >>
      `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp) (w2n fmp)
         (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
         PG (step_prov PG G inst s1) tn.t_var
         (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
        (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `inst` |-> `inst`,
           `s` |-> `s`, `t` |-> `t`, `s1` |-> `s1`, `t1` |-> `t1`, `tn` |-> `tn`,
           `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
           `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) stk`, `elo` |-> `elo`, `lo` |-> `lo`,
           `sm` |-> `sm`, `PG` |-> `PG`, `G` |-> `G`,
           `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `seed` |-> `seed`]
             fmp_frame_ordinary_suc) >>
         impl_tac >-
           (qpat_assum `s1 = _ with vs_memory := _` (PURE_ONCE_REWRITE_TAC o single) >>
            qpat_assum `t1 = _ with vs_memory := _` (PURE_ONCE_REWRITE_TAC o single) >>
            simp[] >> metis_tac[]) >> simp[]) >>
      qexists_tac `OK t1` >> simp[] >>
      simp[fmp_focus_rel_at_def] >>
      qpat_x_assum `s1 = _ with vs_memory := _` (SUBST_ALL_TAC) >>
      qpat_x_assum `t1 = _ with vs_memory := _` (SUBST_ALL_TAC) >>
      fs[fmp_focus_rel_at_def, o1LowerDloadSharedTheory.ld_shared_agree_def]) >>
  `~MEM inst.inst_opcode [MSTORE; MSTORE8]` by
    metis_tac[fmp_mem_store_terminating_result] >>
  `MEM inst.inst_opcode [MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]` by fs[MEM] >>
  drule_all fmp_focus_copy_abort >>
  disch_then (qspec_then `X'` strip_assume_tac) >>
  qexists_tac `Abort ExHalt_abort (halt_state (set_returndata [] t))` >>
  fs[halt_state_def, set_returndata_def]
QED

Theorem fmp_stretch_memory_write_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [MSTORE; MSTORE8] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]` by fs[MEM] >>
  drule_all fmp_mem_store_terminating_result >> strip_tac >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  drule_all fmp_stretch_memory_step >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem fmp_stretch_memory_copy_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
      s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
      fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
        PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
      source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
        fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]` by fs[MEM] >>
  drule_all fmp_stretch_memory_step >> simp[]
QED

Theorem fmp_focus_shared_step_ok[local]:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  taint_ok fn tn inst s /\ fn_static_o2_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  access_ok ceiling G fn inst s /\
  ld_memory_agree (fmp_ld_sites sm) ceiling tn.t_mem s.vs_memory t.vs_memory /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  ld_joint_geometry (fmp_ld_sites sm) FEMPTY ceiling
    (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm)))) /\
  fn_inst_wf fn /\ s.vs_returndata = t.vs_returndata /\ s.vs_halted = t.vs_halted /\
  (LENGTH s.vs_requests < LENGTH s1.vs_requests ==>
    accounts_agree_except D s.vs_accounts t.vs_accounts /\
    transient_agree_except D s.vs_transient t.vs_transient) /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  MEM inst.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] /\
  step_inst k X inst s = OK s1 ==>
  ?t1. step_inst k X' inst t = OK t1 /\
    (!v. ~MEM v inst.inst_outputs ==>
      FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
      FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
    (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
      ?y. FLOOKUP t1.vs_vars v = SOME y /\
        (~retpc_var fn v ==> fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
          (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
    ld_memory_agree (fmp_ld_sites sm) ceiling
      (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address (step_taint inst s s1 tn) s1 t1 /\
    s1.vs_returndata = t1.vs_returndata /\
    ~s1.vs_halted /\ ~t1.vs_halted /\
    s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
    s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
    s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
    s1.vs_block_ctx = s.vs_block_ctx /\ s1.vs_data_section = s.vs_data_section /\
    s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
    s1.vs_prev_hashes = s.vs_prev_hashes /\
    s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
    t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
    t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
    t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
    t1.vs_block_ctx = t.vs_block_ctx /\ t1.vs_data_section = t.vs_data_section /\
    t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
    t1.vs_prev_hashes = t.vs_prev_hashes /\
    t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp
Proof
  strip_tac >> Cases_on `MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL]`
  >- (drule_all fmp_focus_calls_ok >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
  Cases_on `MEM inst.inst_opcode [CREATE; CREATE2]`
  >- (drule_all fmp_focus_creates_ok >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
  `MEM inst.inst_opcode [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]` by fs[MEM] >>
  drule_all fmp_focus_effects_ok >> disch_then (qspec_then `X'` ACCEPT_TAC)
QED

Theorem fmp_stretch_shared_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
      s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
      fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
        PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
      source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
        fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP]` by
    fs[MEM, is_terminator_def, pre_fmp_opcode_def] >>
  drule_all fmp_stretch_ordinary_frame_facts >> strip_tac >>
  `lo < dimword (:256) /\ inst.inst_opcode <> INVOKE` by fs[MEM] >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `access_ok (fmp_memory_ceiling eom fl) G fn inst s` by
    (`stk = [] ==> !z. fl = SOME z ==>
       ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z` by metis_tac[] >>
     drule_all fmp_stretch_access_ceiling >> simp[]) >>
  Cases_on `?s1. r = OK s1`
  >- (pop_assum strip_assume_tac >>
      qpat_x_assum `r = OK _` SUBST_ALL_TAC >>
      `ld_joint_geometry (fmp_ld_sites sm) FEMPTY (fmp_memory_ceiling eom fl)
        (MAP FST (SET_TO_LIST (FDOM (fmp_ld_sites sm))))` by
        (irule fmpStagePointRangesTheory.fmp_mem_geometry_numeric_floor >>
         qexistsl [`lo`, `w2n fmp`, `s.vs_fmp`] >> simp[] >>
         Cases_on `fl` >> fs[] >> Cases_on `stk = []` >> fs[fmp_stretch_floor_def]) >>
      `LENGTH s.vs_requests < LENGTH s1.vs_requests ==>
        accounts_agree_except D s.vs_accounts t.vs_accounts /\
        transient_agree_except D s.vs_transient t.vs_transient` by
        (strip_tac >> irule fmp_focus_external_world >> simp[] >>
         goal_assum (drule_at (Pat `ld_shared_agree D _ tn s t`)) >>
         `inst.inst_opcode <> GAS` by fs[MEM] >>
         `step_inst k X inst (s with vs_gas_readings := zs0) =
           OK (s1 with vs_gas_readings := zs0)` by
           (mp_tac (Q.INST [`ws` |-> `zs0`] dftGasToListReplayTheory.replay_base_non_gas) >>
            fs[step_inst_def]) >>
         qpat_assum `?stk1. stack_gas_variant stk stk1 /\ _`
           (qx_choose_then `stk1` strip_assume_tac) >>
         `frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst
           (s with vs_gas_readings := zs0)` by metis_tac[frame_reachable_while_unrestricted] >>
         `taint_within F D X (fmp_src_root vs' fmp gf)` by
           fs[fmp_stretch_root_def, fmp_stage_input_def, o1_static_inv_def] >>
         qpat_x_assum `taint_within F _ _ _` (mp_tac o cj 1 o REWRITE_RULE [taint_within_def]) >>
         disch_then (qspecl_then [`stk1`,`PG`,`G`,`tn`,`fn`,`inst`,
           `s with vs_gas_readings := zs0`,`k`,`s1 with vs_gas_readings := zs0`] mp_tac) >>
         simp[]) >>
      drule_all fmp_focus_shared_step_ok >> disch_then (qspec_then `X'` strip_assume_tac) >>
      `fmp_stage_lowered infos ctx runner fn fn'` by fs[fmp_frame_rel_at_def] >>
      mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `u` |-> `s1`]
        fmp_stretch_source_next_sites) >>
      impl_tac >- (simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
      strip_tac >>
      `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp) (w2n fmp)
         (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
         PG (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
         (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
        (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `inst` |-> `inst`,
           `s` |-> `s`, `t` |-> `t`, `s1` |-> `s1`, `t1` |-> `t1`, `tn` |-> `tn`,
           `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
           `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) stk`, `elo` |-> `elo`, `lo` |-> `lo`,
           `sm` |-> `sm`, `PG` |-> `PG`, `G` |-> `G`,
           `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `seed` |-> `seed`]
             fmp_frame_ordinary_suc) >>
         impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
      qexists_tac `OK t1` >> simp[] >>
      conj_tac >- fs[ld_shared_agree_def] >>
      fs[fmp_focus_rel_at_def, ld_shared_agree_def]) >>
  `step_inst k X' inst t = Abort ExHalt_abort (halt_state (set_returndata [] t)) /\
   r = Abort ExHalt_abort (halt_state (set_returndata [] s))` by
    (Cases_on `MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL]`
     >- (drule_all fmp_focus_calls_dead >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
     Cases_on `MEM inst.inst_opcode [CREATE; CREATE2]`
     >- (drule_all fmp_focus_creates_dead >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
     `MEM inst.inst_opcode [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]` by fs[MEM] >>
     drule_all fmp_focus_effects_dead >> disch_then (qspec_then `X'` ACCEPT_TAC)) >>
  qexists_tac `Abort ExHalt_abort (halt_state (set_returndata [] t))` >>
  fs[halt_state_def, set_returndata_def, ld_shared_agree_def]
QED

Theorem fmp_stretch_external_call_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
      s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
      fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
        PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
      source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
        fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]` by fs[MEM] >>
  drule_all fmp_stretch_shared_step >> simp[]
QED

Theorem fmp_stretch_create_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [CREATE; CREATE2] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
      s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
      fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
        PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
      source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
        fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]` by fs[MEM] >>
  drule_all fmp_stretch_shared_step >> simp[]
QED

Theorem fmp_stretch_shared_effect_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\ ~in_revert_forward fn s /\
  (stk = [] ==> !z. fl = SOME z ==>
    z <= w2n fmp /\ ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= z) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp fl) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
      s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
      fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
        (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
        PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
      source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
        fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode
    [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]` by fs[MEM] >>
  drule_all fmp_stretch_shared_step >> simp[]
QED

Theorem fmp_stretch_copy_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  MEM inst.inst_opcode [PARAM; ASSIGN; NOP; ASSERT; ASSERT_UNREACHABLE] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?r'. active_inst fn' inst t /\ step_inst k X' inst t = r' /\
    case r of
    | OK s1 => ?t1. r' = OK t1 /\
        s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
        fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
          (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
          PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
          (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
        source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
          fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    | Abort ab se => ?te. r' = Abort ab te /\
        se.vs_returndata = te.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `pre_fmp_opcode inst.inst_opcode /\ ~is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP]` by
    fs[MEM, is_terminator_def, pre_fmp_opcode_def] >>
  drule_all fmp_stretch_ordinary_frame_facts >> strip_tac >>
  qpat_assum `fmp_focus_rel_at infos ctx runner seed D sm _ _ eom _ elo lo F fn fn' PG G tn s t fl`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `s.vs_gas_readings = t.vs_gas_readings` by fs[ld_shared_agree_def] >>
  Cases_on `MEM inst.inst_opcode [PARAM; ASSIGN]`
  >- (drule_all fmp_focus_copy_update >>
      disch_then (qspec_then `X'` strip_assume_tac) >>
      qpat_x_assum `r = _` SUBST_ALL_TAC >>
      qabbrev_tac `s1 = update_var out x s` >>
      qabbrev_tac `t1 = update_var out y t` >>
      `s1 = update_var out x (s with vs_gas_readings := s.vs_gas_readings) /\
        t1 = update_var out y (t with vs_gas_readings := s.vs_gas_readings)` by
        simp[Abbr `s1`, Abbr `t1`, venom_state_component_equality, update_var_def] >>
      `~retpc_var fn out ==>
        fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) out)
          (op_taint (step_taint inst s s1 tn) (Var out)) x y` by
        (`s1 = update_var out x s` by simp[Abbr `s1`] >>
         mp_tac fmp_copy_output_value >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         qpat_assum `s1 = update_var out x s` SUBST1_TAC >>
         DISCH_THEN ACCEPT_TAC) >>
      drule_all fmp_stretch_ordinary_update_suc >> strip_tac >>
      qexists_tac `OK t1` >> simp_tac (srw_ss()) [] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `MEM inst.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
  drule_all fmp_focus_copy_idle_step >>
  disch_then (qspec_then `X'` strip_assume_tac)
  >- (`inst_wf inst` by
        (qpat_assum `active_inst fn inst s` (mp_tac o MATCH_MP active_inst_mem_fn_insts) >>
         fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      drule_all (Q.INST [`s` |-> `s`, `tn` |-> `tn`] fmp_copy_idle_ghosts) >> strip_tac >>
      `fmp_stage_lowered infos ctx runner fn fn' /\ inst.inst_opcode <> INVOKE` by
        fs[fmp_frame_rel_at_def, MEM] >>
      `step_inst k X inst s = OK s` by simp[] >>
      mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `u` |-> `s`]
        fmp_stretch_source_next_sites) >>
      impl_tac >- (simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
      strip_tac >>
      `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp) (w2n fmp)
         (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
         PG (step_prov PG G inst s) (step_taint inst s s tn).t_var
         (s with vs_inst_idx := SUC s.vs_inst_idx) (t with vs_inst_idx := SUC t.vs_inst_idx)` by
        (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `inst` |-> `inst`,
           `s` |-> `s`, `t` |-> `t`, `s1` |-> `s`, `t1` |-> `t`, `tn` |-> `tn`,
           `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
           `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) stk`, `elo` |-> `elo`, `lo` |-> `lo`,
           `sm` |-> `sm`, `PG` |-> `PG`, `G` |-> `G`,
           `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `seed` |-> `seed`]
             fmp_frame_ordinary_suc) >>
         simp[] >> impl_tac >- (qexists_tac `P` >> simp[]) >> simp[]) >>
      qexists_tac `OK t` >> fs[fmp_focus_rel_at_def, ld_shared_agree_def]) >>
  qexists_tac `r'` >> simp[]
QED

Theorem fmp_stretch_retpc_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  source_frame_sites (w2n fmp) stk PG G fn s /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 n t1. r = OK s1 /\ 1 <= n /\ n <= 2 /\
    (!fuel. fmp_target_run fuel X' fn.fn_name t n t1) /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `~fn_is_context_entry ctx fn` by
    (`MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
     fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >>
     gvs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_is_context_entry_def,
         entry_fn_no_params_def, EVERY_MEM] >> metis_tac[is_param_opcode_def]) >>
  `fmp_stage_root infos ctx fn <> NONE ==> ~fn_is_context_entry ctx fn` by simp[] >>
  drule_all fmp_focus_retpc_step >> strip_tac >>
  `fmp_stage_lowered infos ctx runner fn fn' /\
   s.vs_gas_readings = t.vs_gas_readings` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def, ld_shared_agree_def] >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode` by
    simp[is_terminator_def] >>
  `step_inst k X inst s = OK s1` by simp[] >>
  mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `u` |-> `s1`]
    fmp_stretch_source_next_sites) >>
  impl_tac >- (simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
  strip_tac >>
  qexistsl [`s1`, `n`, `t1`] >> simp[]
QED
Theorem fmp_stretch_compare_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [LT; GT; EQ] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  elo < dimword (:256) /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`X` |-> `X`, `gs` |-> `gs`, `p` |-> `p`] fmp_stretch_scalar_step) >>
  simp[] >> fs[MEM] >> gvs[]
QED

Theorem fmp_stretch_shift_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\ ctx.ctx_entry = X.ctx_entry /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn inst (s with vs_gas_readings := zs)) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\ ~decode_stop G tn fn s /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn inst s /\ ~s.vs_halted /\
  s.vs_gas_readings = t.vs_gas_readings /\
  MEM inst.inst_opcode [SHL; SHR; SAR] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  ?s1 t1. r = OK s1 /\ active_inst fn' inst t /\ step_inst k X' inst t = OK t1 /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = s.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo F fn fn'
      PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    source_frame_sites (w2n fmp) stk PG (step_prov PG G inst s1)
      fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`X` |-> `X`, `gs` |-> `gs`, `p` |-> `p`] fmp_stretch_scalar_step) >>
  simp[] >> fs[MEM] >> gvs[]
QED
