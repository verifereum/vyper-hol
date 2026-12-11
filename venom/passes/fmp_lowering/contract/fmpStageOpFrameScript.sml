(*
 * The stage relation after one ordinary instruction, rebuilt from the
 * local result fmpStageOpSimPure and fmpStageOpSimMem give: the frame moves to the next index
 * of its block with its runner, ledger and site map unchanged.
 *
 * TOP-LEVEL:
 *   fmp_stage_op_frame - the stage relation at the next index
 *)
Theory fmpStageOpFrame
Ancestors
  fmpStageControl fmpStageOpBase fmpStageReclaimSound fmpStageRel
  fmpLowerReclaimPlan fmpLedgerProps livenessProofs ptrDiscipline
  o1PassContract venomExecSemantics venomState venomInst
  decoderGhostFramePtr venomFnInstsProofs fmpStepAnalysis fmpStepStack
  list venomWf fmpReclaimDefs fmpAnalysisDefs fmpStepReclaim contextCodegenRel
  frameHistoryCfg simplifyCfgPhiSemantics venomWfProps fmpStageBlockSimEntryShape
  fmpEntryRootPhase fmpRestoreErase fmpRestoreErasePlan fmpRestoreEraseShape
  fmpSourceErasedPoint fmpRestoreEraseProps fmpRestoreCheck fmpAliasProps
  fmpAliasDefs finite_map pred_set fmpStageRelWithMarks

Theorem frame_reachable_dfs:
  EVERY wf_function C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn inst s ==>
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >> drule_all frame_reachable_cfg_histories >> strip_tac >>
  drule frame_history_cfg_invariant >> simp[] >> strip_tac >>
  `wf_function fn` by gvs[EVERY_MEM] >>
  gvs[frame_history_cfg_def] >>
  irule fn_reachable_in_cfg_dfs_pre >> simp[] >>
  irule scfg_path_member_reachable >>
  qexists_tac `history_visits h` >>
  simp[] >> metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]
QED

Theorem fmp_live_ordinary_suc:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb
    (SUC s.vs_inst_idx)) /\ ~MEM v inst.inst_outputs ==>
  MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  drule_all frame_reachable_dfs >> strip_tac >>
  `wf_function fn` by gvs[o1_fn_shape_def] >>
  gvs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.wf_lookup_block] >>
  drule live_vars_at_propagate >> simp[inst_defs_def] >>
  disch_then irule >> simp[] >> metis_tac[]
QED

Theorem fmp_ordinary_not_reclaim:
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA] ==>
  ~fmp_is_reclaim_point infos inst
Proof
  strip_tac >> spose_not_then assume_tac >>
  drule fmp_reclaim_point_opcodes >>
  gvs[] >> metis_tac[is_terminator_def]
QED

Theorem fmp_ordinary_analysis_suc[local]:
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  inst = EL idx bb.bb_instructions /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
  df_at NONE states bb.bb_label idx = SOME st ==>
  ?st'. df_at NONE states bb.bb_label (SUC idx) = SOME st' /\
    st'.frs_stack = st.frs_stack
Proof
  strip_tac >>
  `~fmp_is_reclaim_point infos inst` by
    (irule fmp_ordinary_not_reclaim >> gvs[]) >>
  `~fmp_clears_marks infos inst` by
    gvs[fmp_clears_marks_def, fmp_callee_info_def, fmp_invoke_target_def] >>
  drule_all fmp_reclaim_states_df_at_suc >>
  simp[fmp_transfer_def, fmp_reclaim_step_def, fmp_pop_at_def,
       fmp_apply_effect_def] >> gvs[]
QED

Triviality fmp_frame_covers_live_step:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fn_static_ptr_ok P fn /\ fn_inst_wf fn /\ pre_fmp_syntax_ok fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  MEM inst (fn_insts (strip_dalloca_restores fn)) /\ inst.inst_opcode <> DALLOCA /\
  (!u. MEM (Var u) inst.inst_operands ==> MEM u live) /\
  (!v. MEM v live' /\ ~MEM v inst.inst_outputs ==> MEM v live) /\
  fmp_frame_covers sm env eb lo (DRESTRICT G (set live)) /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> 0 < z) /\
  (!b z. MEM (SOME (b,z)) PG /\ 0 < z ==> b+z <= eb) ==>
  fmp_frame_covers sm env eb lo (DRESTRICT (step_prov PG G inst s1) (set live'))
Proof
  strip_tac >>
  simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
  mp_tac (Q.INST [`i` |-> `inst`, `v` |-> `v`, `t` |-> `s1`,
                  `live` |-> `live`, `b` |-> `b`, `z` |-> `z`]
           source_step_live_origin) >>
  impl_tac >- (rpt conj_tac >> simp[] >> metis_tac[]) >> strip_tac
  >- (`0 < z` by metis_tac[] >>
      `b+z <= eb` by metis_tac[] >> decide_tac) >>
  qpat_assum `fmp_frame_covers _ _ _ _ _`
    (mp_tac o SRULE [fmp_frame_covers_def, FLOOKUP_DRESTRICT]) >>
  metis_tac[]
QED

Theorem fmp_ordinary_root_at_boundary:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  ~MEM (EL idx bb.bb_instructions).inst_opcode [PHI; RETPC_PARAM] /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
     (fn_is_context_entry ctx fn ==> entry_fn_no_params fn)) /\
  fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <> SUC idx
Proof
  strip_tac >>
  `rl = lbl` by gvs[fmp_stage_root_at_def, AllCaseEqs()] >> gvs[] >>
  Cases_on `lbl = (HD fn.fn_blocks).bb_label`
  >- (qpat_x_assum `fmp_stage_root_at _ _ _ _ = _` mp_tac >>
      simp[fmp_stage_root_at_def] >>
      Cases_on `fmp_stage_root infos ctx fn` >> simp[fmp_stage_roots_def] >>
      rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
      drule fmp_entry_root_label >> strip_tac >> gvs[] >>
      Cases_on `fn_is_context_entry ctx fn` >>
      simp[AllCaseEqs()] >> rpt strip_tac
      >- (drule alistTheory.ALOOKUP_MEM >> gvs[MEM_MAP] >>
          metis_tac[fmp_stage_root_crossing, MEM]) >>
      gvs[] >> metis_tac[fmp_stage_root_crossing, MEM]) >>
  drule_all fmp_entry_nonentry_root_position >> strip_tac >> gvs[] >>
  metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi, DECIDE ``n < SUC n``, MEM]
QED

Theorem fmp_ordinary_root_boundary:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  MEM fn C.ctx_functions /\ o1_fn_shape C fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  active_inst fn inst s /\ ~MEM inst.inst_opcode [PHI; RETPC_PARAM] ==>
  !rl rp. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) ==>
    rp <> SUC s.vs_inst_idx
Proof
  rpt strip_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
      (fn_is_context_entry ctx fn ==> entry_fn_no_params fn)` by
    (rpt strip_tac >> drule_all fmp_stage_witness_pin >>
     gvs[o1_fn_shape_def]) >>
  gvs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.wf_lookup_block, o1_fn_shape_def] >>
  metis_tac[fmp_ordinary_root_at_boundary, MEM]
QED

Theorem fmp_entry_phase_ordinary_suc:
  (!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==>
     rp <> SUC idx) ==>
  fmp_stage_entry_phase infos ctx fn lbl (SUC idx) =
  fmp_stage_entry_phase infos ctx fn lbl idx
Proof
  strip_tac >> Cases_on `fmp_stage_root_at infos ctx fn lbl` >>
  simp[fmp_stage_entry_phase_def] >> rename1 `SOME root` >>
  PairCases_on `root` >> fs[] >>
  `root1 <= SUC idx <=> root1 <= idx` by gvs[] >> simp[]
QED

Theorem fmp_before_root_ordinary_suc:
  (!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==>
     rp <> SUC idx) ==>
  (fmp_stage_before_root infos ctx fn lbl (SUC idx) <=>
   fmp_stage_before_root infos ctx fn lbl idx)
Proof
  strip_tac >> drule fmp_entry_phase_ordinary_suc >> strip_tac >>
  Cases_on `fn_is_context_entry ctx fn` >> simp[fmp_stage_before_root_def] >>
  Cases_on `fmp_stage_root_at infos ctx fn lbl` >> simp[] >>
  rename1 `SOME root` >> PairCases_on `root` >> fs[] >> gvs[]
QED

Theorem fmp_locked_floor_ordinary_suc:
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_fmp = s.vs_fmp /\
  (!fn' infos ctx runner.
     lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
     fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn ==>
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) =
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx) ==>
  fmp_locked_floor C' fmp0 raw0 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    lo stk ts floor
Proof
  strip_tac >> Cases_on `stk` >> Cases_on `ts` >>
  fs[fmp_locked_floor_def, fmp_entry_snapshot_def]
  >- (gvs[] >> qexistsl_tac [`infos`,`ctx`,`runner`] >> simp[] >>
      first_x_assum drule_all >> simp[])
  >- (rename1 `fmp_entry_snapshot _ _ _ [] (p::_) = _` >>
      PairCases_on `p` >> gvs[fmp_entry_snapshot_def]) >>
  rename1 `fmp_entry_snapshot _ _ _ (_::_) (p::_) = _` >>
  PairCases_on `p` >> gvs[fmp_entry_snapshot_def] >> metis_tac[]
QED

Triviality fmp_ordinary_allocation_dead:
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  ~MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] /\
  (!u. MEM (Var u) inst.inst_operands ==> MEM u live) /\
  (!v. MEM v live' /\ ~MEM v inst.inst_outputs ==> MEM v live) /\
  ~fmp_allocation_live env (fn_insts (strip_dalloca_restores fn)) live id ==>
  ~fmp_allocation_live env (fn_insts (strip_dalloca_restores fn)) live' id
Proof
  simp[fmp_allocation_live_def, EXISTS_MEM] >> rpt strip_tac >>
  Cases_on `MEM id (fmp_bases env v)` >> simp[] >>
  Cases_on `MEM v inst.inst_outputs`
  >- (drule_all fmp_base_analyze_origin >> strip_tac >>
      drule fmp_base_output_member >> strip_tac >>
      `i = inst` by
        (mp_tac (Q.SPECL [`fn`, `i`, `inst`, `v`] ssa_outputs_same_inst) >>
         fs[GSYM fn_insts_def, strip_dalloca_restores_insts, MEM_FILTER]) >>
      gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality fmp_ordinary_frontier_suc:
  fmp_stage_frontier infos fn erased env live sm seed raw_base lo regions raw_fmp /\
  (!id. ~fmp_allocation_live env (fn_insts erased) live id ==>
        ~fmp_allocation_live env (fn_insts erased) live' id) ==>
  fmp_stage_frontier infos fn erased env live' sm seed raw_base lo regions raw_fmp
Proof
  simp[fmp_stage_frontier_def] >> metis_tac[]
QED

Theorem fmp_env_rel_step:
  fmp_env_rel sm fn live G tn.t_var s t /\
  (!v. MEM v live' /\ ~MEM v inst.inst_outputs ==> MEM v live) /\
  (!v. ~MEM v inst.inst_outputs ==>
    FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
    FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
  (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
    ?y. FLOOKUP t1.vs_vars v = SOME y /\
      (~retpc_var fn v ==> fmp_value_rel sm
        (FLOOKUP (step_prov PG G inst s1) v)
        (op_taint (step_taint inst s s1 tn) (Var v)) x y)) ==>
  fmp_env_rel sm fn live' (step_prov PG G inst s1)
    (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := i) (t1 with vs_inst_idx := j)
Proof
  simp[fmp_env_rel_def] >> rpt strip_tac >>
  Cases_on `MEM v inst.inst_outputs`
  >- (gvs[op_taint_def] >> metis_tac[]) >>
  `FLOOKUP (step_prov PG G inst s1) v = FLOOKUP G v` by
    simp[step_prov_other_output] >>
  `op_taint (step_taint inst s s1 tn) (Var v) = op_taint tn (Var v)` by
    simp[step_taint_other_output] >>
  gvs[op_taint_def] >> metis_tac[]
QED

Theorem fmp_ordinary_control_suc[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  MEM fn C.ctx_functions /\ o1_fn_shape C fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] ==>
  fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb
    (case lookup_block s.vs_current_bb fn.fn_blocks of
       NONE => [] | SOME bb => bb.bb_instructions) (SUC s.vs_inst_idx) =
  SUC (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb
    (case lookup_block s.vs_current_bb fn.fn_blocks of
       NONE => [] | SOME bb => bb.bb_instructions) s.vs_inst_idx)
Proof
  strip_tac >> fs[] >>
  `!rl rp. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) ==> rp <> SUC s.vs_inst_idx` by
    metis_tac[fmp_ordinary_root_boundary, MEM] >>
  gvs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.wf_lookup_block, o1_fn_shape_def] >>
  simp[] >> irule fmp_stage_tidx_suc >> simp[] >>
  spose_not_then assume_tac >>
  drule_all fmp_stage_plan_point >> strip_tac >>
  gvs[fmp_ordinary_not_reclaim]
QED

(* Proof before the SETFMP redraft - scratch break count, job 1999243 proof
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >> fs[] >>
  `fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) <=>
   fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    metis_tac[fmp_ordinary_root_boundary, fmp_before_root_ordinary_suc, MEM] >>
  `fmp_frame_covers sm env (fmp_frame_base (w2n fmp) stk) lo
      (step_prov PG G inst s1)` by
    (irule fmp_frame_covers_ordinary_step >> simp[] >> metis_tac[]) >>
  `?st'. df_at NONE states s.vs_current_bb (SUC s.vs_inst_idx) = SOME st' /\
      st'.frs_stack = st.frs_stack` by
    (gvs[active_inst_def] >>
     qpat_x_assum `bb.bb_label = s.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
     irule fmp_ordinary_analysis_suc >>
     gvs[o1_fn_shape_def, wf_function_def, fn_labels_def,
         pre_fmp_ops_def, EVERY_MEM, pre_fmp_opcode_def] >>
     metis_tac[]) >>
  qexists_tac `st'` >> simp[] >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx`
  >- gvs[] >>
  gvs[] >> conj_tac
  >- (Cases_on `fmp_stage_root infos ctx fn` >> fs[fmp_stage_roots_def] >>
      rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
      drule_all fmp_stage_witness_pin >> strip_tac >>
      gvs[lookup_var_def] >> metis_tac[]) >>
  qexists_tac `regions` >> simp[] >>
  irule fmp_ledger_step_frame >> metis_tac[]
QED
*)
Theorem fmp_ordinary_root_transport[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  step_inst k C inst s = OK s1 /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_roots infos ctx fn <> [] /\
  fmp_sites_ok sm fmp0 (w2n fmp) lo s.vs_fmp /\
  erased = strip_dalloca_restores fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
  eidx1 = fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) /\
  live = liveness_analyze erased /\
  fmp_base_analyze (fn_insts erased) = SOME env /\
  fmp_reclaim_states infos erased = SOME states /\
  df_at NONE states s.vs_current_bb eidx = SOME st /\
  fmp_frame_covers sm env (fmp_frame_base (w2n fmp) stk) lo
    (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
  (if fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx then
     lo = fmp_frame_lo fmp0 ts /\ st.frs_stack = [] /\
     (fn_is_context_entry ctx fn ==> fmp0 = fmp_frame_lo fmp0 ts) /\
     (~fn_is_context_entry ctx fn ==>
       fmp_frontier_rel (fmp_frame_lo fmp0 ts)
         (fmp_frame_base (w2n fmp) stk) lo s.vs_fmp /\
       LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
       LENGTH s.vs_params < LENGTH t.vs_params /\
       EL (LENGTH s.vs_params) t.vs_params = n2w (fmp_frame_lo fmp0 ts))
   else lookup_var runner t = SOME (n2w lo) /\
     ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
       MAP (\r. r.fr_mark) regions = st.frs_stack /\
       EVERY (\r. fmp_frame_lo fmp0 ts <= r.fr_lo) regions /\
       fmp_ledger_link sm (fmp_frame_base (w2n fmp) stk) lo regions /\
       (if fn_is_context_entry ctx fn then
          ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s.vs_current_bb seed /\
            fmp_stage_frontier infos fn erased env (live_vars_at live s.vs_current_bb eidx)
              sm seed (w2n fmp) lo regions s.vs_fmp /\
            EVERY (\r. seed <= r.fr_lo) regions /\
            (with_marks ==> fmp_ledger_source_marks seed (w2n fmp) s regions)
        else fmp_stage_frontier infos fn erased env (live_vars_at live s.vs_current_bb eidx)
               sm (fmp_frame_lo fmp0 ts) (fmp_frame_base (w2n fmp) stk)
               lo regions s.vs_fmp /\
             (with_marks ==> fmp_ledger_source_marks (fmp_frame_lo fmp0 ts)
                (fmp_frame_base (w2n fmp) stk) s regions))) /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_params = s.vs_params /\
  t1.vs_params = t.vs_params /\
  (!v. ~MEM v inst.inst_outputs ==>
    FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
    FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) ==>
  ?st'. df_at NONE states s1.vs_current_bb eidx1 = SOME st' /\
    fmp_frame_covers sm env (fmp_frame_base (w2n fmp) stk) lo
      (DRESTRICT (step_prov PG G inst s1) (set (live_vars_at live s1.vs_current_bb eidx1))) /\
    (if fmp_stage_before_root infos ctx fn s1.vs_current_bb (SUC s.vs_inst_idx) then
       lo = fmp_frame_lo fmp0 ts /\ st'.frs_stack = [] /\
       (fn_is_context_entry ctx fn ==> fmp0 = fmp_frame_lo fmp0 ts) /\
       (~fn_is_context_entry ctx fn ==>
         fmp_frontier_rel (fmp_frame_lo fmp0 ts)
           (fmp_frame_base (w2n fmp) stk) lo s.vs_fmp /\
         LENGTH s1.vs_params = LENGTH (fn_user_param_insts fn) /\
         LENGTH s1.vs_params < LENGTH t1.vs_params /\
         EL (LENGTH s1.vs_params) t1.vs_params = n2w (fmp_frame_lo fmp0 ts))
     else lookup_var runner (t1 with vs_inst_idx := j) = SOME (n2w lo) /\
       ?regions. fmp_ledger_ok (fn_insts fn) env
           (t1 with vs_inst_idx := j) lo regions /\
         MAP (\r. r.fr_mark) regions = st'.frs_stack /\
         EVERY (\r. fmp_frame_lo fmp0 ts <= r.fr_lo) regions /\
         fmp_ledger_link sm (fmp_frame_base (w2n fmp) stk) lo regions /\
       (if fn_is_context_entry ctx fn then
          ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s1.vs_current_bb seed /\
            fmp_stage_frontier infos fn erased env (live_vars_at live s1.vs_current_bb eidx1)
              sm seed (w2n fmp) lo regions s.vs_fmp /\
            EVERY (\r. seed <= r.fr_lo) regions /\
            (with_marks ==> fmp_ledger_source_marks seed (w2n fmp)
               (s1 with vs_inst_idx := i) regions)
        else fmp_stage_frontier infos fn erased env (live_vars_at live s1.vs_current_bb eidx1)
               sm (fmp_frame_lo fmp0 ts) (fmp_frame_base (w2n fmp) stk)
               lo regions s.vs_fmp /\
             (with_marks ==> fmp_ledger_source_marks (fmp_frame_lo fmp0 ts)
                (fmp_frame_base (w2n fmp) stk) (s1 with vs_inst_idx := i) regions)))
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >> fs[] >>
  `fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) <=>
   fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    metis_tac[fmp_ordinary_root_boundary, fmp_before_root_ordinary_suc, MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ EVERY wf_function C.ctx_functions` by
    gvs[o1_fn_shape_def, fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
  drule_all fmp_source_erased_active >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  `eidx < LENGTH eb.bb_instructions /\ EL eidx eb.bb_instructions = inst` by
    metis_tac[optionTheory.SOME_11] >>
  `eidx1 = SUC eidx` by
    (`s.vs_inst_idx < LENGTH bb.bb_instructions /\
      EL s.vs_inst_idx bb.bb_instructions = inst` by gvs[] >>
     mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `j` |-> `s.vs_inst_idx`]
              fmp_erased_index_suc) >>
     simp[arithmeticTheory.ADD1]) >>
  `MEM eb (strip_dalloca_restores fn).fn_blocks /\ eb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  drule_all (Q.INST [`fn` |-> `strip_dalloca_restores fn`, `l` |-> `s.vs_current_bb`,
                    `k` |-> `eidx`, `i` |-> `inst`] source_liveness_before) >>
  strip_tac >>
  `fmp_frame_covers sm env (fmp_frame_base (w2n fmp) stk) lo
      (DRESTRICT (step_prov PG G inst s1) (set
        (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb eidx1)))` by
    (drule_all fmp_stage_frame_sites >> strip_tac >>
     irule (Q.INST [`P` |-> `P`, `fn` |-> `fn`,
                    `live` |-> `live_vars_at (liveness_analyze (strip_dalloca_restores fn))
                              s.vs_current_bb eidx`] fmp_frame_covers_live_step) >>
     simp[EVERY_MEM, strip_dalloca_restores_insts, MEM_FILTER, GSYM arithmeticTheory.ADD1] >>
     gvs[fmp_sites_ok_def, EVERY_MEM] >> rpt strip_tac
     >- (qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >> simp[]) >>
     qexistsl_tac [`P`,`fmp_erased_index bb.bb_instructions s.vs_inst_idx`,
                   `fn`,`s`] >>
     simp[GSYM strip_dalloca_restores_insts] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels (strip_dalloca_restores fn))` by
    fs[wf_function_def] >>
  `?st'. df_at NONE states s.vs_current_bb eidx1 = SOME st' /\
      st'.frs_stack = st.frs_stack` by
    (mp_tac (Q.INST [`fn` |-> `strip_dalloca_restores fn`, `bb` |-> `eb`,
                    `idx` |-> `eidx`, `inst` |-> `inst`, `env` |-> `env`,
                    `infos` |-> `infos`, `states` |-> `states`, `st` |-> `st`]
           fmp_ordinary_analysis_suc) >>
     simp[GSYM fn_labels_def] >>
     impl_tac >- (gvs[]) >>
     gvs[]) >>
  `!id. ~fmp_allocation_live env (fn_insts (strip_dalloca_restores fn))
        (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
          s.vs_current_bb eidx) id ==>
      ~fmp_allocation_live env (fn_insts (strip_dalloca_restores fn))
        (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
          s.vs_current_bb eidx1) id` by
    (`~MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP]` by
       (drule_all pre_fmp_syntax_ok_opcode >>
        fs[pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]) >>
     gen_tac >>
     mp_tac (Q.INST [`inst` |-> `inst`, `fn` |-> `fn`, `env` |-> `env`,
       `id` |-> `id`,
       `live` |-> `live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb eidx`,
       `live'` |-> `live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb eidx1`] fmp_ordinary_allocation_dead) >>
     gvs[]) >>
  qexists_tac `st'` >> simp[] >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx`
  >- gvs[] >>
  gvs[] >> conj_tac
  >- (Cases_on `fmp_stage_root infos ctx fn` >> fs[fmp_stage_roots_def] >>
      rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
      drule_all fmp_stage_witness_pin >> strip_tac >>
      gvs[lookup_var_def] >> metis_tac[]) >>
  `!r. MEM r regions ==> ~MEM r.fr_mark
       (EL s.vs_inst_idx bb.bb_instructions).inst_outputs` by
    (rpt strip_tac >>
     `MEM r.fr_mark st.frs_stack` by
       (qpat_assum `MAP _ regions = st.frs_stack` (SUBST1_TAC o SYM) >>
        simp[MEM_MAP] >> metis_tac[]) >>
     `fmp_dalloca_output (strip_dalloca_restores fn) r.fr_mark` by
       (drule_all fmp_reclaim_states_stack >> simp[EVERY_MEM] >> metis_tac[]) >>
     qpat_x_assum `fmp_dalloca_output _ _`
       (mp_tac o SRULE [fmp_dalloca_output_def, strip_dalloca_restores_insts, MEM_FILTER]) >>
     disch_then (qx_choose_then `allocation` strip_assume_tac) >>
     `allocation = EL s.vs_inst_idx bb.bb_instructions` by
       (mp_tac (Q.SPECL [`fn`, `allocation`, `EL s.vs_inst_idx bb.bb_instructions`,
                         `r.fr_mark`] ssa_outputs_same_inst) >>
        simp[GSYM fn_insts_def]) >>
     fs[MEM]) >>
  `!seed base. fmp_ledger_source_marks seed base s regions ==>
    fmp_ledger_source_marks seed base (s1 with vs_inst_idx := i) regions` by
    (rpt gen_tac >> strip_tac >> irule fmp_ledger_source_marks_frame >>
     qexistsl_tac [`regions`, `s`] >>
     simp[lookup_var_def] >> rpt strip_tac >>
     qpat_assum `!r. MEM r regions ==> _` drule >> simp[]) >>
  qexists_tac `regions` >> simp[] >> conj_tac
  >- (irule fmp_ledger_frame >> qexists_tac `t` >> simp[lookup_var_def] >>
      rpt strip_tac >> qpat_assum `!r. MEM r regions ==> _` drule >> simp[]) >>
  Cases_on `fn_is_context_entry ctx fn` >> gvs[]
  >- (qexists_tac `seed` >> simp[] >> irule fmp_ordinary_frontier_suc >>
      goal_assum (drule_at Any) >> gvs[]) >>
  irule fmp_ordinary_frontier_suc >> goal_assum (drule_at Any) >> gvs[]
QED

Theorem fmp_stage_op_frame_locked_for:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  (if with_marks then fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts
   else fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts) /\
  step_inst k C inst s = OK s1 /\
  (!v. ~MEM v inst.inst_outputs ==>
       FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
       FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
  (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
     ?y. FLOOKUP t1.vs_vars v = SOME y /\
         (~retpc_var fn v ==>
          fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
            (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
  (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
     (case floor of NONE => sm = FEMPTY
      | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
     ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
       (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory) /\
  ld_shared_agree D s.vs_call_ctx.cc_address
    (step_taint inst s s1 tn) s1 t1 /\
  s1.vs_returndata = t1.vs_returndata /\
  ~s1.vs_halted /\ ~t1.vs_halted /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
  s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
  s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
  s1.vs_block_ctx = s.vs_block_ctx /\
  s1.vs_data_section = s.vs_data_section /\
  s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
  s1.vs_prev_hashes = s.vs_prev_hashes /\
  s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
  t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
  t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
  t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
  t1.vs_block_ctx = t.vs_block_ctx /\
  t1.vs_data_section = t.vs_data_section /\
  t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
  t1.vs_prev_hashes = t.vs_prev_hashes /\
  t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp ==>
  if with_marks then
    fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
  else
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
Proof
  Cases_on `with_marks` >> simp[NoAsms] >> strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ EVERY wf_function C.ctx_functions` by
    gvs[o1_fn_shape_def, fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
  drule_all fmp_source_erased_active >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  `eidx < LENGTH eb.bb_instructions /\ EL eidx eb.bb_instructions = inst` by
    fs[] >>
  `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) = SUC eidx` by
    (mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `j` |-> `s.vs_inst_idx`]
              fmp_erased_index_suc) >>
     fs[arithmeticTheory.ADD1, Abbr `eidx`]) >>
  drule_all (Q.INST [`fn` |-> `strip_dalloca_restores fn`, `l` |-> `s.vs_current_bb`,
                    `k` |-> `eidx`, `i` |-> `inst`] source_liveness_before) >>
  strip_tac >>
  `~MEM inst.inst_opcode [PHI; RETPC_PARAM]` by fs[] >>
  fs[fmp_stage_rel_def, fmp_stage_rel_with_marks_def] >>
  `fmp_locked_floor C' fmp0 raw0 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
     lo stk ts floor` by
    (irule fmp_locked_floor_ordinary_suc >> simp[] >> rpt strip_tac >>
     irule fmp_entry_phase_ordinary_suc >>
     metis_tac[fmp_ordinary_root_boundary, MEM]) >>
  simp[fmp_stage_rel_def, fmp_stage_rel_with_marks_def] >>
  (conj_tac >- gvs[]) >>
  (reverse (rpt conj_tac)
   >- gvs[o1LowerDloadSharedTheory.ld_shared_agree_def]
   >- (qexists_tac `floor` >> Cases_on `floor` >> gvs[])) >>
  TRY (qpat_assum `fmp0 = w2n vs'.vs_initial_fmp` (SUBST1_TAC o SYM) >>
       qpat_assum `raw0 = w2n fmp` (SUBST1_TAC o SYM) >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  fs[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb (case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => [] | SOME bb => bb.bb_instructions) (SUC s.vs_inst_idx) =
    SUC t.vs_inst_idx` by
    (drule_all (SRULE [] fmp_ordinary_control_suc) >> simp[] >> metis_tac[]) >>
  `fmp_env_rel sm fn
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      s.vs_current_bb (SUC eidx))
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx)
    (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (mp_tac (Q.INST [`inst` |-> `inst`, `fn` |-> `fn`, `sm` |-> `sm`,
        `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`, `s` |-> `s`, `t` |-> `t`,
        `s1` |-> `s1`, `t1` |-> `t1`, `i` |-> `SUC s.vs_inst_idx`,
        `j` |-> `SUC t.vs_inst_idx`,
        `live` |-> `live_vars_at (liveness_analyze (strip_dalloca_restores fn))
            s.vs_current_bb eidx`,
        `live'` |-> `live_vars_at (liveness_analyze (strip_dalloca_restores fn))
            s.vs_current_bb (SUC eidx)`] fmp_env_rel_step) >>
     fs[Abbr `eidx`] >> metis_tac[]) >>
  `fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) <=>
   fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    metis_tac[fmp_ordinary_root_boundary, fmp_before_root_ordinary_suc, MEM] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  gvs[fmp_params_rel_def] >> (conj_tac >- metis_tac[]) >>
  (Cases_on `fmp_stage_roots infos ctx fn` >> gvs[]
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
         (fmp_frame_base _ _ <= b <=> _) /\ _` drule >> simp[])) >>
  (conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
         (fmp_frame_base _ _ <= b <=> _) /\ _` drule >> simp[])) >>
  (let
     val transport = Q.INST [`rpolicy` |-> `rpolicy`, `D` |-> `D`, `C` |-> `C`,
    `C'` |-> `C'`, `vs` |-> `vs`, `vs'` |-> `vs'`,
    `fmp` |-> `s.vs_initial_fmp`, `eom` |-> `eom`,
    `stk` |-> `stk`, `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`,
    `fn` |-> `fn`, `inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
    `s` |-> `s`, `s1` |-> `s1`, `t` |-> `t`, `t1` |-> `t1`, `ts` |-> `ts`,
    `k` |-> `k`, `i` |-> `SUC s.vs_inst_idx`, `j` |-> `SUC t.vs_inst_idx`, `lo` |-> `lo`, `sm` |-> `sm`,
    `fn'` |-> `fn'`, `fmp0` |-> `w2n vs'.vs_initial_fmp`,
    `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`,
    `erased` |-> `strip_dalloca_restores fn`, `bb` |-> `bb`,
    `eidx` |-> `fmp_erased_index bb.bb_instructions s.vs_inst_idx`,
    `eidx1` |-> `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx)`,
    `live` |-> `liveness_analyze (strip_dalloca_restores fn)`,
    `env` |-> `env`, `states` |-> `states`, `st` |-> `st`]
           fmp_ordinary_root_transport
   in
     fn (asl, w) =>
       let
         val marked = can (find_term (same_const ``fmp_ledger_source_marks``)) w
         val flag = if marked then `T` else `F`
       in
         mp_tac (Q.INST [`with_marks` |-> flag] transport) (asl, w)
       end
   end) >>
  fs[Abbr `eidx`] >> strip_tac >> qexists_tac `st'` >> gvs[]
QED

Theorem fmp_stage_op_frame_locked:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = OK s1 /\
  (!v. ~MEM v inst.inst_outputs ==>
       FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
       FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
  (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
     ?y. FLOOKUP t1.vs_vars v = SOME y /\
         (~retpc_var fn v ==>
          fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
            (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
  (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
     (case floor of NONE => sm = FEMPTY
      | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
     ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
       (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory) /\
  ld_shared_agree D s.vs_call_ctx.cc_address
    (step_taint inst s s1 tn) s1 t1 /\
  s1.vs_returndata = t1.vs_returndata /\
  ~s1.vs_halted /\ ~t1.vs_halted /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
  s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
  s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
  s1.vs_block_ctx = s.vs_block_ctx /\
  s1.vs_data_section = s.vs_data_section /\
  s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
  s1.vs_prev_hashes = s.vs_prev_hashes /\
  s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
  t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
  t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
  t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
  t1.vs_block_ctx = t.vs_block_ctx /\
  t1.vs_data_section = t.vs_data_section /\
  t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
  t1.vs_prev_hashes = t.vs_prev_hashes /\
  t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [boolTheory.COND_CLAUSES]
    (Q.INST [`with_marks` |-> `F`] fmp_stage_op_frame_locked_for))
QED

Theorem fmp_stage_op_frame:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = OK s1 /\
  (!v. ~MEM v inst.inst_outputs ==>
       FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
       FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
  (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
     ?y. FLOOKUP t1.vs_vars v = SOME y /\
         (~retpc_var fn v ==>
          fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
            (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
  ld_memory_agree (fmp_ld_sites sm) eom
    (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
  ld_shared_agree D s.vs_call_ctx.cc_address
    (step_taint inst s s1 tn) s1 t1 /\
  s1.vs_returndata = t1.vs_returndata /\
  ~s1.vs_halted /\ ~t1.vs_halted /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
  s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
  s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
  s1.vs_block_ctx = s.vs_block_ctx /\
  s1.vs_data_section = s.vs_data_section /\
  s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
  s1.vs_prev_hashes = s.vs_prev_hashes /\
  s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
  t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
  t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
  t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
  t1.vs_block_ctx = t.vs_block_ctx /\
  t1.vs_data_section = t.vs_data_section /\
  t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
  t1.vs_prev_hashes = t.vs_prev_hashes /\
  t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
Proof
  strip_tac >> irule fmp_stage_op_frame_locked >>
  simp[] >> rpt (goal_assum (drule_at Any)) >>
  reverse conj_tac >- (qexistsl_tac [`C`,`k`,`rpolicy`,`vs`,`vs'`] >> simp[]) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qexists_tac `floor` >> simp[] >>
  Cases_on `floor` >> gvs[fmp_memory_ceiling_def] >>
  fs[o1LowerDloadRelocationKernelTheory.ld_memory_agree_def] >> rpt strip_tac >>
  gvs[arithmeticTheory.MIN_DEF] >> metis_tac[]
QED
