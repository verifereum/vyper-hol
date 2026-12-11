(* Execute a kept jump and its destination PHIs at the restored cut point.
   The two reading histories and the saved caller stacks are not changed. *)
Theory gasFocusFmpCutJumpEntry
Ancestors
  fmpStageOpCode gasFocusFmpJumpPoint gasFocusFmpStagePin fmpStageBlockSimEntryAssembly
  fmpStageBlockSimEntryShape fnFrameStepsPhi fmpStageRel fmpStageRelWithMarks o1LowerDloadShared
  o1PassContract contextCodegenRel ptrDiscipline ptrStaticDiscipline
  venomWfProps venomWf venomInst venomExecProofs venomExecSemantics venomState
  finite_map list passSimulationDefs words

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all focus_fmp_jump_point >> strip_tac >>
  rename1 `OK (jump_to lbl sb) = OK (jump_to dst sb)` >>
  `dst = lbl` by
    (qpat_assum `OK (jump_to lbl sb) = OK (jump_to dst sb)` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  qpat_x_assum `dst = lbl` SUBST_ALL_TAC >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  drule_all fmp_entry_jump_edge >>
  disch_then (qx_choose_then `pb` strip_assume_tac) >>
  `EL sb.vs_inst_idx pb.bb_instructions = bi` by
    (fs[active_inst_def] >>
     `lookup_block sb.vs_current_bb fn.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >> gvs[]) >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  drule_all fmp_entry_jump_dfs >> strip_tac >>
  drule_all fn_cfg_edge_succs >> strip_tac >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    fs[enters_block_def, jump_to_def] >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choose_then `lowered` strip_assume_tac) >>
  `lowered = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `lowered = fn'` SUBST_ALL_TAC >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule fmp_entry_block_phis >>
  disch_then (qspec_then `bb` mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `bb'` strip_assume_tac) >>
  `!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions` by
    metis_tac[phi_eval_collect] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_rel_def] >> strip_tac >> gns[] >>
  `?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1` by
    (irule fmpStageBlockSimEntryAssemblyTheory.fmp_entry_frame_from_geometry >>
     simp[] >> rpt gen_tac >> disch_tac >> conj_tac
     >- (rpt gen_tac >> disch_tac >>
         drule fmp_entry_root_label >> strip_tac >>
         qpat_assum `!infos ctx runner rl rp. _` (drule_all_then strip_assume_tac) >>
         simp[]) >>
     irule fmp_entry_phi_tidx >> simp[]) >>
  qexists `t1` >> simp[] >>
  qpat_x_assum `enters_block fn _ s1` mp_tac >>
  qpat_x_assum `enters_block fn' _ t1` mp_tac >>
  simp[enters_block_def, jump_to_def] >> rpt strip_tac >>
  imp_res_tac eval_phis_only_updates_vs_vars >>
  gns[jump_to_def, venom_state_component_equality, entry_taint_vars_def,
      ld_shared_agree_def]
QED
*)
Theorem focus_fmp_cut_jump_entry:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  make_ssa_input_ok fn /\ first_block_no_preds fn /\ opaque_use_ok fn /\
  (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn) /\
  active_inst fn bi sb /\ ~sb.vs_halted /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  ptr_use_static_ok P (fn_pv P fn) bi /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn bi sb /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s1 ==>
  active_inst fn' bi tb /\
  (!k'. step_inst k' C' bi tb = OK (jump_to lbl tb)) /\
  ?tphi.
    enters_block fn' (jump_to lbl tb) tphi /\
    tphi.vs_inst_idx = s1.vs_inst_idx
Proof
  strip_tac >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all focus_fmp_jump_point >>
  disch_then (qx_choose_then `dst` strip_assume_tac) >>
  `dst = lbl` by
    (qpat_assum `OK (jump_to lbl sb) = OK (jump_to dst sb)` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  qpat_x_assum `dst = lbl` SUBST_ALL_TAC >>
  `pre_fmp_opcode bi.inst_opcode /\
   ~MEM bi.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  `~T ==> ~is_terminator bi.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst_from_layout >> strip_tac >> simp[] >>
  drule_all fmp_entry_jump_edge >> disch_then (qx_choose_then `pb` strip_assume_tac) >>
  `?infos ctx runner live.
     fmp_stage_lowered infos ctx runner fn fn' /\
     sb.vs_current_bb = tb.vs_current_bb /\ sb.vs_labels = tb.vs_labels /\
     fmp_env_rel sm fn live G tn.t_var sb tb` by
    (qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
     qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
     qexistsl_tac [`infos`, `ctx`, `runner`] >> gvs[] >>
     goal_assum (drule_at Any)) >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    fs[enters_block_def, jump_to_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
   bb.bb_label <> (HD fn.fn_blocks).bb_label` by simp[] >>
  drule_all fmp_entry_block_phis >> strip_tac >>
  qpat_assum `bb.bb_label = lbl` (fn lab =>
    qpat_assum `lookup_block bb.bb_label fn'.fn_blocks = SOME bb'`
      (assume_tac o REWRITE_RULE [lab])) >>
  `!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions` by
    metis_tac[phi_eval_collect] >>
  `lookup_block (jump_to lbl sb).vs_current_bb fn.fn_blocks = SOME bb /\
   lookup_block (jump_to lbl tb).vs_current_bb fn'.fn_blocks = SOME bb' /\
   (jump_to lbl sb).vs_labels = (jump_to lbl tb).vs_labels /\
   (jump_to lbl sb).vs_prev_bb = (jump_to lbl tb).vs_prev_bb` by simp[jump_to_def] >>
  `fmp_env_rel sm fn live G tn.t_var (jump_to lbl sb) (jump_to lbl tb)` by
    fs[jump_to_def, fmp_env_rel_def] >>
  `!v u. MEM v [] /\ ~retpc_var fn v /\
     phi_eff (jump_to lbl sb).vs_prev_bb v bb.bb_instructions = SOME (Var u) ==>
     MEM u live /\ ~retpc_var fn u` by simp[] >>
  drule_all fmpStageBlockSimEntryPhisTheory.fmp_entry_phis_transport >>
  disch_then (qx_choose_then `tphi` strip_assume_tac) >>
  qexists `tphi` >> simp[] >>
  qpat_x_assum `enters_block fn _ s1` mp_tac >>
  simp[enters_block_def, jump_to_def] >> rpt strip_tac >>
  qpat_assum `tphi = _` (mp_tac o AP_TERM ``(\st : venom_state. st.vs_inst_idx)``) >>
  simp[]
QED

Theorem focus_fmp_cut_jump_segment:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_fn_shape C fn /\ o1_ctx_shape C' /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\ opaque_use_ok fn /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  callee_first names C.ctx_functions /\
  fmp_variant_room (SOME fmp) C' vs' /\ max_live_eom C' = SOME eom /\
  (C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  ~sb.vs_halted /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  ptr_use_static_ok P (fn_pv P fn) bi /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn bi sb /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  active_inst fn' bi tb /\
  (!k'. step_inst k' C' bi tb = OK (jump_to lbl tb)) /\
  ?u n t1 next_lo bt.
    enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >>
  drule_then assume_tac fmp_stage_rel_with_marks_imp >>
  `wf_function fn /\ wf_function fn'` by
    (gvs[o1_fn_shape_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all focus_fmp_jump_point >> strip_tac >>
  rename1 `OK (jump_to lbl sb) = OK (jump_to dst sb)` >>
  `dst = lbl` by
    (qpat_assum `OK (jump_to lbl sb) = OK (jump_to dst sb)` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  qpat_x_assum `dst = lbl` SUBST_ALL_TAC >>
  `pre_fmp_opcode bi.inst_opcode /\ ~MEM bi.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  `~T ==> ~is_terminator bi.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst_from_layout >> strip_tac >> simp[] >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choose_then `lowered` strip_assume_tac) >>
  `lowered = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `lowered = fn'` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `fn` |-> `fn`,
    `fn'` |-> `fn'`, `bi` |-> `bi`, `inst` |-> `inst`, `fmp` |-> `fmp`,
    `eom` |-> `eom`, `k` |-> `k`, `lo` |-> `lo`, `vs` |-> `vs`,
    `vs'` |-> `vs'`, `s1` |-> `s1`, `sb` |-> `sb`, `tb` |-> `tb`,
    `lbl` |-> `lbl`, `fmp0` |-> `fmp0`, `raw0` |-> `raw0`,
    `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`, `D` |-> `D`,
    `sm` |-> `sm`, `stk` |-> `stk`, `ts` |-> `ts`]
    fmp_stage_block_entry_layout_with_marks) >>
  impl_tac >- (simp[] >> rpt conj_tac >> metis_tac[]) >> simp[]
QED
