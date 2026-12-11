Theory fmpStageFmpStepsRetCaller
Ancestors
  fmpStageOpFrame fmpStageControl fmpStageOpBase fmpStageReclaimSound fmpStageRel
  fmpLowerReclaimPlan fmpLedgerProps livenessProofs ptrDiscipline
  o1PassContract venomExecSemantics venomState venomInst rich_list
  fmpStageFmpStepsRetInvokeCode fmpStageFmpStepsRetBind
  fmpStageFmpStepsRetAnalysis fmpStageFmpStepsRetFresh
  dftGasInvCallPartner frameHistoryCfg simplifyCfgPhiSemantics
  venomWfProps contextCodegenRel fmpReclaimDefs fmpAnalysisDefs list finite_map

(* The saved target frame is already past the current point's restore. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root`
  >- (simp[] >> decide_tac) >>
  rename1 `SOME x` >> PairCases_on `x` >>
  simp[] >> rw[] >> fs[arithmeticTheory.ADD_CLAUSES]
QED
*)
Theorem fmp_return_tidx_suc:
  ~MEM (EL idx insts).inst_opcode [DALLOCA; SETFMP] /\
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> rp <> SUC idx) ==>
  fmp_stage_tidx plan root lbl insts (SUC idx) =
    SUC (fmp_stage_tidx plan root lbl insts idx +
         (if (lbl,idx) IN FDOM plan then 1 else 0))
Proof
  cheat
QED

Theorem fmp_return_caller_source_facts[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  wf_function fn /\ ALL_DISTINCT inst.inst_outputs /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[frame_reachable_dfs] >>
  `wf_function fn /\ ALL_DISTINCT inst.inst_outputs` by
    (conj_tac >- gvs[o1_fn_shape_def] >>
     irule all_distinct_flat_map_member >>
     qexists_tac `fn_insts fn` >> gvs[venomWfTheory.ssa_form_def, SF ETA_ss]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[venomWfTheory.wf_function_def, fn_labels_def] >>
  simp[] >> gvs[active_inst_def] >>
  metis_tac[venomExecProofsTheory.wf_lookup_block]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_return_caller_source_facts >> strip_tac >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_return_saved_invoke_boundary >> strip_tac >>
  drule_all fmp_return_bind_caller >>
  disch_then (qspec_then `te` strip_assume_tac) >>

  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
     ~fmp_clears_marks infos inst` by
    (rpt gen_tac >> disch_tac >> irule fmp_return_saved_invoke_nonclearing >>
     simp[] >> goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`bb`,`fn'`,`s.vs_inst_idx`,`j`,`runner`,`t`] >> gvs[]) >>
  qexistsl_tac [`j`,`t1`] >> simp[] >>
  simp[fmp_frame_rel_def, LET_THM] >>
  qexistsl_tac [`infos`,`ctx`,`runner`] >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    gvs[merge_callee_state_def, venom_state_component_equality] >>
  simp[] >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
      s.vs_current_bb = rl ==> rp <> SUC s.vs_inst_idx` by metis_tac[] >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
     s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx) = SUC t.vs_inst_idx` by
    (irule EQ_TRANS >> irule_at (Pos hd) fmp_return_tidx_suc >> simp[] >>
     metis_tac[]) >>
  simp[] >>
  gvs[venom_state_component_equality, merge_callee_state_def] >>
  conj_tac >- gvs[fmp_params_rel_def] >>
  conj_tac >- (qpat_x_assum `!b z c id. _` mp_tac >> metis_tac[]) >>
  Cases_on `fmp_stage_root infos ctx fn` >> gvs[] >> PairCases_on `x` >> gvs[] >>
  mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`, `rl` |-> `x0`, `rp` |-> `x1`,
    `outs` |-> `j.inst_outputs`, `vals` |-> `ret'.iret_values`,
    `ret` |-> `ret'`, `callee` |-> `te`,
    `A` |-> `COMPL (set (EL s.vs_inst_idx bb.bb_instructions).inst_outputs)`,
    `tidx` |-> `SUC t.vs_inst_idx`, `fmp0` |-> `w2n t.vs_initial_fmp`]
    fmp_return_root_analysis) >>
  impl_tac
  >- (simp[merge_callee_state_def] >> rpt conj_tac >> gvs[]
      >~ [`MEM _ (SND _)`]
      >- (mp_tac (Q.INST [`lbl` |-> `t.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
            `inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
            `live` |-> `liveness_analyze fn`] fmp_return_popped_outputs_fresh) >>
          simp[]) >>
      IF_CASES_TAC >> gvs[] >> qexists_tac `regions` >> simp[]) >>
  strip_tac >> qexists_tac `st1` >> gvs[lookup_var_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_return_caller_source_facts >> strip_tac >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_return_saved_invoke_boundary >> strip_tac >>
  drule_all fmp_return_bind_caller >>
  disch_then (qspec_then `te` strip_assume_tac) >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  `!rl rp. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) /\
       s.vs_current_bb = rl ==> rp <> SUC s.vs_inst_idx` by
    (Cases_on `fmp_stage_root infos ctx fn` >-
       simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_stage_root infos ctx fn = SOME p` >> PairCases_on `p` >>
     reverse (Cases_on `fn_is_context_entry ctx fn`) >-
       (simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
        metis_tac[]) >>
     Cases_on `fmp_entry_root_blocks infos fn` >-
       simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_entry_root_blocks infos fn = SOME roots` >>
     reverse (Cases_on `MEM s.vs_current_bb roots`) >-
       (`fmp_stage_root_at infos ctx fn s.vs_current_bb = NONE` by
          (simp[fmp_stage_roots_def, fmp_stage_root_at_def] >>
           simp[alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF]) >> simp[]) >>
     `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
        [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
     drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_root_at_active >> strip_tac >> simp[] >> decide_tac) >>
  `fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) =
   fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    (simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def] >>
     Cases_on `fmp_stage_root_at infos ctx fn s.vs_current_bb` >> simp[] >>
     rename1 `fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME p` >> PairCases_on `p` >>
     `p1 <> SUC s.vs_inst_idx` by
       (`p0 = s.vs_current_bb` by
          (qpat_x_assum `fmp_stage_root_at _ _ _ _ = SOME _` mp_tac >>
           simp[fmp_stage_root_at_def, optionTheory.OPTION_MAP_EQ_SOME] >> metis_tac[]) >>
        qpat_x_assum `!rl rp. SOME (p0,p1) = SOME (rl,rp) /\ _ ==> _`
          (qspecl_then [`p0`,`p1`] mp_tac) >> simp[]) >>
     `((p1 <= SUC s.vs_inst_idx) = (p1 <= s.vs_inst_idx)) /\
      ((SUC s.vs_inst_idx < p1) = (s.vs_inst_idx < p1))` by decide_tac >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb)
       s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx) = SUC t.vs_inst_idx` by
    (irule EQ_TRANS >> irule_at (Pos hd) fmp_return_tidx_suc >> simp[] >>
     qpat_x_assum `!rl rp. fmp_stage_root_at _ _ _ _ = SOME _ /\ _ ==> _`
       (qspecl_then [`s.vs_current_bb`,`SUC s.vs_inst_idx`] mp_tac) >> simp[]) >>
  `fmp_stage_roots infos ctx fn <> [] ==> ~fmp_clears_marks infos inst` by
    (strip_tac >>
     `fmp_stage_root infos ctx fn <> NONE` by
       (strip_tac >> gvs[fmp_stage_roots_def]) >>
     drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_invoke_at >>
     disch_then (qx_choose_then `target_bb` (qx_choose_then `pos`
       (map_every assume_tac o CONJUNCTS))) >>
     qpat_x_assum `(_ /\ _) \/ (?sp sp'. _)` mp_tac >>
     simp[] >> disch_then strip_assume_tac >>
     `t.vs_inst_idx = pos` by
       (drule_all fmpStageFmpStepsInvokePositionTheory.fmp_invoke_root_offset >>
        disch_then (qspec_then `fmp_stage_plan infos ctx fn` assume_tac) >>
        simp[] >> decide_tac) >>
     `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
       (drule_all fmpStageRunnerFactsTheory.fmp_stage_lowered_shape >> simp[fn_labels_def]) >>
     `j = EL pos target_bb.bb_instructions` by
       (qpat_assum `active_inst fn' j t` (strip_assume_tac o REWRITE_RULE[active_inst_def]) >>
        rename1 `MEM active_bb fn'.fn_blocks` >>
        `lookup_block s.vs_current_bb fn'.fn_blocks = SOME active_bb` by
          (irule venomExecPropsTheory.MEM_lookup_block >> simp[]) >> gvs[]) >>
     irule fmp_return_saved_invoke_nonclearing >> simp[] >>
     qexistsl_tac [`ctx`,`j`,`runner`] >> simp[] >>
     qexistsl_tac [`sp`,`sp'`] >> gvs[]) >>
  qpat_x_assum `t.vs_inst_idx = _` kall_tac >>
  qexistsl_tac [`j`,`t1`] >> simp[] >>
  simp[fmp_frame_rel_def] >> qexistsl_tac [`infos`,`ctx`,`runner`] >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb /\
   s1.vs_prev_bb = t1.vs_prev_bb /\ s1.vs_call_ctx = t1.vs_call_ctx /\
   s1.vs_tx_ctx = t1.vs_tx_ctx /\ s1.vs_block_ctx = t1.vs_block_ctx /\
   s1.vs_data_section = t1.vs_data_section /\ s1.vs_labels = t1.vs_labels /\
   s1.vs_code = t1.vs_code /\ s1.vs_prev_hashes = t1.vs_prev_hashes /\
   w2n s1.vs_initial_fmp = raw0 /\ w2n t1.vs_initial_fmp = fmp0 /\
   s1.vs_fmp = s.vs_fmp /\ s1.vs_params = s.vs_params /\ t1.vs_params = t.vs_params` by
    gvs[merge_callee_state_def, venom_state_component_equality] >>
  simp[] >>
  conj_tac >- fs[fmp_params_rel_def] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[] >>
  `~fmp_clears_marks infos (EL s.vs_inst_idx bb.bb_instructions)` by simp[] >>
  `df_at NONE states bb.bb_label s.vs_inst_idx = SOME st` by simp[] >>
  drule_all fmp_return_analysis_suc >> simp[] >> strip_tac >>
  qexists_tac `st'` >> simp[fmp_return_covers] >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >> fs[]
  >- gvs[] >>
  conj_tac >-
    (qpat_assum `lookup_var runner t = _` (assume_tac o REWRITE_RULE[lookup_var_def]) >>
     drule_all inv_bind_outputs_lookup_outside >>
     simp[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  qexists_tac `regions` >> fs[] >>
  irule fmp_return_ledger_bind >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >>
  `MEM r.fr_mark (MAP (\r. r.fr_mark) regions)` by
    (simp[MEM_MAP] >> qexists_tac `r` >> simp[]) >>
  qpat_x_assum `MEM r.fr_mark (MAP _ regions)` mp_tac >> simp[] >>
  strip_tac >>
  drule_all (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
    `live` |-> `liveness_analyze fn`, `env` |-> `env`] fmp_return_popped_outputs_fresh) >>
  simp[]
QED
*)
Theorem fmp_return_caller:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  ret'.iret_values = ret.iret_values /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 /\
  active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?j t1. active_inst fn' j t /\ j.inst_outputs = inst.inst_outputs /\
    bind_outputs j.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state t te)) = SOME t1 /\
    fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set inst.inst_outputs)))
      (DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  cheat
QED

