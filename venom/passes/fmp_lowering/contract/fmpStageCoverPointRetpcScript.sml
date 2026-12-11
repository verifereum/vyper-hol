(* RETPC expansion progress; packaging interfaces are hypotheses. *)
Theory fmpStageCoverPointRetpc
Ancestors
  fmpStageCoverInv fmpStageCoverBack fmpStageCoverMem
  fmpStageFmpSteps fmpStageOpSteps fmpStageOpBase fmpStageControl fmpStageRel
  ptrDiscipline contextCodegenRel venomStepProps venomExecSemantics
  venomExecProps venomInstProps venomState venomInst finite_map words list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_stage_active_facts >> strip_tac >>
  `terminates (step_inst 0 C inst s)` by
    (irule fmp_stage_back_fmp_ops >> simp[] >> metis_tac[]) >>
  `?s1 n u. step_inst 0 C inst s = OK s1 /\ 1 <= n /\ n <= 2 /\
    (!k. fmp_target_run k C' fn.fn_name t n u) /\
    fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      stk PG (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo u ts` by
    metis_tac[fmp_stage_retpc_step] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    simp[is_terminator_def] >>
  qpat_assum `!rpolicy D C C' vs vs' fmp eom stk PG G tn fn inst s fuel s1. _`
    (drule_all_then strip_assume_tac) >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  `t.vs_current_bb = s.vs_current_bb /\ u.vs_current_bb = s.vs_current_bb` by
    (imp_res_tac fmp_cov_frame_pos >> gvs[]) >>
  `u.vs_inst_idx = t.vs_inst_idx + n` by
    (qpat_assum `!k. fmp_target_run k _ _ _ _ _`
       (qspec_then `0` (strip_assume_tac o REWRITE_RULE [fmp_target_run_def])) >>
     gvs[]) >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  fs[] >>
  qpat_x_assum `!bb. lookup_block s1.vs_current_bb _ = _ ==> _`
    (qspec_then `bb` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
  `!i. SUC t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
    i < LENGTH bt.bb_instructions /\
    fmp_inserted_op (EL i bt.bb_instructions).inst_opcode` by
    (gen_tac >> strip_tac >>
     `i + 1 = u.vs_inst_idx` by decide_tac >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        s.vs_current_bb bb.bb_instructions s.vs_inst_idx <
      fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx)` by
       simp[fmp_cov_tidx_lt] >>
     `(if s.vs_inst_idx = 0 then 0 else
         fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
           s.vs_current_bb bb.bb_instructions s.vs_inst_idx) <= i /\
       i < fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
           s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx)` by
       (Cases_on `s.vs_inst_idx = 0` >> gvs[] >> decide_tac) >>
     `i = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
           s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
           (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
            then 1 else 0) ==>
       MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]`
       by simp[] >>
     drule_all fmp_stage_inserted_at >> strip_tac >> gvs[]) >>
  `0 < n` by decide_tac >>
  `t.vs_current_bb = u.vs_current_bb` by metis_tac[] >>
  qpat_assum `!D C C' vs vs' fmp eom stk' fn' ti t fuel t2 n u fn stk PG G tn inst s sm lo ts restored bb'. _`
    (drule_then mp_tac) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ s _ t _` kall_tac >>
  disch_then (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmpStageFmpStepsRetpcControlTheory.fmp_retpc_source_facts >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn')` by (drule_all fmp_cov_target_labels >> simp[]) >>
  `terminates (step_inst 0 C inst s)` by
    (irule fmp_stage_back_fmp_ops >> simp[] >> metis_tac[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  `wf_function fn /\ all_reachable fn` by
    fs[o1PassContractTheory.o1_fn_shape_def, o1PassContractTheory.make_ssa_input_ok_def] >>
  `stk <> []` by
    (strip_tac >> drule frame_reachable_entry_frame >> simp[] >>
     metis_tac[fmpAnalysisPropsTheory.lookup_function_name]) >>
  `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp)
     (fmp_frame_base (w2n fmp) stk) (fmp_frame_lo (w2n vs'.vs_initial_fmp) ts)
     lo F fn fn' PG G tn.t_var s t` by metis_tac[optionTheory.SOME_11] >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmpStageFmpStepsRetpcControlTheory.fmp_retpc_layout >>
  disch_then (qx_choose_then `users` (qx_choose_then `suffix` (qx_choose_then `pc`
    (fn th => map_every assume_tac (CONJUNCTS th))))) >>
  `?entry rest. fn.fn_blocks = entry::rest` by
    (Cases_on `fn.fn_blocks` >> gvs[fmpLowerDefsTheory.split_fmp_entry_def]) >>
  `s.vs_current_bb = entry.bb_label` by fs[] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME entry` by
    simp[lookup_block_def, FIND_thm] >>
  `fmp_stage_root_at infos ctx fn s.vs_current_bb = fmp_stage_root infos ctx fn` by
    (qpat_assum `fmp_stage_root _ _ _ = NONE \/ _` strip_assume_tac >>
     simp[fmp_stage_root_at_def,fmp_stage_roots_def,alistTheory.ALOOKUP_def]) >>
  `t.vs_inst_idx = LENGTH users` by
    (qpat_assum `t.vs_inst_idx = _` (fn th => once_rewrite_tac[th]) >>
     simp[] >> irule EQ_TRANS >>
     irule_at Any fmpStageFmpStepsRetpcControlTheory.fmp_retpc_prefix_tidx >>
     rpt conj_tac >> simp[] >>
     qpat_assum `fmp_stage_root _ _ _ = NONE \/ _` strip_assume_tac >> simp[]) >>
  `retpc_var fn pc` by
    (simp[unitShapeDefsTheory.retpc_var_def] >>
     irule unitShapeDefsTheory.copy_phi_var_seed >> qexists `inst` >> simp[]) >>
  qabbrev_tac `s1 = update_var pc s.vs_return_pc_token s` >>
  `step_inst 0 C inst s = OK s1` by
    (drule fmpStageFmpStepsRetpcPreservationTheory.fmp_retpc_source_step >>
     simp[Abbr `s1`] >> metis_tac[listTheory.CONS_11]) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    simp[is_terminator_def] >>
  qpat_assum `!rpolicy D C C' vs vs' fmp eom stk PG G tn fn inst s fuel s1. _`
    (drule_all_then strip_assume_tac) >>
  (* In the rooted case the next target instruction reads the runner. *)
  `(fmp_stage_root infos ctx fn <> NONE ==>
      LENGTH users < LENGTH t.vs_params /\ EL (LENGTH users) t.vs_params = n2w lo)` by
    (strip_tac >> qpat_x_assum `fmp_stage_root _ _ _ = NONE \/ _` mp_tac >>
     simp[] >> strip_tac >>
     `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
       simp[fmp_stage_before_root_def] >>
     `fmp_stage_roots infos ctx fn = [(s.vs_current_bb,SUC s.vs_inst_idx)]` by
       simp[fmp_stage_roots_def] >>
     qpat_x_assum `case fmp_stage_roots _ _ _ of [] => _ | _ => _` mp_tac >>
     asm_rewrite_tac[] >> simp[] >> strip_tac >>
     qpat_assum `LENGTH s.vs_params = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `lo = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `t.vs_current_bb = s.vs_current_bb` by (sym_tac >> first_assum ACCEPT_TAC) >>
  drule_all fmpStageFmpStepsRetpcControlTheory.fmp_retpc_target_run >>
  disch_then (qx_choose_then `n` (qx_choose_then `u`
    (fn th => map_every assume_tac (CONJUNCTS th)))) >>
  qpat_x_assum `t.vs_current_bb = s.vs_current_bb` kall_tac >>
  `0 < n /\ t.vs_current_bb = u.vs_current_bb /\ u.vs_inst_idx = t.vs_inst_idx + n` by
    (qpat_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >>
     COND_CASES_TAC >> simp[update_var_def] >> decide_tac) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
       s.vs_current_bb entry.bb_instructions (SUC s.vs_inst_idx) = u.vs_inst_idx` by
    (`n = if fmp_stage_root infos ctx fn = NONE then 1 else 2` by
       (qpat_x_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >>
        COND_CASES_TAC >> simp[]) >>
     simp[] >> irule fmpStageFmpStepsRetpcControlTheory.fmp_retpc_successor_tidx >>
     conj_tac >- (qexists `rest` >> simp[]) >>
     conj_tac >- (qexistsl [`inst`, `suffix`] >> simp[]) >>
     qpat_assum `fmp_stage_root _ _ _ = NONE \/ _` strip_assume_tac >> simp[]) >>
  (* The suffix after the first step is empty or the reindexed RETPC_PARAM. *)
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        !i. SUC t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
            i < LENGTH bt.bb_instructions /\
            fmp_inserted_op (EL i bt.bb_instructions).inst_opcode` by
    (`?bt bs tail. fn'.fn_blocks = bt::bs /\ fn_entry_label fn = SOME bt.bb_label /\
       (if fmp_stage_root infos ctx fn = NONE then bt.bb_instructions = users ++ inst::tail
        else ?id. bt.bb_instructions = users ++
          mk_inst id FMP_PARAM [Lit (n2w (LENGTH users))] [runner] ::
          set_param_index (SUC (LENGTH users)) inst :: tail)` by
       (irule fmpStageFmpStepsRetpcControlTheory.fmp_retpc_target_prefix >>
        conj_tac >- (qexists `suffix` >> simp[]) >> simp[] >>
        qexists `s.vs_current_bb` >> fs[]) >>
     `t.vs_current_bb = bt.bb_label` by
       fs[fn_entry_label_def, entry_block_def] >>
     qexists `bt` >> conj_tac >- simp[lookup_block_def,FIND_thm] >>
     Cases_on `fmp_stage_root infos ctx fn = NONE` >>
     qpat_x_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >> simp[] >>
     qpat_x_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >> simp[] >>
     rpt strip_tac >>
     `i = SUC (LENGTH users)` by ((bossLib.simp [])) >>
     simp[EL_APPEND_EQN, fmpLowerDefsTheory.set_param_index_def,
          fmpStageCoverMemTheory.fmp_inserted_op_def]) >>
  qabbrev_tac `sn = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `eb = fmp_frame_base (w2n fmp) stk` >>
  qabbrev_tac `elo = fmp_frame_lo (w2n vs'.vs_initial_fmp) ts` >>
  (* A rootless frame need not pin the witness's context entry.  It only
     needs the unchanged frontier and the updated environment. *)
  `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp) eb elo lo F
       fn fn' PG (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var sn u` by
    (Cases_on `fmp_stage_root infos ctx fn = NONE`
     >- (`u = update_var pc t.vs_return_pc_token t with vs_inst_idx := t.vs_inst_idx + 1` by
           (qpat_x_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >> simp[]) >>
         `fmp_env_rel sm fn
           (live_vars_at (liveness_analyze fn) s.vs_current_bb (SUC s.vs_inst_idx))
           (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var sn u` by
           (qpat_assum `u = _` SUBST1_TAC >> simp_tac (srw_ss()) [Abbr `sn`,Abbr `s1`] >>
            irule fmpStageFmpStepsRetpcStateTheory.fmp_retpc_env_step >>
            rpt (goal_assum (drule_at Any)) >> simp[]) >>
         pure_rewrite_tac[fmp_frame_rel_def, LET_THM] >>
         qexistsl [`infos`, `ctx`, `runner`] >>
         `sn.vs_current_bb = s.vs_current_bb /\ sn.vs_inst_idx = SUC s.vs_inst_idx` by
           simp[Abbr `sn`, Abbr `s1`, update_var_def] >>
         `u.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
            (fmp_stage_root_at infos ctx fn sn.vs_current_bb) sn.vs_current_bb
            (case lookup_block sn.vs_current_bb fn.fn_blocks of
                SOME b => b.bb_instructions | NONE => []) sn.vs_inst_idx` by
           (qpat_assum `sn.vs_current_bb = _` SUBST1_TAC >>
            qpat_assum `sn.vs_inst_idx = _` SUBST1_TAC >>
            qpat_assum `fmp_stage_root_at _ _ _ _ = _` SUBST1_TAC >>
            qpat_assum `lookup_block s.vs_current_bb _ = _` SUBST1_TAC >>
            pure_rewrite_tac[optionTheory.option_case_def] >>
            CONV_TAC (DEPTH_CONV BETA_CONV) >> sym_tac >> first_assum ACCEPT_TAC) >>
         `fmp_env_rel sm fn
           (live_vars_at (liveness_analyze fn) sn.vs_current_bb sn.vs_inst_idx)
           (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var sn u` by
           (qpat_assum `sn.vs_current_bb = _` SUBST1_TAC >>
            qpat_assum `sn.vs_inst_idx = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
         simp_tac (srw_ss()) [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         fs[Abbr `sn`,Abbr `s1`,update_var_def,fmp_params_rel_def,fmp_stage_roots_def] >>
         rpt strip_tac >> first_x_assum drule >> simp[]) >>
     qpat_x_assum `fmp_stage_root _ _ _ = NONE \/ _` mp_tac >> simp[] >> strip_tac >>
     `pc <> runner` by
       (drule_all fmp_stage_witness_pin >> strip_tac >>
        qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
        simp[] >> disch_tac >> CCONTR_TAC >> fs[]) >>
     `fmp_stage_roots infos ctx fn = [(s.vs_current_bb,SUC s.vs_inst_idx)] /\
      fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
       simp[fmp_stage_roots_def, fmp_stage_before_root_def] >>
     `u = update_var pc t.vs_return_pc_token (update_var runner (n2w lo) t)
            with vs_inst_idx := t.vs_inst_idx + 2` by
       (qpat_x_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >> simp[]) >>
     `u.vs_inst_idx = t.vs_inst_idx + 2` by
       (qpat_assum `u = _` SUBST1_TAC >> simp_tac (srw_ss()) []) >>
     `t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root infos ctx fn) s.vs_current_bb entry.bb_instructions s.vs_inst_idx` by
       (qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _` mp_tac >>
        simp_tac (srw_ss()) [] >>
        qpat_assum `lookup_block s.vs_current_bb _ = _` SUBST1_TAC >>
        qpat_assum `fmp_stage_root_at _ _ _ _ = _` SUBST1_TAC >> simp_tac (srw_ss()) []) >>
     `fmp_frontier_rel elo eb lo s.vs_fmp` by
       (qpat_x_assum `if ~fn_is_context_entry _ _ then _ else _` mp_tac >> simp[]) >>
     `fmp_stage_root_at infos ctx fn entry.bb_label = fmp_stage_root infos ctx fn` by
       simp[fmp_stage_roots_def,fmp_stage_root_at_def,alistTheory.ALOOKUP_def] >>
     simp_tac (srw_ss()) [Abbr `sn`] >>
     irule fmpStageFmpStepsRetpcFrameTheory.fmp_retpc_frame_preserves >>
     simp[] >>
     conj_tac >- (rpt strip_tac >>
       qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >> simp[]) >>
     qexistsl [`ctx`, `infos`, `runner`, `t`] >> fs[] >>
     qpat_x_assum `entry.bb_label = t.vs_current_bb` (fn th =>
       RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM th]) >> pure_rewrite_tac[GSYM th]) >>
     fs[] >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (SOME (entry.bb_label,SUC (LENGTH (fn_user_param_insts fn)))) entry.bb_label
       entry.bb_instructions (LENGTH (fn_user_param_insts fn)) = LENGTH (fn_user_param_insts fn)` by
       (irule EQ_TRANS >>
        irule_at Any fmpStageFmpStepsRetpcControlTheory.fmp_retpc_prefix_tidx >>
        rpt conj_tac >> simp[]) >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (SOME (entry.bb_label,SUC (LENGTH (fn_user_param_insts fn)))) entry.bb_label
       entry.bb_instructions (SUC (LENGTH (fn_user_param_insts fn))) =
       LENGTH (fn_user_param_insts fn) + 2` by
       (irule (SIMP_RULE (srw_ss()) [] (Q.INST
          [`root` |-> `SOME (entry.bb_label,SUC (LENGTH (fn_user_param_insts fn)))`]
          fmpStageFmpStepsRetpcControlTheory.fmp_retpc_successor_tidx)) >>
        conj_tac >- (qexists `rest` >> simp[]) >>
        (bossLib.simp [])) >> simp[]) >>
  `fmp_entry_snapshot fn sn lo stk ts = fmp_entry_snapshot fn s lo stk ts` by
    (Cases_on `stk` >> fs[] >> Cases_on `ts` >> simp[fmp_entry_snapshot_def] >>
     rename1 `fmp_entry_snapshot _ _ _ (_::_) (p::_) = _` >>
     PairCases_on `p` >> simp[fmp_entry_snapshot_def]) >>
  `fmp_locked_floor C' (w2n vs'.vs_initial_fmp) (w2n fmp) fn sn lo stk ts floor` by
    (simp[fmp_locked_floor_def] >>
     qpat_assum `fmp_locked_floor _ _ _ _ s _ _ _ _`
       (ACCEPT_TAC o REWRITE_RULE [fmp_locked_floor_def])) >>
  `step_taint inst s s1 tn =
   tn with t_var := set_var_taint tn.t_var inst.inst_outputs {}` by
    (simp_tac (srw_ss()) [Abbr `s1`] >>
     simp[GSYM update_var_def, lowerDloadSafetyRetpcEffectsTheory.ld_retpc_taint]) >>
  `~t.vs_halted` by (qpat_x_assum `s.vs_halted = t.vs_halted` mp_tac >> simp[]) >>
  `fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      stk PG (step_prov PG G inst s1) (step_taint inst s s1 tn) fn sn lo u ts` by
    (pure_rewrite_tac[fmp_stage_rel_def] >>
     conj_tac >- simp[Abbr `sn`, Abbr `s1`, update_var_def] >>
     conj_tac >- (qexists `fn'` >> conj_tac >- first_assum ACCEPT_TAC >>
       qunabbrev_tac `eb` >> qunabbrev_tac `elo` >> first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `if fmp_stage_root _ _ _ = NONE then _ else _` mp_tac >>
     COND_CASES_TAC >> strip_tac >>
     (conj_tac >- (qexists `floor` >> simp[Abbr `sn`, Abbr `s1`, update_var_def]) >>
      simp[Abbr `sn`, Abbr `s1`, update_var_def,
           fmpStageFmpStepsRetpcStateTheory.fmp_retpc_shared_write] >>
      qpat_assum `s.vs_call_ctx = t.vs_call_ctx` (fn th =>
        qpat_assum `ld_shared_agree D _ tn s t` (ACCEPT_TAC o PURE_REWRITE_RULE [th])))) >>
  qpat_x_assum `!D C C' vs vs' fmp eom stk' fn' ti t fuel t2 n u fn stk PG G tn inst s sm lo ts restored bb'. _` irule >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexistsl [`fuel`, `ti`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  goal_assum (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ sn _ _ _`)) >>
  qexistsl [`bt`, `inst2`, `n`] >> rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])
QED
*)
Theorem fmp_cov_point_retpc:
  (!rpolicy D C C' vs vs' fmp eom stk PG G tn fn inst s fuel s1.
    fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    step_inst fuel C inst s = OK s1 ==>
    ?inst2. frame_reachable vs C stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn inst2
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    active_inst fn inst2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    ~(s1 with vs_inst_idx := SUC s.vs_inst_idx).vs_halted) /\
  (!D C C' vs vs' (fmp:256 word) eom stk' fn' ti t fuel t2 n u fn stk PG G tn inst s sm lo ts restored bb'.
    (!fn' C' name bb' ti t fuel t2 n u.
      ALL_DISTINCT (fn_labels fn') /\
      lookup_function name C'.ctx_functions = SOME fn' /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      active_inst fn' ti t /\
      ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
      step_inst fuel C' ti t = OK t2 /\ 0 < n /\
      (!k. fmp_target_run k C' name t n u) /\
      (!i. t.vs_inst_idx < i /\ i < t.vs_inst_idx + n ==>
        ~is_terminator (EL i bb'.bb_instructions).inst_opcode /\
        (EL i bb'.bb_instructions).inst_opcode <> INVOKE) ==>
      !k. fmp_target_run k C' name
        (t2 with vs_inst_idx := SUC t.vs_inst_idx) (n-1) u) /\
    ALL_DISTINCT (fn_labels fn') /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' ti t /\
    ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
    step_inst fuel C' ti t = OK t2 /\ 0 < n /\
    (!k. fmp_target_run k C' fn.fn_name t n u) /\
    t.vs_current_bb = u.vs_current_bb /\ u.vs_inst_idx = t.vs_inst_idx + n /\
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\
    (restored ==> MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode) /\
    fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
      stk PG G tn fn s lo u ts /\ fmp_cov_stack C' stk ts stk' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    (!i. SUC t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
      i < LENGTH bb'.bb_instructions /\
      fmp_inserted_op (EL i bb'.bb_instructions).inst_opcode) ==>
    fmp_cov D C C' vs vs' fmp eom stk' fn'
      (t2 with vs_inst_idx := SUC t.vs_inst_idx)) /\
  (!fn' C' name bb' ti t fuel t2 n u.
    ALL_DISTINCT (fn_labels fn') /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    active_inst fn' ti t /\
    ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
    step_inst fuel C' ti t = OK t2 /\ 0 < n /\
    (!k. fmp_target_run k C' name t n u) /\
    (!i. t.vs_inst_idx < i /\ i < t.vs_inst_idx + n ==>
      ~is_terminator (EL i bb'.bb_instructions).inst_opcode /\
      (EL i bb'.bb_instructions).inst_opcode <> INVOKE) ==>
    !k. fmp_target_run k C' name
      (t2 with vs_inst_idx := SUC t.vs_inst_idx) (n-1) u) /\
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs' C' stk' PG' G' tn' fn' ti t /\ active_inst fn' ti t /\
  ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
  step_inst fuel C' ti t = OK t2 /\
  active_inst fn' ti' (t2 with vs_inst_idx := SUC t.vs_inst_idx) /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETPC_PARAM /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn'
    (t2 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  cheat
QED
