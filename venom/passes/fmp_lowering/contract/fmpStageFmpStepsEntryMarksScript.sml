Theory fmpStageFmpStepsEntryMarks
Ancestors
  fmpStageRelWithMarks fmpStageFmpStepsEntryInitialization
  fmpStageFmpStepsEntryLayout fmpStageFmpStepsCallAbi fmpStageRel
  fmpStepRestrictions fmpRestoreEraseEntry fmpRestoreErase fmpLowerDefs
  venomExecSemantics venomInst venomState venomWf venomLayout irSupply
  venomPassDispatcher venomPassSchedule o1ComposeSupport o1PassContract contextCodegenRel
  unitShapeDefs unitTransformDefs finite_map words list

Theorem fmp_stage_entry_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  enters_block fn
    (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                vs_inst_idx := 0 |>) s1 /\
  active_inst fn inst s1 ==>
  ?n t1 lo bb' fn'.
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    (!k. fmp_target_run k C' name
           (vs' with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                        vs_inst_idx := 0 |>) n t1) /\
    fmp_stage_rel_with_marks D C' FEMPTY (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      [] [] FEMPTY entry_taint fn s1 lo t1 [] /\
    ((n = 0 /\ t1 = (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) \/
     (n = 1 /\ ?id bound runner tail.
        bb'.bb_instructions = mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
        t1 = (update_var runner (n2w (initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound))) vs')
             with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>))
Proof
  strip_tac >>
  drule_all fmp_entry_source_shape >> strip_tac >>
  drule_all fmpStageFmpStepsCallAbiTheory.fmp_call_actual_witness >> strip_tac >>
  `wf_function fn /\ first_block_no_preds fn` by
    (gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, lookup_function_MEM]) >>
  `fn_is_context_entry observed.cu_context fn` by
    simp[fmpWfDefsTheory.fn_is_context_entry_def] >>
  `entry_fn_no_params fn'` by
    (irule fmp_lower_function_entry_no_params >>
     qexistsl_tac [`strip_ctx_dalloca_restores observed.cu_context`,
         `strip_dalloca_restores fn`, `sp`, `out.fpo_supply`] >>
     simp[fmp_lower_function_def, fmp_strip_context_entry] >>
     fs[entry_fn_no_params_def, fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER]) >>
  `max_live_eom C' = max_live_eom C` by
    (qpat_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_ctx_def]) >>
     irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  qpat_x_assum `fmp_stage_ctx _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def]) >>
  `!l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom` by
    (qpat_x_assum `!entry out. C.ctx_entry = SOME entry /\ _ ==> _`
       (qspecl_then [`name`, `fn`] mp_tac) >>
     fs[] >> metis_tac[]) >>
  `s1 = vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp;
                   vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    gvs[] >>
  mp_tac (Q.INST [`s` |-> `s1`, `v` |-> `vs'`, `fmp` |-> `fmp`, `lbl` |-> `lbl`,
                  `ctx` |-> `observed.cu_context`, `infos` |-> `infos`,
                  `runner` |-> `FST (fresh_ir_var sp)`, `fn` |-> `fn`, `fn'` |-> `fn'`,
                  `C4` |-> `C'`, `D` |-> `D`, `eom` |-> `eom`]
    fmp_run_context_entry_with_marks) >>
  impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`bb`, `p`, `t`, `seed`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`p`, `t`, `seed`, `bb`, `fn'`] >> gvs[] >> metis_tac[]
QED
