Theory o2FmpLoweringHandoffProps
Ancestors
  o2FmpLoweringHandoffDefs o1PassContract venomWf cfgWf venomPassDispatcher
  fmpLowerDefs fmpRestoreErase fmpRestoreEraseProps fmpWfDefs
  callLayoutDefs fcgDefs fcgBridge unitShapeDefs venomFnScheduleRunner
  venomInst list option
  ptrStaticDiscipline
  fmpStageOpBase o1SafeUpto unitMemInv contextCodegenRel
  venomExecSemantics venomState ptrDiscipline

(* fmp_stage_input with each run fact asked only inside the cut, and with
   the weaker pointer clause. *)
val input_cut = ``
  \D (X:venom_context) (vs:venom_state).
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
                all_reachable fn /\ fn_defs_reach_uses fn /\
                fn_phis_cover_preds fn /\ ssa_form fn) X.ctx_functions /\
    fmp_free_ctx X /\ (?names. callee_first names X.ctx_functions) /\
    taint_within_upto F D n X vs /\
    mem_inv (\ctx fn inst s. gas_cut n vs s ==> static_mem_ok eom ctx fn inst s)
      X vs /\
    (!entry out.
       X.ctx_entry = SOME entry /\ lookup_function entry X.ctx_functions = SOME out ==>
       (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
       (!stk PG G tn fn inst s bound.
          frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
            vs X stk PG G tn fn inst s /\ gas_cut n vs s /\
          FLOOKUP out.fn_bb_eom
            (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
            SOME bound ==>
          decode_stop G tn fn s \/ access_ok bound G fn inst s)) /\
    ?P. EVERY (fn_static_o2_ptr_ok P) X.ctx_functions /\
        !stk PG G tn fn inst s.
          frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
            vs X stk PG G tn fn inst s /\ gas_cut n vs s ==>
          ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s``;

(* The stage input supplies the cut input at the whole run. *)
Theorem fmp_stage_input_upto_whole:
  fmp_stage_input D X vs /\ max_live_eom X = SOME eom ==>
  ^(rhs (concl (QCONV (REDEPTH_CONV BETA_CONV)
      ``^(subst [``n:num`` |-> ``SUC (LENGTH (vs:venom_state).vs_gas_readings)``]
            input_cut) D X vs``)))
Proof
  simp[fmp_stage_input_def] >> strip_tac >>
  gvs[mem_inv_raw_reachable] >> metis_tac[taint_within_upto_whole]
QED

Theorem o1_row3_fmp_stage_input:
  EVERY (o1_fn_row 3) X.ctx_functions /\ o1_inv D 3 X vs ==>
  fmp_stage_input D X vs
Proof
  strip_tac >> `o1_static_inv D X vs` by fs[o1_inv_def] >>
  drule o1_static_inv_fmp_input_clauses >> strip_tac >>
  gvs[fmp_stage_input_def, o1_inv_def, o1_fn_row_def, make_ssa_input_ok_def,
      EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_lowering_step_callee_seal:
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  fn.fn_fmp_signature = NONE /\
  MEM nm (fn_invoke_targets fn) ==>
  ?h sig.
    lookup_function nm observed.cu_context.ctx_functions = SOME h /\
    h.fn_fmp_signature = SOME sig /\
    fmp_seal_layout_matches_fn (strip_dalloca_restores h) sig
Proof
  rw[fn_pass_step_def, AllCaseEqs()] >>
  gvs[fmp_lower_function_with_restores_def, AllCaseEqs()] >>
  `!g. (strip_dalloca_restores g).fn_name = g.fn_name /\
       (strip_dalloca_restores g).fn_fmp_signature = g.fn_fmp_signature` by
    simp[strip_dalloca_restores_def] >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
  simp[Once fmp_lower_function_with_info_def] >> strip_tac >>
  gvs[fn_invoke_targets_def, fcg_scan_function_def, MEM_MAP] >>
  rename1 `MEM pr (get_invoke_targets _)` >>
  PairCases_on `pr` >> gvs[] >>
  drule mem_get_invoke_targets_pair >> strip_tac >>
  `MEM pr1 (fn_insts (strip_dalloca_restores fn))` by
    (rewrite_tac[strip_dalloca_restores_insts] >> gvs[MEM_FILTER, fn_insts_def]) >>
  `fmp_lower_inst_shape infos (strip_ctx_dalloca_restores observed.cu_context) pr1` by
    (fs[fmp_lower_input_def, fmp_lower_blocks_shape_def,
        fmp_lower_insts_shape_def, EVERY_MEM] >>
     fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  qpat_x_assum `fmp_lower_inst_shape _ _ _` mp_tac >>
  simp[fmp_lower_inst_shape_def, fmp_resolve_invoke_def, IS_SOME_EXISTS,
       AllCaseEqs(), strip_ctx_dalloca_restores_def, lookup_function_map] >>
  rw[] >> gvs[fmp_seal_layout_matches_fn_def]
QED

Theorem fmp_lowering_view_callee_blocks:
  fmp_lowering_view X' fn observed /\ MEM nm (fn_invoke_targets fn) /\
  lookup_function nm X'.ctx_functions = SOME h' /\
  h'.fn_fmp_signature = SOME sig ==>
  h'.fn_blocks <> []
Proof
  rw[fmp_lowering_view_def] >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `h'.fn_blocks` >>
  gvs[fmp_seal_layout_matches_fn_def, fmp_signature_syntax_wf_def,
      canonical_param_prefix_def]
QED
