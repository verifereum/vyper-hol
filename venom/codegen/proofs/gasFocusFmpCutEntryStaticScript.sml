(* The selected FMP entry cut does not require a nonstatic call. *)
Theory gasFocusFmpCutEntryStatic
Ancestors
  gasFocusFmpStagePin fmpStageFmpStepsEntryInitialization
  fmpStageRelWithMarks o1PassContract o1LowerDloadSourceEntry
  venomState venomInst unitTransformDefs finite_map words list venomLayout

Theorem focus_fmp_cut_entry_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C3 C4 /\
  C3.ctx_entry = SOME name /\ lookup_function name C3.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\ wf_function fn /\ entry_fn_no_params fn /\
  first_block_no_phi fn /\ first_block_no_preds fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\ o1_ctx_shape C4 /\
  o1_initial_state_ok v /\ v.vs_fmp = v.vs_initial_fmp /\ code_layout_valid v /\
  max_live_eom C4 = SOME eom /\ fmp_variant_room (SOME fmp) C4 v /\
  (!l end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound ==> end_bound <= eom) /\
  u = v with <|vs_fmp := fmp; vs_initial_fmp := fmp|> /\
  enters_block fn
    (u with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s ==>
  ?fn' bb p t seed.
    lookup_function name C4.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    first_block_no_phi fn' /\
    lookup_block lbl fn'.fn_blocks = SOME bb /\
    (!k. fmp_target_run k C4 name
      (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) p t) /\
    fmp_stage_rel_with_marks D C4 FEMPTY (w2n v.vs_initial_fmp) (w2n fmp) eom F
      [] [] FEMPTY entry_taint fn s seed t [] /\
    ((p = 0 /\ t = (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) \/
     (p = 1 /\ ?id bound runner tail.
        bb.bb_instructions = mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
        t = (update_var runner (n2w (initial_fmp_value (w2n v.vs_initial_fmp) (w2n bound))) v)
            with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>))
Proof
  strip_tac >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choosel_then [`fn'`, `infos`, `ctx`, `runner`] strip_assume_tac) >>
  `fn.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  `C4.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  `o1_fn_shape C4 fn'` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[venomExecPropsTheory.lookup_function_MEM]) >>
  `fn'.fn_name = name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  `first_block_no_phi fn' /\ entry_fn_no_params fn'` by fs[o1_fn_shape_def] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[dload_no_phi_entry] >> strip_tac >>
  `fn_is_context_entry ctx fn` by simp[] >>
  mp_tac (Q.INST [`s` |-> `s`, `v` |-> `v`, `fmp` |-> `fmp`, `lbl` |-> `lbl`,
                  `ctx` |-> `ctx`, `infos` |-> `infos`, `runner` |-> `runner`,
                  `fn` |-> `fn`, `fn'` |-> `fn'`, `C4` |-> `C4`,
                  `D` |-> `D`, `eom` |-> `eom`]
    fmp_run_context_entry_with_marks) >>
  impl_tac >- (gvs[venom_state_component_equality] >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`bb`, `p`, `t`, `seed`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`bb`, `p`, `t`, `seed`] >>
  gvs[] >> metis_tac[]
QED
