Theory fmpStageInvokeCallMarks
Ancestors
  fmpStageRelWithMarks fmpStageRel fmpStageFmpStepsCallAssemble fmpStageFmpStepsCallMatch
  fmpStageFmpStepsCallAnalysis fmpStageFmpStepsCallEntry fmpStageOpBase
  fmpAnalysisProps venomExecSemantics venomInst venomState finite_map

Triviality fmp_callee_entry_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  MEM fn C.ctx_functions /\ lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  C.ctx_entry <> SOME fn.fn_name /\ wf_function fn /\
  fn_entry_label fn = SOME s.vs_current_bb /\ s.vs_inst_idx = 0 /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t ==>
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t
Proof
  simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >> strip_tac >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  gvs[] >>
  Cases_on `fmp_stage_root infos ctx fn`
  >- (fs[fmp_stage_roots_def] >> rpt strip_tac >> res_tac >> simp[]) >>
  rename1 `fmp_stage_root infos ctx fn = SOME root` >> PairCases_on `root` >>
  drule_all fmp_stage_witness_pin >> strip_tac >>
  `~fn_is_context_entry ctx fn` by fs[] >>
  drule_all fmp_call_initial_analysis >> strip_tac >>
  fs[fmp_stage_roots_def, fmp_stage_before_root_def, fmp_stage_root_at_def,
     alistTheory.ALOOKUP_def] >> gvs[] >>
  rpt strip_tac >> res_tac >> simp[]
QED

Theorem fmp_stage_invoke_call_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn ivk s /\ active_inst fn ivk s /\
  ~s.vs_halted /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\ C.ctx_entry <> SOME nm /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  enters_block callee cs s1 /\ active_inst callee inst s1 /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ivk' t ==>
  ?ops' callee' args' cs' t1.
    ivk'.inst_opcode = INVOKE /\ decode_invoke ivk' = SOME (nm,ops') /\
    lookup_function nm C'.ctx_functions = SOME callee' /\
    eval_operands ops' t = SOME args' /\
    setup_callee callee' args' t = SOME cs' /\
    enters_block callee' cs' t1 /\
    fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom F
      (<| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
          cf_prov := G; cf_tvar := tn.t_var |> :: stk)
      (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee s1
      lo t1 ((t,lo)::ts)
Proof
  strip_tac >>
  `fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts` by
    metis_tac[fmp_stage_rel_with_marks_imp] >>
  drule_all fmp_call_match >>
  disch_then (qx_choosel_then [`callee'`, `infos_c`, `ctx_c`, `runner_c`, `extra`]
    (EVERY o map assume_tac o CONJUNCTS)) >>
  mp_tac fmp_stage_invoke_call_from_match >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`new_ops`, `target`, `target_args`, `target_cs`, `post`]
    strip_assume_tac) >>
  qexistsl_tac [`new_ops`, `target`, `target_args`, `target_cs`, `post`] >>
  simp[] >>
  `callee.fn_name = nm` by metis_tac[lookup_function_name] >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fn_entry_label callee = SOME s1.vs_current_bb /\ s1.vs_inst_idx = 0` by
    metis_tac[fmp_call_setup_entry] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ F _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_def, fmp_frame_base_def, fmp_frame_lo_def]) >>
  `C.ctx_entry <> SOME callee.fn_name` by metis_tac[] >>
  drule_all fmp_callee_entry_marks >> strip_tac >>
  qpat_x_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ T _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_with_marks_def]) >>
  simp[fmp_stage_rel_with_marks_def, fmp_frame_base_def, fmp_frame_lo_def,
       fmp_saved_rel_with_marks_def] >> metis_tac[]
QED
