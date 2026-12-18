(* Retention of a selected external body in a lowered entry function. *)
Theory runtimeBodyRetainedInterval
Ancestors
  entryRejectCode runtimeBodyStartDefs actualRegistrationCode actualDecoderPackaging
  entryCodeOwnership entryCompileIntervals
  moduleLowering compileVyper vyperCompiler loweringShapeDefs
  rawEntryCode loweringShapeProps compileEnv fragExec venomInst list pair

val _ = Parse.hide "body";

Theorem run_lowering_entry_coverage:
  run_lowering sels packs ints fall rp buckets metadata dense info "__entry" =
    SOME unit /\
  EVERY (\(lbl,ce,pos,mincd,pay,nr,key,ut,iv,body,rt). jump_label_ok lbl) packs /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) ==>
  ?func entry_end.
    lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
    MEM func unit.cu_context.ctx_functions /\
    compile_generate_runtime sels packs [] fall Linear buckets metadata
      dense info (initial_compile_state "__entry") = ((),entry_end) /\
    (!bb. MEM bb (all_blocks entry_end) ==>
      lookup_block bb.bb_label func.fn_blocks = SOME bb)
Proof
  strip_tac >>
  `?func. lookup_function "__entry" unit.cu_context.ctx_functions = SOME func` by
    (qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[run_lowering_def] >> strip_tac >> pairarg_tac >>
     gvs[AllCaseEqs()] >>
     qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, AllCaseEqs()] >>
     strip_tac >> gvs[mk_venom_context_def, mk_raw_function_def,
                      lookup_function_def, listTheory.FIND_thm]) >>
  drule_all run_lowering_retained_entry >> strip_tac >>
  qexistsl_tac [`func`, `se`] >> simp[] >>
  metis_tac[lookup_function_MEM]
QED

Theorem run_lowering_pinned_body_interval:
  run_lowering sels packs ints fb rp buckets metadata dense info "__entry" =
    SOME unit /\
  EVERY (\(lbl,ce,pos,mincd,pay,nr,key,ut,iv,body,rt). jump_label_ok lbl) packs /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  linear_runtime_dispatch_prefix fl ls mid ds /\
  linear_runtime_selected_open (MAP (\(sel,l,z). (sel,l)) sels) packs mid ds
    (lbl,ce,pos,mincd,pay,nr,key,ut,iv,body,rt) checks /\
  compile_entry_checks mincd pay checks = ((),st) /\
  compile_register_positional_args ce pos 4 st = (cenv,sa) /\
  compile_guarded_body cenv nr key ut iv body rt sa = ((),st') ==>
  ?func.
    lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
    MEM func unit.cu_context.ctx_functions /\
    fn_has_code sa st' func
Proof
  strip_tac >> drule_all run_lowering_entry_coverage >> strip_tac >>
  qpat_assum `linear_runtime_selected_open _ _ _ _ _ _`
    (strip_assume_tac o SRULE [linear_runtime_selected_open_def]) >>
  `MEM lbl (MAP SND (MAP (\(sel,l,z). (sel,l)) sels))` by
    (simp[MAP_APPEND, MEM_APPEND]) >>
  `MAP SND (MAP (\(sel,l,z). (sel,l)) sels) = MAP (FST o SND) sels` by
    (simp[MAP_MAP_o] >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM, FORALL_PROD]) >>
  `MEM lbl (MAP (FST o SND) sels)` by metis_tac[] >>
  drule_all run_lowering_selected_entry_code >>
  disch_then (qx_choosel_then
    [`selected_fl`,`selected_ls`,`selected_mid`,`selected_ds`,`sc`,`sk`,
     `selected_env`,`selected_sa`,`selected_end`]
    (map_every assume_tac o CONJUNCTS)) >>
  `mid = selected_mid /\ ds = selected_ds` by
    (fs[linear_runtime_dispatch_prefix_def] >>
     qpat_x_assum `(_,_) = fresh_label _ _` (assume_tac o SYM) >>
     gvs[]) >>
  `checks = sc` by metis_tac[linear_runtime_selected_open_unique] >>
  gvs[]
QED
