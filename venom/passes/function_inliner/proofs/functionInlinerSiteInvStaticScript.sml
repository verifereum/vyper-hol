Theory functionInlinerSiteInvStatic
Ancestors
  fcgReachableContext functionInlinerOrigin o2FunctionInlinerContract ctxLookupAgreeHelpers
  functionInlinerSitePtr functionInlinerSiteShape functionInlinerWf functionInlinerRestoreDiscipline
  functionInlinerDefs functionInlinerContract o1PassContract ptrDiscipline
  unitShapeDefs fmpLowerProps fmpRestoreEraseProps fmpRestoreCheck
  fcgDefs venomInst venomWf list words pred_set

Theorem inline_one_site_pre_fmp_syntax_ok:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee /\ fn_ptr_ok P out ==>
  pre_fmp_syntax_ok out
Proof
  strip_tac >>
  Cases_on `?i. MEM i (fn_insts out) /\ i.inst_opcode = SETFMP`
  >- (pop_assum strip_assume_tac >> fs[fn_ptr_ok_def] >> metis_tac[]) >>
  `EVERY (\i. pre_fmp_opcode i.inst_opcode) (fn_insts out)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     Cases_on `i.inst_opcode = ASSIGN \/ i.inst_opcode = JMP \/ i.inst_opcode = PHI`
     >- gvs[pre_fmp_opcode_def] >>
     fs[DE_MORGAN_THM] >>
     drule_all inline_one_site_opcode_origin >>
     metis_tac[pre_fmp_syntax_ok_opcode]) >>
  fs[pre_fmp_syntax_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem inline_at_site_fmp_free_eom:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  MEM callee C.ctx_functions /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C /\
  EVERY (fn_ptr_ok P) fns ==>
  EVERY (\fn. fn.fn_eom = NONE) fns /\
  fmp_free_ctx (C with ctx_functions := fns)
Proof
  simp[fmp_free_ctx_def, GSYM EVERY_CONJ] >>
  simp[EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
  drule_all inline_at_site_function_origin >> strip_tac >- gvs[] >>
  drule inline_one_site_fmp_metadata >> strip_tac >>
  `pre_fmp_syntax_ok src /\ pre_fmp_syntax_ok callee /\ fn_ptr_ok P fn` by metis_tac[] >>
  drule_all inline_one_site_pre_fmp_syntax_ok >> gvs[]
QED

(* Reachable shape already supplies an entry, and the full context has
   distinct names, so looking up that same name there selects it. *)
Theorem inliner_shape_entry_witness_at:
  inliner_shape_ok_at shape C ==>
  ?name fn lbl. C.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl
Proof
  strip_tac >>
  drule_then assume_tac inliner_shape_ctx_wf_at >>
  drule_then strip_assume_tac inliner_shape_context_functions_at >>
  `?name fn. C.ctx_entry = SOME name /\ MEM fn C.ctx_functions /\ fn.fn_name = name` by
    (fs[ctx_wf_def, ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `lookup_function name C.ctx_functions = SOME fn` by
    metis_tac[ctx_wf_lookup_function_self] >>
  `wf_function fn` by fs[EVERY_MEM] >>
  `?lbl. fn_entry_label fn = SOME lbl` by
    (Cases_on `fn.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def]) >>
  metis_tac[]
QED

Theorem inliner_shape_entry_witness:
  inliner_shape_ok C ==>
  ?name fn lbl. C.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_shape_entry_witness_at))
QED

Theorem inline_at_site_inv_static_at:
  !P W.
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C /\
  (!nm. W nm SUBSET P nm) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) C.ctx_functions /\
  inline_ptr_ok P W (reachable_ctx C) ==>
  inliner_shape_ok_at shape (C with ctx_functions := fns) /\ inliner_site_fresh (C with ctx_functions := fns) ist' /\
  EVERY inl_restore_discipline (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  (?name fn lbl. C.ctx_entry = SOME name /\
    lookup_function name fns = SOME fn /\ fn_entry_label fn = SOME lbl) /\
  EVERY (\fn. fn.fn_eom = NONE) fns /\ fmp_free_ctx (C with ctx_functions := fns) /\
  (!nm. W nm SUBSET P nm) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) fns /\
  inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
Proof
  rpt gen_tac >> strip_tac >> drule_all inline_at_site_ptr_ok_at >> strip_tac >>
  `EVERY (fn_ptr_ok P) fns` by
    (qpat_x_assum `EVERY _ fns` mp_tac >> simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all_then assume_tac inline_at_site_reachable_restore_discipline_at >>
  drule_all inline_at_site_shape_ok_at >> strip_tac >>
  qpat_assum `inliner_shape_ok_at shape (C with ctx_functions := fns)`
    (strip_assume_tac o MATCH_MP inliner_shape_entry_witness_at) >>
  `MEM callee C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all inline_at_site_fmp_free_eom >> strip_tac >>
  simp[] >> qexistsl_tac [`name`, `fn`, `lbl`] >> fs[]
QED

Theorem inline_at_site_inv_static:
  !P W.
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C /\
  (!nm. W nm SUBSET P nm) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) C.ctx_functions /\
  inline_ptr_ok P W (reachable_ctx C) ==>
  inliner_shape_ok (C with ctx_functions := fns) /\ inliner_site_fresh (C with ctx_functions := fns) ist' /\
  EVERY inl_restore_discipline (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  (?name fn lbl. C.ctx_entry = SOME name /\
    lookup_function name fns = SOME fn /\ fn_entry_label fn = SOME lbl) /\
  EVERY (\fn. fn.fn_eom = NONE) fns /\ fmp_free_ctx (C with ctx_functions := fns) /\
  (!nm. W nm SUBSET P nm) /\
  EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) fns /\
  inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_at_site_inv_static_at))
QED
