(* TOP-LEVEL: o1_ctx_shape_no_intret
 * Shared by the O1 stage proofs. *)
Theory o1CtxShapeProps
Ancestors o1PassContract venomRetProps ctxLookupAgreeHelpers

Theorem o1_ctx_shape_no_intret:
  o1_ctx_shape C ==>
  !fuel vs vals t. run_context fuel C vs <> IntRet vals t
Proof
  strip_tac >> rpt gen_tac >> irule run_context_not_int_ret >>
  rpt strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_selected_name] >>
  `o1_fn_shape C fn` by gvs[o1_ctx_shape_def, listTheory.EVERY_MEM] >>
  gvs[o1_fn_shape_def, entry_fn_no_return_def]
QED
