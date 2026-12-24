(* TOP-LEVEL: o1_ctx_shape_no_intret
 * Shared by the O1 stage proofs. *)
Theory o1CtxShapeProps
Ancestors dftPacketShapeFacts o2PassContract o2UnitShapeDefs o1PassContract
  venomRetProps ctxLookupAgreeHelpers

Theorem o1_ctx_shape_no_intret_at:
  o1_ctx_shape_at shape C ==>
  !fuel vs vals t. run_context fuel C vs <> IntRet vals t
Proof
  strip_tac >> rpt gen_tac >> irule run_context_not_int_ret >>
  rpt strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[venomInstTheory.lookup_function_MEM, lookup_function_selected_name] >>
  drule_all dft_packet_shape_member_fn >>
  Cases_on `shape` >> gvs[o1_fn_shape_at_def, o1_fn_shape_def, entry_fn_no_return_def]
QED

Theorem o1_ctx_shape_no_intret:
  o1_ctx_shape C ==>
  !fuel vs vals t. run_context fuel C vs <> IntRet vals t
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] o1_ctx_shape_no_intret_at))
QED
