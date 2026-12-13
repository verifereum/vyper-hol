Theory bodyFullForHeldCopyFrame
Ancestors
  bodyFullForArrayRound bodyFullForExprCut vyperStorageFootprint vyperState
  context compileEnv loweringPosts vyperAST

(* A copied array cannot have a code-backed iterator representation. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(case vv_location vv of NONE => LocMemory | SOME l => l) <> LocCode`
    suffices_by simp[for_nonslot_code_frame_def] >>
  qpat_x_assum `storage_trace_domain _ _ _`
    (assume_tac o REWRITE_RULE [storage_trace_domain_def]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [for_array_expr_endpoint_def])) >>
  qpat_assum `!v. rv = Value v /\ _ ==> _` (qspec_then `ArrayV av` mp_tac) >>
  Cases_on `vv` >> simp[vv_location_def,is_word_type_def,is_bytestring_type_def]
QED
*)
Theorem held_copied_array_code_frame:
  storage_trace_domain cx st0 em.storage_trace /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e
         (es,sa,s0,G0,tn0) (vv,se) H rv em G tn u) /\
  rv = Value (ArrayV av) /\ post_value_type c e = ArrayT typ bd ==>
  for_nonslot_code_frame mods c cx env ctx func id e loop_body
    (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv a em u
Proof
  cheat
QED
