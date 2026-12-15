Theory bodyFullForHeldCopyFrame
Ancestors
  bodyFullForArrayRound bodyFullForExprCut vyperStorageFootprint vyperState
  context compileEnv loweringPosts vyperAST

(* A copied array cannot have a code-backed iterator representation. *)
Theorem held_copied_array_code_frame:
  storage_trace_domain cx st0 em.storage_trace /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e
         (es,sa,s0,G0,tn0) (vv,se) H rv em G tn u) /\
  rv = Value (ArrayV av) /\ post_value_type c e = ArrayT typ bd /\
  vv_location vv <> SOME LocCode ==>
  for_nonslot_code_frame mods c cx env ctx func id e loop_body
    (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv a em u
Proof
  Cases_on `vv_location vv` >> simp[for_nonslot_code_frame_def]
QED
