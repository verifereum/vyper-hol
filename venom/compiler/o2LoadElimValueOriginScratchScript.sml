(*
 * Scratch, statement only: where a tracked value of the load analysis comes
 * from.  Each variable the analysis holds at a key, inside a block or at its
 * boundary, was put there by one instruction of the function.  Neighbours
 * with a wider operand set: le_analyze_all_point_supported and
 * le_analyze_boundary_supported.  Admitted with cheat, not a result.
 *)
Theory o2LoadElimValueOriginScratch
Ancestors
  loadElimDefs loadElimTransferProvenance loadElimRoundNames
  dfAnalyzeDefs venomInst venomWf finite_map list

Theorem le_analysis_value_origin:
  wf_function fn ==>
  (!lbl bb n k ops v. lookup_block lbl fn.fn_blocks = SOME bb /\
     n <= LENGTH bb.bb_instructions /\
     FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME ops /\
     MEM (Var v) ops ==> ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k (Var v)) /\
  (!lbl k ops v.
     FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) lbl)) k = SOME ops /\
     MEM (Var v) ops ==> ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k (Var v))
Proof
  cheat
QED
