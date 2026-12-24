(*
 * Scratch: code rows of the O2 walk that had no text.  Every Theorem whose
 * proof is `cheat` is a statement only, not a result.
 *
 * - the O2 pointer row at the output of LowerDload (27), MakeSSA (2, 10)
 *   and Mem2Var (9), each at the input's own P;
 * - ctx_invoke_param_arity_ok at rows 1 and 9.
 *)
Theory o2CodeRowsScratch
Ancestors
  o2PassContract o1PassContract o2FnRowCheck o2PtrRow o2PtrRowBase
  o2FunctionInlinerContract functionInlinerDefs o2MiddleStretchDefs
  unitTransformDefs venomPassSchedule venomInst list

(* LowerDload at 27: lower_dload_stage_static_ptr_ok over the O2 row.  Of
   fn_ptr_ok's clauses its proof reads two that o2_ptr_ok lacks: an ADD on a
   pointer has no label, and an observed pointer's definitions are pointers. *)
Theorem lower_dload_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  cheat
QED

(* MakeSSA at 2 and 10: make_ssa_current_fn_ptr_ok over the O2 row.
   - ptr_defs_ok P: O1's observed-definition conjunct, a named hypothesis
     (ruling of 2026-12-22).  Supplier at row 1: the inliner's O2 output
     (inliner_stage_inv_at ShapeO2), then simplify_cfg_ptr_defs_ok_o2; at
     row 9: m2v_stage_static_o2_ptr_ok.
   - Not concluded at the output: rows 2 and 10 are wf_ssa (R8), and
     ssa_form gives it at any P.
   - reachable_fn: mssa_reachable_output_identity. *)
Theorem make_ssa_stage_static_o2_ptr_ok:
  MEM j [1; 9] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions
Proof
  cheat
QED

(* Mem2Var at 9.  Its output is not in SSA form, so ptr_defs_ok is owed
   here; its input is (R8 at 8), so the input owes none.  P is the input's:
   at another P the row can hold at the output and ptr_defs_ok fail. *)
Theorem m2v_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C.ctx_functions ==>
  EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ ptr_defs_ok P fn)
    C'.ctx_functions
Proof
  cheat
QED

(* The call arity at the walk's input, the reachable part of the inliner's
   output.  The O2 inliner shape has every INVOKE pass one value per
   parameter instruction of its callee, a return-pc one included, and the
   parameters numbered from 0 with the return pc last. *)
Theorem inliner_shape_invoke_param_arity:
  inliner_shape_ok_at ShapeO2 C ==> ctx_invoke_param_arity_ok (reachable_ctx C)
Proof
  cheat
QED

(* One pass of the walk up to Mem2Var, forward: every INVOKE and parameter
   instruction of the output is one of the input, with the same callee,
   argument count and index.  O1's step goes backward from FmpLowering
   (ctx_pass_stage_invoke_param_arity_back) and asks the converse, which
   SimplifyCFG lacks: it drops the INVOKEs of unreachable blocks. *)
Theorem o2_early_stage_invoke_param_arity:
  k < 9 /\
  ctx_pass_stage rpolicy (EL k o2_fn_passes) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv k) C.ctx_functions /\
  ctx_invoke_param_arity_ok C ==>
  ctx_invoke_param_arity_ok C'
Proof
  cheat
QED

(* The antecedent of o2_run_stage_family and o2_prefix_stage. *)
Theorem o2_walk_invoke_param_arity:
  (!k. k < 9 ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view
              (all_at C form k) (all_at C form (SUC k))) /\
  (!k. k < 9 ==> o1_ctx_shape_at ShapeO2 (all_at C form k)) /\
  (!k. k < 9 ==> EVERY (o2_fn_row_djmp_inv k) (all_at C form k).ctx_functions) /\
  ctx_invoke_param_arity_ok (all_at C form 0) ==>
  !k. MEM k [1; 9] ==> ctx_invoke_param_arity_ok (all_at C form k)
Proof
  cheat
QED
