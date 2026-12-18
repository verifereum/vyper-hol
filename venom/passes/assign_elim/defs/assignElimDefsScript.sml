(*
 * Assign Elimination — Definitions
 *
 * Forwards variables through ASSIGN (copy) instructions:
 *   %x = assign %y  →  replace all uses of %x with %y, remove the assign.
 *   %x = assign 42  →  replace all uses of %x with 42, remove the assign.
 *
 * One map from each forwardable ASSIGN's output to the end of its copy
 * chain is applied to every non-PHI operand in every block; the
 * forwardable ASSIGNs are removed.
 *
 * TOP-LEVEL:
 *   assign_elim_copies    — the resolved copy map
 *   assign_elim_inst      — per-instruction transform
 *   assign_elim_function  — function-level transform
 *)

Theory assignElimDefs
Ancestors
  passTransform passSharedDefs venomExecSemantics

(* ===== Copy map ===== *)

(* Each forwardable ASSIGN's output maps to its source. *)
Definition assign_elim_copy_def:
  assign_elim_copy fn =
    let pv = phi_used_vars fn in
    FEMPTY |++ FLAT (MAP (\inst.
      if is_forwardable_assign pv inst
      then ZIP (inst.inst_outputs, inst.inst_operands) else [])
      (fn_insts fn))
End

(* Follows a chain of copies for at most n steps. *)
Definition assign_elim_resolve_def:
  assign_elim_resolve m 0 op = op /\
  assign_elim_resolve m (SUC n) op =
    case op of
      Var v =>
        (case FLOOKUP m v of
           SOME src => assign_elim_resolve m n src
         | NONE => op)
    | _ => op
End

(* Each forwardable ASSIGN's output maps to the end of its copy chain. *)
Definition assign_elim_copies_def:
  assign_elim_copies fn =
    let m = assign_elim_copy fn in
    assign_elim_resolve m (LENGTH (fn_insts fn)) o_f m
End

(* ===== Transform ===== *)

(* Forwardable ASSIGNs are removed; every other non-PHI instruction reads
   through the copy map, in every block. *)
Definition assign_elim_inst_def:
  assign_elim_inst pv m inst =
    if is_forwardable_assign pv inst then []
    else if inst.inst_opcode = PHI then [inst]
    else [subst_operands_map m inst]
End

Definition assign_elim_function_def:
  assign_elim_function fn =
    let pv = phi_used_vars fn;
        m = assign_elim_copies fn in
    function_map_transform (\bb. bb with bb_instructions :=
      FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions)) fn
End
