(* Scratch, not for main: AssignElimination as one substitution.
   Each forwardable ASSIGN's output maps to its source, resolved through
   chains of forwardable ASSIGNs; the map is applied to every non-PHI
   operand in every block, and the forwardable ASSIGNs are removed. *)
Theory assignElimPinScratch
Ancestors
  passTransform passSharedDefs venomInst finite_map

Definition assign_elim_copy_def:
  assign_elim_copy fn =
    let pv = phi_used_vars fn in
    FEMPTY |++ FLAT (MAP (\inst.
      if is_forwardable_assign pv inst
      then ZIP (inst.inst_outputs, inst.inst_operands) else [])
      (fn_insts fn))
End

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

Definition assign_elim_copies_def:
  assign_elim_copies fn =
    let m = assign_elim_copy fn in
    assign_elim_resolve m (LENGTH (fn_insts fn)) o_f m
End

Definition assign_elim_pin_inst_def:
  assign_elim_pin_inst pv m inst =
    if is_forwardable_assign pv inst then []
    else if inst.inst_opcode = PHI then [inst]
    else [subst_operands_map m inst]
End

Definition assign_elim_pin_function_def:
  assign_elim_pin_function fn =
    let pv = phi_used_vars fn;
        m = assign_elim_copies fn in
    function_map_transform (\bb. bb with bb_instructions :=
      FLAT (MAP (assign_elim_pin_inst pv m) bb.bb_instructions)) fn
End
