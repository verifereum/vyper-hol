(* Scratch, not for main: statements over the one-map AssignElimination.
   Every theorem here is stated, not proved. *)
Theory assignElimPinStatementsScratch
Ancestors
  assignElimPinScratch passSharedDefs venomInst venomWf o1PassLift
  finite_map

(* A copy resolved to a label never reaches a terminator operand, where
   bb_succs would count it as a successor. *)
Definition assign_elim_pin_label_safe_def:
  assign_elim_pin_label_safe fn <=>
    !bb inst v l.
      MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      is_terminator inst.inst_opcode /\ MEM (Var v) inst.inst_operands ==>
      FLOOKUP (assign_elim_copies fn) v <> SOME (Label l)
End

Theorem assign_elim_pin_fn_bisim_fuel:
  ssa_form fn /\ fn_defs_reach_uses fn /\ wf_function fn /\ fn_inst_wf fn ==>
  fn_bisim_fuel I fn (assign_elim_pin_function fn)
Proof
  cheat
QED

Theorem assign_elim_pin_preserves_wf_function:
  wf_function fn /\ fn_inst_wf fn /\ assign_elim_pin_label_safe fn ==>
  wf_function (assign_elim_pin_function fn)
Proof
  cheat
QED

Theorem assign_elim_pin_preserves_fn_inst_wf:
  fn_inst_wf fn ==> fn_inst_wf (assign_elim_pin_function fn)
Proof
  cheat
QED

Theorem assign_elim_pin_preserves_ssa_form:
  ssa_form fn ==> ssa_form (assign_elim_pin_function fn)
Proof
  cheat
QED

Theorem assign_elim_pin_preserves_fn_defs_reach_uses:
  ssa_form fn /\ fn_defs_reach_uses fn /\ wf_function fn /\ fn_inst_wf fn /\
  assign_elim_pin_label_safe fn ==>
  fn_defs_reach_uses (assign_elim_pin_function fn)
Proof
  cheat
QED

(* No instruction of the output reads an eliminated name, and no resolved
   source is one, when the copy chains are acyclic. *)
Theorem assign_elim_pin_no_eliminated_reads:
  WF (\y x. FLOOKUP (assign_elim_copy fn) x = SOME (Var y)) ==>
  (!v w. FLOOKUP (assign_elim_copies fn) v = SOME (Var w) ==>
         w NOTIN FDOM (assign_elim_copies fn)) /\
  (!inst w. MEM inst (fn_insts (assign_elim_pin_function fn)) /\
            MEM (Var w) inst.inst_operands ==>
            w NOTIN FDOM (assign_elim_copies fn))
Proof
  cheat
QED
