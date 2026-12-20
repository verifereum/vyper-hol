Theory symFrameControl
Ancestors
  symControlTerminalSafetyOwn codegenSymRel asmSymSem

Definition control_reorder_place_def:
  control_reorder_place dfg pending op f ps =
    (case stack_get_unfixed_depth op f (LENGTH pending) ps.ps_stack of
       NONE => ([],ps)
     | SOME d => if d = f then ([],ps)
       else if f < LENGTH ps.ps_stack /\ operand_equiv dfg op (stack_peek f ps.ps_stack)
       then ([],ps with ps_stack := stack_poke f op
         (stack_poke d (stack_peek f ps.ps_stack) ps.ps_stack))
       else (case do_swap d ps of (ops1,ps1) =>
         case do_swap f ps1 of (ops2,ps2) => (ops1 ++ ops2,ps2)))
End

Theorem sym_steps_terminal_extend_mode[local] =
  PURE_REWRITE_RULE [codegenSymO2ModeTheory.sym_steps_mode_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`]
      symControlTerminalSafetyOwnTheory.sym_steps_terminal_extend_mode_at)

Theorem sym_steps_terminal_extend:
  sym_terminal (sym_steps p env n ss) ==>
  sym_steps p env (n + k) ss = sym_steps p env n ss
Proof
  ACCEPT_TAC (SRULE [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `F`]
      sym_steps_terminal_extend_mode))
QED
