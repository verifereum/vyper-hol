(* Scratch: the boolean chain's result variable is written, never read,
   until the chain's exit block starts.  Statement only. *)
Theory boolChainResultScratch
Ancestors
  loweringShapeProps loweringShapeDefs exprLowering compileEnv venomInst

Theorem bool_chain_result_not_operand:
  !cenv is_and n args st result st1 exit_lbl st2 u st3.
    cenv_shape_mode_ok (K T) F st cenv /\ shape_state st /\
    fresh_var st = (result,st1) /\
    fresh_label "bool_exit" st1 = (exit_lbl,st2) /\
    compile_bool_chain_ops compile_expr cenv is_and result exit_lbl
      (bool_chain_operands is_and (n - 1) (HD args)) st2 = (u,st3) ==>
    EVERY (\i. ~MEM (Var result) i.inst_operands) (added_insts st1 st3)
Proof
  cheat (* statement only *)
QED
