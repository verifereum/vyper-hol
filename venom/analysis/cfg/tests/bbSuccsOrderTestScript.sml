Theory bbSuccsOrderTest
Ancestors venomInst

Theorem bb_succs_djmp_repeated_label_order:
  bb_succs
    <| bb_label := "x";
       bb_instructions :=
         [mk_inst 1 DJMP [Var "i"; Label "a"; Label "b"; Label "a"] []] |>
  = ["a"; "b"]
Proof
  EVAL_TAC
QED
