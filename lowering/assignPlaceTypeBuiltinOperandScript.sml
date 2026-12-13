Theory assignPlaceTypeBuiltinOperand
Ancestors
  abiArgsCompilerImage exprLowering context

Theorem assign_place_type_builtin_pointer_not_label:
  (!x st. tb = Convert /\
    lower_value f cenv (expr_type (HD args)) (HD args) sa = (x,st) ==>
    !l. x <> Label l) /\
  compile_type_builtin_dispatch_body f cenv vt ty tb ret_ty args sa =
    (LocatedValue rt p,sb) ==> !l. p.ptr_operand <> Label l
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `vv_operand (LocatedValue rt p) = Label l` by simp[vv_operand_def] >>
  drule_all abiArgsCompilerImageTheory.abi_image_type_builtin_label >>
  metis_tac[]
QED
