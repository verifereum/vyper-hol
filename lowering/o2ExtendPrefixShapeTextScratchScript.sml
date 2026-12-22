Theory o2ExtendPrefixShapeTextScratch
Ancestors
  loweringShapeProps loweringShapeDefs stmtLowering exprLowering
  compileEnv emitHelper vyperAST list

Theorem compile_extend_prefix_shape_mode:
  shape_state first /\ cenv_shape_mode_ok (K T) F first ce /\
  compile_target_reference compile_expr ce bt first =
    (((dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),after_target) /\
  lowered_value_type ce e = ArrayT sty dims /\
  compile_expr ce (expr_type e) e after_target = (src_vv,after_source) /\
  (if target_argument_overlap ce.ce_modules bt e then
     compile_recheck_target ce ancestors else comp_return ()) after_source = ((),es) /\
  compile_extend_array ce dst loc elem cap sty src_vv es = ((),last) ==>
  shape_mode_extends (K T) F internal compiler_label first es /\ shape_state es /\
  cenv_shape_mode_ok (K T) F es ce /\
  plain_operand (K T) es dst /\ value_shape_ok (K T) es src_vv
Proof
  cheat
QED

fun print_statement_inventory (name, tm) =
  let
    fun print_free v = print ("  " ^ term_to_string v ^ " : " ^
      type_to_string (type_of v) ^ "\n")
    fun print_const c =
      let val {Thy, Name, Ty} = dest_thy_const c
      in print ("  " ^ Thy ^ "$" ^ Name ^ " : " ^ type_to_string Ty ^ "\n") end
  in
    print ("RESTORE TEXT " ^ name ^ "\nFree variables\n");
    List.app print_free (free_vars tm);
    print "Resolved constants\n";
    List.app print_const (Lib.op_mk_set aconv (find_terms is_const tm));
    print ("END RESTORE TEXT " ^ name ^ "\n")
  end;

val _ = print_statement_inventory ("compile_extend_prefix_shape_mode", concl compile_extend_prefix_shape_mode);
