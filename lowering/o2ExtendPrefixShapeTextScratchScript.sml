Theory o2ExtendPrefixShapeTextScratch
Ancestors
  loweringShapeProps loweringShapeDefs stmtLowering exprLowering
  compileEnv emitHelper vyperAST list loweringShapeRules supportedTraverseFalse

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
  strip_tac >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  `shape_mode_extends (K T) F internal compiler_label first after_target /\
   shape_state after_target /\ plain_operand (K T) after_target dst /\
   EVERY (plain_operand (K T) after_target)
     (FLAT (MAP (\(base,idx,_). [base;idx]) ancestors))` by
    (mp_tac (Q.SPECL [`bt`,`ce`] (Q.INST [`VP` |-> `K T`, `static` |-> `F`,
       `cfn` |-> `compile_expr`] compile_target_reference_cfn_shape_mode)) >>
     simp[cj 1 compile_expr_shape_mode, supported_exists_false] >>
     simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`first`,
       `((dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors)`,
       `after_target`] mp_tac) >> simp[]) >>
  `cenv_shape_mode_ok (K T) F after_target ce` by
    metis_tac[SIMP_RULE bool_ss [shape_mode_stable_def] cenv_shape_ok_stable_mode] >>
  `shape_mode_extends (K T) F internal compiler_label after_target after_source /\
   shape_state after_source /\ value_shape_ok (K T) after_source src_vv` by
    (mp_tac (Q.SPECL [`ce`,`expr_type e`,`e`,`internal`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_expr_shape_mode))) >>
     simp[supported_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`after_target`,`src_vv`,`after_source`] mp_tac) >> simp[]) >>
  `cenv_shape_mode_ok (K T) F after_source ce /\ plain_operand (K T) after_source dst /\
   EVERY (plain_operand (K T) after_source)
     (FLAT (MAP (\(base,idx,_). [base;idx]) ancestors))` by
    metis_tac[plain_operand_mono_mode,
      SIMP_RULE bool_ss [shape_mode_stable_def] cenv_shape_ok_stable_mode,
      SIMP_RULE bool_ss [shape_mode_stable_def] shape_stable_plain_operands_mode] >>
  `shape_mode_extends (K T) F internal compiler_label after_source es /\ shape_state es` by
    (Cases_on `target_argument_overlap ce.ce_modules bt e` >> fs[comp_return_def]
     >- (mp_tac (Q.SPEC `ancestors` (Q.INST [`VP` |-> `K T`, `static` |-> `F`,
         `cenv` |-> `ce`, `R` |-> `\st:compile_state. T`] compile_recheck_target_shape_mode)) >>
         simp[shape_mode_stable_def] >> simp_tac bool_ss [shape_mode_step_def] >>
         disch_then (qspecl_then [`after_source`,`()`,`es`] mp_tac) >> simp[]) >>
     gvs[shape_extends_refl_mode]) >>
  conj_tac >- metis_tac[shape_extends_trans_mode] >> simp[] >>
  metis_tac[plain_operand_mono_mode,
    SIMP_RULE bool_ss [shape_mode_stable_def] cenv_shape_ok_stable_mode,
    SIMP_RULE bool_ss [shape_mode_stable_def] value_shape_ok_stable_mode]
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
