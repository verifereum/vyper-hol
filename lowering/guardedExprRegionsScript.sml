Theory guardedExprRegions
Ancestors
  guardedLoweringRegions exprValueFirstRepeat loweringCopyLoopRegions
  externalEntryShape loweringCallBudgetHistory exprLowering builtinSystem
  compileEnv emitHelper fragExec venomInst list pair

Triviality guarded_return[simp]:
  guarded_lowering_region_action (comp_return x)
Proof
  irule lowering_copy_region_action_guarded >>
  simp[comp_return_def, cs_extends_refl]
QED

Theorem unwrap_value_guarded_region_action[simp]:
  guarded_lowering_region_action (unwrap_value ce vv)
Proof
  irule lowering_copy_region_action_guarded >>
  simp[unwrap_value_labels]
QED

Theorem lower_value_guarded_region_action:
  guarded_lowering_region_action (cfn ce ty e) ==>
  guarded_lowering_region_action (lower_value cfn ce ty e)
Proof
  simp[lower_value_def] >> strip_tac >>
  irule guarded_lowering_region_action_bind >> simp[]
QED

Theorem compile_multi_exprs_guarded_region_action:
  (!e. MEM e es ==> guarded_lowering_region_action (cfn ce (expr_type e) e)) ==>
  guarded_lowering_region_action (compile_multi_exprs cfn ce es)
Proof
  Induct_on `es` >> simp[compile_multi_exprs_def, LET_THM] >> rpt strip_tac >>
  irule guarded_lowering_region_action_bind >> simp[lower_value_guarded_region_action] >>
  gen_tac >> irule guarded_lowering_region_action_bind >> simp[]
QED

Theorem compile_multi_vvs_guarded_region_action:
  (!e. MEM e es ==> guarded_lowering_region_action (cfn ce (expr_type e) e)) ==>
  guarded_lowering_region_action (compile_multi_vvs cfn ce es)
Proof
  Induct_on `es` >> simp[compile_multi_vvs_def] >> rpt strip_tac >>
  irule guarded_lowering_region_action_bind >> simp[] >>
  gen_tac >> irule guarded_lowering_region_action_bind >> simp[]
QED

Theorem selfdestruct_guarded_region_action:
  guarded_lowering_region_action (compile_selfdestruct to_op)
Proof
  `compile_selfdestruct to_op = emit_inst SELFDESTRUCT [to_op] []` by
    simp[compile_selfdestruct_def, emit_void_def, emit_inst_def] >>
  simp[] >> irule guarded_lowering_region_action_emit_inst >>
  simp[extend_window_targets_def, mk_inst_def]
QED

Theorem selfdestruct_call_guarded_region_action:
  (!e. MEM e args ==> guarded_lowering_region_action (cfn ce (BaseT AddressT) e)) ==>
  guarded_lowering_region_action (compile_call cfn ce rt ty SelfDestructTarget args de)
Proof
  strip_tac >>
  Cases_on `?to_e. args = [to_e]`
  >- (gvs[] >>
      `compile_call cfn ce rt ty SelfDestructTarget [to_e] de =
       comp_bind (lower_value cfn ce (BaseT AddressT) to_e)
         (\addr. comp_ignore_bind (compile_selfdestruct addr)
            (comp_return (StackValue rt (Lit 0w))))` by
        (simp[FUN_EQ_THM, compile_call_def, comp_bind_def, comp_ignore_bind_def,
              comp_return_def] >> rpt (pairarg_tac >> simp[])) >>
      simp[] >> irule guarded_lowering_region_action_bind >>
      simp[lower_value_guarded_region_action] >> gen_tac >>
      irule guarded_lowering_region_action_ignore_bind >> simp[selfdestruct_guarded_region_action]) >>
  `compile_call cfn ce rt ty SelfDestructTarget args de =
     comp_ignore_bind (emit_inst INVALID [] []) (comp_return (StackValue rt (Lit 0w)))` by
    (Cases_on `args` >> fs[]
     >- (simp[FUN_EQ_THM, compile_call_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
         rpt (pairarg_tac >> simp[])) >>
     rename1 `compile_call _ _ _ _ SelfDestructTarget (_::rest) _ = _` >>
     Cases_on `rest` >> gvs[] >>
     simp[FUN_EQ_THM, compile_call_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> simp[])) >>
  simp[] >> irule guarded_lowering_region_action_ignore_bind >> simp[] >>
  irule guarded_lowering_region_action_emit_inst >> simp[extend_window_targets_def, mk_inst_def]
QED
