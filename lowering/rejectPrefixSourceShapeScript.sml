(* Shapes of defaults and compile environments that precede runtime body entry. *)
Theory rejectPrefixSourceShape
Ancestors
  compileVyper vyperCompiler compileEnv moduleLowering loweringShapeDefs constSubst loweringShapeSource runtimePeakMemoryArity
  groupedEntryPackage loweringShapeProps loweringShapeRules vyperTypeContract vyperTypeContractContext
  vyperTypeSystem vyperAST constSubstCorrect runtimeConstantSubstitutionProps publicGetterProps
  ctorCallFreeRules ctorCallFreeExpr whitelistCheckerConsts
  loweringGroupedOpcodes loweringRuntimeOpcodes venomInst
  supportedExprTraverse supportedStmtTraverse list rich_list pair option alist

val _ = Parse.hide "tops";
val _ = Parse.hide "body";

Theorem checked_group_dispatch_shape:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  groups = MAP (package_external_group tops target trans nkeys) (FST (classify_functions tops)) /\
  jump_label_ok fallback /\ ~label_sfx "dispatch" fallback /\ shape_state sa /\
  compile_group_dispatch_linear groups fallback sa = (jobs,sb) ==>
  shape_state sb
Proof
  strip_tac >>
  `runtime_bodies_shape_mode_ok F tops` by
    metis_tac[check_contract_runtime_bodies_shape_ok_mode, dynamic_raw_shape_free_program] >>
  `EVERY (external_group_shape_mode_ok F) groups` by
    (simp[EVERY_MEM] >> qpat_assum `groups = _` SUBST1_TAC >>
     simp[MEM_MAP] >> metis_tac[package_external_group_shape_ok_mode]) >>
  mp_tac (Q.SPECL [`groups`, `fallback`]
    (Q.INST [`static` |-> `F`, `VP` |-> `combin$K T`]
      compile_group_dispatch_linear_shape_mode)) >>
  asm_simp_tac bool_ss [shape_mode_step_def, shape_fresh_names_unrestricted] >>
  disch_then (qspecl_then [`sa`, `jobs`, `sb`] mp_tac) >> gvs[]
QED
