Theory functionInlinerSiteReachParamOperands
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachCallOrigin
  functionInlinerSiteRun
  functionInlinerSiteRel functionInlinerSiteGuard functionInlinerContract
  frameRelocationCleanOperands frameRelocationOpaque allocaFrontierBound
  o1PassContract unitShapeDefs venomOperandProps venomState stackPlanTypes
  contextCodegenRel ptrDiscipline finite_map pred_set list

Theorem inl_reach_param_operand:
  inl_vars_agree sites dyn f t /\ inl_reach_frame_ghost sites dyn f tG tt.t_var /\
  f.if_var = I /\ ~is_label_operand a /\ (!u. a = Var u ==> ~retpc_var f.if_fn u) /\
  eval_operand a f.if_state = SOME x /\
  op_taint (entry_taint with t_var := f.if_tvar) a = {} ==>
  ?y. eval_operand a t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
      inl_reach_prov sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) (op_prov tG a) /\
      op_taint tt a = {}
Proof
  strip_tac >> drule_all inl_call_argument_value >> strip_tac >>
  qexists_tac `y` >> asm_rewrite_tac[] >>
  Cases_on `a` >> gvs[is_label_operand_def, eval_operand_def, op_prov_def, op_taint_def]
  >- simp[inl_reach_prov_def] >>
  rename1 `lookup_var u f.if_state = SOME x` >>
  `u IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF, AllCaseEqs()] >>
  qhdtm_x_assum `inl_reach_frame_ghost` (mp_tac o REWRITE_RULE[inl_reach_frame_ghost_def]) >>
  disch_then (qspec_then `u` mp_tac) >> simp[op_taint_def] >> metis_tac[SUBSET_EMPTY]
QED
