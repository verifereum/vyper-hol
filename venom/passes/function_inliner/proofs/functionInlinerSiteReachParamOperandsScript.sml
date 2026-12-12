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
  inl_reach_zero_offsets f tG t /\ f.if_var = I /\ ~is_label_operand a /\ (!u. a = Var u ==> ~retpc_var f.if_fn u) /\
  eval_operand a f.if_state = SOME x /\
  op_taint (entry_taint with t_var := f.if_tvar) a = {} ==>
  ?y. eval_operand a t = SOME y /\
      inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
      inl_reach_prov sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) (op_prov tG a) /\
      (!b c. op_prov f.if_occ a = NONE /\ op_prov f.if_prov a = SOME (b,0) /\
             op_prov tG a = SOME (c,0) ==> x - n2w b = y - n2w c) /\
      op_taint tt a = {}
Proof
  Cases_on `a` >> simp[is_label_operand_def, eval_operand_def, op_prov_def, op_taint_def]
  >- simp[inl_value_agree_bounded_def, inl_value_agree_def, inl_reach_prov_def,
          word_agree_except_def] >>
  strip_tac >>
  rename1 `lookup_var u f.if_state = SOME x` >>
  `u IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
  qpat_assum `inl_vars_agree _ _ _ _` (mp_tac o REWRITE_RULE[inl_vars_agree_def]) >>
  disch_then (qspecl_then [`u`,`x`] mp_tac) >> simp[op_taint_def] >>
  strip_tac >> qexists_tac `y` >> simp[] >>
  qpat_assum `inl_reach_frame_ghost _ _ _ _ _`
    (mp_tac o REWRITE_RULE[inl_reach_frame_ghost_def]) >>
  disch_then (qspec_then `u` mp_tac) >> simp[op_taint_def, SUBSET_EMPTY] >>
  strip_tac >> simp[] >>
  rpt gen_tac >> strip_tac >>
  fs[inl_reach_zero_offsets_def] >>
  qpat_assum `!v b0 b1 x. _ ==> _`
    (qspecl_then [`u`,`b`,`c`,`x`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> gvs[]
QED
