Theory functionInlinerSiteReachParamOperands
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachCallOrigin
  functionInlinerSiteRel functionInlinerSiteGuard functionInlinerContract
  frameRelocationCleanOperands frameRelocationOpaque allocaFrontierBound
  o1PassContract unitShapeDefs venomOperandProps venomState stackPlanTypes
  contextCodegenRel ptrDiscipline finite_map pred_set list

Theorem inl_reach_call_arg_clean:
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C (cf::stk) PG G tn fn i s /\
  MEM cf.cf_fn (reachable_ctx C).ctx_functions /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_inst.inst_opcode = INVOKE /\
  cf.cf_inst.inst_operands = Label nm::ops /\ MEM a ops ==>
  ~is_label_operand a /\ (!u. a = Var u ==> ~retpc_var cf.cf_fn u) /\
  op_taint (entry_taint with t_var := cf.cf_tvar) a = {}
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM cf.cf_inst (fn_insts cf.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM a cf.cf_inst.inst_operands` by simp[] >>
  `inliner_shape_ok C /\ ?P. fn_ptr_ok P cf.cf_fn` by
    (`MEM cf.cf_fn C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
     qpat_x_assum `inliner_guarded_site_inv _ _ _ _` mp_tac >>
     simp[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `o1_fn_shape (reachable_ctx C) cf.cf_fn /\ label_positions_ok cf.cf_inst` by
    (qpat_x_assum `inliner_shape_ok C` mp_tac >>
     simp[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
     disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
     qpat_x_assum `!fn. _ ==> canonical_param_prefix fn /\ _`
       (qspec_then `cf.cf_fn` mp_tac) >> simp[] >> metis_tac[]) >>
  conj_tac >- (qpat_x_assum `label_positions_ok cf.cf_inst` mp_tac >>
               simp[label_positions_ok_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >>
               `MEM (Var u) cf.cf_inst.inst_operands` by (fs[] >> metis_tac[]) >>
               drule_all disciplined_retpc_operand_use >> simp[]) >>
  `?tn0. guarded_frame_reachable vs C stk cf.cf_params cf.cf_prov tn0
             cf.cf_fn cf.cf_inst cf.cf_state /\ tn0.t_var = cf.cf_tvar` by
    (drule inl_reach_guarded_saved_calls >>
     disch_then (qspecl_then [`[]`,`cf`,`stk`] mp_tac) >> simp[]) >>
  `taint_ok cf.cf_fn tn0 cf.cf_inst cf.cf_state` by
    (qpat_x_assum `inliner_guarded_access lo C vs` mp_tac >>
     simp[inliner_guarded_access_def] >> metis_tac[]) >>
  `op_taint tn0 a = {}` by
    (irule (INST_TYPE [``:α`` |-> ``:ir_function``] taint_ok_operand_exclusion) >>
     qexistsl_tac [`cf.cf_fn`,`cf.cf_inst`,`cf.cf_state`] >> simp[]) >>
  qpat_x_assum `op_taint tn0 a = {}` mp_tac >>
  Cases_on `a` >> simp[op_taint_def]
QED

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
  Cases_on `a` >> simp[is_label_operand_def, eval_operand_def, op_prov_def, op_taint_def]
  >- simp[inl_value_agree_def, inl_reach_prov_def, word_agree_except_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `lookup_var u f.if_state = SOME x` >>
  `u IN FDOM f.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF, AllCaseEqs()] >>
  fs[inl_vars_agree_def, inl_reach_frame_ghost_def] >>
  qpat_x_assum `!v x. _ ==> _` (qspecl_then [`u`,`x`] mp_tac) >>
  simp[op_taint_def] >>
  qpat_x_assum `!v. v IN _ ==> _` (qspec_then `u` mp_tac) >>
  simp[op_taint_def] >> metis_tac[SUBSET_EMPTY]
QED
