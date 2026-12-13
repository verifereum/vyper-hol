Theory o2RemoveUnusedDropStack
Ancestors
  o2RemoveUnusedDropRelation o1LowerDloadStackFrontier o1LowerDloadJointRelation
  o1LowerDloadOccurrence o1LowerDloadEnvironment o1LowerDloadShared
  o1LowerDloadRelocationKernel o1LowerDloadMapEvolution o1LowerDloadJointRestore
  o1LowerDloadOpaque irSupply ptrDiscipline contextCodegenRel venomState venomExecSemantics venomExecProofs
  lowerDloadReturnBoundary o1LowerDloadJointPop concretizeLayoutCallEntryAnnotations
  venomInst list sorting finite_map pred_set

Theorem drop_call_frontiers:
  lo <= t.vs_alloca_next /\ t.vs_alloca_next <= s.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t::ts) /\
  setup_callee callee args s = SOME cs /\ setup_callee callee' args' t = SOME ct /\
  enters_block callee cs s1 /\ enters_block callee' ct t1 ==>
  lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::t::ts) /\
  s1.vs_alloca_next = s.vs_alloca_next /\ t1.vs_alloca_next = t.vs_alloca_next
Proof
  strip_tac >>
  imp_res_tac ld_setup_callee_frontier >>
  imp_res_tac ld_enters_block_frontier >>
  Cases_on `ts` >> fs[SORTED_DEF]
QED

Theorem drop_return_frontiers:
  lo <= t.vs_alloca_next /\ t.vs_alloca_next <= s.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (ct::t::ts) /\
  bind_outputs outs vals (adopt_return_fmp ret (merge_callee_state s s_end)) = SOME s1 /\
  bind_outputs outs vals' (adopt_return_fmp ret' (merge_callee_state t t_end)) = SOME t1 ==>
  lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts) /\
  s1.vs_alloca_next = s.vs_alloca_next /\ t1.vs_alloca_next = t.vs_alloca_next
Proof
  strip_tac >> imp_res_tac ld_return_frontier >> Cases_on `ts` >> fs[SORTED_DEF]
QED

Theorem drop_call_boundary:
  drop_boundary vs C C' lo D stk PG G tn caller callinst s t n a U B HP H sites ts /\
  active_inst caller callinst s /\ callinst.inst_opcode = INVOKE /\
  decode_invoke callinst = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME callee /\
  lookup_function callee.fn_name C'.ctx_functions = SOME target /\
  unused_alloca_drop callee target /\
  eval_operands ops s = SOME args /\ eval_operands ops t = SOME args' /\
  LENGTH args = LENGTH ops /\ LENGTH args' = LENGTH args /\
  (!k. k < LENGTH ops ==> ld_value_agree sites (op_prov H (EL k ops)) {}
    (EL k args) (EL k args')) /\
  setup_callee callee args s = SOME cs /\ setup_callee target args' t = SOME ct /\
  enters_block callee cs s1 /\ enters_block target ct t1 /\
  drop_control callee target s1 t1 /\ active_inst callee inst s1 ==>
  drop_boundary vs C C' lo D
    (<|cf_fn := caller; cf_inst := callinst; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
    (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee inst s1 t1
    (SUC n) n (<|of_owner := a; of_prov := H; of_params := HP |> :: U)
    B (MAP (op_prov H) ops) FEMPTY sites (t::ts)
Proof
  strip_tac >>
  `s1 = cs /\ t1 = ct` by metis_tac[layout_setup_enters_block_identity] >>
  qpat_x_assum `drop_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `~MEM n (a::MAP (\u. u.of_owner) U)` by
    (fs[occurrence_annotation_ok_def, EVERY_MEM] >>
     strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> simp[]) >>
  `!aid. FLOOKUP sites (n,aid) = NONE` by
    (fs[ld_joint_core_def, ld_joint_geometry_def, FLOOKUP_DEF] >>
     qx_gen_tac `aid` >>
     qpat_x_assum `!id. id IN FDOM sites ==> _` (qspec_then `(n,aid)` mp_tac) >> simp[]) >>
  `lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
    SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::t::ts) /\
    s1.vs_alloca_next = s.vs_alloca_next /\ t1.vs_alloca_next = t.vs_alloca_next` by
    (irule drop_call_frontiers >> fs[drop_frame_def] >> metis_tac[]) >>
  gvs[drop_boundary_def] >> rpt conj_tac
  >- (irule occ_frame_reachable_call >> metis_tac[])
  >- (drule_all (INST_TYPE [alpha |-> ``:string``] occurrence_annotation_call) >>
      disch_then (qspecl_then [`tn.t_var`, `ops`, `caller`, `callinst`] mp_tac) >> simp[])
  >- (fs[drop_frame_def, ld_joint_allocas_def] >>
      gvs[setup_callee_def, ld_params_agree_def, EL_MAP])
  >- (fs[ld_joint_core_def] >>
      gvs[setup_callee_def, ld_env_agree_def, occurrence_env_ok_def,
          ld_joint_geometry_def, ld_joint_local_fields_def, ld_shared_agree_def] >>
      metis_tac[])
  >> simp[drop_saved_def] >>
  fs[ld_joint_core_def, ld_env_agree_def, op_taint_def]
QED

Theorem drop_return_effects:
  lo <= t.vs_alloca_next /\ t.vs_alloca_next <= s.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (callee'::t::ts) /\
  ld_memory_agree sites lo tn.t_mem callee.vs_memory callee'.vs_memory /\
  ld_dyn_agree fl tn.t_mem callee.vs_memory callee'.vs_memory /\
  ld_shared_agree D A tn callee callee' /\
  bind_outputs outs vals (adopt_return_fmp ret (merge_callee_state s callee)) = SOME s1 /\
  bind_outputs outs vals' (adopt_return_fmp ret' (merge_callee_state t callee')) = SOME t1 ==>
  ld_memory_agree (DRESTRICT sites {id | FST id <> owner}) lo tn.t_mem s1.vs_memory t1.vs_memory /\
  ld_dyn_agree fl tn.t_mem s1.vs_memory t1.vs_memory /\ ld_shared_agree D A tn s1 t1 /\
  s1.vs_allocas = s.vs_allocas /\ t1.vs_allocas = t.vs_allocas /\
  lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts)
Proof
  strip_tac >>
  drule_all drop_return_frontiers >> strip_tac >>
  `s1 = (adopt_return_fmp ret (merge_callee_state s callee)) with vs_vars := s1.vs_vars /\
   t1 = (adopt_return_fmp ret' (merge_callee_state t callee')) with vs_vars := t1.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  drule ld_memory_agree_restrict >>
  disch_then (qspec_then `{id | FST id <> owner}` assume_tac) >>
  qpat_assum `s1 = (_ with vs_vars := _)` (fn th => once_rewrite_tac [th]) >>
  qpat_assum `t1 = (_ with vs_vars := _)` (fn th => once_rewrite_tac [th]) >>
  Cases_on `ret.iret_adopt_fmp` >> Cases_on `ret'.iret_adopt_fmp` >>
  fs[adopt_return_fmp_def, merge_callee_state_def, ld_shared_agree_def] >>
  Cases_on `ts` >> fs[SORTED_DEF]
QED

Theorem drop_ret_step:
  ld_joint_core fl lo D owners B H G sites target tn s t /\ inst.inst_opcode = RET /\
  (!op v. MEM op inst.inst_operands /\ op = Var v ==> MEM v (fn_ir_vars target)) /\
  (!op v. MEM op (FRONT inst.inst_operands) /\ op = Var v ==>
     MEM v (fn_ir_vars target) /\ ~retpc_var target v) /\
  (!op. MEM op (FRONT inst.inst_operands) ==> op_prov H op = NONE /\ op_taint tn op = {}) /\
  step_inst fuel C inst s = IntRet ir s1 ==>
  ?jr. step_inst fuel C' inst t = IntRet jr t /\ jr.iret_values = ir.iret_values /\
       ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\ s1 = s
Proof
  simp[step_inst_non_invoke] >> strip_tac >>
  fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  irule ret_front_transfer >>
  rpt conj_tac
  >- (rpt strip_tac >> irule ld_env_operand_clean >> metis_tac[])
  >- (rpt strip_tac >> irule ld_env_operand_defined >> metis_tac[])
  >> (
    `inst.inst_opcode <> INVOKE` by (asm_rewrite_tac[] >> simp[]) >>
    imp_res_tac step_inst_non_invoke >> fs[])
QED

Theorem drop_ret_across_caller:
  ld_joint_core fl lo D (owner::owners) B H G sites target tn s t /\
  inst.inst_opcode = RET /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars target)) /\
  (!v. MEM (Var v) (FRONT inst.inst_operands) ==>
    MEM v (fn_ir_vars target) /\ ~retpc_var target v) /\
  (!op. MEM op (FRONT inst.inst_operands) ==> op_prov H op = NONE /\ op_taint tn op = {}) /\
  step_inst fuel C inst s = IntRet ir s_end /\
  bind_outputs outs ir.iret_values (adopt_return_fmp ir (merge_callee_state caller s_end)) = SOME s1 /\
  lo <= caller'.vs_alloca_next /\ caller'.vs_alloca_next < caller.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t::caller'::ts) ==>
  ?jr t1. step_inst fuel C' inst t = IntRet jr t /\
    jr.iret_values = ir.iret_values /\
    bind_outputs outs jr.iret_values (adopt_return_fmp jr (merge_callee_state caller' t)) = SOME t1 /\
    t1.vs_alloca_next < s1.vs_alloca_next /\
    SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts) /\
    ld_joint_geometry (DRESTRICT sites {id | FST id <> owner})
      (FEMPTY : (num # num) |-> (num # num)) lo owners /\
    ld_memory_agree (DRESTRICT sites {id | FST id <> owner}) lo tn.t_mem s1.vs_memory t1.vs_memory /\
    ld_dyn_agree fl tn.t_mem s1.vs_memory t1.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s1 t1
Proof
  strip_tac >>
  `?jr. step_inst fuel C' inst t = IntRet jr t /\ jr.iret_values = ir.iret_values /\
        ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\ s_end = s` by
    (irule (Q.INST [`C'` |-> `C'`, `C` |-> `C`, `inst` |-> `inst`,
       `fuel` |-> `fuel`] drop_ret_step) >> metis_tac[]) >>
  `?t1. bind_outputs outs ir.iret_values
        (adopt_return_fmp jr (merge_callee_state caller' t)) = SOME t1` by
    metis_tac[ld_bind_outputs_target_exists] >>
  qexistsl_tac [`jr`,`t1`] >> simp[] >>
  `caller'.vs_alloca_next <= caller.vs_alloca_next` by decide_tac >>
  fs[ld_joint_core_def] >>
  `ld_joint_geometry (DRESTRICT sites {id | FST id <> owner})
      (FEMPTY : (num # num) |-> (num # num)) lo owners` by
    (drule ld_joint_geometry_drop_owner >> simp[]) >>
  `s1.vs_alloca_next = caller.vs_alloca_next /\ t1.vs_alloca_next = caller'.vs_alloca_next` by
    metis_tac[ld_return_frontier] >>
  `SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t::caller'::ts)` by simp[] >>
  `ld_memory_agree (DRESTRICT sites {id | FST id <> owner}) lo tn.t_mem s1.vs_memory t1.vs_memory /\
    ld_dyn_agree fl tn.t_mem s1.vs_memory t1.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s1 t1 /\
    SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts)` by
    (drule_all (Q.INST [`owner` |-> `owner`, `callee` |-> `s`,
       `callee'` |-> `t`, `s` |-> `caller`, `t` |-> `caller'`] drop_return_effects) >> simp[]) >>
  simp[]
QED
