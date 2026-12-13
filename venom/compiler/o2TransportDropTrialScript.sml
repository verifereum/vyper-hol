Theory o2TransportDropTrial
Ancestors
  o2FramePullbackTrial o2RemoveUnusedDropStack o2RemoveUnusedDropRelation o2RemoveUnusedDropAlloca
  o1LowerDloadJointRestore o1LowerDloadRestore
  o1LowerDloadOccurrence o1LowerDloadJointPop o1LowerDloadEnvironment o1LowerDloadStackFrontier
  o1LowerDloadJointRelation o1LowerDloadOpaque o1LowerDloadShared o1LowerDloadRelocationKernel
  ptrDiscipline venomExecSemantics venomState venomInst finite_map list pred_set sorting

Definition drop_trial_pair_def:
  drop_trial_pair vs C C' lo D stk PG G tn func inst s
      stk' PG' G' tn' target j t <=>
    func.fn_name = target.fn_name /\ inst = j /\ active_inst target j t /\
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk')
End

Theorem trial_drop_return_history:
  drop_boundary vs C C' lo D (f::stk) PG G tn func ri s t
    n a (u::U) B HP H sites (saved::ts) /\
  frame_reachable_while Q vs C (f::stk) PG G tn func ri s /\
  Q G tn func ri s /\ active_inst func ri s /\
  step_inst fuel C ri s = IntRet ret s_end /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s1 /\
  active_inst f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  frame_reachable_while Q vs C stk f.cf_params
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
    f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  occ_frame_reachable vs C stk f.cf_params
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
    f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
    n u.of_owner U (DRESTRICT B {id | FST id <> a}) u.of_params
    (DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs))) /\
  occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U
    (DRESTRICT B {id | FST id <> a}) u.of_params
    (DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs)))
    stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
Proof
  strip_tac >> fs[drop_boundary_def] >> rpt conj_tac
  >- (irule frame_reachable_while_ret >> simp[] >> metis_tac[])
  >- (irule occ_frame_reachable_ret >> simp[] >> metis_tac[]) >>
  irule (INST_TYPE [alpha |-> ``:string``] occurrence_annotation_return) >>
  conj_tac >- (qexistsl_tac [`ret`, `s_end`, `ret.iret_values`] >> simp[]) >>
  qexistsl_tac [`G`, `H`, `HP`, `PG`, `s`] >> simp[]
QED

Theorem trial_drop_return_frontiers:
  drop_boundary vs C C' lo D (f::stk) PG G tn func ri s t
    n a (u::U) B HP H sites (saved::ts) /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s1 /\
  bind_outputs f.cf_inst.inst_outputs ret'.iret_values
    (adopt_return_fmp ret' (merge_callee_state saved t_end)) = SOME t1 ==>
  lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts)
Proof
  strip_tac >>
  fs[drop_boundary_def, drop_saved_def] >>
  fs[drop_frame_def] >>
  `s1.vs_alloca_next = f.cf_state.vs_alloca_next` by metis_tac[ld_return_frontier] >>
  `t1.vs_alloca_next = saved.vs_alloca_next` by metis_tac[ld_return_frontier] >>
  Cases_on `ts` >> fs[SORTED_DEF]
QED

Triviality drop_frame_restrict:
  drop_frame sites lo owner func target HP s t /\ owner <> a /\
  (!id. MEM (SOME id) HP ==> FST id <> a) ==>
  drop_frame (DRESTRICT sites {id | FST id <> a}) lo owner func target HP s t
Proof
  strip_tac >>
  `ld_params_agree (DRESTRICT sites {id | FST id <> a}) HP s t` by
    (irule ld_params_agree_restrict >> fs[drop_frame_def]) >>
  fs[drop_frame_def, ld_joint_allocas_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem trial_drop_saved_pop:
  !U stk ts.
    drop_saved C' sites lo U stk ts /\ occurrence_saved_ok fl B U stk /\
    ~MEM a (MAP (\u. u.of_owner) U) ==>
    drop_saved C' (DRESTRICT sites {id | FST id <> a}) lo U stk ts
Proof
  Induct_on `U` >> simp[drop_saved_def, occurrence_saved_ok_def] >>
  rpt strip_tac >> gvs[occurrence_env_ok_def] >>
  simp[drop_saved_def] >> rpt conj_tac
  >- (irule drop_frame_restrict >> simp[] >> rpt strip_tac >>
      fs[LIST_REL_EL_EQN] >>
      qpat_x_assum `MEM (SOME id) _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      qpat_x_assum `!n. n < LENGTH _ ==> occurrence_param_ok _ _ _ _ _`
        (qspec_then `n` (fn th => qpat_assum `n < LENGTH _` (assume_tac o MATCH_MP th))) >>
      qpat_x_assum `SOME id = EL n _` (assume_tac o SYM) >>
      gvs[occurrence_param_ok_def])
  >- (irule ld_env_agree_restrict >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem trial_drop_return_effects:
  drop_boundary vs C C' lo D (f::stk) PG G tn func ri s t
    n a (u::U) B HP H sites (saved::ts) /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s)) = SOME s1 /\
  bind_outputs f.cf_inst.inst_outputs ret'.iret_values
    (adopt_return_fmp ret' (merge_callee_state saved t)) = SOME t1 ==>
  ld_memory_agree (DRESTRICT sites {id | FST id <> a}) lo tn.t_mem
    s1.vs_memory t1.vs_memory /\
  ld_dyn_agree (dyn_floor C vs) tn.t_mem s1.vs_memory t1.vs_memory /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s1 t1 /\
  s1.vs_allocas = f.cf_state.vs_allocas /\ t1.vs_allocas = saved.vs_allocas /\
  drop_saved C' (DRESTRICT sites {id | FST id <> a}) lo U stk ts /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts)
Proof
  strip_tac >>
  fs[drop_boundary_def, drop_saved_def, drop_frame_def, ld_joint_core_def] >>
  `drop_saved C' (DRESTRICT sites {id | FST id <> a}) lo U stk ts` by
    (irule trial_drop_saved_pop >>
     fs[occurrence_annotation_ok_def, occurrence_saved_ok_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`owner` |-> `a`, `callee` |-> `s`, `callee'` |-> `t`,
    `s` |-> `f.cf_state`, `t` |-> `saved`, `fl` |-> `dyn_floor C vs`,
    `A` |-> `s.vs_call_ctx.cc_address`, `outs` |-> `f.cf_inst.inst_outputs`,
    `vals` |-> `ret.iret_values`, `vals'` |-> `ret'.iret_values`]
    (SPEC_ALL drop_return_effects)) >>
  simp[SORTED_DEF]
QED

Theorem trial_drop_ret_from_target:
  drop_boundary vs C C' lo D stk PG G tn func ri s t n a U B HP H sites ts /\
  lookup_function func.fn_name C'.ctx_functions = SOME target /\
  ri.inst_opcode = RET /\
  (!v. MEM (Var v) ri.inst_operands ==> MEM v (fn_ir_vars target)) /\
  (!v. MEM (Var v) (FRONT ri.inst_operands) ==>
       MEM v (fn_ir_vars target) /\ ~retpc_var target v) /\
  (!op. MEM op (FRONT ri.inst_operands) ==> op_prov H op = NONE /\ op_taint tn op = {}) /\
  step_inst fuel C' ri t = IntRet tr t_end ==>
  ?sr. step_inst fuel C ri s = IntRet sr s /\ sr.iret_values = tr.iret_values /\
       tr.iret_adopt_fmp = NONE /\ sr.iret_adopt_fmp = NONE /\ t_end = t
Proof
  strip_tac >>
  drule_all drop_boundary_core >>
  strip_tac >>
  fs[ld_joint_core_def, ld_joint_local_fields_def, step_inst_non_invoke] >>
  irule ret_front_transfer >>
  conj_tac >- (rpt strip_tac >>
    `eval_operand op s = eval_operand op t` suffices_by metis_tac[] >>
    irule ld_env_operand_clean >> simp[] >>
    qexistsl_tac [`H`,`target`,`sites`,`tn`] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >>
    `IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t)` suffices_by metis_tac[] >>
    irule ld_env_operand_defined >> simp[] >>
    qexistsl_tac [`H`,`target`,`sites`,`tn`] >> metis_tac[]) >>
  `ri.inst_opcode <> INVOKE` by simp[] >>
  fs[step_inst_non_invoke]
QED

Theorem trial_drop_return_control:
  drop_control caller target saved saved' /\
  lookup_block saved.vs_current_bb caller.fn_blocks = SOME bb /\
  SUC saved.vs_inst_idx < LENGTH bb.bb_instructions /\
  MEM (EL saved.vs_inst_idx bb.bb_instructions) (fn_insts target) /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state saved s_end)) = SOME s1 /\
  bind_outputs outs ret'.iret_values
    (adopt_return_fmp ret' (merge_callee_state saved' t_end)) = SOME t1 ==>
  drop_control caller target (s1 with vs_inst_idx := SUC saved.vs_inst_idx)
    (t1 with vs_inst_idx := SUC saved'.vs_inst_idx)
Proof
  strip_tac >>
  mp_tac (Q.INST [`func` |-> `caller`, `s` |-> `saved`, `t` |-> `saved'`,
    `inst` |-> `EL saved.vs_inst_idx bb.bb_instructions`] (SPEC_ALL drop_control_next)) >>
  simp[] >> strip_tac >>
  `s1 = (adopt_return_fmp ret (merge_callee_state saved s_end)) with vs_vars := s1.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  `t1 = (adopt_return_fmp ret' (merge_callee_state saved' t_end)) with vs_vars := t1.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
  qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
  Cases_on `ret.iret_adopt_fmp` >> Cases_on `ret'.iret_adopt_fmp` >>
  gvs[drop_control_def, merge_callee_state_def, adopt_return_fmp_def]
QED

Triviality return_saved_locals:
  bind_outputs outs vals (adopt_return_fmp ret (merge_callee_state saved fin)) = SOME s1 ==>
  s1.vs_params = saved.vs_params /\ s1.vs_allocas = saved.vs_allocas /\
  s1.vs_alloca_next = saved.vs_alloca_next
Proof
  strip_tac >> drule ld_bind_outputs_vars_only >>
  disch_then (fn th => once_rewrite_tac[th]) >>
  Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem trial_drop_return_caller_frame:
  drop_frame sites lo owner caller target HP saved saved' /\
  owner <> a /\ (!id. MEM (SOME id) HP ==> FST id <> a) /\
  lookup_block saved.vs_current_bb caller.fn_blocks = SOME bb /\
  SUC saved.vs_inst_idx < LENGTH bb.bb_instructions /\
  MEM (EL saved.vs_inst_idx bb.bb_instructions) (fn_insts target) /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state saved s_end)) = SOME s1 /\
  bind_outputs outs ret'.iret_values
    (adopt_return_fmp ret' (merge_callee_state saved' t_end)) = SOME t1 ==>
  drop_frame (DRESTRICT sites {id | FST id <> a}) lo owner caller target HP
    (s1 with vs_inst_idx := SUC saved.vs_inst_idx)
    (t1 with vs_inst_idx := SUC saved'.vs_inst_idx)
Proof
  strip_tac >>
  `drop_frame (DRESTRICT sites {id | FST id <> a}) lo owner caller target HP saved saved'` by
    (irule drop_frame_restrict >> simp[]) >>
  imp_res_tac return_saved_locals >>
  `drop_control caller target (s1 with vs_inst_idx := SUC saved.vs_inst_idx)
     (t1 with vs_inst_idx := SUC saved'.vs_inst_idx)` by
    (irule trial_drop_return_control >> metis_tac[drop_frame_def]) >>
  fs[drop_frame_def, ld_params_agree_def, ld_joint_allocas_def] >>
  metis_tac[]
QED

Theorem trial_drop_return_caller_env:
  drop_boundary vs C C' lo D (f::stk) PG G tn func ri s t
    n a (u::U) B HP H sites (saved::ts) /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME target /\
  bind_outputs f.cf_inst.inst_outputs vals (merge_callee_state f.cf_state s) = SOME s1 /\
  bind_outputs f.cf_inst.inst_outputs vals (merge_callee_state saved t) = SOME t1 ==>
  ld_env_agree (DRESTRICT sites {id | FST id <> a}) target
    (DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))) s1 t1
Proof
  strip_tac >> fs[drop_boundary_def, drop_saved_def, drop_frame_def] >> gvs[] >>
  `ld_env_agree (DRESTRICT sites {id | FST id <> a}) target u.of_prov
    (entry_taint with t_var := f.cf_tvar) f.cf_state saved` by
    (irule ld_env_agree_restrict >> simp[] >>
     fs[occurrence_annotation_ok_def, occurrence_saved_ok_def, occurrence_env_ok_def] >>
     metis_tac[]) >>
  `ld_env_agree (DRESTRICT sites {id | FST id <> a}) target u.of_prov
       (entry_taint with t_var := f.cf_tvar)
       (merge_callee_state f.cf_state s) (merge_callee_state saved t)` by
    (irule ld_env_merge >> simp[]) >>
  drule_all (Q.INST [`sites` |-> `DRESTRICT sites {id | FST id <> a}`,
    `s` |-> `merge_callee_state f.cf_state s`,
    `t` |-> `merge_callee_state saved t`, `outs` |-> `f.cf_inst.inst_outputs`,
    `vals` |-> `vals`] (SPEC_ALL ld_env_bind_outputs)) >>
  strip_tac >> gvs[ld_env_agree_def, op_taint_def]
QED

Triviality trial_drop_return_locals:
  ld_joint_local_fields saved saved' /\ s.vs_returndata = t.vs_returndata /\
  bind_outputs outs vals (merge_callee_state saved s) = SOME s1 /\
  bind_outputs outs vals (merge_callee_state saved' t) = SOME t1 ==>
  ld_joint_local_fields (s1 with vs_inst_idx := k) (t1 with vs_inst_idx := k') /\
  s1.vs_returndata = t1.vs_returndata /\ s1.vs_call_ctx = saved.vs_call_ctx
Proof
  strip_tac >>
  `s1 = (merge_callee_state saved s) with vs_vars := s1.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  `t1 = (merge_callee_state saved' t) with vs_vars := t1.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
  qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
  fs[ld_joint_local_fields_def, merge_callee_state_def]
QED

Triviality saved_params_exclude_owner:
  LIST_REL (occurrence_param_ok fl B owners) HP PG /\
  ~MEM a owners /\ MEM (SOME id) HP ==> FST id <> a
Proof
  rw[LIST_REL_EL_EQN, MEM_EL] >>
  qpat_x_assum `!n. n < LENGTH _ ==> occurrence_param_ok _ _ _ _ _`
    (qspec_then `n` (fn th => qpat_assum `n < LENGTH _` (assume_tac o MATCH_MP th))) >>
  gvs[occurrence_param_ok_def] >> metis_tac[MEM_EL]
QED

Theorem trial_drop_return_reassembles:
  drop_boundary vs C C' lo D (f::stk) PG G tn func ri s t
    n a (u::U) B HP H sites (saved::ts) /\
  frame_reachable_while Q vs C (f::stk) PG G tn func ri s /\
  Q G tn func ri s /\ active_inst func ri s /\
  step_inst fuel C ri s = IntRet ret s /\
  ret.iret_values = ret'.iret_values /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s)) = SOME s1 /\
  bind_outputs f.cf_inst.inst_outputs ret'.iret_values
    (adopt_return_fmp ret' (merge_callee_state saved t)) = SOME t1 /\
  active_inst f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  f.cf_state.vs_call_ctx = s.vs_call_ctx /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME caller' /\
  lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
  SUC f.cf_state.vs_inst_idx < LENGTH bb.bb_instructions /\
  MEM (EL f.cf_state.vs_inst_idx bb.bb_instructions) (fn_insts caller') ==>
  frame_reachable_while Q vs C stk f.cf_params
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
    f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  drop_boundary vs C C' lo D stk f.cf_params
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
    f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
    (t1 with vs_inst_idx := SUC saved.vs_inst_idx)
    n u.of_owner U (DRESTRICT B {id | FST id <> a}) u.of_params
    (DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs)))
    (DRESTRICT sites {id | FST id <> a}) ts
Proof
  strip_tac >>
  drule_all trial_drop_return_history >> strip_tac >>
  drule_all trial_drop_return_effects >> strip_tac >>
  qpat_assum `drop_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  fs[drop_saved_def] >> gvs[] >>
  `!id. MEM (SOME id) u.of_params ==> FST id <> a` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`B` |-> `B`, `HP` |-> `u.of_params`,
       `PG` |-> `f.cf_params`, `fl` |-> `dyn_floor C vs`,
       `owners` |-> `u.of_owner::MAP (\u. u.of_owner) U`]
       (SPEC_ALL (INST_TYPE [alpha |-> ``:num``, beta |-> ``:num``] saved_params_exclude_owner))) >>
     fs[occurrence_annotation_ok_def, occurrence_saved_ok_def]) >>
  `u.of_owner <> a` by fs[occurrence_annotation_ok_def] >>
  mp_tac (Q.INST [`s_end` |-> `s`, `t_end` |-> `t`,
    `owner` |-> `u.of_owner`, `caller` |-> `f.cf_fn`, `target` |-> `caller'`,
    `saved` |-> `f.cf_state`, `saved'` |-> `saved`, `HP` |-> `u.of_params`,
    `outs` |-> `f.cf_inst.inst_outputs`] (SPEC_ALL trial_drop_return_caller_frame)) >>
  simp[] >> strip_tac >>
  gvs[adopt_return_fmp_def] >>
  drule_all trial_drop_return_caller_env >> strip_tac >>
  fs[ld_joint_core_def] >>
  drule_all trial_drop_return_locals >> strip_tac >>
  simp[drop_boundary_def] >>
  qpat_assum `occurrence_annotation_ok _ _ u.of_owner _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [occurrence_annotation_ok_def]) >>
  `ld_joint_geometry (DRESTRICT sites {id | FST id <> a})
     (FEMPTY : (num # num) |-> (num # num)) lo (u.of_owner::MAP (\v. v.of_owner) U)` by
    (drule ld_joint_geometry_drop_owner >> simp[]) >>
  simp[ld_joint_core_def, FLOOKUP_DRESTRICT, ld_dyn_floor_ok_def] >>
  fs[ld_dyn_floor_ok_def] >>
  Cases_on `ts` >>
  gvs[ld_env_agree_def, ld_shared_agree_def, ld_joint_local_fields_def, SORTED_DEF] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem trial_drop_driver_aligned_return:
  drop_boundary vs C C' lo D (f::stk) PG G tn func ri s t
    n a (u::U) B HP H sites (f'.cf_state::MAP (\v. v.cf_state) stk') /\
  frame_reachable_while Q vs C (f::stk) PG G tn func ri s /\
  Q G tn func ri s /\ active_inst func ri s /\
  step_inst fuel C ri s = IntRet ret s /\
  ret.iret_values = ret'.iret_values /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  f.cf_inst.inst_outputs = f'.cf_inst.inst_outputs /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s)) = SOME s1 /\
  bind_outputs f'.cf_inst.inst_outputs ret'.iret_values
    (adopt_return_fmp ret' (merge_callee_state f'.cf_state t)) = SOME t1 /\
  active_inst f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  active_inst f'.cf_fn next (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) /\
  f.cf_fn.fn_name = f'.cf_fn.fn_name /\
  f.cf_state.vs_call_ctx = s.vs_call_ctx /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
  lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
  SUC f.cf_state.vs_inst_idx < LENGTH bb.bb_instructions /\
  MEM (EL f.cf_state.vs_inst_idx bb.bb_instructions) (fn_insts f'.cf_fn) ==>
  pullback_at Q vs C (drop_trial_pair vs C C' lo D) stk' f'.cf_params
    (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn next (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >>
  mp_tac (Q.INST [`saved` |-> `f'.cf_state`, `caller'` |-> `f'.cf_fn`,
     `ts` |-> `MAP (\v. v.cf_state) stk'`] (SPEC_ALL trial_drop_return_reassembles)) >>
  simp[] >> strip_tac >>
  simp[pullback_at_def] >>
  qexistsl_tac [`stk`, `f.cf_params`,
    `DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))`,
    `tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`,
    `f.cf_fn`, `next`, `s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx`] >>
  simp[drop_trial_pair_def] >>
  qexistsl_tac [`n`, `u.of_owner`, `U`, `DRESTRICT B {id | FST id <> a}`, `u.of_params`,
    `DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs))`,
    `DRESTRICT sites {id | FST id <> a}`] >>
  simp[]
QED
