Theory functionInlinerSiteReachCallOrigin
Ancestors
  o1LowerDloadOccurrence ptrDiscipline lowerDloadPtrRawReachable contextCodegenRel
  functionInlinerSiteGuard functionInlinerSiteShape functionInlinerContract contextActiveInstProps
  allocaFrontierBound unitShapeDefs stackPlanTypes list
  venomExecSemantics venomExecProofs venomInstProofs o1LowerDloadJointRestore venomState

(* Recover the actual invocation for each live activation, including the
   parameter values and the two parameter annotations stored on entry. *)
Definition inl_reach_call_origin_def:
  (inl_reach_call_origin C [] U fn args PG HP <=> U = []) /\
  (inl_reach_call_origin C (f::stk) U fn args PG HP <=>
    ?u us nm ops. U = u::us /\
      active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
      decode_invoke f.cf_inst = SOME (nm,ops) /\
      lookup_function nm C.ctx_functions = SOME fn /\
      eval_operands ops f.cf_state = SOME args /\
      PG = MAP (op_prov f.cf_prov) ops /\ HP = MAP (op_prov u.of_prov) ops /\
      inl_reach_call_origin C stk us f.cf_fn f.cf_state.vs_params f.cf_params u.of_params)
End

Theorem inl_reach_occ_call_origin:
  !vs C stk PG G tn fn i s n a U B HP H.
    occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H ==>
    inl_reach_call_origin C stk U fn s.vs_params PG HP
Proof
  ho_match_mp_tac occ_frame_reachable_ind >> simp[inl_reach_call_origin_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[step_preserves_params]
  >- (`s'.vs_params = s.vs_params` by
        (drule_all step_inst_ok_terminator_jump >> strip_tac >>
         qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
         simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
         strip_tac >> gvs[jump_to_def]) >>
      metis_tac[concretizePtrDallocaRuntimeBlockTheory.ptr_dalloca_runtime_block_params])
  >- (drule concretizePtrDallocaRuntimeBlockTheory.ptr_dalloca_runtime_block_params >> strip_tac >>
      drule setup_callee_frame >> strip_tac >> metis_tac[])
  >> `s'.vs_params = f.cf_state.vs_params` by
       (drule ld_bind_outputs_vars_only >>
        disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >> gvs[]
QED

Theorem inl_reach_guarded_saved_calls:
  !vs C stk PG G tn fn i s.
    guarded_frame_reachable vs C stk PG G tn fn i s ==>
    !before cf after. stk = before ++ cf::after ==>
      ?tn0. guarded_frame_reachable vs C after cf.cf_params cf.cf_prov tn0
               cf.cf_fn cf.cf_inst cf.cf_state /\ tn0.t_var = cf.cf_tvar
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> simp[] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac
  >- (Cases_on `before` >> gvs[] >> metis_tac[])
  >> first_x_assum (qspecl_then [`f::before`, `cf`, `after`] mp_tac) >> simp[]
QED

Theorem inl_saved_call_operand_clean:
  inliner_shape_ok C /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C (cf::stk) PG G tn fn i s /\
  MEM cf.cf_fn (reachable_ctx C).ctx_functions /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_inst.inst_opcode = INVOKE /\
  cf.cf_inst.inst_operands = Label nm::ops /\ MEM op ops ==>
  ~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var cf.cf_fn u) /\
  op_taint (entry_taint with t_var := cf.cf_tvar) op = {}
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `?ta. guarded_frame_reachable vs C stk cf.cf_params cf.cf_prov ta
           cf.cf_fn cf.cf_inst cf.cf_state /\ ta.t_var = cf.cf_tvar` by
    (drule inl_reach_guarded_saved_calls >>
     disch_then (qspecl_then [`[]`,`cf`,`stk`] mp_tac) >> simp[]) >>
  `taint_ok cf.cf_fn ta cf.cf_inst cf.cf_state` by
    (`frame_reachable vs C stk cf.cf_params cf.cf_prov ta
        cf.cf_fn cf.cf_inst cf.cf_state` by metis_tac[guarded_frame_reachable_plain] >>
     drule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     strip_tac >> metis_tac[inliner_guarded_frame_access]) >>
  `MEM cf.cf_inst (fn_insts cf.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `label_positions_ok cf.cf_inst /\ opaque_use_ok cf.cf_fn` by
    metis_tac[inliner_reachable_inst_labels] >>
  `MEM op cf.cf_inst.inst_operands` by simp[] >>
  conj_tac
  >- (qpat_x_assum `label_positions_ok cf.cf_inst` mp_tac >>
      simp[label_positions_ok_def, EVERY_MEM] >> Cases_on `op` >>
      gvs[is_label_operand_def] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      `MEM (Var u) cf.cf_inst.inst_operands` by simp[] >>
      drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  drule_all taint_ok_invoke_operand >> strip_tac >>
  Cases_on `op` >> gvs[op_taint_def]
QED
