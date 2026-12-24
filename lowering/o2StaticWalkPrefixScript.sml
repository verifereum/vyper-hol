Theory o2StaticWalkPrefix
Ancestors
  o2StaticChargeAlgebraic o2StaticChargeCFG o2StaticChargeCopyForwarding
  o2StaticChargeLoadElim o2StaticChargeMakeSSA o2StaticChargeMem2Var
  o2StaticChargeScalar o2StaticChargeTransform o2StaticWalkDload o2StaticWalkSuffix
  o2StaticWalkBudget venomPassDispatcherProps o1FnScheduleDecompHelpers o1PassContract lowerDloadPtrStatic
  venomPassDispatcher venomPassSchedule venomCompilerTypes venomFnScheduleRunner venomFnScheduleRunnerProps
  concretizeSuffixMetadataDirect concretizeSuffixMetadataCFG copyFwdLabels
  venomInst venomWf irSupply algebraicOptSupplyProofs finite_map list

Overload unplaced[local] =
  ``\fn. fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
    fn.fn_mems_used = [] /\ EVERY
      (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]) (fn_insts fn)``

val o2_static_prefix =
  (ONCE_REWRITE_CONV [GSYM MEM_nub] THENC RAND_CONV EVAL)
    ``MEM pass (TAKE 36 o2_fn_passes)``;

Triviality pre_concretize_effects:
  MEM pass (TAKE 36 o2_fn_passes) /\
  fn_pass_effects_hold (fn_pass_tag pass) fn out /\ fn.fn_eom = NONE ==>
  out.fpo_function.fn_name = fn.fn_name /\
  out.fpo_function.fn_forced_alloc_positions = fn.fn_forced_alloc_positions /\
  out.fpo_function.fn_eom = NONE
Proof
  simp[o2_static_prefix] >> rpt strip_tac >>
  gvs[fn_pass_effects_hold_def, fn_metadata_effect_holds_def,
      fn_pass_metadata_effect_def, fn_identity_metadata_eq_def, fn_static_input_eq_def,
      fn_static_layout_effect_holds_def, fn_pass_static_layout_effect_def,
      fn_static_layout_eq_def, fn_pass_tag_def]
QED

Theorem o2_static_prefix_non_dse_step:
  MEM pass (TAKE 36 o2_fn_passes) /\
  (!sp. pass <> CFP_DeadStoreElimination sp) /\
  unplaced fn /\
  (MEM pass (MAP CFP_Simple
     [VP_SimplifyCFG; VP_MakeSSA; VP_AlgebraicOptimization;
      VP_RevertToAssert; VP_ReadonlyInvokeArgCopyForwarding]) ==> wf_function fn) /\
  (pass = CFP_Simple VP_MakeSSA ==> fn_inst_wf fn) /\
  (MEM pass (MAP CFP_Simple [VP_MakeSSA; VP_RevertToAssert]) ==>
    ir_supply_inst_ok su) /\
  (MEM pass (MAP CFP_Simple [VP_MakeSSA; VP_AlgebraicOptimization; VP_RevertToAssert]) ==>
    ir_supply_covers_fn su fn) /\
  execute_configured_fn_pass rp pass unit su fn = SOME out /\
  fn_pass_effects_hold (fn_pass_tag pass) fn out ==>
  out.fpo_function.fn_name = fn.fn_name /\ unplaced out.fpo_function /\
  o2_fn_static_charge out.fpo_function <= o2_fn_static_charge fn
Proof
  strip_tac >> drule_all pre_concretize_effects >> strip_tac >>
  `out.fpo_function.fn_mems_used = fn.fn_mems_used /\
   o2_static_list_carry (fn_insts fn) (fn_insts out.fpo_function)` suffices_by
    (strip_tac >> drule_all o2_static_list_carry_function >> simp[]) >>
  qpat_x_assum `MEM pass (TAKE 36 o2_fn_passes)` mp_tac >>
  simp[o2_static_prefix] >> strip_tac >>
  qpat_x_assum `pass = _` SUBST_ALL_TAC >>
  qpat_x_assum `execute_configured_fn_pass _ _ _ _ _ = SOME _` mp_tac >>
  simp[execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
  >~ [`simplify_cfg_fn_with_labels _ = _`]
  >- (drule_then assume_tac simplify_cfg_fn_with_labels_mems_used >>
      mp_tac (Q.INST [`f` |-> `fn`] simplify_cfg_with_labels_static_carry) >> simp[])
  >~ [`make_ssa_current_fn _ _ = _`]
  >- metis_tac[make_ssa_current_fn_mems_used, make_ssa_static_carry]
  >~ [`phiTransform$transform_function _`]
  >- simp[phi_elim_static_carry, phiTransformTheory.transform_function_def]
  >~ [`affineFoldingDefs$af_transform_function _`]
  >- simp[affine_static_carry, affineFoldingDefsTheory.af_transform_function_def]
  >~ [`algebraicOptDefs$ao_transform_function_supply _ _ = _`]
  >- (drule_all ao_transform_function_static_carry >> simp[] >>
      qpat_x_assum `algebraicOptDefs$ao_transform_function_supply _ _ = _` mp_tac >>
      simp[algebraicOptDefsTheory.ao_transform_function_supply_def,
           algebraicOptDefsTheory.ao_cmp_flip_function_supply_def,
           algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def,
           algebraicOptDefsTheory.ao_post_flip_cmp_function_def, AllCaseEqs()] >>
      rpt strip_tac >> rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[AllCaseEqs()]))
  >~ [`sccpDefs$sccp_function _ = SOME _`]
  >- (drule sccp_static_carry >> simp[] >>
      gvs[sccpDefsTheory.sccp_function_def, AllCaseEqs()] >>
      simp[passTransformTheory.analysis_function_transform_def,
           passTransformTheory.function_map_transform_def])
  >~ [`assignElimDefs$assign_elim_function _`]
  >- simp[assign_elim_static_carry, assignElimDefsTheory.assign_elim_function_def,
          passTransformTheory.function_map_transform_def]
  >~ [`mem2varDefs$m2v_transform_function_supply _ _ = SOME _`]
  >- (rename1 `mem2varDefs$m2v_transform_function_supply _ _ = SOME res` >>
      PairCases_on `res` >> gvs[] >> drule mem2var_static_carry >> simp[] >>
      fs[mem2varDefsTheory.m2v_transform_function_supply_def,
         mem2varDefsTheory.m2v_transform_function_supply_checked_def,
         mem2varDefsTheory.m2v_transform_function_supply_raw_def, AllCaseEqs()] >>
      pairarg_tac >> gvs[])
  >~ [`loadElimDefs$load_elim_function_supplied _ _ = _`]
  >- (drule load_elim_supplied_blocks_only >> simp[ir_function_component_equality] >>
      mp_tac (Q.INST [`f` |-> `fn`, `su` |-> `su`] load_elim_supplied_static_carry) >> simp[])
  >~ [`rtaDefs$rta_transform_function_supply _ _ = _`]
  >- (mp_tac (Q.INST [`f` |-> `fn`, `supply` |-> `su`] rta_static_carry) >> simp[] >>
      gvs[rtaDefsTheory.rta_transform_function_supply_def, AllCaseEqs()])
  >~ [`internalReturnCopyFwdDefs$ircf_transform_function _ _ _ _`]
  >- (simp[ircf_transform_static_carry] >>
      once_rewrite_tac[ircf_transform_function_with_blocks] >> simp[])
  >~ [`readonlyInvokeCopyFwdDefs$ricf_transform_function _ _ _ _ _`]
  >- (simp[ricf_transform_static_carry, ao_initial_inst_ids_distinct] >>
      once_rewrite_tac[ricf_transform_function_with_blocks] >> simp[])
  >~ [`lower_dload_function_supply _ _ = _`]
  >- (drule o2_static_charge_lower_dload >>
      simp[o2_static_list_carry_def, o2_fn_static_charge_def])
  >> simp[remove_unused_mems_used, remove_unused_static_carry, cse_mems_used, cse_static_carry]
QED

Overload observed_fn_unit[local] =
  ``\unit fn. unit with cu_context := unit.cu_context with ctx_functions :=
    MAP (\f. if f.fn_name = fn.fn_name then fn else f) unit.cu_context.ctx_functions``

Theorem o2_static_prefix_fold:
  !passes s fn labels rels final ls ds t.
    EVERY (\pass. MEM pass (TAKE 36 o2_fn_passes)) passes /\
    ir_supply_covers_unit s (observed_fn_unit unit fn) /\
    unplaced fn /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp passes
      unit s fn labels rels = SOME (final,ls,ds,t) /\
    (!prefix pass rest s0 f0 ls0 ds0.
       passes = prefix ++ pass::rest /\
       run_configured_fn_pass_fold execute_configured_fn_pass rp prefix
         unit s fn labels rels = SOME (f0,ls0,ds0,s0) ==>
       (MEM pass (MAP CFP_Simple
         [VP_SimplifyCFG; VP_MakeSSA; VP_AlgebraicOptimization;
          VP_RevertToAssert; VP_ReadonlyInvokeArgCopyForwarding]) ==> wf_function f0) /\
       (pass = CFP_Simple VP_MakeSSA ==> fn_inst_wf f0) /\
       (MEM pass (MAP CFP_Simple [VP_MakeSSA; VP_RevertToAssert]) ==>
         ir_supply_inst_ok s0) /\
       (!sp observed out.
         pass = CFP_DeadStoreElimination sp /\
         fn_pass_step rp pass observed s0 f0 out /\ unplaced f0 ==>
         unplaced out.fpo_function /\
         o2_fn_static_charge out.fpo_function <= o2_fn_static_charge f0)) ==>
    final.fn_name = fn.fn_name /\ unplaced final /\
    o2_fn_static_charge final <= o2_fn_static_charge fn
Proof
  Induct >- simp[run_configured_fn_pass_fold_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `EVERY _ (h::passes)`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [EVERY_DEF]) >>
  drule_all run_configured_fn_pass_fold_cons_step >> strip_tac >>
  rename1 `fn_pass_step rp h observed s fn out` >>
  qpat_assum `!prefix pass rest s0 f0 ls0 ds0. _`
    (qspecl_then [`[]`,`h`,`passes`,`s`,`fn`,`labels`,`rels`] mp_tac) >>
  simp_tac bool_ss [APPEND, CONJUNCT1 run_configured_fn_pass_fold_def] >> strip_tac >>
  `unplaced out.fpo_function /\
   o2_fn_static_charge out.fpo_function <= o2_fn_static_charge fn` by
    (Cases_on `?sp. h = CFP_DeadStoreElimination sp`
     >- metis_tac[]
     >> drule fn_pass_step_input_covers_fn >> strip_tac >>
     qpat_assum `fn_pass_step rp h observed s fn out`
       (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
     mp_tac (Q.INST [`pass` |-> `h`, `su` |-> `s`, `unit` |-> `observed`,
                     `out` |-> `out`, `fn` |-> `fn`] o2_static_prefix_non_dse_step) >>
     impl_tac >-
       (BETA_TAC >> rpt conj_tac
        >~ [`!sp. h <> CFP_DeadStoreElimination sp`]
        >- (gen_tac >> disch_tac >>
            qpat_x_assum `~(?sp. h = CFP_DeadStoreElimination sp)` (irule o NOT_ELIM) >>
            qexists_tac `sp` >> first_assum ACCEPT_TAC) >>
        (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> first_assum ACCEPT_TAC))) >>
     simp_tac bool_ss []) >>
  `unit_with_current_fn unit fn = SOME observed` by
    (drule run_configured_fn_pass_fold_threads_current >> strip_tac >>
     drule unit_with_current_fn_MAP >> strip_tac >> metis_tac[]) >>
  qpat_assum `fn_pass_step rp h observed s fn out`
    (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
  qpat_x_assum `observed = _` (K ALL_TAC) >>
  `final.fn_name = out.fpo_function.fn_name /\ unplaced final /\
   o2_fn_static_charge final <= o2_fn_static_charge out.fpo_function` by
    (first_x_assum (qspecl_then
      [`out.fpo_supply`,`out.fpo_function`,`labels ++ out.fpo_label_map`,
       `rels ++ resolved ++ out.fpo_data_relabels`,`final`,`ls`,`ds`,`t`] mp_tac) >>
     impl_tac >-
       (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
        >- (qpat_assum `out.fpo_function.fn_name = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
        rpt gen_tac >> strip_tac >>
        qpat_x_assum `!prefix pass rest s0 f0 ls0 ds0. _`
          (qspecl_then [`h::prefix`,`pass`,`rest`,`s0`,`f0`,`ls0`,`ds0`] mp_tac) >>
        impl_tac >-
          (conj_tac >- asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND, CONS_11] >>
           asm_simp_tac bool_ss [run_configured_fn_pass_fold_def, optionTheory.option_case_def]) >>
        simp_tac bool_ss []) >>
     simp_tac bool_ss []) >>
  rpt conj_tac
  >- (qpat_x_assum `final.fn_name = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  (first_assum ACCEPT_TAC ORELSE decide_tac)
QED
