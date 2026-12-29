Theory o2M2vReturnPieceHeadersScratch
Ancestors
  o2LoweredReturnsLinkedScratch loweringOutputFreshness loweringShapeDefs
  loweringShapeProps ctorGeneratorShape loweringHalt fragExec unitShapeDefs venomInst list
  o2LoweredGeneratorsScratch o2LoweredWalkInput loweringWriteRoot loweringUnitInstructionCut
  defaultDispatchModsRun bodyFullShadowInternalRun bodyFullShadowInternalCode
  linkedDeployConstructorRun linkedEmptyDeployCode loweringPackageInsts
  groupedInternalLabels ctorDeployEntryLabels externalEntryShape
  runtimeUnitShapeMods loweringLabelNamespace ctorDeployShapeMods groupedLegacyPairedCode
  groupedRuntimeBodyCode loweringFunctionOpcodes compilerInstructionSuffix loweringShapeRules

Theorem o2_guarded_body_tail_no_return[local]:
  !nr nkey transient view ret_type st x st'.
    loweringShapeDefs$shape_state st /\
    (do cs <- comp_get;
         if block_is_terminated cs then return ()
         else do
           (if nr then compile_nonreentrant_unlock nkey transient view
            else return ());
           (case ret_type of
              SOME (ty:type) => emit_inst INVALID [] []
            | NONE => emit_inst STOP [] [])
         od
     od) st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_dispatch_prefix_no_return:
  !fallback_lbl st x st'.
    jump_label_ok fallback_lbl /\
    ~label_sfx "dispatch" fallback_lbl /\
    loweringShapeDefs$shape_state st /\
    compile_linear_dispatch_prefix fallback_lbl st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_entry_checks_no_return:
  !min_cds payable st x st'.
    loweringShapeDefs$shape_state st /\
    compile_entry_checks min_cds payable st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_positional_args_no_return:
  !static args cenv offset st x st'.
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    compile_register_positional_args cenv args offset st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_create_kwarg_allocas_no_return:
  !static specs cenv st x st'.
    EVERY (\(name,ty,e). ~supported_expr_exists (expr_shape_root_mode static) e)
      specs /\
    loweringShapeDefs$shape_state st /\
    compile_create_kwarg_allocas cenv specs st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_init_kwargs_no_return:
  !static vars cenv offset count hi st x st'.
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    loweringShapeProps$kwarg_vars_shape_mode (\v. T) static st vars /\
    compile_init_kwargs cenv vars offset count hi st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_entry_point_kwargs_no_return:
  !static common vars offset k st x st'.
    external_common_shape_mode_ok static common /\
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$kwarg_vars_shape_mode (\v. T) static st vars /\
    compile_entry_point_kwargs common.ec_env vars offset k
      common.ec_common_label st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_selector_case_own_no_return:
  !static method_id sel lbl body R st x st'.
    jump_label_ok lbl /\
    ~label_sfx "next" lbl /\
    loweringShapeDefs$shape_mode_stable (\v. T) static R /\
    loweringShapeDefs$shape_mode_step (\v. T) static F jump_label_ok R body (\u st. T) /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st method_id /\
    R st /\
    compile_selector_case method_id sel lbl body st = (x,st') ==>
    ?s y s'.
      body s = (y,s') /\ loweringShapeDefs$shape_state s /\ R s /\
      (!i. MEM i (added_insts s s') ==> MEM i (added_insts st st')) /\
      (!i. MEM i (added_insts st st') /\ i.inst_opcode = RETURN ==>
           MEM i (added_insts s s'))
Proof
  cheat
QED

Theorem o2_group_entries_no_return:
  !static entries mid common vars offset st x st'.
    external_common_shape_mode_ok static common /\
    EVERY (\(sel,lbl,cds,k). isPREFIX "fn_" lbl) entries /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st mid /\
    loweringShapeProps$kwarg_vars_shape_mode (\v. T) static st vars /\
    compile_group_entries mid entries common vars offset st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  cheat
QED

Theorem o2_group_dispatch_own_no_return:
  !static groups fallback st jobs st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    jump_label_ok fallback /\
    ~label_sfx "dispatch" fallback /\
    loweringShapeDefs$shape_state st /\
    compile_group_dispatch_linear groups fallback st = (jobs,st') ==>
    ?mid s s'.
      compile_external_groups mid groups s = (jobs,s') /\
      loweringShapeDefs$shape_state s /\
      loweringShapeDefs$plain_operand (\v. T) s mid /\
      (!i. MEM i (added_insts s s') ==> MEM i (added_insts st st')) /\
      (!i. MEM i (added_insts st st') /\ i.inst_opcode = RETURN ==>
           MEM i (added_insts s s'))
Proof
  cheat
QED

Theorem o2_linked_guarded_body:
  !static cenv nr nkey transient view body ret_type st x st'.
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~EXISTS stmt_has_extend body) /\
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    compile_guarded_body cenv nr nkey transient view body ret_type st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_fallback_body:
  !static cenv is_payable is_nr nkey use_trans is_view body ret_type st x st'.
    fallback_shape_mode_ok static
      (SOME (cenv, is_payable, is_nr, nkey, use_trans, is_view, body, ret_type)) /\
    loweringShapeDefs$shape_state st /\
    compile_fallback_body cenv is_payable is_nr nkey use_trans is_view body
      ret_type st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_fallback_or_revert:
  !static fallback_fn st x st'.
    fallback_shape_mode_ok static fallback_fn /\
    loweringShapeDefs$shape_state st /\
    (case fallback_fn of
       NONE => compile_empty_revert
     | SOME (fb_cenv,fb_pay,fb_nr,fb_key,fb_trans,fb_view,fb_body,fb_ty) =>
         compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans fb_view
           fb_body fb_ty) st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_external_fn_body:
  !static lbl package st x st'.
    external_fn_shape_mode_ok static (lbl,package) /\
    loweringShapeDefs$shape_state st /\
    compile_external_fn_body package st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_selector_case:
  !static method_id sel lbl body R st x st'.
    jump_label_ok lbl /\
    ~label_sfx "next" lbl /\
    loweringShapeDefs$shape_mode_stable (\v. T) static R /\
    loweringShapeDefs$shape_mode_step (\v. T) static F jump_label_ok R body (\u st. T) /\
    (!s y s'.
       loweringShapeDefs$shape_state s /\ R s /\ body s = (y,s') ==>
       lowered_returns_linked (added_insts s s')) /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st method_id /\
    R st /\
    compile_selector_case method_id sel lbl body st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_external_fn_bodies:
  !static fns st x st'.
    EVERY (external_fn_shape_mode_ok static) fns /\
    loweringShapeDefs$shape_state st /\
    compile_external_fn_bodies fns st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_fn_checks:
  !static selectors method_id external_fns st x st'.
    EVERY (\(sel,lbl). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st method_id /\
    compile_linear_fn_checks method_id selectors external_fns st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_external_groups:
  !static groups mid st jobs st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st mid /\
    compile_external_groups mid groups st = (jobs,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_external_jobs:
  !static jobs st x st'.
    loweringShapeDefs$shape_state st /\
    EVERY (loweringShapeProps$external_job_shape_mode_ok (\v. T) static st) jobs /\
    compile_external_jobs jobs st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_group_dispatch:
  !static groups fallback st jobs st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    jump_label_ok fallback /\
    ~label_sfx "dispatch" fallback /\
    loweringShapeDefs$shape_state st /\
    compile_group_dispatch_linear groups fallback st = (jobs,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_runtime_entry:
  !static selectors external_fns fallback_fn bucket_count fn_metadata_bytes
   dense_buckets entry_info st x st'.
    EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\
    fallback_shape_mode_ok static fallback_fn /\
    loweringShapeDefs$shape_state st /\
    compile_generate_runtime selectors external_fns [] fallback_fn Linear
      bucket_count fn_metadata_bytes dense_buckets entry_info st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_grouped_runtime_entry:
  !static groups fallback_fn st x st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    fallback_shape_mode_ok static fallback_fn /\
    loweringShapeDefs$shape_state st /\
    compile_generate_grouped_runtime groups [] fallback_fn st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_linked_constructor_entry:
  !static runtime_size immutables_len args data_size cenv body is_payable is_nr
   nkey use_trans st x st'.
    cenv_static_mode_ok static cenv /\
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~EXISTS stmt_has_extend body) /\
    loweringShapeDefs$shape_state st /\
    compile_generate_deploy T runtime_size immutables_len args data_size []
      cenv body is_payable is_nr nkey use_trans st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  cheat
QED

Theorem o2_lowered_return_interval:
  !deploy layouts target mods art exps rp rbc unit fn inst v rest.
    check_contract deploy layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    (deploy ==> ?exts ints fb cf ctors.
       classify_functions_unit mods exps = (exts,ints,fb,SOME cf,ctors)) /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    MEM fn unit.cu_context.ctx_functions /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode = RETURN /\
    inst.inst_operands = Var v :: rest ==>
    ?st st'. cs_extends st st' /\ fn_has_code st st' fn /\
             MEM inst (added_insts st st') /\ lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >>
  `o1_source_unit_ok unit` by
    (Cases_on `deploy` >> fs[] >>
     metis_tac[lowered_runtime_unit_source_shape_mods, lowered_deploy_unit_source_shape_mods]) >>
  `fn = HD unit.cu_context.ctx_functions` by
    (fs[o1_source_unit_ok_def, internal_termination_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  `lowering_context_ok unit.cu_context` by metis_tac[lowered_unit_context_ok] >>
  `!first entry packages final ctx data label.
      cs_extends first entry /\ lowered_returns_linked (added_insts first entry) /\
      state_insts first = [] /\ compile_internal_fn_bodies packages entry = ((),final) /\
      extract_context_with_internals label packages final = SOME (ctx,data) /\
      (packages <> [] ==> ~MEM (FST (HD packages)) (MAP (\bb. bb.bb_label) (all_blocks entry))) /\
      lowering_context_ok ctx /\ ctx.ctx_functions = unit.cu_context.ctx_functions ==>
      ?st st'. cs_extends st st' /\ fn_has_code st st' (HD unit.cu_context.ctx_functions) /\
               MEM inst (added_insts st st') /\ lowered_returns_linked (added_insts st st')` by
    (rpt gen_tac >> strip_tac >> drule_all packaged_entry_write_cut >> strip_tac >>
     qexists_tac `first` >> qexists_tac `entry` >> metis_tac[]) >>
  reverse (Cases_on `deploy` >> fs[])
  >- (Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
      rename1 `classify_functions_unit mods exps = (exts,ints,fb,ctor,ctors)` >>
      Cases_on `EXISTS (external_has_defaults o SND) exts`
      >- (drule_all lowered_runtime_generator >> fs[] >> strip_tac >>
          drule compile_grouped_runtime_cut >> strip_tac >>
          qmatch_asmsub_abbrev_tac `compile_generate_grouped_runtime gs [] fpkg _` >>
          qmatch_asmsub_abbrev_tac `compile_internal_fn_bodies ps entry` >>
          `EVERY (external_group_shape_mode_ok F) gs /\ fallback_shape_mode_ok F fpkg` by
            simp[Abbr `gs`, Abbr `fpkg`, EVERY_MAP, packaged_shape_ok] >>
          `lowered_returns_linked (added_insts (initial_compile_state "__entry") entry)` by
            metis_tac[o2_linked_grouped_runtime_entry, shape_state_initial_compile_state] >>
          `EVERY group_entry_labels_ok gs` by simp[Abbr `gs`, EVERY_MAP, package_external_group_unit_labels] >>
          `cs_extends (initial_compile_state "__entry") entry` by metis_tac[compile_grouped_runtime_extends] >>
          `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ps)` by
            simp[Abbr `ps`, unit_package_internal_labels] >>
          mp_tac (Q.SPECL [`gs`, `[]`, `fpkg`, `entry`] (Q.INST [`static` |-> `F`] compile_generate_grouped_runtime_shape_mode)) >>
          simp[internal_fn_descriptors_map] >> strip_tac >>
          qpat_x_assum `!first entry packages final ctx data label. _`
            (qspecl_then [`initial_compile_state "__entry"`, `entry`, `ps`, `st1`, `unit.cu_context`, `unit.cu_data_segment`, `"__entry"`] MATCH_MP_TAC) >>
          fs[initial_compile_state_insts] >> strip_tac >>
          `internal_label_ok (FST (HD ps))` by
            (Cases_on `ps` >> fs[internal_fn_descriptors_map] >> PairCases_on `h` >> fs[]) >>
          metis_tac[internal_name_not_entry_label]) >>
      drule_all default_unit_linear_run >> strip_tac >>
      `EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) (build_selectors (type_env_all_modules mods) (MAP SND exts))` by
        simp[build_selectors_fn_labels] >>
      drule_all run_linear_lowering_index_cut >> strip_tac >>
      qmatch_asmsub_abbrev_tac `compile_generate_runtime sels eps [] fpkg Linear _ _ _ _ _ = _` >>
      `EVERY (external_fn_shape_mode_ok F) eps /\ fallback_shape_mode_ok F fpkg` by
        simp[Abbr `eps`, Abbr `fpkg`, EVERY_MAP, combinTheory.o_DEF, packaged_shape_ok] >>
      `lowered_returns_linked (added_insts (initial_compile_state "__entry") start)` by
        metis_tac[o2_linked_runtime_entry, shape_state_initial_compile_state] >>
      `cs_extends (initial_compile_state "__entry") start` by
        (drule_all (Q.INST [`static` |-> `F`, `VP` |-> `K T`] compile_linear_runtime_entry_shape_mode) >>
         simp[shape_mode_step_def] >> disch_then drule >>
         simp[shape_mode_extends_def, shape_fresh_names_unrestricted, shape_state_initial_compile_state]) >>
      qpat_x_assum `!first entry packages final ctx data label. _`
        (qspecl_then [`initial_compile_state "__entry"`, `start`, `ips`, `final`, `unit.cu_context`, `data`, `"__entry"`] MATCH_MP_TAC) >>
      simp[initial_compile_state_insts] >>
      strip_tac >>
      `internal_label_ok (FST (HD ips))` by
        (Cases_on `ips` >> fs[internal_fn_descriptors_map] >> PairCases_on `h` >> fs[]) >>
      fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  Cases_on `set_constructor_package_target rp.rpol_target
           (package_constructor_unit mods T (K global_nonreentrant_slot) cf)` >>
      PairCases_on `r` >>
      drule_all linked_deploy_constructor_run >> strip_tac >>
      drule deploy_internal_run_labels >> strip_tac >>
      imp_res_tac packaged_constructor_shape_dynamic >>
      `cs_extends (initial_compile_state "__deploy") start` by
        metis_tac[compile_deploy_entry_labels, pairTheory.SND] >>
      `lowered_returns_linked (added_insts (initial_compile_state "__deploy") start)` by
        metis_tac[o2_linked_constructor_entry, shape_state_initial_compile_state] >>
      qmatch_asmsub_abbrev_tac `compile_internal_fn_bodies ps start` >>
      qpat_x_assum `!first entry packages final ctx data label. _`
        (qspecl_then [`initial_compile_state "__deploy"`, `start`, `ps`, `final`, `raw`, `data`, `"__deploy"`] MATCH_MP_TAC) >>
      fs[initial_compile_state_insts, reserve_immutables_write_context, empty_deploy_reservation_preserves_functions] >>
      `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ps)` by
        simp[Abbr `ps`, unit_package_internal_labels] >>
      strip_tac >>
      `internal_label_ok (FST (HD ps))` by
        (Cases_on `ps` >> fs[internal_fn_descriptors_map] >> PairCases_on `h` >> fs[]) >>
      fs[EVERY_MEM, MEM_MAP] >> metis_tac[]
QED
