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
  entryRejectCode
  o2M2vReturnBoundHeadersScratch[qualified] o2LoweredReturnBoundDefsScratch

Overload body_return_ok[local] = ``\cenv stmts ret.
  stmts_valued_return stmts ==>
  cenv_return_bound_ok cenv (case ret of SOME t => t | NONE => BaseT BoolT)``

Overload package_return_ok[local] = ``\(lbl:string,cenv,pos_args:(string # bool # bool # num # abi_dec_info) list,
    min_cds:num,is_payable:bool,nr:bool,nkey:num,ut:bool,iv:bool,stmts,ret).
  body_return_ok cenv stmts ret``

Overload fallback_return_ok[local] = ``\fb.
  case fb of
    NONE => T
  | SOME (cenv,is_payable:bool,nr:bool,nkey:num,ut:bool,iv:bool,stmts,ret) =>
      body_return_ok cenv stmts ret``

Overload common_return_ok[local] = ``\common.
  body_return_ok common.ec_env common.ec_body common.ec_return``

Overload group_return_ok[local] = ``\g.
  case g of
    ExternalSingle sel package => package_return_ok package
  | ExternalDefaults common entries specs offset => common_return_ok common``

Overload job_return_ok[local] = ``\job.
  case job of
    ExternalLegacyJob package => package_return_ok package
  | ExternalCommonJob common vars => common_return_ok common``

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
  rpt gen_tac >> strip_tac >>
  fs[Once comp_bind_pair, compileEnvTheory.comp_get_def] >>
  Cases_on `block_is_terminated st`
  >- fs[compileEnvTheory.comp_return_def, added_insts_def] >>
  fs[] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind unlock _ st = _` >>
  Cases_on `unlock st` >> Cases_on `q` >> rename1 `unlock st = ((),su)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  `cs_extends st su /\ EVERY (\i. i.inst_opcode <> RETURN) (added_insts st su)` by
    (Cases_on `nr`
     >- (fs[Abbr `unlock`] >>
         conj_tac
         >- (mp_tac (Q.SPECL [`F`,`compiler_label`,`nkey`,`transient`,`view`]
               (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_nonreentrant_unlock_shape_mode)) >>
             simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
         mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts st)`,
             `key` |-> `nkey`, `trans` |-> `transient`, `view` |-> `view`, `s` |-> `st`]
             (CONJUNCT2 outcomes_free_nonreentrant)) >>
         fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
     gvs[Abbr `unlock`, compileEnvTheory.comp_return_def, compileEnvTheory.cs_extends_refl, added_insts_def]) >>
  Cases_on `ret_type` >> fs[] >>
  drule added_insts_emit_inst >> simp[mk_inst_def, exprLoweringPropsTheory.ci_mono_def] >>
  strip_tac >> drule_all added_insts_append >> simp[]
QED

Theorem o2_dispatch_prefix_no_return:
  !fallback_lbl st x st'.
    jump_label_ok fallback_lbl /\
    ~label_sfx "dispatch" fallback_lbl /\
    loweringShapeDefs$shape_state st /\
    compile_linear_dispatch_prefix fallback_lbl st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  `!opc ops s. opc <> RETURN ==> ci_mono s (SND (emit_op opc ops s)) /\
     EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (emit_op opc ops s)))` by
    (rpt gen_tac >> strip_tac >> Cases_on `emit_op opc ops s` >> drule added_insts_emit_op >> strip_tac >> simp[mk_inst_def]) >>
  `!opc ops outs s. opc <> RETURN ==> ci_mono s (SND (emit_inst opc ops outs s)) /\
     EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (emit_inst opc ops outs s)))` by
    (rpt gen_tac >> strip_tac >> Cases_on `emit_inst opc ops outs s` >> drule added_insts_emit_inst >> strip_tac >> simp[mk_inst_def]) >>
  `!fallback s. ci_mono s (SND (compile_linear_dispatch_prefix fallback s)) /\
     EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (compile_linear_dispatch_prefix fallback s)))` suffices_by
    (strip_tac >> rpt gen_tac >> strip_tac >> first_x_assum (qspecl_then [`fallback_lbl`,`st`] mp_tac) >> simp[]) >>
  gen_tac >> simp[moduleLoweringTheory.compile_linear_dispatch_prefix_def] >>
  rpt (FIRST [ho_match_mp_tac added_insts_bind_every >> conj_tac, ho_match_mp_tac added_insts_ignore_every >> conj_tac, gen_tac]) >>
  simp[added_insts_fresh_label_every, added_insts_new_block_every]
QED

Theorem o2_entry_checks_no_return:
  !min_cds payable st x st'.
    loweringShapeDefs$shape_state st /\
    compile_entry_checks min_cds payable st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  `!opc ops s. opc <> RETURN ==> ci_mono s (SND (emit_op opc ops s)) /\
     EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (emit_op opc ops s)))` by
    (rpt gen_tac >> strip_tac >> Cases_on `emit_op opc ops s` >> drule added_insts_emit_op >> strip_tac >> simp[mk_inst_def]) >>
  `!opc ops s. opc <> RETURN ==> ci_mono s (SND (emit_void opc ops s)) /\
     EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (emit_void opc ops s)))` by
    (rpt gen_tac >> strip_tac >> Cases_on `emit_void opc ops s` >> drule added_insts_emit_void >> strip_tac >> simp[mk_inst_def]) >>
  `!min_cds payable s. ci_mono s (SND (compile_entry_checks min_cds payable s)) /\
     EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (compile_entry_checks min_cds payable s)))` suffices_by
    (strip_tac >> rpt gen_tac >> strip_tac >> first_x_assum (qspecl_then [`min_cds`,`payable`,`st`] mp_tac) >> simp[]) >>
  gen_tac >> gen_tac >> simp[moduleLoweringTheory.compile_entry_checks_def] >>
  Cases_on `payable` >> Cases_on `min_cds > 4` >> simp[] >>
  rpt (FIRST [ho_match_mp_tac added_insts_bind_every >> conj_tac, ho_match_mp_tac added_insts_ignore_every >> conj_tac, gen_tac]) >>
  simp[added_insts_return_every]
QED

Theorem o2_positional_args_no_return:
  !static args cenv offset st x st'.
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    compile_register_positional_args cenv args offset st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  `!args ce offset n s.
     EVERY (\i. i.inst_opcode <> RETURN) (state_inst_suffix n s) ==>
     EVERY (\i. i.inst_opcode <> RETURN)
       (state_inst_suffix n (SND (compile_register_positional_args ce args offset s)))` suffices_by
    (strip_tac >> rpt gen_tac >> strip_tac >>
     first_x_assum (qspecl_then [`args`,`cenv`,`offset`,`LENGTH (state_insts st)`,`st`] mp_tac) >>
     fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
  Induct >> simp[moduleLoweringTheory.compile_register_positional_args_def, compileEnvTheory.comp_return_def] >>
  gen_tac >> PairCases_on `h` >> simp[moduleLoweringTheory.compile_register_positional_args_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  Cases_on `compile_register_abi_arg ce h0 h1 h2 h4 x' offset CALLDATALOAD (Lit 0w) 4 s` >>
  fs[Once comp_bind_pair] >>
  first_x_assum irule >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `n`,
      `ce` |-> `ce`, `name` |-> `h0`, `prim` |-> `h1`, `dyn` |-> `h2`,
      `info` |-> `h4`, `n` |-> `x'`, `off` |-> `offset`,
      `opc` |-> `CALLDATALOAD`, `hi` |-> `Lit 0w`, `base_adj` |-> `4`]
      outcomes_free_register_abi_arg_suffix) >> simp[] >>
  disch_then (qspec_then `s` mp_tac) >> simp[]
QED

Theorem o2_create_kwarg_allocas_no_return:
  !static specs cenv st x st'.
    EVERY (\(name,ty,e). ~supported_expr_exists (expr_shape_root_mode static) e)
      specs /\
    loweringShapeDefs$shape_state st /\
    compile_create_kwarg_allocas cenv specs st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >>
  `!n s. ci_mono s (SND (compile_alloc_buffer n s)) /\
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (compile_alloc_buffer n s)))` by
    (rpt gen_tac >> Cases_on `compile_alloc_buffer n s` >>
     drule added_insts_allocate >> strip_tac >> simp[mk_inst_def]) >>
  `!ce s. ci_mono s (SND (compile_create_kwarg_allocas ce specs s)) /\
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts s (SND (compile_create_kwarg_allocas ce specs s)))` suffices_by
    (disch_then (qspecl_then [`cenv`,`st`] mp_tac) >> simp[]) >>
  qpat_x_assum `compile_create_kwarg_allocas _ _ _ = _` kall_tac >>
  qpat_x_assum `EVERY _ specs` kall_tac >>
  Induct_on `specs` >> simp[moduleLoweringTheory.compile_create_kwarg_allocas_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[moduleLoweringTheory.compile_create_kwarg_allocas_def] >>
  gen_tac >>
  rpt (FIRST [ho_match_mp_tac added_insts_bind_every >> conj_tac, gen_tac]) >>
  simp[added_insts_return_every]
QED

Theorem o2_init_kwargs_no_return:
  !static vars cenv offset count hi st x st'.
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    loweringShapeProps$kwarg_vars_shape_mode (\v. T) static st vars /\
    compile_init_kwargs cenv vars offset count hi st = (x,st') ==>
    EVERY (\i. i.inst_opcode <> RETURN) (added_insts st st')
Proof
  gen_tac >>
  `!vars cenv offset count hi.
     shape_mode_step (K T) static T compiler_label
       (\st. cenv_shape_mode_ok (K T) static st cenv /\ kwarg_vars_shape_mode (K T) static st vars)
       (compile_init_kwargs cenv vars offset count hi) (\u st. T)` suffices_by
    (strip_tac >> rpt gen_tac >> strip_tac >>
     rename1 `compile_init_kwargs cenv vars offset k hi st = _` >>
     first_x_assum (qspecl_then [`vars`,`cenv`,`offset`,`k`,`hi`] mp_tac) >>
     simp[shape_mode_step_def] >> disch_then (qspecl_then [`st`,`st'`] mp_tac) >>
     Cases_on `x` >> fs[combinTheory.K_DEF] >> strip_tac >>
     fs[shape_mode_extends_def, EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `!inst. MEM inst (added_insts _ _) ==> lowered_inst_mode_ok _ _ _ \/ _` drule >>
     simp[lowered_inst_mode_ok_def, lowered_restore_ok_def]) >>
  Induct >> rpt gen_tac
  >- (simp[moduleLoweringTheory.compile_init_kwargs_def] >> irule shape_step_return_mode >> simp[]) >>
  PairCases_on `h` >> simp[moduleLoweringTheory.compile_init_kwargs_def] >>
  qmatch_goalsub_rename_tac `if from_calldata > 0 then _ else _` >>
  qmatch_goalsub_abbrev_tac `shape_mode_step (K T) static T compiler_label P _ _` >>
  `shape_mode_stable (K T) static P` by
    (simp[Abbr `P`] >> ho_match_mp_tac shape_stable_conj_mode >> conj_tac
     >- irule cenv_shape_ok_stable_mode >>
     rw[shape_mode_stable_def, kwarg_vars_shape_mode_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
     metis_tac[plain_operand_mono_mode]) >>
  Cases_on `from_calldata > 0` >> simp[]
  >- (irule shape_step_bind_mode >> qexists_tac `\head st. P st /\ plain_operand (K T) st head` >>
      conj_tac
      >- (qx_gen_tac `head` >> BETA_TAC >> irule shape_step_bind_mode >>
          qexists_tac `\src st. P st /\ plain_operand (K T) st src` >>
          conj_tac
          >- (qx_gen_tac `src` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
              qexists_tac `\u st. P st` >> conj_tac
              >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
                  qexistsl_tac [`compiler_label`,
                    `\st. cenv_shape_mode_ok (K T) static st cenv /\ kwarg_vars_shape_mode (K T) static st vars`,
                    `\u st. T`] >> simp[Abbr `P`, kwarg_vars_shape_mode_def]) >>
              irule shape_step_conseq_mode >>
              qexistsl_tac [`compiler_label`,
                `\st. P st /\ EVERY (plain_operand (K T) st) [h1;src;Lit 0w;Lit 0w]`, `\u st. P st`] >>
              conj_tac >- simp[] >>
              conj_tac >- simp[Abbr `P`, kwarg_vars_shape_mode_def, plain_operand_def,
                stackPlanTypesTheory.is_label_operand_def] >>
              conj_tac >- simp[] >> irule (CONJUNCT1 compile_abi_decode_shape_supported_mode) >> simp[]) >>
          IF_CASES_TAC >> simp[]
          >- (irule shape_step_bind_mode >> qexists_tac `\rel st. P st /\ plain_operand (K T) st rel` >>
              conj_tac
              >- (qx_gen_tac `rel` >> BETA_TAC >> irule shape_step_bind_mode >>
                  qexists_tac `\a st. P st /\ plain_operand (K T) st a` >> conj_tac
                  >- (qx_gen_tac `a` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
                      qexists_tac `\u st. P st /\ plain_operand (K T) st a` >>
                      conj_tac >- (gen_tac >> irule shape_step_return_mode >> simp[]) >>
                      irule shape_step_frame_from_mode >>
                      qexistsl_tac [`\st. EVERY (plain_operand (K T) st) [a; Lit 4w]`,
                        `\u st. T`, `\st. P st /\ plain_operand (K T) st a`] >>
                      simp[shape_stable_conj_mode, stmt_shape_stable_plain_mode,
                        plain_operand_def, stackPlanTypesTheory.is_label_operand_def,
                        compile_abi_arg_ptr_guard_shape_mode]) >>
                  irule shape_step_frame_from_mode >>
                  qexistsl_tac [`\st. plain_operand (K T) st rel`, `\v st. plain_operand (K T) st v`, `P`] >>
                  simp[] >> irule shape_step_emit_op_pre_mode >>
                  simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
                       inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def,
                       is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
                       plain_operand_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
              irule shape_step_frame_from_mode >>
              qexistsl_tac [`\st. plain_operand (K T) st head`, `\v st. plain_operand (K T) st v`, `P`] >>
              simp[] >> irule shape_step_emit_op_pre_mode >>
              simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
                   inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def,
                   is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
                   plain_operand_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
          irule shape_step_return_mode >> simp[]) >>
      irule shape_step_frame_from_mode >>
      qexistsl_tac [`\st. T`, `\v st. plain_operand (K T) st v`, `P`] >>
      simp[] >> irule shape_step_emit_op_pre_mode >>
      simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
           inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def,
           is_read0_opcode_def, label_positions_ok_def, plain_operand_def,
           label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
  irule shape_step_pre_fact_mode >> qexists_tac `~supported_expr_exists (expr_shape_root_mode static) h3` >>
  conj_tac >- simp[Abbr `P`, kwarg_vars_shape_mode_def] >> strip_tac >>
  irule shape_step_bind_mode >> qexists_tac `\v st. P st /\ plain_operand (K T) st v` >> conj_tac
  >- (qx_gen_tac `v` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
      qexists_tac `\u st. P st` >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule shape_step_conseq_mode >>
          qexistsl_tac [`compiler_label`,
            `\st. cenv_shape_mode_ok (K T) static st cenv /\ kwarg_vars_shape_mode (K T) static st vars`,
            `\u st. T`] >> simp[Abbr `P`, kwarg_vars_shape_mode_def]) >>
      irule shape_step_frame_from_mode >>
      qexistsl_tac [`\st. plain_operand (K T) st v /\ plain_operand (K T) st h1`, `\u st. T`, `P`] >>
      simp[Abbr `P`, kwarg_vars_shape_mode_def] >>
      rpt IF_CASES_TAC >> simp[]
      >~ [`compile_store_bytestring`] >- irule compile_store_bytestring_shape_mode
      >~ [`compile_store_memory_typed`] >- (ONCE_REWRITE_TAC[CONJ_COMM] >> irule (CONJUNCT1 compile_typed_copy_shape_mode)) >>
      irule shape_step_emit_void_pre_mode >>
      simp[lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
           inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def,
           is_read0_opcode_def, label_positions_ok_def, operand_case_not_label,
           plain_operand_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
  irule shape_step_frame_from_mode >> irule_at Any lower_value_shape_mode >>
  qexists_tac `P` >> simp[Abbr `P`]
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
  rpt gen_tac >> strip_tac >> fs[moduleLoweringTheory.compile_entry_point_kwargs_def] >>
  Cases_on `compile_init_kwargs common.ec_env vars offset k (Lit 0w) st` >> Cases_on `q` >>
  rename1 `compile_init_kwargs common.ec_env vars offset k (Lit 0w) st = ((),mid)` >>
  fs[compileEnvTheory.comp_ignore_bind_def, comp_bind_pair] >>
  `cenv_shape_mode_ok (K T) static st common.ec_env` by
    fs[external_common_shape_mode_ok_def, cenv_static_ok_shape_ok_mode] >>
  `cs_extends st mid` by
    (drule (REWRITE_RULE [shape_mode_step_def] (Q.INST [`VP` |-> `K T`] compile_init_kwargs_shape_mode)) >>
     disch_then (qspec_then `static` mp_tac) >> fs[combinTheory.K_DEF,shape_mode_extends_def]) >>
  `EVERY (\i. i.inst_opcode <> RETURN) (added_insts st mid)` by metis_tac[o2_init_kwargs_no_return] >>
  drule added_insts_emit_inst >> simp[mk_inst_def] >> strip_tac >>
  `cs_extends mid st'` by metis_tac[cs_extends_emit_inst] >>
  mp_tac (Q.INST [`a` |-> `st`, `b` |-> `mid`, `c` |-> `st'`] added_insts_append) >> fs[]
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
  rpt gen_tac >> strip_tac >> fs[moduleLoweringTheory.compile_selector_case_def] >>
  Cases_on `emit_op EQ [method_id; Lit (n2w sel)] st` >>
  rename1 `emit_op EQ [method_id; Lit (n2w sel)] st = (cmp,sa)` >> fs[Once comp_bind_pair] >>
  Cases_on `fresh_label "next" sa` >> rename1 `fresh_label "next" sa = (next,sb)` >> fs[Once comp_bind_pair] >>
  Cases_on `emit_inst JNZ [cmp; Label lbl; Label next] [] sb` >> Cases_on `q` >>
  rename1 `emit_inst JNZ [cmp; Label lbl; Label next] [] sb = ((),sc)` >> fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `new_block lbl sc` >> rename1 `new_block lbl sc = (old,entry)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `body' entry` >> rename1 `body' entry = (y,done)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `new_block next done` >> rename1 `new_block next done = (old',tail)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair, compileEnvTheory.comp_return_def] >> gvs[] >>
  `shape_state sa /\ cs_extends st sa /\ R sa /\ plain_operand (K T) sa cmp` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`R`,`EQ`,`[method_id; Lit (n2w sel)]`]
       (Q.INST [`VP` |-> `K T`] shape_step_emit_op_singleton)) >>
     fs[combinTheory.K_DEF, lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
        operand_case_not_label, is_read0_opcode_def, mk_inst_def, is_terminator_def,
        is_param_opcode_def, inst_jump_labels_ok_def, label_or_plain_def, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def] >>
     fs[combinTheory.K_DEF, shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def, shape_fresh_names_def]) >>
  `shape_mode_stable (K T) static (\s. R s /\ plain_operand (K T) s cmp)` by
    (ho_match_mp_tac shape_stable_conj_mode >> fs[combinTheory.K_DEF, stmt_shape_stable_plain_mode]) >>
  `shape_state sb /\ cs_extends sa sb /\ R sb /\ plain_operand (K T) sb cmp /\
   compiler_label next /\ label_sfx "next" next` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`\s. R s /\ plain_operand (K T) s cmp`,`"next"`]
       (Q.INST [`VP` |-> `K T`] shape_step_fresh_label_sfx_mode)) >>
     fs[combinTheory.K_DEF, shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def, shape_fresh_names_def]) >>
  `lbl <> next` by metis_tac[] >>
  `jump_label_ok next` by simp[jump_label_ok_def] >>
  `!id. lowered_inst_mode_ok static F (mk_inst id JNZ [cmp; Label lbl; Label next] [])` by
    (simp[lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def, label_positions_ok_def,
          operand_case_not_label, is_read0_opcode_def, mk_inst_def, is_terminator_def,
          is_param_opcode_def, inst_jump_labels_ok_def] >>
     fs[plain_operand_def] >> rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def]) >>
  `shape_state sc /\ cs_extends sb sc /\ R sc` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`R`,`JNZ`,`[cmp; Label lbl; Label next]`,`[]`]
       (Q.INST [`VP` |-> `K T`] shape_step_emit_inst_mode)) >>
     fs[combinTheory.K_DEF, shape_mode_step_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >>
     disch_then drule >> simp[shape_mode_extends_def, shape_fresh_names_def]) >>
  `shape_state entry /\ cs_extends sc entry /\ R entry` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`R`,`lbl`](Q.INST [`VP` |-> `K T`] shape_step_new_block_mode)) >>
     fs[combinTheory.K_DEF, jump_label_ok_def, shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def, shape_fresh_names_def]) >>
  `cs_extends entry done` by
    (qpat_x_assum `shape_mode_step _ _ _ _ R body' _` mp_tac >>
     fs[combinTheory.K_DEF, shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def, shape_fresh_names_def]) >>
  `cs_extends done st'` by metis_tac[compileEnvTheory.cs_extends_new_block] >>
  qexistsl_tac [`entry`,`y`,`done`] >> simp[] >>
  drule added_insts_emit_op >> strip_tac >> drule added_insts_fresh_label >> strip_tac >>
  drule added_insts_emit_inst >> strip_tac >> imp_res_tac added_insts_new_block >>
  `added_insts st entry = added_insts st sa ++ added_insts sb sc` by
    metis_tac[added_insts_append, APPEND, APPEND_NIL, compileEnvTheory.cs_extends_trans] >>
  `added_insts st st' = added_insts st entry ++ added_insts entry done` by
    metis_tac[added_insts_append, APPEND_NIL, compileEnvTheory.cs_extends_trans] >>
  simp[mk_inst_def] >> rpt strip_tac >> gvs[]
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
  gen_tac >> Induct >> rpt gen_tac >> strip_tac >> Cases_on `x`
  >- gvs[moduleLoweringTheory.compile_group_entries_def, compileEnvTheory.comp_return_def, added_insts_def] >>
  PairCases_on `h` >> fs[moduleLoweringTheory.compile_group_entries_def] >>
  qabbrev_tac `code = do compile_entry_checks h2 common.ec_payable;
                         compile_entry_point_kwargs common.ec_env vars offset h3 common.ec_common_label od` >>
  Cases_on `compile_selector_case mid h0 h1 code st` >> Cases_on `q` >>
  rename1 `compile_selector_case mid h0 lbl code st = ((),sc)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  `jump_label_ok lbl` by simp[jump_label_ok_def] >>
  `~label_sfx "next" lbl` by
    (strip_tac >>
     `compiler_label lbl` by (fs[label_sfx_def, compiler_label_def, loweringStateRelDefsTheory.compiler_labels_future_def] >> metis_tac[]) >>
     drule compiler_label_prefix >> strip_tac >> gvs[]) >>
  qabbrev_tac `R = \s. kwarg_vars_shape_mode (K T) static s vars` >>
  `shape_mode_stable (K T) static R` by
    (rw[Abbr `R`, shape_mode_stable_def, kwarg_vars_shape_mode_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
     metis_tac[plain_operand_mono_mode]) >>
  `shape_mode_step (K T) static F jump_label_ok R code (\u s. T)` by
    (simp[Abbr `code`] >> irule shape_step_bind_mode >> qexists_tac `\u s. R s` >> conj_tac
     >- (gen_tac >> simp[Abbr `R`] >> irule compile_entry_point_kwargs_shape_mode >> simp[]) >>
     irule shape_step_conseq_mode >> qexistsl_tac [`compiler_label`,`R`,`\u s. R s`] >> simp[jump_label_ok_def] >>
     irule shape_step_frame_from_mode >>
     qexistsl_tac [`\s. T`,`\u s. T`,`R`] >> simp[compile_entry_checks_shape_mode]) >>
  `R st` by simp[Abbr `R`, combinTheory.K_DEF] >>
  `?s y s'. code s = (y,s') /\ shape_state s /\ R s /\
     (!i. MEM i (added_insts s s') ==> MEM i (added_insts st sc)) /\
     (!i. MEM i (added_insts st sc) /\ i.inst_opcode = RETURN ==> MEM i (added_insts s s'))` by
    (irule o2_selector_case_own_no_return >> simp[combinTheory.K_DEF] >>
     conj_tac >- (qexistsl_tac [`lbl`,`mid`,`h0`] >> simp[]) >>
     qexists_tac `static` >> fs[combinTheory.K_DEF]) >>
  `EVERY (\i. i.inst_opcode <> RETURN) (added_insts s s')` by
    (fs[Abbr `code`] >> Cases_on `compile_entry_checks h2 common.ec_payable s` >> Cases_on `q` >>
     rename1 `compile_entry_checks h2 common.ec_payable s = ((),sd)` >>
     fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
     `shape_mode_extends (K T) static F compiler_label s sd /\ shape_state sd` by
       (mp_tac (Q.SPECL [`h2`,`common.ec_payable`] (Q.INST [`VP` |-> `K T`] compile_entry_checks_shape_mode)) >>
        simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
     `R sd` by metis_tac[shape_mode_stable_def] >>
     `cs_extends sd s'` by
       (mp_tac (Q.SPECL [`common`,`vars`,`offset`,`h3`] (Q.INST [`VP` |-> `K T`] compile_entry_point_kwargs_shape_mode)) >>
        fs[Abbr `R`, shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
     `EVERY (\i. i.inst_opcode <> RETURN) (added_insts s sd) /\
      EVERY (\i. i.inst_opcode <> RETURN) (added_insts sd s')` by
       (fs[Abbr `R`, combinTheory.K_DEF] >> metis_tac[o2_entry_checks_no_return,o2_entry_point_kwargs_no_return]) >>
     fs[shape_mode_extends_def] >> metis_tac[added_insts_append, EVERY_APPEND]) >>
  `EVERY (\i. i.inst_opcode <> RETURN) (added_insts st sc)` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `compile_group_entries mid [(h0,lbl,h2,h3)] common vars offset st = ((),sc)` by
    simp[moduleLoweringTheory.compile_group_entries_def, GSYM markerTheory.Abbrev_def,
         compileEnvTheory.comp_ignore_bind_def, comp_bind_pair, compileEnvTheory.comp_return_def] >>
  `shape_mode_extends (K T) static F jump_label_ok st sc /\ shape_state sc` by
    (mp_tac (Q.SPECL [`[(h0,lbl,h2,h3)]`,`mid`,`common`,`vars`,`offset`]
       (Q.INST [`VP` |-> `K T`] compile_group_entries_shape_mode)) >>
     fs[combinTheory.K_DEF, shape_mode_step_def] >> disch_then drule >> simp[shape_fresh_names_def]) >>
  `R sc /\ plain_operand (K T) sc mid` by metis_tac[shape_mode_stable_def,plain_operand_mono_mode] >>
  `EVERY (\i. i.inst_opcode <> RETURN) (added_insts sc st')` by
    (fs[Abbr `R`, combinTheory.K_DEF] >> first_x_assum drule_all >> simp[]) >>
  `cs_extends sc st'` by
    (mp_tac (Q.SPECL [`entries`,`mid`,`common`,`vars`,`offset`] (Q.INST [`VP` |-> `K T`] compile_group_entries_shape_mode)) >>
     fs[Abbr `R`, combinTheory.K_DEF,shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def,shape_fresh_names_def]) >>
  fs[shape_mode_extends_def] >> metis_tac[added_insts_append,EVERY_APPEND]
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
  rpt gen_tac >> strip_tac >> fs[moduleLoweringTheory.compile_group_dispatch_linear_def] >>
  Cases_on `compile_linear_dispatch_prefix fallback st` >>
  rename1 `compile_linear_dispatch_prefix fallback st = (mid,s)` >> fs[Once comp_bind_pair] >>
  Cases_on `compile_external_groups mid groups s` >>
  rename1 `compile_external_groups mid groups s = (out,s')` >> fs[Once comp_bind_pair] >>
  Cases_on `emit_inst JMP [Label fallback] [] s'` >> Cases_on `q` >>
  rename1 `emit_inst JMP [Label fallback] [] s' = ((),tail)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair, compileEnvTheory.comp_return_def] >> gvs[] >>
  `shape_state s /\ cs_extends st s /\ plain_operand (K T) s mid` by
    (mp_tac (Q.SPEC `fallback` (Q.INST [`VP` |-> `K T`] compile_linear_dispatch_prefix_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `cs_extends s s'` by
    (mp_tac (Q.SPECL [`groups`,`mid`] (Q.INST [`VP` |-> `K T`] compile_external_groups_shape_mode)) >>
     fs[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `cs_extends s' st'` by metis_tac[cs_extends_emit_inst] >>
  qexistsl_tac [`mid`,`s`,`s'`] >> simp[] >>
  `EVERY (\i. i.inst_opcode <> RETURN) (added_insts st s)` by metis_tac[o2_dispatch_prefix_no_return] >>
  drule added_insts_emit_inst >> simp[mk_inst_def] >> strip_tac >>
  `added_insts st st' = added_insts st s ++ added_insts s s' ++ added_insts s' st'` by
    metis_tac[added_insts_append, compileEnvTheory.cs_extends_trans, APPEND_ASSOC] >>
  fs[EVERY_MEM] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem o2_linked_guarded_body:
  !static cenv nr nkey transient view body ret_type st x st'.
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~EXISTS stmt_has_extend body) /\
    loweringShapeDefs$shape_state st /\
    loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv /\
    body_return_ok cenv body ret_type /\
    compile_guarded_body cenv nr nkey transient view body ret_type st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> rename1 `expr_shape_root_mode mode` >> strip_tac >>
  rename1 `compile_guarded_body cenv nr nkey transient view stmts ret_type st = (x,st')` >>
  qspec_then `mode` strip_assume_tac linked_free_mode >>
  `loweringShapeProps$cenv_shape_mode_ok (\v. T) static st cenv` by
    (res_tac >> fs[combinTheory.K_DEF]) >>
  `~supported_stmts_expr_exists (expr_shape_root_mode static) stmts /\
    (static ==> ~EXISTS stmt_has_extend stmts)` by metis_tac[] >>
  fs[moduleLoweringTheory.compile_guarded_body_def] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind lockcode _ st = _` >>
  Cases_on `lockcode st` >> Cases_on `q` >> rename1 `lockcode st = ((),locked)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `compile_stmts cenv NoLoop (case ret_type of SOME t => t | NONE => BaseT BoolT) stmts locked` >>
  Cases_on `q` >>
  rename1 `compile_stmts cenv NoLoop _ stmts locked = ((),bodied)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  `shape_state locked /\ shape_mode_extends (K T) static F compiler_label st locked /\
    lowered_returns_linked (added_insts st locked)` by
    (Cases_on `nr`
     >- (fs[Abbr `lockcode`] >>
         mp_tac (Q.SPECL [`F`,`compiler_label`,`nkey`,`transient`,`view`]
           (Q.INST [`VP` |-> `K T`] compile_nonreentrant_lock_shape_mode)) >>
         simp[shape_mode_step_def] >> disch_then drule >> simp[] >>
         strip_tac >> simp[] >> irule lowered_returns_linked_no_return >>
         mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts st)`,
              `key` |-> `nkey`, `trans` |-> `transient`, `view` |-> `view`, `s` |-> `st`]
           (CONJUNCT1 outcomes_free_nonreentrant)) >>
         fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
     gvs[Abbr `lockcode`, compileEnvTheory.comp_return_def, shape_extends_refl_mode,
        added_insts_def, lowered_returns_linked_no_return]) >>
  `cenv_shape_mode_ok (K T) static locked cenv` by
    (mp_tac (Q.SPEC `cenv` (Q.INST [`VP` |-> `K T`] cenv_shape_ok_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  `shape_state bodied /\ shape_mode_extends (K T) static F compiler_label locked bodied` by
    (mp_tac (Q.SPECL [`cenv`,`NoLoop`,`case ret_type of SOME t => t | NONE => BaseT BoolT`,`stmts`]
       (Q.INST [`VP` |-> `K T`] (CONJUNCT2 compile_stmt_shape_mode))) >>
     simp[shape_mode_step_def, loop_ctx_shape_ok_def] >> disch_then drule >> fs[]) >>
  `lowered_returns_linked (added_insts locked bodied)` by
    (mp_tac (Q.SPECL [`static`,`cenv`,`NoLoop`,`case ret_type of SOME t => t | NONE => BaseT BoolT`,
          `stmts`,`locked`,`()`,`bodied`] (CONJUNCT1 o2_lowered_returns_linked)) >>
     fs[loop_ctx_shape_ok_def, combinTheory.K_DEF]) >>
  `lowered_returns_linked (added_insts bodied st')` by
    (irule lowered_returns_linked_no_return >>
     mp_tac (Q.SPECL [`nr`,`nkey`,`transient`,`view`,`ret_type`,`bodied`,`x`,`st'`]
       o2_guarded_body_tail_no_return) >> simp[]) >>
  `cs_extends bodied st'` by
    (fs[Once comp_bind_pair, compileEnvTheory.comp_get_def] >>
     Cases_on `block_is_terminated bodied`
     >- gvs[compileEnvTheory.comp_return_def, compileEnvTheory.cs_extends_refl] >>
     fs[] >> qmatch_asmsub_abbrev_tac `comp_ignore_bind unlock _ bodied = _` >>
     Cases_on `unlock bodied` >> Cases_on `q` >> rename1 `unlock bodied = ((),su)` >>
     fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
     `cs_extends bodied su` by
       (Cases_on `nr`
        >- (fs[Abbr `unlock`] >>
            mp_tac (Q.SPECL [`F`,`compiler_label`,`nkey`,`transient`,`view`]
               (Q.INST [`VP` |-> `K T`] compile_nonreentrant_unlock_shape_mode)) >>
            simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
        gvs[Abbr `unlock`, Abbr `lockcode`, compileEnvTheory.comp_return_def, compileEnvTheory.cs_extends_refl]) >>
     Cases_on `ret_type` >> fs[] >> metis_tac[cs_extends_emit_inst, compileEnvTheory.cs_extends_trans]) >>
  fs[shape_mode_extends_def] >>
  metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans]
QED

Theorem o2_linked_fallback_body:
  !static cenv is_payable is_nr nkey use_trans is_view body ret_type st x st'.
    fallback_shape_mode_ok static
      (SOME (cenv, is_payable, is_nr, nkey, use_trans, is_view, body, ret_type)) /\
    loweringShapeDefs$shape_state st /\
    body_return_ok cenv body ret_type /\
    compile_fallback_body cenv is_payable is_nr nkey use_trans is_view body
      ret_type st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `compile_fallback_body cenv is_payable nr nkey transient view stmts ret_type st = (x,st')` >>
  fs[fallback_shape_mode_ok_def, moduleLoweringTheory.compile_fallback_body_def] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind paycode _ st = _` >>
  Cases_on `paycode st` >> Cases_on `q` >> rename1 `paycode st = ((),paid)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  `!a b opc ops v. shape_state a /\ emit_op opc ops a = (v,b) /\
       (opc = CALLVALUE /\ ops = [] \/ opc = ISZERO /\ ?p. ops = [p] /\ plain_operand (K T) a p) ==>
       shape_state b /\ cs_extends a b /\ plain_operand (K T) b v /\
       lowered_returns_linked (added_insts a b)` by
    (rpt gen_tac >> strip_tac >>
     `shape_mode_step (K T) static F compiler_label (\st. T /\ EVERY (label_or_plain (K T) st) ops)
        (emit_op opc ops) (\x st. T /\ plain_operand (K T) st x)` by
       (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`opc`,`ops`]
         (Q.INST [`VP` |-> `K T`] shape_step_emit_op_singleton)) >>
        fs[shape_mode_stable_def, lowered_inst_mode_ok_def,
           raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
           is_read0_opcode_def, label_positions_ok_def, is_param_opcode_def, is_terminator_def, plain_operand_def]) >>
     qpat_x_assum `shape_mode_step _ _ _ _ _ (emit_op _ _) _`
       (mp_tac o REWRITE_RULE [shape_mode_step_def]) >>
     disch_then (qspecl_then [`a`,`v`,`b`] mp_tac) >>
     fs[shape_mode_extends_def, label_or_plain_def] >> strip_tac >>
     drule added_insts_emit_op >> simp[mk_inst_def] >> strip_tac >>
     irule lowered_returns_linked_no_return >> fs[]) >>
  `shape_state paid /\ cs_extends st paid /\ lowered_returns_linked (added_insts st paid)` by
    (Cases_on `is_payable`
     >- fs[Abbr `paycode`, compileEnvTheory.comp_return_def, compileEnvTheory.cs_extends_refl,
           added_insts_def, lowered_returns_linked_no_return] >>
     fs[Abbr `paycode`] >> Cases_on `emit_op CALLVALUE [] st` >>
     rename1 `emit_op CALLVALUE [] st = (cv,cvst)` >> fs[Once comp_bind_pair] >>
     Cases_on `emit_op ISZERO [cv] cvst` >> rename1 `emit_op ISZERO [cv] cvst = (nz,nzst)` >>
     fs[Once comp_bind_pair] >>
     `shape_state cvst /\ cs_extends st cvst /\ plain_operand (K T) cvst cv /\
       lowered_returns_linked (added_insts st cvst)` by metis_tac[] >>
     `shape_state nzst /\ cs_extends cvst nzst /\ plain_operand (K T) nzst nz /\
       lowered_returns_linked (added_insts cvst nzst)` by metis_tac[] >>
     `shape_state paid /\ cs_extends nzst paid` by
       (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`ASSERT`,`[nz]`]
          (Q.INST [`VP` |-> `K T`] shape_step_emit_void_mode)) >>
        simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
             inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def, label_positions_ok_def,
             is_param_opcode_def, is_terminator_def, plain_operand_def, label_or_plain_def, shape_mode_step_def] >>
        fs[plain_operand_def] >>
        disch_then (qspecl_then [`nzst`,`paid`] mp_tac) >> fs[shape_mode_extends_def]) >>
     `lowered_returns_linked (added_insts nzst paid)` by
       (drule added_insts_emit_void >> simp[mk_inst_def, lowered_returns_linked_no_return]) >>
     `lowered_returns_linked (added_insts st nzst) /\ cs_extends st nzst` by
       metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
     metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans]) >>
  `cenv_shape_mode_ok (K T) static paid cenv` by
    metis_tac[cenv_static_ok_shape_ok_mode] >>
  `cs_extends paid st'` by
    (mp_tac (Q.SPECL [`cenv`,`nr`,`nkey`,`transient`,`view`,`stmts`,`ret_type`]
       (Q.INST [`VP` |-> `K T`] compile_guarded_body_env_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `lowered_returns_linked (added_insts paid st')` by
    (qspecl_then [`static`,`cenv`,`nr`,`nkey`,`transient`,`view`,`stmts`,`ret_type`,`paid`,`x`,`st'`]
       mp_tac o2_linked_guarded_body >> fs[combinTheory.K_DEF]) >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_fallback_or_revert:
  !static fallback_fn st x st'.
    fallback_shape_mode_ok static fallback_fn /\
    fallback_return_ok fallback_fn /\
    loweringShapeDefs$shape_state st /\
    (case fallback_fn of
       NONE => compile_empty_revert
     | SOME (fb_cenv,fb_pay,fb_nr,fb_key,fb_trans,fb_view,fb_body,fb_ty) =>
         compile_fallback_body fb_cenv fb_pay fb_nr fb_key fb_trans fb_view
           fb_body fb_ty) st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >> Cases_on `fallback_fn`
  >- (fs[Once stmtLoweringTheory.compile_empty_revert_def] >>
      Cases_on `compile_alloc_buffer 0 st` >> rename1 `compile_alloc_buffer 0 st = (buf,sa)` >>
      fs[Once comp_bind_pair] >>
      `cs_extends st sa /\ lowered_returns_linked (added_insts st sa)` by
        (drule added_insts_allocate >> strip_tac >>
         conj_tac >- metis_tac[exprLoweringPropsTheory.ci_mono_def] >>
         irule lowered_returns_linked_no_return >> simp[mk_inst_def]) >>
      `cs_extends sa st' /\ lowered_returns_linked (added_insts sa st')` by
        (drule added_insts_emit_inst >> strip_tac >>
         conj_tac >- metis_tac[exprLoweringPropsTheory.ci_mono_def] >>
         irule lowered_returns_linked_no_return >> simp[mk_inst_def]) >>
      metis_tac[added_insts_append, lowered_returns_linked_append]) >>
  PairCases_on `x'` >> fs[] >>
  metis_tac[o2_linked_fallback_body]
QED

Theorem o2_linked_external_fn_body:
  !static lbl package st x st'.
    external_fn_shape_mode_ok static (lbl,package) /\
    package_return_ok (lbl,package) /\
    loweringShapeDefs$shape_state st /\
    compile_external_fn_body package st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >> PairCases_on `package` >>
  rename1 `compile_external_fn_body (ce,pa,min_cds,pay,nr,key,ut,view,stmts,ret) st = (x,st')` >>
  fs[external_fn_shape_mode_ok_def, moduleLoweringTheory.compile_external_fn_body_def] >>
  Cases_on `compile_entry_checks min_cds pay st` >> Cases_on `q` >>
  rename1 `compile_entry_checks min_cds pay st = ((),checked)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  fs[Once moduleLoweringTheory.compile_external_function_body_def] >>
  Cases_on `compile_register_positional_args ce pa 4 checked` >>
  rename1 `compile_register_positional_args ce pa 4 checked = (cf,registered)` >>
  fs[Once comp_bind_pair] >>
  `shape_state checked /\ cs_extends st checked` by
    (mp_tac (Q.SPECL [`min_cds`,`pay`] (Q.INST [`VP` |-> `K T`] compile_entry_checks_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `cenv_shape_mode_ok (K T) static checked ce` by metis_tac[cenv_static_ok_shape_ok_mode] >>
  `shape_state registered /\ cs_extends checked registered /\
    cenv_shape_mode_ok (K T) static registered cf /\ cf.ce_return_pc = NONE` by
    (mp_tac (Q.SPECL [`pa`,`ce`,`4`] (Q.INST [`VP` |-> `K T`] compile_register_positional_args_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `body_return_ok cf stmts ret` by
    (strip_tac >>
     `cenv_return_bound_ok cf (case ret of SOME t => t | NONE => BaseT BoolT) <=>
      cenv_return_bound_ok ce (case ret of SOME t => t | NONE => BaseT BoolT)` suffices_by simp[] >>
     irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
     drule (cj 3 o2M2vReturnBoundHeadersScratchTheory.o2_return_fields_kept) >> simp[]) >>
  `cs_extends registered st'` by
    (mp_tac (Q.SPECL [`cf`,`nr`,`key`,`ut`,`view`,`stmts`,`ret`]
       (Q.INST [`VP` |-> `K T`] compile_guarded_body_env_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `lowered_returns_linked (added_insts st checked)` by
    metis_tac[lowered_returns_linked_no_return, o2_entry_checks_no_return] >>
  `lowered_returns_linked (added_insts checked registered)` by
    (irule lowered_returns_linked_no_return >>
     qspecl_then [`static`,`pa`,`ce`,`4`,`checked`,`cf`,`registered`]
       mp_tac o2_positional_args_no_return >> fs[combinTheory.K_DEF]) >>
  `lowered_returns_linked (added_insts registered st')` by
    (qspecl_then [`static`,`cf`,`nr`,`key`,`ut`,`view`,`stmts`,`ret`,`registered`,`x`,`st'`]
       mp_tac o2_linked_guarded_body >> fs[combinTheory.K_DEF]) >>
  `lowered_returns_linked (added_insts st registered) /\ cs_extends st registered` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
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
  rpt gen_tac >> strip_tac >>
  drule_all o2_selector_case_own_no_return >> strip_tac >>
  `lowered_returns_linked (added_insts s s')` by metis_tac[] >>
  rw[lowered_returns_linked_def] >>
  qpat_x_assum `lowered_returns_linked _` (mp_tac o REWRITE_RULE [lowered_returns_linked_def]) >>
  disch_then (qspecl_then [`inst`,`v`,`rest`] mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `d` >> simp[] >> metis_tac[]
QED

Theorem o2_linked_external_fn_bodies:
  !static fns st x st'.
    EVERY (external_fn_shape_mode_ok static) fns /\
    EVERY package_return_ok fns /\
    loweringShapeDefs$shape_state st /\
    compile_external_fn_bodies fns st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  gen_tac >> Induct >> rpt gen_tac >> strip_tac >> Cases_on `x`
  >- gvs[moduleLoweringTheory.compile_external_fn_bodies_def, compileEnvTheory.comp_return_def,
         added_insts_def, lowered_returns_linked_no_return] >>
  Cases_on `h` >> rename1 `compile_external_fn_bodies ((lbl,pkg)::fns) st = _` >>
  fs[moduleLoweringTheory.compile_external_fn_bodies_def] >>
  Cases_on `new_block lbl st` >> rename1 `new_block lbl st = (old,sc)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `compile_external_fn_body pkg sc` >> Cases_on `q` >>
  rename1 `compile_external_fn_body pkg sc = ((),sd)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  `shape_state sc /\ cs_extends st sc /\ added_insts st sc = []` by
    metis_tac[shape_state_new_block, compileEnvTheory.cs_extends_new_block, added_insts_new_block] >>
  `shape_state sd /\ cs_extends sc sd` by
    (drule (Q.INST [`VP` |-> `K T`] compile_external_fn_body_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `cs_extends sd st'` by
    (drule (Q.INST [`VP` |-> `K T`] compile_external_fn_bodies_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `lowered_returns_linked (added_insts sc sd) /\ lowered_returns_linked (added_insts sd st')` by
    (conj_tac
     >- (qspecl_then [`static`,`lbl`,`pkg`,`sc`,`()`,`sd`] mp_tac o2_linked_external_fn_body >> simp[]) >>
     metis_tac[]) >>
  `lowered_returns_linked (added_insts st sd) /\ cs_extends st sd` by
    metis_tac[added_insts_append, APPEND, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_fn_checks:
  !static selectors method_id external_fns st x st'.
    EVERY (\(sel,lbl). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\
    EVERY package_return_ok external_fns /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st method_id /\
    compile_linear_fn_checks method_id selectors external_fns st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  gen_tac >> Induct >> rpt gen_tac >> strip_tac >> Cases_on `x`
  >- gvs[moduleLoweringTheory.compile_linear_fn_checks_def, compileEnvTheory.comp_return_def,
         added_insts_def, lowered_returns_linked_no_return] >>
  PairCases_on `h` >> fs[moduleLoweringTheory.compile_linear_fn_checks_def] >>
  Cases_on `ALOOKUP external_fns h1`
  >- (fs[Once compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def, Once comp_bind_pair] >>
      metis_tac[]) >>
  rename1 `ALOOKUP external_fns lbl = SOME pkg` >>
  Cases_on `compile_selector_case method_id h0 lbl (compile_external_fn_body pkg) st` >> Cases_on `q` >>
  rename1 `compile_selector_case method_id sel lbl (compile_external_fn_body pkg) st = ((),sc)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  `external_fn_shape_mode_ok static (lbl,pkg) /\ package_return_ok (lbl,pkg)` by
    metis_tac[alistTheory.ALOOKUP_MEM, EVERY_MEM] >>
  `isPREFIX "fn_" lbl` by fs[] >>
  `jump_label_ok lbl` by simp[jump_label_ok_def] >>
  `~label_sfx "next" lbl` by
    (strip_tac >>
     `compiler_label lbl` by
       (fs[label_sfx_def, compiler_label_def, loweringStateRelDefsTheory.compiler_labels_future_def] >> metis_tac[]) >>
     drule compiler_label_prefix >> strip_tac >> gvs[]) >>
  `shape_mode_step (K T) static F jump_label_ok (K T) (compile_external_fn_body pkg) (\u st. T)` by
    metis_tac[compile_external_fn_body_shape_mode] >>
  `shape_state sc /\ plain_operand (K T) sc method_id /\ cs_extends st sc` by
    (qspecl_then [`method_id`,`sel`,`lbl`,`compile_external_fn_body pkg`] mp_tac
      (Q.INST [`VP` |-> `K T`] compile_selector_case_plain_shape_mode) >>
     fs[combinTheory.K_DEF] >> simp[shape_mode_step_def] >> disch_then drule >>
     simp[shape_mode_extends_def, shape_fresh_names_def]) >>
  `lowered_returns_linked (added_insts st sc)` by
    (irule (INST_TYPE [alpha |-> ``:unit``] o2_linked_selector_case) >> simp[] >>
     qexistsl_tac [`K T`,`compile_external_fn_body pkg`,`lbl`,`method_id`,`sel`,`static`] >>
     simp[shape_mode_stable_def] >> conj_tac
     >- (qx_genl_tac [`s0`,`s1`] >> strip_tac >>
         qspecl_then [`static`,`lbl`,`pkg`,`s0`,`()`,`s1`]
           mp_tac o2_linked_external_fn_body >> simp[]) >>
     fs[combinTheory.K_DEF]) >>
  `lowered_returns_linked (added_insts sc st')` by metis_tac[] >>
  `cs_extends sc st'` by
    (qspecl_then [`selectors`,`method_id`,`external_fns`] mp_tac
       (Q.INST [`VP` |-> `K T`] compile_linear_fn_checks_shape_mode) >>
     fs[] >> simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_external_groups:
  !static groups mid st jobs st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    EVERY group_return_ok groups /\
    loweringShapeDefs$shape_state st /\
    loweringShapeDefs$plain_operand (\v. T) st mid /\
    compile_external_groups mid groups st = (jobs,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  gen_tac >> Induct >> rpt gen_tac >> strip_tac
  >- gvs[moduleLoweringTheory.compile_external_groups_def, compileEnvTheory.comp_return_def,
         added_insts_def, lowered_returns_linked_no_return] >>
  Cases_on `h`
  >- (PairCases_on `p` >> Cases_on `p0` >>
      rename1 `compile_external_groups mid (ExternalSingle (sel,lbl,tz) (entry,pkg)::groups) st = _` >>
      fs[external_group_shape_mode_ok_def, moduleLoweringTheory.compile_external_groups_def,
         moduleLoweringTheory.external_group_case_def] >>
      Cases_on `compile_selector_case mid sel lbl (compile_external_fn_body pkg) st` >> Cases_on `q` >>
      rename1 `compile_selector_case mid sel lbl (compile_external_fn_body pkg) st = ((),sc)` >>
      fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
      `isPREFIX "fn_" lbl` by fs[] >>
      `jump_label_ok lbl` by simp[jump_label_ok_def] >>
      `~label_sfx "next" lbl` by
        (strip_tac >>
         `compiler_label lbl` by
           (fs[label_sfx_def, compiler_label_def, loweringStateRelDefsTheory.compiler_labels_future_def] >>
            metis_tac[]) >>
         drule compiler_label_prefix >> strip_tac >> gvs[]) >>
      `shape_mode_step (K T) static F jump_label_ok (K T) (compile_external_fn_body pkg) (\u st. T)` by
        metis_tac[compile_external_fn_body_shape_mode] >>
      `shape_state sc /\ plain_operand (K T) sc mid /\ cs_extends st sc` by
        (qspecl_then [`mid`,`sel`,`lbl`,`compile_external_fn_body pkg`] mp_tac
          (Q.INST [`VP` |-> `K T`] compile_selector_case_plain_shape_mode) >>
         fs[combinTheory.K_DEF] >> simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def, shape_fresh_names_def]) >>
      `lowered_returns_linked (added_insts st sc)` by
        (irule (INST_TYPE [alpha |-> ``:unit``] o2_linked_selector_case) >> simp[] >>
         qexistsl_tac [`K T`,`compile_external_fn_body pkg`,`lbl`,`mid`,`sel`,`static`] >>
         simp[shape_mode_stable_def] >> conj_tac
         >- (qx_genl_tac [`s0`,`s1`] >> strip_tac >>
             qspecl_then [`static`,`entry`,`pkg`,`s0`,`()`,`s1`]
               mp_tac o2_linked_external_fn_body >> simp[]) >>
         fs[combinTheory.K_DEF]) >>
      `lowered_returns_linked (added_insts sc st')` by metis_tac[] >>
      `cs_extends sc st'` by
        (drule_all (Q.INST [`VP` |-> `K T`] compile_external_groups_shape_mode) >>
         simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
      metis_tac[added_insts_append, lowered_returns_linked_append]) >>
  rename1 `compile_external_groups mid (ExternalDefaults common entries specs off::groups) st = _` >>
  fs[external_group_shape_mode_ok_def, moduleLoweringTheory.compile_external_groups_def,
     moduleLoweringTheory.external_group_case_def] >>
  Cases_on `compile_create_kwarg_allocas common.ec_env specs st` >>
  rename1 `compile_create_kwarg_allocas common.ec_env specs st = (vars,sc)` >>
  fs[Once comp_bind_pair] >>
  Cases_on `compile_group_entries mid entries common vars off sc` >> Cases_on `q` >>
  rename1 `compile_group_entries mid entries common vars off sc = ((),sd)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `compile_external_groups mid groups sd` >>
  fs[Once comp_bind_pair, compileEnvTheory.comp_return_def] >>
  `shape_state sc /\ shape_mode_extends (K T) static F compiler_label st sc /\
    kwarg_vars_shape_mode (K T) static sc vars` by
    (drule (Q.INST [`VP` |-> `K T`] compile_create_kwarg_allocas_shape_mode) >>
     disch_then (qspec_then `common.ec_env` mp_tac) >> simp[shape_mode_step_def] >>
     disch_then drule >> simp[]) >>
  `plain_operand (K T) sc mid` by metis_tac[plain_operand_mono_mode] >>
  `shape_state sd /\ shape_mode_extends (K T) static F jump_label_ok sc sd` by
    (qspecl_then [`entries`,`mid`,`common`,`vars`,`off`] mp_tac
       (Q.INST [`VP` |-> `K T`] compile_group_entries_shape_mode) >>
     fs[] >> simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `plain_operand (K T) sd mid` by metis_tac[plain_operand_mono_mode] >>
  `lowered_returns_linked (added_insts st sc) /\ lowered_returns_linked (added_insts sc sd) /\
    lowered_returns_linked (added_insts sd st')` by
    (conj_tac
     >- (irule lowered_returns_linked_no_return >>
         Q.ISPECL_THEN [`static`,`specs`,`common.ec_env`,`st`,`vars`,`sc`] mp_tac o2_create_kwarg_allocas_no_return >>
         simp[]) >>
     conj_tac
     >- (irule lowered_returns_linked_no_return >>
         qspecl_then [`static`,`entries`,`mid`,`common`,`vars`,`off`,`sc`,`()`,`sd`] mp_tac o2_group_entries_no_return >>
         fs[combinTheory.K_DEF]) >>
     fs[] >> metis_tac[]) >>
  `cs_extends sd st'` by
    (drule_all (Q.INST [`VP` |-> `K T`] compile_external_groups_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  fs[shape_mode_extends_def] >>
  `lowered_returns_linked (added_insts st sd) /\ cs_extends st sd` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_external_jobs:
  !static jobs st x st'.
    loweringShapeDefs$shape_state st /\
    EVERY (loweringShapeProps$external_job_shape_mode_ok (\v. T) static st) jobs /\
    EVERY job_return_ok jobs /\
    compile_external_jobs jobs st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  gen_tac >>
  `!internal LP a b js. shape_mode_extends (K T) static internal LP a b /\
     EVERY (external_job_shape_mode_ok (K T) static a) js ==>
     EVERY (external_job_shape_mode_ok (K T) static b) js` by
    (rpt gen_tac >> strip_tac >>
     qspec_then `js` mp_tac (Q.INST [`VP` |-> `K T`] external_jobs_shape_stable_mode) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  Induct >> rpt gen_tac >> strip_tac >> Cases_on `x`
  >- gvs[moduleLoweringTheory.compile_external_jobs_def, compileEnvTheory.comp_return_def,
         added_insts_def, lowered_returns_linked_no_return] >>
  Cases_on `h`
  >- (rename1 `compile_external_jobs (ExternalLegacyJob pkg::jobs) st = _` >>
      fs[external_job_shape_mode_ok_def, moduleLoweringTheory.compile_external_jobs_def,
         moduleLoweringTheory.external_job_case_def] >>
      Cases_on `compile_external_fn_bodies [pkg] st` >> Cases_on `q` >>
      rename1 `compile_external_fn_bodies [pkg] st = ((),sc)` >>
      fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
      `shape_state sc /\ shape_mode_extends (K T) static F jump_label_ok st sc` by
        (qspecl_then [`[pkg]`] mp_tac (Q.INST [`VP` |-> `K T`] compile_external_fn_bodies_shape_mode) >>
         simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
      `EVERY (external_job_shape_mode_ok (K T) static sc) jobs` by metis_tac[] >>
      `lowered_returns_linked (added_insts st sc) /\ lowered_returns_linked (added_insts sc st')` by
        (conj_tac >- (qspecl_then [`static`,`[pkg]`,`st`,`()`,`sc`] mp_tac o2_linked_external_fn_bodies >> simp[]) >>
         metis_tac[]) >>
      `cs_extends sc st'` by
        (qspec_then `jobs` mp_tac (Q.INST [`VP` |-> `K T`] compile_external_jobs_shape_mode) >>
         simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
      fs[shape_mode_extends_def] >> metis_tac[added_insts_append, lowered_returns_linked_append]) >>
  rename1 `compile_external_jobs (ExternalCommonJob common vars::jobs) st = _` >>
  `EVERY group_job_label_ok (ExternalCommonJob common vars::jobs)` by
    (qpat_x_assum `EVERY (external_job_shape_mode_ok _ _ _) _` mp_tac >>
     simp[EVERY_MEM] >> strip_tac >> conj_tac
     >- fs[group_job_label_ok_def, external_job_shape_mode_ok_def, external_common_shape_mode_ok_def, jump_label_ok_not_internal] >>
     rpt strip_tac >> rename1 `MEM job jobs` >>
     qpat_x_assum `!e. MEM e jobs ==> _` (qspec_then `job` mp_tac) >> simp[] >>
     Cases_on `job` >> fs[group_job_label_ok_def, external_job_shape_mode_ok_def]
     >- (PairCases_on `p` >> fs[external_fn_shape_mode_ok_def] >>
         strip_tac >> irule jump_label_ok_not_internal >> fs[jump_label_ok_def]) >>
     fs[external_common_shape_mode_ok_def, jump_label_ok_not_internal]) >>
  mp_tac (Q.INST [`pre` |-> `[]:external_job list`,`common` |-> `common`,`kwvars` |-> `vars`,
    `post` |-> `jobs`,`sa` |-> `st`,`sb` |-> `st'`] compile_external_common_job_interval) >>
  fs[CONJUNCT1 moduleLoweringTheory.compile_external_jobs_def, compileEnvTheory.comp_return_def] >> strip_tac >>
  `shape_state entry /\ shape_mode_extends (K T) static F jump_label_ok st entry` by
    (qspecl_then [`F`,`jump_label_ok`,`K T`,`common.ec_common_label`] mp_tac
       (Q.INST [`VP` |-> `K T`] shape_step_new_block_mode) >>
     fs[external_job_shape_mode_ok_def, external_common_shape_mode_ok_def, jump_label_ok_not_internal,
        shape_mode_stable_def, shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `EVERY (external_job_shape_mode_ok (K T) static entry) (ExternalCommonJob common vars::jobs)` by
    (qpat_x_assum `!internal LP a b js. _`
       (qspecl_then [`F`,`jump_label_ok`,`st`,`entry`,`ExternalCommonJob common vars::jobs`] mp_tac) >>
     fs[combinTheory.K_DEF]) >>
  fs[external_job_shape_mode_ok_def, external_common_shape_mode_ok_def, moduleLoweringTheory.external_job_case_def] >>
  `cenv_shape_mode_ok (K T) static entry (compile_register_kwarg_vars common.ec_env vars) /\
    (compile_register_kwarg_vars common.ec_env vars).ce_return_pc = NONE` by
    metis_tac[cenv_static_ok_shape_ok_mode, compile_register_kwarg_vars_shape_mode] >>
  `shape_state registered /\ shape_mode_extends (K T) static F compiler_label entry registered /\
    cenv_shape_mode_ok (K T) static registered cenv /\ cenv.ce_return_pc = NONE` by
    (qspecl_then [`common.ec_pos_args`,`compile_register_kwarg_vars common.ec_env vars`,`4`] mp_tac
       (Q.INST [`VP` |-> `K T`] compile_register_positional_args_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `shape_state done /\ shape_mode_extends (K T) static F compiler_label registered done` by
    (qspecl_then [`cenv`,`common.ec_nonreentrant`,`common.ec_nkey`,`common.ec_transient`,
       `common.ec_view`,`common.ec_body`,`common.ec_return`] mp_tac
       (Q.INST [`VP` |-> `K T`] compile_guarded_body_env_shape_mode) >>
     fs[] >> simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `EVERY (external_job_shape_mode_ok (K T) static registered) jobs` by metis_tac[] >>
  `EVERY (external_job_shape_mode_ok (K T) static done) jobs` by metis_tac[] >>
  `lowered_returns_linked (added_insts entry registered)` by
    metis_tac[lowered_returns_linked_no_return, o2_positional_args_no_return] >>
  `!ty. cenv_return_bound_ok cenv ty <=> cenv_return_bound_ok common.ec_env ty` by
    (gen_tac >>
     `cenv_return_bound_ok cenv ty <=>
        cenv_return_bound_ok (compile_register_kwarg_vars common.ec_env vars) ty` by
       (irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
        drule (cj 3 o2M2vReturnBoundHeadersScratchTheory.o2_return_fields_kept) >> simp[]) >>
     asm_rewrite_tac [] >>
     irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
     simp[cj 5 o2M2vReturnBoundHeadersScratchTheory.o2_return_fields_kept]) >>
  `body_return_ok cenv common.ec_body common.ec_return` by fs[] >>
  `lowered_returns_linked (added_insts registered done)` by
    (qspecl_then [`static`,`cenv`,`common.ec_nonreentrant`,`common.ec_nkey`,`common.ec_transient`,
       `common.ec_view`,`common.ec_body`,`common.ec_return`,`registered`,`()`,`done`]
       mp_tac o2_linked_guarded_body >> fs[combinTheory.K_DEF]) >>
  `lowered_returns_linked (added_insts done st')` by metis_tac[] >>
  `added_insts st entry = []` by metis_tac[added_insts_new_block] >>
  `lowered_returns_linked (added_insts st registered) /\ cs_extends st registered` by
    metis_tac[added_insts_append, APPEND, compileEnvTheory.cs_extends_trans] >>
  `lowered_returns_linked (added_insts st done) /\ cs_extends st done` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_group_dispatch:
  !static groups fallback st jobs st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    EVERY group_return_ok groups /\
    jump_label_ok fallback /\
    ~label_sfx "dispatch" fallback /\
    loweringShapeDefs$shape_state st /\
    compile_group_dispatch_linear groups fallback st = (jobs,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >>
  fs[moduleLoweringTheory.compile_group_dispatch_linear_def] >>
  Cases_on `compile_linear_dispatch_prefix fallback st` >>
  rename1 `compile_linear_dispatch_prefix fallback st = (mid,sd)` >>
  fs[Once comp_bind_pair] >>
  Cases_on `compile_external_groups mid groups sd` >>
  rename1 `compile_external_groups mid groups sd = (js,sx)` >>
  fs[Once comp_bind_pair, Once compileEnvTheory.comp_ignore_bind_def] >>
  Cases_on `emit_inst JMP [Label fallback] [] sx` >> Cases_on `q` >>
  fs[Once comp_bind_pair, compileEnvTheory.comp_return_def] >>
  `shape_state sd /\ plain_operand (K T) sd mid /\ cs_extends st sd` by
    (drule_all (Q.INST [`VP` |-> `K T`] compile_linear_dispatch_prefix_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `cs_extends sd sx` by
    (drule_all (Q.INST [`VP` |-> `K T`] compile_external_groups_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `lowered_returns_linked (added_insts st sd) /\ lowered_returns_linked (added_insts sd sx)` by
    metis_tac[lowered_returns_linked_no_return, o2_dispatch_prefix_no_return, o2_linked_external_groups] >>
  `lowered_returns_linked (added_insts sx st') /\ cs_extends sx st'` by
    (drule added_insts_emit_inst >> simp[mk_inst_def, lowered_returns_linked_no_return] >>
     metis_tac[cs_extends_emit_inst]) >>
  `lowered_returns_linked (added_insts st sx) /\ cs_extends st sx` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_runtime_entry:
  !static selectors external_fns fallback_fn bucket_count fn_metadata_bytes
   dense_buckets entry_info st x st'.
    EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) selectors /\
    EVERY (external_fn_shape_mode_ok static) external_fns /\
    EVERY package_return_ok external_fns /\
    fallback_shape_mode_ok static fallback_fn /\
    fallback_return_ok fallback_fn /\
    loweringShapeDefs$shape_state st /\
    compile_generate_runtime selectors external_fns [] fallback_fn Linear
      bucket_count fn_metadata_bytes dense_buckets entry_info st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >> Cases_on `x` >>
  drule compile_runtime_entry_intervals >> strip_tac >>
  fs[CONJUNCT1 moduleLoweringTheory.compile_internal_fn_bodies_def, compileEnvTheory.comp_return_def] >>
  `shape_state sf /\ compiler_label fl /\ label_sfx "fallback" fl` by
    (mp_tac (Q.SPECL [`F`, `jump_label_ok`, `K T`, `"fallback"`]
       (Q.INST [`VP` |-> `K T`] shape_step_fresh_label_sfx_mode)) >>
     simp[shape_mode_stable_def, shape_mode_step_def, shape_fresh_names_unrestricted] >>
     disch_then drule >> simp[]) >>
  `jump_label_ok fl /\ ~label_sfx "dispatch" fl` by
    (simp[jump_label_ok_def] >> strip_tac >>
     mp_tac (Q.INST [`s1` |-> `"fallback"`, `l1` |-> `fl`, `s2` |-> `"dispatch"`, `l2` |-> `fl`] label_sfx_distinct) >> simp[]) >>
  `shape_state sd /\ plain_operand (K T) sd mid` by
    (drule_all (Q.INST [`VP` |-> `K T`] compile_linear_dispatch_prefix_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `EVERY (\(sel,lbl). isPREFIX "fn_" lbl) (MAP (\(sel,lbl,tag). (sel,lbl)) selectors)` by
    (fs[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM selector selectors` >> PairCases_on `selector` >> fs[] >> res_tac >> fs[]) >>
  `shape_state sx /\ cs_extends sd sx` by
    (drule_all (Q.INST [`VP` |-> `K T`] compile_linear_fn_checks_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >>
     simp[shape_mode_extends_def]) >>
  `shape_state jump` by
    (mp_tac (Q.SPECL [`F`,`jump_label_ok`,`K T`,`JMP`,`[Label fl]`,`[]`]
       (Q.INST [`VP` |-> `K T`] shape_step_emit_inst_guarded_mode)) >>
     simp[shape_mode_stable_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def,
          lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def,
          inst_shape_ok_def, inst_jump_labels_ok_def, is_param_opcode_def,
          is_read0_opcode_def, label_positions_ok_def] >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `shape_state sn` by metis_tac[shape_state_new_block] >>
  `cs_extends sx jump /\ cs_extends jump sn` by metis_tac[cs_extends_emit_inst, compileEnvTheory.cs_extends_new_block] >>
  `lowered_returns_linked (added_insts sf sd) /\
   lowered_returns_linked (added_insts sd sx) /\
   lowered_returns_linked (added_insts sn st')` by
    metis_tac[lowered_returns_linked_no_return, o2_dispatch_prefix_no_return,
              o2_linked_fn_checks, o2_linked_fallback_or_revert] >>
  `added_insts st sf = [] /\ added_insts jump sn = []` by
    metis_tac[added_insts_fresh_label, added_insts_new_block] >>
  `lowered_returns_linked (added_insts sx jump)` by
    (drule added_insts_emit_inst >> simp[mk_inst_def, lowered_returns_linked_no_return]) >>
  `lowered_returns_linked (added_insts st sd)` by
    metis_tac[added_insts_append, APPEND, compileEnvTheory.cs_extends_fresh_label] >>
  `lowered_returns_linked (added_insts st sx) /\ cs_extends st sx` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans, compileEnvTheory.cs_extends_fresh_label] >>
  `lowered_returns_linked (added_insts st jump) /\ cs_extends st jump` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  `lowered_returns_linked (added_insts st sn) /\ cs_extends st sn` by
    metis_tac[added_insts_append, APPEND_NIL, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_grouped_runtime_entry:
  !static groups fallback_fn st x st'.
    EVERY (external_group_shape_mode_ok static) groups /\
    EVERY group_return_ok groups /\
    fallback_shape_mode_ok static fallback_fn /\
    fallback_return_ok fallback_fn /\
    loweringShapeDefs$shape_state st /\
    compile_generate_grouped_runtime groups [] fallback_fn st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >> Cases_on `x` >>
  `EVERY group_entry_labels_ok groups` by
    (fs[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM g groups` >>
     qpat_x_assum `!e. MEM e groups ==> external_group_shape_mode_ok static e`
       (qspec_then `g` mp_tac) >> simp[] >>
     Cases_on `g`
     >- (PairCases_on `p` >> PairCases_on `p0` >>
         simp_tac std_ss [external_group_shape_mode_ok_def, external_fn_shape_mode_ok_def,
              group_entry_labels_ok_def, pairTheory.FST, pairTheory.SND] >> metis_tac[jump_label_ok_not_internal, jump_label_ok_def]) >>
     simp_tac std_ss [external_group_shape_mode_ok_def, external_common_shape_mode_ok_def,
          group_entry_labels_ok_def, EVERY_MEM, jump_label_ok_not_internal] >>
     rpt strip_tac >> rename1 `(\(sel,lbl,mc,k). ~internal_label_ok lbl) entry` >> PairCases_on `entry` >>
     full_simp_tac std_ss [] >> res_tac >> full_simp_tac std_ss [] >>
     metis_tac[jump_label_ok_not_internal, jump_label_ok_def]) >>
  drule_all compile_grouped_runtime_entry_layout >> strip_tac >>
  `shape_state sf /\ compiler_label fl /\ label_sfx "fallback" fl` by
    (mp_tac (Q.SPECL [`F`, `jump_label_ok`, `K T`, `"fallback"`]
       (Q.INST [`VP` |-> `K T`] shape_step_fresh_label_sfx_mode)) >>
     simp[shape_mode_stable_def, shape_mode_step_def, shape_fresh_names_unrestricted] >>
     disch_then drule >> simp[]) >>
  `jump_label_ok fl /\ ~label_sfx "dispatch" fl` by
    (simp[jump_label_ok_def] >> strip_tac >>
     mp_tac (Q.INST [`s1` |-> `"fallback"`, `l1` |-> `fl`, `s2` |-> `"dispatch"`, `l2` |-> `fl`] label_sfx_distinct) >> simp[]) >>
  `shape_state sd /\ EVERY (external_job_shape_mode_ok (K T) static sd) jobs` by
    (drule_all (Q.INST [`VP` |-> `K T`] compile_group_dispatch_linear_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `EVERY job_return_ok jobs` by
    metis_tac[o2M2vReturnBoundHeadersScratchTheory.o2_group_jobs_return_ok] >>
  `shape_state sx` by
    (mp_tac (Q.SPEC `jobs` (Q.INST [`VP` |-> `K T`] compile_external_jobs_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `shape_state sn` by metis_tac[shape_state_new_block] >>
  `cs_extends st sf /\ cs_extends sx sn` by
    metis_tac[compileEnvTheory.cs_extends_fresh_label, compileEnvTheory.cs_extends_new_block] >>
  `cs_extends sn st'` by
    (Cases_on `fallback_fn`
     >- (fs[] >> metis_tac[compile_empty_revert_labels, pairTheory.SND]) >>
     PairCases_on `x` >> fs[] >> metis_tac[compile_fallback_body_labels, pairTheory.SND]) >>
  `lowered_returns_linked (added_insts sf sd) /\
   lowered_returns_linked (added_insts sd sx) /\
   lowered_returns_linked (added_insts sn st')` by
    metis_tac[o2_linked_group_dispatch, o2_linked_external_jobs, o2_linked_fallback_or_revert] >>
  `added_insts st sf = [] /\ added_insts sx sn = []` by
    metis_tac[added_insts_fresh_label, added_insts_new_block] >>
  `lowered_returns_linked (added_insts st sd) /\ cs_extends st sd` by
    metis_tac[added_insts_append, APPEND, compileEnvTheory.cs_extends_trans] >>
  `lowered_returns_linked (added_insts st sx) /\ cs_extends st sx` by
    metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  `lowered_returns_linked (added_insts st sn) /\ cs_extends st sn` by
    metis_tac[added_insts_append, APPEND_NIL, compileEnvTheory.cs_extends_trans] >>
  metis_tac[added_insts_append, lowered_returns_linked_append]
QED

Theorem o2_linked_constructor_entry:
  !static runtime_size immutables_len args data_size cenv body is_payable is_nr
   nkey use_trans st x st'.
    cenv_static_mode_ok static cenv /\
    cenv.ce_return_pc = NONE /\
    ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
    (static ==> ~EXISTS stmt_has_extend body) /\
    cenv_return_bound_ok cenv NoneT /\
    loweringShapeDefs$shape_state st /\
    compile_generate_deploy T runtime_size immutables_len args data_size []
      cenv body is_payable is_nr nkey use_trans st = (x,st') ==>
    lowered_returns_linked (added_insts st st')
Proof
  rpt gen_tac >> strip_tac >> Cases_on `x` >>
  fs[moduleLoweringTheory.compile_generate_deploy_def] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind paycode _ st = _` >>
  Cases_on `paycode st` >> Cases_on `q` >>
  rename1 `paycode st = ((),paid)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  qmatch_asmsub_abbrev_tac `comp_bind immcode _ paid = _` >>
  Cases_on `immcode paid` >> rename1 `immcode paid = (imm,allocated)` >>
  fs[Once comp_bind_pair] >>
  qmatch_asmsub_abbrev_tac `comp_bind regcode _ allocated = _` >>
  Cases_on `regcode allocated` >> rename1 `regcode allocated = (ce,registered)` >>
  fs[Once comp_bind_pair] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind lockcode _ registered = _` >>
  Cases_on `lockcode registered` >> Cases_on `q` >> rename1 `lockcode registered = ((),locked)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `fresh_label "ctor_exit" locked` >> rename1 `fresh_label "ctor_exit" locked = (lbl,labeled)` >>
  fs[Once comp_bind_pair] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind bodycode _ labeled = _` >>
  Cases_on `bodycode labeled` >> Cases_on `q` >> rename1 `bodycode labeled = ((),bodied)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  fs[Once comp_bind_pair, compileEnvTheory.comp_get_def] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind jumpcode _ bodied = _` >>
  Cases_on `jumpcode bodied` >> Cases_on `q` >> rename1 `jumpcode bodied = ((),jumped)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `new_block lbl jumped` >> rename1 `new_block lbl jumped = (old,blocked)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  qmatch_asmsub_abbrev_tac `comp_ignore_bind unlockcode _ blocked = _` >>
  Cases_on `unlockcode blocked` >> Cases_on `q` >> rename1 `unlockcode blocked = ((),unlocked)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair] >>
  Cases_on `compile_constructor_epilogue runtime_size immutables_len imm unlocked` >> Cases_on `q` >>
  rename1 `compile_constructor_epilogue runtime_size immutables_len imm unlocked = ((),finished)` >>
  fs[Once compileEnvTheory.comp_ignore_bind_def, Once comp_bind_pair,
     CONJUNCT1 moduleLoweringTheory.compile_internal_fn_bodies_def, compileEnvTheory.comp_return_def] >>
  `!a b opc ops v. shape_state a /\ emit_op opc ops a = (v,b) /\
       (opc = CALLVALUE /\ ops = [] \/ opc = ISZERO /\ ?p. ops = [p] /\ plain_operand (K T) a p) ==>
       shape_state b /\ cs_extends a b /\ plain_operand (K T) b v /\
       lowered_returns_linked (added_insts a b)` by
    (rpt gen_tac >> strip_tac >>
     `shape_mode_step (K T) static F compiler_label (\st. T /\ EVERY (label_or_plain (K T) st) ops)
        (emit_op opc ops) (\x st. T /\ plain_operand (K T) st x)` by
       (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`opc`,`ops`]
         (Q.INST [`VP` |-> `K T`] shape_step_emit_op_singleton)) >>
        fs[shape_mode_stable_def, lowered_inst_mode_ok_def,
           raw_opcode_ok_def, inst_shape_ok_def, inst_jump_labels_ok_def, mk_inst_def,
           is_read0_opcode_def, label_positions_ok_def, is_param_opcode_def, is_terminator_def, plain_operand_def]) >>
     qpat_x_assum `shape_mode_step _ _ _ _ _ (emit_op _ _) _`
       (mp_tac o REWRITE_RULE [shape_mode_step_def]) >>
     disch_then (qspecl_then [`a`,`v`,`b`] mp_tac) >>
     fs[shape_mode_extends_def, label_or_plain_def] >> strip_tac >>
     drule added_insts_emit_op >> simp[mk_inst_def] >> strip_tac >>
     irule lowered_returns_linked_no_return >> fs[]) >>
  `shape_state paid /\ cs_extends st paid /\ lowered_returns_linked (added_insts st paid)` by
    (Cases_on `is_payable`
     >- fs[Abbr `paycode`, compileEnvTheory.comp_return_def, compileEnvTheory.cs_extends_refl,
           added_insts_def, lowered_returns_linked_no_return] >>
     fs[Abbr `paycode`] >> Cases_on `emit_op CALLVALUE [] st` >>
     rename1 `emit_op CALLVALUE [] st = (cv,cvst)` >> fs[Once comp_bind_pair] >>
     Cases_on `emit_op ISZERO [cv] cvst` >> rename1 `emit_op ISZERO [cv] cvst = (nz,nzst)` >>
     fs[Once comp_bind_pair] >>
     `shape_state cvst /\ cs_extends st cvst /\ plain_operand (K T) cvst cv /\
       lowered_returns_linked (added_insts st cvst)` by metis_tac[] >>
     `shape_state nzst /\ cs_extends cvst nzst /\ plain_operand (K T) nzst nz /\
       lowered_returns_linked (added_insts cvst nzst)` by metis_tac[] >>
     `shape_state paid /\ cs_extends nzst paid` by
       (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`ASSERT`,`[nz]`]
          (Q.INST [`VP` |-> `K T`] shape_step_emit_void_mode)) >>
        simp[shape_mode_stable_def, lowered_inst_mode_ok_def, raw_opcode_ok_def, inst_shape_ok_def,
             inst_jump_labels_ok_def, mk_inst_def, is_read0_opcode_def, label_positions_ok_def,
             is_param_opcode_def, is_terminator_def, plain_operand_def, label_or_plain_def, shape_mode_step_def] >>
        fs[plain_operand_def] >>
        disch_then (qspecl_then [`nzst`,`paid`] mp_tac) >> fs[shape_mode_extends_def]) >>
     `lowered_returns_linked (added_insts nzst paid)` by
       (drule added_insts_emit_void >> simp[mk_inst_def, lowered_returns_linked_no_return]) >>
     `lowered_returns_linked (added_insts st nzst) /\ cs_extends st nzst` by
       metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
     metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans]) >>
  `shape_state allocated /\ cs_extends paid allocated /\ plain_operand (K T) allocated imm /\
    lowered_returns_linked (added_insts paid allocated)` by
    (Cases_on `immutables_len > 0`
     >- (fs[Abbr `immcode`] >> Cases_on `compile_fixed_region_with_id immutables_len paid` >>
         rename1 `compile_fixed_region_with_id immutables_len paid = (p,allocst)` >>
         fs[comp_bind_pair, compileEnvTheory.comp_return_def] >>
         `shape_state allocated /\ cs_extends paid allocated /\ plain_operand (K T) allocated imm` by
           (mp_tac (Q.SPEC `immutables_len` (Q.INST [`VP` |-> `K T`] deploy_fixed_region_plain_mode)) >>
            simp[shape_mode_step_def] >> disch_then drule >> fs[shape_mode_extends_def]) >>
         simp[] >> irule lowered_returns_linked_no_return >>
         mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts paid)`,
                        `st` |-> `paid`, `sz` |-> `immutables_len`] outcomes_free_fixed_region) >>
         fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
     gvs[Abbr `immcode`, compileEnvTheory.comp_return_def, compileEnvTheory.cs_extends_refl,
        added_insts_def, lowered_returns_linked_no_return, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  `cenv_shape_mode_ok (K T) static allocated
     (cenv with ce_imm_alloca := if immutables_len > 0 then SOME imm else NONE)` by
    (irule cenv_shape_ok_install_imm_alloca_mode >>
     simp[cenv_static_ok_shape_ok_mode] >> Cases_on `immutables_len > 0` >> fs[]) >>
  `shape_state registered /\ shape_mode_extends (K T) static F compiler_label allocated registered /\
    cenv_shape_mode_ok (K T) static registered ce /\ ce.ce_return_pc = NONE /\
    lowered_returns_linked (added_insts allocated registered)` by
    (fs[Abbr `regcode`] >>
     `shape_state registered /\ shape_mode_extends (K T) static F compiler_label allocated registered /\
       cenv_shape_mode_ok (K T) static registered ce /\ ce.ce_return_pc = NONE` by
       (mp_tac (Q.SPECL [`args`,`cenv with ce_imm_alloca := if immutables_len > 0 then SOME imm else NONE`,
          `0`,`data_size`] (Q.INST [`VP` |-> `K T`] ctorRegisterShapeTheory.compile_register_constructor_args_shape_mode)) >>
        simp[shape_mode_step_def] >> disch_then drule >> fs[]) >>
     simp[] >> irule lowered_returns_linked_no_return >>
     mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts allocated)`]
       outcomes_free_register_constructor_args) >>
     simp[] >>
     disch_then (qspecl_then [`args`,`cenv with ce_imm_alloca := if immutables_len > 0 then SOME imm else NONE`,
          `0`,`data_size`,`allocated`] mp_tac) >>
     fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
  Cases_on `cenv.ce_nonreentrant` >> PairCases_on `r` >>
  `shape_state locked /\ shape_mode_extends (K T) static F compiler_label registered locked /\
    lowered_returns_linked (added_insts registered locked)` by
    (Cases_on `is_nr`
     >- (fs[Abbr `lockcode`] >>
         mp_tac (Q.SPECL [`F`,`compiler_label`,`nkey`,`use_trans`,`r2`]
           (Q.INST [`VP` |-> `K T`] compile_nonreentrant_lock_shape_mode)) >>
         simp[shape_mode_step_def] >> disch_then drule >> simp[] >>
         strip_tac >> simp[] >> irule lowered_returns_linked_no_return >>
         mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts registered)`,
              `key` |-> `nkey`, `trans` |-> `use_trans`, `view` |-> `r2`, `s` |-> `registered`]
           (CONJUNCT1 outcomes_free_nonreentrant)) >>
         fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
     gvs[Abbr `lockcode`, compileEnvTheory.comp_return_def, shape_extends_refl_mode,
        added_insts_def, lowered_returns_linked_no_return]) >>
  `shape_state labeled /\ shape_mode_extends (K T) static F compiler_label locked labeled /\ compiler_label lbl` by
    (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`"ctor_exit"`]
       (Q.INST [`VP` |-> `K T`] shape_step_fresh_label_mode)) >>
     simp[shape_mode_stable_def, shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `cenv_shape_mode_ok (K T) static labeled ce` by
    (mp_tac (Q.SPEC `ce` (Q.INST [`VP` |-> `K T`] cenv_shape_ok_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  `cenv_shape_mode_ok (K T) static labeled (ce with ce_ctor_exit_label := SOME lbl)` by
    (fs[cenv_shape_mode_ok_def, jump_label_ok_def] >> metis_tac[]) >>
  `cenv_return_bound_ok (ce with ce_ctor_exit_label := SOME lbl) NoneT` by
    (`cenv_return_bound_ok (ce with ce_ctor_exit_label := SOME lbl) NoneT <=>
       cenv_return_bound_ok cenv NoneT` suffices_by simp[] >>
     irule o2M2vReturnBoundHeadersScratchTheory.cenv_return_bound_ok_frame >>
     fs[Abbr `regcode`] >>
     drule (cj 4 o2M2vReturnBoundHeadersScratchTheory.o2_return_fields_kept) >> simp[]) >>
  `shape_state bodied /\ shape_mode_extends (K T) static F compiler_label labeled bodied /\
    lowered_returns_linked (added_insts labeled bodied)` by
    (fs[Abbr `bodycode`] >>
     `shape_state bodied /\ shape_mode_extends (K T) static F compiler_label labeled bodied` by
       (mp_tac (Q.SPECL [`ce with ce_ctor_exit_label := SOME lbl`,`NoLoop`,`NoneT`,`body'`]
           (Q.INST [`VP` |-> `K T`] (CONJUNCT2 compile_stmt_shape_mode))) >>
         simp[shape_mode_step_def, loop_ctx_shape_ok_def] >> disch_then drule >> fs[]) >>
     simp[] >> mp_tac (Q.SPECL [`static`,`ce with ce_ctor_exit_label := SOME lbl`,`NoLoop`,
       `NoneT`,`body'`,`labeled`,`()`,`bodied`] (CONJUNCT1 o2_lowered_returns_linked)) >>
     fs[loop_ctx_shape_ok_def, combinTheory.K_DEF]) >>
  `shape_state jumped /\ shape_mode_extends (K T) static F compiler_label bodied jumped /\
    lowered_returns_linked (added_insts bodied jumped)` by
    (Cases_on `block_is_terminated bodied`
     >- gvs[Abbr `jumpcode`, compileEnvTheory.comp_return_def, shape_extends_refl_mode,
           added_insts_def, lowered_returns_linked_no_return] >>
     fs[Abbr `jumpcode`] >>
     `shape_state jumped /\ shape_mode_extends (K T) static F compiler_label bodied jumped` by
       (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`JMP`,`[Label lbl]`,`[]`]
          (Q.INST [`VP` |-> `K T`] shape_step_emit_inst_guarded_mode)) >>
        simp[shape_mode_stable_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def,
             lowered_inst_mode_ok_def, mk_inst_def, raw_opcode_ok_def, inst_shape_ok_def,
             inst_jump_labels_ok_def, is_param_opcode_def, is_read0_opcode_def, label_positions_ok_def,
             jump_label_ok_def] >>
        simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
     simp[] >> drule added_insts_emit_inst >> simp[mk_inst_def, lowered_returns_linked_no_return]) >>
  `shape_state blocked /\ shape_mode_extends (K T) static F compiler_label jumped blocked` by
    (mp_tac (Q.SPECL [`F`,`compiler_label`,`K T`,`lbl`]
       (Q.INST [`VP` |-> `K T`] shape_step_new_block_mode)) >>
     simp[shape_mode_stable_def, compiler_label_not_internal, shape_mode_step_def] >>
     disch_then drule >> simp[]) >>
  `shape_state unlocked /\ shape_mode_extends (K T) static F compiler_label blocked unlocked /\
    lowered_returns_linked (added_insts blocked unlocked)` by
    (Cases_on `is_nr`
     >- (fs[Abbr `unlockcode`] >>
         mp_tac (Q.SPECL [`F`,`compiler_label`,`nkey`,`use_trans`,`r2`]
           (Q.INST [`VP` |-> `K T`] compile_nonreentrant_unlock_shape_mode)) >>
         simp[shape_mode_step_def] >> disch_then drule >> simp[] >>
         strip_tac >> simp[] >> irule lowered_returns_linked_no_return >>
         mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURN`, `prefix_len` |-> `LENGTH (state_insts blocked)`,
              `key` |-> `nkey`, `trans` |-> `use_trans`, `view` |-> `r2`, `s` |-> `blocked`]
           (CONJUNCT2 outcomes_free_nonreentrant)) >>
         fs[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def]) >>
     gvs[Abbr `unlockcode`, Abbr `lockcode`, compileEnvTheory.comp_return_def, shape_extends_refl_mode,
        added_insts_def, lowered_returns_linked_no_return]) >>
  `shape_mode_extends (K T) static F compiler_label allocated unlocked` by
    metis_tac[shape_extends_trans_mode] >>
  `plain_operand (K T) unlocked imm` by metis_tac[plain_operand_mono_mode] >>
  `cs_extends unlocked finished` by
    (mp_tac (Q.SPECL [`runtime_size`,`immutables_len`,`imm`]
       (Q.INST [`VP` |-> `K T`] ctorShapePropsTheory.compile_constructor_epilogue_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[shape_mode_extends_def]) >>
  `lowered_returns_linked (added_insts unlocked finished)` by
    metis_tac[CONJUNCT2 o2_lowered_returns_linked] >>
  `added_insts locked labeled = [] /\ added_insts jumped blocked = []` by
    metis_tac[added_insts_fresh_label, added_insts_new_block] >>
  fs[shape_mode_extends_def] >>
  `!a b c. cs_extends a b /\ cs_extends b c /\ lowered_returns_linked (added_insts a b) /\
            lowered_returns_linked (added_insts b c) ==>
            cs_extends a c /\ lowered_returns_linked (added_insts a c)` by
     metis_tac[added_insts_append, lowered_returns_linked_append, compileEnvTheory.cs_extends_trans] >>
  `cs_extends st allocated /\ lowered_returns_linked (added_insts st allocated)` by metis_tac[] >>
  `cs_extends st registered /\ lowered_returns_linked (added_insts st registered)` by metis_tac[] >>
  `cs_extends st locked /\ lowered_returns_linked (added_insts st locked)` by metis_tac[] >>
  `cs_extends st labeled /\ lowered_returns_linked (added_insts st labeled)` by
     metis_tac[added_insts_append, APPEND_NIL, compileEnvTheory.cs_extends_trans] >>
  `cs_extends st bodied /\ lowered_returns_linked (added_insts st bodied)` by metis_tac[] >>
  `cs_extends st jumped /\ lowered_returns_linked (added_insts st jumped)` by metis_tac[] >>
  `cs_extends st blocked /\ lowered_returns_linked (added_insts st blocked)` by
     metis_tac[added_insts_append, APPEND_NIL, compileEnvTheory.cs_extends_trans] >>
  `cs_extends st unlocked /\ lowered_returns_linked (added_insts st unlocked)` by metis_tac[] >>
  metis_tac[]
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
      drule_all o2M2vReturnBoundHeadersScratchTheory.o2_runtime_packages_return_ok >> strip_tac >>
      Cases_on `EXISTS (external_has_defaults o SND) exts`
      >- (drule_all lowered_runtime_generator >> fs[] >> strip_tac >>
          drule compile_grouped_runtime_cut >> strip_tac >>
          qmatch_asmsub_abbrev_tac `compile_generate_grouped_runtime gs [] fpkg _` >>
          qmatch_asmsub_abbrev_tac `compile_internal_fn_bodies ps entry` >>
          `EVERY (external_group_shape_mode_ok F) gs /\ fallback_shape_mode_ok F fpkg` by
            simp[Abbr `gs`, Abbr `fpkg`, EVERY_MAP, packaged_shape_ok] >>
          `EVERY group_return_ok gs /\ fallback_return_ok fpkg` by
            simp[Abbr `gs`, Abbr `fpkg`] >>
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
      `EVERY package_return_ok eps /\ fallback_return_ok fpkg` by
        simp[Abbr `eps`, Abbr `fpkg`] >>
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
      drule_then assume_tac o2M2vReturnBoundHeadersScratchTheory.o2_constructor_package_return_ok >>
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

Theorem o2_lowered_fn_returns_linked:
  !deploy layouts target mods art exps rp rbc unit fn.
    check_contract deploy layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    MEM fn unit.cu_context.ctx_functions ==>
    lowered_returns_linked (fn_insts fn)
Proof
  rpt gen_tac >> strip_tac >>
  `(deploy ==> ?exts ints fb cf ctors.
       classify_functions_unit mods exps = (exts,ints,fb,SOME cf,ctors)) ==>
     lowered_returns_linked (fn_insts fn)` by
    (strip_tac >> rw[lowered_returns_linked_def] >>
     drule_all o2_lowered_return_interval >> strip_tac >>
     qpat_x_assum `lowered_returns_linked _` (mp_tac o REWRITE_RULE [lowered_returns_linked_def]) >>
     disch_then (qspecl_then [`inst`,`v`,`rest`] mp_tac) >> simp[] >> strip_tac >>
     qexists_tac `d` >> simp[] >> metis_tac[added_insts_function_member]) >>
  Cases_on `deploy` >> fs[] >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  Cases_on `r2` >> fs[] >>
  drule_all lower_vyper_deploy_unit_no_ctor_shape_mods >>
  simp[empty_deploy_reservation_preserves_functions] >> strip_tac >>
  fs[empty_deploy_reservation_preserves_functions, mk_venom_context_def, mk_raw_function_def,
     fn_insts_def, fn_insts_blocks_def, lowered_returns_linked_def, mk_inst_def] >>
  rpt strip_tac >> gvs[] >>
  qexists_tac `mk_inst 0 ALLOCA [Lit (n2w (LENGTH rbc + imm_len_mods mods))] ["%0"]` >>
  simp[mk_inst_def, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256]
QED
