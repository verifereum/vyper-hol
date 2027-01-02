Theory loweringInvokeIndex
Ancestors
  list rich_list pair targetPlaceSimCasesBase callLayoutDefs compileVyper compileEnv emitHelper emitHelperProps venomInst ASCIInumbers
  exprLowering exprLoweringProps fragExec functionInlinerDefs functionInlinerPtrCheck vyperTypeContract
  compilerInstructionSuffix compilerFirstEmission[qualified] loweringShapeDefs intCallStep intCallResult moduleLowering
  venomExecSemantics relation functionInlinerContract fcgAnalysisProps venomWf
  ptrOkCheck vyperCompiler ptrDiscipline pointerConfinedDefs o1LowerDloadClosure memLocDefs
  pred_set words finite_map linkedStructMemorySize
  loweringParamPrefix supportedStmtTraverseFalse linkedNsidProps linkedGroupedDefaultSyntax whitelistLinkedBodyCallSites linkedInternalSelection linkedCheckedDeclarationNames whitelistCheckerSelectorProps
  vyperTypeContractStaticMaps vyperAST alist
  symbolicSourceCompilerFrame symbolicSourceCompilerCopyFrame symbolicSourceCompilerExprFrame
  ctorCallFreeValues intCallCallee intCallLookup bodyFullIntCallReturnMetadata
  whitelistCheckerProgram loweringShapeSource supportedNames builtinSystem externalEntryShape
  ctxLookupAgreeHelpers bodyFullShadowInternalCode internalBlockPackagingProps
  bodyInternalFunctionIntervalProps loweringPackageInsts sorting
  loweringRunnerInsts linkedDeployConstructorSource bodyFullShadowInternalRun
  packagedInternalLiveness vyperTypeCallGraphSoundness[qualified]
  loweringTypedReturn loweringReturnArity loweringLabelNamespace
  loweringShapeProps loweringInvokeArgFreshness
  compileUnitPackageShape runtimeUnitShapeMods ctorGeneratorShape ctorRegisterShape[qualified]
  linkedGroupedDefaultSource defaultDispatchModsGetter linkedEmptyDeployCode
  linkedConstantReplacementTyping
  bodyIntCallArgMetadataMods[qualified,ignore_grammar]
  bodyIntCallOmittedDefaultsMods[qualified,ignore_grammar]
  symbolicSourceCompilerAbiFrame symbolicSourceCompilerBuiltinFrame
  symbolicSourceCompilerCallFrame loweringExtCallOpcodes
  vyperTypeContractContext constSubstMods supportedExprTraverse supportedTraverseFalse vyperTypeSystem option
  supportedStmtTraverse vyperTypeEnvExtension vyperTypeArgFits builtinSimple builtinCreate
  ctorCallFreeABIEncode ctorCallFreeStmtStorage exprSimSend exprCallBounds exprCallbackContracts
  exprCallbackSupport ctorCallFreeOps loweringInvokeStaging
  loweringWriteRoot loweringOutputFreshness structFieldsProps valueEncodingProps
  runtimeConstantSubstitutionProps ctorCallFreeRules constSubstCorrect whitelistCheckerConsts
  actualDecoderPackaging loweringUnitInstructionCut loweringInterleavedParam allocaFrontierBound
  ctorCallFreeMemory ctorCallFreeABI builtinBytes builtinAbi exprBopLowering
  ctorCallFreeExpr ctorCallFreeBoolChain boolChainOperandsSupported exprLoweringEquations
  stmtLowering stmtLoweringMono symbolicSourceCompilerStmtFrame
  ctorCallFreeStmtStorage ctorCallFreeStmtReturns ctorCallFreeStmtControl ctorCallFreeStmtLogs ctorCallFreeStmtAssign
  ctorCallFreeABIDecode entryArgPtrs entryStateRel loweringFunctionOpcodes groupedKeywordDecode constSubst publicGetterProps
  loweringRuntimeOpcodes groupedInternalLabels compileUnit entryInternalPrologueAppend intCallPrologueStages intCallPrologueShape stmtSimReturn loweringCreateSource vyperTypeExprResult bodyIntCallDefaultSliceOccurrenceAccessMods

Overload cenv_shape_mode_ok[local] = ``loweringShapeProps$cenv_shape_mode_ok (combin$K T)``
Overload value_shape_ok[local] = ``loweringShapeProps$value_shape_ok (combin$K T)``
Overload kwarg_vars_shape_mode[local] = ``loweringShapeProps$kwarg_vars_shape_mode (combin$K T)``
Overload external_job_shape_mode_ok[local] = ``loweringShapeProps$external_job_shape_mode_ok (combin$K T)``

fun unrestricted_shape th = Q.INST [`VP` |-> `K T`] th;

Triviality emitted_insts_same_blocks:
  same_blocks first last ==> added_insts first last = emitted_insts first last
Proof
  simp[same_blocks_def, added_insts_def, emitted_insts_def,
       state_insts_def, all_blocks_def, FLAT_APPEND, rich_listTheory.DROP_APPEND]
QED

Triviality fresh_vars_keeps_code:
  !n first outs last.
    fresh_vars n first = (outs,last) ==>
    LENGTH outs = n /\ same_blocks first last /\ first.cs_current_insts = last.cs_current_insts /\
    first.cs_next_id = last.cs_next_id /\ ALL_DISTINCT outs
Proof
  simp[emitHelperPropsTheory.fresh_vars_interval, same_blocks_def, ALL_DISTINCT_GENLIST, toString_11]
QED

Triviality multi_invoke_suffix:
  emit_multi_op INVOKE ops n first = (outs,last) ==>
  same_blocks first last /\ ci_mono first last /\
  ?names. outs = MAP Var names /\ LENGTH names = n /\ ALL_DISTINCT names /\
          emitted_insts first last = [mk_inst first.cs_next_id INVOKE ops names]
Proof
  strip_tac >>
  `ci_mono first last` by metis_tac[ci_mono_emit_multi_op, pairTheory.SND] >>
  qpat_x_assum `emit_multi_op _ _ _ _ = _` mp_tac >>
  simp[emit_multi_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  drule fresh_vars_keeps_code >> strip_tac >> gvs[] >>
  gvs[emit_inst_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, emit_def, same_blocks_def, emitted_insts_def, DROP_LENGTH_APPEND] >>
  rename1 `fresh_vars _ _ = (outputs,_)` >> qexists_tac `outputs` >> simp[]
QED

Triviality intcall_invoke_between_stages:
  cs_extends start after_return /\
  cs_extends after_return after_supplied /\
  cs_extends after_supplied before_invoke /\
  cs_extends before_invoke after_invoke /\
  cs_extends after_invoke end_call /\
  same_blocks before_invoke after_invoke /\
  EVERY (\inst. inst.inst_opcode <> INVOKE) (added_insts start after_return) /\
  EVERY (\inst. inst.inst_opcode <> INVOKE) (added_insts after_invoke end_call) /\
  emitted_insts before_invoke after_invoke = [call_inst] /\
  MEM inst (added_insts start end_call) /\ inst.inst_opcode = INVOKE ==>
  MEM inst (added_insts after_return after_supplied) \/
  MEM inst (added_insts after_supplied before_invoke) \/ inst = call_inst
Proof
  strip_tac >>
  drule_then assume_tac emitted_insts_same_blocks >>
  `added_insts start end_call =
    added_insts start after_return ++ added_insts after_return after_supplied ++
    added_insts after_supplied before_invoke ++ [call_inst] ++
    added_insts after_invoke end_call` by
    (imp_res_tac cs_extends_trans >> imp_res_tac added_insts_append >> fs[]) >>
  fs[MEM_APPEND, EVERY_MEM] >> metis_tac[]
QED

val disjoint_invoke_args = ``\i.
  EVERY (\op. !v. op = Var v ==> ~MEM v i.inst_outputs) (TL i.inst_operands)``;

Triviality multi_invoke_args_disjoint:
  shape_state first /\ cenv_shape_mode_ok F first ce /\
  compile_alloc_buffer bytes first = (buf,after_return) /\
  compile_stage_intcall_args compile_expr ce supplied flags types after_return =
    (supplied_ops,mid) /\
  compile_stage_intcall_args compile_expr (cenv_without_defaults ce name) defaults
    (DROP (LENGTH supplied) flags) (DROP (LENGTH supplied) types) mid =
    (default_ops,cut) /\
  emit_multi_op INVOKE (Label label :: supplied_ops ++ default_ops) result_count cut = (outs,last) /\
  same_blocks cut last /\ emitted_insts cut last = [i] ==>
  ^disjoint_invoke_args i
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_alloc_buffer_shape_mode) >>
  disch_then (qspecl_then [`bytes`, `F`] mp_tac) >>
  simp[shape_mode_step_def] >>
  disch_then (qspecl_then [`first`, `buf`, `after_return`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  `cenv_shape_mode_ok F after_return ce` by
    (mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] cenv_shape_ok_stable_mode) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  drule_all (BETA_RULE staged_intcall_invoke_operands_disjoint_from_outputs) >>
  disch_then (qspecl_then [`result_count`, `label`] mp_tac) >>
  simp[emitted_insts_same_blocks, EVERY_MEM] >> metis_tac[MEM_TL]
QED

Theorem intcall_invoke_origins_and_operands:
  compile_call compile_expr cenv ret_ty ty (IntCall abstract func_id)
    supplied default_ret start = (call_vv,end_call) ==>
  ?after_return after_supplied before_invoke after_invoke call_inst
   supplied_ops default_ops defaults flags arg_types prefix returns_count return_buf_size.
    cenv.ce_func_info (nsid_to_string func_id) =
      (returns_count,return_buf_size,flags) /\
    defaults = omitted_defaults cenv (nsid_to_string func_id) (LENGTH supplied) /\
    arg_types = TAKE (LENGTH supplied + LENGTH defaults)
                (cenv.ce_func_param_types (nsid_to_string func_id)) /\
    compile_stage_intcall_args compile_expr cenv supplied flags arg_types
      after_return = (supplied_ops,after_supplied) /\
    compile_stage_intcall_args compile_expr
      (cenv_without_defaults cenv (nsid_to_string func_id)) defaults
      (DROP (LENGTH supplied) flags) (DROP (LENGTH supplied) arg_types)
      after_supplied = (default_ops,before_invoke) /\
    cs_extends start after_return /\ cs_extends after_return after_supplied /\
    cs_extends after_supplied before_invoke /\ cs_extends before_invoke after_invoke /\
    cs_extends after_invoke end_call /\ same_blocks before_invoke after_invoke /\
    emitted_insts before_invoke after_invoke = [call_inst] /\
    call_inst.inst_opcode = INVOKE /\
    LENGTH call_inst.inst_outputs = returns_count /\
    ALL_DISTINCT call_inst.inst_outputs /\
    (shape_state start /\ cenv_shape_mode_ok F start cenv ==>
      ^disjoint_invoke_args call_inst) /\
    decode_invoke call_inst = SOME
      (internal_fn_label (cenv.ce_func_ids (nsid_to_string func_id))
        (nsid_to_string func_id) (cenv.ce_func_param_types (nsid_to_string func_id))
        cenv.ce_is_ctor, prefix ++ supplied_ops ++ default_ops) /\
    (if returns_count = 0 /\ 0 < return_buf_size then
       ?buf. compile_alloc_buffer return_buf_size start = (buf,after_return) /\
             prefix = [buf.buf_operand]
     else if 0 < returns_count then
       ?buf. compile_alloc_buffer (32 * returns_count) start = (buf,after_return) /\
             prefix = []
     else after_return = start /\ prefix = []) /\
    !inst. MEM inst (added_insts start end_call) /\ inst.inst_opcode = INVOKE ==>
      MEM inst (added_insts after_return after_supplied) \/
      MEM inst (added_insts after_supplied before_invoke) \/ inst = call_inst
Proof
  strip_tac >>
  Cases_on `cenv.ce_func_info (nsid_to_string func_id)` >>
  rename1 `cenv.ce_func_info _ = (ret_count,info)` >>
  PairCases_on `info` >>
  drule_all_then strip_assume_tac compile_call_intcall_shape >>
  rename1 `compile_stage_intcall_args compile_expr cenv supplied flags _ after_return =
    (supplied_ops,after_supplied)` >>
  rename1 `compile_stage_intcall_args compile_expr (cenv_without_defaults cenv _)
    _ _ _ after_supplied = (default_ops,before_invoke)` >>
  `!env es f ts st. ci_mono st
     (SND (compile_stage_intcall_args compile_expr env es f ts st))` by
    simp[ci_mono_compile_stage_intcall_args, cj 1 compile_expr_ci_mono] >>
  `cs_extends after_return after_supplied /\ cs_extends after_supplied before_invoke` by
    metis_tac[ci_mono_def, pairTheory.SND] >>
  `?after_invoke call_inst prefix.
      cs_extends start after_return /\ cs_extends before_invoke after_invoke /\
      cs_extends after_invoke end_call /\ same_blocks before_invoke after_invoke /\
      emitted_insts before_invoke after_invoke = [call_inst] /\
      call_inst.inst_opcode = INVOKE /\
      LENGTH call_inst.inst_outputs = ret_count /\
      ALL_DISTINCT call_inst.inst_outputs /\
      (shape_state start /\ cenv_shape_mode_ok F start cenv ==>
        ^disjoint_invoke_args call_inst) /\
      decode_invoke call_inst = SOME
        (internal_fn_label (cenv.ce_func_ids (nsid_to_string func_id))
          (nsid_to_string func_id) (cenv.ce_func_param_types (nsid_to_string func_id))
          cenv.ce_is_ctor, prefix ++ supplied_ops ++ default_ops) /\
      (if ret_count = 0 /\ 0 < info0 then
         ?buf. compile_alloc_buffer info0 start = (buf,after_return) /\
               prefix = [buf.buf_operand]
       else if 0 < ret_count then
         ?buf. compile_alloc_buffer (32 * ret_count) start = (buf,after_return) /\
               prefix = []
       else after_return = start /\ prefix = []) /\
      EVERY (\i. i.inst_opcode <> INVOKE) (added_insts start after_return) /\
      EVERY (\i. i.inst_opcode <> INVOKE) (added_insts after_invoke end_call)` by
    (Cases_on `0 < ret_count` >> gvs[]
     >- (drule_then strip_assume_tac added_insts_allocate >>
         drule_then strip_assume_tac multi_invoke_suffix >>
         rename1 `store_multi_results _ _ _ after_invoke = (u,end_call)` >>
         Cases_on `u` >> drule store_multi_results_shape >> strip_tac >>
         qexists_tac `after_invoke` >>
         `shape_state start /\ cenv_shape_mode_ok F start cenv ==>
          ^disjoint_invoke_args (mk_inst before_invoke.cs_next_id INVOKE
            (Label (internal_fn_label (cenv.ce_func_ids (nsid_to_string func_id))
               (nsid_to_string func_id) (cenv.ce_func_param_types (nsid_to_string func_id))
               cenv.ce_is_ctor) :: supplied_ops ++ default_ops) names)` by
           (BETA_TAC >> strip_tac >>
            mp_tac (BETA_RULE (Q.INST [
              `first` |-> `start`, `ce` |-> `cenv`, `bytes` |-> `32 * ret_count`,
              `buf` |-> `rbuf`, `mid` |-> `after_supplied`, `cut` |-> `before_invoke`,
              `last` |-> `after_invoke`, `outs` |-> `results`, `result_count` |-> `ret_count`,
              `defaults` |-> `omitted_defaults cenv (nsid_to_string func_id) (LENGTH supplied)`,
              `name` |-> `nsid_to_string func_id`,
              `types` |-> `TAKE (LENGTH supplied +
                LENGTH (omitted_defaults cenv (nsid_to_string func_id) (LENGTH supplied)))
                (cenv.ce_func_param_types (nsid_to_string func_id))`,
              `label` |-> `internal_fn_label (cenv.ce_func_ids (nsid_to_string func_id))
                 (nsid_to_string func_id) (cenv.ce_func_param_types (nsid_to_string func_id))
                 cenv.ce_is_ctor`,
              `i` |-> `mk_inst before_invoke.cs_next_id INVOKE
                (Label (internal_fn_label (cenv.ce_func_ids (nsid_to_string func_id))
                   (nsid_to_string func_id) (cenv.ce_func_param_types (nsid_to_string func_id))
                   cenv.ce_is_ctor) :: supplied_ops ++ default_ops) names`]
              multi_invoke_args_disjoint)) >>
            gvs[]) >>
         `added_insts after_invoke end_call = emitted_insts after_invoke end_call`
           by simp[emitted_insts_same_blocks] >>
         simp[mk_inst_def, decode_invoke_def] >> fs[ci_mono_def] >>
         conj_tac
         >- (irule cs_extends_same_block >> fs[same_blocks_def, IS_PREFIX_APPEND] >>
             metis_tac[]) >>
         fs[EVERY_MEM] >> metis_tac[]) >>
     Cases_on `info0 = 0` >> gvs[] >>
     TRY (drule_then strip_assume_tac added_insts_allocate) >>
     drule added_insts_emit_void >> strip_tac >>
     qexists_tac `end_call` >>
     `same_blocks before_invoke end_call` by
       (qpat_x_assum `emit_void _ _ _ = _` mp_tac >>
        gvs[emit_void_def, comp_bind_def, fresh_id_def, emit_def, same_blocks_def] >>
        strip_tac >> gvs[]) >>
     `!st. added_insts st st = []` by simp[added_insts_def] >>
     imp_res_tac emitted_insts_same_blocks >>
     gvs[ci_mono_def, mk_inst_def, decode_invoke_def, cs_extends_refl] >>
     metis_tac[]) >>
  qexistsl_tac [`after_return`,`after_supplied`,`before_invoke`,`after_invoke`,
    `call_inst`,`supplied_ops`,`default_ops`,`omitted_defaults cenv
         (nsid_to_string func_id) (LENGTH supplied)`,`flags`,
    `TAKE (LENGTH supplied +
       LENGTH (omitted_defaults cenv (nsid_to_string func_id) (LENGTH supplied)))
         (cenv.ce_func_param_types (nsid_to_string func_id))`,
    `prefix`,`ret_count`,`info0`] >>
  simp[] >> metis_tac[intcall_invoke_between_stages]
QED

Theorem compile_call_intcall_disjoint_or_staged:
  shape_state start /\ cenv_shape_mode_ok F start cenv /\
  compile_call compile_expr cenv ret_ty ty (IntCall abstract func_id)
    supplied default_ret start = (call_vv,end_call) /\
  MEM inst (added_insts start end_call) /\ inst.inst_opcode = INVOKE ==>
  ^disjoint_invoke_args inst \/
  ?first last args env flags tys ops.
    (env = cenv /\ args = supplied \/
     env = cenv_without_defaults cenv (nsid_to_string func_id) /\
     args = omitted_defaults cenv (nsid_to_string func_id) (LENGTH supplied)) /\
    compile_stage_intcall_args compile_expr env args flags tys first =
      (ops,last) /\
    cs_extends start first /\ cs_extends last end_call /\
    MEM inst (added_insts first last)
Proof
  BETA_TAC >> strip_tac >> drule intcall_invoke_origins_and_operands >> strip_tac >>
  qpat_x_assum `!inst. MEM _ _ /\ _ ==> _` drule_all >>
  disch_then strip_assume_tac >>
  fs[] >> DISJ2_TAC
  >- (qexistsl_tac [`after_return`, `after_supplied`, `supplied`, `cenv`, `flags`, `arg_types`] >>
      simp[] >> metis_tac[cs_extends_trans])
  >- (qexistsl_tac [`after_supplied`, `before_invoke`, `defaults`,
        `cenv_without_defaults cenv (nsid_to_string func_id)`,
        `DROP (LENGTH supplied) flags`, `DROP (LENGTH supplied) arg_types`] >>
      simp[] >> metis_tac[cs_extends_trans])
QED

val code_prefix_frame = ``\prefix (s:compile_state) (t:compile_state).
  (s with <|cs_blocks := []; cs_current_insts := []|>) =
  (t with <|cs_blocks := []; cs_current_insts := []|>) /\
  state_insts t = prefix ++ state_insts s``;

Triviality code_prefix_frame_primitives:
  (!i. symbolic_frame ^code_prefix_frame (emit i)) /\
  (!l. symbolic_frame ^code_prefix_frame (new_block l)) /\
  symbolic_frame ^code_prefix_frame fresh_id /\
  symbolic_frame ^code_prefix_frame fresh_var /\
  (!l. symbolic_frame ^code_prefix_frame (fresh_label l))
Proof
  rw[symbolic_frame_def, emit_def, new_block_def, fresh_id_def, fresh_var_def,
     fresh_label_def, compile_state_component_equality, state_insts_def,
     all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]
QED

Triviality code_prefix_frame_staging_steps:
  (!ce vv. symbolic_frame ^code_prefix_frame (unwrap_value ce vv)) /\
  (!src dst. symbolic_frame ^code_prefix_frame (compile_store_bytestring src dst)) /\
  (!ce src dst dt st. symbolic_frame ^code_prefix_frame
    (compile_store_memory ce src dst dt st))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_op opc ops)` by
    (simp[symbolic_frame_emit_op]) >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_void opc ops)` by
    (simp[symbolic_frame_emit_void]) >>
  `!opc ops outs. symbolic_frame ^code_prefix_frame (emit_inst opc ops outs)` by
    (simp[symbolic_frame_emit_inst]) >>
  `!a b n l k c. symbolic_frame ^code_prefix_frame
      (compile_word_copy_loop a b n l k c)` by
    (simp[symbolic_frame_word_copy, symbolic_frame_word_copy_base,
          symbolic_frame_ptr_load, symbolic_frame_ptr_store]) >>
  `!ce dst dt src st. symbolic_frame ^code_prefix_frame
      (compile_store_memory_typed ce dst dt src st)` by
    (mp_tac (Q.ISPEC `^code_prefix_frame`
      (Q.GEN `R` symbolic_frame_typed_copy_mutual)) >>
     simp[symbolic_frame_byte_offset, symbolic_frame_copy_dynamic,
          symbolic_frame_store_bytestring, symbolic_frame_copy_memory]) >>
  simp[symbolic_frame_unwrap_value, symbolic_frame_ensure_memory,
       symbolic_frame_ptr_load, symbolic_frame_alloc_buffer, symbolic_frame_imm_copy,
       symbolic_frame_storage_copy, symbolic_frame_store_bytestring,
       symbolic_frame_store_memory]
QED

Triviality opcode_preservation_suffix:
  symbolic_frame ^code_prefix_frame m /\
  (!s. EVERY (\i. P i.inst_opcode) (state_insts s) ==>
       EVERY (\i. P i.inst_opcode) (state_insts (SND (m s)))) ==>
  EVERY (\i. P i.inst_opcode) (added_insts st (SND (m st)))
Proof
  strip_tac >>
  qabbrev_tac `empty = st with <|cs_blocks := []; cs_current_insts := []|>` >>
  `state_insts empty = []` by simp[Abbr `empty`, state_insts_def, all_blocks_def] >>
  `^code_prefix_frame (state_insts st) empty st` by
    simp[Abbr `empty`, state_insts_def, all_blocks_def] >>
  qpat_x_assum `symbolic_frame _ m`
    (qspecl_then [`empty`, `state_insts st`, `st`] mp_tac o REWRITE_RULE [symbolic_frame_def]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!s. EVERY _ (state_insts s) ==> _` (qspec_then `empty` mp_tac) >>
  simp[added_insts_def, DROP_LENGTH_APPEND]
QED

val no_invoke_opcode_rule =
  SIMP_RULE (srw_ss()) [DISJ_IMP_THM, FORALL_AND_THM] o
  Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`, `P` |-> `\opc. opc <> INVOKE`];

Triviality staging_steps_no_invoke:
  (!ce vv st. EVERY (\i. i.inst_opcode <> INVOKE)
    (added_insts st (SND (unwrap_value ce vv st)))) /\
  (!src dst st. EVERY (\i. i.inst_opcode <> INVOKE)
    (added_insts st (SND (compile_store_bytestring src dst st)))) /\
  (!ce src dst dt ty st. EVERY (\i. i.inst_opcode <> INVOKE)
    (added_insts st (SND (compile_store_memory ce src dst dt ty st))))
Proof
  rpt conj_tac >> rpt gen_tac >>
  irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  simp(code_prefix_frame_staging_steps ::
       map no_invoke_opcode_rule
         [opcode_every_unwrap_value, opcode_every_store_bytestring,
          opcode_every_store_memory])
QED

Triviality added_insts_contained_bind_guarded:
  (!s. ci_mono s (SND (m s)) /\
       (raw_code \/ fn_has_code s (SND (m s)) func ==>
        EVERY P (added_insts s (SND (m s))))) /\
  (!x s. ci_mono s (SND (k x s)) /\
         (raw_code \/ fn_has_code s (SND (k x s)) func ==>
          EVERY P (added_insts s (SND (k x s))))) ==>
  !s. ci_mono s (SND (comp_bind m k s)) /\
      (raw_code \/ fn_has_code s (SND (comp_bind m k s)) func ==>
       EVERY P (added_insts s (SND (comp_bind m k s))))
Proof
  strip_tac >> gen_tac >>
  Cases_on `m s` >> rename1 `m s = (x,mid)` >>
  Cases_on `k x mid` >> rename1 `k x mid = (_,stop_state)` >>
  `ci_mono s mid /\ ci_mono mid stop_state` by metis_tac[pairTheory.SND] >>
  simp[comp_bind_def] >> conj_tac
  >- (fs[ci_mono_def] >> metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]) >>
  strip_tac >>
  `cs_extends s mid /\ cs_extends mid stop_state` by fs[ci_mono_def] >>
  `(raw_code \/ fn_has_code s mid func) /\ (raw_code \/ fn_has_code mid stop_state func)` by
    metis_tac[fn_has_code_split] >>
  `EVERY P (added_insts s mid) /\ EVERY P (added_insts mid stop_state)` by
    metis_tac[pairTheory.SND] >>
  drule_all added_insts_append >> simp[]
QED

Triviality added_insts_contained_ignore_guarded:
  (!s. ci_mono s (SND (m s)) /\
       (raw_code \/ fn_has_code s (SND (m s)) func ==>
        EVERY P (added_insts s (SND (m s))))) /\
  (!s. ci_mono s (SND (k s)) /\
       (raw_code \/ fn_has_code s (SND (k s)) func ==>
        EVERY P (added_insts s (SND (k s))))) ==>
  !s. ci_mono s (SND (comp_ignore_bind m k s)) /\
      (raw_code \/ fn_has_code s (SND (comp_ignore_bind m k s)) func ==>
       EVERY P (added_insts s (SND (comp_ignore_bind m k s))))
Proof
  simp[comp_ignore_bind_def] >> strip_tac >>
  irule added_insts_contained_bind_guarded >> simp[] >> metis_tac[]
QED

Triviality added_insts_contained_join_guarded:
  ci_mono a b /\ ci_mono b c /\
  (raw_code \/ fn_has_code a b func ==> EVERY P (added_insts a b)) /\
  (raw_code \/ fn_has_code b c func ==> EVERY P (added_insts b c)) ==>
  ci_mono a c /\ (raw_code \/ fn_has_code a c func ==> EVERY P (added_insts a c))
Proof
  strip_tac >>
  `cs_extends a b /\ cs_extends b c` by fs[ci_mono_def] >>
  conj_tac >- (fs[ci_mono_def] >>
    metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]) >>
  strip_tac >> drule_all added_insts_append >> simp[] >>
  metis_tac[fn_has_code_split]
QED

Triviality added_insts_contained_join_segments:
  (ci_mono a b /\ (raw_code \/ fn_has_code a b func ==> EVERY P (added_insts a b))) /\
  (ci_mono b c /\ (raw_code \/ fn_has_code b c func ==> EVERY P (added_insts b c))) ==>
  ci_mono a c /\ (raw_code \/ fn_has_code a c func ==> EVERY P (added_insts a c))
Proof
  metis_tac[added_insts_contained_join_guarded]
QED

val stage_invoke_steps_tac =
  let
    fun for_invokes th =
      BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`] th)
    val bind = for_invokes added_insts_contained_bind_guarded
    val ignore = for_invokes added_insts_contained_ignore_guarded
  in
    rpt (FIRST [disch_then (CONJUNCTS_THEN assume_tac),
      ho_match_mp_tac bind >> conj_tac,
      ho_match_mp_tac ignore >> conj_tac,
      gen_tac, CHANGED_TAC (simp[compile_stage_intcall_args_def, added_insts_return_every]),
      CASE_TAC >> simp[compile_stage_intcall_args_def] >> qid_spec_tac `st`, disch_tac])
  end;

Triviality stage_intcall_contained_invokes_guarded:
  !Q func cfn ce es flags tys.
    (!e st. MEM e es ==>
      ci_mono st (SND (cfn ce (expr_type e) e st)) /\
      (raw_code \/ fn_has_code st (SND (cfn ce (expr_type e) e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (cfn ce (expr_type e) e st))))) ==>
    !st. ci_mono st (SND (compile_stage_intcall_args cfn ce es flags tys st)) /\
      (raw_code \/ fn_has_code st (SND (compile_stage_intcall_args cfn ce es flags tys st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (compile_stage_intcall_args cfn ce es flags tys st))))
Proof
  ntac 2 gen_tac >> ho_match_mp_tac compile_stage_intcall_args_ind >>
  `!ce vv st. ci_mono st (SND (unwrap_value ce vv st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (unwrap_value ce vv st)))` by
    (simp[ci_mono_unwrap_value] >> rpt gen_tac >>
     mp_tac (Q.SPECL [`ce`, `vv`, `st`] (cj 1 staging_steps_no_invoke)) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `!src dst st. ci_mono st (SND (compile_store_bytestring src dst st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_store_bytestring src dst st)))` by
    (simp[ci_mono_compile_store_bytestring] >> rpt gen_tac >>
     mp_tac (Q.SPECL [`src`, `dst`, `st`] (cj 2 staging_steps_no_invoke)) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `!ce src dst dt ty st. ci_mono st (SND (compile_store_memory ce src dst dt ty st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_store_memory ce src dst dt ty st)))` by
    (simp[ci_mono_compile_store_memory] >> rpt gen_tac >>
     mp_tac (Q.SPECL [`ce`, `src`, `dst`, `dt`, `ty`, `st`] (cj 3 staging_steps_no_invoke)) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `!n st. ci_mono st (SND (compile_alloc_buffer n st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_alloc_buffer n st)))` by
    (rpt gen_tac >> Cases_on `compile_alloc_buffer n st` >>
     drule added_insts_allocate >> strip_tac >> simp[mk_inst_def]) >>
  `!ops st. ci_mono st (SND (emit_void MSTORE ops st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (emit_void MSTORE ops st)))` by
    (rpt gen_tac >> Cases_on `emit_void MSTORE ops st` >>
     drule added_insts_emit_void >> strip_tac >> simp[mk_inst_def]) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  simp[compile_stage_intcall_args_def]
  >~ [`compile_alloc_buffer _`] >- (stage_invoke_steps_tac >> metis_tac[MEM]) >>
  stage_invoke_steps_tac >> metis_tac[MEM]
QED

fun contained_guard raw_code th =
  SIMP_RULE bool_ss [] (Q.INST [`raw_code` |-> raw_code] th);

val added_insts_contained_bind = contained_guard `F` added_insts_contained_bind_guarded;
val added_insts_contained_ignore = contained_guard `F` added_insts_contained_ignore_guarded;
val added_insts_contained_join = contained_guard `F` added_insts_contained_join_guarded;
val stage_intcall_contained_invokes = contained_guard `F` stage_intcall_contained_invokes_guarded;

Theorem stage_intcall_invokes_from_exprs =
  contained_guard `T` stage_intcall_contained_invokes_guarded;

Triviality contained_lower_value_invokes_guarded:
  (!st. ci_mono st (SND (cfn ce ty e st)) /\
    (raw_code \/ fn_has_code st (SND (cfn ce ty e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (cfn ce ty e st))))) ==>
  !st. ci_mono st (SND (lower_value cfn ce ty e st)) /\
    (raw_code \/ fn_has_code st (SND (lower_value cfn ce ty e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (lower_value cfn ce ty e st))))
Proof
  strip_tac >> simp[lower_value_def] >>
  irule added_insts_contained_bind_guarded >> conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  rpt gen_tac >> simp[ci_mono_unwrap_value] >>
  mp_tac (Q.SPECL [`ce`, `x`, `s`] (cj 1 staging_steps_no_invoke)) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Triviality contained_multi_vvs_invokes_guarded:
  !es cfn ce func Q.
    (!e st. MEM e es ==>
      ci_mono st (SND (cfn ce (expr_type e) e st)) /\
      (raw_code \/ fn_has_code st (SND (cfn ce (expr_type e) e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (cfn ce (expr_type e) e st))))) ==>
    !st. ci_mono st (SND (compile_multi_vvs cfn ce es st)) /\
      (raw_code \/ fn_has_code st (SND (compile_multi_vvs cfn ce es st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_multi_vvs cfn ce es st))))
Proof
  Induct >- simp[compile_multi_vvs_def, added_insts_return_every] >>
  simp[compile_multi_vvs_def] >> rpt gen_tac >> strip_tac >>
  irule added_insts_contained_bind_guarded >> conj_tac
  >- (rpt gen_tac >> BETA_TAC >> irule added_insts_contained_bind_guarded >> conj_tac
      >- simp[added_insts_return_every] >>
      first_x_assum irule >> metis_tac[]) >>
  metis_tac[]
QED

Triviality contained_multi_exprs_invokes_guarded:
  !es cfn ce func Q.
    (!e st. MEM e es ==>
      ci_mono st (SND (cfn ce (expr_type e) e st)) /\
      (raw_code \/ fn_has_code st (SND (cfn ce (expr_type e) e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (cfn ce (expr_type e) e st))))) ==>
    !st. ci_mono st (SND (compile_multi_exprs cfn ce es st)) /\
      (raw_code \/ fn_has_code st (SND (compile_multi_exprs cfn ce es st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_multi_exprs cfn ce es st))))
Proof
  Induct >- simp[compile_multi_exprs_def, added_insts_return_every] >>
  simp[compile_multi_exprs_def] >> rpt gen_tac >> strip_tac >>
  irule added_insts_contained_bind_guarded >> conj_tac
  >- (simp[] >> gen_tac >> BETA_TAC >> irule added_insts_contained_bind_guarded >>
      simp[added_insts_return_every] >> first_x_assum irule >> metis_tac[MEM]) >>
  irule contained_lower_value_invokes_guarded >> metis_tac[]
QED

val contained_lower_value_invokes = contained_guard `F` contained_lower_value_invokes_guarded;
val contained_multi_vvs_invokes = contained_guard `F` contained_multi_vvs_invokes_guarded;
val contained_multi_exprs_invokes = contained_guard `F` contained_multi_exprs_invokes_guarded;

Triviality fixed_emit_no_invoke:
  (!opc ops st. opc <> INVOKE ==>
    ci_mono st (SND (emit_op opc ops st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (emit_op opc ops st)))) /\
  (!opc ops st. opc <> INVOKE ==>
    ci_mono st (SND (emit_void opc ops st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (emit_void opc ops st)))) /\
  (!opc ops outs st. opc <> INVOKE ==>
    ci_mono st (SND (emit_inst opc ops outs st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (emit_inst opc ops outs st)))) /\
  (!n st. ci_mono st (SND (compile_alloc_buffer n st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_alloc_buffer n st))))
Proof
  rpt conj_tac >> rpt gen_tac
  >- (Cases_on `emit_op opc ops st` >> drule added_insts_emit_op >>
      strip_tac >> simp[mk_inst_def])
  >- (Cases_on `emit_void opc ops st` >> drule added_insts_emit_void >>
      strip_tac >> simp[mk_inst_def])
  >- (Cases_on `emit_inst opc ops outs st` >> drule added_insts_emit_inst >>
      strip_tac >> simp[mk_inst_def]) >>
  Cases_on `compile_alloc_buffer n st` >> drule added_insts_allocate >>
  strip_tac >> simp[mk_inst_def]
QED

Triviality materialization_no_invoke:
  (!ce ty vv st. ci_mono st (SND (compile_materialize_vv ce ty vv st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_materialize_vv ce ty vv st)))) /\
  (!ce copy vv st. ci_mono st (SND (compile_snapshot_vv ce copy vv st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_snapshot_vv ce copy vv st))))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  `!n. symbolic_frame ^code_prefix_frame (compile_alloc_buffer n)` by
    simp[symbolic_frame_alloc_buffer, symbolic_frame_emit_inst, symbolic_frame_emit_op] >>
  `!ce ty vv. symbolic_frame ^code_prefix_frame (compile_materialize_vv ce ty vv)` by
    simp[symbolic_frame_materialize_vv] >>
  `!ce copy vv. symbolic_frame ^code_prefix_frame (compile_snapshot_vv ce copy vv)` by
    simp[symbolic_frame_snapshot_vv] >>
  simp[ci_mono_compile_materialize_vv, ci_mono_compile_snapshot_vv] >>
  rpt conj_tac >> rpt gen_tac >>
  `!l. EVERY (\i. i.inst_opcode <> INVOKE) l ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i) l` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  first_x_assum irule >>
  irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  simp (map no_invoke_opcode_rule
    [opcode_every_materialize_vv, opcode_every_snapshot_vv])
QED

fun invoke_bind_using bind = ho_match_mp_tac
  (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`]
    bind)) >> conj_tac;

val invoke_bind_tac_guarded = invoke_bind_using added_insts_contained_bind_guarded;

Triviality code_prefix_frame_abi_steps:
  (!dst src info. symbolic_frame ^code_prefix_frame (compile_abi_encode_to_buf dst src info)) /\
  (!dst src opc bop hi info.
    symbolic_frame ^code_prefix_frame (compile_abi_decode_to_buf dst src opc bop hi info))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_op opc ops)` by
    simp[symbolic_frame_emit_op] >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_void opc ops)` by
    simp[symbolic_frame_emit_void] >>
  `!opc ops outs. symbolic_frame ^code_prefix_frame (emit_inst opc ops outs)` by
    simp[symbolic_frame_emit_inst] >>
  `!n. symbolic_frame ^code_prefix_frame (compile_alloc_buffer n)` by
    simp[symbolic_frame_alloc_buffer] >>
  conj_tac >-
    (mp_tac (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` symbolic_frame_abi_encode)) >>
     simp[symbolic_frame_abi_encode_dyn_static_loop] >> metis_tac[]) >>
  mp_tac (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` symbolic_frame_abi_decode)) >>
  simp[symbolic_frame_abi_decode_static] >> metis_tac[]
QED

Triviality ext_call_finish_no_invoke:
  !st.
    ci_mono st (SND (compile_external_call_kwargs ce addr vals tys abi mid rabi lo rmem
      static value gas skip has_default dop rt dt dinfo st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st
      (SND (compile_external_call_kwargs ce addr vals tys abi mid rabi lo rmem
        static value gas skip has_default dop rt dt dinfo st)))
Proof
  gen_tac >> conj_tac
  >- (simp[compile_external_call_kwargs_def] >>
      rpt (FIRST [ho_match_mp_tac ci_mono_bind >> conj_tac,
        ho_match_mp_tac ci_mono_ignore_bind >> conj_tac,
        gen_tac, IF_CASES_TAC, CHANGED_TAC (simp[ci_mono_comp_return,
          ci_mono_compile_alloc_buffer, ci_mono_emit_op, ci_mono_emit_void,
          ci_mono_emit_inst, ci_mono_fresh_label, ci_mono_new_block,
          ci_mono_compile_abi_encode_values_to_buf, ci_mono_compile_return_value_decode,
          ci_mono_compile_default_return_path, ci_mono_compile_abi_decode,
          compile_extcodesize_check_def])])) >>
  `!l. EVERY (\i. i.inst_opcode <> INVOKE) l ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i) l` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  first_x_assum irule >>
  irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  conj_tac >-
    simp[no_invoke_opcode_rule opcode_every_external_call_kwargs] >>
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  strip_assume_tac code_prefix_frame_abi_steps >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_op opc ops)` by
    simp[symbolic_frame_emit_op] >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_void opc ops)` by
    simp[symbolic_frame_emit_void] >>
  `!opc ops outs. symbolic_frame ^code_prefix_frame (emit_inst opc ops outs)` by
    simp[symbolic_frame_emit_inst] >>
  `!n. symbolic_frame ^code_prefix_frame (compile_alloc_buffer n)` by
    simp[symbolic_frame_alloc_buffer] >>
  `!ce dst rows. symbolic_frame ^code_prefix_frame (compile_abi_encode_values_to_buf ce dst rows)` by
    simp[symbolic_frame_abi_encode_values_to_buf] >>
  `!lo hi. symbolic_frame ^code_prefix_frame (compile_return_value_decode lo hi)` by
    simp[symbolic_frame_return_value_decode] >>
  `!ce rt dt buf res dop addr skip lo hi info. symbolic_frame ^code_prefix_frame
      (compile_default_return_path ce rt dt buf res dop addr skip lo hi info)` by
    simp[symbolic_frame_default_return_path] >>
  simp[symbolic_frame_external_call_kwargs]
QED

Triviality contained_ext_call_args_invokes_guarded:
  !es tys cfn ce kws func Q.
    (!e st. MEM e es ==>
      ci_mono st (SND (cfn ce (expr_type e) e st)) /\
      (raw_code \/ fn_has_code st (SND (cfn ce (expr_type e) e st)) func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (cfn ce (expr_type e) e st))))) ==>
    !st. ci_mono st (SND (compile_ext_call_args cfn ce kws tys es st)) /\
      (raw_code \/ fn_has_code st (SND (compile_ext_call_args cfn ce kws tys es st)) func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (compile_ext_call_args cfn ce kws tys es st))))
Proof
  Induct >- (Cases_on `tys` >> simp[compile_ext_call_args_def, added_insts_return_every]) >>
  rpt gen_tac >> Cases_on `tys` >>
  simp[compile_ext_call_args_def, added_insts_return_every] >>
  strip_tac >> invoke_bind_tac_guarded >- metis_tac[] >>
  gen_tac >> invoke_bind_tac_guarded >- simp[materialization_no_invoke] >>
  gen_tac >> invoke_bind_tac_guarded >- (first_x_assum irule >> metis_tac[]) >>
  simp[added_insts_return_every]
QED

Triviality contained_ext_call_kwarg_invokes_guarded:
  (!ty st. ci_mono st (SND (cfn ce ty e st)) /\
     (raw_code \/ fn_has_code st (SND (cfn ce ty e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (cfn ce ty e st))))) ==>
  !st. ci_mono st (SND (compile_ext_call_kwarg cfn ce rt k e st)) /\
    (raw_code \/ fn_has_code st (SND (compile_ext_call_kwarg cfn ce rt k e st)) func ==>
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (compile_ext_call_kwarg cfn ce rt k e st))))
Proof
  strip_tac >> simp[compile_ext_call_kwarg_def] >> IF_CASES_TAC
  >- (invoke_bind_tac_guarded >- metis_tac[] >>
      gen_tac >> invoke_bind_tac_guarded >>
      simp[materialization_no_invoke, added_insts_return_every]) >>
  invoke_bind_tac_guarded >- (irule contained_lower_value_invokes_guarded >> metis_tac[]) >>
  simp[added_insts_return_every]
QED

Triviality contained_ext_call_kwargs_invokes_guarded:
  !es ks cfn ce rt func Q.
    (!e ty st. MEM e es ==>
      ci_mono st (SND (cfn ce ty e st)) /\
      (raw_code \/ fn_has_code st (SND (cfn ce ty e st)) func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (cfn ce ty e st))))) ==>
    !st. ci_mono st (SND (compile_ext_call_kwargs cfn ce rt ks es st)) /\
      (raw_code \/ fn_has_code st (SND (compile_ext_call_kwargs cfn ce rt ks es st)) func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (compile_ext_call_kwargs cfn ce rt ks es st))))
Proof
  Induct >- (Cases_on `ks` >> simp[compile_ext_call_kwargs_def, added_insts_return_every]) >>
  rpt gen_tac >> Cases_on `ks` >>
  simp[compile_ext_call_kwargs_def, added_insts_return_every] >>
  strip_tac >> invoke_bind_tac_guarded >- (irule contained_ext_call_kwarg_invokes_guarded >> metis_tac[]) >>
  Cases >> simp[] >> invoke_bind_tac_guarded >- (first_x_assum irule >> metis_tac[]) >>
  simp[FORALL_PROD, added_insts_return_every]
QED

Triviality contained_extcall_invokes_guarded:
  (!e ty st. MEM e es ==>
     ci_mono st (SND (cfn ce ty e st)) /\
     (raw_code \/ fn_has_code st (SND (cfn ce ty e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (cfn ce ty e st))))) ==>
  !st. ci_mono st (SND (compile_call cfn ce rt ty
        (ExtCall static skip (name,tys,ret) opts) es default_ret st)) /\
    (raw_code \/ fn_has_code st (SND (compile_call cfn ce rt ty
        (ExtCall static skip (name,tys,ret) opts) es default_ret st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st
      (SND (compile_call cfn ce rt ty
        (ExtCall static skip (name,tys,ret) opts) es default_ret st))))
Proof
  Cases_on `es` >-
    (simp[compile_call_def] >> gen_tac >>
     Cases_on `emit_inst INVALID [] [] st` >> simp[] >>
     mp_tac (Q.SPECL [`INVALID`, `[]:operand list`, `[]:string list`, `st`]
       (cj 3 fixed_emit_no_invoke)) >> simp[]) >>
  rename1 `MEM _ (addr_e::args)` >> strip_tac >>
  qabbrev_tac `pos = TAKE (LENGTH tys) args` >>
  qabbrev_tac `kws = DROP (LENGTH tys) args` >>
  qabbrev_tac `arg_types = MAP (lowered_value_type ce) pos` >>
  `!st. ci_mono st (SND (lower_value cfn ce (BaseT AddressT) addr_e st)) /\
    (raw_code \/ fn_has_code st (SND (lower_value cfn ce (BaseT AddressT) addr_e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (lower_value cfn ce (BaseT AddressT) addr_e st))))` by
    (irule contained_lower_value_invokes_guarded >> metis_tac[MEM]) >>
  `!st. ci_mono st (SND (compile_ext_call_args cfn ce kws arg_types pos st)) /\
    (raw_code \/ fn_has_code st (SND (compile_ext_call_args cfn ce kws arg_types pos st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_ext_call_args cfn ce kws arg_types pos st))))` by
    (irule contained_ext_call_args_invokes_guarded >> simp[Abbr `pos`] >>
     metis_tac[MEM_TAKE, MEM]) >>
  `!st. ci_mono st (SND (compile_ext_call_kwargs cfn ce ret opts kws st)) /\
    (raw_code \/ fn_has_code st (SND (compile_ext_call_kwargs cfn ce ret opts kws st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_ext_call_kwargs cfn ce ret opts kws st))))` by
    (irule contained_ext_call_kwargs_invokes_guarded >> simp[Abbr `kws`] >>
     metis_tac[MEM_DROP_IMP, MEM]) >>
  simp[compile_call_def] >>
  qpat_assum `Abbrev (pos = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (kws = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (arg_types = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  gen_tac >> rpt (pairarg_tac >> gvs[]) >>
  rename1 `lower_value cfn ce (BaseT AddressT) addr_e st = (addr_op,after_addr)` >>
  rename1 `compile_ext_call_args cfn ce kws arg_types pos after_addr = (vs,after_args)` >>
  rename1 `compile_ext_call_kwargs cfn ce ret opts kws after_args = (_,after_kws)` >>
  `ci_mono st after_addr /\ (raw_code \/ fn_has_code st after_addr func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st after_addr))` by
    (qpat_assum `!st. ci_mono st (SND (lower_value _ _ _ _ st)) /\ _`
       (fn th => qpat_assum `lower_value _ _ _ _ st = _`
         (fn eq => ACCEPT_TAC (SIMP_RULE bool_ss [eq, SND] (Q.SPEC `st` th))))) >>
  `ci_mono after_addr after_args /\ (raw_code \/ fn_has_code after_addr after_args func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts after_addr after_args))` by
    (qpat_assum `!st. ci_mono st (SND (compile_ext_call_args _ _ _ _ _ st)) /\ _`
       (fn th => qpat_assum `compile_ext_call_args _ _ _ _ _ after_addr = _`
         (fn eq => ACCEPT_TAC (SIMP_RULE bool_ss [eq, SND] (Q.SPEC `after_addr` th))))) >>
  `ci_mono after_args after_kws /\ (raw_code \/ fn_has_code after_args after_kws func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts after_args after_kws))` by
    (qpat_assum `!st. ci_mono st (SND (compile_ext_call_kwargs _ _ _ _ _ st)) /\ _`
       (fn th => qpat_assum `compile_ext_call_kwargs _ _ _ _ _ after_args = _`
         (fn eq => ACCEPT_TAC (SIMP_RULE bool_ss [eq, SND] (Q.SPEC `after_args` th))))) >>
  rename1 `(case gas_opt of NONE => emit_op GAS [] after_kws
      | SOME g => (g,after_kws)) = (gas_arg,after_gas)` >>
  `ci_mono after_kws after_gas /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts after_kws after_gas)` by
    (Cases_on `gas_opt`
     >- (gvs[] >>
         mp_tac (Q.SPECL [`GAS`,`[]:operand list`,`after_kws`] (cj 1 fixed_emit_no_invoke)) >>
         simp[]) >>
     gvs[ci_mono_refl, added_insts_def]) >>
  rename1 `compile_external_call_kwargs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ after_gas =
    (_,after_call)` >>
  `ci_mono after_gas after_call /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts after_gas after_call)` by
    (qpat_assum `compile_external_call_kwargs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
       (fn eq => mp_tac (PART_MATCH (rand o rand o fst o dest_conj)
         ext_call_finish_no_invoke (lhs (concl eq)))) >>
     simp[]) >>
  Cases_on `ret = NoneT` >> simp[] >>
  EVERY (map (fn cut =>
    match_mp_tac (BETA_RULE (Q.INST [`b` |-> cut,
      `P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`]
      added_insts_contained_join_segments)) >>
    conj_tac >| [ALL_TAC, simp[] >> metis_tac[]])
    [`after_gas`, `after_kws`, `after_args`, `after_addr`]) >>
  simp[] >> metis_tac[]
QED

Triviality invoke_arg_membership_imp:
  (e = h \/ p ==> q) <=> (e = h ==> q) /\ (p ==> q)
Proof
  simp[DISJ_IMP_THM]
QED

val invoke_join_left_tac = CONJ_TAC THENL [simp[] >> metis_tac[], ALL_TAC];

Triviality contained_send_invokes_guarded:
  (!e ty st. MEM e es ==>
    ci_mono st (SND (cfn ce ty e st)) /\
    (raw_code \/ fn_has_code st (SND (cfn ce ty e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (cfn ce ty e st))))) ==>
  !st. ci_mono st (SND (compile_call cfn ce rt ty (Send use_gas) es d st)) /\
    (raw_code \/ fn_has_code st (SND (compile_call cfn ce rt ty (Send use_gas) es d st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_call cfn ce rt ty (Send use_gas) es d st))))
Proof
  strip_tac >>
  `!e ty. MEM e es ==> !st. ci_mono st (SND (lower_value cfn ce ty e st)) /\
      (raw_code \/ fn_has_code st (SND (lower_value cfn ce ty e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (lower_value cfn ce ty e st))))` by
    (rpt gen_tac >> strip_tac >> irule contained_lower_value_invokes_guarded >>
     metis_tac[]) >>
  `!a v g st. ci_mono st (SND (compile_send a v g st)) /\
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_send a v g st)))` by
    (simp[compile_send_def] >> ntac 3 gen_tac >>
     rpt (FIRST [irule added_insts_bind_every >> simp[fixed_emit_no_invoke],
                 gen_tac])) >>
  Cases_on `es` >> simp[compile_call_def]
  >- (gen_tac >> pairarg_tac >> gvs[] >>
      drule added_insts_emit_inst >> simp[mk_inst_def]) >>
  Cases_on `t` >> simp[compile_call_def]
  >- (gen_tac >> pairarg_tac >> gvs[] >>
      drule added_insts_emit_inst >> simp[mk_inst_def]) >>
  gen_tac >> IF_CASES_TAC >> simp[]
  >- (Cases_on `use_gas` >>
      fs[LENGTH_EQ_NUM_compute] >> gvs[] >>
      rpt (pairarg_tac >> gvs[]) >> fs[invoke_arg_membership_imp] >>
      `ci_mono st st1 /\ (raw_code \/ fn_has_code st st1 func ==>
         EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st st1))` by
        (qpat_assum `!e ty. (_ ==> !s. ci_mono s (SND (lower_value _ _ _ _ s)) /\ _) /\ _` (qspecl_then [`h`, `BaseT AddressT`] mp_tac) >>
         simp[] >> metis_tac[SND]) >>
      `ci_mono st1 st2 /\ (raw_code \/ fn_has_code st1 st2 func ==>
         EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st1 st2))` by
        (qpat_assum `!e ty. (_ ==> !s. ci_mono s (SND (lower_value _ _ _ _ s)) /\ _) /\ _` (qspecl_then [`h'`, `BaseT (UintT 256)`] mp_tac) >>
         simp[] >> metis_tac[SND]) >>
      match_mp_tac (Q.INST [`b` |-> `st1`] added_insts_contained_join_segments) >>
      invoke_join_left_tac >>
      match_mp_tac (Q.INST [`b` |-> `st2`] added_insts_contained_join_segments) >>
      invoke_join_left_tac
      >- (`ci_mono st2 st2' /\ (raw_code \/ fn_has_code st2 st2' func ==>
           EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st2 st2'))` by
        (qpat_assum `!e ty. (_ ==> !s. ci_mono s (SND (lower_value _ _ _ _ s)) /\ _) /\ _`
           (qspecl_then [`h''`, `BaseT (UintT 256)`] mp_tac) >>
         simp[] >> metis_tac[SND]) >>
      match_mp_tac (Q.INST [`b` |-> `st2'`] added_insts_contained_join_segments) >>
      simp[] >> metis_tac[SND]) >>
      metis_tac[SND]) >>
  pairarg_tac >> gvs[] >> drule added_insts_emit_inst >> simp[mk_inst_def]
QED

fun invoke_join_last_using join (g as (_, goal)) =
  let val mid = rand (rand (rand (fst (dest_conj goal)))) in
    match_mp_tac (BETA_RULE (Q.INST [`b` |-> `^mid`,
      `P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`] join)) g
  end;

val invoke_join_last_tac_guarded = invoke_join_last_using added_insts_contained_join_segments;

Triviality contained_single_value_call_invokes_guarded:
  (!e ety st. MEM e es ==>
     ci_mono st (SND (cfn ce ety e st)) /\
     (raw_code \/ fn_has_code st (SND (cfn ce ety e st)) func ==>
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (cfn ce ety e st))))) ==>
  !st. ci_mono st (SND (compile_call cfn ce rt ty
       (if self_destruct then SelfDestructTarget else RawRevert) es d st)) /\
    (raw_code \/ fn_has_code st (SND (compile_call cfn ce rt ty
       (if self_destruct then SelfDestructTarget else RawRevert) es d st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st
       (SND (compile_call cfn ce rt ty
         (if self_destruct then SelfDestructTarget else RawRevert) es d st))))
Proof
  strip_tac >>
  `!e ety. MEM e es ==> !st.
    ci_mono st (SND (lower_value cfn ce ety e st)) /\
    (raw_code \/ fn_has_code st (SND (lower_value cfn ce ety e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (lower_value cfn ce ety e st))))` by
    (rpt gen_tac >> strip_tac >> irule contained_lower_value_invokes_guarded >> metis_tac[]) >>
  `!data st. ci_mono st (SND (compile_raw_revert data st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_raw_revert data st)))` by
    (simp[compile_raw_revert_def] >> gen_tac >>
     rpt (FIRST [irule added_insts_bind_every >> simp[fixed_emit_no_invoke],
                 gen_tac])) >>
  Cases_on `self_destruct` >> Cases_on `es` >> TRY (Cases_on `t`) >>
  fs[compile_call_def, LET_THM, pairTheory.UNCURRY, fixed_emit_no_invoke,
     compile_selfdestruct_def] >>
  gen_tac >> invoke_join_last_tac_guarded >> conj_tac >> simp[fixed_emit_no_invoke] >> metis_tac[]
QED

Triviality contained_raw_log_invokes_guarded:
  (!e ety st. MEM e (es ++ FLAT (MAP raw_log_topic_exprs es)) ==>
     ci_mono st (SND (cfn ce ety e st)) /\
     (raw_code \/ fn_has_code st (SND (cfn ce ety e st)) func ==>
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (cfn ce ety e st))))) ==>
  !st. ci_mono st (SND (compile_call cfn ce rt ty RawLog es d st)) /\
    (raw_code \/ fn_has_code st (SND (compile_call cfn ce rt ty RawLog es d st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_call cfn ce rt ty RawLog es d st))))
Proof
  strip_tac >>
  `!e ety. MEM e es ==> !st.
    ci_mono st (SND (lower_value cfn ce ety e st)) /\
    (raw_code \/ fn_has_code st (SND (lower_value cfn ce ety e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (lower_value cfn ce ety e st))))` by
    (rpt gen_tac >> strip_tac >> irule contained_lower_value_invokes_guarded >> metis_tac[MEM_APPEND]) >>
  `!e. MEM e es ==> !st. ci_mono st
      (SND (compile_multi_exprs cfn ce (raw_log_topic_exprs e) st)) /\
    (raw_code \/ fn_has_code st (SND (compile_multi_exprs cfn ce (raw_log_topic_exprs e) st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_multi_exprs cfn ce (raw_log_topic_exprs e) st))))` by
    (gen_tac >> strip_tac >> irule contained_multi_exprs_invokes_guarded >>
     rpt gen_tac >> strip_tac >> first_x_assum irule >>
     simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  Cases_on `es` >> TRY (Cases_on `t`) >> TRY (Cases_on `t'`) >>
  fs[compile_call_def, LET_THM, pairTheory.UNCURRY, fixed_emit_no_invoke] >>
  gen_tac >> IF_CASES_TAC >> simp[] >>
  rpt (invoke_join_last_tac_guarded >> conj_tac >> simp[fixed_emit_no_invoke]) >> metis_tac[]
QED

Triviality raw_call_fixed_steps_no_invoke:
  (!opt st. ci_mono st (SND (case opt of NONE => emit_op GAS [] st
                         | SOME gas => (gas,st))) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (case opt of NONE => emit_op GAS [] st
                         | SOME gas => (gas,st))))) /\
  (!n st. ci_mono st (SND (compile_raw_call_outbuf n st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_raw_call_outbuf n st)))) /\
  (!st. ci_mono st (SND (compile_msg_data_to_memory st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_msg_data_to_memory st)))) /\
  (!to ptr len gas value ct n rof result result_ptr st.
    ci_mono st (SND (compile_raw_call_finish to ptr len gas value ct n rof result result_ptr st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st
      (SND (compile_raw_call_finish to ptr len gas value ct n rof result result_ptr st))))
Proof
  rpt conj_tac >> rpt gen_tac
  >- (Cases_on `opt` >> simp[fixed_emit_no_invoke] >> simp[ci_mono_refl, added_insts_def])
  >- (Cases_on `n > 0` >> simp[compile_raw_call_outbuf_def, LET_THM] >>
      rpt (FIRST [irule added_insts_bind_every >> conj_tac,
                  gen_tac, CHANGED_TAC (simp[fixed_emit_no_invoke, added_insts_return_every])]))
  >- (simp[compile_msg_data_to_memory_def, contextTheory.compile_alloc_dynamic_def] >>
      rpt (FIRST [irule added_insts_bind_every >> conj_tac,
                  irule added_insts_ignore_every >> conj_tac, gen_tac,
                  CHANGED_TAC (simp[fixed_emit_no_invoke, added_insts_return_every])])) >>
  Cases_on `ct` >> Cases_on `rof` >> Cases_on `n > 0` >>
  simp[compile_raw_call_finish_def, compile_select_def, LET_THM] >>
  rpt (FIRST [irule added_insts_bind_every >> conj_tac,
              irule added_insts_ignore_every >> conj_tac, gen_tac,
              CHANGED_TAC (simp[fixed_emit_no_invoke, added_insts_return_every,
                               added_insts_fresh_label_every, added_insts_new_block_every])])
QED

Triviality contained_raw_call_invokes_guarded:
  (!e ety st. MEM e es ==>
     ci_mono st (SND (cfn ce ety e st)) /\
     (raw_code \/ fn_has_code st (SND (cfn ce ety e st)) func ==>
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (cfn ce ety e st))))) ==>
  !st. ci_mono st (SND (compile_call cfn ce rt ty
       (if from_calldata then RawCallCalldataTarget flags else RawCallTarget flags) es d st)) /\
    (raw_code \/ fn_has_code st (SND (compile_call cfn ce rt ty
       (if from_calldata then RawCallCalldataTarget flags else RawCallTarget flags) es d st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st
       (SND (compile_call cfn ce rt ty
         (if from_calldata then RawCallCalldataTarget flags else RawCallTarget flags) es d st))))
Proof
  strip_tac >>
  `!e ety. MEM e es ==> !st.
    ci_mono st (SND (lower_value cfn ce ety e st)) /\
    (raw_code \/ fn_has_code st (SND (lower_value cfn ce ety e st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (lower_value cfn ce ety e st))))` by
    (rpt gen_tac >> strip_tac >> irule contained_lower_value_invokes_guarded >> metis_tac[]) >>
  `!kw. (!e. MEM e kw ==> MEM e es) ==> !st. ci_mono st
      (SND (compile_ext_call_kwargs cfn ce NoneT flags.rcf_kws kw st)) /\
    (raw_code \/ fn_has_code st (SND (compile_ext_call_kwargs cfn ce NoneT flags.rcf_kws kw st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_ext_call_kwargs cfn ce NoneT flags.rcf_kws kw st))))` by
    (gen_tac >> strip_tac >> irule contained_ext_call_kwargs_invokes_guarded >> metis_tac[]) >>
  Cases_on `from_calldata` >> Cases_on `es` >> TRY (Cases_on `t`) >>
  Cases_on `flags.rcf_max_outsize = 0` >>
  fs[compile_call_def, LET_THM, pairTheory.UNCURRY, fixed_emit_no_invoke] >>
  gen_tac >>
  rpt (CHANGED_TAC (invoke_join_last_tac_guarded >>
    simp[fixed_emit_no_invoke, raw_call_fixed_steps_no_invoke])) >>
  qmatch_goalsub_rename_tac `case gas_opt of NONE => emit_op GAS [] _ | SOME g => (g,_)` >>
  Cases_on `gas_opt` >> simp[fixed_emit_no_invoke] >>
  rpt (CHANGED_TAC (invoke_join_last_tac_guarded >> conj_tac >> simp[fixed_emit_no_invoke])) >> metis_tac[MEM]
QED

fun invoke_free_steps_tac thms = rpt (FIRST [
  irule added_insts_bind_every >> conj_tac,
  irule added_insts_ignore_every >> conj_tac,
  gen_tac,
  CHANGED_TAC (simp (fixed_emit_no_invoke :: added_insts_return_every ::
    added_insts_fresh_label_every :: added_insts_new_block_every :: thms))]);

Triviality create_fixed_steps_no_invoke:
  (!ptr len value salt rof st.
    ci_mono st (SND (compile_create_dispatch ptr len value salt rof st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_create_dispatch ptr len value salt rof st)))) /\
  (!target st. ci_mono st (SND (compile_create_proxy_buf target st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_create_proxy_buf target st)))) /\
  (!target value salt rof st.
    ci_mono st (SND (compile_create_copy target value salt rof st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_create_copy target value salt rof st)))) /\
  (!is_lit target offset st.
    ci_mono st (SND (compile_create_blueprint_check is_lit target offset st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_create_blueprint_check is_lit target offset st)))) /\
  (!target value salt offset size ptr len rof st.
    ci_mono st (SND (compile_create_blueprint_append target value salt offset size ptr len rof st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st
      (SND (compile_create_blueprint_append target value salt offset size ptr len rof st))))
Proof
  `!result rof st. ci_mono st (SND (compile_check_create_result result rof st)) /\
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_check_create_result result rof st)))` by
    (ntac 2 gen_tac >> Cases_on `rof` >> simp[compile_check_create_result_def] >>
     invoke_free_steps_tac []) >>
  rpt conj_tac >> rpt gen_tac
  >- (Cases_on `salt` >> simp[compile_create_dispatch_def] >> invoke_free_steps_tac [])
  >- (simp[compile_create_proxy_buf_def] >> invoke_free_steps_tac [])
  >- (Cases_on `salt` >> simp[compile_create_copy_def, contextTheory.compile_alloc_dynamic_def] >>
      invoke_free_steps_tac [])
  >- (Cases_on `is_lit` >> simp[compile_create_blueprint_check_def] >>
      invoke_free_steps_tac []) >>
  Cases_on `salt` >> Cases_on `len = Lit 0w` >>
  simp[compile_create_blueprint_append_def, contextTheory.compile_alloc_dynamic_def] >>
  invoke_free_steps_tac [contextTheory.compile_copy_memory_dynamic_def]
QED

Triviality opcode_preservation_invoke_suffix:
  symbolic_frame ^code_prefix_frame m /\
  (!st. EVERY (\i. i.inst_opcode <> INVOKE) (state_insts st) ==>
        EVERY (\i. i.inst_opcode <> INVOKE) (state_insts (SND (m st)))) ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (m st)))
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE) (added_insts st (SND (m st)))` by
    (irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
     simp[]) >>
  fs[EVERY_MEM]
QED

Triviality create_operand_copies_no_invoke:
  (!ce dst rows st. ci_mono st (SND (compile_abi_encode_values_to_buf ce dst rows st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_abi_encode_values_to_buf ce dst rows st)))) /\
  (!src dst n loc st. ci_mono st (SND (compile_slot_to_memory src dst n loc st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_slot_to_memory src dst n loc st)))) /\
  (!ctor imm src dst n off st.
    ci_mono st (SND (compile_imm_copy_to_memory ctor imm src dst n off st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_imm_copy_to_memory ctor imm src dst n off st))))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  strip_assume_tac code_prefix_frame_abi_steps >>
  `!opc ops. symbolic_frame ^code_prefix_frame (emit_op opc ops) /\
             symbolic_frame ^code_prefix_frame (emit_void opc ops)` by
    simp[symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  `!opc ops outs. symbolic_frame ^code_prefix_frame (emit_inst opc ops outs)` by
    simp[symbolic_frame_emit_inst] >>
  `!n. symbolic_frame ^code_prefix_frame (compile_alloc_buffer n)` by
    simp[symbolic_frame_alloc_buffer] >>
  `!a b n l k c. symbolic_frame ^code_prefix_frame
      (compile_word_copy_loop a b n l k c)` by
    simp[symbolic_frame_word_copy, symbolic_frame_word_copy_base,
         symbolic_frame_ptr_load, symbolic_frame_ptr_store] >>
  simp[ci_mono_compile_abi_encode_values_to_buf, ci_mono_compile_imm_copy_to_memory] >>
  `!src dst n loc st. ci_mono st (SND (compile_slot_to_memory src dst n loc st))` by
    simp[contextTheory.compile_slot_to_memory_def, ci_mono_compile_word_copy_loop] >>
  simp[] >> rpt conj_tac >> rpt gen_tac >> irule opcode_preservation_invoke_suffix >>
  simp([symbolic_frame_abi_encode_values_to_buf, symbolic_frame_slot_to_memory,
        symbolic_frame_imm_copy] @
    map no_invoke_opcode_rule
      [outcomes_free_abi_encode_values_to_buf, outcomes_free_slot_to_memory,
       opcode_every_imm_copy_to_memory])
QED

Triviality create_snapshot_no_invoke:
  !ce vv ty st. ci_mono st (SND (compile_create_snapshot ce vv ty st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_create_snapshot ce vv ty st)))
Proof
  rpt gen_tac >> Cases_on `vv_location vv` >> TRY (Cases_on `x`) >>
  simp[compile_create_snapshot_def, LET_THM, contextTheory.compile_copy_memory_dynamic_def] >>
  invoke_free_steps_tac [create_operand_copies_no_invoke]
QED

val contained_invokes_guarded = ``\func Q (m:'a compiler). !st.
  ci_mono st (SND (m st)) /\
  (raw_code \/ fn_has_code st (SND (m st)) func ==>
   EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (m st))))``;
val contained_value_invokes_guarded = inst [alpha |-> ``:vyper_value``] contained_invokes_guarded;
val contained_values_invokes_guarded = inst [alpha |-> ``:vyper_value list``] contained_invokes_guarded;

fun invoke_guard_leaf_tac (goal as (_, w)) =
  if can (match_term ``raw_code \/ fn_has_code a b func ==> EVERY P insts``) w then
    (Cases_on `raw_code` >> fs[]) goal
  else NO_TAC goal;

fun invoke_contained_steps_using bind ignore thms = rpt (FIRST [
  CHANGED_TAC (simp ([fixed_emit_no_invoke, added_insts_return_every,
    added_insts_fresh_label_every, added_insts_new_block_every, LET_THM,
    pairTheory.FORALL_PROD, pairTheory.UNCURRY_DEF] @ thms)),
  (ho_match_mp_tac bind ORELSE irule bind) >> conj_tac,
  (ho_match_mp_tac ignore ORELSE irule ignore) >> conj_tac,
  gen_tac]);

val invoke_contained_steps_tac_guarded = invoke_contained_steps_using
  added_insts_contained_bind_guarded added_insts_contained_ignore_guarded;

Triviality contained_create_ctor_args_invokes_guarded:
  !es. (!e. MEM e es ==> ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)) ==>
    ^contained_values_invokes_guarded func Q (compile_create_ctor_args cfn ce es)
Proof
  Induct >> simp[Once compile_create_ctor_args_def, added_insts_return_every] >>
  gen_tac >> strip_tac >>
  `^contained_values_invokes_guarded func Q (compile_create_ctor_args cfn ce es)` by metis_tac[] >>
  invoke_contained_steps_tac_guarded [materialization_no_invoke] >> metis_tac[]
QED

Triviality contained_create_blueprint_args_invokes_guarded:
  (!e. MEM e es ==> ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)) ==>
  ^(inst [alpha |-> ``:operand # operand``] contained_invokes_guarded) func Q
    (compile_create_blueprint_args cfn ce raw later es)
Proof
  strip_tac >>
  `^contained_values_invokes_guarded func Q (compile_create_ctor_args cfn ce es)` by
    (irule contained_create_ctor_args_invokes_guarded >> simp[]) >>
  `!vv. ^(inst [alpha |-> ``:operand``] contained_invokes_guarded) func Q (unwrap_value ce vv)` by
    (simp[ci_mono_unwrap_value] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`ce`, `vv`, `st`] (cj 1 staging_steps_no_invoke)) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `raw` >> simp[compile_create_blueprint_args_def]
  >- (Cases_on `es` >> TRY (Cases_on `t`) >>
      fs[compile_create_blueprint_args_def, added_insts_return_every] >>
      invoke_contained_steps_tac_guarded [materialization_no_invoke] >> metis_tac[MEM]) >>
  IF_CASES_TAC >> fs[added_insts_return_every] >>
  invoke_contained_steps_tac_guarded [create_operand_copies_no_invoke] >> metis_tac[MEM]
QED

Triviality contained_create_salt_invokes_guarded:
  (!e. opt = SOME e ==> ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)) ==>
  ^(inst [alpha |-> ``:operand option``] contained_invokes_guarded) func Q
    (compile_create_salt cfn ce opt)
Proof
  Cases_on `opt` >> simp[compile_create_salt_def, added_insts_return_every] >>
  strip_tac >> drule contained_lower_value_invokes_guarded >> strip_tac >>
  invoke_contained_steps_tac_guarded [] >> metis_tac[]
QED

val contained_operand_invokes_guarded = inst [alpha |-> ``:operand``] contained_invokes_guarded;

Triviality contained_raw_create_invokes_guarded:
  (!e. e = bytecode \/ e = value \/ MEM e args \/ salt = SOME e ==>
     ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)) ==>
  ^contained_operand_invokes_guarded func Q (compile_raw_create cfn ce bytecode value args salt rof)
Proof
  strip_tac >>
  `^contained_value_invokes_guarded func Q (cfn ce (expr_type bytecode) bytecode)` by simp[] >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce (expr_type value) value)` by
    (simp[] >> irule contained_lower_value_invokes_guarded >> metis_tac[]) >>
  `^contained_values_invokes_guarded func Q (compile_create_ctor_args cfn ce args)` by
    (irule contained_create_ctor_args_invokes_guarded >> metis_tac[]) >>
  `^(inst [alpha |-> ``:operand option``] contained_invokes_guarded) func Q
      (compile_create_salt cfn ce salt)` by
    (irule contained_create_salt_invokes_guarded >> metis_tac[]) >>
  Cases_on `args` >>
  fs[compile_raw_create_def, LET_THM] >>
  invoke_contained_steps_tac_guarded [create_operand_copies_no_invoke, create_snapshot_no_invoke,
    create_fixed_steps_no_invoke, contextTheory.compile_copy_memory_dynamic_def] >> metis_tac[MEM]
QED

Triviality contained_create_offset_invokes_guarded:
  ^contained_operand_invokes_guarded func Q (lower_value cfn ce (expr_type e) e) ==>
  ^contained_operand_invokes_guarded func Q
    (case origin_fold_value e of
       Literal _ (IntL i) => comp_return (Lit (i2w i))
     | _ => lower_value cfn ce (expr_type e) e)
Proof
  Cases_on `origin_fold_value e` >> simp[added_insts_return_every] >>
  TRY (Cases_on `l`) >> simp[added_insts_return_every] >> metis_tac[]
QED

Triviality contained_create_call_invokes_guarded:
  (!e ety. MEM e es ==> ^contained_value_invokes_guarded func Q (cfn ce ety e)) ==>
  ^contained_value_invokes_guarded func Q
    (compile_call cfn ce rt (ty:type) (CreateTarget kind has_salt rof order) es (dflt:expr option))
Proof
  strip_tac >>
  `!e ety. MEM e es ==> ^contained_operand_invokes_guarded func Q (lower_value cfn ce ety e)` by
    (rpt gen_tac >> strip_tac >> simp[] >> irule contained_lower_value_invokes_guarded >> metis_tac[]) >>
  `!e. MEM e es ==> ^contained_operand_invokes_guarded func Q
    (case origin_fold_value e of
       Literal _ (IntL i) => comp_return (Lit (i2w i))
     | _ => lower_value cfn ce (expr_type e) e)` by
    (rpt gen_tac >> strip_tac >> irule contained_create_offset_invokes_guarded >> simp[]) >>
  `!opt. (!e. opt = SOME e ==> MEM e es) ==>
    ^(inst [alpha |-> ``:operand option``] contained_invokes_guarded) func Q
      (compile_create_salt cfn ce opt)` by
    (gen_tac >> strip_tac >> irule contained_create_salt_invokes_guarded >> metis_tac[]) >>
  `!args raw later. (!e. MEM e args ==> MEM e es) ==>
    ^(inst [alpha |-> ``:operand # operand``] contained_invokes_guarded) func Q
      (compile_create_blueprint_args cfn ce raw later args)` by
    (rpt gen_tac >> strip_tac >> irule contained_create_blueprint_args_invokes_guarded >> metis_tac[]) >>
  `!bc value args salt. MEM bc es /\ MEM value es /\
      (!e. MEM e args \/ salt = SOME e ==> MEM e es) ==>
    ^contained_operand_invokes_guarded func Q (compile_raw_create cfn ce bc value args salt rof)` by
    (rpt gen_tac >> strip_tac >> irule contained_raw_create_invokes_guarded >> metis_tac[]) >>
  `!t (p:operand # compile_state). SND (as_stack_val t p) = SND p` by
    simp[pairTheory.FORALL_PROD, as_stack_val_def] >>
  fs[compile_call_def] >>
  Cases_on `es` >-
    (fs[compile_create_call_def] >> invoke_contained_steps_tac_guarded []) >>
  rename1 `MEM _ (target::rest)` >>
  Cases_on `rest` >-
    (fs[compile_create_call_def] >> invoke_contained_steps_tac_guarded []) >>
  rename1 `MEM _ (target::value::args)` >>
  Cases_on `args` >> TRY (Cases_on `t`) >> Cases_on `kind` >> Cases_on `has_salt` >>
  fs[compile_create_call_def] >>
  rpt (FIRST [CHANGED_TAC (invoke_contained_steps_tac_guarded [create_fixed_steps_no_invoke]),
    IF_CASES_TAC >> fs[]]) >>
  Cases_on `raw_code` >> fs[] >>
  first_x_assum irule >>
  simp[] >> metis_tac[MEM_FRONT_NOT_NIL, MEM_LAST_NOT_NIL, NOT_NIL_CONS, MEM]
QED

Triviality contained_noninternal_call_invokes_guarded:
  (!ann id. target <> IntCall ann id) /\
  (!e ety. MEM e es \/ (target = RawLog /\ MEM e (FLAT (MAP raw_log_topic_exprs es))) ==>
     ^contained_value_invokes_guarded func Q (cfn ce ety e)) ==>
  ^contained_value_invokes_guarded func Q (compile_call cfn ce rt (ty:type) target es (dflt:expr option))
Proof
  Cases_on `target` >> simp[] >> strip_tac >>
  FIRST [irule contained_send_invokes_guarded,
    irule contained_raw_log_invokes_guarded,
    irule (BETA_RULE contained_create_call_invokes_guarded),
    match_mp_tac (SIMP_RULE bool_ss []
      (Q.INST [`self_destruct` |-> `F`] contained_single_value_call_invokes_guarded)),
    match_mp_tac (SIMP_RULE bool_ss []
      (Q.INST [`self_destruct` |-> `T`] contained_single_value_call_invokes_guarded)),
    match_mp_tac (SIMP_RULE bool_ss []
      (Q.INST [`from_calldata` |-> `F`] contained_raw_call_invokes_guarded)),
    match_mp_tac (SIMP_RULE bool_ss []
      (Q.INST [`from_calldata` |-> `T`] contained_raw_call_invokes_guarded)),
    (qmatch_goalsub_rename_tac `ExtCall _ _ signature _` >>
     PairCases_on `signature` >> irule contained_extcall_invokes_guarded)] >>
  fs[MEM_APPEND] >> metis_tac[]
QED

val invoke_bind_tac = invoke_bind_using added_insts_contained_bind;
val invoke_join_last_tac = invoke_join_last_using added_insts_contained_join;
val invoke_contained_steps_tac = invoke_contained_steps_using
  added_insts_contained_bind added_insts_contained_ignore;

val contained_invokes =
  rhs (concl (SIMP_CONV bool_ss [] (subst [``raw_code:bool`` |-> ``F``] contained_invokes_guarded)));
val contained_value_invokes = inst [alpha |-> ``:vyper_value``] contained_invokes;
val contained_operand_invokes = inst [alpha |-> ``:operand``] contained_invokes;
val contained_values_invokes = inst [alpha |-> ``:vyper_value list``] contained_invokes;

val contained_ext_call_args_invokes = contained_guard `F` contained_ext_call_args_invokes_guarded;
val contained_ext_call_kwarg_invokes = contained_guard `F` contained_ext_call_kwarg_invokes_guarded;
val contained_ext_call_kwargs_invokes = contained_guard `F` contained_ext_call_kwargs_invokes_guarded;
val contained_extcall_invokes = contained_guard `F` contained_extcall_invokes_guarded;
val contained_send_invokes = contained_guard `F` contained_send_invokes_guarded;
val contained_single_value_call_invokes = contained_guard `F` contained_single_value_call_invokes_guarded;
val contained_raw_log_invokes = contained_guard `F` contained_raw_log_invokes_guarded;
val contained_raw_call_invokes = contained_guard `F` contained_raw_call_invokes_guarded;
val contained_create_ctor_args_invokes = contained_guard `F` contained_create_ctor_args_invokes_guarded;
val contained_create_blueprint_args_invokes = contained_guard `F` contained_create_blueprint_args_invokes_guarded;
val contained_create_salt_invokes = contained_guard `F` contained_create_salt_invokes_guarded;
val contained_raw_create_invokes = contained_guard `F` contained_raw_create_invokes_guarded;
val contained_create_offset_invokes = contained_guard `F` contained_create_offset_invokes_guarded;
val contained_create_call_invokes = contained_guard `F` contained_create_call_invokes_guarded;
val contained_noninternal_call_invokes = contained_guard `F` contained_noninternal_call_invokes_guarded;

val direct_invoke_cut = ``\ce id es start end_call func inst.
    ?after_return after_supplied before_invoke after_invoke
     prefix supplied_ops default_ops returns_count return_buf_size flags arg_types.
      ce.ce_func_info (nsid_to_string id) = (returns_count,return_buf_size,flags) /\
      arg_types = TAKE (LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)))
                    (ce.ce_func_param_types (nsid_to_string id)) /\
      (if returns_count = 0 /\ 0 < return_buf_size then
         ?buf. compile_alloc_buffer return_buf_size start = (buf,after_return) /\
               prefix = [buf.buf_operand]
       else if 0 < returns_count then
         ?buf. compile_alloc_buffer (32 * returns_count) start = (buf,after_return) /\
               prefix = []
       else after_return = start /\ prefix = []) /\
      compile_stage_intcall_args compile_expr ce es flags arg_types
        after_return = (supplied_ops,after_supplied) /\
      compile_stage_intcall_args compile_expr (cenv_without_defaults ce (nsid_to_string id))
        (omitted_defaults ce (nsid_to_string id) (LENGTH es))
        (DROP (LENGTH es) flags) (DROP (LENGTH es) arg_types)
        after_supplied = (default_ops,before_invoke) /\
      fn_has_code start after_return func /\
      fn_has_code after_return after_supplied func /\
      fn_has_code after_supplied before_invoke func /\
      cs_extends start before_invoke /\
      cs_extends before_invoke after_invoke /\
      cs_extends after_invoke end_call /\
      fn_has_code before_invoke after_invoke func /\
      same_blocks before_invoke after_invoke /\
      emitted_insts before_invoke after_invoke = [inst] /\
      inst.inst_opcode = INVOKE /\
      LENGTH inst.inst_outputs = returns_count /\
      ALL_DISTINCT inst.inst_outputs /\
      decode_invoke inst = SOME
        (internal_fn_label (ce.ce_func_ids (nsid_to_string id))
          (nsid_to_string id) (ce.ce_func_param_types (nsid_to_string id))
          ce.ce_is_ctor, prefix ++ supplied_ops ++ default_ops)``;

Triviality contained_intcall_invoke_origin:
  compile_call compile_expr ce rt ty (IntCall ann id) es default_ret start =
    (call_vv,end_call) /\
  fn_has_code start end_call func /\
  (!e st. MEM e es /\
          fn_has_code st (SND (compile_expr ce (expr_type e) e st)) func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_expr ce (expr_type e) e st)))) /\
  (!e st. MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) /\
          fn_has_code st (SND (compile_expr (cenv_without_defaults ce (nsid_to_string id))
                                           (expr_type e) e st)) func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_expr (cenv_without_defaults ce (nsid_to_string id))
                                         (expr_type e) e st)))) ==>
  !inst. MEM inst (added_insts start end_call) /\ inst.inst_opcode = INVOKE ==>
    Q inst \/
    ^direct_invoke_cut ce id es start end_call func inst
Proof
  BETA_TAC >>
  strip_tac >> drule intcall_invoke_origins_and_operands >> strip_tac >>
  `cs_extends start after_supplied /\ cs_extends start before_invoke /\
   cs_extends before_invoke end_call /\ cs_extends after_supplied end_call /\
   cs_extends after_return end_call` by
    metis_tac[cs_extends_trans] >>
  `fn_has_code start after_return func /\
   fn_has_code after_return after_supplied func /\
   fn_has_code after_supplied before_invoke func /\
   fn_has_code before_invoke after_invoke func` by
    (rpt conj_tac
     >- (match_mp_tac (Q.SPECL [`start`, `start`, `after_return`, `end_call`, `func`] fn_has_code_mid) >>
         simp[cs_extends_refl])
     >- (match_mp_tac (Q.SPECL [`start`, `after_return`, `after_supplied`, `end_call`, `func`] fn_has_code_mid) >>
         simp[])
     >- (match_mp_tac (Q.SPECL [`start`, `after_supplied`, `before_invoke`, `end_call`, `func`] fn_has_code_mid) >>
         simp[])
     >- (match_mp_tac (Q.SPECL [`start`, `before_invoke`, `after_invoke`, `end_call`, `func`] fn_has_code_mid) >>
         simp[])) >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts after_return after_supplied) /\
   EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts after_supplied before_invoke)` by
    (conj_tac
     >- (qspecl_then [`Q`,`func`,`compile_expr`,`ce`,`es`,`flags`,`arg_types`]
           mp_tac stage_intcall_contained_invokes >>
         impl_tac >- (simp[cj 1 compile_expr_ci_mono] >> metis_tac[]) >>
         disch_then (qspec_then `after_return` mp_tac) >> gvs[])
     >- (qspecl_then [`Q`,`func`,`compile_expr`,
           `cenv_without_defaults ce (nsid_to_string id)`,`defaults`,
           `DROP (LENGTH es) flags`,`DROP (LENGTH es) arg_types`]
           mp_tac stage_intcall_contained_invokes >>
         impl_tac >- (simp[cj 1 compile_expr_ci_mono] >> metis_tac[]) >>
         disch_then (qspec_then `after_supplied` mp_tac) >> gvs[])) >>
  gen_tac >> strip_tac >>
  `MEM inst (added_insts after_return after_supplied) \/
   MEM inst (added_insts after_supplied before_invoke) \/ inst = call_inst` by
    (qpat_assum `!i. MEM i (added_insts start end_call) /\ _ ==> _`
       (qspec_then `inst` mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac
  >- (DISJ1_TAC >> fs[EVERY_MEM] >> metis_tac[])
  >- (DISJ1_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
  DISJ2_TAC >> qexistsl_tac
    [`after_return`,`after_supplied`,`before_invoke`,`after_invoke`,
     `prefix`,`supplied_ops`,`default_ops`,`returns_count`,`return_buf_size`,`flags`] >>
  gvs[]
QED

Triviality contained_invoke_at_call:
  (!e ety. MEM e (call_callback_children es dflt) ==>
     ^contained_value_invokes func Q (compile_expr ce ety e)) /\
  (!ann id e. target = IntCall ann id /\
      MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) ==>
     ^contained_value_invokes func Q
       (compile_expr (cenv_without_defaults ce (nsid_to_string id)) (expr_type e) e)) /\
  (!ann id start result stop inst. target = IntCall ann id /\
      compile_call compile_expr ce ty ret_ty target es dflt start = (result,stop) /\
      fn_has_code start stop func /\
      ^direct_invoke_cut ce id es start stop func inst ==> Q inst) ==>
  ^contained_value_invokes func Q (compile_expr ce ret_ty (Call ty target es dflt))
Proof
  rpt strip_tac >> Cases_on `?ann id. target = IntCall ann id`
  >- (gvs[] >> simp[cj 1 compile_expr_ci_mono, EVERY_MEM] >>
      rpt strip_tac >>
      Cases_on `compile_call compile_expr ce ty ret_ty (IntCall ann id) es dflt st` >>
      fs[compile_expr_call] >>
      drule (BETA_RULE contained_intcall_invoke_origin) >>
      disch_then (qspecl_then [`func`, `Q`, `i`] mp_tac) >>
      simp[EVERY_MEM] >> impl_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!start result stop inst. _ ==> Q inst` kall_tac >>
          fs[EVERY_MEM, call_callback_children_def] >> metis_tac[]) >>
      disch_then (DISJ_CASES_THEN2 ACCEPT_TAC assume_tac) >>
      qpat_x_assum `!start result stop inst. _ ==> Q inst`
        (qspecl_then [`st`, `q`, `r`, `i`] mp_tac) >> simp[]) >>
  simp[compile_expr_call] >> irule (BETA_RULE contained_noninternal_call_invokes) >>
  fs[call_callback_children_def, MEM_APPEND] >> metis_tac[]
QED

Triviality omitted_default_source_row:
  MEM e (omitted_defaults ce name nargs) ==>
  ?ds. MEM (name,ds) ce.ce_func_defaults /\ MEM e ds
Proof
  simp[omitted_defaults_def] >>
  Cases_on `ALOOKUP ce.ce_func_defaults name` >> simp[] >>
  strip_tac >> metis_tac[ALOOKUP_MEM, MEM_DROP_IMP]
QED

Triviality contained_call_from_smaller_exprs:
  (!child env aty.
     expr_size child + cenv_defaults_size env <
       expr_size (Call ty target es dflt) + cenv_defaults_size ce /\
     E env /\ ~supported_expr_exists R child ==>
     ^contained_value_invokes func Q (compile_expr env aty child)) /\
  E ce /\ ~supported_expr_exists R (Call ty target es dflt) /\
  (((!key. E (cenv_without_defaults ce key)) /\
    EVERY (\row. ~supported_exprs_exists R (SND row)) ce.ce_func_defaults) \/
   (!ann id e. target = IntCall ann id /\
      MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) ==>
      ^contained_value_invokes func Q
        (compile_expr (cenv_without_defaults ce (nsid_to_string id)) (expr_type e) e))) /\
  (!ann id start result stop inst. target = IntCall ann id /\
      compile_call compile_expr ce ty ret_ty target es dflt start = (result,stop) /\
      fn_has_code start stop func /\
      ^direct_invoke_cut ce id es start stop func inst ==> Q inst) ==>
  ^contained_value_invokes func Q (compile_expr ce ret_ty (Call ty target es dflt))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac contained_invoke_at_call >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> first_x_assum irule >> simp[] >>
      conj_tac >- (drule_all call_callback_child_supported >> simp[]) >>
      drule call_callback_child_bound >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `_ \/ (!ann id e. _)` strip_assume_tac
      >- (first_x_assum irule >> simp[] >>
          conj_tac
          >- (drule omitted_default_source_row >> strip_tac >>
              qpat_x_assum `EVERY _ ce.ce_func_defaults` mp_tac >>
              simp[EVERY_MEM, supported_exprs_exists_every, EXISTS_MEM] >>
              disch_then (qspec_then `(nsid_to_string id,ds)` mp_tac) >>
              simp[] >> disch_then (qspec_then `e` mp_tac) >> simp[]) >>
          drule omitted_default_bound >> simp[expr_size_def] >> decide_tac) >>
      qpat_x_assum `!ann id e. target = IntCall ann id /\ _ ==> _`
        (qspecl_then [`ann`,`id`,`e`] mp_tac) >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Triviality added_insts_contained_uncurry_guarded:
  (!st. ci_mono st (SND (m st)) /\
        (raw_code \/ fn_has_code st (SND (m st)) func ==>
         EVERY P (added_insts st (SND (m st))))) /\
  (!v st. ci_mono st (SND (k v st)) /\
          (raw_code \/ fn_has_code st (SND (k v st)) func ==>
           EVERY P (added_insts st (SND (k v st))))) ==>
  ci_mono st (SND (UNCURRY k (m st))) /\
  (raw_code \/ fn_has_code st (SND (UNCURRY k (m st))) func ==>
   EVERY P (added_insts st (SND (UNCURRY k (m st)))))
Proof
  strip_tac >> drule_all added_insts_contained_bind_guarded >>
  disch_then (qspec_then `st` mp_tac) >>
  simp[comp_bind_def, LET_THM, pairTheory.UNCURRY] >> metis_tac[]
QED

Triviality compile_ifexp_arm_no_invoke:
  ci_mono st (SND (compile_ifexp_arm ce rty aty vv st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (compile_ifexp_arm ce rty aty vv st)))
Proof
  simp[ci_mono_compile_ifexp_arm] >>
  irule opcode_preservation_invoke_suffix >>
  conj_tac
  >- (rpt strip_tac >>
      irule (no_invoke_opcode_rule outcomes_free_ifexp_arm) >>
      simp[]) >>
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  simp[symbolic_frame_ifexp_arm, symbolic_frame_alloc_buffer, symbolic_frame_emit_op]
QED

Triviality added_insts_fresh_var_every:
  ci_mono st (SND (fresh_var st)) /\
  EVERY P (added_insts st (SND (fresh_var st)))
Proof
  `state_insts (SND (fresh_var st)) = state_insts st` by
    simp[fresh_var_def, state_insts_def, all_blocks_def] >>
  simp[ci_mono_fresh_var, added_insts_def]
QED

Triviality compile_merge_edges_no_invoke:
  (!xs ys st. ci_mono st (SND (merge_else_edge xs ys st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (merge_else_edge xs ys st)))) /\
  (!vs xs st. ci_mono st (SND (merge_then_edge vs xs st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (merge_then_edge vs xs st))))
Proof
  conj_tac
  >- (Induct_on `xs` >> Cases_on `ys` >>
      simp[merge_else_edge_def, added_insts_return_every] >>
      rpt gen_tac >> irule added_insts_bind_every >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule added_insts_bind_every >>
          simp[added_insts_return_every]) >>
      IF_CASES_TAC >> simp[added_insts_return_every] >>
      irule added_insts_bind_every >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule added_insts_ignore_every >>
          simp[fixed_emit_no_invoke, added_insts_return_every]) >>
      simp[added_insts_fresh_var_every]) >>
  Induct_on `vs` >> Cases_on `xs` >>
  simp[merge_then_edge_def, added_insts_return_every] >>
  rpt gen_tac >> rename1 `merge_then_edge (slot::vs) _ _` >>
  Cases_on `slot` >> simp[merge_then_edge_def] >>
  irule added_insts_ignore_every >> simp[fixed_emit_no_invoke]
QED

Triviality added_insts_empty:
  added_insts st st = []
Proof
  simp[added_insts_def]
QED

Triviality contained_ifexp_invokes_guarded:
  ^contained_value_invokes_guarded func Q (cfn ce (BaseT BoolT) cond_e) /\
  ^contained_value_invokes_guarded func Q (cfn ce ty then_e) /\
  ^contained_value_invokes_guarded func Q (cfn ce ty else_e) ==>
  ^contained_value_invokes_guarded func Q
    (compile_expr_body cfn bfn tfn ce ty (IfExp ann cond_e then_e else_e))
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce (BaseT BoolT) cond_e)` by
    (BETA_TAC >> irule contained_lower_value_invokes_guarded >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >> Cases_on `is_word_type ann` >>
  simp[compile_expr_body_def, expr_type_def, LET_THM] >>
  rpt (FIRST [
    match_mp_tac (BETA_RULE
      (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`]
       added_insts_contained_uncurry_guarded)) >> conj_tac,
    match_mp_tac (BETA_RULE
      (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`]
       added_insts_contained_ignore_guarded)) >> conj_tac,
    CHANGED_TAC (simp[fixed_emit_no_invoke, compile_ifexp_arm_no_invoke,
                     compile_merge_edges_no_invoke, added_insts_fresh_var_every,
                     added_insts_fresh_label_every,
                     added_insts_new_block_every, added_insts_return_every,
                     ci_mono_refl, added_insts_empty]),
    gen_tac]) >> Cases_on `raw_code` >> fs[]
QED

Triviality no_invoke_steps_imply_contained:
  EVERY (\i. i.inst_opcode <> INVOKE) insts ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) insts
Proof
  simp[EVERY_MEM]
QED

Triviality contained_attribute_invokes_guarded:
  ^contained_value_invokes_guarded func Q (cfn ce ty base_e) ==>
  ^contained_value_invokes_guarded func Q (compile_attribute cfn ce rty ty base_e fld_name)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  simp[compile_attribute_def] >> invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

Triviality contained_struct_fields_invokes_guarded:
  (!name e. MEM (name,e) fields ==>
    ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)) ==>
  ^contained_operand_invokes_guarded func Q (compile_struct_lit cfn ce ty fields buf off)
Proof
  qid_spec_tac `off` >> Induct_on `fields` >>
  simp[compile_struct_lit_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[] >> rpt gen_tac >> strip_tac >>
  `^contained_value_invokes_guarded func Q (cfn ce (expr_type h1) h1)` by metis_tac[] >>
  `!name e. MEM (name,e) fields ==>
      ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)` by metis_tac[] >>
  `!off. ^contained_operand_invokes_guarded func Q (compile_struct_lit cfn ce ty fields buf off)` by
    (rule_assum_tac BETA_RULE >> BETA_TAC >> gen_tac >>
     first_x_assum (qspec_then `off:num` match_mp_tac) >> first_assum ACCEPT_TAC) >>
  rule_assum_tac BETA_RULE >> simp[compile_struct_lit_def] >>
  invoke_contained_steps_tac_guarded [ci_mono_unwrap_value, ci_mono_compile_store_memory,
    MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 1 staging_steps_no_invoke)),
    MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 3 staging_steps_no_invoke))] >>
  Cases_on `raw_code` >> fs[]
QED

Triviality contained_struct_literal_invokes_guarded:
  (!name e. MEM (name,e) fields ==>
    ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)) ==>
  ^contained_value_invokes_guarded func Q
    (compile_expr_body cfn bfn tfn ce ty (StructLit ann struct_name fields))
Proof
  strip_tac >>
  `!ty buf off. ^contained_operand_invokes_guarded func Q
     (compile_struct_lit cfn ce ty fields buf off)` by
     (rpt gen_tac >> match_mp_tac contained_struct_fields_invokes_guarded >> first_assum ACCEPT_TAC) >>
  rule_assum_tac BETA_RULE >>
  simp[compile_expr_body_def, expr_type_def, LET_THM] >>
  rpt (FIRST [
    match_mp_tac (BETA_RULE
      (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`]
       added_insts_contained_uncurry_guarded)) >> conj_tac,
    CHANGED_TAC (simp[fixed_emit_no_invoke, ci_mono_refl, added_insts_empty]),
    gen_tac]) >> Cases_on `raw_code` >> fs[]
QED

val operand_no_invoke = ``\Q (m:operand compiler). !st.
  ci_mono st (SND (m st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (m st)))``;

Triviality subscript_steps_no_invoke:
  (!ctor imm loc addr. ^operand_no_invoke Q (compile_ptr_load ctor imm loc addr)) /\
  (!slot key. ^operand_no_invoke Q (compile_mapping_subscript slot key)) /\
  (!key. ^operand_no_invoke Q (compile_bytestring_hash key)) /\
  (!opnd off. ^operand_no_invoke Q (compile_tuple_subscript opnd off))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
      simp[contextTheory.compile_ptr_load_def, contextTheory.compile_imm_load_word_def,
           fixed_emit_no_invoke] >>
      invoke_free_steps_tac []) >>
  simp[compile_mapping_subscript_def, compile_bytestring_hash_def, compile_tuple_subscript_def,
       fixed_emit_no_invoke, LET_THM] >>
  invoke_free_steps_tac []
QED

Triviality contained_array_subscript_invokes_guarded:
  (!addr. ^contained_operand_invokes_guarded func Q (loader addr)) ==>
  ^contained_operand_invokes_guarded func Q
    (compile_array_subscript arr idx dynamic static_count ws sz signed_index loader)
Proof
  BETA_TAC >> strip_tac >> Cases_on `dynamic` >> Cases_on `signed_index` >>
  simp[compile_array_subscript_def, LET_THM] >>
  invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

Triviality contained_mapping_key_invokes_guarded:
  ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e) ==>
  ^contained_operand_invokes_guarded func Q (lower_mapping_key cfn ce kt e)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce (expr_type e) e)` by
    (BETA_TAC >> match_mp_tac contained_lower_value_invokes_guarded >> first_assum ACCEPT_TAC) >>
  rule_assum_tac BETA_RULE >>
  Cases_on `is_bytestring_type kt` >> Cases_on `bytestring_literal_hash e` >>
  simp[lower_mapping_key_def, added_insts_return_every] >>
  invoke_contained_steps_tac_guarded [BETA_RULE subscript_steps_no_invoke] >>
  Cases_on `raw_code` >> fs[]
QED

Triviality contained_subscript_invokes_guarded:
  ^contained_value_invokes_guarded func Q (cfn ce ty arr_e) /\
  ^contained_value_invokes_guarded func Q (cfn ce ty idx_e) /\
  ^contained_value_invokes_guarded func Q (cfn ce (expr_type idx_e) idx_e) ==>
  ^contained_value_invokes_guarded func Q (compile_subscript cfn ce rty ty arr_e idx_e)
Proof
  strip_tac >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce ty idx_e)` by
    (BETA_TAC >> rule_assum_tac BETA_RULE >>
     match_mp_tac contained_lower_value_invokes_guarded >> first_assum ACCEPT_TAC) >>
  `!kt. ^contained_operand_invokes_guarded func Q (lower_mapping_key cfn ce kt idx_e)` by
    (gen_tac >> match_mp_tac contained_mapping_key_invokes_guarded >> first_assum ACCEPT_TAC) >>
  `!arr idx dynamic static_count ws sz signed_index loc. ^contained_operand_invokes_guarded func Q
     (compile_array_subscript arr idx dynamic static_count ws sz signed_index
       (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc))` by
    (rpt gen_tac >> match_mp_tac contained_array_subscript_invokes_guarded >>
     simp[BETA_RULE subscript_steps_no_invoke]) >>
  rule_assum_tac BETA_RULE >>
  Cases_on `copies_subscript_base ce arr_e idx_e` >> Cases_on `place_type ce arr_e` >>
  simp[compile_subscript_def, LET_THM] >>
  invoke_contained_steps_tac_guarded [materialization_no_invoke, BETA_RULE subscript_steps_no_invoke] >>
  TRY invoke_guard_leaf_tac >> rename1 `place_type ce arr_e = ValPT arr_ty` >> Cases_on `arr_ty` >> fs[] >>
  invoke_contained_steps_tac_guarded [BETA_RULE subscript_steps_no_invoke] >>
  strip_tac >> simp[]
QED

val contained_target_invokes_guarded = inst [alpha |->
  ``:(operand # data_location option # place_ty option) #
       (operand # operand # data_location) list``] contained_invokes_guarded;

Triviality contained_target_reference_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (cfn ce ty e)) ==>
  !target. ~supported_target_exists R target ==>
    ^contained_target_invokes_guarded func Q (compile_target_reference cfn ce target)
Proof
  BETA_TAC >> strip_tac >>
  `!e ty. ~supported_expr_exists R e ==>
    ^contained_operand_invokes_guarded func Q (lower_value cfn ce ty e)` by
    (BETA_TAC >> rpt gen_tac >> disch_tac >> match_mp_tac contained_lower_value_invokes_guarded >>
     first_x_assum irule >> simp[]) >>
  `!e kt. ~supported_expr_exists R e ==>
    ^contained_operand_invokes_guarded func Q (lower_mapping_key cfn ce kt e)` by
    (rpt gen_tac >> strip_tac >> match_mp_tac contained_mapping_key_invokes_guarded >>
     BETA_TAC >> first_x_assum irule >> simp[]) >>
  `!arr idx dynamic static_count ws sz signed_index loc. ^contained_operand_invokes_guarded func Q
    (compile_array_subscript arr idx dynamic static_count ws sz signed_index
      (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc))` by
    (rpt gen_tac >> match_mp_tac contained_array_subscript_invokes_guarded >>
     simp[BETA_RULE subscript_steps_no_invoke]) >>
  rule_assum_tac BETA_RULE >>
  `(!e:expr. T) /\
   (!target. ~supported_target_exists R target ==>
    ^contained_target_invokes_guarded func Q (compile_target_reference cfn ce target))` suffices_by
    (BETA_TAC >> strip_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >>
  simp[supported_expr_exists_def, compile_target_reference_def] >>
  rpt conj_tac >> rpt gen_tac
  >- (rpt CASE_TAC >> simp[added_insts_return_every])
  >- (rpt CASE_TAC >> simp[added_insts_return_every])
  >- (rpt (disch_then STRIP_ASSUME_TAC) >>
      ho_match_mp_tac added_insts_contained_bind_guarded >> conj_tac >- (simp[] >> metis_tac[]) >>
      Cases >> simp[pairTheory.UNCURRY] >> rename1 `SND (SND target_desc)` >>
      Cases_on `SND (SND target_desc)` >> simp[] >>
      TRY (rename1 `SND (SND target_desc) = SOME place` >> Cases_on `place` >> simp[]) >>
      TRY (rename1 `SND (SND target_desc) = SOME (ValPT ty)` >>
        Cases_on `ty` >> fs[]) >>
      TRY (rename1 `SND (SND target_desc) = SOME (ValPT (ArrayT _ bound))` >>
        Cases_on `bound` >> fs[]) >>
      invoke_contained_steps_tac_guarded [BETA_RULE subscript_steps_no_invoke] >>
      Cases_on `raw_code` >> fs[]) >>
  disch_tac >> gen_tac >> disch_tac >>
  ho_match_mp_tac added_insts_contained_bind_guarded >> conj_tac >- (simp[] >> metis_tac[]) >>
  Cases >> simp[pairTheory.UNCURRY] >> invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

val contained_pointer_invokes_guarded =
  inst [alpha |-> ``:operand # data_location option # place_ty option``] contained_invokes_guarded;

Triviality contained_target_pointer_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (cfn ce ty e)) /\
  ~supported_target_exists R target ==>
  ^contained_pointer_invokes_guarded func Q (compile_get_target_ptr cfn ce target)
Proof
  BETA_TAC >> strip_tac >>
  `^contained_target_invokes_guarded func Q (compile_target_reference cfn ce target)` by
    (BETA_TAC >> drule (BETA_RULE contained_target_reference_invokes_guarded) >>
     disch_then (qspec_then `target` mp_tac) >> simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >>
  simp[compile_get_target_ptr_def] >> invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

Triviality dynarray_pop_no_invoke:
  ^operand_no_invoke Q (compile_dynarray_pop arr ws sz ctor imm loc)
Proof
  BETA_TAC >> simp[ci_mono_compile_dynarray_pop] >> gen_tac >>
  irule opcode_preservation_invoke_suffix >>
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  simp[symbolic_frame_dynarray_pop, symbolic_frame_ptr_load, symbolic_frame_ptr_store,
    symbolic_frame_emit_op, symbolic_frame_emit_void,
    no_invoke_opcode_rule outcomes_free_dynarray_pop]
QED

Triviality contained_pop_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (cfn ce ty e)) /\
  ~supported_target_exists R target ==>
  ^contained_value_invokes_guarded func Q
    (compile_expr_body cfn bfn tfn ce ty (Pop ann target))
Proof
  BETA_TAC >> strip_tac >>
  `^contained_pointer_invokes_guarded func Q (compile_get_target_ptr cfn ce target)` by
    (BETA_TAC >> irule (BETA_RULE contained_target_pointer_invokes_guarded) >> qexists_tac `R` >> simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >>
  simp[compile_expr_body_def, expr_type_def, LET_THM] >>
  rpt (FIRST [
    match_mp_tac (BETA_RULE
      (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`] added_insts_contained_uncurry_guarded)) >>
      conj_tac,
    CHANGED_TAC (simp[pairTheory.FORALL_PROD, BETA_RULE dynarray_pop_no_invoke,
      ci_mono_refl, added_insts_empty]),
    gen_tac]) >> Cases_on `raw_code` >> fs[]
QED

Triviality contained_literal_and_name_invokes_guarded:
  (!ty lit. ^contained_value_invokes_guarded func Q (compile_literal_vv ty lit)) /\
  (!ce ty id. ^contained_value_invokes_guarded func Q (compile_name_vv ce ty id))
Proof
  BETA_TAC >> conj_tac >> rpt gen_tac >> conj_tac
  >- (mp_tac (Q.SPECL [`ce`, `ty`, `Literal ty lit`, `st`]
        (cj 1 compile_expr_ci_mono)) >>
      simp[Once compile_expr_raw_def, compile_expr_body_def, expr_type_def])
  >- (strip_tac >> irule opcode_preservation_invoke_suffix >>
      strip_assume_tac code_prefix_frame_primitives >>
      strip_assume_tac code_prefix_frame_staging_steps >>
      simp[symbolic_frame_literal_vv, symbolic_frame_bytelike_literal,
        symbolic_frame_store_byte_chunks, symbolic_frame_emit_op, symbolic_frame_emit_void,
        symbolic_frame_alloc_buffer,
        symbolic_frame_emit_inst,
        no_invoke_opcode_rule outcomes_free_literal_vv])
  >- (mp_tac (Q.SPECL [`ce`, `ty`, `Name ty id`, `st`]
        (cj 1 compile_expr_ci_mono)) >>
      simp[Once compile_expr_raw_def, compile_expr_body_def, expr_type_def]) >>
  strip_tac >> irule opcode_preservation_invoke_suffix >>
  strip_assume_tac code_prefix_frame_primitives >>
  simp[symbolic_frame_name_vv, symbolic_frame_emit_inst,
    no_invoke_opcode_rule outcomes_free_name_vv]
QED

fun invoke_uncurry_using uncurry =
  match_mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`]
    uncurry)) >> conj_tac;

val invoke_uncurry_tac_guarded = invoke_uncurry_using added_insts_contained_uncurry_guarded;

Triviality contained_named_modular_invokes_guarded:
  (!ce ty at a bt b mt m. ^contained_value_invokes_guarded func Q
    (compile_addmod_names ce ty at a bt b mt m)) /\
  (!ce ty at a bt b mt m. ^contained_value_invokes_guarded func Q
    (compile_mulmod_names ce ty at a bt b mt m)) /\
  (!ce ty at a bt b. ^contained_value_invokes_guarded func Q (compile_powmod256_names ce ty at a bt b))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >>
  strip_assume_tac (BETA_RULE contained_literal_and_name_invokes_guarded) >>
  simp[compile_addmod_names_def, compile_mulmod_names_def, compile_powmod256_names_def,
    LET_THM, expression_result_states] >>
  rpt (FIRST [invoke_uncurry_tac_guarded, gen_tac,
    CHANGED_TAC (simp[fixed_emit_no_invoke, expression_result_states,
      builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
      builtinMathTheory.compile_pow_mod256_def, ci_mono_unwrap_value,
      staging_steps_no_invoke, no_invoke_steps_imply_contained]),
    (match_mp_tac (BETA_RULE
      (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`] added_insts_contained_ignore_guarded)) >>
      conj_tac)]) >> Cases_on `raw_code` >> fs[]
QED

Triviality contained_plain_expr_invokes_guarded:
  (!cfn bfn tfn ce ty ann nsid. ^contained_value_invokes_guarded func Q
    (compile_expr_body cfn bfn tfn ce ty (TopLevelName ann nsid))) /\
  (!cfn bfn tfn ce ty ann nsid member. ^contained_value_invokes_guarded func Q
    (compile_expr_body cfn bfn tfn ce ty (FlagMember ann nsid member)))
Proof
  BETA_TAC >> conj_tac >> rpt gen_tac >>
  simp[compile_expr_body_def, expr_type_def, LET_THM, ci_mono_refl, added_insts_empty] >>
  Cases_on `FLOOKUP ce.ce_module_vars nsid` >> fs[]
  >- (invoke_uncurry_tac_guarded >> simp[fixed_emit_no_invoke, ci_mono_refl, added_insts_empty]) >>
  rename1 `FLOOKUP ce.ce_module_vars nsid = SOME loc` >>
  Cases_on `loc` >> simp[ci_mono_refl, added_insts_empty] >>
  Cases_on `emit_inst INVALID [] [] st` >> simp[] >>
  mp_tac (Q.SPECL [`INVALID`, `[]`, `[]`, `st`] (cj 3 fixed_emit_no_invoke)) >>
  simp[]
QED

val contained_collection_callbacks_guarded = ``\func Q cfn (ce:compile_env) es.
  !e. MEM e es ==> ^contained_value_invokes_guarded func Q (cfn ce (expr_type e) e)``;

val store_and_unwrap_contained =
  [ci_mono_unwrap_value, ci_mono_compile_store_memory,
   MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 1 staging_steps_no_invoke)),
   MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 3 staging_steps_no_invoke))];

Triviality contained_make_tuple_invokes_guarded:
  !es tys buf off. ^contained_collection_callbacks_guarded func Q cfn ce es ==>
    ^contained_operand_invokes_guarded func Q (compile_make_tuple cfn ce es tys buf off)
Proof
  Induct >- simp[Once compile_make_tuple_def, added_insts_return_every] >>
  qx_gen_tac `e` >> gen_tac >> Cases_on `tys`
  >- simp[Once compile_make_tuple_def, added_insts_return_every] >>
  rpt gen_tac >> BETA_TAC >>
  CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [MEM, invoke_arg_membership_imp, FORALL_AND_THM])) >>
  strip_tac >>
  `!types p n. ^contained_operand_invokes_guarded func Q (compile_make_tuple cfn ce es types p n)` by
    (rpt gen_tac >> first_x_assum (qspecl_then [`types`, `p`, `n`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >> PURE_ONCE_REWRITE_TAC [compile_make_tuple_def] >>
  invoke_contained_steps_tac_guarded store_and_unwrap_contained >>
  Cases_on `raw_code` >> fs[]
QED

Triviality contained_make_array_elems_invokes_guarded:
  !es idx. ^contained_collection_callbacks_guarded func Q cfn ce es ==>
    ^contained_operand_invokes_guarded func Q (compile_make_array_elems cfn ce es ty sz len buf idx)
Proof
  Induct >- simp[Once compile_make_array_elems_def, added_insts_return_every] >>
  qx_gen_tac `e` >> gen_tac >> BETA_TAC >>
  CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [MEM, invoke_arg_membership_imp, FORALL_AND_THM])) >>
  strip_tac >>
  `!i. ^contained_operand_invokes_guarded func Q (compile_make_array_elems cfn ce es ty sz len buf i)` by
    (rpt gen_tac >> first_x_assum (qspec_then `i:num` mp_tac) >> simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >> PURE_ONCE_REWRITE_TAC [compile_make_array_elems_def] >>
  invoke_contained_steps_tac_guarded store_and_unwrap_contained >>
  Cases_on `raw_code` >> fs[]
QED

Triviality contained_make_array_invokes_guarded:
  ^contained_collection_callbacks_guarded func Q cfn ce es ==>
  ^contained_operand_invokes_guarded func Q (compile_make_array cfn ce es ty sz len buf)
Proof
  strip_tac >>
  `^contained_operand_invokes_guarded func Q (compile_make_array_elems cfn ce es ty sz len buf 0)` by
    (match_mp_tac contained_make_array_elems_invokes_guarded >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> rule_assum_tac BETA_RULE >>
  Cases_on `len` >> simp[compile_make_array_def] >> invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

Triviality contained_concat_invokes_guarded:
  !es infos. ^contained_collection_callbacks_guarded func Q cfn ce es ==>
    ^(inst [alpha |-> ``:unit``] contained_invokes_guarded) func Q (compile_concat cfn ce es dst infos off)
Proof
  Induct >- simp[Once compile_concat_def, added_insts_return_every] >>
  qx_gen_tac `e` >> Cases_on `infos`
  >- simp[Once compile_concat_def, added_insts_return_every] >>
  PairCases_on `h` >> BETA_TAC >>
  CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [MEM, invoke_arg_membership_imp, FORALL_AND_THM])) >>
  strip_tac >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce (expr_type e) e)` by
    (BETA_TAC >> irule contained_lower_value_invokes_guarded >>
     rule_assum_tac BETA_RULE >> simp[] >> metis_tac[]) >>
  `^(inst [alpha |-> ``:unit``] contained_invokes_guarded) func Q (compile_concat cfn ce es dst t off)` by
    (first_x_assum (qspec_then `t:(bool # num) list` mp_tac) >> simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >> Cases_on `h0` >>
  PURE_ONCE_REWRITE_TAC [compile_concat_def] >> invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

val added_insts_contained_uncurry = contained_guard `F` added_insts_contained_uncurry_guarded;
val contained_ifexp_invokes = contained_guard `F` contained_ifexp_invokes_guarded;
val contained_attribute_invokes = contained_guard `F` contained_attribute_invokes_guarded;
val contained_struct_fields_invokes = contained_guard `F` contained_struct_fields_invokes_guarded;
val contained_struct_literal_invokes = contained_guard `F` contained_struct_literal_invokes_guarded;
val contained_array_subscript_invokes = contained_guard `F` contained_array_subscript_invokes_guarded;
val contained_mapping_key_invokes = contained_guard `F` contained_mapping_key_invokes_guarded;
val contained_subscript_invokes = contained_guard `F` contained_subscript_invokes_guarded;
val contained_target_reference_invokes = contained_guard `F` contained_target_reference_invokes_guarded;
val contained_target_pointer_invokes = contained_guard `F` contained_target_pointer_invokes_guarded;
val contained_pop_invokes = contained_guard `F` contained_pop_invokes_guarded;
val contained_literal_and_name_invokes = contained_guard `F` contained_literal_and_name_invokes_guarded;
val contained_make_array_elems_invokes = contained_guard `F` contained_make_array_elems_invokes_guarded;

val invoke_uncurry_tac = invoke_uncurry_using added_insts_contained_uncurry;

fun contained_term_guard flag tm =
  rhs (concl (SIMP_CONV bool_ss [] (subst [``raw_code:bool`` |-> flag] tm)));

val contained_target_invokes = contained_term_guard ``F`` contained_target_invokes_guarded;
val contained_pointer_invokes = contained_term_guard ``F`` contained_pointer_invokes_guarded;

Triviality checked_invoke_argument:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
  EL k args = Var v /\ v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func ==>
  k IN set (ctx_ptr_param_list ctx nm)
Proof
  strip_tac >>
  `ptr_ok_check ctx` by fs[lowering_context_ok_def] >>
  drule ptr_ok_check_sound >> simp[EVERY_MEM] >>
  disch_then (drule_then strip_assume_tac) >>
  `inst.inst_opcode <> SETFMP` by simp[] >>
  drule_all fn_ptr_ok_non_setfmp >> simp[ptr_use_ok_def] >> metis_tac[]
QED

Triviality staged_buffer_pointer_position:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
  EL k args = buf.buf_operand /\
  compile_alloc_buffer n before_alloc = (buf,after_alloc) /\
  fn_has_code before_alloc after_alloc func ==>
  k IN set (ctx_ptr_param_list ctx nm) /\
  (?v. buf.buf_operand = Var v /\ v IN ptr_roots
    (\name. set (ctx_ptr_param_list ctx name)) func)
Proof
  strip_tac >> drule added_insts_allocate >> strip_tac >>
  `MEM (mk_inst before_alloc.cs_next_id ALLOCA [Lit (n2w n)] [q])
       (fn_insts func)` by
    (fs[ci_mono_def] >> irule added_insts_function_member >> metis_tac[MEM]) >>
  `q IN alloca_roots func` by
    (simp[alloca_roots_def] >>
     qexists_tac `mk_inst before_alloc.cs_next_id ALLOCA [Lit (n2w n)] [q]` >>
     simp[mk_inst_def, inst_output_def]) >>
  `q IN ptr_roots (\name. set (ctx_ptr_param_list ctx name)) func` by
    simp[ptr_roots_def] >>
  `q IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func` by
    metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  simp[] >> metis_tac[checked_invoke_argument]
QED


Triviality staged_buffer_supplies_origin:
  compile_alloc_buffer n before_alloc = (buf,after_alloc) /\
  fn_has_code before_alloc after_alloc func /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\j. MEM v j.inst_outputs) (fn_insts func) = [i]) ==>
  inline_ptr_single_root P func buf.buf_operand
Proof
  strip_tac >> drule added_insts_allocate >> strip_tac >>
  qabbrev_tac `alloc = mk_inst before_alloc.cs_next_id ALLOCA [Lit (n2w n)] [q]` >>
  `MEM alloc (fn_insts func)` by
    (irule added_insts_function_member >>
     qexistsl_tac [`before_alloc`, `after_alloc`] >>
     fs[ci_mono_def, Abbr `alloc`]) >>
  `FILTER (\i. MEM q i.inst_outputs) (fn_insts func) = [alloc]` by
    (first_x_assum irule >> fs[Abbr `alloc`, mk_inst_def]) >>
  mp_tac (Q.INST [`sz` |-> `n`, `before_emit` |-> `before_alloc`, `after_emit` |-> `after_alloc`,
      `func` |-> `func`, `P` |-> `P`, `buf` |-> `buf`]
     (BETA_RULE emitted_buffer_one_origin)) >>
  simp[Abbr `alloc`]
QED

Triviality memory_staged_argument_properties:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
  compile_stage_intcall_args compile_expr env es flags tys begin_stage = (ops,end_stage) /\
  fn_has_code begin_stage end_stage func /\
  j < LENGTH es /\ j < LENGTH flags /\ j < LENGTH tys /\ ~EL j flags /\
  EL k args = EL j ops /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  k IN set (ctx_ptr_param_list ctx nm) /\
  (?v. EL k args = Var v /\ v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func) /\
  inline_ptr_single_root (\name. set (ctx_ptr_param_list ctx name)) func (EL k args) /\
  ?at_arg vv after_expr buf after_alloc.
    compile_stage_intcall_args compile_expr env (TAKE j es) flags tys
      begin_stage = (TAKE j ops,at_arg) /\
    compile_expr env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
    compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
      after_expr = (buf,after_alloc) /\ EL k args = buf.buf_operand
Proof
  strip_tac >> drule_all stage_args_alloc_at >> strip_tac >>
  mp_tac (Q.INST [`n` |-> `MAX 32 (type_memory_bytes env (EL j tys))`,
    `before_alloc` |-> `after_expr`, `after_alloc` |-> `after_alloc`]
    staged_buffer_pointer_position) >>
  impl_tac >- simp[] >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  conj_tac
  >- (mp_tac (Q.INST [`n` |-> `MAX 32 (type_memory_bytes env (EL j tys))`,
        `before_alloc` |-> `after_expr`, `after_alloc` |-> `after_alloc`, `buf` |-> `buf`,
        `P` |-> `\name. set (ctx_ptr_param_list ctx name)`] staged_buffer_supplies_origin) >>
      simp[]) >>
  qexistsl_tac [`at_arg`, `vv`, `after_expr`, `buf`, `after_alloc`] >> simp[]
QED

Triviality return_buffer_argument_properties:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,buf.buf_operand::args) /\
  compile_alloc_buffer n before_alloc = (buf,after_alloc) /\
  fn_has_code before_alloc after_alloc func /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  0 IN set (ctx_ptr_param_list ctx nm) /\
  (?v. buf.buf_operand = Var v /\ v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func) /\
  inline_ptr_single_root (\name. set (ctx_ptr_param_list ctx name)) func buf.buf_operand
Proof
  strip_tac >>
  mp_tac (Q.INST [`args` |-> `buf.buf_operand::args`, `k` |-> `0`]
    staged_buffer_pointer_position) >>
  simp[] >> strip_tac >>
  conj_tac >- metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  match_mp_tac (Q.INST [`n` |-> `n`, `before_alloc` |-> `before_alloc`, `after_alloc` |-> `after_alloc`]
    staged_buffer_supplies_origin) >> simp[]
QED

Triviality stack_staged_argument_properties:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
  compile_stage_intcall_args compile_expr env es flags tys begin_stage = (ops,end_stage) /\
  j < LENGTH es /\ j < LENGTH flags /\ j < LENGTH tys /\ EL j flags /\
  EL k args = EL j ops /\ k NOTIN set (ctx_ptr_param_list ctx nm) ==>
  ~(?v. EL k args = Var v /\ v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func) /\
  ?at_arg vv after_expr after_value.
    compile_stage_intcall_args compile_expr env (TAKE j es) flags tys
      begin_stage = (TAKE j ops,at_arg) /\
    compile_expr env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
    unwrap_value env vv after_expr = (EL k args,after_value)
Proof
  strip_tac >> conj_tac
  >- metis_tac[checked_invoke_argument] >>
  drule_all stage_args_at >> simp[] >>
  metis_tac[]
QED

Triviality staged_argument_properties:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
  compile_stage_intcall_args compile_expr env es flags tys begin_stage = (ops,end_stage) /\
  fn_has_code begin_stage end_stage func /\
  j < LENGTH es /\ j < LENGTH flags /\ j < LENGTH tys /\ EL k args = EL j ops /\
  (EL j flags ==> k NOTIN set (ctx_ptr_param_list ctx nm)) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  (k IN set (ctx_ptr_param_list ctx nm) <=> ~EL j flags) /\
  (k IN set (ctx_ptr_param_list ctx nm) <=>
   ?v. EL k args = Var v /\ v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func) /\
  (k IN set (ctx_ptr_param_list ctx nm) ==>
   inline_ptr_single_root (\name. set (ctx_ptr_param_list ctx name)) func (EL k args)) /\
  ?at_arg vv after_expr.
    compile_stage_intcall_args compile_expr env (TAKE j es) flags tys
      begin_stage = (TAKE j ops,at_arg) /\
    compile_expr env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
    (if EL j flags then
       ?after_value. unwrap_value env vv after_expr = (EL k args,after_value)
     else
       ?buf after_alloc.
         compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
           after_expr = (buf,after_alloc) /\ EL k args = buf.buf_operand)
Proof
  strip_tac >> Cases_on `EL j flags`
  >- (`k NOTIN set (ctx_ptr_param_list ctx nm)` by simp[] >>
      drule_all stack_staged_argument_properties >> simp[] >>
      metis_tac[]) >>
  drule_all memory_staged_argument_properties >> simp[] >>
  metis_tac[]
QED

val invoke_argument_pointer_properties = ``\ctx func nm args k.
  (k IN set (ctx_ptr_param_list ctx nm) <=>
   ?v. EL k args = Var v /\ v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func) /\
  (k IN set (ctx_ptr_param_list ctx nm) ==>
   inline_ptr_single_root (\name. set (ctx_ptr_param_list ctx name)) func (EL k args))``;

val invoke_argument_stage = ``\ctx nm args k env es flags tys stage_start ops j.
  j < LENGTH es /\ EL k args = EL j ops /\
  (k IN set (ctx_ptr_param_list ctx nm) <=> ~EL j flags) /\
  ?at_arg vv after_expr.
     compile_stage_intcall_args compile_expr env (TAKE j es) flags tys
       stage_start = (TAKE j ops,at_arg) /\
     compile_expr env (expr_type (EL j es)) (EL j es) at_arg = (vv,after_expr) /\
     (if EL j flags then
        ?after_value. unwrap_value env vv after_expr = (EL k args,after_value)
      else
        ?buf after_alloc. compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
          after_expr = (buf,after_alloc) /\ EL k args = buf.buf_operand)``;

Triviality staged_argument_at_position:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
  compile_stage_intcall_args compile_expr env es flags tys stage_start = (ops,end_stage) /\
  fn_has_code stage_start end_stage func /\
  j < LENGTH es /\ j < LENGTH flags /\ j < LENGTH tys /\ EL k args = EL j ops /\
  (EL j flags ==> k NOTIN set (ctx_ptr_param_list ctx nm)) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^invoke_argument_pointer_properties ctx func nm args k /\
  ^invoke_argument_stage ctx nm args k env es flags tys stage_start ops j
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)
    staged_argument_properties >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality staged_arguments_follow_return_prefix:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,prefix ++ supplied_ops ++ default_ops) /\
  compile_stage_intcall_args compile_expr ce supplied flags tys
    after_return = (supplied_ops,after_supplied) /\
  compile_stage_intcall_args compile_expr default_ce defaults
    (DROP (LENGTH supplied) flags) (DROP (LENGTH supplied) tys)
    after_supplied = (default_ops,before_invoke) /\
  fn_has_code after_return after_supplied func /\
  fn_has_code after_supplied before_invoke func /\
  LENGTH supplied + LENGTH defaults = LENGTH tys /\ LENGTH flags = LENGTH tys /\
  (!j. j < LENGTH flags /\ EL j flags ==>
       LENGTH prefix + j NOTIN set (ctx_ptr_param_list ctx nm)) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) /\
  LENGTH prefix <= k /\ k < LENGTH (prefix ++ supplied_ops ++ default_ops) ==>
  ^invoke_argument_pointer_properties ctx func nm (prefix ++ supplied_ops ++ default_ops) k /\
  (if k < LENGTH prefix + LENGTH supplied then
     ^invoke_argument_stage ctx nm (prefix ++ supplied_ops ++ default_ops) k
       ce supplied flags tys after_return supplied_ops (k - LENGTH prefix)
   else
     ^invoke_argument_stage ctx nm (prefix ++ supplied_ops ++ default_ops) k
       default_ce defaults (DROP (LENGTH supplied) flags) (DROP (LENGTH supplied) tys)
       after_supplied default_ops (k - (LENGTH prefix + LENGTH supplied)))
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `_ after_return = (supplied_ops,after_supplied)`
    (assume_tac o MATCH_MP stage_args_length) >>
  qpat_assum `_ after_supplied = (default_ops,before_invoke)`
    (assume_tac o MATCH_MP stage_args_length) >>
  Cases_on `k < LENGTH prefix + LENGTH supplied` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]
  >- (`k - LENGTH prefix < LENGTH supplied` by decide_tac >>
      `EL k (prefix ++ supplied_ops ++ default_ops) = EL (k - LENGTH prefix) supplied_ops` by
        simp[EL_APPEND_EQN] >>
      match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `inst`, `end_stage` |-> `after_supplied`]
        staged_argument_at_position)) >>
      asm_rewrite_tac[] >> rpt conj_tac >> TRY decide_tac >>
      strip_tac >> first_x_assum (qspec_then `k - LENGTH prefix` mp_tac) >>
      `LENGTH prefix + (k - LENGTH prefix) = k` by decide_tac >> simp[]) >>
  qabbrev_tac `j = k - (LENGTH prefix + LENGTH supplied)` >>
  `j < LENGTH defaults` by
    (fs[LENGTH_APPEND, Abbr `j`] >> decide_tac) >>
  `LENGTH prefix + (j + LENGTH supplied) = k` by
    (fs[Abbr `j`] >> decide_tac) >>
  `j < LENGTH (DROP (LENGTH supplied) flags)` by
    (simp[LENGTH_DROP] >> decide_tac) >>
  `j < LENGTH (DROP (LENGTH supplied) tys)` by
    (simp[LENGTH_DROP] >> decide_tac) >>
  `EL k (prefix ++ supplied_ops ++ default_ops) =
    EL j default_ops` by simp[EL_APPEND_EQN, Abbr `j`] >>
  match_mp_tac (BETA_RULE (Q.INST [`inst` |-> `inst`, `end_stage` |-> `before_invoke`]
    staged_argument_at_position)) >>
  asm_rewrite_tac[] >>
  simp[EL_DROP] >> strip_tac >>
  first_x_assum (qspec_then `j + LENGTH supplied` mp_tac) >>
  simp[] >> decide_tac
QED

Triviality spilled_param_not_pointer_position:
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\
  MEM param (fn_insts func) /\ param.inst_opcode = PARAM /\
  param.inst_operands = [Lit idx] /\ param.inst_outputs = [v] /\
  MEM spill (fn_insts func) /\ spill.inst_opcode = MSTORE /\
  spill.inst_operands = [dst; Var v] ==>
  w2n idx NOTIN set (ctx_ptr_param_list ctx func.fn_name)
Proof
  strip_tac >>
  `ptr_ok_check ctx` by fs[lowering_context_ok_def] >>
  drule ptr_ok_check_sound >> simp[EVERY_MEM] >>
  disch_then (drule_then strip_assume_tac) >>
  strip_tac >>
  `v IN ptr_roots (\name. set (ctx_ptr_param_list ctx name)) func` by
    (simp[ptr_roots_def] >>
     `inst_output param = SOME v` by simp[inst_output_def] >>
     metis_tac[]) >>
  `v IN fn_pv (\name. set (ctx_ptr_param_list ctx name)) func` by
    metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  `spill.inst_opcode <> SETFMP` by simp[] >>
  drule_all fn_ptr_ok_non_setfmp >>
  simp[ptr_use_ok_def, is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def] >>
  qexists_tac `v` >> Cases_on `Var v = dst` >> simp[]
QED

Triviality checked_package_param_bindings:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl Internal mut nr raw name fargs defaults ret stmts) tops /\
  package_internal_fn tops use_trans key_map deploy imm_extent
    (mut,nr,raw,name,fargs,packaged_defaults,ret,packaged_body) =
    (label,ce,params,has_buf,lock,key,trans,view,ctor,ctor_extent,compiled_stmts,ret_ty) ==>
  LENGTH params = LENGTH fargs /\
  ALL_DISTINCT (MAP FST params) /\
  EVERY (\p. ?off n. FLOOKUP ce.ce_vars (FST p) = SOME (MemLoc off n)) params
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST fargs)` by
    (mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `src` |-> `NONE`, `ts` |-> `tops`,
        `tl` |-> `FunctionDecl Internal mut nr raw name fargs defaults ret stmts`,
        `mode` |-> `deploy`] check_contract_toplevel_decl_MEM_checked) >>
     simp[check_toplevel_decl_def, params_ok_def]) >>
  gvs[package_internal_fn_def, update_cenv_nonreentrant_def,
      LENGTH_ZIP_MIN, MAP_ZIP, LENGTH_compute_pass_via_stack, EVERY_MEM] >>
  rpt strip_tac >>
  irule (cj 1 build_compile_env_vars) >>
  qmatch_asmsub_abbrev_tac `MEM p parameter_rows` >>
  `MAP FST parameter_rows = MAP FST fargs` by
    simp[Abbr `parameter_rows`, MAP_ZIP, LENGTH_compute_pass_via_stack] >>
  metis_tac[MEM_MAP_f]
QED

Triviality omitted_defaults_complete_arity:
  ALOOKUP ce.ce_func_defaults name = SOME defaults /\
  supplied <= LENGTH (ce.ce_func_param_types name) /\
  LENGTH (ce.ce_func_param_types name) - supplied <= LENGTH defaults ==>
  supplied + LENGTH (omitted_defaults ce name supplied) =
    LENGTH (ce.ce_func_param_types name) /\
  TAKE (supplied + LENGTH (omitted_defaults ce name supplied))
    (ce.ce_func_param_types name) = ce.ce_func_param_types name
Proof
  strip_tac >>
  `supplied + LENGTH (omitted_defaults ce name supplied) =
     LENGTH (ce.ce_func_param_types name)` by
    (simp[omitted_defaults_def, LENGTH_DROP] >> decide_tac) >>
  simp[]
QED

Triviality ctx_ptr_param_index_bound:
  k IN set (ctx_ptr_param_list ctx nm) ==> k < dimword (:256)
Proof
  simp[ctx_ptr_param_list_def] >>
  Cases_on `lookup_function nm ctx.ctx_functions` >>
  simp[fn_ptr_params_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `MEM k (if _ then _ else _)` mp_tac >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  simp[w2n_lt]
QED

Triviality checked_internal_scalar_position:
  lowering_context_ok ctx /\ lookup_function nm ctx.ctx_functions = SOME func /\
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret_ty start = ((),end_fn) /\
  fn_has_code start end_fn func /\
  ALL_DISTINCT (MAP FST params) /\
  EVERY (\p. ?off sz. FLOOKUP ce.ce_vars (FST p) = SOME (MemLoc off sz)) params /\
  j < LENGTH params /\ SND (EL j params) ==>
  (if has_buf then 1 else 0) + j NOTIN set (ctx_ptr_param_list ctx nm)
Proof
  strip_tac >>
  qabbrev_tac `k = (if has_buf then 1 else 0) + j` >>
  Cases_on `k < dimword (:256)`
  >- (mp_tac internal_function_stack_param_spill >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qpat_x_assum `param.inst_operands = _` mp_tac >>
      qpat_assum `Abbrev (k = _)`
        (PURE_ONCE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      strip_tac >>
      `func.fn_name = nm` by
        metis_tac[lookup_function_selected_name] >>
      `MEM func ctx.ctx_functions` by
        metis_tac[lookup_function_MEM] >>
      `w2n ((n2w k):bytes32) = k` by simp[] >>
      mp_tac (Q.INST [`idx` |-> `n2w k`] spilled_param_not_pointer_position) >>
      impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  metis_tac[ctx_ptr_param_index_bound]
QED

Triviality checked_internal_default_row:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl Internal mut nr raw name fargs defaults ret stmts) tops ==>
  ALOOKUP (build_func_defaults tops) name =
    SOME (subst_consts_exprs (module_consts_env tops []) defaults)
Proof
  strip_tac >>
  drule_then assume_tac check_contract_function_names_distinct >>
  irule ALOOKUP_ALL_DISTINCT_MEM >> conj_tac
  >- (simp[build_func_defaults_def, MAP_MAP_o, combinTheory.o_DEF,
           pairTheory.FORALL_PROD] >>
      `MAP (\x. FST ((\(_,_,_,name,_,dflts,_,_). (name,dflts)) x)) (FST (SND (classify_functions tops))) = MAP (\p. FST (SND (SND (SND p)))) (FST (SND (classify_functions tops)))` by
        (irule MAP_CONG >> simp[pairTheory.FORALL_PROD]) >>
      simp[supported_names_internal_names_distinct]) >>
  simp[build_func_defaults_def, MEM_MAP] >>
  qexists_tac `subst_consts_fn (module_consts_env tops []) (mut,nr,raw,name,fargs,defaults,ret,stmts)` >>
  conj_tac >- simp[constSubstTheory.subst_consts_fn_def] >>
  simp[constSubstTheory.subst_consts_fn_def, loweringShapePropsTheory.MEM_classify_internal] >>
  qexistsl_tac [`defaults`, `stmts`] >> simp[constSubstTheory.subst_consts_fn_def]
QED

Triviality runtime_constant_expr_avoids_call:
  (!p e. p = expr_call_root /\ runtime_constant_expr mods e ==>
     ~supported_expr_exists p e) /\
  (!p t. p = expr_call_root /\ F ==> ~supported_target_exists p t) /\
  (!p es. p = expr_call_root /\ EVERY (runtime_constant_expr mods) es ==>
     ~supported_exprs_exists p es) /\
  (!p opt. p = expr_call_root /\ F ==> ~supported_opt_exists p opt) /\
  (!p fs. p = expr_call_root /\ EVERY (runtime_constant_expr mods) (MAP SND fs) ==>
     ~supported_fields_exists p fs)
Proof
  ho_match_mp_tac supported_expr_exists_ind >>
  rw[runtime_constant_expr_def, supported_expr_exists_def, expr_call_root_def] >>
  fs[EVERY_MEM] >> metis_tac[constant_expr_runtime_constant]
QED

Triviality checked_source_function_body:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  (vis <> Deploy \/ deploy) ==>
  check_function_body layouts addr [(NONE,tops)] art NONE vis mut nr formals defaults ret stmts
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> Cases_on `deploy` >> fs[]
  >- (match_mp_tac (Q.INST [`fn` |-> `name`, `raw` |-> `raw`, `ts` |-> `tops`]
        check_contract_deploy_function_body_MEM) >> simp[]) >>
  match_mp_tac (Q.INST [`fn` |-> `name`, `raw` |-> `raw`, `ts` |-> `tops`,
                       `src` |-> `NONE:num option`]
    check_contract_runtime_function_body_MEM) >> simp[] >>
  mp_tac (Q.INST [`in_deploy` |-> `F`, `art` |-> `art`,
                  `mods` |-> `[(NONE,tops)]`, `ts` |-> `tops`]
    check_contract_main_module_allocated) >> simp[]
QED

Triviality checked_internal_defaults_avoid_call:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art ==>
  EVERY (\row. ~supported_exprs_exists expr_call_root (SND row)) (build_func_defaults tops)
Proof
  strip_tac >>
  `!mut nr rr name fargs ds ret ss.
     MEM (FunctionDecl Internal mut nr rr name fargs ds ret ss) tops ==>
     EVERY (runtime_constant_expr [(NONE,tops)]) ds` by
    (rpt gen_tac >> strip_tac >>
     drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `Internal`]
       checked_source_function_body)) >> simp[check_function_body_def]) >>
  `!id r. ALOOKUP (module_consts_env tops []) id = SOME r ==>
     constant_expr [(NONE,tops)] r` by
    (rpt strip_tac >> irule checked_module_consts_env_replacement_constant >> simp[] >>
     metis_tac[]) >>
  simp[build_func_defaults_def, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >> gvs[MEM_MAP] >> PairCases_on `y` >> gvs[] >>
  drule (iffLR (SPEC_ALL loweringShapePropsTheory.MEM_classify_internal)) >> strip_tac >>
  gvs[constSubstTheory.subst_consts_fn_def] >>
  match_mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`]
    (Q.SPEC `expr_call_root` (cj 3 runtime_constant_expr_avoids_call))) >>
  simp[subst_consts_exprs_map, EVERY_MAP, EVERY_MEM, MEM_MAP] >>
  rpt strip_tac >> gvs[] >> irule subst_const_runtime_constant >> simp[] >>
  res_tac >> fs[EVERY_MEM] >> first_assum ACCEPT_TAC
QED

Triviality checked_call_source_decl:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  env.fn_sigs = art.cta_fn_sigs /\
  well_typed_expr env (Call ty (IntCall ann (src,name)) args default_ret) ==>
  src = NONE /\
  ?vis mut nr raw formals defaults ret stmts.
    MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
    include_fn_sig deploy vis /\
    lookup_callable_function deploy name tops = SOME (mut,nr,formals,defaults,ret,stmts) /\
    LENGTH args <= LENGTH formals /\
    LENGTH formals - LENGTH defaults <= LENGTH args /\
    LIST_REL (type_widens_to env.type_defs) (MAP expr_type args)
      (TAKE (LENGTH args) (MAP SND formals)) /\
    type_widens_to env.type_defs ret ty
Proof
  simp[vyperTypeSystemTheory.well_typed_expr_def] >> strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def] >> strip_tac >> gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >>
  simp[] >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Triviality checked_compiled_function_typing:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  (vis <> Deploy \/ deploy) /\
  env = function_entry_env art [(NONE,tops)] NONE vis formals ==>
  env.fn_sigs = art.cta_fn_sigs /\ (defaults_env env).fn_sigs = art.cta_fn_sigs /\
  IS_SOME (type_stmts env ret (subst_consts_stmts (module_consts_env tops []) stmts)) /\
  well_typed_exprs (defaults_env env) (subst_consts_exprs (module_consts_env tops []) defaults)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all checked_source_function_body >> strip_tac >>
  fs[check_function_body_def, consts_env_mods_singleton, subst_consts_mods_singleton,
     whitelistCheckerDeclsTheory.function_entry_env_fn_sigs, vyperTypeSystemTheory.defaults_env_def] >>
  gvs[]
QED

val full_beta = CONV_RULE (TOP_DEPTH_CONV BETA_CONV);

Triviality typed_internal_call_occurrence:
  (!env e. well_typed_expr env e /\
     supported_expr_exists ($= (Call ty (IntCall ann callee) args dflt)) e ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt)) /\
  (!env e. IS_SOME (type_place_expr env e) /\
     supported_expr_exists ($= (Call ty (IntCall ann callee) args dflt)) e ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt)) /\
  (!env tgt. IS_SOME (type_place_target env tgt) /\
     supported_target_exists ($= (Call ty (IntCall ann callee) args dflt)) tgt ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt)) /\
  (!env es. well_typed_exprs env es /\
     supported_exprs_exists ($= (Call ty (IntCall ann callee) args dflt)) es ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt)) /\
  (!env opt. well_typed_opt env opt /\
     supported_opt_exists ($= (Call ty (IntCall ann callee) args dflt)) opt ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt)) /\
  (!env fields. well_typed_named_exprs env fields /\
     supported_fields_exists ($= (Call ty (IntCall ann callee) args dflt)) fields ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt))
Proof
  ho_match_mp_tac well_typed_expr_ind >> rpt conj_tac >>
  rpt strip_tac >>
  gvs[well_typed_expr_def, supported_expr_exists_def, IS_SOME_EXISTS, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality typed_assignment_call_occurrence:
  (!tgt env t. well_typed_atarget env tgt t /\
     supported_assignment_exists ($= (Call ty (IntCall ann callee) args dflt)) tgt ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt)) /\
  (!tgts env tys. LIST_REL (well_typed_atarget env) tgts tys /\
     supported_assignments_exists ($= (Call ty (IntCall ann callee) args dflt)) tgts ==>
     well_typed_expr env (Call ty (IntCall ann callee) args dflt))
Proof
  ho_match_mp_tac
    (supported_assignment_exists_ind |> Q.SPECL [`\_ x. P x`, `\_ x. Q x`] |>
     SIMP_RULE bool_ss [] |> GEN_ALL) >>
  simp[well_typed_atarget_def, well_typed_target_def,
       supported_assignment_exists_def] >>
  rpt strip_tac >> gvs[SF ETA_ss]
  >~ [`type_place_target env target = SOME (Type t)`]
  >- (irule (cj 3 typed_internal_call_occurrence) >> qexists_tac `target` >> simp[]) >>
  metis_tac[]
QED

Triviality typed_iterator_call_occurrence:
  well_typed_iterator env t iter /\
  supported_iterator_exists ($= (Call ty (IntCall ann callee) args dflt)) iter ==>
  well_typed_expr env (Call ty (IntCall ann callee) args dflt)
Proof
  Cases_on `iter` >>
  simp[well_typed_iterator_def, supported_iterator_exists_def] >>
  metis_tac[cj 1 typed_internal_call_occurrence]
QED

Triviality typed_statement_call_occurrence:
  (!env ret stmt env'. type_stmt env ret stmt = SOME env' /\
     supported_stmt_expr_exists ($= (Call ty (IntCall ann callee) args dflt)) stmt ==>
     ?call_env. call_env.fn_sigs = env.fn_sigs /\
                call_env.type_defs = env.type_defs /\
                well_typed_expr call_env (Call ty (IntCall ann callee) args dflt)) /\
  (!env ret stmts env'. type_stmts env ret stmts = SOME env' /\
     supported_stmts_expr_exists ($= (Call ty (IntCall ann callee) args dflt)) stmts ==>
     ?call_env. call_env.fn_sigs = env.fn_sigs /\
                call_env.type_defs = env.type_defs /\
                well_typed_expr call_env (Call ty (IntCall ann callee) args dflt))
Proof
  ho_match_mp_tac type_stmt_ind >> rpt conj_tac >> rpt strip_tac >>
  gvs[type_stmt_def, AllCaseEqs(), supported_stmt_expr_exists_def,
      supported_assert_exists_def, supported_raise_exists_def,
      GSYM supported_exprs_exists_every, supported_expr_exists_def,
      IS_SOME_EXISTS, well_typed_custom_error_def,
      well_typed_target_def, extend_local_def] >>
  imp_res_tac (cj 1 typed_internal_call_occurrence) >>
  imp_res_tac (cj 4 typed_internal_call_occurrence) >>
  imp_res_tac typed_iterator_call_occurrence >>
  imp_res_tac type_stmt_preserve_nonlocal_fields >>
  gvs[] >>
  metis_tac[cj 3 typed_internal_call_occurrence,
            cj 1 typed_assignment_call_occurrence, atarget_accepts_iff,
            optionTheory.IS_SOME_DEF]
QED

Triviality checked_internal_callable:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl Internal mut nr raw name fargs defaults ret stmts) tops ==>
  lookup_callable_function deploy name tops = SOME (mut,nr,fargs,defaults,ret,stmts)
Proof
  strip_tac >> drule_then assume_tac check_contract_function_names_distinct >>
  `vyperInterpreter$lookup_function NONE name Internal tops = SOME (mut,nr,fargs,defaults,ret,stmts)` by
    (`!ts. MEM (FunctionDecl Internal mut nr raw name fargs defaults ret stmts) ts ==> MEM name (supported_function_names ts)` by
       (simp[loweringShapePropsTheory.MEM_supported_function_names] >>
        rpt strip_tac >> goal_assum (drule_at Any)) >>
     qpat_x_assum `ALL_DISTINCT (supported_function_names tops)` mp_tac >>
     qpat_x_assum `MEM (FunctionDecl Internal _ _ _ _ _ _ _ _) tops` mp_tac >>
     qid_spec_tac `tops` >> Induct >> simp[] >> Cases >>
     simp[vyperInterpreterTheory.lookup_function_def, supported_function_names_def] >>
     rpt strip_tac >> fs[] >> rw[] >> gvs[] >> res_tac >>
     all_tac >~ [`VariableDecl v _ _ _ _`] >-
       (Cases_on `v` >> simp[vyperInterpreterTheory.lookup_function_def]) >>
     all_tac >~ [`HashMapDecl v _ _ _ _ _`] >-
       (Cases_on `v` >> simp[vyperInterpreterTheory.lookup_function_def])) >>
  simp[vyperInterpreterTheory.lookup_callable_function_def]
QED

Triviality checked_internal_package_call_layout:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl Internal mut nr raw name fargs defaults ret stmts) tops /\
  ce.ce_func_ids = build_func_ids 0 tops /\
  ce.ce_func_param_types = build_func_param_types tops /\
  ce.ce_func_info = build_func_info (get_struct_fields (make_struct_fields_map tops)) tops /\
  ce.ce_is_ctor = deploy /\
  package_internal_fn tops use_trans key_map deploy imm_extent
    (mut,nr,raw,name,fargs,compiled_defaults,ret,compiled_stmts) =
    (label,callee_ce,params,has_buf,lock,key,trans,view,ctor,ctor_extent,packaged_stmts,ret_ty) ==>
  label = internal_fn_label (ce.ce_func_ids name) name (ce.ce_func_param_types name) deploy /\
  ce.ce_func_param_types name = MAP SND fargs /\
  lookup_callable_function deploy name tops = SOME (mut,nr,fargs,defaults,ret,stmts) /\
  ?rc rb flags.
    ce.ce_func_info name = (rc,rb,flags) /\
    rc = callee_ce.ce_returns_count /\
    has_buf = (rc = 0 /\ ret <> NoneT) /\
    LENGTH flags = LENGTH fargs /\
    params = ZIP (MAP FST fargs,flags)
Proof
  strip_tac >>
  drule_then assume_tac check_contract_function_names_distinct >>
  `build_func_param_types tops name = MAP SND fargs` by
    metis_tac[build_func_param_types_distinct, function_visibility_distinct] >>
  drule_all checked_internal_callable >> strip_tac >>
  drule_all callable_func_info >>
  disch_then (qspec_then `get_struct_fields (make_struct_fields_map tops)` assume_tac) >>
  gvs[package_internal_fn_def, update_cenv_nonreentrant_def, compute_func_info_def,
      build_compile_env_def, LENGTH_compute_pass_via_stack] >>
  rpt (pairarg_tac >> gvs[])
QED

Triviality checked_return_buffer_size_positive:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl vis mut nr raw name fargs defaults ret stmts) tops /\
  ret <> NoneT ==>
  0 < type_mem_bytes (get_struct_fields (make_struct_fields_map tops)) ret
Proof
  strip_tac >>
  `check_toplevel_decl [(NONE,tops)] art NONE
       (FunctionDecl vis mut nr raw name fargs defaults ret stmts)` by
    (irule check_contract_toplevel_decl_MEM_checked >> simp[] >>
     qexistsl_tac [`addr`, `layouts`, `deploy`] >> first_assum ACCEPT_TAC) >>
  Cases_on `is_inf_bytestring_type ret`
  >- (Cases_on `ret` >> gvs[] >> Cases_on `b` >>
      gvs[compileVyperTheory.type_mem_bytes_def]) >>
  `assignable_type (type_env tops) ret` by
    (qpat_x_assum `check_toplevel_decl _ _ _ _` mp_tac >>
     simp[check_toplevel_decl_def, vyperContextTheory.type_env_def,
          vyperContextTheory.type_env_all_modules_def, FUNION_FEMPTY_2] >>
     strip_tac >> gvs[]) >>
  drule assignable_type_well_formed >> simp[well_formed_type_def, IS_SOME_EXISTS] >>
  disch_then (qx_choose_then `tv` assume_tac) >>
  `type_memory_size tv = type_mem_bytes (get_struct_fields (make_struct_fields_map tops)) ret` by
    (irule evaluated_type_mem_bytes >> simp[] >>
     qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
     simp[check_contract_def, AllCaseEqs()] >>
     rpt strip_tac >> fs[contract_namespaces_ok_def, contract_keys_def]) >>
  qpat_assum `type_memory_size tv = _` (PURE_REWRITE_TAC o single o SYM) >>
  irule (CONJUNCT1 type_memory_size_pos) >>
  irule assignable_type_slot_size_pos >>
  metis_tac[]
QED

Triviality checked_internal_return_buffer_position:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl vis mut nr raw name fargs defaults ret stmts) tops /\
  lookup_callable_function deploy name tops = SOME (mut,nr,fargs,defaults,ret,stmts) /\
  ce.ce_func_info name = (returns_count,rb,flags) /\
  ce.ce_func_info = build_func_info (get_struct_fields (make_struct_fields_map tops)) tops ==>
  ((returns_count = 0 /\ 0 < rb) <=> (returns_count = 0 /\ ret <> NoneT))
Proof
  strip_tac >>
  `ret <> NoneT ==> 0 < type_mem_bytes (get_struct_fields (make_struct_fields_map tops)) ret` by
    metis_tac[checked_return_buffer_size_positive] >>
  drule_then assume_tac check_contract_function_names_distinct >>
  drule_all callable_func_info >>
  disch_then (qspec_then `get_struct_fields (make_struct_fields_map tops)` assume_tac) >>
  qpat_x_assum `ce.ce_func_info name = (returns_count,rb,flags)` mp_tac >>
  Cases_on `ret` >> simp[compute_func_info_def] >> strip_tac >>
  Cases_on `returns_count = 0` >> gvs[]
QED

Triviality checked_packaged_callee_layout:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl Internal mut nr raw name fargs defaults ret stmts) tops /\
  ce.ce_func_ids = build_func_ids 0 tops /\
  ce.ce_func_param_types = build_func_param_types tops /\
  ce.ce_func_info = build_func_info (get_struct_fields (make_struct_fields_map tops)) tops /\
  ce.ce_is_ctor = deploy /\
  package_internal_fn tops use_trans key_map deploy imm_extent
    (mut,nr,raw,name,fargs,compiled_defaults,ret,compiled_stmts) =
    (nm,callee_ce,params,has_buf,lock,key,trans,view,ctor,ctor_extent,packaged_stmts,ret_ty) /\
  lowering_context_ok ctx /\ lookup_function nm ctx.ctx_functions = SOME callee /\
  compile_internal_function (callee_ce with ce_target := target) params has_buf
    lock key trans view ctor ctor_extent packaged_stmts ret_ty entry = ((),after) /\
  fn_has_code entry after callee /\ entry.cs_current_insts = [] /\
  entry_block callee = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
  LENGTH (fn_user_param_insts callee) = (if has_buf then 1 else 0) + LENGTH params /\
  (!k. k < LENGTH (fn_user_param_insts callee) ==>
     param_inst_at k (EL k (fn_user_param_insts callee))) ==>
  ?rc rb flags nret.
    ce.ce_func_info name = (rc,rb,flags) /\
    LENGTH flags = LENGTH (ce.ce_func_param_types name) /\
    nret = (if rc = 0 /\ 0 < rb then 1 else 0) /\
    LENGTH (fn_user_param_insts callee) = nret + LENGTH flags /\
    (!k. k < LENGTH (fn_user_param_insts callee) ==>
       param_inst_at k (EL k (fn_user_param_insts callee))) /\
    !j. j < LENGTH flags /\ EL j flags ==>
      nret + j NOTIN set (ctx_ptr_param_list ctx nm)
Proof
  strip_tac >> drule_all checked_internal_package_call_layout >> strip_tac >>
  drule_all checked_internal_return_buffer_position >> strip_tac >>
  rename1 `ce.ce_func_info name = (returns_count,rb,flags)` >>
  qexistsl_tac [`returns_count`, `rb`, `flags`, `if has_buf then 1 else 0`] >>
  `LENGTH params = LENGTH flags` by simp[LENGTH_ZIP_MIN] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC) >>
  rpt strip_tac >>
  `SND (EL j params)` by simp[EL_ZIP] >>
  drule_all checked_package_param_bindings >> strip_tac >>
  `j < LENGTH params` by simp[] >>
  `EVERY (\p. ?off sz. FLOOKUP (callee_ce with ce_target := target).ce_vars (FST p) =
    SOME (MemLoc off sz)) params` by (simp_tac (srw_ss()) [NoAsms] >> first_assum ACCEPT_TAC) >>
  drule_all checked_internal_scalar_position >> simp[]
QED

Triviality invoke_classified_source_package:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM (FunctionDecl vis mut nr raw name fargs defaults ret stmts) tops /\
  include_fn_sig deploy vis /\
  lookup_callable_function deploy name tops = SOME (mut,nr,fargs,defaults,ret,stmts) /\
  MEM src (FST (SND (classify_functions tops))) /\
  package_internal_fn tops use_trans key_map deploy imm_extent src = pkg /\
  FST pkg = internal_fn_label (build_func_ids 0 tops name) name types deploy ==>
  ?source_raw.
    MEM (FunctionDecl Internal mut nr source_raw name fargs defaults ret stmts) tops /\
    src = subst_consts_fn (module_consts_env tops [])
      (mut,nr,source_raw,name,fargs,defaults,ret,stmts)
Proof
  PairCases_on `src` >> simp[] >> strip_tac >>
  drule (iffLR loweringShapePropsTheory.MEM_classify_internal) >> strip_tac >>
  `src3 = name` by
    (qpat_x_assum `package_internal_fn _ _ _ _ _ _ = pkg` (SUBST_ALL_TAC o SYM) >>
     fs[package_internal_fn_call_label, nsid_to_string_def] >>
     drule internal_fn_label_id_11 >> strip_tac >>
     `vis <> External` by (Cases_on `vis` >> fs[include_fn_sig_def]) >>
     metis_tac[build_func_ids_11, function_visibility_distinct]) >>
  gvs[] >>
  drule_all checked_internal_callable >> strip_tac >> gvs[] >> metis_tac[]
QED

val lowering_invoke_index_statement = ``
  (if deploy then lower_vyper_deploy_unit tops rpolicy runtime_bc
   else lower_vyper_runtime_unit tops rpolicy) = SOME unit /\
  lowering_context_ok unit.cu_context /\
  check_contract deploy layouts addr [(NONE,tops)] = SOME art ==>
  !func inst.
    MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==>
    ?nm args callee P cenv func_id key ann ret_ty ty supplied defaults default_ret
     start call_vv end_call returns_count return_buf_size flags arg_types
     prefix supplied_ops default_ops after_return after_supplied before_invoke
     after_invoke.
      P = (\name. set (ctx_ptr_param_list unit.cu_context name)) /\
      decode_invoke inst = SOME (nm,args) /\
      lookup_function nm unit.cu_context.ctx_functions = SOME callee /\
      LENGTH args = LENGTH (fn_user_param_insts callee) /\
      key = nsid_to_string func_id /\
      arg_types = cenv.ce_func_param_types key /\
      defaults = omitted_defaults cenv key (LENGTH supplied) /\
      nm = internal_fn_label (cenv.ce_func_ids key) key arg_types deploy /\
      cenv.ce_is_ctor = deploy /\
      cenv.ce_func_info key = (returns_count,return_buf_size,flags) /\
      compile_call compile_expr cenv ret_ty ty (IntCall ann func_id)
        supplied default_ret start = (call_vv,end_call) /\
      fn_has_code start end_call func /\
      cs_extends start before_invoke /\ cs_extends after_invoke end_call /\
      same_blocks before_invoke after_invoke /\
      emitted_insts before_invoke after_invoke = [inst] /\
      (if returns_count = 0 /\ 0 < return_buf_size then
         ?buf. compile_alloc_buffer return_buf_size start = (buf,after_return) /\
               prefix = [buf.buf_operand]
       else if 0 < returns_count then
         ?buf. compile_alloc_buffer (32 * returns_count) start = (buf,after_return) /\
               prefix = []
       else after_return = start /\ prefix = []) /\
      compile_stage_intcall_args compile_expr cenv supplied flags arg_types
        after_return = (supplied_ops,after_supplied) /\
      compile_stage_intcall_args compile_expr (cenv_without_defaults cenv key)
        defaults (DROP (LENGTH supplied) flags) (DROP (LENGTH supplied) arg_types)
        after_supplied = (default_ops,before_invoke) /\
      args = prefix ++ supplied_ops ++ default_ops /\
      LENGTH supplied_ops = LENGTH supplied /\
      LENGTH default_ops = LENGTH defaults /\
      LENGTH supplied + LENGTH defaults = LENGTH arg_types /\
      LENGTH flags = LENGTH arg_types /\
      !k. k < LENGTH args ==>
        param_inst_at k (EL k (fn_user_param_insts callee)) /\
        (k IN P nm <=> ?v. EL k args = Var v /\ v IN fn_pv P func) /\
        (k IN P nm ==> inline_ptr_single_root P func (EL k args)) /\
        (if k < LENGTH prefix then k IN P nm
         else
           ?env es stage_flags tys stage_start ops j at_arg vv after_expr.
             (env,es,stage_flags,tys,stage_start,ops,j) =
               (if k < LENGTH prefix + LENGTH supplied then
                  (cenv,supplied,flags,arg_types,after_return,supplied_ops,
                   k - LENGTH prefix)
                else
                  (cenv_without_defaults cenv key,defaults,
                   DROP (LENGTH supplied) flags,DROP (LENGTH supplied) arg_types,
                   after_supplied,default_ops,k - (LENGTH prefix + LENGTH supplied))) /\
             j < LENGTH es /\ EL k args = EL j ops /\
             (k IN P nm <=> ~EL j stage_flags) /\
             compile_stage_intcall_args compile_expr env (TAKE j es)
               stage_flags tys stage_start = (TAKE j ops,at_arg) /\
             compile_expr env (expr_type (EL j es)) (EL j es) at_arg =
               (vv,after_expr) /\
             (if EL j stage_flags then
                ?after_value. unwrap_value env vv after_expr = (EL k args,after_value)
              else
                ?buf after_alloc.
                  compile_alloc_buffer (MAX 32 (type_memory_bytes env (EL j tys)))
                    after_expr = (buf,after_alloc) /\ EL k args = buf.buf_operand))
``;

val invoke_index_at =
  let
    val (_, all_sites) = dest_imp lowering_invoke_index_statement
    val ([func, inst], site) = strip_forall all_sites
  in list_mk_abs ([func, inst], snd (dest_imp site)) end;

Triviality direct_invoke_index_at:
  lowering_context_ok unit.cu_context /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE /\
  compile_call compile_expr ce ret_ty ty (IntCall ann func_id)
    supplied default_ret start = (call_vv,end_call) /\
  fn_has_code start end_call func /\
  ^direct_invoke_cut ce func_id supplied start end_call func inst /\
  key = nsid_to_string func_id /\ ce.ce_is_ctor = deploy /\
  nm = internal_fn_label (ce.ce_func_ids key) key (ce.ce_func_param_types key) deploy /\
  lookup_function nm unit.cu_context.ctx_functions = SOME callee /\
  ce.ce_func_info key = (returns_count,return_buf_size,flags) /\
  LENGTH supplied + LENGTH (omitted_defaults ce key (LENGTH supplied)) =
    LENGTH (ce.ce_func_param_types key) /\
  LENGTH flags = LENGTH (ce.ce_func_param_types key) /\
  nret = (if returns_count = 0 /\ 0 < return_buf_size then 1 else 0) /\
  LENGTH (fn_user_param_insts callee) = nret + LENGTH flags /\
  (!k. k < LENGTH (fn_user_param_insts callee) ==>
       param_inst_at k (EL k (fn_user_param_insts callee))) /\
  (!j. j < LENGTH flags /\ EL j flags ==>
       nret + j NOTIN set (ctx_ptr_param_list unit.cu_context nm)) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^invoke_index_at func inst
Proof
  BETA_TAC >>
  disch_then (funpow 6 (CONJUNCTS_THEN2 ASSUME_TAC)
    (CONJUNCTS_THEN2
      (foldr (fn (w, tac) => Q.X_CHOOSE_THEN w tac) STRIP_ASSUME_TAC
        [`after_return`, `after_supplied`, `before_invoke`, `after_invoke`,
         `prefix`, `supplied_ops`, `default_ops`, `nreturns`, `nbytes`,
         `stage_flags`, `arg_types`])
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) >>
  qpat_x_assum `ce.ce_func_info (nsid_to_string func_id) = (nreturns,nbytes,stage_flags)`
    (fn eq => REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC (PURE_REWRITE_RULE
       [GSYM (ASSUME ``key = nsid_to_string func_id``),
        ASSUME ``ce.ce_func_info key = (returns_count,return_buf_size,flags)``, pairTheory.PAIR_EQ]
       (SYM eq))) >>
  `arg_types = ce.ce_func_param_types key` by
    (qpat_assum `arg_types = TAKE _ _` SUBST1_TAC >>
     qpat_assum `key = _` (PURE_REWRITE_TAC o single o SYM) >> simp[]) >>
  qabbrev_tac `defaults = omitted_defaults ce key (LENGTH supplied)` >>
  qabbrev_tac `args = prefix ++ supplied_ops ++ default_ops` >>
  `decode_invoke inst = SOME (nm,args)` by simp[Abbr `args`] >>
  qpat_assum `_ after_return = (supplied_ops,after_supplied)`
    (assume_tac o MATCH_MP stage_args_length) >>
  qpat_assum `_ after_supplied = (default_ops,before_invoke)`
    (assume_tac o MATCH_MP stage_args_length) >>
  `LENGTH default_ops = LENGTH defaults` by simp[Abbr `defaults`] >>
  `LENGTH prefix = nret` by
    (Cases_on `returns_count = 0` >> Cases_on `0 < return_buf_size` >>
     fs[] >> rpt (qpat_x_assum `?buf. _` strip_assume_tac >> fs[])) >>
  `LENGTH args = LENGTH (fn_user_param_insts callee)` by
    (qpat_assum `Abbrev (args = _)`
       (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     PURE_REWRITE_TAC [LENGTH_APPEND] >>
     qpat_assum `LENGTH prefix = nret` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `LENGTH supplied_ops = LENGTH supplied` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `LENGTH default_ops = LENGTH defaults` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `LENGTH (fn_user_param_insts callee) = _` SUBST1_TAC >>
     qpat_assum `LENGTH flags = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `LENGTH supplied + LENGTH defaults = _` mp_tac >>
     decide_tac) >>
  qexistsl_tac [`nm`, `args`, `callee`, `\name. set (ctx_ptr_param_list unit.cu_context name)`,
    `ce`, `func_id`, `key`, `ann`, `ret_ty`, `ARB`, `supplied`, `defaults`, `ARB`,
    `start`, `call_vv`, `end_call`, `returns_count`, `return_buf_size`, `flags`, `arg_types`,
    `prefix`, `supplied_ops`, `default_ops`, `after_return`, `after_supplied`, `before_invoke`, `after_invoke`] >>
  BETA_TAC >> rpt conj_tac >>
  TRY (FIRST [first_assum ACCEPT_TAC,
    qpat_assum `Abbrev (args = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]),
    qpat_assum `Abbrev (defaults = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]),
    (qpat_assum `compile_call compile_expr _ _ _ (IntCall _ _) _ _ _ = _` mp_tac >>
     PURE_REWRITE_TAC [compile_call_def] >> disch_tac >> first_assum ACCEPT_TAC),
    (fs[Abbr `defaults`] >> NO_TAC)]) >>
  qx_gen_tac `k` >> strip_tac >> conj_tac
  >- (qpat_assum `!k. _ ==> param_inst_at k _` (qspec_then `k` match_mp_tac) >>
      qpat_assum `LENGTH args = LENGTH (fn_user_param_insts callee)` (SUBST1_TAC o SYM) >>
      first_assum ACCEPT_TAC) >>
  Cases_on `k < LENGTH prefix`
  >- (`returns_count = 0 /\ 0 < return_buf_size` by
        (qpat_assum `nret = _` mp_tac >> IF_CASES_TAC >> simp[] >> fs[]) >>
      `k = 0` by decide_tac >>
      qpat_x_assum `if _ then _ else _` mp_tac >>
      simp[] >> disch_then (qx_choose_then `buf` strip_assume_tac) >>
      mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `args` |-> `supplied_ops ++ default_ops`,
        `n` |-> `return_buf_size`, `before_alloc` |-> `start`, `after_alloc` |-> `after_return`]
        return_buffer_argument_properties) >>
      fs[Abbr `args`]) >>
  qpat_assum `~(k < LENGTH prefix)`
    (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
  `LENGTH prefix <= k` by decide_tac >>
  `!j. j < LENGTH flags /\ EL j flags ==>
       LENGTH prefix + j NOTIN set (ctx_ptr_param_list unit.cu_context nm)` by
    (qpat_assum `LENGTH prefix = nret` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`ctx` |-> `unit.cu_context`,
    `default_ce` |-> `cenv_without_defaults ce key`,
    `tys` |-> `arg_types`] staged_arguments_follow_return_prefix)) >>
  impl_tac
  >- (qpat_assum `Abbrev (args = _)` (PURE_REWRITE_TAC o single o SYM o
        REWRITE_RULE [markerTheory.Abbrev_def]) >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[Abbr `defaults`])) >>
  qpat_assum `Abbrev (args = _)` (PURE_REWRITE_TAC o single o SYM o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `k < LENGTH prefix + LENGTH supplied` >>
  (qpat_assum `k < LENGTH prefix + LENGTH supplied`
     (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) ORELSE
   qpat_assum `~(k < LENGTH prefix + LENGTH supplied)`
     (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES])) >>
  disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC)) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >| [
    qexistsl_tac [`ce`, `supplied`, `flags`, `arg_types`, `after_return`, `supplied_ops`,
      `k - LENGTH prefix`],
    qexistsl_tac [`cenv_without_defaults ce key`, `defaults`, `DROP (LENGTH supplied) flags`,
      `DROP (LENGTH supplied) arg_types`, `after_supplied`, `default_ops`,
      `k - (LENGTH prefix + LENGTH supplied)`]] >>
  qpat_x_assum `?at_arg vv after_expr. _`
    (Q.X_CHOOSE_THEN `at_arg` (Q.X_CHOOSE_THEN `vv` (Q.X_CHOOSE_THEN `after_expr` strip_assume_tac))) >>
  qexistsl_tac [`at_arg`, `vv`, `after_expr`] >>
  rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC)
QED

val indexed_callee_package = ``\tops deploy target ctx nm.
  !callee. lookup_function nm ctx.ctx_functions = SOME callee ==>
    ?src use_trans key_map imm_extent callee_ce params has_buf lock key trans
     view ctor ctor_extent ss ret_ty entry after bb.
      MEM src (FST (SND (classify_functions tops))) /\
      package_internal_fn tops use_trans key_map deploy imm_extent src =
        (nm,callee_ce,params,has_buf,lock,key,trans,view,ctor,ctor_extent,ss,ret_ty) /\
      compile_internal_function (callee_ce with ce_target := target) params has_buf
        lock key trans view ctor ctor_extent ss ret_ty entry = ((),after) /\
      fn_has_code entry after callee /\ entry.cs_current_insts = [] /\
      entry_block callee = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
      (!i. MEM i (fn_insts callee) ==> MEM i (added_insts entry after)) /\
      LENGTH (fn_user_param_insts callee) = (if has_buf then 1 else 0) + LENGTH params /\
      (!k. k < LENGTH (fn_user_param_insts callee) ==>
         param_inst_at k (EL k (fn_user_param_insts callee)))``;

Triviality extracted_indexed_callee_package:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  lowering_context_ok ctx /\ nm <> entry_name /\
  (!ce params has_buf nr key trans view ctor ilen ss ret_ty entry after cut users.
     compile_internal_function ce params has_buf nr key trans view ctor ilen
       ss ret_ty entry = ((),after) /\
     cs_extends entry cut /\ cs_extends cut after /\
     FILTER (\i. i.inst_opcode = PARAM) (added_insts entry cut) = users /\
     LENGTH users = (if has_buf then 1 else 0) + LENGTH params /\
     param_insts_from 0 users ==>
     EVERY (\i. i.inst_opcode <> PARAM) (added_insts cut after)) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn tops use_trans key_map deploy imm_extent) sources /\
  (!src. MEM src sources ==> MEM src (FST (SND (classify_functions tops)))) ==>
  ^indexed_callee_package tops deploy target ctx nm
Proof
  BETA_TAC >> strip_tac >> rpt strip_tac >>
  `MEM callee ctx.ctx_functions /\ callee.fn_name = nm` by
    metis_tac[lookup_function_MEM, lookup_function_result_name] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) callee.fn_blocks)` by
    (drule lowering_context_ok_bridge >> simp[EVERY_MEM, fn_labels_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_insts callee)` by
    (drule lowering_context_ok_static_integrity >> strip_tac >>
     drule_all ctx_inst_ids_distinct_fn >> disch_then (irule o MATCH_MP ALL_DISTINCT_MAP)) >>
  `callee.fn_name <> entry_name` by simp[] >>
  drule_all extract_internal_instruction_cut >> strip_tac >>
  drule internal_function_ordered_user_params >>
  disch_then (qspecl_then [`callee`, `bb`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt strip_tac >>
      qpat_x_assum `!ce params has_buf nr key trans view ctor ilen ss ret_ty entry after cut users. _`
        (qspecl_then [`ce`, `params`, `has_buf`, `nr`, `key`, `trans`, `view`,
          `ctor`, `ilen`, `ss`, `ret`, `entry`, `after`, `cut`, `users`] mp_tac) >> simp[]) >>
  strip_tac >>
  qpat_x_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages` mp_tac >>
  simp[MEM_MAP, combinTheory.o_DEF] >> strip_tac >>
  rename1 `MEM selected sources` >>
  Cases_on `package_internal_fn tops use_trans key_map deploy imm_extent selected` >>
  rename1 `package_internal_fn tops use_trans key_map deploy imm_extent selected = (fn_label,package)` >>
  PairCases_on `package` >> gvs[set_internal_package_target_def] >>
  qmatch_asmsub_rename_tac `package_internal_fn tops use_trans key_map deploy imm_extent
    selected = (_,source_ce,formals,has_return_buf,has_lock,lock_key,uses_transient,
      is_view,is_ctor,ctor_extent,compiled_stmts,return_type)` >>
  qexistsl_tac [`selected`, `use_trans`, `key_map`, `imm_extent`, `source_ce`, `formals`,
    `has_return_buf`, `has_lock`, `lock_key`, `uses_transient`, `is_view`, `is_ctor`,
    `ctor_extent`, `compiled_stmts`, `return_type`, `entry`, `after`] >>
  simp[] >> metis_tac[]
QED

Triviality checked_typed_invoke_index_at:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  env.fn_sigs = art.cta_fn_sigs /\
  well_typed_expr env (Call ty (IntCall ann (src,name)) supplied default_ret) /\
  ce.ce_func_ids = build_func_ids 0 tops /\
  ce.ce_func_param_types = build_func_param_types tops /\
  ce.ce_func_info = build_func_info (get_struct_fields (make_struct_fields_map tops)) tops /\
  ce.ce_func_defaults = build_func_defaults tops /\ ce.ce_is_ctor = deploy /\
  lowering_context_ok unit.cu_context /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE /\
  compile_call compile_expr ce ty ret_ty (IntCall ann (src,name))
    supplied default_ret start = (call_vv,end_call) /\
  fn_has_code start end_call func /\
  ^direct_invoke_cut ce (src,name) supplied start end_call func inst /\
  nm = internal_fn_label (ce.ce_func_ids name) name (ce.ce_func_param_types name) deploy /\
  ^indexed_callee_package tops deploy ce.ce_target unit.cu_context nm /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^invoke_index_at func inst
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all checked_call_source_decl >> strip_tac >>
  qpat_x_assum `src = NONE` SUBST_ALL_TAC >>
  `nsid_to_string (NONE,name) = name` by simp[nsid_to_string_def] >>
  drule lowering_context_ok_integrity >> strip_tac >>
  drule_all invoke_target_resolves_uniquely >> strip_tac >>
  `decode_invoke inst = SOME (label,rest)` by simp[decode_invoke_def] >>
  `?args. decode_invoke inst = SOME (nm,args)` by
    (qpat_assum `?after_return after_supplied before_invoke after_invoke. _` strip_assume_tac >>
     Cases_on `deploy` >> gvs[nsid_to_string_def]) >>
  `label = nm` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  `lookup_function nm unit.cu_context.ctx_functions = SOME callee` by metis_tac[] >>
  qpat_x_assum `!callee. lookup_function nm _ = _ ==> _` drule >> strip_tac >>
  mp_tac (Q.INST [`pkg` |-> `(nm,callee_ce,params,has_buf,lock,key,trans,view,
      ctor,ctor_extent,ss,ret_ty')`, `types` |-> `ce.ce_func_param_types name`,
      `fargs` |-> `formals`]
    invoke_classified_source_package) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `src = subst_consts_fn _ _` SUBST_ALL_TAC >>
  qpat_x_assum `package_internal_fn _ _ _ _ _ (subst_consts_fn _ _) = _`
    (assume_tac o REWRITE_RULE [constSubstTheory.subst_consts_fn_def]) >>
  drule_all checked_packaged_callee_layout >> strip_tac >>
  drule_all checked_internal_default_row >> strip_tac >>
  `ce.ce_func_param_types name = MAP SND formals` by
    (drule check_contract_function_names_distinct >> strip_tac >>
     metis_tac[build_func_param_types_distinct, function_visibility_distinct]) >>
  `LENGTH supplied + LENGTH (omitted_defaults ce name (LENGTH supplied)) =
     LENGTH (ce.ce_func_param_types name)` by
    (irule (cj 1 omitted_defaults_complete_arity) >>
     simp[] >>
     qexists_tac `subst_consts_exprs (module_consts_env tops []) defaults` >>
     simp[loweringShapePropsTheory.subst_consts_exprs_length] >> decide_tac) >>
  rename1 `ce.ce_func_info name = (callee_rc,callee_rb,callee_flags)` >>
  mp_tac (BETA_RULE (Q.INST [`key` |-> `name`, `func_id` |-> `(NONE,name)`,
    `ty` |-> `ARB`, `default_ret` |-> `ARB`,
    `returns_count` |-> `callee_rc`, `return_buf_size` |-> `callee_rb`,
    `flags` |-> `callee_flags`]
    direct_invoke_index_at)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (simp[nsid_to_string_def] >> NO_TAC) >>
      qpat_assum `compile_call compile_expr _ _ _ _ _ _ _ = _` mp_tac >>
      PURE_REWRITE_TAC [compile_call_def] >> disch_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

val staging_assign_edge = ``\func src dst.
  ?i. MEM i (fn_insts func) /\ i.inst_opcode = ASSIGN /\
      i.inst_operands = [Var src] /\ i.inst_outputs = [dst]``;

val lowering_mcopy_alloca_source_statement = ``
  (if deploy then lower_vyper_deploy_unit tops rpolicy runtime_bc
   else lower_vyper_runtime_unit tops rpolicy) = SOME unit /\
  lowering_context_ok unit.cu_context /\
  check_contract deploy layouts addr [(NONE,tops)] = SOME art ==>
  !func inst dst src extent alloc root.
    MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = MCOPY /\ inst.inst_operands = [Var dst; src; extent] /\
    MEM alloc (fn_insts func) /\ alloc.inst_opcode = ALLOCA /\
    inst_output alloc = SOME root /\ RTC (^staging_assign_edge func) root dst ==>
    ?v. src = Var v /\
      !u. RTC (^staging_assign_edge func) u v ==>
        u IN fn_pv (\nm. set (ctx_ptr_param_list unit.cu_context nm)) func
``;

Triviality checked_index_package_labels:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  ALL_DISTINCT sources /\
  (!x. MEM x sources ==> MEM x (FST (SND (classify_functions tops)))) /\
  packages = MAP (set_internal_package_target target o
                   package_internal_fn tops use_trans nkeys deploy extent) sources /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) ==>
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
     (FST (SND (classify_functions tops))))` by
    (drule check_contract_function_names_distinct >> simp[supported_names_internal_names_distinct]) >>
  mp_tac (Q.SPECL [`tops`, `deploy`, `sources`] loweringShapePropsTheory.internal_descriptors_sublist_ok) >>
  simp[] >> strip_tac >>
  qpat_x_assum `packages = _` SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [GSYM MAP_MAP_o, internal_fn_descriptors_set_internal_package_target,
    internal_fn_descriptors_MAP_package_internal_fn] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  fs[EVERY_MEM] >> qx_gen_tac `d` >> strip_tac >>
  `internal_label_ok (FST d)` by (first_assum irule >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_x_assum `internal_label_ok (FST d)` mp_tac >>
      Cases_on `FST d` >> simp[internal_label_ok_def]) >>
  simp[MEM_MAP] >> qx_gen_tac `bb` >> strip_tac >>
  qpat_x_assum `!b. MEM b (all_blocks start) ==> _` (qspec_then `bb` mp_tac) >>
  qpat_x_assum `FST d = bb.bb_label` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
  simp[]
QED

Triviality type_builtin_operand_steps:
  (!v cv. ^contained_operand_invokes_guarded func Q (compile_type_convert v cv)) /\
  (!v ty. ^contained_operand_invokes_guarded func Q (compile_clamp_basetype v ty)) /\
  (!len ptr off. ^contained_operand_invokes_guarded func Q (compile_extract32_load len ptr off)) /\
  (!src info lo hi n. ^contained_operand_invokes_guarded func Q (lower_abi_decode src info lo hi n)) /\
  (!n v old. ^contained_operand_invokes_guarded func Q (compile_bytestring_widen_copy n v old))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >>
  conj_tac
  >~ [`ci_mono _ (SND (compile_type_convert _ _ _))`]
  >- (Cases_on `cv` >>
      simp[Once compile_type_convert_def, LET_THM] >>
      rpt (FIRST [
        CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return,
          Once load_bytestring_as_word_def, ci_mono_compile_int_clamp]),
        IF_CASES_TAC, pairarg_tac, ho_match_mp_tac ci_mono_bind,
        ho_match_mp_tac ci_mono_ignore_bind, conj_tac, gen_tac]))
  >~ [`ci_mono _ (SND (compile_bytestring_widen_copy _ _ _ _))`]
  >- (simp[compile_bytestring_widen_copy_def] >>
      irule ci_mono_bind >> simp[ci_mono_compile_alloc_buffer] >>
      gen_tac >> irule ci_mono_ignore_bind >>
      simp[ci_mono_compile_copy_memory, ci_mono_comp_return])
  >~ [`ci_mono _ (SND (lower_abi_decode _ _ _ _ _ _))`]
  >- simp[ci_mono_lower_abi_decode]
  >~ [`ci_mono _ (SND (compile_clamp_basetype _ _ _))`]
  >- simp[ci_mono_compile_clamp_basetype]
  >~ [`ci_mono _ (SND (compile_extract32_load _ _ _ _))`]
  >- simp[ci_mono_compile_extract32_load]
  >> DISCH_TAC >> irule no_invoke_steps_imply_contained >>
  irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  simp(map no_invoke_opcode_rule
    [outcomes_free_type_convert, outcomes_free_clamp_basetype, outcomes_free_extract32_load,
     outcomes_free_lower_abi_decode, outcomes_free_bytestring_widen_copy]) >>
  let
    fun frame th = SIMP_RULE (srw_ss()) [compile_state_component_equality]
      (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` th))
  in
    simp([compile_state_component_equality] @
      map (SIMP_RULE (srw_ss()) [compile_state_component_equality])
        [code_prefix_frame_primitives, code_prefix_frame_abi_steps] @
      map frame [symbolic_frame_type_convert, symbolic_frame_clamp_basetype,
         symbolic_frame_extract32_load, symbolic_frame_lower_abi_decode,
         symbolic_frame_bytestring_widen_copy, symbolic_frame_emit_op,
         symbolic_frame_emit_void, symbolic_frame_emit_inst, symbolic_frame_alloc_buffer,
         symbolic_frame_copy_memory])
  end
QED

Triviality zero_words_no_invoke:
  !n ptr st. ci_mono st (SND (compile_zero_words ptr n st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_zero_words ptr n st)))
Proof
  Induct >> simp[compile_zero_words_def, added_insts_return_every] >>
  invoke_free_steps_tac []
QED

Triviality empty_complex_no_invoke:
  ^(inst [alpha |-> ``:buffer``] contained_invokes_guarded) func Q
    (compile_builtin_empty_complex n lw)
Proof
  BETA_TAC >> Cases_on `lw` >> simp[compile_builtin_empty_complex_def] >>
  invoke_contained_steps_tac_guarded [zero_words_no_invoke] >>
  simp[zero_words_no_invoke]
QED

val type_buffer_opcodes = map no_invoke_opcode_rule
  [outcomes_free_compile_bytestring_src,
   outcomes_free_lower_abi_encode, outcomes_free_abi_encode_values_to_buf,
   cj 2 outcomes_free_abi_encode, opcode_every_unwrap_value]
fun index_prefix_frame_rule th = SIMP_RULE (srw_ss()) [compile_state_component_equality]
  (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` th))
val index_prefix_frames =
  map (SIMP_RULE (srw_ss()) [compile_state_component_equality])
    [code_prefix_frame_primitives, code_prefix_frame_abi_steps,
     code_prefix_frame_staging_steps] @
  map index_prefix_frame_rule [symbolic_frame_bytestring_src, symbolic_frame_emit_op,
     symbolic_frame_emit_void, symbolic_frame_alloc_buffer, symbolic_frame_bind,
     symbolic_frame_return, symbolic_frame_lower_abi_encode,
     symbolic_frame_abi_encode_payload, symbolic_frame_abi_encode_values_to_buf];

Triviality type_builtin_buffer_steps:
  (!src. ^(inst [alpha |-> ``:operand # operand``] contained_invokes_guarded) func Q
    (compile_bytestring_src src)) /\
  (!mid n ce single vs tys. ^contained_operand_invokes_guarded func Q
    (lower_abi_encode mid n (compile_abi_encode_payload ce single vs tys)))
Proof
  BETA_TAC >>
  rpt conj_tac >> rpt gen_tac >> conj_tac
  >~ [`ci_mono _ (SND (compile_bytestring_src _ _))`]
  >- simp[ci_mono_compile_bytestring_src]
  >~ [`ci_mono _ (SND (lower_abi_encode _ _ _ _))`]
  >- simp[ci_mono_lower_abi_encode, ci_mono_compile_abi_encode_payload]
  >> DISCH_TAC >> irule no_invoke_steps_imply_contained >>
  irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  simp(compile_state_component_equality :: index_prefix_frames @ type_buffer_opcodes) >>
  reverse conj_tac
  >- (irule (index_prefix_frame_rule symbolic_frame_lower_abi_encode) >> simp index_prefix_frames >>
      gen_tac >> irule (index_prefix_frame_rule symbolic_frame_abi_encode_payload) >> simp index_prefix_frames >>
      rpt gen_tac >> irule (index_prefix_frame_rule symbolic_frame_abi_encode_values_to_buf) >>
      simp index_prefix_frames) >>
  rpt strip_tac >> irule (no_invoke_opcode_rule outcomes_free_lower_abi_encode) >>
      simp[] >> rpt gen_tac >> strip_tac >>
      Cases_on `single` >> simp(compile_abi_encode_payload_def :: type_buffer_opcodes) >>
      rpt (FIRST [irule (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode <> INVOKE`] every_state_insts_bind)),
        irule (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode <> INVOKE`] every_state_insts_ignore_bind)),
        conj_tac, gen_tac, IF_CASES_TAC,
        CHANGED_TAC (simp(type_buffer_opcodes @
          [no_invoke_opcode_rule opcode_every_emit_void, every_state_insts_return]))]) >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >>
  mp_tac (Q.INST [`opc` |-> `MSTORE`, `ops` |-> `[dst;x]`, `st` |-> `st''`]
    (no_invoke_opcode_rule opcode_every_emit_void)) >> simp[]
QED

Triviality contained_type_builtin_invokes_guarded_with_operands:
  (!e ety. all_operands \/ MEM e args ==> ^contained_value_invokes_guarded func Q (cfn ce ety e)) /\
  (all_operands \/ type_builtin_arity tb <= LENGTH args) ==>
  ^contained_value_invokes_guarded func Q (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN assume_tac) >>
  strip_assume_tac (BETA_RULE type_builtin_operand_steps) >>
  strip_assume_tac (BETA_RULE type_builtin_buffer_steps) >>
  `!e ety. all_operands \/ MEM e args ==> ^contained_operand_invokes_guarded func Q (lower_value cfn ce ety e)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >> irule contained_lower_value_invokes_guarded >>
     metis_tac[]) >>
  `^contained_values_invokes_guarded func Q (compile_abi_encode_args cfn ce args)` by
    (BETA_TAC >> simp[compile_abi_encode_args_def] >>
     irule contained_ext_call_args_invokes_guarded >> simp[] >> metis_tac[]) >>
  Cases_on `tb` >> fs[loweringShapePropsTheory.type_builtin_arity_def] >>
  TRY (Q.SUBGOAL_THEN `all_operands \/ MEM (HD args) args` ASSUME_TAC
    >- (Cases_on `args` >> fs[] >> NO_TAC)) >>
  TRY (Q.SUBGOAL_THEN `all_operands \/ MEM (EL 1 args) args` ASSUME_TAC
    >- (Cases_on `all_operands` >> fs[] >> irule EL_MEM >> simp[] >> NO_TAC)) >>
  Cases_on `all_operands` >> simp[compile_type_builtin_dispatch_body_def, LET_THM, expression_result_states] >>
  rpt (FIRST [
    invoke_uncurry_tac_guarded,
    invoke_uncurry_using (contained_guard `T` added_insts_contained_uncurry_guarded),
    CHANGED_TAC (simp[ci_mono_refl, added_insts_empty, ci_mono_unwrap_value,
      staging_steps_no_invoke, no_invoke_steps_imply_contained,
      SIMP_RULE std_ss [FORALL_AND_THM] (BETA_RULE empty_complex_no_invoke),
      expression_result_states]),
    IF_CASES_TAC, pairarg_tac, gen_tac,
    (fn g => if can (find_term (same_const ``as_stack_val``) o snd) g
             then (Cases_on `rt` >> simp[expression_result_states]) g else NO_TAC g)]) >>
  Cases_on `raw_code` >> simp[FORALL_AND_THM] >>
  metis_tac[BETA_RULE empty_complex_no_invoke]
QED

val contained_type_builtin_invokes_guarded =
  Q.INST [`all_operands` |-> `raw_code`] contained_type_builtin_invokes_guarded_with_operands;

Triviality contained_bool_chain_invokes_guarded:
  !es. (!e. MEM e es ==> ^contained_value_invokes_guarded func Q (cfn ce (BaseT BoolT) e)) ==>
    ^(inst [alpha |-> ``:unit``] contained_invokes_guarded) func Q
      (compile_bool_chain_ops cfn ce is_and result exit es)
Proof
  Induct >- simp[Once compile_bool_chain_ops_def, added_insts_return_every] >>
  gen_tac >> BETA_TAC >>
  CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [MEM, invoke_arg_membership_imp, FORALL_AND_THM])) >>
  strip_tac >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce (BaseT BoolT) h)` by
    (BETA_TAC >> irule contained_lower_value_invokes_guarded >> simp[] >> metis_tac[]) >>
  `^(inst [alpha |-> ``:unit``] contained_invokes_guarded) func Q
       (compile_bool_chain_ops cfn ce is_and result exit es)` by
    (first_x_assum mp_tac >> simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >>
  Cases_on `es` >> Cases_on `is_and` >>
  simp[compile_bool_chain_ops_def] >>
  invoke_contained_steps_tac_guarded [] >> Cases_on `raw_code` >> fs[]
QED

Triviality contained_scalar_builtin_steps_guarded:
  (!v ty ce. ^contained_operand_invokes_guarded func Q (compile_invert v ty ce)) /\
  (!v ty. ^contained_operand_invokes_guarded func Q (compile_neg v ty)) /\
  (!v. ^contained_operand_invokes_guarded func Q (compile_builtin_abs v)) /\
  (!item. ^contained_operand_invokes_guarded func Q (compile_env_var item)) /\
  (!v. ^contained_operand_invokes_guarded func Q (compile_blockhash v)) /\
  (!v. ^contained_operand_invokes_guarded func Q (compile_blobhash v)) /\
  (!v d. ^contained_operand_invokes_guarded func Q (compile_ceil v d)) /\
  (!v d. ^contained_operand_invokes_guarded func Q (compile_floor v d)) /\
  (!v m d. ^contained_operand_invokes_guarded func Q (compile_as_wei_value_decimal v m d)) /\
  (!v m sg. ^contained_operand_invokes_guarded func Q (compile_as_wei_value_int v m sg))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> conj_tac
  >~ [`ci_mono _ (SND (compile_invert _ _ _ _))`]
  >- (Cases_on `ty` >> simp[compile_invert_def, ci_mono_emit_op])
  >~ [`ci_mono _ (SND (compile_env_var _ _))`]
  >- (Cases_on `item` >> simp[compile_env_var_def, ci_mono_emit_op] >>
      rpt (FIRST [ho_match_mp_tac ci_mono_bind, conj_tac, gen_tac,
        CHANGED_TAC (simp[ci_mono_emit_op])]))
  >~ [`ci_mono _ (SND (compile_as_wei_value_int _ _ _ _))`]
  >- (Cases_on `sg` >>
      simp[builtinMiscTheory.compile_as_wei_value_int_def, ci_mono_comp_return] >>
      rpt (FIRST [ho_match_mp_tac ci_mono_bind, ho_match_mp_tac ci_mono_ignore_bind,
        conj_tac, gen_tac, IF_CASES_TAC,
        CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return])]))
  >~ [`ci_mono _ (SND (compile_as_wei_value_decimal _ _ _ _))`]
  >- (simp[builtinMiscTheory.compile_as_wei_value_decimal_def] >>
      rpt (FIRST [ho_match_mp_tac ci_mono_bind, ho_match_mp_tac ci_mono_ignore_bind,
        conj_tac, gen_tac, IF_CASES_TAC,
        CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return])])) >>
  TRY (simp[compile_neg_def, builtinSimpleTheory.compile_builtin_abs_def,
    builtinMiscTheory.compile_blockhash_def, builtinMiscTheory.compile_blobhash_def,
    builtinMiscTheory.compile_ceil_def, builtinMiscTheory.compile_floor_def, LET_THM] >>
    rpt (FIRST [ho_match_mp_tac ci_mono_bind, ho_match_mp_tac ci_mono_ignore_bind,
      conj_tac, gen_tac, IF_CASES_TAC,
      CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return,
        ci_mono_compile_select]),
      (fn g => if can (find_term (same_const ``type_bounds``) o snd) g
               then (pairarg_tac >> simp[]) g else NO_TAC g)]) >> NO_TAC) >>
  DISCH_TAC >> irule no_invoke_steps_imply_contained >>
  irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  simp(map no_invoke_opcode_rule
    [outcomes_free_compile_invert, outcomes_free_compile_neg,
     outcomes_free_compile_builtin_abs, outcomes_free_compile_env_var,
     outcomes_free_compile_blockhash, outcomes_free_compile_blobhash,
     outcomes_free_compile_ceil, outcomes_free_compile_floor,
     outcomes_free_compile_as_wei_value_decimal, outcomes_free_compile_as_wei_value_int]) >>
  simp(compile_state_component_equality :: index_prefix_frames @
    map index_prefix_frame_rule
      [symbolic_frame_invert, symbolic_frame_neg, symbolic_frame_builtin_abs,
       symbolic_frame_env_var, symbolic_frame_blockhash, symbolic_frame_blobhash,
       symbolic_frame_ceil, symbolic_frame_floor, symbolic_frame_as_wei_value_decimal,
       symbolic_frame_as_wei_value_int])
QED

Triviality contained_acc_invokes_guarded:
  ^contained_value_invokes_guarded func Q (cfn ce (BaseT AddressT) e) ==>
  ^contained_operand_invokes_guarded func Q (compile_acc cfn ce e item)
Proof
  BETA_TAC >> strip_tac >>
  `^contained_operand_invokes_guarded func Q (lower_value cfn ce (BaseT AddressT) e)` by
    (BETA_TAC >> irule contained_lower_value_invokes_guarded >> simp[] >> metis_tac[]) >>
  rule_assum_tac BETA_RULE >> Cases_on `item` >>
  simp[compile_acc_def, LET_THM] >>
  rpt (FIRST [invoke_uncurry_tac_guarded, IF_CASES_TAC, gen_tac,
    CHANGED_TAC (simp[fixed_emit_no_invoke, ci_mono_refl, added_insts_empty])]) >>
  Cases_on `raw_code` >> fs[]
QED

val contained_type_builtin_invokes = contained_guard `F` contained_type_builtin_invokes_guarded;

Triviality builtin_buffer_and_hash_no_invoke:
  (!a b n. ^operand_no_invoke Q (compile_slice_calldata a b n)) /\
  (!a b n. ^operand_no_invoke Q (compile_slice_code a b n)) /\
  (!a b c n. ^operand_no_invoke Q (compile_slice_extcode a b c n)) /\
  (!a b c d n. ^operand_no_invoke Q (compile_slice_data a b c d n)) /\
  (!v digits n. ^operand_no_invoke Q (compile_uint2str v digits n)) /\
  (!t v b. ^operand_no_invoke Q (compile_method_id_runtime t v b)) /\
  (!p. ^operand_no_invoke Q (compile_keccak256_bytes p)) /\
  (!v m. ^operand_no_invoke Q (compile_keccak256_bytesm v m)) /\
  (!v. ^operand_no_invoke Q (compile_keccak256_word v)) /\
  (!p. ^operand_no_invoke Q (compile_sha256_bytes p)) /\
  (!v m. ^operand_no_invoke Q (compile_sha256_bytesm v m)) /\
  (!v. ^operand_no_invoke Q (compile_sha256_word v)) /\
  (!a b c d. ^operand_no_invoke Q (compile_ecrecover a b c d)) /\
  (!p q. ^operand_no_invoke Q (compile_ecadd_points p q)) /\
  (!p s. ^operand_no_invoke Q (compile_ecmul_point p s))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >>
  simp[builtinBytesTheory.compile_slice_calldata_def, builtinBytesTheory.compile_slice_code_def,
    builtinBytesTheory.compile_slice_extcode_def, builtinBytesTheory.compile_slice_data_def,
    builtinBytesTheory.compile_slice_out_buf_def, builtinBytesTheory.compile_assert_slice_bounds_def,
    builtinStringsTheory.compile_uint2str_def, builtinSimpleTheory.compile_select_def,
    builtinHashingTheory.compile_method_id_runtime_def, builtinHashingTheory.compile_method_id_hash_def,
    builtinHashingTheory.compile_keccak256_bytes_def, builtinHashingTheory.compile_keccak256_bytesm_def,
    builtinHashingTheory.compile_keccak256_word_def, builtinHashingTheory.compile_sha256_bytes_def,
    builtinHashingTheory.compile_sha256_bytesm_def, builtinHashingTheory.compile_sha256_word_def,
    builtinMiscTheory.compile_ecrecover_def, builtinMiscTheory.compile_ecadd_points_def,
    builtinMiscTheory.compile_ecmul_point_def, LET_THM] >>
  rpt (FIRST [
    CHANGED_TAC (invoke_free_steps_tac [added_insts_fresh_var_every, pairTheory.FORALL_PROD,
      pairTheory.UNCURRY_DEF, subscript_steps_no_invoke]), IF_CASES_TAC])
  >~ [`compile_method_id_hash t v`]
  >- (Cases_on `t` >> simp[builtinHashingTheory.compile_method_id_hash_def] >>
      TRY (rename1 `BaseT bt` >> Cases_on `bt` >>
        simp[builtinHashingTheory.compile_method_id_hash_def]) >>
      TRY (rename1 `BytesT bound` >> Cases_on `bound` >>
        simp[builtinHashingTheory.compile_method_id_hash_def]) >>
      simp[builtinHashingTheory.compile_keccak256_bytes_def,
        builtinHashingTheory.compile_keccak256_bytesm_def] >>
      invoke_free_steps_tac []) >>
  PairCases_on `v` >> simp[] >> invoke_free_steps_tac []
QED

Triviality builtin_fixed_operands_no_invoke:
  (!x n signed amount. ^operand_no_invoke Q (compile_shift x n signed amount)) /\
  (!ce v loc. ^operand_no_invoke Q (compile_builtin_len ce.ce_is_ctor ce.ce_imm_alloca v loc)) /\
  ^operand_no_invoke Q compile_builtin_calldatasize /\
  (!a b c. ^operand_no_invoke Q (compile_addmod a b c)) /\
  (!a b c. ^operand_no_invoke Q (compile_mulmod a b c)) /\
  (!a b. ^operand_no_invoke Q (compile_pow_mod256 a b))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >>
  simp[builtinMathTheory.compile_shift_def, builtinSimpleTheory.compile_select_def,
    builtinSimpleTheory.compile_builtin_len_def, builtinSimpleTheory.compile_builtin_calldatasize_def,
    builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
    builtinMathTheory.compile_pow_mod256_def, BETA_RULE subscript_steps_no_invoke, LET_THM] >>
  rpt (FIRST [
    CHANGED_TAC (invoke_free_steps_tac [added_insts_fresh_var_every, BETA_RULE subscript_steps_no_invoke]),
    IF_CASES_TAC])
QED

Triviality binary_arithmetic_no_invoke:
  ^operand_no_invoke Q (compile_binop bop x y ty bx ey)
Proof
  BETA_TAC >> Cases_on `bop` >> simp[compile_binop_def] >>
  TRY (qmatch_goalsub_abbrev_tac `compile_safe_pow _ _ _ bx ey` >>
       Cases_on `bx` >> Cases_on `ey`) >>
  simp[compile_safe_add_def, compile_safe_sub_def, compile_safe_mul_def,
    compile_safe_div_def, compile_safe_mod_def, compile_safe_decimal_div_def,
    compile_safe_pow_def, compile_mul_overflow_check_def, compile_compare_def,
    wrap_truncate_def, clamp_and_return_def, compile_clamp_def,
    builtinSimpleTheory.compile_select_def, LET_THM] >>
  rpt (FIRST [
    CHANGED_TAC (invoke_free_steps_tac []),
    IF_CASES_TAC,
    (fn g => if can (find_term (same_const ``type_bounds``) o snd) g
             then (pairarg_tac >> simp[]) g else NO_TAC g)])
QED

Triviality membership_folds_no_invoke:
  (!xs needle. ^(inst [alpha |-> ``:operand list``] contained_invokes_guarded) func Q
    (emit_membership_eqs needle xs)) /\
  (!xs res. ^operand_no_invoke Q (fold_membership_or res xs)) /\
  (!xs res. ^operand_no_invoke Q (fold_membership_and res xs))
Proof
  BETA_TAC >> rpt conj_tac >> Induct >>
  simp[emit_membership_eqs_def, fold_membership_or_def, fold_membership_and_def,
    added_insts_return_every] >>
  rpt gen_tac >> invoke_contained_steps_tac_guarded [] >> invoke_free_steps_tac [] >> Cases_on `raw_code` >> fs[]
QED

Triviality array_membership_loop_no_invoke:
  (!addr. ^operand_no_invoke Q (loader addr)) ==>
  ^operand_no_invoke Q
    (compile_array_membership_loop needle arr len elem_sz base_off loader bound isin)
Proof
  BETA_TAC >> strip_tac >> Cases_on `bound` >>
  simp[compile_array_membership_loop_def, LET_THM] >>
  rpt (FIRST [CHANGED_TAC (invoke_free_steps_tac [added_insts_fresh_var_every]), IF_CASES_TAC])
QED

Triviality builtin_membership_no_invoke:
  (!xs v. ^contained_operand_invokes_guarded func Q (compile_list_membership_in v xs)) /\
  (!xs v. ^contained_operand_invokes_guarded func Q (compile_list_membership_notin v xs)) /\
  (!ce v vv ty isin. ^operand_no_invoke Q (compile_var_array_membership ce v vv ty isin))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac
  >- (simp[compile_list_membership_in_def] >>
      rpt (FIRST [CHANGED_TAC (invoke_contained_steps_tac_guarded [BETA_RULE membership_folds_no_invoke]),
        CASE_TAC, CHANGED_TAC (simp[added_insts_return_every, BETA_RULE membership_folds_no_invoke])]) >>
      Cases_on `raw_code` >> fs[FORALL_AND_THM] >>
      metis_tac[BETA_RULE membership_folds_no_invoke])
  >- (simp[compile_list_membership_notin_def] >>
      rpt (FIRST [CHANGED_TAC (invoke_contained_steps_tac_guarded [BETA_RULE membership_folds_no_invoke]),
        CASE_TAC, CHANGED_TAC (simp[added_insts_return_every, BETA_RULE membership_folds_no_invoke])]) >>
      Cases_on `raw_code` >> fs[FORALL_AND_THM] >>
      metis_tac[BETA_RULE membership_folds_no_invoke]) >>
  simp[compile_var_array_membership_def, LET_THM] >>
  Cases_on `ty` >> simp[] >>
  invoke_free_steps_tac
    [BETA_RULE subscript_steps_no_invoke, BETA_RULE array_membership_loop_no_invoke] >>
  rename1 `case bound of Fixed _ => F | Dynamic _ => T` >>
  Cases_on `bound` >> simp[added_insts_return_every, BETA_RULE subscript_steps_no_invoke]
QED

val builtin_callback_operand = ``\args e.
  MEM e args \/
  (?ann et bd es. MEM (Builtin ann (MakeArray et bd) es) args /\ MEM e es) \/
  (?src. MEM src args /\ is_extcode src /\ e = extcode_addr_expr src) \/
  (?d k src. MEM src args /\ MEM e (bool_chain_operands d k src))``;

Triviality index_uncurry_sequence:
  UNCURRY k (UNCURRY m r) = UNCURRY (\v st. UNCURRY k (m v st)) r
Proof
  Cases_on `r` >> simp[]
QED

fun builtin_contained_step thms =
  FIRST [gen_tac, invoke_uncurry_tac_guarded, invoke_uncurry_tac,
    invoke_uncurry_using (contained_guard `T` added_insts_contained_uncurry_guarded),
    CHANGED_TAC (simp ([ci_mono_refl, added_insts_empty, added_insts_fresh_var_every,
      added_insts_fresh_label_every, added_insts_new_block_every, fixed_emit_no_invoke,
      ci_mono_unwrap_value, staging_steps_no_invoke, no_invoke_steps_imply_contained,
      expression_result_states] @ thms)),
    IF_CASES_TAC];

fun builtin_contained_tac thms = rpt (builtin_contained_step thms);

val contained_literal_vv =
  SIMP_RULE (srw_ss()) [compile_expr_body_def, expr_type_def]
    (cj 1 (BETA_RULE contained_literal_and_name_invokes_guarded));

val builtin_dispatch_steps =
  [BETA_RULE builtin_fixed_operands_no_invoke, BETA_RULE builtin_buffer_and_hash_no_invoke,
   BETA_RULE binary_arithmetic_no_invoke, added_insts_return_every] @
  List.concat (map (fn th => [contained_guard `T` th, contained_guard `F` th])
    [contained_literal_vv, BETA_RULE builtin_membership_no_invoke,
     BETA_RULE type_builtin_buffer_steps]);

fun split_compiler_result_case (asl,g) =
  let
    val result = find_term (fn tm =>
      case total dest_comb tm of
        SOME (opn,arg) => same_const opn ``SND`` andalso can TypeBase.dest_case arg
      | NONE => false) g
    val (_,scrut,_) = TypeBase.dest_case (rand result)
  in
    (FULL_STRUCT_CASES_TAC (ISPEC scrut (TypeBase.nchotomy_of (type_of scrut))) >> fs[]) (asl,g)
  end;

Triviality contained_builtin_dispatch_invokes_guarded_with_operands:
  (!e ety. all_operands \/ ^builtin_callback_operand args e ==>
      ^contained_value_invokes_guarded func Q (cfn ce ety e)) /\
  (all_operands \/ builtin_arity bi <= LENGTH args) ==>
  ^contained_value_invokes_guarded func Q (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN assume_tac) >>
  `!e ety. all_operands \/ ^builtin_callback_operand args e ==>
      ^contained_operand_invokes_guarded func Q (lower_value cfn ce ety e)` by
    (BETA_TAC >> rpt gen_tac >> disch_tac >> irule contained_lower_value_invokes_guarded >>
     first_x_assum match_mp_tac >> first_assum ACCEPT_TAC) >>
  `!v e. all_operands \/ MEM e args ==>
      ^contained_operand_invokes_guarded func Q (compile_acc cfn ce e v)` by
    (BETA_TAC >> rpt gen_tac >> disch_tac >> irule (BETA_RULE contained_acc_invokes_guarded) >>
     first_x_assum match_mp_tac >> Cases_on `all_operands` >> fs[]) >>
  `!es ann et bd. all_operands \/ MEM (Builtin ann (MakeArray et bd) es) args ==>
      ^(inst [alpha |-> ``:operand list``] contained_invokes_guarded) func Q
        (compile_multi_exprs cfn ce es)` by
    (BETA_TAC >> rpt gen_tac >> disch_tac >> irule contained_multi_exprs_invokes_guarded >>
     rpt gen_tac >> disch_tac >> first_x_assum match_mp_tac >>
     Cases_on `all_operands` >> fs[] >> metis_tac[]) >>
  `!d k src result exit. all_operands \/ MEM src args ==>
      ^(inst [alpha |-> ``:unit``] contained_invokes_guarded) func Q
        (compile_bool_chain_ops cfn ce d result exit (bool_chain_operands d k src))` by
    (BETA_TAC >> rpt gen_tac >> disch_tac >> irule (BETA_RULE contained_bool_chain_invokes_guarded) >>
     gen_tac >> disch_tac >> first_x_assum match_mp_tac >> metis_tac[]) >>
  `^contained_collection_callbacks_guarded func Q cfn ce args` by
    (BETA_TAC >> gen_tac >> disch_tac >> first_x_assum match_mp_tac >> Cases_on `all_operands` >> fs[]) >>
  `!dst infos off. ^(inst [alpha |-> ``:unit``] contained_invokes_guarded) func Q
      (compile_concat cfn ce args dst infos off)` by
    (rpt gen_tac >> BETA_TAC >> match_mp_tac (BETA_RULE contained_concat_invokes_guarded) >> rule_assum_tac BETA_RULE >> first_assum ACCEPT_TAC) >>
  `!dst tys off. ^contained_operand_invokes_guarded func Q (compile_make_tuple cfn ce args tys dst off)` by
    (rpt gen_tac >> BETA_TAC >> match_mp_tac (BETA_RULE contained_make_tuple_invokes_guarded) >> rule_assum_tac BETA_RULE >> first_assum ACCEPT_TAC) >>
  `!dst et sz lw. ^contained_operand_invokes_guarded func Q (compile_make_array cfn ce args et sz lw dst)` by
    (rpt gen_tac >> BETA_TAC >> match_mp_tac (BETA_RULE contained_make_array_invokes_guarded) >> rule_assum_tac BETA_RULE >> first_assum ACCEPT_TAC) >>
  rule_assum_tac BETA_RULE >>
  strip_assume_tac (BETA_RULE contained_scalar_builtin_steps_guarded) >>
  Cases_on `all_operands` >> Cases_on `raw_code` >> fs[] >> Cases_on `bi` >>
  TRY (qpat_x_assum `builtin_arity _ <= LENGTH args`
    (assume_tac o SIMP_RULE (srw_ss()) [loweringShapePropsTheory.builtin_arity_def])) >>
  TRY (`MEM (HD args) args` by (Cases_on `args` >> fs[] >> NO_TAC)) >>
  TRY (`MEM (EL 1 args) args` by (irule EL_MEM >> decide_tac)) >>
  TRY (`MEM (EL 2 args) args` by (irule EL_MEM >> decide_tac)) >>
  TRY (`MEM (EL 3 args) args` by (irule EL_MEM >> decide_tac)) >>
  `HD (TL (args:expr list)) = EL 1 args` by (PURE_REWRITE_TAC [arithmeticTheory.ONE, EL] >> REFL_TAC) >>
  simp[compile_builtin_dispatch_body_def, LET_THM, expression_result_states] >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  builtin_contained_tac builtin_dispatch_steps >>
  TRY split_compiler_result_case >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  builtin_contained_tac builtin_dispatch_steps >>
  TRY split_compiler_result_case >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  builtin_contained_tac builtin_dispatch_steps >>
  TRY split_compiler_result_case >>
  TRY (builtin_contained_step builtin_dispatch_steps) >>
  builtin_contained_tac builtin_dispatch_steps >>
  TRY (qmatch_goalsub_abbrev_tac `bytestring_literal_hash (HD args)` >>
    Cases_on `bytestring_literal_hash (HD args)` >>
    Cases_on `bytestring_literal_hash (EL 1 args)` >>
    simp[index_uncurry_sequence, fixed_emit_no_invoke, expression_result_states] >>
    builtin_contained_tac (compile_bytestring_hash_def :: builtin_dispatch_steps) >>
    invoke_contained_steps_tac [compile_bytestring_hash_def] >>
    invoke_free_steps_tac [compile_bytestring_hash_def]) >>
  simp[BETA_RULE type_builtin_buffer_steps] >>
  rpt (FIRST [
    CHANGED_TAC (simp[BETA_RULE type_builtin_buffer_steps]),
    CHANGED_TAC (builtin_contained_tac builtin_dispatch_steps),
    (fn g => if can (find_term (fn tm => type_of tm = ``:operand # operand`` andalso is_var tm) o snd) g
             then (rename1 `SND (_ (parts:operand # operand) st)` >>
                   PairCases_on `parts` >> simp[]) g else NO_TAC g)]) >>
  TRY (qmatch_goalsub_abbrev_tac `SND (compile_multi_exprs cfn ce _ _)` >>
    qpat_x_assum `!es ann et bd. MEM (Builtin ann (MakeArray et bd) es) args ==> _` irule >>
    goal_assum (drule_at Any)) >>
  qmatch_goalsub_abbrev_tac `SND (lower_value _ _ _ (extcode_addr_expr (HD args)) _)` >>
  first_x_assum match_mp_tac >>
  disj2_tac >> disj2_tac >> disj1_tac >> qexists_tac `HD args` >> simp[]
QED

val contained_builtin_dispatch_invokes_guarded =
  Q.INST [`all_operands` |-> `raw_code`] contained_builtin_dispatch_invokes_guarded_with_operands;

val contained_builtin_dispatch_invokes =
  contained_guard `F` contained_builtin_dispatch_invokes_guarded;

Triviality invalid_expr_no_invoke_guarded:
  ^contained_value_invokes_guarded func Q (invalid_expr_call ty)
Proof
  BETA_TAC >> simp[invalid_expr_call_def, LET_THM] >>
  invoke_uncurry_tac_guarded >> simp[fixed_emit_no_invoke, ci_mono_refl, added_insts_empty]
QED

val invalid_expr_no_invoke = contained_guard `F` invalid_expr_no_invoke_guarded;

Triviality builtin_callback_operand_supported:
  ^builtin_callback_operand args e /\ ~supported_exprs_exists R args ==>
  ~supported_expr_exists R e
Proof
  simp[supported_exprs_exists_every, EXISTS_MEM] >> strip_tac
  >- metis_tac[]
  >- (qpat_x_assum `!x. ~MEM x args \/ _`
        (qspec_then `Builtin ann (MakeArray et bd) es` mp_tac) >>
      simp[supported_expr_exists_def, supported_exprs_exists_every, EXISTS_MEM] >>
      metis_tac[])
  >- (fs[is_extcode_characterization] >> gvs[extcode_addr_expr_def] >>
      qpat_x_assum `!x. ~MEM x args \/ _`
        (qspec_then `Builtin ann (Acc Code) [addr]` mp_tac) >>
      simp[supported_expr_exists_def]) >>
  mp_tac (Q.INST [`p` |-> `R`, `e` |-> `src`, `d` |-> `d`, `k` |-> `k`]
    bool_chain_operands_supported) >>
  impl_tac >- metis_tac[] >>
  simp[EVERY_MEM] >> disch_then (qspec_then `e` mp_tac) >> simp[]
QED

Triviality contained_expr_child:
  (!env aty e. E env /\ ~supported_expr_exists R e /\
     expr_size e + cenv_defaults_size env < bound ==>
     ^contained_value_invokes func Q (compile_expr env aty e)) /\
  E ce /\ ~supported_expr_exists R child ==>
  ^contained_value_invokes func Q
     (expr_child_callback bound compile_expr ce ty child)
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `expr_size child + cenv_defaults_size ce < bound` >>
  simp[expr_child_callback_def,
       SIMP_RULE std_ss [FORALL_AND_THM] (BETA_RULE invalid_expr_no_invoke)] >>
  rpt strip_tac >>
  match_mp_tac (cj 2 (BETA_RULE invalid_expr_no_invoke)) >>
  first_assum ACCEPT_TAC
QED

Triviality contained_expr_body_builtin_guarded:
  ^contained_value_invokes_guarded func Q (bfn ce ann ty bi args) ==>
  ^contained_value_invokes_guarded func Q
    (compile_expr_body cfn bfn tfn ce ty (Builtin ann bi args))
Proof
  strip_tac >>
  Cases_on `?at a bt b mt m. bi = AddMod /\ args = [Name at a; Name bt b; Name mt m]`
  >- (gvs[compile_expr_body_def, expr_type_def] >>
      MATCH_ACCEPT_TAC (cj 1 (BETA_RULE contained_named_modular_invokes_guarded))) >>
  Cases_on `?at a bt b mt m. bi = MulMod /\ args = [Name at a; Name bt b; Name mt m]`
  >- (gvs[compile_expr_body_def, expr_type_def] >>
      MATCH_ACCEPT_TAC (cj 2 (BETA_RULE contained_named_modular_invokes_guarded))) >>
  Cases_on `?at a bt b. bi = PowMod256 /\ args = [Name at a; Name bt b]`
  >- (gvs[compile_expr_body_def, expr_type_def] >>
      MATCH_ACCEPT_TAC (cj 3 (BETA_RULE contained_named_modular_invokes_guarded))) >>
  drule_all compile_expr_body_builtin_default >>
  disch_then (fn th => PURE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC
QED

Triviality contained_expr_body_noncall_guarded:
  (!e aty. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (cfn ce aty e)) /\
  (!ann bi args. ~supported_expr_exists R (Builtin ann bi args) ==>
    ^contained_value_invokes_guarded func Q (bfn ce ann ty bi args)) /\
  (!ann tb rt args. ~supported_expr_exists R (TypeBuiltin ann tb rt args) ==>
    ^contained_value_invokes_guarded func Q (tfn ce ann ty tb rt args)) /\
  (!ann target args d. e <> Call ann target args d) /\
  ~supported_expr_exists R e ==>
  ^contained_value_invokes_guarded func Q (compile_expr_body cfn bfn tfn ce ty e)
Proof
  strip_tac >> Cases_on `e` >> gvs[] >>
  all_tac
  >~ [`compile_expr_body _ _ _ _ _ (Name _ _)`] >-
    (PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def, expr_type_def, LET_THM] >> BETA_TAC >>
     MATCH_ACCEPT_TAC (cj 2 (BETA_RULE contained_literal_and_name_invokes_guarded)))
  >~ [`compile_expr_body _ _ _ _ _ (Literal _ _)`] >-
    (PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def, expr_type_def, LET_THM] >> BETA_TAC >>
     MATCH_ACCEPT_TAC (cj 1 (BETA_RULE contained_literal_and_name_invokes_guarded)))
  >~ [`compile_expr_body _ _ _ _ _ (TopLevelName _ _)`] >-
    MATCH_ACCEPT_TAC (cj 1 (BETA_RULE contained_plain_expr_invokes_guarded))
  >~ [`compile_expr_body _ _ _ _ _ (FlagMember _ _ _)`] >-
    MATCH_ACCEPT_TAC (cj 2 (BETA_RULE contained_plain_expr_invokes_guarded))
  >~ [`compile_expr_body _ _ _ _ _ (IfExp _ _ _ _)`] >-
    (match_mp_tac (BETA_RULE contained_ifexp_invokes_guarded) >>
     fs[supported_expr_exists_def] >> metis_tac[])
  >~ [`compile_expr_body _ _ _ _ _ (StructLit _ _ _)`] >-
    (match_mp_tac (BETA_RULE contained_struct_literal_invokes_guarded) >>
     fs[supported_expr_exists_def, supported_fields_exists_every, EXISTS_MEM] >>
     metis_tac[pairTheory.SND])
  >~ [`compile_expr_body _ _ _ _ _ (Builtin _ _ _)`] >-
    (match_mp_tac (BETA_RULE contained_expr_body_builtin_guarded) >> metis_tac[])
  >~ [`compile_expr_body _ _ _ _ _ (Pop _ _)`] >-
    (irule (BETA_RULE contained_pop_invokes_guarded) >> qexists_tac `R` >>
     fs[supported_expr_exists_def] >> metis_tac[]) >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def, expr_type_def, LET_THM] >> BETA_TAC >>
  simp[vyperASTTheory.expr_case_def]
  >~ [`compile_subscript`] >-
    (match_mp_tac (BETA_RULE contained_subscript_invokes_guarded) >>
     fs[supported_expr_exists_def] >> metis_tac[])
  >~ [`compile_attribute`] >-
    (match_mp_tac (BETA_RULE contained_attribute_invokes_guarded) >>
     fs[supported_expr_exists_def] >> metis_tac[]) >>
  metis_tac[]
QED

val contained_expr_body_noncall = contained_guard `F` contained_expr_body_noncall_guarded;

val index_direct_calls = ``\E R func Q.
  !ce ty target es dflt ann id (ret_ty:type) start result stop inst.
    E ce /\ ~R (Call ty target es dflt) /\ target = IntCall ann id /\
    compile_call compile_expr ce ty ret_ty target es dflt start = (result,stop) /\
    fn_has_code start stop func /\
    ^direct_invoke_cut ce id es start stop func inst ==> Q inst``;

Triviality contained_expr_invokes_mutual:
  ^index_direct_calls E R func Q /\
  (!ce. E ce ==>
    (((!key. E (cenv_without_defaults ce key)) /\
      EVERY (\row. ~supported_exprs_exists R (SND row)) ce.ce_func_defaults) \/
     (!ty ann id es dflt e. ~R (Call ty (IntCall ann id) es dflt) /\
        MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es)) ==>
        ^contained_value_invokes func Q
          (compile_expr (cenv_without_defaults ce (nsid_to_string id)) (expr_type e) e)))) /\
  (!e. expr_short_builtin_root e ==> R e) ==>
  ((!ce ty e st. E ce /\ ~supported_expr_exists R e ==>
      ci_mono st (SND (compile_expr ce ty e st)) /\
      (fn_has_code st (SND (compile_expr ce ty e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st (SND (compile_expr ce ty e st))))) /\
   (!ce rt ty bi args st.
      E ce /\ builtin_arity bi <= LENGTH args /\ ~supported_exprs_exists R args ==>
      ci_mono st (SND (compile_builtin_dispatch ce rt ty bi args st)) /\
      (fn_has_code st (SND (compile_builtin_dispatch ce rt ty bi args st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_builtin_dispatch ce rt ty bi args st))))) /\
   (!ce vt ty tb rt args st.
      E ce /\ type_builtin_arity tb <= LENGTH args /\ ~supported_exprs_exists R args ==>
      ci_mono st (SND (compile_type_builtin_dispatch ce vt ty tb rt args st)) /\
      (fn_has_code st (SND (compile_type_builtin_dispatch ce vt ty tb rt args st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_type_builtin_dispatch ce vt ty tb rt args st))))))
Proof
  strip_tac >> ho_match_mp_tac compile_expr_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- (Cases_on `?ann target es dflt. e = Call ann target es dflt`
      >- (gvs[] >>
          match_mp_tac (SPEC_ALL (BETA_RULE contained_call_from_smaller_exprs)) >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
          >- (rpt gen_tac >> strip_tac >>
              qpat_x_assum `!e env ty st. _ ==> _ ==> ci_mono _ (SND (compile_expr _ _ _ _)) /\ _`
                (qspecl_then [`child`,`env`,`aty`] mp_tac) >>
              impl_tac
              >- (qpat_x_assum `expr_size child + _ < _` mp_tac >>
                  simp[expr_size_def] >> decide_tac) >>
              simp[])
          >- (qpat_x_assum `!ce. E ce ==> _` (qspec_then `ce` mp_tac) >> simp[] >>
              strip_tac >- simp[] >> disj2_tac >>
              qx_genl_tac [`abstract`,`qualified`,`default_expr`] >> strip_tac >>
              qpat_x_assum `!ty ann id es dflt e. ~R (Call ty (IntCall ann id) es dflt) /\ _ ==> _`
                (qspecl_then [`ann`,`abstract`,`qualified`,`es`,`dflt`,`default_expr`] mp_tac) >>
              fs[supported_expr_exists_def]) >>
          map_every qx_gen_tac [`abstract`,`id`,`start`,`result`,`stop`,`inst`] >>
          disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
          qpat_x_assum `target = IntCall abstract id` SUBST_ALL_TAC >>
          first_x_assum match_mp_tac >>
          qexistsl_tac [`ce`,`ann`,`es`,`dflt`,`abstract`,`id`,`ty`,`start`,`result`,`stop`] >>
          fs[supported_expr_exists_def] >>
          qexistsl_tac [`after_return`,`after_supplied`,`before_invoke`,`after_invoke`,
                        `prefix`,`supplied_ops`,`default_ops`] >>
          simp[]) >>
      `compile_expr ce ty e st =
         compile_expr_body
           (expr_child_callback (expr_size e + cenv_defaults_size ce) compile_expr)
           (builtin_child_callback (expr_size e + cenv_defaults_size ce) compile_builtin_dispatch)
           (type_child_callback (expr_size e + cenv_defaults_size ce) compile_type_builtin_dispatch)
           ce ty e st` by
         (simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
      pop_assum SUBST1_TAC >>
      irule (BETA_RULE (Q.INST [`R` |-> `R`] contained_expr_body_noncall)) >>
      simp[Excl "expr_child_callback_def", Excl "builtin_child_callback_def",
           Excl "type_child_callback_def"] >>
      rpt conj_tac
      >- (qpat_x_assum `~?ann target es dflt. _` mp_tac >> simp[]) >>
      qexists_tac `R` >>
      simp[Excl "expr_child_callback_def", Excl "builtin_child_callback_def",
           Excl "type_child_callback_def"] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >> match_mp_tac (BETA_RULE (Q.INST [`E` |-> `E`,`R` |-> `R`] contained_expr_child)) >>
          simp[] >> metis_tac[])
      >- (rpt gen_tac >> strip_tac >>
          `builtin_arity bi <= LENGTH args` by
            (qpat_x_assum `!x. expr_short_builtin_root x ==> R x`
               (qspec_then `Builtin ann bi args` mp_tac) >>
             fs[expr_short_builtin_root_def, supported_expr_exists_def]) >>
          simp[builtin_child_callback_def, expr_size_def] >>
          gen_tac >>
          qpat_x_assum `!es env rty aty op st. _ ==> _ ==> ci_mono _ (SND (compile_builtin_dispatch _ _ _ _ _ _)) /\ _`
            (qspecl_then [`args`,`ce`,`ann`,`ty`,`bi`,`st`] mp_tac) >>
          fs[supported_expr_exists_def, expr_size_def] >>
          Cases_on `list_size expr_size args < expr_size e` >> simp[] >>
          mp_tac (Q.INST [`ty` |-> `ann`,`func` |-> `func`,`Q` |-> `Q`]
            (BETA_RULE invalid_expr_no_invoke)) >> simp[])
      >> rpt gen_tac >> strip_tac >>
      `type_builtin_arity tb <= LENGTH args` by
        (qpat_x_assum `!x. expr_short_builtin_root x ==> R x`
           (qspec_then `TypeBuiltin ann tb rt args` mp_tac) >>
         fs[expr_short_builtin_root_def, supported_expr_exists_def]) >>
      simp[type_child_callback_def, expr_size_def] >>
      gen_tac >>
      qpat_x_assum `!es env vty aty op rty st. _ ==> _ ==> ci_mono _ (SND (compile_type_builtin_dispatch _ _ _ _ _ _ _)) /\ _`
        (qspecl_then [`args`,`ce`,`ann`,`ty`,`tb`,`rt`,`st`] mp_tac) >>
      fs[supported_expr_exists_def, expr_size_def] >>
          Cases_on `list_size expr_size args < expr_size e` >> simp[] >>
          mp_tac (Q.INST [`ty` |-> `ann`,`func` |-> `func`,`Q` |-> `Q`]
            (BETA_RULE invalid_expr_no_invoke)) >> simp[])
  >- (`compile_builtin_dispatch ce rt ty bi args st =
         compile_builtin_dispatch_body
           (expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr)
           ce rt ty bi args st` by
          (simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
      pop_assum SUBST1_TAC >>
      match_mp_tac (BETA_RULE contained_builtin_dispatch_invokes) >>
      simp[Excl "expr_child_callback_def"] >> rpt gen_tac >> disch_tac >>
      irule (BETA_RULE contained_expr_child) >> qexistsl_tac [`E`,`R`] >>
      simp[] >>
      irule builtin_callback_operand_supported >> qexists_tac `args` >> simp[])
  >> `compile_type_builtin_dispatch ce vt ty tb rt args st =
        compile_type_builtin_dispatch_body
          (expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr)
          ce vt ty tb rt args st` by
       (simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  pop_assum SUBST1_TAC >>
  match_mp_tac (BETA_RULE contained_type_builtin_invokes) >>
  simp[Excl "expr_child_callback_def"] >> rpt gen_tac >> disch_tac >>
  irule (BETA_RULE contained_expr_child) >> qexistsl_tac [`E`,`R`] >>
  simp[] >>
  fs[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[]
QED

val contained_unit_invokes = inst [alpha |-> ``:unit``] contained_invokes;
val contained_env_invokes = inst [alpha |-> ``:compile_env``] contained_invokes;

Triviality added_insts_comp_get_every:
  ci_mono st (SND (comp_get st)) /\ EVERY P (added_insts st (SND (comp_get st)))
Proof
  simp[comp_get_def, ci_mono_refl, added_insts_empty]
QED

val contained_unit_invokes_guarded = inst [alpha |-> ``:unit``] contained_invokes_guarded;
val contained_env_invokes_guarded = inst [alpha |-> ``:compile_env``] contained_invokes_guarded;

fun invokes_of_contained th = DISCH_ALL (cj 2 (UNDISCH (SPEC_ALL th)));

fun stmt_contained_steps_tac thms =
  rpt (FIRST [
    CHANGED_TAC (invoke_contained_steps_tac_guarded thms),
    ho_match_mp_tac (invokes_of_contained added_insts_contained_bind_guarded) >> conj_tac,
    ho_match_mp_tac (invokes_of_contained added_insts_contained_ignore_guarded) >> conj_tac,
    (Cases_on `raw_code` >> fs[FORALL_AND_THM] >> NO_TAC)]);

Triviality contained_local_invokes_guarded:
  (!ce name ty. ^contained_env_invokes_guarded func Q (declare_local ce name ty)) /\
  (!ce name. ^contained_unit_invokes_guarded func Q (emit_local_alloca ce name)) /\
  (!lbl. ^contained_unit_invokes_guarded func Q (emit_jmp_if_not_terminated lbl))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac
  >- (simp[declare_local_def, LET_THM] >> IF_CASES_TAC >>
      simp[added_insts_return_every] >>
      stmt_contained_steps_tac [added_insts_fresh_var_every])
  >- (simp[emit_local_alloca_def, added_insts_return_every, fixed_emit_no_invoke] >>
      rpt BasicProvers.TOP_CASE_TAC >>
      simp[added_insts_return_every, fixed_emit_no_invoke]) >>
  simp[emit_jmp_if_not_terminated_def, added_insts_return_every, fixed_emit_no_invoke] >>
  stmt_contained_steps_tac [added_insts_comp_get_every] >>
  rename1 `block_is_terminated current` >> Cases_on `block_is_terminated current` >>
  simp[added_insts_return_every, fixed_emit_no_invoke]
QED

Triviality declaration_env_invokes_guarded:
  (!ce name ty st. E ce ==>
     E (FST (declare_local ce name ty st))) /\
  E ce /\ (!inner. E inner ==> ^contained_unit_invokes_guarded func Q (k inner)) ==>
  ^contained_unit_invokes_guarded func Q (comp_bind (declare_stmt_local ce stmt) k)
Proof
  BETA_TAC >> strip_tac >> Cases_on `stmt` >>
  simp[declare_stmt_local_def, fragFuelTheory.comp_bind_return] >>
  TRY (first_x_assum match_mp_tac >> first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (qpat_assum `!inner. E inner ==> _` (qspec_then `ce` mp_tac) >>
       Cases_on `raw_code` >> simp[] >> NO_TAC) >>
  qx_gen_tac `st` >>
  Cases_on `declare_local ce s t st` >>
  rename1 `declare_local ce name ty st = (inner,declared)` >>
  `E inner` by
    (first_x_assum (qspecl_then [`ce`,`name`,`ty`,`st`] mp_tac) >> simp[]) >>
  `ci_mono st declared /\ (raw_code \/ fn_has_code st declared func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st declared))` by
    (mp_tac (Q.INST [`func` |-> `func`,`Q` |-> `Q`]
       (cj 1 (BETA_RULE contained_local_invokes_guarded))) >>
     disch_then (qspecl_then [`ce`,`name`,`ty`,`st`] mp_tac) >> Cases_on `raw_code` >> simp[]) >>
  Cases_on `k inner declared` >> rename1 `k inner declared = (u,finished)` >>
  `ci_mono declared finished /\ (raw_code \/ fn_has_code declared finished func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts declared finished))` by
    (first_x_assum (qspec_then `inner` mp_tac) >> simp[] >>
     disch_then (qspec_then `declared` mp_tac) >> Cases_on `raw_code` >> simp[]) >>
  simp[comp_bind_def] >>
  irule added_insts_contained_join_guarded >> qexists_tac `declared` >> Cases_on `raw_code` >> fs[]
QED

Triviality statement_fixed_steps_invokes_guarded:
  (!bop a b ty lo hi. ^contained_operand_invokes_guarded func Q (compile_binop bop a b ty lo hi)) /\
  (!ctor imm loc dst v. ^contained_unit_invokes_guarded func Q (compile_ptr_store ctor imm loc dst v)) /\
  (!imm dst v loc. ^contained_unit_invokes_guarded func Q (compile_store_at_loc imm dst v loc)) /\
  (!a b n bound signed. ^contained_unit_invokes_guarded func Q (compile_range_bound_checks a b n bound signed)) /\
  (!ce src dst n loc slots dt et. ^contained_unit_invokes_guarded func Q
     (compile_iter_elem_copy ce src dst n loc slots dt et)) /\
  (!cenv. ^contained_unit_invokes_guarded func Q (compile_return_unlock cenv)) /\
  (!cenv msg ty n. ^contained_unit_invokes_guarded func Q (compile_revert_with_reason cenv msg ty n))
Proof
  BETA_TAC >>
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  `!c i l v. symbolic_frame ^code_prefix_frame (compile_ptr_load c i l v)` by
    simp[symbolic_frame_ptr_load, symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  `!c i l dst v. symbolic_frame ^code_prefix_frame (compile_ptr_store c i l dst v)` by
    simp[symbolic_frame_ptr_store, symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  `!v b n l. symbolic_frame ^code_prefix_frame (compile_slot_to_memory v b n l)` by
    (rpt gen_tac >> irule symbolic_frame_slot_to_memory >> rpt gen_tac >>
     irule symbolic_frame_word_copy >> rpt gen_tac >> irule symbolic_frame_word_copy_base >>
     fs[compile_state_component_equality, symbolic_frame_emit_op,
        symbolic_frame_emit_void, symbolic_frame_emit_inst, symbolic_frame_fresh_label]) >>
  `(!n. symbolic_frame ^code_prefix_frame (compile_alloc_buffer n)) /\
   (!ce v. symbolic_frame ^code_prefix_frame (unwrap_value ce v)) /\
   (!c i l v. symbolic_frame ^code_prefix_frame (compile_ptr_load c i l v)) /\
   (!v b n l. symbolic_frame ^code_prefix_frame (compile_slot_to_memory v b n l)) /\
   (!ctor i a b n k. symbolic_frame ^code_prefix_frame (compile_imm_copy_to_memory ctor i a b n k)) /\
   (!a b n. symbolic_frame ^code_prefix_frame (compile_copy_memory a b n)) /\
   (!c v b t s. symbolic_frame ^code_prefix_frame (compile_store_memory c v b t s)) /\
   (!k t v. symbolic_frame ^code_prefix_frame (compile_nonreentrant_unlock k t v))` by
    fs[compile_state_component_equality, symbolic_frame_alloc_buffer, symbolic_frame_unwrap_value, symbolic_frame_slot_to_memory,
         symbolic_frame_word_copy, symbolic_frame_word_copy_base, symbolic_frame_ptr_store,
         symbolic_frame_ptr_load, symbolic_frame_imm_copy, symbolic_frame_copy_memory,
         symbolic_frame_store_memory, symbolic_frame_nonreentrant_unlock,
         symbolic_frame_emit_void, symbolic_frame_emit_inst, symbolic_frame_emit_op] >>
  rpt conj_tac >> rpt gen_tac >> conj_tac
  >~ [`ci_mono _ (SND (compile_binop _ _ _ _ _ _ _))`] >-
    simp[ci_mono_compile_expr_sa]
  >~ [`ci_mono _ (SND (compile_ptr_store _ _ _ _ _ _))`] >-
    simp[ci_mono_compile_ptr_store]
  >~ [`ci_mono _ (SND (compile_return_unlock _ _))`] >-
    simp[ci_mono_compile_return_unlock]
  >> TRY (simp[ci_mono_stmt_helpers] >> NO_TAC) >>
  disch_tac >> irule opcode_preservation_invoke_suffix >>
  fs([compile_state_component_equality, symbolic_frame_binop, symbolic_frame_select, symbolic_frame_ptr_store, symbolic_frame_store_at_loc,
        symbolic_frame_range_bound_checks, symbolic_frame_iter_elem_copy,
        symbolic_frame_return_unlock, symbolic_frame_revert_with_reason,
        symbolic_frame_imm_store, symbolic_frame_emit_inst,
        symbolic_frame_emit_void, symbolic_frame_emit_op] @
       map no_invoke_opcode_rule
         [opcode_every_binop, opcode_every_ptr_store, opcode_every_store_at_loc,
          opcode_every_range_bound_checks, opcode_every_iter_elem_copy,
          opcode_every_return_unlock, opcode_every_revert_with_reason])
QED

Triviality bytelike_literal_no_invoke:
  ci_mono st (SND (compile_bytelike_literal bs n st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
    (added_insts st (SND (compile_bytelike_literal bs n st)))
Proof
  conj_tac >- simp[ci_mono_compile_bytelike_literal] >>
  irule opcode_preservation_invoke_suffix >>
  strip_assume_tac code_prefix_frame_primitives >>
  simp([symbolic_frame_bytelike_literal, symbolic_frame_store_byte_chunks,
        symbolic_frame_alloc_buffer, symbolic_frame_emit_op, symbolic_frame_emit_void] @
       map no_invoke_opcode_rule [outcomes_free_bytelike_literal])
QED

Triviality contained_reason_message_invokes_guarded:
  ^contained_value_invokes_guarded func Q (compile_expr ce (expr_type e) e) ==>
  ^contained_value_invokes_guarded func Q (compile_reason_message ce e)
Proof
  BETA_TAC >> strip_tac >> Cases_on `e` >>
  simp[compile_reason_message_def] >> TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM] >> NO_TAC) >>
  rename1 `compile_reason_message ce (Literal ty lit)` >>
  Cases_on `ty` >> simp[compile_reason_message_def] >>
  TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM, compile_reason_message_def, expr_type_def] >> NO_TAC) >>
  rename1 `compile_reason_message ce (Literal (BaseT bt) lit)` >>
  Cases_on `bt` >> Cases_on `lit` >> simp[compile_reason_message_def] >>
  TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM, expr_type_def] >> NO_TAC) >>
  stmt_contained_steps_tac [bytelike_literal_no_invoke]
QED

Triviality contained_assert_raise_small_guarded:
  (!e ty. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (compile_expr ce ty e)) ==>
  ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty Pass) /\
  (!e. ~supported_expr_exists R e ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Expr e))) /\
  (!e. ~supported_expr_exists R e ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Assert e AssertBare))) /\
  (!e. ~supported_expr_exists R e ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Assert e AssertUnreachable))) /\
  ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Raise RaiseBare)) /\
  (^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty Break) /\
   ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty Continue))
Proof
  BETA_TAC >> strip_tac >>
  `!e ty. ~supported_expr_exists R e ==>
    ^contained_operand_invokes_guarded func Q (lower_value compile_expr ce ty e)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     match_mp_tac (BETA_RULE contained_lower_value_invokes_guarded) >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  rule_assum_tac BETA_RULE >>
  rpt conj_tac >> rpt gen_tac >> TRY disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  TRY (simp[compile_empty_revert_def, LET_THM] >> NO_TAC) >>
  stmt_contained_steps_tac [] >>
  TRY (Cases_on `lc` >> simp[compile_stmt_def, fixed_emit_no_invoke, added_insts_return_every] >>
       stmt_contained_steps_tac [] >> NO_TAC) >>
  PURE_REWRITE_TAC [compile_empty_revert_def] >>
  stmt_contained_steps_tac []
QED

Triviality contained_saved_log_topics_invokes_guarded:
  !rows. ^(inst [alpha |-> ``:operand list``] contained_invokes_guarded) func Q
    (compile_log_saved_topics ce rows)
Proof
  BETA_TAC >>
  `!src flag. ^contained_operand_invokes_guarded func Q (compile_encode_log_topic src flag)` by
    (BETA_TAC >> rpt gen_tac >> Cases_on `flag` >> simp[contextTheory.compile_encode_log_topic_def] >>
     stmt_contained_steps_tac []) >>
  rule_assum_tac BETA_RULE >>
  Induct >> simp[compile_log_saved_topics_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[compile_log_saved_topics_def] >>
  stmt_contained_steps_tac [ci_mono_unwrap_value, staging_steps_no_invoke,
    no_invoke_steps_imply_contained]
QED

Triviality contained_positional_snapshots_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==> ^contained_value_invokes_guarded func Q
    (compile_expr ce ty e)) /\
  ~supported_exprs_exists R es ==>
  ^contained_values_invokes_guarded func Q
    (compile_ext_call_args compile_expr ce [] (MAP (lowered_value_type ce) es) es)
Proof
  BETA_TAC >> strip_tac >> mp_tac (Q.SPECL [`es`,
    `MAP (lowered_value_type ce) es`,`compile_expr`,`ce`,`[]`,`func`,`Q`]
      contained_ext_call_args_invokes_guarded) >>
  fs[supported_exprs_exists_every, EVERY_MEM] >> metis_tac[]
QED

Triviality contained_custom_error_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==> ^contained_value_invokes_guarded func Q
    (compile_expr ce ty e)) /\
  ~supported_exprs_exists R (custom_error_exprs err) ==>
  ^contained_unit_invokes_guarded func Q (compile_revert_with_custom_error ce err)
Proof
  strip_tac >> drule contained_positional_snapshots_invokes_guarded >>
  disch_then (qspec_then `custom_error_exprs err` mp_tac) >> simp[] >>
  strip_tac >> Cases_on `err` >> BETA_TAC >>
  simp[compile_revert_with_custom_error_def, LET_THM] >>
  rename1 `ce.ce_error_info (nsid_to_string id)` >>
  Cases_on `ce.ce_error_info (nsid_to_string id)` >> simp[fixed_emit_no_invoke] >>
  rule_assum_tac BETA_RULE >>
  stmt_contained_steps_tac [create_operand_copies_no_invoke] >>
  IF_CASES_TAC >> stmt_contained_steps_tac [create_operand_copies_no_invoke]
QED

Triviality contained_log_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==> ^contained_value_invokes_guarded func Q
    (compile_expr ce ty e)) /\
  ~supported_exprs_exists R es ==>
  ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Log id es))
Proof
  strip_tac >> imp_res_tac contained_positional_snapshots_invokes_guarded >>
  BETA_TAC >> PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp[LET_THM] >>
  Cases_on `ce.ce_event_info (nsid_to_string id)` >> simp[fixed_emit_no_invoke] >>
  PairCases_on `x` >> simp[] >> rule_assum_tac BETA_RULE >>
  stmt_contained_steps_tac
    [SIMP_RULE (srw_ss()) [FORALL_AND_THM] (BETA_RULE contained_saved_log_topics_invokes_guarded)]
  >>
  IF_CASES_TAC >> stmt_contained_steps_tac [create_operand_copies_no_invoke]
QED

val revert_reason_invokes = SPEC_ALL (cj 7 (BETA_RULE statement_fixed_steps_invokes_guarded));

Triviality contained_assert_raise_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (compile_expr ce ty e)) ==>
  (!e ar. ~supported_stmt_expr_exists R (Assert e ar) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Assert e ar))) /\
  (!rr. ~supported_stmt_expr_exists R (Raise rr) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Raise rr)))
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  drule (BETA_RULE contained_assert_raise_small_guarded) >>
  disch_then (qspecl_then [`ty`,`lc`] strip_assume_tac) >>
  strip_assume_tac (BETA_RULE statement_fixed_steps_invokes_guarded) >>
  `!e ty. ~supported_expr_exists R e ==>
    ^contained_operand_invokes_guarded func Q (lower_value compile_expr ce ty e)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     match_mp_tac (BETA_RULE contained_lower_value_invokes_guarded) >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  `!e. ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (compile_reason_message ce e)` by
    (BETA_TAC >> metis_tac[BETA_RULE contained_reason_message_invokes_guarded]) >>
  `!err. ~EXISTS (supported_expr_exists R) (custom_error_exprs err) ==>
    ^contained_unit_invokes_guarded func Q (compile_revert_with_custom_error ce err)` by
    (BETA_TAC >> gen_tac >> strip_tac >>
     match_mp_tac (BETA_RULE (Q.INST [`R` |-> `R`] contained_custom_error_invokes_guarded)) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `~EXISTS _ (custom_error_exprs err)` mp_tac >>
     simp_tac bool_ss [supported_exprs_exists_every, EVERY_MEM, EXISTS_MEM,
       NOT_EXISTS_THM, DE_MORGAN_THM, GSYM IMP_DISJ_THM]) >>
  rule_assum_tac BETA_RULE >>
  BETA_TAC >> conj_tac
  >- (gen_tac >> Cases >>
      simp[supported_stmt_expr_exists_def, supported_assert_exists_def] >> strip_tac >>
      TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM] >> NO_TAC) >>
      PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
      stmt_contained_steps_tac [] >>
      FIRST (map MATCH_ACCEPT_TAC [revert_reason_invokes, cj 2 revert_reason_invokes])) >>
  Cases >> simp[supported_stmt_expr_exists_def, supported_raise_exists_def] >> TRY strip_tac >>
  TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM] >> NO_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp[LET_THM, fixed_emit_no_invoke] >>
  stmt_contained_steps_tac [] >>
  FIRST (map MATCH_ACCEPT_TAC [revert_reason_invokes, cj 2 revert_reason_invokes])
QED

Triviality contained_stmts_cons_invokes_guarded:
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  E ce /\ (!cs inner. ~block_is_terminated cs /\ E inner ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt inner lc ty s) /\
    ^contained_unit_invokes_guarded func Q (compile_stmts inner lc ty ss)) ==>
  ^contained_unit_invokes_guarded func Q (compile_stmts ce lc ty (s::ss))
Proof
  strip_tac >> PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> BETA_TAC >>
  match_mp_tac added_insts_contained_bind_guarded >> conj_tac >- simp[added_insts_comp_get_every] >>
  simp[] >> qx_gen_tac `cs` >> IF_CASES_TAC >- simp[added_insts_return_every] >>
  irule (BETA_RULE declaration_env_invokes_guarded) >> qexists_tac `E` >> simp[] >>
  gen_tac >> strip_tac >>
  qpat_x_assum `!cs inner. ~block_is_terminated cs /\ E inner ==> _`
    (qspecl_then [`cs`,`inner`] mp_tac) >>
  simp[] >> BETA_TAC >> strip_tac >>
  stmt_contained_steps_tac []
QED

Triviality contained_if_stmt_invokes_guarded:
  ^contained_value_invokes_guarded func Q (compile_expr ce (BaseT BoolT) e) /\
  ^contained_unit_invokes_guarded func Q (compile_stmts ce lc ty yes) /\
  ^contained_unit_invokes_guarded func Q (compile_stmts ce lc ty no) ==>
  ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (If e yes no))
Proof
  BETA_TAC >> strip_tac >> drule (BETA_RULE contained_lower_value_invokes_guarded) >> strip_tac >>
  assume_tac (cj 3 (BETA_RULE contained_local_invokes_guarded)) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  stmt_contained_steps_tac [added_insts_comp_get_every] >>
  IF_CASES_TAC >> stmt_contained_steps_tac []
QED

Triviality return_emit_steps_invokes:
  (!ce dst dt src sty st.
    ci_mono st (SND (compile_store_memory_typed ce dst dt src sty st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_store_memory_typed ce dst dt src sty st)))) /\
  (!key tr view st.
    ci_mono st (SND (compile_nonreentrant_unlock key tr view st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_nonreentrant_unlock key tr view st)))) /\
  (!ce ty sty value pc st.
    ci_mono st (SND (compile_internal_return_from_env ce ty sty value pc st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_internal_return_from_env ce ty sty value pc st)))) /\
  (!v p r ei m n k t w st.
    ci_mono st (SND (compile_external_return v p r ei m n k t w st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_external_return v p r ei m n k t w st))))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  strip_assume_tac code_prefix_frame_abi_steps >>
  `!op args. symbolic_frame ^code_prefix_frame (emit_op op args) /\
             symbolic_frame ^code_prefix_frame (emit_void op args)` by
    simp[symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  `!op args outs. symbolic_frame ^code_prefix_frame (emit_inst op args outs)` by
    simp[symbolic_frame_emit_inst] >>
  `!n. symbolic_frame ^code_prefix_frame (compile_alloc_buffer n)` by
    simp[symbolic_frame_alloc_buffer] >>
  `!k t w. symbolic_frame ^code_prefix_frame (compile_nonreentrant_unlock k t w)` by
    simp[symbolic_frame_nonreentrant_unlock] >>
  `!ce. symbolic_frame ^code_prefix_frame (compile_return_unlock ce)` by
    simp[symbolic_frame_return_unlock] >>
  `!a b n l k c. symbolic_frame ^code_prefix_frame (compile_word_copy_loop a b n l k c)` by
    simp[symbolic_frame_word_copy, symbolic_frame_word_copy_base,
         symbolic_frame_ptr_load, symbolic_frame_ptr_store] >>
  `!ce dst dt src sty. symbolic_frame ^code_prefix_frame
     (compile_store_memory_typed ce dst dt src sty)` by
    (mp_tac (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` symbolic_frame_typed_copy_mutual)) >>
     simp[symbolic_frame_byte_offset, symbolic_frame_copy_dynamic,
          symbolic_frame_store_bytestring, symbolic_frame_copy_memory]) >>
  `!ce ty sty v pc. symbolic_frame ^code_prefix_frame
     (compile_internal_return_from_env ce ty sty v pc)` by
    (rpt gen_tac >> simp[compile_internal_return_from_env_def, comp_ignore_bind_def] >>
     rpt (FIRST [ho_match_mp_tac symbolic_frame_bind >> conj_tac, gen_tac,
                 CHANGED_TAC (fs[compile_state_component_equality, symbolic_frame_internal_return]),
                 BasicProvers.TOP_CASE_TAC])) >>
  `!v p r ei m n k t w. symbolic_frame ^code_prefix_frame
     (compile_external_return v p r ei m n k t w)` by
    (rpt gen_tac >> simp[compile_external_return_def, comp_ignore_bind_def] >>
     rpt (FIRST [ho_match_mp_tac symbolic_frame_bind >> conj_tac, gen_tac,
                 CHANGED_TAC (fs[compile_state_component_equality]),
                 BasicProvers.TOP_CASE_TAC, IF_CASES_TAC])) >>
  simp[ci_mono_return_helpers, ci_mono_context_helpers, ci_mono_typed_memory_family] >>
  rpt conj_tac >> rpt gen_tac >> irule opcode_preservation_invoke_suffix >>
  simp(map no_invoke_opcode_rule [opcode_every_typed_copy, opcode_every_nonreentrant_unlock,
    opcode_every_internal_return_from_env, opcode_every_external_return])
QED

val return_some_tail =
  rand (rhs (concl (REWRITE_CONV [Once compile_stmt_def]
    ``compile_stmt ce lc ty (Return (SOME e))``)));

Triviality contained_return_some_tail_invokes_guarded:
  !op. ^contained_unit_invokes_guarded func Q (^return_some_tail op)
Proof
  BETA_TAC >> gen_tac >>
  Cases_on `ce.ce_return_pc` >> simp[LET_THM] >>
  TRY (rename1 `ce.ce_return_pc = SOME place` >> Cases_on `place` >> simp[]) >>
  qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
  `!dst src ei st.
      ci_mono st (SND (compile_abi_encode_to_buf dst src ei st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (compile_abi_encode_to_buf dst src ei st)))` by
    (simp[cj 2 ci_mono_compile_abi_encode] >> rpt gen_tac >>
     irule opcode_preservation_invoke_suffix >>
     simp[compile_state_component_equality, code_prefix_frame_abi_steps,
          cj 2 (no_invoke_opcode_rule opcode_every_abi_encode)]) >>
  strip_assume_tac (BETA_RULE statement_fixed_steps_invokes_guarded) >>
  TRY (qpat_assum `ce.ce_return_pc = SOME (MemLoc _ _)` (K ALL_TAC) >>
       stmt_contained_steps_tac [return_emit_steps_invokes] >> NO_TAC) >>
  TRY (qpat_assum `ce.ce_return_pc = SOME (PtrVar _ _)` (K ALL_TAC) >>
       stmt_contained_steps_tac [return_emit_steps_invokes] >> NO_TAC) >>
  Cases_on `is_inf_bytestring_type ty` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
  rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac [return_emit_steps_invokes]),
    IF_CASES_TAC]) >>
  simp[SIMP_RULE (srw_ss()) [contextTheory.compile_bytestring_rounded_len_def,
    compile_safe_add_def, type_bits_def, is_signed_type_def,
    comp_bind_assoc, fragFuelTheory.comp_bind_return] compile_external_inf_return_def,
    contextTheory.compile_alloc_dynamic_def] >>
  invoke_contained_steps_tac_guarded [return_emit_steps_invokes]
QED

Triviality contained_return_stmt_invokes_guarded:
  (!e. eo = SOME e ==> ^contained_value_invokes_guarded func Q (compile_expr ce ty e)) ==>
  ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Return eo))
Proof
  namedCases_on `eo` ["","e"] >> BETA_TAC >> simp[] >>
  strip_assume_tac (BETA_RULE statement_fixed_steps_invokes_guarded) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def]
  >- (Cases_on `ce.ce_return_pc` >> simp[] >>
      TRY (rename1 `ce.ce_return_pc = SOME place` >> Cases_on `place` >> simp[]) >>
      stmt_contained_steps_tac [] >>
      Cases_on `ce.ce_ctor_exit_label` >> simp[fixed_emit_no_invoke] >>
      Cases_on `ce.ce_nonreentrant` >> rename1 `(nr,rest)` >> PairCases_on `rest` >>
      simp[] >> Cases_on `nr` >> stmt_contained_steps_tac [return_emit_steps_invokes]) >>
  strip_tac >> drule (BETA_RULE contained_lower_value_invokes_guarded) >> strip_tac >>
  ho_match_mp_tac added_insts_contained_bind_guarded >>
  conj_tac >- first_assum ACCEPT_TAC >>
  MATCH_ACCEPT_TAC (BETA_RULE contained_return_some_tail_invokes_guarded)
QED

Triviality local_env_invokes_guarded:
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  E ce /\ (!inner. E inner ==> ^contained_unit_invokes_guarded func Q (k inner)) ==>
  ^contained_unit_invokes_guarded func Q (comp_bind (declare_local ce name ty) k)
Proof
  strip_tac >>
  mp_tac (Q.INST [`stmt` |-> `AnnAssign name ty e`] declaration_env_invokes_guarded) >>
  Cases_on `raw_code` >> fs[declare_stmt_local_def, FORALL_AND_THM]
QED

fun split_index_step_case (asl,g) =
  let
    val result = find_term (fn tm =>
      case total dest_comb tm of
        SOME (opn,arg) => same_const opn ``SND`` andalso
          can (TypeBase.dest_case o rator) arg
      | NONE => false) g
    val (_,scrut,_) = TypeBase.dest_case (rator (rand result))
  in
    (FULL_STRUCT_CASES_TAC (ISPEC scrut (TypeBase.nchotomy_of (type_of scrut))) >> fs[]) (asl,g)
  end;

fun loop_invokes_tac thms =
  let
    val rewrites = map BETA_RULE [contained_local_invokes_guarded, statement_fixed_steps_invokes_guarded,
                                 subscript_steps_no_invoke, staging_steps_no_invoke]
    val exact = map (MATCH_ACCEPT_TAC o cj 2 o SPEC_ALL)
      (List.concat (map CONJUNCTS (List.take (rewrites,2))))
  in
    rpt (FIRST [
      (irule (BETA_RULE local_env_invokes_guarded) >> qexists_tac `E` >> simp[] >>
       rpt gen_tac >> disch_tac),
      CHANGED_TAC (simp (rewrites @ thms @ [fixed_emit_no_invoke, added_insts_return_every,
        added_insts_fresh_label_every, added_insts_fresh_var_every, added_insts_new_block_every,
        LET_THM, ci_mono_compile_store_memory, no_invoke_steps_imply_contained])),
      (ho_match_mp_tac added_insts_contained_bind_guarded ORELSE irule added_insts_contained_bind_guarded) >> conj_tac,
      (ho_match_mp_tac added_insts_contained_ignore_guarded ORELSE irule added_insts_contained_ignore_guarded) >> conj_tac,
      gen_tac, FIRST exact])
  end;

Triviality contained_range_stmt_invokes_guarded:
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  E ce /\
  ^contained_value_invokes_guarded func Q (compile_expr ce fty start_e) /\
  ^contained_value_invokes_guarded func Q (compile_expr ce fty end_e) /\
  (!inner exit incr. E inner ==> ^contained_unit_invokes_guarded func Q
    (compile_stmts inner (InLoop exit incr) ty ss)) ==>
  ^contained_unit_invokes_guarded func Q
    (compile_stmt ce lc ty (For id fty (Range start_e end_e) bound ss))
Proof
  strip_tac >>
  `^contained_operand_invokes_guarded func Q (lower_value compile_expr ce fty start_e) /\
   ^contained_operand_invokes_guarded func Q (lower_value compile_expr ce fty end_e)` by
    (BETA_TAC >> rule_assum_tac BETA_RULE >> conj_tac >>
     match_mp_tac (BETA_RULE contained_lower_value_invokes_guarded) >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  rule_assum_tac BETA_RULE >>
  BETA_TAC >> PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp[LET_THM] >>
  rpt (FIRST [CHANGED_TAC (loop_invokes_tac []),
    split_index_step_case, IF_CASES_TAC]) >> Cases_on `raw_code` >> fs[FORALL_AND_THM]
QED

Triviality contained_array_stmt_invokes_guarded:
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  E ce /\
  ^contained_value_invokes_guarded func Q (compile_expr ce (expr_type e) e) /\
  (!inner exit incr. E inner ==> ^contained_unit_invokes_guarded func Q
    (compile_stmts inner (InLoop exit incr) ty ss)) ==>
  ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (For id fty (Array e) bound ss))
Proof
  BETA_TAC >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp[LET_THM] >>
  rpt (FIRST [CHANGED_TAC (loop_invokes_tac []),
    split_index_step_case, IF_CASES_TAC]) >> Cases_on `raw_code` >> fs[FORALL_AND_THM]
QED

Triviality code_prefix_frame_word_copy:
  (!src dst n sl dl ctor imm. symbolic_frame ^code_prefix_frame
    (compile_word_copy_loop_base src dst n sl dl ctor imm)) /\
  (!src dst n sl dl ctor. symbolic_frame ^code_prefix_frame
    (compile_word_copy_loop src dst n sl dl ctor))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  `!op args outs. symbolic_frame ^code_prefix_frame (emit_inst op args outs)` by
    simp[symbolic_frame_emit_inst] >>
  fs[compile_state_component_equality, symbolic_frame_word_copy,
     symbolic_frame_word_copy_base, symbolic_frame_ptr_load, symbolic_frame_ptr_store,
     symbolic_frame_emit_void, symbolic_frame_emit_op, symbolic_frame_emit_inst]
QED

Triviality code_prefix_frame_store_slots:
  (!ce src slot ty tr. symbolic_frame ^code_prefix_frame (compile_store_slots ce src slot ty tr)) /\
  (!ce src dst ty cnt tr. symbolic_frame ^code_prefix_frame
     (compile_copy_elements_to_slots ce src dst ty cnt tr))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_word_copy >>
  `!p. symbolic_frame ^code_prefix_frame (compile_bytestring_word_count p)` by
    simp[symbolic_frame_emit_op, symbolic_frame_bytes_word_count] >>
  mp_tac (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` symbolic_frame_store_slots)) >>
  simp[symbolic_frame_emit_op, symbolic_frame_emit_void, symbolic_frame_emit_inst,
       symbolic_frame_storage_copy, symbolic_frame_lit_offset]
QED

Triviality assignment_emit_steps_invokes:
  (!ce dst loc v p src dt sty n st. ci_mono st
      (SND (compile_assign_value ce dst loc v p src dt sty n st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_assign_value ce dst loc v p src dt sty n st)))) /\
  (!ce a b ws sz ty sty cap prim loc st. ci_mono st
      (SND (compile_dynarray_append ce a b ws sz ty sty cap prim loc st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_dynarray_append ce a b ws sz ty sty cap prim loc st)))) /\
  (!ce a ts off st. ci_mono st (SND (compile_tuple_load_all ce a ts off st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_tuple_load_all ce a ts off st))))
Proof
  strip_assume_tac code_prefix_frame_primitives >>
  strip_assume_tac code_prefix_frame_staging_steps >>
  strip_assume_tac code_prefix_frame_word_copy >>
  strip_assume_tac code_prefix_frame_store_slots >>
  `!op args. symbolic_frame ^code_prefix_frame (emit_op op args) /\
             symbolic_frame ^code_prefix_frame (emit_void op args)` by
    simp[symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  `!op args outs. symbolic_frame ^code_prefix_frame (emit_inst op args outs)` by
    simp[symbolic_frame_emit_inst] >>
  `!ce dst dt src sty. symbolic_frame ^code_prefix_frame
     (compile_store_memory_typed ce dst dt src sty)` by
    (mp_tac (Q.ISPEC `^code_prefix_frame` (Q.GEN `R` symbolic_frame_typed_copy_mutual)) >>
     simp[symbolic_frame_byte_offset, symbolic_frame_copy_dynamic,
          symbolic_frame_store_bytestring, symbolic_frame_copy_memory]) >>
  `!ce dst loc v p src dt sty n. symbolic_frame ^code_prefix_frame
      (compile_assign_value ce dst loc v p src dt sty n)` by
    (rpt gen_tac >> Cases_on `loc` >> simp[compile_assign_value_def, comp_ignore_bind_def, LET_THM] >>
     rpt (FIRST [ho_match_mp_tac symbolic_frame_bind >> conj_tac, gen_tac,
                 CHANGED_TAC (fs[compile_state_component_equality, symbolic_frame_alloc_buffer,
                                 symbolic_frame_store_immutable_bytes, symbolic_frame_copy_memory]),
                 IF_CASES_TAC])) >>
  `!p b. symbolic_frame ^code_prefix_frame (compile_load_memory p b)` by
    (rpt gen_tac >> Cases_on `b` >> fs[contextTheory.compile_load_memory_def, compile_state_component_equality]) >>
  simp[ci_mono_stmt_helpers, ci_mono_list_helpers, ci_mono_compile_dynarray_append] >>
  rpt conj_tac >> rpt gen_tac >> irule opcode_preservation_invoke_suffix >>
  fs([compile_state_component_equality, symbolic_frame_dynarray_append, symbolic_frame_ptr_load, symbolic_frame_ptr_store,
        symbolic_frame_tuple_load_all] @
       map no_invoke_opcode_rule [opcode_every_assign_value, outcomes_free_dynarray_append,
          opcode_every_tuple_load_all, opcode_every_store_memory, opcode_every_store_slots])
QED

Triviality contained_target_recheck_invokes_guarded:
  !ancestors. ^contained_unit_invokes_guarded func Q (compile_recheck_target ce ancestors)
Proof
  BETA_TAC >> Induct >> simp[exprLoweringTheory.compile_recheck_target_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[exprLoweringTheory.compile_recheck_target_def] >>
  rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac [BETA_RULE subscript_steps_no_invoke]),
    IF_CASES_TAC])
QED

Triviality contained_slot_loop_invokes_guarded:
  (!name n. ^(inst [alpha |-> ``:string # string # string``] contained_invokes_guarded) func Q
    (begin_slot_loop name n)) /\
  (!loop. ^contained_unit_invokes_guarded func Q (end_slot_loop loop))
Proof
  BETA_TAC >> conj_tac
  >- (simp[contextTheory.begin_slot_loop_def] >>
      stmt_contained_steps_tac [added_insts_fresh_var_every]) >>
  PairCases >> simp[contextTheory.end_slot_loop_def] >> stmt_contained_steps_tac []
QED

Triviality contained_empty_slots_invokes_guarded:
  (!ce slot ty op. op <> INVOKE ==> ^contained_unit_invokes_guarded func Q
    (compile_store_empty_slots ce slot ty op)) /\
  (!ce slot tys off op. op <> INVOKE ==> ^contained_unit_invokes_guarded func Q
    (compile_clear_slot_members ce slot tys off op))
Proof
  BETA_TAC >>
  `!n op slot off. op <> INVOKE ==> ^contained_unit_invokes_guarded func Q
    (clear_slot_words op slot off n)` by
    (BETA_TAC >> Induct >> simp[contextTheory.clear_slot_words_def, added_insts_return_every] >> rpt gen_tac >> strip_tac >>
     stmt_contained_steps_tac []) >>
  rule_assum_tac BETA_RULE >>
  strip_assume_tac (BETA_RULE contained_slot_loop_invokes_guarded) >>
  ho_match_mp_tac contextTheory.compile_store_empty_slots_ind >> rpt conj_tac >>
  rpt gen_tac >> TRY (strip_tac >> disch_tac) >>
  PURE_ONCE_REWRITE_TAC [contextTheory.compile_store_empty_slots_def] >>
  rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac []), IF_CASES_TAC,
    split_index_step_case])
QED

Triviality extend_copy_steps_invokes:
  (!ce src dst ty count tr st. ci_mono st
    (SND (compile_copy_elements_to_slots ce src dst ty count tr st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_copy_elements_to_slots ce src dst ty count tr st)))) /\
  (!src dst n sl dl ctor imm st. ci_mono st
    (SND (compile_word_copy_loop_base src dst n sl dl ctor imm st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_word_copy_loop_base src dst n sl dl ctor imm st))))
Proof
  strip_assume_tac code_prefix_frame_store_slots >>
  strip_assume_tac code_prefix_frame_word_copy >>
  simp[ci_mono_compile_store_slots, ci_mono_word_copy] >>
  rpt conj_tac >> rpt gen_tac >> irule opcode_preservation_invoke_suffix >>
  simp(map no_invoke_opcode_rule [opcode_every_store_slots, outcomes_free_word_copy_base,
    outcomes_free_ptr_load, outcomes_free_ptr_store])
QED

Triviality contained_extend_array_invokes_guarded:
  ^contained_unit_invokes_guarded func Q (compile_extend_array ce dst loc ty cap sty vv)
Proof
  `!src. ^contained_operand_invokes_guarded func Q (stage_extend_source ce src sty ty)` by
    (BETA_TAC >> gen_tac >>
     simp[stage_extend_source_def, contextTheory.compile_alloc_dynamic_def,
          contextTheory.compile_copy_memory_dynamic_def, LET_THM] >>
     strip_assume_tac (BETA_RULE contained_slot_loop_invokes_guarded) >>
     rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac [return_emit_steps_invokes]), IF_CASES_TAC])) >>
  strip_assume_tac (BETA_RULE statement_fixed_steps_invokes_guarded) >>
  rule_assum_tac BETA_RULE >>
  BETA_TAC >> Cases_on `loc` >>
  simp[compile_extend_array_def, contextTheory.compile_copy_memory_dynamic_def, LET_THM] >>
  stmt_contained_steps_tac [extend_copy_steps_invokes, BETA_RULE subscript_steps_no_invoke,
    ci_mono_unwrap_value, staging_steps_no_invoke, no_invoke_steps_imply_contained]
QED

Triviality contained_tuple_unpack_invokes_guarded:
  (!bt. ~supported_target_exists R bt ==>
    ^contained_pointer_invokes_guarded func Q (compile_get_target_ptr compile_expr ce bt)) ==>
  !targets ty stage src. ~supported_assignments_exists R targets ==>
    ^contained_unit_invokes_guarded func Q (compile_tuple_unpack ce ty stage targets src)
Proof
  BETA_TAC >> strip_tac >>
  strip_assume_tac (BETA_RULE statement_fixed_steps_invokes_guarded) >>
  `!targets tys vals. ~supported_assignments_exists R targets ==>
    ^contained_unit_invokes_guarded func Q (compile_tuple_store_all ce tys targets vals)` by
    (BETA_TAC >> Induct >> simp[supported_assignment_exists_def] >>
     rpt gen_tac >> Cases_on `tys` >> Cases_on `vals` >>
     simp[compile_tuple_store_all_def, added_insts_return_every] >>
     rename1 `compile_tuple_store_all ce (ty::tys) (target::targets) (v::vals)` >>
     Cases_on `target` >>
     simp[supported_assignment_exists_def, compile_tuple_store_all_def] >> strip_tac >>
     rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac [assignment_emit_steps_invokes]),
       IF_CASES_TAC])) >>
  rule_assum_tac BETA_RULE >>
  rpt gen_tac >> strip_tac >> PURE_REWRITE_TAC [compile_tuple_unpack_def, LET_THM] >>
  rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac [assignment_emit_steps_invokes]),
    IF_CASES_TAC])
QED

val assignment_steps_tac =
  rpt (FIRST [CHANGED_TAC (stmt_contained_steps_tac [
    fragFuelTheory.comp_bind_return, assignment_emit_steps_invokes, BETA_RULE contained_extend_array_invokes_guarded,
    materialization_no_invoke, BETA_RULE subscript_steps_no_invoke,
    staging_steps_no_invoke, ci_mono_unwrap_value, ci_mono_compile_store_memory,
    no_invoke_steps_imply_contained]),
    split_index_step_case, IF_CASES_TAC]);

val annassign_rhs =
  rand (rhs (concl (SIMP_CONV (srw_ss()) [Once compile_stmt_def, LET_THM]
    ``compile_stmt ce lc ty (AnnAssign name vt e)``)));
val annassign_tail = rand annassign_rhs;

Triviality contained_annassign_tail_invokes_guarded:
  !v. ^contained_unit_invokes_guarded func Q (^annassign_tail v)
Proof
  BETA_TAC >> gen_tac >> assignment_steps_tac
QED

Triviality contained_assignment_stmt_invokes_guarded:
  (!e ty. ~supported_expr_exists R e ==> ^contained_value_invokes_guarded func Q (compile_expr ce ty e)) ==>
  (!name vt e. ~supported_stmt_expr_exists R (AnnAssign name vt e) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (AnnAssign name vt e))) /\
  (!tgt e. ~supported_stmt_expr_exists R (Assign tgt e) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Assign tgt e))) /\
  (!vt bt op e. ~supported_stmt_expr_exists R (AugAssign vt bt op e) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (AugAssign vt bt op e))) /\
  (!bt e. ~supported_stmt_expr_exists R (Append bt e) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Append bt e))) /\
  (!bt e. ~supported_stmt_expr_exists R (Extend bt e) ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty (Extend bt e)))
Proof
  BETA_TAC >> strip_tac >>
  `!e vt. ~supported_expr_exists R e ==> ^contained_operand_invokes_guarded func Q
    (lower_value compile_expr ce vt e)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >> irule (BETA_RULE contained_lower_value_invokes_guarded) >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  `!bt. ~supported_target_exists R bt ==>
     ^contained_target_invokes_guarded func Q (compile_target_reference compile_expr ce bt)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     irule (BETA_RULE contained_target_reference_invokes_guarded) >> qexists_tac `R` >> Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  `!bt. ~supported_target_exists R bt ==>
     ^contained_pointer_invokes_guarded func Q (compile_get_target_ptr compile_expr ce bt)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     irule (BETA_RULE contained_target_pointer_invokes_guarded) >> qexists_tac `R` >> Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  rule_assum_tac BETA_RULE >>
  drule (BETA_RULE contained_tuple_unpack_invokes_guarded) >> strip_tac >>
  strip_assume_tac (BETA_RULE contained_local_invokes_guarded) >>
  strip_assume_tac (BETA_RULE statement_fixed_steps_invokes_guarded) >>
  strip_assume_tac (BETA_RULE contained_empty_slots_invokes_guarded) >>
  assume_tac (BETA_RULE contained_target_recheck_invokes_guarded) >>
  rpt conj_tac
  >- (rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
      PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp_tac bool_ss [LET_THM] >>
      ho_match_mp_tac added_insts_contained_ignore_guarded >>
      conj_tac >- MATCH_ACCEPT_TAC (cj 2 (BETA_RULE contained_local_invokes_guarded)) >>
      ho_match_mp_tac added_insts_contained_bind_guarded >>
      conj_tac
      >- (qpat_assum `!e ty. _ ==> !st. ci_mono _ (SND (compile_expr _ _ _ _)) /\ _`
            (qspecl_then [`e`,`expr_type e`] mp_tac) >> asm_simp_tac bool_ss []) >>
      MATCH_ACCEPT_TAC (BETA_RULE contained_annassign_tail_invokes_guarded))
  >- (Cases >> rpt gen_tac >> simp[supported_stmt_expr_exists_def,
        supported_assignment_exists_def] >> strip_tac >>
      PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
      assignment_steps_tac)
  >- (rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
      PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
      assignment_steps_tac >> BasicProvers.TOP_CASE_TAC >> fs[fixed_emit_no_invoke])
  >- (rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
      PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
      assignment_steps_tac) >>
  rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  assignment_steps_tac >>
  MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (BETA_RULE contained_extend_array_invokes_guarded)))
QED

val solve_index_stmt_tac =
  FIRST [irule (BETA_RULE contained_log_invokes_guarded) >> qexists_tac `R` >> simp[],
         irule (BETA_RULE contained_return_stmt_invokes_guarded) >> simp[],
         irule (BETA_RULE contained_if_stmt_invokes_guarded) >> simp[]] >>
  TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM] >> NO_TAC);

Triviality contained_stmt_invokes_mutual_guarded:
  (!ce e vt. E ce /\ ~supported_expr_exists R e ==>
    ^contained_value_invokes_guarded func Q (compile_expr ce vt e)) /\
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) ==>
  (!ce lc ty stmt. E ce /\ ~supported_stmt_expr_exists R stmt ==>
    ^contained_unit_invokes_guarded func Q (compile_stmt ce lc ty stmt)) /\
  (!ce lc ty ss. E ce /\ ~supported_stmts_expr_exists R ss ==>
    ^contained_unit_invokes_guarded func Q (compile_stmts ce lc ty ss))
Proof
  strip_tac >>
  `!ce. E ce ==> !e vt. ~supported_expr_exists R e ==>
     ^contained_value_invokes_guarded func Q (compile_expr ce vt e)` by metis_tac[] >>
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[supported_stmt_expr_exists_def, supported_assignment_exists_def,
       supported_iterator_exists_def, supported_expr_exists_def] >>
  rpt (disch_then strip_assume_tac) >>
  qpat_x_assum `!ce. E ce ==> !e vt. _`
    (qspec_then `ce` (fn th => mp_tac th >> impl_tac >- first_assum ACCEPT_TAC)) >>
  disch_then (fn expr =>
    assume_tac (BETA_RULE expr) >>
    MAP_EVERY (strip_assume_tac o (fn th => MATCH_MP (BETA_RULE th) (BETA_RULE expr)))
      [contained_assert_raise_small_guarded, contained_assert_raise_invokes_guarded,
       contained_assignment_stmt_invokes_guarded]) >>
  rule_assum_tac (SIMP_RULE bool_ss [supported_stmt_expr_exists_def,
    supported_assignment_exists_def, supported_assert_exists_def, supported_raise_exists_def]) >>
  TRY (Cases_on `raw_code` >> fs[FORALL_AND_THM] >> NO_TAC) >>
  TRY (first_assum (fn th => irule th >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM, supported_assignment_exists_def,
       supported_assert_exists_def, supported_raise_exists_def] >> NO_TAC)) >>
  TRY (solve_index_stmt_tac >> NO_TAC) >> rpt gen_tac
  >~ [`compile_stmts ce lc ty (stmt::ss) st`] >-
    (irule (BETA_RULE contained_stmts_cons_invokes_guarded) >> qexists_tac `E` >>
     simp[] >> qx_genl_tac [`cs`,`inner`] >> strip_tac >>
     qpat_x_assum `!cs ce. ~block_is_terminated cs ==> _ ==> !st.
          ci_mono st (SND (compile_stmt ce lc ty stmt st)) /\ _`
       (qspecl_then [`cs`,`inner`] mp_tac) >>
     qpat_x_assum `!cs ce. ~block_is_terminated cs ==> _ ==> !st.
          ci_mono st (SND (compile_stmts ce lc ty ss st)) /\ _`
       (qspecl_then [`cs`,`inner`] mp_tac) >> Cases_on `raw_code` >> fs[FORALL_AND_THM])
  >~ [`compile_stmt ce lc ty (For id fty (Range start_e end_e) bound ss) st`] >-
    (match_mp_tac (BETA_RULE (Q.INST [`E` |-> `E`] contained_range_stmt_invokes_guarded)) >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM])
  >~ [`compile_stmt ce lc ty (For id fty (Array arr_e) bound ss) st`] >-
    (match_mp_tac (BETA_RULE (Q.INST [`E` |-> `E`] contained_array_stmt_invokes_guarded)) >>
     Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  stmt_contained_steps_tac []
QED

val contained_stmt_invokes_mutual = contained_guard `F` contained_stmt_invokes_mutual_guarded;

val default_excluded_root = ``\e. expr_call_root e \/ expr_short_builtin_root e``;

val default_rows_ok = ``\ce. EVERY (\p. ~supported_exprs_exists ^default_excluded_root (SND p))
  ce.ce_func_defaults``;

Triviality default_rows_without_key:
  ^default_rows_ok ce ==> ^default_rows_ok (cenv_without_defaults ce key)
Proof
  BETA_TAC >> simp[cenv_without_defaults_def, EVERY_MEM, MEM_FILTER]
QED

Triviality contained_call_free_defaults:
  ^default_rows_ok ce /\ MEM e (omitted_defaults ce key supplied) ==>
  ^contained_value_invokes func Q
    (compile_expr (cenv_without_defaults ce key) (expr_type e) e)
Proof
  BETA_TAC >> strip_tac >> drule omitted_default_source_row >> strip_tac >>
  `~supported_expr_exists ^default_excluded_root e` by
    (qpat_x_assum `EVERY _ ce.ce_func_defaults` mp_tac >> BETA_TAC >>
     simp[EVERY_MEM, supported_exprs_exists_every, EXISTS_MEM] >>
     disch_then (qspec_then `(key,ds)` mp_tac) >> simp[] >>
     disch_then (qspec_then `e` mp_tac) >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`E` |-> `^default_rows_ok`,
                            `R` |-> `^default_excluded_root`]
    contained_expr_invokes_mutual)) >>
  impl_tac
  >- (rpt conj_tac
      >- simp[expr_call_root_def]
      >- (rpt strip_tac >> disj1_tac >> simp[BETA_RULE default_rows_without_key])
      >> simp[]) >>
  disch_then (qspecl_then [`cenv_without_defaults ce key`,`expr_type e`,`e`]
    mp_tac o cj 1) >>
  BETA_TAC >> simp[BETA_RULE default_rows_without_key]
QED

Triviality checked_internal_default_rows:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  ce.ce_func_defaults = build_func_defaults tops ==>
  ^default_rows_ok ce
Proof
  BETA_TAC >> strip_tac >>
  drule checked_internal_defaults_avoid_call >> strip_tac >>
  simp[supported_expr_exists_disj, EVERY_CONJ] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `MEM _ (build_func_defaults tops)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [build_func_defaults_def, MEM_MAP]) >>
  PairCases_on `y` >> gvs[] >>
  drule (iffLR (SPEC_ALL loweringShapePropsTheory.MEM_classify_internal)) >>
  strip_tac >> gvs[constSubstTheory.subst_consts_fn_def] >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `Internal`,
    `env` |-> `function_entry_env art [(NONE,tops)] NONE Internal formals`]
    checked_compiled_function_typing)) >> strip_tac >>
  qabbrev_tac `env = function_entry_env art [(NONE,tops)] NONE Internal y4` >>
  qpat_x_assum `supported_exprs_exists expr_short_builtin_root _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [supported_exprs_exists_every, EXISTS_MEM]) >>
  `well_typed_expr (defaults_env env) e` by
    fs[frame_well_typed_exprs_every, EVERY_MEM] >>
  `type_stmt (defaults_env env) NoneT (Expr e) = SOME (defaults_env env)` by
    simp[type_stmt_def, well_typed_expr_not_hashmap_place] >>
  drule (cj 1 type_stmt_no_short_builtin) >>
  simp[supported_stmt_expr_exists_def]
QED

val index_environment = ``\tops deploy target ce.
  ce.ce_func_ids = build_func_ids 0 tops /\
  ce.ce_func_param_types = build_func_param_types tops /\
  ce.ce_func_info = build_func_info (get_struct_fields (make_struct_fields_map tops)) tops /\
  ce.ce_func_defaults = build_func_defaults tops /\
  ce.ce_is_ctor = deploy /\ ce.ce_target = target``;

val index_excluded_root = ``\art e.
  expr_short_builtin_root e \/
  ?ty ann id args dflt.
    e = Call ty (IntCall ann id) args dflt /\
    ~(?env. env.fn_sigs = art.cta_fn_sigs /\ well_typed_expr env e)``;

Triviality supported_index_expression_witness:
  (supported_expr_exists p e ==> ?w. p w /\ supported_expr_exists ($= w) e) /\
  (supported_target_exists p t ==> ?w. p w /\ supported_target_exists ($= w) t) /\
  (supported_opt_exists p opt ==> ?w. p w /\ supported_opt_exists ($= w) opt)
Proof
  conj_tac
  >- (mp_tac (Q.INST [`q` |-> `p`,`ds` |-> `[e]`] default_slice_occurrence_witness) >>
      simp[supported_expr_exists_def]) >>
  conj_tac
  >- (mp_tac (Q.INST [`q` |-> `p`,`ds` |-> `target_indices t`] default_slice_occurrence_witness) >>
      simp[supported_target_exists_indices, supported_exprs_exists_every]) >>
  Cases_on `opt` >> simp[supported_expr_exists_def] >>
  mp_tac (Q.INST [`q` |-> `p`,`ds` |-> `[x]`] default_slice_occurrence_witness) >>
  simp[supported_expr_exists_def]
QED

Triviality supported_index_assignment_witness:
  (!p t. supported_assignment_exists p t ==>
         ?w. p w /\ supported_assignment_exists ($= w) t) /\
  (!p ts. supported_assignments_exists p ts ==>
          ?w. p w /\ supported_assignments_exists ($= w) ts)
Proof
  ho_match_mp_tac supported_assignment_exists_ind >>
  simp[supported_assignment_exists_def] >>
  metis_tac[cj 2 supported_index_expression_witness]
QED

Triviality supported_index_stmt_parts_witness:
  (supported_iterator_exists p iter ==> ?w. p w /\ supported_iterator_exists ($= w) iter) /\
  (supported_assert_exists p reason ==> ?w. p w /\ supported_assert_exists ($= w) reason) /\
  (supported_raise_exists p err ==> ?w. p w /\ supported_raise_exists ($= w) err)
Proof
  rpt conj_tac
  >- (Cases_on `iter` >> simp[supported_iterator_exists_def] >>
      metis_tac[cj 1 supported_index_expression_witness])
  >- (Cases_on `reason` >> simp[supported_assert_exists_def, EXISTS_MEM] >>
      metis_tac[cj 1 supported_index_expression_witness]) >>
  Cases_on `err` >> simp[supported_raise_exists_def, EXISTS_MEM] >>
  metis_tac[cj 1 supported_index_expression_witness]
QED

Triviality supported_index_stmt_witness:
  (!p stmt. supported_stmt_expr_exists p stmt ==>
            ?w. p w /\ supported_stmt_expr_exists ($= w) stmt) /\
  (!p ss. supported_stmts_expr_exists p ss ==>
          ?w. p w /\ supported_stmts_expr_exists ($= w) ss)
Proof
  ho_match_mp_tac supported_stmt_expr_exists_ind >>
  rpt conj_tac >> rpt gen_tac >>
  simp[supported_stmt_expr_exists_def] >> rpt strip_tac >>
  imp_res_tac supported_index_expression_witness >>
  imp_res_tac supported_index_stmt_parts_witness >>
  imp_res_tac (cj 1 supported_index_assignment_witness) >>
  imp_res_tac default_slice_occurrence_witness >>
  metis_tac[]
QED

Triviality typed_stmts_avoid_bad_index_roots:
  env.fn_sigs = art.cta_fn_sigs /\ type_stmts env ret ss = SOME next ==>
  ~supported_stmts_expr_exists (^index_excluded_root art) ss
Proof
  BETA_TAC >> strip_tac >> simp[supported_stmt_expr_exists_disj] >> conj_tac
  >- metis_tac[cj 2 type_stmt_no_short_builtin] >>
  strip_tac >> drule (cj 2 supported_index_stmt_witness) >> strip_tac >> gvs[] >>
  drule_all (cj 2 typed_statement_call_occurrence) >> metis_tac[]
QED

Triviality declared_local_keeps_index_env:
  ^index_environment tops deploy target ce ==>
  ^index_environment tops deploy target (FST (declare_local ce name ty st))
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `ce.ce_alloca_locals` >> Cases_on `ty` >> simp[declare_local_def, LET_THM] >>
  TRY (rename1 `ArrayT _ n` >> Cases_on `n` >> simp[]) >>
  simp[comp_bind_def, comp_return_def, fresh_var_def]
QED

Triviality checked_body_direct_calls:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops deploy target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^index_direct_calls (^index_environment tops deploy target) (^index_excluded_root art) func
    (^invoke_index_at func)
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >>
  rename1 `target' = IntCall ann id` >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `target' = IntCall ann id` SUBST_ALL_TAC >> PairCases_on `id` >>
  qpat_x_assum `~((\e. _) (Call _ _ _ _))`
    (qx_choose_then `env` strip_assume_tac o SIMP_RULE (srw_ss()) [expr_short_builtin_root_def]) >>
  qpat_x_assum `?after_return after_supplied before_invoke after_invoke. _` strip_assume_tac >>
  qpat_x_assum `(\ce. _) ce` (strip_assume_tac o BETA_RULE) >> BETA_TAC >>
  `MEM inst (fn_insts func)` by
    (irule added_insts_function_member >>
     qexistsl_tac [`before_invoke`,`after_invoke`] >>
     drule emitted_insts_same_blocks >> simp[]) >>
  `id0 = NONE` by (drule_all checked_call_source_decl >> simp[]) >>
  qpat_x_assum `id0 = NONE` SUBST_ALL_TAC >>
  qpat_assum `!nm. internal_label_ok nm ==> _`
    (mp_tac o Q.SPEC `internal_fn_label (build_func_ids 0 tops id1) id1
                          (build_func_param_types tops id1) deploy`) >>
  impl_tac >- simp[internal_label_ok_def, internal_fn_label_prefix] >> disch_tac >>
  match_mp_tac (BETA_RULE (Q.INST [
    `addr` |-> `addr`, `ann` |-> `ann`, `art` |-> `art`, `call_vv` |-> `result`,
    `ce` |-> `ce`, `default_ret` |-> `dflt`, `deploy` |-> `deploy`, `end_call` |-> `stop`,
    `env` |-> `env`, `layouts` |-> `layouts`, `name` |-> `id1`,
    `nm` |-> `internal_fn_label (ce.ce_func_ids id1) id1 (ce.ce_func_param_types id1) deploy`,
    `ret_ty` |-> `ret_ty`, `src` |-> `NONE`, `start` |-> `start`,
    `supplied` |-> `es`, `tops` |-> `tops`, `ty` |-> `ty`]
    checked_typed_invoke_index_at)) >>
  fs[nsid_to_string_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >~ [`compile_call compile_expr ce _ _ (IntCall _ _) _ _ _ = _`] >-
    (qpat_assum `compile_call compile_expr ce _ _ (IntCall _ _) _ _ _ = _` mp_tac >>
     PURE_REWRITE_TAC [compile_call_def] >> simp[]) >>
  qexistsl_tac [`after_return`,`after_supplied`,`before_invoke`,`after_invoke`,
                `prefix`,`supplied_ops`,`default_ops`] >>
  gvs[]
QED

Triviality checked_stmts_invoke_index:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  env.fn_sigs = art.cta_fn_sigs /\ type_stmts env src_ret ss = SOME next /\
  ^index_environment tops deploy target ce /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops deploy target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^contained_unit_invokes func (^invoke_index_at func) (compile_stmts ce lc ret ss)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`unit` |-> `unit`, `tops` |-> `tops`,
    `deploy` |-> `deploy`, `layouts` |-> `layouts`, `addr` |-> `addr`,
    `art` |-> `art`, `func` |-> `func`, `target` |-> `target`]
    checked_body_direct_calls)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
  drule_all (BETA_RULE typed_stmts_avoid_bad_index_roots) >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`E` |-> `^index_environment tops deploy target`,
                            `R` |-> `^index_excluded_root art`,
                            `Q` |-> `^invoke_index_at func`]
    contained_expr_invokes_mutual)) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >-
        (rpt gen_tac >> strip_tac >> disj2_tac >> rpt gen_tac >> strip_tac >>
         match_mp_tac (BETA_RULE (Q.INST [`supplied` |-> `LENGTH (es:expr list)`] contained_call_free_defaults)) >>
         conj_tac
         >- (irule (BETA_RULE checked_internal_default_rows) >>
             qexistsl_tac [`addr`,`art`,`deploy`,`layouts`,`tops`] >> fs[]) >>
         first_assum ACCEPT_TAC) >>
      simp[]) >>
  disch_then (assume_tac o SIMP_RULE (srw_ss()) [] o cj 1) >>
  mp_tac (BETA_RULE (Q.INST [`E` |-> `^index_environment tops deploy target`,
                            `R` |-> `^index_excluded_root art`,
                            `Q` |-> `^invoke_index_at func`]
    contained_stmt_invokes_mutual)) >>
  impl_tac
  >- (conj_tac
      >- (map_every qx_gen_tac [`body_ce`,`e`,`vt`] >> strip_tac >> gen_tac >>
          qpat_x_assum `!ce ty e st. _ ==> ci_mono st (SND (compile_expr ce ty e st)) /\ _`
            (qspecl_then [`body_ce`,`vt`,`e`,`st`] mp_tac) >>
          fs[]) >>
      rpt gen_tac >> strip_tac >>
      match_mp_tac (BETA_RULE declared_local_keeps_index_env) >> simp[]) >>
  disch_then (qspecl_then [`ce`,`lc`,`ret`,`ss`] mp_tac o cj 2) >>
  BETA_TAC >> fs[]
QED

Triviality index_fixed_region_emits:
  ci_mono st (SND (compile_fixed_region_with_id len st)) /\
  EVERY (\i. i.inst_opcode = ASSIGN)
    (added_insts st (SND (compile_fixed_region_with_id len st)))
Proof
  simp[contextTheory.compile_fixed_region_with_id_def, fresh_id_def, fresh_var_def,
       emit_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  simp[ci_mono_def, cs_extends_def, added_insts_def, state_insts_def,
       all_blocks_def, FLAT_APPEND, APPEND_ASSOC] >>
  PURE_REWRITE_TAC [GSYM LENGTH_APPEND, APPEND_ASSOC, DROP_LENGTH_APPEND,
                     EVERY_DEF, mk_inst_def] >> simp[]
QED

Triviality index_prologue_argument_code:
  ci_mono st (SND (compile_internal_prologue_args ce params at st)) /\
  EVERY (\i. i.inst_opcode <> INVOKE)
    (added_insts st (SND (compile_internal_prologue_args ce params at st)))
Proof
  Cases_on `compile_internal_prologue_args ce params at st` >>
  drule compile_internal_prologue_args_shape >> strip_tac >> simp[] >>
  conj_tac
  >- (simp[ci_mono_def] >> irule cs_extends_same_block >> simp[]) >>
  `same_blocks st r` by simp[same_blocks_def] >>
  drule emitted_insts_same_blocks >> simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  gvs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]
QED

Triviality index_internal_prologue:
  compile_internal_function_entry ce params has_rb ctor cap rt st = ((bound,pc,imm),after) ==>
  (?vars rb. bound = ce with <|ce_vars := vars; ce_return_buf := rb;
                              ce_return_pc := SOME (PtrVar pc 0)|>) /\
  cs_extends st after /\
  EVERY (\i. i.inst_opcode <> INVOKE) (added_insts st after)
Proof
  BETA_TAC >> strip_tac >> drule compile_internal_function_entry_stages >> strip_tac >>
  drule compile_internal_prologue_args_shape >> strip_tac >>
  conj_tac >- (qexists_tac `vars` >> simp[] >> metis_tac[]) >>
  drule_all cs_extends_internal_entry_stages >> strip_tac >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  `added_insts st after = added_insts st reserved ++ added_insts reserved rb_end ++
    added_insts rb_end args_end ++ added_insts args_end pc_end ++ added_insts pc_end after` by
    (imp_res_tac cs_extends_trans >> imp_res_tac added_insts_append >> fs[APPEND_ASSOC]) >>
  simp[EVERY_APPEND] >> rpt conj_tac
  >- (qpat_x_assum `_ st = (imm,reserved)` mp_tac >>
      Cases_on `ctor /\ 0 < cap` >>
      simp[comp_bind_def, comp_return_def, added_insts_empty]
      >- (Cases_on `compile_fixed_region_with_id cap st` >> simp[] >> strip_tac >>
          gvs[] >> mp_tac (Q.INST [`len` |-> `cap`,`st` |-> `st`] index_fixed_region_emits) >>
          simp[EVERY_MEM]) >>
      strip_tac >> gvs[comp_return_def, added_insts_empty])
  >- (qpat_x_assum `_ reserved = (rb,rb_end)` mp_tac >>
      Cases_on `has_rb` >> simp[comp_bind_def, comp_return_def, added_insts_empty]
      >- (Cases_on `emit_op PARAM [Lit 0w] reserved` >> simp[] >> strip_tac >>
          gvs[] >> drule added_insts_emit_op >> strip_tac >> simp[mk_inst_def]) >>
      strip_tac >> gvs[comp_return_def, added_insts_empty])
  >- (mp_tac (Q.INST [`ce` |-> `ce`,`params` |-> `params`,
         `at` |-> `if has_rb then 1 else 0`,`st` |-> `rb_end`] index_prologue_argument_code) >>
      simp[])
  >- (drule added_insts_emit_op >> strip_tac >> simp[mk_inst_def]) >>
  qpat_x_assum `_ pc_end = ((),after)` mp_tac >>
  Cases_on `rt` >> simp[comp_return_def, added_insts_empty] >>
  Cases_on `ce.ce_returns_count = 0` >> simp[comp_return_def, added_insts_empty] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  TRY (strip_tac >> gvs[comp_return_def, added_insts_empty] >> NO_TAC) >>
  Cases_on `compile_alloc_buffer (type_memory_bytes ce x) pc_end` >>
  simp[] >> strip_tac >> gvs[] >> drule added_insts_allocate >> strip_tac >> simp[mk_inst_def]
QED

Triviality index_nonreentrant_lock:
  ci_mono st (SND (compile_nonreentrant_lock key trans view st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
    (added_insts st (SND (compile_nonreentrant_lock key trans view st)))
Proof
  conj_tac
  >- (Cases_on `trans` >> Cases_on `view` >>
      simp[contextTheory.compile_nonreentrant_lock_def] >>
      rpt (FIRST [CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return]),
        irule ci_mono_bind >> conj_tac, irule ci_mono_ignore_bind >> conj_tac, gen_tac])) >>
  strip_assume_tac code_prefix_frame_primitives >>
  `!op ops. symbolic_frame ^code_prefix_frame (emit_op op ops) /\
             symbolic_frame ^code_prefix_frame (emit_void op ops)` by
    simp[symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  irule opcode_preservation_invoke_suffix >>
  simp[symbolic_frame_nonreentrant_lock,
       no_invoke_opcode_rule loweringFunctionOpcodesTheory.opcode_every_nonreentrant_lock]
QED

val internal_index_body = ``\ce pc nr key trans view ss rt.
  do (if nr then compile_nonreentrant_lock key trans view else comp_return ());
     compile_stmts ce NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss;
     cs <- comp_get;
     (if block_is_terminated cs then comp_return () else
        do (if nr then compile_nonreentrant_unlock key trans view else comp_return ());
           (case rt of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] [])
        od);
     comp_return ()
  od``;

Triviality index_internal_body:
  ^contained_unit_invokes func Q
    (compile_stmts ce NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss) ==>
  ^contained_unit_invokes func Q (^internal_index_body ce pc nr key trans view ss rt)
Proof
  BETA_TAC >> strip_tac >> Cases_on `nr` >> Cases_on `rt` >>
  fs[] >>
  invoke_contained_steps_tac [index_nonreentrant_lock, return_emit_steps_invokes,
                            added_insts_comp_get_every] >>
  IF_CASES_TAC >> invoke_contained_steps_tac [return_emit_steps_invokes]
QED

Triviality index_internal_generator_with_env:
  (!vars rb pc imm. E (ce with <|ce_vars := vars; ce_return_buf := rb;
      ce_return_pc := SOME (PtrVar pc 0); ce_imm_alloca := imm; ce_alloca_locals := T|>)) /\
  (!inner. E inner ==>
    ^contained_unit_invokes func Q
      (compile_stmts inner NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss)) /\
  compile_internal_function ce params has_rb nr key trans view ctor cap ss rt entry = ((),after) /\
  fn_has_code entry after func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts entry after)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  ONCE_REWRITE_TAC [compile_internal_function_entry_factorization] >>
  simp_tac bool_ss [Once comp_bind_def] >>
  Cases_on `compile_internal_function_entry ce params has_rb ctor cap rt entry` >>
  PairCases_on `q` >> simp_tac std_ss [FST, SND, UNCURRY_DEF, LET_THM] >> disch_tac >>
  drule index_internal_prologue >> strip_tac >>
  `^contained_unit_invokes func Q
      (^internal_index_body (q0 with <|ce_imm_alloca := q2; ce_alloca_locals := T|>)
        q1 nr key trans view ss rt)` by
    (match_mp_tac index_internal_body >> BETA_TAC >>
     qpat_x_assum `!inner. _ ==> !st. ci_mono _ (SND (compile_stmts inner _ _ _ _)) /\ _`
       (qspec_then `q0 with <|ce_imm_alloca := q2; ce_alloca_locals := T|>` mp_tac) >>
     impl_tac
     >- (qpat_assum `q0 = _` SUBST1_TAC >>
         qpat_assum `!vars rb pc imm. _`
           (qspecl_then [`vars`,`rb`,`q1`,`q2`] mp_tac) >> simp[]) >>
     simp[]) >>
  pop_assum (mp_tac o Q.SPEC `r` o BETA_RULE) >> simp[] >> strip_tac >>
  `cs_extends r after` by fs[ci_mono_def] >>
  drule_all fn_has_code_split >> strip_tac >>
  drule_all added_insts_append >> simp[EVERY_APPEND] >>
  metis_tac[no_invoke_steps_imply_contained]
QED

Triviality index_internal_generator:
  ^index_environment tops deploy target ce /\
  (!inner. ^index_environment tops deploy target inner ==>
    ^contained_unit_invokes func Q
      (compile_stmts inner NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss)) /\
  compile_internal_function ce params has_rb nr key trans view ctor cap ss rt entry = ((),after) /\
  fn_has_code entry after func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts entry after)
Proof
  BETA_TAC >> strip_tac >>
  match_mp_tac (full_beta (Q.INST [`E` |-> `^index_environment tops deploy target`]
    index_internal_generator_with_env)) >>
  simp[]
QED

Triviality typed_internal_package_body:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  MEM src (FST (SND (classify_functions tops))) /\
  set_internal_package_target target (package_internal_fn tops tr keys deploy extent src) =
    (label,ce,params,has_rb,nr,key,trans,view,ctor,cap,ss,rt) ==>
  ^index_environment tops deploy target ce /\
  ?env src_ret next. env.fn_sigs = art.cta_fn_sigs /\ type_stmts env src_ret ss = SOME next
Proof
  BETA_TAC >> strip_tac >> PairCases_on `src` >>
  drule (iffLR (SPEC_ALL loweringShapePropsTheory.MEM_classify_internal)) >>
  strip_tac >> gvs[constSubstTheory.subst_consts_fn_def] >>
  qpat_x_assum `set_internal_package_target _ _ = _` mp_tac >>
  simp[package_internal_fn_def, set_internal_package_target_def,
       update_cenv_nonreentrant_def] >> strip_tac >>
  conj_tac
  >- (gvs[build_compile_env_def, LET_THM] >> rpt (pairarg_tac >> gvs[])) >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `Internal`,
    `env` |-> `function_entry_env art [(NONE,tops)] NONE Internal formals`]
    checked_compiled_function_typing)) >>
  simp[IS_SOME_EXISTS] >> metis_tac[]
QED

Triviality checked_index_in_packaged_internal:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (unit.cu_context,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn tops tr keys deploy extent) sources /\
  (!src. MEM src sources ==> MEM src (FST (SND (classify_functions tops)))) /\
  lowering_context_ok unit.cu_context /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops deploy target unit.cu_context nm) /\
  MEM func unit.cu_context.ctx_functions /\ func.fn_name <> entry_name /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> ^invoke_index_at func i) (fn_insts func)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks)` by
    (drule lowering_context_ok_bridge >> simp[EVERY_MEM, fn_labels_def] >> metis_tac[]) >>
  drule_all extract_internal_instruction_cut >> strip_tac >>
  qpat_x_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages` mp_tac >>
  simp[MEM_MAP, combinTheory.o_DEF] >> strip_tac >>
  rename1 `MEM src sources` >>
  `MEM src (FST (SND (classify_functions tops)))` by metis_tac[] >>
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _`
    (assume_tac o SYM) >>
  drule_all (BETA_RULE typed_internal_package_body) >> strip_tac >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  mp_tac (full_beta (Q.INST [`Q` |-> `^invoke_index_at func`, `tops` |-> `tops`,
    `deploy` |-> `deploy`, `target` |-> `target`, `func` |-> `func`, `ce` |-> `ce`,
    `params` |-> `params`, `has_rb` |-> `has_buf`, `nr` |-> `nr`, `key` |-> `key`,
    `trans` |-> `trans`, `view` |-> `view`, `ctor` |-> `ctor`, `cap` |-> `ilen`,
    `ss` |-> `ss`, `rt` |-> `ret`, `entry` |-> `entry`, `after` |-> `after`]
    index_internal_generator)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> strip_tac >>
      match_mp_tac (full_beta (Q.INST [`addr` |-> `addr`, `art` |-> `art`,
        `deploy` |-> `deploy`, `env` |-> `env`, `layouts` |-> `layouts`,
        `next` |-> `next`, `src_ret` |-> `src_ret`, `target` |-> `target`,
        `tops` |-> `tops`, `unit` |-> `unit`] checked_stmts_invoke_index)) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >> simp[]
QED

val user_parameter_suffix = ``
  !ce params has_buf nr key trans view ctor ilen ss ret_ty entry after cut users.
    compile_internal_function ce params has_buf nr key trans view ctor ilen
      ss ret_ty entry = ((),after) /\
    cs_extends entry cut /\ cs_extends cut after /\
    FILTER (\i. i.inst_opcode = PARAM) (added_insts entry cut) = users /\
    LENGTH users = (if has_buf then 1 else 0) + LENGTH params /\
    param_insts_from 0 users ==>
    EVERY (\i. i.inst_opcode <> PARAM) (added_insts cut after)
``;

Triviality checked_index_packages:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (unit.cu_context,data) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  ~internal_label_ok entry_name /\
  ALL_DISTINCT sources /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn tops tr keys deploy extent) sources /\
  (!src. MEM src sources ==> MEM src (FST (SND (classify_functions tops)))) /\
  lowering_context_ok unit.cu_context /\
  ^user_parameter_suffix ==>
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops deploy target unit.cu_context nm) /\
  (!func. MEM func unit.cu_context.ctx_functions /\ func.fn_name <> entry_name /\
    (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
      FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> ^invoke_index_at func i) (fn_insts func))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all checked_index_package_labels >> strip_tac >>
  `!nm. internal_label_ok nm ==> ^indexed_callee_package tops deploy target unit.cu_context nm` by
    (BETA_TAC >> gen_tac >> strip_tac >>
     `nm <> entry_name` by metis_tac[] >>
     match_mp_tac (full_beta (Q.INST [`entry_name` |-> `entry_name`,
       `packages` |-> `packages`, `start` |-> `start`, `final` |-> `final`,
       `data` |-> `data`, `key_map` |-> `keys`, `imm_extent` |-> `extent`,
       `sources` |-> `sources`, `use_trans` |-> `tr`] extracted_indexed_callee_package)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!nm. internal_label_ok nm ==> _` (assume_tac o full_beta) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  match_mp_tac (full_beta (Q.INST [`addr` |-> `addr`, `art` |-> `art`,
    `data` |-> `data`, `deploy` |-> `deploy`, `entry_name` |-> `entry_name`,
    `extent` |-> `extent`, `final` |-> `final`, `keys` |-> `keys`,
    `layouts` |-> `layouts`, `packages` |-> `packages`, `sources` |-> `sources`,
    `start` |-> `start`, `target` |-> `target`, `tops` |-> `tops`, `tr` |-> `tr`,
    `unit` |-> `unit`] checked_index_in_packaged_internal)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality checked_ordered_sources:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  classify_functions tops = (exts,ints,fb,ctor) ==>
  ALL_DISTINCT (order_internals (runtime_internal_order tops ints) ints) /\
  ALL_DISTINCT (order_internals (deploy_internal_order ctor ints) ints)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p)))) ints)` by
    (drule check_contract_function_names_distinct >>
     metis_tac[supported_names_internal_names_distinct, FST, SND]) >>
  drule ALL_DISTINCT_order_runtime_internals >>
  disch_then (qspec_then `tops` (assume_tac o MATCH_MP ALL_DISTINCT_MAP)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule (INST_TYPE [beta |-> ``:string``] ALL_DISTINCT_MAP) >>
  qexists_tac `\p. FST (SND (SND (SND p)))` >>
  irule ALL_DISTINCT_order_deploy_internals >> first_assum ACCEPT_TAC
QED

Triviality runtime_index_runner_cut:
  lower_vyper_runtime_unit tops rp = SOME unit ==>
  ?start final data action.
    compile_internal_fn_bodies
      (MAP (set_internal_package_target rp.rpol_target o
        package_internal_fn tops T (K global_nonreentrant_slot) F 0)
        (order_internals (runtime_internal_order tops (FST (SND (classify_functions tops))))
          (FST (SND (classify_functions tops))))) start = ((),final) /\
    extract_context_with_internals "__entry"
      (MAP (set_internal_package_target rp.rpol_target o
        package_internal_fn tops T (K global_nonreentrant_slot) F 0)
        (order_internals (runtime_internal_order tops (FST (SND (classify_functions tops))))
          (FST (SND (classify_functions tops))))) final = SOME (unit.cu_context,data) /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
    action (initial_compile_state "__entry") = ((),start) /\
    ((?groups fb. action = compile_generate_grouped_runtime groups [] fb /\
        groups = MAP (package_external_group tops rp.rpol_target T (K global_nonreentrant_slot))
          (FST (classify_functions tops)) /\
        fb = set_fallback_package_target rp.rpol_target
          (package_fallback_fn tops T (K global_nonreentrant_slot)
            (FST (SND (SND (classify_functions tops)))))) \/
     (?sels exts fb info. action = compile_generate_runtime sels exts [] fb Linear 0 0 [] info /\
        sels = build_selectors (type_env tops) (FST (classify_functions tops)) /\
        exts = MAP (set_external_package_target rp.rpol_target o
          package_external_fn tops T (K global_nonreentrant_slot)) (FST (classify_functions tops)) /\
        fb = set_fallback_package_target rp.rpol_target
          (package_fallback_fn tops T (K global_nonreentrant_slot)
            (FST (SND (SND (classify_functions tops)))))))
Proof
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_def, LET_THM, AllCaseEqs()] >>
  strip_tac
  >- (drule grouped_internal_run_labels >>
      simp[EVERY_MAP, package_external_group_labels] >> strip_tac >>
      qexistsl_tac [`start`, `final`, `data`,
        `compile_generate_grouped_runtime
          (MAP (package_external_group tops rp.rpol_target T (K global_nonreentrant_slot)) q) []
          (set_fallback_package_target rp.rpol_target
            (package_fallback_fn tops T (K global_nonreentrant_slot) r1))`] >>
      simp[])
  >> drule run_linear_lowering_index_cut >>
  simp[loweringShapePropsTheory.build_selectors_fn_labels] >> strip_tac >>
  qexistsl_tac [`start`, `final`, `data`] >> simp[] >>
  qpat_assum `compile_generate_runtime _ _ [] _ Linear _ _ _ _ _ = _`
    (exists_tac o rator o lhs o concl) >> simp[] >> disj2_tac >>
  qpat_assum `compile_generate_runtime _ _ [] _ Linear _ _ _ _ _ = _`
    (exists_tac o rand o rator o lhs o concl) >> REFL_TAC
QED

val stmt_no_param_suffix_theorem =
  GEN_ALL (REWRITE_RULE [state_inst_suffix_def] compile_stmts_no_param_suffix);
val stmt_no_param_suffix = concl stmt_no_param_suffix_theorem;

val parameter_free_suffix = ``\m:'a compiler.
  !st. cs_extends st (SND (m st)) /\
       EVERY (\i. ~is_param_opcode i.inst_opcode) (added_insts st (SND (m st)))``;

Triviality parameter_free_suffix_bind:
  ^parameter_free_suffix m /\ (!x. ^(inst [alpha |-> beta] parameter_free_suffix) (k x)) ==>
  ^(inst [alpha |-> beta] parameter_free_suffix) (comp_bind m k)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> Cases_on `m st` >>
  rename1 `m st = (x,mid)` >> simp[comp_bind_def] >>
  `cs_extends st mid /\ cs_extends mid (SND (k x mid))` by metis_tac[SND] >>
  drule_all added_insts_append >> simp[EVERY_APPEND] >>
  metis_tac[SND, cs_extends_trans]
QED

val parameter_free_suffix_bind_at =
  let
    val th = UNDISCH (full_beta parameter_free_suffix_bind)
  in DISCH (hd (hyp th)) (SPEC_ALL th) end;

Triviality parameter_free_suffix_primitives:
  ^parameter_free_suffix (comp_return v) /\
  ^(inst [alpha |-> ``:compile_state``] parameter_free_suffix) comp_get /\
  (~is_param_opcode opc ==> ^(inst [alpha |-> ``:unit``] parameter_free_suffix) (emit_inst opc ops outs)) /\
  ^(inst [alpha |-> ``:buffer``] parameter_free_suffix) (compile_alloc_buffer n)
Proof
  BETA_TAC >> simp[comp_return_def, comp_get_def, cs_extends_refl, added_insts_empty] >>
  conj_tac
  >- (strip_tac >> gen_tac >> Cases_on `emit_inst opc ops outs st` >>
      drule added_insts_emit_inst >> simp[mk_inst_def, ci_mono_def]) >>
  gen_tac >> Cases_on `compile_alloc_buffer n st` >>
  drule added_insts_allocate >> strip_tac >> fs[mk_inst_def, is_param_opcode_def, ci_mono_def]
QED

Triviality parameter_free_suffix_lock:
  ^(inst [alpha |-> ``:unit``] parameter_free_suffix) (compile_nonreentrant_lock key trans view) /\
  ^(inst [alpha |-> ``:unit``] parameter_free_suffix) (compile_nonreentrant_unlock key trans view)
Proof
  BETA_TAC >> strip_assume_tac code_prefix_frame_primitives >>
  `!op ops. symbolic_frame ^code_prefix_frame (emit_op op ops) /\
             symbolic_frame ^code_prefix_frame (emit_void op ops)` by
    simp[symbolic_frame_emit_op, symbolic_frame_emit_void] >>
  strip_assume_tac entryCompileIntervalsTheory.cs_appends_nonreentrant >>
  `!m (st:compile_state). cs_appends (m:unit compiler) ==> cs_extends st (SND (m st))` by
    (simp[cs_appends_def] >> rpt strip_tac >> Cases_on `m st` >> res_tac >> simp[]) >>
  conj_tac >> gen_tac >> conj_tac >>
  TRY (first_assum (irule_at Any) >> first_assum ACCEPT_TAC >> NO_TAC) >>
  irule (full_beta (Q.INST [`P` |-> `\opc. ~is_param_opcode opc`]
    opcode_preservation_suffix)) >>
  simp[symbolic_frame_nonreentrant_lock, symbolic_frame_nonreentrant_unlock] >>
  simp[is_param_opcode_iff,
    SIMP_RULE (srw_ss()) [is_param_opcode_iff, DISJ_IMP_THM, FORALL_AND_THM]
      (Q.INST [`prefix_len` |-> `0`, `P` |-> `\opc. ~is_param_opcode opc`]
        loweringFunctionOpcodesTheory.outcomes_free_nonreentrant)]
QED


Triviality parameter_free_statement_suffix:
  ^stmt_no_param_suffix ==>
  ^(inst [alpha |-> ``:unit``] parameter_free_suffix) (compile_stmts ce lc ty ss)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> conj_tac
  >- (mp_tac (Q.INST [`stmts` |-> `ss`] entryCompileIntervalsTheory.cs_appends_stmts) >>
      simp[cs_appends_def] >> strip_tac >> Cases_on `compile_stmts ce lc ty ss st` >>
      Cases_on `q` >> res_tac >> simp[]) >>
  simp[added_insts_def] >>
  first_assum (match_mp_tac o SPEC_ALL) >> simp[]
QED

Triviality internal_body_parameter_free:
  ^stmt_no_param_suffix ==>
  ^(inst [alpha |-> ``:unit``] parameter_free_suffix)
    (^internal_index_body ce pc nr key trans view ss rt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  strip_tac >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  Cases_on `nr` >> Cases_on `rt` >> simp[] >>
  rpt (FIRST [ho_match_mp_tac (full_beta parameter_free_suffix_bind) >> conj_tac,
    gen_tac, IF_CASES_TAC,
    ho_match_mp_tac parameter_free_suffix_bind_at >> conj_tac,
    CHANGED_TAC (simp[full_beta parameter_free_suffix_primitives,
      full_beta parameter_free_suffix_lock, is_param_opcode_def]),
    match_mp_tac (full_beta parameter_free_statement_suffix) >> first_assum ACCEPT_TAC])
QED

Triviality after_retpc_parameter_free:
  ^stmt_no_param_suffix /\
  compile_internal_function ce params rb nr key trans view ctor ilen ss rt entry = ((),after) ==>
  LENGTH (FILTER (\i. i.inst_opcode = PARAM) (added_insts entry after)) =
    (if rb then 1 else 0) + LENGTH params /\
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (added_insts entry after)) =
    (if rb then 1 else 0) + LENGTH params + 1
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) >>
  ONCE_REWRITE_TAC [compile_internal_function_entry_factorization] >>
  simp_tac bool_ss [Once comp_bind_def] >>
  Cases_on `compile_internal_function_entry ce params rb ctor ilen rt entry` >>
  PairCases_on `q` >> simp_tac std_ss [FST, SND, UNCURRY_DEF, LET_THM] >> disch_tac >>
  drule compile_internal_function_entry_stages >> strip_tac >>
  drule_all cs_extends_internal_entry_stages >> strip_tac >>
  `cs_extends r after /\
   EVERY (\i. ~is_param_opcode i.inst_opcode) (added_insts r after)` by
    (mp_tac (full_beta (Q.INST [`ce` |-> `q0 with <|ce_imm_alloca := q2; ce_alloca_locals := T|>`,
       `pc` |-> `q1`, `nr` |-> `nr`, `key` |-> `key`, `trans` |-> `trans`, `view` |-> `view`,
       `ss` |-> `ss`, `rt` |-> `rt`] internal_body_parameter_free)) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `r` mp_tac) >> simp[]) >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode) (added_insts pc_end r)` by
    (qpat_x_assum `_ pc_end = ((),r)` mp_tac >>
     Cases_on `rt` >> simp[comp_return_def, added_insts_empty] >>
     Cases_on `ce.ce_returns_count = 0` >> simp[comp_return_def, added_insts_empty] >>
     simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     TRY (strip_tac >> gvs[comp_return_def, added_insts_empty] >> NO_TAC) >>
     Cases_on `compile_alloc_buffer (type_memory_bytes ce x) pc_end` >>
     simp[] >> strip_tac >> gvs[] >>
     drule added_insts_allocate >> strip_tac >> simp[mk_inst_def, is_param_opcode_iff]) >>
  `added_insts entry after = added_insts entry reserved ++ added_insts reserved rb_end ++
      added_insts rb_end args_end ++ added_insts args_end pc_end ++
      added_insts pc_end r ++ added_insts r after` by
    (imp_res_tac cs_extends_trans >> imp_res_tac added_insts_append >> fs[APPEND_ASSOC]) >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode) (added_insts entry reserved)` by
    (qpat_x_assum `_ entry = (q2,reserved)` mp_tac >>
     Cases_on `ctor /\ 0 < ilen` >> simp[comp_bind_def, comp_return_def, added_insts_empty]
     >- (Cases_on `compile_fixed_region_with_id ilen entry` >> simp[] >> strip_tac >> gvs[] >>
         mp_tac (Q.INST [`len` |-> `ilen`, `st` |-> `entry`] index_fixed_region_emits) >>
         simp[EVERY_MEM] >> metis_tac[is_param_opcode_def]) >>
     strip_tac >> gvs[comp_return_def, added_insts_empty]) >>
  `?bufs. added_insts reserved rb_end = bufs /\
     EVERY (\i. i.inst_opcode = PARAM) bufs /\ LENGTH bufs = (if rb then 1 else 0)` by
    (qpat_x_assum `_ reserved = (rb',rb_end)` mp_tac >>
     Cases_on `rb` >> simp[comp_bind_def, comp_return_def, added_insts_empty]
     >- (Cases_on `emit_op PARAM [Lit 0w] reserved` >> simp[] >> strip_tac >> gvs[] >>
         drule added_insts_emit_op >> strip_tac >> simp[mk_inst_def]) >>
     strip_tac >> gvs[added_insts_empty]) >>
  pop_assum strip_assume_tac >>
  drule interleaved_prologue_user_params >> strip_tac >>
  drule compile_internal_prologue_args_shape >> strip_tac >>
  `same_blocks rb_end args_end` by simp[same_blocks_def] >>
  drule emitted_insts_same_blocks >> simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  strip_tac >>
  `FILTER (\i. is_param_opcode i.inst_opcode) new =
    FILTER (\i. i.inst_opcode = PARAM) new` by
    (simp[FILTER_EQ] >> gen_tac >> disch_tac >>
     qpat_x_assum `EVERY _ new` (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[is_param_opcode_iff] >> strip_tac >> simp[]) >>
  drule added_insts_emit_op >> strip_tac >>
  `!xs. EVERY (\i. ~is_param_opcode i.inst_opcode) xs ==>
    FILTER (\i. is_param_opcode i.inst_opcode) xs = [] /\
    FILTER (\i. i.inst_opcode = PARAM) xs = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
  imp_res_tac (ASSUME ``!xs. EVERY (\i. ~is_param_opcode i.inst_opcode) xs ==>
    FILTER (\i. is_param_opcode i.inst_opcode) xs = [] /\
    FILTER (\i. i.inst_opcode = PARAM) xs = []``) >>
  `FILTER (\i. i.inst_opcode = PARAM) bufs = bufs /\
    FILTER (\i. is_param_opcode i.inst_opcode) bufs = bufs` by
    (simp[FILTER_EQ_ID, EVERY_MEM, is_param_opcode_iff] >> fs[EVERY_MEM]) >>
  qpat_x_assum `added_insts entry after = _` SUBST1_TAC >>
  simp[FILTER_APPEND, mk_inst_def, is_param_opcode_def] >>
  qpat_assum `FILTER (\i. is_param_opcode i.inst_opcode) new = _` SUBST1_TAC >>
  simp[] >> Cases_on `rb` >> simp[] >> fs[]
QED

Triviality user_parameter_suffix_from_statements:
  ^stmt_no_param_suffix ==> ^user_parameter_suffix
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all after_retpc_parameter_free >> strip_tac >>
  drule_all added_insts_append >> strip_tac >>
  fs[FILTER_APPEND] >>
  qpat_x_assum `LENGTH (FILTER (\i. i.inst_opcode = PARAM) (added_insts cut after)) + LENGTH _ = _` mp_tac >>
  qpat_x_assum `FILTER _ (added_insts entry cut) = users` SUBST1_TAC >>
  simp[FILTER_EQ_NIL, EVERY_MEM]
QED

val physical_index_callees = ``\ctx.
  !nm callee. internal_label_ok nm /\
    lookup_function nm ctx.ctx_functions = SOME callee ==>
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) =
      LENGTH (fn_user_param_insts callee) + 1``;

Triviality internal_call_entry_parameter_count:
  ^stmt_no_param_suffix /\
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    ss ret entry = ((),after) /\
  fn_has_code entry after callee /\ entry.cs_current_insts = [] /\
  entry_block callee = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
  (!i. MEM i (fn_insts callee) ==> MEM i (added_insts entry after)) /\
  ALL_DISTINCT (fn_insts callee) ==>
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) =
    (if has_buf then 1 else 0) + LENGTH params + 1
Proof
  BETA_TAC >> strip_tac >>
  drule_all after_retpc_parameter_free >> strip_tac >>
  drule_all internal_function_parameter_prefix_with_retpc >> strip_tac >>
  `fn_entry_insts callee = bb.bb_instructions` by
    simp[callLayoutDefsTheory.fn_entry_insts_def] >>
  `ALL_DISTINCT (fn_entry_insts callee) /\
    (!i. MEM i (fn_entry_insts callee) ==> MEM i (fn_insts callee))` by
    (qpat_assum `fn_entry_insts callee = _` SUBST1_TAC >>
     Cases_on `callee.fn_blocks` >>
     gvs[entry_block_def, fn_insts_def, fn_insts_blocks_def, ALL_DISTINCT_APPEND]) >>
  `(if has_buf then 1 else 0) + LENGTH params + 1 <=
     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))` by
    (simp[FILTER_APPEND] >> decide_tac) >>
  `LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <=
     LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (added_insts entry after))` by
    (`ALL_DISTINCT (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))` by
       (irule FILTER_ALL_DISTINCT >> first_assum ACCEPT_TAC) >>
     pop_assum (fn th => PURE_REWRITE_TAC [GSYM (MATCH_MP ALL_DISTINCT_CARD_LIST_TO_SET th)]) >>
     irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `CARD (set (FILTER (\i. is_param_opcode i.inst_opcode) (added_insts entry after)))` >>
     simp_tac bool_ss [CARD_LIST_TO_SET] >>
     irule CARD_SUBSET >> simp_tac (srw_ss()) [SUBSET_DEF, MEM_FILTER] >>
     metis_tac[]) >>
  irule arithmeticTheory.LESS_EQUAL_ANTISYM >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (added_insts entry after)) = _`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  first_assum ACCEPT_TAC
QED

Triviality checked_index_physical_parameter_count:
  ^stmt_no_param_suffix /\ lowering_context_ok ctx /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops deploy target ctx nm) ==>
  ^physical_index_callees ctx
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!nm. internal_label_ok nm ==> _` (qspec_then `nm` mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `callee` mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac >>
  `ALL_DISTINCT (fn_insts callee)` by
    (`MEM callee ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
     drule lowering_context_ok_static_integrity >> strip_tac >>
     drule_all ctx_inst_ids_distinct_fn >> disch_then (irule o MATCH_MP ALL_DISTINCT_MAP)) >>
  drule_all internal_call_entry_parameter_count >> simp[]
QED

Triviality register_decoder_no_invoke_guarded:
  (opc = CALLDATALOAD \/ opc = DLOAD) ==>
  ^contained_unit_invokes_guarded func Q (compile_abi_decode_to_buf dst src opc bop hi info)
Proof
  BETA_TAC >> disch_tac >> gen_tac >>
  conj_tac >- simp[cj 1 ci_mono_compile_abi_decode] >>
  strip_tac >>
  `!l. EVERY (\i. i.inst_opcode <> INVOKE) l ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i) l` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  first_x_assum irule >>
  irule (full_beta (Q.INST [`P` |-> `\opc. opc <> INVOKE`] opcode_preservation_suffix)) >>
  simp[code_prefix_frame_abi_steps] >>
  qpat_x_assum `opc = _ \/ _` strip_assume_tac >> gvs[no_invoke_opcode_rule outcomes_free_abi_decode]
QED

val register_decoder_no_invoke = contained_guard `F` register_decoder_no_invoke_guarded;

Triviality register_abi_no_invoke_guarded:
  (opc = CALLDATALOAD \/ opc = DLOAD) ==>
  ^(inst [alpha |-> ``:compile_env``] contained_invokes_guarded) func Q
    (compile_register_abi_arg ce name prim dyn info sz off opc hi adj)
Proof
  BETA_TAC >> strip_tac >> gvs[compile_register_abi_arg_def,
    compile_abi_arg_ptr_guard_def] >>
  stmt_contained_steps_tac [BETA_RULE register_decoder_no_invoke_guarded] >>
  IF_CASES_TAC >>
  stmt_contained_steps_tac [BETA_RULE register_decoder_no_invoke_guarded] >>
  FIRST (map (fn opc => MATCH_ACCEPT_TAC
    (cj 2 (SPEC_ALL (SIMP_RULE (srw_ss()) []
      (full_beta (Q.INST [`opc` |-> opc] register_decoder_no_invoke_guarded))))))
    [`CALLDATALOAD`, `DLOAD`])
QED

val register_abi_no_invoke = contained_guard `F` register_abi_no_invoke_guarded;

Triviality register_positional_no_invoke_guarded:
  !args ce off. ^(inst [alpha |-> ``:compile_env``] contained_invokes_guarded) func Q
    (compile_register_positional_args ce args off)
Proof
  BETA_TAC >> Induct >> simp[compile_register_positional_args_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_register_positional_args_def] >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  stmt_contained_steps_tac [BETA_RULE register_abi_no_invoke_guarded] >>
  MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (SIMP_RULE (srw_ss()) []
    (full_beta (Q.INST [`opc` |-> `CALLDATALOAD`] register_abi_no_invoke_guarded)))))
QED

val register_positional_no_invoke = contained_guard `F` register_positional_no_invoke_guarded;

Triviality register_constructor_no_invoke_guarded:
  !args ce off sz. ^(inst [alpha |-> ``:compile_env``] contained_invokes_guarded) func Q
    (compile_register_constructor_args ce args off sz)
Proof
  BETA_TAC >> Induct >> simp[compile_register_constructor_args_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_register_constructor_args_def] >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  stmt_contained_steps_tac [BETA_RULE register_abi_no_invoke_guarded] >>
  MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (SIMP_RULE (srw_ss()) []
    (full_beta (Q.INST [`opc` |-> `DLOAD`] register_abi_no_invoke_guarded)))))
QED

val register_constructor_no_invoke = contained_guard `F` register_constructor_no_invoke_guarded;

Triviality guarded_body_index:
  ^contained_unit_invokes func Q
    (compile_stmts ce NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss) ==>
  ^contained_unit_invokes func Q (compile_guarded_body ce nr key trans view ss rt)
Proof
  BETA_TAC >> strip_tac >> Cases_on `nr` >> Cases_on `rt` >>
  fs[compile_guarded_body_def] >>
  invoke_contained_steps_tac [index_nonreentrant_lock, return_emit_steps_invokes,
                            added_insts_comp_get_every] >>
  IF_CASES_TAC >> invoke_contained_steps_tac [return_emit_steps_invokes]
QED

Triviality fallback_body_index:
  ^contained_unit_invokes func Q
    (compile_stmts ce NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss) ==>
  ^contained_unit_invokes func Q (compile_fallback_body ce pay nr key trans view ss rt)
Proof
  BETA_TAC >> strip_tac >>
  drule (full_beta guarded_body_index) >> strip_tac >>
  Cases_on `pay` >> simp[compile_fallback_body_def] >>
  invoke_contained_steps_tac []
QED


Triviality external_body_index:
  (!vars. ^contained_unit_invokes func Q
    (compile_stmts (ce with ce_vars := vars) NoLoop
      (case rt of NONE => BaseT BoolT | SOME ty => ty) ss)) ==>
  ^contained_unit_invokes func Q (compile_external_function_body ce args nr key trans view ss rt)
Proof
  BETA_TAC >> strip_tac >> gen_tac >>
  Cases_on `compile_register_positional_args ce args 4 st` >>
  drule entryStateRelTheory.compile_register_positional_args_cenv >> strip_tac >>
  simp[compile_external_function_body_def, comp_bind_def] >>
  match_mp_tac (Q.INST [`b` |-> `r:compile_state`] added_insts_contained_join) >>
  mp_tac (Q.SPECL [`args`,`ce`,`4`,`st`] (full_beta register_positional_no_invoke)) >>
  simp[] >> strip_tac >>
  mp_tac (full_beta (Q.INST [`ce` |-> `q:compile_env`] guarded_body_index)) >>
  impl_tac
  >- (qpat_assum `q = ce with ce_vars := _` SUBST1_TAC >>
      qpat_assum `!vars. _` (qspec_then `q.ce_vars` (ACCEPT_TAC o full_beta))) >>
  disch_then (qspec_then `r` strip_assume_tac) >> simp[]
QED


Triviality index_entry_checks:
  ^contained_unit_invokes func Q (compile_entry_checks mincd pay)
Proof
  BETA_TAC >> Cases_on `pay` >> Cases_on `mincd > 4` >>
  simp[compile_entry_checks_def] >> invoke_contained_steps_tac []
QED

Triviality index_external_selector_case:
  ^contained_unit_invokes func Q action ==>
  ^contained_unit_invokes func Q (compile_selector_case mid sel lbl action)
Proof
  BETA_TAC >> strip_tac >> simp[compile_selector_case_def] >>
  invoke_contained_steps_tac []
QED

Triviality index_linear_dispatch_prefix:
  ^contained_operand_invokes func Q (compile_linear_dispatch_prefix fb)
Proof
  BETA_TAC >> simp[compile_linear_dispatch_prefix_def] >>
  invoke_contained_steps_tac []
QED

Triviality index_external_fn_body:
  ^contained_unit_invokes func Q (compile_external_function_body ce args nr key trans view ss rt) ==>
  ^contained_unit_invokes func Q (compile_external_fn_body (ce,args,mincd,pay,nr,key,trans,view,ss,rt))
Proof
  BETA_TAC >> strip_tac >> simp[compile_external_fn_body_def] >>
  invoke_contained_steps_tac [BETA_RULE index_entry_checks] >>
  MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (full_beta index_entry_checks)))
QED

Triviality index_linear_fn_checks:
  EVERY (\p. ^contained_unit_invokes func Q (compile_external_fn_body (SND p))) exts ==>
  !sels. ^contained_unit_invokes func Q (compile_linear_fn_checks mid sels exts)
Proof
  BETA_TAC >> strip_tac >> Induct >>
  simp[compile_linear_fn_checks_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >>
  PURE_ONCE_REWRITE_TAC [compile_linear_fn_checks_def] >>
  Cases_on `ALOOKUP exts h1` >> simp[]
  >- invoke_contained_steps_tac [] >>
  `!st. ci_mono st (SND (compile_external_fn_body x st)) /\
    (fn_has_code st (SND (compile_external_fn_body x st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_external_fn_body x st))))` by
    (drule ALOOKUP_MEM >> strip_tac >> gen_tac >>
     qpat_x_assum `EVERY _ exts` (qspec_then `(h1,x)` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[EVERY_MEM] >>
     disch_then (qspecl_then [`st`] mp_tac) >> simp[]) >>
  drule (full_beta (Q.INST [`sel` |-> `h0:num`, `lbl` |-> `h1:string`] index_external_selector_case)) >> strip_tac >>
  invoke_contained_steps_tac []
QED

val index_fallback_action = ``\fb.
  case fb of NONE => compile_empty_revert
   | SOME (ce,pay,nr,key,trans,view,ss,rt) =>
       compile_fallback_body ce pay nr key trans view ss rt``;

Triviality index_runtime_linear:
  EVERY (\p. ^contained_unit_invokes func Q (compile_external_fn_body (SND p))) exts /\
  ^contained_unit_invokes func Q (^index_fallback_action fb) ==>
  ^contained_unit_invokes func Q (compile_generate_runtime sels exts [] fb Linear bc md db info)
Proof
  BETA_TAC >> strip_tac >> drule (full_beta index_linear_fn_checks) >> strip_tac >>
  simp[compile_generate_runtime_def, compile_internal_fn_bodies_def] >>
  invoke_contained_steps_tac [BETA_RULE index_linear_dispatch_prefix] >>
  MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (full_beta index_linear_dispatch_prefix)))
QED


Triviality typed_fallback_package_body:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  set_fallback_package_target target
    (package_fallback_fn tops tr keys (FST (SND (SND (classify_functions tops))))) =
    SOME (ce,pay,nr,key,trans,view,ss,rt) ==>
  ^index_environment tops F target ce /\
  ?env src_ret next. env.fn_sigs = art.cta_fn_sigs /\ type_stmts env src_ret ss = SOME next
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `FST (SND (SND (classify_functions tops)))` >>
  gvs[package_fallback_fn_def,set_fallback_package_target_def] >>
  PairCases_on `x` >>
  drule loweringShapePropsTheory.classify_functions_fallback_mem >>
  strip_tac >> gvs[constSubstTheory.subst_consts_fn_def, package_fallback_fn_def,
    set_fallback_package_target_def, update_cenv_nonreentrant_def] >>
  conj_tac
  >- (Cases_on `x6 = NoneT` >>
      gvs[update_cenv_ret_abi_def,build_compile_env_def, LET_THM] >>
      rpt (pairarg_tac >> gvs[])) >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `External`,
    `env` |-> `function_entry_env art [(NONE,tops)] NONE External formals`]
    checked_compiled_function_typing)) >>
  simp[IS_SOME_EXISTS] >> metis_tac[]
QED

val runtime_invoke_index_at = subst [``deploy:bool`` |-> ``F``] invoke_index_at;

Triviality runtime_index_fallback:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops F target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) /\
  fb = set_fallback_package_target target
    (package_fallback_fn tops tr keys (FST (SND (SND (classify_functions tops))))) ==>
  ^contained_unit_invokes func (^runtime_invoke_index_at func) (^index_fallback_action fb)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `fb` >> simp_tac bool_ss [optionTheory.option_case_def]
  >- (simp[compile_empty_revert_def] >> invoke_contained_steps_tac []) >>
  PairCases_on `x` >> simp_tac bool_ss [pair_case_thm, UNCURRY, FST, SND] >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [`Q` |-> `^runtime_invoke_index_at func`] fallback_body_index))) >>
  `?env src_ret next.
    ^index_environment tops F target x0 /\ env.fn_sigs = art.cta_fn_sigs /\
    type_stmts env src_ret x6 = SOME next` by
    (qpat_x_assum `SOME _ = _` (assume_tac o GSYM) >>
     drule_all (full_beta typed_fallback_package_body) >> metis_tac[]) >>
  pop_assum (strip_assume_tac o full_beta) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [`ce` |-> `x0`, `deploy` |-> `F`,
    `addr` |-> `addr`, `art` |-> `art`, `env` |-> `env`,
    `layouts` |-> `layouts`, `next` |-> `next`, `src_ret` |-> `src_ret`,
    `target` |-> `target`, `tops` |-> `tops`, `unit` |-> `unit`] checked_stmts_invoke_index))) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [] o full_beta) >>
  fs[]
QED


Triviality call_free_expression_index:
  ~supported_expr_exists ^default_excluded_root e ==>
  ^contained_value_invokes func Q (compile_expr ce ty e)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `K T:compile_env -> bool`,
    `R` |-> `^default_excluded_root`] contained_expr_invokes_mutual)) >>
  simp[combinTheory.K_THM, expr_call_root_def] >>
  disch_then (qspecl_then [`ce`,`ty`,`e`] mp_tac o cj 1) >>
  PURE_REWRITE_TAC [GSYM expr_call_root_def, ETA_AX] >>
  fs[supported_expr_exists_disj]
QED

Triviality index_init_kwargs:
  !vars off n. EVERY (\(name:string,_,ty,e). ^contained_value_invokes func Q (compile_expr ce ty e)) vars ==>
    ^contained_unit_invokes func Q (compile_init_kwargs ce vars off n (hi:operand))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct >>
  simp[compile_init_kwargs_def, added_insts_return_every] >>
  qx_gen_tac `item` >> PairCases_on `item` >> rpt gen_tac >> strip_tac >>
  fs[pair_case_thm, UNCURRY] >>
  PURE_ONCE_REWRITE_TAC [compile_init_kwargs_def] >>
  Cases_on `n = 0` >> simp[]
  >- (`^contained_operand_invokes func Q (lower_value compile_expr ce item2 item3)` by
       (BETA_TAC >> irule (full_beta contained_lower_value_invokes) >> first_assum (ACCEPT_TAC o full_beta)) >>
      pop_assum (assume_tac o full_beta) >>
      rpt (FIRST [CHANGED_TAC (invoke_contained_steps_tac (return_emit_steps_invokes ::
        ci_mono_compile_store_bytestring ::
        MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 2 staging_steps_no_invoke)) ::
        store_and_unwrap_contained)),
                   IF_CASES_TAC])) >>
  PURE_REWRITE_TAC [compile_abi_arg_ptr_guard_def] >>
  rpt (FIRST [CHANGED_TAC (invoke_contained_steps_tac
         [BETA_RULE register_decoder_no_invoke]), IF_CASES_TAC]) >>
  MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (SIMP_RULE (srw_ss()) []
    (full_beta (Q.INST [`opc` |-> `CALLDATALOAD`] register_decoder_no_invoke)))))
QED

Triviality index_create_kwarg_allocas:
  !specs. ^(inst [alpha |-> ``:(string # operand # type # expr) list``] contained_invokes)
    func Q (compile_create_kwarg_allocas ce specs)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct >> simp[compile_create_kwarg_allocas_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >>
  invoke_contained_steps_tac []
QED

Triviality index_group_entries:
  EVERY (\(name:string,_,ty,e). ^contained_value_invokes func Q
    (compile_expr common.ec_env ty e)) vars ==>
  !entries. ^contained_unit_invokes func Q (compile_group_entries mid entries common vars off)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!n. ^contained_unit_invokes func Q
       (compile_entry_point_kwargs common.ec_env vars off n common.ec_common_label)` by
    (BETA_TAC >> gen_tac >> simp[compile_entry_point_kwargs_def] >>
     mp_tac (full_beta (Q.INST [`ce` |-> `common.ec_env`, `hi` |-> `Lit 0w`] index_init_kwargs)) >>
     simp[] >> disch_then (qspecl_then [`vars`,`off`,`n`] mp_tac) >>
     simp[] >> strip_tac >> invoke_contained_steps_tac []) >>
  pop_assum (assume_tac o full_beta) >>
  Induct >> simp[compile_group_entries_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >>
  PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  ho_match_mp_tac added_insts_contained_ignore >>
  conj_tac >-
    (match_mp_tac (full_beta index_external_selector_case) >>
     invoke_contained_steps_tac [BETA_RULE index_entry_checks] >>
     MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (full_beta index_entry_checks)))) >>
  first_assum ACCEPT_TAC
QED


val index_external_job_action = ``\job.
  case job of
  | ExternalLegacyJob package => compile_external_fn_body (SND package)
  | ExternalCommonJob common vars =>

         compile_common_function_body common.ec_env common.ec_pos_args vars
           common.ec_nonreentrant common.ec_nkey common.ec_transient
           common.ec_view common.ec_body common.ec_return
      ``;

val index_job_ok = ``\func Q job.
  ^contained_unit_invokes func Q (^index_external_job_action job)``;

Triviality index_external_jobs:
  !jobs. EVERY (^index_job_ok func Q) jobs ==>
    ^contained_unit_invokes func Q (compile_external_jobs jobs)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct >> simp[compile_external_jobs_def, added_insts_return_every] >>
  gen_tac >> Cases_on `h` >> simp[compile_external_jobs_def] >> strip_tac >>
  TRY (Cases_on `p` >> fs[compile_external_fn_bodies_def]) >>
  invoke_contained_steps_tac []
QED

val index_group_ok = ``\func Q group.
  case group of
    ExternalSingle selector package =>
      ^contained_unit_invokes func Q (compile_external_fn_body (SND package))
  | ExternalDefaults common entries specs off =>
      EVERY (\(name:string,ty,e). ~supported_expr_exists ^default_excluded_root e) specs /\
      (!vars. ^index_job_ok func Q (ExternalCommonJob common vars))``;

val index_group_coverage = ``\func Q group.
  case group of
    ExternalSingle selector package =>
      ^contained_unit_invokes func Q (compile_external_fn_body (SND package))
  | ExternalDefaults common entries specs off =>
      EVERY (\(name:string,ty,e). ^contained_value_invokes func Q
        (compile_expr common.ec_env ty e)) specs /\
      (!vars. ^index_job_ok func Q (ExternalCommonJob common vars))``;

Triviality kwarg_allocas_index_rows:
  EVERY (\(name:string,ty,e). ^contained_value_invokes func Q (compile_expr ce ty e)) specs /\
  compile_create_kwarg_allocas ce specs st = (vars,after) ==>
  EVERY (\(name:string,_,ty,e). ^contained_value_invokes func Q (compile_expr ce ty e)) vars
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  drule compile_create_kwarg_allocas_preserves_specs >>
  disch_then (mp_tac o full_beta o AP_TERM
    ``EVERY (\(name:string,ty:type,e). ^contained_value_invokes func Q (compile_expr ce ty e))``) >>
  fs[EVERY_MAP, combinTheory.o_DEF, FORALL_PROD, EVERY_MEM] >> metis_tac[]
QED

Triviality index_dispatch_group_actions:
  !groups. EVERY (^index_group_coverage func Q) groups ==>
    ^(inst [alpha |-> ``:external_job list``] contained_invokes)
      func Q (compile_external_groups mid groups) /\
    (!st. EVERY (^index_job_ok func Q) (FST (compile_external_groups mid groups st)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct >> simp[compile_external_groups_def, added_insts_return_every, comp_return_def, ci_mono_refl, added_insts_empty] >>
  gen_tac >> Cases_on `h` >> simp[compile_external_groups_def] >> strip_tac
  >- (qmatch_goalsub_rename_tac `compile_external_groups _ (ExternalSingle sel pkg::_)` >>
      PairCases_on `sel` >> Cases_on `pkg` >>
      fs[compile_external_groups_def] >> conj_tac
      >- (ho_match_mp_tac added_insts_contained_ignore >> simp[] >>
          match_mp_tac (full_beta index_external_selector_case) >> first_assum ACCEPT_TAC) >>
      simp[comp_ignore_bind_def, comp_bind_def] >>
      gen_tac >>
      rpt (pairarg_tac >> fs[])) >>
  conj_tac
  >- (gen_tac >> simp_tac bool_ss [comp_bind_def] >>
      Cases_on `compile_create_kwarg_allocas e.ec_env l0 st` >> simp[] >>
      `ci_mono st r /\ (fn_has_code st r func ==> EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts st r))` by
        (mp_tac (Q.SPECL [`l0`,`st`]
          (full_beta (Q.INST [`ce` |-> `e.ec_env`] index_create_kwarg_allocas))) >> simp[]) >>
      match_mp_tac (Q.INST [`b` |-> `r:compile_state`] added_insts_contained_join) >> simp[] >>
      `EVERY (\(name:string,_,ty,v). ^contained_value_invokes func Q
         (compile_expr e.ec_env ty v)) q` by
        (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
         match_mp_tac (full_beta (Q.INST [`ce` |-> `e.ec_env`,`specs` |-> `l0`,
           `st` |-> `st`,`after` |-> `r`]
           kwarg_allocas_index_rows)) >> simp[]) >>
      pop_assum (assume_tac o full_beta) >>
      mp_tac (full_beta (Q.INST [`common` |-> `e`,`vars` |-> `q`,
        `off` |-> `n`] index_group_entries)) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then (strip_assume_tac o Q.SPEC `l`) >>
      `^(inst [alpha |-> ``:external_job list``] contained_invokes) func Q
         (do compile_group_entries mid l e q n;
             jobs <- compile_external_groups mid groups;
             comp_return (ExternalCommonJob e q::jobs) od)` by
        (BETA_TAC >> invoke_contained_steps_tac []) >>
      pop_assum (qspec_then `r` strip_assume_tac o full_beta) >> simp[]) >>
  gen_tac >> simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >>
  rename1 `compile_external_groups mid groups before_jobs = (jobs,_)` >>
  qpat_x_assum `!s. EVERY _ (FST (compile_external_groups _ _ s))`
    (qspec_then `before_jobs` mp_tac) >> simp[]
QED


Triviality index_group_dispatch_linear:
  EVERY (^index_group_coverage func Q) groups ==>
  ^(inst [alpha |-> ``:external_job list``] contained_invokes) func Q
    (compile_group_dispatch_linear groups fb) /\
  (!st. EVERY (^index_job_ok func Q) (FST (compile_group_dispatch_linear groups fb st)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (Q.GEN `mid` (Q.SPEC `groups` (full_beta index_dispatch_group_actions))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => MAP_EVERY (ASSUME_TAC o Q.GEN `mid`) (CONJUNCTS (Q.SPEC `mid` th))) >>
  PURE_REWRITE_TAC [compile_group_dispatch_linear_def] >>
  conj_tac
  >- (invoke_contained_steps_tac [BETA_RULE index_linear_dispatch_prefix] >>
      MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (full_beta index_linear_dispatch_prefix)))) >>
  gen_tac >> simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >>
  rename1 `compile_external_groups mid groups before_jobs = (jobs,_)` >>
  qpat_x_assum `!mid s. EVERY _ (FST (compile_external_groups _ _ s))`
    (qspecl_then [`mid`, `before_jobs`] mp_tac) >> simp[]
QED

Triviality index_runtime_grouped_with_coverage:
  EVERY (^index_group_coverage func Q) groups /\
  ^contained_unit_invokes func Q (^index_fallback_action fb) ==>
  ^contained_unit_invokes func Q (compile_generate_grouped_runtime groups [] fb)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_generate_grouped_runtime_def,compile_internal_fn_bodies_def] >>
  ho_match_mp_tac added_insts_contained_bind >> conj_tac
  >- simp[added_insts_fresh_label_every] >>
  qx_gen_tac `fallback_lbl` >> gen_tac >>
  mp_tac (full_beta (Q.INST [`fb` |-> `fallback_lbl:string`] index_group_dispatch_linear)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  Cases_on `compile_group_dispatch_linear groups fallback_lbl st` >>
  disch_then (CONJUNCTS_THEN (qspec_then `st` mp_tac)) >>
  simp[comp_bind_def] >> rpt (disch_then strip_assume_tac) >>
  match_mp_tac (Q.INST [`b` |-> `r:compile_state`] added_insts_contained_join) >>
  simp[] >>
  `!s. ci_mono s (SND (compile_external_jobs q s)) /\
       (fn_has_code s (SND (compile_external_jobs q s)) func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
          (added_insts s (SND (compile_external_jobs q s))))` by
     (match_mp_tac (SPEC_ALL (full_beta index_external_jobs)) >> first_assum ACCEPT_TAC) >>
  `^contained_unit_invokes func Q
    (do compile_external_jobs q; new_block fallback_lbl;
        ^index_fallback_action fb; _ <- comp_return (); comp_return () od)` by
    (BETA_TAC >> invoke_contained_steps_tac []) >>
  pop_assum (qspec_then `r` mp_tac o full_beta) >> simp[]
QED
Triviality index_runtime_grouped:
  EVERY (^index_group_ok func Q) groups /\
  ^contained_unit_invokes func Q (^index_fallback_action fb) ==>
  ^contained_unit_invokes func Q (compile_generate_grouped_runtime groups [] fb)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta index_runtime_grouped_with_coverage) >> simp[] >>
  qpat_x_assum `EVERY _ groups` mp_tac >>
  simp_tac bool_ss [EVERY_MEM] >> disch_tac >>
  qx_gen_tac `g` >> disch_tac >>
  qpat_x_assum `!h. MEM h groups ==> _` (fn th =>
    qpat_assum `MEM g groups` (mp_tac o MATCH_MP (Q.SPEC `g` th))) >>
  Cases_on `g` >> PURE_REWRITE_TAC [external_group_case_def] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV)
  >- (strip_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> conj_tac
  >- (PURE_REWRITE_TAC [EVERY_MEM] >>
      qx_gen_tac `spec` >> PairCases_on `spec` >> strip_tac >>
      simp_tac bool_ss [UNCURRY] >>
      match_mp_tac (SIMP_RULE bool_ss [EVERY_MEM] (full_beta call_free_expression_index)) >>
      fs[EVERY_MEM, FORALL_PROD] >> res_tac) >>
  simp[external_job_case_def] >> fs[external_job_case_def]
QED

Triviality subst_consts_expr_no_calls:
  (!env e.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_expr_exists ^default_excluded_root e ==>
    ~supported_expr_exists ^default_excluded_root (subst_consts_expr env e)) /\
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_target_exists ^default_excluded_root t ==>
    ~supported_target_exists ^default_excluded_root (subst_consts_btarget env t)) /\
  (!env es.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_exprs_exists ^default_excluded_root es ==>
    ~supported_exprs_exists ^default_excluded_root (subst_consts_exprs env es)) /\
  (!env opt.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_opt_exists ^default_excluded_root opt ==>
    ~supported_opt_exists ^default_excluded_root (subst_consts_opt env opt)) /\
  (!env fs.
    (!id r. ALOOKUP env id = SOME r ==>
      ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_fields_exists ^default_excluded_root fs ==>
    ~supported_fields_exists ^default_excluded_root (subst_consts_fields env fs))
Proof
  BETA_TAC >> ho_match_mp_tac subst_consts_expr_ind >>
  simp[subst_consts_expr_def, supported_expr_exists_def, expr_call_root_def,
        expr_short_builtin_root_def] >>
  rpt strip_tac >> gvs[] >> TRY (res_tac >> NO_TAC)
  >- (Cases_on `ns` >> simp[subst_consts_expr_def, supported_expr_exists_def,
        expr_call_root_def,
        expr_short_builtin_root_def] >> Cases_on `ALOOKUP env id` >>
        gvs[supported_expr_exists_def, expr_call_root_def,
        expr_short_builtin_root_def] >> metis_tac[])
  >> res_tac >> gvs[] >> metis_tac[]
QED

Triviality subst_consts_target_no_calls:
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_assignment_exists ^default_excluded_root t ==>
    ~supported_assignment_exists ^default_excluded_root (subst_consts_target env t)) /\
  (!env ts.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_assignments_exists ^default_excluded_root ts ==>
    ~supported_assignments_exists ^default_excluded_root (subst_consts_targets env ts))
Proof
  BETA_TAC >> ho_match_mp_tac subst_consts_target_ind >>
  simp[subst_consts_target_def, supported_assignment_exists_def] >>
  metis_tac[subst_consts_expr_no_calls]
QED



Triviality subst_consts_error_no_calls:
  (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists ^default_excluded_root r) /\
  ~EXISTS (supported_expr_exists ^default_excluded_root) (custom_error_exprs err) ==>
  ~EXISTS (supported_expr_exists ^default_excluded_root)
    (custom_error_exprs (subst_consts_error env err))
Proof
  BETA_TAC >> Cases_on `err` >>
  pure_rewrite_tac[subst_consts_error_def, custom_error_exprs_def, EXISTS_APPEND] >>
  pure_rewrite_tac[EXISTS_MAP, combinTheory.o_DEF] >>
  rpt strip_tac >>
  imp_res_tac (SIMP_RULE std_ss
    [supported_exprs_exists_every, supported_fields_exists_every,
     EXISTS_MAP, combinTheory.o_DEF] subst_consts_expr_no_calls) >>
  metis_tac[]
QED

Triviality subst_consts_stmt_no_calls:
  (!env s.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_stmt_expr_exists ^default_excluded_root s ==>
    ~supported_stmt_expr_exists ^default_excluded_root (subst_consts_stmt env s)) /\
  (!env ss.
    (!id r. ALOOKUP env id = SOME r ==> ~supported_expr_exists ^default_excluded_root r) ==>
    ~supported_stmts_expr_exists ^default_excluded_root ss ==>
    ~supported_stmts_expr_exists ^default_excluded_root (subst_consts_stmts env ss))
Proof
  BETA_TAC >> ho_match_mp_tac subst_consts_stmt_ind >>
  simp[subst_consts_stmt_def, supported_stmt_expr_exists_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >> gvs[subst_consts_iter_def, subst_consts_areason_def, subst_consts_rreason_def,
         supported_iterator_exists_def, supported_assert_exists_def,
         supported_raise_exists_def, AllCaseEqs()]
  >> imp_res_tac subst_consts_expr_no_calls
  >> imp_res_tac subst_consts_target_no_calls >> gvs[]
  >- (Cases_on `it` >> gvs[subst_consts_iter_def, supported_iterator_exists_def] >> metis_tac[])
  >~ [`supported_assert_exists ^default_excluded_root (subst_consts_areason env r)`]
  >- (Cases_on `r` >>
      rule_assum_tac (PURE_REWRITE_RULE [supported_assert_exists_def]) >>
      pure_rewrite_tac[subst_consts_areason_def, supported_assert_exists_def] >>
      rpt strip_tac >>
      imp_res_tac subst_consts_expr_no_calls >> metis_tac[subst_consts_error_no_calls])
  >~ [`supported_raise_exists ^default_excluded_root (subst_consts_rreason env r)`]
  >- (Cases_on `r` >>
      rule_assum_tac (PURE_REWRITE_RULE [supported_raise_exists_def]) >>
      pure_rewrite_tac[subst_consts_rreason_def, supported_raise_exists_def] >>
      rpt strip_tac >>
      imp_res_tac subst_consts_expr_no_calls >> metis_tac[subst_consts_error_no_calls])
  >> metis_tac[]
QED



Triviality runtime_constant_avoids_calls:
  runtime_constant_expr mods e ==> ~supported_expr_exists expr_call_root e
Proof
  strip_tac >> match_mp_tac (Q.SPEC `expr_call_root` (cj 1 runtime_constant_expr_avoids_call)) >>
  simp[]
QED

Triviality checked_const_replacements_avoid_calls:
  check_contract deploy layouts addr [(NONE,tops)] = SOME art /\
  ALOOKUP (module_consts_env tops []) id = SOME e ==>
  ~supported_expr_exists ^default_excluded_root e
Proof
  BETA_TAC >> strip_tac >>
  `ALOOKUP [(NONE:num option,tops)] NONE = SOME tops` by simp[] >>
  drule_all checked_module_consts_env_replacement_constant >>
  drule_all checked_const_replacements_avoid_create >>
  simp[create_or_short_builtin_root_split, supported_expr_exists_disj] >>
  metis_tac[runtime_constant_avoids_calls, constant_expr_runtime_constant]
QED

Triviality checked_getter_avoids_calls:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  MEM top tops /\
  public_getter top = SOME (mut,nr,rr,name,args,defaults,ret,ss) ==>
  ~supported_stmts_expr_exists ^default_excluded_root
    (subst_consts_stmts (module_consts_env tops []) ss)
Proof
  BETA_TAC >> strip_tac >>
  irule (cj 2 (full_beta subst_consts_stmt_no_calls)) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      match_mp_tac (full_beta (Q.INST [`deploy` |-> `F`,`layouts` |-> `layouts`,
         `addr` |-> `addr`,`art` |-> `art`] checked_const_replacements_avoid_calls)) >> simp[]) >>
  simp[supported_stmt_expr_exists_disj] >> conj_tac
  >- (irule loweringShapePropsTheory.public_getter_excludes_expr_roots >>
      simp[expr_call_root_def] >> qexistsl_tac [`args`,`defaults`,`mut`,`name`,`nr`,`ret`,`rr`,`top`] >>
      simp[] >> rpt gen_tac >> disch_then SUBST_ALL_TAC >>
      `ALOOKUP [(NONE:num option,tops)] NONE = SOME tops` by simp[] >>
      drule_all vyperTypeContractStaticMapsTheory.check_contract_toplevel_decl_MEM_checked >>
      simp[check_toplevel_decl_def, LET_THM] >> rpt strip_tac >>
      metis_tac[runtime_constant_avoids_calls, constant_expr_runtime_constant]) >>
  Cases_on `?vis init g id ty slot. top = VariableDecl vis (Constant init (SOME g)) id ty slot`
  >- (gvs[] >> drule_all loweringShapeSourceTheory.checked_explicit_getter_guards >>
      simp[IS_SOME_EXISTS] >> metis_tac[cj 2 type_stmt_no_short_builtin]) >>
  irule loweringShapePropsTheory.public_getter_excludes_expr_roots >> simp[expr_short_builtin_root_def] >>
  metis_tac[]
QED

Triviality call_free_statement_index:
  ~supported_stmts_expr_exists ^default_excluded_root ss ==>
  ^contained_unit_invokes func Q (compile_stmts ce lc ty ss)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `K T:compile_env -> bool`,
    `R` |-> `^default_excluded_root`] contained_stmt_invokes_mutual)) >>
  impl_tac
  >- (conj_tac >- (simp_tac bool_ss [combinTheory.K_THM] >>
        rpt gen_tac >> MATCH_ACCEPT_TAC (full_beta call_free_expression_index)) >>
      qx_genl_tac [`inner`,`name`,`ty`,`st`] >>
      Cases_on `inner.ce_alloca_locals` >> Cases_on `ty` >> simp[declare_local_def, LET_THM] >>
      TRY (rename1 `ArrayT _ n` >> Cases_on `n` >> simp[]) >>
      simp[comp_bind_def, comp_return_def, fresh_var_def]) >>
  disch_then (qspecl_then [`ce`,`lc`,`ty`,`ss`] match_mp_tac o cj 2) >>
  simp[combinTheory.K_THM]
QED

Triviality external_defaults_avoid_calls:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  MEM (mut,nr,rr,name,args,defaults,ret,ss) (FST (classify_functions tops)) ==>
  EVERY (\e. ~supported_expr_exists ^default_excluded_root e) defaults
Proof
  BETA_TAC >> strip_tac >> drule loweringShapePropsTheory.classify_functions_external_source >>
  strip_tac >> gvs[constSubstTheory.subst_consts_fn_def]
  >- (drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `External`,`deploy` |-> `F`]
        checked_source_function_body)) >> simp[check_function_body_def] >> strip_tac >>
      `!id r. ALOOKUP (module_consts_env tops []) id = SOME r ==> constant_expr [(NONE,tops)] r` by
        (rpt strip_tac >> irule checked_module_consts_env_replacement_constant >> simp[] >> metis_tac[]) >>
      `EVERY (runtime_constant_expr [(NONE,tops)])
          (subst_consts_exprs (module_consts_env tops []) rawdefaults)` by
        (fs[subst_consts_exprs_map, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP] >>
         rpt strip_tac >> gvs[] >> irule subst_const_runtime_constant >> simp[] >> first_assum ACCEPT_TAC) >>
      fs[subst_consts_mods_singleton, consts_env_mods_singleton, EVERY_MEM,
         frame_well_typed_exprs_every] >>
      gen_tac >> disch_tac >>
      `~supported_expr_exists expr_call_root e` by metis_tac[runtime_constant_avoids_calls] >>
      `?env. well_typed_expr env e` by metis_tac[] >>
      pop_assum strip_assume_tac >>
      `type_stmt env NoneT (Expr e) = SOME env` by
        simp[type_stmt_def, well_typed_expr_not_hashmap_place] >>
      drule (cj 1 type_stmt_no_short_builtin) >>
      simp[supported_stmt_expr_exists_def, supported_expr_exists_disj]) >>
  drule publicGetterPropsTheory.public_getter_defaults >> simp[subst_consts_expr_def]
QED


Triviality external_source_body_index:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  MEM (mut,nr,rr,name,args,defaults,ret,ss) (FST (classify_functions tops)) /\
  ^index_environment tops F target ce /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops F target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^contained_unit_invokes func (^runtime_invoke_index_at func) (compile_stmts ce lc ty ss)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule loweringShapePropsTheory.classify_functions_external_source >>
  strip_tac >> fs[constSubstTheory.subst_consts_fn_def]
  >- (mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `External`,`deploy` |-> `F`,
        `env` |-> `function_entry_env art [(NONE,tops)] NONE External args`,
        `formals` |-> `args`,`addr` |-> `addr`,`art` |-> `art`,
        `layouts` |-> `layouts`,`mut` |-> `mut`,`nr` |-> `nr`,`raw` |-> `rr`,
        `name` |-> `name`,`ret` |-> `ret`,`tops` |-> `tops`,`stmts` |-> `rawbody`,
        `defaults` |-> `rawdefaults`] checked_compiled_function_typing)) >>
      impl_tac >- simp[] >>
      simp[IS_SOME_EXISTS] >> strip_tac >>
      mp_tac (full_beta (Q.INST [
        `addr` |-> `addr`,`art` |-> `art`,`deploy` |-> `F`,
        `env` |-> `function_entry_env art [(NONE,tops)] NONE External args`,
        `layouts` |-> `layouts`,`next` |-> `x`,`src_ret` |-> `ret`,
        `target` |-> `target`,`tops` |-> `tops`,`unit` |-> `unit`,
        `ce` |-> `ce`,`func` |-> `func`,`lc` |-> `lc`,`ret` |-> `ty`,
        `ss` |-> `subst_consts_stmts (module_consts_env tops []) rawbody`]
        checked_stmts_invoke_index)) >>
      impl_tac >- fs[] >> simp[]) >>
  mp_tac (full_beta (Q.INST [
    `Q` |-> `^runtime_invoke_index_at func`, `func` |-> `func`,
    `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`,
    `ss` |-> `subst_consts_stmts (module_consts_env tops []) rawbody`]
    call_free_statement_index)) >>
  impl_tac
  >- (match_mp_tac (full_beta (Q.INST [`top` |-> `top`,`mut` |-> `mut`,
        `nr` |-> `nr`,`rr` |-> `rr`,`name` |-> `name`,`args` |-> `args`,
        `defaults` |-> `rawdefaults`,`ret` |-> `ret`,`addr` |-> `addr`,
        `art` |-> `art`,`layouts` |-> `layouts`] checked_getter_avoids_calls)) >>
      simp[]) >>
  simp[]
QED

Triviality external_package_index_fields:
  set_external_package_target target
    (package_external_fn tops trans keys (mut,nr,rr,name,formals,defaults,ret,ss)) =
    (lbl,ce,args,mincd,pay,lock,key,tr,view,stmts,rt) ==>
  ^index_environment tops F target ce /\ stmts = ss
Proof
  BETA_TAC >> simp[package_external_fn_def, set_external_package_target_def,
    update_cenv_nonreentrant_def] >> strip_tac >> Cases_on `ret = NoneT` >>
  gvs[update_cenv_ret_abi_def,build_compile_env_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[])
QED

Triviality common_body_index:
  (!bindings. ^contained_unit_invokes func Q
    (compile_stmts (ce with ce_vars := bindings) NoLoop
      (case rt of NONE => BaseT BoolT | SOME ty => ty) ss)) ==>
  ^contained_unit_invokes func Q (compile_common_function_body ce args vars nr key trans view ss rt)
Proof
  BETA_TAC >> strip_tac >>
  simp_tac bool_ss [compile_common_function_body_def, LET_THM, GSYM compile_external_function_body_def] >>
  match_mp_tac (full_beta external_body_index) >>
  qx_gen_tac `bindings` >>
  mp_tac (cj 1 (Q.SPECL [`vars`,`ce`] entryStateRelTheory.compile_register_kwarg_vars_cenv)) >>
  disch_then (SUBST1_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE o
    Q.AP_TERM `\c:compile_env. c with ce_vars := bindings`) >>
  first_assum (ACCEPT_TAC o Q.SPEC `bindings`)
QED

Triviality runtime_index_external:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops F target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) /\
  MEM (mut,nr,rr,name,formals,defaults,ret,ss) (FST (classify_functions tops)) /\
  package = set_external_package_target target
    (package_external_fn tops tr keys (mut,nr,rr,name,formals,defaults,ret,ss)) ==>
  ^contained_unit_invokes func (^runtime_invoke_index_at func)
    (compile_external_fn_body (SND package))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PairCases_on `package` >> simp_tac bool_ss [SND] >>
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_) = set_external_package_target _ _`
    (assume_tac o SYM) >>
  drule (full_beta external_package_index_fields) >> strip_tac >> qpat_x_assum `package9 = ss` SUBST_ALL_TAC >> simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^runtime_invoke_index_at func`] index_external_fn_body))) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^runtime_invoke_index_at func`]
    external_body_index))) >>
  gen_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,
    `mut` |-> `mut`,`nr` |-> `nr`,`rr` |-> `rr`,`name` |-> `name`,
    `args` |-> `formals`,`defaults` |-> `defaults`,`ret` |-> `ret`,
    `ss` |-> `ss`,`tops` |-> `tops`,`target` |-> `target`,`unit` |-> `unit`]
    external_source_body_index))) >>
  fs[]
QED

Triviality runtime_index_group:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops F target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) /\
  MEM (mut,nr,rr,name,formals,defaults,ret,ss) (FST (classify_functions tops)) ==>
  ^index_group_ok func (^runtime_invoke_index_at func)
    (package_external_group tops target tr keys (mut,nr,rr,name,formals,defaults,ret,ss))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  simp_tac bool_ss [package_external_group_def, LET_THM] >>
  Cases_on `NULL defaults` >> asm_simp_tac bool_ss [external_group_case_def]
  >- (match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
        `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,`unit` |-> `unit`,
        `tops` |-> `tops`,`target` |-> `target`,`mut` |-> `mut`,`nr` |-> `nr`,
        `rr` |-> `rr`,`name` |-> `name`,`formals` |-> `formals`,
        `defaults` |-> `defaults`,`ret` |-> `ret`,`ss` |-> `ss`,
        `tr` |-> `tr`,`keys` |-> `keys`,
        `package` |-> `set_external_package_target target
          (package_external_fn tops tr keys (mut,nr,rr,name,formals,defaults,ret,ss))`]
        runtime_index_external))) >> fs[]) >>
  qabbrev_tac `pkg = set_external_package_target target
    (package_external_fn tops tr keys (mut,nr,rr,name,formals,defaults,ret,ss))` >>
  PairCases_on `pkg` >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_) = set_external_package_target _ _`
    (assume_tac o SYM) >>
  drule (full_beta external_package_index_fields) >> strip_tac >>
  qpat_x_assum `pkg9 = ss` SUBST_ALL_TAC >>
  simp_tac bool_ss [pair_case_thm, UNCURRY, FST, SND, external_group_case_def,
    external_common_accessors, external_job_case_def] >>
  rpt conj_tac
  >- (drule_all groupedEntryPackageTheory.checked_grouped_defaults_length >> strip_tac >>
      drule_all (full_beta external_defaults_avoid_calls) >>
      simp[EVERY_MAP, EVERY_MEM, FORALL_PROD, LENGTH_DROP, MEM_ZIP] >>
      rpt strip_tac >> qpat_x_assum `!e. MEM e defaults ==> _`
        (qspec_then `EL n defaults` mp_tac) >> gvs[EL_MEM]) >>
  gen_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^runtime_invoke_index_at func`]
    common_body_index))) >>
  gen_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,
    `mut` |-> `mut`,`nr` |-> `nr`,`rr` |-> `rr`,`name` |-> `name`,
    `args` |-> `formals`,`defaults` |-> `defaults`,`ret` |-> `ret`,
    `ss` |-> `ss`,`tops` |-> `tops`,`target` |-> `target`,`unit` |-> `unit`]
    external_source_body_index))) >>
  fs[]
QED

Triviality runtime_entry_action_index:
  check_contract F layouts addr [(NONE,tops)] = SOME art /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops F target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) /\
  fb = set_fallback_package_target target
    (package_fallback_fn tops tr keys (FST (SND (SND (classify_functions tops))))) /\
  (action = compile_generate_grouped_runtime
      (MAP (package_external_group tops target tr keys) (FST (classify_functions tops))) [] fb \/
   action = compile_generate_runtime sels
      (MAP (set_external_package_target target o package_external_fn tops tr keys)
         (FST (classify_functions tops))) [] fb Linear 0 0 [] info) ==>
  ^contained_unit_invokes func (^runtime_invoke_index_at func) action
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `^contained_unit_invokes func (^runtime_invoke_index_at func) (^index_fallback_action fb)` by
    (BETA_TAC >> simp_tac bool_ss [] >> mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
      `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,`unit` |-> `unit`,
      `tops` |-> `tops`,`target` |-> `target`,`tr` |-> `tr`,`keys` |-> `keys`,`fb` |-> `fb`,`func` |-> `func`]
      runtime_index_fallback))) >> impl_tac >- fs[] >> asm_simp_tac bool_ss []) >>
  qpat_x_assum `action = _ \/ _` (DISJ_CASES_THEN SUBST1_TAC) >>
  simp_tac bool_ss []
  >- (match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
        `Q` |-> `^runtime_invoke_index_at func`] index_runtime_grouped))) >>
      conj_tac >| [
        simp_tac bool_ss [EVERY_MAP, combinTheory.o_DEF] >>
        PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
        qx_gen_tac `src` >> PairCases_on `src` >> strip_tac >>
        mp_tac (full_beta (Q.INST [
          `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,`unit` |-> `unit`,
          `tops` |-> `tops`,`target` |-> `target`,`tr` |-> `tr`,`keys` |-> `keys`,
          `func` |-> `func`,`mut` |-> `src0`,`nr` |-> `src1`,`rr` |-> `src2`,`name` |-> `src3`,
          `formals` |-> `src4`,`defaults` |-> `src5`,`ret` |-> `src6`,`ss` |-> `src7`]
          runtime_index_group)) >> impl_tac >- fs[] >> simp_tac bool_ss [],
        first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [] o full_beta)]) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^runtime_invoke_index_at func`] index_runtime_linear))) >>
  conj_tac
  >- (simp_tac bool_ss [EVERY_MAP, combinTheory.o_DEF] >>
        PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
      qx_gen_tac `src` >> PairCases_on `src` >> strip_tac >>
      mp_tac (full_beta (Q.INST [
        `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,`unit` |-> `unit`,
        `tops` |-> `tops`,`target` |-> `target`,`tr` |-> `tr`,`keys` |-> `keys`,`func` |-> `func`,
        `mut` |-> `src0`,`nr` |-> `src1`,`rr` |-> `src2`,`name` |-> `src3`,
        `formals` |-> `src4`,`defaults` |-> `src5`,`ret` |-> `src6`,`ss` |-> `src7`,
        `package` |-> `set_external_package_target target
          (package_external_fn tops tr keys (src0,src1,src2,src3,src4,src5:expr list,src6,src7))`]
        runtime_index_external)) >> impl_tac >- fs[] >> simp_tac bool_ss []) >>
  first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [] o full_beta)
QED

Triviality index_extracted_entry:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\p. internal_label_ok (FST p)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx /\ MEM func ctx.ctx_functions /\ func.fn_name = entry_name /\
  action (initial_compile_state entry_name) = ((),start) /\
  ^contained_unit_invokes func Q action ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (fn_insts func)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `EVERY (\f. ALL_DISTINCT (fn_labels f)) ctx.ctx_functions` by
    (drule lowering_context_ok_bridge >> simp[EVERY_MEM] >> metis_tac[]) >>
  `func = HD ctx.ctx_functions` by
    (drule extract_context_internal_names >>
     Cases_on `ctx.ctx_functions` >> fs[lowering_context_ok_def, ctx_fn_names_def] >>
     metis_tac[MEM_MAP]) >>
  mp_tac (Q.INST [`origin` |-> `initial_compile_state entry_name`]
    (SPEC_ALL extract_entry_instruction_cut)) >>
  impl_tac
  >- (simp[initial_compile_state_insts] >> strip_tac >>
      Cases_on `packages` >> gvs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `func = HD ctx.ctx_functions` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
  strip_tac >>
  qpat_x_assum `!st. ci_mono _ (SND (action _)) /\ _`
    (qspec_then `initial_compile_state entry_name` mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Triviality internal_index_packages_have_labels:
  EVERY (\p. internal_label_ok (FST p))
    (MAP (set_internal_package_target target o
      package_internal_fn tops tr keys deploy extent) sources)
Proof
  simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
  qx_gen_tac `src` >> PairCases_on `src` >>
  simp_tac bool_ss [set_internal_package_target_def, package_internal_fn_def, LET_THM,
    pairTheory.UNCURRY, pairTheory.FST, internal_label_ok_def, internal_fn_label_prefix]
QED

Triviality runtime_unit_invoke_index:
  ^stmt_no_param_suffix /\
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  lowering_context_ok unit.cu_context /\
  check_contract F layouts addr [(NONE,tops)] = SOME art ==>
  ^physical_index_callees unit.cu_context /\
  (!func inst.
    MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> ^runtime_invoke_index_at func inst)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule user_parameter_suffix_from_statements >> disch_tac >>
  drule runtime_index_runner_cut >>
  disch_then (qx_choosel_then [`start`,`final`,`data`,`action`]
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qabbrev_tac `sources = order_internals
    (runtime_internal_order tops (FST (SND (classify_functions tops))))
    (FST (SND (classify_functions tops)))` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rpolicy.rpol_target o
    package_internal_fn tops T (K global_nonreentrant_slot) F 0) sources` >>
  `!src. MEM src sources ==> MEM src (FST (SND (classify_functions tops)))` by
    (qunabbrev_tac `sources` >> simp[]) >>
  `ALL_DISTINCT sources` by
    (qunabbrev_tac `sources` >> Cases_on `classify_functions tops` >>
     PairCases_on `r` >> drule_all checked_ordered_sources >> simp[]) >>
  `~internal_label_ok "__entry"` by simp[internal_label_ok_def] >>
  `(lower_vyper_runtime_unit_mods [(NONE,tops)] [] rpolicy = SOME unit)` by
    simp[lower_vyper_runtime_unit_mods_singleton] >>
  drule lowering_runtime_unique_nonassign_outputs >> disch_tac >>
  qpat_assum `Abbrev (packages = _)`
    (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `EVERY (\p. internal_label_ok (FST p)) packages` by
    (qpat_assum `packages = MAP _ _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     MATCH_ACCEPT_TAC internal_index_packages_have_labels) >>
  mp_tac (full_beta (Q.INST [
    `deploy` |-> `F`,`target` |-> `rpolicy.rpol_target`,
    `tops` |-> `tops`,`unit` |-> `unit`,`layouts` |-> `layouts`,`addr` |-> `addr`,`art` |-> `art`,
    `packages` |-> `packages`,`sources` |-> `sources`,`extent` |-> `0:num`,
    `tr` |-> `T`,`keys` |-> `K global_nonreentrant_slot`,`entry_name` |-> `"__entry"`,
    `start` |-> `start`,`final` |-> `final`,`data` |-> `data`] checked_index_packages)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [] o full_beta) >> simp_tac bool_ss [] >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST [`tops` |-> `tops`, `deploy` |-> `F`,
       `target` |-> `rpolicy.rpol_target`] checked_index_physical_parameter_count)) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qx_genl_tac [`func`,`inst`] >> strip_tac >>
  `!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]` by
    (qpat_x_assum `!f i v. MEM f unit.cu_context.ctx_functions /\ _ ==> _`
      (qspec_then `func` mp_tac) >> asm_simp_tac bool_ss []) >>
  Cases_on `func.fn_name = "__entry"`
  >- (mp_tac (full_beta (Q.INST [
        `ctx` |-> `unit.cu_context`,`packages` |-> `packages`,`data` |-> `data`,
        `Q` |-> `^runtime_invoke_index_at func`,`func` |-> `func`,
        `entry_name` |-> `"__entry"`,`start` |-> `start`,`final` |-> `final`,
        `action` |-> `action`] index_extracted_entry)) >>
      simp_tac bool_ss [] >>
      impl_tac
      >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
          qpat_x_assum `action = _ \/ _` strip_assume_tac >>
          (mp_tac (full_beta (Q.INST [
            `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,`unit` |-> `unit`,
            `tops` |-> `tops`,`target` |-> `rpolicy.rpol_target`,`tr` |-> `T`,
            `keys` |-> `K global_nonreentrant_slot`,`func` |-> `func`,
            `fb` |-> `set_fallback_package_target rpolicy.rpol_target
              (package_fallback_fn tops T (K global_nonreentrant_slot)
                (FST (SND (SND (classify_functions tops)))))`,
            `action` |-> `action`,`sels` |-> `build_selectors (type_env tops) (FST (classify_functions tops))`,
            `info` |-> `info`] runtime_entry_action_index)) >>
          simp_tac bool_ss [] >> impl_tac >- asm_simp_tac bool_ss [] >> simp_tac bool_ss [])) >>
      PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
      disch_then (qspec_then `inst` mp_tac) >> asm_simp_tac bool_ss []) >>
  qpat_x_assum `!func. MEM func unit.cu_context.ctx_functions /\ _ ==> EVERY _ _`
    (qspec_then `func` mp_tac) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
  disch_then (qspec_then `inst` mp_tac) >> asm_simp_tac bool_ss []
QED

val deploy_invoke_index_at = subst [``deploy:bool`` |-> ``T``] invoke_index_at;

Triviality constructor_register_index_environment:
  !args ce off size st.
    ?vars. FST (compile_register_constructor_args ce args off size st) =
           ce with ce_vars := vars
Proof
  Induct >> simp[compile_register_constructor_args_def, comp_return_def]
  >- (gen_tac >> qexists_tac `ce.ce_vars` >> simp[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_register_constructor_args_def] >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  simp[comp_bind_def] >> pairarg_tac >> simp[] >>
  rename1 `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = (bound,mid)` >>
  drule entryLocalsTheory.register_abi_arg_allocation >> strip_tac >>
  qpat_x_assum `!ce off size st. _`
    (qspecl_then [`bound`,`h3 + off`,`size'`,`mid`] strip_assume_tac) >>
  qexists_tac `vars` >> gvs[]
QED

Triviality index_deploy_epilogue_guarded:
  ^contained_unit_invokes_guarded func Q (compile_constructor_epilogue n cap buf)
Proof
  BETA_TAC >> Cases_on `0 < cap` >> simp[compile_constructor_epilogue_def] >>
  stmt_contained_steps_tac []
QED

val index_deploy_epilogue = contained_guard `F` index_deploy_epilogue_guarded;

Triviality index_simple_deploy_guarded:
  ^contained_unit_invokes_guarded func Q (compile_simple_deploy n cap)
Proof
  BETA_TAC >> simp[compile_simple_deploy_def] >>
  stmt_contained_steps_tac []
QED

val index_simple_deploy = contained_guard `F` index_simple_deploy_guarded;

Triviality index_deploy_constructor_body:
  (!exit. ^contained_unit_invokes func Q
    (compile_stmts (registered with ce_ctor_exit_label := SOME exit) NoLoop NoneT ss)) ==>
  ^contained_unit_invokes func Q (do
    (if nr then compile_nonreentrant_lock key tr view else return ());
    exit_lbl <- fresh_label "ctor_exit";
    compile_stmts (registered with ce_ctor_exit_label := SOME exit_lbl) NoLoop NoneT ss;
    cs <- comp_get;
    (if block_is_terminated cs then return () else emit_inst JMP [Label exit_lbl] []);
    new_block exit_lbl;
    (if nr then compile_nonreentrant_unlock key tr view else return ());
    compile_constructor_epilogue n cap imm;
    return ()
  od)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `nr` >> simp_tac bool_ss [] >>
  (ho_match_mp_tac added_insts_contained_ignore >> conj_tac
   >- invoke_contained_steps_tac [index_nonreentrant_lock] >>
   ho_match_mp_tac added_insts_contained_bind >> conj_tac
   >- simp[added_insts_fresh_label_every] >>
   qx_gen_tac `exit` >> BETA_TAC >>
   ho_match_mp_tac added_insts_contained_ignore >> conj_tac
   >- first_assum (ACCEPT_TAC o Q.SPEC `exit`) >>
   invoke_contained_steps_tac [return_emit_steps_invokes, added_insts_comp_get_every,
                             full_beta index_deploy_epilogue] >>
   TRY IF_CASES_TAC >>
   invoke_contained_steps_tac [return_emit_steps_invokes, full_beta index_deploy_epilogue] >>
   MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (full_beta index_deploy_epilogue))))
QED

Triviality index_deploy_generator_with_env:
  (!vars imm exit. E (ce with <|ce_vars := vars; ce_ctor_exit_label := SOME exit;
                               ce_imm_alloca := imm|>)) /\
  (!inner. E inner ==>
    ^contained_unit_invokes func Q (compile_stmts inner NoLoop NoneT ss)) ==>
  ^contained_unit_invokes func Q
    (compile_generate_deploy T n cap args data_size [] ce ss pay nr key tr)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  simp_tac bool_ss [compile_generate_deploy_def, compile_internal_fn_bodies_def] >>
  ho_match_mp_tac added_insts_contained_ignore >> conj_tac
  >- (Cases_on `pay` >> simp[] >> invoke_contained_steps_tac []) >>
  ho_match_mp_tac added_insts_contained_bind >> conj_tac
  >- (Cases_on `0 < cap` >> asm_simp_tac bool_ss [] >>
      invoke_contained_steps_tac [index_fixed_region_emits] >>
      mp_tac (Q.INST [`len` |-> `cap:num`] index_fixed_region_emits) >> simp[EVERY_MEM] >> metis_tac[]) >>
  qx_gen_tac `imm` >> BETA_TAC >> gen_tac >>
  qabbrev_tac `prepared = ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)` >>
  Cases_on `compile_register_constructor_args prepared args 0 data_size st` >>
  rename1 `compile_register_constructor_args _ _ _ _ _ = (registered,mid)` >>
  mp_tac (Q.SPECL [`args`,`prepared`,`0n`,`data_size`,`st`]
    constructor_register_index_environment) >>
  asm_simp_tac bool_ss [FST] >> strip_tac >>
  simp_tac bool_ss [comp_bind_def, UNCURRY, FST, SND] >>
  asm_simp_tac bool_ss [] >>
  match_mp_tac (Q.INST [`b` |-> `mid:compile_state`] added_insts_contained_join) >>
  mp_tac (Q.SPECL [`args`,`prepared`,`0n`,`data_size`,`st`]
    (full_beta register_constructor_no_invoke)) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  Cases_on `ce.ce_nonreentrant` >> PairCases_on `r` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [SND] o full_beta) >>
  asm_simp_tac bool_ss [pair_case_thm, UNCURRY, LET_THM] >>
  mp_tac (full_beta (Q.INST [`registered` |-> `registered`,`view` |-> `r2`]
    index_deploy_constructor_body)) >>
  impl_tac
  >- (gen_tac >> qpat_assum `!inner. E inner ==> _` (match_mp_tac o SPEC_ALL) >>
      qpat_assum `registered = _` SUBST1_TAC >>
      qunabbrev_tac `prepared` >>
      qpat_assum `!vars imm exit. E _`
        (qspecl_then [`vars`,`if cap > 0 then SOME imm else NONE`,`exit`] mp_tac) >>
      simp[]) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `mid` mp_tac) >> simp_tac bool_ss [FST,SND,UNCURRY,LET_THM]
QED

Triviality index_deploy_generator:
  ^index_environment tops T target ce /\
  (!inner. ^index_environment tops T target inner ==>
    ^contained_unit_invokes func Q (compile_stmts inner NoLoop NoneT ss)) ==>
  ^contained_unit_invokes func Q
    (compile_generate_deploy T n cap args data_size [] ce ss pay nr key tr)
Proof
  BETA_TAC >> strip_tac >>
  match_mp_tac (full_beta (Q.INST [`E` |-> `^index_environment tops T target`]
    index_deploy_generator_with_env)) >>
  simp[]
QED

val deploy_index_action = ``\cap tops target (bc:byte list)
  (ctor:(function_mutability # bool # bool # string # (string # type) list # expr list # type # stmt list) option).
  case ctor of NONE => compile_simple_deploy (LENGTH bc) cap
  | SOME cf =>
    let (ce,args,pay,nr,key,tr,ss,rt) = set_constructor_package_target target
      (package_constructor tops T (K global_nonreentrant_slot) cf) in
      compile_generate_deploy T (LENGTH bc) cap args 0 [] ce ss pay nr key tr``;

Triviality deploy_index_runner_cut:
  extent = compute_immutables_len (get_struct_fields (make_struct_fields_map tops)) tops /\
  lower_vyper_deploy_unit tops rp bc = SOME unit ==>
  ?start final raw data sources.
    sources = (case SND (SND (SND (classify_functions tops))) of
      NONE => []
    | SOME cf => order_internals (deploy_internal_order (SOME cf)
        (FST (SND (classify_functions tops)))) (FST (SND (classify_functions tops)))) /\
    compile_internal_fn_bodies
      (MAP (set_internal_package_target rp.rpol_target o
        package_internal_fn tops T (K global_nonreentrant_slot) T extent) sources) start = ((),final) /\
    extract_context_with_internals "__deploy"
      (MAP (set_internal_package_target rp.rpol_target o
        package_internal_fn tops T (K global_nonreentrant_slot) T extent) sources) final = SOME (raw,data) /\
    unit.cu_context = install_immutable_reservation extent raw /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
    ^deploy_index_action extent tops rp.rpol_target bc (SND (SND (SND (classify_functions tops))))
      (initial_compile_state "__deploy") = ((),start)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) >>
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  Cases_on `r2`
  >- (qpat_x_assum `extent = compute_immutables_len _ _`
        (fn eq => asm_simp_tac bool_ss [lower_vyper_deploy_unit_def, LET_THM, GSYM eq,
          FST, SND, UNCURRY, IS_SOME_DEF, optionTheory.option_case_def,
          set_constructor_package_target_def, optionTheory.NOT_NONE_SOME, AllCaseEqs()]) >>
      strip_tac >>
      qpat_x_assum `run_deploy_lowering F _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      Cases_on `compile_simple_deploy (LENGTH bc) extent (initial_compile_state "__deploy")` >>
      Cases_on `q'` >>
      `(\u:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
      asm_simp_tac (srw_ss()) [run_deploy_lowering_def, compile_generate_deploy_def,
        comp_ignore_bind_def, exprSimAccountsTheory.comp_bind_comp_return, LET_THM, UNCURRY, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >>
      qexistsl_tac [`r`,`ctx`,`data`] >>
      simp[compile_internal_fn_bodies_def, comp_return_def] >>
      qpat_x_assum `compile_simple_deploy _ _ _ = ((),r)` mp_tac >>
      simp[compile_simple_deploy_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
           LET_THM, emit_void_def, emit_inst_def, initial_compile_state_def,
           contextTheory.compile_alloc_buffer_def, emit_op_def, fresh_var_def,
           fresh_id_def, emit_def, all_blocks_def, internal_label_ok_def] >> strip_tac >> gvs[]) >>
  qpat_x_assum `extent = compute_immutables_len _ _`
        (fn eq => asm_simp_tac bool_ss [lower_vyper_deploy_unit_def, LET_THM, GSYM eq,
          FST, SND, UNCURRY, IS_SOME_DEF, optionTheory.option_case_def,
          optionTheory.NOT_NONE_SOME, AllCaseEqs()]) >>
  qabbrev_tac `pkg = set_constructor_package_target rp.rpol_target
    (package_constructor tops T (K global_nonreentrant_slot) x)` >>
  PairCases_on `pkg` >> simp[UNCURRY] >> strip_tac >>
  drule bodyFullShadowInternalRunTheory.deploy_internal_run_labels >> strip_tac >>
  qexistsl_tac [`start`,`final`,`raw`,`data`] >> simp[]
QED

Triviality typed_constructor_package_index:
  check_contract T layouts addr [(NONE,tops)] = SOME art /\
  SND (SND (SND (classify_functions tops))) = SOME src /\
  set_constructor_package_target target (package_constructor tops T keys src) =
    (ce,args,pay,nr,key,tr,ss,rt) ==>
  ^index_environment tops T target ce /\
  ?env src_ret next. env.fn_sigs = art.cta_fn_sigs /\ type_stmts env src_ret ss = SOME next
Proof
  BETA_TAC >> strip_tac >> PairCases_on `src` >>
  drule ctorDeployDefsTheory.classify_functions_ctor_mem >>
  strip_tac >> fs[constSubstTheory.subst_consts_fn_def] >>
  qpat_x_assum `set_constructor_package_target _ _ = _` mp_tac >>
  simp[package_constructor_def, set_constructor_package_target_def, update_cenv_nonreentrant_def] >>
  strip_tac >> conj_tac
  >- (gvs[build_compile_env_def, LET_THM] >> rpt (pairarg_tac >> gvs[])) >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [
    `vis` |-> `Deploy`,`env` |-> `function_entry_env art [(NONE,tops)] NONE Deploy formals`]
    checked_compiled_function_typing)) >>
  simp[IS_SOME_EXISTS] >> metis_tac[]
QED

Triviality deploy_entry_action_index:
  check_contract T layouts addr [(NONE,tops)] = SOME art /\
  lowering_context_ok unit.cu_context /\ MEM func unit.cu_context.ctx_functions /\
  (!nm. internal_label_ok nm ==> ^indexed_callee_package tops T target unit.cu_context nm) /\
  (!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]) ==>
  ^contained_unit_invokes func (^deploy_invoke_index_at func)
    (^deploy_index_action extent tops target bc (SND (SND (SND (classify_functions tops)))))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `SND (SND (SND (classify_functions tops)))` >>
  simp_tac bool_ss [optionTheory.option_case_def]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (full_beta (Q.INST [
        `Q` |-> `^deploy_invoke_index_at func`] index_simple_deploy))) >>
  qabbrev_tac `pkg = set_constructor_package_target target
    (package_constructor tops T (K global_nonreentrant_slot) x)` >>
  PairCases_on `pkg` >> simp_tac bool_ss [pair_case_thm, UNCURRY, LET_THM, FST, SND] >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `(_,_,_,_,_,_,_,_) = set_constructor_package_target _ _`
    (assume_tac o SYM) >>
  drule_all (full_beta typed_constructor_package_index) >> strip_tac >>
  simp_tac bool_ss [] >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^deploy_invoke_index_at func`,`tops` |-> `tops`,`target` |-> `target`]
    index_deploy_generator))) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [] o full_beta) >>
  conj_tac >- asm_simp_tac bool_ss [] >>
  gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,
    `ce` |-> `inner`,`env` |-> `env`,`next` |-> `next`,`src_ret` |-> `src_ret`,
    `ss` |-> `pkg6`,`tops` |-> `tops`,`deploy` |-> `T`,`target` |-> `target`,`unit` |-> `unit`]
    checked_stmts_invoke_index))) >>
  asm_simp_tac bool_ss []
QED

Triviality deploy_unit_invoke_index:
  ^stmt_no_param_suffix /\
  lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME unit /\
  lowering_context_ok unit.cu_context /\
  check_contract T layouts addr [(NONE,tops)] = SOME art ==>
  ^physical_index_callees unit.cu_context /\
  (!func inst.
    MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> ^deploy_invoke_index_at func inst)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule user_parameter_suffix_from_statements >> disch_tac >>
  qabbrev_tac `extent = compute_immutables_len (get_struct_fields (make_struct_fields_map tops)) tops` >>
  qpat_assum `Abbrev (extent = _)`
    (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all (full_beta deploy_index_runner_cut) >>
  disch_then (qx_choosel_then [`start`,`final`,`raw`,`data`,`sources`]
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qabbrev_tac `packages = MAP (set_internal_package_target rpolicy.rpol_target o
    package_internal_fn tops T (K global_nonreentrant_slot) T extent) sources` >>
  qpat_assum `Abbrev (packages = _)`
    (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `lowering_context_ok raw /\
    unit.cu_context.ctx_functions = raw.ctx_functions /\
    ctx_ptr_param_list unit.cu_context = ctx_ptr_param_list raw` by
    (qpat_assum `unit.cu_context = install_immutable_reservation _ _`
       (fn eq => qpat_assum `lowering_context_ok unit.cu_context`
          (mp_tac o REWRITE_RULE [eq, reserve_immutables_write_context]) >>
          PURE_REWRITE_TAC [eq, reserve_immutables_ptr_params]) >>
     simp_tac bool_ss [install_immutable_reservation_def, venom_context_accfupds]) >>
  `!src. MEM src sources ==> MEM src (FST (SND (classify_functions tops)))` by
    (qpat_assum `sources = _` SUBST1_TAC >>
     Cases_on `SND (SND (SND (classify_functions tops)))` >> simp[]) >>
  `ALL_DISTINCT sources` by
    (qpat_assum `sources = _` SUBST1_TAC >>
     Cases_on `classify_functions tops` >> PairCases_on `r` >>
     drule_all checked_ordered_sources >> Cases_on `r2` >> simp[]) >>
  `~internal_label_ok "__deploy"` by simp[internal_label_ok_def] >>
  `lower_vyper_deploy_unit_mods [(NONE,tops)] [] rpolicy runtime_bc = SOME unit` by
    simp[lower_vyper_deploy_unit_mods_singleton] >>
  drule lowering_deploy_unique_nonassign_outputs >> disch_tac >>
  `EVERY (\p. internal_label_ok (FST p)) packages` by
    (qpat_assum `packages = MAP _ _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     MATCH_ACCEPT_TAC internal_index_packages_have_labels) >>
  mp_tac (full_beta (Q.INST [
    `deploy` |-> `T`,`target` |-> `rpolicy.rpol_target`,
    `tops` |-> `tops`,`unit` |-> `<|cu_context := raw; cu_data_segment := unit.cu_data_segment|>`,
    `layouts` |-> `layouts`,`addr` |-> `addr`,`art` |-> `art`,
    `packages` |-> `packages`,`sources` |-> `sources`,`extent` |-> `extent`,
    `tr` |-> `T`,`keys` |-> `K global_nonreentrant_slot`,`entry_name` |-> `"__deploy"`,
    `start` |-> `start`,`final` |-> `final`,`data` |-> `data`] checked_index_packages)) >>
  simp_tac (srw_ss()) [] >>
  impl_tac >- (ntac 9 (conj_tac >- first_assum ACCEPT_TAC) >>
    qpat_assum `!ce params has_buf nr key trans view ctor ilen ss ret_ty entry after cut users. _`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [] o full_beta) >> simp_tac bool_ss [] >>
  conj_tac
  >- (qpat_assum `unit.cu_context.ctx_functions = raw.ctx_functions`
        (fn th => PURE_REWRITE_TAC [th]) >>
      mp_tac (full_beta (Q.INST [`tops` |-> `tops`, `deploy` |-> `T`,
        `ctx` |-> `raw`, `target` |-> `rpolicy.rpol_target`]
        checked_index_physical_parameter_count)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp_tac bool_ss []) >>
  qx_genl_tac [`func`,`inst`] >> strip_tac >>
  `!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
    FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]` by
    (qpat_x_assum `!f i v. MEM f unit.cu_context.ctx_functions /\ _ ==> _`
      (qspec_then `func` mp_tac) >> asm_simp_tac bool_ss []) >>
  `MEM func raw.ctx_functions` by metis_tac[] >>
  Cases_on `func.fn_name = "__deploy"`
  >- (mp_tac (full_beta (Q.INST [
        `ctx` |-> `raw`,`packages` |-> `packages`,`data` |-> `data`,
        `Q` |-> `^deploy_invoke_index_at func`,`func` |-> `func`,
        `entry_name` |-> `"__deploy"`,`start` |-> `start`,`final` |-> `final`,
        `action` |-> `^deploy_index_action extent tops rpolicy.rpol_target runtime_bc
          (SND (SND (SND (classify_functions tops))))`] index_extracted_entry)) >>
      simp_tac bool_ss [] >>
      impl_tac
      >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
          mp_tac (full_beta (Q.INST [
            `addr` |-> `addr`,`art` |-> `art`,`layouts` |-> `layouts`,`unit` |-> `unit`,
            `tops` |-> `tops`,`target` |-> `rpolicy.rpol_target`,`func` |-> `func`,
            `extent` |-> `extent`,`bc` |-> `runtime_bc`] deploy_entry_action_index)) >>
          qpat_assum `unit.cu_context.ctx_functions = raw.ctx_functions`
            (fn eq => PURE_REWRITE_TAC [eq]) >>
          simp_tac bool_ss [] >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          simp_tac bool_ss []) >>
      PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
      disch_then (qspec_then `inst` mp_tac) >> asm_simp_tac bool_ss [LENGTH_APPEND]) >>
  qpat_x_assum `!func. MEM func raw.ctx_functions /\ _ ==> EVERY _ _`
    (qspec_then `func` mp_tac) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
  disch_then (qspec_then `inst` mp_tac) >>
  qpat_assum `unit.cu_context.ctx_functions = raw.ctx_functions`
    (fn fs_eq => qpat_assum `ctx_ptr_param_list unit.cu_context = ctx_ptr_param_list raw`
      (fn ptr_eq => PURE_REWRITE_TAC [fs_eq,ptr_eq])) >>
  qpat_assum `MEM inst (fn_insts func)` (fn mem => qpat_assum `inst.inst_opcode = INVOKE`
    (fn opc => simp_tac bool_ss [mem,opc]))
QED

val (lowering_index_unit, lowering_index_sites) = dest_imp lowering_invoke_index_statement;

Triviality lowering_invoke_index_and_callee_counts:
  ^stmt_no_param_suffix ==> ^lowering_index_unit ==>
  ^physical_index_callees unit.cu_context /\ ^lowering_index_sites
Proof
  BETA_TAC >> strip_tac >> Cases_on `deploy` >> simp_tac bool_ss [] >>
  (disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
   FIRST (map (match_mp_tac o SIMP_RULE bool_ss [] o full_beta)
     [deploy_unit_invoke_index, runtime_unit_invoke_index]) >>
   rpt conj_tac >> first_assum ACCEPT_TAC)
QED

Theorem lowering_invoke_index:
  ^lowering_invoke_index_statement
Proof
  disch_then (fn lowered =>
    ACCEPT_TAC (CONJUNCT2
      (MP (MP (full_beta lowering_invoke_index_and_callee_counts)
        stmt_no_param_suffix_theorem) lowered)))
QED

Triviality decode_rotate_invoke_length:
  decode_invoke inst = SOME (nm,args) ==>
  LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH args + 1
Proof
  Cases_on `inst.inst_operands` >> simp[decode_invoke_def] >>
  Cases_on `h` >> simp[rotate_invoke_ops_def]
QED

val internal_invoke_prefix = ``\i.
  i.inst_opcode = INVOKE ==>
  ?nm args. i.inst_operands = Label nm :: args /\ isPREFIX "internal " nm``;

Theorem intcall_invoke_prefix_from_staging:
  compile_call compile_expr ce rt ty (IntCall ann id) supplied default_ret start =
    (result,end_call) /\
  (!flags tys st. EVERY ^internal_invoke_prefix
    (added_insts st (SND (compile_stage_intcall_args compile_expr ce supplied flags tys st)))) /\
  (!flags tys st. EVERY ^internal_invoke_prefix
    (added_insts st (SND (compile_stage_intcall_args compile_expr
      (cenv_without_defaults ce (nsid_to_string id))
      (omitted_defaults ce (nsid_to_string id) (LENGTH supplied)) flags tys st)))) ==>
  EVERY ^internal_invoke_prefix (added_insts start end_call)
Proof
  strip_tac >> drule intcall_invoke_origins_and_operands >> strip_tac >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `inst` >> rpt strip_tac >>
  qpat_x_assum `!i. MEM i (added_insts start end_call) /\ _ ==> _`
    (qspec_then `inst` mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac
  >- (qpat_x_assum `!flags tys st. EVERY _ (added_insts st
        (SND (compile_stage_intcall_args compile_expr ce supplied flags tys st)))`
        (qspecl_then [`flags`, `arg_types`, `after_return`] mp_tac) >>
      asm_simp_tac bool_ss [pairTheory.SND, EVERY_MEM] >> metis_tac[])
  >- (qpat_x_assum `!flags tys st. EVERY _ (added_insts st
        (SND (compile_stage_intcall_args compile_expr (cenv_without_defaults ce _) _ flags tys st)))`
        (qspecl_then [`DROP (LENGTH supplied) flags`, `DROP (LENGTH supplied) arg_types`, `after_supplied`] mp_tac) >>
      qpat_assum `defaults = omitted_defaults _ _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      asm_simp_tac bool_ss [pairTheory.SND, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `inst = call_inst` SUBST_ALL_TAC >>
  qpat_x_assum `decode_invoke call_inst = SOME _` mp_tac >>
  Cases_on `call_inst.inst_operands` >>
  asm_simp_tac bool_ss [decode_invoke_def, listTheory.list_case_def, optionTheory.NOT_NONE_SOME] >>
  Cases_on `h` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:operand``, optionTheory.NOT_NONE_SOME,
    optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  strip_tac >>
  qexistsl_tac [`s`,`t`] >>
  asm_rewrite_tac [internal_fn_label_prefix]
QED

Theorem expr_call_invoke_prefix_from_smaller_exprs:
  (!child env aty st.
    expr_size child + cenv_defaults_size env <
      expr_size (Call ann target supplied default_ret) + cenv_defaults_size ce ==>
    EVERY ^internal_invoke_prefix
      (added_insts st (SND (compile_expr env aty child st)))) ==>
  !st. EVERY ^internal_invoke_prefix
    (added_insts st
      (SND (compile_expr ce ty (Call ann target supplied default_ret) st)))
Proof
  disch_tac >>
  Cases_on `?abstract id. target = IntCall abstract id`
  >- (pop_assum (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC)) >>
      PURE_REWRITE_TAC [compile_expr_call] >>
      gen_tac >>
      Cases_on `compile_call compile_expr ce ann ty (IntCall abstract id) supplied default_ret st` >>
      asm_simp_tac bool_ss [pairTheory.SND] >>
      drule (BETA_RULE intcall_invoke_prefix_from_staging) >>
      disch_then (fn th => match_mp_tac th) >>
      conj_tac >> rpt gen_tac
      >- (mp_tac (Q.SPECL
           [`\i. ?nm args. i.inst_operands = Label nm :: args /\ isPREFIX "internal " nm`,
            `compile_expr`, `ce`, `supplied`, `flags`, `tys`]
           (BETA_RULE stage_intcall_invokes_from_exprs)) >>
          simp_tac bool_ss [cj 1 compile_expr_ci_mono] >>
          impl_tac
          >- (rpt strip_tac >> first_x_assum irule >>
              simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL] >>
              irule call_callback_child_bound >>
              simp[call_callback_children_def, MEM_APPEND]) >>
          disch_then (qspec_then `st'` (ACCEPT_TAC o CONJUNCT2))) >>
      mp_tac (Q.SPECL
        [`\i. ?nm args. i.inst_operands = Label nm :: args /\ isPREFIX "internal " nm`,
         `compile_expr`,
         `cenv_without_defaults ce (nsid_to_string id)`,
         `omitted_defaults ce (nsid_to_string id) (LENGTH (supplied:expr list))`, `flags`, `tys`]
        (BETA_RULE stage_intcall_invokes_from_exprs)) >>
      simp_tac bool_ss [cj 1 compile_expr_ci_mono] >>
      impl_tac
      >- (rpt strip_tac >> first_x_assum irule >>
          drule omitted_default_bound >> simp[expr_size_def] >> decide_tac) >>
      disch_then (qspec_then `st'` (ACCEPT_TAC o CONJUNCT2))) >>
  `^(rhs (concl (SIMP_CONV bool_ss []
     (subst [``raw_code:bool`` |-> ``T``] contained_value_invokes_guarded)))) func
     (\i. ?nm args. i.inst_operands = Label nm :: args /\ isPREFIX "internal " nm)
     (compile_call compile_expr ce ann ty target supplied default_ret)` by
    (REPEAT (CHANGED_TAC BETA_TAC) >>
     match_mp_tac (full_beta (Q.INST
       [`Q` |-> `\i. ?nm args. i.inst_operands = Label nm :: args /\ isPREFIX "internal " nm`]
       (contained_guard `T` contained_noninternal_call_invokes_guarded))) >>
     simp_tac bool_ss [cj 1 compile_expr_ci_mono] >>
     conj_tac >- metis_tac[] >>
     rpt strip_tac >> first_x_assum irule >>
     simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL] >>
     irule call_callback_child_bound >>
     fs[call_callback_children_def, MEM_APPEND] >> metis_tac[]) >>
  rule_assum_tac full_beta >>
  asm_simp_tac bool_ss [compile_expr_call]
QED

val raw_invoke_Q = ``\i. ?nm args. i.inst_operands = Label nm :: args /\ isPREFIX "internal " nm``;

fun raw_invoke_rule th = full_beta (Q.INST [`Q` |-> `^raw_invoke_Q`] (contained_guard `T` th));

val raw_expr_body_noncall =
  raw_invoke_rule (Q.INST [`R` |-> `\x. F`] contained_expr_body_noncall_guarded);
val raw_builtin_invokes = raw_invoke_rule contained_builtin_dispatch_invokes_guarded;
val raw_type_builtin_invokes = raw_invoke_rule contained_type_builtin_invokes_guarded;
val raw_invalid_expr_invokes = raw_invoke_rule invalid_expr_no_invoke_guarded;

Theorem lowering_expr_invokes_internal:
  (!ce ty e st. ci_mono st (SND (compile_expr ce ty e st)) /\
    EVERY ^internal_invoke_prefix (added_insts st (SND (compile_expr ce ty e st)))) /\
  (!ce rt ty bi es st. ci_mono st (SND (compile_builtin_dispatch ce rt ty bi es st)) /\
    EVERY ^internal_invoke_prefix
      (added_insts st (SND (compile_builtin_dispatch ce rt ty bi es st)))) /\
  (!ce vt ty tb rt es st. ci_mono st (SND (compile_type_builtin_dispatch ce vt ty tb rt es st)) /\
    EVERY ^internal_invoke_prefix
      (added_insts st (SND (compile_type_builtin_dispatch ce vt ty tb rt es st))))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  ho_match_mp_tac compile_expr_raw_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (Cases_on `?ann target es dflt. e = Call ann target es dflt`
      >- (pop_assum (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC)))) >>
          simp_tac bool_ss [cj 1 compile_expr_ci_mono] >>
          match_mp_tac (SPEC_ALL (BETA_RULE expr_call_invoke_prefix_from_smaller_exprs)) >>
          rpt gen_tac >> disch_tac >>
          qpat_x_assum `!e env aty st. _ ==> ci_mono _ (SND (compile_expr _ _ _ _)) /\ _`
            (qspecl_then [`child`,`env`,`aty`,`st`] mp_tac) >> asm_rewrite_tac [] >> strip_tac) >>
      PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      match_mp_tac raw_expr_body_noncall >>
      rule_assum_tac (SIMP_RULE bool_ss [NOT_EXISTS_THM]) >>
      asm_simp_tac bool_ss [supported_exists_false] >>
      rpt conj_tac >> rpt gen_tac >>
      PURE_REWRITE_TAC [expr_child_callback_def, builtin_child_callback_def,
        type_child_callback_def] >> BETA_TAC >>
      rpt (FIRST [IF_CASES_TAC, CHANGED_TAC (PURE_REWRITE_TAC [COND_CLAUSES])]) >>
      FIRST [MATCH_ACCEPT_TAC raw_invalid_expr_invokes,
        FIRST_ASSUM (fn th => match_mp_tac th >> ASM_REWRITE_TAC [])]) >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  FIRST [irule raw_builtin_invokes, irule raw_type_builtin_invokes] >>
  rpt gen_tac >> PURE_REWRITE_TAC [expr_child_callback_def] >> BETA_TAC >>
  IF_CASES_TAC >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  FIRST [MATCH_ACCEPT_TAC raw_invalid_expr_invokes,
    FIRST_ASSUM (fn th => match_mp_tac th >> ASM_REWRITE_TAC [])]
QED

Theorem lowering_stmt_invokes_internal:
  (!ce lc ty stmt st. ci_mono st (SND (compile_stmt ce lc ty stmt st)) /\
    EVERY ^internal_invoke_prefix (added_insts st (SND (compile_stmt ce lc ty stmt st)))) /\
  (!ce lc ty stmts st. ci_mono st (SND (compile_stmts ce lc ty stmts st)) /\
    EVERY ^internal_invoke_prefix (added_insts st (SND (compile_stmts ce lc ty stmts st))))
Proof
  mp_tac (raw_invoke_rule (Q.INST [`E` |-> `\env. T`, `R` |-> `\e. F`]
    contained_stmt_invokes_mutual_guarded)) >>
  asm_simp_tac bool_ss [lowering_expr_invokes_internal, supported_exists_false,
    supported_stmt_exists_false]
QED

val raw_invocation_steps =
  map (contained_guard `T` o BETA_RULE)
    [register_positional_no_invoke_guarded, register_constructor_no_invoke_guarded,
     index_deploy_epilogue_guarded, index_simple_deploy_guarded,
     statement_fixed_steps_invokes_guarded];

val raw_contained_invokes = contained_term_guard ``T`` contained_invokes_guarded;
val raw_contained_unit_invokes = inst [alpha |-> ``:unit``] raw_contained_invokes;

Triviality raw_fixed_region_invokes:
  ci_mono st (SND (compile_fixed_region_with_id n st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
     (added_insts st (SND (compile_fixed_region_with_id n st)))
Proof
  mp_tac (Q.INST [`len` |-> `n`] index_fixed_region_emits) >> simp[EVERY_MEM]
QED

Triviality raw_index_prologue_arguments:
  ci_mono st (SND (compile_internal_prologue_args ce params at st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
     (added_insts st (SND (compile_internal_prologue_args ce params at st)))
Proof
  mp_tac index_prologue_argument_code >> simp[EVERY_MEM]
QED

fun raw_body_invokes_tac thms =
  rpt (FIRST [CHANGED_TAC (invoke_free_steps_tac
    (raw_invocation_steps @ thms @ [raw_fixed_region_invokes, raw_index_prologue_arguments,
       index_nonreentrant_lock, return_emit_steps_invokes, added_insts_comp_get_every,
       fragFuelTheory.comp_bind_return, LET_THM])), IF_CASES_TAC, split_compiler_result_case]);

Triviality raw_index_guarded_body:
  (!env lc ty ss st. ci_mono st (SND (compile_stmts env lc ty ss st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_stmts env lc ty ss st)))) ==>
  ^raw_contained_unit_invokes func Q (compile_guarded_body ce nr key tr view ss rt)
Proof
  BETA_TAC >> strip_tac >> Cases_on `nr` >> Cases_on `rt` >>
  simp[compile_guarded_body_def] >> raw_body_invokes_tac []
QED

Triviality raw_index_internal_function:
  (!env lc ty ss st. ci_mono st (SND (compile_stmts env lc ty ss st)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (compile_stmts env lc ty ss st)))) ==>
  ^raw_contained_unit_invokes func Q
    (compile_internal_function ce params rb nr key tr view ctor n stmts rt)
Proof
  BETA_TAC >> strip_tac >> Cases_on `nr` >> Cases_on `rt` >>
  simp[compile_internal_function_def, LET_THM] >> raw_body_invokes_tac []
QED

val raw_stmts_invokes_at = ``!env lc ty ss st. ci_mono st (SND (compile_stmts env lc ty ss st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
    (added_insts st (SND (compile_stmts env lc ty ss st)))``;

fun assume_raw_body th =
  FIRST_ASSUM (ASSUME_TAC o SIMP_RULE bool_ss [FORALL_AND_THM] o MATCH_MP (GEN_ALL (full_beta th)));

Triviality raw_index_internal_bodies:
  ^raw_stmts_invokes_at ==>
  !ps. ^raw_contained_unit_invokes func Q (compile_internal_fn_bodies ps)
Proof
  BETA_TAC >> strip_tac >> assume_raw_body raw_index_internal_function >> Induct
  >- simp[compile_internal_fn_bodies_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >>
  PURE_ONCE_REWRITE_TAC [compile_internal_fn_bodies_def] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_entry_bodies:
  ^raw_stmts_invokes_at ==>
  (!ce args nr key tr view ss rt.
     ^raw_contained_unit_invokes func Q
       (compile_external_function_body ce args nr key tr view ss rt)) /\
  (!ce args vars nr key tr view ss rt.
     ^raw_contained_unit_invokes func Q
       (compile_common_function_body ce args (vars:(string # operand # type # expr) list) nr key tr view ss rt)) /\
  (!ce pay nr key tr view ss rt.
     ^raw_contained_unit_invokes func Q
       (compile_fallback_body ce pay nr key tr view ss rt))
Proof
  BETA_TAC >> strip_tac >> assume_raw_body raw_index_guarded_body >> rpt conj_tac >> rpt gen_tac >>
  simp[compile_external_function_body_def, compile_common_function_body_def,
       compile_fallback_body_def, LET_THM] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_entry_checks:
  ^raw_contained_unit_invokes func Q (compile_entry_checks mincd pay)
Proof
  BETA_TAC >> simp[compile_entry_checks_def] >> raw_body_invokes_tac []
QED

Triviality raw_index_external_fn_body:
  ^raw_stmts_invokes_at ==>
  ^raw_contained_unit_invokes func Q (compile_external_fn_body package)
Proof
  BETA_TAC >> strip_tac >> assume_raw_body raw_index_entry_bodies >> PairCases_on `package` >>
  simp[compile_external_fn_body_def] >>
  raw_body_invokes_tac [full_beta raw_index_entry_checks]
QED

Triviality raw_index_external_bodies:
  ^raw_stmts_invokes_at ==>
  !ps. ^raw_contained_unit_invokes func Q (compile_external_fn_bodies ps)
Proof
  BETA_TAC >> strip_tac >> assume_raw_body raw_index_external_fn_body >> Induct
  >- simp[compile_external_fn_bodies_def, added_insts_return_every] >>
  gen_tac >> Cases_on `h` >>
  PURE_ONCE_REWRITE_TAC [compile_external_fn_bodies_def] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_fallback:
  ^raw_stmts_invokes_at ==>
  ^raw_contained_unit_invokes func Q (^index_fallback_action fb)
Proof
  BETA_TAC >> disch_tac >> assume_raw_body raw_index_entry_bodies >> Cases_on `fb`
  >- (simp[compile_empty_revert_def, LET_THM] >> raw_body_invokes_tac []) >>
  PairCases_on `x` >> simp[] >> raw_body_invokes_tac []
QED

Triviality raw_index_deploy:
  ^raw_stmts_invokes_at ==>
  ^raw_contained_unit_invokes func Q
    (compile_generate_deploy has_ctor n cap args sz internals ce ss pay nr key tr)
Proof
  BETA_TAC >> strip_tac >> assume_raw_body raw_index_internal_bodies >>
  Cases_on `has_ctor` >> Cases_on `ce.ce_nonreentrant` >>
  PairCases_on `r` >> simp[compile_generate_deploy_def, LET_THM, pair_case_thm] >>
  raw_body_invokes_tac []
QED

Triviality added_initial_insts:
  added_insts (initial_compile_state entry) st = state_insts st
Proof
  simp[added_insts_def, state_insts_def, all_blocks_def, initial_compile_state_def]
QED

Theorem lowering_deploy_generator_invokes_internal:
  !has_ctor runtime_size imm_len args data_size internals ce stmts
    payable nonreentrant key transient entry.
    EVERY ^internal_invoke_prefix (state_insts (SND (compile_generate_deploy
      has_ctor runtime_size imm_len args data_size internals ce stmts
      payable nonreentrant key transient (initial_compile_state entry))))
Proof
  gen_tac >> rpt gen_tac >> BETA_TAC >>
  PURE_REWRITE_TAC [GSYM added_initial_insts] >>
  mp_tac (GEN_ALL (full_beta (Q.INST [`Q` |-> `^raw_invoke_Q`] raw_index_deploy))) >>
  asm_simp_tac bool_ss [lowering_stmt_invokes_internal] >>
  disch_then (MATCH_ACCEPT_TAC o cj 2 o SPEC_ALL)
QED

Triviality raw_index_data_emits:
  ci_mono st (SND (emit_data_section label st)) /\
  EVERY P (added_insts st (SND (emit_data_section label st))) /\
  ci_mono st (SND (emit_data_item item st)) /\
  EVERY P (added_insts st (SND (emit_data_item item st)))
Proof
  Cases_on `st.cs_data_sections` >>
  simp[emit_data_section_def, emit_data_item_def, ci_mono_def,
       cs_extends_def, added_insts_empty, added_insts_def, state_insts_def,
       all_blocks_def, rich_listTheory.DROP_LENGTH_NIL] >>
  PURE_REWRITE_TAC [GSYM LENGTH_APPEND, rich_listTheory.DROP_LENGTH_NIL, EVERY_DEF]
QED

Triviality raw_index_fold_emits:
  (!x. MEM x xs ==> ^raw_contained_unit_invokes func Q (f x)) /\
  ^raw_contained_unit_invokes func Q init ==>
  ^raw_contained_unit_invokes func Q
    (FOLDL (\acc x. comp_ignore_bind acc (f x)) init xs)
Proof
  BETA_TAC >> qid_spec_tac `init` >> Induct_on `xs` >>
  simp[] >> rpt gen_tac >> strip_tac >> first_x_assum irule >>
  raw_body_invokes_tac []
QED

Triviality raw_index_selector_case:
  ^raw_contained_unit_invokes func Q action ==>
  ^raw_contained_unit_invokes func Q (compile_selector_case mid sel label action)
Proof
  BETA_TAC >> strip_tac >> PURE_REWRITE_TAC [compile_selector_case_def] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_selector_checks:
  !sels. ^raw_contained_unit_invokes func Q (compile_selector_checks mid sels)
Proof
  BETA_TAC >> Induct >- simp[compile_selector_checks_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[compile_selector_checks_def] >>
  raw_body_invokes_tac [full_beta raw_index_selector_case]
QED

Triviality raw_index_sparse_bucket_search:
  !sels. ^raw_contained_unit_invokes func Q (compile_sparse_bucket_search mid sels fall)
Proof
  BETA_TAC >> Induct >- simp[compile_sparse_bucket_search_def, fixed_emit_no_invoke] >>
  gen_tac >> PairCases_on `h` >> simp[compile_sparse_bucket_search_def] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_create_buckets:
  !labels buckets. ^raw_contained_unit_invokes func Q (create_bucket_blocks mid labels buckets fall)
Proof
  BETA_TAC >> Induct >- (Cases >> simp[create_bucket_blocks_def, added_insts_return_every]) >>
  gen_tac >> Cases >- simp[create_bucket_blocks_def, added_insts_return_every] >>
  rename1 `create_bucket_blocks mid (_::_) (bucket::_) fall` >> PairCases_on `bucket` >> simp[create_bucket_blocks_def] >>
  raw_body_invokes_tac [full_beta raw_index_sparse_bucket_search]
QED

fun raw_index_fold_tac (goal as (_, w)) =
  let
    val fold = find_term (fn tm =>
      let val (head, args) = strip_comb tm in
        same_const head ``FOLDL`` andalso length args = 3
      end) w
    val reducer = hd (snd (strip_comb fold))
    val (elem, action) = dest_abs (snd (dest_abs reducer))
    val step = mk_abs (elem, rand action)
    val callback = List.find (fn v => fst (dest_var v) = "f")
      (free_vars (concl raw_index_fold_emits)) |> valOf
    val types = match_type (type_of callback) (type_of step)
  in
    match_mp_tac (full_beta (INST [inst types callback |-> step]
      (INST_TYPE types raw_index_fold_emits))) goal
  end;

Triviality raw_index_runtime_sparse:
  ^raw_contained_unit_invokes func Q (compile_selector_dispatch_sparse sels n fall)
Proof
  BETA_TAC >> simp[compile_selector_dispatch_sparse_def, LET_THM] >>
  raw_body_invokes_tac [raw_index_data_emits, full_beta raw_index_create_buckets,
    full_beta raw_index_selector_checks] >>
  raw_index_fold_tac >>
  simp[raw_index_data_emits, added_insts_return_every]
QED

Triviality raw_index_dense_data:
  !buckets. ^raw_contained_unit_invokes func Q (emit_dense_data_sections buckets n info)
Proof
  BETA_TAC >> Induct >> simp[emit_dense_data_sections_def, added_insts_return_every, LET_THM] >>
  gen_tac >> raw_body_invokes_tac [raw_index_data_emits] >>
  raw_index_fold_tac >>
  simp[added_insts_return_every] >>
  rpt gen_tac >> strip_tac >> Cases_on `info x` >>
  PairCases_on `r` >> simp[LET_THM] >> raw_body_invokes_tac [raw_index_data_emits]
QED

Triviality raw_index_runtime_dense:
  ^raw_contained_unit_invokes func Q
    (compile_selector_dispatch_dense sels n metadata buckets info labels fall)
Proof
  BETA_TAC >> simp[compile_selector_dispatch_dense_def, LET_THM] >>
  raw_body_invokes_tac [raw_index_data_emits, full_beta raw_index_dense_data] >>
  raw_index_fold_tac >>
  simp[added_insts_return_every] >>
  rpt gen_tac >> strip_tac >> raw_body_invokes_tac [raw_index_data_emits]
QED

Triviality raw_index_linear_prefix:
  ^(inst [alpha |-> ``:operand``] raw_contained_invokes) func Q
    (compile_linear_dispatch_prefix fall)
Proof
  BETA_TAC >> simp[compile_linear_dispatch_prefix_def] >> raw_body_invokes_tac []
QED

Triviality raw_index_linear_checks:
  ^raw_stmts_invokes_at ==>
  !sels. ^raw_contained_unit_invokes func Q (compile_linear_fn_checks mid sels exts)
Proof
  BETA_TAC >> strip_tac >> assume_raw_body raw_index_external_fn_body >>
  Induct >- simp[compile_linear_fn_checks_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_linear_fn_checks_def] >>
  Cases_on `ALOOKUP exts h1` >> simp[] >>
  raw_body_invokes_tac [compile_selector_case_def]
QED

Triviality raw_index_runtime:
  ^raw_stmts_invokes_at ==>
  ^raw_contained_unit_invokes func Q
    (compile_generate_runtime sels exts internals fb strat n metadata buckets info)
Proof
  BETA_TAC >> strip_tac >>
  assume_raw_body raw_index_linear_checks >>
  assume_raw_body raw_index_external_bodies >>
  assume_raw_body raw_index_internal_bodies >>
  assume_raw_body raw_index_fallback >>
  Cases_on `strat` >>
  simp[compile_generate_runtime_def, LET_THM] >>
  raw_body_invokes_tac [full_beta raw_index_linear_prefix,
    full_beta raw_index_runtime_sparse, full_beta raw_index_runtime_dense]
QED

Theorem lowering_runtime_generator_invokes_internal:
  !selectors externals internals fallback dispatch buckets metadata dense entry_info entry.
    EVERY ^internal_invoke_prefix (state_insts (SND (compile_generate_runtime
      selectors externals internals fallback dispatch buckets metadata dense
      entry_info (initial_compile_state entry))))
Proof
  rpt gen_tac >> BETA_TAC >>
  PURE_REWRITE_TAC [GSYM added_initial_insts] >>
  mp_tac (GEN_ALL (full_beta (Q.INST [`Q` |-> `^raw_invoke_Q`] raw_index_runtime))) >>
  asm_simp_tac bool_ss [lowering_stmt_invokes_internal] >>
  disch_then (MATCH_ACCEPT_TAC o cj 2 o SPEC_ALL)
QED

fun assume_raw_parts th =
  FIRST_ASSUM (strip_assume_tac o SIMP_RULE bool_ss [FORALL_AND_THM] o MATCH_MP (GEN_ALL (full_beta th)));

val raw_expr_invokes_at = ``!ce ty e st. ci_mono st (SND (compile_expr ce ty e st)) /\
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
    (added_insts st (SND (compile_expr ce ty e st)))``;

Triviality raw_index_init_kwargs:
  ^raw_expr_invokes_at ==>
  !vars off n. ^raw_contained_unit_invokes func Q (compile_init_kwargs ce (vars:(string # operand # type # expr) list) off n (hi:operand))
Proof
  BETA_TAC >> strip_tac >>
  `!ce ty e. ^(inst [alpha |-> ``:operand``] raw_contained_invokes)
      func Q (lower_value compile_expr ce ty e)` by
    (BETA_TAC >> rpt gen_tac >>
     match_mp_tac (SPEC_ALL (contained_guard `T` contained_lower_value_invokes_guarded)) >>
     simp[]) >>
  pop_assum (assume_tac o SIMP_RULE bool_ss [FORALL_AND_THM] o full_beta) >>
  Induct >- simp[compile_init_kwargs_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_init_kwargs_def] >>
  simp_tac bool_ss [LET_THM, compile_abi_arg_ptr_guard_def] >>
  raw_body_invokes_tac (store_and_unwrap_contained @
    [ci_mono_compile_store_bytestring, fixed_emit_no_invoke,
     MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 2 staging_steps_no_invoke)),
     BETA_RULE (contained_guard `T` register_decoder_no_invoke_guarded)])
QED

Triviality raw_index_entry_kwargs:
  ^raw_expr_invokes_at ==>
  ^raw_contained_unit_invokes func Q (compile_entry_point_kwargs ce (vars:(string # operand # type # expr) list) off n label)
Proof
  BETA_TAC >> strip_tac >> assume_raw_parts raw_index_init_kwargs >>
  simp[compile_entry_point_kwargs_def] >> raw_body_invokes_tac []
QED

Triviality raw_index_create_kwarg_allocas:
  !specs. ^(inst [alpha |-> ``:(string # operand # type # expr) list``] raw_contained_invokes)
    func Q (compile_create_kwarg_allocas ce specs)
Proof
  BETA_TAC >> Induct >- simp[compile_create_kwarg_allocas_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_group_entries:
  ^raw_expr_invokes_at ==>
  !entries. ^raw_contained_unit_invokes func Q
    (compile_group_entries mid entries common (vars:(string # operand # type # expr) list) off)
Proof
  BETA_TAC >> strip_tac >> assume_raw_parts raw_index_entry_kwargs >>
  Induct >- simp[compile_group_entries_def, added_insts_return_every] >>
  gen_tac >> PairCases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  raw_body_invokes_tac [compile_selector_case_def, full_beta raw_index_entry_checks]
QED

Triviality raw_index_external_groups:
  ^raw_stmts_invokes_at /\ ^raw_expr_invokes_at ==>
  !groups. ^(inst [alpha |-> ``:external_job list``] raw_contained_invokes)
    func Q (compile_external_groups mid groups)
Proof
  BETA_TAC >> strip_tac >>
  assume_raw_parts raw_index_external_fn_body >>
  assume_raw_parts raw_index_group_entries >>
  Induct >- simp[compile_external_groups_def, added_insts_return_every] >>
  gen_tac >> Cases_on `h`
  >- (rename1 `compile_external_groups _ (ExternalSingle sel pkg::_)` >>
      PairCases_on `sel` >> Cases_on `pkg` >>
      PURE_ONCE_REWRITE_TAC [compile_external_groups_def] >>
      raw_body_invokes_tac [compile_selector_case_def]) >>
  PURE_ONCE_REWRITE_TAC [compile_external_groups_def] >>
  raw_body_invokes_tac [full_beta raw_index_create_kwarg_allocas]
QED

Triviality raw_index_external_jobs:
  ^raw_stmts_invokes_at ==>
  !jobs. ^raw_contained_unit_invokes func Q (compile_external_jobs jobs)
Proof
  BETA_TAC >> strip_tac >>
  assume_raw_parts raw_index_external_bodies >>
  assume_raw_parts raw_index_entry_bodies >>
  Induct >- simp[compile_external_jobs_def, added_insts_return_every] >>
  gen_tac >> Cases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_external_jobs_def] >>
  raw_body_invokes_tac []
QED

Triviality raw_index_group_dispatch:
  ^raw_stmts_invokes_at /\ ^raw_expr_invokes_at ==>
  ^(inst [alpha |-> ``:external_job list``] raw_contained_invokes)
    func Q (compile_group_dispatch_linear groups fallback)
Proof
  BETA_TAC >> disch_tac >>
  assume_raw_parts raw_index_external_groups >>
  simp[compile_group_dispatch_linear_def] >>
  raw_body_invokes_tac [full_beta raw_index_linear_prefix]
QED

Triviality raw_index_grouped:
  ^raw_stmts_invokes_at /\ ^raw_expr_invokes_at ==>
  ^raw_contained_unit_invokes func Q (compile_generate_grouped_runtime groups internals fb)
Proof
  BETA_TAC >> disch_then (fn th => assume_tac th >> strip_assume_tac th) >>
  assume_raw_parts raw_index_group_dispatch >>
  assume_raw_parts raw_index_external_jobs >>
  assume_raw_parts raw_index_internal_bodies >>
  assume_raw_parts raw_index_fallback >>
  simp[compile_generate_grouped_runtime_def] >> raw_body_invokes_tac []
QED

Theorem lowering_grouped_generator_invokes_internal:
  !groups internals fallback entry.
    EVERY ^internal_invoke_prefix (state_insts (SND (compile_generate_grouped_runtime
      groups internals fallback (initial_compile_state entry))))
Proof
  rpt gen_tac >> BETA_TAC >>
  PURE_REWRITE_TAC [GSYM added_initial_insts] >>
  mp_tac (GEN_ALL (full_beta (Q.INST [`Q` |-> `^raw_invoke_Q`] raw_index_grouped))) >>
  asm_simp_tac bool_ss [lowering_stmt_invokes_internal, lowering_expr_invokes_internal] >>
  disch_then (MATCH_ACCEPT_TAC o cj 2 o SPEC_ALL)
QED

Triviality direct_invoke_physical_length:
  ^direct_invoke_cut ce id es first last func inst ==>
  LENGTH (rotate_invoke_ops inst.inst_operands) =
    LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)) +
    (if FST (ce.ce_func_info (nsid_to_string id)) = 0 /\
        0 < FST (SND (ce.ce_func_info (nsid_to_string id))) then 1 else 0) + 1
Proof
  BETA_TAC >> strip_tac >>
  drule decode_rotate_invoke_length >>
  qpat_assum `_ after_return = (supplied_ops,after_supplied)`
    (assume_tac o MATCH_MP stage_args_length) >>
  qpat_assum `_ after_supplied = (default_ops,before_invoke)`
    (assume_tac o MATCH_MP stage_args_length) >>
  Cases_on `returns_count = 0` >> Cases_on `0 < return_buf_size` >>
  fs[] >> rpt (qpat_x_assum `?buf. _` strip_assume_tac >> gvs[]) >>
  simp[]
QED

Triviality checked_call_source_arity_mods:
  check_contract deploy layouts addr mods = SOME art /\
  env.fn_sigs = art.cta_fn_sigs /\
  well_typed_expr env (Call ty (IntCall ann (src,name)) supplied default_ret) ==>
  ?tops vis mut nr raw formals defaults ret body.
    ALOOKUP mods src = SOME tops /\
    MEM (FunctionDecl vis mut nr raw name formals defaults ret body) tops /\
    include_fn_sig deploy vis /\
    function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
    lookup_callable_function deploy name tops = SOME (mut,nr,formals,defaults,ret,body) /\
    LENGTH supplied <= LENGTH formals /\
    LENGTH formals - LENGTH defaults <= LENGTH supplied
Proof
  simp[well_typed_expr_def] >> strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def] >> strip_tac >> gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >>
  simp[] >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Triviality checked_module_return_bytes_positive:
  check_contract deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr raw name args defaults ret stmts) tops /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\ ret <> NoneT ==>
  0 < type_memory_bytes ce ret
Proof
  strip_tac >>
  `MEM (src,tops) mods` by metis_tac[ALOOKUP_MEM] >>
  Cases_on `is_inf_bytestring_type ret`
  >- (Cases_on `ret` >> gvs[] >> Cases_on `b` >> gvs[type_memory_bytes_def]) >>
  drule_all check_contract_function_return_type >> simp[] >>
  strip_tac >> drule assignable_type_well_formed >>
  simp[well_formed_type_def, IS_SOME_EXISTS] >>
  disch_then (qx_choose_then `tv` assume_tac) >>
  `type_memory_bytes ce ret = type_memory_size tv` by
    (irule make_struct_fields_map_mods_memory_size >>
     qexistsl_tac [`deploy`, `type_env_all_modules mods`, `mods`] >>
     simp[] >> drule check_contract_namespaces_ok >> simp[]) >>
  simp[] >>
  irule (cj 1 type_memory_size_pos) >>
  irule assignable_type_slot_size_pos >>
  metis_tac[]
QED

val module_index_env = ``\mods deploy ce.
  ce.ce_func_ids = build_func_ids_mods 0 mods /\
  ce.ce_func_param_types = build_func_param_types_mods mods /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  ce.ce_func_info = build_func_info_mods
    (get_struct_fields (make_struct_fields_map_mods mods)) mods /\
  ce.ce_func_defaults = build_func_defaults_mods mods /\
  ce.ce_is_ctor = deploy``;

Triviality checked_module_invoke_size:
  check_contract deploy layouts addr mods = SOME art /\
  env.fn_sigs = art.cta_fn_sigs /\
  well_typed_expr env (Call ty (IntCall ann (src,name)) supplied default_ret) /\
  ^module_index_env mods deploy ce /\
  ^direct_invoke_cut ce (src,name) supplied first last func inst ==>
  ?tops vis mut nr raw formals defaults ret body args.
    ALOOKUP mods src = SOME tops /\
    MEM (FunctionDecl vis mut nr raw name formals defaults ret body) tops /\
    vis <> External /\ check_function_body_in_mode deploy vis /\
    function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
    decode_invoke inst = SOME
      (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
        (nsid_to_string (src,name)) (MAP SND formals) deploy,args) /\
    ALL_DISTINCT inst.inst_outputs /\
    LENGTH inst.inst_outputs = returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s)) ret /\
    LENGTH (rotate_invoke_ops inst.inst_operands) =
      LENGTH formals +
      (if returns_stack_count
         (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s))
         ret = 0 /\ ret <> NoneT then 1 else 0) + 1 /\
    ?ce es first last. ^module_index_env mods deploy ce /\
      ^direct_invoke_cut ce (src,name) es first last func inst
Proof
  BETA_TAC >> disch_then (funpow 4 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC) ASSUME_TAC) >>
  drule_all checked_call_source_arity_mods >> strip_tac >>
  `vis <> External /\ check_function_body_in_mode deploy vis` by
    (Cases_on `vis` >> fs[include_fn_sig_def, check_function_body_in_mode_def]) >>
  drule check_contract_namespaces_ok >> strip_tac >>
  drule_all bodyIntCallArgMetadataModsTheory.selected_function_tables >>
  disch_then (qspec_then `get_struct_fields (make_struct_fields_map_mods mods)` strip_assume_tac) >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  drule_all bodyIntCallOmittedDefaultsModsTheory.default_selected_table >> disch_tac >>
  `vis <> Internal ==> defaults = []` by
    (disch_tac >> `vis = Deploy` by (Cases_on `vis` >> fs[]) >> gvs[] >>
     `MEM (src,tops) mods` by metis_tac[ALOOKUP_MEM] >>
     drule_all check_contract_function_header >> Cases_on `defaults` >> simp[function_header_ok_def]) >>
  `!ds. LENGTH (subst_consts_exprs_mods (consts_env_mods mods) ds) = LENGTH ds` by
    (Induct >> simp[subst_consts_expr_mods_def]) >>
  `LENGTH supplied + LENGTH (omitted_defaults ce (nsid_to_string (src,name))
     (LENGTH supplied)) = LENGTH formals` by
    (Cases_on `vis = Internal` >> fs[omitted_defaults_def, LENGTH_DROP] >> decide_tac) >>
  `ret <> NoneT ==> 0 < type_mem_bytes
     (get_struct_fields (make_struct_fields_map_mods mods)) ret` by
    (disch_tac >>
     qpat_assum `ce.ce_struct_fields = _` (fn eq =>
       PURE_REWRITE_TAC [GSYM eq, type_mem_bytes_type_memory_bytes]) >>
     drule_all checked_module_return_bytes_positive >> simp[]) >>
  drule (full_beta direct_invoke_physical_length) >> disch_tac >>
  qpat_x_assum `?after_return after_supplied before_invoke after_invoke. _` strip_assume_tac >>
  rename1 `MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops` >>
  qexistsl_tac [`tops`,`vis`,`mut`,`nr`,`raw`,`formals`,`defaults`,`ret`,`stmts`,
    `prefix ++ supplied_ops ++ default_ops`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- fs[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_assum `LENGTH inst.inst_outputs = _` SUBST1_TAC >>
      qpat_assum `ce.ce_func_info = _` (fn eq => fs[eq, compute_func_info_def]) >>
      Cases_on `ret` >> gvs[compute_func_info_def]) >>
  reverse conj_tac
  >- (qexistsl_tac [`ce`,`supplied`,`first`,`last`] >>
      BETA_TAC >> conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qexistsl_tac [`after_return`,`after_supplied`,`before_invoke`,`after_invoke`,
        `prefix`,`supplied_ops`,`default_ops`,`returns_count`,`return_buf_size`,`flags`,`arg_types`] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `LENGTH (rotate_invoke_ops _) = _` SUBST1_TAC >>
  qpat_assum `LENGTH supplied + LENGTH (omitted_defaults _ _ _) = _`
    (fn eq => PURE_REWRITE_TAC [eq]) >>
  qpat_assum `ce.ce_func_info = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
  qpat_assum `build_func_info_mods _ _ _ = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
  Cases_on `ret` >> fs[compute_func_info_def, arithmeticTheory.GREATER_DEF]
QED

val index_return_buffer_label = ``\mods deploy label.
  ?src tops vis mut nr raw name formals defaults ret body rbs flags.
    ALOOKUP mods src = SOME tops /\ vis <> External /\
    MEM (FunctionDecl vis mut nr raw name formals defaults ret body) tops /\
    label = internal_fn_label
      (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name))
      (build_func_param_types_mods mods (nsid_to_string (src,name))) deploy /\
    build_func_info_mods (get_struct_fields (make_struct_fields_map_mods mods))
      mods (nsid_to_string (src,name)) = (0,rbs,flags) /\ 0 < rbs``;

Triviality checked_writer_return_buffer_point:
  check_contract deploy layouts addr mods = SOME art /\
  ^module_index_env mods deploy ce /\
  ~(^index_excluded_root art (Call ty (IntCall ann id) es dflt)) /\
  ^index_return_buffer_label mods deploy
    (internal_fn_label (ce.ce_func_ids (nsid_to_string id))
      (nsid_to_string id) (ce.ce_func_param_types (nsid_to_string id))
      ce.ce_is_ctor) ==>
  ?rbs flags. ce.ce_func_info (nsid_to_string id) = (0,rbs,flags) /\ 0 < rbs
Proof
  Cases_on `id` >> rename1 `nsid_to_string (call_src,call_name)` >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC)
    (qx_choosel_then [`label_src`,`label_tops`,`label_vis`,`label_mut`,`label_nr`,
      `label_raw`,`label_name`,`label_args`,`label_defaults`,`label_ret`,`label_stmts`,
      `rbs`,`flags`] strip_assume_tac)) >>
  `?env. env.fn_sigs = art.cta_fn_sigs /\
     well_typed_expr env (Call ty (IntCall ann (call_src,call_name)) es dflt)` by
    (qpat_x_assum `~(expr_short_builtin_root _ \/ _)` mp_tac >> simp[] >> metis_tac[]) >>
  drule_all checked_call_source_arity_mods >>
  disch_then (qx_choosel_then [`call_tops`,`call_vis`,`call_mut`,`call_nr`,`call_raw`,
    `call_args`,`call_defaults`,`call_ret`,`call_stmts`] strip_assume_tac) >>
  `call_vis <> External` by (Cases_on `call_vis` >> fs[include_fn_sig_def]) >>
  qpat_x_assum `internal_fn_label _ _ _ _ = internal_fn_label _ _ _ _`
    (fn label_eq => qpat_assum `ce.ce_func_ids = _` (fn ids =>
      assume_tac (PURE_REWRITE_RULE [ids] (MATCH_MP internal_fn_label_id_11 label_eq)))) >>
  `nsid_to_string (call_src,call_name) = nsid_to_string (label_src,label_name)` by
    (mp_tac (Q.SPECL [`mods`,`0`,`call_src`,`call_tops`,`call_vis`,`call_mut`,`call_nr`,
       `call_raw`,`call_name`,`call_args`,`call_defaults`,`call_ret`,`call_stmts`,
       `label_src`,`label_tops`,`label_vis`,`label_mut`,`label_nr`,`label_raw`,
       `label_name`,`label_args`,`label_defaults`,`label_ret`,`label_stmts`]
       build_func_ids_mods_11) >> imp_res_tac ALOOKUP_MEM >> asm_simp_tac bool_ss []) >>
  qexistsl_tac [`rbs`,`flags`] >> asm_rewrite_tac []
QED

local
val writer_premises = strip_conj (fst (dest_imp (concl
  (SPEC_ALL loweringWriteRootTheory.lowered_unit_mods_write_roots_with_return_buffers))));
val writer_default_clause = List.nth (writer_premises, 3);
val (default_ce, default_imp) = dest_forall writer_default_clause;
val (default_env, default_alternatives) = dest_imp default_imp;
val writer_group_results = snd (dest_imp (snd (dest_forall (List.nth (writer_premises, 9)))));
val (writer_group_every, writer_job_results) = dest_conj writer_group_results;
val (_, writer_job_every) = strip_forall (fst (dest_conj writer_job_results));
fun index_writer_guard every =
  subst [``E:compile_env -> bool`` |-> ``^module_index_env mods F``,
         ``R:expr -> bool`` |-> ``^index_excluded_root art``]
    (rand (rator every));
in
val checked_writer_default_right =
  subst [``E:compile_env -> bool`` |-> ``^module_index_env mods deploy``,
         ``R:expr -> bool`` |-> ``^index_excluded_root art``]
    (mk_forall (default_ce, mk_imp (default_env, snd (dest_disj default_alternatives))));
val index_group_write_guard = index_writer_guard writer_group_every;
val index_job_write_guard = index_writer_guard writer_job_every;
end;

Triviality checked_module_default_avoids_calls:
  check_contract deploy layouts addr mods = SOME art /\ env.fn_sigs = art.cta_fn_sigs /\
  well_typed_expr env (Call ty (IntCall ann (src,name)) supplied default_ret) /\
  ^module_index_env mods deploy ce /\
  MEM e (omitted_defaults ce (nsid_to_string (src,name)) (LENGTH supplied)) ==>
  ~supported_expr_exists ^default_excluded_root e
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all checked_call_source_arity_mods >> strip_tac >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  drule_all bodyIntCallOmittedDefaultsModsTheory.default_selected_table >> disch_tac >>
  Cases_on `vis = Internal`
  >- (gvs[] >>
      `check_function_body_in_mode ce.ce_is_ctor Internal` by simp[check_function_body_in_mode_def] >>
      drule_all check_contract_function_body_MEM >>
      simp[check_function_body_def] >> strip_tac >>
      `MEM e (subst_consts_exprs_mods (consts_env_mods mods) defaults)` by
        (qpat_x_assum `MEM e (omitted_defaults _ _ _)` mp_tac >>
         simp[omitted_defaults_def] >> metis_tac[MEM_DROP_IMP]) >>
      `~supported_expr_exists expr_call_root e` by
         (match_mp_tac (Q.INST [`mods` |-> `mods`]
             (Q.SPEC `expr_call_root` (cj 1 runtime_constant_expr_avoids_call))) >>
          simp[] >>
          `!ds. subst_consts_exprs_mods (consts_env_mods mods) ds =
             MAP (subst_consts_expr_mods (consts_env_mods mods)) ds` by
            (Induct >> simp[subst_consts_expr_mods_def]) >>
          qpat_x_assum `MEM e (subst_consts_exprs_mods _ _)`
            (fn mem => qpat_assum `!ds. subst_consts_exprs_mods _ ds = _`
              (fn subst => strip_assume_tac (SIMP_RULE (srw_ss()) [subst, MEM_MAP] mem))) >>
          gvs[] >> irule subst_qualified_runtime_constant >>
          conj_tac >- (drule checked_const_mods_constant >> simp[]) >>
          fs[EVERY_MEM]) >>
      qabbrev_tac `denv = defaults_env (function_entry_env art mods src Internal formals)` >>
      `well_typed_expr denv e` by fs[frame_well_typed_exprs_every, EVERY_MEM] >>
      `type_stmt denv NoneT (Expr e) = SOME denv` by
        simp[type_stmt_def, well_typed_expr_not_hashmap_place] >>
      drule (cj 1 type_stmt_no_short_builtin) >>
      simp[supported_stmt_expr_exists_def, supported_expr_exists_disj]) >>
  qpat_x_assum `MEM e (omitted_defaults _ _ _)` mp_tac >> simp[omitted_defaults_def]
QED

Triviality checked_writer_default_child:
  check_contract deploy layouts addr mods = SOME art ==>
  ^checked_writer_default_right
Proof
  BETA_TAC >> strip_tac >> qx_gen_tac `call_env` >> strip_tac >>
  qx_genl_tac [`call_ty`,`abstract`,`id`,`supplied`,`default_ret`,`default_expr`,
    `P`,`first`,`last`,`func`,`reserved`] >> PairCases_on `id` >> strip_tac >>
  `?env. env.fn_sigs = art.cta_fn_sigs /\
    well_typed_expr env (Call call_ty (IntCall abstract (id0,id1)) supplied default_ret)` by
    (qpat_x_assum `~(expr_short_builtin_root _ \/ _)` mp_tac >> simp[] >> metis_tac[]) >>
  drule_all (full_beta checked_module_default_avoids_calls) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `K T:compile_env -> bool`,
    `R` |-> `^default_excluded_root`] write_step_expressions)) >>
  impl_tac >- simp[expr_call_root_def] >>
  disch_then (qspecl_then [`cenv_without_defaults call_env (nsid_to_string (id0,id1))`,
    `default_expr`,`expr_type default_expr`] mp_tac) >>
  asm_simp_tac bool_ss [combinTheory.K_THM] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >> first_assum ACCEPT_TAC
QED

Triviality declared_local_keeps_module_index_env:
  ^module_index_env mods deploy ce ==>
  ^module_index_env mods deploy (FST (declare_local ce name ty st))
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `ce.ce_alloca_locals` >> Cases_on `ty` >> simp[declare_local_def, LET_THM] >>
  TRY (rename1 `ArrayT _ n` >> Cases_on `n` >> simp[]) >>
  simp[comp_bind_def, comp_return_def, fresh_var_def]
QED

val module_invoke_size_at =
  let
    val rhs = snd (dest_imp (concl checked_module_invoke_size));
    fun var name = valOf (List.find (fn v => fst (dest_var v) = name) (free_vars rhs))
  in list_mk_abs (map var ["func", "inst", "src", "name"], rhs) end;

val module_arity_at = ``\deploy mods layouts addr func inst.
  ?src name. ^module_invoke_size_at func inst src name``;

fun accept_module_invoke_payload th =
  simp_tac bool_ss [] >> ACCEPT_TAC (SIMP_RULE bool_ss [] (full_beta th));

Triviality checked_body_module_invoke_sizes:
  check_contract deploy layouts addr mods = SOME art ==>
  ^index_direct_calls (^module_index_env mods deploy) (^index_excluded_root art) func
    (^module_arity_at deploy mods layouts addr func)
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >>
  disch_then (funpow 5 (CONJUNCTS_THEN2 ASSUME_TAC) ASSUME_TAC) >>
  rename1 `_ = IntCall abstract qualified` >>
  qpat_x_assum `_ = IntCall abstract qualified` SUBST_ALL_TAC >>
  PairCases_on `qualified` >>
  rule_assum_tac BETA_RULE >> BETA_TAC >>
  qpat_x_assum `~(expr_short_builtin_root _ \/ _)` mp_tac >>
  simp[expr_short_builtin_root_def] >> strip_tac >>
  qexistsl_tac [`qualified0`,`qualified1`] >>
  mp_tac (full_beta (Q.INST [`src` |-> `qualified0`, `name` |-> `qualified1`,
    `ty` |-> `ty`, `ann` |-> `abstract`, `supplied` |-> `es`, `default_ret` |-> `dflt`,
    `art` |-> `art`, `env` |-> `env`, `ce` |-> `ce`, `func` |-> `func`,
    `first` |-> `start`, `last` |-> `stop`] checked_module_invoke_size)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[])) >> simp[]
QED

Triviality checked_module_expr_invoke_sizes:
  check_contract deploy layouts addr mods = SOME art /\
  ^module_index_env mods deploy ce /\ ~supported_expr_exists (^index_excluded_root art) e ==>
  ^contained_value_invokes func (^module_arity_at deploy mods layouts addr func) (compile_expr ce ty e)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `^module_index_env mods deploy`,
    `R` |-> `^index_excluded_root art`, `Q` |-> `^module_arity_at deploy mods layouts addr func`]
    contained_expr_invokes_mutual)) >>
  impl_tac
  >- (conj_tac >- (match_mp_tac (full_beta checked_body_module_invoke_sizes) >> simp[]) >>
      conj_tac
      >- (qx_gen_tac `call_env` >> strip_tac >> disj2_tac >>
          qx_genl_tac [`call_ty`,`abstract`,`id`,`args`,`default_ret`,`default_expr`] >>
          PairCases_on `id` >> strip_tac >>
          qpat_x_assum `~(expr_short_builtin_root _ \/ _)` mp_tac >>
          simp[expr_short_builtin_root_def] >> strip_tac >>
          drule_all (full_beta checked_module_default_avoids_calls) >> strip_tac >>
          mp_tac (full_beta (Q.INST [
            `Q` |-> `^module_arity_at deploy mods layouts addr func`,
            `func` |-> `func`, `e` |-> `default_expr`, `ty` |-> `expr_type default_expr`,
            `ce` |-> `cenv_without_defaults call_env (nsid_to_string (id0,id1))`]
            call_free_expression_index)) >> fs[]) >>
      simp[]) >>
  disch_then (qspecl_then [`ce`,`ty`,`e`] mp_tac o cj 1) >> simp[]
QED

Triviality checked_module_stmts_invoke_sizes:
  check_contract deploy layouts addr mods = SOME art /\
  ^module_index_env mods deploy ce /\
  env.fn_sigs = art.cta_fn_sigs /\
  type_stmts env src_ret ss = SOME next ==>
  ^contained_unit_invokes func (^module_arity_at deploy mods layouts addr func)
    (compile_stmts ce lc rt ss)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  drule_all (full_beta typed_stmts_avoid_bad_index_roots) >> disch_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `^module_index_env mods deploy`,
    `R` |-> `^index_excluded_root art`, `Q` |-> `^module_arity_at deploy mods layouts addr func`]
    contained_stmt_invokes_mutual)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          match_mp_tac (full_beta (Q.INST [`art` |-> `art`]
            checked_module_expr_invoke_sizes)) >> simp[]) >>
      rpt gen_tac >> strip_tac >>
      match_mp_tac (full_beta declared_local_keeps_module_index_env) >> simp[]) >>
  disch_then (qspecl_then [`ce`,`lc`,`rt`,`ss`] mp_tac o cj 2) >> simp[]
QED

Triviality checked_module_declaration_names:
  check_contract deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops ==>
  supported_declaration_names tops
Proof
  strip_tac >>
  `MEM (src,tops) mods` by metis_tac[ALOOKUP_MEM] >>
  `supported_selectors_distinct tops` by
    drule_all_then ACCEPT_TAC check_contract_module_selectors_distinct >>
  drule_all check_contract_supported_declaration_names_mods >> simp[]
QED

Triviality checked_module_source_body_typing:
  check_contract deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
  check_function_body_in_mode deploy vis ==>
  (function_entry_env art mods src vis formals).fn_sigs = art.cta_fn_sigs /\
  ?next. type_stmts (function_entry_env art mods src vis formals) ret
    (subst_consts_stmts_mods (consts_env_mods mods) stmts) = SOME next
Proof
  strip_tac >>
  simp[whitelistCheckerDeclsTheory.function_entry_env_fn_sigs] >>
  drule_all check_contract_function_body_MEM >>
  simp[check_function_body_def, LET_THM, IS_SOME_EXISTS]
QED

Triviality checked_module_body_invoke_sizes:
  check_contract deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
  check_function_body_in_mode deploy vis ==>
  !ce lc rt. ^module_index_env mods deploy ce ==>
    ^contained_unit_invokes func (^module_arity_at deploy mods layouts addr func)
      (compile_stmts ce lc rt (subst_consts_stmts_mods (consts_env_mods mods) stmts))
Proof
  BETA_TAC >> strip_tac >>
  drule_all checked_module_source_body_typing >> strip_tac >>
  rename1 `type_stmts _ ret (subst_consts_stmts_mods _ stmts) = SOME next` >>
  rpt gen_tac >> strip_tac >>
  mp_tac (full_beta (Q.INST [`art` |-> `art`,
    `env` |-> `function_entry_env art mods src vis formals`,
    `src_ret` |-> `ret`, `next` |-> `next`,
    `ss` |-> `subst_consts_stmts_mods (consts_env_mods mods) stmts`]
      checked_module_stmts_invoke_sizes)) >>
  simp[]
QED

Triviality module_callee_resolved_cut:
  check_contract deploy layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (!row. MEM row sources ==> MEM row (ints ++ imp_ctors)) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent) sources /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  lowering_context_ok ctx /\ entry_name = (if deploy then "__deploy" else "__entry") /\
  ALOOKUP mods src = SOME tops /\ vis <> External /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  lookup_function (internal_fn_label
    (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
    (nsid_to_string (src,name)) (MAP SND formals) deploy)
    ctx.ctx_functions = SOME callee ==>
  ?ce params has_buf is_nr key trans view ctor_mode ilen ss rt
     entry after bb prefix rest prior old.
    packages = prefix ++
      [(callee.fn_name,ce,params,has_buf,is_nr,key,trans,view,ctor_mode,ilen,ss,rt)] ++ rest /\
    compile_internal_fn_bodies prefix start = ((),prior) /\
    new_block callee.fn_name prior = (old,entry) /\
    (callee.fn_name,ce,params,has_buf,is_nr,key,trans,view,ctor_mode,ilen,ss,rt) =
      set_internal_package_target target
        (package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent
          (src,subst_consts_fn_mods (consts_env_mods mods)
            (mut,nr,raw,name,formals,defaults,ret,stmts))) /\
    compile_internal_function ce params has_buf is_nr key trans view ctor_mode ilen ss rt entry =
      ((),after) /\
    fn_has_code entry after callee /\ entry.cs_current_insts = [] /\
    entry_block callee = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
    (!i. MEM i (fn_insts callee) <=> MEM i (added_insts entry after))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_then assume_tac lookup_function_selected_name >>
  drule_then assume_tac lookup_function_MEM >>
  `callee.fn_name <> entry_name` by
    (qpat_assum `callee.fn_name = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     Cases_on `deploy` >> fs[internal_fn_label_def]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) callee.fn_blocks)` by
    (drule lowering_context_ok_bridge >> simp[EVERY_MEM, fn_labels_def] >> metis_tac[]) >>
  drule_all extract_internal_instruction_cut_with_package_prefix >>
  disch_then (qx_choosel_then [`ce`,`params`,`has_buf`,`is_nr`,`key`,`trans`,
    `view`,`ctor_mode`,`ilen`,`ss`,`rt`,`entry`,`after`,`bb`,`prefix`,
    `rest`,`prior`,`old`] strip_assume_tac) >>
  qpat_assum `packages = MAP _ sources` (fn map_eq =>
    qpat_x_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages`
      (mp_tac o REWRITE_RULE [map_eq])) >>
  simp_tac bool_ss [MEM_MAP, combinTheory.o_DEF] >> strip_tac >>
  rename1 `MEM row sources` >> PairCases_on `row` >>
  `MEM (row0,row1,row2,row3,row4,row5,row6,row7,row8) (ints ++ imp_ctors)` by simp[] >>
  `build_func_ids_mods 0 mods (nsid_to_string (row0,row4)) =
    build_func_ids_mods 0 mods (nsid_to_string (src,name))` by
    (qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _` mp_tac >>
     simp[package_internal_fn_unit_def, set_internal_package_target_def] >>
     disch_then (ACCEPT_TAC o SYM o MATCH_MP internal_fn_label_id_11 o cj 1)) >>
  `ALL_DISTINCT (MAP FST mods)` by
    (drule check_contract_namespaces_ok >> simp[contract_namespaces_ok_def]) >>
  `!src tops. ALOOKUP mods src = SOME tops ==> supported_declaration_names tops` by
    (rpt gen_tac >> strip_tac >> drule_all checked_module_declaration_names >> simp[]) >>
  `(row0,row1,row2,row3,row4,row5,row6,row7,row8) = (src,
      subst_consts_fn_mods (consts_env_mods mods) (mut,nr,raw,name,formals,defaults,ret,stmts))` by
    (match_mp_tac (Q.INST [`exps` |-> `exps`,`exts` |-> `exts`,`ints` |-> `ints`,
      `fb` |-> `fb`,`ctor` |-> `ctor`,`imp_ctors` |-> `imp_ctors`,
      `tops` |-> `tops`,`vis` |-> `vis`] checked_classified_internal_id_unique) >>
     simp[fn_decl_name_def] >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`ce`,`params`,`has_buf`,`is_nr`,`key`,`trans`,`view`,
    `ctor_mode`,`ilen`,`ss`,`rt`,`entry`,`after`,`bb`,`prefix`,`rest`,`prior`,`old`] >>
  gvs[]
QED

Triviality source_internal_package_body_fields:
  (label,ce,params,has_buf,is_nr,key,trans,view,ctor_mode,ilen,ss,rt) =
    set_internal_package_target target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent
        (src,subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,raw,name,formals,defaults,ret,stmts))) ==>
  ss = subst_consts_stmts_mods (consts_env_mods mods) stmts /\
  rt = (if ret = NoneT then NONE else SOME ret) /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  ce.ce_returns_count = returns_stack_count
    (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s)) ret
Proof
  disch_then ((REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o SIMP_RULE (srw_ss())
    [package_internal_fn_unit_def, set_internal_package_target_def,
     subst_consts_fn_mods_def, LET_THM]) >>
  qpat_assum `ce = _` SUBST1_TAC >>
  simp[update_cenv_nonreentrant_def, build_compile_env_unit_def, LET_THM] >>
  rpt (pairarg_tac >> simp[])
QED

Triviality typed_source_internal_package_return_arity:
  packages = prefix ++ [(callee.fn_name,ce,params,has_buf,is_nr,key,trans,
                          view,ctor_mode,ilen,ss,rt)] ++ rest /\
  shape_state start /\
  EVERY (internal_fn_shape_mode_ok F) packages /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
  compile_internal_fn_bodies prefix start = ((),prior) /\
  new_block callee.fn_name prior = (old,entry) /\
  (callee.fn_name,ce,params,has_buf,is_nr,key,trans,view,ctor_mode,ilen,ss,rt) =
    set_internal_package_target target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent
        (src,subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,raw,name,formals,defaults,ret,stmts))) /\
  compile_internal_function ce params has_buf is_nr key trans view ctor_mode ilen ss rt entry =
    ((),after) /\
  fn_has_code entry after callee /\ entry.cs_current_insts = [] /\
  entry_block callee = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
  (!i. MEM i (fn_insts callee) <=> MEM i (added_insts entry after)) /\
  type_stmts typing ret (subst_consts_stmts_mods (consts_env_mods mods) stmts) =
    SOME typed ==>
  IS_SOME (fn_retpc_param callee) /\
  EVERY (\r. raw_return_user_arity r =
    SOME (returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s)) ret))
    (fn_return_insts callee)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  conj_tac >- drule_all_then ACCEPT_TAC compile_internal_function_retpc >>
  drule source_internal_package_body_fields >> strip_tac >>
  qpat_assum `ce.ce_returns_count = _` (SUBST1_TAC o SYM) >>
  match_mp_tac (full_beta (Q.INST [`ty` |-> `ret`, `typing` |-> `typing`,
    `label` |-> `callee.fn_name`, `nr` |-> `is_nr`, `ctor` |-> `ctor_mode`,
    `stmts` |-> `subst_consts_stmts_mods (consts_env_mods mods) stmts`]
      typed_internal_package_prefix_return_arity)) >>
  qpat_x_assum `ss = _` SUBST_ALL_TAC >>
  qpat_x_assum `rt = _` SUBST_ALL_TAC >>
  asm_simp_tac bool_ss [iffLR EQ_IMP_THM] >>
  conj_tac >- (qexists_tac `typed` >> REFL_TAC) >>
  gen_tac >> mp_tac (full_beta (Q.SPECL
    [`typing`, `body_env`, `NoLoop`, `ret`, `subst_consts_stmts_mods (consts_env_mods mods) stmts`]
    typed_internal_body_return_arity)) >> asm_simp_tac bool_ss []
QED

Triviality module_callee_count_and_invokes:
  check_contract deploy layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (!row. MEM row sources ==> MEM row (ints ++ imp_ctors)) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent) sources /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  lowering_context_ok ctx /\ entry_name = (if deploy then "__deploy" else "__entry") /\
  ALOOKUP mods src = SOME tops /\ vis <> External /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  lookup_function (internal_fn_label
    (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
    (nsid_to_string (src,name)) (MAP SND formals) deploy)
    ctx.ctx_functions = SOME callee ==>
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) =
    LENGTH formals +
    (if returns_stack_count
       (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s))
       ret = 0 /\ ret <> NoneT then 1 else 0) + 1 /\
  (function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
   check_function_body_in_mode deploy vis ==>
   EVERY (\i. i.inst_opcode = INVOKE ==> ^module_arity_at deploy mods layouts addr callee i)
     (fn_insts callee) /\
   (shape_state start /\ EVERY (internal_fn_shape_mode_ok F) packages /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) ==>
    IS_SOME (fn_retpc_param callee) /\
    EVERY (\r. raw_return_user_arity r =
      SOME (returns_stack_count
        (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s)) ret))
      (fn_return_insts callee)))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all module_callee_resolved_cut >> strip_tac >>
  reverse conj_tac
  >- (strip_tac >> conj_tac
      >- suspend "nested_invokes" >>
      strip_tac >>
      drule_all checked_module_source_body_typing >> strip_tac >>
      match_mp_tac (Q.INST [`typing` |-> `function_entry_env art mods src vis formals`,
        `typed` |-> `next`]
        typed_source_internal_package_return_arity) >>
      asm_simp_tac bool_ss []) >>
  drule_then assume_tac lookup_function_MEM >>
  `ALL_DISTINCT (fn_insts callee)` by
    (drule lowering_context_ok_static_integrity >> strip_tac >>
     drule_all ctx_inst_ids_distinct_fn >> disch_then (irule o MATCH_MP ALL_DISTINCT_MAP)) >>
  `!i. MEM i (fn_insts callee) ==> MEM i (added_insts entry after)` by simp[] >>
  assume_tac stmt_no_param_suffix_theorem >>
  drule_all_then assume_tac internal_call_entry_parameter_count >>
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _`
    mp_tac >>
  simp[package_internal_fn_unit_def, set_internal_package_target_def, subst_consts_fn_mods_def, LET_THM] >>
  strip_tac >>
  qpat_assum `LENGTH (FILTER _ (fn_entry_insts callee)) = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[LENGTH_ZIP, LENGTH_compute_pass_via_stack, combinTheory.o_DEF] >>
  decide_tac
QED
Resume module_callee_count_and_invokes[nested_invokes]:
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _`
    mp_tac >>
  simp[package_internal_fn_unit_def, set_internal_package_target_def, subst_consts_fn_mods_def, LET_THM] >>
  strip_tac >>
  mp_tac (full_beta (Q.INST [`func` |-> `callee`, `art` |-> `art`,
    `src` |-> `src`, `tops` |-> `tops`, `name` |-> `name`, `vis` |-> `vis`,
    `mut` |-> `mut`, `nr` |-> `nr`, `raw` |-> `raw`, `ret` |-> `ret`,
    `formals` |-> `formals`, `defaults` |-> `defaults`, `stmts` |-> `stmts`,
    `deploy` |-> `deploy`, `mods` |-> `mods`, `layouts` |-> `layouts`, `addr` |-> `addr`]
      checked_module_body_invoke_sizes)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_tac >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> ^module_arity_at deploy mods layouts addr callee i)
     (added_insts entry after)` by
    (BETA_TAC >>
     mp_tac (full_beta (Q.INST [
       `E` |-> `^module_index_env mods deploy`,
       `Q` |-> `^module_arity_at deploy mods layouts addr callee`,
       `func` |-> `callee`, `has_rb` |-> `has_buf`, `cap` |-> `ilen`, `rt` |-> `rt`,
       `nr` |-> `is_nr`, `ctor` |-> `ctor_mode`]
       index_internal_generator_with_env)) >>
     impl_tac
     >- (conj_tac
         >- (rpt gen_tac >>
             simp[update_cenv_nonreentrant_def, build_compile_env_unit_def, LET_THM] >>
             rpt (pairarg_tac >> simp[])) >>
         conj_tac
         >- (gen_tac >> strip_tac >>
             qpat_assum `ss = _` SUBST1_TAC >>
             qpat_assum `!ce lc rt. _` (match_mp_tac o SPEC_ALL) >> asm_rewrite_tac []) >>
         asm_rewrite_tac []) >>
     simp_tac bool_ss []) >>
  rule_assum_tac BETA_RULE >> fs[EVERY_MEM, combinTheory.o_DEF]
QED
Finalise module_callee_count_and_invokes[local]

val reachable_invoke_property = ``\P ctx.
  !func inst nm args callee.
    MEM func (reachable_ctx ctx).ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
    lookup_function nm (reachable_ctx ctx).ctx_functions = SOME callee ==>
    P (func:ir_function) (inst:instruction) (nm:string) (args:operand list) (callee:ir_function)``;

val invoke_arity = ``\inst (nm:string) (args:operand list) (callee:ir_function).
  LENGTH (rotate_invoke_ops inst.inst_operands) =
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))``;

val invoke_returns = ``\inst (callee:ir_function).
  IS_SOME (fn_retpc_param callee) /\
  EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
    (fn_return_insts callee)``;

val reachable_invoke_arity_at = ``\ctx.
  !func inst nm args callee.
    MEM func (reachable_ctx ctx).ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
    lookup_function nm (reachable_ctx ctx).ctx_functions = SOME callee ==>
    LENGTH (rotate_invoke_ops inst.inst_operands) =
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))``;

Triviality lookup_member_in_distinct_context:
  ctx_distinct_fn_names ctx /\ MEM func ctx.ctx_functions ==>
  lookup_function func.fn_name ctx.ctx_functions = SOME func
Proof
  strip_tac >>
  `MEM func.fn_name (MAP (\f. f.fn_name) ctx.ctx_functions)` by
    (simp[MEM_MAP] >> qexists_tac `func` >> simp[]) >>
  drule lookup_function_exists_for_name >> strip_tac >>
  drule_then assume_tac lookup_function_selected_name >>
  drule_then assume_tac lookup_function_MEM >>
  fs[ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  irule distinct_function_names_unique >> metis_tac[]
QED

Triviality reachable_context_invoke_properties:
  ctx_wf ctx /\ ctx.ctx_entry = SOME entry /\
  (!func. lookup_function entry ctx.ctx_functions = SOME func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q func i) (fn_insts func)) /\
  (!func inst nm args callee. inst.inst_opcode = INVOKE /\ Q func inst /\
     decode_invoke inst = SOME (nm,args) /\
     lookup_function nm ctx.ctx_functions = SOME callee ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q callee i) (fn_insts callee) /\
     P inst nm args callee) ==>
  ^reachable_invoke_property (\func inst nm args callee. Q func inst /\ P inst nm args callee) ctx
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!nm. fcg_path ctx entry nm ==>
     !func. lookup_function nm ctx.ctx_functions = SOME func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> Q func i) (fn_insts func)` by
    (PURE_REWRITE_TAC [fcgDefsTheory.fcg_path_def] >>
     ho_match_mp_tac relationTheory.RTC_ALT_RIGHT_INDUCT >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qx_genl_tac [`src`,`tgt`] >>
     simp_tac bool_ss [fcgDefsTheory.fn_directly_calls_def, PULL_EXISTS] >>
     qx_genl_tac [`caller`,`inst`,`args`] >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
     qx_gen_tac `callee` >> strip_tac >>
     `decode_invoke inst = SOME (tgt,args)` by simp[decode_invoke_def] >>
     qpat_x_assum `!func. lookup_function src _ = SOME func ==> _`
       (drule_then (assume_tac o PURE_REWRITE_RULE [EVERY_MEM])) >>
     `Q caller inst` by
       (qpat_assum `!i. MEM i (fn_insts caller) ==> _`
          (mp_tac o BETA_RULE o Q.SPEC `inst`) >> asm_simp_tac bool_ss []) >>
     qpat_x_assum `!func inst nm args callee. _`
       (qspecl_then [`caller`,`inst`,`tgt`,`args`,`callee`] mp_tac) >> simp[]) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM func ctx.ctx_functions /\ fcg_is_reachable (fcg_analyze ctx) func.fn_name` by
     fs[reachable_ctx_def, MEM_FILTER] >>
  `ctx_distinct_fn_names ctx` by fs[ctx_wf_def] >>
  `lookup_function func.fn_name ctx.ctx_functions = SOME func` by
    drule_all_then ACCEPT_TAC lookup_member_in_distinct_context >>
  `fcg_path ctx entry func.fn_name` by
    (drule_all fcg_analyze_reachable_sound >> simp[]) >>
  `Q func inst` by
    (qpat_x_assum `!nm. fcg_path ctx entry nm ==> _`
       (fn th => qpat_assum `fcg_path ctx entry func.fn_name`
          (mp_tac o Q.SPEC `func` o MATCH_MP (Q.SPEC `func.fn_name` th))) >>
     asm_simp_tac bool_ss [] >>
     disch_then (mp_tac o BETA_RULE o Q.SPEC `inst` o REWRITE_RULE [EVERY_MEM]) >>
     asm_simp_tac bool_ss []) >>
  `lookup_function nm ctx.ctx_functions = SOME callee` by
    (qpat_assum `lookup_function nm (reachable_ctx ctx).ctx_functions = SOME callee`
       (fn th => assume_tac (MATCH_MP lookup_function_selected_name th) >>
                 assume_tac (MATCH_MP lookup_function_MEM th)) >>
     `MEM callee ctx.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
     `lookup_function callee.fn_name ctx.ctx_functions = SOME callee` by
        (irule lookup_member_in_distinct_context >> simp[]) >>
     qpat_assum `callee.fn_name = nm` (fn eq => PURE_ONCE_REWRITE_TAC [GSYM eq]) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `!func inst nm args callee. _`
    (qspecl_then [`func`,`inst`,`nm`,`args`,`callee`] mp_tac) >> simp[]
QED

Triviality packaged_descriptor_layout:
  MAP (\fn. fn.fn_name) ctx.ctx_functions =
    entry_name :: MAP FST (internal_fn_descriptors packages) /\
  ctx_distinct_fn_names ctx /\
  EVERY (\p. internal_label_ok (FST p)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) ==>
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages)
Proof
  strip_tac >> conj_tac
  >- (qpat_assum `MAP _ ctx.ctx_functions = entry_name :: _` (fn names =>
       qpat_assum `ctx_distinct_fn_names ctx`
         (ACCEPT_TAC o cj 2 o PURE_REWRITE_RULE
            [ctx_distinct_fn_names_def, ctx_fn_names_def, names, ALL_DISTINCT]))) >>
  simp_tac bool_ss [EVERY_MEM, internal_fn_descriptors_map, MEM_MAP, PULL_EXISTS] >>
  qx_gen_tac `pkg` >> strip_tac >>
  qpat_assum `EVERY (\p. internal_label_ok (FST p)) packages`
    (mp_tac o BETA_RULE o Q.SPEC `pkg` o REWRITE_RULE [EVERY_MEM]) >>
  PairCases_on `pkg` >>
  asm_simp_tac bool_ss [UNCURRY, FST, SND] >>
  strip_tac >> conj_tac
  >- (Cases_on `pkg0` >> fs[internal_label_ok_def]) >>
  qpat_assum `EVERY _ (all_blocks start)` mp_tac >>
  simp_tac (srw_ss()) [EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Triviality packaged_module_reachable_invoke_arity:
  check_contract deploy layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (!row. MEM row sources ==> MEM row (ints ++ imp_ctors)) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent) sources /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\p. internal_label_ok (FST p)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx /\ entry_name = (if deploy then "__deploy" else "__entry") /\
  out.ctx_functions = ctx.ctx_functions /\ out.ctx_entry = SOME entry_name /\
  action (initial_compile_state entry_name) = ((),start) /\
  (!func. ^contained_unit_invokes func (^module_arity_at deploy mods layouts addr func) action) ==>
  ^reachable_invoke_property (\func inst nm args callee.
    ^module_arity_at deploy mods layouts addr func inst /\ ^invoke_arity inst nm args callee /\
    (shape_state start ==> ^invoke_returns inst callee)) out
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `EVERY (internal_fn_shape_mode_ok F) packages /\
   EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages)` by
    (drule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
     impl_tac
     >- simp[EVERY_MEM, FORALL_PROD, expr_shape_root_mode_dynamic,
             dynamic_raw_expr_shape, dynamic_raw_stmt_shape] >>
     disch_then ACCEPT_TAC) >>
  drule extract_context_internal_names >> strip_tac >>
  drule lowering_context_ok_integrity >> strip_tac >>
  `ctx_wf out` by
    (PURE_REWRITE_TAC [ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def] >>
     conj_tac
     >- (qpat_assum `out.ctx_functions = _` SUBST1_TAC >>
         fs[ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
     qexists_tac `entry_name` >> asm_simp_tac bool_ss [MEM]) >>
  drule_all_then strip_assume_tac packaged_descriptor_layout >>
  match_mp_tac (full_beta (Q.INST [`ctx` |-> `out`, `entry` |-> `entry_name`,
    `Q` |-> `^module_arity_at deploy mods layouts addr`,
    `P` |-> `\inst nm args callee. ^invoke_arity inst nm args callee /\
      (shape_state start ==> ^invoke_returns inst callee)`] reachable_context_invoke_properties)) >>
  simp_tac bool_ss [] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >>
      drule_then assume_tac lookup_function_selected_name >>
      drule_then assume_tac lookup_function_MEM >>
      `MEM func ctx.ctx_functions` by
        (qpat_assum `out.ctx_functions = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
      mp_tac (full_beta (Q.INST [
        `Q` |-> `^module_arity_at deploy mods layouts addr func`] index_extracted_entry)) >>
      impl_tac
      >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
          qpat_assum `!func st. ci_mono _ _ /\ _`
            (ACCEPT_TAC o full_beta o Q.SPEC `func`)) >>
  simp_tac bool_ss []) >>
  qx_genl_tac [`func`,`inst`,`nm`,`args`,`callee`] >> strip_tac >>
  rename1 `MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops` >>
  qpat_x_assum `decode_invoke inst = SOME (nm,args)` mp_tac >>
  qpat_x_assum `lookup_function nm _ = SOME callee` mp_tac >>
  qpat_assum `decode_invoke inst = SOME (internal_fn_label (build_func_ids_mods _ _ _) _ _ _,_)` (fn th =>
    PURE_REWRITE_TAC [th, optionTheory.SOME_11, PAIR_EQ]) >>
  disch_then (fn lookup => strip_tac >> assume_tac lookup) >>
  qpat_x_assum `internal_fn_label _ _ _ _ = nm` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `lookup_function _ out.ctx_functions = SOME callee`
    (fn lookup => qpat_assum `out.ctx_functions = _`
      (fn eq => assume_tac (PURE_REWRITE_RULE [eq] lookup))) >>
  qpat_assum `check_contract deploy layouts addr mods = SOME art` (fn checked =>
    mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (full_beta
      (Q.INST [`ctx` |-> `ctx`,`entry_name` |-> `entry_name`,`callee` |-> `callee`]
        module_callee_count_and_invokes))) checked)) >>
  disch_then (fn th =>
    mp_tac (SIMP_RULE bool_ss [AND_IMP_INTRO] th)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE asm_simp_tac bool_ss [])) >>
  strip_tac >>
  conj_tac
  >- (qpat_x_assum `_ /\ _ ==> EVERY _ (fn_insts callee) /\ _` mp_tac >>
      asm_simp_tac bool_ss []) >>
  conj_tac
  >- (qpat_assum `LENGTH (rotate_invoke_ops inst.inst_operands) = _` SUBST1_TAC >>
      first_assum (ACCEPT_TAC o SYM)) >>
  strip_tac >>
  qpat_x_assum `packages = MAP _ sources` (fn eq =>
    qpat_x_assum `_ /\ _ ==> EVERY _ (fn_insts callee) /\ _`
      (mp_tac o PURE_REWRITE_RULE [GSYM eq])) >>
  asm_simp_tac bool_ss [] >>
  disch_then (ACCEPT_TAC o CONJUNCT2)
QED

Theorem constructor_package_module_index_env:
  classify_functions_unit mods exps = (exts,ints,fb,SOME cf,imp_ctors) /\
  set_constructor_package_target target (package_constructor_unit mods tr keys cf) =
    (ce,args,pay,nr,key,use_trans,ss,rt) ==>
  (?mut raw name formals ds. cf = (mut,nr,raw,name,formals,ds,rt,ss)) /\
  !imm off size st exit.
    ^module_index_env mods T
      ((FST (compile_register_constructor_args
        (ce with ce_imm_alloca := imm) args off size st)) with ce_ctor_exit_label := SOME exit)
Proof
  BETA_TAC >> PairCases_on `cf` >>
  simp[package_constructor_unit_def, set_constructor_package_target_def, LET_THM] >>
  strip_tac >> gvs[] >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `FST (compile_register_constructor_args prepared pos_args off nbytes st)` >>
  qspecl_then [`pos_args`, `prepared`, `off`, `nbytes`, `st`]
    strip_assume_tac constructor_register_index_environment >>
  asm_simp_tac bool_ss [] >> simp[Abbr `prepared`] >>
  simp[update_cenv_nonreentrant_def, build_compile_env_unit_def, LET_THM] >>
  rpt (pairarg_tac >> simp[])
QED

Triviality linked_constructor_action_invoke_arity:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,SOME cf,imp_ctors) /\
  set_constructor_package_target target
    (package_constructor_unit mods T (K global_nonreentrant_slot) cf) =
    (ce,args,pay,nr,key,tr,ss,rt) ==>
  ^contained_unit_invokes func (^module_arity_at T mods layouts addr func)
    (compile_generate_deploy T n cap args 0 [] ce ss pay nr key tr)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `?tops. ALOOKUP mods NONE = SOME tops` by
    (drule check_contract_namespaces_ok >> simp[contract_namespaces_ok_def, IS_SOME_EXISTS]) >>
  drule_all linked_deploy_constructor_source >> strip_tac >>
  rename1 `MEM (FunctionDecl Deploy mut F F "__init__" formals [] NoneT stmts) tops` >>
  `module_allocated layouts addr NONE tops` by
    drule_all_then ACCEPT_TAC check_contract_main_module_allocated >>
  `function_live layouts addr mods (live_functions layouts addr mods) (NONE,"__init__")` by
    (irule module_allocated_function_live >> qexists_tac `tops` >> simp[]) >>
  mp_tac (full_beta (Q.INST [`deploy` |-> `T`, `src` |-> `NONE:num option`,
    `vis` |-> `Deploy`, `mut` |-> `mut`, `nr` |-> `F`, `raw` |-> `F`,
    `name` |-> `"__init__"`, `formals` |-> `formals`, `defaults` |-> `[]:expr list`,
    `ret` |-> `NoneT`, `stmts` |-> `stmts`, `addr` |-> `addr`,
    `art` |-> `art`, `layouts` |-> `layouts`, `tops` |-> `tops`]
      checked_module_body_invoke_sizes)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[check_function_body_in_mode_def])) >>
  disch_tac >>
  qpat_x_assum `set_constructor_package_target _ _ = _` (mp_tac o SYM) >>
  qpat_assum `cf = _` SUBST1_TAC >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss())
    [package_constructor_unit_def, set_constructor_package_target_def, LET_THM]) >>
  mp_tac (full_beta (Q.INST [`E` |-> `^module_index_env mods T`,
    `Q` |-> `^module_arity_at T mods layouts addr func`, `data_size` |-> `0n`]
    index_deploy_generator_with_env)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >>
          simp[update_cenv_nonreentrant_def, build_compile_env_unit_def, LET_THM] >>
          rpt (pairarg_tac >> simp[])) >>
      gen_tac >> strip_tac >> qpat_assum `ss = _` SUBST1_TAC >>
      qpat_assum `!ce lc rt. _` (match_mp_tac o SPEC_ALL) >> asm_rewrite_tac []) >>
  simp_tac bool_ss []
QED

Triviality checked_writer_constructor_package:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,SOME source,imp_ctors) /\
  set_constructor_package_target rp.rpol_target
    (package_constructor_unit mods T (K global_nonreentrant_slot) source) =
      (ce,args,pay,nr,key,tr,ss,rt) ==>
  (!imm st exit.
    ^module_index_env mods T ((FST (compile_register_constructor_args
      (ce with ce_imm_alloca := imm) args 0 0 st)) with ce_ctor_exit_label := SOME exit)) /\
  ~supported_stmts_expr_exists (^index_excluded_root art) ss
Proof
  BETA_TAC >> strip_tac >>
  drule_all (full_beta constructor_package_module_index_env) >> strip_tac >>
  conj_tac
  >- (rpt gen_tac >> first_x_assum (qspecl_then [`imm`,`0`,`0`,`st`,`exit`] ACCEPT_TAC)) >>
  `?tops. ALOOKUP mods NONE = SOME tops` by
    (drule check_contract_namespaces_ok >> simp[contract_namespaces_ok_def, IS_SOME_EXISTS]) >>
  drule_all linked_deploy_constructor_source >>
  disch_then (qx_choosel_then [`decl_mut`,`decl_args`,`decl_stmts`] strip_assume_tac) >>
  `module_allocated layouts addr NONE tops` by
    drule_all_then ACCEPT_TAC check_contract_main_module_allocated >>
  `function_live layouts addr mods (live_functions layouts addr mods) (NONE,"__init__")` by
    (irule module_allocated_function_live >> qexists_tac `tops` >> simp[]) >>
  mp_tac (Q.INST [`deploy` |-> `T`, `src` |-> `NONE:num option`, `vis` |-> `Deploy`,
    `mut` |-> `decl_mut`, `nr` |-> `F`, `raw` |-> `F`, `name` |-> `"__init__"`,
    `formals` |-> `decl_args`, `defaults` |-> `[]:expr list`, `ret` |-> `NoneT`,
    `stmts` |-> `decl_stmts`] checked_module_source_body_typing) >>
  simp[check_function_body_in_mode_def] >> strip_tac >>
  `ss = subst_consts_stmts_mods (consts_env_mods mods) decl_stmts` by fs[] >>
  qpat_x_assum `ss = _` SUBST1_TAC >>
  drule_all (full_beta typed_stmts_avoid_bad_index_roots) >> simp[]
QED

val raw_invoke_properties = ``\deploy mods layouts addr ctx.
  !func inst. MEM func ctx.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==>
    ^module_arity_at deploy mods layouts addr func inst /\
    (!nm args callee. decode_invoke inst = SOME (nm,args) /\
      lookup_function nm ctx.ctx_functions = SOME callee ==>
      LENGTH args + 1 =
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)))``;

Triviality packaged_module_raw_invoke_arity:
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (!row. MEM row sources ==> MEM row ints \/ deploy /\ MEM row imp_ctors) /\
  (!src f. MEM (src,f) sources ==>
    MEM (src,fn_decl_name f) (linked_live_functions mods exps)) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent) sources /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\p. internal_label_ok (FST p)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx /\ entry_name = (if deploy then "__deploy" else "__entry") /\
  action (initial_compile_state entry_name) = ((),start) /\
  (!func. ^contained_unit_invokes func (^module_arity_at deploy mods layouts addr func) action) ==>
  ^raw_invoke_properties deploy mods layouts addr ctx
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!row. MEM row sources ==> MEM row (ints ++ imp_ctors)` by
    metis_tac[MEM_APPEND] >>
  drule extract_context_internal_names >> strip_tac >>
  drule lowering_context_ok_integrity >> strip_tac >>
  drule_all_then strip_assume_tac packaged_descriptor_layout >>
  rpt gen_tac >> strip_tac >>
  `^module_arity_at deploy mods layouts addr func inst` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     Cases_on `func.fn_name = entry_name`
     >- (mp_tac (full_beta (Q.INST [
           `Q` |-> `^module_arity_at deploy mods layouts addr func`] index_extracted_entry)) >>
         impl_tac
         >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
             qpat_assum `!f st. ci_mono _ _ /\ _`
               (ACCEPT_TAC o full_beta o Q.SPEC `func`)) >>
         PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
         disch_then (qspec_then `inst` mp_tac) >> simp[]) >>
     `MEM func.fn_name (MAP FST (internal_fn_descriptors packages))` by
       (`MEM func.fn_name (MAP (\fn. fn.fn_name) ctx.ctx_functions)` by
          (simp[MEM_MAP] >> qexists_tac `func` >> simp[]) >>
        qpat_assum `MAP _ ctx.ctx_functions = entry_name :: _` (fn names =>
          pop_assum (mp_tac o PURE_REWRITE_RULE [names,MEM])) >>
        asm_rewrite_tac []) >>
     qpat_x_assum `MEM func.fn_name (MAP FST _)` mp_tac >>
     simp_tac bool_ss [internal_fn_descriptors_map, MAP_MAP_o, MEM_MAP,
       PULL_EXISTS, combinTheory.o_THM] >>
     qx_gen_tac `pkg` >> strip_tac >>
     PairCases_on `pkg` >>
     qpat_x_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages` mp_tac >>
     qpat_assum `packages = _`
       (fn eq => simp_tac bool_ss [eq, MEM_MAP, combinTheory.o_THM, PULL_EXISTS]) >>
     qx_gen_tac `row` >> strip_tac >>
     Cases_on `row` >> fs[] >> rename1 `MEM (src,decl) sources` >>
     mp_tac (Q.INST [`mode` |-> `deploy`, `src` |-> `src`, `f` |-> `decl`,
       `mods` |-> `mods`, `exps` |-> `exps`, `ints` |-> `ints`, `cf` |-> `ctor`, `ctors` |-> `imp_ctors`]
       classified_pool_origin) >>
     impl_tac
     >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         qpat_assum `!row. MEM row sources ==> MEM row ints \/ _`
           (qspec_then `(src,decl)` mp_tac) >> simp[]) >>
     disch_then (qx_choosel_then [`tops`,`vis`,`mut`,`nr`,`raw`,`name`,
       `formals`,`defaults`,`ret`,`stmts`] strip_assume_tac) >>
     `function_live layouts addr mods (live_functions layouts addr mods) (src,name)` by
       (match_mp_tac (Q.INST [`tops` |-> `tops`, `art` |-> `art`,
          `exps` |-> `exps`, `in_deploy` |-> `deploy`]
          vyperTypeCallGraphSoundnessTheory.linked_live_functions_function_live) >>
        asm_rewrite_tac [] >>
        qpat_assum `!owner f. MEM (owner,f) sources ==> _`
          (qspecl_then [`src`, `decl`] (fn th =>
             qpat_assum `MEM (src,decl) sources` (assume_tac o MATCH_MP th))) >>
        qpat_x_assum `MEM (src,fn_decl_name decl) _` mp_tac >>
        qpat_assum `decl = _` SUBST1_TAC >>
        simp[subst_consts_fn_mods_def, fn_decl_name_def]) >>
     `func.fn_name =
        internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
          (nsid_to_string (src,name)) (MAP SND formals) deploy` by
       (qpat_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _`
          (fn eq => mp_tac (AP_TERM (rator (mk_icomb (``FST``, lhs (concl eq)))) eq)) >>
        asm_simp_tac (srw_ss()) [package_internal_fn_unit_def,
          set_internal_package_target_def, subst_consts_fn_mods_def, LET_THM]) >>
     `lookup_function func.fn_name ctx.ctx_functions = SOME func` by
       (irule lookup_member_in_distinct_context >> simp[]) >>
     mp_tac (full_beta (Q.INST [`callee` |-> `func`,`formals` |-> `formals`,
       `src` |-> `src`,`tops` |-> `tops`,`vis` |-> `vis`,`mut` |-> `mut`,
       `nr` |-> `nr`,`raw` |-> `raw`,`name` |-> `name`,`defaults` |-> `defaults`,
       `ret` |-> `ret`,`stmts` |-> `stmts`]
       module_callee_count_and_invokes)) >>
     impl_tac
     >- (rpt conj_tac >>
         TRY (first_assum ACCEPT_TAC) >>
         TRY (qpat_assum `func.fn_name = internal_fn_label _ _ _ _` (fn eq =>
           qpat_assum `lookup_function func.fn_name _ = SOME func`
             (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
         asm_simp_tac (srw_ss()) [] >>
         qpat_assum `packages = _` (PURE_REWRITE_TAC o single o GSYM) >>
         first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o cj 2) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o BETA_RULE o Q.SPEC `inst` o REWRITE_RULE [EVERY_MEM] o cj 1) >>
     asm_simp_tac (srw_ss()) [arithmeticTheory.ADD_ASSOC, PULL_EXISTS, Excl "isPREFIX"]) >>
  conj_tac >- (BETA_TAC >> pop_assum (ACCEPT_TAC o full_beta)) >>
  pop_assum (strip_assume_tac o full_beta) >>
  qx_genl_tac [`nm`,`decoded_args`,`callee`] >> strip_tac >>
  drule_then assume_tac decode_rotate_invoke_length >>
  qpat_x_assum `decode_invoke inst = SOME (nm,decoded_args)` mp_tac >>
  qpat_assum `decode_invoke inst = SOME (internal_fn_label (build_func_ids_mods _ _ _) _ _ _,_)`
    (fn eq => PURE_REWRITE_TAC [eq, optionTheory.SOME_11, PAIR_EQ]) >>
  strip_tac >>
  qpat_x_assum `internal_fn_label _ _ _ _ = nm` (SUBST_ALL_TAC o SYM) >>
  rename1 `MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops` >>
  mp_tac (full_beta (Q.INST [`callee` |-> `callee`, `formals` |-> `formals`,
    `src` |-> `src`, `tops` |-> `tops`, `vis` |-> `vis`, `mut` |-> `mut`,
    `nr` |-> `nr`, `raw` |-> `raw`, `name` |-> `name`, `defaults` |-> `defaults`,
    `ret` |-> `ret`, `stmts` |-> `stmts`] module_callee_count_and_invokes)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
               asm_simp_tac (srw_ss()) []) >>
  strip_tac >> fs[]
QED

Triviality lower_vyper_deploy_module_invoke_properties_and_raw_arity:
  check_contract T layouts addr mods = SOME art /\
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit ==>
(^reachable_invoke_property (\func inst nm args callee.
    ^module_arity_at T mods layouts addr func inst /\ ^invoke_arity inst nm args callee /\
    ^invoke_returns inst callee) unit.cu_context) /\
  (exports_ok layouts addr mods exps ==> ^raw_invoke_properties T mods layouts addr unit.cu_context)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >> rename1 `_ = (exts,classified)` >>
  PairCases_on `classified` >>
  Cases_on `classified2`
  >- (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
      simp[lower_vyper_deploy_unit_mods_def, set_constructor_package_target_def,
           AllCaseEqs(), EVERY_APPEND, LET_THM] >> strip_tac >>
      `EVERY (\i. i.inst_opcode <> INVOKE) (state_insts (SND
         (compile_generate_deploy F (LENGTH bc)
          (compute_immutables_len_unit (get_struct_fields (make_struct_fields_map_mods mods)) mods)
          [] 0 [] (ARB with ce_target := rp.rpol_target) [] F F 0 F
          (initial_compile_state "__deploy"))))` by
         (`(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
          asm_simp_tac bool_ss [compile_generate_deploy_def, compile_internal_fn_bodies_def,
            comp_ignore_bind_def, exprSimAccountsTheory.comp_bind_comp_return] >>
          mp_tac (full_beta (Q.INST [`Q` |-> `K F:instruction -> bool`,
            `n` |-> `LENGTH (bc:byte list)`,
            `cap` |-> `compute_immutables_len_unit
              (get_struct_fields (make_struct_fields_map_mods mods)) mods`]
            (contained_guard `T` index_simple_deploy_guarded))) >>
          simp_tac bool_ss [combinTheory.K_THM] >>
          disch_then (qspec_then `initial_compile_state "__deploy"` mp_tac) >>
          simp[added_initial_insts, EVERY_MEM]) >>
      drule_all run_deploy_lowering_every_inst >>
      simp[EVERY_MEM, reachable_ctx_def, MEM_FILTER] >> metis_tac[]) >>
  qabbrev_tac `extent = compute_immutables_len_unit
     (get_struct_fields (make_struct_fields_map_mods mods)) mods` >>
  qabbrev_tac `sources = order_internals_unit
     (deploy_internal_order_unit (SOME x) (classified0 ++ classified3))
     (classified0 ++ classified3)` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
     package_internal_fn_unit mods T (K global_nonreentrant_slot) T extent) sources` >>
  qabbrev_tac `pkg = set_constructor_package_target rp.rpol_target
    (package_constructor_unit mods T (K global_nonreentrant_slot) x)` >>
  PairCases_on `pkg` >>
  `run_deploy_lowering T rp bc extent pkg1 0 packages
     pkg0 pkg6 pkg2 pkg3 pkg4 pkg5 "__deploy" = SOME unit` by
    (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
     qpat_assum `Abbrev ((_,_,_,_,_,_,_,_) = _)` (fn eq =>
       simp[lower_vyper_deploy_unit_mods_def, Abbr `extent`, Abbr `sources`,
         Abbr `packages`, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq),
         AllCaseEqs(), EVERY_APPEND, LET_THM])) >>
  drule deploy_internal_run_labels >> strip_tac >>
  rename1 `extract_context_with_internals "__deploy" packages final = SOME (ctx,data)` >>
  `unit.cu_context.ctx_entry = SOME "__deploy"` by
    (qpat_assum `unit.cu_context = _` SUBST1_TAC >>
     qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, install_immutable_reservation_def,
          mk_venom_context_def, AllCaseEqs()] >> strip_tac >> gvs[mk_venom_context_def]) >>
  `!func. ^contained_unit_invokes func (^module_arity_at T mods layouts addr func)
    (compile_generate_deploy T (LENGTH (bc:byte list)) extent pkg1 0 []
      pkg0 pkg6 pkg2 pkg3 pkg4 pkg5)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      qx_gen_tac `func` >>
      mp_tac (full_beta (Q.INST [`art` |-> `art`, `exps` |-> `exps`,
        `exts` |-> `exts`, `ints` |-> `classified0`, `fb` |-> `classified1`,
        `imp_ctors` |-> `classified3`, `cf` |-> `x`, `target` |-> `rp.rpol_target`,
        `n` |-> `LENGTH (bc:byte list)`, `cap` |-> `extent`, `func` |-> `func`,
        `ce` |-> `pkg0`, `args` |-> `pkg1`, `pay` |-> `pkg2`, `nr` |-> `pkg3`,
        `key` |-> `pkg4`, `tr` |-> `pkg5`, `ss` |-> `pkg6`, `rt` |-> `pkg7`,
        `layouts` |-> `layouts`, `addr` |-> `addr`] linked_constructor_action_invoke_arity)) >>
      impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> fs[markerTheory.Abbrev_def]) >>
      simp_tac bool_ss []) >>
  `lowering_context_ok ctx` by
    (qpat_assum `unit.cu_context = _` (fn eq =>
       qpat_assum `lowering_context_ok unit.cu_context`
         (ACCEPT_TAC o PURE_REWRITE_RULE [eq, reserve_immutables_write_context]))) >>
  `unit.cu_context.ctx_functions = ctx.ctx_functions` by
    (qpat_assum `unit.cu_context = _` SUBST1_TAC >>
     simp[install_immutable_reservation_def]) >>
  `EVERY (\p. internal_label_ok (FST p)) packages` by
    simp[Abbr `packages`, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
      package_internal_fn_unit_def, set_internal_package_target_def, internal_label_ok_def,
      internal_fn_label_def] >>
  reverse conj_tac
  >- (strip_tac >>
      `!src f. MEM (src,f) sources ==>
        MEM (src,fn_decl_name f) (linked_live_functions mods exps)` by
        (rpt strip_tac >>
         mp_tac (Q.INST [`cf` |-> `SOME x`, `ints` |-> `classified0`, `ctors` |-> `classified3`,
           `fb` |-> `classified1`, `src` |-> `src`, `f` |-> `f`, `art` |-> `art`] packaged_deploy_internal_live) >>
         asm_simp_tac bool_ss [Abbr `sources`]) >>
      `!row. MEM row sources ==> MEM row classified0 \/ MEM row classified3` by
        simp[Abbr `sources`, order_internals_unit_mem, pairTheory.FORALL_PROD, MEM_APPEND] >>
      mp_tac (full_beta (Q.INST [
        `deploy` |-> `T`, `entry_name` |-> `"__deploy"`,
        `ctx` |-> `ctx`, `ints` |-> `classified0`, `fb` |-> `classified1`,
        `ctor` |-> `SOME x`, `imp_ctors` |-> `classified3`,
        `target` |-> `rp.rpol_target`,
        `action` |-> `compile_generate_deploy T (LENGTH (bc:byte list)) extent pkg1 0 []
          pkg0 pkg6 pkg2 pkg3 pkg4 pkg5`] packaged_module_raw_invoke_arity)) >>
      simp_tac bool_ss [COND_CLAUSES] >>
      impl_tac >- (rpt conj_tac >> FIRST [
        first_assum accept_module_invoke_payload,
        simp[Abbr `packages`]]) >>
      qpat_assum `unit.cu_context.ctx_functions = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
      simp_tac bool_ss []) >>
  `shape_state start` by
    (drule (Q.INST [`static` |-> `F`] compile_generate_deploy_shape_mode) >>
     impl_tac
     >- (simp[internal_fn_descriptors_def, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
         PairCases_on `x` >>
         `cenv_static_mode_ok F
            (build_compile_env_unit mods NONE Deploy x0 x3 x4 x6 x7 T) /\
          (build_compile_env_unit mods NONE Deploy x0 x3 x4 x6 x7 T).ce_return_pc = NONE` by
           simp[Q.INST [`static` |-> `F`, `vis` |-> `Deploy`]
             build_compile_env_unit_static_mode, expr_shape_root_mode_dynamic,
             EVERY_MEM, dynamic_raw_expr_shape] >>
         qpat_assum `Abbrev ((_,_,_,_,_,_,_,_) = _)`
           (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
            SIMP_RULE (srw_ss()) [package_constructor_unit_def, set_constructor_package_target_def,
                                LET_THM, markerTheory.Abbrev_def]) >>
         gvs[update_cenv_nonreentrant_def, loweringShapePropsTheory.cenv_static_mode_ok_def,
             expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  qpat_assum `check_contract T layouts addr mods = SOME art` (fn checked =>
    mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (full_beta (Q.INST [
      `deploy` |-> `T`, `entry_name` |-> `"__deploy"`,
      `out` |-> `unit.cu_context`, `ctx` |-> `ctx`,
      `ints` |-> `classified0`, `fb` |-> `classified1`,
      `ctor` |-> `SOME x`, `imp_ctors` |-> `classified3`,
      `target` |-> `rp.rpol_target`,
      `action` |-> `compile_generate_deploy T (LENGTH (bc:byte list)) extent pkg1 0 []
        pkg0 pkg6 pkg2 pkg3 pkg4 pkg5`] packaged_module_reachable_invoke_arity))) checked)) >>
  disch_then (mp_tac o SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [
      first_assum accept_module_invoke_payload,
      (qpat_assum `unit.cu_context = _` (fn eq =>
         qpat_assum `lowering_context_ok unit.cu_context`
           (ACCEPT_TAC o PURE_REWRITE_RULE [eq, reserve_immutables_write_context]))),
      (simp[install_immutable_reservation_def] >> NO_TAC),
      (simp[Abbr `sources`, order_internals_unit_mem, pairTheory.FORALL_PROD] >> NO_TAC),
      (simp[Abbr `packages`, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
        package_internal_fn_unit_def, set_internal_package_target_def, internal_label_ok_def,
        internal_fn_label_def] >> NO_TAC)]) >>
  asm_simp_tac bool_ss [CONJ_ASSOC]
QED

Triviality lower_vyper_deploy_module_invoke_properties:
  check_contract T layouts addr mods = SOME art /\
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit ==>
  ^reachable_invoke_property (\func inst nm args callee.
    ^module_arity_at T mods layouts addr func inst /\ ^invoke_arity inst nm args callee /\
    ^invoke_returns inst callee) unit.cu_context
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta lower_vyper_deploy_module_invoke_properties_and_raw_arity) >>
  asm_simp_tac bool_ss [] >>
  disch_then (ACCEPT_TAC o cj 1)
QED

Theorem lower_vyper_deploy_module_invoke_arity:
  check_contract T layouts addr mods = SOME art /\
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit ==>
  ^reachable_invoke_arity_at unit.cu_context
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta lower_vyper_deploy_module_invoke_properties) >>
  asm_simp_tac bool_ss [IMP_CONJ_THM, FORALL_AND_THM] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality exported_fallback_allocated_decl:
  !exps src mut nr raw name args ds ret stmts.
    EVERY (\(name,owner).
      case ALOOKUP mods (SOME owner) of NONE => T
      | SOME tops => module_allocated layouts addr (SOME owner) tops) exps /\
    exported_fallback mods exps = SOME (src,(mut,nr,raw,name,args,ds,ret,stmts)) ==>
    ?tops. ALOOKUP mods src = SOME tops /\ module_allocated layouts addr src tops /\
      MEM (FunctionDecl External mut nr raw name args ds ret stmts) tops
Proof
  Induct >> simp[exported_fallback_def] >>
  qx_gen_tac `export` >> PairCases_on `export` >> rpt gen_tac >>
  simp_tac bool_ss [EVERY_DEF, UNCURRY, FST, SND] >> strip_tac >>
  qpat_x_assum `exported_fallback _ (_::_) = _` mp_tac >>
  simp_tac bool_ss [exported_fallback_def] >>
  Cases_on `export0 = "__default__"` >> asm_simp_tac bool_ss []
  >- (Cases_on `ALOOKUP mods (SOME export1)` >> fs[] >>
      TRY (strip_tac >> first_x_assum irule >> simp[] >> NO_TAC) >>
      rename1 `ALOOKUP mods (SOME export1) = SOME tops` >>
      Cases_on `FOLDR classify_function ([],[],NONE,NONE) tops` >>
      PairCases_on `r` >> rename1 `FOLDR classify_function _ _ = (es,is,fb,ct)` >>
      Cases_on `fb` >> simp[] >> strip_tac >>
      TRY (first_x_assum irule >> simp[] >> NO_TAC) >>
      gvs[] >>
      match_mp_tac loweringShapePropsTheory.classify_fold_fallback_mem >> simp[]) >>
  metis_tac[]
QED

Theorem classified_fallback_live_source:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps =
    (exts,ints,SOME (src,(mut,nr,raw,name,args,ds,ret,ss)),ctor,imp_ctors) ==>
  ?tops defaults stmts.
    ALOOKUP mods src = SOME tops /\
    module_allocated layouts addr src tops /\
    MEM (FunctionDecl External mut nr raw name args defaults ret stmts) tops /\
    ss = subst_consts_stmts_mods (consts_env_mods mods) stmts
Proof
  strip_tac >>
  `?main. ALOOKUP mods NONE = SOME main` by
    (drule check_contract_namespaces_ok >> simp[contract_namespaces_ok_def, IS_SOME_EXISTS]) >>
  qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
  simp[classify_functions_unit_def, main_module_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `fb` >> simp[]
  >- (Cases_on `exported_fallback mods exps` >> simp[] >> PairCases_on `x` >>
      simp[] >> strip_tac >>
      gvs[subst_consts_fn_mods_def] >>
      fs[exports_ok_def] >>
      drule_all exported_fallback_allocated_decl >> metis_tac[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  `FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) main))) =
    SOME (x0,x1,x2,x3,x4,x5,x6,x7)` by simp[] >>
  drule loweringShapePropsTheory.classify_fold_fallback_mem >> strip_tac >>
  gvs[subst_consts_fn_mods_def] >>
  `module_allocated layouts addr NONE main` by
    drule_all_then ACCEPT_TAC check_contract_main_module_allocated >>
  qexistsl_tac [`x5`,`x7`] >> simp[]
QED

Theorem fallback_package_module_index_env:
  set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) = package ==>
  case package of
    NONE => T
  | SOME (ce,pay,nr,key,use_trans,view,ss,rt) =>
      ^module_index_env mods F ce /\
      ?src mut raw name formals ds ret.
        fb = SOME (src,(mut,nr,raw,name,formals,ds,ret,ss))
Proof
  BETA_TAC >> Cases_on `fb`
  >- simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  PairCases_on `x` >> Cases_on `x7 = NoneT` >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
    update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
    build_compile_env_unit_def, LET_THM] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]
QED

Triviality checked_runtime_fallback_invokes:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) ==>
  ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
    (^index_fallback_action
      (set_fallback_package_target target
        (package_fallback_fn_unit mods tr keys fb)))
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `pkg = set_fallback_package_target target
    (package_fallback_fn_unit mods tr keys fb)` >>
  qpat_assum `Abbrev (pkg = _)` (mp_tac o
    MATCH_MP (full_beta fallback_package_module_index_env) o
    SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `pkg`
  >- (simp[compile_empty_revert_def] >> invoke_contained_steps_tac []) >>
  PairCases_on `x` >>
  simp_tac bool_ss [optionTheory.option_case_def, pair_case_thm, UNCURRY, FST, SND] >>
  strip_tac >>
  qpat_x_assum `fb = SOME _` SUBST_ALL_TAC >>
  drule_all classified_fallback_live_source >> strip_tac >>
  qpat_x_assum `x6 = _` SUBST_ALL_TAC >>
  `function_live layouts addr mods (live_functions layouts addr mods) (src,name)` by
    (irule module_allocated_function_live >> qexists_tac `tops` >> simp[]) >>
  qpat_assum `check_contract F layouts addr mods = SOME art` (fn checked =>
    mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (full_beta
      (Q.INST [`vis` |-> `External`, `deploy` |-> `F`, `src` |-> `src`,
        `mut` |-> `mut`, `nr` |-> `x2`, `raw` |-> `raw`, `name` |-> `name`,
        `formals` |-> `formals`, `ret` |-> `ret`, `func` |-> `func`]
          checked_module_body_invoke_sizes))) checked)) >>
  disch_then (mp_tac o SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
  impl_tac >- simp[check_function_body_in_mode_def] >>
  disch_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^module_arity_at F mods layouts addr func`] fallback_body_index))) >>
  qmatch_goalsub_abbrev_tac `compile_stmts x0 NoLoop body_ret _ _` >>
  qpat_assum `!ce lc rt. _` (qspecl_then [`x0`,`NoLoop`,`body_ret`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [CONJ_ASSOC]
QED

Triviality checked_writer_fallback_package:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  set_fallback_package_target target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb) =
      SOME (ce,pay,nr,key,tr,view,ss,rt) ==>
  ^module_index_env mods F ce /\
  ~supported_stmts_expr_exists (^index_excluded_root art) ss
Proof
  BETA_TAC >> strip_tac >>
  drule (full_beta fallback_package_module_index_env) >> simp[] >> strip_tac >>
  qpat_x_assum `fb = SOME _` SUBST_ALL_TAC >>
  drule_all classified_fallback_live_source >> strip_tac >>
  `function_live layouts addr mods (live_functions layouts addr mods) (src,name)` by
    (irule module_allocated_function_live >> qexists_tac `tops` >> simp[]) >>
  mp_tac (Q.INST [`deploy` |-> `F`, `vis` |-> `External`] checked_module_source_body_typing) >>
  simp[check_function_body_in_mode_def] >> strip_tac >>
  qpat_x_assum `ss = _` SUBST1_TAC >>
  drule_all (full_beta typed_stmts_avoid_bad_index_roots) >> simp[]
QED

Triviality exported_decl_for_arity:
  !exps src row. MEM (src,row) (exported_fns mods exps) ==>
    ?tops. ALOOKUP mods src = SOME tops /\
      ((?(mut:function_mutability) nr raw name args defaults ret stmts.
         row = (mut,nr,raw,name,args,defaults,ret,stmts) /\
         MEM (FunctionDecl External mut nr raw name args defaults ret stmts) tops) \/
       (?top. MEM top tops /\ public_getter_src src top = SOME row))
Proof
  Induct >> simp[exported_fns_def] >>
  qx_gen_tac `export` >> PairCases_on `export` >> rpt gen_tac >>
  Cases_on `ALOOKUP mods (SOME export1)` >> simp[exported_fns_def,MEM_APPEND] >>
  TRY (strip_tac >> first_x_assum irule >> simp[] >> NO_TAC) >>
  disch_then (DISJ_CASES_THEN2 mp_tac (fn th => first_x_assum (irule o C MATCH_MP th))) >>
  rename1 `ALOOKUP mods (SOME export1) = SOME tops` >>
  Cases_on `FOLDR classify_function ([],[],NONE,NONE) tops` >>
  PairCases_on `r` >> simp[exported_fn_def] >>
  rename1 `FOLDR classify_function _ tops = (exts,ints,fb,ctor)` >>
  Cases_on `FILTER (\f. fn_decl_name f = export0) exts` >> simp[]
  >- (Cases_on `FILTER (\g. fn_decl_name g = export0)
        (FLAT (MAP (\t. case public_getter_src (SOME export1) t of
                    NONE => [] | SOME g => [g]) tops))` >> simp[] >> strip_tac >>
      gvs[] >>
      qpat_assum `FILTER _ _ = _::_` (mp_tac o Q.AP_TERM `MEM h`) >>
      simp[MEM_FILTER,MEM_FLAT,MEM_MAP,AllCaseEqs(),PULL_EXISTS] >> rpt strip_tac >> gvs[] >> disj2_tac >> metis_tac[]) >>
  strip_tac >> gvs[] >>
  qpat_assum `FILTER _ _ = _::_` (mp_tac o Q.AP_TERM `MEM h`) >>
  simp[MEM_FILTER] >> strip_tac >> PairCases_on `h` >> simp[] >>
  disj1_tac >> irule loweringShapePropsTheory.classify_fold_external_source >> simp[]
QED

Theorem classified_runtime_decl_for_arity:
  IS_SOME (ALOOKUP mods NONE) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,(mut,nr,raw,name,args,ds,ret,ss)) exts ==>
  ?tops defaults stmts.
    ALOOKUP mods src = SOME tops /\
    ((MEM (FunctionDecl External mut nr raw name args defaults ret stmts) tops) \/
     (?top. MEM top tops /\ public_getter_src src top =
          SOME (mut,nr,raw,name,args,defaults,ret,stmts))) /\
    ds = subst_consts_exprs_mods (consts_env_mods mods) defaults /\
    ss = subst_consts_stmts_mods (consts_env_mods mods) stmts
Proof
  simp[IS_SOME_EXISTS] >> strip_tac >>
  qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [classify_functions_unit_def, LET_THM, Excl "MAP_APPEND"] >>
  pairarg_tac >> simp[Excl "MAP_APPEND"] >> strip_tac >>
  qpat_x_assum `MEM (src,_) exts` mp_tac >>
  qpat_assum `MAP _ _ = exts` (SUBST1_TAC o SYM) >>
  PURE_REWRITE_TAC [MEM_MAP] >>
  disch_then (qx_choose_then `source` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  Cases_on `source` >>
  rename1 `MEM (source_id,original) (_ ++ _)` >> PairCases_on `original` >>
  qpat_x_assum `(src,_) = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [UNCURRY, subst_consts_fn_mods_def] o SYM) >>
  gvs[main_module_def,MEM_MAP]
  >- (drule exported_decl_for_arity >> simp[] >> rpt strip_tac >> gvs[] >>
      qexistsl_tac [`original5`,`original7`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`original5`,`original7`] >> simp[] >>
      disj1_tac >> irule loweringShapePropsTheory.classify_fold_external_source >> simp[]) >>
  qexistsl_tac [`original5`,`original7`] >> simp[] >>
  disj2_tac >>
  qpat_x_assum `MEM _ (public_getters _)` (strip_assume_tac o REWRITE_RULE [MEM_public_getters]) >>
  goal_assum (drule_at Any) >>
  Cases_on `top` >> gvs[public_getter_def,public_getter_src_def] >>
  Cases_on `v` >> gvs[public_getter_def,public_getter_src_def]
QED

Triviality checked_runtime_default_roots:
  EVERY (runtime_constant_expr mods) defaults /\ well_typed_exprs env defaults ==>
  EVERY (\e. ~supported_expr_exists ^default_excluded_root e) defaults
Proof
  BETA_TAC >> simp[EVERY_MEM, supported_expr_exists_disj, frame_well_typed_exprs_every] >>
  rpt strip_tac
  >- metis_tac[runtime_constant_avoids_calls] >>
  `type_stmt env NoneT (Expr e) = SOME env` by
    simp[type_stmt_def, well_typed_expr_not_hashmap_place] >>
  drule (cj 1 type_stmt_no_short_builtin) >> simp[supported_stmt_expr_exists_def]
QED

Triviality substituted_getter_spine:
  (!ty arr ix. ~P (Subscript ty arr ix)) /\ (!ty id. ~P (Name ty id)) ==>
  (!e kt vt n. ~supported_expr_exists P (subst_consts_expr_mods E e) ==>
    ~supported_expr_exists P
      (subst_consts_expr_mods E (SND (SND (build_getter e kt vt n))))) /\
  (!args e. ~supported_expr_exists P (subst_consts_expr_mods E e) ==>
    ~supported_expr_exists P (subst_consts_expr_mods E (apply_getter_subscripts e args)))
Proof
  strip_tac >> conj_tac
  >- (recInduct vyperGetterTheory.build_getter_ind >> rpt conj_tac >> rpt gen_tac >>
      disch_tac >> disch_tac >> simp[Once vyperGetterTheory.build_getter_def] >>
      Cases_on `is_ArrayT vt` >>
      gvs[subst_consts_expr_mods_def, supported_expr_exists_def] >>
      pairarg_tac >> gvs[] >>
      metis_tac[subst_consts_expr_mods_def,supported_expr_exists_def,pairTheory.SND]) >>
  Induct >> simp[vyperGetterTheory.apply_getter_subscripts_def,FORALL_PROD] >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >>
  simp[subst_consts_expr_mods_def,supported_expr_exists_def]
QED

Triviality checked_constant_getter_base_roots:
  check_contract F layouts addr mods = SOME art /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) ==>
  !ty src name. ~supported_expr_exists ^default_excluded_root
    (subst_consts_expr_mods (consts_env_mods mods) (TopLevelName ty (src,name)))
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >>
  Cases_on `ALOOKUP (consts_env_mods mods) (src,name)` >>
  simp[subst_consts_expr_mods_def, supported_expr_exists_def,
    expr_call_root_def, expr_short_builtin_root_def, supported_expr_exists_disj] >>
  drule_then assume_tac checked_const_mods_constant >>
  `constant_expr mods x` by
    (drule_then assume_tac ALOOKUP_MEM >> fs[EVERY_MEM, combinTheory.o_DEF] >> res_tac >> fs[]) >>
  conj_tac >- metis_tac[runtime_constant_avoids_calls, constant_expr_runtime_constant] >>
  drule_all linkedConstantReplacementTypingTheory.checked_linked_constant_replacements_typed >>
  disch_then (qspec_then `src` strip_assume_tac) >>
  `type_stmt (artifact_env art mods src) NoneT (Expr x) =
    SOME (artifact_env art mods src)` by
    simp[type_stmt_def, well_typed_expr_not_hashmap_place] >>
  drule (cj 1 type_stmt_no_short_builtin) >> simp[supported_stmt_expr_exists_def]
QED

Triviality checked_runtime_getter_roots:
  check_contract F layouts addr mods = SOME art /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  ALOOKUP mods src = SOME tops /\ MEM top tops /\
  public_getter_src src top = SOME (mut,nr,raw,name,args,ds,ret,stmts) ==>
  ds = [] /\ ~supported_stmts_expr_exists ^default_excluded_root
    (subst_consts_stmts_mods (consts_env_mods mods) stmts)
Proof
  BETA_TAC >> strip_tac >>
  drule_all vyperTypeContractStaticMapsTheory.check_contract_toplevel_decl_MEM_checked >>
  strip_tac >>
  drule_all (full_beta checked_constant_getter_base_roots) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`P` |-> `^default_excluded_root`,
    `E` |-> `consts_env_mods mods`] substituted_getter_spine)) >>
  simp_tac (srw_ss()) [expr_call_root_def,expr_short_builtin_root_def] >>
  PURE_REWRITE_TAC [GSYM expr_call_root_def,GSYM expr_short_builtin_root_def] >>
  strip_tac >>
  Cases_on `top` >> fs[public_getter_src_def] >> Cases_on `v` >> gvs[public_getter_src_def]
  >- (rename1 `VariableDecl (Public guard) storage_kind id ty slot` >>
      Cases_on `is_ArrayT ty` >> fs[vyperGetterTheory.variable_getter_def] >>
      gvs[subst_consts_stmt_mods_def, supported_stmt_expr_exists_def, supported_expr_exists_def, subst_consts_expr_mods_def] >>
      rpt (pairarg_tac >> gvs[vyperGetterTheory.getter_def]) >>
      Cases_on `storage_kind` >> gvs[] >> TRY (Cases_on `o'` >> gvs[]) >>
      gvs[subst_consts_stmt_mods_def, supported_stmt_expr_exists_def, supported_expr_exists_def, subst_consts_expr_mods_def] >>
      TRY (qpat_assum `build_getter (TopLevelName ty (src,id)) _ _ _ = _` (fn eq =>
        qpat_assum `!e kt vt n. _` (qspecl_then [`TopLevelName ty (src,id)`,
          `BaseT (UintT 256)`, `Type (ArrayT_type ty)`, `0n`]
          (assume_tac o SIMP_RULE (srw_ss()) [eq, subst_consts_expr_mods_def])) >>
        qpat_assum `!ty src name. _` (qspecl_then [`ty`,`src`,`id`] assume_tac) >>
        fs[] >> NO_TAC)) >>
      rename1 `apply_getter_subscripts init_expr getter_args` >>
      simp[supported_expr_exists_disj] >> conj_tac
      >- (match_mp_tac (cj 2 (SIMP_RULE (srw_ss()) [expr_call_root_def] (Q.INST [
            `P` |-> `expr_call_root`, `E` |-> `consts_env_mods mods`]
             substituted_getter_spine))) >>
          `constant_expr mods init_expr` by fs[check_toplevel_decl_def] >>
          `constant_expr mods (subst_consts_expr_mods (consts_env_mods mods) init_expr)` by
            (irule (cj 1 subst_const_mods_constant) >>
             drule checked_const_mods_constant >> simp[]) >>
          metis_tac[runtime_constant_avoids_calls, constant_expr_runtime_constant]) >>
      qpat_x_assum `check_toplevel_decl _ _ _ _` mp_tac >>
      simp[check_toplevel_decl_def, vyperGetterTheory.variable_getter_def,
        vyperGetterTheory.getter_def, IS_SOME_EXISTS] >> strip_tac >>
      drule (cj 2 type_stmt_no_short_builtin) >>
      simp[subst_consts_stmt_mods_def,supported_stmt_expr_exists_def,supported_expr_exists_def, subst_consts_expr_mods_def]) >>
  gvs[vyperGetterTheory.getter_def] >> rpt (pairarg_tac >> gvs[]) >>
  gvs[subst_consts_stmt_mods_def, supported_stmt_expr_exists_def, supported_expr_exists_def,
      subst_consts_expr_mods_def] >>
  qpat_assum `build_getter (TopLevelName NoneT (src,name)) t v0 0 = _` (fn eq =>
    qpat_assum `!e kt vt n. _` (qspecl_then [`TopLevelName NoneT (src,name)`,`t`,`v0`,`0n`]
      (assume_tac o SIMP_RULE (srw_ss()) [eq, subst_consts_expr_mods_def]))) >>
  qpat_assum `!ty src name. _` (qspecl_then [`NoneT`,`src`,`name`] assume_tac) >> fs[]
QED

Triviality runtime_lowering_no_neg_const_rows:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods)
Proof
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit _ _ = classified` >> PairCases_on `classified` >>
  simp[lower_vyper_runtime_unit_mods_def, LET_THM, AllCaseEqs()]
QED

Triviality checked_writer_runtime_source:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,(mut,nr,raw,name,args,ds,ret,ss)) exts ==>
  (LENGTH ds <= LENGTH args /\
    EVERY (\e. ~supported_expr_exists ^default_excluded_root e) ds) /\
  ((?env next. env.fn_sigs = art.cta_fn_sigs /\
       type_stmts env ret ss = SOME next) \/
    ~supported_stmts_expr_exists ^default_excluded_root ss)
Proof
  BETA_TAC >> strip_tac >>
  `IS_SOME (ALOOKUP mods NONE)` by
    (drule check_contract_namespaces_ok >> simp[contract_namespaces_ok_def]) >>
  drule_all classified_runtime_decl_for_arity >>
  disch_then (qx_choosel_then [`tops`,`defaults`,`stmts`]
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (DISJ_CASES_THEN STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)))
  >- (`module_allocated layouts addr src tops` by
        drule_all_then ACCEPT_TAC classified_external_owner_allocated_mods >>
      `function_live layouts addr mods (live_functions layouts addr mods) (src,name)` by
        (irule module_allocated_function_live >> qexists_tac `tops` >> simp[]) >>
      drule_all grouped_checked_default_syntax_mods >> strip_tac >> conj_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          drule_all (full_beta checked_runtime_default_roots) >> simp[]) >>
      disj1_tac >>
      mp_tac (Q.INST [`deploy` |-> `F`, `vis` |-> `External`, `formals` |-> `args`]
        checked_module_source_body_typing) >>
      simp[check_function_body_in_mode_def] >> strip_tac >>
      qexistsl_tac [`function_entry_env art mods src External args`,`next`] >> simp[]) >>
  drule_all (full_beta checked_runtime_getter_roots) >> strip_tac >>
  gvs[subst_consts_expr_mods_def]
QED

Triviality checked_runtime_external_source:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,(mut,nr,raw,name,args,ds,ret,ss)) exts ==>
  (LENGTH ds <= LENGTH args /\ EVERY (\e. ~supported_expr_exists ^default_excluded_root e) ds) /\
  (!ce lc rt. ^module_index_env mods F ce ==>
    ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
      (compile_stmts ce lc rt ss))
Proof
  BETA_TAC >> strip_tac >>
  drule_all (full_beta checked_writer_runtime_source) >> strip_tac >>
  asm_simp_tac bool_ss [] >> rpt gen_tac >> strip_tac
  >- (mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `src_ret` |-> `ret`]
        checked_module_stmts_invoke_sizes)) >> asm_simp_tac bool_ss []) >>
  mp_tac (full_beta (Q.INST [`Q` |-> `^module_arity_at F mods layouts addr func`,
    `func` |-> `func`, `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `rt`]
    call_free_statement_index)) >> simp[]
QED

Triviality external_module_package_fields:
  set_external_package_target target
    (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss))) =
    (lbl,ce,args,mincd,pay,lock,key,trans,view,stmts,rt) ==>
  ^module_index_env mods F ce /\ stmts = ss
Proof
  BETA_TAC >> simp[package_external_fn_unit_def, set_external_package_target_def,
    update_cenv_nonreentrant_def] >> strip_tac >> Cases_on `ret = NoneT` >>
  gvs[update_cenv_ret_abi_def,build_compile_env_unit_def,LET_THM] >>
  rpt (pairarg_tac >> gvs[])
QED

Triviality every_group_default_specs:
  LENGTH ds <= LENGTH (formals:(string # type) list) /\
  EVERY (P:expr -> bool) ds ==>
  EVERY (\(name,ty,e). P e)
    (MAP (\((name,ty),e). (name,ty,e))
      (ZIP (DROP (LENGTH formals - LENGTH ds) formals,ds)))
Proof
  strip_tac >>
  simp[EVERY_MAP, EVERY_MEM, FORALL_PROD, LENGTH_DROP, MEM_ZIP] >>
  rpt strip_tac >> qpat_assum `EVERY _ ds`
    (mp_tac o BETA_RULE o Q.SPEC `EL n ds` o REWRITE_RULE [EVERY_MEM]) >> gvs[EL_MEM]
QED

Triviality checked_runtime_external_packages:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,(mut,nr,raw,name,formals,ds,ret,ss)) exts ==>
  ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
    (compile_external_fn_body (SND (set_external_package_target target
      (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))))) /\
  ^index_group_ok func (^module_arity_at F mods layouts addr func)
    (package_external_group_unit mods target tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all (full_beta (Q.INST [`func` |-> `func`] checked_runtime_external_source)) >>
  disch_then (strip_assume_tac o Q.SPEC `func`) >>
  qabbrev_tac `pkg = set_external_package_target target
    (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))` >>
  PairCases_on `pkg` >>
  qpat_assum `Abbrev ((_,_,_,_,_,_,_,_,_,_,_) = _)` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule (full_beta external_module_package_fields) >> strip_tac >>
  qpat_x_assum `pkg9 = ss` SUBST_ALL_TAC >>
  simp_tac bool_ss [SND] >>
  `^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
    (compile_external_fn_body (pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,ss,pkg10))` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> match_mp_tac (full_beta (Q.INST [
        `Q` |-> `^module_arity_at F mods layouts addr func`] index_external_fn_body)) >>
     match_mp_tac (full_beta (Q.INST [
       `Q` |-> `^module_arity_at F mods layouts addr func`] external_body_index)) >>
     gen_tac >> qpat_assum `!ce lc rt. _` (match_mp_tac o SPEC_ALL) >> simp[]) >>
  pop_assum (assume_tac o full_beta) >>
  conj_tac >- (pop_assum mp_tac >> simp_tac bool_ss []) >>
  qpat_assum `set_external_package_target _ _ = _` (fn eq =>
    simp_tac bool_ss [package_external_group_unit_def, LET_THM, eq,
      pair_case_thm, UNCURRY, FST, SND]) >>
  Cases_on `NULL ds` >> asm_simp_tac bool_ss [external_group_case_def,FST,SND] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV)
  >- (qpat_assum `!st. ci_mono st (SND (compile_external_fn_body _ st)) /\ _`
        mp_tac >> simp_tac bool_ss []) >>
  simp_tac bool_ss [external_group_case_def, external_common_accessors,
    external_job_case_def] >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`P` |-> `\e. ~supported_expr_exists ^default_excluded_root e`]
        every_group_default_specs)) >> asm_simp_tac bool_ss []) >>
  qx_gen_tac `vars` >>
  mp_tac (full_beta (Q.INST [
    `Q` |-> `^module_arity_at F mods layouts addr func`, `func` |-> `func`,
    `ce` |-> `pkg1`, `args` |-> `build_positional_args pkg1
      (TAKE (LENGTH formals - LENGTH (ds:expr list)) formals)`,
    `nr` |-> `pkg5`, `key` |-> `pkg6`,
    `trans` |-> `pkg7`, `view` |-> `pkg8`, `ss` |-> `ss`, `rt` |-> `pkg10`]
      (ISPEC (Term `vars:(string # operand # type # expr) list`)
        (Q.GEN `vars` common_body_index)))) >>
  impl_tac
  >- (gen_tac >> qpat_assum `!ce lc rt. _` (match_mp_tac o SPEC_ALL) >> simp[]) >>
  simp[]
QED

Triviality checked_writer_external_package:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,(mut,nr,raw,name,formals,ds,ret,ss)) exts /\
  set_external_package_target target
    (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss))) =
    (lbl,ce,args,mincd,pay,lock,key,trans,view,stmts,rt) ==>
  (!vars. ^module_index_env mods F (ce with ce_vars := vars)) /\
  ~supported_stmts_expr_exists (^index_excluded_root art) stmts
Proof
  BETA_TAC >> strip_tac >>
  drule (full_beta external_module_package_fields) >> strip_tac >>
  conj_tac >- simp[compile_env_accfupds] >>
  qpat_x_assum `stmts = ss` SUBST1_TAC >>
  drule_all (full_beta checked_writer_runtime_source) >> strip_tac
  >- (drule_all (full_beta typed_stmts_avoid_bad_index_roots) >> simp[]) >>
  strip_tac >> mp_tac (full_beta (Q.SPECL [`^index_excluded_root art`,`ss`,
    `^default_excluded_root`] (cj 2 supported_stmt_expr_exists_mono))) >>
  impl_tac >- (conj_tac >- (simp[expr_call_root_def] >> metis_tac[]) >>
    first_assum ACCEPT_TAC) >> simp[]
QED

Triviality module_runtime_entry_actions:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  fallback = set_fallback_package_target target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb) /\
  externals = MAP (set_external_package_target target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts /\
  groups = MAP (package_external_group_unit mods target T (K global_nonreentrant_slot)) exts ==>
  (!func. ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
    (compile_generate_runtime sels externals [] fallback Linear 0 0 [] info)) /\
  (!func. ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
    (compile_generate_grouped_runtime groups [] fallback))
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!func. ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
     (^index_fallback_action fallback)` by
    (qx_gen_tac `func` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_assum `fallback = _` SUBST1_TAC >>
     drule_all (full_beta (Q.INST [`target` |-> `target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`] checked_runtime_fallback_invokes)) >>
     disch_then (qspecl_then [`target`, `func`] ACCEPT_TAC)) >>
  `!func.
     EVERY (\p. ^contained_unit_invokes func (^module_arity_at F mods layouts addr func)
       (compile_external_fn_body (SND p))) externals /\
     EVERY (^index_group_ok func (^module_arity_at F mods layouts addr func)) groups` by
    (qx_gen_tac `func` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     asm_simp_tac bool_ss [EVERY_MAP] >> conj_tac >>
     PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
     qx_gen_tac `row` >> PairCases_on `row` >> strip_tac >>
     drule_all (full_beta (Q.INST [`target` |-> `target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`] checked_runtime_external_packages)) >>
     disch_then (qspecl_then [`target`, `func`] (fn th =>
       simp_tac bool_ss [combinTheory.o_THM] >>
       CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
       mp_tac th >> simp_tac bool_ss []))) >>
  pop_assum (assume_tac o full_beta) >>
  RULE_ASSUM_TAC full_beta >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >> qx_gen_tac `func`
  >- (match_mp_tac (full_beta (Q.INST [
        `Q` |-> `^module_arity_at F mods layouts addr func`] index_runtime_linear)) >>
      qpat_assum `!func. EVERY _ externals /\ _` (assume_tac o CONJUNCT1 o Q.SPEC `func`) >>
      qpat_assum `!func st. ci_mono _ _ /\ _` (assume_tac o Q.SPEC `func`) >>
      asm_simp_tac bool_ss []) >>
  match_mp_tac (full_beta (Q.INST [
    `Q` |-> `^module_arity_at F mods layouts addr func`] index_runtime_grouped)) >>
  qpat_assum `!func. EVERY _ externals /\ _` (assume_tac o CONJUNCT2 o Q.SPEC `func`) >>
  qpat_assum `!func st. ci_mono _ _ /\ _` (assume_tac o Q.SPEC `func`) >>
  asm_simp_tac bool_ss []
QED

Triviality lower_vyper_runtime_module_invoke_properties_and_raw_arity:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
(^reachable_invoke_property (\func inst nm args callee.
    ^module_arity_at F mods layouts addr func inst /\ ^invoke_arity inst nm args callee /\
    ^invoke_returns inst callee) unit.cu_context) /\
  ^raw_invoke_properties F mods layouts addr unit.cu_context
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `_ = (exts,classified)` >> PairCases_on `classified` >>
  qabbrev_tac `sources = order_internals_unit
    (runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) classified0)
    classified0` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0) sources` >>
  qabbrev_tac `fallback = set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot) classified1)` >>
  qabbrev_tac `externals = MAP (set_external_package_target rp.rpol_target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `groups = MAP (package_external_group_unit mods rp.rpol_target
    T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `sels = build_selectors (type_env_all_modules mods) (MAP SND exts)` >>
  qabbrev_tac `info = build_dense_entry_info sels externals` >>
  drule_then assume_tac runtime_lowering_no_neg_const_rows >>
  Q.SUBGOAL_THEN `run_grouped_lowering groups packages fallback rp "__entry" = SOME unit \/
    run_lowering sels externals packages fallback rp 0 0 [] info "__entry" = SOME unit` ASSUME_TAC
  >- (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
     simp[lower_vyper_runtime_unit_mods_def, LET_THM, AllCaseEqs(),
       Abbr `info`, Abbr `sels`, Abbr `groups`, Abbr `externals`, Abbr `fallback`,
       Abbr `packages`, Abbr `sources`] >> metis_tac[]) >>
  `EVERY (\p. internal_label_ok (FST p)) packages` by
    simp[Abbr `packages`, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
      package_internal_fn_unit_def, set_internal_package_target_def, internal_label_ok_def,
      internal_fn_label_def] >>
  mp_tac (full_beta (Q.INST [`target` |-> `rp.rpol_target`,
    `ints` |-> `classified0`, `fb` |-> `classified1`, `ctor` |-> `classified2`,
    `imp_ctors` |-> `classified3`, `mods` |-> `mods`, `exps` |-> `exps`,
    `art` |-> `art`, `layouts` |-> `layouts`, `addr` |-> `addr`,
    `fallback` |-> `fallback`, `externals` |-> `externals`, `groups` |-> `groups`,
    `sels` |-> `sels`, `info` |-> `info`] module_runtime_entry_actions)) >>
  impl_tac
  >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
      simp[Abbr `fallback`, Abbr `externals`, Abbr `groups`])) >>
  strip_tac >>
  `fallback_shape_mode_ok F fallback` by
    simp[Abbr `fallback`, packaged_fallback_shape_dynamic] >>
  `?action start final data.
    action (initial_compile_state "__entry") = ((),start) /\ shape_state start /\
    compile_internal_fn_bodies packages start = ((),final) /\
    extract_context_with_internals "__entry" packages final = SOME (unit.cu_context,data) /\
    lowering_context_ok unit.cu_context /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
    (!func. ^contained_unit_invokes func (^module_arity_at F mods layouts addr func) action)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _ \/ _` strip_assume_tac
     >- (`EVERY group_entry_labels_ok groups` by
           simp[Abbr `groups`, EVERY_MAP, package_external_group_unit_labels] >>
         drule_all grouped_internal_run_labels >> strip_tac >>
         `shape_state start` by
           (drule (Q.INST [`static` |-> `F`] loweringShapePropsTheory.compile_generate_grouped_runtime_shape_mode) >>
            impl_tac
            >- (simp[internal_fn_descriptors_def] >>
                simp[Abbr `groups`, EVERY_MAP, EVERY_MEM] >>
                rpt strip_tac >> irule package_external_group_unit_shape_from_package >>
                simp[package_external_fn_unit_shape_dynamic]) >>
            disch_then (ACCEPT_TAC o CONJUNCT1)) >>
         qexistsl_tac [`compile_generate_grouped_runtime groups [] fallback`,
           `start`, `final`, `data`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     drule runtime_internal_run_labels >>
     impl_tac
     >- (rpt conj_tac
         >- simp[Abbr `sels`, loweringShapePropsTheory.build_selectors_fn_labels]
         >- simp[Abbr `externals`, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
              package_external_fn_unit_def, set_external_package_target_def,
              IS_PREFIX_APPEND] >>
         PURE_REWRITE_TAC [internal_fn_descriptors_map, EVERY_MAP] >>
         PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
         qx_gen_tac `pkg` >> PairCases_on `pkg` >> strip_tac >>
         qpat_assum `EVERY _ packages`
           (mp_tac o Q.SPEC `(pkg0,pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,pkg9,pkg10,pkg11)` o
             REWRITE_RULE [EVERY_MEM]) >>
         asm_simp_tac bool_ss [combinTheory.o_THM, UNCURRY, FST, SND]) >>
     strip_tac >>
     `shape_state start` by
       (drule (Q.INST [`static` |-> `F`] loweringShapePropsTheory.compile_generate_runtime_shape_mode) >>
        impl_tac
        >- simp[internal_fn_descriptors_def, Abbr `sels`, Abbr `externals`,
                loweringShapePropsTheory.build_selectors_fn_labels, EVERY_MAP, EVERY_MEM,
                package_external_fn_unit_shape_dynamic] >>
        disch_then (ACCEPT_TAC o CONJUNCT1)) >>
     qexistsl_tac [`compile_generate_runtime sels externals [] fallback Linear 0 0 [] info`,
       `start`, `final`, `data`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `unit.cu_context.ctx_entry = SOME "__entry"` by
    (qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, mk_venom_context_def, AllCaseEqs()] >>
     strip_tac >>
     qpat_assum `_ = unit.cu_context` (SUBST1_TAC o SYM) >> simp[]) >>
  reverse conj_tac
  >- (`!src f. MEM (src,f) sources ==>
        MEM (src,fn_decl_name f) (linked_live_functions mods exps)` by
        (rpt strip_tac >>
         mp_tac (Q.INST [`mode` |-> `F`, `ints` |-> `classified0`, `fb` |-> `classified1`,
           `cf` |-> `classified2`, `ctors` |-> `classified3`, `src` |-> `src`, `f` |-> `f`, `art` |-> `art`] packaged_runtime_internal_live) >>
         asm_simp_tac bool_ss [Abbr `sources`]) >>
      `!row. MEM row sources ==> MEM row classified0` by
        simp[Abbr `sources`, order_internals_unit_mem, pairTheory.FORALL_PROD] >>
      mp_tac (full_beta (Q.INST [
        `deploy` |-> `F`, `entry_name` |-> `"__entry"`,
        `ctx` |-> `unit.cu_context`, `ints` |-> `classified0`, `fb` |-> `classified1`,
        `ctor` |-> `classified2`, `imp_ctors` |-> `classified3`,
        `target` |-> `rp.rpol_target`, `extent` |-> `0n`] packaged_module_raw_invoke_arity)) >>
      simp_tac bool_ss [COND_CLAUSES] >>
      impl_tac >- (rpt conj_tac >> FIRST [
        first_assum accept_module_invoke_payload,
        simp[Abbr `packages`]]) >>
      simp_tac bool_ss []) >>
  qpat_assum `check_contract F layouts addr mods = SOME art` (fn checked =>
    mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (full_beta (Q.INST [
      `deploy` |-> `F`, `entry_name` |-> `"__entry"`,
      `out` |-> `unit.cu_context`, `ctx` |-> `unit.cu_context`,
      `ints` |-> `classified0`, `fb` |-> `classified1`,
      `ctor` |-> `classified2`, `imp_ctors` |-> `classified3`,
      `target` |-> `rp.rpol_target`, `extent` |-> `0n`, `action` |-> `action`,
      `start` |-> `start`, `final` |-> `final`, `data` |-> `data`,
      `packages` |-> `packages`, `sources` |-> `sources`]
      packaged_module_reachable_invoke_arity))) checked)) >>
  disch_then (mp_tac o SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [
      first_assum accept_module_invoke_payload,
      (simp_tac bool_ss [] >> NO_TAC),
      (simp[Abbr `sources`, order_internals_unit_mem, pairTheory.FORALL_PROD] >> NO_TAC),
      (simp[Abbr `packages`] >> NO_TAC)]) >>
  asm_simp_tac bool_ss [CONJ_ASSOC]
QED

Triviality lower_vyper_runtime_module_invoke_properties:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  ^reachable_invoke_property (\func inst nm args callee.
    ^module_arity_at F mods layouts addr func inst /\ ^invoke_arity inst nm args callee /\
    ^invoke_returns inst callee) unit.cu_context
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta lower_vyper_runtime_module_invoke_properties_and_raw_arity) >>
  asm_simp_tac bool_ss [] >>
  disch_then (ACCEPT_TAC o cj 1)
QED

Theorem lower_vyper_runtime_module_invoke_arity:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  ^reachable_invoke_arity_at unit.cu_context
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta lower_vyper_runtime_module_invoke_properties) >>
  asm_simp_tac bool_ss [IMP_CONJ_THM, FORALL_AND_THM] >> strip_tac >> first_assum ACCEPT_TAC
QED

Theorem lowering_module_invoke_outputs_distinct:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ exports_ok layouts addr mods exps /\
  MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
  MEM inst (fn_insts caller) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,args) /\
  lookup_function nm (reachable_ctx unit.cu_context).ctx_functions = SOME callee ==>
  ALL_DISTINCT inst.inst_outputs
Proof
  Cases_on `deploy` >> simp_tac bool_ss [] >> strip_tac
  >- (mp_tac (full_beta (Q.INST [`bc` |-> `runtime_bc`]
        lower_vyper_deploy_module_invoke_properties)) >>
      asm_rewrite_tac [] >>
      disch_then (qspecl_then [`caller`, `inst`, `nm`, `args`, `callee`] mp_tac) >>
      asm_rewrite_tac [] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (full_beta lower_vyper_runtime_module_invoke_properties) >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [`caller`, `inst`, `nm`, `args`, `callee`] mp_tac) >>
  asm_rewrite_tac [] >> rpt strip_tac >> first_assum ACCEPT_TAC
QED

val lower_vyper_unit_invoke_return_origin = ``
  !deploy mods exps rp runtime_bc unit layouts addr art.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps ==>
    !caller inst nm args callee.
      MEM caller (reachable_ctx unit.cu_context).ctx_functions /\
      MEM inst (fn_insts caller) /\ inst.inst_opcode = INVOKE /\
      decode_invoke inst = SOME (nm,args) /\
      lookup_function nm (reachable_ctx unit.cu_context).ctx_functions = SOME callee ==>
      ?src tops vis mut nr raw name formals defaults ret body rc.
        ALOOKUP mods src = SOME tops /\
        MEM (FunctionDecl vis mut nr raw name formals defaults ret body) tops /\
        vis <> External /\ check_function_body_in_mode deploy vis /\
        function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
        nm = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
          (nsid_to_string (src,name)) (MAP SND formals) deploy /\
        rc = returns_stack_count
          (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s)) ret /\
        LENGTH inst.inst_outputs = rc /\ IS_SOME (fn_retpc_param callee) /\
        EVERY (\r. raw_return_user_arity r = SOME rc) (fn_return_insts callee)``;

val _ =
  if null (free_vars lower_vyper_unit_invoke_return_origin)
  then ()
  else raise Fail "Unexpected free variables in module-list INVOKE return origin";

Theorem lower_vyper_unit_invoke_return_origin:
  ^lower_vyper_unit_invoke_return_origin
Proof
  rpt gen_tac >> Cases_on `deploy` >> simp_tac bool_ss [] >> strip_tac >>
  qx_genl_tac [`caller`, `inst`, `nm`, `args`, `callee`] >> strip_tac >>
  FIRST [
    drule_all (full_beta (Q.INST [`bc` |-> `runtime_bc`]
      lower_vyper_deploy_module_invoke_properties)),
    drule_all (full_beta lower_vyper_runtime_module_invoke_properties)] >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  rename1 `MEM (FunctionDecl vis mut nr raw name formals defaults ret source_stmts) tops` >>
  qexistsl_tac [`src`, `tops`, `vis`, `mut`, `nr`, `raw`, `name`, `formals`,
    `defaults`, `ret`, `source_stmts`] >>
  gvs[optionTheory.SOME_11, PAIR_EQ]
QED

Triviality invoke_return_allocation_shape:
  shape_state start /\ cenv_shape_mode_ok F start ce /\
  compile_alloc_buffer bytes start = (buf,after_return) ==>
  shape_state after_return /\ cenv_shape_mode_ok F after_return ce
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`bytes`, `F`]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_alloc_buffer_shape_mode)) >>
  simp[shape_mode_step_def] >>
  disch_then (qspecl_then [`start`, `buf`, `after_return`] mp_tac) >>
  simp[] >> strip_tac >>
  mp_tac (Q.SPEC `ce` (Q.INST [`VP` |-> `K T`, `static` |-> `F`] cenv_shape_ok_stable_mode)) >>
  simp[shape_mode_stable_def] >> disch_then (qspecl_then [`F`, `compiler_label`, `start`, `after_return`] mp_tac) >>
  simp[]
QED

Theorem compile_call_intcall_shaped_origin_cases:
  shape_state start /\ cenv_shape_mode_ok F start ce /\
  compile_call compile_expr ce rt ty (IntCall ann id) es default_ret start =
    (call_vv,end_call) /\
  fn_has_code start end_call func /\
  MEM inst (added_insts start end_call) /\ inst.inst_opcode = INVOKE ==>
  (^direct_invoke_cut ce id es start end_call func inst /\ ^disjoint_invoke_args inst) \/
  ?env args flags tys first last ops.
    (env = ce /\ args = es \/
     env = cenv_without_defaults ce (nsid_to_string id) /\
     args = omitted_defaults ce (nsid_to_string id) (LENGTH es)) /\
    shape_state first /\ cenv_shape_mode_ok F first env /\
    compile_stage_intcall_args compile_expr env args flags tys first = (ops,last) /\
    fn_has_code first last func /\ MEM inst (added_insts first last)
Proof
  BETA_TAC >> strip_tac >> drule intcall_invoke_origins_and_operands >> strip_tac >>
  `shape_state after_return /\ cenv_shape_mode_ok F after_return ce` by
    (qpat_x_assum `if _ then _ else _` mp_tac >>
     rpt (IF_CASES_TAC >> simp[]) >>
     metis_tac[invoke_return_allocation_shape]) >>
  `shape_state after_supplied /\
   cenv_shape_mode_ok F after_supplied (cenv_without_defaults ce (nsid_to_string id))` by
    (drule_all staged_arguments_shape_at_cut >>
     simp[cenv_shape_ok_without_defaults_mode]) >>
  `cs_extends start after_supplied /\ cs_extends start before_invoke /\
   cs_extends before_invoke end_call /\ cs_extends after_supplied end_call /\
   cs_extends after_return end_call` by
    metis_tac[cs_extends_trans] >>
  `fn_has_code start after_return func /\
   fn_has_code after_return after_supplied func /\
   fn_has_code after_supplied before_invoke func /\
   fn_has_code before_invoke after_invoke func` by
    metis_tac[fn_has_code_mid, cs_extends_refl] >>
  qpat_x_assum `!i. MEM i (added_insts start end_call) /\ _ ==> _`
    (qspec_then `inst` mp_tac) >> asm_rewrite_tac [] >>
  strip_tac
  >- (DISJ2_TAC >> qexistsl_tac [`ce`, `es`, `flags`, `arg_types`,
       `after_return`, `after_supplied`, `supplied_ops`] >> simp[])
  >- (DISJ2_TAC >> qexistsl_tac [`cenv_without_defaults ce (nsid_to_string id)`,
       `defaults`, `DROP (LENGTH es) flags`, `DROP (LENGTH es) arg_types`,
       `after_supplied`, `before_invoke`, `default_ops`] >> simp[]) >>
  DISJ1_TAC >> conj_tac
  >- (qexistsl_tac [`after_return`, `after_supplied`, `before_invoke`, `after_invoke`,
       `prefix`, `supplied_ops`, `default_ops`, `returns_count`, `return_buf_size`, `flags`] >>
      gvs[]) >>
  gvs[]
QED

Triviality stage_intcall_singleton_invoke_from_expr:
  compile_stage_intcall_args compile_expr ce [e] flags tys start = (ops,last) /\
  fn_has_code start last func /\
  MEM inst (added_insts start last) /\ inst.inst_opcode = INVOKE ==>
  ?v next. compile_expr ce (expr_type e) e start = (v,next) /\
    fn_has_code start next func /\ MEM inst (added_insts start next)
Proof
  strip_tac >>
  Cases_on `compile_expr ce (expr_type e) e start` >>
  rename1 `compile_expr ce (expr_type e) e start = (v,next)` >>
  qexistsl_tac [`v`,`next`] >> simp[] >>
  `ci_mono start next` by
    (mp_tac (Q.SPECL [`ce`, `expr_type e`, `e`, `start`] (cj 1 compile_expr_ci_mono)) >> simp[]) >>
  qabbrev_tac `only_at_start =
    \env ty child st.
      if st = start then compile_expr env ty child st else (v,st)` >>
  `compile_stage_intcall_args only_at_start ce [e] flags tys start = (ops,last)` by
    (qpat_x_assum `compile_stage_intcall_args compile_expr _ _ _ _ _ = _` (SUBST1_TAC o SYM) >>
     Cases_on `flags` >> Cases_on `tys` >>
     TRY (rename1 `(flag:bool)::rest_flags` >> Cases_on `flag`) >>
     simp[compile_stage_intcall_args_def, comp_bind_def, Abbr `only_at_start`]) >>
  mp_tac (Q.SPECL
    [`\i. fn_has_code start next func /\ MEM i (added_insts start next)`,
     `func`, `only_at_start`, `ce`, `[e]`, `flags`, `tys`]
    stage_intcall_contained_invokes) >>
  impl_tac
  >- (simp[Abbr `only_at_start`] >> gen_tac >> IF_CASES_TAC >>
      simp[cj 1 compile_expr_ci_mono, ci_mono_refl, added_insts_empty, EVERY_MEM]) >>
  disch_then (qspec_then `start` mp_tac) >> simp[EVERY_MEM] >>
  metis_tac[]
QED

Triviality stage_intcall_invoke_from_shaped_expr:
  !es ce flags tys start ops last func inst.
    shape_state start /\ cenv_shape_mode_ok F start ce /\
    compile_stage_intcall_args compile_expr ce es flags tys start = (ops,last) /\
    fn_has_code start last func /\ MEM inst (added_insts start last) /\
    inst.inst_opcode = INVOKE ==>
    ?e first v next.
      MEM e es /\ shape_state first /\ cenv_shape_mode_ok F first ce /\
      compile_expr ce (expr_type e) e first = (v,next) /\
      fn_has_code first next func /\ MEM inst (added_insts first next)
Proof
  Induct >- simp[compile_stage_intcall_args_def, comp_return_def, added_insts_empty] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_stage_intcall_args _ _ (_ :: _) _ _ _ = _` mp_tac >>
  mp_tac (Q.SPECL [`[h]`, `es`, `compile_expr`, `ce`, `flags`, `tys`]
    stage_args_append) >>
  simp[] >> disch_then (fn th => REWRITE_TAC[th]) >>
  simp[comp_bind_def, comp_return_def] >>
  Cases_on `compile_stage_intcall_args compile_expr ce [h] flags tys start` >>
  rename1 `compile_stage_intcall_args compile_expr ce [h] flags tys start = (head_ops,mid)` >>
  Cases_on `compile_stage_intcall_args compile_expr ce es (DROP 1 flags) (DROP 1 tys) mid` >>
  rename1 `compile_stage_intcall_args compile_expr ce es (DROP 1 flags) (DROP 1 tys) mid = (tail_ops,stop)` >>
  simp[] >> strip_tac >>
  `!xs fl ts st. cs_extends st (SND (compile_stage_intcall_args compile_expr ce xs fl ts st))` by
    (rpt gen_tac >>
     `ci_mono st (SND (compile_stage_intcall_args compile_expr ce xs fl ts st))` suffices_by
       simp[ci_mono_def] >>
     irule ci_mono_compile_stage_intcall_args >> simp[cj 1 compile_expr_ci_mono]) >>
  `cs_extends start mid /\ cs_extends mid last` by metis_tac[SND] >>
  `fn_has_code start mid func /\ fn_has_code mid last func` by metis_tac[fn_has_code_split] >>
  `MEM inst (added_insts start mid) \/ MEM inst (added_insts mid last)` by
    (drule_all_then assume_tac added_insts_append >> fs[MEM_APPEND]) >>
  pop_assum strip_assume_tac
  >- (drule_all stage_intcall_singleton_invoke_from_expr >> strip_tac >>
      qexistsl_tac [`h`, `start`, `v`, `next`] >> simp[]) >>
  `shape_state mid /\ cenv_shape_mode_ok F mid ce` by
    (drule_all staged_arguments_shape_at_cut >> simp[]) >>
  first_x_assum (qspecl_then [`ce`, `DROP 1 flags`, `DROP 1 tys`, `mid`,
    `tail_ops`, `last`, `func`, `inst`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem compile_call_intcall_shaped_origin_or_expr:
  shape_state start /\ cenv_shape_mode_ok F start ce /\
  compile_call compile_expr ce rt ty (IntCall ann id) es default_ret start =
    (call_vv,end_call) /\
  fn_has_code start end_call func /\
  MEM inst (added_insts start end_call) /\ inst.inst_opcode = INVOKE ==>
  (^direct_invoke_cut ce id es start end_call func inst /\
   EVERY (\i. MEM i (fn_insts func)) (added_insts start end_call)) \/
  ?env e first v next.
    (env = ce /\ MEM e es \/
     env = cenv_without_defaults ce (nsid_to_string id) /\
     MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH es))) /\
    shape_state first /\ cenv_shape_mode_ok F first env /\
    compile_expr env (expr_type e) e first = (v,next) /\
    fn_has_code first next func /\ MEM inst (added_insts first next)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`ce` |-> `ce`, `start` |-> `start`,
    `rt` |-> `rt`, `ty` |-> `ty`, `ann` |-> `ann`, `id` |-> `id`,
    `es` |-> `es`, `default_ret` |-> `default_ret`, `call_vv` |-> `call_vv`,
    `end_call` |-> `end_call`, `func` |-> `func`, `inst` |-> `inst`]
    compile_call_intcall_shaped_origin_cases)) >>
  asm_rewrite_tac [] >> strip_tac
  >- (DISJ1_TAC >> conj_tac
      >- (qexistsl_tac [`after_return`, `after_supplied`, `before_invoke`, `after_invoke`,
           `prefix`, `supplied_ops`, `default_ops`, `returns_count`, `return_buf_size`, `flags`] >>
          gvs[]) >>
      `cs_extends start after_invoke` by metis_tac[cs_extends_trans] >>
      `cs_extends start end_call` by metis_tac[cs_extends_trans] >>
      simp[EVERY_MEM] >> metis_tac[added_insts_function_member]) >>
  DISJ2_TAC >>
  drule_all stage_intcall_invoke_from_shaped_expr >> strip_tac >>
  rename1 `compile_expr env (expr_type e) e expr_start = (v,next)` >>
  qexistsl_tac [`env`, `e`, `expr_start`, `v`, `next`] >>
  gvs[]
QED

val at_shaped_invoke_cut = ``\P func inst.
    ?ce (rt:type) (ty:type) ann id es (default_ret:expr option) start call_vv end_call.
      P ce /\ shape_state start /\ cenv_shape_mode_ok F start ce /\
      compile_call compile_expr ce rt ty (IntCall ann id) es default_ret start =
        (call_vv,end_call) /\
      MEM inst (added_insts start end_call) /\
      ^direct_invoke_cut ce id es start end_call func inst /\
      EVERY (\i. MEM i (fn_insts func)) (added_insts start end_call)``;

Theorem compile_expr_intcall_shaped_origin_from_children:
  (!env nm. P env ==> P (cenv_without_defaults env nm)) /\
  (!env child aty first next v.
    expr_size child + cenv_defaults_size env <
      expr_size (Call ann (IntCall abstract id) es default_ret) + cenv_defaults_size ce /\
    P env /\ shape_state first /\ cenv_shape_mode_ok F first env /\
    compile_expr env aty child first = (v,next) /\
    fn_has_code first next func /\ MEM inst (added_insts first next) ==>
    ^at_shaped_invoke_cut P func inst) /\
  P ce /\ shape_state start /\ cenv_shape_mode_ok F start ce /\
  compile_expr ce ty (Call ann (IntCall abstract id) es default_ret) start = (value,last) /\
  fn_has_code start last func /\ MEM inst (added_insts start last) /\
  inst.inst_opcode = INVOKE ==>
  ^at_shaped_invoke_cut P func inst
Proof
  BETA_TAC >> strip_tac >>
  rule_assum_tac (REWRITE_RULE [compile_expr_call]) >>
  drule_all_then strip_assume_tac (BETA_RULE compile_call_intcall_shaped_origin_or_expr)
  >- (qexistsl_tac [`ce`, `ann`, `ty`, `abstract`, `id`, `es`, `default_ret`,
          `start`, `value`, `last`] >>
      simp[] >>
      qexistsl_tac [`after_return`, `after_supplied`, `before_invoke`, `after_invoke`,
           `prefix`, `supplied_ops`, `default_ops`] >>
      gvs[]) >>
  qpat_x_assum `!env child aty first next v. _ ==> _`
    (qspecl_then [`env`, `e`, `expr_type e`, `first`, `next`, `v`] mp_tac) >>
  impl_tac >> simp[] >> gvs[]
  >- (drule expr_list_member_bound >> decide_tac) >>
  drule omitted_default_bound >> decide_tac
QED

Triviality singleton_contained_emissions_agree:
  cs_extends start first /\ cs_extends first stop /\
  cs_extends start second /\ cs_extends second stop /\
  same_blocks start first /\ emitted_insts start first = [i] /\
  same_blocks start second /\ emitted_insts start second = [j] ==> i = j
Proof
  strip_tac >>
  `added_insts start stop = i :: added_insts first stop` by
    (mp_tac (Q.INST [`a` |-> `start`, `b` |-> `first`, `c` |-> `stop`] added_insts_append) >>
     simp[emitted_insts_same_blocks]) >>
  `added_insts start stop = j :: added_insts second stop` by
    (mp_tac (Q.INST [`a` |-> `start`, `b` |-> `second`, `c` |-> `stop`] added_insts_append) >>
     simp[emitted_insts_same_blocks]) >>
  fs[]
QED

Theorem shaped_invoke_cut_disjoint:
  ^at_shaped_invoke_cut P func inst ==> ^disjoint_invoke_args inst
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `compile_call compile_expr _ _ _ _ _ _ _ = _`
    (mp_tac o BETA_RULE o MATCH_MP intcall_invoke_origins_and_operands) >>
  disch_then (qx_choose_then `actual_return`
    (qx_choose_then `actual_supplied`
      (qx_choose_then `actual_before`
        (qx_choose_then `actual_after`
          (qx_choose_then `call_inst` strip_assume_tac))))) >>
  `actual_before = before_invoke` by
    (fs[] >>
     rpt (FIRST [qpat_x_assum `if _ then _ else _` mp_tac,
       CHANGED_TAC (IF_CASES_TAC >> simp[])]) >>
     rpt strip_tac >> gvs[]) >>
  `inst = call_inst` by metis_tac[singleton_contained_emissions_agree] >>
  gvs[]
QED

val shaped_invoke_step = ``\internal P m Post func Q.
  shape_mode_step F internal compiler_label P m Post /\
  !st x next. shape_state st /\ P st /\ m st = (x,next) /\ fn_has_code st next func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)``;

Triviality shaped_invoke_step_bind:
  ^shaped_invoke_step internal P m Mid func Q /\
  (!v. ^(inst [alpha |-> beta] shaped_invoke_step) internal (Mid v) (k v) Post func Q) ==>
  ^(inst [alpha |-> beta] shaped_invoke_step) internal P (comp_bind m k) Post func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_bind_mode >> metis_tac[]) >>
  rpt gen_tac >> simp[comp_bind_def] >> pairarg_tac >> simp[] >> strip_tac >>
  rename1 `m st = (v,mid)` >>
  `shape_mode_extends F internal compiler_label st mid /\ shape_state mid /\ Mid v mid` by
    (qpat_x_assum `shape_mode_step F internal compiler_label P m Mid` mp_tac >>
     simp[shape_mode_step_def] >>
     disch_then (qspecl_then [`st`, `v`, `mid`] mp_tac) >> simp[]) >>
  `cs_extends st mid /\ cs_extends mid next` by
    (conj_tac >- fs[shape_mode_extends_def] >>
     qpat_x_assum `!v. shape_mode_step _ _ _ _ _ _ /\ _`
       (qspec_then `v` mp_tac) >>
     disch_then (qspecl_then [`mid`, `x`, `next`] mp_tac o
       REWRITE_RULE [shape_mode_step_def] o CONJUNCT1) >>
     simp[shape_mode_extends_def]) >>
  `fn_has_code st mid func /\ fn_has_code mid next func` by metis_tac[fn_has_code_split] >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st mid)`
    by (first_x_assum irule >> simp[]) >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts mid next)`
    by (qpat_x_assum `!v. shape_mode_step _ _ _ _ _ _ /\ _`
          (qspec_then `v` (irule o CONJUNCT2)) >>
        simp[] >> qexistsl_tac [`v`, `x`] >> simp[]) >>
  drule_all_then SUBST1_TAC added_insts_append >> simp[]
QED


Triviality lower_value_shaped_invoke_step:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal (\st. cenv_shape_mode_ok F st ce) (cfn ce ty e)
    (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal (\st. cenv_shape_mode_ok F st ce)
    (lower_value cfn ce ty e) (\op st. plain_operand st op) func Q
Proof
  BETA_TAC >> strip_tac >> PURE_REWRITE_TAC [lower_value_def] >>
  irule (BETA_RULE shaped_invoke_step_bind) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` >>
  BETA_TAC >> conj_tac
  >- (gen_tac >>
      `shape_mode_step F internal compiler_label
         (\st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v)
         (unwrap_value ce v) (\op st. plain_operand st op)` by simp[unwrap_value_shape_mode] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >>
      mp_tac (Q.SPECL [`ce`, `v`, `st`] (cj 1 staging_steps_no_invoke)) >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  `shape_mode_step F internal compiler_label
     (\st. cenv_shape_mode_ok F st ce /\ cenv_shape_mode_ok F st ce)
     (cfn ce ty e) (\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v)` by
    (ho_match_mp_tac loweringShapeRulesTheory.shape_step_frame_mode >> simp[cenv_shape_ok_stable_mode]) >>
  fs[]
QED

Triviality shaped_invoke_step_return:
  (!st. P st ==> Post v st) ==>
  ^shaped_invoke_step internal P (comp_return v) Post func Q
Proof
  BETA_TAC >> rw[shape_mode_step_def, comp_return_def,
    shape_extends_refl_mode, added_insts_empty]
QED

Triviality shaped_invoke_step_list:
  build [] = comp_return [] /\
  (!e es. build (e::es) =
    comp_bind (action e)
      (\v. comp_bind (build es) (\vs. comp_return (v::vs)))) /\
  (!v. shape_mode_stable F (V v)) /\ shape_mode_stable F P ==>
  !es. (!e. MEM e es ==> ^shaped_invoke_step internal P (action e) V func Q) ==>
    ^(inst [alpha |-> ``:α list``] shaped_invoke_step) internal P (build es)
      (\vs st. EVERY (\v. V v st) vs) func Q
Proof
  BETA_TAC >> strip_tac >> Induct
  >- (simp[] >> irule (BETA_RULE shaped_invoke_step_return) >> simp[]) >>
  gen_tac >> strip_tac >>
  `^shaped_invoke_step internal P (action h) V func Q` by
    (qpat_assum `!e. MEM e (h::es) ==> _` (qspec_then `h` mp_tac) >> simp[]) >>
  `^(inst [alpha |-> ``:α list``] shaped_invoke_step) internal P (build es)
    (\vs st. EVERY (\v. V v st) vs) func Q` by
    (qpat_x_assum `_ ==> shape_mode_step _ _ _ _ (build es) _ /\ _` mp_tac >>
     simp[] >> disch_then irule >> gen_tac >> strip_tac >>
     qpat_assum `!e. MEM e (h::es) ==> _` (qspec_then `e` mp_tac) >> simp[]) >>
  qpat_assum `!e es. build (e::es) = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  match_mp_tac (BETA_RULE (Q.INST [`Mid` |-> `\v st. P st /\ V v st`]
    (INST_TYPE [beta |-> ``:α list``] shaped_invoke_step_bind))) >>
  conj_tac
  >- (pop_assum (strip_assume_tac o BETA_RULE) >>
      qpat_x_assum `^shaped_invoke_step internal P (action h) V func Q`
        (strip_assume_tac o BETA_RULE) >>
      `shape_mode_step F internal compiler_label (\st. P st /\ P st) (action h)
         (\v st. P st /\ V v st)` by
        (ho_match_mp_tac loweringShapeRulesTheory.shape_step_frame_mode >> simp[]) >>
      gvs[CONJ_ASSOC, ETA_AX]) >>
  gen_tac >> BETA_TAC >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  conj_tac
  >- (ho_match_mp_tac loweringShapeRulesTheory.shape_step_bind_mode >>
      qexists_tac `\vs st. V v st /\ EVERY (\x. V x st) vs` >>
      conj_tac
      >- (`shape_mode_step F internal compiler_label (\st. V v st /\ P st) (build es)
             (\vs st. V v st /\ EVERY (\x. V x st) vs)` by
            (ho_match_mp_tac loweringShapeRulesTheory.shape_step_frame_mode >> simp[] >> CONV_TAC (RAND_CONV ETA_CONV) >> simp[]) >>
          CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (ABS_CONV (REWR_CONV CONJ_COMM))))) >>
          first_assum ACCEPT_TAC) >>
      gen_tac >> ho_match_mp_tac loweringShapeRulesTheory.shape_step_return_mode >> simp[]) >>
  rpt gen_tac >> simp[comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum irule >> simp[]
QED

Theorem compile_multi_vvs_shaped_invoke_step:
  (!e. MEM e es ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:vyper_value list``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_multi_vvs cfn ce es)
    (\vs st. EVERY (value_shape_ok st) vs) func Q
Proof
  BETA_TAC >> strip_tac >> rule_assum_tac BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST
    [`build` |-> `compile_multi_vvs cfn (ce:compile_env)`, `action` |-> `\e. cfn (ce:compile_env) (expr_type e) e`,
     `V` |-> `\v st. value_shape_ok st v`, `P` |-> `\st. cenv_shape_mode_ok F st ce`]
    (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:expr``] shaped_invoke_step_list))) >>
  simp[compile_multi_vvs_def, value_shape_ok_stable_mode, cenv_shape_ok_stable_mode] >>
  disch_then (qspec_then `es` mp_tac) >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> metis_tac[]
QED

Theorem compile_multi_exprs_shaped_invoke_step:
  (!e. MEM e es ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:operand list``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_multi_exprs cfn ce es)
    (\vs st. EVERY (plain_operand st) vs) func Q
Proof
  BETA_TAC >> strip_tac >> rule_assum_tac BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST
    [`build` |-> `compile_multi_exprs cfn ce`, `action` |-> `\e. lower_value cfn ce (expr_type e) e`,
     `V` |-> `\v st. plain_operand st v`, `P` |-> `\st. cenv_shape_mode_ok F st ce`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:expr``] shaped_invoke_step_list))) >>
  simp[compile_multi_exprs_def, cenv_shape_ok_stable_mode] >>
  impl_tac
  >- (gen_tac >>
      mp_tac (Q.SPEC `[v]` (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
        loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >> simp[]) >>
  disch_then (qspec_then `es` mp_tac) >>
  impl_tac
  >- (gen_tac >> strip_tac >> first_x_assum (qspec_then `e` mp_tac) >>
      asm_rewrite_tac [] >>
      disch_then (mp_tac o MATCH_MP (SIMP_RULE bool_ss [] lower_value_shaped_invoke_step)) >> simp[]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Triviality packaged_context_invoke_cuts:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\pkg. internal_label_ok (FST pkg)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx ==>
  !func inst. MEM func ctx.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==>
    (func.fn_name = entry_name /\ fn_has_code (initial_compile_state entry_name) start func /\
     MEM inst (added_insts (initial_compile_state entry_name) start)) \/
    ?prefix tail prior old entry after ce params has_buf nr key trans view ctor ilen ss rt.
      packages = prefix ++
        (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,rt)::tail /\
      compile_internal_fn_bodies prefix start = ((),prior) /\
      new_block func.fn_name prior = (old,entry) /\
      MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,rt) packages /\
      compile_internal_function ce params has_buf nr key trans view ctor ilen ss rt
        entry = ((),after) /\
      fn_has_code entry after func /\ MEM inst (added_insts entry after)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `EVERY (\f. ALL_DISTINCT (fn_labels f)) ctx.ctx_functions` by
    (drule lowering_context_ok_bridge >> simp[EVERY_MEM] >> metis_tac[]) >>
  drule extract_context_internal_names >> strip_tac >>
  drule lowering_context_ok_integrity >> strip_tac >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors packages))` by
    (qpat_assum `MAP _ ctx.ctx_functions = entry_name :: _` (fn names =>
       qpat_assum `ctx_distinct_fn_names ctx`
         (ACCEPT_TAC o cj 2 o PURE_REWRITE_RULE
           [ctx_distinct_fn_names_def, ctx_fn_names_def, names, ALL_DISTINCT]))) >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages)` by
    (qpat_assum `EVERY (\pkg. internal_label_ok (FST pkg)) packages` mp_tac >>
     simp_tac bool_ss [internal_fn_descriptors_map, EVERY_MAP, combinTheory.o_DEF] >>
     PURE_REWRITE_TAC [EVERY_MEM] >> disch_tac >>
     qx_gen_tac `pkg` >> strip_tac >>
     first_x_assum (qspec_then `pkg` mp_tac) >>
     PairCases_on `pkg` >> simp[]) >>
  `EVERY (\d. ~isPREFIX "@" (FST d) /\
     ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
     (internal_fn_descriptors packages)` by
    (PURE_REWRITE_TAC [EVERY_MEM] >> qx_gen_tac `d` >> strip_tac >> BETA_TAC >>
     `internal_label_ok (FST d)` by
       (qpat_assum `EVERY _ (internal_fn_descriptors packages)`
          (mp_tac o Q.SPEC `d` o PURE_REWRITE_RULE [EVERY_MEM]) >>
        asm_simp_tac bool_ss []) >>
     conj_tac
     >- (Cases_on `FST d` >> fs[internal_label_ok_def]) >>
     simp_tac bool_ss [MEM_MAP] >> strip_tac >>
     qpat_assum `EVERY _ (all_blocks start)`
       (mp_tac o Q.SPEC `bb` o PURE_REWRITE_RULE [EVERY_MEM]) >>
     disch_tac >> disch_then (fn eq =>
       qpat_assum `internal_label_ok (FST d)`
         (assume_tac o PURE_REWRITE_RULE [eq])) >> fs[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `func.fn_name = entry_name`
  >- (`func = HD ctx.ctx_functions` by
        (Cases_on `ctx.ctx_functions` >>
         fs[ctx_distinct_fn_names_def, ctx_fn_names_def] >> metis_tac[MEM_MAP]) >>
      mp_tac (Q.INST [`origin` |-> `initial_compile_state entry_name`]
        (SPEC_ALL extract_entry_instruction_cut)) >>
      impl_tac
      >- (simp[initial_compile_state_insts] >>
          Cases_on `packages` >> fs[EVERY_MEM] >> metis_tac[MEM_MAP]) >>
      qpat_assum `func = HD ctx.ctx_functions` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
      strip_tac >> disj1_tac >> fs[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks)` by
    fs[EVERY_MEM, fn_labels_def] >>
  drule_all extract_internal_instruction_cut_with_package_prefix >>
  disch_then (qx_choosel_then [`ce`,`params`,`has_buf`,`nr`,`key`,`trans`,`view`,
    `ctor`,`ilen`,`ss`,`rt`,`entry`,`after`,`bb`,`prefix`,`tail`,`prior`,`old`] strip_assume_tac) >>
  disj2_tac >> qexistsl_tac [`prefix`,`tail`,`prior`,`old`,`entry`,`after`,
    `ce`,`params`,`has_buf`,`nr`,`key`,`trans`,`view`,`ctor`,`ilen`,`ss`,`rt`] >>
  asm_simp_tac bool_ss [] >> fs[]
QED

Triviality packaged_context_shaped_invoke_coverage:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\pkg. internal_label_ok (FST pkg)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  EVERY (internal_fn_shape_mode_ok F) packages /\
  lowering_context_ok ctx /\ shape_state start /\
  (!func. fn_has_code (initial_compile_state entry_name) start func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q func i)
      (added_insts (initial_compile_state entry_name) start)) /\
  (!func ce params has_buf nr key trans view ctor ilen ss rt.
    MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,rt)
      packages ==>
    !entry after.
      shape_state entry /\ internal_label_ok entry.cs_current_bb /\
      compile_internal_function ce params has_buf nr key trans view ctor ilen ss rt
        entry = ((),after) /\ fn_has_code entry after func ==>
      EVERY (\i. i.inst_opcode = INVOKE ==> Q func i) (added_insts entry after)) ==>
  !func inst. MEM func ctx.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> Q func inst
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >> strip_tac >> drule_all packaged_context_invoke_cuts >>
  disch_then (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (qx_choosel_then [`prefix`,`tail`,`before`,`old`,`entry`,`after`,`ce`,`params`,
      `has_buf`,`nr`,`key`,`trans`,`view`,`ctor`,`ilen`,`ss`,`rt`] strip_assume_tac))
  >- (qpat_assum `!f. fn_has_code _ _ f ==> _` (qspec_then `func` strip_assume_tac) >>
      qpat_assum `fn_has_code _ _ func ==> _` (fn th =>
        qpat_assum `fn_has_code _ _ func`
          (mp_tac o Q.SPEC `inst` o SIMP_RULE bool_ss [EVERY_MEM] o MATCH_MP th)) >>
      asm_simp_tac bool_ss []) >>
  `EVERY (internal_fn_shape_mode_ok F) prefix /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors prefix)` by
    (qpat_x_assum `packages = prefix ++ _` SUBST_ALL_TAC >>
     fs[EVERY_APPEND, internal_fn_descriptors_map, EVERY_MAP] >>
     qpat_assum `EVERY (\pkg. internal_label_ok (FST pkg)) prefix` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Induct_on `prefix` >> simp[EVERY_MAP, combinTheory.o_DEF] >>
     GEN_TAC >> PairCases_on `h` >> simp[]) >>
  `shape_state before` by
    (mp_tac (Q.INST [`static` |-> `F`] (Q.SPECL [`prefix`,`start`,`()`,`before`]
        compile_internal_fn_bodies_shape_mode)) >> simp[]) >>
  `shape_state entry /\ internal_label_ok entry.cs_current_bb` by
    (conj_tac >- metis_tac[shape_state_new_block] >>
     gvs[new_block_def]) >>
  qpat_assum `!f ce params has_buf nr key trans view ctor ilen ss rt. _`
    (qspecl_then [`func`,`ce`,`params`,`has_buf`,`nr`,`key`,`trans`,`view`,
      `ctor`,`ilen`,`ss`,`rt`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`entry`,`after`] mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem packaged_context_shaped_invokes:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\pkg. internal_label_ok (FST pkg)) packages /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  EVERY (internal_fn_shape_mode_ok F) packages /\
  lowering_context_ok ctx /\ shape_state start /\
  action (initial_compile_state entry_name) = ((),start) /\
  (!func. ^(inst [alpha |-> ``:unit``] shaped_invoke_step) F (K T)
    action (\v st. T) func (Q func)) /\
  (!func ce params has_buf nr key trans view ctor ilen ss rt.
    MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,rt)
      packages ==>
    ^(inst [alpha |-> ``:unit``] shaped_invoke_step) T (K T)
      (compile_internal_function ce params has_buf nr key trans view ctor ilen ss rt)
      (\v st. T) func (Q func)) ==>
  !func inst. MEM func ctx.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> Q func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (full_beta (Q.INST [`packages` |-> `packages`, `start` |-> `start`,
    `final` |-> `final`, `entry_name` |-> `entry_name`, `data` |-> `data`] packaged_context_shaped_invoke_coverage)) >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!f. _ /\ (!st v next. _ ==> _)` (mp_tac o cj 2 o Q.SPEC `func`) >>
      disch_then (qspecl_then [`initial_compile_state entry_name`,`()`,`start`] mp_tac) >>
      simp[shape_state_initial_compile_state]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!f ce params has_buf nr key trans view ctor ilen ss rt. _`
    (qspecl_then [`func`,`ce`,`params`,`has_buf`,`nr`,`key`,`trans`,`view`,
      `ctor`,`ilen`,`ss`,`rt`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`entry`,`()`,`after`] mp_tac o cj 2) >> simp[]
QED

Triviality compile_bind_shaped_invoke_coverage:
  shape_state st /\ P st /\
  ^shaped_invoke_step internal P m Post func Q /\
  (!v mid. shape_state mid /\ Post v mid ==>
    ci_mono mid (SND (k v mid)) /\
    (fn_has_code mid (SND (k v mid)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts mid (SND (k v mid))))) /\
  comp_bind m k st = (x,next) /\ fn_has_code st next func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `comp_bind m k st = _` mp_tac >>
  simp[comp_bind_def] >> pairarg_tac >> simp[] >>
  rename1 `m st = (v,mid)` >> strip_tac >>
  `cs_extends st mid /\ shape_state mid /\ Post v mid` by
    (qpat_x_assum `shape_mode_step _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [shape_mode_step_def] >>
     disch_then (qspecl_then [`st`,`v`,`mid`] mp_tac) >>
     simp[shape_mode_extends_def]) >>
  qpat_x_assum `!v mid. shape_state mid /\ Post v mid ==> _`
    (qspecl_then [`v`,`mid`] mp_tac) >>
  simp[ci_mono_def] >> strip_tac >>
  `fn_has_code st mid func /\ fn_has_code mid next func` by
    metis_tac[fn_has_code_split] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  fs[EVERY_APPEND]
QED

Triviality compile_bind_invoke_coverage:
  shape_state st /\ P st /\
  ^shaped_invoke_step internal P m Post func Q /\
  (!r. ^(inst [alpha |-> beta] contained_invokes_guarded) func Q (k r)) /\
  comp_bind m k st = (x,next) /\ fn_has_code st next func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> strip_tac >>
  irule (BETA_RULE compile_bind_shaped_invoke_coverage) >>
  goal_assum (drule_at Any) >>
  qexistsl_tac [`P`,`Post`,`func`,`internal`,`k`,`m`,`x`] >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  qpat_x_assum `!r st. _ /\ ((raw_code \/ _) ==> _)`
    (qspecl_then [`v`,`mid`] mp_tac) >>
  Cases_on `raw_code` >> fs[]
QED

Theorem compile_attribute_shaped_invoke_coverage:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce ty base_e)
    (\v st. value_shape_ok st v) func Q /\
  shape_state st /\ cenv_shape_mode_ok F st ce /\
  compile_attribute cfn ce rty ty base_e fld st = (vv,next) /\
  fn_has_code st next func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `compile_attribute _ _ _ _ _ _ _ = _`
    (assume_tac o PURE_REWRITE_RULE [compile_attribute_def, LET_THM]) >>
  drule_at (Pat `comp_bind _ _ _ = _`) (BETA_RULE (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `Post` |-> `\v st. value_shape_ok st v`,
    `func` |-> `func`, `internal` |-> `internal`, `raw_code` |-> `T`,
    `Q` |-> `Q`]
    (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:vyper_value``] compile_bind_invoke_coverage))) >>
  simp[] >> disch_then match_mp_tac >>
  qexistsl_tac [`internal`, `func`, `ce`] >>
  simp[comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY, fixed_emit_no_invoke]
QED

Theorem compile_internal_function_shaped_invokes:
  cenv_static_mode_ok F ce /\
  (!vars rb pc imm. E (ce with <|ce_vars := vars; ce_return_buf := rb;
    ce_return_pc := SOME (PtrVar pc 0); ce_imm_alloca := imm; ce_alloca_locals := T|>)) /\
  (!inner. E inner ==>
    ^(inst [alpha |-> ``:unit``] shaped_invoke_step) T
      (\st. cenv_shape_mode_ok F st inner)
      (compile_stmts inner NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss)
      (\v st. T) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) T
    (\st. internal_label_ok st.cs_current_bb)
    (compile_internal_function ce params has_rb nr key trans view ctor cap ss rt)
    (\v st. T) func Q
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> conj_tac
  >- (irule compile_internal_function_shape_mode >>
      simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape]) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o BETA_RULE)) >>
  qpat_x_assum `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  ONCE_REWRITE_TAC [compile_internal_function_entry_factorization] >>
  simp_tac bool_ss [Once comp_bind_def] >>
  Cases_on `compile_internal_function_entry ce params has_rb ctor cap rt st` >>
  PairCases_on `q` >> simp_tac std_ss [FST, SND, UNCURRY_DEF, LET_THM] >> disch_tac >>
  drule index_internal_prologue >> strip_tac >>
  qabbrev_tac `inner = q0 with <|ce_imm_alloca := q2; ce_alloca_locals := T|>` >>
  `E inner` by
    (qpat_assum `q0 = _` SUBST1_TAC >>
     qpat_assum `!vars rb pc imm. _`
       (qspecl_then [`vars`,`rb`,`q1`,`q2`] mp_tac) >> simp[Abbr `inner`]) >>
  qpat_x_assum `!env. E env ==> _` (fn th =>
    qpat_assum `E inner` (strip_assume_tac o BETA_RULE o MATCH_MP (Q.SPEC `inner` th))) >>
  Cases_on `(if nr then compile_nonreentrant_lock key trans view else comp_return ()) r` >>
  rename1 `(if nr then compile_nonreentrant_lock key trans view else comp_return ()) r = (u,body_start)` >>
  Cases_on `u` >>
  `(do entry <- compile_internal_function_entry ce params has_rb ctor cap rt;
       (if nr then compile_nonreentrant_lock key trans view else comp_return ());
       comp_return entry od) st = ((q0,q1,q2),body_start)` by
    (simp_tac (srw_ss()) [comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     Cases_on `nr` >> fs[comp_return_def]) >>
  `cs_extends st body_start /\ shape_state body_start /\
    cenv_shape_mode_ok F body_start inner` by
    (mp_tac (Q.SPECL [`ce`,`params`,`has_rb`,`nr`,`key`,`trans`,`view`,`ctor`,`cap`,`rt`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_internal_body_entry_shape_mode)) >>
     asm_simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`st`, `(q0,q1,q2)`, `body_start`] mp_tac) >>
     simp[shape_mode_extends_def, Abbr `inner`]) >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st body_start)` by
    (`ci_mono r body_start /\
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts r body_start)` by
       (Cases_on `nr` >> fs[comp_return_def, ci_mono_refl, added_insts_empty] >>
        mp_tac (Q.INST [`st` |-> `r`] index_nonreentrant_lock) >> simp[]) >>
     `cs_extends r body_start` by fs[ci_mono_def] >>
     drule_all_then SUBST1_TAC added_insts_append >>
     simp[EVERY_APPEND] >> metis_tac[no_invoke_steps_imply_contained]) >>
  qabbrev_tac `tail = do cs <- comp_get;
    (if block_is_terminated cs then comp_return () else
      do (if nr then compile_nonreentrant_unlock key trans view else comp_return ());
         (case rt of NONE => emit_inst RET [q1] [] | SOME _ => emit_inst INVALID [] [])
      od);
    comp_return () od` >>
  `comp_bind (compile_stmts inner NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss)
     (\v. tail) body_start = (x,next)` by
    (qpat_x_assum `comp_ignore_bind _ _ r = _` mp_tac >>
     simp_tac (srw_ss()) [comp_ignore_bind_def, Once comp_bind_def, Abbr `tail`, Abbr `inner`] >>
     Cases_on `nr` >> fs[comp_return_def]) >>
  `^contained_unit_invokes func Q tail` by
    (BETA_TAC >> simp_tac bool_ss [Abbr `tail`] >>
     Cases_on `nr` >> Cases_on `rt` >> simp[] >>
     invoke_contained_steps_tac [return_emit_steps_invokes, added_insts_comp_get_every] >>
     IF_CASES_TAC >> invoke_contained_steps_tac [return_emit_steps_invokes]) >>
  `cs_extends body_start next` by
    (qpat_x_assum `comp_bind _ _ body_start = _` mp_tac >>
     simp[comp_bind_def] >> pairarg_tac >> simp[] >> strip_tac >>
     `cs_extends body_start cs'` by
       (mp_tac (Q.SPECL [`inner`,`NoLoop`,`case rt of NONE => BaseT BoolT | SOME ty => ty`,
         `ss`,`body_start`] (cj 2 compile_stmt_ci_mono)) >> simp[ci_mono_def]) >>
     qpat_assum `^contained_unit_invokes func Q tail`
       (mp_tac o Q.SPEC `cs'` o BETA_RULE) >>
     simp[ci_mono_def] >> metis_tac[cs_extends_trans]) >>
  `fn_has_code body_start next func` by metis_tac[fn_has_code_split] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  simp[EVERY_APPEND] >>
  mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `F`, `st` |-> `body_start`,
    `P` |-> `\st. cenv_shape_mode_ok F st inner`, `Post` |-> `\v:unit st. T`,
    `internal` |-> `T`, `k` |-> `\v:unit. tail`, `x` |-> `x`,
    `m` |-> `compile_stmts inner NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) ss`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] compile_bind_invoke_coverage))) >>
  fs[oneTheory.one]
QED

Theorem compile_stmts_shaped_invokes_from_members:
  (!ce name ty st. E ce ==> E (FST (declare_local ce name ty st))) /\
  (!s ce. MEM s ss /\ E ce ==>
    ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
      (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
      (compile_stmt ce lc ty s) (\v st. T) func Q) ==>
  !ce. E ce ==>
    ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
      (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
      (compile_stmts ce lc ty ss) (\v st. T) func Q
Proof
  BETA_TAC >> Induct_on `ss`
  >- simp[compile_stmt_def, comp_return_def, shape_mode_step_def,
          shape_extends_refl_mode, added_insts_empty] >>
  gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  gen_tac >> strip_tac >> conj_tac
  >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o BETA_RULE)) >>
  qpat_x_assum `compile_stmts _ _ _ (_ :: _) _ = _` mp_tac >>
  simp_tac (srw_ss()) [Once compile_stmt_def, comp_bind_def, comp_ignore_bind_def, comp_get_def] >>
  Cases_on `block_is_terminated st` >> simp[comp_return_def, added_insts_empty] >>
  Cases_on `declare_stmt_local ce h st` >>
  rename1 `declare_stmt_local ce h st = (inner,declared)` >>
  simp[comp_bind_def] >> pairarg_tac >> simp[] >> strip_tac >>
  rename1 `compile_stmt inner lc ty h declared = (u,head_end)` >>
  `E inner` by
    (qpat_x_assum `declare_stmt_local ce h st = _` mp_tac >>
     Cases_on `h` >> simp[declare_stmt_local_def, comp_return_def] >>
     strip_tac >> gvs[] >> first_x_assum (qspecl_then [`ce`, `s`, `t`, `st`] mp_tac) >> simp[]) >>
  `cs_extends st declared /\ shape_state declared /\ cenv_shape_mode_ok F declared inner` by
    (mp_tac (Q.SPECL [`IS_SOME ce.ce_return_pc`, `ce`, `h`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] declare_stmt_local_shape_mode)) >>
     PURE_REWRITE_TAC [shape_mode_step_def] >>
     disch_then (qspecl_then [`st`,`inner`,`declared`] mp_tac) >>
     simp[shape_mode_extends_def]) >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st declared)` by
    (qpat_x_assum `declare_stmt_local ce h st = _` mp_tac >>
     Cases_on `h` >> simp_tac bool_ss [PAIR_EQ, declare_stmt_local_def, comp_return_def, added_insts_empty] >>
     strip_tac >> asm_simp_tac bool_ss [added_insts_empty, EVERY_DEF] >> mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`]
       (cj 1 (BETA_RULE contained_local_invokes_guarded)))) >>
     disch_then (qspecl_then [`ce`,`s`,`t`,`st`] mp_tac) >> simp[]) >>
  qpat_assum `!s ce. MEM s (h::ss) /\ E ce ==> _`
    (qspecl_then [`h`,`inner`] mp_tac) >> simp[MEM] >> strip_tac >>
  `cs_extends declared head_end /\ shape_state head_end /\ cenv_shape_mode_ok F head_end inner` by
    (mp_tac (Q.SPECL [`inner`,`lc`,`ty`,`h`]
       (cj 1 (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_stmt_shape_mode))) >>
     simp_tac bool_ss [shape_mode_step_def, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
     disch_then (qspecl_then [`declared`,`u`,`head_end`] mp_tac) >>
     simp_tac bool_ss [] >>
     impl_tac >- fs[] >>
     strip_tac >>
     `cs_extends declared head_end` by fs[shape_mode_extends_def] >>
     mp_tac (Q.SPECL [`IS_SOME inner.ce_return_pc`,`compiler_label`,`declared`,`head_end`]
       (BETA_RULE (REWRITE_RULE [shape_mode_stable_def]
         (Q.SPEC `inner` (Q.INST [`VP` |-> `K T`, `static` |-> `F`] cenv_shape_ok_stable_mode))))) >>
     simp[]) >>
  qpat_assum `_ ==> !ce. E ce ==> _` mp_tac >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
    first_x_assum (qspecl_then [`s`,`ce'`] mp_tac) >> simp[]) >>
  disch_then (qspec_then `inner` mp_tac) >> simp[] >> strip_tac >>
  `cs_extends head_end next` by
    (mp_tac (Q.SPECL [`inner`,`lc`,`ty`,`ss`]
       (cj 2 (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_stmt_shape_mode))) >>
     simp_tac bool_ss [shape_mode_step_def, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
     disch_then (qspecl_then [`head_end`,`()`,`next`] mp_tac) >>
     simp[shape_mode_extends_def]) >>
  `cs_extends declared next` by metis_tac[cs_extends_trans] >>
  `fn_has_code st declared func /\ fn_has_code declared next func /\
    fn_has_code declared head_end func /\ fn_has_code head_end next func` by
    metis_tac[fn_has_code_split] >>
  `added_insts st next = added_insts st declared ++
     added_insts declared head_end ++ added_insts head_end next` by
    (mp_tac (Q.INST [`a` |-> `st`,`b` |-> `declared`,`c` |-> `next`] added_insts_append) >>
     mp_tac (Q.INST [`a` |-> `declared`,`b` |-> `head_end`,`c` |-> `next`] added_insts_append) >>
     simp[]) >>
  fs[EVERY_APPEND]
QED

Triviality shaped_invoke_step_from_contained:
  shape_mode_step F internal compiler_label P m Post /\
  ^contained_invokes_guarded func Q m ==>
  ^shaped_invoke_step internal P m Post func Q
Proof
  BETA_TAC >> strip_tac >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `st` mp_tac) >> simp[]
QED

Theorem compile_leaf_expr_shaped_invokes:
  (!ty ann lit. ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty (Literal ann lit))
      (\v st. value_shape_ok st v) func Q) /\
  (!ty ann id. ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty (Name ann id))
      (\v st. value_shape_ok st v) func Q) /\
  (!ty ann nsid. ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty (TopLevelName ann nsid))
      (\v st. value_shape_ok st v) func Q) /\
  (!ty ann nsid member. ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty (FlagMember ann nsid member))
      (\v st. value_shape_ok st v) func Q)
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >>
  match_mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`]
    (INST_TYPE [alpha |-> ``:vyper_value``] shaped_invoke_step_from_contained))) >>
  simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`] contained_literal_and_name_invokes_guarded)) >>
  mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`] contained_plain_expr_invokes_guarded)) >>
  simp[compile_expr_body_def, expr_type_def, LET_THM, added_insts_empty] >>
  metis_tac[]
QED

Theorem compile_expr_stmt_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce (expr_type e) e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Expr e)) (\v st. T) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt gen_tac >> simp_tac bool_ss [Once compile_stmt_def] >> strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ _ = _` mp_tac >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  Cases_on `compile_expr ce (expr_type e) e st` >>
  rename1 `compile_expr ce (expr_type e) e st = (result,stop)` >> simp[] >>
  qpat_assum `!st v next. _ ==> EVERY _ _` (qspecl_then [`st`,`result`,`stop`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem compile_return_stmt_shaped_invokes:
  (!e. eo = SOME e ==> ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Return eo)) (\v st. T) func Q
Proof
  BETA_TAC >> namedCases_on `eo` ["","e"] >> simp[compile_stmt_shape_mode,
    expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt strip_tac
  >- (mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`, `eo` |-> `NONE`,
        `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`]
        contained_return_stmt_invokes_guarded)) >>
      simp[] >> disch_then (qspec_then `st` mp_tac) >> simp[]) >>
  qpat_x_assum `compile_stmt ce lc ty (Return (SOME _)) _ = _`
    (assume_tac o PURE_ONCE_REWRITE_RULE [compile_stmt_def]) >>
  mp_tac (BETA_RULE (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `Post` |-> `\v st. plain_operand st v`,
    `internal` |-> `IS_SOME ce.ce_return_pc`, `raw_code` |-> `T`,
    `m` |-> `lower_value compile_expr ce ty e`, `k` |-> `^return_some_tail`,
    `st` |-> `st`, `x` |-> `x`, `next` |-> `next`, `func` |-> `func`, `Q` |-> `Q`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] compile_bind_invoke_coverage))) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >>
     conj_tac
     >- (mp_tac (BETA_RULE (Q.INST [`cfn` |-> `compile_expr`,
           `internal` |-> `IS_SOME ce.ce_return_pc`]
           (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step))) >>
         impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
           rpt strip_tac >> rule_assum_tac BETA_RULE >> first_x_assum irule >> simp[]) >>
         simp[]) >>
     mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`] contained_return_some_tail_invokes_guarded)) >>
     simp[oneTheory.one, LET_THM]) >>
  simp[]
QED

Triviality invalid_expr_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (invalid_expr_call ann)
    (\v st. value_shape_ok st v) func Q
Proof
  BETA_TAC >>
  match_mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`]
    (INST_TYPE [alpha |-> ``:vyper_value``] shaped_invoke_step_from_contained))) >>
  conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any invalid_expr_call_shape_mode >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`, `ty` |-> `ann`]
    invalid_expr_no_invoke_guarded)) >> simp[]
QED

Theorem bounded_callbacks_shaped_invokes:
  ((expr_size e + cenv_defaults_size ce < bound ==>
      ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
        (\st. cenv_shape_mode_ok F st ce) (cfn ce ty e)
        (\v st. value_shape_ok st v) func Q) ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (expr_child_callback bound cfn ce ty e)
      (\v st. value_shape_ok st v) func Q) /\
  ((list_size expr_size es + cenv_defaults_size ce < bound ==>
      ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
        (\st. cenv_shape_mode_ok F st ce) (bfn ce ann ty bi es)
        (\v st. value_shape_ok st v) func Q) ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (builtin_child_callback bound bfn ce ann ty bi es)
      (\v st. value_shape_ok st v) func Q) /\
  ((list_size expr_size es + cenv_defaults_size ce < bound ==>
      ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
        (\st. cenv_shape_mode_ok F st ce) (tfn ce ann ty tb rt es)
        (\v st. value_shape_ok st v) func Q) ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (type_child_callback bound tfn ce ann ty tb rt es)
      (\v st. value_shape_ok st v) func Q)
Proof
  BETA_TAC >> rpt conj_tac >> strip_tac
  >- (Cases_on `expr_size e + cenv_defaults_size ce < bound`
      >- (`expr_child_callback bound cfn ce ty e = cfn ce ty e` by
            simp[FUN_EQ_THM, expr_child_callback_def] >> fs[]) >>
      `expr_child_callback bound cfn ce ty e = invalid_expr_call (expr_type e)` by
        simp[FUN_EQ_THM, expr_child_callback_def] >>
      asm_rewrite_tac[] >> MATCH_ACCEPT_TAC (BETA_RULE invalid_expr_shaped_invokes))
  >- (Cases_on `list_size expr_size es + cenv_defaults_size ce < bound`
      >- (`builtin_child_callback bound bfn ce ann ty bi es = bfn ce ann ty bi es` by
            simp[FUN_EQ_THM, builtin_child_callback_def] >> fs[]) >>
      `builtin_child_callback bound bfn ce ann ty bi es = invalid_expr_call ann` by
        simp[FUN_EQ_THM, builtin_child_callback_def] >>
      asm_rewrite_tac[] >> MATCH_ACCEPT_TAC (BETA_RULE invalid_expr_shaped_invokes)) >>
  Cases_on `list_size expr_size es + cenv_defaults_size ce < bound`
  >- (`type_child_callback bound tfn ce ann ty tb rt es = tfn ce ann ty tb rt es` by
        simp[FUN_EQ_THM, type_child_callback_def] >> fs[]) >>
  `type_child_callback bound tfn ce ann ty tb rt es = invalid_expr_call ann` by
    simp[FUN_EQ_THM, type_child_callback_def] >>
  asm_rewrite_tac[] >> MATCH_ACCEPT_TAC (BETA_RULE invalid_expr_shaped_invokes)
QED

Theorem compile_annassign_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce (expr_type e) e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (AnnAssign name vt e)) (\v st. T) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o BETA_RULE)) >>
  qpat_x_assum `compile_stmt _ _ _ (AnnAssign _ _ _) _ = _` mp_tac >>
  simp[Once compile_stmt_def, LET_THM, Once comp_ignore_bind_def, Once comp_bind_def] >>
  Cases_on `emit_local_alloca ce name st` >>
  rename1 `emit_local_alloca ce name st = (v,mid)` >>
  simp[] >> strip_tac >>
  `shape_state mid /\ cenv_shape_mode_ok F mid ce /\ cs_extends st mid` by
    (mp_tac (Q.SPECL [`IS_SOME ce.ce_return_pc`,`ce`,`name`]
       (Q.INST [`static` |-> `F`] (unrestricted_shape loweringShapePropsTheory.emit_local_alloca_shape_mode))) >>
     PURE_REWRITE_TAC [shape_mode_step_def] >>
     disch_then (qspecl_then [`st`,`v`,`mid`] mp_tac) >> simp[shape_mode_extends_def]) >>
  Cases_on `compile_expr ce (expr_type e) e mid` >>
  rename1 `compile_expr ce (expr_type e) e mid = (vv,after_expr)` >>
  qpat_x_assum `comp_bind (compile_expr _ _ _) _ mid = _` mp_tac >>
  PURE_REWRITE_TAC [comp_bind_def] >> simp[] >> strip_tac >>
  `cs_extends mid after_expr` by
    (mp_tac (Q.SPECL [`ce`,`expr_type e`,`e`,`mid`] (cj 1 compile_expr_ci_mono)) >>
     simp[ci_mono_def]) >>
  mp_tac (Q.SPECL [`vv`,`after_expr`] (BETA_RULE (Q.INST [`raw_code` |-> `T`]
    contained_annassign_tail_invokes_guarded))) >>
  simp[ci_mono_def] >> strip_tac >>
  `cs_extends mid next` by metis_tac[cs_extends_trans] >>
  `fn_has_code mid after_expr func` by metis_tac[fn_has_code_split] >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st mid)` by
    (mp_tac (Q.SPECL [`ce`,`name`,`st`]
       (cj 2 (BETA_RULE (Q.INST [`raw_code` |-> `T`] contained_local_invokes_guarded)))) >>
     simp[]) >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts mid after_expr)` by
    (qpat_assum `!st v next. _ ==> EVERY _ _`
       (qspecl_then [`mid`,`vv`,`after_expr`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`a` |-> `st`,`b` |-> `mid`,`c` |-> `next`] added_insts_append) >>
  mp_tac (Q.INST [`a` |-> `mid`,`b` |-> `after_expr`,`c` |-> `next`] added_insts_append) >>
  simp[EVERY_APPEND]
QED

Triviality shaped_invoke_step_frame:
  ^shaped_invoke_step internal P m Post func Q /\ shape_mode_stable F R ==>
  ^shaped_invoke_step internal (\st. R st /\ P st) m (\v st. R st /\ Post v st) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_frame_mode >> simp[]) >>
  metis_tac[]
QED

Triviality shaped_invoke_step_conseq:
  ^shaped_invoke_step internal P m Post func Q /\
  (!st. P' st ==> P st) /\ (!v st. Post v st ==> Post' v st) ==>
  ^shaped_invoke_step internal P' m Post' func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      first_assum (irule_at Any) >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

fun invoke_shape_bind post name first =
  ho_match_mp_tac (GEN_ALL (BETA_RULE shaped_invoke_step_bind)) >>
  qexists_tac post >> BETA_TAC >> conj_tac >- first >> qx_gen_tac name >> BETA_TAC;

fun invoke_shape_with_no_invokes first last =
  ho_match_mp_tac (GEN_ALL (BETA_RULE (Q.INST [`raw_code` |-> `T`]
    shaped_invoke_step_from_contained))) >> conj_tac >- first >> last;

val invoke_label_sfx =
  GEN_ALL (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode);

Triviality shaped_invoke_guarded_jump:
  compiler_label lbl /\ shape_mode_stable F P ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step)
    internal P (emit_jmp_if_not_terminated lbl) (\u st. P st) func Q
Proof
  BETA_TAC >> strip_tac >>
  invoke_shape_with_no_invokes
    (mp_tac (Q.INST [`static` |-> `F`, `internal` |-> `internal`]
       (unrestricted_shape loweringShapePropsTheory.emit_jmp_if_not_terminated_shape_mode)) >>
     simp[jump_label_ok_def, shape_mode_step_def] >>
     rpt strip_tac >> fs[shape_mode_stable_def] >> metis_tac[])
    (mp_tac (cj 3 (BETA_RULE (Q.INST [`raw_code` |-> `T`, `Q` |-> `Q`, `func` |-> `func`]
       contained_local_invokes_guarded))) >> simp[])
QED

Theorem compile_if_stmt_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce (BaseT BoolT) cond_e) (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmts ce lc ty yes_body) (\u st. T) func Q /\
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmts ce lc ty no_body) (\u st. T) func Q ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (If cond_e yes_body no_body)) (\u st. T) func Q
Proof
  BETA_TAC >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  REWRITE_TAC [comp_ignore_bind_def, stmt_return_bind] >> BETA_TAC >>
  `shape_mode_stable F (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` by
    (ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> simp[shape_mode_stable_def]) >>
  invoke_shape_bind `\v st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st v` `cond_op`
    (ho_match_mp_tac (GEN_ALL (BETA_RULE shaped_invoke_step_conseq)) >>
     qexistsl_tac [`\v st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st v`,
       `\st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ cenv_shape_mode_ok F st ce`] >>
     conj_tac
     >- (mp_tac (BETA_RULE (Q.INST [`R` |-> `(\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)`,
           `P` |-> `\st. cenv_shape_mode_ok F st ce`,
           `m` |-> `lower_value compile_expr ce (BaseT BoolT) cond_e`,
           `Post` |-> `\v st. plain_operand st v`,
           `internal` |-> `IS_SOME ce.ce_return_pc`, `func` |-> `func`, `Q` |-> `Q`]
           (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_step_frame))) >>
         impl_tac >-
           (conj_tac >- (match_mp_tac (BETA_RULE (Q.INST [`cfn` |-> `compile_expr`]
              (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step))) >>
              simp[]) >>
            first_assum ACCEPT_TAC) >>
         simp[]) >>
     simp[]) >>
  `shape_mode_stable F (\st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st cond_op)` by
    (ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >> simp[] >>
     mp_tac (Q.SPEC `[cond_op]` (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
       loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >> simp[]) >>
  rule_assum_tac BETA_RULE >>
  invoke_shape_bind `\l st. ((cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st cond_op) /\ compiler_label l /\ label_sfx "then" l` `yes_lbl`
    (invoke_shape_with_no_invokes (ho_match_mp_tac invoke_label_sfx >> simp[])
      (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label yes_lbl /\ label_sfx "then" yes_lbl`)
  >- simp[shape_mode_step_def] >> asm_simp_tac bool_ss [] >>
  invoke_shape_bind `\l st. ((cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st cond_op) /\ compiler_label l /\ label_sfx "else" l` `no_lbl`
    (invoke_shape_with_no_invokes (ho_match_mp_tac invoke_label_sfx >> simp[])
      (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label no_lbl /\ label_sfx "else" no_lbl`)
  >- simp[shape_mode_step_def] >> asm_simp_tac bool_ss [] >>
  `yes_lbl <> no_lbl` by (irule loweringShapeRulesTheory.label_sfx_distinct >> qexistsl_tac [`"then"`,`"else"`] >> fs[]) >>
  invoke_shape_bind `\l st. ((cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st cond_op) /\ compiler_label l /\ label_sfx "if_exit" l` `exit_lbl`
    (invoke_shape_with_no_invokes (ho_match_mp_tac invoke_label_sfx >> simp[])
      (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label exit_lbl /\ label_sfx "if_exit" exit_lbl`)
  >- simp[shape_mode_step_def] >> asm_simp_tac bool_ss [] >>
  invoke_shape_bind `\u st. ((cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st cond_op)` `u`
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac (unrestricted_shape loweringShapePropsTheory.stmt_shape_jnz_mode) >>
       conj_tac >- simp[] >> simp[])
      (simp[fixed_emit_no_invoke])) >>
  invoke_shape_bind `\l st. ((cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ plain_operand st cond_op)` `ignored_lbl`
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac (GEN_ALL (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_new_block_mode)) >> fs[loweringShapeRulesTheory.compiler_label_not_internal])
      (simp[added_insts_new_block_every])) >>
  invoke_shape_bind `\u st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `u1`
    (ho_match_mp_tac (GEN_ALL (BETA_RULE shaped_invoke_step_conseq)) >>
     qexistsl_tac [`\u st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ T`, `\st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) /\ (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)`] >>
     conj_tac >- (ho_match_mp_tac (BETA_RULE shaped_invoke_step_frame) >> simp[]) >>
     simp[]) >>
  invoke_shape_bind `\cs st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `after_yes`
    (invoke_shape_with_no_invokes
      (simp[shape_mode_step_def, comp_get_def, shape_extends_refl_mode])
      (simp[added_insts_comp_get_every])) >>
  invoke_shape_bind `\u st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `u2`
    (ho_match_mp_tac (GEN_ALL (BETA_RULE shaped_invoke_guarded_jump)) >> simp[]) >>
  invoke_shape_bind `\l st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `ignored_lbl2`
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac (GEN_ALL (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_new_block_mode)) >> simp[loweringShapeRulesTheory.compiler_label_not_internal])
      (simp[added_insts_new_block_every])) >>
  invoke_shape_bind `\u st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `u3`
    (mp_tac (BETA_RULE (Q.INST [
       `R` |-> `(\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)`, `P` |-> `(\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)`, `Post` |-> `\u st. T`,
       `m` |-> `compile_stmts ce lc ty no_body`,
       `internal` |-> `IS_SOME ce.ce_return_pc`, `func` |-> `func`, `Q` |-> `Q`]
      (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_frame))) >> simp[]) >>
  invoke_shape_bind `\cs st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `after_no`
    (invoke_shape_with_no_invokes
      (simp[shape_mode_step_def, comp_get_def, shape_extends_refl_mode])
      (simp[added_insts_comp_get_every])) >>
  invoke_shape_bind `\u st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `u4`
    (ho_match_mp_tac (GEN_ALL (BETA_RULE shaped_invoke_guarded_jump)) >> simp[]) >>
  IF_CASES_TAC
  >- (invoke_shape_bind `\l st. (cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)` `ignored_lbl3`
        (invoke_shape_with_no_invokes
          (ho_match_mp_tac (GEN_ALL (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_new_block_mode)) >>
           simp[shape_mode_stable_def,loweringShapeRulesTheory.compiler_label_not_internal])
          (simp[added_insts_new_block_every])) >>
      simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty]) >>
  conj_tac
  >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `comp_return () _ = _` mp_tac >>
  simp_tac bool_ss [comp_return_def, pairTheory.PAIR_EQ] >>
  strip_tac >> qpat_x_assum `st = next` SUBST1_TAC >>
  PURE_REWRITE_TAC [added_insts_empty, EVERY_DEF]
QED

val (range_loop_split, array_loop_split) = CONJ_PAIR loweringShapePropsTheory.for_loop_splits;
val range_loop_prefix = rand (rator (rhs (concl range_loop_split)));
val array_loop_prefix = rand (rator (rhs (concl array_loop_split)));

Triviality bind_result_property:
  (!v st. R (FST (k v st))) ==> R (FST (comp_bind m k start))
Proof
  simp[comp_bind_def] >> strip_tac >> pairarg_tac >> simp[]
QED

Triviality bind_result_property_from_first:
  (!st. P (FST (m st))) /\ (!v st. P v ==> R (FST (k v st))) ==>
  R (FST (comp_bind m k start))
Proof
  simp[comp_bind_def] >> strip_tac >> pairarg_tac >> simp[] >>
  first_x_assum irule >> metis_tac[FST]
QED

val loop_parts_ty = ``:compile_env # string # string # string # string``;

fun loop_env_result th =
  BETA_RULE (Q.INST [`R` |-> `\parts : compile_env # string # string # string # string. E (FST parts)`]
    (INST_TYPE [beta |-> loop_parts_ty] th));

val skip_loop_prefix_action = irule (loop_env_result bind_result_property) >> rpt gen_tac >> BETA_TAC;

val cut_loop_declaration =
  irule (loop_env_result (INST_TYPE [alpha |-> ``:compile_env``] bind_result_property_from_first)) >>
  qexists_tac `E` >> reverse conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >> BETA_TAC;

Triviality loop_prefix_preserves_environment:
  E cenv /\ (!ce id vt st. E ce ==> E (FST (declare_local ce id vt st))) ==>
  (!st. E (FST (FST (^range_loop_prefix st)))) /\
  (!st. E (FST (FST (^array_loop_prefix st))))
Proof
  strip_tac >> conj_tac >> PURE_REWRITE_TAC [comp_ignore_bind_def] >> gen_tac
  >- (NTAC 3 skip_loop_prefix_action >> cut_loop_declaration >>
      rpt skip_loop_prefix_action >> simp[comp_return_def]) >>
  NTAC 2 skip_loop_prefix_action >> cut_loop_declaration >>
  rpt skip_loop_prefix_action >> simp[comp_return_def]
QED

val range_loop_setup =
  let val (start_op,next) = dest_abs (rand range_loop_prefix)
  in mk_abs (start_op, rand next) end;
val array_loop_setup = rand array_loop_prefix;
val range_body_and_tail = rand (rhs (concl range_loop_split));

Triviality loop_setup_invokes_guarded:
  (!lo hi. ^(inst [alpha |-> loop_parts_ty] contained_invokes_guarded)
    func Q (^range_loop_setup lo hi)) /\
  (!arr. ^(inst [alpha |-> loop_parts_ty] contained_invokes_guarded)
    func Q (^array_loop_setup arr))
Proof
  BETA_TAC >> conj_tac
  >- (qx_genl_tac [`lo`,`hi`] >>
      rpt (FIRST [CHANGED_TAC (loop_invokes_tac []),
        split_index_step_case, IF_CASES_TAC]) >>
      Cases_on `raw_code` >> fs[FORALL_AND_THM]) >>
  qx_gen_tac `arr` >>
  rpt (FIRST [CHANGED_TAC (loop_invokes_tac []),
    split_index_step_case, IF_CASES_TAC]) >>
  Cases_on `raw_code` >> fs[FORALL_AND_THM]
QED

val loop_tail =
  let
    val core = pairSyntax.dest_pabs range_body_and_tail
    val args = pairSyntax.strip_pair (fst core)
  in
    list_mk_abs (tl args, rand (snd core))
  end;

Triviality loop_tail_invokes_guarded:
  !exit incr cond_lbl counter.
    ^contained_unit_invokes_guarded func Q (^loop_tail exit incr cond_lbl counter)
Proof
  BETA_TAC >> qx_genl_tac [`exit`,`incr`,`cond_lbl`,`counter`] >> loop_invokes_tac []
QED

Triviality compile_loop_value_shaped:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st cenv) (compile_expr cenv ty e)
    (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st cenv) (lower_value compile_expr cenv ty e)
    (\v st. cenv_shape_mode_ok F st cenv /\ plain_operand st v) func Q
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`,
    `m` |-> `lower_value compile_expr cenv ty e`,
    `P` |-> `\st. cenv_shape_mode_ok F st cenv`,
    `R` |-> `\st. cenv_shape_mode_ok F st cenv`, `Post` |-> `\v st. plain_operand st v`]
    (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_step_frame))) >>
  impl_tac
  >- (conj_tac >-
       (ho_match_mp_tac (GEN_ALL (BETA_RULE (Q.INST [`cfn` |-> `compile_expr`]
         (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step)))) >>
        simp[]) >>
      simp[cenv_shape_ok_stable_mode]) >>
  simp[]
QED

val range_loop_setup_at_lo = rhs (concl (BETA_CONV ``^range_loop_setup (lo:operand)``));

Triviality range_loop_prefix_invokes:
  (!e. e = start_e \/ e = end_e ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st cenv) (compile_expr cenv fty e)
      (\v st. value_shape_ok st v) func Q) /\
  shape_state st /\ cenv_shape_mode_ok F st cenv /\
  ^range_loop_prefix st = (parts,out_st) /\ fn_has_code st out_st func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st out_st)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st cenv`,
    `Post` |-> `\v st. cenv_shape_mode_ok F st cenv /\ plain_operand st v`,
    `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`,
    `m` |-> `lower_value compile_expr cenv fty start_e`,
    `k` |-> `^(rand range_loop_prefix)`, `x` |-> `parts`,
    `st` |-> `st`, `next` |-> `out_st`]
    (INST_TYPE [alpha |-> ``:operand``, beta |-> loop_parts_ty] compile_bind_shaped_invoke_coverage))) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> rpt conj_tac
     >- (mp_tac (BETA_RULE (Q.INST [`ty` |-> `fty`, `e` |-> `start_e`]
           compile_loop_value_shaped)) >> simp[])
     >- (mp_tac (BETA_RULE (Q.INST [`ty` |-> `fty`, `e` |-> `start_e`]
           compile_loop_value_shaped)) >> simp[]) >>
     qx_genl_tac [`lo`,`mid`] >> strip_tac >> conj_tac
     >- (ho_match_mp_tac ci_mono_bind >> simp[ci_mono_compile_expr_sa] >>
         mp_tac (cj 1 (BETA_RULE (Q.INST [`raw_code` |-> `T`] loop_setup_invokes_guarded))) >> simp[]) >>
     strip_tac >>
     qpat_assum `!e. e = start_e \/ e = end_e ==> _` (qspec_then `end_e` mp_tac) >>
     simp_tac bool_ss [] >> strip_tac >>
     mp_tac (BETA_RULE (Q.INST [
       `raw_code` |-> `T`, `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`,
       `m` |-> `lower_value compile_expr cenv fty end_e`, `k` |-> `^range_loop_setup_at_lo`,
       `P` |-> `\st. cenv_shape_mode_ok F st cenv`, `Post` |-> `\v st. plain_operand st v`,
       `st` |-> `mid`,
       `x` |-> `FST (comp_bind (lower_value compile_expr cenv fty end_e) ^range_loop_setup_at_lo mid)`,
       `next` |-> `SND (comp_bind (lower_value compile_expr cenv fty end_e) ^range_loop_setup_at_lo mid)`]
       (INST_TYPE [alpha |-> ``:operand``, beta |-> loop_parts_ty] compile_bind_invoke_coverage))) >>
     impl_tac >-
       (asm_simp_tac bool_ss [pairTheory.PAIR] >>
        conj_tac
        >- (mp_tac (BETA_RULE (Q.INST [`cfn` |-> `compile_expr`, `ce` |-> `cenv`,
               `e` |-> `end_e`, `ty` |-> `fty`, `internal` |-> `internal`,
               `func` |-> `func`, `Q` |-> `Q`]
             (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step))) >>
            impl_tac >- (asm_simp_tac bool_ss [] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
            DISCH_THEN (ACCEPT_TAC o BETA_RULE)) >>
        mp_tac (cj 1 (BETA_RULE (Q.INST [`raw_code` |-> `T`, `func` |-> `func`, `Q` |-> `Q`]
          loop_setup_invokes_guarded))) >>
        simp_tac bool_ss [] >> disch_then (qspec_then `lo` ACCEPT_TAC)) >>
     DISCH_THEN ACCEPT_TAC) >>
  simp[]
QED

Triviality array_loop_prefix_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st cenv) (compile_expr cenv (expr_type arr_e) arr_e)
    (\v st. value_shape_ok st v) func Q /\
  shape_state st /\ cenv_shape_mode_ok F st cenv /\
  ^array_loop_prefix st = (parts,out_st) /\ fn_has_code st out_st func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st out_st)
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o BETA_RULE)) >>
  mp_tac (BETA_RULE (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st cenv`,
    `Post` |-> `\v st. value_shape_ok st v`,
    `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`, `raw_code` |-> `T`,
    `m` |-> `compile_expr cenv (expr_type arr_e) arr_e`, `k` |-> `^array_loop_setup`,
    `st` |-> `st`, `x` |-> `parts`, `next` |-> `out_st`]
    (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> loop_parts_ty] compile_bind_invoke_coverage))) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >>
      conj_tac >- (rpt strip_tac >> first_x_assum irule >> simp[]) >>
      mp_tac (cj 2 (BETA_RULE (Q.INST [`raw_code` |-> `T`, `func` |-> `func`, `Q` |-> `Q`]
        loop_setup_invokes_guarded))) >> simp_tac bool_ss []) >>
  DISCH_THEN ACCEPT_TAC
QED

val loop_ready_at_dyn = rand (concl (UNDISCH
  (Q.INST [`static` |-> `F`] (unrestricted_shape loweringShapePropsTheory.range_loop_prefix_shape))));

val scoped_loop_body_invokes = ``\E (ty : type) loop_body func Q.
  !env exit_lbl incr_lbl. E env ==>
    ^(inst [alpha |-> ``:unit``] shaped_invoke_step)
      (IS_SOME env.ce_return_pc) (\st. cenv_shape_mode_ok F st env /\ loop_ctx_shape_ok (InLoop exit_lbl incr_lbl))
      (compile_stmts env (InLoop exit_lbl incr_lbl) ty loop_body) (\u st. T) func Q``;

Triviality shaped_loop_from_prefix:
  shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st cenv) prefix ^loop_ready_at_dyn /\
  (!mid. E (FST (FST (prefix mid)))) /\
  (!parts after. prefix st = (parts,after) /\ fn_has_code st after func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st after)) /\
  ^scoped_loop_body_invokes E ty loop_body func Q /\
  shape_state st /\ cenv_shape_mode_ok F st cenv /\
  comp_bind prefix ^range_body_and_tail st = (u,next) /\ fn_has_code st next func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `prefix st` >>
  rename1 `prefix st = (parts,after)` >> PairCases_on `parts` >>
  rename1 `prefix st = ((env,exit_lbl,incr_lbl,cond_lbl,counter),after)` >>
  qpat_assum `shape_mode_step F _ _ _ prefix _`
    (mp_tac o REWRITE_RULE [shape_mode_step_def]) >>
  disch_then (qspecl_then [`st`, `(env,exit_lbl,incr_lbl,cond_lbl,counter)`,`after`] mp_tac) >>
  simp[shape_mode_extends_def] >> strip_tac >>
  `loop_ctx_shape_ok (InLoop exit_lbl incr_lbl)` by simp[loop_ctx_shape_ok_def, jump_label_ok_def] >>
  `E env` by
    (qpat_assum `prefix st = _` (fn run => qpat_assum `!mid. E (FST (FST (prefix mid)))`
      (qspec_then `st` (ACCEPT_TAC o PURE_REWRITE_RULE [run, FST])))) >>
  qpat_x_assum `!env exit_lbl incr_lbl. E env ==> _`
    (qspecl_then [`env`,`exit_lbl`,`incr_lbl`]
       (fn th => qpat_assum `E env` (STRIP_ASSUME_TAC o MP th))) >>
  qpat_x_assum `comp_bind prefix _ st = _` mp_tac >>
  simp_tac bool_ss [comp_bind_def] >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, FST, SND] >> strip_tac >>
  Cases_on `compile_stmts env (InLoop exit_lbl incr_lbl) ty loop_body after` >>
  rename1 `compile_stmts _ _ _ _ after = (res,after_body)` >>
  qpat_assum `shape_mode_step _ _ _ _ (compile_stmts _ _ _ _) _`
    (mp_tac o REWRITE_RULE [shape_mode_step_def]) >>
  disch_then (qspecl_then [`after`,`res`,`after_body`] mp_tac) >>
  simp[shape_mode_extends_def] >> strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ after = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [comp_ignore_bind_def] >>
  PURE_ONCE_REWRITE_TAC [comp_bind_def] >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, FST, SND] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`, `func` |-> `func`, `Q` |-> `Q`]
    loop_tail_invokes_guarded)) >>
  disch_then (qspecl_then [`exit_lbl`,`incr_lbl`,`cond_lbl`,`counter`,`after_body`] mp_tac) >>
  asm_simp_tac bool_ss [ci_mono_def, SND] >> strip_tac >>
  `cs_extends after next` by metis_tac[cs_extends_trans] >>
  `fn_has_code st after func /\ fn_has_code after after_body func` by
    metis_tac[fn_has_code_split] >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st after)` by
    (qpat_assum `!parts after'. _ ==> EVERY _ (added_insts st after')`
       (qspecl_then [`(env,exit_lbl,incr_lbl,cond_lbl,counter)`,`after`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  `EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts after after_body)` by
    (qpat_assum `!st x next. _ ==> EVERY _ (added_insts st next)`
       (qspecl_then [`after`,`res`,`after_body`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  mp_tac (Q.INST [`a` |-> `st`,`b` |-> `after`,`c` |-> `next`] added_insts_append) >>
  asm_simp_tac bool_ss [] >> disch_then SUBST1_TAC >>
  mp_tac (Q.INST [`a` |-> `after`,`b` |-> `after_body`,`c` |-> `next`] added_insts_append) >>
  asm_simp_tac bool_ss [] >> disch_then SUBST1_TAC >>
  asm_simp_tac bool_ss [EVERY_APPEND]
QED

Theorem compile_for_stmt_shaped_invokes:
  E cenv /\ (!ce id vt st. E ce ==> E (FST (declare_local ce id vt st))) /\
  ^scoped_loop_body_invokes E ty loop_body func Q /\
  (case iter of
     Range start_e end_e =>
       (!e. e = start_e \/ e = end_e ==>
         ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) (IS_SOME cenv.ce_return_pc)
           (\st. cenv_shape_mode_ok F st cenv) (compile_expr cenv fty e)
           (\v st. value_shape_ok st v) func Q)
   | Array arr_e =>
       ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) (IS_SOME cenv.ce_return_pc)
         (\st. cenv_shape_mode_ok F st cenv) (compile_expr cenv (expr_type arr_e) arr_e)
         (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME cenv.ce_return_pc)
    (\st. cenv_shape_mode_ok F st cenv /\ loop_ctx_shape_ok lc)
    (compile_stmt cenv lc ty (For id fty iter bound loop_body)) (\u st. T) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt gen_tac >> strip_tac >>
  namedCases_on `iter` ["arr_e","start_e end_e"] >>
  FULL_SIMP_TAC bool_ss [vyperASTTheory.iterator_case_def]
  >- (mp_tac (BETA_RULE (Q.INST [
        `prefix` |-> `^array_loop_prefix`, `u` |-> `x`,
        `internal` |-> `IS_SOME cenv.ce_return_pc`] shaped_loop_from_prefix)) >>
      impl_tac >-
        (asm_simp_tac bool_ss [GSYM (Q.INST [`lctx` |-> `lc`] array_loop_split)] >> rpt conj_tac
         >- (mp_tac (Q.INST [`static` |-> `F`, `internal` |-> `IS_SOME cenv.ce_return_pc`]
                (unrestricted_shape loweringShapePropsTheory.array_loop_prefix_shape)) >>
             simp[expr_shape_root_mode_dynamic, dynamic_raw_expr_shape])
         >- (mp_tac loop_prefix_preserves_environment >> asm_simp_tac bool_ss [])
         >- (qx_genl_tac [`parts`,`after`] >> strip_tac >>
             mp_tac (BETA_RULE (Q.INST [`out_st` |-> `after`,
               `internal` |-> `IS_SOME cenv.ce_return_pc`] array_loop_prefix_invokes)) >>
             asm_simp_tac bool_ss [] >>
             rpt strip_tac >> first_x_assum irule >> simp[])
         >- (qx_genl_tac [`env`,`exit_lbl`,`incr_lbl`] >> strip_tac >>
             qpat_assum `!env exit incr. E env ==> _`
               (qspecl_then [`env`,`exit_lbl`,`incr_lbl`]
                 (fn th => qpat_assum `E env` (ACCEPT_TAC o CONJUNCT2 o MP th)))) >>
         qpat_assum `compile_stmt cenv lc ty (For _ _ _ _ _) st = _`
           (ACCEPT_TAC o BETA_RULE o REWRITE_RULE [array_loop_split])) >>
      DISCH_THEN ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [
    `prefix` |-> `^range_loop_prefix`, `u` |-> `x`,
    `internal` |-> `IS_SOME cenv.ce_return_pc`] shaped_loop_from_prefix)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [GSYM (Q.INST [`lctx` |-> `lc`] range_loop_split)] >> rpt conj_tac
     >- (mp_tac (Q.INST [`static` |-> `F`, `internal` |-> `IS_SOME cenv.ce_return_pc`]
            (unrestricted_shape loweringShapePropsTheory.range_loop_prefix_shape)) >>
         simp[expr_shape_root_mode_dynamic, dynamic_raw_expr_shape])
     >- (mp_tac loop_prefix_preserves_environment >> asm_simp_tac bool_ss [])
     >- (qx_genl_tac [`parts`,`after`] >> strip_tac >>
         mp_tac (BETA_RULE (Q.INST [`out_st` |-> `after`,
           `internal` |-> `IS_SOME cenv.ce_return_pc`] range_loop_prefix_invokes)) >>
         asm_simp_tac bool_ss [] >>
         impl_tac >- FIRST_ASSUM ACCEPT_TAC >> DISCH_THEN ACCEPT_TAC)
     >- (qx_genl_tac [`env`,`exit_lbl`,`incr_lbl`] >> strip_tac >>
         qpat_assum `!env exit incr. E env ==> _`
           (qspecl_then [`env`,`exit_lbl`,`incr_lbl`]
             (fn th => qpat_assum `E env` (ACCEPT_TAC o CONJUNCT2 o MP th)))) >>
     qpat_assum `compile_stmt cenv lc ty (For _ _ _ _ _) st = _`
       (ACCEPT_TAC o BETA_RULE o REWRITE_RULE [range_loop_split])) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality shaped_invoke_in_frame:
  ^shaped_invoke_step internal (\st. cenv_shape_mode_ok F st ce) m Post func Q /\
  shape_mode_stable F R /\
  (!st. R st ==> cenv_shape_mode_ok F st ce) ==>
  ^shaped_invoke_step internal R m (\v st. R st /\ Post v st) func Q
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `R` |-> `R`, `internal` |-> `internal`, `m` |-> `m`,
    `Post` |-> `Post`, `func` |-> `func`, `Q` |-> `Q`] shaped_invoke_step_frame)) >>
  impl_tac >- simp[] >>
  strip_tac >> conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      first_assum (irule_at Any) >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

fun fold_invoke_frame name =
  qpat_assum ([QUOTE "Abbrev ("] @ name @ [QUOTE " = _)"])
    (fn th =>
      let val eqn = PURE_REWRITE_RULE [markerTheory.Abbrev_def] th
          val state = genvar ``:compile_state``
          val def = BETA_RULE (AP_THM eqn state)
      in PURE_REWRITE_TAC [GSYM (GEN state def)] end);

fun plain_invoke_frame_tac ops =
  mp_tac (Q.SPEC ops (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
    loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >> simp[];

fun collection_element_store_tac () =
  qabbrev_tac `BeforeAdd = \st. P st /\ value_shape_ok st vv` >>
  `shape_mode_stable F BeforeAdd` by simp[Abbr `BeforeAdd`,
    loweringShapeRulesTheory.shape_stable_conj_mode, value_shape_ok_stable_mode] >>
  fold_invoke_frame `BeforeAdd` >>
  invoke_shape_bind `\dst st. BeforeAdd st /\ plain_operand st dst` `dst`
    (invoke_shape_with_no_invokes
      (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.shape_step_emit_op_plain_mode) >>
       qexists_tac `BeforeAdd` >>
       simp[Abbr `BeforeAdd`, Abbr `P`, lowered_inst_mode_ok_def,
         mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
         unitShapeDefsTheory.label_positions_ok_def, inst_jump_labels_ok_def,
         unitShapeDefsTheory.is_read0_opcode_def, is_terminator_def, is_param_opcode_def,
         plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
       Cases_on `buf` >> fs[stackPlanTypesTheory.is_label_operand_def])
      (simp[fixed_emit_no_invoke])) >>
  qabbrev_tac `BeforeUnwrap = \st. P st /\ plain_operand st dst` >>
  `shape_mode_stable F BeforeUnwrap` by
    (simp[Abbr `BeforeUnwrap`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >> simp[] >>
     plain_invoke_frame_tac `[dst]`) >>
  invoke_shape_bind `\v st. BeforeUnwrap st /\ plain_operand st v` `src`
    (invoke_shape_with_no_invokes
      (`shape_mode_step F internal compiler_label
          (\st. BeforeUnwrap st /\ (cenv_shape_mode_ok F st ce /\ value_shape_ok st vv))
          (unwrap_value ce vv) (\v st. BeforeUnwrap st /\ plain_operand st v)` by
          (ho_match_mp_tac loweringShapeRulesTheory.shape_step_frame_mode >>
           simp[unwrap_value_shape_mode]) >>
       irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       first_assum (irule_at Any) >> simp[Abbr `BeforeUnwrap`, Abbr `BeforeAdd`, Abbr `P`])
      (BETA_TAC >> simp[ci_mono_unwrap_value, staging_steps_no_invoke,
        no_invoke_steps_imply_contained])) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  invoke_shape_bind `\u st. P st` `unused`
    (invoke_shape_with_no_invokes
      (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       irule_at Any loweringShapeRulesTheory.shape_step_frame_mode >>
       qexistsl_tac [`P`, `\u:unit st. T`,
         `\st. plain_operand st dst /\ plain_operand st src`, `compiler_label`] >>
       simp[compile_store_memory_shape_mode, Abbr `BeforeUnwrap`])
      (BETA_TAC >> simp[ci_mono_compile_store_memory, staging_steps_no_invoke,
        no_invoke_steps_imply_contained]));

Triviality compile_struct_fields_shaped_invokes:
  (!name e. MEM (name,e) fields ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e)
      (\v st. value_shape_ok st v) func Q) ==>
  !offset. ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st buf)
    (compile_struct_lit cfn ce ty fields buf offset) (\v st. plain_operand st buf) func Q
Proof
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ plain_operand st buf` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[buf]`) >>
  BETA_TAC >> Induct_on `fields`
  >- (simp[compile_struct_lit_def] >>
      rpt gen_tac >> conj_tac
      >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, Abbr `P`] >>
      simp[comp_return_def, added_insts_empty]) >>
  PairCases >> simp[compile_struct_lit_def, LET_THM] >> strip_tac >> gen_tac >>
  rename1 `cfn ce (expr_type field_expr) field_expr` >>
  invoke_shape_bind `\vv st. P st /\ value_shape_ok st vv` `vv`
    (ho_match_mp_tac (BETA_RULE shaped_invoke_in_frame) >>
     asm_simp_tac bool_ss [] >> simp[Abbr `P`]) >>
  collection_element_store_tac () >>
  PURE_REWRITE_TAC [ETA_AX] >>
  qpat_assum `_ ==> !offset. shape_mode_step _ _ _ P _ _ /\ _` mp_tac >>
  impl_tac >- (qx_genl_tac [`name`,`e`] >> strip_tac >>
    qpat_assum `!name e. (_ \/ MEM (name,e) fields) ==> _`
      (qspecl_then [`name`,`e`] mp_tac) >> simp[]) >>
  disch_then (irule o BETA_RULE)
QED

Theorem compile_struct_literal_shaped_invokes:
  (!name e. MEM (name,e) fields ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e)
      (\v st. value_shape_ok st v) func Q) /\
  shape_state st /\ cenv_shape_mode_ok F st ce /\
  compile_expr_body cfn bfn tfn ce ty (StructLit ann struct_name fields) st = (v,out) /\
  fn_has_code st out func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st out)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_expr_body_def, expr_type_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `compile_alloc_buffer alloc_n st` >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  strip_tac >> gvs[] >>
  rename1 `compile_alloc_buffer alloc_n st = (tmp,mid)` >>
  rename1 `compile_struct_lit cfn ce (StructT struct_name) fields tmp.buf_operand 0 mid = (operand,out)` >>
  `shape_state mid /\ cenv_shape_mode_ok F mid ce /\ plain_operand mid tmp.buf_operand` by
    (mp_tac (BETA_RULE (Q.INST [`VP` |-> `K T`, `internal` |-> `internal`,
       `nbytes` |-> `alloc_n`, `R` |-> `\st. cenv_shape_mode_ok F st ce`,
       `static` |-> `F`] compile_alloc_buffer_shape_framed_mode)) >>
     simp[cenv_shape_ok_stable_mode, shape_mode_step_def] >>
     disch_then (qspecl_then [`st`,`tmp`,`mid`] mp_tac) >> simp[]) >>
  `cs_extends st mid /\ EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st mid)` by
    (mp_tac (Q.SPECL [`alloc_n`,`st`] (cj 4 fixed_emit_no_invoke)) >>
     simp[ci_mono_def]) >>
  mp_tac (BETA_RULE (Q.INST [`buf` |-> `tmp.buf_operand`,
    `ty` |-> `StructT struct_name`] compile_struct_fields_shaped_invokes)) >>
  impl_tac >- (BETA_TAC >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspec_then `0:num` strip_assume_tac) >>
  `cs_extends mid out` by
    (qpat_assum `shape_mode_step F internal _ _ (compile_struct_lit _ _ _ _ _ _) _` mp_tac >>
     PURE_REWRITE_TAC [shape_mode_step_def] >>
     disch_then (qspecl_then [`mid`,`operand`,`out`] mp_tac) >>
     simp[shape_mode_extends_def]) >>
  `fn_has_code mid out func` by metis_tac[fn_has_code_split] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  simp[EVERY_APPEND] >>
  qpat_assum `!st x next. _ ==> EVERY _ (added_insts st next)`
    (qspecl_then [`mid`,`operand`,`out`] mp_tac) >>
  simp[]
QED

Theorem compile_small_stmt_shaped_invokes:
  (stmt = Pass \/ stmt = Break \/ stmt = Continue \/
   stmt = Raise RaiseBare \/ stmt = Raise RaiseUnreachable) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty stmt) (\u st. T) func Q
Proof
  BETA_TAC >>
  `!e. supported_expr_exists (\e:expr. T) e` by
    (gen_tac >> irule supported_expr_exists_root >> simp[]) >>
  strip_tac >> (conj_tac
  >- gvs[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`, `R` |-> `\e:expr. T`,
    `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`]
    contained_assert_raise_small_guarded)) >>
  simp[] >> strip_tac >>
  gvs[compile_stmt_def, comp_return_def, added_insts_empty] >>
  mp_tac (Q.SPECL [`INVALID`,`[]`,`[]`,`st`] (cj 3 fixed_emit_no_invoke)) >> simp[] >>
  metis_tac[SND])
QED

Theorem compile_raise_reason_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step)
      (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce (expr_type e) e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Raise (RaiseReason e))) (\u st. T) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp[LET_THM] >>
  rpt gen_tac >> strip_tac >>
  `!v st. ci_mono st (SND (compile_revert_with_reason ce v (expr_type e)
                  (type_memory_bytes ce (expr_type e)) st)) /\
      EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts st (SND (compile_revert_with_reason ce v (expr_type e)
                  (type_memory_bytes ce (expr_type e)) st)))` by
    (mp_tac (BETA_RULE (Q.INST [`raw_code` |-> `T`]
       (INST_TYPE [alpha |-> ``:type``] (cj 7 (BETA_RULE statement_fixed_steps_invokes_guarded))))) >>
     simp[] >> metis_tac[]) >>
  Cases_on `?max_len bytes. e = Literal (BaseT (StringT max_len)) (StringL bytes)`
  >- (gvs[compile_reason_message_def, expr_type_def] >>
      qpat_assum `comp_bind _ _ st = _`
        (fn th => mp_tac (AP_TERM ``SND : unit # compile_state -> compile_state`` th)) >>
      simp_tac bool_ss [SND] >> disch_then (SUBST1_TAC o SYM) >>
      qmatch_goalsub_abbrev_tac `SND (lower st)` >>
      `ci_mono st (SND (lower st)) /\
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (lower st)))` by
        (simp_tac bool_ss [Abbr `lower`] >>
         invoke_free_steps_tac [bytelike_literal_no_invoke, added_insts_return_every] >>
         first_assum (qspecl_then [`v`, `s`] ACCEPT_TAC)) >>
      fs[]) >>
  `compile_reason_message ce e = compile_expr ce (expr_type e) e` by
    (Cases_on `e` >> simp[compile_reason_message_def] >>
     rename1 `compile_reason_message ce (Literal lt lit)` >>
     Cases_on `lt` >> gvs[compile_reason_message_def] >>
     rename1 `compile_reason_message ce (Literal (BaseT bt) lit)` >>
     Cases_on `bt` >> Cases_on `lit` >> gvs[compile_reason_message_def]) >>
  gvs[] >>
  irule (BETA_RULE (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:unit``]
    compile_bind_shaped_invoke_coverage)) >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`\st. cenv_shape_mode_ok F st ce`, `\v st. value_shape_ok st v`, `func`,
    `IS_SOME ce.ce_return_pc`,
    `\msg. compile_revert_with_reason ce msg (expr_type e) (type_memory_bytes ce (expr_type e))`,
    `compile_expr ce (expr_type e) e`, `()`] >>
  simp[]
QED

Theorem compile_plain_assert_shaped_invokes:
  (reason = AssertBare \/ reason = AssertUnreachable) /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step)
    (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce (BaseT BoolT) e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Assert e reason)) (\u st. T) func Q
Proof
  BETA_TAC >> strip_tac >>
  (conj_tac
   >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
   rpt gen_tac >> strip_tac >>
   qpat_x_assum `compile_stmt ce lc ty (Assert e _) st = _` mp_tac >>
   simp[Once compile_stmt_def] >>
   disch_then (fn eq =>
     let val (bind, tail) = dest_comb (rator (lhs (concl eq)))
         val carry = BETA_RULE (Q.INST [
           `P` |-> `\st. cenv_shape_mode_ok F st ce`, `Post` |-> `\v st. plain_operand st v`,
           `m` |-> `^(rand bind)`, `k` |-> `^tail`, `internal` |-> `IS_SOME ce.ce_return_pc`,
           `raw_code` |-> `T`, `func` |-> `func`, `st` |-> `st`, `next` |-> `next`, `x` |-> `()`]
           (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] compile_bind_invoke_coverage))
     in assume_tac eq >> match_mp_tac carry end) >>
   rule_assum_tac BETA_RULE >> asm_simp_tac bool_ss [] >>
   conj_tac
   >- (mp_tac (BETA_RULE (Q.INST [`cfn` |-> `compile_expr`, `ce` |-> `ce`,
         `ty` |-> `BaseT BoolT`, `e` |-> `e`, `func` |-> `func`, `Q` |-> `Q`,
         `internal` |-> `IS_SOME ce.ce_return_pc`]
         (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step))) >>
       simp[]) >>
   simp[compile_empty_revert_def] >> invoke_free_steps_tac [])
QED

Triviality shaped_invoke_keep_env:
  ^shaped_invoke_step internal (\st. cenv_shape_mode_ok F st ce) m Post func Q ==>
  ^shaped_invoke_step internal (\st. cenv_shape_mode_ok F st ce) m
    (\v st. cenv_shape_mode_ok F st ce) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac >- (
    PURE_REWRITE_TAC [shape_mode_step_def] >>
    qx_genl_tac [`start`,`v`,`target_st`] >> BETA_TAC >> strip_tac >>
    qpat_x_assum `shape_mode_step _ _ _ _ m _`
      (mp_tac o BETA_RULE o PURE_REWRITE_RULE [shape_mode_step_def]) >>
    disch_then (qspecl_then [`start`,`v`,`target_st`] mp_tac) >>
    asm_simp_tac bool_ss [] >> strip_tac >>
    asm_rewrite_tac [] >>
    mp_tac (Q.SPEC `ce` (Q.INST [`VP` |-> `K T`, `static` |-> `F`] cenv_shape_ok_stable_mode)) >>
    simp[shape_mode_stable_def] >>
    disch_then (qspecl_then [`internal`,`compiler_label`,`start`,`target_st`] mp_tac) >>
    simp[]) >>
  first_assum ACCEPT_TAC
QED

Triviality shaped_invoke_bind_env_coverage:
  shape_state st /\ cenv_shape_mode_ok F st ce /\
  ^shaped_invoke_step internal (\st. cenv_shape_mode_ok F st ce) m Post func Q /\
  (!v mid. shape_state mid /\ cenv_shape_mode_ok F mid ce ==>
    ci_mono mid (SND (k v mid)) /\
    (fn_has_code mid (SND (k v mid)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
       (added_insts mid (SND (k v mid))))) /\
  comp_bind m k st = (x,next) /\ fn_has_code st next func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> strip_tac >> rule_assum_tac BETA_RULE >>
  `^shaped_invoke_step internal (\st. cenv_shape_mode_ok F st ce) m
     (\v st. cenv_shape_mode_ok F st ce) func Q` by
    (BETA_TAC >> match_mp_tac (BETA_RULE shaped_invoke_keep_env) >>
     BETA_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  match_mp_tac (BETA_RULE (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `Post` |-> `\v st. cenv_shape_mode_ok F st ce`,
    `func` |-> `func`, `internal` |-> `internal`, `k` |-> `k`,
    `m` |-> `m`, `x` |-> `x`]
    compile_bind_shaped_invoke_coverage)) >>
  asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC
QED

fun take_invoke_env_cut ce post x next eq =
  let
    val (bind, st) = dest_comb (lhs (concl eq))
    val (partial, tail) = dest_comb bind
    val action = rand partial
    val output = type_of (fst (pairSyntax.dest_pair (rhs (concl eq))))
    val carry = BETA_RULE (Q.INST [
      `ce` |-> ce, `st` |-> `^st`, `m` |-> `^action`, `k` |-> `^tail`,
      `Post` |-> post, `x` |-> x, `next` |-> next]
      (INST_TYPE [alpha |-> #1 (pairSyntax.dest_prod
        (#2 (dom_rng (type_of action)))), beta |-> output]
        shaped_invoke_bind_env_coverage))
  in
    assume_tac eq >> match_mp_tac carry
  end;

Triviality lower_mapping_key_invoke_coverage:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e)
    (\v st. value_shape_ok st v) func Q ==>
  !st result next. shape_state st /\ cenv_shape_mode_ok F st ce /\
    lower_mapping_key cfn ce kt e st = (result,next) /\ fn_has_code st next func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> strip_tac >>
  `^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (lower_value cfn ce (expr_type e) e)
    (\v st. plain_operand st v) func Q` by
    (BETA_TAC >> match_mp_tac (BETA_RULE (Q.INST [`cfn` |-> `cfn`, `ce` |-> `ce`,
      `ty` |-> `expr_type e`, `e` |-> `e`]
       (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step))) >>
     simp[]) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `lower_mapping_key _ _ _ _ _ = _` mp_tac >>
  Cases_on `is_bytestring_type kt` >> simp[lower_mapping_key_def]
  >- (Cases_on `bytestring_literal_hash e` >> simp[comp_return_def, added_insts_empty] >>
      disch_then (take_invoke_env_cut `ce` `\v st. plain_operand st v` `result` `next`) >>
      asm_simp_tac bool_ss [] >>
      simp[BETA_RULE subscript_steps_no_invoke]) >>
  strip_tac >>
  qpat_assum `!st v next. _ /\ lower_value _ _ _ _ st = _ /\ _ ==> _`
    (qspecl_then [`st`,`result`,`next`] mp_tac) >>
  asm_simp_tac bool_ss []
QED

Triviality compile_bind_guarded_invoke_tail:
  (ci_mono st (SND (m st)) /\
    (fn_has_code st (SND (m st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (m st))))) /\
  (!v mid. ci_mono mid (SND (k v mid)) /\
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts mid (SND (k v mid)))) ==>
  ci_mono st (SND (comp_bind m k st)) /\
  (fn_has_code st (SND (comp_bind m k st)) func ==>
   EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
     (added_insts st (SND (comp_bind m k st))))
Proof
  Cases_on `m st` >> rename1 `m st = (v,mid)` >>
  simp[comp_bind_def] >> strip_tac >>
  qpat_x_assum `!v mid. ci_mono _ _ /\ _` (qspecl_then [`v`,`mid`] strip_assume_tac) >>
  conj_tac >- metis_tac[ci_mono_trans] >>
  strip_tac >>
  `cs_extends st mid /\ cs_extends mid (SND (k v mid))` by fs[ci_mono_def] >>
  `fn_has_code st mid func` by metis_tac[fn_has_code_split] >>
  drule_all_then SUBST1_TAC added_insts_append >> simp[]
QED

Triviality lower_mapping_key_invoke_step:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e)
    (\v st. value_shape_ok st v) func Q /\
  shape_state st /\ cenv_shape_mode_ok F st ce ==>
  ci_mono st (SND (lower_mapping_key cfn ce kt e st)) /\
  (fn_has_code st (SND (lower_mapping_key cfn ce kt e st)) func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
      (added_insts st (SND (lower_mapping_key cfn ce kt e st))))
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (drule ci_mono_lower_value_cfn >> strip_tac >>
      rw[lower_mapping_key_def, ci_mono_comp_return] >>
      Cases_on `bytestring_literal_hash e` >>
      simp[ci_mono_comp_return] >>
      irule ci_mono_bind >> simp[ci_mono_compile_bytestring_hash]) >>
  strip_tac >> Cases_on `lower_mapping_key cfn ce kt e st` >> fs[] >>
  mp_tac (BETA_RULE (Q.INST [`kt` |-> `kt`, `cfn` |-> `cfn`, `ce` |-> `ce`,
    `internal` |-> `internal`, `e` |-> `e`, `func` |-> `func`, `Q` |-> `Q`]
    lower_mapping_key_invoke_coverage)) >>
  rule_assum_tac BETA_RULE >> asm_simp_tac bool_ss [] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`st`,`q`,`r`] mp_tac) >> simp[]
QED

val target_reference_ty = ``:(operand # data_location option # place_ty option) #
  (operand # operand # data_location) list``;
val target_reference_post = ``\(r:(operand # data_location option # place_ty option) # (operand # operand # data_location) list) st. plain_operand st (FST (FST r)) /\
  EVERY (plain_operand st) (FLAT (MAP (\(base,idx,_). [base;idx]) (SND r)))``;

Theorem compile_target_reference_shaped_invokes:
  (!env t child. ~supported_expr_exists (expr_shape_root_mode F) child ==>
    shape_mode_step F internal compiler_label (\st. cenv_shape_mode_ok F st env)
      (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!env t child st. ci_mono st (SND (cfn env t child st))) ==>
  (!e ty. ~supported_expr_exists R e ==>
    ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (cfn ce ty e) (\v st. value_shape_ok st v) func Q) ==>
  !target.
    ~supported_target_exists (expr_shape_root_mode F) target /\
    ~supported_target_exists R target ==>
    ^(inst [alpha |-> target_reference_ty] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (compile_target_reference cfn ce target)
      (^target_reference_post) func Q
Proof
  BETA_TAC >> strip_tac >> strip_tac >>
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  rpt conj_tac >> BETA_TAC >> rpt gen_tac >>
  simp_tac bool_ss [supported_expr_exists_def, DE_MORGAN_THM, FORALL_AND_THM]
  >- (conj_tac >- simp[compile_target_reference_cfn_shape_mode, supported_expr_exists_def] >>
      simp[compile_target_reference_def] >> rpt CASE_TAC >> simp[comp_return_def, added_insts_empty])
  >- (conj_tac >- simp[compile_target_reference_cfn_shape_mode, supported_expr_exists_def] >>
      simp[compile_target_reference_def, LET_THM] >> rpt CASE_TAC >> simp[comp_return_def, added_insts_empty])
  >- (rpt (disch_then STRIP_ASSUME_TAC) >>
      conj_tac >- simp[compile_target_reference_cfn_shape_mode, supported_expr_exists_def] >>
      rpt gen_tac >> BETA_TAC >> strip_tac >>
      qpat_x_assum `compile_target_reference cfn ce (SubscriptTarget _ _) _ = _` mp_tac >>
      PURE_ONCE_REWRITE_TAC [compile_target_reference_def] >>
      disch_then (take_invoke_env_cut `ce` `^target_reference_post` `x` `next`) >>
      asm_simp_tac bool_ss [] >>
      conj_tac >- (qpat_assum `_ ==> shape_mode_step _ _ _ _ (compile_target_reference _ _ _) _ /\ _` mp_tac >>
        asm_simp_tac bool_ss []) >>
      `!arr idx dynamic count scale size signed loc.
        ^(inst [alpha |-> ``:operand``] raw_contained_invokes) func Q
          (compile_array_subscript arr idx dynamic count scale size signed
            (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc))` by
        (rpt gen_tac >> BETA_TAC >>
         match_mp_tac (contained_guard `T` (full_beta
           contained_array_subscript_invokes_guarded)) >>
         simp[BETA_RULE subscript_steps_no_invoke]) >>
      pop_assum (assume_tac o full_beta) >>
      qx_genl_tac [`parts`,`mid`] >> strip_tac >> PairCases_on `parts` >>
      simp[LET_THM] >>
      Cases_on `parts2` >> simp[] >>
      TRY (Cases_on `x'` >> simp[]) >>
      TRY (Cases_on `t` >> simp[]) >>
      TRY (Cases_on `a` >> simp[]) >>
      `^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
        (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e)
        (\v st. value_shape_ok st v) func Q` by (BETA_TAC >> first_x_assum irule >> simp[]) >>
      `^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
        (\st. cenv_shape_mode_ok F st ce) (lower_value cfn ce (expr_type e) e)
        (\v st. plain_operand st v) func Q` by
        (BETA_TAC >> match_mp_tac (BETA_RULE (Q.INST [`cfn` |-> `cfn`,
          `ty` |-> `expr_type e`, `e` |-> `e`]
         (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``] lower_value_shaped_invoke_step))) >>
         pop_assum (ACCEPT_TAC o BETA_RULE)) >>
      pop_assum (strip_assume_tac o BETA_RULE) >>
      rpt (FIRST [
        CHANGED_TAC (simp[BETA_RULE subscript_steps_no_invoke, added_insts_return_every]),
        ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >> conj_tac,
        CHANGED_TAC (simp[ci_mono_lower_value_cfn]),
        match_mp_tac (BETA_RULE (Q.INST [`internal` |-> `internal`] lower_mapping_key_invoke_step)) >>
          rule_assum_tac BETA_RULE >> asm_simp_tac bool_ss [],
        gen_tac]) >>
      TRY (Cases_on `lower_value cfn ce (expr_type e) e mid` >>
        qpat_assum `!st v stop. _ /\ _ /\ lower_value _ _ _ _ st = _ /\ _ ==> _`
          (qspecl_then [`mid`,`q`,`r`] mp_tac) >> simp[] >> NO_TAC) >>
      invoke_free_steps_tac [BETA_RULE subscript_steps_no_invoke]) >>
  rpt (disch_then STRIP_ASSUME_TAC) >>
  conj_tac >- simp[compile_target_reference_cfn_shape_mode, supported_expr_exists_def] >>
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  qpat_x_assum `compile_target_reference cfn ce (AttributeTarget _ _) _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [compile_target_reference_def] >>
  disch_then (take_invoke_env_cut `ce` `^target_reference_post` `x` `next`) >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- (qpat_assum `_ ==> shape_mode_step _ _ _ _ (compile_target_reference _ _ _) _ /\ _` mp_tac >>
        asm_simp_tac bool_ss []) >>
  qx_genl_tac [`parts`,`mid`] >> strip_tac >> PairCases_on `parts` >>
  simp[LET_THM] >>
  ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >>
  simp[fixed_emit_no_invoke, added_insts_return_every]
QED

Theorem compile_pop_invoke_coverage:
  ^(inst [alpha |-> target_reference_ty] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_target_reference cfn ce target)
    (^target_reference_post) func Q ==>
  !st vv next. shape_state st /\ cenv_shape_mode_ok F st ce /\
    compile_expr_body cfn bfn tfn ce ty (Pop ann target) st = (vv,next) /\
    fn_has_code st next func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [Once compile_expr_body_def, expr_type_def, LET_THM,
    compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
  Cases_on `compile_target_reference cfn ce target st` >>
  rename1 `compile_target_reference cfn ce target st = (parts,mid)` >>
  PairCases_on `parts` >> simp[] >>
  pairarg_tac >> simp[] >> strip_tac >>
  `cs_extends st mid` by
    (qpat_assum `shape_mode_step _ _ _ _ _ _`
       (mp_tac o BETA_RULE o PURE_REWRITE_RULE [shape_mode_step_def]) >>
     disch_then (qspecl_then [`st`,`((parts0,parts1,parts2),parts3)`,`mid`] mp_tac) >>
     simp[shape_mode_extends_def]) >>
  `ci_mono mid next /\ EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts mid next)` by
    (qpat_assum `compile_dynarray_pop _ _ _ _ _ _ mid = _` (fn eq =>
       let val (_, args) = strip_comb (lhs (concl eq))
           val fact = Q.INST [`arr` |-> `^(List.nth(args, 0))`, `ws` |-> `^(List.nth(args, 1))`,
             `sz` |-> `^(List.nth(args, 2))`, `ctor` |-> `^(List.nth(args, 3))`,
             `imm` |-> `^(List.nth(args, 4))`, `loc` |-> `^(List.nth(args, 5))`]
             dynarray_pop_no_invoke
       in qspec_then `mid` mp_tac (BETA_RULE fact) end) >> simp[]) >>
  `cs_extends mid next` by fs[ci_mono_def] >>
  `fn_has_code st mid func` by metis_tac[fn_has_code_split] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  simp[EVERY_APPEND] >>
  qpat_assum `!st v stop. _ /\ _ /\ compile_target_reference _ _ _ st = _ /\ _ ==> _`
    (qspecl_then [`st`,`((parts0,parts1,parts2),parts3)`,`mid`] mp_tac) >> simp[]
QED

Triviality compile_snapshot_shaped_invokes:
  shape_mode_stable F R /\ (!st. R st ==> cenv_shape_mode_ok F st ce) ==>
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. R st /\ value_shape_ok st vv) (compile_snapshot_vv ce copy vv)
    (\v st. R st /\ value_shape_ok st v) func Q
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (irule compile_snapshot_vv_shape_framed_mode >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`ce`,`copy`,`vv`,`st`] (cj 2 materialization_no_invoke)) >>
  simp[]
QED

Triviality ext_call_args_cons_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type h) h)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value list``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_ext_call_args cfn ce kws tys es)
    (\vs st. cenv_shape_mode_ok F st ce) func Q ==>
  ^(inst [alpha |-> ``:vyper_value list``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_ext_call_args cfn ce kws (head_ty::tys) (h::es))
    (\vs st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_ext_call_args_def] >>
  invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `vv`
    (ho_match_mp_tac (BETA_RULE shaped_invoke_in_frame) >>
     BETA_TAC >> simp[cenv_shape_ok_stable_mode] >> first_assum ACCEPT_TAC) >>
  `!st. value_shape_ok st (ext_call_arg_value head_ty vv) = value_shape_ok st vv` by
    (Cases_on `vv` >> simp[ext_call_arg_value_def, value_shape_ok_def]) >>
  invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce` `saved_vv`
    (match_mp_tac (full_beta (Q.INST [
       `P` |-> `\st. cenv_shape_mode_ok F st ce /\ value_shape_ok st (ext_call_arg_value head_ty vv)`,
       `Post` |-> `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v`,
       `P'` |-> `\st. cenv_shape_mode_ok F st ce /\ value_shape_ok st vv`,
       `Post'` |-> `\v st. cenv_shape_mode_ok F st ce`]
       (INST_TYPE [alpha |-> ``:vyper_value``] shaped_invoke_step_conseq))) >>
     simp[] >>
     mp_tac (full_beta (Q.INST [`R` |-> `\st. cenv_shape_mode_ok F st ce`,
       `ce` |-> `ce`, `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`,
       `vv` |-> `ext_call_arg_value head_ty vv`, `copy` |-> `exprs_can_mutate ce (es ++ kws)`]
       compile_snapshot_shaped_invokes)) >>
     simp[cenv_shape_ok_stable_mode]) >>
  invoke_shape_bind `\vs st. cenv_shape_mode_ok F st ce` `saved_tail`
    (first_assum (ACCEPT_TAC o full_beta)) >>
  simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty]
QED

Theorem compile_ext_call_args_shaped_invokes:
  !es tys.
    (!e. MEM e es ==>
      ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
        (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type e) e)
        (\v st. value_shape_ok st v) func Q) ==>
    ^(inst [alpha |-> ``:vyper_value list``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (compile_ext_call_args cfn ce kws tys es)
      (\vs st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Induct
  >- (Cases >> simp[compile_ext_call_args_def, shape_mode_step_def,
          comp_return_def, shape_extends_refl_mode, added_insts_empty]) >>
  gen_tac >> Cases
  >- simp[compile_ext_call_args_def, shape_mode_step_def, comp_return_def,
          shape_extends_refl_mode, added_insts_empty] >>
  simp_tac bool_ss [MEM] >> disch_tac >>
  match_mp_tac (full_beta ext_call_args_cons_shaped_invokes) >>
  conj_tac >- metis_tac[] >>
  first_x_assum irule >> metis_tac[]
QED

Triviality raw_direct_expr_cuts:
  ^index_direct_calls E (\e. F) func Q /\
  (!ce key. E ce ==> E (cenv_without_defaults ce key)) ==>
  ((!ce ty e st. E ce ==>
      ci_mono st (SND (compile_expr ce ty e st)) /\
      (fn_has_code st (SND (compile_expr ce ty e st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_expr ce ty e st))))) /\
   (!ce rt ty bi es st. E ce ==>
      ci_mono st (SND (compile_builtin_dispatch ce rt ty bi es st)) /\
      (fn_has_code st (SND (compile_builtin_dispatch ce rt ty bi es st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_builtin_dispatch ce rt ty bi es st))))) /\
   (!ce vt ty tb rt es st. E ce ==>
      ci_mono st (SND (compile_type_builtin_dispatch ce vt ty tb rt es st)) /\
      (fn_has_code st (SND (compile_type_builtin_dispatch ce vt ty tb rt es st)) func ==>
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
         (added_insts st (SND (compile_type_builtin_dispatch ce vt ty tb rt es st))))))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac compile_expr_raw_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac
  >- (Cases_on `?ann target es dflt. e = Call ann target es dflt`
      >- (pop_assum (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC)))) >>
          match_mp_tac (full_beta (Q.INST [`E` |-> `E`, `R` |-> `\e:expr. F`]
            contained_call_from_smaller_exprs)) >>
          asm_simp_tac bool_ss [supported_exists_false, supported_exprs_exists_every, EVERY_MEM,
            NOT_EXISTS_THM, NOT_F] >>
          qx_genl_tac [`abstract`,`id`,`start`,`result`,`stop`,`inst`] >>
          disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
          qpat_assum `!ce ty target es dflt ann id ret_ty start result stop inst. _`
            (qspecl_then [`ce`,`ann`,`target`,`es`,`dflt`,`abstract`,`id`,`ty`,
                          `start`,`result`,`stop`,`inst`] mp_tac) >>
          asm_simp_tac bool_ss []) >>
      PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      match_mp_tac (full_beta (Q.INST [`R` |-> `\e:expr. F`]
        contained_expr_body_noncall)) >>
      rule_assum_tac (SIMP_RULE bool_ss [NOT_EXISTS_THM]) >>
      asm_simp_tac bool_ss [supported_exists_false] >>
      rpt conj_tac >> rpt gen_tac >>
      PURE_REWRITE_TAC [expr_child_callback_def, builtin_child_callback_def,
        type_child_callback_def] >>
      IF_CASES_TAC >> PURE_REWRITE_TAC [COND_CLAUSES] >>
      FIRST [MATCH_ACCEPT_TAC (full_beta invalid_expr_no_invoke),
        FIRST_ASSUM (fn th => match_mp_tac (REWRITE_RULE [AND_IMP_INTRO] th) >> ASM_REWRITE_TAC [])]) >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  FIRST [
    irule (full_beta (contained_guard `F` (SIMP_RULE bool_ss []
      (Q.INST [`all_operands` |-> `T`] contained_builtin_dispatch_invokes_guarded_with_operands)))),
    irule (full_beta (contained_guard `F` (SIMP_RULE bool_ss []
      (Q.INST [`all_operands` |-> `T`] contained_type_builtin_invokes_guarded_with_operands))))] >>
  rpt gen_tac >> PURE_REWRITE_TAC [expr_child_callback_def] >>
  IF_CASES_TAC >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  FIRST [MATCH_ACCEPT_TAC (full_beta invalid_expr_no_invoke),
    FIRST_ASSUM (fn th => match_mp_tac (REWRITE_RULE [AND_IMP_INTRO] th) >> ASM_REWRITE_TAC [])]
QED

val invoke_module_env = ``\mods deploy ce.
  ce.ce_func_ids = build_func_ids_mods 0 mods /\
  ce.ce_func_param_types = build_func_param_types_mods mods /\
  ce.ce_func_info = build_func_info_mods
    (get_struct_fields (make_struct_fields_map_mods mods)) mods /\
  ce.ce_is_ctor = deploy``;

val raw_module_invoke_cut = ``\mods deploy func inst.
  ?ce id es start end_call.
    ^invoke_module_env mods deploy ce /\
    ^direct_invoke_cut ce id es start end_call func inst``;

Triviality declared_local_keeps_invoke_module_env:
  ^invoke_module_env mods deploy ce ==>
  ^invoke_module_env mods deploy (FST (declare_local ce name ty st))
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `ce.ce_alloca_locals` >> Cases_on `ty` >> simp[declare_local_def, LET_THM] >>
  TRY (rename1 `ArrayT _ n` >> Cases_on `n` >> simp[]) >>
  simp[comp_bind_def, comp_return_def, fresh_var_def]
QED

Triviality raw_module_expr_invoke_cut:
  ^invoke_module_env mods deploy ce ==>
  ^contained_value_invokes func (^raw_module_invoke_cut mods deploy func) (compile_expr ce ty e)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods deploy`,
    `Q` |-> `^raw_module_invoke_cut mods deploy func`] raw_direct_expr_cuts)) >>
  impl_tac
  >- (conj_tac >- (rpt gen_tac >> simp_tac bool_ss [] >>
                   disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
                   qexistsl_tac [`ce'`,`id`,`es`,`start`,`stop`] >>
                   asm_rewrite_tac []) >>
      simp[cenv_without_defaults_def]) >>
  disch_then (qspecl_then [`ce`,`ty`,`e`] mp_tac o CONJUNCT1) >> simp[]
QED

Triviality raw_module_stmts_invoke_cut:
  ^invoke_module_env mods deploy ce ==>
  ^contained_unit_invokes func (^raw_module_invoke_cut mods deploy func)
    (compile_stmts ce lc rt ss)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods deploy`,
    `R` |-> `\e:expr. F`, `Q` |-> `^raw_module_invoke_cut mods deploy func`]
      contained_stmt_invokes_mutual)) >>
  simp_tac bool_ss [supported_exists_false, supported_stmt_exists_false] >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (full_beta raw_module_expr_invoke_cut))) >>
      rpt gen_tac >> MATCH_ACCEPT_TAC (full_beta declared_local_keeps_invoke_module_env)) >>
  disch_then (qspecl_then [`ce`,`lc`,`rt`,`ss`] mp_tac o CONJUNCT2) >> simp[]
QED

Triviality internal_package_invoke_module_env:
  set_internal_package_target target
    (package_internal_fn_unit mods trans keys deploy cap src) =
      (label,ce,params,has_buf,nr,key,use_trans,view,ctor,ilen,ss,rt) ==>
  ^module_index_env mods deploy ce /\
  !vars rb pc imm. ^module_index_env mods deploy
    (ce with <| ce_vars := vars; ce_return_buf := rb; ce_return_pc := pc;
               ce_imm_alloca := imm; ce_alloca_locals := T |>)
Proof
  BETA_TAC >> PairCases_on `src` >>
  simp[package_internal_fn_unit_def, set_internal_package_target_def,
       update_cenv_nonreentrant_def, build_compile_env_unit_def, LET_THM] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]
QED

Triviality checked_writer_internal_package:
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM source
    (if deploy then
       if IS_SOME ctor then
         order_internals_unit (deploy_internal_order_unit ctor (ints ++ imp_ctors))
           (ints ++ imp_ctors)
       else []
     else
       order_internals_unit
         (runtime_internal_order_unit (exported_runtime_fns mods exps)
           (main_module mods) ints) ints) /\
  set_internal_package_target rp.rpol_target
    (package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy
      (if deploy then compute_immutables_len_unit
        (get_struct_fields (make_struct_fields_map_mods mods)) mods else 0)
      source) = (label,ce,params,has_buf,nr,key,tr,view,mode,ilen,ss,rt) ==>
  (!vars rb pc imm. ^module_index_env mods deploy
    (ce with <| ce_vars := vars; ce_return_buf := rb; ce_return_pc := pc;
      ce_imm_alloca := imm; ce_alloca_locals := T |>)) /\
  ~supported_stmts_expr_exists (^index_excluded_root art) ss
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (drule (full_beta internal_package_invoke_module_env) >> simp[]) >>
  Cases_on `source` >> rename1 `MEM (src,decl) _` >>
  `MEM (src,fn_decl_name decl) (linked_live_functions mods exps) /\
    (MEM (src,decl) ints \/ deploy /\ MEM (src,decl) imp_ctors)` by
    (Cases_on `deploy` >> fs[]
     >- (Cases_on `IS_SOME ctor` >> fs[] >> conj_tac
         >- drule_all_then ACCEPT_TAC packaged_deploy_internal_live >>
         fs[order_internals_unit_mem, MEM_APPEND]) >>
     conj_tac >- drule_all_then ACCEPT_TAC packaged_runtime_internal_live >>
     fs[order_internals_unit_mem]) >>
  mp_tac (Q.INST [`mode` |-> `deploy`, `src` |-> `src`, `f` |-> `decl`,
    `cf` |-> `ctor`, `ctors` |-> `imp_ctors`] classified_pool_origin) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`tops`,`vis`,`mut`,`dnr`,`raw`,`name`,
    `formals`,`defaults`,`ret`,`stmts`] strip_assume_tac) >>
  qpat_x_assum `decl = _` SUBST_ALL_TAC >>
  `MEM (src,name) (linked_live_functions mods exps)` by
    fs[subst_consts_fn_mods_def, fn_decl_name_def] >>
  drule_all vyperTypeCallGraphSoundnessTheory.linked_live_functions_function_live >>
  strip_tac >>
  mp_tac (Q.INST [`nr` |-> `dnr`] checked_module_source_body_typing) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_assum `set_internal_package_target _ _ = _`
    (assume_tac o CONJUNCT1 o MATCH_MP source_internal_package_body_fields o SYM) >>
  qpat_x_assum `ss = _` SUBST1_TAC >>
  drule_all (full_beta typed_stmts_avoid_bad_index_roots) >> simp[]
QED

Triviality packaged_context_raw_invokes:
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods trans keys deploy cap)
      (sources:(num option # function_mutability # bool # bool # string #
        (string # type) list # expr list # type # stmt list) list) /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  lowering_context_ok ctx /\
  action (initial_compile_state entry_name) = ((),start) /\
  (!func. ^contained_unit_invokes func (^raw_module_invoke_cut mods deploy func) action) ==>
  !func inst. MEM func ctx.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> ^raw_module_invoke_cut mods deploy func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `EVERY (\pkg. internal_label_ok (FST pkg)) packages` by
    (qpat_assum `packages = _` SUBST1_TAC >>
     simp_tac std_ss [EVERY_MAP, combinTheory.o_DEF] >>
     PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
     qx_gen_tac `source` >> PairCases_on `source` >>
     simp[package_internal_fn_unit_def, set_internal_package_target_def,
       internal_label_ok_def, internal_fn_label_def]) >>
  rpt gen_tac >> strip_tac >>
  drule_all packaged_context_invoke_cuts >>
  disch_then (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (qx_choosel_then [`prefix`,`tail`,`prior`,`old`,`entry`,`after`,`ce`,`params`,
      `has_buf`,`nr`,`key`,`use_trans`,`view`,`ctor`,`ilen`,`ss`,`rt`] strip_assume_tac))
  >- (qpat_x_assum `!f st. ci_mono _ _ /\ _` (fn coverage =>
        qpat_assum `action _ = _` (fn run =>
          mp_tac (SIMP_RULE bool_ss [run, SND]
            (cj 2 (Q.SPECL [`func`,`initial_compile_state entry_name`] coverage))))) >>
      disch_then (fn th => first_assum (mp_tac o MATCH_MP th)) >>
      PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
      disch_then (qspec_then `inst` mp_tac) >>
      asm_simp_tac bool_ss []) >>
  `^invoke_module_env mods deploy ce` by
    (qpat_x_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages` mp_tac >>
     qpat_assum `packages = MAP _ sources` (fn eq =>
       simp_tac bool_ss [eq, MEM_MAP, combinTheory.o_DEF]) >>
     strip_tac >> BETA_TAC >>
     qpat_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _`
       (mp_tac o CONJUNCT1 o MATCH_MP (full_beta internal_package_invoke_module_env) o SYM) >>
     strip_tac >> asm_rewrite_tac []) >>
  pop_assum (assume_tac o full_beta) >>
  mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods deploy`,
    `Q` |-> `^raw_module_invoke_cut mods deploy func`, `ce` |-> `ce`,
    `entry` |-> `entry`, `after` |-> `after`, `rt` |-> `rt`,
    `params` |-> `params`, `has_rb` |-> `has_buf`, `trans` |-> `use_trans`,
    `cap` |-> `ilen`, `ss` |-> `ss`]
    index_internal_generator_with_env)) >>
  impl_tac
  >- (conj_tac >- simp[] >>
      conj_tac
      >- (gen_tac >> disch_tac >>
          match_mp_tac (full_beta raw_module_stmts_invoke_cut) >> first_assum ACCEPT_TAC) >>
      asm_rewrite_tac []) >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
  disch_then (qspec_then `inst` mp_tac) >> asm_simp_tac bool_ss []
QED

Triviality deploy_module_without_constructor_invokes:
  run_deploy_lowering F rp bc cap args data_size packages ce ss pay nr key tr "__deploy" = SOME unit ==>
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> INVOKE) (fn_insts fn))
    unit.cu_context.ctx_functions
Proof
  strip_tac >> irule run_deploy_lowering_every_inst >>
  first_assum (irule_at Any) >>
  `(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  asm_simp_tac bool_ss [compile_generate_deploy_def, comp_ignore_bind_def,
    exprSimAccountsTheory.comp_bind_comp_return] >>
  mp_tac (full_beta (Q.INST [`Q` |-> `K F:instruction -> bool`,
    `n` |-> `LENGTH (bc:byte list)`, `cap` |-> `cap:num`]
    (contained_guard `T` index_simple_deploy_guarded))) >>
  simp_tac bool_ss [combinTheory.K_THM] >>
  disch_then (qspec_then `initial_compile_state "__deploy"` mp_tac) >>
  simp[added_initial_insts, EVERY_MEM]
QED

Triviality lower_vyper_deploy_raw_invoke_cut:
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE ==>
  ^raw_module_invoke_cut mods T func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >> rename1 `_ = (exts,classified)` >>
  PairCases_on `classified` >>
  Cases_on `classified2`
  >- (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
      simp[lower_vyper_deploy_unit_mods_def, set_constructor_package_target_def,
           AllCaseEqs(), EVERY_APPEND, LET_THM] >> strip_tac >>
      drule deploy_module_without_constructor_invokes >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `extent = compute_immutables_len_unit
     (get_struct_fields (make_struct_fields_map_mods mods)) mods` >>
  qabbrev_tac `sources = order_internals_unit
     (deploy_internal_order_unit (SOME x) (classified0 ++ classified3))
     (classified0 ++ classified3)` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
     package_internal_fn_unit mods T (K global_nonreentrant_slot) T extent) sources` >>
  qabbrev_tac `pkg = set_constructor_package_target rp.rpol_target
    (package_constructor_unit mods T (K global_nonreentrant_slot) x)` >>
  PairCases_on `pkg` >>
  `run_deploy_lowering T rp bc extent pkg1 0 packages
     pkg0 pkg6 pkg2 pkg3 pkg4 pkg5 "__deploy" = SOME unit` by
    (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
     qpat_assum `Abbrev ((_,_,_,_,_,_,_,_) = _)` (fn eq =>
       simp[lower_vyper_deploy_unit_mods_def, Abbr `extent`, Abbr `sources`,
         Abbr `packages`, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq),
         AllCaseEqs(), EVERY_APPEND, LET_THM])) >>
  drule deploy_internal_run_labels >> strip_tac >>
  rename1 `extract_context_with_internals "__deploy" packages final = SOME (ctx,data)` >>
  `^invoke_module_env mods T pkg0` by
    (qpat_x_assum `Abbrev ((_,_,_,_,_,_,_,_) = _)`
       (mp_tac o Q.AP_TERM `FST` o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     PairCases_on `x` >>
     simp[package_constructor_unit_def, set_constructor_package_target_def, LET_THM] >>
     disch_then SUBST1_TAC >>
     simp[update_cenv_nonreentrant_def, build_compile_env_unit_def] >>
     rpt (pairarg_tac >> simp[])) >>
  `lowering_context_ok ctx /\ MEM func ctx.ctx_functions` by
    (qpat_assum `unit.cu_context = _` (fn eq =>
       conj_tac
       >- (qpat_assum `lowering_context_ok unit.cu_context`
             (ACCEPT_TAC o PURE_REWRITE_RULE [eq, reserve_immutables_write_context])) >>
       qpat_assum `MEM func unit.cu_context.ctx_functions`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq, install_immutable_reservation_def]))) >>
  mp_tac (full_beta (Q.INST [`deploy` |-> `T`, `entry_name` |-> `"__deploy"`,
    `target` |-> `rp.rpol_target`, `trans` |-> `T`,
    `keys` |-> `K global_nonreentrant_slot`, `cap` |-> `extent`, `action` |->
      `compile_generate_deploy T (LENGTH (bc:byte list)) extent pkg1 0 []
        pkg0 pkg6 pkg2 pkg3 pkg4 pkg5`]
    packaged_context_raw_invokes)) >>
  impl_tac
  >- (conj_tac >- simp[Abbr `packages`] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qx_gen_tac `f` >>
      mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods T`,
        `Q` |-> `^raw_module_invoke_cut mods T f`, `func` |-> `f`,
        `n` |-> `LENGTH (bc:byte list)`, `cap` |-> `extent`, `args` |-> `pkg1`,
        `data_size` |-> `0n`, `ce` |-> `pkg0`, `ss` |-> `pkg6`, `pay` |-> `pkg2`,
        `nr` |-> `pkg3`, `key` |-> `pkg4`, `tr` |-> `pkg5`] index_deploy_generator_with_env)) >>
      impl_tac
      >- (conj_tac >- (RULE_ASSUM_TAC full_beta >> simp[]) >>
          gen_tac >> disch_tac >>
          match_mp_tac (full_beta raw_module_stmts_invoke_cut) >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  disch_then (qspecl_then [`func`,`inst`] mp_tac) >> simp[]
QED

Triviality raw_runtime_fallback_invokes:
  ^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
    (^index_fallback_action
      (set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qabbrev_tac `pkg = set_fallback_package_target target
    (package_fallback_fn_unit mods tr keys fb)` >>
  qpat_assum `Abbrev (pkg = _)` (mp_tac o
    MATCH_MP (full_beta fallback_package_module_index_env) o
    SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `pkg`
  >- (simp[compile_empty_revert_def] >> invoke_contained_steps_tac []) >>
  PairCases_on `x` >>
  simp_tac bool_ss [optionTheory.option_case_def, pair_case_thm, UNCURRY, FST, SND] >>
  strip_tac >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
    `Q` |-> `^raw_module_invoke_cut mods F func`] fallback_body_index))) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta
    (Q.INST [`deploy` |-> `F`] raw_module_stmts_invoke_cut))) >>
  asm_rewrite_tac []
QED

Triviality raw_runtime_external_packages:
  ^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
    (compile_external_fn_body (SND (set_external_package_target target
      (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))))) /\
  ^index_group_coverage func (^raw_module_invoke_cut mods F func)
    (package_external_group_unit mods target tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qabbrev_tac `pkg = set_external_package_target target
    (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))` >>
  PairCases_on `pkg` >>
  qpat_assum `Abbrev ((_,_,_,_,_,_,_,_,_,_,_) = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule (full_beta external_module_package_fields) >> strip_tac >>
  qpat_x_assum `pkg9 = ss` SUBST_ALL_TAC >> simp_tac bool_ss [SND] >>
  `^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
      (compile_external_fn_body (pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,ss,pkg10))` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (Q.INST [
       `Q` |-> `^raw_module_invoke_cut mods F func`] index_external_fn_body)) >>
     match_mp_tac (full_beta (Q.INST [
       `Q` |-> `^raw_module_invoke_cut mods F func`] external_body_index)) >>
     gen_tac >> match_mp_tac (full_beta
    (Q.INST [`deploy` |-> `F`] raw_module_stmts_invoke_cut)) >>
     simp[]) >>
  pop_assum (assume_tac o SIMP_RULE bool_ss [] o full_beta) >>
  conj_tac >- asm_simp_tac bool_ss [] >>
  qpat_assum `set_external_package_target _ _ = _` (fn eq =>
    simp_tac bool_ss [package_external_group_unit_def, LET_THM, eq,
      UNCURRY, FST, SND]) >>
  Cases_on `NULL ds` >> asm_simp_tac bool_ss [external_group_case_def,FST,SND] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [external_common_accessors, external_job_case_def] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (PURE_REWRITE_TAC [EVERY_MEM] >>
      qx_gen_tac `spec` >> PairCases_on `spec` >> strip_tac >>
      simp[FST, SND, UNCURRY, external_common_accessors] >>
      mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `ce` |-> `pkg1`,
        `ty` |-> `spec1`, `e` |-> `spec2`] raw_module_expr_invoke_cut)) >>
      simp[] >> disch_then (fn th => gen_tac >>
        mp_tac (cj 2 (Q.SPEC `st` th))) >> simp[EVERY_MEM]) >>
  qx_gen_tac `vars` >>
  mp_tac (full_beta (Q.INST [
    `Q` |-> `^raw_module_invoke_cut mods F func`, `ce` |-> `pkg1`,
    `args` |-> `build_positional_args pkg1
      (TAKE (LENGTH formals - LENGTH (ds:expr list)) formals)`,
    `nr` |-> `pkg5`, `key` |-> `pkg6`, `trans` |-> `pkg7`, `view` |-> `pkg8`,
    `ss` |-> `ss`, `rt` |-> `pkg10`] (ISPEC (Term `vars:(string # operand # type # expr) list`)
      (Q.GEN `vars` common_body_index)))) >>
  impl_tac
  >- (gen_tac >> match_mp_tac (full_beta
        (Q.INST [`deploy` |-> `F`] raw_module_stmts_invoke_cut)) >> simp[]) >>
  simp[external_common_accessors]
QED

Triviality raw_runtime_entry_actions:
  fallback = set_fallback_package_target target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot)
      (fb:(num option # function_mutability # bool # bool # string #
        (string # type) list # expr list # type # stmt list) option)) /\
  externals = MAP (set_external_package_target target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts /\
  groups = MAP (package_external_group_unit mods target T (K global_nonreentrant_slot)) exts ==>
  (!func. ^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
    (compile_generate_runtime sels externals [] fallback Linear 0 0 [] info)) /\
  (!func. ^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
    (compile_generate_grouped_runtime groups [] fallback))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!func. ^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
     (^index_fallback_action fallback)` by
    (qx_gen_tac `func` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_assum `fallback = _` SUBST1_TAC >>
     MATCH_ACCEPT_TAC (full_beta raw_runtime_fallback_invokes)) >>
  `!func.
     EVERY (\p. ^contained_unit_invokes func (^raw_module_invoke_cut mods F func)
       (compile_external_fn_body (SND p))) externals /\
     EVERY (^index_group_coverage func (^raw_module_invoke_cut mods F func)) groups` by
    (qx_gen_tac `func` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     asm_simp_tac bool_ss [EVERY_MAP] >> conj_tac >>
     PURE_ONCE_REWRITE_TAC [EVERY_MEM] >>
     qx_gen_tac `row` >> PairCases_on `row` >> strip_tac >>
     simp_tac bool_ss [combinTheory.o_THM] >>
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     let val coverage = SIMP_RULE bool_ss [] (full_beta raw_runtime_external_packages)
     in FIRST [MATCH_ACCEPT_TAC (cj 1 coverage), MATCH_ACCEPT_TAC (cj 2 coverage)] end) >>
  RULE_ASSUM_TAC full_beta >>
  conj_tac >> qx_gen_tac `func`
  >- (match_mp_tac (full_beta (Q.INST [
        `Q` |-> `^raw_module_invoke_cut mods F func`] index_runtime_linear)) >>
      qpat_assum `!func. EVERY _ externals /\ _` (assume_tac o CONJUNCT1 o Q.SPEC `func`) >>
      qpat_assum `!func st. ci_mono _ _ /\ _` (assume_tac o Q.SPEC `func`) >>
      asm_simp_tac bool_ss []) >>
  match_mp_tac (full_beta (Q.INST [
    `Q` |-> `^raw_module_invoke_cut mods F func`] index_runtime_grouped_with_coverage)) >>
  qpat_assum `!func. EVERY _ externals /\ _` (assume_tac o CONJUNCT2 o Q.SPEC `func`) >>
  qpat_assum `!func st. ci_mono _ _ /\ _` (assume_tac o Q.SPEC `func`) >>
  asm_simp_tac bool_ss []
QED

Triviality lower_vyper_runtime_raw_invoke_cut:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE ==>
  ^raw_module_invoke_cut mods F func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `_ = (exts,classified)` >> PairCases_on `classified` >>
  qabbrev_tac `sources = order_internals_unit
    (runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) classified0)
    classified0` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0) sources` >>
  qabbrev_tac `fallback = set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot) classified1)` >>
  qabbrev_tac `externals = MAP (set_external_package_target rp.rpol_target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `groups = MAP (package_external_group_unit mods rp.rpol_target
    T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `sels = build_selectors (type_env_all_modules mods) (MAP SND exts)` >>
  qabbrev_tac `info = build_dense_entry_info sels externals` >>
  Q.SUBGOAL_THEN `run_grouped_lowering groups packages fallback rp "__entry" = SOME unit \/
    run_lowering sels externals packages fallback rp 0 0 [] info "__entry" = SOME unit` ASSUME_TAC
  >- (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
     simp[lower_vyper_runtime_unit_mods_def, LET_THM, AllCaseEqs(),
       Abbr `info`, Abbr `sels`, Abbr `groups`, Abbr `externals`, Abbr `fallback`,
       Abbr `packages`, Abbr `sources`] >> metis_tac[]) >>
  mp_tac (full_beta (Q.INST [`target` |-> `rp.rpol_target`, `fb` |-> `classified1`,
    `mods` |-> `mods`, `exts` |-> `exts`, `fallback` |-> `fallback`,
    `externals` |-> `externals`, `groups` |-> `groups`, `sels` |-> `sels`,
    `info` |-> `info`] raw_runtime_entry_actions)) >>
  impl_tac >- simp[Abbr `fallback`, Abbr `externals`, Abbr `groups`] >>
  strip_tac >>
  `?action start final data.
    action (initial_compile_state "__entry") = ((),start) /\
    compile_internal_fn_bodies packages start = ((),final) /\
    extract_context_with_internals "__entry" packages final = SOME (unit.cu_context,data) /\
    lowering_context_ok unit.cu_context /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
    (!func. ^contained_unit_invokes func (^raw_module_invoke_cut mods F func) action)` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _ \/ _` strip_assume_tac
     >- (`EVERY group_entry_labels_ok groups` by
           simp[Abbr `groups`, EVERY_MAP, package_external_group_unit_labels] >>
         drule_all grouped_internal_run_labels >> strip_tac >>
         qexistsl_tac [`compile_generate_grouped_runtime groups [] fallback`,
           `start`, `final`, `data`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     drule runtime_internal_run_labels >>
     impl_tac
     >- (rpt conj_tac
         >- simp[Abbr `sels`, loweringShapePropsTheory.build_selectors_fn_labels]
         >- simp[Abbr `externals`, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
              package_external_fn_unit_def, set_external_package_target_def, IS_PREFIX_APPEND] >>
         simp[Abbr `packages`, unit_package_internal_labels]) >>
     strip_tac >>
     qexistsl_tac [`compile_generate_runtime sels externals [] fallback Linear 0 0 [] info`,
       `start`, `final`, `data`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (strip_assume_tac o full_beta) >>
  mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `entry_name` |-> `"__entry"`,
    `target` |-> `rp.rpol_target`, `ctx` |-> `unit.cu_context`,
    `trans` |-> `T`, `keys` |-> `K global_nonreentrant_slot`, `cap` |-> `0n`]
    packaged_context_raw_invokes)) >>
  impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> simp[Abbr `packages`]) >>
  disch_then (qspecl_then [`func`,`inst`] mp_tac) >> simp[]
QED

Theorem lower_vyper_unit_invoke_direct_cut:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE ==>
  ^raw_module_invoke_cut mods deploy func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Cases_on `deploy` >>
  PURE_REWRITE_TAC [COND_CLAUSES]
  >- MATCH_ACCEPT_TAC (full_beta lower_vyper_deploy_raw_invoke_cut) >>
  MATCH_ACCEPT_TAC (full_beta lower_vyper_runtime_raw_invoke_cut)
QED

Theorem lower_vyper_unit_invoke_raw_physical_arity:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  MEM caller unit.cu_context.ctx_functions /\ MEM inst (fn_insts caller) /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
  lookup_function nm unit.cu_context.ctx_functions = SOME callee ==>
  LENGTH args + 1 =
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee))
Proof
  Cases_on `deploy` >> simp_tac bool_ss [COND_CLAUSES] >> strip_tac
  >- (mp_tac (full_beta lower_vyper_deploy_module_invoke_properties_and_raw_arity) >>
      asm_simp_tac bool_ss [] >> strip_tac >>
      first_x_assum (qspecl_then [`caller`, `inst`] mp_tac) >> simp[]) >>
  mp_tac (full_beta lower_vyper_runtime_module_invoke_properties_and_raw_arity) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  first_x_assum (qspecl_then [`caller`, `inst`] mp_tac) >> simp[]
QED

Triviality compile_subscript_base_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce ty base_e)
    (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce)
    (comp_bind (cfn ce ty base_e)
      (\v. if copy then compile_snapshot_vv ce T v else comp_return v))
    (\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `base_vv`
    (ho_match_mp_tac (BETA_RULE shaped_invoke_in_frame) >>
     BETA_TAC >> simp[cenv_shape_ok_stable_mode] >> first_assum ACCEPT_TAC) >>
  Cases_on `copy` >> simp[]
  >- (match_mp_tac (full_beta (Q.INST [
         `R` |-> `\st. cenv_shape_mode_ok F st ce`] compile_snapshot_shaped_invokes)) >>
      simp[cenv_shape_ok_stable_mode]) >>
  simp[shape_mode_step_def, comp_return_def, added_insts_empty, shape_extends_refl_mode]
QED

Triviality compile_subscript_invoke_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce ty base_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce ty idx_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce (expr_type idx_e) idx_e)
    (\v st. value_shape_ok st v) func Q ==>
  !st vv next. shape_state st /\ cenv_shape_mode_ok F st ce /\
    compile_subscript cfn ce ret_ty ty base_e idx_e st = (vv,next) /\
    fn_has_code st next func ==>
    EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st next)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
      (\st. cenv_shape_mode_ok F st ce) (lower_value cfn ce ty idx_e)
      (\op st. plain_operand st op) func Q` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``]
        lower_value_shaped_invoke_step)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (strip_assume_tac o full_beta) >>
  `!base idx dynamic count scale size signed loc.
      ^(inst [alpha |-> ``:operand``] raw_contained_invokes) func Q
        (compile_array_subscript base idx dynamic count scale size signed
         (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc))` by
    (rpt gen_tac >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     match_mp_tac (contained_guard `T` (full_beta
       contained_array_subscript_invokes_guarded)) >>
     simp[BETA_RULE subscript_steps_no_invoke]) >>
  pop_assum (assume_tac o full_beta) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_subscript _ _ _ _ _ _ st = _` mp_tac >>
  simp_tac bool_ss [compile_subscript_def, LET_THM, GSYM comp_bind_assoc] >>
  disch_then (take_invoke_env_cut `ce`
    `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `vv` `next`) >>
  asm_simp_tac bool_ss [] >> conj_tac
  >- (match_mp_tac (full_beta compile_subscript_base_shaped_invokes) >> simp[]) >>
  qx_genl_tac [`base_vv`,`mid`] >> strip_tac >>
  Cases_on `place_type ce base_e` >> simp[comp_bind_assoc]
  >- (ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >> conj_tac
      >- (match_mp_tac (BETA_RULE (Q.INST [`internal` |-> `internal`] lower_mapping_key_invoke_step)) >>
          CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      invoke_free_steps_tac [BETA_RULE subscript_steps_no_invoke]) >>
  rename1 `ValPT base_ty` >> Cases_on `base_ty` >> simp[] >>
  (ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >> conj_tac
   >- FIRST [
        (simp[BETA_RULE subscript_steps_no_invoke] >> NO_TAC),
        (conj_tac >- simp[ci_mono_lower_value_cfn] >>
         Cases_on `lower_value cfn ce ty idx_e mid` >>
         qpat_assum `!st v stop. _ /\ _ /\ lower_value _ _ _ _ st = _ /\ _ ==> _`
           (qspecl_then [`mid`,`q`,`r`] mp_tac) >> simp[])] >>
   invoke_free_steps_tac [BETA_RULE subscript_steps_no_invoke])
QED

Triviality compile_subscript_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty base_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty idx_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce (expr_type idx_e) idx_e)
    (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty (Subscript ret_ty base_e idx_e))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  simp_tac bool_ss [compile_expr_body_def, vyperASTTheory.expr_case_def, expr_type_def, LET_THM] >>
  match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`]
     compile_subscript_invoke_coverage)) >>
  simp_tac bool_ss [ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  `!t. expr_child_callback (expr_size (Subscript ret_ty base_e idx_e) + cenv_defaults_size ce)
      compile_expr ce t base_e = compile_expr ce t base_e /\
    expr_child_callback (expr_size (Subscript ret_ty base_e idx_e) + cenv_defaults_size ce)
      compile_expr ce t idx_e = compile_expr ce t idx_e` by
    simp[FUN_EQ_THM, expr_child_callback_def, expr_subscript_child_bounds] >>
  asm_rewrite_tac []
QED

val shape_guarded_invokes = ``\P func Q m.
  !st. shape_state st /\ P st ==>
    ci_mono st (SND (m st)) /\
    (fn_has_code st (SND (m st)) func ==>
     EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (m st))))``;

Triviality shape_guarded_invoke_bind:
  (!st. ci_mono st (SND (m st))) /\
  ^shaped_invoke_step internal P m Post func Q /\
  (!v. ^(inst [alpha |-> beta] shape_guarded_invokes) (Post v) func Q (k v)) ==>
  ^(inst [alpha |-> beta] shape_guarded_invokes) P func Q (comp_bind m k)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qx_gen_tac `st` >> strip_tac >>
  Cases_on `m st` >> rename1 `m st = (v,mid)` >>
  `shape_state mid /\ Post v mid` by
    (qpat_assum `shape_mode_step _ _ _ _ m _`
       (mp_tac o Q.SPECL [`st`, `v`, `mid`] o REWRITE_RULE [shape_mode_step_def]) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  qpat_assum `!v st. shape_state st /\ Post v st ==> _`
    (qspecl_then [`v`,`mid`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >> conj_tac
  >- (asm_simp_tac bool_ss [comp_bind_def, LET_THM, UNCURRY, FST, SND] >>
      irule ci_mono_trans >> qexists_tac `mid` >>
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `m st = (v,mid)` (fn eq =>
        qpat_assum `!st. ci_mono st (SND (m st))`
          (ACCEPT_TAC o PURE_REWRITE_RULE [eq, SND] o Q.SPEC `st`))) >>
  Cases_on `comp_bind m k st` >> rename1 `comp_bind m k st = (x,next)` >>
  asm_simp_tac bool_ss [SND] >> strip_tac >>
  match_mp_tac (full_beta (Q.INST [`x` |-> `x`,`P` |-> `P`, `Post` |-> `Post`,
    `internal` |-> `internal`, `m` |-> `m`, `k` |-> `k`, `st` |-> `st`]
    compile_bind_shaped_invoke_coverage)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

fun guarded_invoke_cut_step internal post mono shaped =
  ho_match_mp_tac (GEN_ALL (full_beta (Q.INST [`internal` |-> internal]
    shape_guarded_invoke_bind))) >>
  qexistsl_tac [internal, post] >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- mono >> conj_tac >- shaped;

fun guarded_invoke_cut internal post name mono shaped =
  guarded_invoke_cut_step internal post mono shaped >> qx_gen_tac name;

fun invoke_ifexp_unread_shape tac =
  simp[Abbr `Unread`] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`VP` |-> `K T`,
     `U` |-> `\x. x = result_var`] shape_step_keep_unread_names_mode)) >>
  conj_tac >- tac >> simp[Abbr `ResultFrame`, plain_operand_def];

fun invoke_ifexp_unread_cut tac coverage =
  invoke_shape_with_no_invokes (invoke_ifexp_unread_shape tac) coverage;

val invoke_ifexp_label_shape =
  irule loweringShapeRulesTheory.shape_step_conseq_mode >>
  irule_at Any loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode >>
  qexistsl_tac [`ResultFrame`,`compiler_label`] >> simp[];

Triviality compile_ifexp_invoke_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce (BaseT BoolT) cond_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce ty then_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (cfn ce ty else_e)
    (\v st. value_shape_ok st v) func Q /\
  (!VP e. MEM e [then_e; else_e] ==>
    loweringShapeDefs$shape_mode_step VP F internal compiler_label
      (\st. loweringShapeProps$cenv_shape_mode_ok VP F st ce) (cfn ce ty e)
      (\v st. loweringShapeProps$value_shape_ok VP st v)) ==>
  ^(inst [alpha |-> ``:vyper_value``] shape_guarded_invokes)
    (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_expr_body cfn bfn tfn ce ty (IfExp ret_ty cond_e then_e else_e))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def, expr_type_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  guarded_invoke_cut `internal` `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` `cond_op`
    (simp[ci_mono_lower_value_cfn])
    (ho_match_mp_tac (BETA_RULE shaped_invoke_in_frame) >>
     BETA_TAC >> simp[cenv_shape_ok_stable_mode] >>
     match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``]
       lower_value_shaped_invoke_step)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `CondFrame = \st. cenv_shape_mode_ok F st ce /\ plain_operand st cond_op` >>
  `shape_mode_stable F CondFrame` by
    (simp_tac bool_ss [Abbr `CondFrame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >>
     plain_invoke_frame_tac `[cond_op]`) >>
  fold_invoke_frame `CondFrame` >>
  guarded_invoke_cut `internal` `\x st. EVERY (\i. ~MEM (Var x) i.inst_operands) (state_insts st) /\
    (CondFrame st /\ plain_operand st (Var x) /\
     loweringShapeProps$cenv_shape_mode_ok (\v. v <> x) F st ce /\
     loweringShapeDefs$plain_operand (\v. v <> x) st cond_op)` `result_var`
    (simp[added_insts_fresh_var_every])
    (invoke_shape_with_no_invokes
      (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       irule_at Any loweringShapeRulesTheory.shape_step_fresh_var_unread_mode >>
       qexistsl_tac [`CondFrame`,`compiler_label`] >>
       simp[Abbr `CondFrame`] >> rpt strip_tac
       >- (irule cenv_shape_ok_change_names_mode >> qexistsl_tac [`K T`,`K T`,`s`] >>
           simp[] >> metis_tac[]) >>
       irule plain_operand_change_names >> qexistsl_tac [`K T`,`K T`,`s`] >>
       simp[] >> metis_tac[])
      (simp[added_insts_fresh_var_every])) >>
  qabbrev_tac `Unread = \st. EVERY (\i. ~MEM (Var result_var) i.inst_operands) (state_insts st)` >>
  qabbrev_tac `ResultFrame = \st. CondFrame st /\ plain_operand st (Var result_var) /\
    loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var) F st ce /\
    loweringShapeDefs$plain_operand (\v. v <> result_var) st cond_op` >>
  `!VQ. loweringShapeDefs$shape_mode_stable VQ F ResultFrame` by
    (simp[Abbr `ResultFrame`, Abbr `CondFrame`] >> gen_tac >>
     rpt (ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >> conj_tac) >>
     simp[cenv_shape_ok_stable_names_mode] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `[op]` shape_stable_plain_names_mode))) >>
  fold_invoke_frame `ResultFrame` >> fold_invoke_frame `Unread` >>
  guarded_invoke_cut `internal` `\l st. Unread st /\
       ((compiler_label l /\ label_sfx "then" l) /\ ResultFrame st)` `then_lbl`
    (simp[added_insts_fresh_label_every])
    (invoke_ifexp_unread_cut invoke_ifexp_label_shape
       (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label then_lbl /\ label_sfx "then" then_lbl`) >- simp[] >>
  asm_simp_tac bool_ss [] >>
  guarded_invoke_cut `internal` `\l st. Unread st /\
       ((compiler_label l /\ label_sfx "else" l) /\ ResultFrame st)` `else_lbl`
    (simp[added_insts_fresh_label_every])
    (invoke_ifexp_unread_cut invoke_ifexp_label_shape
       (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label else_lbl /\ label_sfx "else" else_lbl`) >- simp[] >>
  asm_simp_tac bool_ss [] >>
  `then_lbl <> else_lbl` by
    (irule loweringShapeRulesTheory.label_sfx_distinct >> qexistsl_tac [`"then"`,`"else"`] >> fs[]) >>
  guarded_invoke_cut `internal` `\l st. Unread st /\
       ((compiler_label l /\ label_sfx "exit" l) /\ ResultFrame st)` `exit_lbl`
    (simp[added_insts_fresh_label_every])
    (invoke_ifexp_unread_cut invoke_ifexp_label_shape
       (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label exit_lbl /\ label_sfx "exit" exit_lbl`) >- simp[] >>
  asm_simp_tac bool_ss [] >>
  guarded_invoke_cut `internal` `\u st. Unread st /\ ResultFrame st` `branch_inst`
    (simp[fixed_emit_no_invoke])
    (invoke_ifexp_unread_cut
      (irule stmt_shape_jnz_mode >> simp[Abbr `ResultFrame`])
      (simp[fixed_emit_no_invoke])) >>
  guarded_invoke_cut `internal` `\l st. Unread st /\ ResultFrame st` `then_block`
    (simp[added_insts_new_block_every])
    (invoke_ifexp_unread_cut
      (irule loweringShapeRulesTheory.shape_step_new_block_mode >>
       simp[loweringShapeRulesTheory.compiler_label_not_internal])
      (simp[added_insts_new_block_every])) >>
  guarded_invoke_cut `internal` `\v st. Unread st /\
      (ResultFrame st /\ loweringShapeProps$value_shape_ok (\x. x <> result_var) st v)` `then_vv`
    (simp[])
    (reverse conj_tac
     >- (simp[Abbr `ResultFrame`, Abbr `CondFrame`] >> metis_tac[]) >>
     invoke_ifexp_unread_shape
       (qpat_assum `!VP e. MEM e [then_e; else_e] ==> _`
          (qspecl_then [`\x. x <> result_var`,`then_e`] mp_tac) >>
        simp_tac bool_ss [MEM] >> strip_tac >>
        irule loweringShapeRulesTheory.shape_step_conseq_mode >>
        irule_at Any loweringShapeRulesTheory.shape_step_frame_mode >>
        first_assum (irule_at Any) >>
        qexists_tac `ResultFrame` >> simp[Abbr `ResultFrame`])) >>
  guarded_invoke_cut `internal` `\v st. Unread st /\
      (ResultFrame st /\ loweringShapeDefs$plain_operand (\x. x <> result_var) st v)` `then_op`
    (simp[compile_ifexp_arm_no_invoke])
    (invoke_ifexp_unread_cut
      (irule compile_ifexp_arm_shape_mode >> simp[Abbr `ResultFrame`])
      (simp[compile_ifexp_arm_no_invoke])) >>
  guarded_invoke_cut `internal` `\u st. Unread st /\ ResultFrame st` `then_assign`
    (simp[fixed_emit_no_invoke])
    (invoke_shape_with_no_invokes
      (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       irule_at Any (unrestricted_shape (Q.INST [`x` |-> `result_var`,
             `U` |-> `(=) result_var`] shape_assign_unread_mode)) >>
       qexists_tac `ResultFrame` >>
       simp[Abbr `Unread`, Abbr `ResultFrame`, plain_operand_def] >> metis_tac[])
      (simp[fixed_emit_no_invoke])) >>
  guarded_invoke_cut `internal` `\l st. Unread st /\ (compiler_label l /\ ResultFrame st)` `then_exit`
    (Cases_on `is_word_type ret_ty` >> simp[ci_mono_comp_return, added_insts_fresh_label_every])
    (Cases_on `is_word_type ret_ty` >> simp[]
     >- (invoke_shape_with_no_invokes
           (simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode] >> metis_tac[])
           (simp[comp_return_def, ci_mono_refl, added_insts_empty])) >>
     invoke_ifexp_unread_cut
       (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
        irule_at Any loweringShapeRulesTheory.shape_step_fresh_label_mode >>
        qexistsl_tac [`ResultFrame`, `compiler_label`] >> simp[])
       (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label then_exit`) >- simp[] >> asm_simp_tac bool_ss [] >>
  guarded_invoke_cut `internal` `\u st. Unread st /\ ResultFrame st` `then_jump`
    (simp[fixed_emit_no_invoke])
    (invoke_ifexp_unread_cut
      (irule (BETA_RULE (Q.SPECL [`internal`,`compiler_label`,`ResultFrame`,`JMP`,
          `[Label then_exit]`,`[] : string list`]
          (Q.INST [`VP` |-> `\x. x <> result_var`, `static` |-> `F`] shape_step_emit_inst_guarded_mode))) >>
       simp[label_or_plain_def, jump_label_ok_def, mk_inst_def, lowered_inst_mode_ok_def,
         unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
         unitShapeDefsTheory.label_positions_ok_def, inst_jump_labels_ok_def,
         unitShapeDefsTheory.is_read0_opcode_def, is_terminator_def, is_param_opcode_def,
         stackPlanTypesTheory.is_label_operand_def])
      (simp[fixed_emit_no_invoke])) >>
  guarded_invoke_cut `internal` `\l st. Unread st /\ ResultFrame st` `else_block`
    (simp[added_insts_new_block_every])
    (invoke_ifexp_unread_cut
      (irule loweringShapeRulesTheory.shape_step_new_block_mode >>
       simp[loweringShapeRulesTheory.compiler_label_not_internal])
      (simp[added_insts_new_block_every])) >>
  guarded_invoke_cut `internal` `\v st. ResultFrame st /\ value_shape_ok st v` `else_vv`
    (simp[])
    (reverse conj_tac
     >- (simp[Abbr `ResultFrame`, Abbr `CondFrame`] >> metis_tac[]) >>
     irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     irule_at Any loweringShapeRulesTheory.shape_step_frame_mode >>
     qpat_assum `shape_mode_step F internal compiler_label _ (cfn ce ty else_e) _` (irule_at Any) >>
     qexists_tac `ResultFrame` >> simp[Abbr `ResultFrame`, Abbr `CondFrame`]) >>
  gen_tac >> strip_tac >> Cases_on `is_word_type ret_ty` >> simp[comp_ignore_bind_def] >>
  rpt (FIRST [
    match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
      `P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`, `raw_code` |-> `F`]
      added_insts_contained_bind_guarded))) >> conj_tac,
    gen_tac,
    CHANGED_TAC (simp[fixed_emit_no_invoke, compile_ifexp_arm_no_invoke,
      compile_merge_edges_no_invoke, added_insts_fresh_var_every,
      added_insts_fresh_label_every, added_insts_new_block_every,
      added_insts_return_every, ci_mono_refl, added_insts_empty])])
QED

Triviality compile_ifexp_shaped_invokes:
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce (BaseT BoolT) cond_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty then_e)
    (\v st. value_shape_ok st v) func Q /\
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty else_e)
    (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:vyper_value``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty (IfExp ret_ty cond_e then_e else_e))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt strip_tac >>
  mp_tac (full_beta (Q.INST [`internal` |-> `internal`,`func` |-> `func`,`Q` |-> `Q`,
    `ce` |-> `ce`,`ty` |-> `ty`,`ret_ty` |-> `ret_ty`,
    `cond_e` |-> `cond_e`,`then_e` |-> `then_e`,`else_e` |-> `else_e`,
    `cfn` |-> `expr_child_callback
       (expr_size (IfExp ret_ty cond_e then_e else_e) + cenv_defaults_size ce) compile_expr`,
    `bfn` |-> `builtin_child_callback
       (expr_size (IfExp ret_ty cond_e then_e else_e) + cenv_defaults_size ce) compile_builtin_dispatch`,
    `tfn` |-> `type_child_callback
       (expr_size (IfExp ret_ty cond_e then_e else_e) + cenv_defaults_size ce) compile_type_builtin_dispatch`]
    compile_ifexp_invoke_coverage)) >>
  impl_tac
  >- (simp_tac bool_ss [ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      `!t. expr_child_callback (expr_size (IfExp ret_ty cond_e then_e else_e) + cenv_defaults_size ce)
          compile_expr ce t cond_e = compile_expr ce t cond_e /\
        expr_child_callback (expr_size (IfExp ret_ty cond_e then_e else_e) + cenv_defaults_size ce)
          compile_expr ce t then_e = compile_expr ce t then_e /\
        expr_child_callback (expr_size (IfExp ret_ty cond_e then_e else_e) + cenv_defaults_size ce)
          compile_expr ce t else_e = compile_expr ce t else_e` by
        simp[FUN_EQ_THM, expr_child_callback_def, expr_ifexp_child_bounds] >>
      asm_rewrite_tac [] >> rpt strip_tac >> fs[] >>
      simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]) >>
  disch_then (qspec_then `st` mp_tac) >> asm_simp_tac bool_ss [SND]
QED

val shape_value_invoke = inst [alpha |-> ``:vyper_value``] shaped_invoke_step;
val shape_value_guarded = inst [alpha |-> ``:vyper_value``] shape_guarded_invokes;

fun fixed_guarded_invokes_tac rules =
  rpt (FIRST [
    match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [
      `P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`, `raw_code` |-> `F`]
      added_insts_contained_bind_guarded))) >> conj_tac,
    gen_tac,
    CHANGED_TAC (simp (fixed_emit_no_invoke :: added_insts_return_every ::
      added_insts_empty :: ci_mono_refl :: rules))]);

Triviality type_builtin_bytestring_src_shape:
  shape_mode_stable F R ==>
  shape_mode_step F internal compiler_label (\st. R st /\ plain_operand st src)
    (compile_bytestring_src src) (\v st. R st)
Proof
  strip_tac >>
  qabbrev_tac `P = \st. R st /\ plain_operand st src` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[] >> plain_invoke_frame_tac `[src]`) >>
  fold_invoke_frame `P` >>
  simp_tac bool_ss [compile_bytestring_src_def] >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\u st. P st /\ plain_operand st u` >> reverse conj_tac
  >- (irule loweringShapePropsTheory.shape_step_emit_op_guarded_mode >>
      simp[Abbr `P`, label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
        unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
        unitShapeDefsTheory.label_positions_ok_def, inst_jump_labels_ok_def,
        unitShapeDefsTheory.is_read0_opcode_def, is_terminator_def, is_param_opcode_def,
        plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\v st. P st /\ plain_operand st v` >> reverse conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (BETA_RULE (Q.SPECL [`internal`,`compiler_label`,`P`,
        `ADD`,`[src; Lit 32w]`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.shape_step_emit_op_guarded_mode))) >>
      qexists_tac `P` >>
      simp[Abbr `P`, label_or_plain_def, lowered_inst_mode_ok_def, mk_inst_def,
        unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
        unitShapeDefsTheory.label_positions_ok_def, inst_jump_labels_ok_def,
        unitShapeDefsTheory.is_read0_opcode_def, is_terminator_def, is_param_opcode_def,
        plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >> Cases_on `src` >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  gen_tac >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_return_mode >> simp[Abbr `P`]
QED

Triviality lower_value_shaped_invoke_in_cenv:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce ty e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (lower_value cfn ce ty e)
    (\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  ho_match_mp_tac (BETA_RULE shaped_invoke_in_frame) >>
  BETA_TAC >> simp[cenv_shape_ok_stable_mode] >>
  match_mp_tac (full_beta lower_value_shaped_invoke_step) >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality compile_extract32_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_type_builtin_dispatch_body cfn ce vt ty Extract32 rt args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, type_builtin_case_def, LET_THM,
    compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  guarded_invoke_cut `internal`
    `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `src_mem`
    (simp[ci_mono_lower_value_cfn])
    (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
     qpat_assum `!e t. _ /\ _`
       (ACCEPT_TAC o Q.SPECL [`HD (args : expr list)`,`expr_type (HD args)`])) >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce` `src_pair`
    (simp[ci_mono_compile_bytestring_src])
    (invoke_shape_with_no_invokes
      (match_mp_tac (full_beta (Q.INST [
         `R` |-> `\st. cenv_shape_mode_ok F st ce`,
         `internal` |-> `internal`, `src` |-> `src_mem`]
         type_builtin_bytestring_src_shape)) >> simp[cenv_shape_ok_stable_mode])
      (simp[contained_guard `T` type_builtin_buffer_steps])) >>
  Cases_on `src_pair` >> simp_tac bool_ss [UNCURRY] >> BETA_TAC >>
  guarded_invoke_cut `internal`
    `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `off_op`
    (simp[ci_mono_lower_value_cfn])
    (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
     qpat_assum `!e t. _ /\ _`
       (ACCEPT_TAC o Q.SPECL [`EL 1 (args : expr list)`,`ty : type`])) >>
  gen_tac >> strip_tac >>
  simp_tac bool_ss [expression_result_states] >>
  fixed_guarded_invokes_tac [contained_guard `T` type_builtin_operand_steps,
    expression_result_states]
QED

Triviality compile_type_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  (`^(inst [alpha |-> ``:vyper_value list``] shaped_invoke_step)
    internal (\st. cenv_shape_mode_ok F st ce) (compile_abi_encode_args cfn ce args)
    (\vs st. cenv_shape_mode_ok F st ce) func Q` by
    (BETA_TAC >> simp_tac bool_ss [compile_abi_encode_args_def] >>
     match_mp_tac (full_beta compile_ext_call_args_shaped_invokes) >>
     rpt strip_tac >>
     qpat_assum `!e t. shape_mode_step _ _ _ _ (cfn _ t e) _ /\ _`
       (mp_tac o full_beta o Q.SPECL [`e`,`expr_type e`]) >>
     simp[])) >>
  pop_assum (assume_tac o full_beta) >>
  Cases_on `tb` >>
  PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, type_builtin_case_def, LET_THM,
    compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >| [
  (gen_tac >> strip_tac >> Cases_on `is_word_type rt` >> simp[] >>
      fixed_guarded_invokes_tac [full_beta (contained_guard `T` empty_complex_no_invoke)]),
  (gen_tac >> strip_tac >> Cases_on `type_bounds rt` >>
      simp[ci_mono_refl, added_insts_empty]),
  (gen_tac >> strip_tac >> Cases_on `type_bounds rt` >>
      simp[ci_mono_refl, added_insts_empty]),
  simp[ci_mono_refl, added_insts_empty],
  (guarded_invoke_cut `internal` `\v st. value_shape_ok st v` `arg_vv`
       (simp[]) (first_assum MATCH_ACCEPT_TAC) >>
     gen_tac >> strip_tac >>
     mp_tac (full_beta (Q.INST [`tb` |-> `Convert`,
       `cfn` |-> `\env ety e. comp_return arg_vv`]
       (contained_guard `T` contained_type_builtin_invokes_guarded))) >>
     PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, type_builtin_case_def, LET_THM] >>
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind, fragFuelTheory.comp_bind_return,
       added_insts_return_every, AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP] >>
     disch_then (mp_tac o full_beta o Q.SPEC `st0`) >>
     metis_tac[]),
  (mp_tac (full_beta compile_extract32_shaped_coverage) >>
   PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, type_builtin_case_def, LET_THM,
     compilerFirstEmissionTheory.state_pair_let_bind] >>
   CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
   disch_then ACCEPT_TAC),
  (guarded_invoke_cut `internal` `\v st. value_shape_ok st v` `arg_vv`
       (simp[]) (first_assum MATCH_ACCEPT_TAC) >>
     gen_tac >> strip_tac >>
     mp_tac (full_beta (Q.INST [`tb` |-> `AbiDecode b`,
       `cfn` |-> `\env ety e. comp_return arg_vv`]
       (contained_guard `T` contained_type_builtin_invokes_guarded))) >>
     PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, type_builtin_case_def, LET_THM] >>
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind, fragFuelTheory.comp_bind_return,
       added_insts_return_every, AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP] >>
     disch_then (mp_tac o full_beta o Q.SPEC `st1`) >>
     metis_tac[]),
  (guarded_invoke_cut `internal`
        `\vs st. cenv_shape_mode_ok F st ce` `vs`
        (simp[ci_mono_compile_abi_encode_args])
        (first_assum ACCEPT_TAC) >>
      simp[contained_guard `T` type_builtin_buffer_steps, expression_result_states])]
QED

Triviality compile_type_builtin_shaped_invokes:
  (!e t. expr_size e < list_size expr_size args ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_type_builtin_dispatch ce vt ty tb rt args)
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- (irule (cj 3 compile_expr_shape_mode) >>
      simp[supported_exprs_exists_every, EVERY_MEM, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]) >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  mp_tac (full_beta (Q.INST [
    `cfn` |-> `expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr`,
    `ce` |-> `ce`, `vt` |-> `vt`, `ty` |-> `ty`, `tb` |-> `tb`, `rt` |-> `rt`,
    `args` |-> `args`, `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`]
    compile_type_builtin_shaped_coverage)) >>
  impl_tac
  >- (simp_tac bool_ss [ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
      rpt gen_tac >>
      match_mp_tac (full_beta (cj 1 bounded_callbacks_shaped_invokes)) >>
      simp[] >> metis_tac[]) >>
  disch_tac >> rpt strip_tac >>
  qpat_assum `!s. shape_state s /\ _ ==> ci_mono _ _ /\ _`
    (qspec_then `st` (fn th =>
       SUBGOAL_THEN (fst (dest_imp (concl th)))
                    (assume_tac o CONJUNCT2 o MATCH_MP th))) >>
  gvs[]
QED

Triviality compile_type_builtin_expr_shaped_invokes:
  (!e t. expr_size e < expr_size (TypeBuiltin ann tb rt args) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (TypeBuiltin ann tb rt args))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp_tac (srw_ss()) [compile_expr_body_def, type_child_callback_def, expr_type_def, LET_THM,
    expr_builtin_dispatch_bound] >>
  mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `vt` |-> `ann`,
    `ty` |-> `ty`, `tb` |-> `tb`, `rt` |-> `rt`, `args` |-> `args`,
    `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`]
    compile_type_builtin_shaped_invokes)) >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >>
      `expr_size e < expr_size (TypeBuiltin ann tb rt args)` by
        metis_tac[expr_builtin_dispatch_bound, arithmeticTheory.LESS_TRANS] >>
      qpat_assum `!e t. _ ==> _` (qspecl_then [`e`,`t`] mp_tac) >> simp[]) >>
  disch_then (ACCEPT_TAC o CONJUNCT2)
QED

Triviality compile_attribute_expr_shaped_invokes:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty base_e) (\v st. value_shape_ok st v) func Q ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (Attribute ann base_e fld))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp_tac (srw_ss()) [compile_expr_body_def, expr_type_def, LET_THM] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `compile_attribute cfn ce ann ty base_e fld st = (x,next)` >>
  irule (full_beta (INST_TYPE [alpha |-> ``:type``] compile_attribute_shaped_invoke_coverage)) >>
  asm_rewrite_tac [] >>
  qexistsl_tac [`base_e`,`ce`,`cfn`,`fld`,`func`,`internal`,`ann`,`ty`,`x`] >>
  asm_rewrite_tac [] >>
  `cfn ce ty base_e = compile_expr ce ty base_e` by
    (simp[Abbr `cfn`, FUN_EQ_THM, expr_child_callback_def]) >>
  asm_rewrite_tac []
QED

Triviality compile_struct_expr_shaped_invokes:
  (!e t. expr_size e < expr_size (StructLit ann name fields) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (StructLit ann name fields))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt strip_tac >>
  drule_at (Pat `compile_expr_body _ _ _ _ _ _ _ = _`)
    (full_beta compile_struct_literal_shaped_invokes) >>
  asm_rewrite_tac [] >>
  disch_then match_mp_tac >> qexistsl_tac [`internal`,`func`] >>
  asm_rewrite_tac [] >> rpt gen_tac >> disch_tac >>
  match_mp_tac (full_beta (cj 1 bounded_callbacks_shaped_invokes)) >>
  `expr_size e < expr_size (StructLit ann name fields)` by
    metis_tac[expr_struct_field_bound] >>
  qpat_assum `!child t. _ ==> _`
    (qspecl_then [`e`,`expr_type e`] mp_tac) >>
  asm_simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL]
QED

Triviality compile_pop_expr_shaped_invokes:
  (!e t. expr_size e < expr_size (Pop ann target) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (Pop ann target))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qabbrev_tac `cfn = expr_child_callback
    (expr_size (Pop ann target) + cenv_defaults_size ce) compile_expr` >>
  match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`]
    compile_pop_invoke_coverage)) >>
  mp_tac (full_beta (Q.INST [`R` |-> `\e:expr. F`, `cfn` |-> `cfn`,
    `ce` |-> `ce`, `func` |-> `func`, `Q` |-> `Q`, `internal` |-> `internal`]
    compile_target_reference_shaped_invokes)) >>
  impl_tac
  >- (simp_tac bool_ss [Abbr `cfn`, ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
      qx_genl_tac [`env`,`t`,`child`] >> strip_tac >>
      qabbrev_tac `bound = expr_size (Pop ann target) + cenv_defaults_size ce` >>
      Cases_on `expr_size child + cenv_defaults_size env < bound`
      >- (`expr_child_callback bound compile_expr env t child = compile_expr env t child` by
            simp[FUN_EQ_THM, expr_child_callback_def] >>
          asm_rewrite_tac [] >> irule (cj 1 compile_expr_shape_mode) >> simp[]) >>
      `expr_child_callback bound compile_expr env t child = invalid_expr_call (expr_type child)` by
        simp[FUN_EQ_THM, expr_child_callback_def] >>
      asm_rewrite_tac [] >>
      MATCH_ACCEPT_TAC (CONJUNCT1 (full_beta invalid_expr_shaped_invokes))) >>
  impl_tac
  >- (simp_tac bool_ss [supported_exists_false, Abbr `cfn`] >>
      rpt gen_tac >> match_mp_tac (full_beta (cj 1 bounded_callbacks_shaped_invokes)) >>
      qpat_assum `!e t. _ ==> _` (qspecl_then [`e`,`ty`] mp_tac) >>
      simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL] >> metis_tac[]) >>
  disch_then (qspec_then `target` mp_tac) >>
  simp[expr_shape_root_mode_dynamic, supported_target_exists_indices,
       supported_exprs_exists_every, EVERY_MEM, dynamic_raw_expr_shape, supported_exists_false] >>
  metis_tac[]
QED

Triviality compile_single_call_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. MEM e args ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type)
      (if destruct then SelfDestructTarget else RawRevert) args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `destruct` >> namedCases_on `args` ["", "e tail"] >>
  TRY (Cases_on `tail`) >>
  simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  simp_tac bool_ss [expression_result_states] >>
  TRY (gen_tac >> strip_tac >> fixed_guarded_invokes_tac [] >> NO_TAC) >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `op`
    (simp[ci_mono_lower_value_cfn])
    (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
      qpat_assum `!e t. MEM e _ ==> _`
        (fn th => match_mp_tac th >> simp[])) >>
  gen_tac >> strip_tac >>
  fixed_guarded_invokes_tac [compile_raw_revert_def, compile_selfdestruct_def]
QED

Triviality lower_value_shaped_invoke_keeps_cenv:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce ty e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (lower_value cfn ce ty e)
    (\op st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_tac >>
  ho_match_mp_tac (full_beta (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `Post` |-> `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op`]
    (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_step_conseq))) >>
  BETA_TAC >> simp[] >>
  match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >> first_assum ACCEPT_TAC
QED

fun guarded_cenv_value_cut name =
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce` name
    (simp[ci_mono_lower_value_cfn])
    (match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >>
     qpat_assum `!e t. _ ==> _` (fn th => match_mp_tac th >> simp[]));

Triviality compile_send_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. MEM e args ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) (Send has_gas) args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  namedCases_on `args` ["", "addr_e tail"]
  >- (simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      gen_tac >> strip_tac >> fixed_guarded_invokes_tac []) >>
  namedCases_on `tail` ["", "val_e gas_es"]
  >- (simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      gen_tac >> strip_tac >> fixed_guarded_invokes_tac []) >>
  reverse (Cases_on `LENGTH gas_es = (if has_gas then 1 else 0)`)
  >- (asm_simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      gen_tac >> strip_tac >> fixed_guarded_invokes_tac []) >>
  Cases_on `has_gas` >> gvs[LENGTH_EQ_1] >>
  simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  guarded_cenv_value_cut `addr_op` >>
  guarded_cenv_value_cut `val_op` >>
  TRY (guarded_cenv_value_cut `gas_op`) >>
  gen_tac >> strip_tac >> fixed_guarded_invokes_tac [compile_send_def]
QED

Triviality compile_raw_log_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. MEM e args \/ MEM e (FLAT (MAP raw_log_topic_exprs args)) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) RawLog args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  namedCases_on `args` ["", "topics_e rest"] >>
  TRY (namedCases_on `rest` ["", "data_e tail"]) >>
  TRY (Cases_on `tail`) >>
  simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  TRY (gen_tac >> strip_tac >> fixed_guarded_invokes_tac [] >> NO_TAC) >>
  guarded_invoke_cut `internal` `\vs st. cenv_shape_mode_ok F st ce` `topic_ops`
    (simp[ci_mono_compile_multi_exprs])
    (ho_match_mp_tac (full_beta (Q.INST [
       `P` |-> `\st. cenv_shape_mode_ok F st ce`,
       `Post` |-> `\vs st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vs`]
       (INST_TYPE [alpha |-> ``:operand list``] shaped_invoke_step_conseq))) >>
     BETA_TAC >> simp[] >>
     ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     BETA_TAC >> simp[cenv_shape_ok_stable_mode] >>
     match_mp_tac (full_beta compile_multi_exprs_shaped_invoke_step) >>
     gen_tac >> strip_tac >>
     first_assum MATCH_MP_TAC >>
     simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  Cases_on `expr_type data_e = BaseT (BytesT (Fixed 32))` >>
  asm_simp_tac bool_ss [COND_CLAUSES]
  >- (guarded_invoke_cut `internal` `\buf st. cenv_shape_mode_ok F st ce` `tmp`
        (simp[ci_mono_compile_alloc_buffer])
        (invoke_shape_with_no_invokes
          (mp_tac (full_beta (Q.INST [`VP` |-> `K T`, `R` |-> `\st. cenv_shape_mode_ok F st ce`,
             `static` |-> `F`, `internal` |-> `internal`, `nbytes` |-> `32`]
             compile_alloc_buffer_shape_framed_mode)) >>
           simp[cenv_shape_ok_stable_mode, shape_mode_step_def] >>
           metis_tac[])
          (simp[fixed_emit_no_invoke])) >>
      guarded_cenv_value_cut `value` >>
      gen_tac >> strip_tac >> fixed_guarded_invokes_tac []) >>
  guarded_cenv_value_cut `data` >>
  gen_tac >> strip_tac >> fixed_guarded_invokes_tac []
QED

val invoke_kwarg_shape = inst [alpha |-> ``:operand # type``] shaped_invoke_step;
val invoke_kwargs_guard = inst [alpha |-> ``:operand option # operand option # (operand # type) option``]
  shape_guarded_invokes;

Triviality compile_ext_kwarg_shaped_invokes:
  (!t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^invoke_kwarg_shape internal (\st. cenv_shape_mode_ok F st ce)
    (compile_ext_call_kwarg cfn ce rt k e) (\v st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_ext_call_kwarg_def, LET_THM] >>
  IF_CASES_TAC >> PURE_REWRITE_TAC [COND_CLAUSES] >> BETA_TAC
  >- (invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `vv`
        (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
         BETA_TAC >> simp[cenv_shape_ok_stable_mode] >>
         qpat_assum `!t. _ /\ _` (qspec_then `expr_type e` mp_tac) >> simp[]) >>
      invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `op`
        (invoke_shape_with_no_invokes
          (mp_tac (full_beta (Q.INST [
             `VP` |-> `K T`, `R` |-> `\st:compile_state. T`, `static` |-> `F`,
             `cenv` |-> `ce`, `ty` |-> `lowered_value_type ce e`,
             `vv` |-> `vv`, `internal` |-> `internal`]
             compile_materialize_vv_shape_under_mode)) >>
           simp[shape_mode_stable_def])
          (simp[materialization_no_invoke])) >>
      simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty]) >>
  invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce` `op`
    (match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >>
      first_assum MATCH_ACCEPT_TAC) >>
  simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty]
QED

Triviality compile_ext_kwargs_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) ==>
  !ks es.
    (!e t. MEM e es ==>
      ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
        (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
    ^invoke_kwargs_guard (\st. cenv_shape_mode_ok F st ce) func Q
      (compile_ext_call_kwargs cfn ce rt ks es)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- (simp[compile_ext_call_kwargs_def, added_insts_return_every]) >>
  gen_tac >> Cases
  >- simp[compile_ext_call_kwargs_def, added_insts_return_every] >>
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [compile_ext_call_kwargs_def] >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce` `op_ty`
    (simp[ci_mono_compile_ext_call_kwarg])
    (match_mp_tac (full_beta compile_ext_kwarg_shaped_invokes) >>
     gen_tac >> first_assum MATCH_MP_TAC >> simp[]) >>
  PairCases_on `op_ty` >> simp_tac bool_ss [UNCURRY] >> BETA_TAC >>
  gen_tac >> strip_tac >>
  ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >>
  conj_tac
  >- (rename1 `compile_ext_call_kwargs cfn ce rt ks es st` >>
      qpat_assum `!es. _ ==> !st. _` (qspec_then `es` mp_tac) >>
      impl_tac >- metis_tac[MEM] >>
      disch_then (qspec_then `st` mp_tac) >> simp[]) >>
  simp[FORALL_PROD, added_insts_return_every]
QED

fun discharge_shaped_kwargs ret arg_list stmt =
  (mp_tac (full_beta (Q.INST [
    `cfn` |-> `cfn`, `ce` |-> `ce`, `func` |-> `func`,
    `Q` |-> `Q`, `internal` |-> `internal`, `rt` |-> ret]
    compile_ext_kwargs_shaped_coverage)) >>
   impl_tac >- first_assum ACCEPT_TAC >>
   disch_then (qspecl_then arg_list mp_tac) >>
   impl_tac >- (rpt gen_tac >> strip_tac >> first_assum MATCH_MP_TAC >>
     simp[] >> metis_tac[MEM_DROP_IMP, MEM]) >>
   disch_then (qspec_then stmt mp_tac) >> simp[]);

Triviality compile_ext_call_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. MEM e args ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) (ExtCall static skip (name,tys,ret) opts) args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  namedCases_on `args` ["", "addr_e rest"] >>
  simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  BETA_TAC
  >- (gen_tac >> strip_tac >> fixed_guarded_invokes_tac []) >>
  guarded_cenv_value_cut `addr_op` >>
  guarded_invoke_cut `internal` `\vs st. cenv_shape_mode_ok F st ce` `arg_vals`
    (simp[ci_mono_compile_ext_call_args])
    (match_mp_tac (full_beta compile_ext_call_args_shaped_invokes) >>
     gen_tac >> strip_tac >> first_assum MATCH_MP_TAC >> simp[] >> metis_tac[MEM_TAKE]) >>
  gen_tac >> strip_tac >>
  ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >> conj_tac
  >- (rename1 `compile_ext_call_kwargs cfn ce ret opts _ mid` >>
      discharge_shaped_kwargs `ret` [`opts`,`DROP (LENGTH (tys:type list)) rest`] `mid`) >>
  simp_tac bool_ss [FORALL_PROD, LET_THM] >> BETA_TAC >>
  qx_genl_tac [`value_opt`, `gas_opt`, `default_opt`, `mid`] >>
  Cases_on `default_opt` >> TRY (PairCases_on `x`) >>
  Cases_on `ret = NoneT` >> Cases_on `gas_opt` >>
  asm_simp_tac (srw_ss()) [] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  invoke_free_steps_tac [ext_call_finish_no_invoke, ci_mono_refl, added_insts_empty]
QED

Triviality bytestring_src_bind:
  comp_bind (emit_op MLOAD [src]) (\len.
    comp_bind (emit_op ADD [src; Lit 32w]) (\ptr. k len ptr)) =
  comp_bind (compile_bytestring_src src) (UNCURRY k)
Proof
  simp[compile_bytestring_src_def, comp_bind_assoc, fragFuelTheory.comp_bind_return]
QED

Triviality gas_projection_bind:
  k (FST (emit_op GAS [] st)) (SND (emit_op GAS [] st)) =
  comp_bind (emit_op GAS []) k st
Proof
  Cases_on `emit_op GAS [] st` >> simp[comp_bind_def]
QED

val raw_call_kws_and_finish_tac =
  gen_tac >> strip_tac >>
  ho_match_mp_tac (GEN_ALL compile_bind_guarded_invoke_tail) >> conj_tac
  >- (rename1 `compile_ext_call_kwargs cfn ce NoneT flags.rcf_kws es mid` >>
      discharge_shaped_kwargs `NoneT` [`flags.rcf_kws`,`es`] `mid`) >>
  simp_tac bool_ss [FORALL_PROD, LET_THM] >> BETA_TAC >>
  qx_genl_tac [`value_opt`, `gas_opt`, `default_opt`, `mid`] >>
  Cases_on `flags.rcf_max_outsize = 0` >> Cases_on `gas_opt` >>
  asm_simp_tac (srw_ss()) [] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  Ho_Rewrite.PURE_REWRITE_TAC [gas_projection_bind] >>
  rpt (FIRST [
    irule added_insts_bind_every >> conj_tac,
    CHANGED_TAC (simp_tac bool_ss [FORALL_PROD, UNCURRY]),
    gen_tac,
    CHANGED_TAC (simp[fixed_emit_no_invoke, raw_call_fixed_steps_no_invoke,
      ci_mono_refl, added_insts_empty])]);

Triviality compile_raw_call_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. MEM e args ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type)
      (if from_calldata then RawCallCalldataTarget flags else RawCallTarget flags) args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `from_calldata` >> namedCases_on `args` ["", "addr_e es"]
  >- (simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      BETA_TAC >> gen_tac >> strip_tac >> fixed_guarded_invokes_tac [])
  >- (simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      BETA_TAC >> guarded_cenv_value_cut `addr_op` >> raw_call_kws_and_finish_tac)
  >- (simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      BETA_TAC >> gen_tac >> strip_tac >> fixed_guarded_invokes_tac [])
  >- (namedCases_on `es` ["", "data_e es"] >>
      simp_tac (srw_ss()) [compile_call_def, LET_THM] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      BETA_TAC
      >- (gen_tac >> strip_tac >> fixed_guarded_invokes_tac []) >>
      guarded_cenv_value_cut `addr_op` >>
      guarded_invoke_cut `internal`
        `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `data`
        (simp[ci_mono_lower_value_cfn])
        (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
         first_assum MATCH_MP_TAC >> simp[]) >>
      CONV_TAC (TOP_DEPTH_CONV ETA_CONV) >>
      Ho_Rewrite.PURE_REWRITE_TAC [bytestring_src_bind] >>
      guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce` `src_pair`
        (simp[ci_mono_compile_bytestring_src])
        (invoke_shape_with_no_invokes
          (match_mp_tac (full_beta (Q.INST [
            `R` |-> `\st. cenv_shape_mode_ok F st ce`, `internal` |-> `internal`,
            `src` |-> `data`] type_builtin_bytestring_src_shape)) >>
           simp[cenv_shape_ok_stable_mode])
          (simp[contained_guard `T` type_builtin_buffer_steps])) >>
      PairCases_on `src_pair` >> simp_tac bool_ss [UNCURRY] >> BETA_TAC >>
      raw_call_kws_and_finish_tac)
QED

Triviality compile_create_salt_shaped_invokes:
  (!e. salt = SOME e ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:operand option``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_create_salt cfn ce salt)
    (\v st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Cases_on `salt`
  >- simp[compile_create_salt_def, shape_mode_step_def, comp_return_def,
          shape_extends_refl_mode, added_insts_empty] >>
  simp_tac (srw_ss()) [compile_create_salt_def] >> disch_tac >>
  invoke_shape_bind `\v st. cenv_shape_mode_ok F st ce` `v`
    (match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >>
     first_assum ACCEPT_TAC) >>
  simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty]
QED

Triviality compile_noncreate_external_shaped_coverage:
  (!ann id. target <> IntCall ann id) /\
  (!kind salt rof order. target <> CreateTarget kind salt rof order) /\
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. MEM e args \/
     (target = RawLog /\ MEM e (FLAT (MAP raw_log_topic_exprs args))) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) target args (dflt:expr option))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Cases_on `target` >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  FIRST [
    match_mp_tac (full_beta compile_send_shaped_coverage),
    match_mp_tac (full_beta compile_raw_log_shaped_coverage),
    match_mp_tac (full_beta (SIMP_RULE bool_ss []
      (Q.INST [`destruct` |-> `T`] compile_single_call_shaped_coverage))),
    match_mp_tac (full_beta (SIMP_RULE bool_ss []
      (Q.INST [`destruct` |-> `F`] compile_single_call_shaped_coverage))),
    match_mp_tac (full_beta (SIMP_RULE bool_ss []
      (Q.INST [`from_calldata` |-> `T`] compile_raw_call_shaped_coverage))),
    match_mp_tac (full_beta (SIMP_RULE bool_ss []
      (Q.INST [`from_calldata` |-> `F`] compile_raw_call_shaped_coverage))),
    (qmatch_goalsub_rename_tac `ExtCall _ _ signature_parts _` >>
     PairCases_on `signature_parts` >>
     match_mp_tac (full_beta compile_ext_call_shaped_coverage))] >>
  asm_simp_tac bool_ss [] >> metis_tac[]
QED

Triviality compile_noncreate_call_expr_shaped_invokes:
  (!ann id. target <> IntCall ann id) /\
  (!kind salt rof order. target <> CreateTarget kind salt rof order) /\
  (!e t. expr_size e < expr_size (Call ann target args dflt) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (Call ann target args dflt))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_REWRITE_TAC [compile_expr_call] >>
  mp_tac (full_beta (Q.INST [
    `cfn` |-> `compile_expr`, `ce` |-> `ce`, `rt` |-> `ann`, `ty` |-> `ty`,
    `target` |-> `target`, `args` |-> `args`, `dflt` |-> `dflt`,
    `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`]
    compile_noncreate_external_shaped_coverage)) >>
  impl_tac
  >- (asm_simp_tac bool_ss [cj 1 compile_expr_ci_mono] >>
      rpt gen_tac >> strip_tac >> first_assum MATCH_MP_TAC >>
      irule call_callback_child_bound >>
      Cases_on `dflt` >> simp[call_callback_children_def]) >>
  rpt strip_tac >>
  qpat_assum `!s. shape_state s /\ _ ==> ci_mono _ _ /\ _`
    (qspec_then `st` mp_tac) >>
  asm_simp_tac bool_ss [SND] >> metis_tac[SND]
QED
val scalar_builtin_dispatch = ``\bi.
  case bi of Bop _ => F | BoolChain _ _ => F | Concat _ => F | Slice _ => F
    | MakeArray _ _ => F | _ => T``;

val unrestricted_value_cut =
  guarded_invoke_cut_step `internal` `\v st. cenv_shape_mode_ok F st ce`
    (simp[ci_mono_lower_value_cfn])
    (match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >>
     first_assum MATCH_ACCEPT_TAC) >> gen_tac;

Triviality cenv_expr_shaped:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce ty e) (\v st. value_shape_ok st v) func Q ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce ty e) (\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      first_assum (irule_at Any) >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce` >> simp[cenv_shape_ok_stable_mode]) >>
  first_assum ACCEPT_TAC
QED

val unrestricted_expr_cut =
  guarded_invoke_cut_step `internal`
    `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v`
    (simp[])
    (match_mp_tac (full_beta cenv_expr_shaped) >> first_assum MATCH_ACCEPT_TAC) >> gen_tac;

Triviality unwrap_value_shaped_invokes:
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ value_shape_ok st vv) (unwrap_value ce vv)
    (\op st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  invoke_shape_with_no_invokes
    (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
     irule_at Any (Q.SPECL [`ce`,`vv`,`internal`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] unwrap_value_shape_mode)) >>
     qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
     simp[cenv_shape_ok_stable_mode])
    (BETA_TAC >> simp[ci_mono_unwrap_value, staging_steps_no_invoke,
      no_invoke_steps_imply_contained])
QED

val unrestricted_unwrap_cut =
  guarded_invoke_cut_step `internal` `\op st. cenv_shape_mode_ok F st ce`
    (simp[ci_mono_unwrap_value])
    (MATCH_ACCEPT_TAC (full_beta unwrap_value_shaped_invokes)) >> gen_tac;

Triviality shape_guarded_from_step:
  (!st. ci_mono st (SND (m st))) /\
  ^shaped_invoke_step internal P m Post func Q ==>
  ^shape_guarded_invokes P func Q m
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qx_gen_tac `st` >> strip_tac >>
  conj_tac >- simp[] >> Cases_on `m st` >> gvs[]
QED

fun no_callback_goal (asms, goal) =
  let val callback = mk_var ("cfn",
      ``:compile_env -> type -> expr -> compile_state -> vyper_value # compile_state``)
  in if free_in callback goal then NO_TAC (asms, goal) else ALL_TAC (asms, goal) end;

fun guarded_fixed_tail rules =
  no_callback_goal >> gen_tac >> strip_tac >> fixed_guarded_invokes_tac rules;

Triviality compile_scalar_builtin_shaped_coverage:
  ^scalar_builtin_dispatch bi /\
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> Cases_on `bi` >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  simp_tac (srw_ss()) [compile_builtin_dispatch_body_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  TRY (rename1 `compile_acc cfn ce _ item _` >> Cases_on `item` >>
    simp_tac (srw_ss()) [compile_acc_def, LET_THM] >>
    PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC) >>
  rpt (FIRST [
    CHANGED_TAC (CONV_TAC (DEPTH_CONV ETA_CONV)),
    unrestricted_value_cut,
    unrestricted_expr_cut,
    unrestricted_unwrap_cut,
    split_compiler_result_case >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC,
    CHANGED_TAC (simp_tac bool_ss [expression_result_states]),
    guarded_fixed_tail (contained_guard `T` contained_scalar_builtin_steps_guarded ::
      builtin_dispatch_steps),
    IF_CASES_TAC >> asm_simp_tac bool_ss [COND_CLAUSES]]) >>
  match_mp_tac (full_beta (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce`,
    `Post` |-> `\op st. cenv_shape_mode_ok F st ce`, `internal` |-> `internal`]
    (INST_TYPE [alpha |-> ``:operand``] shape_guarded_from_step))) >>
  conj_tac >- simp[ci_mono_lower_value_cfn] >>
  match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >>
  first_assum MATCH_ACCEPT_TAC
QED

Triviality compile_make_array_elems_shaped_invokes:
  (!e. MEM e es ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  !idx. ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st buf)
    (compile_make_array_elems cfn ce es elem_ty elem_size has_len buf idx)
    (\v st. plain_operand st v) func Q
Proof
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ plain_operand st buf` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[buf]`) >>
  BETA_TAC >> Induct_on `es`
  >- (simp[compile_make_array_elems_def] >> conj_tac
      >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, Abbr `P`] >>
      simp[comp_return_def, added_insts_empty]) >>
  gen_tac >> simp[compile_make_array_elems_def, LET_THM] >> strip_tac >> gen_tac >>
  invoke_shape_bind `\v st. P st /\ value_shape_ok st v` `vv`
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     asm_simp_tac bool_ss [] >> simp[Abbr `P`]) >>
  collection_element_store_tac () >>
  PURE_REWRITE_TAC [ETA_AX] >>
  qpat_assum `_ ==> !idx. shape_mode_step _ _ _ P _ _ /\ _` mp_tac >>
  impl_tac >- metis_tac[] >>
  disch_then (irule o BETA_RULE)
QED

Triviality compile_make_tuple_shaped_invokes:
  (!e. MEM e es ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  !tys off. ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st buf)
    (compile_make_tuple cfn ce es tys buf off)
    (\v st. plain_operand st v) func Q
Proof
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ plain_operand st buf` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[buf]`) >>
  BETA_TAC >> Induct_on `es`
  >- (simp[compile_make_tuple_def] >> rpt gen_tac >> conj_tac
      >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, Abbr `P`] >>
      simp[comp_return_def, added_insts_empty]) >>
  gen_tac >> simp_tac (srw_ss()) [] >> strip_tac >> Cases >>
  simp[compile_make_tuple_def, LET_THM] >>
  TRY (rpt gen_tac >> conj_tac
       >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, Abbr `P`] >>
       simp[comp_return_def, added_insts_empty] >> NO_TAC) >>
  rpt gen_tac >>
  invoke_shape_bind `\v st. P st /\ value_shape_ok st v` `vv`
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     asm_simp_tac bool_ss [] >> simp[Abbr `P`]) >>
  collection_element_store_tac () >>
  PURE_REWRITE_TAC [ETA_AX] >>
  qpat_assum `_ ==> !tys off. shape_mode_step _ _ _ P _ _ /\ _` mp_tac >>
  impl_tac >- metis_tac[] >>
  disch_then (irule o BETA_RULE)
QED

Triviality no_invoke_mstore_shaped:
  shape_mode_stable F P /\ (!st. P st ==> EVERY (plain_operand st) [dst;src]) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal P
    (emit_void MSTORE [dst;src]) (\u st. P st) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!st id. P st /\ EVERY (plain_operand st) [dst;src] ==>
       lowered_inst_mode_ok F internal (mk_inst id MSTORE [dst;src] [])` by
    (Cases_on `dst` >> Cases_on `src` >>
     simp[lowered_inst_mode_ok_def, mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def,
       unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
       inst_jump_labels_ok_def, unitShapeDefsTheory.is_read0_opcode_def, is_terminator_def,
       is_param_opcode_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  `shape_mode_step F internal compiler_label
     (\st. P st /\ EVERY (plain_operand st) [dst;src])
     (emit_void MSTORE [dst;src]) (\u st. P st)` by
    (irule loweringShapePropsTheory.shape_step_emit_void_plain_mode >> fs[] >> first_assum ACCEPT_TAC) >>
  invoke_shape_with_no_invokes
    (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     first_assum (irule_at Any) >> fs[])
    (simp[fixed_emit_no_invoke])
QED

Triviality compile_make_array_shaped_invokes:
  (!e. MEM e es ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st buf)
    (compile_make_array cfn ce es elem_ty elem_size has_len buf)
    (\v st. plain_operand st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ plain_operand st buf` >>
  `shape_mode_stable F P` by
    (simp[Abbr `P`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[buf]`) >>
  `^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal P
     (if has_len then emit_void MSTORE [buf; Lit (n2w (LENGTH es))] else comp_return ())
     (\u st. P st) func Q` by
    (BETA_TAC >> Cases_on `has_len` >> simp_tac bool_ss [COND_CLAUSES] >>
     FIRST [
       match_mp_tac (full_beta no_invoke_mstore_shaped) >>
       conj_tac >- first_assum ACCEPT_TAC >>
       simp[Abbr `P`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def],
       simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty]]) >>
  REWRITE_TAC [compile_make_array_def, comp_ignore_bind_def] >>
  fold_invoke_frame `P` >>
  invoke_shape_bind `\u st. P st` `unused` (first_assum (ACCEPT_TAC o full_beta)) >>
  simp_tac bool_ss [Abbr `P`] >>
  mp_tac (full_beta (Q.INST [`has_len` |-> `has_len`]
    compile_make_array_elems_shaped_invokes)) >>
  impl_tac >- first_assum MATCH_ACCEPT_TAC >>
  disch_then (qspec_then `0:num` MATCH_ACCEPT_TAC)
QED

fun guarded_alloc_cut frame name =
  guarded_invoke_cut `internal`
    `\buf st. ^(Term frame) st /\ plain_operand st buf.buf_operand` name
    (simp[ci_mono_compile_alloc_buffer])
    (invoke_shape_with_no_invokes
      (match_mp_tac (full_beta (Q.INST [
         `R` |-> frame, `static` |-> `F`]
         compile_alloc_buffer_shape_framed_mode)) >> simp[cenv_shape_ok_stable_mode])
      (simp[fixed_emit_no_invoke]));

Triviality compile_make_array_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty (MakeArray elem_ty_opt bound) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `elem_ty_opt` >>
  simp_tac (srw_ss()) [compile_builtin_dispatch_body_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  guarded_alloc_cut `\st. cenv_shape_mode_ok F st ce` `alloc` >>
  PURE_REWRITE_TAC [expression_result_states] >>
  match_mp_tac (full_beta (Q.INST [
    `P` |-> `\st. cenv_shape_mode_ok F st ce /\ plain_operand st alloc.buf_operand`,
    `Post` |-> `\op st. plain_operand st op`, `internal` |-> `internal`]
    (INST_TYPE [alpha |-> ``:operand``] shape_guarded_from_step))) >>
  (conj_tac >- simp[ci_mono_compile_make_array_cfn, ci_mono_compile_make_tuple_cfn])
  >- (mp_tac (full_beta (Q.INST [`es` |-> `args`, `buf` |-> `alloc.buf_operand`]
        compile_make_tuple_shaped_invokes)) >>
      impl_tac >- (gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC) >>
      disch_then (qspecl_then [`tuple_literal_types rt args`,`0:num`] MATCH_ACCEPT_TAC)) >>
  match_mp_tac (full_beta compile_make_array_shaped_invokes) >>
  gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC
QED

fun slice_cenv_operands_and_finish () =
  rpt (FIRST [CHANGED_TAC (CONV_TAC (DEPTH_CONV ETA_CONV)), unrestricted_value_cut]) >>
  gen_tac >> strip_tac >> fixed_guarded_invokes_tac (expression_result_states :: builtin_dispatch_steps);

Triviality compile_slice_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty (Slice max_len) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_builtin_dispatch_body_def, builtin_case_def, LET_THM] >>
  Cases_on `is_self_code (HD args)` >> asm_simp_tac bool_ss [COND_CLAUSES]
  >- (PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
      slice_cenv_operands_and_finish ()) >>
  Cases_on `is_extcode (HD args)` >> asm_simp_tac bool_ss [COND_CLAUSES]
  >- (PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
      slice_cenv_operands_and_finish ()) >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  guarded_invoke_cut `internal`
    `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` `src`
    (simp[ci_mono_lower_value_cfn])
    (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
     first_assum MATCH_ACCEPT_TAC) >>
  Cases_on `is_bytestring_type (expr_type (HD args))` >>
  asm_simp_tac bool_ss [COND_CLAUSES]
  >- (CONV_TAC (TOP_DEPTH_CONV ETA_CONV) >>
      Ho_Rewrite.PURE_REWRITE_TAC [bytestring_src_bind] >>
      guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce` `src_pair`
        (simp[ci_mono_compile_bytestring_src])
        (invoke_shape_with_no_invokes
          (match_mp_tac (full_beta (Q.INST [
            `R` |-> `\st. cenv_shape_mode_ok F st ce`, `internal` |-> `internal`,
            `src` |-> `src`] type_builtin_bytestring_src_shape)) >>
           simp[cenv_shape_ok_stable_mode])
          (simp[contained_guard `T` type_builtin_buffer_steps])) >>
      PairCases_on `src_pair` >> simp_tac bool_ss [UNCURRY] >> BETA_TAC >>
      slice_cenv_operands_and_finish ()) >>
  qabbrev_tac `R = \st. cenv_shape_mode_ok F st ce /\ plain_operand st src` >>
  `shape_mode_stable F R` by
    (simp[Abbr `R`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[src]`) >>
  fold_invoke_frame `R` >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_alloc_cut `R : compile_state -> bool` `tmp` >>
  qabbrev_tac `TmpFrame = \st. R st /\ plain_operand st tmp.buf_operand` >>
  `shape_mode_stable F TmpFrame` by
    (simp[Abbr `TmpFrame`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[] >> plain_invoke_frame_tac `[tmp.buf_operand]`) >>
  fold_invoke_frame `TmpFrame` >>
  guarded_invoke_cut `internal` `\u st. cenv_shape_mode_ok F st ce` `stored`
    (simp[fixed_emit_no_invoke])
    (match_mp_tac (full_beta (Q.INST [
       `P` |-> `TmpFrame`, `P'` |-> `TmpFrame`, `Post` |-> `\u:unit st. TmpFrame st`,
       `Post'` |-> `\u:unit st. cenv_shape_mode_ok F st ce`]
       (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_conseq))) >>
     conj_tac
     >- (match_mp_tac (full_beta no_invoke_mstore_shaped) >>
         conj_tac >- first_assum ACCEPT_TAC >>
         simp[Abbr `TmpFrame`, Abbr `R`]) >>
     simp[Abbr `TmpFrame`, Abbr `R`]) >>
  slice_cenv_operands_and_finish ()
QED

Triviality create_proxy_buf_shaped_invokes:
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st target)
    (compile_create_proxy_buf target)
    (\op st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  invoke_shape_with_no_invokes
    (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
     irule_at Any (Q.INST [`static` |-> `F`] compile_create_proxy_buf_shape_mode) >>
     qexists_tac `\st. cenv_shape_mode_ok F st ce` >> simp[cenv_shape_ok_stable_mode])
    (simp[create_fixed_steps_no_invoke])
QED

fun guarded_create_salt_cut () =
  guarded_invoke_cut `internal` `\salt st. cenv_shape_mode_ok F st ce` `salt`
    (simp[ci_mono_compile_create_salt])
    (match_mp_tac (full_beta compile_create_salt_shaped_invokes) >>
     gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC);

Triviality compile_create_proxy_copy_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) (CreateTarget
      (if proxy then CreateMinimalProxy else CreateCopyOf) has_salt rof order) args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `proxy` >> namedCases_on `args` ["", "target_e tail"] >>
  TRY (namedCases_on `tail` ["", "value_e rest"]) >>
  simp_tac (srw_ss()) [compile_call_def, expression_result_states,
    compile_create_call_def, LET_THM, comp_ignore_bind_def] >>
  TRY (guarded_fixed_tail [] >> NO_TAC) >>
  IF_CASES_TAC >> asm_simp_tac bool_ss [COND_CLAUSES] >>
  TRY (guarded_fixed_tail [] >> NO_TAC) >>
  CONV_TAC (DEPTH_CONV ETA_CONV)
  >- (guarded_invoke_cut `internal`
        `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` `target`
        (simp[ci_mono_lower_value_cfn])
        (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
         first_assum MATCH_ACCEPT_TAC) >>
      qabbrev_tac `R = \st. cenv_shape_mode_ok F st ce /\ plain_operand st target` >>
      `shape_mode_stable F R` by
        (simp[Abbr `R`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
         simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[target]`) >>
      fold_invoke_frame `R` >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      guarded_invoke_cut `internal` `\op st. R st` `value`
        (simp[ci_mono_lower_value_cfn])
        (match_mp_tac (full_beta (Q.INST [
           `P` |-> `R`, `P'` |-> `R`, `Post` |-> `\op st. R st /\ cenv_shape_mode_ok F st ce`,
           `Post'` |-> `\op st. R st`]
           (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_step_conseq))) >>
         conj_tac
         >- (match_mp_tac (full_beta (Q.INST [`R` |-> `R`, `ce` |-> `ce`,
               `Post` |-> `\op st. cenv_shape_mode_ok F st ce`]
               (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_in_frame))) >>
             conj_tac
             >- (match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >>
                 first_assum MATCH_ACCEPT_TAC) >>
             simp[Abbr `R`]) >>
         simp[]) >>
      simp_tac bool_ss [Abbr `R`] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      guarded_invoke_cut `internal` `\op st. cenv_shape_mode_ok F st ce` `buf`
        (simp[ci_mono_compile_create_proxy_buf])
        (MATCH_ACCEPT_TAC (full_beta create_proxy_buf_shaped_invokes)) >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      guarded_create_salt_cut () >>
      guarded_fixed_tail [create_fixed_steps_no_invoke]) >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_create_salt_cut () >>
  guarded_fixed_tail [create_fixed_steps_no_invoke]
QED

val scalar_emission_shape_rules =
  [lowered_inst_mode_ok_def, mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def,
   unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
   inst_jump_labels_ok_def, unitShapeDefsTheory.is_read0_opcode_def, is_terminator_def,
   is_param_opcode_def, plain_operand_def, stackPlanTypesTheory.is_label_operand_def];

Triviality emit_op_shaped_invokes:
  shape_mode_stable F R /\
  ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL; INVOKE] /\
  (!st. R st ==> EVERY (plain_operand st) ops) /\
  (!st id outs. R st ==> lowered_inst_mode_ok F internal (mk_inst id opc ops outs)) ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal R (emit_op opc ops)
    (\op st. R st /\ plain_operand st op) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `shape_mode_step F internal compiler_label
     (\st. R st /\ EVERY (plain_operand st) ops)
     (emit_op opc ops) (\op st. R st /\ plain_operand st op)` by
    (irule loweringShapePropsTheory.shape_step_emit_op_plain_mode >> fs[] >> metis_tac[]) >>
  invoke_shape_with_no_invokes
    (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     first_assum (irule_at Any) >> fs[])
    (fs[fixed_emit_no_invoke])
QED

Triviality emit_void_shaped_invokes:
  shape_mode_stable F R /\
  ~MEM opc [GAS; RETPC_PARAM; RET; CALL; STATICCALL; INVOKE] /\
  (!st. R st ==> EVERY (plain_operand st) ops) /\
  (!st id. R st ==> lowered_inst_mode_ok F internal (mk_inst id opc ops [])) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal R (emit_void opc ops)
    (\u st. R st) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `shape_mode_step F internal compiler_label
     (\st. R st /\ EVERY (plain_operand st) ops)
     (emit_void opc ops) (\op st. R st)` by
    (irule loweringShapePropsTheory.shape_step_emit_void_plain_mode >> fs[] >> metis_tac[]) >>
  invoke_shape_with_no_invokes
    (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     first_assum (irule_at Any) >> fs[])
    (fs[fixed_emit_no_invoke])
QED

fun extend_plain_invoke_frame frame operand next =
  qabbrev_tac (next @ [QUOTE " = \\st. "] @ frame @ [QUOTE " st /\\ plain_operand st "] @ operand) >>
  SUBGOAL_THEN (Term ([QUOTE "shape_mode_stable F "] @ next)) ASSUME_TAC
  >- (simp_tac bool_ss [Abbr next] >>
      ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >> simp[] >>
      plain_invoke_frame_tac ([QUOTE "["] @ operand @ [QUOTE "]"])) >>
  fold_invoke_frame next;

fun scalar_emission_shape_tac rules =
  rpt gen_tac >> strip_tac >>
  fs (unitShapeDefsTheory.operand_case_not_label :: scalar_emission_shape_rules @ rules);

fun plain_emission_cut frame out next rules =
  invoke_shape_bind ([QUOTE "\\op st. "] @ frame @ [QUOTE " st /\\ plain_operand st op"]) out
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (full_beta emit_op_shaped_invokes) >> simp[] >> conj_tac
     >- simp rules >> scalar_emission_shape_tac rules) >>
  extend_plain_invoke_frame frame out next;

fun void_emission_cut frame rules =
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  invoke_shape_bind ([QUOTE "\\u st. "] @ frame @ [QUOTE " st"]) `ignored`
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (CONV_RULE (DEPTH_CONV ETA_CONV) (full_beta emit_void_shaped_invokes)) >> simp[] >> conj_tac
     >- simp rules >> scalar_emission_shape_tac rules);

Triviality compile_concat_shaped_invokes:
  (!e. MEM e es ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) ==>
  !infos. ^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) [dst;offset])
    (compile_concat cfn ce es dst infos offset) (\u st. T) func Q
Proof
  qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) [dst;offset]` >>
  `shape_mode_stable F P` by
    (simp_tac bool_ss [Abbr `P`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode, loweringShapeRulesTheory.shape_stable_plain_operands_mode]) >>
  BETA_TAC >> Induct_on `es`
  >- simp[compile_concat_def, shape_mode_step_def, comp_return_def,
       shape_extends_refl_mode, added_insts_empty] >>
  gen_tac >> CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [MEM])) >> strip_tac >>
  Cases
  >- simp[compile_concat_def, shape_mode_step_def, comp_return_def,
       shape_extends_refl_mode, added_insts_empty] >>
  rename1 `compile_concat cfn ce (element::es) dst (info::infos) offset` >>
  PairCases_on `info` >>
  qpat_assum `_ ==> !infos. shape_mode_step _ _ _ P _ _ /\ _` mp_tac >>
  impl_tac >- metis_tac[] >>
  disch_then (qspec_then `infos : (bool # num) list` assume_tac) >>
  PURE_REWRITE_TAC [compile_concat_def] >>
  Cases_on `info0` >> simp_tac bool_ss [COND_CLAUSES] >>
  invoke_shape_bind `\op st. P st /\ plain_operand st op` `src`
    (match_mp_tac (full_beta (Q.INST [`R` |-> `P`, `ce` |-> `ce`,
       `Post` |-> `\op st. plain_operand st op`]
       (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_in_frame))) >>
     conj_tac
     >- (match_mp_tac (full_beta (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``]
           lower_value_shaped_invoke_step)) >> conj_tac >>
         qpat_assum `!e. e = element \/ MEM e es ==> _` (qspec_then `element` mp_tac) >>
         simp[]) >>
     simp[Abbr `P`]) >>
  extend_plain_invoke_frame `P` `src` `SrcFrame`
  >- (plain_emission_cut `SrcFrame` `len` `LenFrame` [Abbr `SrcFrame`] >>
      plain_emission_cut `LenFrame` `src_data` `DataFrame` [Abbr `LenFrame`, Abbr `SrcFrame`,
        plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
      plain_emission_cut `DataFrame` `old_offset` `OffsetFrame`
        [Abbr `DataFrame`, Abbr `LenFrame`, Abbr `SrcFrame`, Abbr `P`] >>
      plain_emission_cut `OffsetFrame` `dst_op` `DestFrame`
        [Abbr `OffsetFrame`, Abbr `DataFrame`, Abbr `LenFrame`, Abbr `SrcFrame`, Abbr `P`] >>
      void_emission_cut `DestFrame` [Abbr `DestFrame`, Abbr `OffsetFrame`, Abbr `DataFrame`,
        Abbr `LenFrame`, Abbr `SrcFrame`] >>
      plain_emission_cut `DestFrame` `new_offset` `StoreFrame`
        [Abbr `DestFrame`, Abbr `OffsetFrame`, Abbr `DataFrame`, Abbr `LenFrame`, Abbr `SrcFrame`] >>
      void_emission_cut `StoreFrame` [Abbr `StoreFrame`, Abbr `DestFrame`, Abbr `OffsetFrame`,
        Abbr `DataFrame`, Abbr `LenFrame`, Abbr `SrcFrame`, Abbr `P`] >>
      PURE_REWRITE_TAC [ETA_AX] >>
      match_mp_tac (full_beta (Q.INST [`P` |-> `P`, `Post` |-> `\u:unit st. T`]
         (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_conseq))) >>
      conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
      simp[Abbr `StoreFrame`, Abbr `DestFrame`, Abbr `OffsetFrame`, Abbr `DataFrame`,
        Abbr `LenFrame`, Abbr `SrcFrame`]) >>
  plain_emission_cut `SrcFrame` `old_offset` `OffsetFrame` [Abbr `SrcFrame`, Abbr `P`] >>
  plain_emission_cut `OffsetFrame` `dst_op` `DestFrame`
     [Abbr `OffsetFrame`, Abbr `SrcFrame`, Abbr `P`] >>
  void_emission_cut `DestFrame` [Abbr `DestFrame`, Abbr `OffsetFrame`, Abbr `SrcFrame`] >>
  plain_emission_cut `DestFrame` `new_offset` `StoreFrame`
    [Abbr `DestFrame`, Abbr `OffsetFrame`, Abbr `SrcFrame`,
     plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  void_emission_cut `StoreFrame` [Abbr `StoreFrame`, Abbr `DestFrame`, Abbr `OffsetFrame`,
    Abbr `SrcFrame`, Abbr `P`] >>
  PURE_REWRITE_TAC [ETA_AX] >>
  match_mp_tac (full_beta (Q.INST [`P` |-> `P`, `Post` |-> `\u:unit st. T`]
     (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_conseq))) >>
  conj_tac >- first_assum (ACCEPT_TAC o full_beta) >>
  simp[Abbr `StoreFrame`, Abbr `DestFrame`, Abbr `OffsetFrame`, Abbr `SrcFrame`]
QED

fun guarded_plain_emission_cut frame out next rules =
  guarded_invoke_cut `internal`
    ([QUOTE "\\op st. "] @ frame @ [QUOTE " st /\\ plain_operand st op"]) out
    (simp[fixed_emit_no_invoke])
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (full_beta emit_op_shaped_invokes) >> simp[] >> conj_tac
     >- simp rules >> scalar_emission_shape_tac rules) >>
  extend_plain_invoke_frame frame out next;

Triviality compile_concat_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty (Concat max_len) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_builtin_dispatch_body_def, builtin_case_def, LET_THM,
    compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  guarded_alloc_cut `\st. cenv_shape_mode_ok F st ce` `buf` >>
  qabbrev_tac `BufFrame = \st. cenv_shape_mode_ok F st ce /\ plain_operand st buf.buf_operand` >>
  `shape_mode_stable F BufFrame` by
    (simp[Abbr `BufFrame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[buf.buf_operand]`) >>
  fold_invoke_frame `BufFrame` >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_plain_emission_cut `BufFrame` `data` `DataFrame`
    [Abbr `BufFrame`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_alloc_cut `DataFrame : compile_state -> bool` `off` >>
  extend_plain_invoke_frame `DataFrame` `off.buf_operand` `OffFrame` >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_invoke_cut `internal` `\u st. OffFrame st` `stored`
    (simp[fixed_emit_no_invoke])
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (CONV_RULE (DEPTH_CONV ETA_CONV) (full_beta emit_void_shaped_invokes)) >>
     simp[] >> conj_tac
     >- simp[Abbr `OffFrame`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
     scalar_emission_shape_tac [Abbr `OffFrame`]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_invoke_cut `internal` `\u:unit st. T` `finished`
    (simp[ci_mono_compile_concat_cfn])
    (match_mp_tac (full_beta (Q.INST [
       `P` |-> `\st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) [data;off.buf_operand]`,
       `P'` |-> `OffFrame`, `Post` |-> `\u:unit st. T`]
       (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_conseq))) >>
     conj_tac
     >- (mp_tac (full_beta (Q.INST [
           `es` |-> `args`, `dst` |-> `data`, `offset` |-> `off.buf_operand`]
           compile_concat_shaped_invokes)) >>
         impl_tac >- (gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC) >>
         strip_tac >> first_assum MATCH_ACCEPT_TAC) >>
     simp[Abbr `OffFrame`, Abbr `DataFrame`, Abbr `BufFrame`]) >>
  guarded_fixed_tail []
QED

val lower_bytestring_digest = ``\cfn ce (ty:type) e st.
  case bytestring_literal_hash e of SOME h => (Lit h,st)
  | NONE => comp_bind (lower_value cfn ce ty e) compile_bytestring_hash st``;

Triviality lower_bytestring_digest_shaped_invokes:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce ty e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (^lower_bytestring_digest cfn ce ty e)
    (\op st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `bytestring_literal_hash e` >> simp_tac (srw_ss()) []
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >>
      invoke_shape_bind `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` `src`
        (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >> conj_tac >>
         first_assum ACCEPT_TAC) >>
      qabbrev_tac `P = \st. cenv_shape_mode_ok F st ce /\ plain_operand st src` >>
      `shape_mode_stable F P` by
        (simp[Abbr `P`] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
         simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[src]`) >>
      fold_invoke_frame `P` >> REWRITE_TAC [compile_bytestring_hash_def] >>
      plain_emission_cut `P` `data` `DataFrame`
        [Abbr `P`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
      plain_emission_cut `DataFrame` `len` `LenFrame` [Abbr `DataFrame`, Abbr `P`] >>
      PURE_REWRITE_TAC [ETA_AX] >>
      match_mp_tac (full_beta (Q.INST [
        `P` |-> `LenFrame`, `P'` |-> `LenFrame`,
        `Post` |-> `\op st. LenFrame st /\ plain_operand st op`,
        `Post'` |-> `\op st. cenv_shape_mode_ok F st ce`]
        (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_step_conseq))) >>
      conj_tac
      >- (match_mp_tac (full_beta emit_op_shaped_invokes) >>
          simp[] >> conj_tac >- simp[Abbr `LenFrame`, Abbr `DataFrame`] >>
          scalar_emission_shape_tac [Abbr `LenFrame`, Abbr `DataFrame`]) >>
      simp[Abbr `LenFrame`, Abbr `DataFrame`, Abbr `P`]) >>
  simp[shape_mode_step_def, added_insts_empty, shape_extends_refl_mode]
QED

Triviality ci_mono_lower_bytestring_digest:
  (!env t child st. ci_mono st (SND (cfn env t child st))) ==>
  !st. ci_mono st (SND (^lower_bytestring_digest cfn ce ty e st))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `bytestring_literal_hash e` >> simp[ci_mono_refl] >>
  gen_tac >> ho_match_mp_tac ci_mono_bind >>
  simp[ci_mono_compile_bytestring_hash, ci_mono_lower_value_cfn]
QED

Triviality lower_bytestring_digest_bind:
  (case bytestring_literal_hash e of
     SOME h => (Lit h,st)
   | NONE => comp_bind (lower_value cfn ce ty e) compile_bytestring_hash st) =
  ^lower_bytestring_digest cfn ce ty e st
Proof
  BETA_TAC >> REFL_TAC
QED

val guarded_digest_operand =
  guarded_invoke_cut_step `internal` `\op st. cenv_shape_mode_ok F st ce`
    (match_mp_tac (full_beta ci_mono_lower_bytestring_digest) >> first_assum ACCEPT_TAC)
    (match_mp_tac (full_beta lower_bytestring_digest_shaped_invokes) >>
     first_assum MATCH_ACCEPT_TAC) >> gen_tac;

Triviality compile_bop_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty (Bop bop) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_builtin_dispatch_body_def, builtin_case_def, LET_THM] >>
  BETA_TAC >> qabbrev_tac `lhs = HD args : expr` >> qabbrev_tac `rhs = HD (TL args) : expr` >>
  Cases_on `(bop = In \/ bop = NotIn) /\ is_ArrayT (expr_type rhs)` >>
  asm_simp_tac bool_ss [COND_CLAUSES]
  >- (PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
      unrestricted_value_cut >>
      rpt (FIRST [
        CHANGED_TAC (CONV_TAC (DEPTH_CONV ETA_CONV)),
        split_compiler_result_case >>
          PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC,
        unrestricted_expr_cut,
        (guarded_invoke_cut_step `internal` `\ops st. EVERY (plain_operand st) ops`
          (simp[ci_mono_compile_multi_exprs])
          (match_mp_tac (full_beta compile_multi_exprs_shaped_invoke_step) >>
           gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC) >> gen_tac),
        guarded_fixed_tail (expression_result_states :: builtin_dispatch_steps),
        IF_CASES_TAC >> asm_simp_tac bool_ss [COND_CLAUSES]])) >>
  Cases_on `is_bytestring_type (expr_type lhs) /\ (bop = Eq \/ bop = NotEq)` >>
  asm_simp_tac bool_ss [COND_CLAUSES]
  >- (PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      PURE_ONCE_REWRITE_TAC [lower_bytestring_digest_bind] >>
      PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
      BETA_TAC >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      guarded_digest_operand >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      guarded_digest_operand >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      Cases_on `bop = Eq` >> asm_simp_tac bool_ss [COND_CLAUSES] >>
      guarded_fixed_tail (comp_ignore_bind_def :: expression_result_states :: builtin_dispatch_steps)) >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >> BETA_TAC >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_fixed_tail (expression_result_states :: builtin_dispatch_steps)
QED

Triviality bool_chain_first_operand_cut:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce (BaseT BoolT) e) (\v st. value_shape_ok st v) func Q /\
  loweringShapeDefs$shape_mode_step (\v. v <> result_var) F internal compiler_label
    (\st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var) F st ce)
    (cfn ce (BaseT BoolT) e)
    (\v st. loweringShapeProps$value_shape_ok (\v. v <> result_var) st v) ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. EVERY (\i. ~MEM (Var result_var) i.inst_operands) (state_insts st) /\
          (loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var) F st ce /\
           plain_operand st (Var result_var)))
    (lower_value cfn ce (BaseT BoolT) e)
    (\op st. EVERY (\i. ~MEM (Var result_var) i.inst_operands) (state_insts st) /\
             ((loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var) F st ce /\
               plain_operand st (Var result_var)) /\
              loweringShapeDefs$plain_operand (\v. v <> result_var) st op)) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `ChainNames = \v:string. v <> result_var` >>
  qabbrev_tac `ChainEnv = \st. loweringShapeProps$cenv_shape_mode_ok ChainNames F st ce` >>
  qabbrev_tac `ChainFrame = \st. ChainEnv st /\ plain_operand st (Var result_var)` >>
  qabbrev_tac `ChainPost = \op st. ChainFrame st /\ loweringShapeDefs$plain_operand ChainNames st op` >>
  conj_tac
  >- (mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [`VP` |-> `K T`,
        `U` |-> `\x. x = result_var`, `static` |-> `F`, `internal` |-> `internal`,
        `LP` |-> `compiler_label`, `P` |-> `ChainFrame`,
        `m` |-> `lower_value cfn ce (BaseT BoolT) e`, `Q` |-> `ChainPost`]
        (INST_TYPE [alpha |-> ``:operand``] shape_step_keep_unread_names_mode))) >>
      impl_tac
      >- (conj_tac
          >- (irule (Q.INST [`VP` |-> `\v. v <> result_var`, `static` |-> `F`]
                loweringShapeRulesTheory.shape_step_conseq_mode) >>
              qexistsl_tac [`compiler_label`, `\st. ChainFrame st /\ ChainEnv st`, `ChainPost`] >>
              conj_tac >- simp[Abbr `ChainFrame`] >>
              simp_tac (srw_ss()) [Abbr `ChainEnv`, Abbr `ChainPost`, Abbr `ChainNames`] >>
              conj_tac >- simp[Abbr `ChainFrame`] >>
              match_mp_tac (full_beta (Q.INST [`VP` |-> `\v. v <> result_var`, `static` |-> `F`,
                `internal` |-> `internal`, `cfn` |-> `cfn`, `cenv` |-> `ce`, `ty` |-> `BaseT BoolT`,
                `e` |-> `e`, `R` |-> `ChainFrame`]
                (INST_TYPE [alpha |-> ``:type``, beta |-> alpha] lower_value_from_callback_shape_mode))) >>
              conj_tac >- first_assum ACCEPT_TAC >>
              simp[Abbr `ChainFrame`] >>
              ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
              simp[cenv_shape_ok_stable_names_mode] >>
              irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `[Var result_var]` shape_stable_plain_names_mode))) >>
          simp[Abbr `ChainFrame`, plain_operand_def]) >>
      simp[Abbr `ChainPost`, Abbr `ChainFrame`, Abbr `ChainEnv`, Abbr `ChainNames`]) >>
  mp_tac (full_beta (Q.INST [`internal` |-> `internal`, `cfn` |-> `cfn`, `ce` |-> `ce`,
    `ty` |-> `BaseT BoolT`, `e` |-> `e`, `func` |-> `func`, `Q` |-> `Q`]
    (INST_TYPE [alpha |-> ``:type``, beta |-> alpha] lower_value_shaped_invoke_step))) >>
  impl_tac >- simp[] >>
  disch_then (assume_tac o CONJUNCT2) >>
  qx_genl_tac [`st`, `op`, `next`] >> strip_tac >>
  qpat_assum `!st op next. _ /\ _ /\ lower_value _ _ _ _ st = _ /\ _ ==> _`
    (qspecl_then [`st`, `op`, `next`] match_mp_tac) >>
  simp[] >> irule cenv_shape_ok_change_names_mode >>
  qexistsl_tac [`ChainNames`, `ChainNames`, `st`] >> fs[Abbr `ChainFrame`, Abbr `ChainEnv`]
QED

fun bool_unread_cut frame tac coverage =
  invoke_shape_with_no_invokes
    (invoke_ifexp_unread_shape tac >> simp[Abbr frame, plain_operand_def])
    coverage;

fun bool_label_cut frame suffix name =
  invoke_shape_bind
    ([QUOTE "\\l st. Unread st /\\ ("] @ frame @ [QUOTE " st /\\ compiler_label l /\\ label_sfx "] @ suffix @ [QUOTE " l)"])
    name
    (bool_unread_cut frame
      (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       irule_at Any loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode >>
       qexistsl_tac [frame, `compiler_label`] >> simp[])
      (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on ([QUOTE "compiler_label "] @ name @ [QUOTE " /\\ label_sfx "] @ suffix @ [QUOTE " "] @ name))
  >- (simp_tac bool_ss [shape_mode_step_def] >> rpt strip_tac >> fs[]) >>
  qpat_x_assum ([QUOTE "compiler_label "] @ name @ [QUOTE " /\\ label_sfx _ _"]) strip_assume_tac >>
  asm_simp_tac bool_ss [];

fun bool_unread_block frame =
  bool_unread_cut frame
    (irule loweringShapeRulesTheory.shape_step_new_block_mode >>
     simp[loweringShapeRulesTheory.compiler_label_not_internal])
    (simp[added_insts_new_block_every]);

fun bool_unread_assign frame =
  invoke_shape_with_no_invokes
    (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     irule_at Any (unrestricted_shape (Q.INST [`x` |-> `result_var`, `U` |-> `(=) result_var`]
       shape_assign_unread_mode)) >>
     qexists_tac frame >>
     simp[Abbr `Unread`, Abbr frame, Abbr `ResultFrame`, plain_operand_def,
       stackPlanTypesTheory.is_label_operand_def] >> metis_tac[])
    (simp[fixed_emit_no_invoke]);

fun bool_emit_tac frame opc ops outs rules =
  CONV_TAC (DEPTH_CONV ETA_CONV) >> conj_tac
  >- (irule (CONV_RULE (DEPTH_CONV ETA_CONV) (full_beta (Q.SPECL
       [`internal`, `compiler_label`, frame, opc, ops, outs]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.shape_step_emit_inst_guarded_mode)))) >>
      simp (label_or_plain_def :: jump_label_ok_def :: unitShapeDefsTheory.operand_case_not_label ::
        scalar_emission_shape_rules @ rules)) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `emit_inst _ _ _ st = _` (fn eq =>
    mp_tac (Q.SPECL [opc, ops, outs, `st`] (cj 3 fixed_emit_no_invoke)) >>
    simp[eq]);

Triviality bool_chain_cenv_unrestrict:
  loweringShapeProps$cenv_shape_mode_ok VQ F st ce ==> cenv_shape_mode_ok F st ce
Proof
  strip_tac >> irule cenv_shape_ok_change_names_mode >>
  qexistsl_tac [`VQ`, `VQ`, `st`] >> simp[]
QED

Triviality compile_bool_chain_ops_shaped_invokes:
  compiler_label exit /\
  (!e. MEM e es ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (BaseT BoolT) e) (\v st. value_shape_ok st v) func Q) /\
  (!e. MEM e es ==>
    loweringShapeDefs$shape_mode_step (\v. v <> result) F internal compiler_label
      (\st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result) F st ce)
      (cfn ce (BaseT BoolT) e)
      (\v st. loweringShapeProps$value_shape_ok (\v. v <> result) st v)) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal
    (\st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result) F st ce /\
          plain_operand st (Var result) /\
          EVERY (\i. ~MEM (Var result) i.inst_operands) (state_insts st))
    (compile_bool_chain_ops cfn ce is_and result exit es)
    (\u st. cenv_shape_mode_ok F st ce /\ plain_operand st (Var result)) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  rename1 `compile_bool_chain_ops _ _ _ result_var _ _` >>
  qabbrev_tac `ResultFrame = \st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var)
      F st ce /\ plain_operand st (Var result_var)` >>
  qabbrev_tac `Unread = \st. EVERY (\i. ~MEM (Var result_var) i.inst_operands) (state_insts st)` >>
  `!VQ. loweringShapeDefs$shape_mode_stable VQ F ResultFrame` by
    (gen_tac >> simp[Abbr `ResultFrame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_names_mode] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `[Var result_var]` shape_stable_plain_names_mode))) >>
  qabbrev_tac `Before = \st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var) F st ce /\
      plain_operand st (Var result_var) /\
      EVERY (\i. ~MEM (Var result_var) i.inst_operands) (state_insts st)` >>
  fold_invoke_frame `Before` >>
  Induct_on `es`
  >- (simp[compile_bool_chain_ops_def, shape_mode_step_def, comp_return_def,
       shape_extends_refl_mode, added_insts_empty, Abbr `Before`] >>
      metis_tac[bool_chain_cenv_unrestrict]) >>
  gen_tac >> simp_tac bool_ss [MEM] >> strip_tac >>
  `^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal Before
      (compile_bool_chain_ops cfn ce is_and result_var exit es)
      (\u st. cenv_shape_mode_ok F st ce /\ plain_operand st (Var result_var)) func Q` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
     first_x_assum (MATCH_MP_TAC o CONV_RULE (DEPTH_CONV ETA_CONV)) >>
     simp[] >> metis_tac[]) >>
  qpat_assum `!e. e = h \/ MEM e es ==> _ /\ _`
    (qspec_then `h` (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  qpat_assum `!e. e = h \/ MEM e es ==> loweringShapeDefs$shape_mode_step _ _ _ _ _ _ _`
    (qspec_then `h` (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  `^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal Before
      (lower_value cfn ce (BaseT BoolT) h)
      (\v st. Unread st /\ (ResultFrame st /\
        loweringShapeDefs$plain_operand (\x. x <> result_var) st v)) func Q` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     ho_match_mp_tac (full_beta (Q.INST [`P` |-> `\st. Unread st /\ ResultFrame st`,
        `Post` |-> `\v st. Unread st /\ (ResultFrame st /\ loweringShapeDefs$plain_operand (\x. x <> result_var) st v)`]
        (INST_TYPE [alpha |-> ``:operand``] shaped_invoke_step_conseq))) >>
     reverse conj_tac >- (simp[Abbr `Before`, Abbr `Unread`, Abbr `ResultFrame`] >> metis_tac[]) >>
     simp_tac bool_ss [Abbr `Unread`, Abbr `ResultFrame`] >>
     match_mp_tac (full_beta bool_chain_first_operand_cut) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `es` >>
  PURE_ONCE_REWRITE_TAC [compile_bool_chain_ops_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  invoke_shape_bind
    `\v st. Unread st /\ (ResultFrame st /\ loweringShapeDefs$plain_operand (\x. x <> result_var) st v)`
    `cond_op` (first_assum (ACCEPT_TAC o full_beta)) >>
  qabbrev_tac `CondFrame = \st. ResultFrame st /\
      loweringShapeDefs$plain_operand (\x. x <> result_var) st cond_op` >>
  `!VQ. loweringShapeDefs$shape_mode_stable VQ F CondFrame` by
    (gen_tac >> simp[Abbr `CondFrame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >> simp[] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `[cond_op]` shape_stable_plain_names_mode))) >>
  fold_invoke_frame `CondFrame`
  >- (invoke_shape_bind `\u st. CondFrame st` `assigned`
        (invoke_shape_with_no_invokes
          (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
           irule_at Any (unrestricted_shape (Q.INST [`x` |-> `result_var`, `U` |-> `K F`]
             shape_assign_unread_mode)) >>
           qexists_tac `CondFrame` >>
           simp[Abbr `Unread`, Abbr `CondFrame`, Abbr `ResultFrame`, plain_operand_def])
          (simp[fixed_emit_no_invoke])) >>
      ho_match_mp_tac (full_beta (Q.INST [`P` |-> `CondFrame`,
        `Post` |-> `\u:unit st. CondFrame st`]
        (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_conseq))) >>
      conj_tac >- bool_emit_tac `CondFrame` `JMP` `[Label exit]` `[] : string list` [] >>
      simp[Abbr `CondFrame`, Abbr `ResultFrame`] >> rpt strip_tac >>
      irule bool_chain_cenv_unrestrict >> qexists_tac `\v. v <> result_var` >> simp[]) >>
  Cases_on `is_and` >>
  simp_tac bool_ss [COND_CLAUSES, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  BETA_TAC >> PURE_REWRITE_TAC [FST, SND] >| [
    bool_label_cut `CondFrame` `"and_next"` `next_lbl` >>
    bool_label_cut `CondFrame` `"and_false"` `short_lbl`,
    bool_label_cut `CondFrame` `"or_true"` `short_lbl` >>
    bool_label_cut `CondFrame` `"or_next"` `next_lbl`] >>
  `next_lbl <> short_lbl` by
    (irule loweringShapeRulesTheory.label_sfx_distinct >>
     FIRST [qexistsl_tac [`"and_next"`, `"and_false"`] >> simp[] >> NO_TAC,
       qexistsl_tac [`"or_next"`, `"or_true"`] >> simp[]]) >>
  invoke_shape_bind `\u st. Unread st /\ CondFrame st` `branch_inst`
    (bool_unread_cut `CondFrame`
      (irule stmt_shape_jnz_mode >> simp[Abbr `CondFrame`, plain_operand_def])
      (simp[fixed_emit_no_invoke])) >>
  invoke_shape_bind `\x st. Unread st /\ CondFrame st` `short_block` (bool_unread_block `CondFrame`) >>
  invoke_shape_bind `\u st. Unread st /\ CondFrame st` `short_assign`
    (bool_unread_assign `CondFrame`) >>
  invoke_shape_bind `\u st. Unread st /\ CondFrame st` `short_jump`
    (bool_unread_cut `CondFrame`
       (irule (BETA_RULE (Q.SPECL [`internal`, `compiler_label`, `CondFrame`, `JMP`,
            `[Label exit]`, `[] : string list`]
            (Q.INST [`VP` |-> `\x. x <> result_var`, `static` |-> `F`] shape_step_emit_inst_guarded_mode))) >>
        simp (label_or_plain_def :: jump_label_ok_def :: scalar_emission_shape_rules))
       (simp[fixed_emit_no_invoke])) >>
  invoke_shape_bind `\x st. Before st` `next_block`
    (ho_match_mp_tac (full_beta (Q.INST [`P` |-> `\st. Unread st /\ CondFrame st`,
        `Post` |-> `\x st. Unread st /\ CondFrame st`]
        (INST_TYPE [alpha |-> ``:string``] shaped_invoke_step_conseq))) >>
     conj_tac >- bool_unread_block `CondFrame` >>
     simp[Abbr `Before`, Abbr `Unread`, Abbr `ResultFrame`, Abbr `CondFrame`] >> metis_tac[]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  first_assum (ACCEPT_TAC o CONV_RULE (DEPTH_CONV ETA_CONV) o full_beta)
QED

Triviality compile_bool_chain_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e. MEM e (bool_chain_operands is_and (n - 1) (HD args)) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (cfn ce (BaseT BoolT) e) (\v st. value_shape_ok st v) func Q) /\
  (!VP e. MEM e (bool_chain_operands is_and (n - 1) (HD args)) ==>
    loweringShapeDefs$shape_mode_step VP F internal compiler_label
      (\st. loweringShapeProps$cenv_shape_mode_ok VP F st ce) (cfn ce (BaseT BoolT) e)
      (\v st. loweringShapeProps$value_shape_ok VP st v)) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty (BoolChain is_and n) args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_builtin_dispatch_body_def, builtin_case_def, LET_THM] >>
  PURE_REWRITE_TAC [compilerFirstEmissionTheory.state_pair_let_bind] >>
  BETA_TAC >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_invoke_cut `internal`
    `\x st. EVERY (\i. ~MEM (Var x) i.inst_operands) (state_insts st) /\
      (loweringShapeProps$cenv_shape_mode_ok (\v. v <> x) F st ce /\ plain_operand st (Var x))` `result_var`
    (simp[added_insts_fresh_var_every])
    (invoke_shape_with_no_invokes
      (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
       irule_at Any loweringShapeRulesTheory.shape_step_fresh_var_unread_mode >>
       qexistsl_tac [`\st. cenv_shape_mode_ok F st ce`, `compiler_label`] >>
       simp[cenv_shape_ok_stable_mode] >> rpt strip_tac >>
       irule cenv_shape_ok_change_names_mode >>
       qexistsl_tac [`K T`, `K T`, `s`] >> simp[] >> metis_tac[])
      (simp[added_insts_fresh_var_every])) >>
  qabbrev_tac `Unread = \st. EVERY (\i. ~MEM (Var result_var) i.inst_operands) (state_insts st)` >>
  qabbrev_tac `ResultFrame = \st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var)
    F st ce /\ plain_operand st (Var result_var)` >>
  `!VQ. loweringShapeDefs$shape_mode_stable VQ F ResultFrame` by
    (gen_tac >> simp[Abbr `ResultFrame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_names_mode] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `[Var result_var]` shape_stable_plain_names_mode))) >>
  fold_invoke_frame `ResultFrame` >> fold_invoke_frame `Unread` >>
  guarded_invoke_cut `internal` `\l st. Unread st /\ (ResultFrame st /\ compiler_label l)` `exit`
    (simp[added_insts_fresh_label_every])
    (invoke_ifexp_unread_cut invoke_ifexp_label_shape (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label exit`) >- simp[] >>
  asm_simp_tac bool_ss [] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_invoke_cut `internal`
    `\u st. cenv_shape_mode_ok F st ce /\ plain_operand st (Var result_var)` `chain_done`
    (gen_tac >> irule ci_mono_compile_bool_chain_ops >> simp[ci_mono_lower_value_cfn])
    (ho_match_mp_tac (full_beta (Q.INST [
       `P` |-> `\st. loweringShapeProps$cenv_shape_mode_ok (\v. v <> result_var)
          F st ce /\ plain_operand st (Var result_var) /\ Unread st`,
       `Post` |-> `\u st. cenv_shape_mode_ok F st ce /\ plain_operand st (Var result_var)`]
       (INST_TYPE [alpha |-> ``:unit``] shaped_invoke_step_conseq))) >>
     reverse conj_tac >- (simp[Abbr `ResultFrame`] >> rpt strip_tac >> asm_rewrite_tac[]) >>
     simp_tac bool_ss [Abbr `Unread`] >>
     match_mp_tac (full_beta compile_bool_chain_ops_shaped_invokes) >>
     asm_rewrite_tac [] >>
     qpat_assum `!VP e. _ ==> loweringShapeDefs$shape_mode_step _ _ _ _ _ _ _`
       (MATCH_ACCEPT_TAC o BETA_RULE o Q.SPEC `\v. v <> result_var`)) >>
  guarded_fixed_tail [added_insts_new_block_every]
QED

Triviality create_snapshot_shaped_invokes:
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ value_shape_ok st vv)
    (compile_create_snapshot ce vv ty)
    (\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  invoke_shape_with_no_invokes
    (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
     irule_at Any (Q.INST [`static` |-> `F`] compile_create_snapshot_shape_mode) >>
     qexists_tac `\st. cenv_shape_mode_ok F st ce` >> simp[cenv_shape_ok_stable_mode])
    (simp[create_snapshot_no_invoke])
QED

Triviality create_ctor_args_shaped_invokes:
  (!env t child. shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!e. MEM e es ==> ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q) /\
  shape_mode_stable F R /\ (!st. R st ==> cenv_shape_mode_ok F st ce) ==>
  ^(inst [alpha |-> ``:vyper_value list``] shaped_invoke_step) internal R
    (compile_create_ctor_args cfn ce es)
    (\vs st. R st /\ EVERY (value_shape_ok st) vs /\ LENGTH vs = LENGTH es) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (Q.INST [`static` |-> `F`]
        loweringShapePropsTheory.compile_create_ctor_args_shape_mode) >>
      qexists_tac `R` >>
      simp[supported_exprs_exists_every, EVERY_MEM, expr_shape_root_mode_dynamic,
        dynamic_raw_expr_shape]) >>
  mp_tac (full_beta (Q.SPECL [`es`, `MAP (lowered_value_type ce) es`]
    (Q.INST [`kws` |-> `[] : expr list`, `internal` |-> `internal`]
      compile_ext_call_args_shaped_invokes))) >>
  simp[GSYM loweringWriteRootTheory.create_ctor_args_as_external_args] >>
  impl_tac >- metis_tac[] >>
  metis_tac[]
QED

Triviality create_abi_args_encode_shaped_invokes:
  shape_mode_stable F R /\
  (!st. R st ==> cenv_shape_mode_ok F st ce /\ plain_operand st dst /\
     EVERY (value_shape_ok st o FST) rows) ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal R
    (compile_abi_encode_values_to_buf ce dst rows)
    (\len st. R st /\ plain_operand st len) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  invoke_shape_with_no_invokes
    (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     irule_at Any (Q.INST [`static` |-> `F`]
       loweringShapePropsTheory.compile_abi_encode_values_to_buf_shape_mode) >>
     qexists_tac `R` >> simp[] >> metis_tac[])
    (simp[create_operand_copies_no_invoke])
QED

val values_frame_stable =
  Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.value_shape_ok_stable_mode;

fun create_ctor_args_cut frame vals assembly =
  invoke_shape_bind ([QUOTE "\\vs st. "] @ frame @
      [QUOTE " st /\\ EVERY (value_shape_ok st) vs /\\ LENGTH vs = LENGTH ctor_args"]) vals
    (match_mp_tac (full_beta create_ctor_args_shaped_invokes) >>
     simp assembly >> metis_tac[]);

fun keep_ctor_values_frame frame vals next =
  qabbrev_tac (next @ [QUOTE " = \\st. "] @ frame @
    [QUOTE " st /\\ EVERY (value_shape_ok st) "] @ vals @
    [QUOTE " /\\ LENGTH "] @ vals @ [QUOTE " = LENGTH ctor_args"]) >>
  SUBGOAL_THEN (Term ([QUOTE "shape_mode_stable F "] @ next)) ASSUME_TAC
  >- (simp_tac bool_ss [Abbr next] >>
      ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >> simp[] >>
      simp[shape_mode_stable_def, EVERY_MEM] >> rpt strip_tac >>
      mp_tac (Q.SPEC `e` values_frame_stable) >>
      simp[shape_mode_stable_def] >> metis_tac[]) >>
  fold_invoke_frame next;

fun create_encode_cut frame length_result len_frame rules =
  invoke_shape_bind ([QUOTE "\\len st. "] @ frame @ [QUOTE " st /\\ plain_operand st len"])
    length_result
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (full_beta create_abi_args_encode_shaped_invokes) >>
     simp[] >> rpt strip_tac >>
     fs (combinTheory.o_DEF :: GSYM EVERY_MAP :: MAP_ZIP :: rules)) >>
  extend_plain_invoke_frame frame length_result len_frame;

Triviality compile_raw_create_payload_shaped_invokes:
  (!env t child. shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) /\
  shape_mode_stable F DataFrame /\
  (!st. DataFrame st ==> cenv_shape_mode_ok F st ce) /\
  (!st. DataFrame st ==> plain_operand st data) /\
  (!st. DataFrame st ==> plain_operand st len) ==>
  ^(inst [alpha |-> ``:operand # operand``] shaped_invoke_step) internal DataFrame
    (if ctor_args = [] then comp_return (data,len)
     else do vals <- compile_create_ctor_args cfn ce ctor_args;
             buf <- compile_alloc_buffer alloc_size;
             compile_copy_memory_dynamic buf.buf_operand data len;
             dst <- emit_op ADD [buf.buf_operand; len];
             args_len <- compile_abi_encode_values_to_buf ce dst
               (ZIP (vals,MAP (lowered_value_type ce) ctor_args));
             total <- emit_op ADD [len; args_len];
             comp_return (buf.buf_operand,total)
          od)
    (\p st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  Cases_on `ctor_args = []` >> asm_simp_tac bool_ss [COND_CLAUSES]
  >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty] >>
  create_ctor_args_cut `DataFrame` `ctor_values`
    [] >>
  keep_ctor_values_frame `DataFrame` `ctor_values` `ArgsFrame` >>
  invoke_shape_bind `\buf st. ArgsFrame st /\ plain_operand st buf.buf_operand` `buf`
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[])
      (simp[fixed_emit_no_invoke])) >>
  extend_plain_invoke_frame `ArgsFrame` `buf.buf_operand` `BufferFrame` >>
  invoke_shape_bind `\u st. BufferFrame st` `copied`
    (invoke_shape_with_no_invokes
      (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
       irule_at Any (Q.INST [`static` |-> `F`] compile_copy_memory_dynamic_shape_mode) >>
       qexists_tac `BufferFrame` >>
       simp[Abbr `BufferFrame`, Abbr `ArgsFrame`])
      (simp[contextTheory.compile_copy_memory_dynamic_def, fixed_emit_no_invoke])) >>
  invoke_shape_bind `\op st. BufferFrame st /\ plain_operand st op` `dst`
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (full_beta emit_op_shaped_invokes) >>
     simp[] >> conj_tac
     >- simp[Abbr `BufferFrame`, Abbr `ArgsFrame`] >>
     scalar_emission_shape_tac [Abbr `BufferFrame`, Abbr `ArgsFrame`] >>
     Cases_on `buf.buf_operand` >> fs[stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]) >>
  extend_plain_invoke_frame `BufferFrame` `dst` `DstFrame` >>
  create_encode_cut `DstFrame` `args_len` `EncodedFrame`
    [Abbr `DstFrame`, Abbr `BufferFrame`, Abbr `ArgsFrame`] >>
  invoke_shape_bind `\op st. EncodedFrame st /\ plain_operand st op` `total_op`
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (full_beta emit_op_shaped_invokes) >>
     simp[] >> conj_tac
     >- simp[Abbr `EncodedFrame`, Abbr `DstFrame`, Abbr `BufferFrame`, Abbr `ArgsFrame`] >>
     scalar_emission_shape_tac [Abbr `EncodedFrame`, Abbr `DstFrame`,
       Abbr `BufferFrame`, Abbr `ArgsFrame`] >>
     Cases_on `len` >> fs[stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]) >>
  extend_plain_invoke_frame `EncodedFrame` `total_op` `TotalFrame` >>
  simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty,
    Abbr `TotalFrame`, Abbr `EncodedFrame`, Abbr `DstFrame`, Abbr `BufferFrame`,
    Abbr `ArgsFrame`]
QED

Triviality compile_raw_create_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!env t child. shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:operand``] shape_guarded_invokes)
    (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_raw_create cfn ce bytecode_e value_e ctor_args salt_e rof)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_raw_create_def, LET_THM, comp_ignore_bind_def] >> BETA_TAC >>
  unrestricted_expr_cut >>
  guarded_invoke_cut `internal` `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` `bytecode`
    (simp[create_snapshot_no_invoke])
    (MATCH_ACCEPT_TAC (full_beta create_snapshot_shaped_invokes)) >>
  qabbrev_tac `CodeFrame = \st. cenv_shape_mode_ok F st ce /\ plain_operand st bytecode` >>
  `shape_mode_stable F CodeFrame` by
    (simp_tac bool_ss [Abbr `CodeFrame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[bytecode]`) >>
  fold_invoke_frame `CodeFrame` >>
  guarded_plain_emission_cut `CodeFrame` `len` `LenFrame` [Abbr `CodeFrame`] >>
  guarded_plain_emission_cut `LenFrame` `data` `DataFrame`
    [Abbr `LenFrame`, Abbr `CodeFrame`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
  guarded_invoke_cut `internal` `\p st. cenv_shape_mode_ok F st ce` `payload`
    (gen_tac >> Cases_on `ctor_args = []` >> asm_simp_tac bool_ss [COND_CLAUSES] >>
     rpt (FIRST [
       ho_match_mp_tac ci_mono_bind >> conj_tac,
       gen_tac,
       CHANGED_TAC (simp[ci_mono_compile_create_ctor_args, ci_mono_compile_abi_encode_values_to_buf,
         contextTheory.compile_copy_memory_dynamic_def, fixed_emit_no_invoke, ci_mono_comp_return])]))
    (CONV_TAC (DEPTH_CONV ETA_CONV) >>
     match_mp_tac (CONV_RULE (DEPTH_CONV ETA_CONV)
       (full_beta (REWRITE_RULE [comp_ignore_bind_def] compile_raw_create_payload_shaped_invokes))) >>
     simp[Abbr `DataFrame`, Abbr `LenFrame`, Abbr `CodeFrame`] >> metis_tac[]) >>
  PairCases_on `payload` >> simp_tac bool_ss [pairTheory.UNCURRY] >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_create_salt_cut () >>
  guarded_fixed_tail [create_fixed_steps_no_invoke]
QED

Triviality create_blueprint_args_shaped_invokes:
  (!env t child. shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:operand # operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce)
    (compile_create_blueprint_args cfn ce raw later ctor_args)
    (\p st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `EnvFrame = \st. cenv_shape_mode_ok F st ce` >>
  `shape_mode_stable F EnvFrame` by simp[Abbr `EnvFrame`, cenv_shape_ok_stable_mode] >>
  fold_invoke_frame `EnvFrame` >>
  Cases_on `raw` >> simp_tac bool_ss [compile_create_blueprint_args_def, COND_CLAUSES] >|
  [
    namedCases_on `ctor_args` ["", "arg rest"] >>
    TRY (namedCases_on `rest` ["", "other rest"]) >>
    simp_tac bool_ss [list_case_def, comp_ignore_bind_def, LET_THM] >> BETA_TAC >>
    TRY (invoke_shape_bind `\u st. EnvFrame st` `rejected`
          (bool_emit_tac `EnvFrame` `INVALID` `[] : operand list` `[] : string list` []) >>
         simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty, ETA_AX] >>
         NO_TAC) >>
    invoke_shape_bind `\vv st. EnvFrame st /\ value_shape_ok st vv` `vv`
      (simp_tac bool_ss [Abbr `EnvFrame`] >>
       match_mp_tac (full_beta cenv_expr_shaped) >>
       rule_assum_tac (SIMP_RULE bool_ss [Abbr `EnvFrame`]) >> first_assum MATCH_ACCEPT_TAC) >>
    invoke_shape_bind `\vv st. EnvFrame st /\ value_shape_ok st vv` `snap`
      (match_mp_tac (full_beta compile_snapshot_shaped_invokes) >> simp[Abbr `EnvFrame`]) >>
    invoke_shape_bind `\ptr st. EnvFrame st /\ plain_operand st ptr` `args_ptr`
      (invoke_shape_with_no_invokes
        (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
         irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] unwrap_value_shape_mode) >>
         qexists_tac `EnvFrame` >> simp[Abbr `EnvFrame`])
        (simp[ci_mono_unwrap_value, staging_steps_no_invoke, no_invoke_steps_imply_contained])) >>
    extend_plain_invoke_frame `EnvFrame` `args_ptr` `PtrFrame` >>
    plain_emission_cut `PtrFrame` `len` `LenFrame` [Abbr `PtrFrame`] >>
    plain_emission_cut `LenFrame` `data` `DataFrame`
      [Abbr `LenFrame`, Abbr `PtrFrame`, plain_operand_def, stackPlanTypesTheory.is_label_operand_def] >>
    simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty,
       Abbr `DataFrame`, Abbr `LenFrame`, Abbr `PtrFrame`],
    Cases_on `ctor_args = []` >> asm_simp_tac bool_ss [COND_CLAUSES, LET_THM]
    >- simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty] >>
    BETA_TAC >> create_ctor_args_cut `EnvFrame` `ctor_values` [Abbr `EnvFrame`] >>
    keep_ctor_values_frame `EnvFrame` `ctor_values` `ArgsFrame` >>
    invoke_shape_bind `\buf st. ArgsFrame st /\ plain_operand st buf.buf_operand` `buf`
      (invoke_shape_with_no_invokes
        (ho_match_mp_tac compile_alloc_buffer_shape_framed_mode >> simp[])
        (simp[fixed_emit_no_invoke])) >>
    extend_plain_invoke_frame `ArgsFrame` `buf.buf_operand` `BufferFrame` >>
    create_encode_cut `BufferFrame` `args_len` `EncodedFrame`
      [Abbr `BufferFrame`, Abbr `ArgsFrame`, Abbr `EnvFrame`] >>
    simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty,
      Abbr `EncodedFrame`, Abbr `BufferFrame`, Abbr `ArgsFrame`]
  ]
QED

Triviality create_blueprint_offset_shaped_invokes:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce (expr_type e) e) (\v st. value_shape_ok st v) func Q ==>
  ^(inst [alpha |-> ``:operand``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce)
    (case origin_fold_value e of
       Literal _ (IntL i) => comp_return (Lit (i2w i))
     | _ => lower_value cfn ce (expr_type e) e)
    (\op st. cenv_shape_mode_ok F st ce) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `origin_fold_value e` >> TRY (Cases_on `l`) >>
  simp_tac (srw_ss()) [] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  TRY (simp[shape_mode_step_def, comp_return_def, shape_extends_refl_mode, added_insts_empty] >> NO_TAC) >>
  match_mp_tac (full_beta lower_value_shaped_invoke_keeps_cenv) >> simp[]
QED

Triviality compile_create_blueprint_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!env t child. shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) (CreateTarget (CreateFromBlueprint raw) has_salt rof order) args dflt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  namedCases_on `args` ["", "target_e tail"] >>
  TRY (namedCases_on `tail` ["", "value_e rest"]) >>
  simp_tac (srw_ss()) [compile_call_def, expression_result_states,
    compile_create_call_def, LET_THM, comp_ignore_bind_def] >>
  TRY (guarded_fixed_tail [] >> NO_TAC) >>
  IF_CASES_TAC >> asm_simp_tac bool_ss [COND_CLAUSES] >>
  TRY (guarded_fixed_tail [] >> NO_TAC) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_invoke_cut `internal` `\p st. cenv_shape_mode_ok F st ce` `layout`
    (gen_tac >> irule ci_mono_compile_create_blueprint_args >> first_assum ACCEPT_TAC)
    (match_mp_tac (full_beta create_blueprint_args_shaped_invokes) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  PairCases_on `layout` >> simp_tac bool_ss [UNCURRY] >>
  unrestricted_value_cut >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  guarded_create_salt_cut () >>
  qabbrev_tac `offset_e = HD (if has_salt then TL rest else rest)` >>
  guarded_invoke_cut `internal` `\op st. cenv_shape_mode_ok F st ce` `offset`
    (gen_tac >> Cases_on `origin_fold_value offset_e` >> TRY (Cases_on `l`) >>
     simp[ci_mono_lower_value_cfn, ci_mono_comp_return])
    (match_mp_tac (full_beta create_blueprint_offset_shaped_invokes) >>
     first_assum MATCH_ACCEPT_TAC) >>
  guarded_fixed_tail [create_fixed_steps_no_invoke]
QED

Triviality expr_child_callback_dynamic_shape:
  shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (expr_child_callback bound compile_expr env ty e)
    (\v st. value_shape_ok st v)
Proof
  Cases_on `expr_size e + cenv_defaults_size env < bound`
  >- (`expr_child_callback bound compile_expr env ty e = compile_expr env ty e` by
        simp[FUN_EQ_THM, expr_child_callback_def] >>
      asm_rewrite_tac[] >>
      simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]) >>
  `expr_child_callback bound compile_expr env ty e = invalid_expr_call (expr_type e)` by
    simp[FUN_EQ_THM, expr_child_callback_def] >>
  asm_rewrite_tac[] >>
  MATCH_ACCEPT_TAC (CONJUNCT1 (full_beta invalid_expr_shaped_invokes))
QED

Triviality compile_create_call_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!env t child. shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st env) (cfn env t child) (\v st. value_shape_ok st v)) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_call cfn ce rt (ty:type) (CreateTarget kind has_salt rof order) args (dflt:expr option))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> fs[FORALL_AND_THM] >>
  Cases_on `kind`
  >- (match_mp_tac (full_beta (REWRITE_RULE [COND_CLAUSES]
        (Q.INST [`proxy` |-> `T`] compile_create_proxy_copy_shaped_coverage))) >>
      asm_simp_tac bool_ss [FORALL_AND_THM] >> TRY (first_assum MATCH_ACCEPT_TAC))
  >- (match_mp_tac (full_beta (REWRITE_RULE [COND_CLAUSES]
        (Q.INST [`proxy` |-> `F`] compile_create_proxy_copy_shaped_coverage))) >>
      asm_simp_tac bool_ss [FORALL_AND_THM] >> TRY (first_assum MATCH_ACCEPT_TAC))
  >- (rename1 `CreateFromBlueprint raw` >>
      match_mp_tac (full_beta compile_create_blueprint_shaped_coverage) >>
      asm_simp_tac bool_ss [FORALL_AND_THM] >> TRY (first_assum MATCH_ACCEPT_TAC)) >>
  namedCases_on `args` ["", "bytecode tail"] >>
  TRY (namedCases_on `tail` ["", "value rest"]) >>
  simp_tac (srw_ss()) [compile_call_def, expression_result_states,
    compile_create_call_def, LET_THM, comp_ignore_bind_def] >>
  TRY (guarded_fixed_tail [] >> NO_TAC) >>
  IF_CASES_TAC >> asm_simp_tac bool_ss [COND_CLAUSES] >>
  TRY (guarded_fixed_tail [] >> NO_TAC) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  mp_tac (full_beta (Q.INST [
    `bytecode_e` |-> `bytecode`, `value_e` |-> `value`,
    `ctor_args` |-> `if has_salt then FRONT rest else rest`,
    `salt_e` |-> `if has_salt then SOME (LAST rest) else NONE`]
    compile_raw_create_shaped_coverage)) >>
  asm_simp_tac bool_ss [FORALL_AND_THM] >>
  impl_tac >- first_assum MATCH_ACCEPT_TAC >> DISCH_THEN ACCEPT_TAC
QED

Triviality compile_create_expr_shaped_invokes:
  (!e t. expr_size e < expr_size (Call ann (CreateTarget kind salt rof order) args dflt) ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (Call ann (CreateTarget kind salt rof order) args dflt))
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp_tac bool_ss [compile_expr_body_def, expr_type_def, expr_case_def, LET_THM] >>
  mp_tac (full_beta (Q.INST [
    `cfn` |-> `expr_child_callback
      (expr_size (Call ann (CreateTarget kind salt rof order) args dflt) + cenv_defaults_size ce)
      compile_expr`, `ce` |-> `ce`, `rt` |-> `ann`,
    `ty` |-> `ty`, `kind` |-> `kind`, `has_salt` |-> `salt`, `rof` |-> `rof`,
    `order` |-> `order`, `args` |-> `args`, `dflt` |-> `dflt`,
    `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`]
    compile_create_call_shaped_coverage)) >>
  impl_tac
  >- (simp_tac bool_ss [ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
      conj_tac >- simp[expr_child_callback_dynamic_shape] >>
      rpt gen_tac >> match_mp_tac (full_beta (cj 1 bounded_callbacks_shaped_invokes)) >>
      simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL] >>
      qpat_assum `!e t. _ ==> _` (qspecl_then [`e`,`t`] mp_tac) >>
      metis_tac[]) >>
  disch_tac >> rpt strip_tac >>
  qpat_assum `!s. shape_state s /\ _ ==> ci_mono _ _ /\ _`
    (qspec_then `st` mp_tac) >> gvs[]
QED

Triviality compile_builtin_shaped_coverage:
  (!env t child st. ci_mono st (SND (cfn env t child st))) /\
  (!e t. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (cfn ce t e) (\v st. value_shape_ok st v) func Q) /\
  (!VP e t.
    loweringShapeDefs$shape_mode_step VP F internal compiler_label
      (\st. loweringShapeProps$cenv_shape_mode_ok VP F st ce) (cfn ce t e)
      (\v st. loweringShapeProps$value_shape_ok VP st v)) ==>
  ^shape_value_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Cases_on `bi` >>
  FIRST [
    match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`] compile_bop_builtin_shaped_coverage)),
    match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`] compile_bool_chain_builtin_shaped_coverage)),
    match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`] compile_concat_builtin_shaped_coverage)),
    match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`] compile_slice_builtin_shaped_coverage)),
    match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`] compile_make_array_builtin_shaped_coverage)),
    match_mp_tac (full_beta (Q.INST [`internal` |-> `internal`] compile_scalar_builtin_shaped_coverage))] >>
  asm_simp_tac (srw_ss()) [] >> metis_tac[]
QED

Triviality compile_builtin_shaped_invokes:
  (!e t. expr_size e < list_size expr_size args ==>
    ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce t e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_builtin_dispatch ce rt ty bi args)
    (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- (irule (cj 2 compile_expr_shape_mode) >>
      simp[supported_exprs_exists_every, EVERY_MEM, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]) >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  mp_tac (full_beta (Q.INST [
    `cfn` |-> `expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr`,
    `ce` |-> `ce`, `rt` |-> `rt`, `ty` |-> `ty`, `bi` |-> `bi`,
    `args` |-> `args`, `internal` |-> `internal`, `func` |-> `func`, `Q` |-> `Q`]
    compile_builtin_shaped_coverage)) >>
  impl_tac
  >- (simp_tac bool_ss [ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
      conj_tac
      >- (rpt gen_tac >> match_mp_tac (full_beta (cj 1 bounded_callbacks_shaped_invokes)) >>
          simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL] >>
          qpat_assum `!e t. _ ==> _` (qspecl_then [`e`,`t`] mp_tac) >>
          metis_tac[]) >>
      rpt gen_tac >>
      `expr_child_callback (list_size expr_size args + cenv_defaults_size ce) compile_expr ce t e =
         if expr_size e < list_size expr_size args then compile_expr ce t e
         else invalid_expr_call (expr_type e)` by
        (Cases_on `expr_size e < list_size expr_size args` >> simp[FUN_EQ_THM, expr_child_callback_def]) >>
      pop_assum SUBST1_TAC >> Cases_on `expr_size e < list_size expr_size args` >>
      simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
      irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any invalid_expr_call_shape_mode >> simp[]) >>
  disch_tac >> rpt strip_tac >>
  qpat_assum `!s. shape_state s /\ _ ==> ci_mono _ _ /\ _`
    (qspec_then `st` mp_tac) >> gvs[]
QED

Triviality compile_builtin_expr_shaped_invokes:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_builtin_dispatch ce ann ty bi args) (\v st. value_shape_ok st v) func Q ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty (Builtin ann bi args)) (\v st. value_shape_ok st v) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  Cases_on `?at a bt b mt m. bi = AddMod /\ args = [Name at a; Name bt b; Name mt m]`
  >- (gvs[compile_expr_body_def, expr_type_def] >>
      mp_tac (full_beta (Q.INST [`raw_code` |-> `T`]
        (cj 1 contained_named_modular_invokes_guarded))) >> metis_tac[SND]) >>
  Cases_on `?at a bt b mt m. bi = MulMod /\ args = [Name at a; Name bt b; Name mt m]`
  >- (gvs[compile_expr_body_def, expr_type_def] >>
      mp_tac (full_beta (Q.INST [`raw_code` |-> `T`]
        (cj 2 contained_named_modular_invokes_guarded))) >> metis_tac[SND]) >>
  Cases_on `?at a bt b. bi = PowMod256 /\ args = [Name at a; Name bt b]`
  >- (gvs[compile_expr_body_def, expr_type_def] >>
      mp_tac (full_beta (Q.INST [`raw_code` |-> `T`]
        (cj 3 contained_named_modular_invokes_guarded))) >> metis_tac[SND]) >>
  drule_all compile_expr_body_builtin_default >>
  disch_then (fn th => PURE_REWRITE_TAC [th]) >>
  simp_tac bool_ss [builtin_child_callback_def, arithmeticTheory.LT_ADD_RCANCEL,
    cj 1 expr_builtin_dispatch_bound, COND_CLAUSES] >>
  first_assum ACCEPT_TAC
QED

fun finish_expr_shaped_origin () =
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (qspecl_then [`st`,`v`,`next`] mp_tac o CONJUNCT2) >>
  asm_rewrite_tac [];

val smaller_shaped_exprs = ``\ce bound func Q.
  !child aty. expr_size child < bound ==>
    ^shape_value_invoke T (\st. cenv_shape_mode_ok F st ce)
      (compile_expr ce aty child) (\v st. value_shape_ok st v) func Q``;

fun prove_smaller_shaped_exprs () =
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qx_genl_tac [`child`,`aty`] >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  qx_genl_tac [`first`,`out`,`stop`] >> strip_tac >>
  qpat_assum `!child env aty first. _ ==> E _ ==> _`
    (qspecl_then [`child`,`ce`,`aty`,`first`] mp_tac) >>
  asm_simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL] >>
  disch_then (qspecl_then [`out`,`stop`] mp_tac) >> asm_rewrite_tac [];

fun shape_expr_case th = match_mp_tac (full_beta th);

fun child_shaped_origin child ty bounds =
  qpat_assum `!child aty. expr_size _ < _ ==> _`
    (qspecl_then [child,ty] MATCH_MP_TAC) >>
  simp_tac bool_ss bounds;

Triviality compile_expr_shaped_origin:
  (!ce key. E ce ==> E (cenv_without_defaults ce key)) ==>
  ((!ce ty e st. E ce ==>
      !v next. shape_state st /\ cenv_shape_mode_ok F st ce /\
        compile_expr ce ty e st = (v,next) /\ fn_has_code st next func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> ^at_shaped_invoke_cut E func i)
          (added_insts st next)) /\
   (!ce rt ty bi es st. E ce ==>
      !v next. shape_state st /\ cenv_shape_mode_ok F st ce /\
        compile_builtin_dispatch ce rt ty bi es st = (v,next) /\ fn_has_code st next func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> ^at_shaped_invoke_cut E func i)
          (added_insts st next)) /\
   (!ce vt ty tb rt es st. E ce ==>
      !v next. shape_state st /\ cenv_shape_mode_ok F st ce /\
        compile_type_builtin_dispatch ce vt ty tb rt es st = (v,next) /\
        fn_has_code st next func ==>
        EVERY (\i. i.inst_opcode = INVOKE ==> ^at_shaped_invoke_cut E func i)
          (added_insts st next)))
Proof
  strip_tac >> qabbrev_tac `Q = ^at_shaped_invoke_cut E func` >>
  ho_match_mp_tac compile_expr_raw_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac
  >- (`^smaller_shaped_exprs ce (expr_size e) func Q` by prove_smaller_shaped_exprs () >>
      `^shape_value_invoke T (\st. cenv_shape_mode_ok F st ce)
        (compile_expr ce ty e) (\v st. value_shape_ok st v) func Q`
        suffices_by finish_expr_shaped_origin () >>
      Cases_on `e` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      rule_assum_tac (CONV_RULE (TOP_DEPTH_CONV BETA_CONV)) >>
      TRY (FIRST (map (fn n => MATCH_ACCEPT_TAC (full_beta (cj n compile_leaf_expr_shaped_invokes)))
        [1,2,3,4])) >>
      all_tac
      >~ [`compile_expr ce ty (IfExp _ _ _ _)`] >-
        (rename1 `IfExp ann cond_e then_e else_e` >>
         shape_expr_case compile_ifexp_shaped_invokes >>
         conj_tac >- child_shaped_origin `cond_e` `BaseT BoolT` [expr_ifexp_child_bounds] >>
         conj_tac >- child_shaped_origin `then_e` `ty` [expr_ifexp_child_bounds] >>
         child_shaped_origin `else_e` `ty` [expr_ifexp_child_bounds])
      >~ [`compile_expr ce ty (Subscript _ _ _)`] >-
        (rename1 `Subscript ann base_e idx_e` >>
         shape_expr_case compile_subscript_shaped_invokes >>
         conj_tac >- child_shaped_origin `base_e` `ty` [expr_subscript_child_bounds] >>
         conj_tac >- child_shaped_origin `idx_e` `ty` [expr_subscript_child_bounds] >>
         child_shaped_origin `idx_e` `expr_type idx_e` [expr_subscript_child_bounds])
      >~ [`compile_expr ce ty (Attribute _ _ _)`] >-
        (rename1 `Attribute ann base_e fld` >>
         shape_expr_case compile_attribute_expr_shaped_invokes >>
         child_shaped_origin `base_e` `ty` [expr_attribute_child_bound])
      >~ [`compile_expr ce ty (Builtin _ _ _)`] >-
        (rename1 `Builtin ann op_kind args` >>
         shape_expr_case compile_builtin_expr_shaped_invokes >> conj_tac
         >- (irule (cj 2 compile_expr_shape_mode) >>
             simp[supported_exprs_exists_every, EVERY_MEM, expr_shape_root_mode_dynamic,
               dynamic_raw_expr_shape]) >>
         qx_genl_tac [`first`,`out`,`stop`] >> strip_tac >>
         qpat_assum `!es env rt ty bi first. _ ==> E _ ==> _`
           (qspecl_then [`args`,`ce`,`ann`,`ty`,`op_kind`,`first`] mp_tac) >>
         asm_simp_tac bool_ss [arithmeticTheory.LT_ADD_RCANCEL, cj 1 expr_builtin_dispatch_bound] >>
         disch_then (qspecl_then [`out`,`stop`] mp_tac) >> asm_rewrite_tac [])
      >~ [`compile_expr ce ty (TypeBuiltin _ _ _ _)`] >-
        (shape_expr_case compile_type_builtin_expr_shaped_invokes >> first_assum ACCEPT_TAC)
      >~ [`compile_expr ce ty (StructLit _ _ _)`] >-
        (shape_expr_case compile_struct_expr_shaped_invokes >> first_assum ACCEPT_TAC)
      >~ [`compile_expr ce ty (Pop _ _)`] >-
        (shape_expr_case compile_pop_expr_shaped_invokes >> first_assum ACCEPT_TAC) >>
      rename1 `Call ann target args dflt` >>
      Cases_on `?abstract id. target = IntCall abstract id`
      >- (pop_assum (qx_choosel_then [`abstract`,`id`] SUBST_ALL_TAC) >> conj_tac
          >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
          simp_tac bool_ss [EVERY_MEM] >>
          qx_genl_tac [`first`,`out`,`stop`] >> strip_tac >>
          qx_gen_tac `inst` >> strip_tac >> strip_tac >>
          qpat_x_assum `Abbrev _` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
          CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
          mp_tac (full_beta (Q.INST [`P` |-> `E`, `ce` |-> `ce`,
            `ann` |-> `ann`, `abstract` |-> `abstract`, `id` |-> `id`,
            `es` |-> `args`, `default_ret` |-> `dflt`, `start` |-> `first`,
            `value` |-> `out`, `last` |-> `stop`, `ty` |-> `ty`, `func` |-> `func`, `inst` |-> `inst`]
            compile_expr_intcall_shaped_origin_from_children)) >>
          asm_simp_tac bool_ss [] >>
          impl_tac
          >- (qx_genl_tac [`env`,`child`,`aty`,`mid`,`after`,`result`] >> strip_tac >>
          qpat_x_assum `!child env aty first. _ ==> E _ ==> _`
            (qspecl_then [`child`,`env`,`aty`,`mid`] mp_tac) >>
          asm_rewrite_tac [] >>
          disch_then (qspecl_then [`result`,`after`] mp_tac) >>
          asm_simp_tac bool_ss [EVERY_MEM] >>
          disch_then (qspec_then `inst` mp_tac) >>
          asm_simp_tac bool_ss []) >>
          disch_then ACCEPT_TAC) >>
      Cases_on `?kind salt rof order. target = CreateTarget kind salt rof order`
      >- (pop_assum (qx_choosel_then [`kind`,`salt`,`rof`,`order`] SUBST_ALL_TAC) >>
          shape_expr_case compile_create_expr_shaped_invokes >> first_assum ACCEPT_TAC) >>
      shape_expr_case compile_noncreate_call_expr_shaped_invokes >>
      conj_tac
      >- (qx_genl_tac [`abs_call`,`callee`] >> disch_tac >>
          qpat_x_assum `~?a id. target = IntCall a id` (irule o NOT_ELIM) >>
          qexistsl_tac [`abs_call`,`callee`] >> first_assum ACCEPT_TAC) >>
      conj_tac
      >- (qx_genl_tac [`kind`,`salt`,`rof`,`order`] >> disch_tac >>
          qpat_x_assum `~?kind salt rof order. target = CreateTarget kind salt rof order`
            (irule o NOT_ELIM) >>
          qexistsl_tac [`kind`,`salt`,`rof`,`order`] >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC)
  >- (rename1 `compile_builtin_dispatch ce rt ty bi args st = (v,next)` >>
      `^smaller_shaped_exprs ce (list_size expr_size args) func Q` by prove_smaller_shaped_exprs () >>
      `^shape_value_invoke T (\st. cenv_shape_mode_ok F st ce)
        (compile_builtin_dispatch ce rt ty bi args) (\v st. value_shape_ok st v) func Q`
        suffices_by finish_expr_shaped_origin () >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      shape_expr_case compile_builtin_shaped_invokes >>
      first_assum (ACCEPT_TAC o CONV_RULE (TOP_DEPTH_CONV BETA_CONV))) >>
  rename1 `compile_type_builtin_dispatch ce vt ty tb rt args st = (v,next)` >>
  `^smaller_shaped_exprs ce (list_size expr_size args) func Q` by prove_smaller_shaped_exprs () >>
  `^shape_value_invoke T (\st. cenv_shape_mode_ok F st ce)
    (compile_type_builtin_dispatch ce vt ty tb rt args) (\v st. value_shape_ok st v) func Q`
    suffices_by finish_expr_shaped_origin () >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  shape_expr_case compile_type_builtin_shaped_invokes >>
  first_assum (ACCEPT_TAC o CONV_RULE (TOP_DEPTH_CONV BETA_CONV))
QED

Triviality compile_expr_with_shaped_origin:
  (!ce key. E ce ==> E (cenv_without_defaults ce key)) /\ E ce ==>
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty e) (\v st. value_shape_ok st v) func (^at_shaped_invoke_cut E func)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_expr_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  qpat_assum `!ce key. E ce ==> _`
    (mp_tac o MATCH_MP (Q.INST [`func` |-> `func`] compile_expr_shaped_origin)) >>
  disch_then (mp_tac o CONJUNCT1) >>
  disch_then (qspecl_then [`ce`,`ty`,`e`] mp_tac) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  asm_rewrite_tac []
QED

val shape_unit_guarded = inst [alpha |-> ``:unit``] shape_guarded_invokes;

Triviality guarded_unit_stmt_from_coverage:
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q (compile_stmt ce lc ty stmt) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty stmt) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- simp[compile_stmt_shape_mode, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  rpt strip_tac >> first_x_assum (qspec_then `st` mp_tac) >> simp[]
QED

fun guarded_saved_args_cut internal =
  guarded_invoke_cut internal `\vs st. cenv_shape_mode_ok F st ce` `saved`
    (simp[ci_mono_compile_ext_call_args, cj 1 compile_expr_ci_mono])
    (match_mp_tac (full_beta compile_ext_call_args_shaped_invokes) >>
     qx_gen_tac `e` >> disch_tac >>
     qpat_assum `!e ety. _` (qspecl_then [`e`,`expr_type e`] ACCEPT_TAC));

Triviality compile_log_shaped_invokes:
  (!e ety. ^shape_value_invoke (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Log event_id args)) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp_tac bool_ss [LET_THM] >>
  Cases_on `ce.ce_event_info (nsid_to_string event_id)` >> simp[fixed_emit_no_invoke] >>
  PairCases_on `x` >> simp_tac (srw_ss()) [] >>
  qabbrev_tac `internal = IS_SOME ce.ce_return_pc` >>
  guarded_saved_args_cut `internal` >>
  gen_tac >> strip_tac >>
  fixed_guarded_invokes_tac [create_operand_copies_no_invoke,
    SIMP_RULE (srw_ss()) [FORALL_AND_THM] (contained_guard `F` (full_beta contained_saved_log_topics_invokes_guarded))]
  >- (qmatch_goalsub_rename_tac `compile_log_saved_topics ce rows first` >>
      mp_tac (Q.SPECL [`rows`,`first`] (SIMP_RULE bool_ss [OR_CLAUSES]
        (contained_guard `F` (full_beta contained_saved_log_topics_invokes_guarded)))) >>
      simp[]) >>
  IF_CASES_TAC >> fixed_guarded_invokes_tac [create_operand_copies_no_invoke]
QED

Triviality custom_error_shaped_coverage:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_revert_with_custom_error ce err)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Cases_on `err` >>
  simp_tac (srw_ss()) [compile_revert_with_custom_error_def, LET_THM, comp_ignore_bind_def] >>
  rename1 `ce.ce_error_info (nsid_to_string id)` >>
  Cases_on `ce.ce_error_info (nsid_to_string id)` >> simp[fixed_emit_no_invoke] >>
  guarded_saved_args_cut `internal` >> gen_tac >> strip_tac >>
  fixed_guarded_invokes_tac [create_operand_copies_no_invoke] >>
  IF_CASES_TAC >> fixed_guarded_invokes_tac [create_operand_copies_no_invoke]
QED

Triviality shape_guarded_invoke_then_fixed:
  ^shape_guarded_invokes P func Q m /\
  (!v. ^(inst [alpha |-> beta] contained_invokes_guarded) func Q (k v)) ==>
  ^(inst [alpha |-> beta] shape_guarded_invokes) P func Q (comp_bind m k)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  gen_tac >> strip_tac >> Cases_on `m st` >>
  rename1 `m st = (v,mid)` >>
  Cases_on `k v mid` >> rename1 `k v mid = (out,stop)` >>
  qpat_x_assum `!st. shape_state st /\ _ ==> _` (qspec_then `st` mp_tac) >>
  qpat_x_assum `!v st. _ /\ (_ \/ _ ==> _)` (qspecl_then [`v`,`mid`] mp_tac) >>
  asm_simp_tac bool_ss [FST, SND, comp_bind_def, LET_THM, UNCURRY] >> rpt strip_tac
  >- metis_tac[ci_mono_trans] >>
  `cs_extends st mid /\ cs_extends mid stop` by fs[ci_mono_def] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  simp[EVERY_APPEND] >> metis_tac[fn_has_code_split]
QED

Triviality assert_branch_shaped_coverage:
  ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce (BaseT BoolT) cond_e) (\v st. value_shape_ok st v) func Q /\
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q failure ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (do cond_op <- lower_value compile_expr ce (BaseT BoolT) cond_e;
        ok_lbl <- fresh_label "assert_ok";
        fail_lbl <- fresh_label "assert_fail";
        emit_inst JNZ [cond_op; Label ok_lbl; Label fail_lbl] [];
        new_block fail_lbl;
        failure;
        new_block ok_lbl;
        return ()
     od)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  guarded_invoke_cut `internal` `\op st. cenv_shape_mode_ok F st ce /\ plain_operand st op` `cond_op`
    (simp[ci_mono_lower_value_cfn, cj 1 compile_expr_ci_mono])
    (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >> conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `Frame = \st. cenv_shape_mode_ok F st ce /\ plain_operand st cond_op` >>
  `shape_mode_stable F Frame` by
    (simp_tac bool_ss [Abbr `Frame`] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[cond_op]`) >>
  fold_invoke_frame `Frame` >>
  guarded_invoke_cut `internal` `\l st. Frame st /\ compiler_label l /\ label_sfx "assert_ok" l` `ok_lbl`
    (simp[added_insts_fresh_label_every])
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac invoke_label_sfx >> simp[])
      (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label ok_lbl /\ label_sfx "assert_ok" ok_lbl`) >- simp[] >>
  asm_simp_tac bool_ss [] >>
  guarded_invoke_cut `internal` `\l st. Frame st /\ compiler_label l /\ label_sfx "assert_fail" l` `fail_lbl`
    (simp[added_insts_fresh_label_every])
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac invoke_label_sfx >> simp[])
      (simp[added_insts_fresh_label_every])) >>
  reverse (Cases_on `compiler_label fail_lbl /\ label_sfx "assert_fail" fail_lbl`) >- simp[] >>
  asm_simp_tac bool_ss [] >>
  `ok_lbl <> fail_lbl` by
    (irule loweringShapeRulesTheory.label_sfx_distinct >>
     qexistsl_tac [`"assert_ok"`,`"assert_fail"`] >> fs[]) >>
  guarded_invoke_cut `internal` `\u st. Frame st` `branch`
    (simp[fixed_emit_no_invoke])
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac (unrestricted_shape loweringShapePropsTheory.stmt_shape_jnz_mode) >> simp[Abbr `Frame`])
      (simp[fixed_emit_no_invoke])) >>
  guarded_invoke_cut `internal` `\l st. Frame st` `new_lbl`
    (simp[added_insts_new_block_every])
    (invoke_shape_with_no_invokes
      (irule loweringShapeRulesTheory.shape_step_new_block_mode >>
       simp[loweringShapeRulesTheory.compiler_label_not_internal])
      (simp[added_insts_new_block_every])) >>
  match_mp_tac (full_beta (contained_guard `F`
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] shape_guarded_invoke_then_fixed))) >>
  conj_tac
  >- (simp_tac bool_ss [Abbr `Frame`] >> gen_tac >> strip_tac >>
      qpat_x_assum `!st. shape_state st /\ _ ==> ci_mono st (SND (failure st)) /\ _`
        (qspec_then `st` mp_tac) >> asm_simp_tac bool_ss []) >>
  gen_tac >> fixed_guarded_invokes_tac [added_insts_new_block_every]
QED

Triviality raise_reason_shaped_coverage:
  ^shape_value_invoke (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce (expr_type reason_e) reason_e) (\v st. value_shape_ok st v) func Q ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_stmt ce NoLoop ty (Raise (RaiseReason reason_e)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`e` |-> `reason_e`, `lc` |-> `NoLoop`]
    compile_raise_reason_shaped_invokes)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o CONJUNCT2) >>
  simp_tac (srw_ss()) [loop_ctx_shape_ok_def] >>
  strip_tac >> gen_tac >> strip_tac >> conj_tac
  >- simp[cj 1 compile_stmt_ci_mono] >>
  Cases_on `compile_stmt ce NoLoop ty (Raise (RaiseReason reason_e)) st` >> gvs[]
QED

Triviality compile_assert_and_custom_raise_shaped_invokes:
  (!e ety. ^shape_value_invoke (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ((!(e:expr) reason. ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Assert e reason)) (\v st. T) func Q) /\
   (!err. ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Raise (RaiseCustomError err))) (\v st. T) func Q))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- (gen_tac >> Cases
      >- (match_mp_tac (full_beta compile_plain_assert_shaped_invokes) >>
          simp_tac bool_ss [] >> qpat_assum `!e ety. _`
            (qspecl_then [`e`,`BaseT BoolT`] ACCEPT_TAC))
      >- (match_mp_tac (full_beta compile_plain_assert_shaped_invokes) >>
          simp_tac bool_ss [] >> qpat_assum `!e ety. _`
            (qspecl_then [`e`,`BaseT BoolT`] ACCEPT_TAC))
      >- (rename1 `Assert _ (AssertReason reason_e)` >>
          match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
          mp_tac (full_beta (Q.INST [`cond_e` |-> `e`, `internal` |-> `IS_SOME ce.ce_return_pc`,
            `failure` |-> `compile_stmt ce NoLoop ty (Raise (RaiseReason reason_e))`]
            assert_branch_shaped_coverage)) >>
          impl_tac
          >- (conj_tac >- (qpat_assum `!e ety. _` (qspecl_then [`e`,`BaseT BoolT`] ACCEPT_TAC)) >>
              match_mp_tac (full_beta raise_reason_shaped_coverage) >>
              qpat_assum `!e ety. _` (qspecl_then [`reason_e`,`expr_type reason_e`] ACCEPT_TAC)) >>
          PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
          simp_tac bool_ss [LET_THM, comp_ignore_bind_def, comp_bind_assoc, stmt_return_bind])
      >> rename1 `Assert _ (AssertCustomError err)` >> match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
      PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
      match_mp_tac (full_beta (Q.INST [`internal` |-> `IS_SOME ce.ce_return_pc`]
        assert_branch_shaped_coverage)) >>
      conj_tac >- (qpat_assum `!e ety. _` (qspecl_then [`e`,`BaseT BoolT`] ACCEPT_TAC)) >>
      match_mp_tac (full_beta (Q.INST [`internal` |-> `IS_SOME ce.ce_return_pc`]
        custom_error_shaped_coverage)) >> first_assum ACCEPT_TAC) >>
  gen_tac >> match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  match_mp_tac (full_beta (Q.INST [`internal` |-> `IS_SOME ce.ce_return_pc`]
    custom_error_shaped_coverage)) >>
  first_assum ACCEPT_TAC
QED

Triviality compile_stmt_target_reference_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> target_reference_ty] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_target_reference compile_expr ce bt)
    (^target_reference_post) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (full_beta (Q.INST [`R` |-> `\e:expr. F`, `cfn` |-> `compile_expr`,
    `ce` |-> `ce`, `func` |-> `func`, `Q` |-> `Q`, `internal` |-> `internal`]
    compile_target_reference_shaped_invokes)) >>
  simp_tac bool_ss [cj 1 compile_expr_shape_mode, cj 1 compile_expr_ci_mono,
     supported_exists_false, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  impl_tac >- (rpt gen_tac >> qpat_assum `!e ety. _`
    (qspecl_then [`e`,`ty`] (qspecl_then [`st`,`x`,`next`] ACCEPT_TAC o CONJUNCT2))) >>
  disch_then (qspec_then `bt` ACCEPT_TAC)
QED

val target_pointer_ty = ``:(operand # data_location option # place_ty option)``;

Triviality compile_stmt_target_pointer_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> target_pointer_ty] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce) (compile_get_target_ptr compile_expr ce bt)
    (\r st. plain_operand st (FST r)) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_get_target_ptr_def] >>
  invoke_shape_bind (`^target_reference_post`) `r`
    (match_mp_tac (full_beta compile_stmt_target_reference_shaped_invokes) >>
     first_assum ACCEPT_TAC) >>
  simp[shape_mode_step_def, comp_return_def, added_insts_empty, shape_extends_refl_mode]
QED

fun guarded_compile_expr_tac e ty =
  strip_tac >> conj_tac >- simp[cj 1 compile_expr_ci_mono] >>
  Cases_on [QUOTE "compile_expr ce (", ANTIQUOTE (Parse.Term ty), QUOTE ") (",
    ANTIQUOTE (Parse.Term e), QUOTE ") st"] >>
  qpat_assum `!e ety. _` (qspecl_then [e,ty] mp_tac) >> simp[] >> metis_tac[];

Triviality compile_extend_stmt_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Extend bt src_e)) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  guarded_invoke_cut `internal` `\r st. cenv_shape_mode_ok F st ce /\ ^target_reference_post r st` `r`
    (simp[ci_mono_compile_target_reference, cj 1 compile_expr_ci_mono])
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     simp[cenv_shape_ok_stable_mode] >>
     match_mp_tac (full_beta compile_stmt_target_reference_shaped_invokes) >>
     first_assum ACCEPT_TAC) >>
  PairCases_on `r` >> simp_tac (srw_ss()) [LET_THM] >>
  rpt (CHANGED_TAC (simp[fixed_emit_no_invoke]) ORELSE BasicProvers.TOP_CASE_TAC) >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
    (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:unit``] shape_guarded_invoke_then_fixed)))) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (gen_tac >> guarded_compile_expr_tac `src_e:expr` `expr_type src_e`) >>
  simp_tac bool_ss [comp_ignore_bind_def] >> gen_tac >>
  fixed_guarded_invokes_tac [] >>
  FIRST [
    MATCH_ACCEPT_TAC (GEN_ALL (full_beta (contained_guard `F` (full_beta contained_target_recheck_invokes_guarded)))),
    MATCH_ACCEPT_TAC (GEN_ALL (full_beta (contained_guard `F` (full_beta contained_extend_array_invokes_guarded)))),
    guarded_compile_expr_tac `src_e:expr` `expr_type src_e`]
QED

fun guarded_target_pointer_cut name =
  guarded_invoke_cut `internal` `\r st. cenv_shape_mode_ok F st ce /\ plain_operand st (FST r)` name
    (simp[ci_mono_compile_get_target_ptr])
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     simp[cenv_shape_ok_stable_mode] >>
     match_mp_tac (full_beta compile_stmt_target_pointer_shaped_invokes) >>
     first_assum ACCEPT_TAC);

Triviality compile_base_assign_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Assign (BaseTarget bt) e)) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  IF_CASES_TAC
  >- (guarded_target_pointer_cut `dst_info` >>
      PairCases_on `dst_info` >> simp_tac (srw_ss()) [LET_THM] >>
      IF_CASES_TAC >> gen_tac >> strip_tac
      >- MATCH_ACCEPT_TAC (GEN_ALL (cj 3 (full_beta (contained_guard `F`
           (full_beta statement_fixed_steps_invokes_guarded))))) >>
      IF_CASES_TAC >>
      match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
        (cj 1 (full_beta contained_empty_slots_invokes_guarded))))) >> simp[]) >>
  simp_tac bool_ss [LET_THM] >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `src_vv0`
    (simp[cj 1 compile_expr_ci_mono])
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     simp_tac bool_ss [cenv_shape_ok_stable_mode] >>
     qpat_assum `!e ety. _` (qspecl_then [`e`,`expr_type e`] mp_tac) >> simp[]) >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce` `src_vv`
    (IF_CASES_TAC >> simp[materialization_no_invoke, ci_mono_refl, comp_return_def])
    (IF_CASES_TAC
     >- (ho_match_mp_tac (GEN_ALL (full_beta shaped_invoke_step_conseq)) >>
         qexistsl_tac [`\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v`,
           `\st. cenv_shape_mode_ok F st ce /\ value_shape_ok st (vv_with_type (lowered_value_type ce e) src_vv0)`] >>
         CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> conj_tac
         >- (match_mp_tac (full_beta (Q.INST [`R` |-> `\st. cenv_shape_mode_ok F st ce`]
               compile_snapshot_shaped_invokes)) >> simp[cenv_shape_ok_stable_mode]) >>
         Cases_on `src_vv0` >> simp[contextTheory.vv_with_type_def, value_shape_ok_def]) >>
     simp[shape_mode_step_def, comp_return_def, added_insts_empty, shape_extends_refl_mode]) >>
  guarded_target_pointer_cut `dst_info` >>
  simp_tac bool_ss [stmt_return_bind] >>
  Cases_on `FST (SND dst_info)` >> simp[] >>
  gen_tac >> disch_then (K ALL_TAC) >> qid_spec_tac `st` >>
  fixed_guarded_invokes_tac [ci_mono_unwrap_value, materialization_no_invoke,
    assignment_emit_steps_invokes] >>
  strip_tac >> irule no_invoke_steps_imply_contained >> simp[staging_steps_no_invoke]
QED


Triviality compile_augassign_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (AugAssign target_ty bt bop e)) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  guarded_target_pointer_cut `dst_info` >>
  simp_tac bool_ss [stmt_return_bind] >>
  Cases_on `FST (SND dst_info)` >> simp[fixed_emit_no_invoke] >>
  rename1 `FST (SND dst_info) = SOME loc` >>
  simp_tac bool_ss [stmt_return_bind] >>
  `(if loc = LocCode then compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca LocCode (FST dst_info)
    else emit_op (case loc of LocStorage => SLOAD | LocTransient => TLOAD | _ => MLOAD)
         [FST dst_info]) =
    compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca
      (if loc = LocCalldata then LocMemory else loc) (FST dst_info)` by
    (Cases_on `loc` >> simp[contextTheory.compile_ptr_load_def]) >>
  pop_assum SUBST1_TAC >>
  ho_match_mp_tac (GEN_ALL (full_beta shape_guarded_invoke_bind)) >>
  qexistsl_tac [`internal`, `\v st. cenv_shape_mode_ok F st ce`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- simp[ci_mono_compile_ptr_load] >>
  conj_tac
  >- (conj_tac
      >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
          irule_at Any loweringShapePropsTheory.compile_ptr_load_cenv_shape_mode >>
          simp[]) >>
      rpt gen_tac >> strip_tac >>
      qabbrev_tac `load_operand = compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca
          (if loc = LocCalldata then LocMemory else loc) (FST dst_info)` >>
      `EVERY (\i. i.inst_opcode = INVOKE ==> Q i)
        (added_insts st (SND (load_operand st)))` by
        (irule opcode_preservation_invoke_suffix >>
         simp[Abbr `load_operand`, symbolic_frame_ptr_load, code_prefix_frame_primitives,
              symbolic_frame_emit_op, symbolic_frame_emit_void,
              no_invoke_opcode_rule outcomes_free_ptr_load]) >>
      pop_assum mp_tac >> asm_simp_tac bool_ss [SND]) >>
  qx_gen_tac `cur_op` >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `rhs_op`
    (simp[ci_mono_lower_value_cfn, cj 1 compile_expr_ci_mono])
    (match_mp_tac (full_beta lower_value_shaped_invoke_in_cenv) >>
     qpat_assum `!e ety. _` (qspecl_then [`e`,`target_ty`] ACCEPT_TAC)) >>
  Cases_on `loc` >> fs[fixed_emit_no_invoke] >>
  gen_tac >> disch_then (K ALL_TAC) >> qid_spec_tac `st` >>
  fixed_guarded_invokes_tac [] >>
  FIRST [
    MATCH_ACCEPT_TAC (GEN_ALL (cj 1 (full_beta (contained_guard `F`
      (full_beta statement_fixed_steps_invokes_guarded))))),
    MATCH_ACCEPT_TAC (GEN_ALL (cj 2 (full_beta (contained_guard `F`
      (full_beta statement_fixed_steps_invokes_guarded)))))]
QED

Triviality tuple_store_single_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) internal
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st value)
    (compile_tuple_store_all ce [sty] [BaseTarget bt] [value]) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> conj_tac
  >- (mp_tac (Q.SPECL [`[sty]`,`[BaseTarget bt]`,`[value]`,`ce`,`internal`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.compile_tuple_store_all_shape_mode)) >>
      simp[expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `m = compile_tuple_store_all ce [sty] [BaseTarget bt] [value]` >>
  `^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q m` suffices_by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> disch_then (qspec_then `st` mp_tac) >>
     asm_simp_tac bool_ss [SND]) >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp_tac bool_ss [Abbr `m`, compile_tuple_store_all_def, stmt_return_bind] >>
  guarded_target_pointer_cut `dst_info` >>
  `(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  asm_simp_tac bool_ss [stmt_return_bind, comp_ignore_bind_def, comp_bind_assoc,
    exprSimAccountsTheory.comp_bind_comp_return] >>
  gen_tac >> disch_then (K ALL_TAC) >> qid_spec_tac `st'` >>
  rpt (FIRST [IF_CASES_TAC, CHANGED_TAC (simp[fixed_emit_no_invoke, assignment_emit_steps_invokes])]) >>
  gen_tac >>
  MATCH_ACCEPT_TAC (GEN_ALL (cj 3 (full_beta (contained_guard `F`
    (full_beta statement_fixed_steps_invokes_guarded)))))
QED


Triviality tuple_store_base_split:
  compile_tuple_store_all ce (sty::tys) (BaseTarget bt::targets) (value::vals) =
  comp_ignore_bind (compile_tuple_store_all ce [sty] [BaseTarget bt] [value])
    (compile_tuple_store_all ce tys targets vals)
Proof
  `(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  asm_simp_tac bool_ss [compile_tuple_store_all_def, stmt_return_bind, comp_ignore_bind_def,
    comp_bind_assoc, exprSimAccountsTheory.comp_bind_comp_return]
QED

Triviality tuple_store_all_shaped_coverage:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  !targets tys vals.
    ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vals)
      func Q (compile_tuple_store_all ce tys targets vals)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Induct_on `targets`
  >- (Cases >> Cases >>
      simp[compile_tuple_store_all_def, added_insts_return_every, ci_mono_refl]) >>
  qx_genl_tac [`target`,`src_types`] >> namedCases_on `src_types` ["","sty tys"]
  >- (Cases >> simp[compile_tuple_store_all_def, added_insts_return_every, ci_mono_refl]) >>
  qx_gen_tac `values` >> namedCases_on `values` ["","value vals"]
  >- simp[compile_tuple_store_all_def, added_insts_return_every, ci_mono_refl] >>
  Cases_on `target`
  >- (rename1 `BaseTarget bt::targets` >>
      `compile_tuple_store_all ce (sty::tys) (BaseTarget bt::targets) (value::vals) =
       comp_ignore_bind (compile_tuple_store_all ce [sty] [BaseTarget bt] [value])
         (compile_tuple_store_all ce tys targets vals)` by MATCH_ACCEPT_TAC tuple_store_base_split >>
      pop_assum SUBST1_TAC >>
      simp_tac bool_ss [comp_ignore_bind_def] >>
      guarded_invoke_cut `internal` `\u st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vals` `result`
        (simp[ci_mono_list_helpers])
        (ho_match_mp_tac (GEN_ALL (full_beta shaped_invoke_step_conseq)) >>
         qexistsl_tac [`\u st. (cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vals) /\ T`,
           `\st. (cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vals) /\
              (cenv_shape_mode_ok F st ce /\ plain_operand st value)`] >>
         CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
         conj_tac
         >- (ho_match_mp_tac (full_beta shaped_invoke_step_frame) >>
             CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
             conj_tac
             >- (match_mp_tac (full_beta tuple_store_single_shaped_invokes) >> first_assum ACCEPT_TAC) >>
             simp[cenv_shape_ok_stable_mode, loweringShapeRulesTheory.shape_stable_conj_mode,
               loweringShapeRulesTheory.shape_stable_plain_operands_mode]) >>
         simp[]) >>
      qpat_assum `!tys vals st. _` (qspecl_then [`tys`,`vals`] ACCEPT_TAC)) >>
  simp_tac bool_ss [compile_tuple_store_all_def, comp_ignore_bind_def, EVERY_DEF] >>
  qabbrev_tac `Frame = \st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vals` >>
  `shape_mode_stable F Frame` by
    simp[Abbr `Frame`, cenv_shape_ok_stable_mode, loweringShapeRulesTheory.shape_stable_conj_mode,
      loweringShapeRulesTheory.shape_stable_plain_operands_mode] >>
  `shape_mode_step F internal compiler_label Frame
    (emit_void INVALID []) (\u st. Frame st)` by
    (mp_tac (Q.SPECL [`internal`,`compiler_label`,`Frame`,`INVALID`,`[]`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_emit_void_mode)) >>
     simp (ETA_AX :: scalar_emission_shape_rules)) >>
  ho_match_mp_tac (GEN_ALL (full_beta shape_guarded_invoke_bind)) >>
  qexistsl_tac [`internal`, `\u st. Frame st`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- simp[fixed_emit_no_invoke] >>
  conj_tac
  >- (invoke_shape_with_no_invokes
        (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
         first_assum (irule_at Any) >> simp[Abbr `Frame`])
        (simp[fixed_emit_no_invoke])) >>
  simp_tac bool_ss [Abbr `Frame`] >>
  qpat_assum `!tys vals st. _` (qspecl_then [`tys`,`vals`] ACCEPT_TAC)
QED

Triviality tuple_stage_source_shaped:
  shape_mode_step F internal compiler_label
    (\st. cenv_shape_mode_ok F st ce /\ plain_operand st src)
    (if stage then
      do buf <- compile_alloc_buffer n;
         emit_void MCOPY [buf.buf_operand;src;Lit (n2w n)];
         comp_return buf.buf_operand
      od else comp_return src)
    (\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v)
Proof
  Cases_on `stage` >> simp_tac bool_ss [comp_ignore_bind_def] >>
  simp[loweringShapeRulesTheory.shape_step_return_mode] >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\buf st. (cenv_shape_mode_ok F st ce /\ plain_operand st src) /\
     plain_operand st buf.buf_operand` >> reverse conj_tac
  >- (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      irule_at Any compile_alloc_buffer_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce /\ plain_operand st src` >>
      simp[] >> ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
      simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[src]`) >>
  qx_gen_tac `buf` >> BETA_TAC >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok F st ce /\ plain_operand st buf.buf_operand` >>
  conj_tac >- simp[loweringShapeRulesTheory.shape_step_return_mode] >>
  `shape_mode_stable F (\st. cenv_shape_mode_ok F st ce /\
       plain_operand st buf.buf_operand)` by
    (ho_match_mp_tac loweringShapeRulesTheory.shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode] >> plain_invoke_frame_tac `[buf.buf_operand]`) >>
  irule loweringShapeRulesTheory.shape_step_conseq_mode >>
  irule_at Any (GEN_ALL loweringShapePropsTheory.shape_step_emit_void_plain_mode) >>
  qexists_tac `\st. cenv_shape_mode_ok F st ce /\ plain_operand st buf.buf_operand` >>
  simp[] >> scalar_emission_shape_tac []
QED

Triviality compile_tuple_unpack_shaped_coverage:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce /\ plain_operand st src)
    func Q (compile_tuple_unpack ce ty may_stage targets src)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_tuple_unpack_def, LET_THM, stmt_return_bind,
    arithmeticTheory.GREATER_DEF] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qmatch_goalsub_abbrev_tac `compile_tuple_load_all ce _ tys 0` >>
  qabbrev_tac `n = SUM (MAP (type_memory_bytes ce) tys)` >>
  `((may_stage /\ EXISTS (\t. ~is_word_type t) tys) /\ 0 < n /\
      ~ce.ce_target CapMcopy) <=>
    (((may_stage /\ EXISTS (\t. ~is_word_type t) tys) /\ 0 < n) /\
      ~ce.ce_target CapMcopy)` by simp[CONJ_ASSOC] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `stage = ((may_stage /\ EXISTS (\t. ~is_word_type t) tys) /\ 0 < n)` >>
  Cases_on `stage /\ ~ce.ce_target CapMcopy`
  >- simp[fixed_emit_no_invoke] >>
  asm_simp_tac bool_ss [] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  qabbrev_tac `stage_src =
      if stage then do buf <- compile_alloc_buffer n;
                       _0 <- emit_void MCOPY [buf.buf_operand;src;Lit (n2w n)];
                       comp_return buf.buf_operand
                    od
      else comp_return src` >>
  `!st. ci_mono st (SND (stage_src st)) /\
       EVERY (\i. i.inst_opcode = INVOKE ==> Q i) (added_insts st (SND (stage_src st)))` by
    (simp_tac bool_ss [Abbr `stage_src`] >> Cases_on `stage` >>
     asm_simp_tac bool_ss [] >> invoke_free_steps_tac []) >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `staged`
    (simp[])
    (invoke_shape_with_no_invokes
      (simp_tac bool_ss [Abbr `stage_src`] >>
       MATCH_ACCEPT_TAC (REWRITE_RULE [comp_ignore_bind_def] tuple_stage_source_shaped))
      (simp[])) >>
  guarded_invoke_cut `internal` `\vs st. cenv_shape_mode_ok F st ce /\ EVERY (plain_operand st) vs` `loaded`
    (simp[ci_mono_list_helpers])
    (invoke_shape_with_no_invokes
      (ho_match_mp_tac loweringShapeRulesTheory.shape_step_frame_mode >>
       simp[cenv_shape_ok_stable_mode, loweringShapePropsTheory.compile_tuple_load_all_shape_mode])
      (simp[assignment_emit_steps_invokes])) >>
  mp_tac (full_beta tuple_store_all_shaped_coverage) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`targets`,`tys`,`loaded`] ACCEPT_TAC)
QED

Triviality compile_tuple_assign_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
    (compile_stmt ce lc ty (Assign (TupleTarget targets) e)) (\v st. T) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >> simp_tac bool_ss [LET_THM] >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `src_vv`
    (simp[cj 1 compile_expr_ci_mono])
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     simp_tac bool_ss [cenv_shape_ok_stable_mode] >>
     qpat_assum `!e ety. _` (qspecl_then [`e`,`expr_type e`] mp_tac) >> simp[]) >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ plain_operand st v` `src`
    (simp[ci_mono_unwrap_value])
    (invoke_shape_with_no_invokes
      (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
       irule_at Any unwrap_value_shape_mode >> qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
       simp[cenv_shape_ok_stable_mode])
      (simp[ci_mono_unwrap_value, staging_steps_no_invoke, no_invoke_steps_imply_contained])) >>
  match_mp_tac (full_beta compile_tuple_unpack_shaped_coverage) >> first_assum ACCEPT_TAC
QED

Triviality shape_guarded_invokes_bind_mode:
  shape_mode_step F internal LP P m Post /\
  ^shape_guarded_invokes P func Q m /\
  (!v. ^(inst [alpha |-> beta] shape_guarded_invokes) (Post v) func Q (k v)) ==>
  ^(inst [alpha |-> beta] shape_guarded_invokes) P func Q (comp_bind m k)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  gen_tac >> strip_tac >> Cases_on `m st` >>
  rename1 `m st = (v,mid)` >>
  `shape_state mid /\ Post v mid` by
    (qpat_assum `shape_mode_step _ _ _ _ _ _`
      (mp_tac o Q.SPECL [`st`,`v`,`mid`] o PURE_REWRITE_RULE [shape_mode_step_def]) >> simp[]) >>
  qpat_assum `!v st. shape_state st /\ Post v st ==> _`
      (qspecl_then [`v`,`mid`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `m st = (v,mid)` (fn eq =>
    qpat_assum `!st. shape_state st /\ P st ==> ci_mono _ _ /\ _`
      (mp_tac o SIMP_RULE bool_ss [eq,SND] o Q.SPEC `st`)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  asm_simp_tac bool_ss [comp_bind_def, LET_THM, UNCURRY, FST, SND] >>
  conj_tac >- (irule ci_mono_trans >> qexists_tac `mid` >> simp[]) >>
  `cs_extends st mid /\ cs_extends mid (SND (k v mid))` by fs[ci_mono_def] >>
  drule_all_then SUBST1_TAC added_insts_append >>
  simp[EVERY_APPEND] >> metis_tac[fn_has_code_split]
QED

Triviality shape_guarded_invokes_after_prefix:
  shape_mode_step F internal LP P m Post /\
  ^contained_invokes_guarded func Q m /\
  (!v. ^(inst [alpha |-> beta] shape_guarded_invokes) (Post v) func Q (k v)) ==>
  ^(inst [alpha |-> beta] shape_guarded_invokes) P func Q (comp_bind m k)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta (Q.INST [`LP` |-> `LP`, `internal` |-> `internal`,
    `Post` |-> `Post`] shape_guarded_invokes_bind_mode)) >>
  simp[] >> metis_tac[]
QED

val shaped_module_invoke_cut = ``\mods deploy func inst.
  ^at_shaped_invoke_cut (^invoke_module_env mods deploy) func inst``;

val shaped_module_body_coverage = ``\mods deploy.
  !ce lc rt ss func. ^invoke_module_env mods deploy ce ==>
    ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc)
      func (^shaped_module_invoke_cut mods deploy func)
      (compile_stmts ce lc rt ss)``;

Triviality guarded_body_shaped_invokes:
  ^invoke_module_env mods deploy ce /\ ^shaped_module_body_coverage mods deploy ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce)
    func (^shaped_module_invoke_cut mods deploy func)
    (compile_guarded_body ce nr key trans view ss rt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_guarded_body_def, comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (full_beta shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\u st. cenv_shape_mode_ok F st ce`,`compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (Cases_on `nr` >> simp[loweringShapeRulesTheory.shape_step_return_mode] >>
      irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      irule_at Any compile_nonreentrant_lock_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
      simp[cenv_shape_ok_stable_mode]) >>
  conj_tac >- (Cases_on `nr` >> simp[index_nonreentrant_lock, comp_return_def,
    added_insts_empty, ci_mono_refl]) >>
  gen_tac >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] shape_guarded_invoke_then_fixed)))) >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!ce lc rt ss func. _`
        (qspecl_then [`ce`,`NoLoop`,`case rt of NONE => BaseT BoolT | SOME ty => ty`,`ss`,`func`] mp_tac) >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      simp_tac bool_ss [loop_ctx_shape_ok_def, optionTheory.option_case_def] >>
      simp_tac bool_ss [] >> metis_tac[]) >>
  gen_tac >> Cases_on `rt` >> Cases_on `nr` >>
  PURE_ONCE_REWRITE_TAC [comp_bind_def] >>
  simp_tac bool_ss [comp_get_def, UNCURRY, LET_THM] >>
  qx_gen_tac `st` >> Cases_on `block_is_terminated st` >>
  invoke_free_steps_tac [return_emit_steps_invokes]
QED

Triviality fallback_body_shaped_invokes:
  ^invoke_module_env mods deploy ce /\ ^shaped_module_body_coverage mods deploy ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce)
    func (^shaped_module_invoke_cut mods deploy func)
    (compile_fallback_body ce pay nr key trans view ss rt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `compile_fallback_body ce pay nr key trans view ss rt =
    comp_ignore_bind (compile_entry_checks 4 pay)
      (compile_guarded_body ce nr key trans view ss rt)` by
    (simp[compile_fallback_body_def, compile_entry_checks_def, comp_ignore_bind_def,
          comp_bind_assoc, stmt_return_bind, exprSimAccountsTheory.comp_bind_comp_return,
          FUN_EQ_THM, oneTheory.one]) >>
  pop_assum SUBST1_TAC >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
    (full_beta shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\u st. cenv_shape_mode_ok F st ce`,`compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      irule_at Any compile_entry_checks_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce` >> simp[cenv_shape_ok_stable_mode]) >>
  conj_tac
  >- MATCH_ACCEPT_TAC (full_beta (Q.INST [`Q` |-> `^shaped_module_invoke_cut mods deploy func`]
         index_entry_checks)) >>
  gen_tac >> ho_match_mp_tac (GEN_ALL (full_beta guarded_body_shaped_invokes)) >>
  conj_tac >- simp[] >>
  first_assum ACCEPT_TAC
QED

Triviality register_positional_module_shape:
  ^invoke_module_env mods deploy ce ==>
  shape_mode_step F F compiler_label (\st. cenv_shape_mode_ok F st ce)
    (compile_register_positional_args ce args offset)
    (\ce' st. cenv_shape_mode_ok F st ce' /\ ^invoke_module_env mods deploy ce')
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (Q.SPECL [`args`,`ce`,`offset`] (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
    compile_register_positional_args_shape_mode)) >>
  PURE_REWRITE_TAC [shape_mode_step_def, shape_fresh_names_unrestricted] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  res_tac >> rule_assum_tac (CONV_RULE (TOP_DEPTH_CONV BETA_CONV)) >> simp[] >>
  drule entryStateRelTheory.compile_register_positional_args_cenv >> strip_tac >>
  qpat_assum `x = ce with ce_vars := _` (fn eq =>
    simp [BETA_RULE (AP_TERM ``\env:compile_env. env.ce_func_ids`` eq),
      BETA_RULE (AP_TERM ``\env:compile_env. env.ce_func_param_types`` eq),
      BETA_RULE (AP_TERM ``\env:compile_env. env.ce_func_info`` eq), BETA_RULE (AP_TERM ``\env:compile_env. env.ce_is_ctor`` eq)])
QED

Triviality external_body_shaped_invokes:
  ^invoke_module_env mods deploy ce /\ ^shaped_module_body_coverage mods deploy ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce)
    func (^shaped_module_invoke_cut mods deploy func)
    (compile_external_function_body ce args nr key trans view ss rt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_external_function_body_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (full_beta shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,
    `\ce' st. cenv_shape_mode_ok F st ce' /\ ^invoke_module_env mods deploy ce'`,
    `compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- (match_mp_tac (full_beta register_positional_module_shape) >> simp[]) >>
  conj_tac
  >- (MATCH_ACCEPT_TAC (full_beta (Q.INST
        [`Q` |-> `^shaped_module_invoke_cut mods deploy func`]
        (contained_guard `T` (full_beta register_positional_no_invoke_guarded))))) >>
  qx_gen_tac `ce'` >> qx_gen_tac `st` >> strip_tac >>
  mp_tac (full_beta (Q.INST [`ce` |-> `ce':compile_env`, `mods` |-> `mods`,
    `deploy` |-> `deploy`, `func` |-> `func`, `nr` |-> `nr`, `key` |-> `key`,
    `trans` |-> `trans`, `view` |-> `view`, `ss` |-> `ss`, `rt` |-> `rt`]
    guarded_body_shaped_invokes)) >>
  impl_tac >- (conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `st` mp_tac) >> simp[]
QED

Triviality packaged_external_body_shaped_invokes:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  ^invoke_module_env mods deploy ce /\ ^shaped_module_body_coverage mods deploy ==>
  ^shape_unit_guarded (K T) func (^shaped_module_invoke_cut mods deploy func)
    (compile_external_fn_body (ce,args,mincd,pay,nr,key,trans,view,ss,rt))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_external_fn_body_def, comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
    (full_beta shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\u st. T`,`compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp_tac bool_ss [compile_entry_checks_shape_mode, combinTheory.K_THM] >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`Q` |-> `^shaped_module_invoke_cut mods deploy func`,
        `func` |-> `func`, `mincd` |-> `mincd`, `pay` |-> `pay`] index_entry_checks)) >>
      simp_tac bool_ss []) >>
  qx_gen_tac `st` >>
  mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `args` |-> `args`,
    `mods` |-> `mods`, `deploy` |-> `deploy`, `func` |-> `func`]
    external_body_shaped_invokes)) >>
  impl_tac >- (conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `st` mp_tac) >>
  simp[cenv_static_ok_shape_ok_mode]
QED

Triviality runtime_package_shaped_invokes:
  ^shaped_module_body_coverage mods F ==>
  ^shape_unit_guarded (K T) func (^shaped_module_invoke_cut mods F func)
    (compile_external_fn_body (SND (set_external_package_target target
      (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss))))))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `pkg = set_external_package_target target
    (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))` >>
  `external_fn_shape_mode_ok F pkg` by
    simp[Abbr `pkg`, package_external_fn_unit_shape_dynamic] >>
  PairCases_on `pkg` >>
  qpat_assum `Abbrev ((_,_,_,_,_,_,_,_,_,_,_) = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule (full_beta external_module_package_fields) >> strip_tac >>
  fs[external_fn_shape_mode_ok_def] >>
  mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `mods` |-> `mods`,
    `func` |-> `func`, `ce` |-> `pkg1`, `args` |-> `pkg2`,
    `mincd` |-> `pkg3`, `pay` |-> `pkg4`, `nr` |-> `pkg5`,
    `key` |-> `pkg6`, `trans` |-> `pkg7`, `view` |-> `pkg8`,
    `ss` |-> `pkg9`, `rt` |-> `pkg10`] packaged_external_body_shaped_invokes)) >>
  fs[SND, combinTheory.K_THM]
QED

Triviality runtime_fallback_shaped_invokes:
  ^shaped_module_body_coverage mods F ==>
  ^shape_unit_guarded (K T) func (^shaped_module_invoke_cut mods F func)
    (^index_fallback_action
      (set_fallback_package_target target
        (package_fallback_fn_unit mods tr (keys:string -> num) fb)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Cases_on `fb`
  >- (simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
        compile_empty_revert_def] >> gen_tac >> disch_tac >> invoke_contained_steps_tac []) >>
  PairCases_on `x` >>
  qabbrev_tac `pkg = set_fallback_package_target target
    (package_fallback_fn_unit mods tr keys (SOME (x0,x1,x2,x3,x4,x5,x6,x7,x8)))` >>
  `fallback_shape_mode_ok F pkg` by
    simp[Abbr `pkg`, packaged_fallback_shape_dynamic] >>
  qabbrev_tac `start_env = build_compile_env_unit mods x0 External x1 x4 x5 x7 x8 tr` >>
  `^invoke_module_env mods F start_env` by
    (BETA_TAC >> simp[Abbr `start_env`, build_compile_env_unit_def, LET_THM] >>
     rpt (pairarg_tac >> simp[])) >>
  qpat_assum `Abbrev (start_env = _)` (fn eq =>
    fs[Abbr `pkg`, package_fallback_fn_unit_def, set_fallback_package_target_def,
      LET_THM, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
  qx_gen_tac `st` >> strip_tac >>
  qmatch_goalsub_abbrev_tac
    `compile_fallback_body ce (x1 = Payable) x2 (keys x4) tr (x1 = View) x8
      (if x7 = NoneT then NONE else SOME x7) st` >>
  mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `mods` |-> `mods`,
    `func` |-> `func`, `ce` |-> `ce`, `pay` |-> `x1 = Payable`, `nr` |-> `x2`,
    `key` |-> `(keys:string -> num) x4`, `trans` |-> `tr`, `view` |-> `x1 = View`, `ss` |-> `x8`,
    `rt` |-> `if x7 = NoneT then NONE else SOME x7`] fallback_body_shaped_invokes)) >>
  impl_tac
  >- (Cases_on `x7 = NoneT` >>
      fs[Abbr `ce`, update_cenv_ret_abi_def, update_cenv_nonreentrant_def]) >>
  disch_then (qspec_then `st` mp_tac) >>
  fs[fallback_shape_mode_ok_def, cenv_static_ok_shape_ok_mode]
QED

val selector_body_prefix = ``\mid sel lbl.
  do test <- emit_op EQ [mid; Lit (n2w sel)];
     next <- fresh_label "next";
     emit_inst JNZ [test; Label lbl; Label next] [];
     new_block lbl;
     comp_return next
  od``;

Triviality selector_body_prefix_shape:
  jump_label_ok lbl /\ ~label_sfx "next" lbl ==>
  shape_mode_step F F jump_label_ok (\st. plain_operand st mid)
    (^selector_body_prefix mid sel lbl)
    (\next st. plain_operand st mid /\ compiler_label next)
Proof
  BETA_TAC >> strip_tac >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  irule shape_step_pre_fact_mode >> qexists_tac `~is_label_operand mid` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\op st. plain_operand st mid /\ plain_operand st op` >>
  reverse conj_tac
  >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
      conj_tac >-
        (qspec_then `[mid]` mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
           loweringShapeRulesTheory.shape_stable_plain_operands_mode) >> simp[]) >>
      simp[lowered_inst_mode_ok_def, unitShapeDefsTheory.raw_opcode_ok_def,
        unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
        unitShapeDefsTheory.operand_case_not_label, unitShapeDefsTheory.is_read0_opcode_def,
        mk_inst_def, is_terminator_def, is_param_opcode_def,
        inst_jump_labels_ok_def, label_or_plain_def, plain_operand_def,
        stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `test` >> BETA_TAC >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\next st. (plain_operand st mid /\ plain_operand st test) /\
    compiler_label next /\ label_sfx "next" next` >>
  reverse conj_tac
  >- (ho_match_mp_tac invoke_label_sfx >>
      qspec_then `[mid;test]` mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
        loweringShapeRulesTheory.shape_stable_plain_operands_mode) >> simp[]) >>
  qx_gen_tac `next` >> BETA_TAC >>
  irule shape_step_pre_fact_mode >>
  qexists_tac `~is_label_operand test /\ compiler_label next /\ label_sfx "next" next` >>
  conj_tac >- simp[plain_operand_def] >> strip_tac >>
  `lbl <> next` by metis_tac[] >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\u st. plain_operand st mid /\ plain_operand st test` >>
  reverse conj_tac
  >- (asm_simp_tac bool_ss [] >> ho_match_mp_tac shape_step_emit_inst_under_mode >>
      conj_tac >-
        (qspec_then `[mid;test]` mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
           loweringShapeRulesTheory.shape_stable_plain_operands_mode) >> simp[]) >>
      simp[lowered_inst_mode_ok_def, unitShapeDefsTheory.raw_opcode_ok_def,
        unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
        unitShapeDefsTheory.operand_case_not_label, unitShapeDefsTheory.is_read0_opcode_def,
        mk_inst_def, is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
        jump_label_ok_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def] >>
      rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def, jump_label_ok_def]) >>
  gen_tac >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\u st. plain_operand st mid /\ plain_operand st test` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_return_mode >> simp[]) >>
  ho_match_mp_tac loweringShapeRulesTheory.shape_step_new_block_mode >> simp[] >>
  qspec_then `[mid;test]` mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
    loweringShapeRulesTheory.shape_stable_plain_operands_mode) >> simp[]
QED

Triviality selector_case_prefix_bind:
  compile_selector_case mid sel lbl matched =
    comp_bind (^selector_body_prefix mid sel lbl)
      (\next. do matched; new_block next; comp_return () od)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp[compile_selector_case_def, comp_ignore_bind_def, comp_bind_assoc, stmt_return_bind]
QED

Triviality selector_case_shaped_invokes_framed:
  jump_label_ok lbl /\ ~label_sfx "next" lbl /\ shape_mode_stable F R /\
  ^shape_unit_guarded R func Q matched ==>
  ^shape_unit_guarded (\st. plain_operand st mid /\ R st) func Q
    (compile_selector_case mid sel lbl matched)
Proof
  BETA_TAC >> strip_tac >>
  PURE_REWRITE_TAC [full_beta selector_case_prefix_bind] >>
  mp_tac (full_beta (Q.INST [
    `P` |-> `\st. plain_operand st mid /\ R st`,
    `Post` |-> `\next st. R st`,
    `LP` |-> `jump_label_ok`, `internal` |-> `F`,
    `m` |-> `^selector_body_prefix mid sel lbl`,
    `k` |-> `\next. do (matched:compile_state -> unit # compile_state);
                           new_block next; comp_return () od`,
    `Q` |-> `Q`, `func` |-> `func`] (contained_guard `F`
    (INST_TYPE [alpha |-> ``:string``, beta |-> ``:unit``]
      shape_guarded_invokes_after_prefix)))) >>
  impl_tac >| [ALL_TAC, simp_tac bool_ss []] >>
  conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_frame_mode) >>
      qexistsl_tac [`R`, `\next st. plain_operand st mid /\ compiler_label next`,
        `\st. plain_operand st mid`, `jump_label_ok`] >>
      simp[full_beta selector_body_prefix_shape]) >>
  conj_tac >- invoke_contained_steps_tac [] >>
  qx_gen_tac `next` >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  mp_tac (full_beta (Q.INST [
    `P` |-> `R:compile_state -> bool`, `m` |-> `matched`,
    `k` |-> `\u:unit. comp_bind (new_block next) (\l. comp_return ())`,
    `func` |-> `func`, `Q` |-> `Q`] (contained_guard `F`
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] shape_guarded_invoke_then_fixed)))) >>
  impl_tac >| [ALL_TAC, simp_tac bool_ss []] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> Cases_on `new_block next st` >>
  simp[comp_bind_def, comp_return_def, LET_THM, UNCURRY, FST, SND] >>
  mp_tac (Q.INST [`P` |-> `\i. i.inst_opcode = INVOKE ==> Q i`,
    `sa` |-> `st`, `lbl` |-> `next`] added_insts_new_block_every) >>
  PURE_ASM_REWRITE_TAC [SND] >> strip_tac >> rpt conj_tac >> rpt strip_tac >>
  first_assum ACCEPT_TAC
QED

Triviality selector_case_shaped_invokes:
  jump_label_ok lbl /\ ~label_sfx "next" lbl /\
  ^shape_unit_guarded (K T) func Q matched ==>
  ^shape_unit_guarded (\st. plain_operand st mid) func Q
    (compile_selector_case mid sel lbl matched)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (full_beta (Q.INST [`R` |-> `K T:compile_state -> bool`]
    selector_case_shaped_invokes_framed)) >>
  asm_simp_tac bool_ss [combinTheory.K_THM, shape_mode_stable_def]
QED

Triviality selector_case_keeps_method_id:
  jump_label_ok lbl /\ ~label_sfx "next" lbl /\
  shape_mode_step F F jump_label_ok (K T) matched (\u st. T) ==>
  shape_mode_step F F jump_label_ok (\st. plain_operand st mid)
    (compile_selector_case mid sel lbl matched) (\u st. plain_operand st mid)
Proof
  strip_tac >> PURE_REWRITE_TAC [full_beta selector_case_prefix_bind] >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\next st. plain_operand st mid /\ compiler_label next` >>
  reverse conj_tac >- simp[full_beta selector_body_prefix_shape] >>
  qx_gen_tac `next` >> BETA_TAC >> PURE_REWRITE_TAC [comp_ignore_bind_def, stmt_return_bind] >>
  irule shape_step_pre_fact_mode >> qexists_tac `compiler_label next` >>
  conj_tac >- simp[] >> strip_tac >> asm_simp_tac bool_ss [] >>
  `shape_mode_stable F (\st. plain_operand st mid)` by
    (qspec_then `[mid]` mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
      loweringShapeRulesTheory.shape_stable_plain_operands_mode) >> simp[]) >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\u st. plain_operand st mid` >>
  conj_tac
  >- (gen_tac >> BETA_TAC >>
      irule loweringShapeRulesTheory.shape_step_bind_mode >>
      qexists_tac `\u st. plain_operand st mid` >>
      conj_tac >- (gen_tac >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_return_mode >> simp[]) >>
      ho_match_mp_tac loweringShapeRulesTheory.shape_step_new_block_mode >> simp[jump_label_ok_def]) >>
  drule (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_frame_mode) >>
  disch_then (qspec_then `\st. plain_operand st mid` mp_tac) >>
  simp[combinTheory.K_THM]
QED

Triviality linear_selector_checks_shaped_invokes:
  EVERY (\(sel,lbl). isPREFIX "fn_" lbl) sels /\
  EVERY (external_fn_shape_mode_ok F) exts /\
  EVERY (\p. ^shape_unit_guarded (K T) func Q
    (compile_external_fn_body (SND p))) exts ==>
  ^shape_unit_guarded (\st. plain_operand st mid) func Q
    (compile_linear_fn_checks mid sels exts)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  Induct_on `sels`
  >- simp[compile_linear_fn_checks_def, added_insts_return_every] >>
  qx_gen_tac `entry` >> PairCases_on `entry` >>
  simp_tac bool_ss [EVERY_DEF, UNCURRY, FST, SND] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_linear_fn_checks_def] >>
  Cases_on `ALOOKUP exts entry1` >>
  asm_simp_tac bool_ss [optionTheory.option_case_def]
  >- fs[comp_ignore_bind_def, stmt_return_bind] >>
  rename1 `ALOOKUP exts lbl = SOME pkg` >>
  `MEM (lbl,pkg) exts` by metis_tac[alistTheory.ALOOKUP_MEM] >>
  `jump_label_ok lbl /\ ~label_sfx "next" lbl` by
    (conj_tac >- simp[jump_label_ok_def] >>
     Cases_on `lbl` >> fs[label_sfx_def, fresh_label_output_def]) >>
  `shape_mode_step F F jump_label_ok (K T) (compile_external_fn_body pkg) (\u st. T)` by
    (mp_tac (Q.SPECL [`lbl`,`pkg`] (Q.INST [`static` |-> `F`]
       (unrestricted_shape loweringShapePropsTheory.compile_external_fn_body_shape_mode))) >>
     fs[EVERY_MEM, combinTheory.K_DEF]) >>
  `^shape_unit_guarded (K T) func Q (compile_external_fn_body pkg)` by
    (qpat_assum `EVERY (\p. !st. _) exts`
       (qspec_then `(lbl,pkg)` mp_tac o PURE_ONCE_REWRITE_RULE [EVERY_MEM]) >>
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     asm_simp_tac bool_ss [SND, combinTheory.K_THM]) >>
  pop_assum (assume_tac o full_beta) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  mp_tac (full_beta (Q.INST [`LP` |-> `jump_label_ok`, `internal` |-> `F`,
    `P` |-> `\st. plain_operand st mid`, `Post` |-> `\u:unit st. plain_operand st mid`,
    `m` |-> `compile_selector_case mid entry0 lbl (compile_external_fn_body pkg)`,
    `k` |-> `\u:unit. compile_linear_fn_checks mid sels exts`,
    `Q` |-> `Q`, `func` |-> `func`]
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``] shape_guarded_invokes_bind_mode))) >>
  impl_tac >| [ALL_TAC, simp_tac bool_ss []] >>
  conj_tac >- (irule selector_case_keeps_method_id >> simp[]) >>
  conj_tac >- (match_mp_tac (full_beta selector_case_shaped_invokes) >> simp[]) >>
  gen_tac >> fs[]
QED

fun entry_fixed_prefix ret_ty =
  simp_tac bool_ss [] >>
  ho_match_mp_tac (GEN_ALL (SIMP_RULE bool_ss [] (full_beta
    (Q.INST [`P` |-> `\st:compile_state. T`] (contained_guard `F`
      (INST_TYPE [alpha |-> ret_ty, beta |-> ``:unit``]
         shape_guarded_invokes_after_prefix))))));

Triviality linear_entry_shaped_invokes:
  EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) sels /\
  EVERY (external_fn_shape_mode_ok F) exts /\
  EVERY (\p. ^shape_unit_guarded (K T) func Q (compile_external_fn_body (SND p))) exts /\
  ^shape_unit_guarded (K T) func Q (^index_fallback_action fb) ==>
  ^shape_unit_guarded (K T) func Q
    (compile_generate_runtime sels exts [] fb Linear bc md db info)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `(\u:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  asm_simp_tac (srw_ss()) [compile_generate_runtime_def, compile_internal_fn_bodies_def,
    LET_THM, comp_ignore_bind_def, comp_bind_assoc, stmt_return_bind,
    exprSimAccountsTheory.comp_bind_comp_return] >>
  entry_fixed_prefix ``:string`` >>
  qexistsl_tac [`F`, `\l st. compiler_label l /\ label_sfx "fallback" l`, `jump_label_ok`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `jump_label_ok`, `\st. T`, `"fallback"`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode)) >>
      simp[shape_mode_stable_def]) >>
  conj_tac >- simp[added_insts_fresh_label_every] >>
  qx_gen_tac `fallback_lbl` >>
  Cases_on `compiler_label fallback_lbl /\ label_sfx "fallback" fallback_lbl` >>
  asm_simp_tac bool_ss [] >>
  `jump_label_ok fallback_lbl` by fs[jump_label_ok_def] >>
  `~label_sfx "dispatch" fallback_lbl` by
    (`"fallback" <> "dispatch"` by EVAL_TAC >>
     metis_tac[loweringShapeRulesTheory.label_sfx_distinct]) >>
  entry_fixed_prefix ``:operand`` >>
  qexistsl_tac [`F`, `\mid st. plain_operand st mid`, `jump_label_ok`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- simp[loweringShapePropsTheory.compile_linear_dispatch_prefix_shape_mode] >>
  conj_tac >- MATCH_ACCEPT_TAC (full_beta index_linear_dispatch_prefix) >>
  qx_gen_tac `mid` >>
  `EVERY (\(sel,lbl). isPREFIX "fn_" lbl) (MAP (\(sel,lbl,z). (sel,lbl)) (sels:(num # string # bool) list))` by
    (qpat_x_assum `EVERY _ sels` mp_tac >>
     simp[EVERY_MAP, EVERY_MEM, FORALL_PROD]) >>
  ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
    shape_guarded_invokes_bind_mode))) >>
  qexistsl_tac [`F`, `\u:unit st. T`, `jump_label_ok`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- simp[loweringShapePropsTheory.compile_linear_fn_checks_shape_mode] >>
  conj_tac >- (match_mp_tac (full_beta linear_selector_checks_shaped_invokes) >> simp[]) >>
  gen_tac >>
  entry_fixed_prefix ``:unit`` >>
  qexistsl_tac [`F`, `\u:unit st. T`, `jump_label_ok`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (ho_match_mp_tac shape_step_emit_inst_under_mode >>
      simp[shape_mode_stable_def, lowered_inst_mode_ok_def, unitShapeDefsTheory.raw_opcode_ok_def,
        unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
        unitShapeDefsTheory.operand_case_not_label, unitShapeDefsTheory.is_read0_opcode_def,
        mk_inst_def, is_terminator_def, is_param_opcode_def, inst_jump_labels_ok_def,
        label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
  conj_tac >- simp[fixed_emit_no_invoke] >>
  gen_tac >>
  entry_fixed_prefix ``:string`` >>
  qexistsl_tac [`F`, `\l st. T`, `jump_label_ok`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- (ho_match_mp_tac loweringShapeRulesTheory.shape_step_new_block_mode >>
    simp[shape_mode_stable_def]) >>
  conj_tac >- simp[added_insts_new_block_every] >>
  gen_tac >> fs[combinTheory.K_THM]
QED

Triviality internal_package_shaped_invoke_coverage:
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods trans keys deploy cap)
    (sources:(num option # function_mutability # bool # bool # string #
      (string # type) list # expr list # type # stmt list) list) /\
  MEM (func.fn_name,ce,params,has_buf,nr,key,use_trans,view,ctor,ilen,ss,rt) packages /\
  cenv_static_mode_ok F ce /\ ^shaped_module_body_coverage mods deploy /\
  shape_state entry /\ internal_label_ok entry.cs_current_bb /\
  compile_internal_function ce params has_buf nr key use_trans view ctor ilen ss rt
    entry = ((),after) /\ fn_has_code entry after func ==>
  EVERY (\i. i.inst_opcode = INVOKE ==> ^shaped_module_invoke_cut mods deploy func i)
    (added_insts entry after)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `^invoke_module_env mods deploy ce` by
    (qpat_x_assum `MEM (_,_,_,_,_,_,_,_,_,_,_,_) packages` mp_tac >>
     qpat_assum `packages = MAP _ sources` (fn eq =>
       simp_tac bool_ss [eq, MEM_MAP, combinTheory.o_DEF]) >>
     strip_tac >> BETA_TAC >>
     qpat_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _`
       (mp_tac o CONJUNCT1 o MATCH_MP (full_beta internal_package_invoke_module_env) o SYM) >>
     strip_tac >> asm_rewrite_tac []) >>
  pop_assum (assume_tac o full_beta) >>
  mp_tac (full_beta (Q.INST [`E` |-> `\inner. ^invoke_module_env mods deploy inner /\ IS_SOME inner.ce_return_pc`,
    `Q` |-> `^shaped_module_invoke_cut mods deploy func`, `ce` |-> `ce`,
    `params` |-> `params`, `has_rb` |-> `has_buf`, `trans` |-> `use_trans`,
    `cap` |-> `ilen`, `ss` |-> `ss`] compile_internal_function_shaped_invokes)) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- simp[] >>
      qx_gen_tac `inner` >> strip_tac >> conj_tac
      >- (mp_tac (Q.SPECL [`inner`, `NoLoop`, `case rt of NONE => BaseT BoolT | SOME ty => ty`, `ss`]
            (cj 2 (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_stmt_shape_mode))) >>
          simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape, loop_ctx_shape_ok_def]) >>
      rpt gen_tac >> strip_tac >>
      qpat_assum `!ce lc rt ss func. _`
        (qspecl_then [`inner`, `NoLoop`, `case rt of NONE => BaseT BoolT | SOME ty => ty`,
          `ss`, `func`] mp_tac) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      disch_then (qspec_then `st` mp_tac) >>
      qpat_assum `compile_stmts inner NoLoop _ ss st = _`
        (fn eq => PURE_REWRITE_TAC [eq, SND, loop_ctx_shape_ok_def]) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      disch_then (mp_tac o CONJUNCT2) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`entry`, `()`, `after`] mp_tac o CONJUNCT2) >>
  simp[]
QED

Triviality internal_package_labels_from_descriptors:
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) ==>
  EVERY (\pkg. internal_label_ok (FST pkg)) packages
Proof
  simp[internal_fn_descriptors_map, EVERY_MAP] >> simp[EVERY_MEM, FORALL_PROD]
QED

Triviality runtime_internal_packages_shaped_invokes:
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0)
    (sources:(num option # function_mutability # bool # bool # string #
      (string # type) list # expr list # type # stmt list) list) /\
  EVERY (internal_fn_shape_mode_ok F) packages /\ ^shaped_module_body_coverage mods F ==>
  !func ce params has_buf nr key trans view ctor ilen ss rt.
    MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,rt) packages ==>
    !entry after.
      shape_state entry /\ internal_label_ok entry.cs_current_bb /\
      compile_internal_function ce params has_buf nr key trans view ctor ilen ss rt
        entry = ((),after) /\ fn_has_code entry after func ==>
      EVERY (\i. i.inst_opcode = INVOKE ==> ^shaped_module_invoke_cut mods F func i)
        (added_insts entry after)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >> strip_tac >>
  map_every qx_gen_tac [`func`,`ce`,`params`,`has_buf`,`nr`,`key`,`trans'`,`view`,
    `ctor`,`ilen`,`ss`,`rt`] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `cenv_static_mode_ok F ce` by
    (qpat_assum `EVERY (internal_fn_shape_mode_ok F) packages`
       (qspec_then `(func.fn_name,ce,params,has_buf,nr,key,trans',view,ctor,ilen,ss,rt)` mp_tac o
        PURE_ONCE_REWRITE_RULE [EVERY_MEM]) >>
     simp[internal_fn_shape_mode_ok_def]) >>
  simp_tac bool_ss [LENGTH_NIL] >>
  match_mp_tac (SIMP_RULE bool_ss [LENGTH_NIL] (full_beta (Q.INST [`packages` |-> `packages`, `target` |-> `target`,
    `sources` |-> `sources`, `trans` |-> `T`, `keys` |-> `K global_nonreentrant_slot`,
    `deploy` |-> `F`, `cap` |-> `0n`, `ce` |-> `ce`, `params` |-> `params`, `has_buf` |-> `has_buf`,
    `nr` |-> `nr`, `key` |-> `key`, `use_trans` |-> `trans'`, `view` |-> `view`,
    `ctor` |-> `ctor`, `ilen` |-> `ilen`, `ss` |-> `ss`, `rt` |-> `rt`]
    internal_package_shaped_invoke_coverage))) >>
  qpat_assum `!ce lc rt ss func. _` (assume_tac o SIMP_RULE bool_ss [LENGTH_NIL]) >>
  asm_simp_tac bool_ss [LENGTH_NIL]
QED

Triviality runtime_linear_module_shaped_invokes:
  run_lowering sels externals packages fallback rp 0 0 [] info "__entry" = SOME unit /\
  sels = build_selectors (type_env_all_modules mods) (MAP SND exts) /\
  externals = MAP (set_external_package_target rp.rpol_target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts /\
  packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0)
    (sources:(num option # function_mutability # bool # bool # string #
      (string # type) list # expr list # type # stmt list) list) /\
  fallback = set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot : string -> num) fb) /\
  ^shaped_module_body_coverage mods F ==>
  !func inst. MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> ^shaped_module_invoke_cut mods F func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) sels` by
    (qpat_assum `sels = _` SUBST1_TAC >>
     simp[loweringShapePropsTheory.build_selectors_fn_labels]) >>
  `EVERY (\p. isPREFIX "fn_" (FST p)) externals` by
    (qpat_assum `externals = _` SUBST1_TAC >>
     simp[EVERY_MAP, EVERY_MEM, FORALL_PROD, package_external_fn_unit_def,
       set_external_package_target_def, IS_PREFIX_APPEND]) >>
  `EVERY (internal_fn_shape_mode_ok F) packages /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages)` by
    (drule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
     impl_tac
     >- simp[EVERY_MEM, FORALL_PROD, expr_shape_root_mode_dynamic,
          dynamic_raw_expr_shape, dynamic_raw_stmt_shape] >>
     disch_then ACCEPT_TAC) >>
  drule internal_package_labels_from_descriptors >> strip_tac >>
  `EVERY (external_fn_shape_mode_ok F) externals /\ fallback_shape_mode_ok F fallback` by
    (qpat_assum `externals = _` SUBST1_TAC >> qpat_assum `fallback = _` SUBST1_TAC >>
     simp[EVERY_MAP, package_external_fn_unit_shape_dynamic, packaged_fallback_shape_dynamic]) >>
  drule_all runtime_internal_run_labels >> strip_tac >>
  `shape_state start` by
    (mp_tac (Q.SPECL [`sels`,`externals`,`fallback`,`0n`,`0n`,`[]:dense_bucket list`,`info`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_linear_runtime_entry_shape_mode)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`initial_compile_state "__entry"`,`()`,`start`] mp_tac o
       PURE_REWRITE_RULE [shape_mode_step_def]) >>
     impl_tac >- (BETA_TAC >> simp_tac bool_ss
       [shape_state_initial_compile_state, shape_fresh_names_unrestricted] >>
       first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o cj 2)) >>
  match_mp_tac (full_beta (Q.INST [`packages` |-> `packages`, `start` |-> `start`,
    `final` |-> `final`, `entry_name` |-> `"__entry"`, `data` |-> `data`,
    `Q` |-> `^shaped_module_invoke_cut mods F`] packaged_context_shaped_invoke_coverage)) >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (qx_gen_tac `func` >>
      mp_tac (full_beta (Q.INST
        [`Q` |-> `^shaped_module_invoke_cut mods F func`, `func` |-> `func`,
         `sels` |-> `sels`, `exts` |-> `externals`, `fb` |-> `fallback`,
         `bc` |-> `0n`, `md` |-> `0n`, `db` |-> `[]:dense_bucket list`, `info` |-> `info`]
        linear_entry_shaped_invokes)) >>
      impl_tac
      >- (asm_simp_tac bool_ss [] >> conj_tac
          >- (qpat_assum `externals = MAP _ exts` SUBST1_TAC >>
              PURE_REWRITE_TAC [EVERY_MAP, combinTheory.o_DEF] >>
              PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
              qx_gen_tac `source` >> PairCases_on `source` >> disch_tac >>
              mp_tac (full_beta (Q.INST
                [`tr` |-> `T`, `keys` |-> `K global_nonreentrant_slot`,
                 `target` |-> `rp.rpol_target`, `src` |-> `source0`,
                 `mut` |-> `source1`, `nr` |-> `source2`, `raw` |-> `source3`,
                 `name` |-> `source4`, `formals` |-> `source5`, `ds` |-> `source6`,
                 `ret` |-> `source7`, `ss` |-> `source8`] runtime_package_shaped_invokes)) >>
              impl_tac >- first_assum ACCEPT_TAC >> simp_tac bool_ss []) >>
          qpat_assum `fallback = _` SUBST1_TAC >>
          match_mp_tac (SIMP_RULE bool_ss [] (full_beta runtime_fallback_shaped_invokes)) >>
          qpat_assum `!ce lc rt ss func. _` (ACCEPT_TAC o SIMP_RULE bool_ss [])) >>
      disch_then (qspec_then `initial_compile_state "__entry"` mp_tac) >>
      simp_tac bool_ss [shape_state_initial_compile_state, combinTheory.K_THM] >>
      asm_simp_tac bool_ss [SND]) >>
  mp_tac (full_beta (Q.INST [`packages` |-> `packages`, `target` |-> `rp.rpol_target`,
    `sources` |-> `sources`, `mods` |-> `mods`] runtime_internal_packages_shaped_invokes)) >>
  asm_simp_tac bool_ss [LENGTH_NIL]
QED

val constructor_immutable_base = ``\cap.
  if 0 < cap then
    do r <- compile_fixed_region_with_id cap;
       comp_return (SND r).buf_operand
    od
  else comp_return (Lit 0w)``;

Triviality constructor_immutable_operand_shaped:
  shape_mode_step F F compiler_label (\st. T) (^constructor_immutable_base cap)
    (\imm st. plain_operand st imm)
Proof
  BETA_TAC >> Cases_on `0 < cap` >> asm_simp_tac bool_ss []
  >- (irule loweringShapeRulesTheory.shape_step_bind_mode >>
      qexists_tac `\r st. plain_operand st (SND r).buf_operand` >>
      conj_tac
      >- (gen_tac >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_return_mode >> simp[]) >>
      simp[ctorGeneratorShapeTheory.deploy_fixed_region_plain_mode]) >>
  irule loweringShapeRulesTheory.shape_step_return_mode >>
  simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Triviality register_constructor_module_shape:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  ^invoke_module_env mods T ce ==>
  shape_mode_step F F compiler_label (\st. plain_operand st imm)
    (compile_register_constructor_args
      (ce with ce_imm_alloca := if 0 < cap then SOME imm else NONE) args 0 data_size)
    (\ce' st. cenv_shape_mode_ok F st ce' /\ ce'.ce_return_pc = NONE /\
      ^invoke_module_env mods T ce')
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `ce0 = ce with ce_imm_alloca := if 0 < cap then SOME imm else NONE` >>
  `ce0.ce_return_pc = NONE /\ ^invoke_module_env mods T ce0` by
    (qunabbrev_tac `ce0` >> simp[]) >>
  `!st. plain_operand st imm ==> cenv_shape_mode_ok F st ce0` by
    (rpt strip_tac >> simp[Abbr `ce0`] >>
     irule loweringShapePropsTheory.cenv_shape_ok_install_imm_alloca_mode >> simp[] >>
     metis_tac[cenv_static_ok_shape_ok_mode]) >>
  mp_tac (Q.SPECL [`args`, `ce0`, `0n`, `data_size`]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
    ctorRegisterShapeTheory.compile_register_constructor_args_shape_mode)) >>
  PURE_REWRITE_TAC [shape_mode_step_def] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `compile_register_constructor_args ce0 args 0 data_size start = (registered,last)` >>
  `cenv_shape_mode_ok F start ce0` by metis_tac[] >>
  qpat_x_assum `!s x st'. _ ==> shape_mode_extends F F compiler_label s st' /\ _`
    (qspecl_then [`start`, `registered`, `last`] mp_tac) >>
  asm_simp_tac bool_ss [shape_fresh_names_unrestricted] >> strip_tac >>
  mp_tac (Q.SPECL [`args`, `ce0`, `0n`, `data_size`, `start`]
    constructor_register_index_environment) >>
  asm_simp_tac bool_ss [FST] >> strip_tac >>
  qpat_assum `registered = ce0 with ce_vars := _` SUBST_ALL_TAC >> gvs[]
QED

Triviality deploy_payable_check_shaped:
  shape_mode_step F F compiler_label (\st. T)
    (if pay then comp_return () else
      do cv <- emit_op CALLVALUE [];
         no_val <- emit_op ISZERO [cv]; emit_void ASSERT [no_val] od)
    (\u st. T)
Proof
  Cases_on `pay` >> simp[loweringShapeRulesTheory.shape_step_return_mode] >>
  irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\cv st. plain_operand st cv` >> reverse conj_tac
  >- (mp_tac (Q.SPECL [`F`, `\st. T`, `CALLVALUE`, `[]`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.shape_step_emit_op_plain_mode)) >>
      simp (shape_mode_stable_def :: scalar_emission_shape_rules)) >>
  qx_gen_tac `cv` >> BETA_TAC >> irule loweringShapeRulesTheory.shape_step_bind_mode >>
  qexists_tac `\v st. plain_operand st v` >> reverse conj_tac
  >- (mp_tac (Q.SPECL [`F`, `\st. T`, `ISZERO`, `[cv]`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.shape_step_emit_op_plain_mode)) >>
      simp (shape_mode_stable_def :: scalar_emission_shape_rules)) >>
  qx_gen_tac `v` >> BETA_TAC >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`, `internal` |-> `F`, `R` |-> `\st. T`,
    `opc` |-> `ASSERT`, `ops` |-> `[v]`] loweringShapePropsTheory.shape_step_emit_void_plain_mode) >>
  simp (shape_mode_stable_def :: scalar_emission_shape_rules)
QED

val deploy_constructor_run = ``\ce nr key tr view ss n cap imm.
  do (if nr then compile_nonreentrant_lock key tr view else comp_return ());
     lbl <- fresh_label "ctor_exit";
     compile_stmts (ce with ce_ctor_exit_label := SOME lbl) NoLoop NoneT ss;
     cs <- comp_get;
     (if block_is_terminated cs then comp_return () else emit_inst JMP [Label lbl] []);
     new_block lbl;
     (if nr then compile_nonreentrant_unlock key tr view else comp_return ());
     compile_constructor_epilogue n cap imm;
     comp_return () od``;

Triviality deploy_constructor_body_shaped_invokes:
  ce.ce_return_pc = NONE /\ ^invoke_module_env mods T ce /\
  ^shaped_module_body_coverage mods T ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce)
    func (^shaped_module_invoke_cut mods T func)
    (^deploy_constructor_run ce nr key tr view ss n cap imm)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (full_beta shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\u st. cenv_shape_mode_ok F st ce`,`compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (Cases_on `nr` >> simp[loweringShapeRulesTheory.shape_step_return_mode] >>
      irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      irule_at Any compile_nonreentrant_lock_shape_mode >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce` >>
      simp[cenv_shape_ok_stable_mode]) >>
  conj_tac >- (Cases_on `nr` >> simp[index_nonreentrant_lock, comp_return_def,
    added_insts_empty, ci_mono_refl]) >>
  gen_tac >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (INST_TYPE [alpha |-> ``:string``, beta |-> ``:unit``]
      shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\lbl st. cenv_shape_mode_ok F st ce /\ compiler_label lbl /\
                  label_sfx "ctor_exit" lbl`, `compiler_label`] >>
  BETA_TAC >> conj_tac
  >- (ho_match_mp_tac invoke_label_sfx >> simp[cenv_shape_ok_stable_mode]) >>
  conj_tac >- simp[added_insts_fresh_label_every] >>
  qx_gen_tac `lbl` >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
      shape_guarded_invoke_then_fixed)))) >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      qabbrev_tac `inner = ce with ce_ctor_exit_label := SOME lbl` >>
      `^invoke_module_env mods T inner` by simp[Abbr `inner`] >>
      `cenv_shape_mode_ok F st inner` by
        (qunabbrev_tac `inner` >>
         gvs[cenv_shape_mode_ok_def, jump_label_ok_def] >> metis_tac[]) >>
      qpat_assum `!ce lc rt ss func. _`
        (qspecl_then [`inner`,`NoLoop`,`NoneT`,`ss`,`func`] mp_tac) >>
      impl_tac >- qpat_assum `^invoke_module_env mods T inner` (ACCEPT_TAC o BETA_RULE) >>
      disch_then (qspec_then `st` mp_tac) >>
      asm_simp_tac bool_ss [loop_ctx_shape_ok_def]) >>
  gen_tac >> Cases_on `nr` >>
  PURE_ONCE_REWRITE_TAC [comp_bind_def] >>
  simp_tac bool_ss [comp_get_def, UNCURRY, LET_THM] >>
  qx_gen_tac `st` >> Cases_on `block_is_terminated st` >>
  invoke_free_steps_tac [return_emit_steps_invokes, full_beta index_deploy_epilogue] >>
  qmatch_goalsub_rename_tac `compile_constructor_epilogue n cap imm cut` >>
  mp_tac (Q.SPEC `cut` (full_beta (Q.INST
    [`Q` |-> `K F:instruction -> bool`, `buf` |-> `imm`]
    (contained_guard `T` index_deploy_epilogue_guarded)))) >>
  simp_tac bool_ss [EVERY_MEM, combinTheory.K_THM] >>
  disch_then (assume_tac o CONJUNCT2) >> rpt strip_tac >>
  qpat_assum `!i. MEM i (added_insts cut _) ==> i.inst_opcode <> INVOKE`
    (qspec_then `i` mp_tac) >>
  asm_rewrite_tac[]
QED

Triviality deploy_constructor_generator_shaped_invokes:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  ^invoke_module_env mods T ce /\ ^shaped_module_body_coverage mods T ==>
  ^shape_unit_guarded (\st. T) func (^shaped_module_invoke_cut mods T func)
    (compile_generate_deploy T n cap args data_size [] ce ss pay nr key tr)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `ce.ce_nonreentrant` >> PairCases_on `r` >>
  PURE_ASM_REWRITE_TAC [compile_generate_deploy_def, COND_CLAUSES,
    compile_internal_fn_bodies_def, comp_ignore_bind_def, LET_THM,
    UNCURRY, FST, SND, stmt_return_bind, arithmeticTheory.GREATER_DEF] >>
  CONV_TAC (TOP_DEPTH_CONV (BETA_CONV ORELSEC pairLib.PAIRED_BETA_CONV)) >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (full_beta shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\u st. T`,`compiler_label`] >>
  BETA_TAC >> conj_tac
  >- (mp_tac (Q.INST [`pay` |-> `pay`] deploy_payable_check_shaped) >>
      Cases_on `pay` >> simp[]) >>
  conj_tac >- (Cases_on `pay` >> simp[] >> invoke_free_steps_tac []) >>
  gen_tac >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``]
      shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,`\imm st. plain_operand st imm`,`compiler_label`] >>
  BETA_TAC >> conj_tac >- ACCEPT_TAC (full_beta constructor_immutable_operand_shaped) >>
  conj_tac
  >- (Cases_on `0 < cap` >> asm_simp_tac bool_ss [] >>
      invoke_free_steps_tac [index_fixed_region_emits] >>
      qmatch_goalsub_rename_tac `compile_fixed_region_with_id cap cut` >>
      PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> qx_gen_tac `inst` >> strip_tac >>
      mp_tac (Q.SPEC `inst` (PURE_REWRITE_RULE [EVERY_MEM] (cj 2 (Q.INST
        [`len` |-> `cap:num`, `st` |-> `cut`] index_fixed_region_emits)))) >>
      simp[]) >>
  qx_gen_tac `imm` >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (INST_TYPE [alpha |-> ``:compile_env``, beta |-> ``:unit``]
      shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`,
    `\ce' st. cenv_shape_mode_ok F st ce' /\ ce'.ce_return_pc = NONE /\
      ^invoke_module_env mods T ce'`,`compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac >- (match_mp_tac (full_beta register_constructor_module_shape) >> simp[]) >>
  conj_tac
  >- (qx_gen_tac `start` >>
      mp_tac (Q.SPECL [`args`,
        `ce with ce_imm_alloca := if 0 < cap then SOME imm else NONE`,
        `0n`, `data_size`, `start`] (full_beta (Q.INST
          [`Q` |-> `K F:instruction -> bool`]
          (contained_guard `T` register_constructor_no_invoke_guarded)))) >>
      disch_then (fn th =>
        assume_tac (CONJUNCT1 th) >>
        assume_tac (SIMP_RULE bool_ss [EVERY_MEM, combinTheory.K_THM] (CONJUNCT2 th))) >>
      PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qx_gen_tac `inst` >> rpt strip_tac >>
      qpat_assum `!i. MEM i (added_insts start _) ==> i.inst_opcode <> INVOKE`
        (fn no_invoke =>
          qpat_assum `MEM inst (added_insts start _)` (fn mem_inst =>
            qpat_assum `inst.inst_opcode = INVOKE` (fn opcode =>
              CONTR_TAC (MP (NOT_ELIM (MP (Q.SPEC `inst` no_invoke) mem_inst))
                opcode))))) >>
  qx_gen_tac `ce'` >> qx_gen_tac `st` >> strip_tac >>
  mp_tac (full_beta (Q.INST [`ce` |-> `ce':compile_env`, `view` |-> `r2`]
    deploy_constructor_body_shaped_invokes)) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `st` mp_tac) >>
  simp[comp_ignore_bind_def]
QED

Triviality deploy_module_shaped_invoke_cut:
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit /\
  ^shaped_module_body_coverage mods T ==>
  !func inst. MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> ^shaped_module_invoke_cut mods T func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >> rename1 `_ = (exts,classified)` >>
  PairCases_on `classified` >>
  Cases_on `classified2`
  >- (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
      simp[lower_vyper_deploy_unit_mods_def, set_constructor_package_target_def,
           AllCaseEqs(), EVERY_APPEND, LET_THM] >> strip_tac >>
      drule deploy_module_without_constructor_invokes >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `extent = compute_immutables_len_unit
     (get_struct_fields (make_struct_fields_map_mods mods)) mods` >>
  qabbrev_tac `sources = order_internals_unit
     (deploy_internal_order_unit (SOME x) (classified0 ++ classified3))
     (classified0 ++ classified3)` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
     package_internal_fn_unit mods T (K global_nonreentrant_slot) T extent) sources` >>
  qabbrev_tac `pkg = set_constructor_package_target rp.rpol_target
    (package_constructor_unit mods T (K global_nonreentrant_slot) x)` >>
  PairCases_on `pkg` >>
  `run_deploy_lowering T rp bc extent pkg1 0 packages
     pkg0 pkg6 pkg2 pkg3 pkg4 pkg5 "__deploy" = SOME unit` by
    (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
     qpat_assum `Abbrev ((_,_,_,_,_,_,_,_) = _)` (fn eq =>
       simp[lower_vyper_deploy_unit_mods_def, Abbr `extent`, Abbr `sources`,
         Abbr `packages`, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq),
         AllCaseEqs(), EVERY_APPEND, LET_THM])) >>
  drule deploy_internal_run_labels >> strip_tac >>
  rename1 `extract_context_with_internals "__deploy" packages final = SOME (ctx,data)` >>
  `cenv_static_mode_ok F pkg0 /\ pkg0.ce_return_pc = NONE /\ ^invoke_module_env mods T pkg0` by
    (qpat_assum `Abbrev ((_,_,_,_,_,_,_,_) = _)`
       (mp_tac o Q.AP_TERM `FST` o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     PairCases_on `x` >>
     simp_tac bool_ss [package_constructor_unit_def, set_constructor_package_target_def,
       LET_THM, FST, SND, UNCURRY] >>
     disch_then SUBST1_TAC >>
     `cenv_static_mode_ok F
        (build_compile_env_unit mods NONE Deploy x0 x3 x4 x6 x7 T) /\
      (build_compile_env_unit mods NONE Deploy x0 x3 x4 x6 x7 T).ce_return_pc = NONE` by
       simp[Q.INST [`static` |-> `F`, `vis` |-> `Deploy`] build_compile_env_unit_static_mode,
         EVERY_MEM, FORALL_PROD, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
     conj_tac
     >- (fs[update_cenv_nonreentrant_def, cenv_static_mode_ok_def] >>
         conj_tac >> first_assum ACCEPT_TAC) >>
     simp[update_cenv_nonreentrant_def, build_compile_env_unit_def] >>
     rpt (pairarg_tac >> simp[])) >>
  qpat_x_assum `^invoke_module_env mods T pkg0`
    (assume_tac o SIMP_RULE bool_ss [] o full_beta) >>
  `lowering_context_ok ctx` by
    (qpat_assum `unit.cu_context = _` (fn eq =>
       qpat_assum `lowering_context_ok unit.cu_context`
         (ACCEPT_TAC o PURE_REWRITE_RULE [eq, reserve_immutables_write_context]))) >>
  qpat_assum `Abbrev (packages = _)`
    (assume_tac o PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `EVERY (internal_fn_shape_mode_ok F) packages /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages)` by
    (drule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
     impl_tac >- simp[EVERY_MEM, FORALL_PROD, expr_shape_root_mode_dynamic,
       dynamic_raw_expr_shape, dynamic_raw_stmt_shape] >>
     disch_then ACCEPT_TAC) >>
  drule internal_package_labels_from_descriptors >> strip_tac >>
  `shape_state start` by
    (mp_tac (Q.INST [`static` |-> `F`] (Q.SPECL [`T`,`LENGTH (bc:byte list)`,`extent`,`pkg1`,`0n`,
       `[]`,`pkg0`,`pkg6`,`pkg2`,`pkg3`,`pkg4`,`pkg5`,`start`]
       ctorGeneratorShapeTheory.compile_generate_deploy_shape_mode)) >>
     simp[expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape, internal_fn_descriptors_def] >>
     asm_simp_tac bool_ss []) >>
  qpat_assum `unit.cu_context = _`
    (fn eq => simp_tac bool_ss
      [eq, install_immutable_reservation_def, venom_context_accfupds]) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [`packages` |-> `packages`, `start` |-> `start`,
    `final` |-> `final`, `entry_name` |-> `"__deploy"`, `data` |-> `data`,
    `Q` |-> `^shaped_module_invoke_cut mods T`] packaged_context_shaped_invoke_coverage))) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qx_gen_tac `func` >>
      mp_tac (full_beta (Q.INST [`n` |-> `LENGTH (bc:byte list)`, `cap` |-> `extent`,
        `args` |-> `pkg1`, `data_size` |-> `0n`, `ce` |-> `pkg0`, `ss` |-> `pkg6`,
        `pay` |-> `pkg2`, `nr` |-> `pkg3`, `key` |-> `pkg4`, `tr` |-> `pkg5`]
        deploy_constructor_generator_shaped_invokes)) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      disch_then (qspec_then `initial_compile_state "__deploy"` mp_tac) >>
      simp_tac bool_ss [shape_state_initial_compile_state] >>
      asm_simp_tac bool_ss [SND]) >>
  map_every qx_gen_tac [`func`,`ce`,`params`,`has_buf`,`nr`,`key`,`trans'`,`view`,
    `ctor`,`ilen`,`ss`,`rt`] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `cenv_static_mode_ok F ce` by
    (qpat_assum `EVERY (internal_fn_shape_mode_ok F) packages`
       (qspec_then `(func.fn_name,ce,params,has_buf,nr,key,trans',view,ctor,ilen,ss,rt)` mp_tac o
        PURE_ONCE_REWRITE_RULE [EVERY_MEM]) >>
     simp[internal_fn_shape_mode_ok_def]) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [`packages` |-> `packages`, `target` |-> `rp.rpol_target`,
    `sources` |-> `sources`, `trans` |-> `T`, `keys` |-> `K global_nonreentrant_slot`,
    `deploy` |-> `T`, `cap` |-> `extent`, `ce` |-> `ce`, `params` |-> `params`, `has_buf` |-> `has_buf`,
    `nr` |-> `nr`, `key` |-> `key`, `use_trans` |-> `trans'`, `view` |-> `view`,
    `ctor` |-> `ctor`, `ilen` |-> `ilen`, `ss` |-> `ss`, `rt` |-> `rt`]
    internal_package_shaped_invoke_coverage))) >>
  qpat_assum `!ce lc rt ss func. _` (assume_tac o SIMP_RULE bool_ss []) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality single_kwarg_shaped_invokes:
  ^(inst [alpha |-> ``:operand``] shape_guarded_invokes)
    (\st. cenv_shape_mode_ok F st ce) func Q (lower_value compile_expr ce ty e) ==>
  ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce) func Q
    (compile_init_kwargs ce [(name:string,kwptr,ty,e)] off n (hi:operand))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  simp_tac bool_ss [Once compile_init_kwargs_def, LET_THM] >>
  Cases_on `0 < n` >> asm_simp_tac bool_ss [compile_init_kwargs_def, LET_THM, comp_ignore_bind_def,
    exprSimAccountsTheory.comp_bind_comp_return, stmt_return_bind, arithmeticTheory.GREATER_DEF]
  >- (PURE_REWRITE_TAC [compile_abi_arg_ptr_guard_def] >>
      Cases_on `is_abi_dynamic ce.ce_struct_fields ty` >> asm_simp_tac bool_ss [] >>
      qx_gen_tac `st` >> strip_tac >>
      invoke_contained_steps_tac
        [full_beta (contained_guard `F` register_decoder_no_invoke_guarded)] >>
      MATCH_ACCEPT_TAC (cj 2 (SPEC_ALL (SIMP_RULE (srw_ss()) []
        (full_beta (Q.INST [`opc` |-> `CALLDATALOAD`] register_decoder_no_invoke)))))) >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
    (INST_TYPE [alpha |-> ``:operand``, beta |-> ``:unit``] shape_guarded_invoke_then_fixed)))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  simp_tac bool_ss [LET_THM] >> rpt IF_CASES_TAC >>
  invoke_contained_steps_tac
    (return_emit_steps_invokes :: ci_mono_compile_store_bytestring ::
      MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 2 staging_steps_no_invoke)) ::
      store_and_unwrap_contained)
QED

Triviality compile_init_kwargs_head_then_tail:
  compile_init_kwargs ce ((name:string,kwptr,ty,e)::rest) off n hi =
    comp_ignore_bind (compile_init_kwargs ce [(name:string,kwptr,ty,e)] off n hi)
      (compile_init_kwargs ce rest
         (if 0 < n then off + abi_embedded_static_size ce.ce_struct_fields ty else off)
         (n - 1) hi)
Proof
  Cases_on `0 < n` >>
  simp[Once compile_init_kwargs_def] >>
  simp[compile_init_kwargs_def, LET_THM, comp_ignore_bind_def, comp_bind_assoc,
    stmt_return_bind, arithmeticTheory.GREATER_DEF, DECIDE ``~(0n < n) ==> n = 0``]
QED

Triviality kwarg_vars_shape_dynamic_operands:
  kwarg_vars_shape_mode F st vars =
  EVERY (plain_operand st) (MAP (FST o SND) vars)
Proof
  simp[kwarg_vars_shape_mode_def, EVERY_MAP, EVERY_MEM, FORALL_PROD,
    expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]
QED

Triviality compile_kwarg_defaults_shaped_invokes:
  (!ty e. ^(inst [alpha |-> ``:operand``] shape_guarded_invokes)
    (\st. cenv_shape_mode_ok F st ce) func Q (lower_value compile_expr ce ty e)) ==>
  !vars:(string # operand # type # expr) list. !off n (hi:operand).
    ^shape_unit_guarded (\st. cenv_shape_mode_ok F st ce /\ kwarg_vars_shape_mode F st vars)
      func Q (compile_init_kwargs ce vars off n hi)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- simp[compile_init_kwargs_def, comp_return_def, ci_mono_refl, added_insts_empty] >>
  qx_gen_tac `row` >> PairCases_on `row` >> map_every qx_gen_tac [`off`,`n`,`hi`] >>
  PURE_ONCE_REWRITE_TAC [compile_init_kwargs_head_then_tail] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
    shape_guarded_invokes_bind_mode))) >>
  qexistsl_tac [`F`, `\u:unit st. cenv_shape_mode_ok F st ce /\ kwarg_vars_shape_mode F st vars`,
    `compiler_label`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_init_kwargs_shape_mode) >>
      qexists_tac `\st. cenv_shape_mode_ok F st ce /\ kwarg_vars_shape_mode F st vars` >>
      CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
      simp[kwarg_vars_shape_dynamic_operands, loweringShapeRulesTheory.shape_stable_conj_mode,
        loweringShapeRulesTheory.shape_stable_plain_operands_mode, cenv_shape_ok_stable_mode]) >>
  conj_tac
  >- (qx_gen_tac `st` >> strip_tac >>
      mp_tac (full_beta (Q.INST [`name` |-> `row0`, `kwptr` |-> `row1`, `ty` |-> `row2`,
        `e` |-> `row3`] single_kwarg_shaped_invokes)) >>
      impl_tac >- (qpat_assum `!ty e. _` (qspecl_then [`row2`, `row3`] ACCEPT_TAC)) >>
      disch_then (qspec_then `st` mp_tac) >>
      asm_simp_tac bool_ss []) >>
  gen_tac >> first_assum MATCH_ACCEPT_TAC
QED

Triviality group_entry_kwargs_shaped_invokes:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  (!ty e. ^(inst [alpha |-> ``:operand``] shape_guarded_invokes)
    (\st. cenv_shape_mode_ok F st ce) func Q (lower_value compile_expr ce ty e)) ==>
  ^shape_unit_guarded (\st. kwarg_vars_shape_mode F st vars) func Q
    (compile_entry_point_kwargs ce (vars:(string # operand # type # expr) list)
      off n common_lbl)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_entry_point_kwargs_def, comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `T`
    (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
      shape_guarded_invoke_then_fixed)))) >>
  conj_tac
  >- (qx_gen_tac `st` >> mp_tac (full_beta compile_kwarg_defaults_shaped_invokes) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`vars`, `off`, `n`, `Lit 0w`, `st`] mp_tac) >>
      asm_simp_tac bool_ss [cenv_static_ok_shape_ok_mode]) >>
  gen_tac >> simp[fixed_emit_no_invoke]
QED

Triviality compile_group_entries_shaped_invokes:
  external_common_shape_mode_ok F common /\
  (!ty e. ^(inst [alpha |-> ``:operand``] shape_guarded_invokes)
    (\st. cenv_shape_mode_ok F st common.ec_env) func Q
    (lower_value compile_expr common.ec_env ty e)) ==>
  !entries. EVERY (\(sel,lbl,cds,k). isPREFIX "fn_" lbl) entries ==>
  ^shape_unit_guarded (\st. plain_operand st mid /\ kwarg_vars_shape_mode F st vars)
    func Q (compile_group_entries mid entries common
      (vars:(string # operand # type # expr) list) off)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Induct >- simp[compile_group_entries_def, added_insts_return_every] >>
  qx_gen_tac `entry` >> PairCases_on `entry` >>
  simp_tac bool_ss [EVERY_DEF, UNCURRY, FST, SND] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
    shape_guarded_invokes_bind_mode))) >>
  qexistsl_tac [`F`, `\u st. plain_operand st mid /\ kwarg_vars_shape_mode F st vars`,
    `jump_label_ok`] >>
  BETA_TAC >>
  `shape_mode_stable F (\st. kwarg_vars_shape_mode F st vars)` by
    simp[kwarg_vars_shape_dynamic_operands,
      loweringShapeRulesTheory.shape_stable_plain_operands_mode] >>
  `jump_label_ok entry1 /\ ~label_sfx "next" entry1` by
    (conj_tac >- simp[jump_label_ok_def] >>
     Cases_on `entry1` >> fs[label_sfx_def, fresh_label_output_def]) >>
  conj_tac
  >- (`compile_group_entries mid [(entry0,entry1,entry2,entry3)] common vars off =
        compile_selector_case mid entry0 entry1
          (do compile_entry_checks entry2 common.ec_payable;
              compile_entry_point_kwargs common.ec_env vars off entry3 common.ec_common_label od)` by
        (`(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
         simp[compile_group_entries_def, comp_ignore_bind_def,
           exprSimAccountsTheory.comp_bind_comp_return]) >>
      pop_assum (PURE_REWRITE_TAC o single o GSYM o
        PURE_REWRITE_RULE [comp_ignore_bind_def]) >>
      irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_frame_mode) >>
      qexistsl_tac [`\st. plain_operand st mid /\ kwarg_vars_shape_mode F st vars`,
        `\u:unit st. T`, `\st. plain_operand st mid /\ kwarg_vars_shape_mode F st vars`,
        `jump_label_ok`] >>
      BETA_TAC >>
      simp_tac bool_ss [] >>
      conj_tac
      >- (match_mp_tac (Q.INST [`static` |-> `F`]
            loweringShapePropsTheory.compile_group_entries_shape_mode) >>
          asm_simp_tac bool_ss [EVERY_DEF, UNCURRY, FST, SND]) >>
      ho_match_mp_tac (Q.INST [`static` |-> `F`]
        loweringShapeRulesTheory.shape_stable_conj_mode) >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      mp_tac (Q.SPEC `[mid]` (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
        loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >> simp[]) >>
  conj_tac
  >- (match_mp_tac (full_beta (Q.INST
        [`R` |-> `\st. kwarg_vars_shape_mode F st vars`]
        selector_case_shaped_invokes_framed)) >>
      asm_simp_tac bool_ss [] >> PURE_REWRITE_TAC [comp_ignore_bind_def] >>
      ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
        (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
          shape_guarded_invokes_after_prefix)))) >>
      qexistsl_tac [`F`,`\u st. kwarg_vars_shape_mode F st vars`,`compiler_label`] >>
      BETA_TAC >> conj_tac
      >- (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
          irule_at Any compile_entry_checks_shape_mode >>
          qexists_tac `\st. kwarg_vars_shape_mode F st vars` >> simp[]) >>
      conj_tac >- MATCH_ACCEPT_TAC (full_beta index_entry_checks) >>
      gen_tac >> match_mp_tac (full_beta group_entry_kwargs_shaped_invokes) >>
      fs[external_common_shape_mode_ok_def]) >>
  gen_tac >>
  qpat_assum `EVERY _ entries ==> _` (fn ih =>
    qpat_assum `EVERY _ entries` (ACCEPT_TAC o MP ih))
QED

Triviality common_body_shaped_invokes:
  ^invoke_module_env mods deploy ce /\ ^shaped_module_body_coverage mods deploy ==>
  ^shape_unit_guarded
    (\st. cenv_shape_mode_ok F st ce /\ kwarg_vars_shape_mode F st vars)
    func (^shaped_module_invoke_cut mods deploy func)
    (compile_common_function_body ce args vars nr key trans view ss rt)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  simp_tac bool_ss [compile_common_function_body_def, LET_THM,
    GSYM compile_external_function_body_def] >>
  qabbrev_tac `registered = compile_register_kwarg_vars ce vars` >>
  `^invoke_module_env mods deploy registered` by
    (qunabbrev_tac `registered` >> CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
     mp_tac (full_beta (Q.AP_TERM `^invoke_module_env mods deploy`
       (cj 1 (ISPECL [``vars:(string # operand # type # expr) list``,``ce:compile_env``]
         entryStateRelTheory.compile_register_kwarg_vars_cenv)))) >>
     asm_simp_tac bool_ss [compile_env_accfupds]) >>
  qpat_x_assum `^invoke_module_env mods deploy registered` (assume_tac o full_beta) >>
  qx_gen_tac `st` >> strip_tac >>
  mp_tac (full_beta (Q.INST [`ce` |-> `registered`] external_body_shaped_invokes)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `st` mp_tac) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      simp[Abbr `registered`, loweringShapePropsTheory.compile_register_kwarg_vars_shape_mode]) >>
  simp[]
QED

val grouped_package_env = ``\mods group.
  case group of
    ExternalSingle sel pack => ^invoke_module_env mods F (FST (SND pack))
  | ExternalDefaults common entries specs off => ^invoke_module_env mods F common.ec_env``;

val grouped_package_index_env = ``\mods group.
  case group of
    ExternalSingle sel pack => ^module_index_env mods F (FST (SND pack))
  | ExternalDefaults common entries specs off => ^module_index_env mods F common.ec_env``;

val grouped_job_env = ``\mods job.
  case job of
    ExternalLegacyJob pack => ^invoke_module_env mods F (FST (SND pack))
  | ExternalCommonJob common vars => ^invoke_module_env mods F common.ec_env``;

val shaped_module_value_coverage = ``\mods deploy.
  !ce ty e func. ^invoke_module_env mods deploy ce ==>
    ^(inst [alpha |-> ``:operand``] shape_guarded_invokes)
      (\st. cenv_shape_mode_ok F st ce) func (^shaped_module_invoke_cut mods deploy func)
      (lower_value compile_expr ce ty e)``;

Triviality external_group_jobs_module_env:
  !groups. EVERY (^grouped_package_env mods) groups ==>
  !mid st. EVERY (^grouped_job_env mods) (FST (compile_external_groups mid groups st))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >> Induct
  >- simp[compile_external_groups_def, comp_return_def] >>
  Cases_on `h` >>
  simp_tac bool_ss [EVERY_DEF, external_group_case_def] >> strip_tac
  >- (rename1 `ExternalSingle sel pack` >> PairCases_on `sel` >> Cases_on `pack` >>
      simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def] >>
      rpt gen_tac >> pairarg_tac >> simp[]) >>
  simp[compile_external_groups_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    external_job_case_def] >>
  rpt gen_tac >> rpt (pairarg_tac >> simp[]) >>
  qmatch_asmsub_rename_tac `compile_external_groups mid groups group_cut = (jobs,group_end)` >>
  qpat_assum `EVERY _ groups ==> _` (fn ih =>
    qpat_assum `EVERY _ groups` (fn ok =>
      qpat_assum `compile_external_groups mid groups group_cut = (jobs,group_end)`
        (fn eq => ACCEPT_TAC (PURE_REWRITE_RULE [eq, FST]
          (Q.SPECL [`mid`,`group_cut`] (MP ih ok))))))
QED

Triviality packaged_group_module_env:
  ^grouped_package_index_env mods
    (package_external_group_unit mods target tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qabbrev_tac `pack = set_external_package_target target
    (package_external_fn_unit mods tr keys (src,(mut,nr,raw,name,formals,ds,ret,ss)))` >>
  PairCases_on `pack` >>
  qpat_assum `Abbrev ((_,_,_,_,_,_,_,_,_,_,_) = _)`
    (assume_tac o SYM o PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule (full_beta external_module_package_fields) >> strip_tac >>
  qpat_assum `set_external_package_target _ _ = _` (fn eq =>
    simp_tac bool_ss [package_external_group_unit_def, LET_THM, eq, UNCURRY, FST, SND]) >>
  Cases_on `NULL ds` >>
  asm_simp_tac (srw_ss ()) [external_group_case_def, FST, SND]
QED

Triviality checked_writer_group_package:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  EVERY (no_neg_exp_expr o SND) (consts_env_mods mods) /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM source exts ==>
  ^index_group_write_guard
    (package_external_group_unit mods target T (K global_nonreentrant_slot) source)
Proof
  BETA_TAC >> strip_tac >> PairCases_on `source` >>
  rename1 `MEM (src,mut,nr,raw,name,formals,ds,ret,ss) exts` >>
  qabbrev_tac `pack = set_external_package_target target
    (package_external_fn_unit mods T (K global_nonreentrant_slot)
      (src,(mut,nr,raw,name,formals,ds,ret,ss)))` >>
  PairCases_on `pack` >> qpat_x_assum `Abbrev _`
    (assume_tac o SYM o PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all (full_beta checked_writer_external_package) >> strip_tac >>
  qpat_x_assum `!vars. (pack1 with ce_vars := vars).ce_func_ids = _ /\ _`
    (strip_assume_tac o SIMP_RULE bool_ss [compile_env_accfupds]) >>
  mp_tac (full_beta (Q.INST [`args` |-> `formals`] checked_writer_runtime_source)) >>
  asm_simp_tac bool_ss [] >> disch_then (strip_assume_tac o CONJUNCT1) >>
  qpat_assum `set_external_package_target _ _ = _` (fn eq =>
    simp_tac bool_ss [package_external_group_unit_def, LET_THM, eq, pair_case_thm,
      UNCURRY, FST, SND]) >>
  Cases_on `NULL ds` >>
  asm_simp_tac bool_ss [external_group_case_def, external_common_accessors,
    pair_case_thm, UNCURRY, FST, SND] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  qpat_x_assum `~supported_stmts_expr_exists _ pack9`
    (assume_tac o SIMP_RULE bool_ss [NOT_EXISTS_THM, DE_MORGAN_THM, GSYM IMP_DISJ_THM]) >>
  asm_simp_tac (srw_ss()) [compile_env_accfupds] >>
  mp_tac (full_beta (Q.INST [`P` |-> `\e. ~supported_expr_exists (^index_excluded_root art) e`]
    every_group_default_specs)) >>
  impl_tac
  >- (asm_simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `e` >> strip_tac >>
      qpat_assum `EVERY _ ds` (mp_tac o Q.SPEC `e` o REWRITE_RULE [EVERY_MEM]) >>
      mp_tac (full_beta (Q.SPECL [`^index_excluded_root art`,`e`,
        `^default_excluded_root`] (cj 1 supported_expr_exists_mono))) >>
      simp[expr_call_root_def] >> metis_tac[]) >>
  simp_tac bool_ss [NOT_EXISTS_THM, DE_MORGAN_THM, GSYM IMP_DISJ_THM]
QED

Triviality compile_external_groups_shaped_invokes:
  ^shaped_module_body_coverage mods F /\ ^shaped_module_value_coverage mods F ==>
  !groups. EVERY (external_group_shape_mode_ok F) groups /\
    EVERY (^grouped_package_env mods) groups ==>
  ^(inst [alpha |-> ``:external_job list``] shape_guarded_invokes)
    (\st. plain_operand st mid) func (^shaped_module_invoke_cut mods F func)
    (compile_external_groups mid groups)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  Induct >- simp[compile_external_groups_def, added_insts_return_every] >>
  Cases_on `h` >>
  simp_tac bool_ss [EVERY_DEF, external_group_case_def] >>
  strip_tac
  >- (rename1 `ExternalSingle sel pack` >> PairCases_on `sel` >> PairCases_on `pack` >>
      fs[external_group_shape_mode_ok_def, FST, SND] >>
      `jump_label_ok sel1 /\ ~label_sfx "next" sel1` by
        (conj_tac >- simp[jump_label_ok_def] >>
         Cases_on `sel1` >> fs[label_sfx_def, fresh_label_output_def]) >>
      PURE_ONCE_REWRITE_TAC [compile_external_groups_def] >>
      PURE_REWRITE_TAC [comp_ignore_bind_def] >>
      ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE
        [alpha |-> ``:unit``, beta |-> ``:external_job list``]
        shape_guarded_invokes_bind_mode))) >>
      qexistsl_tac [`F`, `\u st. plain_operand st mid`, `jump_label_ok`] >>
      BETA_TAC >>
      conj_tac
      >- (irule selector_case_keeps_method_id >> asm_simp_tac bool_ss [] >>
          PURE_REWRITE_TAC [combinTheory.K_DEF] >> BETA_TAC >>
          irule compile_external_fn_body_shape_mode >>
          qexists_tac `pack0` >> first_assum ACCEPT_TAC) >>
      conj_tac
      >- (ho_match_mp_tac (GEN_ALL (full_beta selector_case_shaped_invokes)) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- first_assum ACCEPT_TAC >>
          mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `mods` |-> `mods`,
            `func` |-> `func`, `ce` |-> `pack1`, `args` |-> `pack2`,
            `mincd` |-> `pack3`, `pay` |-> `pack4`, `nr` |-> `pack5`,
            `key` |-> `pack6`, `trans` |-> `pack7`, `view` |-> `pack8`,
            `ss` |-> `pack9`, `rt` |-> `pack10`] packaged_external_body_shaped_invokes)) >>
          fs[external_fn_shape_mode_ok_def, combinTheory.K_THM]) >>
      gen_tac >> simp[]) >>
  rename1 `ExternalDefaults common entries specs off` >>
  fs[external_group_shape_mode_ok_def] >>
  `shape_mode_stable F (\st. plain_operand st mid)` by
    (mp_tac (Q.SPEC `[mid]` (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
      loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >> simp[]) >>
  PURE_ONCE_REWRITE_TAC [compile_external_groups_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F` (INST_TYPE
    [alpha |-> ``:(string # operand # type # expr) list``, beta |-> ``:external_job list``]
    shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`, `\vars st. plain_operand st mid /\ kwarg_vars_shape_mode F st vars`,
    `compiler_label`] >>
  BETA_TAC >>
  conj_tac
  >- (irule loweringShapePropsTheory.shape_step_frame_from_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_create_kwarg_allocas_shape_mode) >>
      qexists_tac `\st. plain_operand st mid` >> simp[]) >>
  conj_tac
  >- (qx_gen_tac `st` >>
      mp_tac (Q.SPECL [`specs`, `st`] (full_beta (Q.INST [`ce` |-> `common.ec_env`,
        `Q` |-> `^shaped_module_invoke_cut mods F func`] index_create_kwarg_allocas))) >>
      simp_tac bool_ss [LENGTH_NIL] >> metis_tac[]) >>
  qx_gen_tac `vars` >>
  ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE
    [alpha |-> ``:unit``, beta |-> ``:external_job list``]
    shape_guarded_invokes_bind_mode))) >>
  qexistsl_tac [`F`, `\u st. plain_operand st mid`, `jump_label_ok`] >>
  BETA_TAC >>
  conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_frame_mode) >>
      qexistsl_tac [`\st. plain_operand st mid`, `\u:unit st. T`,
        `\st. plain_operand st mid /\ kwarg_vars_shape_mode F st vars`, `jump_label_ok`] >>
      simp[] >> irule loweringShapePropsTheory.compile_group_entries_shape_mode >> simp[]) >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`common` |-> `common`, `mid` |-> `mid`,
        `off` |-> `off`, `vars` |-> `vars`, `func` |-> `func`,
        `Q` |-> `^shaped_module_invoke_cut mods F func`] compile_group_entries_shaped_invokes)) >>
      impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          qx_genl_tac [`ty`, `e`, `st`] >>
          qpat_assum `!ce ty e f. _ ==> !st. shape_state st /\ cenv_shape_mode_ok F st ce ==> _`
            (qspecl_then [`common.ec_env`, `ty`, `e`, `func`] mp_tac) >>
          impl_tac >- asm_simp_tac bool_ss [] >>
          disch_then (qspec_then `st` mp_tac) >>
          simp_tac bool_ss [LENGTH_NIL]) >>
      disch_then (qspec_then `entries` mp_tac) >>
      impl_tac >- simp[] >>
      simp_tac bool_ss [LENGTH_NIL]) >>
  gen_tac >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F` (INST_TYPE
    [alpha |-> ``:external_job list``, beta |-> ``:external_job list``]
    shape_guarded_invoke_then_fixed)))) >>
  conj_tac >- simp[] >>
  gen_tac >> simp[added_insts_return_every]
QED

Triviality compile_external_jobs_shaped_invokes:
  ^shaped_module_body_coverage mods F ==>
  !jobs. EVERY (^grouped_job_env mods) jobs ==>
  ^shape_unit_guarded (\st. EVERY (external_job_shape_mode_ok F st) jobs)
    func (^shaped_module_invoke_cut mods F func) (compile_external_jobs jobs)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >> Induct
  >- simp[compile_external_jobs_def, added_insts_return_every] >>
  qx_gen_tac `job` >>
  PURE_ONCE_REWRITE_TAC [EVERY_DEF] >> strip_tac >>
  `(\_:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  `compile_external_jobs (job::jobs) =
    comp_ignore_bind (compile_external_jobs [job]) (compile_external_jobs jobs)` by
    (Cases_on `job` >> simp[compile_external_jobs_def, comp_ignore_bind_def,
       comp_bind_assoc, exprSimAccountsTheory.comp_bind_comp_return]) >>
  pop_assum SUBST1_TAC >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE [alpha |-> ``:unit``, beta |-> ``:unit``]
    shape_guarded_invokes_bind_mode))) >>
  qexistsl_tac [`F`,
    `\u st. EVERY (external_job_shape_mode_ok F st) jobs`, `jump_label_ok`] >>
  BETA_TAC >>
  conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_frame_mode) >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.compile_external_jobs_shape_mode) >>
      qexists_tac `\st. EVERY (external_job_shape_mode_ok F st) jobs` >>
      simp_tac bool_ss [EVERY_DEF] >>
      PURE_REWRITE_TAC [shape_mode_stable_def, EVERY_MEM] >> BETA_TAC >>
      qx_genl_tac [`internal`, `LP`, `st`, `st'`] >> strip_tac >>
      qx_gen_tac `tail_job` >> strip_tac >>
      qpat_assum `!j. MEM j jobs ==> external_job_shape_mode_ok F st j`
        (qspec_then `tail_job` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      Cases_on `tail_job` >> simp_tac bool_ss [external_job_shape_mode_ok_def] >>
      PURE_REWRITE_TAC [kwarg_vars_shape_dynamic_operands, EVERY_MEM] >>
      strip_tac >>
      qx_gen_tac `arg` >> strip_tac >>
      mp_tac (Q.SPECL [`internal`, `LP`, `st`, `st'`, `arg`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] plain_operand_mono_mode)) >>
      impl_tac >- asm_simp_tac bool_ss [] >> simp[]) >>
  conj_tac
  >- (Cases_on `job`
      >- (rename1 `ExternalLegacyJob pack` >>
          Cases_on `external_fn_shape_mode_ok F pack`
          >| [ALL_TAC, simp[external_job_shape_mode_ok_def]] >>
          PairCases_on `pack` >>
          fs[external_job_case_def, external_fn_shape_mode_ok_def] >>
          `jump_label_ok pack0 /\ ~internal_label_ok pack0` by
            (conj_tac >- simp[jump_label_ok_def] >>
             Cases_on `pack0` >> fs[internal_label_ok_def]) >>
          asm_simp_tac bool_ss [compile_external_jobs_def, compile_external_fn_bodies_def,
            comp_ignore_bind_def, exprSimAccountsTheory.comp_bind_comp_return] >>
          ho_match_mp_tac (GEN_ALL (full_beta
            (SIMP_RULE bool_ss [combinTheory.K_THM]
              (contained_guard `F` (INST_TYPE [alpha |-> ``:string``, beta |-> ``:unit``]
                shape_guarded_invokes_after_prefix))))) >>
          qexistsl_tac [`F`,`\bb st. T`, `jump_label_ok`] >> BETA_TAC >>
          conj_tac
          >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
              irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_new_block_mode) >>
              qexistsl_tac [`K T:compile_state -> bool`, `jump_label_ok`] >>
              asm_simp_tac bool_ss [shape_mode_stable_def, combinTheory.K_THM]) >>
          conj_tac >- simp[added_insts_new_block_every] >>
          gen_tac >>
          asm_simp_tac bool_ss [exprSimAccountsTheory.comp_bind_comp_return] >>
          mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `mods` |-> `mods`,
            `func` |-> `func`, `ce` |-> `pack1`, `args` |-> `pack2`,
            `mincd` |-> `pack3`, `pay` |-> `pack4`, `nr` |-> `pack5`,
            `key` |-> `pack6`, `trans` |-> `pack7`, `view` |-> `pack8`,
            `ss` |-> `pack9`, `rt` |-> `pack10`] packaged_external_body_shaped_invokes)) >>
          fs[external_job_shape_mode_ok_def, external_fn_shape_mode_ok_def, combinTheory.K_THM]) >>
      rename1 `ExternalCommonJob common vars` >>
      Cases_on `external_common_shape_mode_ok F common`
      >| [ALL_TAC, simp[external_job_shape_mode_ok_def]] >>
      fs[external_job_case_def] >>
      asm_simp_tac bool_ss [compile_external_jobs_def, comp_ignore_bind_def,
        exprSimAccountsTheory.comp_bind_comp_return] >>
      ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F`
        (INST_TYPE [alpha |-> ``:string``, beta |-> ``:unit``]
          shape_guarded_invokes_after_prefix)))) >>
      qexistsl_tac [`F`,`\bb st. external_common_shape_mode_ok F common /\
        kwarg_vars_shape_mode F st vars`, `jump_label_ok`] >>
      BETA_TAC >>
      conj_tac
      >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
          irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_new_block_mode) >>
          qexistsl_tac [`\st. external_common_shape_mode_ok F common /\ kwarg_vars_shape_mode F st vars`,
            `jump_label_ok`] >>
          simp[external_job_shape_mode_ok_def, kwarg_vars_shape_dynamic_operands,
            loweringShapeRulesTheory.shape_stable_plain_operands_mode] >>
          fs[external_common_shape_mode_ok_def]) >>
      conj_tac >- simp[added_insts_new_block_every] >>
      gen_tac >>
      simp_tac bool_ss [exprSimAccountsTheory.comp_bind_comp_return, oneTheory.one,
        comp_return_def, comp_bind_def, LET_THM, pairTheory.UNCURRY] >>
      qx_gen_tac `st` >> strip_tac >>
      mp_tac (full_beta (Q.INST [`deploy` |-> `F`, `mods` |-> `mods`,
        `func` |-> `func`, `ce` |-> `common.ec_env`, `args` |-> `common.ec_pos_args`,
        `vars` |-> `vars`, `nr` |-> `common.ec_nonreentrant`, `key` |-> `common.ec_nkey`,
        `trans` |-> `common.ec_transient`, `view` |-> `common.ec_view`,
        `ss` |-> `common.ec_body`, `rt` |-> `common.ec_return`] common_body_shaped_invokes)) >>
      impl_tac
      >- (conj_tac >- asm_simp_tac bool_ss [] >>
          qpat_assum `!ce lc rt ss f. _ ==> !st. shape_state st /\ _ /\ loop_ctx_shape_ok lc ==> _` mp_tac >>
          simp_tac bool_ss [LENGTH_NIL]) >>
      disch_then (qspec_then `st` mp_tac) >>
      simp_tac bool_ss [LENGTH_NIL] >>
      impl_tac >- fs[external_common_shape_mode_ok_def, cenv_static_ok_shape_ok_mode] >>
      Cases_on `compile_common_function_body common.ec_env common.ec_pos_args vars
        common.ec_nonreentrant common.ec_nkey common.ec_transient common.ec_view
        common.ec_body common.ec_return st` >>
      asm_simp_tac bool_ss [FST, SND, UNCURRY, LET_THM, LENGTH_NIL]) >>
  gen_tac >>
  qpat_assum `EVERY _ jobs ==> _` (fn ih =>
    qpat_assum `EVERY _ jobs` (mp_tac o MP ih)) >>
  simp_tac bool_ss [LENGTH_NIL]
QED

Theorem module_callee_entry_parameter_count:
  check_contract deploy layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (!row. MEM row sources ==> MEM row (ints ++ imp_ctors)) /\
  packages = MAP (set_internal_package_target target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy extent) sources /\
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  lowering_context_ok ctx /\ entry_name = (if deploy then "__deploy" else "__entry") /\
  ALOOKUP mods src = SOME tops /\ vis <> External /\
  MEM (FunctionDecl vis mut nr raw name formals defaults ret stmts) tops /\
  lookup_function (internal_fn_label
    (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
    (nsid_to_string (src,name)) (MAP SND formals) deploy)
    ctx.ctx_functions = SOME callee ==>
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) =
    LENGTH formals +
    (if returns_stack_count
       (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s))
       ret = 0 /\ ret <> NoneT then 1 else 0) + 1
Proof
  disch_then (ACCEPT_TAC o CONJUNCT1 o MATCH_MP module_callee_count_and_invokes)
QED

Theorem module_callee_invoke_staging_metadata:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src, (mut,nr,rr,fname,fargs,dflts,ret,fbody))
    (if deploy then ints ++ ctors else ints) /\
  package_internal_fn_unit mods use_trans nkey_map deploy imm
    (src, (mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
    (label,pcenv,params,has_ret_buf,pnr,pnkey,put,pview,pctor,pimm,pbody,pret) /\
  MEM caller unit.cu_context.ctx_functions /\ MEM inst (fn_insts caller) /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (label,args) ==>
  ?ce id es start end_call nret rbs.
    ^invoke_module_env mods deploy ce /\
    ^direct_invoke_cut ce id es start end_call caller inst /\
    ce.ce_func_info (nsid_to_string id) = (nret,rbs,MAP SND params) /\
    (has_ret_buf <=> nret = 0 /\ 0 < rbs) /\
    ?decl_src decl_name tops vis dmut dnr raw formals defaults dret body.
      id = (decl_src,decl_name) /\ ALOOKUP mods decl_src = SOME tops /\
      MEM (FunctionDecl vis dmut dnr raw decl_name formals defaults dret body) tops /\
      vis <> External
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  `^module_arity_at deploy mods layouts addr caller inst` by
    (BETA_TAC >> Cases_on `deploy` >> FULL_SIMP_TAC bool_ss [] >> FIRST [
       drule_all (full_beta lower_vyper_deploy_module_invoke_properties_and_raw_arity),
       drule_all (full_beta lower_vyper_runtime_module_invoke_properties_and_raw_arity)] >>
     asm_simp_tac bool_ss [] >> strip_tac >>
     qpat_assum `!f i. MEM f unit.cu_context.ctx_functions /\ MEM i (fn_insts f) /\ _ ==> _`
       (qspecl_then [`caller`,`inst`] drule_all) >>
     disch_then (fn th => qpat_assum `decode_invoke inst = SOME (label,args)`
       (ACCEPT_TAC o (fn eq => PURE_REWRITE_RULE [eq] (CONJUNCT1 th))))) >>
  pop_assum (qx_choosel_then
    [`call_src`,`call_name`,`call_tops`,`call_vis`,`call_mut`,`call_nr`,`call_raw`,
     `call_formals`,`call_defaults`,`call_ret`,`call_body`,`call_args`]
    (funpow 9 (CONJUNCTS_THEN2 ASSUME_TAC)
      (qx_choosel_then [`ce`,`es`,`first`,`last`]
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))) o full_beta) >>
  qexistsl_tac [`ce`,`(call_src,call_name)`,`es`,`first`,`last`] >>
  asm_simp_tac bool_ss [] >>
  mp_tac (Q.INST [`mode` |-> `deploy`, `f` |-> `(mut,nr,rr,fname,fargs,dflts,ret,fbody)`]
    classified_pool_origin) >> impl_tac >- (Cases_on `deploy` >> fs[MEM_APPEND]) >>
  disch_then (qx_choosel_then
    [`callee_tops`,`callee_vis`,`callee_mut`,`callee_nr`,`callee_raw`,
     `callee_name`,`callee_formals`,`callee_defaults`,`callee_ret`,`callee_body`] strip_assume_tac) >>
  fs[subst_consts_fn_mods_def, package_internal_fn_unit_def, LET_THM] >>
  `nsid_to_string (call_src,call_name) = nsid_to_string (src,callee_name)` by
    (mp_tac (Q.SPECL [`mods`,`0`,`call_src`,`call_tops`,`call_vis`,`call_mut`,`call_nr`,
       `call_raw`,`call_name`,`call_formals`,`call_defaults`,`call_ret`,`call_body`,
       `src`,`callee_tops`,`callee_vis`,`callee_mut`,`callee_nr`,`callee_raw`,
       `callee_name`,`callee_formals`,`callee_defaults`,`callee_ret`,`callee_body`]
       build_func_ids_mods_11) >>
     imp_res_tac ALOOKUP_MEM >> asm_simp_tac bool_ss [] >> metis_tac[internal_fn_label_id_11]) >>
  drule check_contract_namespaces_ok >> strip_tac >>
  drule_all (Q.INST [`src` |-> `src`, `tops` |-> `callee_tops`, `name` |-> `callee_name`]
    bodyIntCallArgMetadataModsTheory.selected_function_tables) >>
  disch_then (qspec_then `get_struct_fields (make_struct_fields_map_mods mods)` strip_assume_tac) >>
  `callee_ret <> NoneT ==> 0 < type_memory_bytes ce callee_ret` by
    (strip_tac >> drule_all_then ACCEPT_TAC checked_module_return_bytes_positive) >>
  Cases_on `callee_ret` >> gvs[compute_func_info_def, LENGTH_compute_pass_via_stack, MAP_ZIP,
    GSYM type_mem_bytes_type_memory_bytes, arithmeticTheory.GREATER_DEF] >>
  qexistsl_tac [`call_vis`,`call_mut`,`call_nr`,`call_raw`,`call_formals`,
    `call_defaults`,`call_ret`,`call_body`] >> asm_rewrite_tac []
QED

Theorem checked_writer_label_from_return_buffer_package:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts (addr:address) mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src,(mut,nr,rr,fname,fargs,dflts,ret,fbody))
    (if deploy then ints ++ ctors else ints) /\
  package_internal_fn_unit mods use_trans nkey_map deploy imm
    (src,(mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
    (label,pcenv,params,T,pnr,pnkey,put,pview,pctor,pimm,pbody,pret) /\
  MEM caller unit.cu_context.ctx_functions /\ MEM inst (fn_insts caller) /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (label,args) ==>
  ^index_return_buffer_label mods deploy label
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  drule_all (full_beta module_callee_invoke_staging_metadata) >> strip_tac >>
  qpat_x_assum `T <=> _` (strip_assume_tac o EQT_ELIM o SYM) >>
  rename1 `ce.ce_func_info _ = (nret,rbs,MAP SND params)` >>
  rename1 `ALOOKUP mods decl_src = SOME tops` >>
  rename1 `MEM (FunctionDecl vis dmut dnr raw decl_name formals defaults dret decl_stmts) tops` >>
  qexistsl_tac [`decl_src`,`tops`,`vis`,`dmut`,`dnr`,`raw`,`decl_name`,
                `formals`,`defaults`,`dret`,`decl_stmts`,`rbs`,`MAP SND params`] >>
  qpat_x_assum `id = (decl_src,decl_name)` SUBST_ALL_TAC >>
  qpat_x_assum `nret = 0` SUBST_ALL_TAC >>
  qpat_x_assum `ce.ce_func_info _ = (0,rbs,MAP SND params)` (fn row =>
    qpat_assum `ce.ce_func_info = _` (fn eq => assume_tac (PURE_REWRITE_RULE [eq] row))) >>
  qpat_x_assum `decode_invoke inst = SOME (internal_fn_label _ _ _ _,_)` mp_tac >>
  asm_simp_tac bool_ss [optionTheory.SOME_11,pairTheory.PAIR_EQ] >> strip_tac >>
  asm_rewrite_tac []
QED

Theorem group_dispatch_jobs_keep_guard:
  EVERY ^index_group_write_guard groups ==>
  (!method st. EVERY ^index_job_write_guard (FST (compile_external_groups method groups st))) /\
  (!fall st. EVERY ^index_job_write_guard (FST (compile_group_dispatch_linear groups fall st)))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `rows = MAP (\g. ((),case g of
    ExternalSingle sel pack => []
  | ExternalDefaults common entries specs off => [common.ec_common_label])) groups` >>
  `LIST_REL (\g row. case g of
    ExternalSingle sel pack => SND row = []
  | ExternalDefaults common entries specs off =>
      SND row = [common.ec_common_label] /\ !vars. ^index_job_write_guard (ExternalCommonJob common vars))
    groups rows` by
    (simp[Abbr `rows`, LIST_REL_EL_EQN, EL_MAP] >> qx_gen_tac `i` >> strip_tac >>
     qpat_assum `EVERY _ groups` (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_EL]) >>
     Cases_on `EL i groups` >> simp[]) >>
  pop_assum (assume_tac o BETA_RULE) >>
  conj_tac >> rpt gen_tac >| [
    mp_tac (Q.SPECL [`groups`,`rows`,`method`,`st`] (BETA_RULE
      (Q.INST [`P` |-> `\job lbl. ^index_job_write_guard job`] (INST_TYPE [alpha |-> ``:unit``]
        runtimePeakMemoryPackageTheory.runtime_region_group_jobs_result)))),
    mp_tac (BETA_RULE (Q.INST [`P` |-> `\job lbl. ^index_job_write_guard job`, `fb` |-> `fall`, `s` |-> `st`]
      (INST_TYPE [alpha |-> ``:unit``]
        runtimePeakMemoryPackageTheory.runtime_region_dispatch_jobs_result)))
  ] >> (impl_tac >- first_assum ACCEPT_TAC >>
        simp[EVERY_EL, LIST_REL_EL_EQN])
QED

Theorem checked_writer_return_buffer_operand:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts (addr:address) mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM func unit.cu_context.ctx_functions /\ MEM call (fn_insts func) /\
  call.inst_opcode = INVOKE /\ decode_invoke call = SOME (label,Var r::args) /\
  ^index_return_buffer_label mods deploy label ==>
  r IN alloca_roots func /\
  !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
    ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r}
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `lowering_context_ok unit.cu_context` by
    (Cases_on `deploy` >> fs[] >|
      [drule_then (ACCEPT_TAC o CONJUNCT1)
         linkedRawUnitShapeTheory.lower_vyper_deploy_unit_raw_shape_mods,
       drule_then (ACCEPT_TAC o CONJUNCT1)
         linkedRawUnitShapeTheory.lower_vyper_runtime_unit_raw_shape_mods]) >>
  mp_tac (full_beta (Q.INST [
    `E` |-> `^module_index_env mods deploy`,
    `R` |-> `^index_excluded_root art`,
    `ret_buf_label` |-> `^index_return_buffer_label mods deploy`]
    loweringWriteRootTheory.lowered_unit_mods_write_roots_with_return_buffers)) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac
      >- (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
          drule_all_then ACCEPT_TAC (full_beta checked_writer_return_buffer_point)) >>
      conj_tac
      >- (gen_tac >> disch_tac >> disj2_tac >>
          mp_tac (full_beta (Q.INST [
            `ret_buf_label` |-> `^index_return_buffer_label mods deploy`]
            (INST_TYPE [alpha |-> ``:address``] checked_writer_default_child))) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then (qspec_then `ce` match_mp_tac) >> first_assum ACCEPT_TAC) >>
      conj_tac >- (disj2_tac >> simp[]) >>
      conj_tac
      >- (rpt gen_tac >> disch_tac >>
          match_mp_tac (full_beta declared_local_keeps_module_index_env) >>
          first_assum ACCEPT_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac
      >- (rpt gen_tac >> strip_tac >>
          drule_all (full_beta checked_writer_internal_package) >> simp[]) >>
      conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `deploy = F` by simp[] >>
          `EVERY (no_neg_exp_expr o SND) (consts_env_mods mods)` by
            (fs[] >> drule_then ACCEPT_TAC runtime_lowering_no_neg_const_rows) >>
          PairCases_on `source` >> PairCases_on `pack` >>
          fs[pair_case_thm] >>
          drule_all (full_beta checked_writer_external_package) >> simp[]) >>
      conj_tac
      >- (gen_tac >> strip_tac >>
          `deploy = F` by simp[] >>
          `EVERY (no_neg_exp_expr o SND) (consts_env_mods mods)` by
            (fs[] >> drule_then ACCEPT_TAC runtime_lowering_no_neg_const_rows) >>
          `EVERY ^index_group_write_guard groups` by
            (qpat_assum `groups = _` SUBST1_TAC >>
             ONCE_REWRITE_TAC [EVERY_MAP] >> ONCE_REWRITE_TAC [EVERY_MEM] >>
             simp_tac bool_ss [combinTheory.o_DEF] >> gen_tac >> strip_tac >> fs[] >>
             drule_all (full_beta (Q.INST [`target` |-> `rp.rpol_target`]
               checked_writer_group_package)) >>
             disch_then (qspec_then `rp` assume_tac) >> fs[]) >>
          pop_assum (assume_tac o full_beta) >>
          qpat_assum `deploy = F` (fn eq => PURE_REWRITE_TAC [eq]) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          drule_then ACCEPT_TAC (full_beta group_dispatch_jobs_keep_guard)) >>
      conj_tac
      >- (rpt gen_tac >> strip_tac >> fs[] >>
          drule_all (full_beta checked_writer_fallback_package) >> simp[]) >>
      rpt gen_tac >> strip_tac >> fs[] >>
      drule_all (full_beta checked_writer_constructor_package) >> simp[]) >>
  disch_then (qspec_then `func` (mp_tac o full_beta) o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`call`,`label`,`Var r::args`] mp_tac o CONJUNCT2) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  fs[] >> first_assum ACCEPT_TAC
QED

Triviality group_dispatch_job_environments:
  EVERY (^grouped_package_env mods) groups ==>
  !st. EVERY (^grouped_job_env mods) (FST (compile_group_dispatch_linear groups lbl st))
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  gen_tac >> simp[compile_group_dispatch_linear_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >>
  qmatch_asmsub_rename_tac
    `compile_external_groups method_id groups dispatch_start = (jobs,dispatch_end)` >>
  mp_tac (Q.SPEC `groups` (SIMP_RULE bool_ss [] (full_beta external_group_jobs_module_env))) >>
  impl_tac >- (RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`method_id`, `dispatch_start`] mp_tac) >>
  asm_simp_tac bool_ss [FST, EQ_CLAUSES]
QED

Triviality group_dispatch_shaped_invokes:
  ^shaped_module_body_coverage mods F /\ ^shaped_module_value_coverage mods F /\
  EVERY (external_group_shape_mode_ok F) groups /\ EVERY (^grouped_package_env mods) groups /\
  jump_label_ok lbl /\ ~label_sfx "dispatch" lbl ==>
  ^(inst [alpha |-> ``:external_job list``] shape_guarded_invokes)
    (K T) func (^shaped_module_invoke_cut mods F func)
    (compile_group_dispatch_linear groups lbl)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  PURE_REWRITE_TAC [compile_group_dispatch_linear_def, comp_ignore_bind_def] >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F` (INST_TYPE
    [alpha |-> ``:operand``, beta |-> ``:external_job list``]
    shape_guarded_invokes_after_prefix)))) >>
  qexistsl_tac [`F`, `\method_id st. plain_operand st method_id`, `jump_label_ok`] >>
  BETA_TAC >> conj_tac
  >- simp[combinTheory.K_DEF, compile_linear_dispatch_prefix_shape_mode] >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [
        `Q` |-> `^shaped_module_invoke_cut mods F func`,
        `fb` |-> `lbl`] index_linear_dispatch_prefix)) >>
      simp_tac bool_ss [LENGTH_NIL]) >>
  qx_gen_tac `mid` >>
  ho_match_mp_tac (GEN_ALL (full_beta (contained_guard `F` (INST_TYPE
    [alpha |-> ``:external_job list``, beta |-> ``:external_job list``]
    shape_guarded_invoke_then_fixed)))) >>
  conj_tac
  >- (mp_tac (full_beta (Q.INST [`mid` |-> `mid`, `mods` |-> `mods`,
        `func` |-> `func`] compile_external_groups_shaped_invokes)) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `groups` mp_tac) >>
      asm_simp_tac bool_ss [LENGTH_NIL]) >>
  qx_gen_tac `jobs` >>
  qx_gen_tac `st` >>
  simp[comp_bind_def, comp_return_def, LET_THM, FORALL_PROD, UNCURRY, fixed_emit_no_invoke]
QED

Triviality grouped_runtime_entry_shaped_invokes:
  ^shaped_module_body_coverage mods F /\ ^shaped_module_value_coverage mods F /\
  EVERY (external_group_shape_mode_ok F) groups /\ EVERY (^grouped_package_env mods) groups /\
  ^shape_unit_guarded (K T) func (^shaped_module_invoke_cut mods F func)
    (^index_fallback_action fb) ==>
  ^shape_unit_guarded (K T) func (^shaped_module_invoke_cut mods F func)
    (compile_generate_grouped_runtime groups [] fb)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [combinTheory.K_THM] >>
  strip_tac >>
  `(\u:unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM, oneTheory.one] >>
  asm_simp_tac bool_ss [compile_generate_grouped_runtime_def, compile_internal_fn_bodies_def,
    LET_THM, comp_ignore_bind_def, comp_bind_assoc, stmt_return_bind,
    exprSimAccountsTheory.comp_bind_comp_return] >>
  entry_fixed_prefix ``:string`` >>
  qexistsl_tac [`F`, `\lbl st. compiler_label lbl /\ label_sfx "fallback" lbl`, `jump_label_ok`] >>
  BETA_TAC >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `jump_label_ok`, `\st. T`, `"fallback"`]
        (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode)) >>
      simp[shape_mode_stable_def]) >>
  conj_tac >- simp[added_insts_fresh_label_every] >>
  qx_gen_tac `fallback_lbl` >>
  Cases_on `compiler_label fallback_lbl /\ label_sfx "fallback" fallback_lbl` >>
  asm_simp_tac bool_ss [] >>
  `jump_label_ok fallback_lbl /\ ~label_sfx "dispatch" fallback_lbl` by
    (conj_tac >- fs[jump_label_ok_def] >>
     (`"fallback" <> "dispatch"` by EVAL_TAC >>
      metis_tac[loweringShapeRulesTheory.label_sfx_distinct])) >>
  ho_match_mp_tac (GEN_ALL (full_beta (SIMP_RULE bool_ss []
    (Q.INST [`P` |-> `\st:compile_state. T`] (INST_TYPE
      [alpha |-> ``:external_job list``, beta |-> ``:unit``]
      shape_guarded_invokes_bind_mode))))) >>
  qexistsl_tac [`F`, `\jobs st. EVERY (external_job_shape_mode_ok F st) jobs /\
    EVERY (^grouped_job_env mods) jobs`, `jump_label_ok`] >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`groups`,`fallback_lbl`] (Q.INST [`static` |-> `F`]
        (unrestricted_shape loweringShapePropsTheory.compile_group_dispatch_linear_shape_mode))) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      PURE_REWRITE_TAC [shape_mode_step_def] >> BETA_TAC >>
      disch_then (fn th => qx_genl_tac [`st`, `jobs`, `next_state`] >>
        qspecl_then [`st`, `jobs`, `next_state`] mp_tac th) >>
      strip_tac >> strip_tac >> res_tac >>
      asm_simp_tac bool_ss [shape_fresh_names_unrestricted] >>
      mp_tac (full_beta (Q.INST [`lbl` |-> `fallback_lbl`, `mods` |-> `mods`]
        group_dispatch_job_environments)) >>
      impl_tac >- (RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
        simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `st` mp_tac) >> asm_simp_tac bool_ss [FST]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LENGTH_NIL]) >>
  simp_tac bool_ss [LENGTH_NIL] >> conj_tac
  >- (mp_tac (full_beta (Q.INST [`lbl` |-> `fallback_lbl`,`mods` |-> `mods`,
        `func` |-> `func`] group_dispatch_shaped_invokes)) >>
      asm_simp_tac bool_ss [combinTheory.K_THM, LENGTH_NIL]) >>
  qx_gen_tac `jobs` >>
  ho_match_mp_tac (GEN_ALL (full_beta (INST_TYPE
    [alpha |-> ``:unit``, beta |-> ``:unit``] shape_guarded_invokes_bind_mode))) >>
  qexistsl_tac [`F`, `\u:unit st. T`, `jump_label_ok`] >>
  BETA_TAC >>
  conj_tac
  >- (irule loweringShapeRulesTheory.shape_step_conseq_mode >>
      irule_at Any (Q.INST [`VP` |-> `K T`, `static` |-> `F`] loweringShapePropsTheory.compile_external_jobs_shape_mode) >>
      simp[]) >>
  conj_tac
  >- (qx_gen_tac `st` >> strip_tac >>
      mp_tac (full_beta (Q.INST [`mods` |-> `mods`, `func` |-> `func`]
        compile_external_jobs_shaped_invokes)) >>
      impl_tac >- asm_simp_tac bool_ss [LENGTH_NIL] >>
      disch_then (qspec_then `jobs` mp_tac) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      disch_then (qspec_then `st` mp_tac) >>
      asm_simp_tac bool_ss [LENGTH_NIL]) >>
  gen_tac >> entry_fixed_prefix ``:string`` >>
  qexistsl_tac [`F`, `\lbl st. T`, `jump_label_ok`] >>
  BETA_TAC >>
  conj_tac >- (ho_match_mp_tac loweringShapeRulesTheory.shape_step_new_block_mode >>
    simp[shape_mode_stable_def]) >>
  conj_tac >- simp[added_insts_new_block_every] >>
  gen_tac >> asm_simp_tac bool_ss [LENGTH_NIL]
QED

Triviality runtime_grouped_module_shaped_invokes:
  run_grouped_lowering groups packages fallback rp "__entry" = SOME unit /\
  groups = MAP (package_external_group_unit mods rp.rpol_target T
    (K global_nonreentrant_slot)) exts /\
  packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0)
    (sources:(num option # function_mutability # bool # bool # string #
      (string # type) list # expr list # type # stmt list) list) /\
  fallback = set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot : string -> num) fb) /\
  ^shaped_module_body_coverage mods F /\ ^shaped_module_value_coverage mods F ==>
  !func inst. MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
    inst.inst_opcode = INVOKE ==> ^shaped_module_invoke_cut mods F func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >> strip_tac >>
  `EVERY group_entry_labels_ok groups` by
    simp[EVERY_MAP, package_external_group_unit_labels] >>
  `EVERY (external_group_shape_mode_ok F) groups` by
    (qpat_assum `groups = MAP _ exts` SUBST1_TAC >>
     simp[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
     irule runtimeUnitShapeModsTheory.package_external_group_unit_shape_from_package >>
     simp[package_external_fn_unit_shape_dynamic]) >>
  `EVERY (^grouped_package_index_env mods) groups` by
    (qpat_assum `groups = MAP _ exts` SUBST1_TAC >>
     PURE_REWRITE_TAC [EVERY_MAP, combinTheory.o_DEF] >>
     PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
     qx_gen_tac `source` >> PairCases_on `source` >> strip_tac >>
     simp_tac bool_ss [] >>
     MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (full_beta packaged_group_module_env))) >>
  `EVERY (internal_fn_shape_mode_ok F) packages /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages)` by
    (drule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
     impl_tac
     >- simp[EVERY_MEM, FORALL_PROD, expr_shape_root_mode_dynamic,
          dynamic_raw_expr_shape, dynamic_raw_stmt_shape] >>
     disch_then ACCEPT_TAC) >>
  drule internal_package_labels_from_descriptors >> strip_tac >>
  `fallback_shape_mode_ok F fallback` by
    (qpat_assum `fallback = _` SUBST1_TAC >> simp[packaged_fallback_shape_dynamic]) >>
  drule_all grouped_internal_run_labels >> strip_tac >>
  `shape_state start` by
    (mp_tac (Q.SPECL [`groups`,`[]`,`fallback`,`start`]
      (Q.INST [`static` |-> `F`] compile_generate_grouped_runtime_shape_mode)) >>
     asm_simp_tac bool_ss [EVERY_DEF, internal_fn_descriptors_def]) >>
  match_mp_tac (SIMP_RULE bool_ss [] (full_beta (Q.INST [`packages` |-> `packages`,
    `start` |-> `start`, `final` |-> `final`, `entry_name` |-> `"__entry"`, `data` |-> `data`,
    `Q` |-> `^shaped_module_invoke_cut mods F`] packaged_context_shaped_invoke_coverage))) >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (qx_gen_tac `func` >>
      mp_tac (full_beta (Q.INST [`groups` |-> `groups`, `fb` |-> `fallback`,
        `func` |-> `func`, `mods` |-> `mods`] grouped_runtime_entry_shaped_invokes)) >>
      impl_tac
      >- (asm_simp_tac bool_ss [] >> conj_tac
          >- (qpat_assum `EVERY (^grouped_package_index_env mods) groups` mp_tac >>
              BETA_TAC >> simp_tac bool_ss [EVERY_MEM] >>
              disch_then (fn th => qx_gen_tac `group` >> mp_tac (Q.SPEC `group` th)) >>
              Cases_on `group` >> simp[]) >>
          qpat_assum `fallback = _` SUBST1_TAC >>
          match_mp_tac (SIMP_RULE bool_ss [] (full_beta runtime_fallback_shaped_invokes)) >>
          first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `initial_compile_state "__entry"` mp_tac) >>
      asm_simp_tac bool_ss [combinTheory.K_THM, SND, shape_state_initial_compile_state, LENGTH_NIL]) >>
  mp_tac (full_beta (Q.INST [`packages` |-> `packages`, `target` |-> `rp.rpol_target`,
    `sources` |-> `sources`, `mods` |-> `mods`] runtime_internal_packages_shaped_invokes)) >>
  asm_simp_tac bool_ss []
QED

Triviality runtime_module_shaped_invoke_cut:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
  ^shaped_module_body_coverage mods F /\ ^shaped_module_value_coverage mods F /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE ==>
  ^shaped_module_invoke_cut mods F func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `_ = (exts,classified)` >> PairCases_on `classified` >>
  qabbrev_tac `sources = order_internals_unit
    (runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) classified0)
    classified0` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0) sources` >>
  qabbrev_tac `fallback = set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot) classified1)` >>
  qabbrev_tac `externals = MAP (set_external_package_target rp.rpol_target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `groups = MAP (package_external_group_unit mods rp.rpol_target
    T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `sels = build_selectors (type_env_all_modules mods) (MAP SND exts)` >>
  qabbrev_tac `info = build_dense_entry_info sels externals` >>
  Q.SUBGOAL_THEN `run_grouped_lowering groups packages fallback rp "__entry" = SOME unit \/
    run_lowering sels externals packages fallback rp 0 0 [] info "__entry" = SOME unit` ASSUME_TAC
  >- (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
     simp[lower_vyper_runtime_unit_mods_def, LET_THM, AllCaseEqs(),
       Abbr `info`, Abbr `sels`, Abbr `groups`, Abbr `externals`, Abbr `fallback`,
       Abbr `packages`, Abbr `sources`] >> metis_tac[]) >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _ \/ _` strip_assume_tac
  >- (mp_tac (full_beta (Q.INST [`groups` |-> `groups`, `packages` |-> `packages`,
        `fallback` |-> `fallback`, `rp` |-> `rp`, `unit` |-> `unit`,
        `sources` |-> `sources`, `fb` |-> `classified1:(num option # function_mutability # bool # bool # string #
      (string # type) list # expr list # type # stmt list) option`, `mods` |-> `mods`,
        `exts` |-> `exts`] (INST_TYPE [alpha |-> ``:expr list``] runtime_grouped_module_shaped_invokes))) >>
      impl_tac >- (asm_simp_tac bool_ss [] >>
          simp[Abbr `groups`, Abbr `packages`, Abbr `fallback`]) >>
      disch_then (qspecl_then [`func`, `inst`] mp_tac) >>
      asm_simp_tac bool_ss []) >>
  mp_tac (full_beta (Q.INST [`sels` |-> `sels`, `externals` |-> `externals`,
    `packages` |-> `packages`, `fallback` |-> `fallback`, `rp` |-> `rp`,
    `info` |-> `info`, `unit` |-> `unit`, `sources` |-> `sources`,
    `fb` |-> `classified1:(num option # function_mutability # bool # bool # string #
      (string # type) list # expr list # type # stmt list) option`, `mods` |-> `mods`, `exts` |-> `exts`]
    (INST_TYPE [alpha |-> ``:expr``, beta |-> ``:expr list``]
      runtime_linear_module_shaped_invokes))) >>
  impl_tac >- (asm_simp_tac bool_ss [] >>
      simp[Abbr `sels`, Abbr `externals`, Abbr `packages`, Abbr `fallback`]) >>
  disch_then (qspecl_then [`func`, `inst`] mp_tac) >>
  asm_simp_tac bool_ss []
QED

val shaped_stmt_action = ``\action ce lc (ty:type) s func Q.
  ^(inst [alpha |-> ``:unit``] shaped_invoke_step) (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce /\ loop_ctx_shape_ok lc) (action ce lc ty s)
    (\u st. T) func Q``;

val shaped_stmt_step = inst [alpha |-> ``:stmt``] shaped_stmt_action;
val shaped_stmts_step = inst [alpha |-> ``:stmt list``] shaped_stmt_action;

Triviality compile_append_stmt_shaped_invokes:
  (!e ety. ^shape_value_invoke internal (\st. cenv_shape_mode_ok F st ce)
     (compile_expr ce ety e) (\v st. value_shape_ok st v) func Q) ==>
  ^shaped_stmt_step compile_stmt ce lc ty (Append bt e) func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta guarded_unit_stmt_from_coverage) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  guarded_invoke_cut `internal` `\r st. cenv_shape_mode_ok F st ce` `target_ref`
    (simp[ci_mono_compile_target_reference, cj 1 compile_expr_ci_mono])
    (ho_match_mp_tac (full_beta (Q.INST [
       `P` |-> `\st. cenv_shape_mode_ok F st ce`,
       `Post` |-> `\r st. cenv_shape_mode_ok F st ce /\ ^target_reference_post r st`]
       (INST_TYPE [alpha |-> target_reference_ty] shaped_invoke_step_conseq))) >>
     BETA_TAC >> simp_tac bool_ss [] >>
     ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     simp[cenv_shape_ok_stable_mode] >>
     match_mp_tac (full_beta compile_stmt_target_reference_shaped_invokes) >>
     first_assum ACCEPT_TAC) >>
  PairCases_on `target_ref` >> simp_tac (srw_ss()) [LET_THM] >>
  guarded_invoke_cut `internal` `\v st. cenv_shape_mode_ok F st ce /\ value_shape_ok st v` `arg_vv`
    (simp[cj 1 compile_expr_ci_mono])
    (ho_match_mp_tac (full_beta shaped_invoke_in_frame) >>
     simp_tac bool_ss [cenv_shape_ok_stable_mode] >>
     first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> disch_then (K ALL_TAC) >> qid_spec_tac `st` >>
  simp_tac bool_ss [LET_THM, comp_ignore_bind_def] >>
  rpt (FIRST [
    CHANGED_TAC (fixed_guarded_invokes_tac [ci_mono_unwrap_value,
      ci_mono_compile_store_memory, assignment_emit_steps_invokes,
      MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 1 staging_steps_no_invoke)),
      MATCH_MP no_invoke_steps_imply_contained (SPEC_ALL (cj 3 staging_steps_no_invoke))]),
    IF_CASES_TAC]) >>
  MATCH_ACCEPT_TAC (GEN_ALL (full_beta
    (contained_guard `F` contained_target_recheck_invokes_guarded)))
QED

Triviality compile_stmt_shaped_invokes_from_append:
  (!ce name vt st. E ce ==> E (FST (declare_local ce name vt st))) /\
  (!ce ty e. E ce ==> ^shape_value_invoke (IS_SOME ce.ce_return_pc)
    (\st. cenv_shape_mode_ok F st ce) (compile_expr ce ty e)
    (\v st. value_shape_ok st v) func Q) /\
  (!ce lc ty tgt e. E ce ==> ^shaped_stmt_step compile_stmt ce lc ty (Append tgt e) func Q) ==>
  !stmt ce lc ty. E ce ==> ^shaped_stmt_step compile_stmt ce lc ty stmt func Q
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  completeInduct_on `stmt_size stmt` >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `v = stmt_size stmt` SUBST_ALL_TAC >>
  `!ss. list_size stmt_size ss <= stmt_size stmt ==>
    !ce lc ty. E ce ==> ^shaped_stmts_step compile_stmts ce lc ty ss func Q` by
    (CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> qx_gen_tac `ss` >> strip_tac >>
     qx_genl_tac [`env`,`lc`,`rt`] >> strip_tac >>
     mp_tac (full_beta (Q.INST [`E` |-> `E`, `Q` |-> `Q`, `func` |-> `func`,
       `ss` |-> `ss`, `ty` |-> `rt`, `lc` |-> `lc`]
       compile_stmts_shaped_invokes_from_members)) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
       qx_genl_tac [`s`,`inner`] >> strip_tac >>
       qpat_assum `!m. m < stmt_size stmt ==> _`
         (qspec_then `stmt_size s` mp_tac) >>
       impl_tac >- (`0 < LENGTH ss` by (Cases_on `ss` >> fs[]) >>
         qpat_assum `MEM s ss` (mp_tac o
           MATCH_MP (Q.ISPEC `stmt_size` SUM_MAP_MEM_bound)) >>
         fs[list_size_sum_map_length] >> decide_tac) >>
       disch_then (qspec_then `s` mp_tac) >> simp_tac bool_ss [] >>
       disch_then (qspecl_then [`inner`,`lc`,`rt`] mp_tac) >>
       asm_simp_tac bool_ss [oneTheory.one]) >>
     disch_then (qspec_then `env` (fn step =>
       qpat_assum `E env` (ACCEPT_TAC o MATCH_MP step)))) >>
  Cases_on `stmt` >> qx_genl_tac [`env`,`lc`,`rt`] >> strip_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [vyperASTTheory.stmt_size_def]) >>
  qpat_assum `!ce ty e. E ce ==> _` (qspec_then `env` (fn step =>
    qpat_assum `E env` (assume_tac o MATCH_MP step))) >>
  TRY (MATCH_MP_TAC (full_beta compile_small_stmt_shaped_invokes) >>
       simp[] >> NO_TAC)
  >> TRY (qmatch_goalsub_rename_tac `compile_stmt env lc rt (Append bt rhs)` >>
          qpat_assum `!ce lc ty tgt e. E ce ==> _`
            (qspecl_then [`env`,`lc`,`rt`,`bt`,`rhs`]
              (fn step => qpat_assum `E env` (ACCEPT_TAC o MATCH_MP step))))
  >~ [`compile_stmt _ _ _ (AnnAssign _ _ _)`] >-
    (match_mp_tac (full_beta compile_annassign_shaped_invokes) >>
     qpat_assum `!ty e. _` (qspecl_then [`expr_type e`,`e`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Expr _)`] >-
    (match_mp_tac (full_beta compile_expr_stmt_shaped_invokes) >>
     qpat_assum `!ty e. _` (qspecl_then [`expr_type e`,`e`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Return _)`] >-
    (match_mp_tac (full_beta compile_return_stmt_shaped_invokes) >>
     gen_tac >> disch_tac >> qpat_assum `!ty e. _` (qspecl_then [`rt`,`e`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Assert _ _)`] >-
    (match_mp_tac (full_beta (cj 1 (REWRITE_RULE [IMP_CONJ_THM]
       compile_assert_and_custom_raise_shaped_invokes))) >>
     qx_genl_tac [`child`,`vty`] >>
     qpat_assum `!ty e. _` (qspecl_then [`vty`,`child`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Raise _)`] >-
    (rename1 `Raise reason` >> Cases_on `reason` >>
     TRY (MATCH_MP_TAC (full_beta compile_small_stmt_shaped_invokes) >>
          simp[] >> NO_TAC)
     >~ [`compile_stmt _ _ _ (Raise (RaiseReason _))`] >-
       (match_mp_tac (full_beta compile_raise_reason_shaped_invokes) >>
        qpat_assum `!ty e. _` (qspecl_then [`expr_type e`,`e`] ACCEPT_TAC)) >>
     match_mp_tac (full_beta (cj 2 (REWRITE_RULE [IMP_CONJ_THM]
       compile_assert_and_custom_raise_shaped_invokes))) >>
     qx_genl_tac [`child`,`vty`] >>
     qpat_assum `!ty e. _` (qspecl_then [`vty`,`child`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Log _ _)`] >-
    (match_mp_tac (full_beta compile_log_shaped_invokes) >>
     qx_genl_tac [`child`,`vty`] >>
     qpat_assum `!ty e. _` (qspecl_then [`vty`,`child`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >-
    (match_mp_tac (full_beta (Q.INST [`internal` |-> `IS_SOME env.ce_return_pc`]
       compile_extend_stmt_shaped_invokes)) >>
     qx_genl_tac [`child`,`vty`] >>
     qpat_assum `!ty e. _` (qspecl_then [`vty`,`child`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >-
    (match_mp_tac (full_beta (Q.INST [`internal` |-> `IS_SOME env.ce_return_pc`]
       compile_augassign_shaped_invokes)) >>
     qx_genl_tac [`child`,`vty`] >>
     qpat_assum `!ty e. _` (qspecl_then [`vty`,`child`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (Assign _ _)`] >-
    (rename1 `Assign target e` >> Cases_on `target` >>
     FIRST (map (fn step => match_mp_tac (full_beta
       (Q.INST [`internal` |-> `IS_SOME env.ce_return_pc`] step)))
       [compile_base_assign_shaped_invokes, compile_tuple_assign_shaped_invokes]) >>
     qx_genl_tac [`child`,`vty`] >>
     qpat_assum `!ty e. _` (qspecl_then [`vty`,`child`] ACCEPT_TAC))
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >-
    (rename1 `If cond_e yes_body no_body` >>
     match_mp_tac (full_beta compile_if_stmt_shaped_invokes) >>
     conj_tac >- qpat_assum `!ty e. _` (qspecl_then [`BaseT BoolT`,`cond_e`] ACCEPT_TAC) >>
     conj_tac
     >- (qpat_assum `!ss. list_size stmt_size ss <= _ ==> _` (qspec_then `yes_body` mp_tac) >>
         impl_tac >- decide_tac >>
         disch_then (qspecl_then [`env`,`lc`,`rt`] mp_tac) >> asm_rewrite_tac []) >>
     qpat_assum `!ss. list_size stmt_size ss <= _ ==> _` (qspec_then `no_body` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspecl_then [`env`,`lc`,`rt`] mp_tac) >> asm_rewrite_tac []) >>
  rename1 `For id fty iter bound loop_body` >>
  match_mp_tac (full_beta (Q.INST [`E` |-> `E`] compile_for_stmt_shaped_invokes)) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_assum `!ss. list_size stmt_size ss <= _ ==> _` (qspec_then `loop_body` mp_tac) >>
      impl_tac >- decide_tac >>
      disch_then (fn step =>
        qx_genl_tac [`inner`,`exit_lbl`,`incr_lbl`] >> disch_tac >>
        qpat_assum `E inner` (ACCEPT_TAC o
          MATCH_MP (Q.SPECL [`inner`,`InLoop exit_lbl incr_lbl`,`rt`] step)))) >>
  namedCases_on `iter` ["arr_e","start_e end_e"] >>
  simp_tac bool_ss [vyperASTTheory.iterator_case_def]
  >- qpat_assum `!ty e. _` (qspecl_then [`expr_type arr_e`,`arr_e`] ACCEPT_TAC) >>
  qx_gen_tac `child` >> disch_tac >>
  qpat_assum `!ty e. _` (qspecl_then [`fty`,`child`] ACCEPT_TAC)
QED

Triviality module_expr_shaped_invoke_step:
  ^invoke_module_env mods deploy ce ==>
  ^shape_value_invoke (IS_SOME ce.ce_return_pc) (\st. cenv_shape_mode_ok F st ce)
    (compile_expr ce ty e) (\v st. value_shape_ok st v)
    func (^shaped_module_invoke_cut mods deploy func)
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods deploy`]
    compile_expr_with_shaped_origin)) >> BETA_TAC >>
  conj_tac >- simp[cenv_without_defaults_def] >>
  asm_simp_tac bool_ss []
QED

Triviality module_value_shaped_invokes:
  ^shaped_module_value_coverage mods deploy
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >>
  qx_genl_tac [`ce`,`ty`,`e`,`func`] >> strip_tac >>
  mp_tac (full_beta (Q.INST [`ce` |-> `ce`, `ty` |-> `ty`, `e` |-> `e`,
    `func` |-> `func`] module_expr_shaped_invoke_step)) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (mp_tac o MATCH_MP (full_beta
    (Q.INST [`cfn` |-> `compile_expr`, `ce` |-> `ce`, `ty` |-> `ty`,
      `e` |-> `e`, `internal` |-> `IS_SOME ce.ce_return_pc`, `func` |-> `func`,
      `Q` |-> `^shaped_module_invoke_cut mods deploy func`]
      (INST_TYPE [alpha |-> ``:type``, beta |-> ``:expr``]
        lower_value_shaped_invoke_step)))) >>
  disch_then (assume_tac o CONJUNCT2) >>
  qx_gen_tac `st` >> strip_tac >>
  conj_tac >- simp[ci_mono_lower_value_cfn, compile_expr_ci_mono] >>
  Cases_on `lower_value compile_expr ce ty e st` >>
  qpat_assum `!st x next. _ ==> EVERY _ _`
    (qspecl_then [`st`,`q`,`r`] mp_tac) >>
  asm_simp_tac bool_ss [SND]
QED

val shaped_append_coverage = ``\mods deploy.
  !ce lc ty tgt e func. ^invoke_module_env mods deploy ce ==>
    ^shaped_stmt_step compile_stmt ce lc ty (Append tgt e)
      func (^shaped_module_invoke_cut mods deploy func)``;

Triviality module_body_shaped_invokes_from_append:
  ^shaped_append_coverage mods deploy ==> ^shaped_module_body_coverage mods deploy
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> simp_tac bool_ss [] >> strip_tac >>
  qx_genl_tac [`ce`,`lc`,`rt`,`ss`,`func`] >> strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods deploy`,
    `Q` |-> `^shaped_module_invoke_cut mods deploy func`, `func` |-> `func`]
    compile_stmt_shaped_invokes_from_append)) >>
  impl_tac >- (conj_tac
    >- MATCH_ACCEPT_TAC (full_beta declared_local_keeps_invoke_module_env) >>
    conj_tac >- (rpt gen_tac >>
      MATCH_ACCEPT_TAC (full_beta module_expr_shaped_invoke_step)) >>
    qx_genl_tac [`env`,`lctx`,`ty`,`tgt`,`e`] >>
    qpat_assum `!ce lc ty tgt e func. _`
      (qspecl_then [`env`,`lctx`,`ty`,`tgt`,`e`,`func`] assume_tac) >>
    strip_tac >>
    qpat_x_assum `_ ==> _ /\ !st x next. _` mp_tac >>
    impl_tac >- asm_simp_tac bool_ss [] >>
    disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `!st x next. _ ==> EVERY _ _` mp_tac >> simp_tac bool_ss []) >>
  strip_tac >>
  mp_tac (full_beta (Q.INST [`E` |-> `^invoke_module_env mods deploy`,
    `Q` |-> `^shaped_module_invoke_cut mods deploy func`, `func` |-> `func`,
    `ss` |-> `ss`, `ty` |-> `rt`, `lc` |-> `lc`]
    compile_stmts_shaped_invokes_from_members)) >>
  impl_tac >- (conj_tac
    >- MATCH_ACCEPT_TAC (full_beta declared_local_keeps_invoke_module_env) >>
    qx_genl_tac [`stmt`,`env`] >> strip_tac >>
    qpat_assum `!s ce lc ty. _ ==> _` (qspecl_then [`stmt`,`env`,`lc`,`rt`] mp_tac) >>
    impl_tac >- asm_simp_tac bool_ss [] >>
    disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `!st x next. _ ==> EVERY _ _` mp_tac >> simp_tac bool_ss []) >>
  disch_then (qspec_then `ce` mp_tac) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (assume_tac o CONJUNCT2) >>
  qx_gen_tac `st` >> strip_tac >>
  conj_tac >- simp[compile_stmt_ci_mono] >>
  Cases_on `compile_stmts ce lc rt ss st` >> Cases_on `q` >>
  qpat_assum `!st x next. _ ==> EVERY _ _`
    (qspecl_then [`st`,`()`,`r`] mp_tac) >>
  asm_simp_tac bool_ss [SND]
QED

Triviality module_shaped_invoke_cut_from_append:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  ^shaped_append_coverage mods deploy /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE ==>
  ^shaped_module_invoke_cut mods deploy func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  drule (full_beta module_body_shaped_invokes_from_append) >> strip_tac >>
  Cases_on `deploy` >> FULL_SIMP_TAC bool_ss []
  >- (mp_tac (full_beta (Q.INST [`mods` |-> `mods`, `exps` |-> `exps`,
        `rp` |-> `rp`, `bc` |-> `bc`, `unit` |-> `unit`]
        deploy_module_shaped_invoke_cut)) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      disch_then (qspecl_then [`func`,`inst`] mp_tac) >>
      asm_simp_tac bool_ss []) >>
  mp_tac (full_beta (Q.INST [`mods` |-> `mods`, `exps` |-> `exps`,
    `rp` |-> `rp`, `unit` |-> `unit`, `func` |-> `func`, `inst` |-> `inst`]
    runtime_module_shaped_invoke_cut)) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >>
      MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (full_beta
        (Q.INST [`deploy` |-> `F`] module_value_shaped_invokes)))) >>
  asm_simp_tac bool_ss []
QED

Theorem lower_vyper_unit_shaped_invoke_origin:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE ==>
  ^shaped_module_invoke_cut mods deploy func inst
Proof
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >> strip_tac >>
  match_mp_tac (full_beta module_shaped_invoke_cut_from_append) >>
  asm_simp_tac bool_ss [] >>
  qx_genl_tac [`ce`, `lc`, `ty`, `tgt`, `e`, `caller`] >> strip_tac >>
  mp_tac (full_beta (Q.INST [
    `ce` |-> `ce`, `lc` |-> `lc`, `ty` |-> `ty`, `bt` |-> `tgt`,
    `e` |-> `e`, `internal` |-> `IS_SOME ce.ce_return_pc`, `func` |-> `caller`,
    `Q` |-> `^shaped_module_invoke_cut mods deploy caller`]
    compile_append_stmt_shaped_invokes)) >>
  impl_tac
  >- (qx_genl_tac [`arg`, `expected`] >>
      mp_tac (full_beta (Q.INST [`mods` |-> `mods`, `deploy` |-> `deploy`,
        `ce` |-> `ce`, `ty` |-> `expected`, `e` |-> `arg`, `func` |-> `caller`]
        module_expr_shaped_invoke_step)) >>
      asm_simp_tac bool_ss [] >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality checked_module_package_param_bindings:
  check_contract deploy layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src,(mut,nr,rr,fname,fargs,dflts,ret,fbody))
    (if deploy then ints ++ ctors else ints) /\
  package_internal_fn_unit mods use_trans nkey_map deploy imm
    (src,(mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
    (label,ce,params,has_buf,lock,key,trans,view,ctor,ctor_extent,compiled_stmts,ret_ty) ==>
  LENGTH params = LENGTH fargs /\
  ALL_DISTINCT (MAP FST params) /\
  EVERY (\p. ?off n. FLOOKUP ce.ce_vars (FST p) = SOME (MemLoc off n)) params
Proof
  strip_tac >>
  mp_tac (Q.INST [`mode` |-> `deploy`, `f` |-> `(mut,nr,rr,fname,fargs,dflts,ret,fbody)`]
    classified_pool_origin) >> impl_tac >- (Cases_on `deploy` >> fs[]) >>
  strip_tac >>
  qpat_assum `check_contract deploy _ _ mods = _` (fn checked =>
    qpat_assum `ALOOKUP mods src = _` (fn selected =>
    qpat_assum `MEM (FunctionDecl _ _ _ _ _ _ _ _ _) _` (fn member =>
      mp_tac (MATCH_MP check_contract_toplevel_decl_MEM_checked
        (LIST_CONJ [checked, selected, member]))))) >>
  simp[check_toplevel_decl_def, params_ok_def] >> strip_tac >>
  gvs[subst_consts_fn_mods_def] >> rename1 `ALL_DISTINCT (MAP FST fargs)` >>
  gvs[package_internal_fn_unit_def, update_cenv_nonreentrant_def,
      LENGTH_ZIP_MIN, MAP_ZIP, LENGTH_compute_pass_via_stack, EVERY_MEM] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `MEM p parameter_rows` >>
  `MAP FST parameter_rows = MAP FST fargs` by
    simp[Abbr `parameter_rows`, MAP_ZIP, LENGTH_compute_pass_via_stack] >>
  `MEM (FST p) (MAP FST fargs)` by metis_tac[MEM_MAP_f] >>
  Cases_on `allocate_args (get_struct_fields (make_struct_fields_map_mods mods))
    fargs 0 FEMPTY` >>
  simp[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  metis_tac[allocate_args_FLOOKUP_arg]
QED

Triviality module_argument_table_lengths:
  !sft mods k.
    LENGTH (SND (SND (build_func_info_mods sft mods k))) =
    LENGTH (build_func_param_types_mods mods k)
Proof
  `!tops src sft info tys.
      (!k. LENGTH (SND (SND (info k))) = LENGTH (tys k)) ==>
      !k. LENGTH (SND (SND (build_func_info_src sft src tops info k))) =
          LENGTH (build_func_param_types_src src tops tys k)` by
    (Induct >> simp[build_func_info_src_def, build_func_param_types_src_def] >>
     Cases >>
     rw[build_func_info_src_def, build_func_param_types_src_def,
        compute_func_info_def, LENGTH_compute_pass_via_stack, COND_RAND]) >>
  gen_tac >> Induct_on `mods` >>
  simp[build_func_info_mods_def, build_func_param_types_mods_def, FORALL_PROD] >>
  metis_tac[]
QED

Triviality module_invoke_staging_arity:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src,(mut,nr,rr,fname,fargs,dflts,ret,fbody))
    (if deploy then ints ++ ctors else ints) /\
  package_internal_fn_unit mods use_trans nkey_map deploy imm
    (src,(mut,nr,rr,fname,fargs,dflts,ret,fbody)) =
    (label,pcenv,params,has_ret_buf,pnr,pnkey,put,pview,pctor,pimm,pbody,pret) /\
  MEM caller unit.cu_context.ctx_functions /\ MEM inst (fn_insts caller) /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (label,args) /\
  ^invoke_module_env mods deploy ce /\
  ^direct_invoke_cut ce id es start end_call caller inst /\
  ce.ce_func_info (nsid_to_string id) = (nret,rbs,MAP SND params) /\
  (has_ret_buf <=> nret = 0 /\ 0 < rbs) ==>
  LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)) = LENGTH params /\
  LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)) =
    LENGTH (TAKE (LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)))
      (ce.ce_func_param_types (nsid_to_string id))) /\
  LENGTH (MAP SND params) =
    LENGTH (TAKE (LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)))
      (ce.ce_func_param_types (nsid_to_string id)))
Proof
  strip_tac >>
  drule direct_invoke_physical_length >> strip_tac >>
  `?ds dn ts dv dm dr dx da dd dt db dl.
      ALOOKUP mods ds = SOME ts /\ MEM (FunctionDecl dv dm dr dx dn da dd dt db) ts /\ dv <> External /\
      decode_invoke inst = SOME (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (ds,dn)))
        (nsid_to_string (ds,dn)) (MAP SND da) deploy,dl) /\
      LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH da +
        (if returns_stack_count (\s. MAP (FST o SND)
          (get_struct_fields (make_struct_fields_map_mods mods) s)) dt = 0 /\ dt <> NoneT then 1 else 0) + 1` by
    (Cases_on `deploy` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
     FIRST [drule_all (full_beta lower_vyper_deploy_module_invoke_properties_and_raw_arity) >>
            disch_then (fn th => qpat_assum `exports_ok _ _ _ _` (assume_tac o MATCH_MP (CONJUNCT2 th))),
            drule_all (full_beta lower_vyper_runtime_module_invoke_properties_and_raw_arity) >>
            disch_then (assume_tac o CONJUNCT2)] >>
     qpat_assum `!f i. MEM f unit.cu_context.ctx_functions /\ MEM i (fn_insts f) /\ _ ==> _`
       (qspecl_then [`caller`,`inst`] drule_all) >>
     disch_then (strip_assume_tac o CONJUNCT1) >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  rename1 `MEM (FunctionDecl decl_vis _ _ _ decl_name decl_args _ decl_ret _) decl_tops` >>
  rename1 `ALOOKUP mods decl_src = SOME decl_tops` >>
  drule check_contract_namespaces_ok >> strip_tac >>
  mp_tac (Q.INST [`mode` |-> `deploy`, `f` |-> `(mut,nr,rr,fname,fargs,dflts,ret,fbody)`]
    classified_pool_origin) >> impl_tac >- (Cases_on `deploy` >> fs[]) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [subst_consts_fn_mods_def]) >>
  `label = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,fname)))
      (nsid_to_string (src,fname)) (MAP SND fargs) deploy /\
    (has_ret_buf <=> returns_stack_count
       (\s. MAP (FST o SND) (get_struct_fields (make_struct_fields_map_mods mods) s))
       ret = 0 /\ ret <> NoneT)` by
    (qpat_assum `package_internal_fn_unit _ _ _ _ _ _ = _` mp_tac >>
     PURE_REWRITE_TAC [package_internal_fn_unit_def, LET_THM] >> simp[] >> metis_tac[]) >>
  `nsid_to_string (src,fname) = nsid_to_string (decl_src,decl_name)` by
    (qspecl_then [`mods`,`0`,`src`,`tops`,`vis`,`mut`,`nr`,`rr`,`fname`,`fargs`,`dflts'`,`ret`,`ss`,
       `decl_src`,`decl_tops`,`decl_vis`,`dm`,`dr`,`dx`,`decl_name`,`decl_args`,`dd`,`decl_ret`,`db`]
       mp_tac build_func_ids_mods_11 >> imp_res_tac ALOOKUP_MEM >>
     asm_simp_tac (bool_ss ++ rewrites [optionTheory.SOME_11, PAIR_EQ]) [] >>
     qpat_assum `decode_invoke inst = SOME (label,args)` (fn eq =>
       qpat_assum `decode_invoke inst = SOME (internal_fn_label _ _ _ _,dl)`
         (assume_tac o REWRITE_RULE [eq, optionTheory.SOME_11, PAIR_EQ])) >>
     metis_tac[internal_fn_label_id_11]) >>
  mp_tac (Q.INST [`src` |-> `src`, `tops` |-> `tops`, `vis` |-> `vis`, `mut` |-> `mut`,
    `nr` |-> `nr`, `raw` |-> `rr`, `name` |-> `fname`, `args` |-> `fargs`, `ds` |-> `dflts'`,
    `ret` |-> `ret`, `ss` |-> `ss`] bodyIntCallArgMetadataModsTheory.selected_function_tables) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`src` |-> `decl_src`, `tops` |-> `decl_tops`, `vis` |-> `decl_vis`, `mut` |-> `dm`,
    `nr` |-> `dr`, `raw` |-> `dx`, `name` |-> `decl_name`, `args` |-> `decl_args`, `ds` |-> `dd`,
    `ret` |-> `decl_ret`, `ss` |-> `db`] bodyIntCallArgMetadataModsTheory.selected_function_tables) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  `LENGTH fargs = LENGTH decl_args /\ ret = decl_ret` by metis_tac[LENGTH_MAP] >>
  `LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es)) = LENGTH decl_args` by
    (qabbrev_tac `given = LENGTH es + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH es))` >>
     qabbrev_tac `expected = LENGTH decl_args` >>
     qpat_assum `ce.ce_func_info (nsid_to_string id) = (nret,rbs,MAP SND params)`
       (fn info => RULE_ASSUM_TAC (REWRITE_RULE [info,FST,SND])) >>
     `(returns_stack_count (\s. MAP (FST o SND)
        (get_struct_fields (make_struct_fields_map_mods mods) s)) decl_ret = 0 /\ decl_ret <> NoneT) <=>
       nret = 0 /\ 0 < rbs` by metis_tac[] >>
     pop_assum (fn bit => RULE_ASSUM_TAC (ONCE_REWRITE_RULE [bit])) >>
     fs[GSYM arithmeticTheory.ADD_ASSOC]) >>
  drule_all checked_module_package_param_bindings >> strip_tac >>
  qpat_x_assum `^invoke_module_env mods deploy ce` (strip_assume_tac o full_beta) >>
  qpat_assum `ce.ce_func_info = _` (fn info =>
    qpat_assum `ce.ce_func_info (nsid_to_string id) = _` (fn row =>
    qspecl_then [`get_struct_fields (make_struct_fields_map_mods mods)`, `mods`, `nsid_to_string id`]
      (assume_tac o REWRITE_RULE [SYM info,row,SND,LENGTH_MAP]) module_argument_table_lengths)) >>
  fs[LENGTH_TAKE_EQ]
QED

Theorem lower_vyper_unit_invoke_argument_pointer_properties:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  lowering_context_ok unit.cu_context /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  MEM func unit.cu_context.ctx_functions /\ MEM inst (fn_insts func) /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
  k < LENGTH args ==>
  ^invoke_argument_pointer_properties unit.cu_context func nm args k
Proof
  strip_tac >>
  `nm <> "__deploy" /\ nm <> "__entry"` by
    (`isPREFIX "internal " nm` by
       (drule_all lower_vyper_unit_invoke_direct_cut >> strip_tac >>
        gvs[internal_fn_label_prefix]) >>
     conj_tac >> CCONTR_TAC >> fs[stringTheory.isPREFIX_DEF]) >>
  drule lowering_context_ok_integrity >> strip_tac >>
  drule_all invoke_target_resolves_uniquely >>
  strip_tac >> rename1 `inst.inst_operands = Label target :: rest` >>
  `target = nm` by fs[decode_invoke_def] >> pop_assum SUBST_ALL_TAC >>
  drule lookup_function_mem >> strip_tac >>
  `?exts ints fb cf ctors. classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)` by
    (qmatch_goalsub_abbrev_tac `classified = _` >> PairCases_on `classified` >> simp[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `entry_name = if deploy then "__deploy" else "__entry"` >>
  qabbrev_tac `cap = if deploy then imm_len_mods mods else 0` >>
  qabbrev_tac `pool = if deploy then ints ++ ctors else ints` >>
  qabbrev_tac `ordered = order_internals_unit
    (if deploy then deploy_internal_order_unit cf pool else
     runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) ints) pool` >>
  qabbrev_tac `packages = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy cap) ordered` >>
  `?start final raw data.
     compile_internal_fn_bodies packages start = ((),final) /\
     extract_context_with_internals entry_name packages final = SOME (raw,data) /\
     raw.ctx_functions = unit.cu_context.ctx_functions /\
     EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
     EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start)` by
    (Cases_on `deploy` >> fs[Abbr `packages`, Abbr `ordered`, Abbr `pool`,
      Abbr `cap`, Abbr `entry_name`]
     >- (Cases_on `cf`
         >- (drule_all lower_vyper_deploy_unit_no_ctor_shape_mods >> strip_tac >>
             fs[empty_deploy_reservation_preserves_functions, mk_venom_context_def,
                mk_raw_function_def, fn_insts_def, fn_insts_blocks_def, mk_inst_def]) >>
         qpat_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` (fn run =>
         qpat_assum `classify_functions_unit _ _ = (_,_,_,SOME _,_)` (fn rows =>
           mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] deploy_unit_ordered_run) run
             |> (fn th => MATCH_MP th rows)
             |> (fn th => MATCH_MP th (REFL (rhs (fst (dest_imp (concl th))))))))) >>
         metis_tac[]) >>
     qpat_assum `lower_vyper_runtime_unit_mods _ _ _ = _` (fn run =>
     qpat_assum `classify_functions_unit _ _ = _` (fn rows =>
       mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_unit_ordered_run) run
         |> (fn th => MATCH_MP th rows)
         |> (fn th => MATCH_MP th (REFL (rhs (fst (dest_imp (concl th))))))))) >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  drule extract_context_internal_names >> strip_tac >>
  `MEM nm (MAP FST (internal_fn_descriptors packages))` by
    (qpat_assum `raw.ctx_functions = _` (fn eq =>
     qpat_assum `MEM nm (MAP _ unit.cu_context.ctx_functions)`
       (mp_tac o ONCE_REWRITE_RULE [GSYM eq])) >>
     asm_simp_tac bool_ss [MEM, Abbr `entry_name`] >> Cases_on `deploy` >> simp[]) >>
  `?src row pkg. MEM (src,row) ordered /\
     package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy cap (src,row) = pkg /\
     FST pkg = nm` by
    (qpat_x_assum `MEM nm (MAP FST _)` mp_tac >>
     simp[internal_fn_descriptors_map, Abbr `packages`, MEM_MAP] >>
     strip_tac >> rename1 `MEM row_key ordered` >>
     qabbrev_tac `pkg = package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy cap row_key` >>
     qpat_x_assum `Abbrev (pkg = _)` (fn ab =>
       let val eq = REWRITE_RULE [markerTheory.Abbrev_def] ab in
         RULE_ASSUM_TAC (ONCE_REWRITE_RULE [SYM eq]) >> assume_tac eq
       end) >>
     PairCases_on `pkg` >> fs[set_internal_package_target_def] >>
     Cases_on `row_key` >> metis_tac[FST]) >>
  pop_assum strip_assume_tac >> PairCases_on `row` >> PairCases_on `pkg` >> gvs[] >>
  `MEM (src,row0,row1,row2,row3,row4,row5,row6,row7) pool` by
    fs[Abbr `ordered`, order_internals_unit_mem] >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors packages))` by
    fs[ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  `?left right. packages = left ++
    [(nm,pkg1 with ce_target := rp.rpol_target,pkg2,pkg3,pkg4,pkg5,
      pkg6,pkg7,pkg8,pkg9,pkg10,pkg11)] ++ right` by
    (simp_tac bool_ss [GSYM APPEND_ASSOC,APPEND] >> ONCE_REWRITE_TAC [GSYM MEM_SPLIT] >>
     simp[Abbr `packages`, MEM_MAP] >>
     qexists_tac `(src,row0,row1,row2,row3,row4,row5,row6,row7)` >>
     asm_simp_tac bool_ss [combinTheory.o_THM,set_internal_package_target_def]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) raw.ctx_functions) /\ ctx_inst_ids_distinct raw /\
    EVERY (\f. ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)) raw.ctx_functions` by
    (drule lowering_context_ok_static_integrity >> strip_tac >>
     drule lowering_context_ok_bridge >> strip_tac >>
     fs[ctx_inst_ids_distinct_def, ctx_distinct_fn_names_def, ctx_fn_names_def,
        EVERY_MEM, fn_labels_def]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `packages = _ ++ _` (fn eq =>
    RULE_ASSUM_TAC (ONCE_REWRITE_RULE [eq])) >>
  drule_all extract_context_selected_internal_code >> strip_tac >>
  fs[Abbr `pool`] >>
  drule_all checked_module_package_param_bindings >> strip_tac >>
  drule_all module_callee_invoke_staging_metadata >>
  disch_then (qx_choosel_then [`ce`,`id`,`es`,`call_start`,`call_end`,`nret`,`rbs`]
    (funpow 3 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC) (STRIP_ASSUME_TAC o CONJUNCT1))) >>
  drule_all module_invoke_staging_arity >> strip_tac >>
  `!i v. MEM i (fn_insts func) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
     FILTER (\w. MEM v w.inst_outputs) (fn_insts func) = [i]` by
    (Cases_on `deploy` >> fs[] >>
     metis_tac[lowering_runtime_unique_nonassign_outputs, lowering_deploy_unique_nonassign_outputs]) >>
  qpat_assum `raw.ctx_functions = _` (fn eq =>
    qpat_x_assum `lookup_function _ raw.ctx_functions = _` (assume_tac o ONCE_REWRITE_RULE [eq])) >>
  fs[] >>
  `LENGTH prefix = if pkg3 then 1 else 0` by
    (Cases_on `inst.inst_outputs` >> Cases_on `0 < rbs` >> fs[] >> metis_tac[LENGTH]) >>
  Cases_on `k < LENGTH prefix`
  >- (Cases_on `pkg3` >> gvs[] >>
      drule_all return_buffer_argument_properties >> simp[]) >>
  `!j. j < LENGTH (MAP SND pkg2) /\ EL j (MAP SND pkg2) ==>
       LENGTH prefix + j NOTIN set (ctx_ptr_param_list unit.cu_context nm)` by
    (rpt strip_tac >> gvs[EL_MAP] >>
     `j < LENGTH pkg2` by fs[] >>
     drule_all (SIMP_RULE (srw_ss()) []
       (Q.INST [`ce` |-> `pkg1 with ce_target := rp.rpol_target`]
          checked_internal_scalar_position)) >> simp[]) >>
  `prefix ++ supplied_ops ++ default_ops = args` by
    (qpat_assum `decode_invoke inst = SOME (nm,args)` (fn decoded =>
     qpat_assum `decode_invoke inst = SOME (_,prefix ++ supplied_ops ++ default_ops)`
       (mp_tac o REWRITE_RULE [decoded,optionTheory.SOME_11,PAIR_EQ])) >> metis_tac[]) >>
  qpat_x_assum `prefix ++ supplied_ops ++ default_ops = args` (SUBST_ALL_TAC o SYM) >>
  `LENGTH prefix <= k` by fs[arithmeticTheory.NOT_LESS] >>
  BETA_TAC >>
  MATCH_MP_TAC (full_beta (Q.INST [`ctx` |-> `unit.cu_context`, `inst` |-> `inst`,
    `supplied` |-> `es:expr list`, `flags` |-> `MAP SND (pkg2:(string # bool) list)`, `ce` |-> `ce`,
    `after_return` |-> `after_return`, `after_supplied` |-> `after_supplied`,
    `before_invoke` |-> `before_invoke`,
    `defaults` |-> `omitted_defaults ce (nsid_to_string id) (LENGTH (es:expr list))`,
    `default_ce` |-> `cenv_without_defaults ce (nsid_to_string id)`,
    `tys` |-> `TAKE (LENGTH (es:expr list) + LENGTH (omitted_defaults ce (nsid_to_string id) (LENGTH (es:expr list))))
      (ce.ce_func_param_types (nsid_to_string id))`]
    (CONJUNCT1 (REWRITE_RULE [IMP_CONJ_THM] staged_arguments_follow_return_prefix)))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [LENGTH_MAP]) >>
  rpt conj_tac >> SIMP_TAC bool_ss [LENGTH_MAP] >> FIRST_ASSUM ACCEPT_TAC
QED
