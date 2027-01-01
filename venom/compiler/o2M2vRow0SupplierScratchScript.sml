(* Scratch: the row-0 supplier of the widened Mem2Var row. Statement only. *)
Theory o2M2vRow0SupplierScratch
Ancestors
  o2M2vStoreLineCarryScratch o2M2vStoreTrialScratch
  o2M2vReturnSitePreWalkScratch o2PinWalkInput
  venomPipelineRunner venomPipelineRunnerProps o2LoweredWalkFacts o2SimplifyCfgWalkInput
  o2PassContract o1PassContract o2M2vStoreLineScratch
  o2M2vReturnSiteScratch o2M2vReturnSiteLoweringScratch o2M2vReturnSiteScfgScratch
  list pred_set
  o2WalkFirstPathScratch o2WalkSrcInv o1PipelineCompose o1ComposeSupport
  o1ContractSimplifyCfg o1ContractSimplifyCfgSrcStatic irSupply venomCompilerWf
  o2ForwardingWalkInput o2ForwardingFnShape fnScheduleReplaceProps
  o2PtrRowBase o2WalkStageFactsScratch functionInlinerContract venomWf venomInst
  o2ReadonlyMemoryArgsScratch loweringParamPrefix simplifyCfgParamPrefix o2PreWalkOpcodes
  readonlyMemoryArgsDefs
  readonlyMemoryArgsSound readonlyMemoryArgsParam callLayoutDefs functionInlinerPtrCheck
  functionInlinerWriteParams invokeCopyFwdCommonDefs o1OpcodeRunnerPreservation o2UnitShapeDefs
  o2WalkInputInvariant readonlyInvokeCopyFwdExecutionWriteClassification[qualified] unitShapeDefs rich_list
  finite_map alist pair While entryRawFunction[qualified]
  readonlyMemoryArgsOrigin dfgAnalysisProps internalReturnCopyFwdDefs indexedLists
  passSharedDefs invokeCopyFwdDefiniteAssignment readonlyInvokeCopyFwdReadonlyPositions readonlyInvokeCopyFwdPlan
  readonlyInvokeCopyFwdLabels forwardingParamLayout fnScheduleContextShape o2ForwardingStageMap
  o1FnScheduleDecomp unitLabelMapEmpty mappedFnProperty o1FnScheduleDecompHelpers
  venomFnScheduleRunner venomFnScheduleRunnerProps

Theorem icf_fn_meta_of_cong:
  ctx_fn_names C = ctx_fn_names C' /\
  MAP icf_fn_meta_of_fn C.ctx_functions = MAP icf_fn_meta_of_fn C'.ctx_functions ==>
  icf_fn_meta_of C = icf_fn_meta_of C'
Proof
  simp[icf_fn_meta_of_def,ctx_fn_names_def] >>
  `!xs ys fm.
      MAP (\f. f.fn_name) xs = MAP (\f. f.fn_name) ys /\
      MAP icf_fn_meta_of_fn xs = MAP icf_fn_meta_of_fn ys ==>
      FOLDL (\m f. m |+ (f.fn_name,icf_fn_meta_of_fn f)) fm xs =
      FOLDL (\m f. m |+ (f.fn_name,icf_fn_meta_of_fn f)) fm ys` by
    (Induct >> Cases_on `ys` >> simp[]) >>
  metis_tac[]
QED

Theorem icf_invoke_layout_decode_no_hidden:
  EVERY (\fn. fn_hidden_fmp_param fn = NONE) functions ==>
  (icf_invoke_layout functions inst = SOME (nm,h) <=>
   h = NONE /\ (?ops. decode_invoke inst = SOME (nm,ops)) /\
   IS_SOME (FIND (\fn. fn.fn_name = nm) functions))
Proof
  strip_tac >> Cases_on `inst.inst_operands` >>
  simp[icf_invoke_layout_def, icf_get_callee_name_def,
       venomExecSemanticsTheory.decode_invoke_def] >>
  rename1 `inst.inst_operands = operand::args` >> Cases_on `operand` >>
  simp[icf_invoke_layout_def, icf_get_callee_name_def,
       venomExecSemanticsTheory.decode_invoke_def] >>
  rename1 `inst.inst_operands = Label name :: args` >>
  Cases_on `FIND (\fn. fn.fn_name = name) functions`
  >- (simp[] >> rpt strip_tac >> gvs[]) >>
  rename1 `FIND _ functions = SOME callee` >>
  `fn_hidden_fmp_param callee = NONE` by (drule venomInstTheory.FIND_MEM >> fs[EVERY_MEM]) >>
  simp[] >> Cases_on `name = nm` >> gvs[]
QED

Theorem icf_invoke_has_ret_buf_decoded_callee:
  EVERY (\fn. fn_hidden_fmp_param fn = NONE) ctx.ctx_functions /\
  icf_invoke_has_ret_buf (icf_fn_meta_of ctx) ctx.ctx_functions inst ==>
  ?nm ops callee.
    decode_invoke inst = SOME (nm,ops) /\
    MEM callee ctx.ctx_functions /\ callee.fn_name = nm /\
    callee.fn_call_abi.ica_has_memory_return_buffer = SOME T
Proof
  strip_tac >>
  Cases_on `icf_invoke_layout ctx.ctx_functions inst`
  >- fs[icf_invoke_has_ret_buf_def] >>
  PairCases_on `x` >>
  `?ops. decode_invoke inst = SOME (x0,ops)` by
    metis_tac[icf_invoke_layout_decode_no_hidden] >>
  Cases_on `FLOOKUP (icf_fn_meta_of ctx) x0`
  >- fs[icf_invoke_has_ret_buf_def] >>
  rename1 `FLOOKUP (icf_fn_meta_of ctx) x0 = SOME meta` >>
  `meta.ifm_has_memory_return_buffer` by
    fs[icf_invoke_has_ret_buf_def] >>
  `!fs fm key value.
     FLOOKUP (FOLDL (\m f. m |+ (f.fn_name,icf_fn_meta_of_fn f)) fm fs) key =
       SOME value ==>
     FLOOKUP fm key = SOME value \/
     ?f. MEM f fs /\ f.fn_name = key /\ icf_fn_meta_of_fn f = value` by
    (Induct >- simp[] >>
     simp_tac bool_ss [FOLDL,MEM] >> rpt gen_tac >> strip_tac >>
     first_x_assum drule >>
     Cases_on `h.fn_name = key` >> simp[FLOOKUP_UPDATE] >> metis_tac[]) >>
  `?callee. MEM callee ctx.ctx_functions /\ callee.fn_name = x0 /\
            icf_fn_meta_of_fn callee = meta` by
    (qpat_x_assum `!fs fm key value. _`
       (mp_tac o Q.SPECL [`ctx.ctx_functions`,`FEMPTY`,`x0`,`meta`]) >>
     simp[GSYM icf_fn_meta_of_def]) >>
  qpat_x_assum `icf_fn_meta_of_fn callee = meta` (assume_tac o SYM) >>
  gvs[icf_fn_meta_of_fn_def] >> metis_tac[]
QED

Theorem m2v_pin_walk_input_row:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    m2v_store_line_pre_walk
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context ==>
    EVERY (m2v_fn_row_no_djmp 0)
      (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_pin_walk_input_row >> strip_tac >>
  drule_all m2v_return_site_pre_walk >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_input) >> strip_tac >>
  `EVERY wf_function
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_components, EVERY_MEM] >> metis_tac[]) >>
  drule_all m2v_store_line_pre_walk_row_zero >> strip_tac >>
  fs[EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[m2v_return_site_size_line]
QED

Theorem o2_simplify_cfg_pre_walk_functions:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit supply = SOME (unit',supply') ==>
  unit'.cu_context.ctx_functions = MAP simplify_cfg_fn unit.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`K T`,`rp`,`unit`,`supply`,`unit'`,`supply'`]
    o2_simplify_cfg_walk_input_with)) >> simp[combinTheory.K_DEF]
QED

Theorem m2v_scfg_invoke_has_ret_buf_eq:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    EVERY param_layout_ok unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    !i. icf_invoke_has_ret_buf (icf_fn_meta_of unit'.cu_context) unit'.cu_context.ctx_functions i =
        icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context) unit.cu_context.ctx_functions i
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Q = \f. ?old. MEM old unit.cu_context.ctx_functions /\
    old.fn_name = f.fn_name /\ old.fn_call_abi = f.fn_call_abi /\
    (!i. MEM i (fn_insts f) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts old))` >>
  mp_tac (Q.SPECL [`Q`,`rp`,`unit`,`supply`,`unit'`,`supply'`]
    o2_simplify_cfg_walk_input_with) >> asm_rewrite_tac[] >>
  impl_tac
  >- (simp[Abbr `Q`] >> conj_tac
      >- (rpt strip_tac >> qexists_tac `old` >>
          `fn_identity_metadata_eq (simplify_cfg_fn f) f` by
            metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata] >>
          fs[fn_identity_metadata_eq_def,SUBSET_DEF,MEM_FILTER] >>
          metis_tac[])
      >> simp[EVERY_MEM] >> gen_tac >> strip_tac >> qexists_tac `f` >> simp[]) >>
  strip_tac >>
  qpat_x_assum `unit'.cu_context.ctx_functions = MAP simplify_cfg_fn _` kall_tac >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[o2WalkInputInvariantTheory.walk_input_invariant_def,unit_labels_wf_namespace] >>
  qabbrev_tac `params = \nm. FILTER (\i. is_param_opcode i.inst_opcode)
    (fn_entry_insts (THE (lookup_function nm unit.cu_context.ctx_functions)))` >>
  mp_tac (BETA_RULE (Q.INST [`scope` |-> `K T`, `params` |-> `params`,
      `unit` |-> `unit`, `out` |-> `unit'`, `s` |-> `supply`, `s'` |-> `supply'`]
      run_pre_walk_simplify_cfg_scoped_entry_params)) >> simp[] >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[EVERY_MEM,Abbr `params`] >>
      rpt strip_tac >>
      `lookup_function f.fn_name unit.cu_context.ctx_functions = SOME f` by
        (irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >> fs[o2WalkInputInvariantTheory.walk_input_invariant_def]) >>
      fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM]) >>
  strip_tac >>
  `!f. MEM f unit'.cu_context.ctx_functions ==>
       ?old. MEM old unit.cu_context.ctx_functions /\
         old.fn_name = f.fn_name /\ old.fn_call_abi = f.fn_call_abi /\
         fn_user_param_insts old = fn_user_param_insts f /\
         (!i. MEM i (fn_insts f) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts old))` by
    (rpt strip_tac >> fs[Abbr `Q`,EVERY_MEM] >>
     qpat_x_assum `!f. MEM f unit'.cu_context.ctx_functions ==> ?old. _`
       (qspec_then `f` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
     qexists_tac `old` >> asm_rewrite_tac[] >>
     `lookup_function f.fn_name unit.cu_context.ctx_functions = SOME old` by
       (qpat_x_assum `old.fn_name = f.fn_name` (fn th => rewrite_tac[GSYM th]) >>
        irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >>
        fs[o2WalkInputInvariantTheory.walk_input_invariant_def]) >>
     `FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts old) =
       FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts f)` by
       (qpat_x_assum `!f. MEM f unit'.cu_context.ctx_functions ==> wf_function f /\ _`
          (qspec_then `f` mp_tac) >> asm_rewrite_tac[] >> simp[Abbr `params`]) >>
     `(\i. i.inst_opcode = PARAM /\ is_param_opcode i.inst_opcode) =
       (\i. i.inst_opcode = PARAM)` by
       (simp[FUN_EQ_THM,is_param_opcode_iff] >> metis_tac[]) >>
     qpat_x_assum `FILTER _ (fn_entry_insts old) = FILTER _ (fn_entry_insts f)`
       (mp_tac o AP_TERM ``FILTER (\i. i.inst_opcode = PARAM)``) >>
     asm_simp_tac bool_ss [callLayoutDefsTheory.fn_user_param_insts_def,rich_listTheory.FILTER_FILTER]) >>
  `ctx_fn_names unit'.cu_context = ctx_fn_names unit.cu_context` by
    (`!threshold. PS_MapFunctions [CFP_Simple VP_SimplifyCFG] <>
                  PS_InlineFunctions threshold` by simp[] >>
     drule_all run_pipeline_stage_structural >> simp[]) >>
  `icf_fn_meta_of unit'.cu_context = icf_fn_meta_of unit.cu_context` by
    (irule icf_fn_meta_of_cong >> asm_rewrite_tac[] >>
     qpat_x_assum `ctx_fn_names unit'.cu_context = ctx_fn_names unit.cu_context` mp_tac >>
     simp[ctx_fn_names_def,MAP_EQ_EVERY2,LIST_REL_EL_EQN] >> rpt strip_tac >>
     rename1 `n < LENGTH unit'.cu_context.ctx_functions` >>
     qabbrev_tac `f = EL n unit'.cu_context.ctx_functions` >>
     qabbrev_tac `g = EL n unit.cu_context.ctx_functions` >>
     `MEM f unit'.cu_context.ctx_functions /\ MEM g unit.cu_context.ctx_functions` by
       simp[Abbr `f`,Abbr `g`,EL_MEM] >>
     qpat_x_assum `!f. MEM f unit'.cu_context.ctx_functions ==> ?old. _`
       (qspec_then `f` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
     `old.fn_name = g.fn_name` by metis_tac[] >>
     `lookup_function old.fn_name unit.cu_context.ctx_functions = SOME old /\
       lookup_function g.fn_name unit.cu_context.ctx_functions = SOME g` by
       (conj_tac >> irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >>
        fs[o2WalkInputInvariantTheory.walk_input_invariant_def]) >>
     `old = g` by
       (qpat_x_assum `lookup_function old.fn_name _ = SOME old` mp_tac >>
        qpat_x_assum `old.fn_name = g.fn_name` (fn th => rewrite_tac[th]) >>
        simp[EQ_SYM_EQ]) >>
     fs[Abbr `f`,Abbr `g`,icf_fn_meta_of_fn_def]) >>
  `EVERY (\f. EVERY (\i. i.inst_opcode <> FMP_PARAM) (fn_insts f))
    unit.cu_context.ctx_functions` by
    (qpat_x_assum `o1_source_unit_ok_at ShapeO2 unit` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o2UnitShapeDefsTheory.o1_source_unit_ok_at_def,unitShapeDefsTheory.raw_opcode_ok_def,EVERY_MEM] >>
     rpt strip_tac >>
     qpat_x_assum `!fn. MEM fn unit.cu_context.ctx_functions ==> !inst. MEM inst (fn_insts fn) ==> _`
       (qspec_then `f` mp_tac) >> simp[] >>
     qexists_tac `i` >> simp[]) >>
  `EVERY (\f. EVERY (\i. i.inst_opcode <> FMP_PARAM) (fn_insts f))
    unit'.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST
       [`op_ok` |-> `\op. op <> FMP_PARAM`, `out` |-> `unit'`,
        `s` |-> `supply`, `s'` |-> `supply'`]
       o2_simplify_cfg_stage_opcode_every)) >> simp[]) >>
  `!xs. EVERY (\i. i.inst_opcode <> FMP_PARAM) xs ==>
        FIND (\i. i.inst_opcode = FMP_PARAM) xs = NONE` by
    (Induct >> simp[FIND_thm]) >>
  `!f. EVERY (\i. i.inst_opcode <> FMP_PARAM) (fn_insts f) ==>
       fn_hidden_fmp_param f = NONE` by
    (gen_tac >> Cases_on `f.fn_blocks` >>
     simp[callLayoutDefsTheory.fn_hidden_fmp_param_def,callLayoutDefsTheory.fn_entry_insts_def,
          entry_block_def,fn_insts_def,fn_insts_blocks_def,EVERY_APPEND]) >>
  `EVERY (\f. fn_hidden_fmp_param f = NONE) unit.cu_context.ctx_functions /\
   EVERY (\f. fn_hidden_fmp_param f = NONE) unit'.cu_context.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `!xs nm. IS_SOME (FIND (\f. f.fn_name = nm) xs) <=>
      MEM nm (MAP (\f. f.fn_name) xs)` by
    (Induct >> simp[FIND_thm] >> rpt strip_tac >> Cases_on `h.fn_name = nm` >> simp[]) >>
  `!i nm h. icf_invoke_layout unit'.cu_context.ctx_functions i = SOME (nm,h) <=>
            icf_invoke_layout unit.cu_context.ctx_functions i = SOME (nm,h)` by
    (simp[icf_invoke_layout_decode_no_hidden,GSYM ctx_fn_names_def]) >>
  `!i. icf_invoke_layout unit'.cu_context.ctx_functions i =
       icf_invoke_layout unit.cu_context.ctx_functions i` by
    (qpat_x_assum `!i nm h. _ <=> _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     strip_tac >> gen_tac >>
     Cases_on `icf_invoke_layout unit'.cu_context.ctx_functions i` >>
     Cases_on `icf_invoke_layout unit.cu_context.ctx_functions i` >>
     fs[] >> Cases_on `x` >> rename1 `icf_invoke_layout _ i = SOME (nm,h)` >>
     qpat_x_assum `!i nm h. _ <=> _` (qspecl_then [`i`,`nm`,`h`] mp_tac) >>
     simp[EQ_SYM_EQ]) >>
  simp[invokeCopyFwdCommonDefsTheory.icf_invoke_has_ret_buf_def]
QED

(* SimplifyCFG: the store line at the output, given that the guard goes back
   to the input. *)
Theorem m2v_store_line_pre_walk_simplify_cfg:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    EVERY param_layout_ok unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    (!fn' a ao.
       MEM fn' unit'.cu_context.ctx_functions /\
       MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
       a.inst_operands = [Lit (32w : bytes32)] /\
       m2v_ctx_guard
         (\nm. {k | ~rma_is_readonly (readonly_mem_analyze unit'.cu_context) nm k})
         unit'.cu_context fn' ao ==>
       ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
            MEM a (fn_insts fn) /\
            m2v_ctx_guard
              (\nm. {k | ~rma_is_readonly (readonly_mem_analyze unit.cu_context) nm k})
              unit.cu_context fn ao) /\
    m2v_store_line_pre_walk unit.cu_context ==>
    m2v_store_line_pre_walk unit'.cu_context
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_simplify_cfg_pre_walk_functions >> strip_tac >>
  drule_all m2v_scfg_invoke_has_ret_buf_eq >> strip_tac >>
  drule_all o2_simplify_cfg_stage_call_arity_origins >> strip_tac >>
  qabbrev_tac `ctx0 = unit.cu_context` >> qabbrev_tac `ctx1 = unit'.cu_context` >>
  `!f. MEM f ctx0.ctx_functions ==>
       wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
       scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
       EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\ no_dret f /\
       (simplify_cfg_fn f).fn_name = f.fn_name` by
    (gen_tac >> strip_tac >>
     `o1_fn_shape_at ShapeO2 ctx0 f` by fs[o1_ctx_shape_at_def,EVERY_MEM] >>
     `fn_defs_reach_uses f` by fs[Abbr `ctx0`,unit_defs_reach_uses_def,EVERY_MEM] >>
     `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` by
       (fs[Abbr `ctx0`,o1_source_unit_ok_at_def,EVERY_MEM] >> rpt strip_tac >>
        qpat_x_assum `!fn. MEM fn unit.cu_context.ctx_functions ==> !inst. MEM inst (fn_insts fn) ==> raw_opcode_ok _ \/ _`
          (qspec_then `f` mp_tac) >> simp[] >>
        qexists_tac `i` >> simp[raw_opcode_ok_def]) >>
     `scfg_jnz_condition_ok f` by
       (irule simplifyCfgWfssaTheory.o2_label_positions_ok_jnz_condition_ok >>
        fs[o1_fn_shape_at_def,fn_shape_ok_at_def,inst_shape_ok_at_def,EVERY_MEM] >> metis_tac[]) >>
     fs[o1_fn_shape_at_def] >>
     metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata,fn_identity_metadata_eq_def]) >>
  `!f. MEM f ctx0.ctx_functions ==> lookup_function f.fn_name ctx0.ctx_functions = SOME f` by
    (rpt strip_tac >> irule functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self >>
     fs[o1_ctx_shape_at_def]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[walk_input_invariant_def,unit_labels_wf_namespace] >>
  qabbrev_tac `params = \nm. FILTER (\i. is_param_opcode i.inst_opcode)
    (fn_entry_insts (THE (lookup_function nm ctx0.ctx_functions)))` >>
  mp_tac (BETA_RULE (Q.INST [`scope` |-> `K T`,`params` |-> `params`,
      `unit` |-> `unit`,`out` |-> `unit'`,`s` |-> `supply`,`s'` |-> `supply'`]
      run_pre_walk_simplify_cfg_scoped_entry_params)) >> simp[] >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[EVERY_MEM,Abbr `params`] >>
      rpt strip_tac >> fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM]) >>
  strip_tac >>
  `!f. MEM f ctx0.ctx_functions ==> fn_user_param_insts (simplify_cfg_fn f) = fn_user_param_insts f` by
    (rpt strip_tac >> fs[EVERY_MEM,Abbr `ctx1`,Abbr `ctx0`] >>
     `MEM (simplify_cfg_fn f) (MAP simplify_cfg_fn unit.cu_context.ctx_functions)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     `(simplify_cfg_fn f).fn_name = f.fn_name` by fs[] >>
     `FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts (simplify_cfg_fn f)) =
       FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts f)` by
       (qpat_assum `!f. MEM f (MAP simplify_cfg_fn _) ==> wf_function f /\ _`
          (qspec_then `simplify_cfg_fn f` mp_tac) >> simp[Abbr `params`]) >>
     `(\i. i.inst_opcode = PARAM /\ is_param_opcode i.inst_opcode) =
       (\i. i.inst_opcode = PARAM)` by (simp[FUN_EQ_THM,is_param_opcode_iff] >> metis_tac[]) >>
     qpat_x_assum `FILTER _ (fn_entry_insts (simplify_cfg_fn f)) = _`
       (mp_tac o AP_TERM ``FILTER (\i. i.inst_opcode = PARAM)``) >>
     asm_simp_tac bool_ss [fn_user_param_insts_def,rich_listTheory.FILTER_FILTER]) >>
  `!f i. MEM f ctx0.ctx_functions /\ MEM i (fn_insts (simplify_cfg_fn f)) /\
         i.inst_opcode = INVOKE ==> MEM i (fn_insts f)` by
    (rpt strip_tac >>
     `MEM (simplify_cfg_fn f) ctx1.ctx_functions` by (simp[MEM_MAP] >> metis_tac[]) >>
     fs[EVERY_MEM] >> metis_tac[optionTheory.SOME_11]) >>
  `!g a. fn_user_param_insts g <> [] /\ a = HD (fn_user_param_insts g) ==>
      MEM a (fn_insts g) /\ a.inst_opcode = PARAM` by
    (rpt strip_tac >> `MEM a (fn_user_param_insts g)` by (Cases_on `fn_user_param_insts g` >> fs[]) >>
     fs[fn_user_param_insts_def,MEM_FILTER,fn_entry_insts_def,entry_block_def,AllCaseEqs()] >>
     Cases_on `g.fn_blocks` >> gvs[fn_insts_def,fn_insts_blocks_def]) >>
  qabbrev_tac `Cut = \i. ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]` >>
  `!f g. MEM f ctx0.ctx_functions /\ g = simplify_cfg_fn f ==>
     (!a. MEM a (fn_insts g) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) ==> MEM a (fn_insts f)) /\
     (!ao v. m2v_addr_member 0 g ao v ==> m2v_addr_member 0 f ao v) /\
     !a ao bb j path. MEM a (fn_insts g) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) /\
       a.inst_outputs = [ao] /\ MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
       Cut (EL j bb.bb_instructions) /\ is_fn_path g path /\ path <> [] /\
       fn_entry_label g = SOME (HD path) /\ LAST path = bb.bb_label ==>
       ?bb0 j0 path0. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
         (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
         (m2v_ctx_read ctx1 g ao (EL j bb.bb_instructions) ==> m2v_ctx_read ctx0 f ao (EL j0 bb0.bb_instructions)) /\
         is_fn_path f path0 /\ path0 <> [] /\ fn_entry_label f = SOME (HD path0) /\ LAST path0 = bb0.bb_label /\
         ((?q. fn_path_inst_before g path j q a) ==> ?q. fn_path_inst_before f path0 j0 q a) /\
         ((?q w. fn_path_inst_before f path0 j0 q w /\ m2v_ctx_write ctx0 f ao w) \/
          m2v_add_witness 0 f ao path0 (SOME j0) ==>
          (?q w. fn_path_inst_before g path j q w /\ m2v_ctx_write ctx1 g ao w) \/
          m2v_add_witness 0 g ao path (SOME j))` suffices_by
    (strip_tac >>
     fs[m2v_store_line_pre_walk_def,m2v_store_line_pre_walk_at_def] >>
     simp[EVERY_MAP,EVERY_MEM] >> conj_tac
     >- (gen_tac >> strip_tac >> rename1 `MEM f ctx0.ctx_functions` >>
         simp[m2v_store_line_ctx_def] >> rpt gen_tac >> strip_tac >>
         `m2v_store_line_ctx (\nm. {k | ~rma_is_readonly (readonly_mem_analyze ctx0) nm k}) ctx0 f` by fs[EVERY_MEM] >>
         `MEM a (fn_insts f) /\ m2v_ctx_guard (\nm. {k | ~rma_is_readonly (readonly_mem_analyze ctx0) nm k}) ctx0 f ao` by
           (`MEM (simplify_cfg_fn f) (MAP simplify_cfg_fn ctx0.ctx_functions)` by (simp[MEM_MAP] >> qexists_tac `f` >> simp[]) >>
            qpat_assum `!fn' a ao. _ ==> ?fn. _`
              (qspecl_then [`simplify_cfg_fn f`,`a`,`ao`] mp_tac) >>
            impl_tac >- simp[] >> strip_tac >> rename1 `old.fn_name = (simplify_cfg_fn f).fn_name` >>
            `lookup_function old.fn_name ctx0.ctx_functions = SOME old` by simp[] >>
            `lookup_function f.fn_name ctx0.ctx_functions = SOME f` by simp[] >>
            `old.fn_name = f.fn_name` by fs[] >>
            `old = f` by (qpat_assum `lookup_function old.fn_name _ = SOME old` mp_tac >>
              qpat_assum `old.fn_name = f.fn_name` (fn th => REWRITE_TAC[th]) >>
              qpat_assum `lookup_function f.fn_name _ = SOME f` (fn th => REWRITE_TAC[th]) >> simp[]) >>
            gvs[]) >>
         rpt gen_tac >> strip_tac >>
         `Cut (EL j bb.bb_instructions)` by fs[Abbr `Cut`,m2v_ctx_read_def] >>
         qpat_assum `!f. MEM f ctx0.ctx_functions ==> (!a. _) /\ _` drule >> strip_tac >>
         first_x_assum (qspecl_then [`a`,`ao`,`bb`,`j`,`path`] mp_tac) >>
         impl_tac >- simp[] >> strip_tac >>
         fs[m2v_store_line_ctx_def] >> metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `MEM fn (MAP simplify_cfg_fn _)` (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
     rename1 `fn = simplify_cfg_fn f` >>
     qpat_x_assum `MEM g (MAP simplify_cfg_fn _)` (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
     rename1 `g = simplify_cfg_fn h` >>
     `MEM a (fn_insts f) /\ m2v_addr_member 0 f ao v /\ MEM i (fn_insts f)` by
       (qpat_assum `!f. MEM f ctx0.ctx_functions ==> (!a. _) /\ _` (qspec_then `f` mp_tac) >>
        impl_tac >- simp[] >> strip_tac >> fs[]) >>
     `?p. fn_user_param_insts h <> [] /\ (HD (fn_user_param_insts h)).inst_outputs = [p] /\
              m2v_callee_ret_line ctx0 h p /\ m2v_ret_buf_uses ctx0 h p` by
       (qpat_assum `!fn a ao i v g. _ ==> ?p. _` (qspecl_then [`f`,`a`,`ao`,`i`,`v`,`h`] mp_tac) >>
        impl_tac >- fs[] >> simp[]) >>
     qexists_tac `p` >> fs[] >> conj_tac
     >- (simp[m2v_callee_ret_line_def] >> rpt gen_tac >> strip_tac >>
         `Cut (EL j bb.bb_instructions)` by fs[Abbr `Cut`] >>
         qabbrev_tac `a0 = HD (fn_user_param_insts (simplify_cfg_fn h))` >>
         `MEM a0 (fn_insts (simplify_cfg_fn h)) /\ a0.inst_opcode = PARAM /\ a0.inst_outputs = [p]` by
           (fs[Abbr `a0`] >> metis_tac[]) >>
         qpat_assum `MEM h ctx0.ctx_functions` (fn mem =>
           qpat_assum `!f. MEM f ctx0.ctx_functions ==> (!a. _) /\ _`
             (fn th => strip_assume_tac (MATCH_MP (Q.SPEC `h` th) mem))) >>
         first_x_assum (qspecl_then [`a0`,`p`,`bb`,`j`,`path`] mp_tac) >>
         impl_tac >- simp[] >> strip_tac >> fs[m2v_callee_ret_line_def] >> metis_tac[]) >>
     metis_tac[m2v_ret_buf_uses_simplify_cfg]) >>
  rpt gen_tac >> strip_tac >>
     qpat_assum `!f. MEM f ctx0.ctx_functions ==> wf_function f /\ _` drule >> strip_tac >>
     mp_tac (Q.INST [`P` |-> `\i. MEM i.inst_opcode [ALLOCA; PARAM; ASSIGN; ADD; SUB] \/
          mem_write_ops i <> NONE \/ i.inst_opcode = INVOKE`,
        `Q` |-> `\i. i.inst_opcode = ALLOCA \/ i.inst_opcode = PARAM`,`C` |-> `Cut`]
        m2v_scfg_iter_observations) >>
     impl_tac >- (simp[Abbr `Cut`] >> conj_tac
       >- (gen_tac >> Cases_on `mem_write_ops i = NONE` >> simp[is_terminator_def] >>
           rpt strip_tac >> gvs[is_terminator_def] >> metis_tac[m2v_scfg_protected_noncontrol])
       >> rpt strip_tac >> gvs[]) >>
     CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >> rpt conj_tac >- metis_tac[] >- metis_tac[] >>
     rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
     qpat_x_assum `!path bb j. is_fn_path g path /\ _ ==> _`
       (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >> strip_tac >>
     qexistsl [`bb0`,`j0`,`path0`] >> simp[] >> rpt conj_tac
     >- (simp[m2v_ctx_read_def] >> strip_tac >>
         fs[is_terminator_def] >> metis_tac[dretDesugarDefsTheory.no_dret_def,o1ContractMakeSsaPtrOkTheory.mssa_mem_fn_insts,EL_MEM])
     >- metis_tac[] >>
     strip_tac >- (
       `fn_inst_ids_distinct f` by fs[wf_function_def] >>
       `!i q. MEM i.inst_opcode [a.inst_opcode; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path0 j0 q i ==> MEM i (fn_insts (simplify_cfg_fn f))` by
         (rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
          qpat_assum `!i. (mem_write_ops i = NONE ==> _) /\ _ ==> _`
            (qspec_then `i` mp_tac) >> impl_tac
          >- (conj_tac >- (fs[] >> rpt strip_tac >> gvs[]) >> qexists_tac `q'` >> simp[]) >>
          strip_tac >> rename1 `fn_path_inst_before (simplify_cfg_fn f) path j q1 i` >>
          irule m2v_path_inst_member >> qexistsl [`j`,`q1`,`path`] >> simp[]) >>
       `MEM a (fn_insts f)` by metis_tac[] >>
       mp_tac (Q.INST [`path` |-> `path0`,`j` |-> `j0`,`k` |-> `0`,
          `g` |-> `simplify_cfg_fn f`] m2v_scfg_write_from_prefix) >> simp[] >> strip_tac >>
       qpat_x_assum `(_ /\ _) ==> !v. m2v_write_member _ _ _ v ==> _` mp_tac >>
       impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >> strip_tac >>
       `MEM w (fn_insts f)` by (irule m2v_path_inst_member >> qexistsl [`j0`,`q`,`path0`] >> simp[]) >>
       `w.inst_opcode <> PHI` by fs[EVERY_MEM] >>
       `!v. m2v_write_member 0 f ao v /\ MEM (Var v) w.inst_operands ==>
            m2v_write_member 0 (simplify_cfg_fn f) ao v` by
         (rpt strip_tac >> qpat_assum `!v. m2v_write_member 0 f ao v ==> _` (qspec_then `v` mp_tac) >>
          impl_tac >- simp[] >> disch_then (qspecl_then [`w`,`q`] mp_tac) >> simp[]) >>
       qpat_assum `!i. (mem_write_ops i = NONE ==> _) /\ _ ==> _` (qspec_then `w` mp_tac) >>
       impl_tac >- (conj_tac >- (strip_tac >> fs[m2v_ctx_write_def]) >> qexists_tac `q` >> simp[]) >>
       strip_tac >> rename1 `fn_path_inst_before (simplify_cfg_fn f) path j pos w` >>
       DISJ1_TAC >> qexistsl [`pos`,`w`] >> simp[m2v_ctx_write_def] >>
       (qpat_x_assum `m2v_ctx_write ctx0 f ao w` (strip_assume_tac o REWRITE_RULE [m2v_ctx_write_def])
        >- (rename1 `ops.iao_ofst = Var v` >> DISJ1_TAC >> qexistsl [`ops`,`v`] >> simp[] >>
            qpat_assum `mem_write_ops w = SOME ops` (mp_tac o MATCH_MP m2v_write_offset_operand) >>
            qpat_assum `ops.iao_ofst = Var v` (fn th => REWRITE_TAC[th]) >> simp[])
        >> DISJ2_TAC >> simp[] >> rename1 `EL 1 w.inst_operands = Var v` >>
        qpat_assum `1 < LENGTH w.inst_operands` (mp_tac o MATCH_MP EL_MEM) >>
        qpat_assum `EL 1 w.inst_operands = Var v` (fn th => REWRITE_TAC[th]) >> simp[])) >>
     metis_tac[]
QED

Triviality m2v_addr_member_guard_use:
  ricfWordKindTrial$comparison_guard_uses (fn_insts fn) G /\
  b IN G /\ m2v_addr_member 0 fn b v /\
  MEM j (fn_insts fn) /\ MEM (Var v) j.inst_operands ==>
  j.inst_opcode = ISZERO \/ j.inst_opcode = OR \/
  j.inst_opcode = AND \/ j.inst_opcode = ASSERT
Proof
  rpt strip_tac >>
  `!x. m2v_addr_member 0 fn b x ==> x IN G` by
    (ho_match_mp_tac o2M2vStoreLineScratchTheory.m2v_addr_member_ind >>
     fs[ricfWordKindTrialTheory.comparison_guard_uses_def] >>
     metis_tac[listTheory.MEM]) >>
  metis_tac[ricfWordKindTrialTheory.comparison_guard_uses_def]
QED

Theorem m2v_lowered_mcopy_destination_derived:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art fn a ao i d rest.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    MEM fn unit.cu_context.ctx_functions /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    MEM i (fn_insts fn) /\ i.inst_opcode = MCOPY /\
    i.inst_operands = Var d :: rest /\ m2v_addr_member 0 fn ao d ==>
    d IN pointer_derived_vars fn {ao}
Proof
  rpt strip_tac >>
  qabbrev_tac `P = \nm. set (ctx_ptr_param_list unit.cu_context nm)` >>
  `fn_ptr_ok P fn` by
    (simp[Abbr`P`] >> metis_tac[o2WalkFirstPathScratchTheory.o2_lowered_fn_ptr_ok]) >>
  `no_ptr_eq P fn` by
    (simp[Abbr`P`] >> metis_tac[o2WalkFirstPathScratchTheory.o2_lowered_no_ptr_eq]) >>
  `m2v_ptr_compare_confined P fn` by
    (simp[Abbr`P`] >>
     metis_tac[REWRITE_RULE [listTheory.EVERY_MEM] m2v_ptr_compare_confined_lowering]) >>
  `!j. MEM j (fn_insts fn) ==> j.inst_opcode <> PHI` by
    metis_tac[REWRITE_RULE [listTheory.EVERY_MEM] o2WalkFirstPathScratchTheory.o2_lowered_src_code] >>
  `ao IN alloca_roots fn` by
    (simp[pointerConfinedDefsTheory.alloca_roots_def] >>
     qexists_tac `a` >> simp[venomInstTheory.inst_output_def]) >>
  `ao IN ptr_roots P fn` by simp[ptrDisciplineTheory.ptr_roots_def] >>
  `pointer_derived_vars fn {ao} SUBSET fn_pv P fn` by
    (simp[ptrDisciplineTheory.fn_pv_def] >>
     irule lowerDloadPtrClosureTheory.pointer_derived_vars_mono >>
     simp[lowerDloadPtrStaticTheory.FINITE_ptr_roots]) >>
  `!j. is_sccp_foldable j.inst_opcode ==>
       j.inst_opcode <> SETFMP /\ j.inst_opcode <> INVOKE /\
       mem_write_ops j = NONE /\ mem_read_ops j = NONE` by
    (gen_tac >> Cases_on `j.inst_opcode` >>
     simp[sccpDefsTheory.is_sccp_foldable_def,
          memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def]) >>
  `!j u. MEM j (fn_insts fn) /\ is_sccp_foldable j.inst_opcode /\
         ~is_pointer_preserving_op j.inst_opcode /\
         MEM (Var u) j.inst_operands /\ u IN pointer_derived_vars fn {ao} ==>
       ?x y. (j.inst_opcode = LT \/ j.inst_opcode = GT) /\
             j.inst_operands = [Var x; Var y] /\ x IN fn_pv P fn /\ y IN fn_pv P fn` by
    (rpt strip_tac >>
     `u IN fn_pv P fn` by metis_tac[pred_setTheory.SUBSET_DEF] >>
     `j.inst_opcode <> SETFMP /\ j.inst_opcode <> INVOKE /\
      mem_write_ops j = NONE /\ mem_read_ops j = NONE` by
       (qpat_x_assum `!j. is_sccp_foldable _ ==> _` drule >> simp[]) >>
     `ptr_use_ok P (fn_pv P fn) j` by
       metis_tac[ptrDisciplineTheory.fn_ptr_ok_def] >>
     pop_assum mp_tac >> simp[ptrDisciplineTheory.ptr_use_ok_def] >>
     disch_then (qspec_then `u` mp_tac) >> simp[] >>
     metis_tac[o2PtrRowBaseTheory.no_ptr_eq_def]) >>
  `!j u v. MEM j (fn_insts fn) /\ is_pointer_preserving_op j.inst_opcode /\
           MEM (Var u) j.inst_operands /\ j.inst_outputs = [v] /\
           u IN pointer_derived_vars fn {ao} ==>
           v IN pointer_derived_vars fn {ao}` by
    (rpt strip_tac >> irule pointerClosureTheory.pointer_derived_vars_closed >>
     simp[] >> metis_tac[listTheory.MEM]) >>
  `!op. (op = ISZERO \/ op = OR \/ op = AND \/ op = ASSERT) ==>
         op <> ASSIGN /\ op <> MCOPY` by (rpt strip_tac >> gvs[]) >>
  `!v. m2v_addr_member 0 fn ao v ==>
       v IN pointer_derived_vars fn {ao} \/
       ?b. m2v_addr_member 0 fn b v /\
           !x j. m2v_addr_member 0 fn b x /\ MEM j (fn_insts fn) /\
                 MEM (Var x) j.inst_operands ==>
                 j.inst_opcode = ISZERO \/ j.inst_opcode = OR \/
                 j.inst_opcode = AND \/ j.inst_opcode = ASSERT` by
    (ho_match_mp_tac o2M2vStoreLineScratchTheory.m2v_addr_member_ind >>
     rpt conj_tac
     >- (disj1_tac >>
         mp_tac (Q.INST [`roots` |-> `{ao}`, `fn` |-> `fn`]
           pointerClosureTheory.pointer_derived_vars_roots) >>
         simp[pred_setTheory.SUBSET_DEF])
     >- (rpt strip_tac >>
         metis_tac[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
                   listTheory.MEM])
     >- metis_tac[]
     >> rpt strip_tac
     >- (rename1 `is_sccp_foldable j.inst_opcode` >>
         Cases_on `is_pointer_preserving_op j.inst_opcode` >- metis_tac[] >>
         rename1 `j.inst_outputs = [out]` >>
         qpat_x_assum `!j u. _ ==> ?x y. _`
           (qspecl_then [`j`,`v`] mp_tac) >>
         impl_tac >- simp[] >>
         disch_then (qx_choosel_then [`left`,`right`] (CONJUNCTS_THEN ASSUME_TAC)) >>
         disj2_tac >> qexists_tac `out` >>
         conj_tac >- simp[o2M2vStoreLineScratchTheory.m2v_addr_member_rules] >>
         qpat_x_assum `m2v_ptr_compare_confined P fn`
           (mp_tac o REWRITE_RULE [m2v_ptr_compare_confined_def]) >>
         disch_then (qspecl_then [`j`,`left`,`right`,`out`] mp_tac) >>
         simp[])
     >> disj2_tac >> qexists_tac `b` >> conj_tac >-
       (irule (cj 4 o2M2vStoreLineScratchTheory.m2v_addr_member_rules) >>
        metis_tac[]) >> first_assum ACCEPT_TAC) >>
  pop_assum (qspec_then `d` mp_tac) >> simp[] >>
  metis_tac[listTheory.MEM]
QED

Theorem extract_context_with_internals_package:
  extract_context_with_internals entry ips st = SOME (ctx,data) ==>
  ?eb fs. package_internal_blocks (internal_fn_descriptors ips) (all_blocks st) = SOME (eb,fs)
Proof
  simp[vyperCompilerTheory.extract_context_with_internals_def, loweringShapeDefsTheory.all_blocks_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem m2v_lowered_return_buffer_package:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art callee.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    MEM callee unit.cu_context.ctx_functions /\
    callee.fn_call_abi.ica_has_memory_return_buffer = SOME T ==>
    ?src tops vis mut nr rr name args dflts ret src_body dflts' src_body'
     exts ints fb cf ctors pcenv params pnr pkey put pview pctor pimm pbody pret.
      MEM (src,tops) mods /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret src_body) tops /\
      classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
      subst_consts_fn_mods (consts_env_mods mods)
        (mut,nr,rr,name,args,dflts,ret,src_body) =
        (mut,nr,rr,name,args,dflts',ret,src_body') /\
      MEM (src,(mut,nr,rr,name,args,dflts',ret,src_body'))
        (if deploy then ints ++ ctors else ints) /\
      package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy
        (if deploy then imm_len_mods mods else 0)
        (src,(mut,nr,rr,name,args,dflts',ret,src_body')) =
      (callee.fn_name,pcenv,params,T,pnr,pkey,put,pview,pctor,pimm,pbody,pret)
Proof
  rpt strip_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)` >>
  qabbrev_tac `pool = if deploy then ints ++ ctors else ints` >>
  qabbrev_tac `pack =
    package_internal_fn_unit mods T (K global_nonreentrant_slot)
      deploy (if deploy then imm_len_mods mods else 0) :
      (num option # function_mutability # bool # bool # string #
       (string # type) list # expr list # type # stmt list) ->
      (string # compile_env # (string # bool) list # bool # bool # num # bool #
       bool # bool # num # stmt list # type option)` >>
  qsuff_tac `?sources raw entry st data.
      extract_context_with_internals entry
        (MAP (set_internal_package_target rp.rpol_target o pack) sources) st =
        SOME (raw,data) /\ raw.ctx_functions = unit.cu_context.ctx_functions /\
      ALL_DISTINCT (ctx_fn_names raw) /\ callee.fn_name <> entry /\
      (!src f. MEM (src,f) sources ==> MEM (src,f) pool)`
  >- (strip_tac >>
      `MEM callee raw.ctx_functions` by metis_tac[] >>
      `lookup_function callee.fn_name raw.ctx_functions = SOME callee` by
        simp[o1ScheduleDecompHelpersTheory.lookup_function_member_iff, GSYM venomInstTheory.ctx_fn_names_def] >>
      qabbrev_tac `ips = MAP (set_internal_package_target rp.rpol_target o pack) sources` >>
      `MEM callee.fn_name (MAP FST (internal_fn_descriptors ips))` by
        (drule bodyFullShadowInternalCodeTheory.extract_context_internal_names >> strip_tac >>
         `MEM callee.fn_name (MAP (\f. f.fn_name) raw.ctx_functions)` by
           metis_tac[listTheory.MEM_MAP] >>
         qpat_assum `MAP _ raw.ctx_functions = _` (fn names =>
           qpat_x_assum `MEM callee.fn_name (MAP _ raw.ctx_functions)`
             (mp_tac o REWRITE_RULE [names])) >>
         simp[]) >>
      `?buf returns_count. MEM (callee.fn_name,buf,returns_count) (internal_fn_descriptors ips)` by
        (fs[listTheory.MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]) >>
      drule_all intCallLookupTheory.packaged_ordered_internal_lookup >> strip_tac >>
      `buf = T` by
        (qpat_x_assum `lookup_function _ _ = SOME (mk_internal_function _ _ _ _)` mp_tac >>
         simp[] >>
         disch_then (mp_tac o AP_TERM ``\f. f.fn_call_abi.ica_has_memory_return_buffer``) >>
         simp[vyperCompilerTheory.mk_internal_function_metadata]) >>
      qpat_x_assum `MEM (callee.fn_name,buf,_) (internal_fn_descriptors ips)` mp_tac >>
      simp_tac bool_ss [Abbr `ips`, GSYM listTheory.MAP_MAP_o,
        compileVyperTheory.internal_fn_descriptors_set_internal_package_target] >>
      simp_tac bool_ss [bodyFullShadowInternalCodeTheory.internal_fn_descriptors_map,
        listTheory.MAP_MAP_o, listTheory.MEM_MAP, combinTheory.o_THM] >>
      disch_then (qx_choose_then `row` strip_assume_tac) >>
      Cases_on `row` >> rename1 `MEM (src,f) sources` >>
      `MEM (src,f) pool` by metis_tac[] >>
      `MEM (src,f) ints \/ deploy /\ MEM (src,f) ctors` by
        (Cases_on `deploy` >> fs[Abbr `pool`]) >>
      mp_tac (Q.INST [`mode` |-> `deploy`, `mods` |-> `mods`, `exps` |-> `exps`,
        `layouts` |-> `layouts`, `addr` |-> `addr`, `art` |-> `art`,
        `exts` |-> `exts`, `ints` |-> `ints`, `fb` |-> `fb`, `cf` |-> `cf`,
        `ctors` |-> `ctors`, `src` |-> `src`, `f` |-> `f`]
        (INST_TYPE [alpha |-> ``:address``]
          packagedInternalLivenessTheory.classified_pool_origin)) >>
      simp[] >> strip_tac >>
      qabbrev_tac `p = pack (src,f)` >> PairCases_on `p` >> fs[] >>
      qpat_x_assum `f = subst_consts_fn_mods _ _` SUBST_ALL_TAC >>
      fs[constSubstModsTheory.subst_consts_fn_mods_def] >>
      gvs[markerTheory.Abbrev_def] >>
      metis_tac[alistTheory.ALOOKUP_MEM]) >>
  qsuff_tac `!entry (ips:(string # compile_env # (string # bool) list # bool #
                           bool # num # bool # bool # bool # num # stmt list # type option) list)
               st raw data.
      extract_context_with_internals entry ips st = SOME (raw,data) /\
      ALL_DISTINCT (ctx_fn_names raw) /\ MEM callee raw.ctx_functions ==>
      callee.fn_name <> entry`
  >- (strip_tac >> Cases_on `deploy` >> fs[Abbr `pool`, Abbr `pack`]
      >- (Cases_on `cf`
          >- (drule_all linkedEmptyDeployCodeTheory.lower_vyper_deploy_unit_no_ctor_shape_mods >>
              strip_tac >>
              gvs[linkedEmptyDeployCodeTheory.empty_deploy_reservation_preserves_functions,
                 venomInstTheory.mk_venom_context_def,
                 venomInstTheory.mk_raw_function_metadata, venomInstTheory.default_internal_call_abi_def]) >>
          rename1 `classify_functions_unit mods exps = (exts,ints,fb,SOME constructor,ctors)` >>
          drule_all (SIMP_RULE bool_ss [] (Q.INST [`ips` |->
            `MAP (set_internal_package_target rp.rpol_target o
              package_internal_fn_unit mods T (K global_nonreentrant_slot) T
                (imm_len_mods mods))
              (order_internals_unit (deploy_internal_order_unit (SOME constructor)
                (ints ++ ctors)) (ints ++ ctors))`]
            bodyFullShadowInternalRunTheory.deploy_unit_ordered_run)) >> strip_tac >>
          imp_res_tac vyperCompilerTheory.lowering_context_ok_integrity >> fs[venomWfTheory.ctx_distinct_fn_names_def] >>
          qexistsl_tac [`order_internals_unit (deploy_internal_order_unit (SOME constructor)
                           (ints ++ ctors)) (ints ++ ctors)`,
                       `raw`,`"__deploy"`,`final`,`data`] >>
          fs[bodyFullShadowInternalRunTheory.order_internals_unit_mem, venomInstTheory.ctx_fn_names_def] >>
          metis_tac[]) >>
      drule_all (SIMP_RULE bool_ss [] (Q.INST [`ips` |->
        `MAP (set_internal_package_target rp.rpol_target o
          package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0)
          (order_internals_unit (runtime_internal_order_unit
            (exported_runtime_fns mods exps) (main_module mods) ints) ints)`]
        bodyFullShadowInternalRunTheory.runtime_unit_ordered_run)) >> strip_tac >>
      imp_res_tac vyperCompilerTheory.lowering_context_ok_integrity >> fs[venomWfTheory.ctx_distinct_fn_names_def] >>
      qexistsl_tac [`order_internals_unit (runtime_internal_order_unit
                       (exported_runtime_fns mods exps) (main_module mods) ints) ints`,
                   `unit.cu_context`,`"__entry"`,`final`,`data`] >>
      simp[bodyFullShadowInternalRunTheory.order_internals_unit_mem] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `lookup_function entry raw.ctx_functions = SOME callee` by
    metis_tac[o1ScheduleDecompHelpersTheory.lookup_function_member_iff, venomInstTheory.ctx_fn_names_def] >>
  drule extract_context_with_internals_package >> strip_tac >>
  drule_all entryRawFunctionTheory.extracted_entry_raw_function >>
  disch_then SUBST_ALL_TAC >>
  gvs[venomInstTheory.mk_raw_function_metadata, venomInstTheory.default_internal_call_abi_def]
QED

(* m2v_no_ret_buf_copy across SimplifyCFG. *)
Theorem m2v_no_ret_buf_copy_simplify_cfg:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    EVERY param_layout_ok unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions ==>
    EVERY (m2v_no_ret_buf_copy unit'.cu_context) unit'.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Q = \f. ?old. MEM old unit.cu_context.ctx_functions /\
    old.fn_name = f.fn_name /\ old.fn_call_abi = f.fn_call_abi /\
    (!i. MEM i (fn_insts f) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts old))` >>
  mp_tac (Q.SPECL [`Q`,`rp`,`unit`,`supply`,`unit'`,`supply'`]
    o2_simplify_cfg_walk_input_with) >> asm_rewrite_tac[] >>
  impl_tac
  >- (simp[Abbr `Q`] >> conj_tac
      >- (rpt strip_tac >> qexists_tac `old` >>
          `fn_identity_metadata_eq (simplify_cfg_fn f) f` by
            metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata] >>
          fs[fn_identity_metadata_eq_def,SUBSET_DEF,MEM_FILTER] >>
          metis_tac[])
      >> simp[EVERY_MEM] >> gen_tac >> strip_tac >> qexists_tac `f` >> simp[]) >>
  strip_tac >>
  qpat_x_assum `unit'.cu_context.ctx_functions = MAP simplify_cfg_fn _` kall_tac >>
  `!i. icf_invoke_has_ret_buf (icf_fn_meta_of unit'.cu_context) unit'.cu_context.ctx_functions i =
       icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context) unit.cu_context.ctx_functions i` by
    (drule_all m2v_scfg_invoke_has_ret_buf_eq >> simp[]) >>
  qpat_x_assum `EVERY Q unit'.cu_context.ctx_functions` mp_tac >>
  simp[Abbr `Q`,EVERY_MEM] >> strip_tac >>
  simp[EVERY_MEM,m2v_no_ret_buf_copy_def] >> rpt strip_tac >>
  rename1 `MEM f unit'.cu_context.ctx_functions` >>
  qpat_x_assum `!f. MEM f unit'.cu_context.ctx_functions ==> ?old. _`
    (qspec_then `f` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  `MEM a (fn_insts old) /\ MEM i (fn_insts old) /\ MEM c (fn_insts old)` by
    (rpt conj_tac >> first_x_assum irule >> simp[is_terminator_def]) >>
  `!k ao v. m2v_addr_member k f ao v ==> m2v_addr_member k old ao v` by
    (mp_tac (Q.INST [`f` |-> `old`,`g` |-> `f`] m2v_scfg_addr_origin) >>
     impl_tac >- (rpt strip_tac >> Cases_on `is_terminator j.inst_opcode`
       >- (qexists_tac `a` >> simp[]) >>
       qexists_tac `j` >> simp[]) >> simp[]) >>
  `m2v_addr_member 0 old ao v /\ m2v_addr_member 0 old ao d` by
    (qpat_x_assum `!k ao v. m2v_addr_member k f ao v ==> _`
       (fn th => mp_tac (Q.SPECL [`0`,`ao`,`v`] th) >>
                 mp_tac (Q.SPECL [`0`,`ao`,`d`] th)) >> simp[]) >>
  `m2v_no_ret_buf_copy unit.cu_context old` by fs[EVERY_MEM] >>
  qpat_x_assum `m2v_no_ret_buf_copy unit.cu_context old`
    (mp_tac o Q.SPECL [`a`,`ao`,`i`,`v`,`c`,`d`,`rest`] o
      REWRITE_RULE [m2v_no_ret_buf_copy_def]) >> simp[]
QED

Theorem m2v_readonly_param_root[local]:
  fn_inst_wf f /\ ricf_param_order_ok f /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_user_param_insts f))) /\
  MEM (k,root) (param_root_idx_list pl f) /\
  k < LENGTH (collect_param_info meta f).fpi_invoke_params /\
  pv_closure f [root] = SOME vars /\ MEM v vars ==>
  k IN root_param_indices_op (fn_var_defs f)
    (collect_param_info meta f).fpi_invoke_param_index
    (LENGTH (collect_param_info meta f).fpi_invoke_params) {} (Var v)
Proof
  simp[inline_param_idx_roots] >> strip_tac >>
  qpat_x_assum `ricf_param_order_ok f` (mp_tac o REWRITE_RULE [ricf_param_order_ok_def]) >>
  disch_then drule_all >> strip_tac >> gvs[inst_output_def] >>
  simp[root_param_indices_op_def] >>
  irule pv_closure_param_root_index >> simp[] >>
  qexistsl_tac [`vars`, `EL (w2n idx)
    (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts f)))`, `i`] >>
  simp[inst_output_def, collect_param_info_index]
QED

Theorem m2v_readonly_write_step[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
  EVERY (\f. fn_hidden_fmp_param f = NONE) C.ctx_functions /\
  MEM f C.ctx_functions /\ fn_inst_wf f /\ ricf_param_order_ok f /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_user_param_insts f))) /\
  (!nm j. rma_is_readonly (readonly_mem_analyze C) nm j ==> ~MEM j (wl nm)) /\
  rma_is_readonly (readonly_mem_analyze C) f.fn_name k ==>
  ~MEM k (write_reach_params pl wl f)
Proof
  strip_tac >>
  qabbrev_tac `info = collect_param_info (icf_fn_meta_of C) f` >>
  qabbrev_tac `tab = readonly_mem_analyze C` >>
  qabbrev_tac `marks = rma_analyze_fn C.ctx_functions tab (fn_var_defs f) info f` >>
  `k < LENGTH marks /\ EL k marks` by
    (mp_tac (Q.SPECL [`icf_fn_meta_of C`, `C`, `f`, `k`] rma_analyze_fn_equation) >>
     fs[GSYM readonly_mem_analyze_def, Abbr `tab`, Abbr `marks`, Abbr `info`,
        rma_is_readonly_iff] >> strip_tac >> gvs[]) >>
  `k < LENGTH info.fpi_invoke_params` by
    metis_tac[Abbr `marks`, rma_analyze_fn_readonly] >>
  simp[write_reach_params_def, MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> rename1 `MEM (k,root) (param_root_idx_list pl f)` >>
  CCONTR_TAC >> fs[] >>
  qspecl_then [`f`, `[root]`] strip_assume_tac o2_pv_closure_total >> gvs[] >>
  rename1 `pv_closure f [root] = SOME vars` >>
  `!v. MEM v vars ==> k IN root_param_indices_op (fn_var_defs f)
      info.fpi_invoke_param_index (LENGTH info.fpi_invoke_params) {} (Var v)` by
    metis_tac[Abbr `info`, m2v_readonly_param_root] >>
  fs[EXISTS_MEM, unitLabelMapIdentityTheory.fn_insts_MEM] >>
  rename1 `MEM i bb.bb_instructions`
  >- (Cases_on `mem_write_ops i` >> gvs[] >>
      rename1 `mem_write_ops i = SOME ops` >>
      Cases_on `ops.iao_ofst` >> gvs[] >>
      `i.inst_opcode <> INVOKE` by (CCONTR_TAC >> fs[memLocDefsTheory.mem_write_ops_def]) >>
      metis_tac[Abbr `marks`, rma_analyze_fn_no_write]) >>
  Cases_on `decode_invoke i` >> gvs[] >>
  rename1 `decode_invoke i = SOME target` >> PairCases_on `target` >>
  fs[EXISTS_MEM, indexedListsTheory.MEM_MAPi] >>
  rename1 `j < LENGTH args` >> Cases_on `EL j args` >> gvs[] >>
  rename1 `decode_invoke i = SOME (nm,args)` >>
  `i.inst_operands = Label nm :: args` by
    fs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()] >>
  `!h. icf_invoke_layout C.ctx_functions i = SOME (nm,h) ==> h <> SOME (SUC j)` by
    metis_tac[readonlyInvokeCopyFwdExecutionWriteClassificationTheory.icf_invoke_layout_no_hidden] >>
  metis_tac[Abbr `marks`, Abbr `tab`, rma_analyze_fn_readonly_call]
QED

Theorem m2v_readonly_write_rounds[local]:
  !n nm k.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    EVERY (\f. fn_hidden_fmp_param f = NONE) C.ctx_functions /\
    EVERY (\f. fn_inst_wf f /\ ricf_param_order_ok f) C.ctx_functions /\
    EVERY (\f. ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_user_param_insts f))))
      C.ctx_functions /\
    rma_is_readonly (readonly_mem_analyze C) nm k ==>
    ~MEM k (case ALOOKUP (FUNPOW (write_params_step pm C) n []) nm of
              NONE => [] | SOME ws => ws)
Proof
  Induct >- simp[ALOOKUP_def] >>
  rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC[arithmeticTheory.FUNPOW_SUC] >>
  ONCE_REWRITE_TAC[o2_write_step_lookup] >>
  Cases_on `lookup_function nm C.ctx_functions` >> simp[] >>
  rename1 `lookup_function nm C.ctx_functions = SOME f` >>
  `f.fn_name = nm /\ MEM f C.ctx_functions` by
    metis_tac[vyperCompilerTheory.lookup_function_result_name, venomInstTheory.lookup_function_MEM] >>
  irule m2v_readonly_write_step >> fs[EVERY_MEM] >> metis_tac[]
QED

(* At SimplifyCFG's output a position marked readonly is outside the lowered
   write set.  The set is the lowered_w quotation of o2WalkFirstPathScratch. *)
Theorem o2_scfg_readonly_outside_lowered_w:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    exports_ok layouts addr mods exps /\
    (!fn. MEM fn unit.cu_context.ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
           k NOTIN
             (\nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
                         (functionInlinerContract$reachable_ctx unit.cu_context
                            with ctx_functions updated_by MAP reachable_fn) nm) INTER
                   (\nm. set (ctx_ptr_param_list unit.cu_context nm)) nm) nm
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule_all o2_scfg_param_order_ok >> strip_tac >>
  drule_all o2_scfg_user_param_outputs_distinct >> strip_tac >>
  `ctx_wf u1.cu_context` by
    (irule run_pipeline_stages_ctx_wf >>
     qexistsl_tac [`rp`, `init_ir_supply unit`, `s1`,
                   `[PS_MapFunctions [CFP_Simple VP_SimplifyCFG]]`, `unit`] >>
     fs[run_pipeline_stages_def, walk_input_invariant_def]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) u1.cu_context.ctx_functions)` by
    fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  `EVERY (\f. EVERY (\i. i.inst_opcode <> FMP_PARAM) (fn_insts f))
     u1.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST [`op_ok` |-> `\op. op <> FMP_PARAM`,
      `s` |-> `init_ir_supply unit`, `out` |-> `u1`, `s'` |-> `s1`]
       o2_simplify_cfg_stage_opcode_every)) >> simp[] >>
     fs[o1_source_unit_ok_at_def, raw_opcode_ok_def, EVERY_MEM] >>
     `SETFMP <> FMP_PARAM` by simp[] >> metis_tac[]) >>
  `EVERY (\f. fn_hidden_fmp_param f = NONE) u1.cu_context.ctx_functions` by
    (fs[EVERY_MEM, fn_hidden_fmp_param_def, fn_entry_insts_def,
        mem2varBlockSimHelpersTheory.FIND_NONE_EVERY] >>
     qx_gen_tac `f` >> strip_tac >>
     first_x_assum drule >> Cases_on `f.fn_blocks` >>
     simp[entry_block_def, fn_insts_def, fn_insts_blocks_def, EVERY_MEM]) >>
  rpt strip_tac >> BETA_TAC >>
  drule_all o2_scfg_write_set_grows >>
  disch_then (qspecl_then [`ctx_ptr_param_list unit.cu_context`, `nm`] assume_tac) >>
  `~MEM k (ctx_write_params_with (ctx_ptr_param_list unit.cu_context) u1.cu_context nm)` by
    (simp[ctx_write_params_with_def] >> irule m2v_readonly_write_rounds >> simp[]) >>
  gvs[SUBSET_DEF] >> metis_tac[]
QED

Theorem rma_canonical_lookup[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) functions) /\ MEM f functions ==>
  FLOOKUP (FOLDL (\fm f. fm |+ (f.fn_name, make f)) FEMPTY functions)
    f.fn_name = SOME (make f)
Proof
  strip_tac >> rewrite_tac[FOLDL_FUPDATE_LIST] >> irule mem_to_flookup >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >> metis_tac[]
QED

Theorem rma_supported_step[local]:
  (!nm k. rma_is_readonly lower nm k ==> rma_is_readonly tab nm k) /\
  (!f info defs k. MEM f functions /\
    FLOOKUP infos f.fn_name = SOME info /\ FLOOKUP dfgs f.fn_name = SOME defs /\
    rma_is_readonly lower f.fn_name k ==>
    k < LENGTH (rma_analyze_fn functions lower defs info f) /\
    EL k (rma_analyze_fn functions lower defs info f)) ==>
  !nm k. rma_is_readonly lower nm k ==>
    rma_is_readonly (SND (rma_fixpoint_step functions infos dfgs tab)) nm k
Proof
  strip_tac >>
  simp[rma_fixpoint_step_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,tab) functions` >>
  qabbrev_tac `P = \(_:bool, table). !nm k. rma_is_readonly lower nm k ==>
                                       rma_is_readonly table nm k` >>
  `!f a. MEM f functions /\ P a ==> P (advance a f)` by
    (gen_tac >> Cases >> simp[Abbr `P`, Abbr `advance`] >> strip_tac >>
     Cases_on `FLOOKUP infos f.fn_name` >> Cases_on `FLOOKUP dfgs f.fn_name` >>
     gvs[] >> IF_CASES_TAC >> gvs[] >>
     rpt strip_tac >> Cases_on `nm = f.fn_name` >>
     gvs[] >> simp[rma_is_readonly_iff, FLOOKUP_UPDATE]
     >- (irule rma_analyze_fn_table_monotone >> qexists_tac `lower` >>
         simp[] >> metis_tac[]) >>
     metis_tac[rma_is_readonly_iff]) >>
  `P (F,tab)` by simp[Abbr `P`] >>
  qspecl_then [`P`, `advance`, `advance`, `functions`, `(F,tab)`]
    mp_tac FOLDL_CONG_invariant >>
  simp[] >> Cases_on `FOLDL advance (F,tab) functions` >> simp[Abbr `P`]
QED

Theorem rma_init_full_lookup[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) functions) /\ MEM f functions /\
  (!g. MEM g functions ==> FLOOKUP infos g.fn_name = SOME (make g)) ==>
  FLOOKUP (rma_init_state functions infos) f.fn_name =
    SOME (GENLIST (\i. T) (LENGTH (make f).fpi_invoke_params))
Proof
  strip_tac >>
  simp[rma_init_state_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL lhs FEMPTY functions` >>
  qabbrev_tac `rhs = \fm g. fm |+ (g.fn_name, GENLIST (\i. T)
    (LENGTH (make g).fpi_invoke_params))` >>
  `FOLDL lhs FEMPTY functions = FOLDL rhs FEMPTY functions` by
    (irule FOLDL_CONG >> simp[Abbr `lhs`, Abbr `rhs`]) >>
  simp[Abbr `rhs`, rma_canonical_lookup]
QED

(* The every-context hypothesis of m2v_store_line_pre_walk_reachable. *)
Theorem readonly_mem_analyze_above_supported:
  !C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
   !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
           ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
               k < LENGTH
                 (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                    (collect_param_info (icf_fn_meta_of C0) f) f) /\
               EL k
                 (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                    (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
        !nm k. rma_is_readonly st nm k ==>
               rma_is_readonly (readonly_mem_analyze C0) nm k
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  qabbrev_tac `functions = C0.ctx_functions` >>
  qabbrev_tac `infos = FOLDL
    (\fm f. fm |+ (f.fn_name, collect_param_info (icf_fn_meta_of C0) f))
    FEMPTY functions` >>
  qabbrev_tac `dfgs = FOLDL (\fm f. fm |+ (f.fn_name, fn_var_defs f))
    FEMPTY functions` >>
  qabbrev_tac `initial = rma_init_state functions infos` >>
  qabbrev_tac `advance = \(_:bool, table). rma_fixpoint_step functions infos dfgs table` >>
  `?final. OWHILE (\(changed, _). changed) advance (T,initial) =
              SOME (F, final)` by
    (simp[Abbr `advance`, Abbr `initial`] >> irule rma_owhile_terminates >> simp[]) >>
  `readonly_mem_analyze C0 = final` by
    fs[readonly_mem_analyze_def, rma_analyze_def, Abbr `functions`,
       Abbr `infos`, Abbr `dfgs`, Abbr `initial`, Abbr `advance`] >>
  simp[] >>
  `!f. MEM f functions ==>
       FLOOKUP infos f.fn_name = SOME (collect_param_info (icf_fn_meta_of C0) f) /\
       FLOOKUP dfgs f.fn_name = SOME (fn_var_defs f)` by
    (simp[Abbr `infos`, Abbr `dfgs`, rma_canonical_lookup]) >>
  `!nm k. rma_is_readonly st nm k ==>
      ?f. MEM f functions /\ f.fn_name = nm /\
          k < LENGTH (rma_analyze_fn functions st (fn_var_defs f)
                        (collect_param_info (icf_fn_meta_of C0) f) f) /\
          EL k (rma_analyze_fn functions st (fn_var_defs f)
                        (collect_param_info (icf_fn_meta_of C0) f) f)` by
    metis_tac[rma_is_readonly_iff] >>
  `!f info defs k. MEM f functions /\ FLOOKUP infos f.fn_name = SOME info /\
        FLOOKUP dfgs f.fn_name = SOME defs /\ rma_is_readonly st f.fn_name k ==>
        k < LENGTH (rma_analyze_fn functions st defs info f) /\
        EL k (rma_analyze_fn functions st defs info f)` by
    (rpt strip_tac >> qpat_x_assum `!f. MEM f functions ==> _` drule >>
     strip_tac >> gvs[] >>
     qpat_x_assum `!nm k. rma_is_readonly st nm k ==> _` drule >>
     strip_tac >>
     `f' = f` by metis_tac[MEM_EL, EL_MAP, ALL_DISTINCT_EL_IMP, LENGTH_MAP] >>
     gvs[]) >>
  qabbrev_tac `P = \(_:bool, table). !nm k. rma_is_readonly st nm k ==>
                                       rma_is_readonly table nm k` >>
  `P (T,initial)` by
    (simp[Abbr `P`, Abbr `initial`] >> rpt strip_tac >>
     qpat_x_assum `!nm k. rma_is_readonly st nm k ==> _` drule >>
     strip_tac >> gvs[] >>
     `FLOOKUP (rma_init_state functions infos) f.fn_name =
        SOME (GENLIST (\i. T) (LENGTH (collect_param_info (icf_fn_meta_of C0) f).fpi_invoke_params))` by
       (irule rma_init_full_lookup >> simp[] >> metis_tac[]) >>
     simp[rma_is_readonly_iff] >>
     qspecl_then [`functions`, `st`, `fn_var_defs f`,
       `collect_param_info (icf_fn_meta_of C0) f`, `f`, `k`]
       mp_tac rma_analyze_fn_readonly >>
     impl_tac >- metis_tac[] >> simp[]) >>
  `!a. P a /\ (\(changed, _). changed) a ==> P (advance a)` by
    (Cases >> simp[Abbr `P`, Abbr `advance`, ELIM_UNCURRY] >> rpt strip_tac >>
     irule rma_supported_step >> metis_tac[]) >>
  qspecl_then [`P`, `\(changed, _). changed`, `advance`, `(T,initial)`]
    mp_tac (Q.GEN `P` OWHILE_INV_IND) >>
  simp[Abbr `P`]
QED

Triviality ircf_root_list_members:
  !vs defs idx n seen k.
    k IN root_param_indices_list defs idx n seen vs <=>
    ?v. MEM v vs /\ k IN root_param_indices defs idx n seen v
Proof
  Induct >> simp[CONJUNCT2 root_param_indices_def] >> metis_tac[]
QED

Triviality ircf_root_alloca_empty:
  root NOTIN seen /\
  (!i. MEM i (case FLOOKUP defs root of NONE => [] | SOME is => is) ==>
       i.inst_opcode = ALLOCA) ==>
  root_param_indices defs idx n seen root = {}
Proof
  strip_tac >> simp[Once root_param_indices_def] >>
  Cases_on `FLOOKUP defs root` >> gvs[] >>
  `FLAT (MAP root_from_inst_ops x) = []` by
    (simp[FLAT_EQ_NIL, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> res_tac >> simp[root_from_inst_ops_def]) >>
  `~EXISTS (\i. i.inst_opcode = PARAM) x` by
    (simp[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >> rpt strip_tac >> res_tac >> gvs[]) >>
  Cases_on `FLOOKUP idx root` >> simp[CONJUNCT2 root_param_indices_def]
QED

Triviality ircf_root_graph_subset:
  !old new root idx n.
    (!i. MEM i (case FLOOKUP new root of NONE => [] | SOME is => is) ==>
       i.inst_opcode = ALLOCA) /\
    (!v i'. MEM i' (case FLOOKUP new v of NONE => [] | SOME is => is) ==>
       ?i. MEM i (case FLOOKUP old v of NONE => [] | SOME is => is) /\
           i'.inst_opcode = i.inst_opcode /\
           (!u. MEM u (root_from_inst_ops i') ==>
                u = root \/ MEM u (root_from_inst_ops i))) ==>
    !seen v. root NOTIN seen ==>
      root_param_indices new idx n seen v SUBSET
      root_param_indices old idx n seen v
Proof
  rpt gen_tac >> strip_tac >>
  `!m seen v. CARD (FDOM new DIFF seen) = m /\ root NOTIN seen ==>
             root_param_indices new idx n seen v SUBSET
             root_param_indices old idx n seen v` suffices_by metis_tac[] >>
  completeInduct_on `m` >> rpt strip_tac >>
  Cases_on `v IN seen` >- (simp[Once root_param_indices_def] >> simp[Once root_param_indices_def]) >>
  Cases_on `v = root` >- metis_tac[ircf_root_alloca_empty, EMPTY_SUBSET] >>
  Cases_on `FLOOKUP new v` >- simp[Once root_param_indices_def] >>
  rename1 `FLOOKUP new v = SOME defs` >>
  `CARD (FDOM new DIFF (v INSERT seen)) < CARD (FDOM new DIFF seen)` by
    (irule CARD_PSUBSET >> fs[FLOOKUP_DEF, PSUBSET_DEF, EXTENSION, SUBSET_DEF] >>
     qexists_tac `v` >> simp[]) >>
  `root NOTIN (v INSERT seen)` by simp[] >>
  `root_param_indices new idx n (v INSERT seen) root = {}`
    by metis_tac[ircf_root_alloca_empty] >>
  `!u x. x IN root_param_indices new idx n (v INSERT seen) u ==>
         u <> root /\ x IN root_param_indices old idx n (v INSERT seen) u` by
    (rpt strip_tac >> gvs[] >>
     qpat_x_assum `!m. m < _ ==> _` (drule_then (qspecl_then [`v INSERT seen`, `u`] mp_tac)) >>
     simp[SUBSET_DEF]) >>
  qpat_x_assum `!m'. m' < _ ==> _` kall_tac >>
  qpat_x_assum `!v i'. MEM i' _ ==> _` (qspec_then `v` mp_tac) >>
  CONV_TAC (RAND_CONV (BINOP_CONV (REWR_CONV (CONJUNCT1 root_param_indices_def)))) >>
  Cases_on `FLOOKUP old v` >> Cases_on `FLOOKUP idx v` >>
  simp[SUBSET_DEF, ircf_root_list_members, EXISTS_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality ircf_assign_root_not_multi:
  !md dfg seen v root.
    icf_assign_root md dfg seen v = SOME root ==> root NOTIN md
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >>
  qpat_x_assum `icf_assign_root _ _ _ _ = SOME _` mp_tac >>
  simp[Once icf_assign_root_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality ircf_producers_mem:
  MEM i (case FLOOKUP (fn_var_defs f) v of NONE => [] | SOME is => is) <=>
  MEM i (fn_insts f) /\ MEM v i.inst_outputs
Proof
  simp[fn_var_defs_producers, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality ircf_root_inputs_map:
  (!op. sub op = op \/ ?v. op = Var v /\ sub op = Var root) /\
  inst_wf i /\ MEM v (root_from_inst_ops
    (i with inst_operands := MAP sub i.inst_operands)) ==>
  v = root \/ MEM v (root_from_inst_ops i)
Proof
  strip_tac >>
  `!op. sub op = Var v ==> v = root \/ op = Var v` by
    (gen_tac >> first_x_assum (qspec_then `op` strip_assume_tac) >> simp[]) >>
  qpat_x_assum `!op. sub op = op \/ _` kall_tac >>
  `!a. MEM v (case a of Var u => [u] | _ => []) <=> a = Var v` by
    (Cases >> simp[] >> metis_tac[]) >>
  Cases_on `i.inst_opcode` >> fs[root_from_inst_ops_def] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality ircf_forward_member_edit:
  fn_inst_wf f /\ f.fn_blocks = pre ++ [bb] ++ post /\
  ircf_try_forward ctx bb k = SOME xs /\
  icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} src = SOME root /\
  (EL k bb.bb_instructions).inst_operands = [Var dst; Var src; Lit sz] /\
  MEM j (fn_insts (f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post)) ==>
  ?i. MEM i (fn_insts f) /\ inst_wf i /\ i.inst_outputs = j.inst_outputs /\
      i.inst_id = j.inst_id /\
      ((i.inst_opcode = MCOPY /\ j = mk_nop_inst i) \/
       (?sub. j = (i with inst_operands := MAP sub i.inst_operands) /\
              !op. sub op = op \/ ?v. op = Var v /\ sub op = Var root))
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_update >>
  `src_root = root` by
    (gvs[] >> metis_tac[optionTheory.SOME_11]) >>
  `!i. MEM i (fn_insts f) ==> inst_wf i` by
    metis_tac[MEM_fn_insts_blocks_iff, fn_inst_wf_def, fn_insts_def] >>
  fs[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MEM_APPEND]
  >- (qexists_tac `j` >> simp[] >> disj2_tac >> qexists_tac `I` >> simp[])
  >- (qpat_x_assum `MEM j (MAPi _ _)`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `j = EL idx (MAPi _ _)` >>
      qexists_tac `EL idx bb.bb_instructions` >>
      gvs[indexedListsTheory.EL_MAPi, EL_MEM] >>
      `inst_wf (EL idx bb.bb_instructions)` by metis_tac[EL_MEM] >>
      Cases_on `idx = k` >- gvs[mk_nop_inst_def, inst_wf_def] >>
      simp[] >> IF_CASES_TAC >> simp[]
      >- (disj2_tac >> qexists_tac `\op. case op of Var v => if v IN dst_aliases then Var root else op | _ => op` >>
          simp[] >> Cases >> simp[] >> metis_tac[]) >>
      disj2_tac >> qexists_tac `I` >> simp[]) >>
  qexists_tac `j` >> simp[] >> disj2_tac >> qexists_tac `I` >> simp[]
QED
Theorem ircf_try_forward_no_new_param_roots:
  !info ctx f pre bb post k new_insts f'.
    fn_inst_wf f /\
    f.fn_blocks = pre ++ [bb] ++ post /\
    ctx.icf_dfg = dfg_build_function f /\
    ctx.icf_multi_defined = icf_multi_defined_vars f /\
    ircf_try_forward ctx bb k = SOME new_insts /\
    f' = (f with fn_blocks :=
      pre ++ [bb with bb_instructions := new_insts] ++ post) ==>
    !i'. MEM i' (fn_insts f') ==>
      ?i. MEM i (fn_insts f) /\ i.inst_id = i'.inst_id /\
        (!w'. mem_write_ops i' = SOME w' ==>
          ?w. mem_write_ops i = SOME w /\
            root_param_indices_op (fn_var_defs f') info.fpi_invoke_param_index
              (LENGTH info.fpi_invoke_params) {} w'.iao_ofst SUBSET
            root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
              (LENGTH info.fpi_invoke_params) {} w.iao_ofst) /\
        (i'.inst_opcode = INVOKE ==> i.inst_opcode = INVOKE /\
          LENGTH i.inst_operands = LENGTH i'.inst_operands /\
          icf_get_callee_name i = icf_get_callee_name i' /\
          !j. j < LENGTH i'.inst_operands ==>
            root_param_indices_op (fn_var_defs f') info.fpi_invoke_param_index
              (LENGTH info.fpi_invoke_params) {} (EL j i'.inst_operands) SUBSET
            root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
              (LENGTH info.fpi_invoke_params) {} (EL j i.inst_operands))
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_checks >>
  `!j. MEM j (fn_insts f') ==>
       ?i. MEM i (fn_insts f) /\ inst_wf i /\ i.inst_outputs = j.inst_outputs /\
           i.inst_id = j.inst_id /\
           ((i.inst_opcode = MCOPY /\ j = mk_nop_inst i) \/
            (?sub. j = (i with inst_operands := MAP sub i.inst_operands) /\
                   !op. sub op = op \/ ?v. op = Var v /\ sub op = Var src_root))` by
    (rpt strip_tac >> irule ircf_forward_member_edit >> metis_tac[]) >>
  `!i. MEM i (fn_insts f) /\ MEM src_root i.inst_outputs ==>
       i.inst_opcode = ALLOCA` by
    (`src_root NOTIN icf_multi_defined_vars f` by metis_tac[ircf_assign_root_not_multi] >>
     `MEM src_root si.inst_outputs /\ MEM si (fn_insts f)` by
       metis_tac[dfgAnalysisPropsTheory.dfg_build_function_correct] >>
     fs[icf_multi_defined_vars_def, icf_is_alloca_def] >>
     rpt strip_tac >>
     `?ds. FLOOKUP (fn_var_defs f) src_root = SOME ds /\ MEM i ds /\ MEM si ds`
       by metis_tac[fn_var_defs_mem, optionTheory.SOME_11] >>
     Cases_on `ds` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  qpat_x_assum `f' = _` kall_tac >>
  `!i. MEM i (case FLOOKUP (fn_var_defs f') src_root of NONE => [] | SOME is => is) ==>
       i.inst_opcode = ALLOCA` by
    (simp[ircf_producers_mem] >> rpt strip_tac >>
     qpat_x_assum `!j. MEM j (fn_insts f') ==> _` drule >>
     strip_tac
     >- (qpat_x_assum `i = mk_nop_inst _` SUBST_ALL_TAC >> fs[mk_nop_inst_def]) >>
     qpat_x_assum `i = _ with inst_operands := _` SUBST_ALL_TAC >> fs[] >>
     first_x_assum drule_all >> simp[]) >>
  `!v. root_param_indices (fn_var_defs f') info.fpi_invoke_param_index
           (LENGTH info.fpi_invoke_params) {} v SUBSET
       root_param_indices (fn_var_defs f) info.fpi_invoke_param_index
           (LENGTH info.fpi_invoke_params) {} v` by
    (rpt strip_tac >> irule ircf_root_graph_subset >>
     qexists_tac `src_root` >> simp[ircf_producers_mem] >>
     rpt strip_tac >> qpat_x_assum `!j. MEM j (fn_insts f') ==> _` drule >>
     strip_tac
     >- (qpat_x_assum `i' = mk_nop_inst _` SUBST_ALL_TAC >> fs[mk_nop_inst_def]) >>
     qpat_x_assum `i' = _ with inst_operands := _` SUBST_ALL_TAC >> fs[] >>
     rename1 `inst_wf old` >> qexists_tac `old` >> simp[] >>
     metis_tac[ircf_root_inputs_map]) >>
  `!a b. (b = a \/ (?v. a = Var v /\ b = Var src_root)) ==>
       root_param_indices_op (fn_var_defs f') info.fpi_invoke_param_index
           (LENGTH info.fpi_invoke_params) {} b SUBSET
       root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
           (LENGTH info.fpi_invoke_params) {} a` by
    (`root_param_indices (fn_var_defs f') info.fpi_invoke_param_index
        (LENGTH info.fpi_invoke_params) {} src_root = {}` by
       (irule ircf_root_alloca_empty >> simp[]) >>
     Cases >> rpt strip_tac >> gvs[root_param_indices_op_def]) >>
  rpt strip_tac >> qpat_x_assum `!j. MEM j (fn_insts f') ==> _` drule >> strip_tac >>
  qexists_tac `i`
  >- (qpat_x_assum `i' = mk_nop_inst _` SUBST_ALL_TAC >>
      simp_tac (srw_ss()) [mk_nop_inst_def, memLocDefsTheory.mem_write_ops_def] >>
      FIRST_ASSUM ACCEPT_TAC) >>
  qpat_x_assum `i' = _ with inst_operands := _` SUBST_ALL_TAC >>
  simp_tac (srw_ss()) [] >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >> conj_tac
  >- (rpt strip_tac >>
      mp_tac (Q.INST [`f` |-> `sub`, `inst` |-> `i`]
        o2PtrRowBaseTheory.mem_write_address_map) >>
      Cases_on `mem_write_ops i` >> asm_simp_tac (srw_ss()) [] >>
      disch_then SUBST1_TAC >>
      qpat_x_assum `!a b. _ ==> root_param_indices_op _ _ _ _ b SUBSET _` irule >>
      first_x_assum MATCH_ACCEPT_TAC) >>
  strip_tac >> simp_tac (srw_ss()) [EL_MAP] >>
  `icf_get_callee_name i = icf_get_callee_name (i with inst_operands := MAP sub i.inst_operands)` by
    (Cases_on `i.inst_operands` >> simp[icf_get_callee_name_def] >>
     rename1 `i.inst_operands = a::args` >>
     qpat_x_assum `!op. sub op = op \/ _` (qspec_then `a` strip_assume_tac) >>
     Cases_on `a` >> fs[icf_get_callee_name_def]) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  rpt strip_tac >>
  qpat_x_assum `!a b. _ ==> root_param_indices_op _ _ _ _ b SUBSET _` irule >>
  first_x_assum MATCH_ACCEPT_TAC
QED

Triviality ircf_phi_operand_map_wf:
  (!l. sub (Label l) = Label l) /\ (!v. ?u. sub (Var v) = Var u) ==>
  !ops. phi_well_formed ops ==> phi_well_formed (MAP sub ops)
Proof
  strip_tac >> ho_match_mp_tac venomInstTheory.phi_pairs_ind >>
  rw[phi_well_formed_def] >>
  rename1 `phi_well_formed (Label l :: sub (Var v) :: _)` >>
  qpat_x_assum `!v. ?u. sub (Var v) = Var u` (qspec_then `v` strip_assume_tac) >>
  fs[phi_well_formed_def]
QED

Triviality ircf_rewrite_operands_wf:
  inst_wf i /\ (!op. sub op = op \/ ?v u. op = Var v /\ sub op = Var u) ==>
  inst_wf (i with inst_operands := MAP sub i.inst_operands)
Proof
  strip_tac >>
  `(!l. sub (Label l) = Label l) /\ (!w. sub (Lit w) = Lit w) /\
   (!v. ?u. sub (Var v) = Var u)` by
    (rpt conj_tac >> gen_tac
     >- (first_x_assum (qspec_then `Label l` mp_tac) >> simp[])
     >- (first_x_assum (qspec_then `Lit w` mp_tac) >> simp[]) >>
     first_x_assum (qspec_then `Var v` mp_tac) >> simp[] >> metis_tac[]) >>
  `!op. get_label (sub op) = get_label op` by
    (Cases >> simp[venomStateTheory.get_label_def] >>
     qpat_x_assum `!v. ?u. sub (Var v) = Var u` (qspec_then `s` strip_assume_tac) >>
     simp[venomStateTheory.get_label_def]) >>
  `parse_dret_shape (i with inst_operands := MAP sub i.inst_operands) =
   parse_dret_shape i` by
    (Cases_on `i.inst_operands` >> simp[dretShapeDefsTheory.parse_dret_shape_def] >>
     Cases_on `h` >> fs[dretShapeDefsTheory.parse_dret_shape_def] >>
     qpat_x_assum `!v. ?u. sub (Var v) = Var u` (qspec_then `s` strip_assume_tac) >>
     simp[]) >>
  qpat_x_assum `inst_wf i` mp_tac >>
  simp_tac (srw_ss()) [inst_wf_def] >>
  Cases_on `i.inst_opcode` >> simp_tac (srw_ss()) [] >>
  rpt strip_tac >> gvs[EVERY_MAP, combinTheory.o_DEF, LENGTH_NIL] >>
  metis_tac[ircf_phi_operand_map_wf]
QED

Triviality ircf_layout_label:
  EVERY (\f. fn_hidden_fmp_param f = NONE) functions /\
  i.inst_operands = Label name :: args ==>
  icf_invoke_layout functions i =
    if IS_SOME (FIND (\f. f.fn_name = name) functions) then SOME (name,NONE) else NONE
Proof
  strip_tac >> Cases_on `icf_invoke_layout functions i`
  >- (mp_tac (Q.INST [`inst` |-> `i`, `nm` |-> `name`, `h` |-> `NONE`] icf_invoke_layout_decode_no_hidden) >>
      simp[venomExecSemanticsTheory.decode_invoke_def]) >>
  PairCases_on `x` >>
  mp_tac (Q.INST [`inst` |-> `i`, `nm` |-> `x0`, `h` |-> `x1`] icf_invoke_layout_decode_no_hidden) >>
  simp[venomExecSemanticsTheory.decode_invoke_def] >> strip_tac >> gvs[]
QED

Triviality ircf_invoke_roots_subset:
  EVERY (\f. fn_hidden_fmp_param f = NONE) functions /\
  i.inst_operands = Label name :: args /\ j.inst_operands = Label name :: args' /\
  LENGTH args' = LENGTH args /\
  (!k. k < LENGTH args' ==> new (EL k args') SUBSET old (EL k args)) ==>
  rma_handle_invoke functions st new j SUBSET rma_handle_invoke functions st old i
Proof
  strip_tac >>
  `!inst xs. inst.inst_operands = Label name :: xs ==>
      icf_invoke_layout functions inst =
        if IS_SOME (FIND (\f. f.fn_name = name) functions) then SOME (name,NONE) else NONE`
    by metis_tac[ircf_layout_label] >>
  res_tac >>
  Cases_on `IS_SOME (FIND (\f. f.fn_name = name) functions)`
  >- (fs[rma_handle_invoke_def, SUBSET_DEF, IN_BIGUNION, MEM_MAPi, PULL_EXISTS] >>
      rpt strip_tac >> rename1 `x IN (if callee_arg_readonly st name idx then _ else _)` >>
      qexists_tac `idx` >> Cases_on `callee_arg_readonly st name idx` >> gvs[] >>
      metis_tac[]) >>
  fs[rma_handle_invoke_def, SUBSET_DEF, IN_BIGUNION, MEM_MAP, MEM_EL, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `x IN new (EL idx args')` >>
  qexists_tac `idx` >> simp[] >> metis_tac[]
QED

Triviality rma_readonly_point_edits:
  EVERY (\f. fn_hidden_fmp_param f = NONE) functions /\
  fn_inst_wf f /\ fn_inst_wf g /\
  (!j. MEM j (fn_insts g) ==>
    ?i. MEM i (fn_insts f) /\
      (!w'. mem_write_ops j = SOME w' ==>
        ?w. mem_write_ops i = SOME w /\
          root_param_indices_op (fn_var_defs g) info.fpi_invoke_param_index
            (LENGTH info.fpi_invoke_params) {} w'.iao_ofst SUBSET
          root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
            (LENGTH info.fpi_invoke_params) {} w.iao_ofst) /\
      (j.inst_opcode = INVOKE ==> i.inst_opcode = INVOKE /\
         LENGTH i.inst_operands = LENGTH j.inst_operands /\
         icf_get_callee_name i = icf_get_callee_name j /\
         !p. p < LENGTH j.inst_operands ==>
            root_param_indices_op (fn_var_defs g) info.fpi_invoke_param_index
              (LENGTH info.fpi_invoke_params) {} (EL p j.inst_operands) SUBSET
            root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
              (LENGTH info.fpi_invoke_params) {} (EL p i.inst_operands))) /\
  k < LENGTH (rma_analyze_fn functions st (fn_var_defs f) info f) /\
  EL k (rma_analyze_fn functions st (fn_var_defs f) info f) ==>
  k < LENGTH (rma_analyze_fn functions st (fn_var_defs g) info g) /\
  EL k (rma_analyze_fn functions st (fn_var_defs g) info g)
Proof
  strip_tac >> drule_all_then strip_assume_tac rma_analyze_fn_readonly >>
  `LENGTH info.fpi_invoke_params <> 0` by decide_tac >>
  simp[rma_analyze_fn_def, LIST_TO_SET_MAP, IN_BIGUNION_IMAGE, EL_GENLIST] >>
  CCONTR_TAC >> fs[] >>
  rename1 `MEM inst bb.bb_instructions` >>
  `MEM inst (fn_insts g)` by metis_tac[MEM_fn_insts_blocks_iff, fn_insts_def] >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _` drule >> strip_tac >>
  `?b. MEM b f.fn_blocks /\ MEM i b.bb_instructions`
    by metis_tac[MEM_fn_insts_blocks_iff, fn_insts_def] >>
  qpat_x_assum `!bb inst. MEM bb f.fn_blocks /\ _ ==> _` drule_all >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (fs[] >>
      `inst_wf i /\ inst_wf inst` by metis_tac[fn_inst_wf_def] >>
      `?name args args'. i.inst_operands = Label name :: args /\
                        inst.inst_operands = Label name :: args'` by
        (fs[inst_wf_def] >> gvs[icf_get_callee_name_def] >> metis_tac[]) >>
      qabbrev_tac `old = root_param_indices_op (fn_var_defs f)
        info.fpi_invoke_param_index (LENGTH info.fpi_invoke_params) {}` >>
      qabbrev_tac `new = root_param_indices_op (fn_var_defs g)
        info.fpi_invoke_param_index (LENGTH info.fpi_invoke_params) {}` >>
      `rma_handle_invoke functions st new inst SUBSET rma_handle_invoke functions st old i` by
        (irule ircf_invoke_roots_subset >> simp[] >> conj_tac
         >- (rpt strip_tac >> rename1 `idx < LENGTH args'` >>
             qpat_x_assum `!p. p < LENGTH inst.inst_operands ==> _` (qspec_then `SUC idx` mp_tac) >>
             simp[]) >>
         fs[]) >>
      fs[SUBSET_DEF] >> metis_tac[]) >>
  Cases_on `mem_write_ops inst` >> fs[] >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[memLocDefsTheory.mem_write_ops_def]) >>
  qpat_x_assum `k NOTIN _` mp_tac >>
  simp_tac (srw_ss()) [ASSUME ``i.inst_opcode <> INVOKE``, ASSUME ``mem_write_ops i = SOME w``] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality ircf_single_edit_keeps:
  EVERY (\h. fn_hidden_fmp_param h = NONE) functions /\
  fn_inst_wf f /\ f.fn_blocks = pre ++ [bb] ++ post /\
  ctx.icf_dfg = dfg_build_function f /\
  ctx.icf_multi_defined = icf_multi_defined_vars f /\
  ircf_try_forward ctx bb at = SOME xs /\
  g = (f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post) /\
  k < LENGTH (rma_analyze_fn functions st (fn_var_defs f) info f) /\
  EL k (rma_analyze_fn functions st (fn_var_defs f) info f) ==>
  fn_inst_wf g /\ icf_multi_defined_vars g = icf_multi_defined_vars f /\
  k < LENGTH (rma_analyze_fn functions st (fn_var_defs g) info g) /\
  EL k (rma_analyze_fn functions st (fn_var_defs g) info g)
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_inst_fields >>
  drule_then strip_assume_tac ircf_try_forward_checks >>
  `fn_inst_wf g` by
    (rewrite_tac[fn_inst_wf_def] >> rpt strip_tac >>
     rename1 `MEM inst b.bb_instructions` >>
     `MEM inst (fn_insts g)` by
       (rewrite_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
        qexists_tac `b` >> conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     mp_tac (Q.INST [`k` |-> `at`, `j` |-> `inst`, `root` |-> `src_root`]
       ircf_forward_member_edit) >>
     qpat_assum `g = _` (fn th => rewrite_tac [GSYM th]) >>
     simp_tac (srw_ss()) [ASSUME ``MEM inst (fn_insts g)``, ASSUME ``fn_inst_wf f``,
       ASSUME ``f.fn_blocks = pre ++ [bb] ++ post``,
       ASSUME ``ircf_try_forward ctx bb at = SOME xs``,
       ASSUME ``icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} src = SOME src_root``,
       ASSUME ``(EL at bb.bb_instructions).inst_operands = [Var dst; Var src; Lit sz]``] >>
     strip_tac
     >- simp[mk_nop_inst_def, inst_wf_def] >>
     qpat_x_assum `inst = _ with inst_operands := _` SUBST_ALL_TAC >>
     irule ircf_rewrite_operands_wf >> metis_tac[]) >>
  `MAP (\i. i.inst_outputs) xs = MAP (\i. i.inst_outputs) bb.bb_instructions` by
    (simp[LIST_EQ_REWRITE, EL_MAP] >> gen_tac >> strip_tac >>
     rename1 `idx < LENGTH bb.bb_instructions` >>
     Cases_on `idx = at`
     >- (`MEM bb f.fn_blocks` by simp[] >>
         `inst_wf (EL at bb.bb_instructions)` by
           metis_tac[fn_inst_wf_def, EL_MEM] >>
         qpat_x_assum `inst_wf (EL at _)` mp_tac >>
         simp[inst_wf_def, mk_nop_inst_def]) >>
     qpat_x_assum `!i. i < LENGTH bb.bb_instructions ==> _` (qspec_then `idx` mp_tac) >>
     simp[]) >>
  `icf_multi_defined_vars g = icf_multi_defined_vars f` by
    (irule icf_multi_defined_vars_same_outputs >>
     simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat]) >>
  simp_tac (srw_ss()) [ASSUME ``fn_inst_wf g``,
    ASSUME ``icf_multi_defined_vars g = icf_multi_defined_vars f``] >>
  mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`] rma_readonly_point_edits) >>
  simp_tac (srw_ss()) [ASSUME ``fn_inst_wf f``, ASSUME ``fn_inst_wf g``,
    ASSUME ``EVERY (\h. fn_hidden_fmp_param h = NONE) functions``,
    ASSUME ``k < LENGTH (rma_analyze_fn functions st (fn_var_defs f) info f)``,
    ASSUME ``EL k (rma_analyze_fn functions st (fn_var_defs f) info f)``] >>
  disch_then irule >>
  mp_tac (Q.SPECL [`info`, `ctx`, `f`, `pre`, `bb`, `post`, `at`, `xs`, `g`]
    ircf_try_forward_no_new_param_roots) >>
  simp[] >> metis_tac[]
QED

Triviality ircf_block_readonly_keep:
  EVERY (\h. fn_hidden_fmp_param h = NONE) functions /\
  f = (fn with fn_blocks := pre ++ [bb] ++ post) /\ fn_inst_wf f /\
  ctx.icf_dfg = dfg_build_function f /\
  ctx.icf_multi_defined = icf_multi_defined_vars f /\
  k < LENGTH (rma_analyze_fn functions st (fn_var_defs f) info f) /\
  EL k (rma_analyze_fn functions st (fn_var_defs f) info f) /\
  ircf_transform_block ctx fn pre post bb = (changed,ctx',bb') /\
  g = (fn with fn_blocks := pre ++ [bb'] ++ post) ==>
  ctx'.icf_dfg = dfg_build_function g /\
  ctx'.icf_multi_defined = icf_multi_defined_vars g /\
  fn_inst_wf g /\
  k < LENGTH (rma_analyze_fn functions st (fn_var_defs g) info g) /\
  EL k (rma_analyze_fn functions st (fn_var_defs g) info g)
Proof
  strip_tac >> qpat_x_assum `f = _` SUBST_ALL_TAC >>
  fs[ircf_transform_block_def] >>
  qmatch_asmsub_abbrev_tac `FOLDL advance start indices = _` >>
  qabbrev_tac `ok = \((flag:bool),c,b).
    let cur = fn with fn_blocks := pre ++ [b] ++ post in
    c.icf_dfg = dfg_build_function cur /\
    c.icf_multi_defined = icf_multi_defined_vars cur /\ fn_inst_wf cur /\
    k < LENGTH (rma_analyze_fn functions st (fn_var_defs cur) info cur) /\
    EL k (rma_analyze_fn functions st (fn_var_defs cur) info cur)` >>
  `ok (FOLDL advance start indices)` suffices_by simp[Abbr `ok`] >>
  `!is a. ok a ==> ok (FOLDL advance a is)` suffices_by
    (disch_then irule >> fs[Abbr `start`, Abbr `ok`]) >>
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
  PairCases_on `a` >> fs[Abbr `advance`, Abbr `ok`, LET_THM] >>
  rpt (COND_CASES_TAC >> simp[]) >>
  Cases_on `ircf_try_forward a1 a2 h` >> simp[] >>
  rename1 `ircf_try_forward a1 a2 h = SOME edited` >>
  mp_tac (Q.INST [`f` |-> `fn with fn_blocks := pre ++ [a2] ++ post`,
    `g` |-> `fn with fn_blocks := pre ++ [a2 with bb_instructions := edited] ++ post`,
    `bb` |-> `a2`, `ctx` |-> `a1`, `at` |-> `h`, `xs` |-> `edited`]
    ircf_single_edit_keeps) >>
  simp[] >> metis_tac[]
QED
Theorem rma_analyze_fn_ircf_transform:
  !functions st info fn_meta f f' k.
    EVERY (\fn. fn_hidden_fmp_param fn = NONE) functions /\
    fn_inst_wf f /\
    f' = ircf_transform_function fn_meta functions st f /\
    k < LENGTH (rma_analyze_fn functions st (fn_var_defs f) info f) /\
    EL k (rma_analyze_fn functions st (fn_var_defs f) info f) ==>
    k < LENGTH (rma_analyze_fn functions st (fn_var_defs f') info f') /\
    EL k (rma_analyze_fn functions st (fn_var_defs f') info f')
Proof
  rpt gen_tac >> strip_tac >> fs[ircf_transform_function_def, pairTheory.UNCURRY, LET_THM] >>
  qabbrev_tac `start = (F, icf_build_ctx fn_meta functions st f, [] : basic_block list)` >>
  qmatch_goalsub_abbrev_tac `FOLDL advance start _` >>
  qabbrev_tac `ok = \n ((flag:bool),c,acc).
    let cur = f with fn_blocks := acc ++ DROP n f.fn_blocks in
    c.icf_dfg = dfg_build_function cur /\ c.icf_multi_defined = icf_multi_defined_vars cur /\
    fn_inst_wf cur /\
    k < LENGTH (rma_analyze_fn functions st (fn_var_defs cur) info cur) /\
    EL k (rma_analyze_fn functions st (fn_var_defs cur) info cur)` >>
  `!n. n <= LENGTH f.fn_blocks ==> ok n (FOLDL advance start (COUNT_LIST n))` by
    (Induct
     >- simp[Abbr `ok`, Abbr `start`, icf_build_ctx_def, COUNT_LIST_GENLIST] >>
     strip_tac >>
     `n < LENGTH f.fn_blocks` by decide_tac >>
     `n <= LENGTH f.fn_blocks` by decide_tac >>
     first_x_assum drule >> simp[COUNT_LIST_SNOC, FOLDL_SNOC] >>
     Cases_on `FOLDL advance start (COUNT_LIST n)` >> PairCases_on `r` >>
     simp[Abbr `ok`, Abbr `advance`, LET_THM] >>
     Cases_on `ircf_transform_block r0 f r1 (DROP (n + 1) f.fn_blocks) (EL n f.fn_blocks)` >>
     rename1 `ircf_transform_block _ _ _ _ _ = (_, result)` >>
     PairCases_on `result` >> simp[pairTheory.UNCURRY, LET_THM] >>
     strip_tac >>
     `DROP n f.fn_blocks = EL n f.fn_blocks :: DROP (n + 1) f.fn_blocks` by
       (irule DROP_EL_CONS >> FIRST_ASSUM ACCEPT_TAC) >>
     mp_tac (Q.INST [`fn` |-> `f`, `f` |-> `f with fn_blocks := r1 ++ DROP n f.fn_blocks`,
       `bb` |-> `EL n f.fn_blocks`, `pre` |-> `r1`,
       `post` |-> `DROP (n + 1) f.fn_blocks`, `ctx` |-> `r0`,
       `ctx'` |-> `result0`, `bb'` |-> `result1`, `changed` |-> `q'`,
       `g` |-> `f with fn_blocks := (r1 ++ [result1]) ++ DROP (n + 1) f.fn_blocks`]
       ircf_block_readonly_keep) >>
     rewrite_tac[GSYM APPEND_ASSOC, APPEND, arithmeticTheory.ADD1] >> simp[]) >>
  first_x_assum (qspec_then `LENGTH f.fn_blocks` mp_tac) >>
  Cases_on `FOLDL advance start (COUNT_LIST (LENGTH f.fn_blocks))` >>
  PairCases_on `r` >> simp[Abbr `ok`]
QED

Triviality rma_root_relevant_producers_subset:
  !old new idx n.
    (!v i. MEM i (case FLOOKUP new v of NONE => [] | SOME is => is) /\
           (i.inst_opcode = PARAM \/ root_from_inst_ops i <> []) ==>
      MEM i (case FLOOKUP old v of NONE => [] | SOME is => is)) ==>
    !seen v. root_param_indices new idx n seen v SUBSET
             root_param_indices old idx n seen v
Proof
  rpt gen_tac >> strip_tac >>
  `!m seen v. CARD (FDOM new DIFF seen) = m ==>
    root_param_indices new idx n seen v SUBSET root_param_indices old idx n seen v`
    suffices_by metis_tac[] >>
  completeInduct_on `m` >> rpt strip_tac >>
  Cases_on `v IN seen` >- (simp[Once root_param_indices_def] >> simp[Once root_param_indices_def]) >>
  Cases_on `FLOOKUP new v` >- simp[Once root_param_indices_def] >>
  `CARD (FDOM new DIFF (v INSERT seen)) < CARD (FDOM new DIFF seen)` by
    (irule CARD_PSUBSET >> fs[FLOOKUP_DEF, PSUBSET_DEF, EXTENSION, SUBSET_DEF] >>
     qexists_tac `v` >> simp[]) >>
  `!u. root_param_indices new idx n (v INSERT seen) u SUBSET
       root_param_indices old idx n (v INSERT seen) u` by
    (gen_tac >> qpat_x_assum `!m. m < _ ==> _`
       (qspec_then `CARD (FDOM new DIFF (v INSERT seen))` mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then (qspecl_then [`v INSERT seen`, `u`] mp_tac) >> simp[]) >>
  qpat_x_assum `!m'. m' < _ ==> _` kall_tac >>
  qpat_x_assum `!v i. _` (qspec_then `v` mp_tac) >>
  CONV_TAC (RAND_CONV (BINOP_CONV (REWR_CONV (CONJUNCT1 root_param_indices_def)))) >>
  Cases_on `FLOOKUP old v` >> Cases_on `FLOOKUP idx v` >>
  simp[SUBSET_DEF, ircf_root_list_members, EXISTS_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> fs[COND_RAND, COND_RATOR] >> metis_tac[MEM, SUBSET_DEF]
QED

Triviality ricf_readonly_insts:
  ricf_readonly_function_edit functions st f cur /\
  (g = cur \/ g = clear_nops_function cur) /\ MEM j (fn_insts g) ==>
  ?i. MEM i (fn_insts f) /\ ricf_readonly_inst_edit functions st i j
Proof
  strip_tac >>
  `MEM j (fn_insts cur)` by metis_tac[passSharedPropsTheory.clear_nops_fn_insts_subset] >>
  fs[ricf_readonly_function_edit_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  rename1 `MEM j bb'.bb_instructions` >>
  `?bb. MEM bb f.fn_blocks /\ ricf_readonly_block_edit functions st bb bb'` by
    metis_tac[LIST_REL_MEM_IMP_R] >>
  fs[ricf_readonly_block_edit_def] >> metis_tac[LIST_REL_MEM_IMP_R]
QED

Triviality ricf_readonly_roots_subset:
  ricf_readonly_function_edit functions st f cur /\
  (g = cur \/ g = clear_nops_function cur) ==>
  !op. root_param_indices_op (fn_var_defs g) idx n {} op SUBSET
       root_param_indices_op (fn_var_defs f) idx n {} op
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!j. MEM j (fn_insts g) ==>
       ?i. MEM i (fn_insts f) /\ ricf_readonly_inst_edit functions st i j`
    by metis_tac[ricf_readonly_insts] >>
  `!seen v. root_param_indices (fn_var_defs g) idx n seen v SUBSET
            root_param_indices (fn_var_defs f) idx n seen v` by
    (irule rma_root_relevant_producers_subset >> simp[ircf_producers_mem] >>
     rpt strip_tac >> rename1 `MEM v j.inst_outputs` >>
     qpat_x_assum `!j. MEM j (fn_insts _) ==> _` (qspec_then `j` mp_tac) >>
     simp[] >> strip_tac >>
     fs[ricf_readonly_inst_edit_def, ricf_inst_edit_def] >>
     Cases_on `i.inst_opcode = INVOKE` >> gvs[root_from_inst_ops_def] >>
     metis_tac[]) >>
  Cases >> simp[root_param_indices_op_def]
QED

Triviality ricf_invoke_readonly_subset:
  EVERY (\f. fn_hidden_fmp_param f = NONE) functions /\
  ricf_readonly_inst_edit functions st i j /\ inst_wf i /\
  i.inst_opcode = INVOKE /\ (!op. new op SUBSET old op) ==>
  rma_handle_invoke functions st new j SUBSET
  rma_handle_invoke functions st old i
Proof
  strip_tac >>
  `?name args. i.inst_operands = Label name :: args` by fs[inst_wf_def] >>
  fs[ricf_readonly_inst_edit_def] >>
  `?args'. j.inst_operands = Label name :: args' /\ LENGTH args' = LENGTH args` by
    (Cases_on `j.inst_operands` >> fs[icf_get_callee_name_def] >>
     Cases_on `h` >> gvs[]) >>
  `icf_invoke_layout functions i =
    if IS_SOME (FIND (\f. f.fn_name = name) functions) then SOME (name,NONE) else NONE`
    by metis_tac[ircf_layout_label] >>
  `icf_invoke_layout functions j = icf_invoke_layout functions i`
    by metis_tac[ircf_layout_label] >>
  Cases_on `IS_SOME (FIND (\f. f.fn_name = name) functions)`
  >- (fs[rma_handle_invoke_def, SUBSET_DEF, IN_BIGUNION, MEM_MAPi, PULL_EXISTS] >>
      rpt strip_tac >> rename1 `x IN (if callee_arg_readonly st name p then _ else _)` >>
      Cases_on `callee_arg_readonly st name p` >> fs[] >>
      qexists_tac `p` >> simp[] >>
      qpat_x_assum `!p. p < SUC _ ==> _` (qspec_then `SUC p` mp_tac) >>
      simp[icf_is_readonly_user_op_def, rma_is_readonly_callee_arg] >> metis_tac[]) >>
  fs[rma_handle_invoke_def, SUBSET_DEF, IN_BIGUNION, MEM_MAP, MEM_EL, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `x IN new (EL p args')` >>
  qexists_tac `p` >> simp[] >>
  qpat_x_assum `!p. p < SUC _ ==> _` (qspec_then `SUC p` mp_tac) >>
  simp[icf_is_readonly_user_op_def] >> metis_tac[]
QED

Theorem rma_analyze_fn_ricf_readonly_edit:
  !functions st info f cur f' k.
    EVERY (\fn. fn_hidden_fmp_param fn = NONE) functions /\
    fn_inst_wf f /\
    ricf_readonly_function_edit functions st f cur /\
    (f' = cur \/ f' = clear_nops_function cur) /\
    k < LENGTH (rma_analyze_fn functions st (fn_var_defs f) info f) /\
    EL k (rma_analyze_fn functions st (fn_var_defs f) info f) ==>
    k < LENGTH (rma_analyze_fn functions st (fn_var_defs f') info f') /\
    EL k (rma_analyze_fn functions st (fn_var_defs f') info f')
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all_then strip_assume_tac rma_analyze_fn_readonly >>
  `LENGTH info.fpi_invoke_params <> 0` by decide_tac >>
  `!j. MEM j (fn_insts f') ==>
       ?i. MEM i (fn_insts f) /\ ricf_readonly_inst_edit functions st i j`
    by metis_tac[ricf_readonly_insts] >>
  `!op. root_param_indices_op (fn_var_defs f') info.fpi_invoke_param_index
         (LENGTH info.fpi_invoke_params) {} op SUBSET
        root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
         (LENGTH info.fpi_invoke_params) {} op`
    by (irule ricf_readonly_roots_subset >> metis_tac[]) >>
  qpat_x_assum `f' = cur \/ _` kall_tac >>
  simp[rma_analyze_fn_def, LIST_TO_SET_MAP, IN_BIGUNION_IMAGE, EL_GENLIST] >>
  CCONTR_TAC >> fs[] >>
  rename1 `MEM j bb.bb_instructions` >>
  `MEM j (fn_insts f')` by metis_tac[MEM_fn_insts_blocks_iff, fn_insts_def] >>
  qpat_x_assum `!j. MEM j (fn_insts _) ==> _` (drule_then strip_assume_tac) >>
  `?b. MEM b f.fn_blocks /\ MEM i b.bb_instructions`
    by metis_tac[MEM_fn_insts_blocks_iff, fn_insts_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  qpat_x_assum `!bb inst. _` (qspecl_then [`b`, `i`] mp_tac) >>
  `ricf_inst_edit i j` by metis_tac[ricf_readonly_inst_edit_def] >>
  Cases_on `j.inst_opcode = INVOKE`
  >- (`i.inst_opcode = INVOKE` by gvs[ricf_inst_edit_def] >>
      `rma_handle_invoke functions st
        (root_param_indices_op (fn_var_defs f') info.fpi_invoke_param_index
          (LENGTH info.fpi_invoke_params) {}) j SUBSET
        rma_handle_invoke functions st
        (root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
          (LENGTH info.fpi_invoke_params) {}) i`
        by (irule ricf_invoke_readonly_subset >> simp[]) >>
      fs[SUBSET_DEF] >> metis_tac[]) >>
  `i.inst_opcode <> INVOKE` by gvs[ricf_inst_edit_def] >>
  Cases_on `j = i`
  >- (gvs[] >> Cases_on `mem_write_ops i` >> fs[SUBSET_DEF] >> metis_tac[]) >>
  `j.inst_opcode = NOP` by gvs[ricf_inst_edit_def] >>
  fs[memLocDefsTheory.mem_write_ops_def]
QED

Triviality rma_readonly_name_in_context:
  rma_is_readonly (readonly_mem_analyze C) nm k ==>
  ?f. MEM f C.ctx_functions /\ f.fn_name = nm
Proof
  CCONTR_TAC >> fs[] >>
  `!xs infos tab. EVERY (\f. f.fn_name <> nm) xs /\ FLOOKUP tab nm = NONE ==>
    FLOOKUP (FOLDL (\fm fn.
      case FLOOKUP infos fn.fn_name of
        SOME info => fm |+ (fn.fn_name, GENLIST (\i. T) (LENGTH info.fpi_invoke_params))
      | NONE => fm) tab xs) nm = NONE` by
    (Induct >> simp[] >> rpt strip_tac >>
     first_x_assum irule >> Cases_on `FLOOKUP infos h.fn_name` >> simp[FLOOKUP_UPDATE]) >>
  `!infos defs tab. FLOOKUP tab nm = NONE ==>
    FLOOKUP (SND (rma_fixpoint_step C.ctx_functions infos defs tab)) nm = NONE` by
    (simp[rma_fixpoint_step_def, LET_THM] >>
     qabbrev_tac `functions = C.ctx_functions` >>
     rpt gen_tac >> strip_tac >>
     qmatch_goalsub_abbrev_tac `FOLDL visit (F,tab) functions` >>
     `!xs a. EVERY (\f. f.fn_name <> nm) xs /\ FLOOKUP (SND a) nm = NONE ==>
       FLOOKUP (SND (FOLDL visit a xs)) nm = NONE` suffices_by
       (disch_then irule >> fs[Abbr `functions`, EVERY_MEM] >> metis_tac[]) >>
     Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     PairCases_on `a` >> fs[Abbr `visit`, LET_THM] >>
     Cases_on `FLOOKUP infos h.fn_name` >> Cases_on `FLOOKUP defs h.fn_name` >>
     simp[FLOOKUP_UPDATE, COND_RAND, COND_RATOR]) >>
  qpat_x_assum `rma_is_readonly _ _ _` mp_tac >>
  simp[readonly_mem_analyze_def, rma_analyze_def, LET_THM, rma_is_readonly_iff] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >> simp[FLOOKUP_EMPTY] >>
  rename1 `OWHILE guard advance start = SOME result` >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # (string, bool list) fmap)``]
    |> Q.INST [`P` |-> `\a. FLOOKUP (SND a) nm = NONE`]
    |> Q.SPECL [`guard`, `advance`, `start`]) >>
  impl_tac
  >- (simp[Abbr `start`, Abbr `advance`, FORALL_PROD, rma_init_state_def] >>
      fs[EVERY_MEM] >> metis_tac[FLOOKUP_EMPTY]) >>
  disch_then (qspec_then `result` mp_tac) >>
  PairCases_on `result` >> simp[]
QED

Triviality rma_find_name_present:
  !functions. IS_SOME (FIND (\f. f.fn_name = name) functions) =
              MEM name (MAP (\f. f.fn_name) functions)
Proof
  Induct >> simp[FIND_thm] >> rw[]
QED

Triviality rma_analyze_fn_same_names:
  MAP (\f. f.fn_name) functions' = MAP (\f. f.fn_name) functions /\
  EVERY (\f. fn_hidden_fmp_param f = NONE) functions /\
  EVERY (\f. fn_hidden_fmp_param f = NONE) functions' ==>
  rma_analyze_fn functions' st defs info f = rma_analyze_fn functions st defs info f
Proof
  strip_tac >>
  `!i nm h. (icf_invoke_layout functions' i = SOME (nm,h)) <=>
            (icf_invoke_layout functions i = SOME (nm,h))` by
    simp[icf_invoke_layout_decode_no_hidden, rma_find_name_present] >>
  `!i. icf_invoke_layout functions' i = icf_invoke_layout functions i` by
    (gen_tac >> Cases_on `icf_invoke_layout functions' i`
     >- (Cases_on `icf_invoke_layout functions i` >> simp[] >>
         PairCases_on `x` >>
         qpat_x_assum `!i nm h. _` (qspecl_then [`i`, `x0`, `x1`] mp_tac) >> simp[]) >>
     PairCases_on `x` >>
     qpat_x_assum `!i nm h. _` (qspecl_then [`i`, `x0`, `x1`] mp_tac) >> simp[]) >>
  simp[rma_analyze_fn_def, rma_handle_invoke_def]
QED

Theorem rma_readonly_support_after_replace:
  !C C' f f' fns'.
    ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
    EVERY (\g. fn_hidden_fmp_param g = NONE) C.ctx_functions /\
    MEM f C.ctx_functions /\
    replace_unique_function f.fn_name f' C.ctx_functions = SOME fns' /\
    C' = (C with ctx_functions := fns') /\
    fn_hidden_fmp_param f' = NONE /\
    fn_user_param_insts f' = fn_user_param_insts f /\
    icf_fn_meta_of_fn f' = icf_fn_meta_of_fn f /\
    (!k. rma_is_readonly (readonly_mem_analyze C) f.fn_name k ==>
      k < LENGTH
        (rma_analyze_fn C.ctx_functions (readonly_mem_analyze C)
          (fn_var_defs f') (collect_param_info (icf_fn_meta_of C) f) f') /\
      EL k
        (rma_analyze_fn C.ctx_functions (readonly_mem_analyze C)
          (fn_var_defs f') (collect_param_info (icf_fn_meta_of C) f) f')) ==>
    ALL_DISTINCT (MAP (\g. g.fn_name) C'.ctx_functions) /\
    !nm k. rma_is_readonly (readonly_mem_analyze C) nm k ==>
      ?g. MEM g C'.ctx_functions /\ g.fn_name = nm /\
        k < LENGTH
          (rma_analyze_fn C'.ctx_functions (readonly_mem_analyze C)
            (fn_var_defs g) (collect_param_info (icf_fn_meta_of C') g) g) /\
        EL k
          (rma_analyze_fn C'.ctx_functions (readonly_mem_analyze C)
            (fn_var_defs g) (collect_param_info (icf_fn_meta_of C') g) g)
Proof
  rpt gen_tac >> strip_tac >> qpat_x_assum `C' = _` SUBST_ALL_TAC >> simp[] >>
  `MAP (\g. g.fn_name) fns' = MAP (\g. g.fn_name) C.ctx_functions` by
    metis_tac[venomFnScheduleRunnerPropsTheory.replace_unique_function_name_order] >>
  `f'.fn_name = f.fn_name /\
   fns' = MAP (\g. if g.fn_name = f.fn_name then f' else g) C.ctx_functions` by
    metis_tac[o1FnScheduleDecompHelpersTheory.replace_unique_function_MAP] >>
  `EVERY (\g. fn_hidden_fmp_param g = NONE) fns'` by
    (fs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >> IF_CASES_TAC >> simp[]) >>
  `icf_fn_meta_of (C with ctx_functions := fns') = icf_fn_meta_of C` by
    (irule icf_fn_meta_of_cong >> simp_tac (srw_ss()) [ctx_fn_names_def] >>
     conj_tac >~ [`MAP icf_fn_meta_of_fn _ = _`]
     >- (simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >>
         simp[] >> rpt strip_tac >> IF_CASES_TAC >> simp[] >>
         rename1 `MEM g C.ctx_functions` >>
         `g = f` by metis_tac[MEM_EL, EL_MAP, ALL_DISTINCT_EL_IMP, LENGTH_MAP] >>
         simp[]) >>
     metis_tac[]) >>
  `collect_param_info (icf_fn_meta_of C) f' = collect_param_info (icf_fn_meta_of C) f` by
    (`FLOOKUP (icf_fn_meta_of C) f.fn_name = SOME (icf_fn_meta_of_fn f)` by
       (simp[icf_fn_meta_of_def] >> irule rma_canonical_lookup >> simp[]) >>
     simp[collect_param_info_def]) >>
  `!defs info g. rma_analyze_fn fns' (readonly_mem_analyze C) defs info g =
                 rma_analyze_fn C.ctx_functions (readonly_mem_analyze C) defs info g` by
    (rpt gen_tac >> irule rma_analyze_fn_same_names >> simp[]) >>
  simp[] >> rpt strip_tac >>
  drule_then strip_assume_tac rma_readonly_name_in_context >>
  rename1 `g.fn_name = nm` >>
  Cases_on `g.fn_name = f.fn_name`
  >- (qexists_tac `f'` >> simp[MEM_MAP] >>
      conj_tac >- (qexists_tac `f` >> simp[]) >> metis_tac[]) >>
  qexists_tac `g` >> simp[MEM_MAP] >>
  conj_tac >- (qexists_tac `g` >> simp[]) >>
  `?state. FLOOKUP (readonly_mem_analyze C) nm = SOME state /\
           rma_analyze_fn C.ctx_functions (readonly_mem_analyze C)
             (fn_var_defs g) (collect_param_info (icf_fn_meta_of C) g) g = state` by
    (fs[readonly_mem_analyze_def] >> metis_tac[rma_analyze_fn_equation]) >>
  fs[rma_is_readonly_iff]
QED

Triviality ricf_transform_readonly_invariant:
  keep fn /\
  (!ctx cur changed ctx' next.
    ctx.icf_dfg = dfg_build_function cur /\
    ctx.icf_functions = ctx_fns /\ ctx.icf_rma = rma /\ keep cur /\
    ricf_function_step rule ctx cur = SOME (changed,ctx',next) ==>
    ctx'.icf_dfg = dfg_build_function next /\
    ctx'.icf_functions = ctx_fns /\ ctx'.icf_rma = rma /\ keep next) /\
  (!cur. keep cur ==> out_ok cur) /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  out_ok fn'
Proof
  strip_tac >>
  qpat_x_assum `ricf_transform_function _ _ _ _ _ = SOME _` mp_tac >>
  PURE_REWRITE_TAC[readonlyInvokeCopyFwdDefsTheory.ricf_transform_function_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >> simp[] >- metis_tac[] >>
  rename1 `OWHILE guard advance start = SOME result` >>
  Cases_on `result` >> simp[] >>
  rename1 `OWHILE guard advance start = SOME (SOME final)` >>
  PairCases_on `final` >> simp[] >> strip_tac >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # icf_ctx # ir_function) option``]
    |> Q.INST [`P` |-> `OPTION_ALL (\(_,ctx,cur).
         ctx.icf_dfg = dfg_build_function cur /\
         ctx.icf_functions = ctx_fns /\ ctx.icf_rma = rma /\ keep cur)`]
    |> Q.SPECL [`guard`, `advance`, `start`]) >>
  impl_tac
  >- (simp[Abbr `start`, Abbr `advance`, icf_build_ctx_def, optionTheory.FORALL_OPTION, FORALL_PROD] >>
      rpt strip_tac >> qmatch_goalsub_rename_tac `ricf_function_step rule live cur` >>
      Cases_on `ricf_function_step rule live cur` >> simp[] >>
      rename1 `ricf_function_step _ _ _ = SOME next` >>
      PairCases_on `next` >> simp[] >> metis_tac[]) >>
  disch_then (qspec_then `SOME (final0,final1,final2)` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* Ordered scratch assumption. The live round trace must preserve its
   analysis context as well as the existing DFG tie. *)
Theorem ricf_transform_readonly_edit:
  fn_inst_ids_distinct fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  ?cur. ricf_readonly_function_edit ctx_fns rma fn cur /\
        (fn' = cur \/ fn' = clear_nops_function cur)
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ ricf_readonly_function_edit ctx_fns rma fn cur`,
    `out_ok` |-> `\out. ?cur. ricf_readonly_function_edit ctx_fns rma fn cur /\
                    (out = cur \/ out = clear_nops_function cur)`]
    ricf_transform_readonly_invariant)) >>
  first_assum (irule_at Any) >> simp[] >> conj_tac
  >- (rpt strip_tac >> qexists_tac `cur` >> simp[]) >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac readonlyInvokeCopyFwdLabelsTheory.ricf_step_readonly_edit >>
  gvs[] >~ [`fn_inst_ids_distinct next`]
  >- (qpat_assum `ricf_readonly_function_edit _ _ cur next`
        (assume_tac o MATCH_MP ricf_function_edit_ids o
         MATCH_MP ricf_readonly_function_edit_forget) >>
      `!g. fn_inst_ids_distinct g <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts g))` by
        simp[fn_inst_ids_distinct_def, fn_insts_def, venomInstIdsPropsTheory.fn_insts_blocks_map_id] >>
      fs[]) >>
  metis_tac[ricf_readonly_function_edit_trans]
QED

val forwarding_readonly_ready = ``\C.
  ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
  o1_ctx_shape_at ShapeO2 C /\
  EVERY (o1_fn_row 0) C.ctx_functions /\
  EVERY param_layout_ok C.ctx_functions /\
  EVERY (\g. fn_hidden_fmp_param g = NONE) C.ctx_functions``;

val forwarding_readonly_kept = ``\C D.
  !nm k. rma_is_readonly (readonly_mem_analyze C) nm k ==>
         rma_is_readonly (readonly_mem_analyze D) nm k``;

Triviality row0_no_hidden_fmp:
  o1_fn_row 0 f ==> fn_hidden_fmp_param f = NONE
Proof
  simp[o1_fn_row_def, fmpRestoreCheckTheory.pre_fmp_syntax_ok_def,
       fn_hidden_fmp_param_def, mem2varBlockSimHelpersTheory.FIND_NONE_EVERY] >>
  Cases_on `f.fn_blocks` >>
  simp[fn_entry_insts_def, entry_block_def, fn_insts_def, fn_insts_blocks_def,
       EVERY_MEM, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  strip_tac >> qx_gen_tac `i` >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> Cases_on `i.inst_opcode` >> simp[]
QED

Theorem lowered_return_buffer_operand_excludes_write_destinations:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts (addr:address) mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit ==>
  !func call r.
    MEM func unit.cu_context.ctx_functions /\ MEM call (fn_insts func) /\
    call.inst_opcode = INVOKE /\ 1 < LENGTH call.inst_operands /\
    EL 1 call.inst_operands = Var r /\
    icf_invoke_has_ret_buf (icf_fn_meta_of unit.cu_context)
      unit.cu_context.ctx_functions call ==>
    r IN alloca_roots func /\
    !i ops d. MEM i (fn_insts func) /\ mem_write_ops i = SOME ops /\
      ops.iao_ofst = Var d ==> d NOTIN pointer_derived_vars func {r}
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all_then (assume_tac o CONJUNCT1) o2_lowered_walk_input >>
  `EVERY (\f. EVERY (\i. i.inst_opcode <> FMP_PARAM) (fn_insts f))
    unit.cu_context.ctx_functions` by
    (qpat_assum `o1_source_unit_ok_at ShapeO2 unit` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1_source_unit_ok_at_def, raw_opcode_ok_def, EVERY_MEM] >>
     rpt strip_tac >> res_tac >> gvs[]) >>
  `EVERY (\f. fn_hidden_fmp_param f = NONE) unit.cu_context.ctx_functions` by
    (fs[EVERY_MEM, fn_hidden_fmp_param_def, fn_entry_insts_def,
        mem2varBlockSimHelpersTheory.FIND_NONE_EVERY] >>
     qx_gen_tac `f` >> strip_tac >>
     qpat_assum `!f. MEM f unit.cu_context.ctx_functions ==> _` drule >>
     Cases_on `f.fn_blocks` >>
     simp[entry_block_def, fn_insts_def, fn_insts_blocks_def, EVERY_MEM]) >>
  drule_all icf_invoke_has_ret_buf_decoded_callee >>
  disch_then (qx_choosel_then [`label`,`ops`,`callee`] strip_assume_tac) >>
  `?args. ops = Var r::args` by
    (qpat_assum `decode_invoke call = _` mp_tac >>
     Cases_on `call.inst_operands` >> fs[venomExecSemanticsTheory.decode_invoke_def] >>
     rename1 `call.inst_operands = head::tail` >>
     Cases_on `head` >> fs[] >> Cases_on `tail` >> gvs[]) >>
  qpat_x_assum `ops = _` SUBST_ALL_TAC >>
  drule_all m2v_lowered_return_buffer_package >> strip_tac >>
  qpat_x_assum `callee.fn_name = label` SUBST_ALL_TAC >>
  drule_all (BETA_RULE loweringInvokeIndexTheory.checked_writer_label_from_return_buffer_package) >>
  disch_tac >>
  drule_all_then ACCEPT_TAC (BETA_RULE loweringInvokeIndexTheory.checked_writer_return_buffer_operand)
QED

Triviality m2v_addr_member_alloca_root:
  fn_nonassign_outputs_single_def fn /\
  (!i. MEM i (fn_insts fn) ==> i.inst_opcode <> PHI) /\
  v IN alloca_roots fn /\ m2v_addr_member 0 fn ao v ==>
  v = ao
Proof
  simp[pointerConfinedDefsTheory.alloca_roots_def] >> strip_tac >>
  rename1 `inst_output root = SOME v` >>
  `root.inst_outputs = [v]` by fs[inst_output_def, AllCaseEqs()] >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [root]` by
    (qpat_assum `fn_nonassign_outputs_single_def fn`
       (qspecl_then [`root`,`v`] mp_tac o REWRITE_RULE
          [firstRepeatNonassignOutputsTheory.fn_nonassign_outputs_single_def_filter]) >>
     simp[]) >>
  `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = root` by
    (gen_tac >> strip_tac >>
     qpat_assum `FILTER _ _ = [root]` (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
     simp[MEM_FILTER]) >>
  `~is_sccp_foldable ALLOCA` by simp[sccpDefsTheory.is_sccp_foldable_def] >>
  qpat_x_assum `m2v_addr_member 0 fn ao v` mp_tac >>
  simp[Once m2v_addr_member_cases] >> strip_tac >> gvs[] >>
  res_tac >> gvs[]
QED

(* m2v_no_ret_buf_copy at the lowered unit. *)
Theorem m2v_no_ret_buf_copy_lowering:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit ==>
    EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [EVERY_MEM, m2v_no_ret_buf_copy_def] >>
  qx_gen_tac `fn` >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac lowered_return_buffer_operand_excludes_write_destinations >>
  `fn_nonassign_outputs_single_def fn` by
    (rewrite_tac [firstRepeatNonassignOutputsTheory.fn_nonassign_outputs_single_def_filter] >>
     Cases_on `deploy` >> gvs[]
     >- (drule (BETA_RULE loweringOutputFreshnessTheory.lowering_deploy_unique_nonassign_outputs) >>
         metis_tac[]) >>
     drule (BETA_RULE loweringOutputFreshnessTheory.lowering_runtime_unique_nonassign_outputs) >>
     metis_tac[]) >>
  `!j. MEM j (fn_insts fn) ==> j.inst_opcode <> PHI` by
    metis_tac[REWRITE_RULE [EVERY_MEM] o2WalkFirstPathScratchTheory.o2_lowered_src_code] >>
  `v = ao` by drule_all_then ACCEPT_TAC m2v_addr_member_alloca_root >>
  `inst_wf c` by
    metis_tac[unit_wf_def, venom_wf_def, fn_inst_wf_def,
              venomFnInstsProofsTheory.fn_insts_mem_block] >>
  `LENGTH rest = 2` by
    (qpat_x_assum `inst_wf c` mp_tac >> simp[inst_wf_def]) >>
  `?ops. mem_write_ops c = SOME ops /\ ops.iao_ofst = Var d` by
    (qpat_x_assum `LENGTH rest = 2` mp_tac >>
     simp[LENGTH_EQ_NUM_compute] >> strip_tac >>
     simp[memLocDefsTheory.mem_write_ops_def]) >>
  disch_tac >> drule_all m2v_lowered_mcopy_destination_derived >> strip_tac >>
  metis_tac[]
QED

Triviality forwarding_user_params:
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts g) =
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts f) ==>
  fn_user_param_insts g = fn_user_param_insts f
Proof
  `(\i. i.inst_opcode = PARAM /\ is_param_opcode i.inst_opcode) =
   (\i. i.inst_opcode = PARAM)` by
    (simp[FUN_EQ_THM, is_param_opcode_iff] >> metis_tac[]) >>
  disch_then (mp_tac o AP_TERM ``FILTER (\i : instruction. i.inst_opcode = PARAM)``) >>
  simp[fn_user_param_insts_def, FILTER_FILTER]
QED

Triviality forwarding_readonly_replace:
  ^forwarding_readonly_ready C /\ MEM f C.ctx_functions /\
  (g = ircf_transform_function (icf_fn_meta_of C) C.ctx_functions (readonly_mem_analyze C) f \/
   ricf_transform_function (icf_pin_block C.ctx_functions) (icf_fn_meta_of C)
     C.ctx_functions (readonly_mem_analyze C) f = SOME g) /\
  g.fn_call_abi = f.fn_call_abi /\
  replace_unique_function f.fn_name g C.ctx_functions = SOME fns' /\
  D = (C with ctx_functions := fns') ==>
  ^forwarding_readonly_ready D /\ ^forwarding_readonly_kept C D
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `o1_fn_shape_at ShapeO2 C f /\ o1_fn_row 0 f /\ param_layout_ok f` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `fn_inst_wf f /\ fn_inst_ids_distinct f` by fs[o1_fn_shape_at_def, wf_function_def] >>
  `o1_fn_shape_at ShapeO2 C g /\ o1_fn_row 0 g /\
   set (fn_ir_inst_ids g) SUBSET set (fn_ir_inst_ids f)` by
    metis_tac[BETA_RULE ircf_pre_walk_fn_shape, BETA_RULE ricf_pre_walk_fn_shape] >>
  `param_layout_ok g /\ fn_user_param_insts g = fn_user_param_insts f` by
    metis_tac[BETA_RULE forwardingParamLayoutTheory.ircf_transform_entry_params,
              BETA_RULE forwardingParamLayoutTheory.ricf_transform_entry_params,
              forwarding_user_params] >>
  `o1_ctx_shape_at ShapeO2 D` by
    (drule o1FnScheduleDecompHelpersTheory.replace_unique_function_MAP >> strip_tac >>
     fs[] >> irule o1_ctx_shape_at_MAP_replace >> simp[] >>
     fs[o1_ctx_shape_at_def, o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids,
        SUBSET_DEF] >>
     rpt strip_tac >>
     imp_res_tac MEM_EL >>
     metis_tac[o1PartialScheduleTheory.ALL_DISTINCT_FLAT_EL_disjoint, LENGTH_MAP, EL_MAP]) >>
  `EVERY (o1_fn_row 0) D.ctx_functions /\ EVERY param_layout_ok D.ctx_functions` by
    (drule o1FnScheduleDecompHelpersTheory.replace_unique_function_MAP >> strip_tac >>
     fs[EVERY_MEM] >> metis_tac[fnScheduleReplacePropsTheory.MEM_MAP_replace_fn]) >>
  `ALL_DISTINCT (MAP (\h. h.fn_name) D.ctx_functions) /\
   EVERY (\h. fn_hidden_fmp_param h = NONE) D.ctx_functions` by
    (conj_tac
     >- (drule venomFnScheduleRunnerPropsTheory.replace_unique_function_name_order >> simp[]) >>
     qpat_x_assum `D = _` SUBST_ALL_TAC >>
     fs[EVERY_MEM] >> metis_tac[row0_no_hidden_fmp]) >>
  asm_simp_tac bool_ss [] >>
  `icf_fn_meta_of_fn g = icf_fn_meta_of_fn f` by simp[icf_fn_meta_of_fn_def] >>
  `!k. rma_is_readonly (readonly_mem_analyze C) f.fn_name k ==>
     k < LENGTH (rma_analyze_fn C.ctx_functions (readonly_mem_analyze C)
       (fn_var_defs g) (collect_param_info (icf_fn_meta_of C) f) g) /\
     EL k (rma_analyze_fn C.ctx_functions (readonly_mem_analyze C)
       (fn_var_defs g) (collect_param_info (icf_fn_meta_of C) f) g)` by
    (gen_tac >> disch_tac >>
     mp_tac (REWRITE_RULE [GSYM readonly_mem_analyze_def]
       (Q.SPECL [`icf_fn_meta_of C`, `C`, `f`, `k`] rma_analyze_fn_equation)) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     fs[rma_is_readonly_iff]
     >- metis_tac[rma_analyze_fn_ircf_transform] >>
     drule_all_then strip_assume_tac ricf_transform_readonly_edit >>
     metis_tac[rma_analyze_fn_ricf_readonly_edit]) >>
  `fn_hidden_fmp_param g = NONE` by metis_tac[row0_no_hidden_fmp] >>
  mp_tac (Q.SPECL [`C`, `D`, `f`, `g`, `fns'`]
    rma_readonly_support_after_replace) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  mp_tac (Q.SPEC `D` readonly_mem_analyze_above_supported) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `readonly_mem_analyze C` mp_tac) >>
  impl_tac
  >- (rpt strip_tac >> qpat_x_assum `!nm k. rma_is_readonly _ nm k ==> _`
        (qspecl_then [`nm`, `k`] mp_tac) >> fs[rma_is_readonly_iff]) >>
  asm_rewrite_tac[]
QED

Theorem m2v_forwarding_readonly_step:
  !rp pass u sp f out fns'.
    MEM pass [CFP_Simple VP_InternalReturnCopyForwarding;
              CFP_Simple VP_ReadonlyInvokeArgCopyForwarding] /\
    ALL_DISTINCT (MAP (\g. g.fn_name) u.cu_context.ctx_functions) /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
    EVERY param_layout_ok u.cu_context.ctx_functions /\
    EVERY (\g. fn_hidden_fmp_param g = NONE) u.cu_context.ctx_functions /\
    fn_pass_step rp pass u sp f out /\
    replace_unique_function f.fn_name out.fpo_function
      u.cu_context.ctx_functions = SOME fns' ==>
    (pass = CFP_Simple VP_InternalReturnCopyForwarding ==>
      out.fpo_function =
      ircf_transform_function (icf_fn_meta_of u.cu_context)
        u.cu_context.ctx_functions (readonly_mem_analyze u.cu_context) f) /\
    (pass = CFP_Simple VP_ReadonlyInvokeArgCopyForwarding ==>
      ricf_transform_function (icf_pin_block u.cu_context.ctx_functions)
        (icf_fn_meta_of u.cu_context) u.cu_context.ctx_functions
        (readonly_mem_analyze u.cu_context) f = SOME out.fpo_function) /\
    !nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
      rma_is_readonly
        (readonly_mem_analyze (u.cu_context with ctx_functions := fns')) nm k
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM f u.cu_context.ctx_functions /\ out.fpo_function.fn_call_abi = f.fn_call_abi` by
    (fs[fn_pass_step_def, venomPassDispatcherTheory.fn_pass_effects_hold_def,
        venomPassDispatcherTheory.fn_abi_effect_holds_def] >>
     metis_tac[venomFnScheduleRunnerPropsTheory.lookup_unique_function_member]) >>
  `pass = CFP_Simple VP_InternalReturnCopyForwarding \/
   pass = CFP_Simple VP_ReadonlyInvokeArgCopyForwarding` by fs[] >>
  `((pass = CFP_Simple VP_InternalReturnCopyForwarding) ==>
      out.fpo_function = ircf_transform_function (icf_fn_meta_of u.cu_context)
        u.cu_context.ctx_functions (readonly_mem_analyze u.cu_context) f) /\
   ((pass = CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) ==>
      ricf_transform_function (icf_pin_block u.cu_context.ctx_functions)
        (icf_fn_meta_of u.cu_context) u.cu_context.ctx_functions
        (readonly_mem_analyze u.cu_context) f = SOME out.fpo_function)` by
    (fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def, optionTheory.OPTION_MAP_EQ_SOME] >>
     rpt strip_tac >> gvs[]) >>
  simp[] >> metis_tac[BETA_RULE forwarding_readonly_replace]
QED

Triviality forwarding_readonly_step_context:
  ^forwarding_readonly_ready u.cu_context /\
  MEM pass [CFP_Simple VP_InternalReturnCopyForwarding;
            CFP_Simple VP_ReadonlyInvokeArgCopyForwarding] /\
  fn_pass_step rp pass u a f out /\
  D = (u.cu_context with ctx_functions :=
    MAP (\g. if g.fn_name = f.fn_name then out.fpo_function else g)
      u.cu_context.ctx_functions) ==>
  out.fpo_function.fn_name = f.fn_name /\
  ^forwarding_readonly_ready D /\ ^forwarding_readonly_kept u.cu_context D
Proof
  BETA_TAC >> strip_tac >>
  `lookup_unique_function f.fn_name u.cu_context.ctx_functions = SOME f /\
   out.fpo_function.fn_name = f.fn_name /\
   out.fpo_function.fn_call_abi = f.fn_call_abi` by
    fs[fn_pass_step_def, venomPassDispatcherTheory.fn_pass_effects_hold_def,
       venomPassDispatcherTheory.fn_abi_effect_holds_def] >>
  `replace_unique_function f.fn_name out.fpo_function u.cu_context.ctx_functions =
   SOME D.ctx_functions` by
    (drule lookup_unique_function_FILTER >> simp[replace_unique_function_def]) >>
  drule_all_then strip_assume_tac m2v_forwarding_readonly_step >>
  mp_tac (Q.INST [`C` |-> `u.cu_context`, `g` |-> `out.fpo_function`,
    `fns'` |-> `D.ctx_functions`] (BETA_RULE forwarding_readonly_replace)) >>
  `MEM f u.cu_context.ctx_functions` by metis_tac[lookup_unique_function_member] >>
  impl_tac >- (fs[] >> metis_tac[]) >>
  simp[]
QED

Theorem m2v_forwarding_readonly_visit:
  !rp name u a v b.
    ALL_DISTINCT (MAP (\g. g.fn_name) u.cu_context.ctx_functions) /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
    EVERY param_layout_ok u.cu_context.ctx_functions /\
    EVERY (\g. fn_hidden_fmp_param g = NONE) u.cu_context.ctx_functions /\
    run_configured_fn_passes execute_configured_fn_pass rp
      [CFP_Simple VP_InternalReturnCopyForwarding;
       CFP_Simple VP_ReadonlyInvokeArgCopyForwarding] name u a = SOME (v,b) ==>
    ALL_DISTINCT (MAP (\g. g.fn_name) v.cu_context.ctx_functions) /\
    o1_ctx_shape_at ShapeO2 v.cu_context /\
    EVERY (o1_fn_row 0) v.cu_context.ctx_functions /\
    EVERY param_layout_ok v.cu_context.ctx_functions /\
    EVERY (\g. fn_hidden_fmp_param g = NONE) v.cu_context.ctx_functions /\
    !nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
      rma_is_readonly (readonly_mem_analyze v.cu_context) nm k
Proof
  rpt gen_tac >> strip_tac >>
  drule run_configured_fn_passes_success >> strip_tac >>
  `MEM fn u.cu_context.ctx_functions /\ fn.fn_name = name` by
    metis_tac[lookup_unique_function_member] >>
  `wf_function fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `labels = [] /\ data_relabels = []` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\(_ : ir_function). T`,
       `unit` |-> `u`, `supply` |-> `a`, `out` |-> `fn'`, `supply'` |-> `b`]
       forwarding_pair_passes)) >> simp[]) >>
  `MAP (\f. if f.fn_name = fn.fn_name then fn else f)
       u.cu_context.ctx_functions = u.cu_context.ctx_functions` by
     (drule o1FnScheduleDecompTheory.replace_fn_unique_id >>
      simp[o1FnScheduleDecompTheory.replace_fn_def]) >>
  qpat_x_assum `run_configured_fn_pass_fold _ _ (_::_::_) _ _ _ [] [] = _`
    (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      run_configured_fn_pass_fold_cons_step)) >>
  asm_simp_tac bool_ss [] >> simp[] >> strip_tac >>
  rename1 `fn_pass_step rp _ u a fn mid` >>
  `mid.fpo_function.fn_name = name` by fs[fn_pass_step_def] >>
  qpat_x_assum `run_configured_fn_pass_fold _ _ [_] _ _ _ _ _ = _`
    (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      run_configured_fn_pass_fold_cons_step)) >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  rename1 `fn_pass_step rp _ mid_unit mid.fpo_supply mid.fpo_function last` >>
  `^forwarding_readonly_ready mid_unit.cu_context /\
   ^forwarding_readonly_kept u.cu_context mid_unit.cu_context` by
    (BETA_TAC >>
     mp_tac (BETA_RULE (Q.INST [`D` |-> `mid_unit.cu_context`, `u` |-> `u`,
       `pass` |-> `CFP_Simple VP_InternalReturnCopyForwarding`, `out` |-> `mid`,
       `rp` |-> `rp`, `a` |-> `a`, `f` |-> `fn`]
       forwarding_readonly_step_context)) >> simp[]) >>
  `fn' = last.fpo_function` by fs[run_configured_fn_pass_fold_def] >>
  `v.cu_context = (u.cu_context with ctx_functions := fns)` by
    gvs[no_ctor_empty_label_map, unitLabelMapTheory.apply_unit_data_relabels_def] >>
  `v.cu_context = (mid_unit.cu_context with ctx_functions :=
     MAP (\g. if g.fn_name = mid.fpo_function.fn_name then last.fpo_function else g)
       mid_unit.cu_context.ctx_functions)` by
    (drule replace_unique_function_MAP >> strip_tac >>
     simp[MAP_MAP_o, combinTheory.o_DEF, venom_context_component_equality] >>
     irule MAP_CONG >> simp[] >>
     rpt strip_tac >> IF_CASES_TAC >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`D` |-> `v.cu_context`, `u` |-> `mid_unit`,
    `pass` |-> `CFP_Simple VP_ReadonlyInvokeArgCopyForwarding`, `out` |-> `last`,
    `a` |-> `mid.fpo_supply`, `f` |-> `mid.fpo_function`]
     forwarding_readonly_step_context)) >>
  impl_tac >- gvs[] >>
  strip_tac >> fs[] >> metis_tac[]
QED

(* The forwarding pair: a position marked readonly stays marked. *)
Theorem m2v_forwarding_stage_readonly:
  !rp u sp u' sp'.
    walk_input_invariant u sp /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
    EVERY param_layout_ok u.cu_context.ctx_functions /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      u sp = SOME (u',sp') /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts u.cu_context.ctx_functions)) ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
           rma_is_readonly (readonly_mem_analyze u'.cu_context) nm k
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT (MAP (\g. g.fn_name) u.cu_context.ctx_functions)` by
    fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  `EVERY (\g. fn_hidden_fmp_param g = NONE) u.cu_context.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[row0_no_hidden_fmp]) >>
  mp_tac (BETA_RULE (Q.INST [`holds` |-> `\(v : compilation_unit) (b : ir_supply).
      ^forwarding_readonly_ready v.cu_context /\
      ^forwarding_readonly_kept u.cu_context v.cu_context`,
    `passes` |-> `[CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`,
    `unit` |-> `u`, `s` |-> `sp`, `out` |-> `u'`, `s'` |-> `sp'`]
    run_pipeline_stage_mapped_invariant)) >>
  impl_tac
  >- (simp[] >> rpt gen_tac >> strip_tac >>
      drule_all_then strip_assume_tac m2v_forwarding_readonly_visit >>
      simp[] >> metis_tac[]) >>
  simp[]
QED

(* The store line through the whole pre-walk run and the prune. *)
Theorem m2v_pin_walk_store_line_carry:
  !deploy mods exps rp runtime_bc unit layouts (addr:address) art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    (!fn. MEM fn unit.cu_context.ctx_functions ==>
          LENGTH (fn_insts fn) < dimword (:256)) /\
    m2v_store_line_pre_walk unit.cu_context ==>
    m2v_store_line_pre_walk
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac run_pipeline_stages_cons_success >>
  rename1 `run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) unit _ = SOME (cfg,sc)` >>
  drule_then strip_assume_tac run_pipeline_stages_cons_success >>
  rename1 `run_pipeline_stage rp _ cfg sc = SOME (fwd,sf)` >>
  drule_then strip_assume_tac run_pipeline_stages_cons_success >>
  rename1 `run_pipeline_stage rp _ fwd sf = SOME (ready,sr)` >>
  drule_then strip_assume_tac run_pipeline_stages_cons_success >>
  rename1 `run_pipeline_stage rp (PS_InlineFunctions threshold) ready sr = SOME (inl,si)` >>
  qpat_x_assum `run_pipeline_stages rp [PS_DiscardAnalyses] _ _ = _` mp_tac >>
  simp[run_pipeline_stages_def,run_pipeline_stage_discard] >> strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule lower_vyper_unit_param_layout_ok >> strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions /\ EVERY fn_inst_wf unit.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `m2v_store_line_pre_walk cfg.cu_context` by
    (mp_tac (Q.SPECL [`rp`,`unit`,`init_ir_supply unit`,`cfg`,`sc`]
       m2v_store_line_pre_walk_simplify_cfg) >> asm_rewrite_tac[] >>
     impl_tac >- (rpt strip_tac >> metis_tac[m2v_ctx_guard_back_simplify_cfg]) >> simp[]) >>
  mp_tac (BETA_RULE (Q.SPECL [`K T`,`rp`,`unit`,`init_ir_supply unit`,`cfg`,`sc`]
     o2_simplify_cfg_walk_input_with)) >> simp[combinTheory.K_DEF] >>
  strip_tac >>
  qpat_x_assum `cfg.cu_context.ctx_functions = MAP simplify_cfg_fn _` kall_tac >>
  `EVERY (\inst. inst.inst_opcode <> PHI) (FLAT (MAP fn_insts cfg.cu_context.ctx_functions))` by
    fs[EVERY_FLAT, EVERY_MAP] >>
  `EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions` by
    metis_tac[m2v_no_ret_buf_copy_lowering] >>
  drule_all m2v_no_ret_buf_copy_simplify_cfg >> strip_tac >>
  drule_all m2v_return_site_lowering >> strip_tac >>
  `EVERY (\f. m2v_return_site_fact f /\ fn_defs_reach_uses f) unit.cu_context.ctx_functions` by
    fs[unit_defs_reach_uses_def,EVERY_CONJ] >>
  `EVERY (m2v_return_site_fact) cfg.cu_context.ctx_functions` by
    (drule_all m2v_return_site_simplify_cfg_stage >> simp[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (m2v_return_size_line 0) cfg.cu_context.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[m2v_return_site_size_line]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by fs[unit_wf_def,unit_labels_wf_namespace] >>
  `EVERY param_layout_ok cfg.cu_context.ctx_functions` by
    (mp_tac (Q.INST [`sh` |-> `ShapeO2`,`rpolicy` |-> `rp`,`out` |-> `cfg`,
      `supply` |-> `sc`] run_pre_walk_simplify_cfg_param_layout_ok) >> simp[]) >>
  mp_tac (Q.SPECL [`rp`,`cfg`,`sc`,`fwd`,`sf`] m2v_forwarding_stage_readonly) >>
  asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `wm = \nm. {k | ~rma_is_readonly (readonly_mem_analyze fwd.cu_context) nm k}` >>
  `!nm k. rma_is_readonly (readonly_mem_analyze cfg.cu_context) nm k ==> k NOTIN wm nm` by
    (simp[Abbr `wm`] >> metis_tac[]) >>
  `!f ao. m2v_ctx_guard wm cfg.cu_context f ao ==>
          m2v_ctx_guard (\nm. {k | ~rma_is_readonly (readonly_mem_analyze cfg.cu_context) nm k})
            cfg.cu_context f ao` by
    (simp[Abbr `wm`,m2v_ctx_guard_def,m2v_mutable_arg_guard_def] >>
     qpat_x_assum `!nm k. rma_is_readonly _ nm k ==> rma_is_readonly _ nm k` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `m2v_store_line_pre_walk_at wm cfg.cu_context` by
    (qpat_x_assum `m2v_store_line_pre_walk cfg.cu_context` mp_tac >>
     simp_tac bool_ss [m2v_store_line_pre_walk_def,m2v_store_line_pre_walk_at_def,
       EVERY_MEM,m2v_store_line_ctx_def] >>
     qpat_x_assum `!f ao. m2v_ctx_guard _ _ f ao ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  mp_tac (Q.SPECL [`rp`,`cfg`,`sc`,`fwd`,`sf`,`wm`] m2v_store_line_forwarding_stage) >>
  asm_rewrite_tac[] >> strip_tac >>
  `m2v_store_line_pre_walk fwd.cu_context` by fs[m2v_store_line_pre_walk_def,Abbr `wm`] >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) = SOME (cfg,sc)` by
    fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by simp[o1_contract_simplify_cfg_pre_walk] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)) unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >> irule simplify_cfg_fn_ok_no_phi >> fs[EVERY_MEM,unit_defs_reach_uses_def] >> metis_tac[]) >>
  qabbrev_tac `P = \nm. set (ctx_ptr_param_list unit.cu_context nm)` >>
  qabbrev_tac `W0 : string -> num set = \nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
    (functionInlinerContract$reachable_ctx unit.cu_context with ctx_functions updated_by MAP reachable_fn) nm) INTER P nm` >>
  `EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) unit.cu_context.ctx_functions` by
    (simp[Abbr `P`,EVERY_MEM] >> metis_tac[o2_lowered_fn_ptr_ok]) >>
  `EVERY (\fn. no_ptr_eq P fn /\ no_ptr_eq P (reachable_fn fn)) unit.cu_context.ctx_functions` by
    (simp[Abbr `P`,EVERY_MEM] >> metis_tac[o2_lowered_no_ptr_eq]) >>
  drule_all scfg_fn_ptr_ok_o1 >> strip_tac >>
  drule simplify_cfg_stage_no_ptr_eq >> disch_then (qspecl_then [`ShapeO1`,`P`] mp_tac) >>
  simp[o1_ctx_shape_at_o1] >> strip_tac >>
  `EVERY pre_fmp_syntax_ok cfg.cu_context.ctx_functions` by fs[o1_fn_row_def,EVERY_MEM] >>
  drule_all o2_pair_src_code >> strip_tac >>
  `EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) fwd.cu_context.ctx_functions` by metis_tac[] >>
  `ready.cu_context = fwd.cu_context` by
    (irule o2_dret_identity >> fs[EVERY_MEM] >> metis_tac[]) >>
  `m2v_store_line_pre_walk ready.cu_context` by simp[] >>
  drule_all o2_forwarding_stage_shape >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 ready.cu_context` by simp[] >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) ready.cu_context.ctx_functions)` by
    fs[o1_ctx_shape_at_def,ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def] >>
  `m2v_store_line_pre_walk (functionInlinerContract$reachable_ctx ready.cu_context)` by
    (irule m2v_store_line_pre_walk_reachable >> asm_rewrite_tac[] >>
     ACCEPT_TAC readonly_mem_analyze_above_supported) >>
  drule_all o2_pair_no_ptr_eq >> strip_tac >>
  `inline_ptr_ok P W0 (functionInlinerContract$reachable_ctx cfg.cu_context)` by
    (drule_all o2_lowered_inline_ptr_ok >> strip_tac >>
     mp_tac (Q.SPECL [`rp`,`unit`,`init_ir_supply unit`,`cfg`,`sc`,`P`,`W0`]
       o2_simplify_cfg_inline_ptr_ok) >> asm_rewrite_tac[] >>
     fs[Abbr `P`, Abbr `W0`]) >>
  mp_tac (Q.ISPECL [`deploy:bool`,`mods:(num option # toplevel list) list`,`exps:(string # num) list`,`rp:resolved_compiler_policy`,
    `runtime_bc:word8 list`,`unit:compilation_unit`,`layouts:(address # ((num option # string) # num) list # ((num option # string) # num) list) list`,`addr:address`,`art:contract_type_artifact`,`cfg:compilation_unit`,`sc:ir_supply`]
    o2_scfg_iso_row) >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.ISPECL [`deploy:bool`,`mods:(num option # toplevel list) list`,`exps:(string # num) list`,`rp:resolved_compiler_policy`,
    `runtime_bc:word8 list`,`unit:compilation_unit`,`layouts:(address # ((num option # string) # num) list # ((num option # string) # num) list) list`,`addr:address`,`art:contract_type_artifact`,`cfg:compilation_unit`,`sc:ir_supply`]
    o2_scfg_all_reachable) >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.ISPECL [`deploy:bool`,`mods:(num option # toplevel list) list`,`exps:(string # num) list`,`rp:resolved_compiler_policy`,
    `runtime_bc:word8 list`,`unit:compilation_unit`,`layouts:(address # ((num option # string) # num) list # ((num option # string) # num) list) list`,`addr:address`,`art:contract_type_artifact`,`cfg:compilation_unit`,`sc:ir_supply`]
    o2_scfg_outputs_single) >> asm_rewrite_tac[] >> strip_tac >>
  `!nm k. rma_is_readonly (readonly_mem_analyze cfg.cu_context) nm k ==> k NOTIN W0 nm` by
    (mp_tac (Q.ISPECL [`deploy:bool`,`mods:(num option # toplevel list) list`,`exps:(string # num) list`,`rp:resolved_compiler_policy`,
       `runtime_bc:word8 list`,`unit:compilation_unit`,`layouts:(address # ((num option # string) # num) list # ((num option # string) # num) list) list`,`addr:address`,`art:contract_type_artifact`,`cfg:compilation_unit`,`sc:ir_supply`]
       o2_scfg_readonly_outside_lowered_w) >> impl_tac >- asm_rewrite_tac[] >> simp[Abbr `P`,Abbr `W0`]) >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
     scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\ fn_inst_wf fn) cfg.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `inline_ptr_ok P W0 (functionInlinerContract$reachable_ctx ready.cu_context)` by
    (simp[] >> mp_tac (Q.SPECL [`rp`,`cfg`,`sc`,`fwd`,`sf`,`P`,`W0`]
       o2_pair_inline_ptr_ok) >> asm_rewrite_tac[] >> fs[Abbr `P`,EVERY_CONJ] >>
     impl_tac >- (qpat_x_assum `!fn. _ ==> dalloca_roots_isolated _ fn /\ _` mp_tac >>
                   POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >> simp[]) >>
  mp_tac (Q.INST [`u` |-> `unit`,`u'` |-> `cfg`,`s` |-> `init_ir_supply unit`,`s'` |-> `sc`]
    scfg_inst_count_bound) >> asm_rewrite_tac[] >> strip_tac >>
  `!f g. wf_function g /\ set (fn_ir_inst_ids g) SUBSET set (fn_ir_inst_ids f) ==>
         LENGTH (fn_insts g) <= LENGTH (fn_insts f)` by
    (rpt strip_tac >>
     `ALL_DISTINCT (fn_ir_inst_ids g)` by fs[wf_function_def,fn_inst_ids_distinct_ir_ids] >>
     `LENGTH (fn_ir_inst_ids g) <= LENGTH (fn_ir_inst_ids f)` by
       (irule distinct_members_length_le >> fs[EVERY_MEM,SUBSET_DEF]) >>
     fs[fn_ir_inst_ids_def,GSYM rtaSupplyProofsTheory.fn_insts_blocks_inst_ids,GSYM fn_insts_def]) >>
  `EVERY (\fn. LENGTH (fn_insts fn) < dimword (:256)) fwd.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST [`unit` |-> `cfg`,`out` |-> `fwd`,`supply` |-> `sc`,
       `supply'` |-> `sf`,`P` |-> `\fn. LENGTH (fn_insts fn) < dimword (:256)`]
       o2_forwarding_stage_shape_with)) >> asm_rewrite_tac[] >> impl_tac
     >- (conj_tac >- fs[EVERY_MEM] >> conj_tac >> rpt strip_tac
         >- (rename1 `LENGTH (fn_insts (ircf_transform_function meta fns rma src)) < _` >>
             mp_tac (BETA_RULE (Q.INST [`ctx` |-> `cfg.cu_context`,`f` |-> `src`,`meta` |-> `meta`,
                `fns` |-> `fns`,`rma` |-> `rma`] ircf_pre_walk_fn_shape)) >> asm_rewrite_tac[] >> strip_tac >>
             `LENGTH (fn_insts (ircf_transform_function meta fns rma src)) <= LENGTH (fn_insts src)` by
               (qpat_x_assum `!f g. wf_function g /\ _ ==> _` irule >> fs[o1_fn_shape_at_def]) >>
             decide_tac)
         >> rename1 `ricf_transform_function rule meta fns rma src = SOME dst` >>
            mp_tac (BETA_RULE (Q.INST [`ctx` |-> `cfg.cu_context`,`f` |-> `src`,`meta` |-> `meta`,
              `fns` |-> `fns`,`rma` |-> `rma`,`rule` |-> `rule`,`g` |-> `dst`] ricf_pre_walk_fn_shape)) >>
            asm_rewrite_tac[] >> strip_tac >>
            `LENGTH (fn_insts dst) <= LENGTH (fn_insts src)` by
              (qpat_x_assum `!f g. wf_function g /\ _ ==> _` irule >> fs[o1_fn_shape_at_def]) >>
            decide_tac) >> simp[]) >>
  mp_tac (Q.ISPECL [`deploy:bool`,`mods:(num option # toplevel list) list`,`exps:(string # num) list`,`rp:resolved_compiler_policy`,
    `runtime_bc:word8 list`,`unit:compilation_unit`,`layouts:(address # ((num option # string) # num) list # ((num option # string) # num) list) list`,`addr:address`,`art:contract_type_artifact`,
    `cfg:compilation_unit`,`sc:ir_supply`,`fwd:compilation_unit`,`sf:ir_supply`,`ready:compilation_unit`,`sr:ir_supply`]
    o2_pre_walk_stage_code) >> impl_tac >- (asm_rewrite_tac[] >> fs[EVERY_MEM]) >> strip_tac >>
  `inliner_scoped_input_guard ready.cu_context` by
    (qpat_x_assum `inliner_input_guard ready.cu_context` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[inliner_input_guard_def,functionInlinerScopedGuardTheory.inliner_scoped_input_guard_def,EVERY_MEM] >>
     metis_tac[SIMP_RULE bool_ss [EVERY_MEM]
       functionInlinerRestoreDisciplineTheory.inl_restore_discipline_no_setfmp]) >>
  mp_tac (Q.ISPECL [`deploy:bool`,`mods:(num option # toplevel list) list`,`exps:(string # num) list`,`rp:resolved_compiler_policy`,
    `runtime_bc:word8 list`,`unit:compilation_unit`,`layouts:(address # ((num option # string) # num) list # ((num option # string) # num) list) list`,`addr:address`,`art:contract_type_artifact`,
    `cfg:compilation_unit`,`sc:ir_supply`,`fwd:compilation_unit`,`sf:ir_supply`,`ready:compilation_unit`,`sr:ir_supply`]
    o2_pre_inline_defs_reach_uses) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY (o2_ptr_ok P) unit.cu_context.ctx_functions /\
   EVERY (o2_ptr_ok P) cfg.cu_context.ctx_functions /\
   EVERY (o2_ptr_ok P) fwd.cu_context.ctx_functions` by
    (fs[EVERY_MEM,fmp_free_ctx_def] >> rpt strip_tac >> irule fn_ptr_ok_o2 >> metis_tac[]) >>
  `EVERY (\fn. fn_defs_reach_uses fn /\ o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
         ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn)) ready.cu_context.ctx_functions` by
    (fs[EVERY_MEM,EVERY_CONJ,fmp_free_ctx_def, o1_ctx_shape_at_def, o1_fn_shape_at_def] >> rpt strip_tac >>
     metis_tac[fn_ptr_ok_o2,fn_ptr_ok_ptr_defs_ok,functionInlinerSitePtrTheory.inline_pruned_pre_fmp_syntax_ok]) >>
  `EVERY wf_function cfg.cu_context.ctx_functions /\ EVERY fn_inst_wf cfg.cu_context.ctx_functions /\
   EVERY fn_inst_wf ready.cu_context.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `EVERY (m2v_ptr_compare_confined P) unit.cu_context.ctx_functions` by
    (simp[Abbr `P`] >> drule_all m2v_ptr_compare_confined_lowering >> simp[]) >>
  `EVERY (m2v_ptr_compare_confined P) cfg.cu_context.ctx_functions` by
    (mp_tac (Q.SPECL [`rp`,`unit`,`init_ir_supply unit`,`cfg`,`sc`,`P`]
       m2v_ptr_compare_confined_simplify_cfg) >> impl_tac >- fs[EVERY_MEM] >> simp[]) >>
  `EVERY (m2v_ptr_compare_confined P) fwd.cu_context.ctx_functions` by
    (mp_tac (Q.SPECL [`rp`,`cfg`,`sc`,`fwd`,`sf`,`P`]
       m2v_ptr_compare_confined_forwarding) >> impl_tac >- fs[EVERY_MEM] >> simp[]) >>
  `EVERY (m2v_ptr_compare_confined P) (functionInlinerContract$reachable_ctx ready.cu_context).ctx_functions` by
    (simp[functionInlinerContractTheory.reachable_ctx_def,EVERY_MEM,MEM_FILTER] >> fs[EVERY_MEM]) >>
  `!nm. W0 nm SUBSET P nm` by simp[Abbr `W0`] >>
  simp[o2SeedRowsScratchTheory.prune_unit_fcg_unreachable_reachable_ctx] >>
  mp_tac (Q.SPECL [`rp`,`threshold`,`ready`,`sr`,`inl`,`si`,`P`,`W0`]
    m2v_store_line_pre_walk_inline) >> asm_rewrite_tac[readonly_mem_analyze_above_supported] >>
  impl_tac >- ACCEPT_TAC rma_analyze_fn_table_monotone >> simp[]
QED
