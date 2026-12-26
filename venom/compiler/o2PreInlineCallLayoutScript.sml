Theory o2PreInlineCallLayout
Ancestors
  o2SimplifyCfgWalkInput o2WalkInputRankStatements o2WalkInputInvariant o2PassContract
  simplifyCfgParamPrefix functionInlinerDefs functionInlinerContract functionInlinerSiteShape
  callLayoutDefs paramLayout venomCompilerWf venomInst venomWf venomExecSemantics
  venomPipelineRunner venomPassDispatcher fcgDefs list pred_set
  o2WalkInputStatements o2PreWalkSingleWriters o2SimplifyCfgPreWalkFn
  o2UnitShapeDefs o2ForwardingWalkInput o2ForwardingFnShape forwardingParamLayout string
  venomFnInstsProofs

val entry_params = ``\f. FILTER (\i. is_param_opcode i.inst_opcode) (callLayoutDefs$fn_entry_insts f)``

val inline_call_layout = ``\(u : compilation_unit).
  EVERY param_layout_ok (reachable_ctx u.cu_context).ctx_functions /\
  !caller inst callee args.
    MEM caller (reachable_ctx u.cu_context).ctx_functions /\
    MEM inst (fn_insts caller) /\
    MEM callee (reachable_ctx u.cu_context).ctx_functions /\
    inst.inst_opcode = INVOKE /\ inst.inst_operands = Label callee.fn_name :: args ==>
    LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH (^entry_params callee) /\
    IS_SOME (fn_retpc_param callee) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts callee)``

Triviality reachable_fn_names_membership:
  MEM f ctx.ctx_functions /\ MEM f.fn_name (ctx_fn_names (reachable_ctx ctx)) ==>
  MEM f (reachable_ctx ctx).ctx_functions
Proof
  simp[ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality reachable_subnames_member:
  set (ctx_fn_names (reachable_ctx new)) SUBSET set (ctx_fn_names (reachable_ctx old)) /\
  MEM f (reachable_ctx new).ctx_functions ==>
  MEM f new.ctx_functions /\ MEM f.fn_name (ctx_fn_names (reachable_ctx old))
Proof
  simp[SUBSET_DEF, reachable_ctx_def, ctx_fn_names_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Triviality entry_params_retpc:
  ^entry_params f = ^entry_params g ==> fn_retpc_param f = fn_retpc_param g
Proof
  BETA_TAC >> simp[fn_retpc_param_def] >> strip_tac >>
  `!xs : instruction list.
    FIND (\i. i.inst_opcode = RETPC_PARAM) (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
    FIND (\i. i.inst_opcode = RETPC_PARAM) xs` by
    (Induct >> simp[FIND_thm] >> gen_tac >>
     Cases_on `h.inst_opcode` >> simp[is_param_opcode_def, FIND_thm]) >>
  qpat_x_assum `FILTER _ _ = FILTER _ _`
    (mp_tac o AP_TERM ``FIND (\i : instruction. i.inst_opcode = RETPC_PARAM)``) >>
  simp[]
QED

val callee_origins = ``\old new.
  !f. MEM f (reachable_ctx new).ctx_functions ==>
    ?g. MEM g (reachable_ctx old).ctx_functions /\ g.fn_name = f.fn_name /\
        param_layout_ok f /\ ^entry_params f = ^entry_params g /\
        (!n. EVERY (\i. raw_return_user_arity i = SOME n) (fn_return_insts g) ==>
             EVERY (\i. raw_return_user_arity i = SOME n) (fn_return_insts f))``

val caller_origins = ``\old new.
  !f j name args. MEM f (reachable_ctx new).ctx_functions /\ MEM j (fn_insts f) /\
    j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
    ?g i old_args. MEM g (reachable_ctx old).ctx_functions /\ MEM i (fn_insts g) /\
      i.inst_opcode = INVOKE /\ i.inst_operands = Label name :: old_args /\
      LENGTH args = LENGTH old_args /\ j.inst_outputs = i.inst_outputs``

Triviality inline_call_layout_from_origins:
  ^inline_call_layout unit /\ ^callee_origins unit.cu_context out.cu_context /\
  ^caller_origins unit.cu_context out.cu_context ==>
  ^inline_call_layout out
Proof
  BETA_TAC >> strip_tac >> conj_tac >- (simp[EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!f. MEM f (reachable_ctx out.cu_context).ctx_functions ==> _`
    (qspec_then `callee` (strip_assume_tac o UNDISCH)) >>
  qpat_assum `!f j name args. _ ==> _`
    (qspecl_then [`caller`, `inst`, `callee.fn_name`, `args`] mp_tac) >>
  simp[] >> disch_then (qx_choosel_then [`old_caller`, `old_inst`, `old_args`] strip_assume_tac) >>
  qpat_assum `!caller inst callee args. _ ==> _`
    (qspecl_then [`old_caller`, `old_inst`, `g`, `old_args`] mp_tac) >>
  simp[rotate_invoke_ops_def] >>
  `fn_retpc_param callee = fn_retpc_param g` by
    metis_tac[BETA_RULE entry_params_retpc] >>
  simp[]
QED

Theorem o2_simplify_cfg_inline_call_layout:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  ^inline_call_layout unit /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit supply = SOME (out,supply') ==>
  ^inline_call_layout out
Proof
  BETA_TAC >> strip_tac >>
  drule_all o2_simplify_cfg_stage_call_arity_origins >> strip_tac >>
  `set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  `!f. MEM f (reachable_ctx out.cu_context).ctx_functions ==>
       MEM f out.cu_context.ctx_functions /\
       MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by
    metis_tac[reachable_subnames_member] >>
  `ALL_DISTINCT (unit_label_namespace unit) /\ ctx_wf unit.cu_context` by
    fs[walk_input_invariant_def, unit_labels_wf_def] >>
  mp_tac (BETA_RULE (Q.INST
    [`scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
     `params` |-> `\name. ^entry_params (THE (lookup_function name unit.cu_context.ctx_functions))`,
     `s` |-> `supply`, `s'` |-> `supply'`]
    run_pre_walk_simplify_cfg_scoped_entry_params)) >>
  simp[] >> impl_tac
  >- (simp[Once EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >> conj_tac
      >- (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
      strip_tac >>
      `lookup_function f.fn_name unit.cu_context.ctx_functions = SOME f` by
        metis_tac[ctx_wf_lookup_function_self] >>
      fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
      metis_tac[reachable_fn_names_membership]) >>
  strip_tac >>
  `^callee_origins unit.cu_context out.cu_context` by
    (BETA_TAC >> qx_gen_tac `f` >> strip_tac >>
      `MEM f out.cu_context.ctx_functions /\
       MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by metis_tac[] >>
      fs[EVERY_MEM] >>
      qpat_assum `!f. MEM f out.cu_context.ctx_functions ==> ?old. _`
        (qspec_then `f` (strip_assume_tac o UNDISCH)) >>
      qexists_tac `old` >>
      `MEM old (reachable_ctx unit.cu_context).ctx_functions` by
        metis_tac[reachable_fn_names_membership] >>
      `lookup_function f.fn_name unit.cu_context.ctx_functions = SOME old` by
        metis_tac[ctx_wf_lookup_function_self] >>
      simp[] >> metis_tac[]) >>
  `^caller_origins unit.cu_context out.cu_context` by
    (BETA_TAC >> map_every qx_gen_tac [`f`, `j`, `name`, `args`] >> strip_tac >>
     `MEM f out.cu_context.ctx_functions /\
      MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by metis_tac[] >>
     fs[EVERY_MEM] >>
     qpat_assum `!f. MEM f out.cu_context.ctx_functions ==> ?old. _`
       (qspec_then `f` (strip_assume_tac o UNDISCH)) >>
     qexistsl_tac [`old`, `j`, `args`] >> simp[] >>
     metis_tac[reachable_fn_names_membership]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST [`unit` |-> `unit`, `out` |-> `out`]
    inline_call_layout_from_origins)) >>
  asm_rewrite_tac[] >>
  disch_then (fn th => REWRITE_TAC [CONJUNCT1 th] >>
    map_every qx_gen_tac [`caller`, `inst`, `callee`, `args`] >> strip_tac >>
    mp_tac (Q.SPECL [`caller`, `inst`, `callee`, `args`] (CONJUNCT2 th)) >>
    asm_rewrite_tac[])
QED

val scoped_entry_layout = ``\f.
  MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context)) ==>
  param_layout_ok f /\
  ^entry_params f = ^entry_params (THE (lookup_function f.fn_name unit.cu_context.ctx_functions))``

val forwarding_pair = ``[CFP_Simple VP_InternalReturnCopyForwarding;
                           CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Triviality o2_forwarding_stage_reachable_entry_layout:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
  EVERY param_layout_ok (reachable_ctx unit.cu_context).ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply = SOME (out,supply') ==>
  EVERY ^scoped_entry_layout out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^scoped_entry_layout`]
    o2_forwarding_stage_shape_with)) >>
  simp[] >> impl_tac
  >- (rpt conj_tac
      >- (simp[Once EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >> strip_tac >>
          `lookup_function f.fn_name unit.cu_context.ctx_functions = SOME f` by
            metis_tac[o1_ctx_shape_at_def, ctx_wf_lookup_function_self] >>
          simp[] >> fs[EVERY_MEM] >> metis_tac[reachable_fn_names_membership])
      >- (rpt gen_tac >> strip_tac >>
          drule_all (BETA_RULE ircf_pre_walk_fn_shape) >> strip_tac >>
          simp[] >> strip_tac >> metis_tac[BETA_RULE ircf_transform_entry_params]) >>
      rpt gen_tac >> strip_tac >>
      drule_all (BETA_RULE ricf_pre_walk_fn_shape) >> strip_tac >>
      simp[] >> strip_tac >> metis_tac[BETA_RULE ricf_transform_entry_params]) >>
  simp[]
QED

Theorem o2_forwarding_inline_call_layout:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\ ^inline_call_layout unit /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply = SOME (out,supply') ==>
  ^inline_call_layout out
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE o2_forwarding_stage_call_arity_origins) >> strip_tac >>
  drule_all (BETA_RULE o2_forwarding_stage_reachable_entry_layout) >> strip_tac >>
  `set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`passes` |-> `^forwarding_pair`] o2_pre_inline_stage_reachable_names) >> simp[]) >>
  `!f. MEM f (reachable_ctx out.cu_context).ctx_functions ==>
       MEM f out.cu_context.ctx_functions /\
       MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by
    metis_tac[reachable_subnames_member] >>
  `^callee_origins unit.cu_context out.cu_context` by
    (BETA_TAC >> qx_gen_tac `f` >> strip_tac >>
     `MEM f out.cu_context.ctx_functions /\
      MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by metis_tac[] >>
     fs[EVERY_MEM] >>
     qpat_assum `!f. MEM f out.cu_context.ctx_functions ==> ?old. _`
       (qspec_then `f` (strip_assume_tac o UNDISCH)) >>
     qexists_tac `old` >>
     `MEM old (reachable_ctx unit.cu_context).ctx_functions` by
       metis_tac[reachable_fn_names_membership] >>
     `lookup_function f.fn_name unit.cu_context.ctx_functions = SOME old` by
       metis_tac[o1_ctx_shape_at_def, ctx_wf_lookup_function_self] >>
     simp[] >>
     simp[EVERY_MEM, fn_return_insts_def, GSYM fn_insts_blocks_flat, GSYM fn_insts_def,
          MEM_FILTER] >> rpt strip_tac >> metis_tac[]) >>
  `^caller_origins unit.cu_context out.cu_context` by
    (BETA_TAC >> map_every qx_gen_tac [`f`, `j`, `name`, `args`] >> strip_tac >>
     `MEM f out.cu_context.ctx_functions /\
      MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by metis_tac[] >>
     fs[EVERY_MEM] >>
     qpat_assum `!f. MEM f out.cu_context.ctx_functions ==> ?old. _`
       (qspec_then `f` (strip_assume_tac o UNDISCH)) >>
     qpat_x_assum `!j. MEM j (fn_insts f) /\ _ ==> _` (qspec_then `j` mp_tac) >>
     asm_rewrite_tac[] >> disch_then (qx_choose_then `i` strip_assume_tac) >>
     qpat_x_assum `!name args. decode_invoke j = _ ==> _`
       (qspecl_then [`name`, `args`] mp_tac) >>
     simp[decode_invoke_def, AllCaseEqs()] >> strip_tac >>
     qexists_tac `old` >> metis_tac[reachable_fn_names_membership]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST [`unit` |-> `unit`, `out` |-> `out`]
    inline_call_layout_from_origins)) >>
  asm_rewrite_tac[] >>
  disch_then (fn th => REWRITE_TAC [CONJUNCT1 th] >>
    map_every qx_gen_tac [`caller`, `inst`, `callee`, `args`] >> strip_tac >>
    mp_tac (Q.SPECL [`caller`, `inst`, `callee`, `args`] (CONJUNCT2 th)) >>
    asm_rewrite_tac[])
QED

val inline_support =
  let
    val (premises, _) = dest_imp (snd (strip_forall (concl o2_inline_input_shape)))
  in
    mk_abs (``unit : compilation_unit``, List.nth (strip_conj premises, 1))
  end

val invoke_disjoint = ``\fn.
  EVERY (\inst. inst.inst_opcode = INVOKE ==>
    ALL_DISTINCT inst.inst_outputs /\
    EVERY (\op. !v. op = Var v ==> ~MEM v inst.inst_outputs) (TL inst.inst_operands))
    (fn_insts fn)``

val param_single_writers =
  rand (rator (snd (dest_imp (concl o2_simplify_cfg_stage_param_single_writers))))

Theorem o2_simplify_cfg_inline_support:
  !rp unit supply unit' supply'.
    ^inline_support unit /\ walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    ^inline_support unit' /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit'.cu_context.ctx_functions))
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `^inline_call_layout unit` by (BETA_TAC >> simp[] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `EVERY ^param_single_writers (reachable_ctx unit.cu_context).ctx_functions /\
   EVERY ^invoke_disjoint (reachable_ctx unit.cu_context).ctx_functions` by
    (BETA_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST [`out` |-> `unit'`] o2_simplify_cfg_inline_call_layout)) >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_all o2_simplify_cfg_stage_inline_names >> strip_tac >>
  drule_all (BETA_RULE o2_simplify_cfg_stage_param_single_writers) >> strip_tac >>
  `set (ctx_fn_names (reachable_ctx unit'.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`out` |-> `unit'`, `supply'` |-> `supply'`,
       `passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[walk_input_invariant_def, unit_labels_wf_def] >>
  `EVERY ^invoke_disjoint (reachable_ctx unit'.cu_context).ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST
       [`scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
        `out` |-> `unit'`, `s` |-> `supply`, `s'` |-> `supply'`]
       run_pre_walk_simplify_cfg_scoped_invoke_disjoint)) >>
     simp[] >> impl_tac
     >- (simp[Once EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >>
         conj_tac >- fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
         strip_tac >> fs[EVERY_MEM] >> metis_tac[reachable_fn_names_membership]) >>
     simp[EVERY_MEM] >> strip_tac >> qx_gen_tac `f` >> strip_tac >>
     `MEM f unit'.cu_context.ctx_functions /\
      MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by
       (fs[SUBSET_DEF, ctx_fn_names_def, reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
     qpat_assum `!f. MEM f unit'.cu_context.ctx_functions ==>
       MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context)) ==> _`
       (qspec_then `f` mp_tac) >> asm_rewrite_tac[] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!caller callee. fn_directly_calls (reachable_ctx unit'.cu_context) caller callee ==>
       rank callee < rank caller` by
    (mp_tac (Q.SPECL [`rp`, `[CFP_Simple VP_SimplifyCFG]`, `unit`, `supply`,
       `unit'`, `supply'`, `rank`] o2_pre_inline_stage_rank) >> simp[]) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac[])
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (rpt strip_tac >> metis_tac[]) >>
  qexists_tac `rank` >> first_assum ACCEPT_TAC
QED

Theorem o2_forwarding_inline_support:
  !rp unit supply unit' supply'.
    ^inline_support unit /\ walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') ==>
    ^inline_support unit' /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts unit'.cu_context.ctx_functions))
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `^inline_call_layout unit` by (BETA_TAC >> simp[] >> metis_tac[]) >>
  `EVERY ^param_single_writers (reachable_ctx unit.cu_context).ctx_functions /\
   EVERY ^invoke_disjoint (reachable_ctx unit.cu_context).ctx_functions` by
    (BETA_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST [`out` |-> `unit'`] o2_forwarding_inline_call_layout)) >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_all o2_forwarding_stage_inline_names >> strip_tac >>
  drule_all (BETA_RULE o2_forwarding_stage_param_single_writers) >> strip_tac >>
  `set (ctx_fn_names (reachable_ctx unit'.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`out` |-> `unit'`, `supply'` |-> `supply'`,
       `passes` |-> `^forwarding_pair`] o2_pre_inline_stage_reachable_names) >> simp[]) >>
  `EVERY ^invoke_disjoint (reachable_ctx unit'.cu_context).ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST
       [`scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
        `out` |-> `unit'`] o2_forwarding_stage_scoped_invoke_disjoint)) >>
     simp[] >> impl_tac
     >- (simp[Once EVERY_MEM] >> rpt strip_tac >>
         fs[EVERY_MEM] >> metis_tac[reachable_fn_names_membership]) >>
     simp[EVERY_MEM] >> strip_tac >> qx_gen_tac `f` >> strip_tac >>
     `MEM f unit'.cu_context.ctx_functions /\
      MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by
       metis_tac[reachable_subnames_member] >>
     qpat_assum `!f. MEM f unit'.cu_context.ctx_functions ==>
       MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context)) ==> _`
       (qspec_then `f` mp_tac) >> asm_rewrite_tac[] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!caller callee. fn_directly_calls (reachable_ctx unit'.cu_context) caller callee ==>
       rank callee < rank caller` by
    (mp_tac (Q.SPECL [`rp`, `^forwarding_pair`, `unit`, `supply`,
       `unit'`, `supply'`, `rank`] o2_pre_inline_stage_rank) >> simp[]) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac[])
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (rpt strip_tac >> metis_tac[]) >>
  qexists_tac `rank` >> first_assum ACCEPT_TAC
QED
