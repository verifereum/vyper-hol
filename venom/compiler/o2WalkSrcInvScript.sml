(*
 * Scratch: the O2 source invariant at the walk's first row, from the lowering.
 *
 * TOP-LEVEL: o2_walk_src_inv_from_lowering, proved by folding the
 * placeholders below over the pin's pre-walk stages (SimplifyCFG, the
 * forwarding pair, DretDesugar, the inliner, DiscardAnalyses) and the prune.
 * The chain carries the lowering check's form (o1_src_inv) with the
 * pointer row and no_ptr_eq at the lowered map through the inliner, prunes,
 * and changes to the O2 form on the pruned context through
 * src_inv_o2_entry.  Every placeholder is admitted with cheat; only the
 * fold is proved.
 *)
Theory o2WalkSrcInv
Ancestors
  o2InlinerOutput
  contextRawReachable[qualified] fcgCorrectnessProof[qualified]
  functionInlinerSiteShape[qualified] frameCfgBoundary[qualified]
  allocaFrontierBound[qualified] frameActivationSeparation[qualified]
  ctorDeployMemoryFrontier[qualified] allocaFrontierRoom[qualified]
  ctxLookupAgree[qualified] fcgPruning[qualified] functionInlinerOrigin[qualified]
  contextCodegenRel[qualified] allocaBudgetProps[qualified]
  o2DallocaRootIsolationDefs
  o2PtrRowBase o2PtrRow taintAgreeReadWindow o2PtrRunDriver o2FunctionInlinerContract
  functionInlinerContract o2PassContract o1PassContract o1ContractSimplifyCfg
  ptrDiscipline unitMemInv unitTransformDefs lowerDloadDefs staticLayoutDefs
  vyperCompiler compileUnit linkedUnitMemory vyperTypeContract venomCompilerWf
  venomPipelineRunner venomPipelineRunnerProps fcgDefs venomWf venomInst
  o1PipelineCompose o1ComposeSupport ctorDeployShapeMods runtimeUnitShapeMods
  o1PassLift[qualified,ignore_grammar] o1CodeEndCfgRounds o1CodeEndCfgCollapse
  simplifyCfgControl simplifyCfgSimTools simplifyCfgShapeCore simplifyCfgStaticInterface
  simplifyCfgDefs[qualified,ignore_grammar] simplifyCfgLabelProps[qualified,ignore_grammar]
  irSupply o1ContractSimplifyCfgSrcStatic ricfWordKindTrial functionInlinerSiteInv
  callLayoutDefs simplifyCfgPhiProps list readonlyMemoryArgsSound readonlyMemoryArgsDefs
  finite_map pred_set alist indexedLists rich_list While venomFnInstsProofs
  invokeCopyFwdCommonDefs invokeCopyFwdTransport readonlyMemoryArgsOrigin dfgAnalysisProps
  internalReturnCopyFwdPlan internalReturnCopyFwdDefs memLocDefs
  internalReturnCopyFwdProofs internalReturnCopyFwdSim passSharedDefs o1FnScheduleDecompHelpers
  readonlyInvokeCopyFwdPlan readonlyInvokeCopyFwdDefs dfgCorrectnessProof
  pointerClosure pointerConfinedDefs basePtrDefs mmDfgProofs venomInstIdsProps
  readonlyInvokeCopyFwdReadonlyPositions
  functionInlinerScopedGuard functionInlinerRestoreContract
  functionInlinerScopedPassFold functionInlinerSitePtr functionInlinerScopedCountDefs
  functionInlinerSiteRun functionInlinerRestoreDiscipline dretDesugarDefs functionInlinerOutputPrune
  o1SafeUpto[qualified,ignore_grammar] exprSimHypsDefs[qualified,ignore_grammar]
  o1SimplifyCfgStageUpto[qualified,ignore_grammar]
  memSafeRun[qualified,ignore_grammar]
  loweringBudgetAccountCodes[qualified,ignore_grammar]
  loweringBudgetDallocaWindows[qualified,ignore_grammar]
  runtimePeakMemoryCode[qualified,ignore_grammar]
  dallocaCreateGeometry[qualified,ignore_grammar]

val lowering_succeeds = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``

(* The pointer-parameter map the lowering's own check uses
   (lowering_context_fn_ptr_ok). *)
val lowered_pmap = ``\nm. set (ctx_ptr_param_list (unit : compilation_unit).cu_context nm)``

(* The fixed region below the allocas: the immutables at deploy, none at
   runtime. *)
val lowered_lo = ``if deploy then imm_len_mods mods else 0``

val lowering_premises = ``
  ^lowering_succeeds /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit``

(* The run facts the O1 tops hand the pipeline for the lowered unit
   (call_focus_callback_inputs at runtime, linked_correct_exit_memory_goal
   at deploy), from lower_vyper_unit_run_facts_mods below. *)
val lowered_run_facts = ``
  raw_unit_memory_ok unit.cu_context vs /\
  ptr_discipline F ^lowered_lo unit.cu_context vs /\
  taint_within F D unit.cu_context vs /\
  mem_inv dload_offset_ok unit.cu_context vs /\
  mem_inv dload_headroom_ok unit.cu_context vs``

(* The room of the inliner's output C over the start state.  The first line is
   o2_fmp_room_check o2_dynamic_fmp_reserve
     (unit_alloca_budget (reachable_ctx C)) C
   (o2CompileEntry, not on this head) with both definitions unfolded. *)
fun output_room C = ``
  case global_reserved_end (^C).ctx_global_reserved 0 of
    NONE => F
  | SOME reserved =>
      reserved + unit_alloca_budget (functionInlinerContract$reachable_ctx ^C) +
        32 * ctx_dload_count ^C + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
      vs.vs_alloca_next <= reserved /\
      reserved + unit_alloca_budget (functionInlinerContract$reachable_ctx ^C) +
        32 * ctx_dload_count ^C <= w2n vs.vs_initial_fmp``

(* The start-state bounds of the peak-memory texts. *)
val start_bounds = ``
  w2n vs.vs_initial_fmp + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
  LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH vs.vs_outcomes < 2 ** 64 /\
  loweringBudgetAccountCodes$account_code_lengths_ok vs.vs_accounts /\
  exprSimHypsDefs$outcomes_accounts_typed (SOME vs.vs_outcomes)``

(* The run conjuncts of src_inv_of at fixed region lo. *)
fun run_conj C = ``
  mem_inv raw_mem_ok ^C vs /\ ptr_run_ok F lo ^C vs /\ taint_within F D ^C vs /\
  mem_inv dload_offset_ok ^C vs /\ mem_inv dload_headroom_ok ^C vs``

fun every_both pred C = ``
  EVERY (\fn. ^pred P fn /\ ^pred P (reachable_fn fn)) (^C).ctx_functions``

(* The check's pointer row and the equality line on the same map P. *)
fun ptr_eq_row C = ``
  ^(every_both ``fn_ptr_ok`` C) /\ ^(every_both ``no_ptr_eq`` C)``

fun fn_ptr_ok_carry C C' = ``
  !P. ^(every_both ``fn_ptr_ok`` C) ==> ^(every_both ``fn_ptr_ok`` C')``

(* What the chain carries between stages, at one map P. *)
fun chain C = ``o1_src_inv D ^C vs /\ ^(ptr_eq_row C)``

fun some_ptr_row C = ``?P. ^(every_both ``fn_ptr_ok`` C)``

(* Each function's reachable part, the form SimplifyCFG's output agrees with. *)
fun reach_fns C = ``functionInlinerContract$reachable_ctx ^C with ctx_functions updated_by MAP reachable_fn``

(* The write set the pointer judgment is carried at: the write-reaching
   positions of the lowered functions' reachable parts, within the lowered
   map.  SimplifyCFG's output keeps exactly those parts, so the pair's input
   analysis is read against the same code. *)
val lowered_w =
  ``\nm. ctx_write_param_set ^(reach_fns ``unit.cu_context``) nm INTER ^lowered_pmap nm``

(* The stage-level isolation facts J at P: every function that is the entry
   or named by an INVOKE in the context. *)
fun iso_row C = ``
  !fn. MEM fn (^C).ctx_functions /\
       ((^C).ctx_entry = SOME fn.fn_name \/
        ?g inst args. MEM g (^C).ctx_functions /\ MEM inst (fn_insts g) /\
                      inst.inst_opcode = INVOKE /\
                      inst.inst_operands = Label fn.fn_name :: args) ==>
       dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn``

(* The inliner guard's code parts in a form every pre-walk stage keeps: its
   fresh-name part and
   its revert-forward part through adjacency of the lowering's three
   RETURNDATACOPY sites (builtinCreate:47, builtinSystem:96,
   exprLowering:1294), which neither block merging nor copy removal can
   break or newly create.  Its SETFMP part is not here: the lowering emits
   SETFMP (stmtLowering:874), and the guard lane replaces that text.  Its
   entry-length part is the instruction-count bound below, carried by the
   two count lemmas. *)
fun guard_parts C = ``
  EVERY (\fn.
    ~isPREFIX "inl" fn.fn_name /\
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label /\
      !i inst. get_instruction bb i = SOME inst /\
               inst.inst_opcode = RETURNDATACOPY ==>
               ?p rds inst'. inst.inst_operands = [p; Lit 0w; rds] /\
                 get_instruction bb (SUC i) = SOME inst' /\
                 inst'.inst_opcode = REVERT /\ inst'.inst_operands = [p; rds])
      fn.fn_blocks /\
    EVERY (\inst.
      EVERY (\v. ~isPREFIX "inl" v) inst.inst_outputs /\
      EVERY (\op. case op of Var v => ~isPREFIX "inl" v | _ => T)
        inst.inst_operands) (fn_insts fn))
    (^C).ctx_functions``

(* The O2 entry's instruction-count test, o2_unit_inst_count_check, per
   function: every function, not only reachable ones.  One antecedent for the
   PARAM order fact and the inliner guard's entry-length part. *)
fun inst_count_bound C = ``
  !fn. MEM fn (^C).ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)``

(* One function's contribution to rma_analyze_fn's mutable set, at the
   caller list fns, state st, definitions defs and parameter info info. *)
fun rma_contrib fns defs = ``
  \inst. if inst.inst_opcode = INVOKE then
           rma_handle_invoke ^fns st
             (root_param_indices_op ^defs info.fpi_invoke_param_index
                (LENGTH info.fpi_invoke_params) {}) inst
         else case mem_write_ops inst of
                NONE => {}
              | SOME ops =>
                  root_param_indices_op ^defs info.fpi_invoke_param_index
                    (LENGTH info.fpi_invoke_params) {} ops.iao_ofst``

val pair_stage = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

(* ===== Lowered unit ===== *)

(* Landed route: ptr_ok_check_sound over lowering_context_ok
   (lower_vyper_*_unit_raw_shape_mods), as in deploy_raw_entry_context_facts. *)
Theorem o2_lowered_fn_ptr_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^lowering_premises /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    fn_ptr_ok ^lowered_pmap fn
Proof
  cheat
QED

(* COPIES of the single-definition predicate and its counter, verbatim
   (scfg_opcode_outputs_single: ricfScfgAliasRemovalTrial:19 at 51deb74345;
   var_single_def: ricfRev4rPreflight:220); replaced by the neutral theory's
   when the stage-rows lane's head lands. *)
Definition var_single_def_def:
var_single_def fn v <=> LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1
End

Definition scfg_opcode_outputs_single_def:
  scfg_opcode_outputs_single ops fn <=>
    !i z. MEM i (fn_insts fn) /\ i.inst_opcode IN ops /\
          MEM z i.inst_outputs ==> var_single_def fn z
End

(* The root-specific hypothesis of the singleton lemma from the predicate's
   {ALLOCA; DALLOCA} instance. *)
Theorem outputs_single_root_specific:
  scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\
  MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\ inst_output da = SOME rd ==>
  !i. MEM i (fn_insts fn) /\
      (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA) /\
      inst_output i = SOME rd ==> i = da
Proof
  rpt strip_tac >>
  `da.inst_outputs = [rd] /\ i.inst_outputs = [rd]` by
    (gvs[inst_output_def, AllCaseEqs()]) >>
  `LENGTH (FILTER (\j. MEM rd j.inst_outputs) (fn_insts fn)) <= 1` by
    (fs[scfg_opcode_outputs_single_def, var_single_def_def] >>
     first_x_assum irule >> qexists_tac `da` >> simp[]) >>
  `MEM da (FILTER (\j. MEM rd j.inst_outputs) (fn_insts fn)) /\
   MEM i (FILTER (\j. MEM rd j.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\j. MEM rd j.inst_outputs) (fn_insts fn)` >> fs[] >>
  Cases_on `t` >> fs[]
QED

(* CITED: the shared singleton lemma ruled on 21 Dec, in its final text
   (root-specific single definition in place of wf_ssa), checked by the
   forwarding lane at ae30ec42fa (ricfDallocaSingletonTrial), here over the shared per-allocation isolation predicate. *)
Theorem dalloca_derived_bp_singleton:
  dalloca_roots_isolated P fn /\ o2_ptr_ok P fn /\
  wf_function fn /\ fn_inst_wf fn /\ fn_inst_ids_distinct fn /\
  all_reachable fn /\
  MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\ inst_output da = SOME rd /\
  (!i. MEM i (fn_insts fn) /\
       (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA) /\
       inst_output i = SOME rd ==> i = da) /\
  w IN pointer_derived_vars fn {rd} ==>
  (?off. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) w =
         [Ptr (Allocation da.inst_id) off]) /\
  dfg_get_inst_by_id (dfg_build_function fn) da.inst_id = SOME da
Proof
  cheat
QED

Triviality ricf_trace_allocs_kept:
  !bb es endbb. ricf_block_trace bb es endbb ==>
  !a. MEM a endbb.bb_instructions /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = DALLOCA) ==>
  ?a0. MEM a0 bb.bb_instructions /\ a0.inst_opcode = a.inst_opcode /\
       a0.inst_id = a.inst_id /\ a0.inst_outputs = a.inst_outputs
Proof
  ho_match_mp_tac ricf_block_trace_ind >> conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `a` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `MEM a0 _` mp_tac >>
  simp[ricf_event_apply_def, ricf_apply_forward_def, MEM_MAPi] >>
  strip_tac >> gvs[] >>
  qexists_tac `EL i bb.bb_instructions` >> simp[EL_MEM] >>
  Cases_on `i = e.rfe_index` >> gvs[mk_nop_inst_def] >>
  Cases_on `NULL (FILTER (\(ri,pos). ri.inst_id =
    (EL i bb.bb_instructions).inst_id) e.rfe_sites)` >> gvs[]
QED

(* A round of the readonly-invoke pass keeps each ALLOCA and DALLOCA: a
   round only rewrites operands and turns copies into NOPs, so every one after
   it is one before it with the same opcode, id and outputs.  Piece 1's bridge
   over the pass's rounds; ricf_inline_ptr_ok_fn cites it. *)
Theorem ricf_function_step_allocs_kept:
  !ctx fn ch fn'.
    ricf_function_step ctx fn = (ch, fn') ==>
    !a. MEM a (fn_insts fn') /\
        (a.inst_opcode = ALLOCA \/ a.inst_opcode = DALLOCA) ==>
        ?a0. MEM a0 (fn_insts fn) /\ a0.inst_opcode = a.inst_opcode /\
             a0.inst_id = a.inst_id /\ a0.inst_outputs = a.inst_outputs
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`ctx`,`fn`] mp_tac ricf_function_step_certificate >>
  simp[ricf_round_certificate_def, LIST_REL_EL_EQN] >>
  strip_tac >> rpt strip_tac >>
  gvs[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM a tb.bb_instructions` >>
  qpat_x_assum `MEM tb bbs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  gvs[] >> drule ricf_trace_allocs_kept >>
  disch_then (qspec_then `a` mp_tac) >> simp[] >>
  strip_tac >> qexistsl_tac [`a0`, `EL n fn.fn_blocks`] >> simp[EL_MEM]
QED

(* A round keeps every instruction id in place (ricf_block_trace_ids). *)
Theorem ricf_function_step_ids_distinct:
  !ctx fn ch fn'.
    ricf_function_step ctx fn = (ch, fn') /\ fn_inst_ids_distinct fn ==>
    fn_inst_ids_distinct fn'
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`ctx`, `fn`] mp_tac ricf_function_step_certificate >>
  simp[ricf_round_certificate_def, LIST_REL_EL_EQN] >>
  strip_tac >> gvs[fn_inst_ids_distinct_def, fn_insts_def,
    fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  `MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) bbs =
   MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) fn.fn_blocks`
    by (ONCE_REWRITE_TAC[LIST_EQ_REWRITE] >> simp[EL_MAP] >>
        rpt strip_tac >> rename1 `n < LENGTH bbs` >>
        first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
        metis_tac[ricf_block_trace_ids]) >>
  simp[]
QED

Triviality ricf_forward_destination_use:
  ricf_try_forward ctx bb k = SOME (svo, sites) ==>
  ?d src sz r ai als v ri pos.
    k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_opcode = MCOPY /\
    (EL k bb.bb_instructions).inst_operands = [Var d; src; sz] /\
    icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} d = SOME r /\
    dfg_get_def ctx.icf_dfg r = SOME ai /\ ai.inst_opcode = ALLOCA /\
    icf_collect_aliases ctx.icf_multi_defined ctx.icf_dfg r = SOME als /\
    MEM (v,ri,pos) (icf_alias_use_positions ctx.icf_dfg als) /\
    ri.inst_opcode = INVOKE /\ ~ricf_dynamic_source ctx src
Proof
  strip_tac >>
  `!ri pos. MEM (ri,pos) sites ==> ri.inst_opcode = INVOKE` by
    (rpt strip_tac >> mp_tac (Q.INST [`e` |->
      `<|rfe_ctx := ctx; rfe_index := k; rfe_source := svo; rfe_sites := sites|>`, `p` |-> `pos`]
      ricf_event_sites_readonly) >> simp[ricf_event_ok_def]) >>
  qpat_x_assum `ricf_try_forward _ _ _ = _` mp_tac >>
  simp[ricf_try_forward_def] >> strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `FOLDL _ _ _ = SOME (first::rest)` >> PairCases_on `first` >>
  drule (INST_TYPE [alpha |-> ``:string``] ricf_sites_fold_origin) >>
  simp[] >> metis_tac[MEM]
QED

Triviality ricf_derived_self[simp]:
  v IN pointer_derived_vars fn {v}
Proof
  mp_tac (Q.INST [`roots` |-> `{v}`] pointer_derived_vars_roots) >>
  simp[SUBSET_DEF]
QED

Triviality ricf_assign_root_derived:
  !md dfg visited v r fn. dfg = dfg_build_function fn /\
    icf_assign_root md dfg visited v = SOME r ==> v IN pointer_derived_vars fn {r}
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `icf_assign_root _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN md` >> simp[] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `icf_assign_predecessor (dfg_build_function fn) v` >>
  simp[] >> strip_tac >>
  fs[icf_assign_predecessor_def, AllCaseEqs()] >>
  drule dfg_build_function_correct >> strip_tac >>
  irule pointer_derived_vars_closed >> simp[] >>
  qexistsl_tac [`inst`,`x`] >> simp[is_pointer_preserving_op_def] >> metis_tac[]
QED

Triviality ircf_alias_derived:
  !fn r v. ircf_alias fn r v ==> v IN pointer_derived_vars fn {r}
Proof
  ho_match_mp_tac ircf_alias_ind >> simp[pointer_derived_vars_roots] >>
  rpt strip_tac >> irule pointer_derived_vars_closed >>
  simp[] >> qexistsl_tac [`inst`,`v`] >> simp[is_pointer_preserving_op_def]
QED

Triviality ricf_allocation_same_id:
  fn_inst_ids_distinct fn /\ MEM a (fn_insts fn) ==>
  dfg_get_inst_by_id (dfg_build_function fn) a.inst_id = SOME a
Proof
  strip_tac >> drule dfg_build_function_ids_complete >> strip_tac >>
  drule dfg_build_function_ids_sound >> strip_tac >>
  metis_tac[fn_inst_ids_distinct_inj, function_ids_key]
QED

(* CITED from the same lane (its preflight theory, proof suspended), stated
   against main's three-argument ricf_try_forward (the lane's trial form also
   takes a rule and the function).  fn0 is the function at the start of the
   pass's rounds, fn the current one. *)
Theorem ricf_forwarded_source_tracked:
  ricf_try_forward ctx bb i = SOME (svo, sites) /\
  MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions /\
  ctx.icf_dfg = dfg_build_function fn /\
  ctx.icf_multi_defined = icf_multi_defined_vars fn0 /\
  ctx.icf_bp = bp_analyze (cfg_analyze fn0) fn0 /\
  (!rs. pointer_derived_vars fn rs = pointer_derived_vars fn0 rs) /\
  ptr_roots P fn = ptr_roots P fn0 /\
  untracked_copy_dst_isolated P fn /\ dalloca_roots_isolated P fn /\
  o2_ptr_ok P fn0 /\ all_reachable fn0 /\ wf_function fn0 /\
  scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn0 /\
  fn_inst_wf fn0 /\ dalloca_roots_isolated P fn0 /\ fn_inst_ids_distinct fn /\
  (!a. MEM a (fn_insts fn) /\
       (a.inst_opcode = ALLOCA \/ a.inst_opcode = DALLOCA) ==>
       ?a0. MEM a0 (fn_insts fn0) /\ a0.inst_opcode = a.inst_opcode /\
            a0.inst_id = a.inst_id /\ a0.inst_outputs = a.inst_outputs) ==>
  ?d s sz.
    (EL i bb.bb_instructions).inst_operands = [Var d; Var s; sz] /\
    s IN fn_pv P fn /\
    !da rd. MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA /\
            inst_output da = SOME rd ==>
            s NOTIN pointer_derived_vars fn {rd}
Proof
  strip_tac >> drule ricf_forward_destination_use >> strip_tac >> gvs[] >>
  drule dfg_build_function_correct >> strip_tac >>
  qpat_assum `!a. MEM a (fn_insts fn) /\ _ ==> _` (qspec_then `ai` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `alloc.inst_id = ai.inst_id` >>
  `alloc.inst_outputs = [r]` by
    (fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP,
        PULL_EXISTS] >>
     `inst_wf alloc` by metis_tac[] >>
     qpat_x_assum `inst_wf alloc` mp_tac >>
     simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[MEM]) >>
  `r IN ptr_roots P fn` by
    (simp[ptr_roots_def, alloca_roots_def, inst_output_def] >>
     disj1_tac >> disj1_tac >> qexists_tac `alloc` >> simp[]) >>
  `d IN pointer_derived_vars fn {r}` by metis_tac[ricf_assign_root_derived] >>
  `als = {v | ircf_alias fn r v}` by metis_tac[icf_collect_aliases_ircf_alias] >>
  fs[ircf_alias_use_positions_mem] >>
  `?s. src = Var s /\ s IN fn_pv P fn`
    by (spose_not_then assume_tac >>
        fs[untracked_copy_dst_isolated_def] >>
        `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
          (simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
           metis_tac[EL_MEM]) >>
        `v IN pointer_derived_vars fn {r}` by metis_tac[ircf_alias_derived] >>
        `MEM (Var v) ri.inst_operands` by metis_tac[EL_MEM] >>
        metis_tac[]) >>
  gvs[] >> rpt strip_tac >>
  qpat_assum `!a. MEM a (fn_insts fn) /\ _ ==> _` (qspec_then `da` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `orig_dalloc.inst_id = da.inst_id` >>
  `inst_output orig_dalloc = SOME rd` by fs[inst_output_def] >>
  `!x. MEM x (fn_insts fn0) /\
       (x.inst_opcode = ALLOCA \/ x.inst_opcode = DALLOCA) /\
       inst_output x = SOME rd ==> x = orig_dalloc`
    by metis_tac[outputs_single_root_specific] >>
  `s IN pointer_derived_vars fn0 {rd}` by metis_tac[] >>
  `?off. bp_get_ptrs (bp_analyze (cfg_analyze fn0) fn0) s =
         [Ptr (Allocation da.inst_id) off]`
    by (mp_tac (Q.INST [`fn` |-> `fn0`, `w` |-> `s`, `da` |-> `orig_dalloc`]
          dalloca_derived_bp_singleton) >>
        fs[wf_function_def] >> metis_tac[]) >>
  `dfg_get_inst_by_id (dfg_build_function fn) da.inst_id = SOME da` by
    metis_tac[ricf_allocation_same_id] >>
  qpat_x_assum `~ricf_dynamic_source _ _` mp_tac >>
  simp[ricf_dynamic_source_def, bp_ptr_from_op_def, allocation_is_dynamic_def, ptr_base_def]
QED

(* Read: the four DALLOCA emitters (compile_alloc_dynamic at builtinCreate
   194 and 252, builtinSystem 42, stmtLowering 822) keep the pointer local;
   none becomes an expression value, and INVOKE is emitted only by
   compile_call's IntCall arm. *)
Theorem o2_lowered_dalloca_roots_isolated:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^lowering_premises /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    dalloca_roots_isolated ^lowered_pmap fn
Proof
  cheat
QED

(* Typed as in lowering_premises: exports_ok alone leaves the layouts
   polymorphic. *)
fun premise_var nm =
  first (fn v => fst (dest_var v) = nm) (free_vars lowering_premises)
val checked_exports =
  ``exports_ok ^(premise_var "layouts") addr mods ^(premise_var "exps")``

(* ===== The equality line ===== *)

(* Coverage: every body the lowering packages is a public getter of the main
   module or a live, mode-checked declaration, so check_toplevel_body types
   it.  Internals: packaged_runtime_internal_live, packaged_deploy_internal_live
   and linked_live_functions_function_live.  Externals and the fallback: the
   main module's allocation (check_contract) or the export's (exports_ok). *)
Theorem o2_lowered_bodies_live:
  !deploy mods exps rp runtime_bc unit layouts addr art exts ints fb cf ctors
   src f.
    ^lowering_premises /\ ^checked_exports /\
    classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
    MEM (src,f)
      (if deploy then
         order_internals_unit (deploy_internal_order_unit cf (ints ++ ctors))
           (ints ++ ctors) ++
         (case cf of NONE => [] | SOME g => [(NONE,g)])
       else
         exts ++
         order_internals_unit
           (runtime_internal_order_unit (exported_runtime_fns mods exps)
              (main_module mods) ints) ints ++
         (case fb of NONE => [] | SOME p => [p])) ==>
    (src = NONE /\
     MEM f (MAP (subst_consts_fn_mods (consts_env_mods mods))
              (public_getters (main_module mods)))) \/
    ?tops vis mut nr rr name args dflts ret body.
      ALOOKUP mods src = SOME tops /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops /\
      f = subst_consts_fn_mods (consts_env_mods mods)
            (mut,nr,rr,name,args,dflts,ret,body) /\
      function_live layouts addr mods (live_functions layouts addr mods)
        (src,name) /\
      check_function_body_in_mode deploy vis
Proof
  cheat
QED

(* What every word-kind claim asks of its typing environment: well-formed
   local types, the compile env's return types, and typed defaults for every
   callee the environment can name (an IntCall compiles the omitted defaults
   in its frame).  The last conjunct is what live_callee_defaults_typed
   supplies. *)
val env_ok = ``
  (!id t. FLOOKUP env.var_types id = SOME t ==>
     well_formed_type env.type_defs t) /\
  (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
     cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
  (!fid ds d. fid IN FDOM env.fn_sigs /\
     ALOOKUP cenv.ce_func_defaults (nsid_to_string fid) = SOME ds /\
     MEM d ds ==>
     ?denv. denv.fn_sigs = env.fn_sigs /\
       (!id t. FLOOKUP denv.var_types id = SOME t ==>
          well_formed_type denv.type_defs t) /\
       well_typed_expr denv d)``

(* An EQ emitted between cs and cs' compares a word-kind variable. *)
val eq_clause = ``
  !i u w. MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
          i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
          u IN WK' \/ w IN WK'``

(* The kernel's frame premises at cs. *)
val frame_pre = ``
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK``

(* The strengthened word-kind claim: word_kind_general_claim with one more
   conjunct inside each typing implication, not guarded by the word type: an
   EQ the compilation emits compares a word-kind variable.  In place it is
   the new body of word_kind_general_claim_def. *)
fun word_kind_eq_clause compiled typed guard = ``
  acyclic_struct_metadata cenv.ce_struct_fields /\
  ^compiled = (vv, cs') /\ ^frame_pre ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env. well_typed_expr env ^typed /\ ^env_ok ==>
         (^guard ==>
          is_word_type (vv_type vv) /\
          (!t u. vv = StackValue t (Var u) ==> u IN WK')) /\
         ^eq_clause)``

Theorem compile_expr_word_kind_eq:
  (!cenv ty e cs. !vv cs' Q WK.
     ^(word_kind_eq_clause ``compile_expr cenv ty e cs`` ``e : expr``
                           ``is_word_type (expr_type e)``)) /\
  (!cenv ann ty bi args cs. !vv cs' Q WK.
     ^(word_kind_eq_clause ``compile_builtin_dispatch cenv ann ty bi args cs``
                           ``Builtin ann bi args`` ``is_word_type ann``)) /\
  (!cenv ann ty tb ret_ty args cs. !vv cs' Q WK.
     ^(word_kind_eq_clause
         ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
         ``TypeBuiltin ann tb ret_ty args`` ``is_word_type ann``))
Proof
  cheat
QED

(* The statement-level claim, over the mutual statement compilers, in the
   expression claim's frame; the typing antecedent is what the coverage
   gives per body (check_function_body's type_stmts).  The typing return
   type is the compile one or NoneT: a void body compiles at BaseT BoolT
   (compile_guarded_body) but types at NoneT, and only Return reads it
   (type_stmt's Return arms; compile_stmt's Return NONE arm ignores ty). *)
val ret_tie = ``rt = ty \/ rt = NoneT``

fun word_kind_stmt_clause compiled typed = ``
  acyclic_struct_metadata cenv.ce_struct_fields /\
  ^compiled = (r, cs') /\ ^frame_pre ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env rt. IS_SOME ^typed /\ ^ret_tie /\ ^env_ok ==> ^eq_clause)``

Theorem compile_stmt_word_kind_eq:
  (!cenv lctx ty s cs. !r cs' Q WK.
     ^(word_kind_stmt_clause ``compile_stmt cenv lctx ty s cs``
                             ``type_stmt env rt s``)) /\
  (!cenv lctx ty ss cs. !r cs' Q WK.
     ^(word_kind_stmt_clause ``compile_stmts cenv lctx ty ss cs``
                             ``type_stmts env rt ss``))
Proof
  cheat
QED

(* An omitted default of a callee the checked signatures name types, with the
   artifact's signatures and no locals (defaults_env of the callee's entry
   environment): check_signature_properties gives function_live, then
   check_toplevel_body the defaults conjuncts of check_function_body.  This
   is env_ok's last conjunct for every env with fn_sigs = art.cta_fn_sigs. *)
Theorem live_callee_defaults_typed:
  !mode layouts addr mods art cenv fid ds d.
    check_contract mode layouts addr mods = SOME art /\
    cenv.ce_func_defaults = build_func_defaults_mods mods /\
    fid IN FDOM art.cta_fn_sigs /\
    ALOOKUP cenv.ce_func_defaults (nsid_to_string fid) = SOME ds /\
    MEM d ds ==>
    ?denv. denv.fn_sigs = art.cta_fn_sigs /\
      (!id t. FLOOKUP denv.var_types id = SOME t ==>
         well_formed_type denv.type_defs t) /\
      well_typed_expr denv d
Proof
  cheat
QED

(* The getter disjunct of o2_lowered_bodies_live: a synthesized getter body
   types as check_function_body types a declared one, in an environment with
   the artifact's signatures and well-formed local types.  Landed only for
   one supported module (external_lookup_body_typing, via
   external_getter_tuple). *)
Theorem public_getters_typed:
  !layouts addr mods art mut nr rr name args dflts ret body.
    check_contract F layouts addr mods = SOME art /\
    MEM (mut,nr,rr,name,args,dflts,ret,body)
      (MAP (subst_consts_fn_mods (consts_env_mods mods))
         (public_getters (main_module mods))) ==>
    ?env env'.
      env.fn_sigs = art.cta_fn_sigs /\
      (!id t. FLOOKUP env.var_types id = SOME t ==>
         well_formed_type env.type_defs t) /\
      type_stmts env ret body = SOME env'
Proof
  cheat
QED


(* ----- Local EQ emitters reached outside compile_expr ----- *)

(* The nonliteral For-Range step (stmtLowering:1336-1345): the counter is
   assigned the lowered start, a word value of the kernel, before the EQ
   that ends the loop reads it.  Provable from the kernel's emit and keep
   lemmas. *)
Theorem compile_for_range_cond_word_kind_eq:
  !start_op end_op rounds bound is_signed cond_lbl cs done_op cs' Q WK.
    comp_bind fresh_var (\counter_var.
      comp_ignore_bind (emit_inst ASSIGN [start_op] [counter_var])
      (comp_ignore_bind
         (compile_range_bound_checks start_op end_op rounds bound is_signed)
      (comp_bind (emit_op ADD [start_op; rounds]) (\end_val.
         comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
         (comp_ignore_bind (new_block cond_lbl)
            (emit_op EQ [Var counter_var; end_val])))))) cs = (done_op, cs') /\
    (!u. start_op = Var u ==> u IN WK) /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          !i u w. MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
                  i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
                  u IN WK' \/ w IN WK'
Proof
  cheat
QED


(* For-Array (stmtLowering:1421-1437): the index starts at a literal. *)
Theorem compile_for_array_cond_word_kind_eq:
  !len_op count is_dynamic cond_lbl cs at_end cs' Q WK.
    comp_bind fresh_var (\idx_var.
      comp_ignore_bind (emit_inst ASSIGN [Lit 0w] [idx_var])
      (comp_ignore_bind
         (if is_dynamic then
            comp_bind (emit_op GT [len_op; Lit (n2w count)]) (\invalid.
            comp_bind (emit_op ISZERO [invalid]) (\valid.
            emit_void ASSERT [valid]))
          else comp_return ())
      (comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
      (comp_ignore_bind (new_block cond_lbl)
         (emit_op EQ [Var idx_var; len_op]))))) cs = (at_end, cs') /\
    ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  cheat
QED

(* Lines 4-8: compile_binop, from compile_expr and AugAssign
   (stmtLowering:1004); word-kind operands give a word-kind result. *)
Theorem compile_binop_word_kind_eq:
  !op x y ty bl el cs r cs' Q WK.
    compile_binop op x y ty bl el cs = (r, cs') /\
    (!u. x = Var u ==> u IN WK) /\ (!u. y = Var u ==> u IN WK) /\
    ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!u. r = Var u ==> u IN WK') /\ ^eq_clause
Proof
  cheat
QED

(* Line 1: the signed clamp compares the value with its SIGNEXTEND, a fresh
   output of a non-pointer-preserving op; from the ABI decoder of
   compile_expr and of the entry (moduleLowering:328). *)
Theorem compile_abi_clamp_basetype_word_kind_eq:
  !val_op ci cs r cs' Q WK.
    compile_abi_clamp_basetype val_op ci cs = (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  cheat
QED

(* Line 3: the copy counter starts at a literal. *)
Theorem compile_word_copy_loop_base_word_kind_eq:
  !src dst count load_loc store_loc is_ctor imm cs r cs' Q WK.
    compile_word_copy_loop_base src dst count load_loc store_loc is_ctor imm cs =
      (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  cheat
QED

(* Line 15: the dense dispatcher compares two SHR outputs. *)
Theorem compile_selector_dispatch_dense_word_kind_eq:
  !selectors bucket_count md_bytes buckets entry_info labels fallback_lbl cs r
   cs' Q WK.
    compile_selector_dispatch_dense selectors bucket_count md_bytes buckets
      entry_info labels fallback_lbl cs = (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  cheat
QED

(* ----- From the claims to the unit ----- *)

(* The one body site of external, fallback and internal functions
   (moduleLowering:636-656): the statement claim plus the lock helpers. *)
Theorem compile_guarded_body_word_kind_eq:
  !cenv nr nkey ut iv body ret cs r cs' Q WK.
    acyclic_struct_metadata cenv.ce_struct_fields /\
    compile_guarded_body cenv nr nkey ut iv body ret cs = (r, cs') /\
    ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!env rt. IS_SOME (type_stmts env rt body) /\
             (rt = (case ret of SOME t => t | NONE => BaseT BoolT) \/
              rt = NoneT) /\
             ^env_ok ==> ^eq_clause)
Proof
  cheat
QED

(* The typed-store hypothesis of the tops above, for every environment the
   unit lowering builds: build_compile_env_unit sets ce_struct_fields to
   make_struct_fields_map_mods mods (compileUnit:519, :549), and
   check_contract_namespaces_ok, make_struct_fields_map_mods_consistent and
   checked_struct_metadata_acyclic_mods make that map acyclic. *)
Theorem lowered_compile_env_struct_metadata_acyclic:
  !deploy layouts addr mods art src vis mut name args ret body ut.
    check_contract deploy layouts addr mods = SOME art ==>
    acyclic_struct_metadata
      (build_compile_env_unit mods src vis mut name args ret body ut).ce_struct_fields
Proof
  rpt gen_tac >> strip_tac >>
  simp[compileUnitTheory.build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  `contract_namespaces_ok deploy mods` by
    metis_tac[vyperTypeContractContextTheory.check_contract_namespaces_ok] >>
  drule_then assume_tac linkedStructFieldsTheory.make_struct_fields_map_mods_consistent >>
  metis_tac[linkedEntryStructAcyclicTheory.checked_struct_metadata_acyclic_mods]
QED

(* The generator step, the one induction left: over the packaged function
   lists (compile_external_fn_bodies, compile_internal_fn_bodies), the
   dispatcher and the deploy wrapper, each a compile run from the initial
   state sealed into a function.  It takes the coverage (o2_lowered_bodies_live
   with check_toplevel_body and public_getters_typed) for the typing
   antecedent, live_callee_defaults_typed for env_ok,
   lowered_compile_env_struct_metadata_acyclic for the typed-store
   hypothesis, and the local statements above. *)
Theorem o2_lowered_fn_word_kind:
  !deploy mods exps rp runtime_bc unit layouts addr art f.
    ^lowering_premises /\ ^checked_exports /\
    MEM f unit.cu_context.ctx_functions ==>
    ?WK. word_kind_closed (^lowered_pmap f.fn_name) (fn_insts f) WK /\
         !i u w. MEM i (fn_insts f) /\ i.inst_opcode = EQ /\
                 i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  cheat
QED

(* reachable_fn keeps opcodes, outputs and the name and drops only PHI
   operands (reachable_inst_fields). *)
Theorem reachable_fn_word_kind:
  !Q f WK.
    word_kind_closed Q (fn_insts f) WK /\
    (!i u w. MEM i (fn_insts f) /\ i.inst_opcode = EQ /\
             i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK) ==>
    (reachable_fn f).fn_name = f.fn_name /\
    word_kind_closed Q (fn_insts (reachable_fn f)) WK /\
    !i u w. MEM i (fn_insts (reachable_fn f)) /\ i.inst_opcode = EQ /\
            i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  cheat
QED

(* Kernel to fn_pv: a word-kind set closed over a function's instructions at
   its pointer-parameter set misses every pointer root and is closed under
   the ops pointer_derived_vars follows (pointer_derived_vars_induction,
   FINITE_ptr_roots). *)
Theorem closed_word_group_not_fn_pv:
  !P fn WK v.
    word_kind_closed (P fn.fn_name) (fn_insts fn) WK /\ v IN WK ==>
    v NOTIN fn_pv P fn
Proof
  cheat
QED


Theorem o2_lowered_word_kind:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^lowering_premises /\ ^checked_exports /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    ?WK. word_kind_closed (^lowered_pmap fn.fn_name) (fn_insts fn) WK /\
         !i u w. MEM i (fn_insts fn) /\ i.inst_opcode = EQ /\
                 i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  rpt gen_tac >> strip_tac >> drule_all o2_lowered_fn_word_kind >> strip_tac >>
  gvs[] >> drule_all reachable_fn_word_kind >> metis_tac[]
QED

Theorem o2_lowered_no_ptr_eq:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^lowering_premises /\ ^checked_exports /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    no_ptr_eq ^lowered_pmap fn
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP o2_lowered_word_kind) >>
  drule (ISPEC lowered_pmap closed_word_group_not_fn_pv) >>
  PURE_REWRITE_TAC [no_ptr_eq_def] >> metis_tac[]
QED

(* Reserved intervals and fixed region: lower_vyper_*_unit_global_reserved_mods.
   EOM: lower_vyper_*_unit_raw_shape_mods.  FMP-free: source_fmp_free over
   raw_shape_mods' unit_fmp_unsealed.  Defs reach uses, no PHI: the
   walk-input supplier's lowered facts. *)
Theorem o2_lowered_src_code:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_premises ==>
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    fixed_region_reserved ^lowered_lo unit.cu_context /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fmp_free_ctx unit.cu_context /\
    EVERY (\fn. fn_defs_reach_uses fn /\
                EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  `reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
   fixed_region_reserved ^lowered_lo unit.cu_context` by
    (Cases_on `deploy` >> gvs[]
     >- (drule linkedRawUnitShapeTheory.lower_vyper_deploy_unit_global_reserved_mods >>
         strip_tac >>
         `imm_len_mods mods < 0x6000` by
           (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
            pure_rewrite_tac[lower_vyper_deploy_unit_mods_def, LET_THM,
                             immSectionDeadTheory.imm_len_mods_def] >>
            BETA_TAC >> pairarg_tac >> PURE_ASM_REWRITE_TAC[] >>
            CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >>
            IF_CASES_TAC >> fs[]) >>
         Cases_on `imm_len_mods mods = 0` >>
         fs[fixed_region_reserved_def, reserved_intervals_wf_def, reserved_interval_wf_def,
            wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
     drule linkedRawUnitShapeTheory.lower_vyper_runtime_unit_global_reserved_mods >>
     simp[fixed_region_reserved_def, reserved_intervals_wf_def]) >>
  `o1_source_unit_ok unit /\ unit_entry_no_params unit` by
    (Cases_on `deploy` >> gvs[]
     >- drule_all_then ACCEPT_TAC checked_lower_vyper_deploy_unit_source_shape_mods >>
     drule_all_then ACCEPT_TAC lower_vyper_runtime_unit_source_unit_ok_mods) >>
  `unit_defs_reach_uses unit /\ EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
   unit_fmp_unsealed unit` by
    (Cases_on `deploy` >> gvs[]
     >- (drule linkedRawUnitShapeTheory.lower_vyper_deploy_unit_raw_shape_mods >> simp[]) >>
     drule linkedRawUnitShapeTheory.lower_vyper_runtime_unit_raw_shape_mods >> simp[]) >>
  drule_all source_fmp_free >> strip_tac >>
  fs[unit_defs_reach_uses_def, EVERY_CONJ] >>
  fs[unitShapeDefsTheory.o1_source_unit_ok_def, EVERY_MEM] >>
  rpt strip_tac >>
  qpat_x_assum `!fn. _ ==> !inst. _ ==> raw_opcode_ok _ \/ _` drule >>
  disch_then drule >> simp[unitShapeDefsTheory.raw_opcode_ok_def]
QED

(* The inliner's pointer judgment at the lowered unit, at the lowered map and
   its own write-reaching positions, on each function's reachable part
   (SimplifyCFG's output agrees with that part).  The per-k INVOKE statement
   and the write-address lemma of the inliner judgment's package. *)
Theorem o2_lowered_inline_ptr_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_premises ==>
    inline_ptr_ok ^lowered_pmap ^lowered_w ^(reach_fns ``unit.cu_context``)
Proof
  cheat
QED

(* The lowering emits each PARAM through emit_op, whose outputs are fresh. *)
Theorem lower_vyper_unit_user_param_outputs_distinct:
  !deploy mods exps rp runtime_bc unit.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (\fn. ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn))))
      unit.cu_context.ctx_functions
Proof
  cheat
QED

(* The entry block's PARAMs survive SimplifyCFG unchanged: a merge appends a
   non-entry block, which has no PARAM; the other rewrites touch PHIs,
   labels and terminators.  Hypotheses of simplify_cfg_fn_user_param_count. *)
Theorem simplify_cfg_fn_user_param_outputs_distinct:
  !C fn.
    o1_fn_shape C fn /\ fn_pseudos_prefix fn /\
    EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks) /\
    ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn))) ==>
    ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs)
      (fn_user_param_insts (simplify_cfg_fn fn))))
Proof
  cheat
QED

(* The conjunct at the pair's input, folded from the two above. *)
Theorem o2_scfg_user_param_outputs_distinct:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    EVERY (\fn. ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn))))
      u1.cu_context.ctx_functions
Proof
  cheat
QED

(* Every variable in the pointer closure of a PARAM has that PARAM's index
   among its traced roots. *)
Theorem pv_closure_param_root_index:
  !fn p out param_idx all_count k c v.
    fn_inst_wf fn /\ MEM p (fn_insts fn) /\ p.inst_opcode = PARAM /\
    inst_output p = SOME out /\ FLOOKUP param_idx out = SOME k /\
    k < all_count /\ pv_closure fn [out] = SOME c /\ MEM v c ==>
    k IN root_param_indices (fn_var_defs fn) param_idx all_count {} v
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac ptrOkCheckTheory.pv_closure_set >>
  `MEM out p.inst_outputs` by fs[inst_output_def, AllCaseEqs()] >>
  `rma_origin (fn_var_defs fn) param_idx out k` by
    (drule_all fn_var_defs_mem >> strip_tac >>
     irule (CONJUNCT1 rma_origin_rules) >> simp[] >>
     simp[EXISTS_MEM] >> qexists_tac `p` >> simp[]) >>
  `!w. w IN pointer_derived_vars fn {out} ==>
       rma_origin (fn_var_defs fn) param_idx w k` by
    (ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
     simp[] >> rpt strip_tac >>
     rename1 `MEM (Var u) i.inst_operands` >>
     `inst_wf i` by
       (fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
     drule_all fn_var_defs_mem >> strip_tac >>
     irule (CONJUNCT2 rma_origin_rules) >>
     qexistsl_tac [`i`, `insts`, `u`] >>
     simp[root_from_inst_ops_pointer_preserving]) >>
  irule rma_origin_root_param_indices >> fs[]
QED

(* The order fact at the SimplifyCFG output: the parameter layout gives it
   when a function has fewer than 2^256 PARAMs, which the count bound gives;
   SimplifyCFG keeps the entry block's PARAMs. *)
Theorem scfg_ids_count_le[local]:
  wf_function (simplify_cfg_fn f) ==>
  LENGTH (fn_insts (simplify_cfg_fn f)) <= LENGTH (fn_insts f)
Proof
  strip_tac >>
  `LENGTH (MAP (\i. i.inst_id) (fn_insts (simplify_cfg_fn f))) <=
   LENGTH (MAP (\i. i.inst_id) (fn_insts f))` suffices_by simp[] >>
  irule distinct_members_length_le >> conj_tac
  >- (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
      fs[wf_function_def]) >>
  simp[EVERY_MEM, simplifyCfgDefsTheory.simplify_cfg_fn_def,
       simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_ids]
QED

Theorem scfg_canonical_user_params[local]:
  canonical_entry_params_from k (FILTER (\i. is_param_opcode i.inst_opcode) xs) ==>
  param_insts_from k (FILTER (\i. i.inst_opcode = PARAM) xs)
Proof
  strip_tac >> drule canonical_entry_params_from_sound >>
  disch_then (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  drule_all canonical_phase_queries >> disch_then (assume_tac o CONJUNCT1) >>
  `(\i:instruction. i.inst_opcode = PARAM /\ is_param_opcode i.inst_opcode) =
   (\i. i.inst_opcode = PARAM)` by (simp[FUN_EQ_THM, is_param_opcode_iff] >> metis_tac[]) >>
  fs[rich_listTheory.FILTER_FILTER, param_insts_from_append]
QED

Theorem scfg_layout_param_order[local]:
  param_layout_ok fn /\ LENGTH (fn_insts fn) < dimword (:256) ==>
  ricf_param_order_ok fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[paramLayoutTheory.param_layout_ok_def,
       invokeCopyFwdCommonDefsTheory.ricf_param_order_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >> strip_tac >>
  drule scfg_canonical_user_params >> strip_tac >>
  qabbrev_tac `us = FILTER (\i. i.inst_opcode = PARAM) entry.bb_instructions` >>
  `fn_user_param_insts fn = us` by
    simp[Abbr `us`, fn_user_param_insts_def, fn_entry_insts_def, entry_block_def] >>
  `LENGTH us < dimword (:256)` by
    (`LENGTH us <= LENGTH entry.bb_instructions` by
       simp[Abbr `us`, rich_listTheory.LENGTH_FILTER_LEQ] >>
     qpat_x_assum `LENGTH (fn_insts fn) < _` mp_tac >>
     simp[fn_insts_def, fn_insts_blocks_def] >> decide_tac) >>
  `!j. j < LENGTH us ==> param_inst_at j (EL j us)` by
    (drule fnFrameBoundaryEntryParamsTheory.param_insts_from_el >> simp[]) >>
  `EVERY (\i. LENGTH i.inst_outputs = 1) us` by
    (simp[EVERY_EL] >> fs[param_inst_at_def]) >>
  rpt strip_tac >>
  `MEM inst us` by
    (qpat_x_assum `MEM inst (fn_insts fn)` mp_tac >>
     simp[Abbr `us`, fn_insts_def, fn_insts_blocks_def, fn_insts_blocks_MEM, MEM_FILTER] >>
     fs[no_param_insts_def, is_param_opcode_iff, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `MEM inst us` (mp_tac o REWRITE_RULE [MEM_EL]) >> strip_tac >>
  rename1 `j < LENGTH us` >> qexists `n2w j` >>
  `param_inst_at j (EL j us)` by simp[] >> fs[param_inst_at_def] >>
  `j < dimword (:256)` by decide_tac >>
  drule_all mem2varBlockSimHelpersTheory.FLAT_MAP_SING_EL >>
  simp[mem2varBlockSimHelpersTheory.FLAT_MAP_SING_LENGTH, wordsTheory.w2n_n2w,
       arithmeticTheory.LESS_MOD] >>
  Cases_on `(EL j us).inst_outputs` >> fs[ETA_AX]
QED

Theorem o2_scfg_param_order_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^lowering_premises /\ ^(inst_count_bound ``unit.cu_context``) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    EVERY (\fn. fn_inst_wf fn /\ ricf_param_order_ok fn) u1.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  drule loweringParamPrefixTheory.lower_vyper_unit_param_layout_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1_source_unit_ok_ctx_shape >> Cases_on `deploy` >> gvs[] >>
     metis_tac[checked_lower_vyper_deploy_unit_source_shape_mods,
               lower_vyper_runtime_unit_source_unit_ok_mods]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by fs[unit_wf_def, unit_labels_wf_namespace] >>
  `EVERY param_layout_ok u1.cu_context.ctx_functions` by
    (irule simplifyCfgParamPrefixTheory.run_pre_walk_simplify_cfg_param_layout_ok >>
     qexistsl [`rp`, `ShapeO1`, `s1`, `unit`] >> simp[]) >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) =
     SOME (u1,s1)` by fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1ContractSimplifyCfgStepTheory.simplify_cfg_step_contract] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  asm_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >>
  qx_gen_tac `f` >> strip_tac >>
  `MEM (simplify_cfg_fn f) u1.cu_context.ctx_functions` by
    (simp[MEM_MAP] >> qexists `f` >> simp[]) >>
  `wf_function (simplify_cfg_fn f) /\ fn_inst_wf (simplify_cfg_fn f)` by
    (qpat_x_assum `o1_ctx_shape u1.cu_context`
       (strip_assume_tac o REWRITE_RULE [o1_ctx_shape_def, EVERY_MEM]) >>
     first_x_assum drule >> simp[o1_fn_shape_def]) >>
  simp[] >> irule scfg_layout_param_order >> conj_tac
  >- (qpat_x_assum `EVERY param_layout_ok u1.cu_context.ctx_functions`
        (drule_all o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  drule scfg_ids_count_le >>
  qpat_x_assum `!fn. MEM fn unit.cu_context.ctx_functions ==> _` drule >> decide_tac
QED

Theorem o2_pointer_step_budget[local]:
  pointer_use_step_step f xs = SOME ys ==>
  LENGTH (FILTER (\i. EXISTS (\v. ~MEM v ys) i.inst_outputs) (fn_insts f)) <
  LENGTH (FILTER (\i. EXISTS (\v. ~MEM v xs) i.inst_outputs) (fn_insts f))
Proof
  simp[pointerConfinedDefsTheory.pointer_use_step_step_def, LET_THM] >>
  qabbrev_tac `outs = pointer_use_step f xs` >>
  strip_tac >> gvs[] >>
  `?v. MEM v outs /\ ~MEM v xs` by
    (gvs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  fs[Abbr `outs`, lowerDloadPtrClosureTheory.pointer_use_step_member] >>
  rename1 `MEM inst (fn_insts f)` >>
  `!w. MEM w inst.inst_outputs ==>
       MEM w xs \/ MEM w (pointer_use_step f xs)` by
    (rpt strip_tac >> disj2_tac >>
     simp[lowerDloadPtrClosureTheory.pointer_use_step_member] >>
     metis_tac[]) >>
  simp[MEM_FILTER, METIS_PROVE [] ``~a /\ (a \/ ~b) <=> ~a /\ ~b``] >>
  qabbrev_tac `old = \i. EXISTS (\v. ~MEM v xs) i.inst_outputs` >>
  qabbrev_tac `new = \i. EXISTS (\v. ~MEM v xs /\
     ~MEM v (pointer_use_step f xs)) i.inst_outputs` >>
  `old inst /\ ~new inst` by
    (simp[Abbr `old`, Abbr `new`, EXISTS_MEM] >> metis_tac[]) >>
  `!ys. LENGTH (FILTER new ys) <= LENGTH (FILTER old ys)` by
    (irule LENGTH_FILTER_LEQ_MONO >>
     simp[Abbr `old`, Abbr `new`, EXISTS_MEM] >> metis_tac[]) >>
  qpat_x_assum `MEM inst (fn_insts f)`
    (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  rename1 `fn_insts f = pre ++ inst::post` >>
  qpat_x_assum `!ys. LENGTH (FILTER new ys) <= _`
    (fn th => map_every (fn tm => qspec_then tm assume_tac th) [`pre`, `post`]) >>
  asm_simp_tac std_ss [FILTER_APPEND_DISTRIB, FILTER, LENGTH_APPEND, LENGTH] >>
  decide_tac
QED

Theorem o2_pointer_fuel_closed[local]:
  !n f xs.
    LENGTH (FILTER (\i. EXISTS (\v. ~MEM v xs) i.inst_outputs)
      (fn_insts f)) <= n ==>
    pointer_use_step_step f
      (pointer_use_vars_fuel n f xs) = NONE
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  Cases_on `pointer_use_step_step f xs` >>
  simp[pointer_use_vars_fuel_def] >>
  drule o2_pointer_step_budget >> strip_tac >>
  gvs[] >> first_x_assum irule >> decide_tac
QED

Theorem o2_pv_closure_total[local]:
  !f xs. ?ys. pv_closure f xs = SOME ys
Proof
  rpt gen_tac >> simp[pv_closure_def, LET_THM] >>
  irule o2_pointer_fuel_closed >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  qexists_tac `LENGTH (fn_insts f)` >>
  simp[rich_listTheory.LENGTH_FILTER_LEQ]
QED

Theorem o2_ptr_use_check_noninvoke[local]:
  i.inst_opcode <> INVOKE ==>
  (ptr_use_ok_check (K []) pv i <=> ptr_use_ok (K {}) (set pv) i)
Proof
  strip_tac >> simp[ptr_use_ok_check_def, ptr_use_ok_def, EVERY_MEM] >>
  `ptr_cmp_exempt pv i <=>
      (i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ) /\
      (?u w. i.inst_operands = [Var u; Var w] /\ MEM u pv /\ MEM w pv)` by
    (Cases_on `i.inst_operands` >> simp[ptr_cmp_exempt_def] >>
     rename1 `i.inst_operands = a::tail` >>
     Cases_on `tail` >> simp[ptr_cmp_exempt_def]
     >- (Cases_on `a` >> simp[]) >>
     rename1 `i.inst_operands = a::b::rest` >>
     Cases_on `rest` >> Cases_on `a` >> Cases_on `b` >>
     simp[ptr_cmp_exempt_def]) >>
  `!v. (?ops. (mem_write_ops i = SOME ops \/ mem_read_ops i = SOME ops) /\
              ops.iao_ofst = Var v) <=> addr_operand_is v i` by
    (Cases_on `mem_read_ops i` >> Cases_on `mem_write_ops i` >>
     simp[addr_operand_is_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >> eq_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `Var v` mp_tac) >>
      simp[] >> metis_tac[]) >>
  strip_tac >> qx_gen_tac `op` >>
  Cases_on `op` >> simp[] >> metis_tac[]
QED

Theorem o2_scfg_param_list_subset[local]:
  simplifyCfgStaticInterface$scfg_static f /\
  EVERY no_phis f.fn_blocks /\
  EVERY (\i. i.inst_opcode <> PHI /\ inst_wf i /\ label_positions_ok i)
    (fn_insts (reachable_fn f)) ==>
  set (fn_ptr_params (reachable_fn f)) SUBSET set (fn_ptr_params (simplify_cfg_fn f))
Proof
  strip_tac >>
  drule_all simplify_cfg_fn_data_insts >> strip_tac >>
  `!i. ~is_terminator i.inst_opcode ==>
       (MEM i (fn_insts (simplify_cfg_fn f)) <=> MEM i (fn_insts (reachable_fn f)))` by
    (fs[pred_setTheory.EXTENSION, MEM_FILTER] >> metis_tac[]) >>
  simp[fn_ptr_params_def, pred_setTheory.SUBSET_DEF, MEM_FLAT, MEM_MAP,
       PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM i (fn_insts (reachable_fn f))` >>
  Cases_on `i.inst_opcode = PARAM` >> gvs[] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  rename1 `i.inst_operands = op1::rest` >>
  Cases_on `op1` >> Cases_on `rest` >> gvs[] >>
  Cases_on `inst_output i` >> gvs[] >>
  rename1 `inst_output i = SOME root` >>
  Cases_on `pv_closure (reachable_fn f) [root]` >> gvs[] >>
  rename1 `pv_closure (reachable_fn f) [root] = SOME pv` >>
  qpat_x_assum `MEM x (if _ then _ else _)` mp_tac >>
  IF_CASES_TAC >> simp[] >> strip_tac >>
  qexists_tac `i` >> simp[is_terminator_def] >>
  `?pv'. pv_closure (simplify_cfg_fn f) [root] = SOME pv'` by
    simp[o2_pv_closure_total] >>
  `set pv' = set pv` by
    (qpat_assum `pv_closure (reachable_fn f) [root] = SOME pv`
       (assume_tac o SRULE [] o MATCH_MP ptrOkCheckTheory.pv_closure_set) >>
     qpat_assum `pv_closure (simplify_cfg_fn f) [root] = SOME pv'`
       (assume_tac o SRULE [] o MATCH_MP ptrOkCheckTheory.pv_closure_set) >>
     drule pointer_derived_vars_data_eq >>
     disch_then (qspec_then `{root}` mp_tac) >> simp[]) >>
  simp[] >>
  `!j. j.inst_opcode <> INVOKE ==>
       (ptr_use_ok_check (K []) pv' j <=> ptr_use_ok_check (K []) pv j)` by
    simp[o2_ptr_use_check_noninvoke] >>
  `EVERY (\j. is_terminator j.inst_opcode ==> ptr_use_ok (K {}) (set pv) j)
          (fn_insts (simplify_cfg_fn f))` by
    (irule simplify_cfg_fn_control_ptr_use_ok >> fs[EVERY_MEM] >>
     rpt strip_tac >> fs[is_terminator_def] >>
     metis_tac[o2_ptr_use_check_noninvoke, is_terminator_def]) >>
  `EVERY (\j. j.inst_opcode = INVOKE \/ ptr_use_ok_check (K []) pv' j)
          (fn_insts (simplify_cfg_fn f))` suffices_by simp[] >>
  fs[EVERY_MEM] >> qx_gen_tac `j` >> strip_tac >>
  Cases_on `j.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `is_terminator j.inst_opcode` >>
  metis_tac[o2_ptr_use_check_noninvoke]
QED

Theorem o2_write_reach_data_mono[local]:
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) =
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) /\
  set pl SUBSET set pl' /\ (!nm. set (wl nm) SUBSET set (wl' nm)) ==>
  set (write_reach_params pl wl f) SUBSET set (write_reach_params pl' wl' g)
Proof
  strip_tac >>
  `!i. MEM i (fn_insts f) /\ ~is_terminator i.inst_opcode ==>
       MEM i (fn_insts g)` by
    (fs[pred_setTheory.EXTENSION, MEM_FILTER] >> metis_tac[]) >>
  `!j x. MEM (j,x) (param_root_idx_list pl f) ==>
         MEM (j,x) (param_root_idx_list pl' g)` by
    (simp[functionInlinerPtrCheckTheory.param_root_idx_list_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> rename1 `MEM i (fn_insts f)` >>
     Cases_on `i.inst_opcode = PARAM` >> gvs[] >>
     Cases_on `i.inst_operands` >> gvs[] >>
     rename1 `i.inst_operands = op1::rest` >>
     Cases_on `op1` >> Cases_on `rest` >> gvs[] >>
     Cases_on `inst_output i` >> gvs[] >>
     qmatch_asmsub_rename_tac `if MEM (w2n idx) pl then _ else []` >>
     Cases_on `MEM (w2n idx) pl` >> gvs[] >>
     qexists_tac `i` >> fs[is_terminator_def, pred_setTheory.SUBSET_DEF] >>
     metis_tac[is_terminator_def]) >>
  simp[functionInlinerPtrCheckTheory.write_reach_params_def, pred_setTheory.SUBSET_DEF, MEM_MAP, MEM_FILTER,
       pairTheory.EXISTS_PROD, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM (x,root) (param_root_idx_list pl f)` >>
  qexists_tac `root` >> simp[] >>
  `?vs. pv_closure f [root] = SOME vs` by simp[o2_pv_closure_total] >>
  `?ws. pv_closure g [root] = SOME ws` by simp[o2_pv_closure_total] >>
  `set vs = set ws` by
    (qpat_assum `pv_closure f [root] = SOME vs`
       (assume_tac o SRULE [] o MATCH_MP ptrOkCheckTheory.pv_closure_set) >>
     qpat_assum `pv_closure g [root] = SOME ws`
       (assume_tac o SRULE [] o MATCH_MP ptrOkCheckTheory.pv_closure_set) >>
     drule pointer_derived_vars_data_eq >>
     disch_then (qspec_then `{root}` mp_tac) >> simp[]) >>
  fs[EXISTS_MEM, indexedListsTheory.MEM_MAPi, AllCaseEqs()] >>
  rename1 `MEM i (fn_insts f)` >>
  `~is_terminator i.inst_opcode` by
    (Cases_on `i.inst_opcode` >>
     fs[is_terminator_def, memLocDefsTheory.mem_write_ops_def]) >>
  qexists_tac `i` >> simp[] >>
  fs[pred_setTheory.EXTENSION, pred_setTheory.SUBSET_DEF] >>
  Cases_on `decode_invoke i` >> gvs[] >>
  rename1 `decode_invoke i = SOME target` >> PairCases_on `target` >>
  gvs[] >> metis_tac[]
QED

Theorem o2_write_step_lookup[local]:
  alist$ALOOKUP (write_params_step C L) nm =
    OPTION_MAP (\f. write_reach_params (ctx_ptr_param_list C f.fn_name)
      (\n. case alist$ALOOKUP L n of NONE => [] | SOME ws => ws) f)
      (lookup_function nm C.ctx_functions)
Proof
  simp[functionInlinerPtrCheckTheory.write_params_step_def, lookup_function_def] >>
  qspec_tac (`C.ctx_functions`, `fns`) >>
  Induct >> simp[alistTheory.ALOOKUP_def, FIND_thm] >> rw[]
QED

Theorem o2_readonly_fn_state[local]:
  ctx_distinct_fn_names C /\ MEM f C.ctx_functions /\
  rma_is_readonly (rma_analyze meta C) f.fn_name k ==>
  k < LENGTH (rma_analyze_fn C.ctx_functions (rma_analyze meta C)
                (fn_var_defs f) (collect_param_info meta f) f) /\
  EL k (rma_analyze_fn C.ctx_functions (rma_analyze meta C)
          (fn_var_defs f) (collect_param_info meta f) f)
Proof
  strip_tac >> fs[ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  drule_all rma_analyze_fn_equation >> strip_tac >>
  fs[rma_is_readonly_iff]
QED

Theorem o2_readonly_root_lookup[local]:
  ricf_param_order_ok f /\
  ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts f))) /\
  MEM (k,out) (param_root_idx_list pl f) /\
  k < LENGTH (collect_param_info meta f).fpi_invoke_params ==>
  (?p. MEM p (fn_insts f) /\ p.inst_opcode = PARAM /\ inst_output p = SOME out) /\
  FLOOKUP (collect_param_info meta f).fpi_invoke_param_index out = SOME k
Proof
  strip_tac >>
  qpat_x_assum `MEM _ (param_root_idx_list _ _)` mp_tac >>
  simp[functionInlinerPtrCheckTheory.param_root_idx_list_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM p (fn_insts f)` >>
  Cases_on `p.inst_opcode = PARAM` >> Cases_on `p.inst_operands` >> gvs[] >>
  rename1 `p.inst_operands = op::args` >>
  Cases_on `op` >> Cases_on `args` >> Cases_on `inst_output p` >> gvs[] >>
  rename1 `p.inst_operands = [Lit idx]` >> Cases_on `MEM (w2n idx) pl` >> gvs[] >>
  qexists_tac `p` >> simp[] >>
  qpat_x_assum `ricf_param_order_ok f` (mp_tac o REWRITE_RULE [ricf_param_order_ok_def]) >>
  disch_then (qspec_then `p` mp_tac) >> simp[] >>
  strip_tac >> gvs[inst_output_def, AllCaseEqs()] >>
  irule readonlyMemoryArgsParamTheory.collect_param_info_index >> simp[]
QED

Theorem o2_readonly_write_reach_params[local]:
  ctx_distinct_fn_names C /\ MEM f C.ctx_functions /\
  fn_inst_wf f /\ ricf_param_order_ok f /\
  ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts f))) /\
  (!nm j. rma_is_readonly (readonly_mem_analyze C) nm j ==> ~MEM j (prior nm)) /\
  rma_is_readonly (readonly_mem_analyze C) f.fn_name k ==>
  ~MEM k (write_reach_params pl prior f)
Proof
  strip_tac >>
  qabbrev_tac `rma = readonly_mem_analyze C` >>
  qabbrev_tac `info = collect_param_info (icf_fn_meta_of C) f` >>
  `k < LENGTH (rma_analyze_fn C.ctx_functions rma (fn_var_defs f) info f) /\
   EL k (rma_analyze_fn C.ctx_functions rma (fn_var_defs f) info f)` by
    (gvs[Abbr `rma`, Abbr `info`, readonly_mem_analyze_def] >>
     irule o2_readonly_fn_state >> simp[]) >>
  drule_all rma_analyze_fn_readonly >> strip_tac >>
  strip_tac >>
  qpat_x_assum `MEM k (write_reach_params _ _ _)`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [functionInlinerPtrCheckTheory.write_reach_params_def,
        MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD]) >>
  rename1 `MEM (k,out) (param_root_idx_list pl f)` >>
  `?closure. pv_closure f [out] = SOME closure` by
    simp[o2_pv_closure_total] >>
  qpat_x_assum `case pv_closure f [out] of NONE => T | SOME _ => _`
    (fn th => qpat_assum `pv_closure f [out] = SOME closure`
      (fn eq => qx_choose_then `inst` (CONJUNCTS_THEN assume_tac)
                  (SIMP_RULE (srw_ss()) [eq, EXISTS_MEM] th))) >>
  `?bb. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions` by
    (qpat_x_assum `MEM inst (fn_insts f)` mp_tac >>
     simp[fn_insts_def, fn_insts_blocks_MEM]) >>
  `?p. MEM p (fn_insts f) /\ p.inst_opcode = PARAM /\ inst_output p = SOME out /\
       FLOOKUP info.fpi_invoke_param_index out = SOME k` by
    (fs[Abbr `info`] >> drule_all o2_readonly_root_lookup >> metis_tac[]) >>
  `!v. MEM v closure ==>
     k IN root_param_indices (fn_var_defs f) info.fpi_invoke_param_index
          (LENGTH info.fpi_invoke_params) {} v` by
    (rpt strip_tac >> irule pv_closure_param_root_index >> metis_tac[]) >>
  qpat_x_assum `(case mem_write_ops inst of _ => _ | _ => _) \/ _` strip_assume_tac
  >- (Cases_on `mem_write_ops inst` >> gvs[] >>
      rename1 `mem_write_ops inst = SOME access` >>
      Cases_on `access.iao_ofst` >> gvs[] >>
      `inst.inst_opcode <> INVOKE` by
        (strip_tac >> fs[mem_write_ops_def]) >>
      drule_all rma_analyze_fn_no_write >>
      simp[root_param_indices_op_def] >> metis_tac[]) >>
  Cases_on `decode_invoke inst` >> gvs[] >> PairCases_on `x` >>
  gvs[EXISTS_MEM, indexedListsTheory.MEM_MAPi] >>
  rename1 `decode_invoke inst = SOME (nm,args)` >>
  rename1 `j < LENGTH args` >>
  Cases_on `EL j args` >> gvs[] >>
  `inst.inst_operands = Label nm :: args` by
    gvs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()] >>
  `k IN root_param_indices_op (fn_var_defs f) info.fpi_invoke_param_index
        (LENGTH info.fpi_invoke_params) {} (EL j args)` by
    (simp[root_param_indices_op_def] >> metis_tac[]) >>
  drule_all rma_analyze_fn_readonly_call >> metis_tac[]
QED

(* The agreement read's one-context fact: a readonly mark implies not
   write-reaching, under instruction well-formedness and the PARAM order
   fact.  The analysis indexes a parameter by list position, the write set by
   its PARAM's literal; the order fact makes them one.  Includes the new
   lemma that the forward closure always computes under fn_inst_wf. *)
Theorem o2_readonly_not_write_reaching:
  !C. ctx_distinct_fn_names C /\
      EVERY (\fn. fn_inst_wf fn /\ ricf_param_order_ok fn /\
                  ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn))))
        C.ctx_functions ==>
      !nm k. rma_is_readonly (readonly_mem_analyze C) nm k ==>
             k NOTIN ctx_write_param_set C nm
Proof
  gen_tac >> strip_tac >>
  `!n nm k. rma_is_readonly (readonly_mem_analyze C) nm k ==>
     ~MEM k (case ALOOKUP (FUNPOW (write_params_step C) n []) nm of
               NONE => [] | SOME ws => ws)` by
    (Induct >- simp[alistTheory.ALOOKUP_def] >>
     simp[arithmeticTheory.FUNPOW_SUC, o2_write_step_lookup] >>
     rpt gen_tac >> Cases_on `lookup_function nm C.ctx_functions` >>
     simp[] >> strip_tac >>
     rename1 `lookup_function nm C.ctx_functions = SOME f` >>
     `MEM f C.ctx_functions /\ f.fn_name = nm` by
       metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name] >>
     qpat_x_assum `EVERY _ C.ctx_functions` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (drule_then strip_assume_tac) >>
     irule o2_readonly_write_reach_params >> fs[] >> qexists_tac `C` >> simp[]) >>
  simp[functionInlinerPtrCheckTheory.ctx_write_param_set_def,
       functionInlinerPtrCheckTheory.ctx_write_params_def] >>
  metis_tac[]
QED

Theorem o2_write_rounds_subset[local]:
  (!nm f. lookup_function nm src.ctx_functions = SOME f ==>
    ?g. lookup_function nm dst.ctx_functions = SOME g /\
        set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) =
        set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g))) /\
  (!nm. set (ctx_ptr_param_list src nm) SUBSET set (ctx_ptr_param_list dst nm))
  ==>
  !n m. n <= m ==> !nm.
    set (case alist$ALOOKUP (FUNPOW (write_params_step src) n []) nm of
           NONE => [] | SOME xs => xs) SUBSET
    set (case alist$ALOOKUP (FUNPOW (write_params_step dst) m []) nm of
           NONE => [] | SOME xs => xs)
Proof
  strip_tac >> Induct >- simp[alistTheory.ALOOKUP_def] >>
  Cases_on `m` >> simp[arithmeticTheory.FUNPOW_SUC, o2_write_step_lookup] >>
  rpt strip_tac >>
  Cases_on `lookup_function nm src.ctx_functions` >> simp[] >>
  rename1 `lookup_function nm src.ctx_functions = SOME f` >>
  qpat_x_assum `!nm f. lookup_function nm src.ctx_functions = SOME f ==> _`
    (drule_then strip_assume_tac) >>
  `f.fn_name = nm /\ g.fn_name = nm` by
    metis_tac[vyperCompilerTheory.lookup_function_result_name] >>
  simp[] >> irule o2_write_reach_data_mono >> simp[]
QED

Theorem o2_reachable_lookup_source[local]:
  lookup_function nm (functionInlinerContract$reachable_ctx unit.cu_context).ctx_functions = SOME f ==>
  lookup_function nm unit.cu_context.ctx_functions = SOME f
Proof
  strip_tac >>
  `fcg_is_reachable (fcg_analyze unit.cu_context) nm` by
    (drule lookup_function_MEM >>
     drule vyperCompilerTheory.lookup_function_result_name >>
     simp[reachable_ctx_def, MEM_FILTER]) >>
  drule fcgPruningTheory.lookup_function_prune_fcg_reachable >>
  disch_then (qspec_then `unit` mp_tac) >>
  fs[fcgDefsTheory.prune_unit_fcg_unreachable_def, reachable_ctx_def]
QED

(* SimplifyCFG drops no write W counts: its output keeps exactly the
   reachable parts' non-terminators (simplify_cfg_fn_data_insts), the
   pointer-parameter list can only grow when uses drop, write reach is a
   monotone fixpoint over a context with no fewer functions, and the forward
   closure always computes.  A containment, not an equation. *)
Theorem o2_scfg_write_set_grows:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    !nm. ctx_write_param_set ^(reach_fns ``unit.cu_context``) nm SUBSET
         ctx_write_param_set u1.cu_context nm
Proof
  rpt gen_tac >> strip_tac >>
  `o1_source_unit_ok unit /\ unit_entry_no_params unit` by
    (Cases_on `deploy` >> gvs[] >>
     metis_tac[checked_lower_vyper_deploy_unit_source_shape_mods,
               lower_vyper_runtime_unit_source_unit_ok_mods]) >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `unit_defs_reach_uses unit` by
    (Cases_on `deploy` >> gvs[] >>
     metis_tac[linkedRawUnitShapeTheory.lower_vyper_runtime_unit_raw_shape_mods,
               linkedRawUnitShapeTheory.lower_vyper_deploy_unit_raw_shape_mods]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by fs[unit_wf_def, unit_labels_wf_namespace] >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) =
      SOME (u1,s1)` by fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1ContractSimplifyCfgStepTheory.simplify_cfg_step_contract] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  qabbrev_tac `src = functionInlinerContract$reachable_ctx unit.cu_context with ctx_functions updated_by MAP reachable_fn` >>
  `!f. (simplify_cfg_fn f).fn_name = f.fn_name` by
    metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
  `!nm f. lookup_function nm src.ctx_functions = SOME f ==>
      ?g. lookup_function nm u1.cu_context.ctx_functions = SOME (simplify_cfg_fn g) /\
          f = reachable_fn g /\ MEM g unit.cu_context.ctx_functions` by
    (simp[Abbr `src`, lookup_function_map, unitShapeDefsTheory.reachable_fn_def] >>
     rpt gen_tac >> Cases_on `lookup_function nm (functionInlinerContract$reachable_ctx unit.cu_context).ctx_functions` >>
     simp[] >> disch_then (K ALL_TAC) >>
     drule o2_reachable_lookup_source >> metis_tac[lookup_function_MEM]) >>
  `!f. MEM f unit.cu_context.ctx_functions ==>
       scfg_static f /\ EVERY no_phis f.fn_blocks /\
       EVERY (\i. i.inst_opcode <> PHI /\ inst_wf i /\ label_positions_ok i)
         (fn_insts (reachable_fn f))` by
    (rpt strip_tac >>
     `o1_fn_shape unit.cu_context f` by fs[o1_ctx_shape_def, EVERY_MEM] >>
     `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` by
       (fs[unitShapeDefsTheory.o1_source_unit_ok_def, EVERY_MEM] >>
        gen_tac >> strip_tac >>
        qpat_x_assum `!fn. _ ==> !inst. _ ==> raw_opcode_ok _ \/ _` drule >>
        disch_then drule >> Cases_on `i.inst_opcode = PHI` >> simp[unitShapeDefsTheory.raw_opcode_ok_def]) >>
     `fn_defs_reach_uses f` by fs[unit_defs_reach_uses_def, EVERY_MEM] >>
     fs[simplifyCfgStaticInterfaceTheory.scfg_static_def, o1_fn_shape_def,
        simplifyCfgShapeCoreTheory.fn_shape_ok_scfg_shape, EVERY_MEM] >>
     rpt conj_tac
     >- (irule simplify_cfg_fn_ok_no_phi >> simp[EVERY_MEM])
     >- (simp[cfgTransformTheory.no_phis_def, EVERY_MEM] >>
         metis_tac[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff]) >>
     rpt strip_tac >> drule unitShapeDefsTheory.reachable_fn_insts_mem >> strip_tac >>
     gvs[unitShapeDefsTheory.reachable_inst_fields] >>
     fs[unitShapeDefsTheory.fn_shape_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
        fn_inst_wf_def, EVERY_MEM, fn_insts_def,
        unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `!nm. set (ctx_ptr_param_list src nm) SUBSET
        set (ctx_ptr_param_list u1.cu_context nm)` by
    (gen_tac >> simp[ctx_ptr_param_list_def] >>
     Cases_on `lookup_function nm src.ctx_functions` >> simp[] >>
     rename1 `lookup_function nm src.ctx_functions = SOME f` >>
     first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
     metis_tac[o2_scfg_param_list_subset]) >>
  `LENGTH src.ctx_functions <= LENGTH u1.cu_context.ctx_functions` by
    simp[Abbr `src`, reachable_ctx_def, rich_listTheory.LENGTH_FILTER_LEQ] >>
  rpt strip_tac >>
  `set (ctx_write_params src nm) SUBSET set (ctx_write_params u1.cu_context nm)` by
    (PURE_REWRITE_TAC[functionInlinerPtrCheckTheory.ctx_write_params_def] >>
     irule o2_write_rounds_subset >> asm_simp_tac bool_ss [] >>
     rpt strip_tac >>
     qpat_x_assum `!nm f. lookup_function nm src.ctx_functions = SOME f ==> _`
       (drule_then strip_assume_tac) >>
     qexists_tac `simplify_cfg_fn g` >> simp[] >>
     qpat_x_assum `!f. MEM f unit.cu_context.ctx_functions ==> _`
       (drule_then strip_assume_tac) >>
     metis_tac[simplify_cfg_fn_data_insts]) >>
  fs[functionInlinerPtrCheckTheory.ctx_write_param_set_def,
     pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INTER] >> metis_tac[]
QED

(* The pair row's antecedent at its input, the SimplifyCFG output, with W
   fixed at the lowered reachable parts. *)
Theorem o2_lowered_write_set_avoids_readonly:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 nm k.
    ^lowering_premises /\ ^(inst_count_bound ``unit.cu_context``) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
    k NOTIN ^lowered_w nm
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
               `addr`,`art`,`u1`,`s1`] mp_tac o2_scfg_param_order_ok >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
               `addr`,`art`,`u1`,`s1`] mp_tac o2_scfg_write_set_grows >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (qspec_then `nm` assume_tac) >>
  `ctx_distinct_fn_names u1.cu_context` by
    (`o1_ctx_shape unit.cu_context` by
       (irule o1_source_unit_ok_ctx_shape >> Cases_on `deploy` >> gvs[] >>
        metis_tac[checked_lower_vyper_deploy_unit_source_shape_mods,
                  lower_vyper_runtime_unit_source_unit_ok_mods]) >>
     `ALL_DISTINCT (unit_label_namespace unit)` by
       fs[unit_wf_def, unit_labels_wf_namespace] >>
     `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) =
        SOME (u1,s1)` by fs[run_pipeline_stage_def] >>
     `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
       simp[o1ContractSimplifyCfgStepTheory.simplify_cfg_step_contract] >>
     `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
     drule_all mapped_pass_stage >> strip_tac >>
     drule unit_wf_distinct_fn_names >> simp[ctx_distinct_fn_names_def]) >>
  qspecl_then [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
               `addr`,`art`,`u1`,`s1`] mp_tac o2_scfg_user_param_outputs_distinct >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY (\fn. fn_inst_wf fn /\ ricf_param_order_ok fn /\
               ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn))))
     u1.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  drule_all o2_readonly_not_write_reaching >> strip_tac >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem o2_lowered_guard_parts:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_premises ==> ^(guard_parts ``unit.cu_context``)
Proof
  cheat
QED

(* The run facts of the lowered unit, once, for the O1 tops and this
   statement alike.  It replaces the O1 tops' inline derivations: at runtime
   the case split on ctx_has_dalloca over lowered_unit_checked_dalloca_facts,
   lower_vyper_runtime_unit_memory_ok(_from_no_wrap)_mods,
   lower_vyper_runtime_unit_ptr_taint_mods and
   lower_vyper_runtime_unit_dload_{offset,headroom}_ok_mods in
   vyper_call_correct_guarded_mods and vyper_call_gas_sufficient_mods; at
   deploy the same split over deploy_selected_memory(_from_checked)_mods in
   linked_correct_exit_memory_tac.  Neither top's statement changes. *)
Theorem lower_vyper_unit_run_facts_mods:
  !deploy mods exps rp runtime_bc unit name lbl fn vs D.
    ^lowering_succeeds /\
    name = (if deploy then "__deploy" else "__entry") /\
    vs.vs_alloca_next = ^lowered_lo /\ w2n vs.vs_initial_fmp <= w2n vs.vs_fmp /\
    code_layout_valid vs /\
    (ctx_has_dalloca unit.cu_context ==>
     ^lowered_lo + unit_alloca_budget unit.cu_context +
       32 * ctx_dload_count unit.cu_context <= w2n vs.vs_initial_fmp) /\
    lookup_function name unit.cu_context.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    (!fuel. mem_safe_blocks fuel unit.cu_context fn
       (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                   vs_inst_idx := 0 |>)) /\
    (!fuel. ptr_safe_blocks F D ^lowered_lo fuel unit.cu_context fn [] FEMPTY
       entry_taint
       (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                   vs_inst_idx := 0 |>)) ==>
    ^lowered_run_facts
Proof
  cheat
QED

(* ===== Position 1: SimplifyCFG ===== *)

(* Position 1 runs on the lowered unit, which is O1-shaped (o1_source_unit_ok,
   lowered_source_unit_ok below), so the landed O1 pre-walk contract
   o1_contract_simplify_cfg_pre_walk carries o1_src_inv there (scfg_chain).
   The ShapeO2 carry is the table lowering member's owed row, written then as
   that contract's in-place generalization. *)

(* The equality line's carry, over the shape; used at ShapeO1.
   simplify_cfg_reachable_pv_obs_agree gives the pointer variables' agreement
   under o2_ptr_ok only. *)
Theorem simplify_cfg_stage_no_ptr_eq:
  !rp view C C' shape P.
    ctx_pass_stage rp (CFP_Simple VP_SimplifyCFG) view C C' /\
    o1_ctx_shape_at shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      C.ctx_functions /\
    ^(every_both ``no_ptr_eq`` ``C:venom_context``) /\
    ^(every_both ``fn_ptr_ok`` ``C:venom_context``) ==>
    ^(every_both ``no_ptr_eq`` ``C':venom_context``)
Proof
  cheat
QED

(* The kept non-terminators are those of the reachable part
   (simplify_cfg_fn_data_insts, at the O1 static shape) and the pointer graph
   is that part's (simplify_cfg_reachable_pointer_graph, under ssa_weak); here
   at ShapeO2 before SSA. *)
Theorem o2_simplify_cfg_inline_ptr_ok:
  !rp u sp u' sp' P W.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u sp =
      SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      u.cu_context.ctx_functions /\
    inline_ptr_ok P W ^(reach_fns ``u.cu_context``) ==>
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx u'.cu_context)
Proof
  cheat
QED

Theorem o2_simplify_cfg_guard_parts:
  !rp u sp u' sp'.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u sp =
      SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\ ^(guard_parts ``u.cu_context``) ==>
    ^(guard_parts ``u'.cu_context``)
Proof
  cheat
QED

(* Count lemma, SimplifyCFG: as the landed simplify_cfg_fn_dload_count_le,
   over every instruction id instead of the DLOADs'. *)
Theorem simplify_cfg_fn_inst_count_le:
  !f. wf_function f ==>
      LENGTH (fn_insts (simplify_cfg_fn f)) <= LENGTH (fn_insts f)
Proof
  rpt strip_tac >>
  `wf_function (simplify_cfg_fn f)` by
    (irule simplifyCfgCorrectnessTheory.simplify_cfg_preserves_wf_function >> simp[]) >>
  qabbrev_tac `ids = MAP (\i. i.inst_id) (fn_insts (simplify_cfg_fn f))` >>
  qabbrev_tac `orig = MAP (\i. i.inst_id) (fn_insts f)` >>
  `ALL_DISTINCT ids` by
    (simp[Abbr `ids`] >>
     irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
     fs[wf_function_def]) >>
  `set ids SUBSET set orig` by
    (simp[Abbr `ids`, Abbr `orig`, pred_setTheory.SUBSET_DEF,
          simplifyCfgDefsTheory.simplify_cfg_fn_def] >>
     metis_tac[simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_ids]) >>
  `CARD (set ids) <= CARD (set orig)` by
    (irule pred_setTheory.CARD_SUBSET >> simp[]) >>
  `CARD (set ids) = LENGTH ids` by simp[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  `CARD (set orig) <= LENGTH orig` by simp[CARD_LIST_TO_SET] >>
  fs[Abbr `ids`, Abbr `orig`] >> decide_tac
QED

(* ===== Position 2: the forwarding pair ===== *)

(* NONE 2.  pre_fmp_syntax_ok: the scratch o2_forwarding_walk_input_carry. *)
Theorem o2_pair_src_code:
  !rp u sp u' sp'.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY pre_fmp_syntax_ok u.cu_context.ctx_functions ==>
    EVERY pre_fmp_syntax_ok u'.cu_context.ctx_functions /\
    ^(fn_ptr_ok_carry ``u.cu_context`` ``u'.cu_context``)
Proof
  cheat
QED

Theorem o2_pair_no_ptr_eq:
  !rp u sp u' sp' P.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    ^(every_both ``no_ptr_eq`` ``u.cu_context``) /\
    ^(every_both ``fn_ptr_ok`` ``u.cu_context``) ==>
    ^(every_both ``no_ptr_eq`` ``u'.cu_context``)
Proof
  cheat
QED

(* NONE 6: form open.  Risk: the inliner's splice proofs use the check's
   single-occurrence clause; if the pair's output cannot satisfy it, the
   inliner's proof loses a hypothesis. *)
Theorem o2_pair_src_run:
  !rp u sp u' sp' lo D vs.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\ dead_wf D /\ o1_run_state_ok vs /\
    o1_src_inv D u.cu_context vs /\ ^(run_conj ``u.cu_context``) ==>
    ^(run_conj ``u'.cu_context``)
Proof
  cheat
QED

(* NONE 8.  Reserved intervals: run_fn_schedule_global_reserved. *)
Theorem o2_pair_fn_eom:
  !rp u sp u' sp'.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    EVERY (\fn. fn.fn_eom = NONE) u.cu_context.ctx_functions ==>
    EVERY (\fn. fn.fn_eom = NONE) u'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem o2_pair_fn_fmp_signature:
  !rp u sp u' sp'.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    EVERY (\fn. fn.fn_fmp_signature = NONE) u.cu_context.ctx_functions ==>
    EVERY (\fn. fn.fn_fmp_signature = NONE) u'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem o2_pair_global_reserved:
  !rp u sp u' sp'.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') ==>
    u'.cu_context.ctx_global_reserved = u.cu_context.ctx_global_reserved
Proof
  cheat
QED

(* Count lemma, the pair: operands change, copies go, nothing is added. *)
Theorem pair_block_fold_length[local]:
  (!st (i:num). LENGTH (SND (advance st i)).bb_instructions =
                LENGTH (SND st).bb_instructions) ==>
  LENGTH (SND (FOLDL advance (start : bool # basic_block) is)).bb_instructions =
  LENGTH (SND start).bb_instructions
Proof
  strip_tac >> qid_spec_tac `start` >> Induct_on `is` >> simp[] >> metis_tac[]
QED

Theorem pair_block_lengths[local]:
  LENGTH (SND (ircf_transform_block ctx bb)).bb_instructions =
    LENGTH bb.bb_instructions /\
  LENGTH (SND (ricf_pass_block ctx bb)).bb_instructions =
    LENGTH bb.bb_instructions
Proof
  simp[internalReturnCopyFwdDefsTheory.ircf_transform_block_def,
       readonlyInvokeCopyFwdDefsTheory.ricf_pass_block_def] >> conj_tac >>
  (irule (SIMP_RULE (srw_ss()) [] (Q.INST [`start` |-> `(F,bb)`] pair_block_fold_length)) >>
   simp[pairTheory.FORALL_PROD] >> map_every qx_gen_tac [`changed`, `cur`, `i`] >>
   IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[])
  >- (Cases_on `ircf_try_forward ctx cur i` >> simp[] >>
      drule internalReturnCopyFwdDefsTheory.ircf_try_forward_prefix_and_copy >> simp[]) >>
  Cases_on `ricf_try_forward ctx cur i` >>
  simp[pairTheory.FORALL_PROD] >> PairCases_on `x` >>
  simp[readonlyInvokeCopyFwdDefsTheory.ricf_apply_forward_def, indexedListsTheory.LENGTH_MAPi]
QED

Theorem pair_map_blocks_length_le[local]:
  (!bb. LENGTH (edit bb).bb_instructions <= LENGTH bb.bb_instructions) ==>
  LENGTH (fn_insts_blocks (MAP edit bs)) <= LENGTH (fn_insts_blocks bs)
Proof
  strip_tac >> Induct_on `bs` >> simp[fn_insts_blocks_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_LESS_EQ_MONO]
QED

Theorem pair_clear_nops_length_le[local]:
  LENGTH (fn_insts (clear_nops_function f)) <= LENGTH (fn_insts f)
Proof
  simp[fn_insts_def, passSharedDefsTheory.clear_nops_function_def] >>
  irule pair_map_blocks_length_le >>
  simp[passSharedDefsTheory.clear_nops_block_def, rich_listTheory.LENGTH_FILTER_LEQ]
QED

Theorem pair_ircf_length_le[local]:
  LENGTH (fn_insts (ircf_transform_function meta fns rma f)) <= LENGTH (fn_insts f)
Proof
  simp[internalReturnCopyFwdDefsTheory.ircf_transform_function_def] >> pairarg_tac >>
  rename1 `FOLDL _ _ f.fn_blocks = (changed, blocks)` >>
  qabbrev_tac `edit = ircf_transform_block (icf_build_ctx meta fns rma f)` >>
  `blocks = MAP (\bb. SND (edit bb)) f.fn_blocks` by
    (qspecl_then [`edit`, `f.fn_blocks`, `F`, `[]`] mp_tac
      invokeCopyFwdCommonDefsTheory.FOLDL_block_pass_SND >> fs[pairTheory.UNCURRY]) >>
  `LENGTH (fn_insts (f with fn_blocks := blocks)) <= LENGTH (fn_insts f)` by
    (simp[fn_insts_def] >> irule pair_map_blocks_length_le >>
     simp[Abbr `edit`, pair_block_lengths]) >>
  Cases_on `changed` >> simp[] >> metis_tac[pair_clear_nops_length_le, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem pair_ricf_step_length_le[local]:
  LENGTH (fn_insts (SND (ricf_function_step ctx f))) <= LENGTH (fn_insts f)
Proof
  simp[readonlyInvokeCopyFwdDefsTheory.ricf_function_step_def] >> pairarg_tac >>
  rename1 `FOLDL _ _ f.fn_blocks = (changed, blocks)` >>
  `blocks = MAP (\bb. SND (ricf_pass_block ctx bb)) f.fn_blocks` by
    (qspecl_then [`ricf_pass_block ctx`, `f.fn_blocks`, `F`, `[]`] mp_tac
      invokeCopyFwdCommonDefsTheory.FOLDL_block_pass_SND >> fs[pairTheory.UNCURRY]) >>
  simp[fn_insts_def] >> irule pair_map_blocks_length_le >> simp[pair_block_lengths]
QED

Theorem pair_ricf_length_le[local]:
  LENGTH (fn_insts (ricf_transform_function meta fns rma f)) <= LENGTH (fn_insts f)
Proof
  simp[readonlyInvokeCopyFwdDefsTheory.ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G advance (T,ctx0,f)` >>
  Cases_on `OWHILE G advance (T,ctx0,f)` >> simp[] >> PairCases_on `x` >> simp[] >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(_,_,cur). LENGTH (fn_insts cur) <= LENGTH (fn_insts f)`]
    |> Q.SPECL [`G`, `advance`, `(T,ctx0,f)`]) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> PairCases_on `x` >> fs[Abbr `advance`, pairTheory.UNCURRY] >>
      qmatch_goalsub_rename_tac `ricf_function_step step_ctx cur` >>
      mp_tac (Q.INST [`ctx` |-> `step_ctx`, `f` |-> `cur`] pair_ricf_step_length_le) >>
      rw[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >>
  rw[] >> metis_tac[pair_clear_nops_length_le, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem pair_pass_fold_length_le[local]:
  run_configured_fn_pass_fold execute_configured_fn_pass rp
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
    u sp f [] [] = SOME (g,labels,rels,sp') ==>
  labels = [] /\ LENGTH (fn_insts g) <= LENGTH (fn_insts f)
Proof
  simp[venomFnScheduleRunnerTheory.run_configured_fn_pass_fold_def,
       venomPassDispatcherTheory.execute_configured_fn_pass_def,
       venomPassDispatcherTheory.fn_pass_output_def,
       unitLabelMapTheory.resolve_label_map_def, unitLabelMapTheory.resolve_label_entries_def,
       AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  metis_tac[pair_ircf_length_le, pair_ricf_length_le, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem pair_one_name_length_le[local]:
  run_configured_fn_passes execute_configured_fn_pass rp
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
    name u sp = SOME (u',sp') /\ MEM g u'.cu_context.ctx_functions ==>
  ?f. MEM f u.cu_context.ctx_functions /\ LENGTH (fn_insts g) <= LENGTH (fn_insts f)
Proof
  strip_tac >> drule o1FnScheduleDecompHelpersTheory.run_configured_fn_passes_success >> strip_tac >>
  drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >> strip_tac >>
  drule pair_pass_fold_length_le >> strip_tac >> gvs[] >>
  drule unitLabelMapIdentityTheory.apply_unit_label_map_context >> simp[] >> strip_tac >>
  drule o1FnScheduleDecompHelpersTheory.replace_unique_function_MAP >> strip_tac >>
  gvs[venomFnScheduleRunnerPropsTheory.apply_unit_data_relabels_context, MEM_MAP] >>
  qmatch_goalsub_rename_tac `if h.fn_name = orig.fn_name then new_fn else h` >>
  IF_CASES_TAC >- (qexists_tac `orig` >> simp[]) >> qexists_tac `h` >> simp[]
QED

Theorem pair_named_length_le[local]:
  !names u sp u' sp' g.
    run_named_fn_schedules execute_configured_fn_pass rp
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
      names u sp = SOME (u',sp') /\ MEM g u'.cu_context.ctx_functions ==>
    ?f. MEM f u.cu_context.ctx_functions /\ LENGTH (fn_insts g) <= LENGTH (fn_insts f)
Proof
  Induct >- (simp[run_named_fn_schedules_def] >> rpt strip_tac >> qexists_tac `g` >> simp[]) >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  drule_all_then strip_assume_tac pair_one_name_length_le >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem o2_pair_inst_count_le:
  !rp u sp u' sp' fn'.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    MEM fn' u'.cu_context.ctx_functions ==>
    ?fn. MEM fn u.cu_context.ctx_functions /\
         LENGTH (fn_insts fn') <= LENGTH (fn_insts fn)
Proof
  simp[run_pipeline_stage_def, run_mapped_functions_def] >> metis_tac[pair_named_length_le]
QED

(* ----- Marks equal: every analysis the pair computes is its input's ----- *)

fun contrib_at fns defs i = Term.beta_conv (mk_comb (rma_contrib fns defs, i))

Triviality rma_invoke_mono:
  (!nm k. rma_is_readonly lo nm k ==> rma_is_readonly hi nm k) ==>
  rma_handle_invoke fns hi root inst SUBSET
  rma_handle_invoke fns lo root inst
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[rma_handle_invoke_def] >>
  Cases_on `h` >>
  simp[SUBSET_DEF, IN_BIGUNION, MEM_MAPi, PULL_EXISTS,
       GSYM rma_is_readonly_callee_arg] >>
  rpt strip_tac >>
  rename1 `j < LENGTH _` >>
  qexists_tac `j` >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  rename1 `inst.inst_operands = Label nm :: args` >>
  Cases_on `rma_is_readonly lo nm j` >> fs[] >>
  Cases_on `rma_is_readonly hi nm j` >> fs[] >> metis_tac[]
QED

Triviality rma_fn_length:
  LENGTH (rma_analyze_fn fns st defs info fn) = LENGTH info.fpi_invoke_params
Proof
  rw[rma_analyze_fn_def]
QED

Triviality rma_fn_mono:
  (!nm k. rma_is_readonly lo nm k ==> rma_is_readonly hi nm k) /\
  k < LENGTH (rma_analyze_fn fns lo defs info fn) /\
  EL k (rma_analyze_fn fns lo defs info fn) ==>
  k < LENGTH (rma_analyze_fn fns hi defs info fn) /\
  EL k (rma_analyze_fn fns hi defs info fn)
Proof
  strip_tac >>
  drule_all rma_analyze_fn_readonly >> strip_tac >>
  Cases_on `info.fpi_invoke_params = []` >> fs[] >>
  simp[rma_fn_length] >>
  simp[rma_analyze_fn_def, EL_GENLIST, LIST_TO_SET_MAP, IN_BIGUNION_IMAGE,
       GSYM IMP_DISJ_THM] >>
  rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  rename1 `MEM inst bb.bb_instructions` >>
  last_x_assum (qspecl_then [`bb`, `inst`] mp_tac) >>
  simp[] >> Cases_on `inst.inst_opcode = INVOKE` >> fs[] >>
  drule rma_invoke_mono >> simp[SUBSET_DEF] >> metis_tac[]
QED

Triviality rma_map_lookup:
  ALL_DISTINCT (MAP (\g. g.fn_name) fns) /\ MEM fn fns ==>
  FLOOKUP (FOLDL (\m g. m |+ (g.fn_name, f g)) FEMPTY fns) fn.fn_name =
    SOME (f fn)
Proof
  strip_tac >> rewrite_tac[FOLDL_FUPDATE_LIST] >>
  irule mem_to_flookup >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >>
  qexists_tac `fn` >> simp[]
QED

(* A round with its two per-function lookup tables resolved. *)
fun rma_update eval = ``
  \(ch, st) (fn:ir_function).
    if ^eval st fn = (case FLOOKUP st fn.fn_name of NONE => [] | SOME old => old)
    then (ch,st) else (T,st |+ (fn.fn_name,^eval st fn))``

fun rma_eval fns meta = ``
  \st fn. rma_analyze_fn ^fns st (fn_var_defs fn) (collect_param_info ^meta fn) fn``

fun rma_infos fns meta = ``
  FOLDL (\m g. m |+ (g.fn_name,collect_param_info ^meta g)) FEMPTY ^fns``

fun rma_dfgs fns = ``
  FOLDL (\m g. m |+ (g.fn_name,fn_var_defs g)) FEMPTY ^fns``

val left_fns = ``fns:ir_function list``
val right_fns = ``fns':ir_function list``
val rma_meta = ``meta:(string,invoke_fn_meta) fmap``

Triviality rma_step_resolve:
  ALL_DISTINCT (MAP (\g. g.fn_name) fns) ==>
  rma_fixpoint_step fns ^(rma_infos left_fns rma_meta) ^(rma_dfgs left_fns) st =
  FOLDL ^(rma_update (rma_eval left_fns rma_meta)) (F,st) fns
Proof
  strip_tac >> simp[rma_fixpoint_step_def] >>
  irule FOLDL_CONG >> simp[pairTheory.FORALL_PROD, rma_map_lookup]
QED

fun rma_top fns meta = ``
  FOLDL (\m fn. m |+ (fn.fn_name,
    GENLIST (\i. T) (LENGTH (collect_param_info ^meta fn).fpi_invoke_params)))
    FEMPTY ^fns``

Triviality rma_init_resolve:
  ALL_DISTINCT (MAP (\g. g.fn_name) fns) ==>
  rma_init_state fns ^(rma_infos left_fns rma_meta) = ^(rma_top left_fns rma_meta)
Proof
  strip_tac >> simp[rma_init_state_def] >>
  irule FOLDL_CONG >> simp[rma_map_lookup]
QED

Triviality rma_top_readonly:
  ALL_DISTINCT (MAP (\g. g.fn_name) fns) /\ MEM fn fns /\
  k < LENGTH (collect_param_info meta fn).fpi_invoke_params ==>
  rma_is_readonly ^(rma_top left_fns rma_meta) fn.fn_name k
Proof
  strip_tac >> simp[rma_is_readonly_iff, rma_map_lookup, EL_GENLIST]
QED

Triviality rma_round_ind:
  P start /\
  (!fn st. MEM fn fns /\ P st ==> P (st |+ (fn.fn_name, ev st fn))) ==>
  P (SND (FOLDL ^(rma_update ``ev:(string,bool list) fmap -> ir_function -> bool list``) (ch,start) fns))
Proof
  map_every qid_spec_tac [`ch`, `start`, `fns`] >>
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >> first_x_assum irule >> metis_tac[]
QED

Triviality rma_round_cong:
  LIST_REL (\fn fn'. fn.fn_name = fn'.fn_name /\
    !st. P st ==> ev st fn = ev':(string,bool list) fmap -> ir_function -> bool list st fn') xs ys /\
  (!fn st. MEM fn xs /\ P st ==> P (st |+ (fn.fn_name, ev st fn))) /\ P st ==>
  FOLDL ^(rma_update ``ev:(string,bool list) fmap -> ir_function -> bool list``) (ch,st) xs =
  FOLDL ^(rma_update ``ev':(string,bool list) fmap -> ir_function -> bool list``) (ch,st) ys
Proof
  map_every qid_spec_tac [`ch`, `st`, `ys`, `xs`] >>
  Induct >> Cases_on `ys` >> simp[] >> rpt gen_tac >> strip_tac >>
  fs[] >> IF_CASES_TAC >> first_x_assum irule >> metis_tac[]
QED

Triviality rma_update_readonly:
  rma_is_readonly (st |+ (nm,ls)) name k <=>
    if nm = name then k < LENGTH ls /\ EL k ls else
    rma_is_readonly st name k
Proof
  rw[rma_is_readonly_iff, FLOOKUP_UPDATE]
QED

Triviality rma_pow_cong:
  P x /\ (!y. P y ==> P (f y) /\ g y = f y) ==>
  !n. FUNPOW g n x = FUNPOW f n x
Proof
  strip_tac >>
  `!n. P (FUNPOW f n x) /\ FUNPOW g n x = FUNPOW f n x`
    by (Induct >> fs[arithmeticTheory.FUNPOW_SUC]) >>
  simp[]
QED

Triviality rma_owhile_cong:
  P x /\ (!y. P y ==> P (f y) /\ g y = f y) ==>
  OWHILE guard g x = OWHILE guard f x
Proof
  strip_tac >> drule_all rma_pow_cong >> simp[OWHILE_def]
QED

Triviality rma_list_rel_metadata:
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
    collect_param_info meta fn' = collect_param_info meta fn /\ R fn fn')
    fns fns' ==>
  MAP (\fn. fn.fn_name) fns' = MAP (\fn. fn.fn_name) fns /\
  ^(rma_top right_fns rma_meta) = ^(rma_top left_fns rma_meta)
Proof
  strip_tac >>
  `MAP (\fn. (fn.fn_name,collect_param_info meta fn)) fns' =
   MAP (\fn. (fn.fn_name,collect_param_info meta fn)) fns` suffices_by
    (simp[FOLDL_FUPDATE_LIST] >> strip_tac >>
     conj_tac
     >- (qpat_x_assum `MAP _ _ = _` (mp_tac o AP_TERM ``MAP (FST : string # fn_param_info -> string)``) >>
         simp[MAP_MAP_o, combinTheory.o_DEF]) >>
     qpat_x_assum `MAP _ _ = _` (mp_tac o AP_TERM
       ``MAP (\(nm:string,info:fn_param_info). (nm,GENLIST (\i. T) (LENGTH info.fpi_invoke_params)))``) >>
     simp[MAP_MAP_o, combinTheory.o_DEF]) >>
  pop_assum mp_tac >> map_every qid_spec_tac [`fns'`, `fns`] >>
  Induct >> gen_tac >> Cases_on `fns'` >> simp[] >>
  rpt strip_tac >> gvs[]
QED

Triviality rma_bound_at_exit:
  ALL_DISTINCT (MAP (\g. g.fn_name) fns) /\
  OWHILE FST advance (T,^(rma_top left_fns rma_meta)) = SOME (ch,lim) /\
  advance = (\p. rma_fixpoint_step fns ^(rma_infos left_fns rma_meta)
    ^(rma_dfgs left_fns) (SND p)) ==>
  !nm k. rma_is_readonly lim nm k ==>
    rma_is_readonly ^(rma_top left_fns rma_meta) nm k
Proof
  strip_tac >>
  qabbrev_tac `top = ^(rma_top left_fns rma_meta)` >>
  `!p. (!nm k. rma_is_readonly (SND p) nm k ==> rma_is_readonly top nm k) ==>
       !nm k. rma_is_readonly (SND (advance p)) nm k ==> rma_is_readonly top nm k`
    by (PairCases >> simp[] >> strip_tac >>
        qpat_x_assum `advance = _` SUBST_ALL_TAC >>
        rename1 `rma_fixpoint_step _ _ _ cur` >>
        simp[rma_step_resolve] >>
        mp_tac (Q.INST
          [`P` |-> `\st. !nm k. rma_is_readonly st nm k ==> rma_is_readonly top nm k`,
           `ev` |-> `^(rma_eval left_fns rma_meta)`, `start` |-> `cur`, `ch` |-> `F`]
          rma_round_ind) >>
        simp[rma_update_readonly, rma_fn_length] >>
        impl_tac >- (
          rpt gen_tac >> strip_tac >> rpt gen_tac >>
          IF_CASES_TAC >> gvs[] >>
          strip_tac >> qunabbrev_tac `top` >>
          irule rma_top_readonly >> simp[]) >>
        simp[]) >>
  mp_tac (Q.SPECL [`FST`, `advance`, `(T,top)`]
    (Q.INST [`P` |-> `\p. !nm k. rma_is_readonly (SND p) nm k ==>
       rma_is_readonly top nm k`]
     (INST_TYPE [alpha |-> ``:bool # (string,bool list) fmap``] OWHILE_INV_IND))) >>
  simp[] >> impl_tac >- metis_tac[] >>
  simp[]
QED

Triviality rma_fixed_bound_update:
  (!nm k. rma_is_readonly lim nm k ==> rma_is_readonly st nm k) /\
  rma_analyze_fn fns lim (fn_var_defs fn) info fn =
    (case FLOOKUP lim fn.fn_name of NONE => [] | SOME old => old) ==>
  !nm k. rma_is_readonly lim nm k ==>
    rma_is_readonly (st |+ (fn.fn_name,
      rma_analyze_fn fns st (fn_var_defs fn) info fn)) nm k
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `rma_is_readonly lim nm k` >>
  simp[rma_update_readonly] >>
  Cases_on `fn.fn_name = nm` >> simp[] >>
  qpat_x_assum `rma_is_readonly lim nm k` mp_tac >>
  simp[rma_is_readonly_iff] >> strip_tac >>
  fs[] >> irule rma_fn_mono >> qexists_tac `lim` >> simp[]
QED

(* Monotone iteration: the fixpoint starts at all-readonly and only removes
   marks, so every state it passes is at or above its result; steps that agree
   there give the same result (on rma_fixpoint_fold_unchanged). *)
Theorem rma_analyze_steps_agree_above:
  !meta C C'.
    ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
    LIST_REL (\fn fn'.
      fn'.fn_name = fn.fn_name /\
      collect_param_info meta fn' = collect_param_info meta fn /\
      !st. (!nm k. rma_is_readonly (rma_analyze meta C) nm k ==>
                   rma_is_readonly st nm k) ==>
           rma_analyze_fn C'.ctx_functions st (fn_var_defs fn')
             (collect_param_info meta fn') fn' =
           rma_analyze_fn C.ctx_functions st (fn_var_defs fn)
             (collect_param_info meta fn) fn)
      C.ctx_functions C'.ctx_functions ==>
    rma_analyze meta C' = rma_analyze meta C
Proof
  rpt gen_tac >> strip_tac >>
  drule (SIMP_RULE (srw_ss()) [] (Q.INST [`R` |->
    `\fn fn'. !st. (!nm k. rma_is_readonly (rma_analyze meta C) nm k ==>
                            rma_is_readonly st nm k) ==>
        rma_analyze_fn C'.ctx_functions st (fn_var_defs fn')
          (collect_param_info meta fn') fn' =
        rma_analyze_fn C.ctx_functions st (fn_var_defs fn)
          (collect_param_info meta fn) fn`] rma_list_rel_metadata)) >> strip_tac >>
  `ALL_DISTINCT (MAP (\g. g.fn_name) C'.ctx_functions)` by simp[] >>
  qabbrev_tac `fns = C.ctx_functions` >>
  qabbrev_tac `fns' = C'.ctx_functions` >>
  qabbrev_tac `top = ^(rma_top left_fns rma_meta)` >>
  qabbrev_tac `src = \(ch:bool, st). rma_fixpoint_step fns ^(rma_infos left_fns rma_meta)
    ^(rma_dfgs left_fns) st` >>
  qabbrev_tac `dst = \(ch:bool, st). rma_fixpoint_step fns' ^(rma_infos right_fns rma_meta)
    ^(rma_dfgs right_fns) st` >>
  `(\(ch:bool, st:(string,bool list) fmap). ch) = FST`
    by simp[FUN_EQ_THM, pairTheory.FORALL_PROD] >>
  `rma_analyze meta C =
      (case OWHILE FST src (T,top) of NONE => FEMPTY | SOME (_,out) => out)`
    by (simp[rma_analyze_def, rma_init_resolve] >>
        gvs[Abbr `src`, Abbr `top`]) >>
  `rma_analyze meta C' =
      (case OWHILE FST dst (T,top) of NONE => FEMPTY | SOME (_,out) => out)`
    by (simp[rma_analyze_def, rma_init_resolve] >>
        gvs[Abbr `dst`, Abbr `top`]) >>
  `OWHILE FST dst (T,top) = OWHILE FST src (T,top)` suffices_by simp[] >>
  qabbrev_tac `lim = rma_analyze meta C` >>
  `!nm k. rma_is_readonly lim nm k ==> rma_is_readonly top nm k`
    by (Cases_on `OWHILE FST src (T,top)` >> fs[]
        >- fs[rma_is_readonly_iff] >>
        PairCases_on `x` >> fs[pairTheory.pair_case_def] >>
        mp_tac (Q.INST [`ch` |-> `x0`, `lim` |-> `x1`, `advance` |-> `src`]
          rma_bound_at_exit) >>
        fs[Abbr `top`, Abbr `src`, FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
  `!fn st. MEM fn fns /\ (!nm k. rma_is_readonly lim nm k ==>
       rma_is_readonly st nm k) ==>
       !nm k. rma_is_readonly lim nm k ==>
       rma_is_readonly (st |+ (fn.fn_name,
          rma_analyze_fn fns st (fn_var_defs fn) (collect_param_info meta fn) fn))
          nm k`
    by (Cases_on `OWHILE FST src (T,top)` >> fs[]
        >- fs[rma_is_readonly_iff] >>
        PairCases_on `x` >> fs[pairTheory.pair_case_def] >>
        `rma_fixpoint_step fns ^(rma_infos left_fns rma_meta)
            ^(rma_dfgs left_fns) x1 = (F,x1)`
          by (irule rma_owhile_fixpoint >>
              gvs[Abbr `src`, pairTheory.FORALL_PROD] >>
              metis_tac[]) >>
        drule rma_fixpoint_step_unchanged >> strip_tac >>
        rpt gen_tac >> strip_tac >>
        mp_tac (Q.INST [`lim` |-> `x1`, `info` |-> `collect_param_info meta fn`]
          rma_fixed_bound_update) >>
        simp[] >> impl_tac >- (
          first_x_assum (qspec_then `fn` mp_tac) >>
          simp[rma_map_lookup]) >>
        simp[]) >>
  qunabbrev_tac `lim` >>
  qpat_x_assum `rma_analyze meta C = _` kall_tac >>
  qpat_x_assum `rma_analyze meta C' = _` kall_tac >>
  mp_tac (Q.INST [`P` |-> `\p. !nm k. rma_is_readonly (rma_analyze meta C) nm k ==>
      rma_is_readonly (SND p) nm k`,
    `guard` |-> `FST`, `g` |-> `dst`, `f` |-> `src`, `x` |-> `(T,top)`]
    (INST_TYPE [alpha |-> ``:bool # (string,bool list) fmap``] rma_owhile_cong)) >>
  impl_tac >- (
    simp[Abbr `src`, Abbr `dst`, pairTheory.FORALL_PROD, rma_step_resolve] >>
    rpt gen_tac >> strip_tac >> conj_tac
    >- (rename1 `rma_is_readonly (SND (FOLDL _ (F,cur) _)) _ _` >>
        mp_tac (Q.INST
          [`P` |-> `\st. !nm k. rma_is_readonly (rma_analyze meta C) nm k ==> rma_is_readonly st nm k`,
           `ev` |-> `^(rma_eval left_fns rma_meta)`, `start` |-> `cur`, `ch` |-> `F`]
          rma_round_ind) >> simp[]) >>
    rename1 `FOLDL _ (F,cur) _ = _` >>
    mp_tac (Q.INST
      [`P` |-> `\st. !nm k. rma_is_readonly (rma_analyze meta C) nm k ==> rma_is_readonly st nm k`,
       `ev` |-> `^(rma_eval left_fns rma_meta)`,
       `ev'` |-> `^(rma_eval right_fns rma_meta)`,
       `xs` |-> `fns`, `ys` |-> `fns'`, `ch` |-> `F`, `st` |-> `cur`]
      rma_round_cong) >>
    simp[] >> impl_tac >- (
      irule LIST_REL_mono >>
      first_assum (irule_at (Pos last)) >> simp[] >> metis_tac[]) >>
    simp[]) >>
  simp[]
QED

Triviality rma_bigunion_blocks:
  BIGUNION (set (MAP (\bb. BIGUNION (set (MAP contrib bb.bb_instructions))) bbs)) =
  BIGUNION (IMAGE contrib (set (FLAT (MAP (\bb. bb.bb_instructions) bbs))))
Proof
  Induct_on `bbs` >>
  simp[GSYM LIST_TO_SET_MAP, LIST_TO_SET_APPEND, BIGUNION_UNION]
QED

Triviality rma_mutable_insts:
  rma_analyze_fn fns st defs info fn =
    GENLIST (\k. k NOTIN BIGUNION
      (IMAGE ^(rma_contrib ``fns:ir_function list`` ``defs:(string,instruction list) fmap``)
        (set (fn_insts fn)))) (LENGTH info.fpi_invoke_params)
Proof
  Cases_on `info.fpi_invoke_params = []` >>
  simp[rma_analyze_fn_def, fn_insts_def, fn_insts_blocks_flat,
       rma_bigunion_blocks, Excl "IN_BIGUNION"]
QED

(* The edit lemma: an edit whose instructions contribute the same mutable
   positions, up to empty contributions, leaves a function's step alone. *)
Theorem rma_analyze_fn_contrib_edit:
  !fns fns' st info fn fn'.
    (!inst'. MEM inst' (fn_insts fn') ==>
       ^(contrib_at ``fns':ir_function list`` ``fn_var_defs fn'`` ``inst':instruction``) = {} \/
       ?inst. MEM inst (fn_insts fn) /\
              ^(contrib_at ``fns':ir_function list`` ``fn_var_defs fn'`` ``inst':instruction``) =
              ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``inst:instruction``)) /\
    (!inst. MEM inst (fn_insts fn) ==>
       ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``inst:instruction``) = {} \/
       ?inst'. MEM inst' (fn_insts fn') /\
               ^(contrib_at ``fns':ir_function list`` ``fn_var_defs fn'`` ``inst':instruction``) =
               ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``inst:instruction``)) ==>
    rma_analyze_fn fns' st (fn_var_defs fn') info fn' =
    rma_analyze_fn fns st (fn_var_defs fn) info fn
Proof
  rpt gen_tac >> strip_tac >>
  simp[rma_mutable_insts] >>
  AP_THM_TAC >> AP_TERM_TAC >> CONV_TAC FUN_EQ_CONV >>
  rewrite_tac[IN_BIGUNION_IMAGE] >> simp[] >>
  metis_tac[NOT_IN_EMPTY]
QED

Triviality icf_single_def:
  dfg_get_def (dfg_build_function fn) v = SOME inst /\
  v NOTIN icf_multi_defined_vars fn ==>
  FLOOKUP (fn_var_defs fn) v = SOME [inst]
Proof
  strip_tac >> drule dfg_build_function_correct >> strip_tac >>
  drule_all fn_var_defs_mem >> strip_tac >>
  fs[icf_multi_defined_vars_def] >>
  rename1 `MEM inst producers` >>
  Cases_on `producers` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Triviality icf_assign_alloca_param_empty:
  !md dfg visited v fn r inst pidx n.
    md = icf_multi_defined_vars fn /\ dfg = dfg_build_function fn /\
    icf_assign_root md dfg visited v = SOME r /\
    dfg_get_def dfg r = SOME inst /\ icf_is_alloca inst /\
    (!w ins. w IN visited /\ dfg_get_def dfg w = SOME ins ==> ~icf_is_alloca ins) ==>
    root_param_indices (fn_var_defs fn) pidx n visited v = {}
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `icf_assign_root _ _ _ _ = SOME _` mp_tac >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN icf_multi_defined_vars fn` >> simp[] >>
  Cases_on `v IN visited` >> simp[]
  >- (strip_tac >> gvs[] >>
      qpat_x_assum `!w ins. _` drule_all >> simp[]) >>
  Cases_on `icf_assign_predecessor (dfg_build_function fn) v` >> simp[]
  >- (strip_tac >> gvs[] >> drule_all icf_single_def >> strip_tac >>
      rename1 `FLOOKUP (fn_var_defs fn) root = SOME [inst]` >>
      ONCE_REWRITE_TAC[root_param_indices_def] >>
      Cases_on `FLOOKUP pidx root` >>
      fs[icf_is_alloca_def, root_from_inst_ops_def, Once root_param_indices_def]) >>
  strip_tac >>
  qpat_x_assum `icf_assign_predecessor _ _ = SOME _` mp_tac >>
  simp[icf_assign_predecessor_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all icf_single_def >> strip_tac >>
  ONCE_REWRITE_TAC[root_param_indices_def] >>
  Cases_on `FLOOKUP pidx v` >>
  simp[root_from_inst_ops_def] >>
  simp[Once root_param_indices_def, CONJUNCT1 (CONJUNCT2 root_param_indices_def)] >>
  first_x_assum irule >> simp[] >> rpt strip_tac >> gvs[icf_is_alloca_def] >> res_tac
QED

(* A forwarding source or destination whose assign root is an ALLOCA traces
   to no parameter: a removed copy's write offset and a rewritten address
   contribute nothing on either side. *)
Theorem icf_alloca_root_param_empty:
  !fn_meta fns rma fn v r inst pidx n.
    wf_function fn /\
    icf_assign_root (icf_build_ctx fn_meta fns rma fn).icf_multi_defined
      (icf_build_ctx fn_meta fns rma fn).icf_dfg {} v = SOME r /\
    dfg_get_def (icf_build_ctx fn_meta fns rma fn).icf_dfg r = SOME inst /\
    icf_is_alloca inst ==>
    root_param_indices (fn_var_defs fn) pidx n {} v = {}
Proof
  simp[icf_build_ctx_def] >> rpt strip_tac >>
  irule icf_assign_alloca_param_empty >> simp[] >>
  metis_tac[]
QED

val origin_inst = ``\i. root_from_inst_ops i = [] ==> i.inst_opcode = PARAM``

fun origin_defs defs v = ``
  FILTER ^origin_inst (case FLOOKUP ^defs ^v of NONE => [] | SOME ds => ds)``

Triviality rma_origin_filter:
  EXISTS (\i. i.inst_opcode = PARAM) (FILTER ^origin_inst ds) =
    EXISTS (\i. i.inst_opcode = PARAM) ds /\
  FLAT (MAP root_from_inst_ops (FILTER ^origin_inst ds)) =
    FLAT (MAP root_from_inst_ops ds)
Proof
  Induct_on `ds` >> fs[] >> rw[] >> fs[]
QED

Triviality rma_root_unfold:
  root_param_indices defs pidx n visited v =
    if v IN visited then count n else
    (case FLOOKUP pidx v of NONE => {} | SOME k =>
      if EXISTS (\i. i.inst_opcode = PARAM)
          ^(origin_defs ``defs:(string,instruction list) fmap`` ``v:string``)
      then {k} else {}) UNION
    root_param_indices_list defs pidx n (v INSERT visited)
      (FLAT (MAP root_from_inst_ops
        ^(origin_defs ``defs:(string,instruction list) fmap`` ``v:string``)))
Proof
  ONCE_REWRITE_TAC[root_param_indices_def] >>
  Cases_on `FLOOKUP defs v` >> Cases_on `FLOOKUP pidx v` >>
  simp[rma_origin_filter, CONJUNCT2 root_param_indices_def]
QED

Triviality rma_root_defs_cong:
  (!defs pidx n visited v.
    !other. (!w. ^(origin_defs ``defs:(string,instruction list) fmap`` ``w:string``) =
                 ^(origin_defs ``other:(string,instruction list) fmap`` ``w:string``)) ==>
    root_param_indices defs pidx n visited v = root_param_indices other pidx n visited v) /\
  (!defs pidx n visited vs.
    !other. (!w. ^(origin_defs ``defs:(string,instruction list) fmap`` ``w:string``) =
                 ^(origin_defs ``other:(string,instruction list) fmap`` ``w:string``)) ==>
    root_param_indices_list defs pidx n visited vs =
    root_param_indices_list other pidx n visited vs)
Proof
  ho_match_mp_tac root_param_indices_ind >> rpt strip_tac
  >- (Cases_on `v IN visited` >> ONCE_REWRITE_TAC[rma_root_unfold] >> simp[] >>
      qpat_assum `!w. FILTER _ _ = _` (qspec_then `v` (fn th =>
        PURE_REWRITE_TAC [SYM th])) >>
      Cases_on `FLOOKUP defs v` >> fs[rma_origin_filter, CONJUNCT2 root_param_indices_def] >>
      first_x_assum (qspec_then `other` mp_tac) >> simp[]) >>
  fs[CONJUNCT2 root_param_indices_def] >> metis_tac[]
QED

Triviality icf_assign_root_single:
  !md dfg visited v r. icf_assign_root md dfg visited v = SOME r ==> r NOTIN md
Proof
  recInduct icf_assign_root_ind >> rpt gen_tac >> strip_tac >> gen_tac >>
  ONCE_REWRITE_TAC[icf_assign_root_observation] >>
  Cases_on `v IN md` >> simp[] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `icf_assign_predecessor dfg v` >> simp[] >>
  fs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality ircf_alias_param_path:
  !fn root v. ircf_alias fn root v ==> !ai.
    dfg_get_def (dfg_build_function fn) root = SOME ai /\ icf_is_alloca ai /\
    (!w. ircf_alias fn root w ==> w NOTIN icf_multi_defined_vars fn) ==>
    ?path.
      v IN path /\
      (!w i. w IN path /\ FLOOKUP (fn_var_defs fn) w = SOME [i] ==>
        set (root_from_inst_ops i) SUBSET path DELETE v) /\
      (!visited pidx n. DISJOINT visited path ==>
        root_param_indices (fn_var_defs fn) pidx n visited v = {})
Proof
  ho_match_mp_tac ircf_alias_strongind >> conj_tac
  >- (rpt strip_tac >> qexists_tac `{root}` >>
      `root NOTIN icf_multi_defined_vars fn` by metis_tac[ircf_alias_refl] >>
      drule_all icf_single_def >> strip_tac >> fs[icf_is_alloca_def] >>
      simp[DISJOINT_SYM, SUBSET_DEF] >>
      rpt strip_tac >> ONCE_REWRITE_TAC[root_param_indices_def] >>
      Cases_on `FLOOKUP pidx root` >>
      simp[root_from_inst_ops_def, CONJUNCT2 root_param_indices_def]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `ai` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `inst.inst_outputs = [out]` >>
  `out NOTIN icf_multi_defined_vars fn` by metis_tac[ircf_alias_assign] >>
  `FLOOKUP (fn_var_defs fn) out = SOME [inst]`
    by (drule fn_var_defs_mem >> simp[] >> strip_tac >>
        fs[icf_multi_defined_vars_def] >>
        rename1 `MEM inst ds` >> Cases_on `ds` >> gvs[] >>
        Cases_on `t` >> gvs[]) >>
  `root_from_inst_ops inst = [] \/ root_from_inst_ops inst = [v]`
    by (qpat_x_assum `MEM (Var v) inst.inst_operands` mp_tac >>
        simp[root_from_inst_ops_def] >>
        Cases_on `inst.inst_operands` >> simp[] >>
        rename1 `inst.inst_operands = arg :: args` >>
        Cases_on `args` >> Cases_on `arg` >> simp[])
  >- (qexists_tac `{out}` >>
      simp[DISJOINT_SYM, rma_root_unfold, SUBSET_DEF] >>
      rpt gen_tac >> Cases_on `FLOOKUP pidx out` >>
      simp[CONJUNCT2 root_param_indices_def]) >>
  rename1 `inst.inst_outputs = [out]` >>
  `out NOTIN path` by (strip_tac >> qpat_assum `!w i. _`
    (qspecl_then [`out`,`inst`] mp_tac) >> simp[SUBSET_DEF]) >>
  qexists_tac `out INSERT path` >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[SUBSET_DEF] >> metis_tac[]) >>
  fs[] >> rpt gen_tac >> strip_tac >> ONCE_REWRITE_TAC[root_param_indices_def] >>
  Cases_on `FLOOKUP pidx out` >>
  fs[DISJOINT_INSERT, CONJUNCT2 root_param_indices_def] >>
  first_x_assum irule >> simp[DISJOINT_SYM]
QED

Triviality ircf_alias_param_empty:
  icf_collect_aliases (icf_multi_defined_vars fn) (dfg_build_function fn) root =
    SOME aliases /\
  root NOTIN icf_multi_defined_vars fn /\
  dfg_get_def (dfg_build_function fn) root = SOME ai /\ icf_is_alloca ai /\
  v IN aliases ==>
  root_param_indices (fn_var_defs fn) pidx n {} v = {}
Proof
  strip_tac >> drule icf_collect_aliases_ircf_alias >> strip_tac >>
  `DISJOINT (aliases DELETE root) (icf_multi_defined_vars fn)`
    by (qpat_x_assum `icf_collect_aliases _ _ _ = _` mp_tac >>
        simp[icf_collect_aliases_def] >> strip_tac >> gvs[AllCaseEqs()]) >>
  gvs[] >> fs[IN_DISJOINT] >>
  drule ircf_alias_param_path >>
  disch_then (qspec_then `ai` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> Cases_on `w = root` >> gvs[] >>
      first_x_assum (qspec_then `w` mp_tac) >> simp[]) >>
  strip_tac >> first_x_assum (qspecl_then [`{}`,`pidx`,`n`] mp_tac) >> simp[]
QED

Triviality rma_origins_of_edit:
  !xs ys. FILTER ^origin_inst xs = FILTER ^origin_inst ys ==>
    !v. FILTER ^origin_inst (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) xs)) =
        FILTER ^origin_inst (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) ys))
Proof
  `!xs v. FILTER ^origin_inst (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) xs)) =
         FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) (FILTER ^origin_inst xs))`
    suffices_by simp[] >>
  Induct >> simp[FILTER_APPEND, FILTER_MAP] >> rw[] >> simp[combinTheory.K_DEF]
QED

Triviality mem_write_offset_map:
  OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops
    (inst with inst_operands := MAP f inst.inst_operands)) =
  OPTION_MAP f (OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops inst))
Proof
  PURE_REWRITE_TAC[mem_write_ops_def] >> simp[] >>
  Cases_on `inst.inst_opcode` >> fs[] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  ntac 7 (rename1 `MAP f ops` >> Cases_on `ops` >> simp[])
QED

val ircf_shape = ``\i j. j.inst_id = i.inst_id /\
  (j.inst_opcode = i.inst_opcode \/ j.inst_opcode = NOP)``

Triviality ircf_copy_shape:
  ircf_try_forward ctx bb k = SOME ys ==> LIST_REL ^ircf_shape bb.bb_instructions ys
Proof
  strip_tac >> drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  drule ircf_try_forward_inst_fields >> strip_tac >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >> Cases_on `n = k` >>
  gvs[passSharedDefsTheory.mk_nop_inst_def] >> metis_tac[]
QED

Triviality ircf_edit_opcode:
  wf_function fn /\ MEM orig fn.fn_blocks /\
  LIST_REL ^ircf_shape orig.bb_instructions bb.bb_instructions /\
  ircf_try_forward (icf_build_ctx meta fns rma fn) bb k = SOME ys /\
  n < LENGTH bb.bb_instructions /\ n <> k /\
  EL n ys <> EL n bb.bb_instructions ==>
  (EL n bb.bb_instructions).inst_opcode = NOP \/
  (?pos. is_mem_addr_position (EL n bb.bb_instructions).inst_opcode pos)
Proof
  strip_tac >> drule ircf_try_forward_checks >> strip_tac >>
  drule ircf_try_forward_update >> strip_tac >>
  qpat_x_assum `EL _ ys <> _` mp_tac >> gvs[EL_MAPi] >>
  IF_CASES_TAC >> simp[] >> strip_tac >>
  fs[MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD, PULL_EXISTS] >>
  rename1 `(EL n bb.bb_instructions).inst_id = ri.inst_id` >>
  `MAP (\i. i.inst_id) bb.bb_instructions = MAP (\i. i.inst_id) orig.bb_instructions`
    by (simp[LIST_EQ_REWRITE, EL_MAP] >> fs[LIST_REL_EL_EQN, EL_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)`
    by (mp_tac (Q.SPECL [`\bb. MAP (\i. i.inst_id) bb.bb_instructions`,
          `fn.fn_blocks`, `orig`] (INST_TYPE [alpha |-> ``:basic_block``,
            beta |-> ``:num``] all_distinct_flat_map_member)) >>
        fs[wf_function_def, fn_inst_ids_distinct_def]) >>
  drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  `!a b. a < LENGTH bb.bb_instructions /\ b < LENGTH bb.bb_instructions /\
    (EL a bb.bb_instructions).inst_id = (EL b bb.bb_instructions).inst_id ==>
    a = b` by metis_tac[EL_ALL_DISTINCT_EL_EQ, EL_MAP, LENGTH_MAP] >>
  `ri.inst_id <> (EL k bb.bb_instructions).inst_id` by metis_tac[] >>
  `dst_aliases = {v | ircf_alias fn dst_root v}`
    by (fs[icf_build_ctx_def] >> metis_tac[icf_collect_aliases_ircf_alias]) >>
  `MEM ri (fn_insts fn)` by fs[icf_build_ctx_def, ircf_alias_use_positions_mem] >>
  qpat_x_assum `!v inst pos. _` drule_all >> simp[] >> strip_tac >>
  drule_all ircf_findi_original_inst >> strip_tac >>
  drule findi_some_index >> strip_tac >>
  `n = j` by (fs[] >> metis_tac[]) >>
  fs[LIST_REL_EL_EQN] >> metis_tac[]
QED

val rma_protected = ``\i. ^origin_inst i \/ i.inst_opcode = INVOKE \/ i.inst_opcode = RET``

fun ircf_observations target_fn fns = ``\i j.
  (^rma_protected i <=> ^rma_protected j) /\
  (^rma_protected i ==> i = j) /\
  !st info. ^(contrib_at fns ``fn_var_defs ^target_fn`` ``i:instruction``) =
            ^(contrib_at fns ``fn_var_defs ^target_fn`` ``j:instruction``)``

Triviality ircf_copy_observations:
  wf_function fn /\ MEM orig fn.fn_blocks /\
  LIST_REL ^ircf_shape orig.bb_instructions bb.bb_instructions /\
  ircf_try_forward (icf_build_ctx meta fns rma fn) bb k = SOME ys ==>
  LIST_REL ^(ircf_observations ``fn:ir_function`` ``fns:ir_function list``) bb.bb_instructions ys
Proof
  strip_tac >> drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> strip_tac >>
  drule ircf_try_forward_checks >> strip_tac >>
  Cases_on `n = k`
  >- (gvs[passSharedDefsTheory.mk_nop_inst_def, root_from_inst_ops_def, mem_write_ops_def] >>
      simp[root_param_indices_op_def] >> metis_tac[icf_alloca_root_param_empty]) >>
  Cases_on `EL n ys = EL n bb.bb_instructions` >> simp[] >>
  drule_all ircf_edit_opcode >> strip_tac >>
  drule ircf_try_forward_inst_fields >> strip_tac >>
  `(EL n ys).inst_opcode = (EL n bb.bb_instructions).inst_opcode` by metis_tac[] >>
  drule ircf_try_forward_update >> strip_tac >> gvs[EL_MAPi] >>
  IF_CASES_TAC >> gvs[] >>
  qmatch_goalsub_abbrev_tac `inst with inst_operands := MAP replace inst.inst_operands` >>
  `~(^rma_protected inst) /\
    ~(^rma_protected (inst with inst_operands := MAP replace inst.inst_operands))`
    by (fs[is_mem_addr_position_def] >> gvs[root_from_inst_ops_def]) >>
  simp[] >>
  `!info op. root_param_indices_op (fn_var_defs fn) info.fpi_invoke_param_index
      (LENGTH info.fpi_invoke_params) {} (replace op) =
    root_param_indices_op (fn_var_defs fn) info.fpi_invoke_param_index
      (LENGTH info.fpi_invoke_params) {} op`
    by (rpt gen_tac >> Cases_on `op` >> simp[Abbr `replace`, root_param_indices_op_def] >>
        IF_CASES_TAC >> simp[] >>
        `src_root NOTIN icf_multi_defined_vars fn /\ dst_root NOTIN icf_multi_defined_vars fn`
          by (fs[icf_build_ctx_def] >> metis_tac[icf_assign_root_single]) >>
        fs[icf_build_ctx_def] >>
        `root_param_indices (fn_var_defs fn) info.fpi_invoke_param_index
            (LENGTH info.fpi_invoke_params) {} s = {}`
          by (irule ircf_alias_param_empty >> metis_tac[]) >>
        `FLOOKUP (fn_var_defs fn) src_root = SOME [si]`
          by metis_tac[icf_single_def] >>
        simp[] >> ONCE_REWRITE_TAC[root_param_indices_def] >>
        Cases_on `FLOOKUP info.fpi_invoke_param_index src_root` >>
        fs[icf_is_alloca_def, root_from_inst_ops_def, CONJUNCT2 root_param_indices_def]) >>
  qpat_assum `~(^rma_protected inst)` mp_tac >> simp[] >>
  mp_tac (Q.INST [`f` |-> `replace`] mem_write_offset_map) >>
  Cases_on `mem_write_ops inst` >>
  Cases_on `mem_write_ops (inst with inst_operands := MAP replace inst.inst_operands)` >>
  simp[] >> fs[is_mem_addr_position_def] >> gvs[root_from_inst_ops_def]
QED

Triviality ircf_block_observations:
  wf_function fn /\ MEM bb fn.fn_blocks ==>
  LIST_REL ^(ircf_observations ``fn:ir_function`` ``fns:ir_function list``)
    bb.bb_instructions
    (SND (ircf_transform_block (icf_build_ctx meta fns rma fn) bb)).bb_instructions
Proof
  strip_tac >> simp[ircf_transform_block_eq_foldl] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,bb) ks` >>
  qmatch_goalsub_abbrev_tac `LIST_REL obs` >>
  `!ks b cur. LIST_REL ^ircf_shape bb.bb_instructions cur.bb_instructions /\
       LIST_REL obs bb.bb_instructions cur.bb_instructions ==>
      LIST_REL obs bb.bb_instructions (SND (FOLDL advance (b,cur) ks)).bb_instructions`
    suffices_by (disch_then irule >> simp[LIST_REL_EL_EQN, Abbr `obs`]) >>
  Induct >> simp[] >> rpt strip_tac >> simp[Abbr `advance`, ircf_block_step_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  Cases_on `ircf_try_forward (icf_build_ctx meta fns rma fn) cur h` >> simp[] >>
  `LIST_REL ^ircf_shape bb.bb_instructions x`
    by (drule ircf_copy_shape >> strip_tac >> irule LIST_REL_trans >>
        qexists_tac `cur.bb_instructions` >> simp[] >> metis_tac[]) >>
  `LIST_REL obs bb.bb_instructions x`
    by (drule_all ircf_copy_observations >> strip_tac >> irule LIST_REL_trans >>
        qexists_tac `cur.bb_instructions` >> simp[Abbr `obs`] >> metis_tac[]) >>
  first_x_assum irule >> simp[]
QED

Triviality ircf_list_observations:
  !xs ys. LIST_REL ^(ircf_observations ``fn:ir_function`` ``fns:ir_function list``) xs ys ==>
  FILTER ^rma_protected ys = FILTER ^rma_protected xs /\
  !st info. set (MAP ^(rma_contrib ``fns:ir_function list`` ``fn_var_defs fn``) ys) =
             set (MAP ^(rma_contrib ``fns:ir_function list`` ``fn_var_defs fn``) xs)
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >> rw[] >> gvs[]
QED

Triviality ircf_list_filter_nops:
  !xs. FILTER ^rma_protected (FILTER (\i. i.inst_opcode <> NOP) xs) =
       FILTER ^rma_protected xs /\
  !st info. BIGUNION (set (MAP ^(rma_contrib ``fns:ir_function list`` ``fn_var_defs fn``)
      (FILTER (\i. i.inst_opcode <> NOP) xs))) =
    BIGUNION (set (MAP ^(rma_contrib ``fns:ir_function list`` ``fn_var_defs fn``) xs))
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `h.inst_opcode = NOP` >>
  gvs[root_from_inst_ops_def, mem_write_ops_def]
QED

fun rma_block_view defs fns = ``\bb.
  (FILTER ^rma_protected bb.bb_instructions,
   BIGUNION (set (MAP ^(rma_contrib fns defs) bb.bb_instructions)))``

Triviality ircf_function_observations:
  wf_function fn ==>
  MAP ^(rma_block_view ``fn_var_defs fn`` ``fns:ir_function list``)
    (ircf_transform_function meta fns rma fn).fn_blocks =
  MAP ^(rma_block_view ``fn_var_defs fn`` ``fns:ir_function list``) fn.fn_blocks
Proof
  strip_tac >> mp_tac (Q.SPECL [`meta`, `fns`, `rma`, `fn`] ircf_transform_function_blocks) >>
  strip_tac >> Cases_on `ch` >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f, clear_nops_block_def, SIMP_RULE (srw_ss()) [] ircf_list_filter_nops] >>
  rpt strip_tac >>
  mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`,
      `ys` |-> `(SND (ircf_transform_block (icf_build_ctx meta fns rma fn) bb)).bb_instructions`]
    (SPEC_ALL ircf_list_observations)) >>
  simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] ircf_block_observations]
QED

Triviality ircf_preserves_origins:
  wf_function fn ==>
  !v. ^(origin_defs ``fn_var_defs (ircf_transform_function meta fns rma fn)`` ``v:string``) =
      ^(origin_defs ``fn_var_defs fn`` ``v:string``)
Proof
  strip_tac >> drule ircf_function_observations >>
  disch_then (qspecl_then [`st`, `rma`, `meta`, `info`, `fns`]
    (mp_tac o AP_TERM ``MAP (\(xs:instruction list, ys:num set). FILTER ^origin_inst xs)``)) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, FILTER_FILTER] >>
  simp[fn_var_defs_producers] >> rpt strip_tac >> irule rma_origins_of_edit >>
  simp[fn_insts_def, fn_insts_blocks_flat, FILTER_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> qpat_x_assum `MAP _ _ = MAP _ _` mp_tac >>
  `(\i. ^origin_inst i /\ ^rma_protected i) = ^origin_inst` by (simp[FUN_EQ_THM] >> metis_tac[]) >>
  pop_assum (fn th => simp[SIMP_RULE (srw_ss()) [] th])
QED

Triviality ircf_preserves_user_params:
  wf_function fn ==>
  fn_user_param_insts (ircf_transform_function meta fns rma fn) = fn_user_param_insts fn
Proof
  strip_tac >> drule ircf_function_observations >>
  disch_then (qspecl_then [`st`, `rma`, `meta`, `info`, `fns`]
    (mp_tac o AP_TERM ``MAP (\(xs:instruction list, ys:num set).
      FILTER (\i. i.inst_opcode = PARAM) xs)``)) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, FILTER_FILTER] >>
  `(\i. i.inst_opcode = PARAM /\ ^rma_protected i) = (\i. i.inst_opcode = PARAM)`
    by (simp[FUN_EQ_THM] >> metis_tac[]) >>
  pop_assum (fn th => simp[SIMP_RULE (srw_ss()) [] th]) >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def] >>
  Cases_on `fn.fn_blocks` >>
  Cases_on `(ircf_transform_function meta fns rma fn).fn_blocks` >> simp[]
QED

Triviality rma_invoke_names:
  MAP (\f. f.fn_name) fns' = MAP (\f. f.fn_name) fns ==>
  rma_handle_invoke fns' st root i = rma_handle_invoke fns st root i
Proof
  strip_tac >>
  `!nm. EXISTS (\f. f.fn_name = nm) fns' = EXISTS (\f. f.fn_name = nm) fns`
    by (gen_tac >> qpat_x_assum `MAP _ _ = _` (mp_tac o AP_TERM
        ``EXISTS (\s:string. s = nm)``) >>
        simp[EXISTS_MAP, combinTheory.o_DEF]) >>
  Cases_on `i.inst_operands` >> simp[rma_handle_invoke_def] >>
  Cases_on `h` >> simp[]
QED

Triviality rma_replace_analyze:
  ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\ MEM fn C.ctx_functions /\
  replace_unique_function fn.fn_name out C.ctx_functions = SOME fns' /\
  icf_fn_meta_of_fn out = icf_fn_meta_of_fn fn /\
  fn_user_param_insts out = fn_user_param_insts fn /\
  (!st. (!nm k. rma_is_readonly (readonly_mem_analyze C) nm k ==>
               rma_is_readonly st nm k) ==>
    rma_analyze_fn C.ctx_functions st (fn_var_defs out)
      (collect_param_info (icf_fn_meta_of C) fn) out =
    rma_analyze_fn C.ctx_functions st (fn_var_defs fn)
      (collect_param_info (icf_fn_meta_of C) fn) fn) ==>
  readonly_mem_analyze (C with ctx_functions := fns') = readonly_mem_analyze C
Proof
  strip_tac >> drule replace_unique_function_MAP >> strip_tac >>
  qabbrev_tac `edit = \f. if f.fn_name = fn.fn_name then out else f` >>
  `!f. MEM f C.ctx_functions /\ f.fn_name = fn.fn_name ==> f = fn`
    by (rpt strip_tac >> gvs[MEM_EL] >>
        metis_tac[EL_ALL_DISTINCT_EL_EQ, EL_MAP, LENGTH_MAP]) >>
  `MAP (\g. g.fn_name) fns' = MAP (\g. g.fn_name) C.ctx_functions`
    by (simp[MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f, Abbr `edit`] >>
        rw[]) >>
  `icf_fn_meta_of (C with ctx_functions := fns') = icf_fn_meta_of C`
    by (simp[icf_fn_meta_of_def, FOLDL_FUPDATE_LIST, MAP_MAP_o,
             combinTheory.o_DEF, Abbr `edit`] >>
        AP_TERM_TAC >> simp[MAP_EQ_f] >> rw[] >> metis_tac[]) >>
  `collect_param_info (icf_fn_meta_of C) out =
   collect_param_info (icf_fn_meta_of C) fn`
    by (simp[collect_param_info_def, icf_fn_meta_of_def, rma_map_lookup]) >>
  `!st defs info f. rma_analyze_fn fns' st defs info f =
                     rma_analyze_fn C.ctx_functions st defs info f`
    by (rpt gen_tac >> drule rma_invoke_names >> strip_tac >>
        simp[rma_analyze_fn_def]) >>
  simp[readonly_mem_analyze_def] >> irule rma_analyze_steps_agree_above >>
  simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >>
  rpt gen_tac >> strip_tac >>
  rename1 `n < LENGTH C.ctx_functions` >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  Cases_on `(EL n C.ctx_functions).fn_name = fn.fn_name` >>
  gvs[Abbr `edit`, readonly_mem_analyze_def] >> metis_tac[]
QED

Triviality ircf_rma_analyze_fn:
  wf_function fn ==>
  rma_analyze_fn fns st (fn_var_defs (ircf_transform_function meta fns rma fn))
    info (ircf_transform_function meta fns rma fn) =
  rma_analyze_fn fns st (fn_var_defs fn) info fn
Proof
  strip_tac >> qabbrev_tac `out = ircf_transform_function meta fns rma fn` >>
  `!pidx n visited op. root_param_indices_op (fn_var_defs out) pidx n visited op =
     root_param_indices_op (fn_var_defs fn) pidx n visited op`
    by (rpt gen_tac >> Cases_on `op` >> simp[root_param_indices_op_def] >>
        irule (CONJUNCT1 rma_root_defs_cong) >>
        simp[Abbr `out`, SIMP_RULE (srw_ss()) [] ircf_preserves_origins]) >>
  `!pidx n visited. root_param_indices_op (fn_var_defs out) pidx n visited =
     root_param_indices_op (fn_var_defs fn) pidx n visited`
    by simp[FUN_EQ_THM] >>
  drule ircf_function_observations >>
  disch_then (qspecl_then [`st`, `rma`, `meta`, `info`, `fns`]
    (mp_tac o AP_TERM ``MAP (SND : instruction list # num set -> num set)``)) >>
  simp[GSYM (ASSUME ``out = ircf_transform_function meta fns rma fn``)] >>
  simp[MAP_MAP_o, combinTheory.o_DEF, rma_analyze_fn_def]
QED

(* Matching, IRCF: its output is an edit of that shape at every state, from
   the raw definitions (no landed edit interface applies before SSA). *)
Theorem ircf_marks_equal_step:
  !C fn fns'.
    ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
    MEM fn C.ctx_functions /\ wf_function fn /\
    replace_unique_function fn.fn_name
      (ircf_transform_function (icf_fn_meta_of C) C.ctx_functions
         (readonly_mem_analyze C) fn) C.ctx_functions = SOME fns' ==>
    readonly_mem_analyze (C with ctx_functions := fns') = readonly_mem_analyze C
Proof
  rpt gen_tac >> strip_tac >>
  irule rma_replace_analyze >> simp[] >>
  qexistsl_tac [`fn`, `ircf_transform_function (icf_fn_meta_of C) C.ctx_functions
    (readonly_mem_analyze C) fn`] >> simp[ircf_rma_analyze_fn, ircf_preserves_user_params] >>
  simp[icf_fn_meta_of_fn_def, ircf_preserves_user_params] >>
  simp[ircf_transform_function_def, clear_nops_function_def, pairTheory.UNCURRY] >>
  rw[] >> gvs[AllCaseEqs()]
QED

Triviality ricf_raw_transform_trace:
  ?mid. ricf_function_trace (icf_build_ctx meta fns rma fn) fn mid /\
        ricf_transform_function meta fns rma fn =
          if mid.fn_blocks <> fn.fn_blocks then clear_nops_function mid else mid
Proof
  simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T,ctx0,fn)` >>
  Cases_on `OWHILE G step_fn (T,ctx0,fn)`
  >- (qexists_tac `fn` >> simp[ricf_function_trace_nil]) >>
  PairCases_on `x` >> simp[] >>
  qexists_tac `x2` >> simp[] >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(ch,ctx,cur).
        ctx = (ctx0 with icf_dfg := dfg_build_function cur) /\
        ricf_function_trace ctx0 fn cur`]
    |> Q.SPECL [`G`, `step_fn`, `(T,ctx0,fn)`]) >>
  impl_tac
  >- (conj_tac
      >- simp[ricf_function_trace_nil, Abbr `ctx0`, icf_build_ctx_def] >>
      PairCases >> simp[Abbr `G`, Abbr `step_fn`] >> strip_tac >> gvs[] >>
      rename1 `ricf_function_trace ctx0 fn cur` >>
      Cases_on `ricf_function_step (ctx0 with icf_dfg := dfg_build_function cur) cur` >>
      rename1 `ricf_function_step _ _ = (ch,new_fn)` >>
      Cases_on `ch` >> gvs[] >>
      irule ricf_function_trace_trans >> goal_assum drule >>
      irule ricf_function_trace_cons >>
      qexists_tac `new_fn` >> simp[ricf_function_trace_nil] >>
      qspecl_then [`ctx0 with icf_dfg := dfg_build_function cur`, `cur`]
        mp_tac ricf_function_step_certificate >> simp[]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >> simp[]
QED

Triviality ricf_output_counts:
  LIST_REL ricf_outputs_edit xs ys ==>
  LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) ys)) <=
  LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) xs))
Proof
  map_every qid_spec_tac [`ys`,`xs`] >>
  Induct >> Cases_on `ys` >> simp[] >>
  rpt strip_tac >> fs[ricf_outputs_edit_def] >> gvs[] >> res_tac >> decide_tac
QED

Triviality ricf_multi_defined_mono:
  ricf_function_trace ctx0 fn cur ==>
  icf_multi_defined_vars cur SUBSET icf_multi_defined_vars fn
Proof
  strip_tac >> drule ricf_function_trace_outputs >> strip_tac >>
  simp[icf_multi_defined_vars_def, SUBSET_DEF] >>
  qx_gen_tac `v` >> qspecl_then [`fn_insts fn`, `fn_insts cur`] mp_tac
    (GENL [``xs:instruction list``, ``ys:instruction list``] ricf_output_counts) >>
  simp[GSYM fn_var_defs_producers] >>
  Cases_on `FLOOKUP (fn_var_defs fn) v` >> simp[] >>
  Cases_on `FLOOKUP (fn_var_defs cur) v` >> simp[] >> decide_tac
QED

Triviality icf_assign_root_narrow_md:
  !md dfg visited v. !sm r.
    sm SUBSET md /\ icf_assign_root md dfg visited v = SOME r ==>
    icf_assign_root sm dfg visited v = SOME r
Proof
  recInduct icf_assign_root_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `v NOTIN md /\ v NOTIN sm` by
    (qpat_x_assum `icf_assign_root md _ _ _ = SOME _` mp_tac >>
     ONCE_REWRITE_TAC[icf_assign_root_observation] >>
     Cases_on `v IN md` >> gvs[SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `icf_assign_root md _ _ _ = SOME _` mp_tac >>
  ONCE_REWRITE_TAC[icf_assign_root_observation] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `icf_assign_predecessor dfg v` >> simp[] >>
  gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality ricf_event_copy_contrib:
  ricf_event_ok e bb /\ e.rfe_ctx.icf_dfg = dfg_build_function fn /\
  icf_multi_defined_vars fn SUBSET e.rfe_ctx.icf_multi_defined ==>
  ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``ricf_event_copy e bb``) = {}
Proof
  strip_tac >> drule ricf_event_copy_shape >> strip_tac >>
  drule_all ricf_event_root_checks >> strip_tac >>
  drule_all icf_assign_root_narrow_md >> strip_tac >>
  simp[mem_write_ops_def, root_param_indices_op_def] >>
  irule icf_assign_alloca_param_empty >> simp[] >> metis_tac[]
QED

fun ricf_rma_block defs fns = ``\bb.
  (FILTER ^origin_inst bb.bb_instructions,
   BIGUNION (set (MAP ^(rma_contrib fns defs) bb.bb_instructions)))``

Triviality ricf_block_rma:
  !bb es dst. ricf_block_trace bb es dst ==>
  !fn old ctx.
    EVERY (\e. e.rfe_ctx = ctx) es /\
    ctx.icf_dfg = dfg_build_function fn /\
    icf_multi_defined_vars fn SUBSET ctx.icf_multi_defined /\
    ricf_readonly_block_edit ctx.icf_rma old bb /\ MEM old fn.fn_blocks /\
    fn_inst_ids_distinct fn /\
    (!i j. ricf_readonly_inst_edit ctx.icf_rma i j /\ i.inst_opcode = INVOKE ==>
       ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``i:instruction``) =
       ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``j:instruction``)) ==>
    ^(ricf_rma_block ``fn_var_defs fn`` ``fns:ir_function list``) dst =
    ^(ricf_rma_block ``fn_var_defs fn`` ``fns:ir_function list``) bb
Proof
  ho_match_mp_tac ricf_block_trace_ind >> simp[] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  drule fn_inst_ids_distinct_all_distinct >> strip_tac >>
  drule_all ricf_event_readonly_block_edit >> strip_tac >>
  drule_all ricf_event_copy_contrib >>
  disch_then (qspecl_then [`st`, `info`, `fns`] assume_tac) >>
  qabbrev_tac `obs = \i j. ((^origin_inst i <=> ^origin_inst j) /\
         (^origin_inst i ==> i = j)) /\
       ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``i:instruction``) =
       ^(contrib_at ``fns:ir_function list`` ``fn_var_defs fn`` ``j:instruction``)` >>
  `LIST_REL obs bb.bb_instructions (ricf_event_apply e bb).bb_instructions`
    by (qpat_x_assum `!fn old ctx. _` kall_tac >>
        qpat_x_assum `ricf_readonly_block_edit _ bb (ricf_event_apply e bb)` mp_tac >>
        simp[ricf_readonly_block_edit_def, LIST_REL_EL_EQN, Abbr `obs`] >>
        strip_tac >> rpt gen_tac >> strip_tac >>
        rename1 `n < LENGTH bb.bb_instructions` >>
        Cases_on `n = e.rfe_index`
        >- (drule ricf_event_copy_shape >> strip_tac >>
            `EL n (ricf_event_apply e bb).bb_instructions =
             mk_nop_inst (EL n bb.bb_instructions)`
              by fs[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
            fs[ricf_event_copy_def] >> simp[mk_nop_inst_def, root_from_inst_ops_def, mem_write_ops_def]) >>
        first_x_assum (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
        `(EL n (ricf_event_apply e bb).bb_instructions).inst_opcode =
          (EL n bb.bb_instructions).inst_opcode`
          by (mp_tac (Q.INST [`i` |-> `n`] ricf_event_opcode) >> simp[]) >>
        Cases_on `(EL n bb.bb_instructions).inst_opcode = INVOKE`
        >- (qpat_x_assum `!i j. _` drule_all >> fs[] >> simp[root_from_inst_ops_def]) >>
        fs[ricf_readonly_inst_edit_def, ricf_inst_edit_def] >>
        Cases_on `(EL n bb.bb_instructions).inst_opcode = MCOPY` >> gvs[]) >>
  pop_assum mp_tac >>
  `!xs ys. LIST_REL obs xs ys ==> FILTER ^origin_inst xs = FILTER ^origin_inst ys /\
          MAP ^(rma_contrib ``fns:ir_function list`` ``fn_var_defs fn``) xs =
          MAP ^(rma_contrib ``fns:ir_function list`` ``fn_var_defs fn``) ys`
    by (Induct >> Cases_on `ys` >> simp[Abbr `obs`] >> rpt strip_tac >> rw[] >> gvs[]) >>
  strip_tac >> res_tac >> simp[] >>
  first_x_assum irule >> simp[] >> metis_tac[ricf_readonly_block_edit_trans]
QED

Triviality ricf_view_origins:
  MAP (\bb. FILTER ^origin_inst bb.bb_instructions) cur.fn_blocks =
    MAP (\bb. FILTER ^origin_inst bb.bb_instructions) fn.fn_blocks ==>
  root_param_indices_op (fn_var_defs cur) idx n seen =
    root_param_indices_op (fn_var_defs fn) idx n seen
Proof
  strip_tac >> CONV_TAC FUN_EQ_CONV >> Cases >> simp[root_param_indices_op_def] >>
  irule (CONJUNCT1 rma_root_defs_cong) >> simp[fn_var_defs_producers] >>
  irule rma_origins_of_edit >>
  simp[fn_insts_def, fn_insts_blocks_flat, FILTER_FLAT, MAP_MAP_o, combinTheory.o_DEF]
QED

fun ricf_view f = ricf_rma_block ``fn_var_defs ^f`` ``fns:ir_function list``

val ricf_same_calls = ``\rma. !root i j.
  ricf_readonly_inst_edit rma i j /\ i.inst_opcode = INVOKE ==>
  rma_handle_invoke fns st root j = rma_handle_invoke fns st root i``

Triviality ricf_trace_rma:
  !ctx0 cur dst. ricf_function_trace ctx0 cur dst ==>
  !fn. ricf_function_trace ctx0 fn cur /\
    fn_inst_ids_distinct fn /\ ctx0.icf_multi_defined = icf_multi_defined_vars fn /\
    ^ricf_same_calls ctx0.icf_rma /\
    MAP ^(ricf_view ``fn:ir_function``) cur.fn_blocks =
      MAP ^(ricf_view ``fn:ir_function``) fn.fn_blocks ==>
    MAP ^(ricf_view ``fn:ir_function``) dst.fn_blocks =
      MAP ^(ricf_view ``fn:ir_function``) fn.fn_blocks
Proof
  ho_match_mp_tac ricf_function_trace_ind >> simp[] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `ricf_function_trace ctx0 fn cur` >>
  `ricf_function_trace ctx0 fn cur'` by
    (irule ricf_function_trace_trans >> goal_assum drule >>
     irule ricf_function_trace_cons >> qexists_tac `cur'` >>
     simp[ricf_function_trace_nil]) >>
  first_x_assum irule >> simp[] >>
  `fn_inst_ids_distinct cur` by
    (drule fn_inst_ids_distinct_all_distinct >> strip_tac >>
     qpat_assum `ricf_function_trace ctx0 fn cur`
       (mp_tac o MATCH_MP ricf_function_trace_edit) >> simp[] >> strip_tac >> drule ricf_function_edit_ids >>
     fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
  `icf_multi_defined_vars cur SUBSET icf_multi_defined_vars fn`
    by metis_tac[ricf_multi_defined_mono] >>
  `root_param_indices_op (fn_var_defs cur) info.fpi_invoke_param_index
       (LENGTH info.fpi_invoke_params) {} =
    root_param_indices_op (fn_var_defs fn) info.fpi_invoke_param_index
       (LENGTH info.fpi_invoke_params) {}`
    by (irule ricf_view_origins >>
        qpat_x_assum `MAP _ cur.fn_blocks = _` (mp_tac o AP_TERM
          ``MAP (FST : instruction list # num set -> instruction list)``) >>
        simp[MAP_MAP_o, combinTheory.o_DEF]) >>
  qpat_x_assum `ricf_round_certificate _ _ _` mp_tac >>
  simp[ricf_round_certificate_def, LIST_REL_EL_EQN] >> strip_tac >> gvs[] >>
  qpat_x_assum `MAP _ cur.fn_blocks = _` (SUBST1_TAC o SYM) >>
  ONCE_REWRITE_TAC[LIST_EQ_REWRITE] >> simp[EL_MAP] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  rename1 `ricf_block_trace (EL k cur.fn_blocks) es (EL k bbs)` >>
  qpat_x_assum `ricf_block_trace _ _ _` (mp_tac o
    (fn th => Q.SPECL [`cur`, `EL k cur.fn_blocks`,
      `ctx0 with icf_dfg := dfg_build_function cur`] (MATCH_MP ricf_block_rma th))) >>
  simp[EL_MEM] >>
  (impl_tac >- (rpt strip_tac >>
    `j.inst_opcode = INVOKE` by fs[ricf_readonly_inst_edit_def, ricf_inst_edit_def] >>
    simp[] >> metis_tac[])) >> simp[] >>
  rpt strip_tac >> fs[ricf_readonly_inst_edit_def, ricf_inst_edit_def] >> res_tac
QED

Triviality rma_readonly_callee_exists:
  ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions) /\
  rma_is_readonly (readonly_mem_analyze C) nm k ==>
  EXISTS (\fn. fn.fn_name = nm) C.ctx_functions
Proof
  simp[readonly_mem_analyze_def] >> strip_tac >>
  qabbrev_tac `fns = C.ctx_functions` >> qabbrev_tac `meta = icf_fn_meta_of C` >>
  qpat_x_assum `rma_is_readonly _ _ _` mp_tac >>
  simp[rma_analyze_def, rma_init_resolve] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T,top)` >>
  Cases_on `OWHILE G step_fn (T,top)` >- simp[rma_is_readonly_iff] >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  `G = FST` by simp[Abbr `G`, FUN_EQ_THM, pairTheory.FORALL_PROD] >>
  `rma_is_readonly top nm k` by
    (mp_tac (Q.INST [`advance` |-> `step_fn`, `lim` |-> `x1`, `ch` |-> `x0`]
       rma_bound_at_exit) >> gvs[Abbr `top`, Abbr `step_fn`, FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
  fs[Abbr `top`, rma_is_readonly_iff, FLOOKUP_DEF, FOLDL_FUPDATE_LIST, FDOM_FUPDATE_LIST,
     MAP_MAP_o, combinTheory.o_DEF, EXISTS_MEM, MEM_MAP] >> metis_tac[]
QED

Triviality ricf_invoke_rma:
  (!nm k. rma_is_readonly rma nm k ==>
          rma_is_readonly st nm k /\ EXISTS (\fn. fn.fn_name = nm) fns) ==>
  ^ricf_same_calls rma
Proof
  simp[ricf_readonly_inst_edit_def] >> rpt strip_tac >>
  Cases_on `i.inst_operands` >> Cases_on `j.inst_operands` >> gvs[] >- simp[rma_handle_invoke_def] >>
  first_assum (qspec_then `0` (assume_tac o SIMP_RULE (srw_ss()) [icf_is_readonly_op_def])) >>
  gvs[] >>
  simp[rma_handle_invoke_def] >> AP_TERM_TAC >> AP_TERM_TAC >>
  ONCE_REWRITE_TAC[LIST_EQ_REWRITE] >> simp[EL_MAPi] >>
  rpt strip_tac >> rename1 `k < LENGTH t` >>
  first_x_assum (qspec_then `SUC k` mp_tac) >>
  Cases_on `h` >> simp[icf_is_readonly_op_def, icf_get_callee_name_def] >>
  simp[GSYM rma_is_readonly_callee_arg, EVERY_MEM, combinTheory.o_DEF] >>
  strip_tac >> gvs[] >> res_tac >> fs[EXISTS_MEM] >> metis_tac[]
QED

Triviality ricf_transform_rma_view:
  fn_inst_ids_distinct fn /\ ^ricf_same_calls rma ==>
  MAP ^(ricf_view ``fn:ir_function``) (ricf_transform_function meta fns rma fn).fn_blocks =
    MAP ^(ricf_view ``fn:ir_function``) fn.fn_blocks
Proof
  simp[] >> strip_tac >> mp_tac ricf_raw_transform_trace >> strip_tac >>
  `MAP ^(ricf_view ``fn:ir_function``) mid.fn_blocks =
     MAP ^(ricf_view ``fn:ir_function``) fn.fn_blocks` by
    (irule ricf_trace_rma >> simp[] >> qexistsl_tac [`icf_build_ctx meta fns rma fn`, `fn`] >>
     simp[icf_build_ctx_def, ricf_function_trace_nil]) >>
  qpat_x_assum `MAP _ mid.fn_blocks = _` (SUBST1_TAC o SYM) >>
  rw[clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f,
     clear_nops_block_def, SIMP_RULE (srw_ss()) [] ircf_list_filter_nops] >>
  simp[FILTER_FILTER, FILTER_EQ] >> rpt strip_tac >>
  Cases_on `i.inst_opcode = NOP` >> simp[root_from_inst_ops_def]
QED

Triviality ricf_transform_rma_call_abi:
  fn_inst_ids_distinct fn ==>
  (ricf_transform_function meta fns rma fn).fn_call_abi = fn.fn_call_abi
Proof
  strip_tac >> drule fn_inst_ids_distinct_all_distinct >> strip_tac >>
  mp_tac ricf_raw_transform_trace >> strip_tac >>
  drule ricf_function_trace_edit >> simp[] >>
  strip_tac >> fs[ricf_function_edit_def, clear_nops_function_def] >>
  rw[] >> qpat_x_assum `mid = _` (fn th => once_rewrite_tac[th]) >> simp[]
QED

Triviality ricf_view_same_params:
  MAP ^(ricf_view ``fn:ir_function``) out.fn_blocks =
    MAP ^(ricf_view ``fn:ir_function``) fn.fn_blocks ==>
  fn_user_param_insts out = fn_user_param_insts fn
Proof
  disch_then (mp_tac o AP_TERM ``MAP (\(xs:instruction list, ys:num set).
    FILTER (\i. i.inst_opcode = PARAM) xs)``) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, FILTER_FILTER] >>
  `(\i. i.inst_opcode = PARAM /\ ^origin_inst i) = (\i. i.inst_opcode = PARAM)`
    by (simp[FUN_EQ_THM] >> metis_tac[]) >>
  pop_assum (fn th => simp[SIMP_RULE (srw_ss()) [] th]) >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def] >>
  Cases_on `fn.fn_blocks` >> Cases_on `out.fn_blocks` >> simp[]
QED

Triviality ricf_view_same_analysis:
  MAP ^(ricf_view ``fn:ir_function``) out.fn_blocks =
    MAP ^(ricf_view ``fn:ir_function``) fn.fn_blocks ==>
  rma_analyze_fn fns st (fn_var_defs out) info out =
    rma_analyze_fn fns st (fn_var_defs fn) info fn
Proof
  strip_tac >>
  `root_param_indices_op (fn_var_defs out) info.fpi_invoke_param_index
       (LENGTH info.fpi_invoke_params) {} =
    root_param_indices_op (fn_var_defs fn) info.fpi_invoke_param_index
       (LENGTH info.fpi_invoke_params) {}`
    by (irule ricf_view_origins >> pop_assum (mp_tac o AP_TERM
        ``MAP (FST : instruction list # num set -> instruction list)``) >>
        simp[MAP_MAP_o, combinTheory.o_DEF]) >>
  qpat_x_assum `MAP _ out.fn_blocks = _` (mp_tac o AP_TERM
    ``MAP (SND : instruction list # num set -> num set)``) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, rma_analyze_fn_def]
QED

(* Matching, RIACF: a rewritten argument sits at a position readonly in the
   input's result, so at every state at or above it both sides contribute
   nothing there; the removed copy writes an ALLOCA. *)
Theorem ricf_marks_equal_step:
  !C fn fns'.
    ALL_DISTINCT (MAP (\g. g.fn_name) C.ctx_functions) /\
    MEM fn C.ctx_functions /\ wf_function fn /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
    replace_unique_function fn.fn_name
      (ricf_transform_function (icf_fn_meta_of C) C.ctx_functions
         (readonly_mem_analyze C) fn) C.ctx_functions = SOME fns' ==>
    readonly_mem_analyze (C with ctx_functions := fns') = readonly_mem_analyze C
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `out = ricf_transform_function (icf_fn_meta_of C) C.ctx_functions
    (readonly_mem_analyze C) fn` >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `!st info. (!nm k. rma_is_readonly (readonly_mem_analyze C) nm k ==>
                    rma_is_readonly st nm k) ==>
      MAP ^(ricf_rma_block ``fn_var_defs fn`` ``C.ctx_functions``) out.fn_blocks =
      MAP ^(ricf_rma_block ``fn_var_defs fn`` ``C.ctx_functions``) fn.fn_blocks`
    by (rpt strip_tac >> qunabbrev_tac `out` >>
        irule ricf_transform_rma_view >> simp[] >>
        mp_tac (Q.INST [`rma` |-> `readonly_mem_analyze C`,
          `fns` |-> `C.ctx_functions`, `st` |-> `st`] ricf_invoke_rma) >>
        simp[] >> metis_tac[rma_readonly_callee_exists]) >>
  `fn_user_param_insts out = fn_user_param_insts fn` by
    (irule ricf_view_same_params >> qexistsl_tac
       [`C.ctx_functions`, `collect_param_info (icf_fn_meta_of C) fn`,
        `readonly_mem_analyze C`] >> simp[]) >>
  irule rma_replace_analyze >> simp[] >> qexistsl_tac [`fn`, `out`] >>
  simp[icf_fn_meta_of_fn_def] >> conj_tac
  >- (rpt strip_tac >> irule ricf_view_same_analysis >> simp[]) >>
  simp[Abbr `out`, ricf_transform_rma_call_abi]
QED

(* The internal-return half of the pair's pointer-judgment row, per function.
   A rewritten operand sits at an is_mem_addr_position (never INVOKE, PARAM or
   pointer arithmetic), so the roots and pointer-derived sets stay; it becomes
   a source root whose only definition is its ALLOCA (icf_assign_root's
   multiply-defined test, icf_is_alloca), so one root and no PARAM.  Targets
   are picked by instruction id. *)
Theorem ircf_inline_ptr_ok_fn:
  !fn_meta fns rma fn C P W.
    fn_inst_ids_distinct fn /\
    inline_ptr_ok P W (C with ctx_functions := [fn]) ==>
    inline_ptr_ok P W
      (C with ctx_functions := [ircf_transform_function fn_meta fns rma fn])
Proof
  cheat
QED

(* The readonly-invoke half, per function.  A forwarded argument's source is
   a pointer variable at P (ricf_forwarded_source_tracked, under J, its
   round facts from ricf_function_step_allocs_kept and
   ricf_function_step_ids_distinct); a
   forwarded position is readonly-marked, so it is outside W and its
   write-set clause is vacuous. *)
Theorem ricf_inline_ptr_ok_fn:
  !fn_meta fns rma fn C P W.
    fn_inst_ids_distinct fn /\
    dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn /\
    o2_ptr_ok P fn /\ all_reachable fn /\ wf_function fn /\ fn_inst_wf fn /\
    scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\
    (!nm k. rma_is_readonly rma nm k ==> k NOTIN W nm) /\
    inline_ptr_ok P W (C with ctx_functions := [fn]) ==>
    inline_ptr_ok P W
      (C with ctx_functions := [ricf_transform_function fn_meta fns rma fn])
Proof
  cheat
QED

(* The pair row: one P and one W on both sides.  o2_ptr_ok at the input is
   fn_ptr_ok_o2 over the chain's rows.  Its proof is the threading induction
   over run_named_fn_schedules (forwarding_fold_layout): function k's IRCF
   reads the context after functions 1..k-1, its RIACF that context with
   IRCF's output for k; the two marks-equal steps make every analysis read
   equal the input's, so the antecedent below serves each per-function row. *)
Theorem o2_pair_inline_ptr_ok:
  !rp u sp u' sp' P W.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    ^(ptr_eq_row ``u.cu_context``) /\
    EVERY pre_fmp_syntax_ok u.cu_context.ctx_functions /\
    EVERY all_reachable u.cu_context.ctx_functions /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
                scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\ fn_inst_wf fn)
      u.cu_context.ctx_functions /\
    ^(iso_row ``u.cu_context``) /\
    (!nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
            k NOTIN W nm) /\
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx u.cu_context) ==>
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx u'.cu_context)
Proof
  cheat
QED

(* Only operands of address positions and INVOKE arguments change and only
   MCOPYs go; a RETURNDATACOPY's buffer is rewritten with its REVERT's. *)
Theorem o2_pair_guard_parts:
  !rp u sp u' sp'.
    run_pipeline_stage rp ^pair_stage u sp = SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\ ^(guard_parts ``u.cu_context``) ==>
    ^(guard_parts ``u'.cu_context``)
Proof
  cheat
QED

(* ===== Position 3: DretDesugar ===== *)

(* fn_ptr_ok refuses DRET: scratch dret_desugar_mapped_identity. *)
Theorem o2_dret_identity:
  !rp u sp u' sp' P.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u sp =
      SOME (u',sp') /\
    EVERY (fn_ptr_ok P) u.cu_context.ctx_functions ==>
    u'.cu_context = u.cu_context
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY no_dret u.cu_context.ctx_functions` by
    (fs[EVERY_MEM, no_dret_def] >> rpt strip_tac >>
     qpat_assum `!fn. MEM fn u.cu_context.ctx_functions ==> _`
       (drule_then (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def])) >>
     qpat_assum `!inst. MEM inst (fn_insts _) ==> _` drule >> gvs[]) >>
  `!name unit supply unit' supply'.
    EVERY no_dret unit.cu_context.ctx_functions /\
    run_configured_fn_passes execute_configured_fn_pass rp
      [CFP_Simple VP_DretDesugar] name unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply` by
    (rpt gen_tac >> strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
     drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >> strip_tac >>
     `no_dret fn` by fs[EVERY_MEM] >>
     qpat_x_assum `run_configured_fn_pass_fold _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[venomFnScheduleRunnerTheory.run_configured_fn_pass_fold_def,
          venomPassDispatcherTheory.execute_configured_fn_pass_dret,
          dretDesugarProofsTheory.dret_desugar_function_identity,
          unitLabelMapTheory.resolve_label_map_def, unitLabelMapTheory.resolve_label_entries_def,
          AllCaseEqs()] >>
     strip_tac >> gvs[] >>
     `MAP (\f. if f.fn_name = fn.fn_name then fn else f)
          unit.cu_context.ctx_functions = MAP I unit.cu_context.ctx_functions` by
       (irule MAP_CONG >> rw[] >> metis_tac[venomFnScheduleRunnerPropsTheory.lookup_unique_function_unique]) >>
     fs[MAP_ID] >>
     drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_FILTER >> strip_tac >>
     gvs[venomFnScheduleRunnerTheory.replace_unique_function_def,
         ctorDeployLoweringNoCtorTheory.no_ctor_empty_label_map,
         unitLabelMapTheory.apply_unit_data_relabels_def]) >>
  `!names unit supply unit' supply'.
    EVERY no_dret unit.cu_context.ctx_functions /\
    run_named_fn_schedules execute_configured_fn_pass rp
      [CFP_Simple VP_DretDesugar] names unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply` by
    (Induct >- simp[run_named_fn_schedules_def] >>
     rpt gen_tac >> strip_tac >>
     drule run_named_fn_schedules_cons_success >> strip_tac >>
     qpat_assum `!name. !unit supply unit' supply'. EVERY no_dret _ /\
       run_configured_fn_passes _ _ _ name _ _ = _ ==> _` (drule_all_then strip_assume_tac) >>
     gvs[] >> metis_tac[]) >>
  fs[run_pipeline_stage_def, run_mapped_functions_def] >> metis_tac[]
QED

(* The entry function has no PARAM: its carries across the pair, DRET and the
   inliner, beside the landed SimplifyCFG, LowerDload, MakeSSA and FMP ones.
   The pair keeps opcodes or writes NOPs (ircf_opcode_origin,
   ricf_opcode_origin). *)
Theorem o2_pair_entry_no_params:
  !meta fns rma meta' fns' rma' fn.
    entry_fn_no_params fn ==>
    entry_fn_no_params
      (ricf_transform_function meta' fns' rma'
         (ircf_transform_function meta fns rma fn))
Proof
  cheat
QED

(* DRET emits only MCOPY, ADD, AND, SETFMP, RETFMP and GETFMP; the landed
   dret_desugar_function_opcode_absence names four other opcodes. *)
Theorem dret_desugar_function_entry_no_params:
  !target s f g t.
    dret_desugar_function target s f = SOME (g,t) /\ entry_fn_no_params f ==>
    entry_fn_no_params g
Proof
  cheat
QED

(* Per site by inline_one_site_param_layout: param_layout_ok puts every PARAM
   in the entry block, whose PARAM list the caller keeps; folded over the
   inliner's sites and rounds.  The shape gives param_layout_ok of every
   reachable function and the arity guard. *)
Theorem o2_inline_entry_no_params:
  !threshold C fn fn'.
    inliner_shape_ok_at ShapeO2 C /\
    MEM fn C.ctx_functions /\ C.ctx_entry = SOME fn.fn_name /\
    entry_fn_no_params fn /\
    MEM fn' (function_inliner_ctx threshold C).ctx_functions /\
    fn'.fn_name = fn.fn_name ==>
    entry_fn_no_params fn'
Proof
  cheat
QED

(* ===== Position 4: the inliner ===== *)

fun inline_fixed_pointer_code C = ``EVERY (\fn. fn_defs_reach_uses fn /\
      o2_ptr_ok ^lowered_pmap fn /\ o2_ptr_ok ^lowered_pmap (reachable_fn fn) /\
      ptr_defs_ok ^lowered_pmap fn /\ ptr_defs_ok ^lowered_pmap (reachable_fn fn)) (^C).ctx_functions``

fun inline_fixed_pointer_row C = ``
  ^(inline_fixed_pointer_code C) /\
  inline_ptr_ok ^lowered_pmap ^lowered_w (functionInlinerContract$reachable_ctx ^C)``

(* The run row, function code row and reachable call-pointer row use the
   same lowered argument positions and writes on both sides of inlining. *)
(* TEMPORARILY CHEATED - fixed-map statement trial; original body:
Proof
  cheat
QED
*)
Theorem o2_inline_src_inv:
  !unit rp threshold u sp u' sp' D vs.
    run_pipeline_stage rp (PS_InlineFunctions threshold) u sp = SOME (u',sp') /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_shape_ok_at ShapeO2 u.cu_context /\ src_inv_of F o2_ptr_ok D u.cu_context vs /\
    ^(inline_fixed_pointer_row ``u.cu_context``) /\
    inliner_scoped_input_guard u.cu_context /\
    (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx u.cu_context).ctx_functions ==>
      extend_decode_window_ok f b a m k r) /\
    inlined_allocas_fit vs u'.cu_context /\
    inlined_dallocas_fit vs u'.cu_context /\
    inliner_o2_input_memory_ok_at F u.cu_context vs /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) u'.cu_context vs ==>
    inliner_shape_ok_at ShapeO2 u'.cu_context /\
    src_inv_of F o2_ptr_ok D u'.cu_context vs /\
    EVERY (\fn. pre_fmp_syntax_ok (reachable_fn fn)) u'.cu_context.ctx_functions
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `u'.cu_context = function_inliner_ctx threshold u.cu_context` by
    (qpat_x_assum `run_pipeline_stage _ (PS_InlineFunctions _) _ _ = _` mp_tac >>
     simp[run_pipeline_stage_def] >> strip_tac >> gvs[]) >>
  qabbrev_tac `ptrmap = ^lowered_pmap` >>
  qabbrev_tac `writes = \nm.
    ctx_write_param_set ^(reach_fns ``unit.cu_context``) nm INTER ptrmap nm` >>
  `!nm. writes nm SUBSET ptrmap nm` by simp[Abbr `writes`, Abbr `ptrmap`, SUBSET_DEF] >>
  `EVERY (inliner_fn_row ShapeO2 ptrmap) u.cu_context.ctx_functions` by
    fs[EVERY_MEM, inliner_fn_row_def] >>
  `inliner_stage_inv_at ShapeO2 D u.cu_context vs` by
    (PURE_REWRITE_TAC [inliner_stage_inv_at_def] >> asm_rewrite_tac[] >>
     qexistsl_tac [`ptrmap`,`writes`] >>
     fs[EVERY_MEM, inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def,
        fcgReachableContextTheory.reachable_ctx_def]) >>
  mp_tac (Q.SPECL [`ptrmap`,`writes`,`u.cu_context`] inliner_o2_pass_from_scoped_sites) >>
  BETA_TAC >> impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
       MAP_FIRST (ACCEPT_TAC o BETA_RULE)
         [inliner_o2_scoped_entry_seed, inliner_o2_scoped_layout, inliner_o2_scoped_site_fit_back,
          inliner_o2_snapshot_calls, inliner_o2_scoped_snapshot_prune,
          Q.SPECL [`ptrmap`,`writes`] inliner_o2_scoped_removal_inv_fit],
       ACCEPT_TAC (BETA_RULE (MATCH_MP
         (Q.SPECL [`ptrmap`,`writes`] inliner_o2_scoped_site_invariant_from_layout)
         inliner_o2_scoped_layout)),
       rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
       drule_all_then assume_tac inliner_scoped_site_inv_full_at >> asm_rewrite_tac[]]) >>
  disch_then (qspecl_then [`D`,`vs`,`threshold`,`u'.cu_context`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_stage_inv_at ShapeO2 D u'.cu_context vs`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_stage_inv_at_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `inliner_shape_ok_at ShapeO2 u'.cu_context`
    (assume_tac o CONJUNCT1 o MATCH_MP inliner_shape_context_functions_at) >>
  qpat_assum `src_inv_of F o2_ptr_ok D u'.cu_context vs`
    (assume_tac o el 6 o CONJUNCTS o PURE_REWRITE_RULE [src_inv_of_def]) >>
  fs[fmp_free_ctx_def, EVERY_MEM, inliner_fn_row_def] >>
  metis_tac[inline_pruned_pre_fmp_syntax_ok]
QED

(* TEMPORARILY CHEATED - fixed-map statement trial; original body:
Proof
  cheat
QED
*)
Theorem o2_inline_fn_ptr_ok:
  !unit rp threshold u sp u' sp' D vs.
    run_pipeline_stage rp (PS_InlineFunctions threshold) u sp = SOME (u',sp') /\
    o1_run_state_ok vs /\ dead_wf D /\
    (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx u.cu_context).ctx_functions ==>
      extend_decode_window_ok f b a m k r) /\
    inliner_shape_ok_at ShapeO2 u.cu_context /\
    inliner_scoped_input_guard u.cu_context /\ fmp_free_ctx u.cu_context /\
    ^(inline_fixed_pointer_row ``u.cu_context``) ==>
    ^(inline_fixed_pointer_code ``u'.cu_context``)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - fixed-map statement trial; original body:
Proof
  cheat
QED
*)
Theorem o2_inline_no_ptr_eq:
  !unit rp threshold u sp u' sp' D vs.
    run_pipeline_stage rp (PS_InlineFunctions threshold) u sp = SOME (u',sp') /\
    o1_run_state_ok vs /\ dead_wf D /\
    (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx u.cu_context).ctx_functions ==>
      extend_decode_window_ok f b a m k r) /\
    inliner_shape_ok_at ShapeO2 u.cu_context /\
    inliner_scoped_input_guard u.cu_context /\ fmp_free_ctx u.cu_context /\
    ^(inline_fixed_pointer_row ``u.cu_context``) ==>
    inline_ptr_ok ^lowered_pmap ^lowered_w (functionInlinerContract$reachable_ctx u'.cu_context)
Proof
  cheat
QED

(* ===== The prune ===== *)

(* o1_src_inv_prune (o1PipelineCompose:600) with its o1_ctx_shape premise
   cut to the two facts its proof reads, taken at the reachable projection:
   the whole inliner output can fail wf_invoke_targets
   (inliner_retains_dead_caller_with_removed_target).  The pruned context is
   functionInlinerContract$reachable_ctx of the input, and both reads survive there:
   prune_unit_ctx_agree's callee step follows from wf_invoke_targets of the
   kept functions, and the entry is kept by ctx_has_entry. *)
Theorem o1_src_inv_prune_wf:
  !unit fcg D vs.
    fcg = fcg_analyze unit.cu_context /\
    ctx_wf (functionInlinerContract$reachable_ctx unit.cu_context) /\
    wf_invoke_targets (functionInlinerContract$reachable_ctx unit.cu_context) /\
    o1_src_inv D unit.cu_context vs ==>
    o1_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vs
Proof
  cheat
QED

(* The guard lane's export o2_inliner_output_reachable_wf (o2InlinerOutputWf
   at its scratch head 378602c98d, proved there), restated as text until it
   lands; the import replaces it. *)
Theorem o2_inliner_output_reachable_wf:
  !C threshold out P W.
    out = function_inliner_ctx threshold C /\
    inliner_shape_ok_at ShapeO2 C /\
    inliner_site_fresh C
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |> /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx C).ctx_functions /\
    fmp_free_ctx C /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx C) ==>
    wf_invoke_targets (functionInlinerContract$reachable_ctx out) /\ ctx_wf (functionInlinerContract$reachable_ctx out)
Proof
  cheat
QED

(* ===== Stage inputs ===== *)

(* The walk-input scratch's o2_lowered_walk_input (o2WalkInputStatements at
   b9dee8f9c1) gives it; restated until that lands.  The SimplifyCFG row
   takes it at the lowered unit. *)
Theorem o2_lowered_shape_o2:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_premises ==> o1_ctx_shape_at ShapeO2 unit.cu_context
Proof
  cheat
QED

(* J at the pair's input.  From the lowering: both isolation facts at the
   lowered map on every function's reachable part (the dalloca half is
   o2_lowered_dalloca_roots_isolated, taken there on the whole function; the
   copy-destination half is new: a copy whose source is no pointer at P
   lands in an ALLOCA never passed to INVOKE and never copied from).  The
   SimplifyCFG keep reads the reachable parts because fn_pv occurs
   negatively in untracked_copy_dst_isolated. *)
Theorem o2_scfg_iso_row:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    ^(subst [``P : string -> num set`` |-> lowered_pmap] (iso_row ``u1.cu_context``))
Proof
  cheat
QED

(* From the lowering only wf_function of each function (o1_ctx_shape); the rest
   is landed: simplify_cfg_stage_functions, then
   simplify_cfg_establishes_all_reachable per function. *)
Theorem o2_scfg_all_reachable:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    EVERY all_reachable u1.cu_context.ctx_functions
Proof
  cheat
QED

(* The root hypothesis's predicate at the pair's input: the lowering's
   fresh non-ASSIGN outputs (lowering_alloca_outputs_single, scratch
   11cab9096e, at {ALLOCA; DALLOCA}) and the SimplifyCFG carry the stage-rows
   lane proves for any opcode set without ASSIGN; until that head lands. *)
Theorem o2_scfg_outputs_single:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    EVERY (scfg_opcode_outputs_single {ALLOCA; DALLOCA}) u1.cu_context.ctx_functions
Proof
  cheat
QED

val lowered_u3_ptr_row =
  subst [``P : string -> num set`` |-> lowered_pmap]
    (every_both ``fn_ptr_ok`` ``u3.cu_context``)

(* The code facts the stages ask beyond the chain, from the code alone: no
   dead set, no run state.  The entry member reads the inliner's input shape
   here at any entry state. *)
Theorem o2_pre_walk_stage_code:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
      SOME (u3,s3) /\
    (* the count bound at the DRET input, by the two count lemmas *)
    ^(inst_count_bound ``u2.cu_context``) ==>
    (* the walk-input supplier: the shapes at ShapeO2 *)
    o1_ctx_shape_at ShapeO2 u1.cu_context /\
    inliner_shape_ok_at ShapeO2 u3.cu_context /\
    (* the pointer row at the lowered map; the pointer judgment is folded
       from its stage rows in o2_walk_src_inv_from_lowering *)
    ^lowered_u3_ptr_row /\
    (* text under replacement *)
    inliner_input_guard u3.cu_context /\
    (* the two rows o2_inliner_output_reachable_wf asks beyond the chain, at
       the inliner's input: both follow from inliner_input_guard above by
       landed inliner_initial_id_bound and inliner_input_guard_names (site
       freshness); the entry length from the count bound (u3 = u2) *)
    inliner_site_fresh u3.cu_context
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids u3.cu_context.ctx_functions)) |> /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx u3.cu_context).ctx_functions /\
    fmp_free_ctx u3.cu_context
Proof
  cheat
QED

(* ===== The fold ===== *)

Theorem o1_src_inv_parts[local]:
  o1_src_inv D C vs <=>
    reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?P. ^(every_both ``fn_ptr_ok`` ``C:venom_context``)) /\
    fmp_free_ctx C /\
    ?lo. fixed_region_reserved lo C /\ ^(run_conj ``C:venom_context``)
Proof
  simp[o1_src_inv_of_fn_ptr_ok, src_inv_of_def, ptr_discipline_of_run_ok] >>
  metis_tac[]
QED

val lowered_row =
  subst [``P : string -> num set`` |-> lowered_pmap] (ptr_eq_row ``unit.cu_context``)

Theorem o2_lowered_chain:
  ^lowering_premises /\ ^checked_exports /\ ^lowered_run_facts ==>
  ^(subst [``P : string -> num set`` |-> lowered_pmap] (chain ``unit.cu_context``))
Proof
  strip_tac >> drule_all o2_lowered_src_code >> strip_tac >>
  `!f fn. MEM f unit.cu_context.ctx_functions ==>
          (fn = f \/ fn = reachable_fn f) ==>
          fn_ptr_ok ^lowered_pmap fn /\ no_ptr_eq ^lowered_pmap fn` by
    (rpt gen_tac >> rpt disch_tac >>
     MAP_EVERY (fn th =>
       mp_tac (Q.SPECL [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,
                        `layouts`,`addr`,`art`,`f`,`fn`] th) >>
       impl_tac >- asm_rewrite_tac[] >> strip_tac)
       [o2_lowered_fn_ptr_ok, o2_lowered_no_ptr_eq] >>
     asm_rewrite_tac[]) >>
  `^lowered_row` by (simp[EVERY_MEM] >> metis_tac[]) >>
  asm_rewrite_tac[] >>
  rewrite_tac[o1_src_inv_parts] >> asm_rewrite_tac[] >>
  conj_tac >- (qexists_tac `^lowered_pmap` >> asm_rewrite_tac[]) >>
  qexists_tac `^lowered_lo` >> asm_rewrite_tac[] >> conj_tac
  >- (PURE_REWRITE_TAC [mem_inv_def, raw_mem_ok_def] >>
      qpat_assum `raw_unit_memory_ok _ _`
        (ACCEPT_TAC o PURE_REWRITE_RULE [raw_unit_memory_ok_def]))
  >> fs[GSYM ptr_discipline_of_fn_ptr_ok, ptr_discipline_of_run_ok]
QED

(* The lowering's landed shape facts, both modes. *)
Theorem lowered_source_unit_ok:
  ^lowering_premises ==> o1_source_unit_ok unit /\ unit_entry_no_params unit
Proof
  Cases_on `deploy` >> rw[] >>
  metis_tac[checked_lower_vyper_deploy_unit_source_shape_mods,
            lower_vyper_runtime_unit_source_unit_ok_mods]
QED

(* The pointer row at a fixed map across SimplifyCFG at the O1 shape, from the
   landed per-function simplify_cfg_fn_shape_ptr_ok. *)
Theorem scfg_fn_ptr_ok_o1[local]:
  ctx_pass_stage rp (CFP_Simple VP_SimplifyCFG) view C C' /\ o1_ctx_shape C /\
  EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  ^(every_both ``fn_ptr_ok`` ``C:venom_context``) ==>
  ^(every_both ``fn_ptr_ok`` ``C':venom_context``)
Proof
  strip_tac >> drule simplify_cfg_stage_functions >> strip_tac >>
  fs[EVERY_MEM, MEM_MAP, o1_ctx_shape_def, PULL_EXISTS] >> rpt gen_tac >>
  strip_tac >> irule simplify_cfg_fn_shape_ptr_ok >> fs[EVERY_MEM] >> metis_tac[]
QED

(* Position 1 by the landed O1 pre-walk contract, ending in what the pair
   stage takes besides the ShapeO2 shape. *)
Theorem scfg_chain:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u s =
    SOME (u',s') /\
  o1_ctx_shape u.cu_context /\ ALL_DISTINCT (unit_label_namespace u) /\
  ir_supply_inst_ok s /\
  EVERY (\fn. fn_defs_reach_uses fn /\
              EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    u.cu_context.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ ^(chain ``u.cu_context``) ==>
  ^(chain ``u'.cu_context``)
Proof
  strip_tac >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] u s = SOME (u',s')` by
    fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG) /\
   !view. o1_stage_contract rp D (CFP_Simple VP_SimplifyCFG) view no_pre
            (o1_pre_walk_inv D) (o1_walk_src_inv D)` by
    simp[o1_contract_simplify_cfg_pre_walk] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule_all o1_mapped_pass_sim >> strip_tac >>
  `o1_pre_walk_inv D u.cu_context vs` by
    (rewrite_tac[o1_pre_walk_inv_def] >> fs[EVERY_CONJ]) >>
  first_x_assum drule_all >> strip_tac >>
  `EVERY simplify_cfg_fn_ok u.cu_context.ctx_functions` by
    (fs[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def] >> rpt strip_tac >>
     irule simplify_cfg_fn_ok_no_phi >> fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
     u.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  drule_all scfg_fn_ptr_ok_o1 >> strip_tac >>
  drule simplify_cfg_stage_no_ptr_eq >>
  disch_then (qspecl_then [`ShapeO1`,`P`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[o1_ctx_shape_at_o1] >> strip_tac >>
  fs[o1_walk_src_inv_def]
QED

Theorem scfg_inst_count_bound[local]:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u s =
    SOME (u',s') /\
  o1_ctx_shape u.cu_context /\ ALL_DISTINCT (unit_label_namespace u) /\
  ir_supply_inst_ok s /\ ^(inst_count_bound ``u.cu_context``) ==>
  ^(inst_count_bound ``u'.cu_context``)
Proof
  strip_tac >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] u s = SOME (u',s')` by
    fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1_contract_simplify_cfg_pre_walk] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  fs[MEM_MAP, PULL_EXISTS, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
  rpt strip_tac >> res_tac >>
  drule simplify_cfg_fn_inst_count_le >> decide_tac
QED

Theorem scfg_no_phi[local]:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u s =
    SOME (u',s') /\
  o1_ctx_shape u.cu_context /\ ALL_DISTINCT (unit_label_namespace u) /\
  ir_supply_inst_ok s /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn))
    u.cu_context.ctx_functions ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn))
    u'.cu_context.ctx_functions
Proof
  strip_tac >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] u s = SOME (u',s')` by
    fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1_contract_simplify_cfg_pre_walk] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  asm_rewrite_tac[EVERY_MAP] >> fs[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM f u.cu_context.ctx_functions` >>
  `EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn f))` by
    (irule simplify_cfg_fn_no_phi >> fs[EVERY_MEM] >> metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* No PHI at the pair's second pass: the pair's first pass adds none, since
   every output opcode is NOP or an input's (ircf_opcode_origin,
   copyFwdOpcodes:136).  Beside the lowered supplier (o1_source_unit_ok's
   raw_opcode_ok) and SimplifyCFG's (simplify_cfg_fn_no_phi, scfg_no_phi). *)
Theorem ircf_transform_function_no_phi:
  !fn_meta fns rma fn.
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
    EVERY (\i. i.inst_opcode <> PHI)
      (fn_insts (ircf_transform_function fn_meta fns rma fn))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule copyFwdOpcodesTheory.ircf_opcode_origin >> strip_tac
  >- gvs[] >>
  metis_tac[]
QED

val universal_windows = ``
  \fn. !opening a mids closing r. extend_decode_window_ok fn opening a mids closing r
``;

val prune_input = ``
  \fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\
      extend_window_targets (LAST bb.bb_instructions) =
        get_successors (LAST bb.bb_instructions)) fn.fn_blocks
``;

val forwarding_pair = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
``;

val pre_inliner_runs = ``
  \rp raw st cfg st1 copied st2 src st3.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      raw st = SOME (cfg,st1) /\
    run_pipeline_stage rp ^forwarding_pair cfg st1 = SOME (copied,st2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      copied st2 = SOME (src,st3)
``;

val reachable_restore_geometry = ``
  \fn. ^prune_input fn /\
    (!bb. MEM bb fn.fn_blocks ==> fn_reachable fn bb.bb_label) /\
    (!i j v. MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
      i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
      i.inst_outputs = [v] /\ j.inst_outputs = [v] ==> i = j)
``;

(* copy, dropped when the heads merge *)
Theorem lowered_unit_witness_decode_windows_pre_inliner:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME raw /\
  check_contract deploy layouts addr mods = SOME art /\
  EVERY wf_function raw.cu_context.ctx_functions /\
  ^pre_inliner_runs rp raw st cfg st1 copied st2 src st3 /\
  o1_ctx_shape raw.cu_context /\ ALL_DISTINCT (unit_label_namespace raw) /\
  ir_supply_inst_ok st /\
  EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
    raw.cu_context.ctx_functions /\
  EVERY wf_function cfg.cu_context.ctx_functions /\
  EVERY no_dret copied.cu_context.ctx_functions /\
  EVERY ^reachable_restore_geometry src.cu_context.ctx_functions ==>
  EVERY ^universal_windows src.cu_context.ctx_functions
Proof
  cheat
QED

(* Its proof uses o2_pre_walk_stage_code, o2_scfg_all_reachable,
   o2_scfg_outputs_single and o2_dret_identity. *)
Theorem o2_pre_inline_restore_geometry:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      u2 s2 = SOME (u3,s3) ==>
    EVERY ^reachable_restore_geometry u3.cu_context.ctx_functions
Proof
  cheat
QED

Theorem o2_pre_inline_defs_reach_uses:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      u2 s2 = SOME (u3,s3) ==>
    EVERY fn_defs_reach_uses u3.cu_context.ctx_functions
Proof
  cheat
QED

Theorem o2_walk_inline_stage_inv_remainder:
  !C C' D vs threshold.
    C' = function_inliner_ctx threshold C /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_stage_inv_at ShapeO2 D C vs /\
    inliner_scoped_input_guard C /\
    EVERY ^universal_windows (functionInlinerContract$reachable_ctx C).ctx_functions /\
    inliner_o2_input_memory_ok_at F C vs /\
    inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s) C' vs ==>
    inliner_stage_inv_at ShapeO2 D C' vs
Proof
  cheat
QED

(* ===== Stage inputs, up to the n-th gas reading ===== *)

(* The start of each allocation is in one of the four windows the lowering
   emits: the premise dalloca_windows of o2InlinerScopedMemory. *)
fun allocation_windows C = ``
  !fn inst s.
    MEM fn (functionInlinerContract$reachable_ctx ^C).ctx_functions /\
    active_inst fn inst s /\ inst.inst_opcode = DALLOCA ==>
    loweringBudgetDallocaWindows$raw_call_dalloca_window fn inst s \/
    runtimePeakMemoryCode$create_copy_dalloca_window fn inst s \/
    dallocaCreateGeometry$create_blueprint_dalloca_window fn inst s \/
    extend_dalloca_window fn inst s``

(* The size row before the n-th gas reading, at the units before the inliner. *)
fun dalloca_size_row C = ``
  !fn inst s.
    raw_reachable vs ^C fn inst s /\ o1SafeUpto$gas_cut n vs s ==>
    memSafeRun$dalloca_size_bound inst s``

(* The same row with dalloca_size_bound_def unfolded, as
   o2_inliner_output_dalloca_sizes_upto states it. *)
fun dalloca_sizes_upto C = ``
  !fn inst s op sz.
    raw_reachable vs ^C fn inst s /\ o1SafeUpto$gas_cut n vs s /\
    inst.inst_opcode = DALLOCA /\ inst.inst_operands = [op] /\
    eval_operand op s = SOME sz ==>
    w2n sz <= 2 ** 255 + 2 ** 64``

(* What the texts over the inliner ask of its input's code. *)
fun inliner_input_code C = ``
  inliner_shape_ok_at ShapeO2 ^C /\ inliner_scoped_input_guard ^C /\
  fmp_free_ctx ^C /\
  EVERY ^universal_windows (functionInlinerContract$reachable_ctx ^C).ctx_functions /\
  ?P Wp. (!nm. Wp nm SUBSET P nm) /\ ^(every_both ``fn_ptr_ok`` C) /\
         inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx ^C)``

val pre_inline_runs = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit (init_ir_supply unit) = SOME (u1,s1) /\
  run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
    SOME (u3,s3)``

(* Supplier: NONE.  Its own row; o2_pre_walk_stage_inputs does not ask it. *)
Theorem o2_pre_inline_input_memory:
  !deploy mods exps rp runtime_bc unit layouts addr art
   u1 s1 u2 s2 u3 s3 D vs.
    ^lowering_premises /\ ^pre_inline_runs /\
    dead_wf D /\ o1_run_state_ok vs /\ ^lowered_run_facts ==>
    inliner_input_memory_ok u3.cu_context vs
Proof
  cheat
QED

(* Owed: the windows of the lowered unit
   (lower_vyper_{runtime,deploy}_unit_dalloca_windows_mods) through
   scfg_dalloca_windows_after_pruning, o2_forwarding_pair_dalloca_windows and
   o2_dret_identity. *)
Theorem o2_pre_inline_allocation_windows:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\ ^pre_inline_runs ==>
    ^(allocation_windows ``u3.cu_context``)
Proof
  cheat
QED

(* Owed: o2_inliner_scoped_room_from_input_windows with the scoped guard, and
   with the input's code alone in place of inliner_stage_inv_at and
   inliner_input_memory_ok: the room is a fact of the output's code and the
   start state (o2_inliner_output_scoped_room). *)
Theorem o2_inliner_scoped_room_from_scoped_guard:
  !threshold C C' vs.
    C' = function_inliner_ctx threshold C /\
    ^(inliner_input_code ``C:venom_context``) /\
    ^(allocation_windows ``C:venom_context``) /\
    o1_run_state_ok vs /\ ^(output_room ``C':venom_context``) /\ ^start_bounds ==>
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s) C' vs
Proof
  cheat
QED

(* Reader: raw_reachable_entry_no_allocas, since the shape gives its clauses
   on reachable_ctx only.  Supplier: raw_reachable_call_path
   (functionInlinerSiteInv, [local]) and
   fcg_analyze_reachable_complete_proof, as inside frame_reachable_inliner_ctx
   but from raw_reachable, so with no memory invariant. *)
Theorem raw_reachable_inliner_ctx:
  !C vs fn inst s.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    raw_reachable vs C fn inst s ==>
    MEM fn (functionInlinerContract$reachable_ctx C).ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  drule raw_reachable_call_path >> strip_tac >>
  drule contextRawReachableTheory.raw_reachable_members >> strip_tac >>
  `?n root. C.ctx_entry = SOME n /\ lookup_function n C.ctx_functions = SOME root` by
    (`!v G f i t. raw_reachable v G f i t ==>
        ?n root. G.ctx_entry = SOME n /\ lookup_function n G.ctx_functions = SOME root` by
       (ho_match_mp_tac contextRawReachableTheory.raw_reachable_ind >> metis_tac[]) >>
     metis_tac[]) >>
  `ctx_wf C` by
    (simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def,
          ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
  simp[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER] >>
  irule fcgCorrectnessProofTheory.fcg_analyze_reachable_complete_proof >>
  gvs[ctx_fn_names_def, MEM_MAP] >> metis_tac[]
QED

(* Reader: o2_inliner_output_allocas_fit.  Supplier: raw_reachable_inliner_ctx,
   first_block_no_preds and first_block_no_phi of the O2 shape,
   o1_initial_state_ok, setup_callee_allocation_frame, and
   step_inst_invoke_alloca_fields. *)
Theorem raw_reachable_entry_no_allocas:
  !C vs fn inst s bb i.
    inliner_shape_ok_at ShapeO2 C /\ o1_run_state_ok vs /\
    raw_reachable vs C fn inst s /\ entry_block fn = SOME bb /\
    s.vs_current_bb = bb.bb_label /\
    s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA ==>
    FLOOKUP s.vs_allocas i.inst_id = NONE
Proof
  rpt gen_tac >> strip_tac >>
  drule inliner_shape_context_functions_at >> strip_tac >>
  drule_all raw_reachable_inliner_ctx >> strip_tac >>
  drule_all functionInlinerSiteShapeTheory.inliner_reachable_fn_shape_at >>
  simp[o1_fn_shape_at_def] >> strip_tac >>
  `bb = HD fn.fn_blocks` by fs[entry_block_def, AllCaseEqs()] >>
  `phi_prefix_length bb.bb_instructions = 0` by
    (Cases_on `bb.bb_instructions` >>
     gvs[first_block_no_phi_def, venomExecSemanticsTheory.phi_prefix_length_def]) >>
  qpat_x_assum `raw_reachable _ _ _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [contextRawReachableTheory.raw_reachable_cases] >> strip_tac
  >- (drule allocaFrontierBoundTheory.enters_block_alloca_fields >>
      fs[o1_run_state_ok_def, o1_initial_state_ok_def])
  >- gvs[]
  >- (drule_all frameCfgBoundaryTheory.active_terminator_cfg_transition >>
      fs[fn_cfg_edge_def, unitShapeDefsTheory.first_block_no_preds_def, EVERY_MEM] >>
      metis_tac[])
  >> drule frameActivationSeparationTheory.setup_callee_allocation_frame >>
  drule allocaFrontierBoundTheory.enters_block_alloca_fields >> simp[]
QED

Triviality o2_inliner_reachable_ctx_agree:
  inliner_shape_ok_at ShapeO2 C ==>
  ctx_agree (fcg_is_reachable (fcg_analyze C)) C (functionInlinerContract$reachable_ctx C)
Proof
  strip_tac >> rw[ctxLookupAgreeTheory.ctx_agree_def]
  >- (mp_tac (Q.INST
        [`unit` |-> `<|cu_context := C; cu_data_segment := []|>`,
         `fcg` |-> `fcg_analyze C`] fcgPruningTheory.lookup_function_prune_fcg_reachable) >>
      simp[prune_unit_fcg_unreachable_def, functionInlinerContractTheory.reachable_ctx_def]) >>
  rw[ctxLookupAgreeTheory.fn_calls_within_def, EVERY_MEM, ctxLookupAgreeTheory.inst_calls_within_def] >>
  `MEM fn (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (simp[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER] >>
     metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
  drule_all functionInlinerOriginTheory.inliner_root_invoke_at >> strip_tac >>
  gvs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs(),
      functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER]
QED

Triviality alloca_frontier_inv_from_entry_no_cycles:
  lookup_function fn.fn_name ctx.ctx_functions = SOME fn /\
  (!g. TC (fn_directly_calls ctx) fn.fn_name g ==>
       ~TC (fn_directly_calls ctx) g g) /\
  s.vs_alloca_next = k ==>
  fn_entry_inv (alloca_frontier_inv_from k) ctx fn s
Proof
  rw[contextCodegenRelTheory.fn_entry_inv_def] >>
  drule allocaFrontierBoundTheory.enters_block_alloca_fields >> strip_tac >>
  `MEM fn ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  gvs[allocaFrontierRoomTheory.alloca_frontier_inv_from_def] >>
  simp_tac bool_ss [unit_alloca_budget_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `CARD below * frame` >>
  qabbrev_tac `n = LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                     (FLAT (MAP fn_insts ctx.ctx_functions)))` >>
  `remaining_alloca_budget (fn_insts fn) s1 <= frame /\ CARD below <= n`
    by simp[Abbr `below`, Abbr `frame`, Abbr `n`, allocaFrontierBoundTheory.call_targets_card,
            allocaFrontierBoundTheory.remaining_alloca_budget_frame] >>
  `CARD below * frame <= n * frame` by (irule arithmeticTheory.LESS_MONO_MULT >> simp[]) >>
  full_simp_tac bool_ss [arithmeticTheory.RIGHT_ADD_DISTRIB, arithmeticTheory.MULT_LEFT_1] >> decide_tac
QED

Triviality o2_inliner_output_frontier_bound:
  inliner_shape_ok_at ShapeO2 C /\ raw_reachable vs C fn inst s ==>
  s.vs_alloca_next + remaining_alloca_budget (fn_insts fn) s <=
    vs.vs_alloca_next + unit_alloca_budget (functionInlinerContract$reachable_ctx C)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `R = functionInlinerContract$reachable_ctx C` >>
  `ctx_agree (fcg_is_reachable (fcg_analyze C)) C R` by
    simp[Abbr `R`, o2_inliner_reachable_ctx_agree] >>
  `R.ctx_entry = C.ctx_entry` by simp[Abbr `R`, functionInlinerContractTheory.reachable_ctx_def] >>
  `ctx_wf C` by metis_tac[functionInlinerOriginTheory.inliner_shape_ctx_wf_at] >>
  `!n. C.ctx_entry = SOME n ==> fcg_is_reachable (fcg_analyze C) n` by
    metis_tac[ctxLookupAgreeTheory.fcg_analyze_entry_reachable] >>
  `?name entry. C.ctx_entry = SOME name /\
                lookup_function name C.ctx_functions = SOME entry` by
    (fs[ctx_wf_def, ctx_has_entry_def, ctx_fn_names_def] >>
     metis_tac[venomInstTheory.lookup_function_not_mem, optionTheory.option_CASES]) >>
  `lookup_function name R.ctx_functions = SOME entry` by
    metis_tac[ctxLookupAgreeTheory.ctx_agree_def] >>
  `entry.fn_name = name /\ MEM entry R.ctx_functions` by
    metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name, lookup_function_MEM] >>
  `ctx_inst_ids_distinct R /\
   EVERY (o1_fn_shape_at ShapeO2 R) R.ctx_functions /\
   ?rank : string -> num. !a b. fn_directly_calls R a b ==> rank b < rank a` by
    (fs[inliner_shape_ok_at_def, o1_ctx_shape_at_def, LET_THM, Abbr `R`] >>
     metis_tac[]) >>
  `fn_entry_label entry = SOME name` by
    (fs[EVERY_MEM, o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def] >> metis_tac[]) >>
  `!a b. TC (fn_directly_calls R) a b ==> rank b < rank a` by
    (ho_match_mp_tac relationTheory.TC_INDUCT >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  `!g. ~TC (fn_directly_calls R) g g` by metis_tac[prim_recTheory.LESS_REFL] >>
  `codegen_reachability_package (alloca_frontier_inv_from vs.vs_alloca_next) R vs` by
    (simp[contextCodegenRelTheory.codegen_reachability_package_def, ctorDeployMemoryFrontierTheory.alloca_frontier_inv_from_closed] >>
     irule alloca_frontier_inv_from_entry_no_cycles >> simp[]) >>
  `raw_reachable vs R fn inst s` by
    (mp_tac (Q.SPECL [`fcg_is_reachable (fcg_analyze C)`, `C`, `R`, `vs`]
       ctxLookupAgreeTheory.raw_reachable_ctx_agree) >> simp[] >>
     disch_then (qspecl_then [`fn`, `inst`, `s`] mp_tac) >> simp[]) >>
  `alloca_frontier_inv_from vs.vs_alloca_next R fn inst s` by
    metis_tac[contextRawReachableTheory.raw_reachable_least] >>
  fs[allocaFrontierRoomTheory.alloca_frontier_inv_from_def, Abbr `R`] >> decide_tac
QED

Triviality reachable_fn_alloca_charge_le:
  SUM (MAP alloca_size
        (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts (reachable_fn fn)))) <=
  SUM (MAP alloca_size
        (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn)))
Proof
  `!xs lbl. FILTER (\i. i.inst_opcode = ALLOCA)
                (MAP (reachable_inst fn lbl) xs) =
             FILTER (\i. i.inst_opcode = ALLOCA) xs` by
    (Induct >> simp[unitShapeDefsTheory.reachable_inst_fields] >>
     rw[] >> fs[unitShapeDefsTheory.reachable_inst_fields]) >>
  simp[unitShapeDefsTheory.reachable_fn_def, fn_insts_def] >>
  qspec_tac (`fn.fn_blocks`, `blocks`) >>
  Induct >> simp[] >> gen_tac >>
  Cases_on `fn_reachable fn h.bb_label` >>
  simp[fn_insts_blocks_def, FILTER_APPEND, MAP_APPEND, SUM_APPEND] >>
  decide_tac
QED

(* Owed: raw_reachable_entry_no_allocas at the entry position, then from one
   ALLOCA (o2_inliner_output_frontier_bound,
   o2_inliner_output_fresh_alloca_below_initial_fmp) to the entry frame and 32
   bytes per DLOAD.  No cut. *)
Theorem o2_inliner_output_allocas_fit:
  !C vs.
    inliner_shape_ok_at ShapeO2 C /\ o1_run_state_ok vs /\
    ^(output_room ``C:venom_context``) ==>
    inlined_allocas_fit vs C
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `global_reserved_end C.ctx_global_reserved 0` >> gvs[] >>
  simp[inlined_allocas_fit_def, LET_THM] >> rpt strip_tac >>
  drule_all o2_inliner_output_frontier_bound >> strip_tac >>
  `FILTER (\i. i.inst_opcode = ALLOCA /\ i.inst_id NOTIN FDOM s.vs_allocas)
          (fn_insts fn) = FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn)` by
    (simp[FILTER_EQ] >> qx_gen_tac `alloc` >> strip_tac >>
     Cases_on `alloc.inst_opcode = ALLOCA` >> simp[] >>
     `FLOOKUP s.vs_allocas alloc.inst_id = NONE` by metis_tac[raw_reachable_entry_no_allocas] >>
     fs[FLOOKUP_DEF]) >>
  mp_tac (Q.INST [`fn` |-> `fn`] reachable_fn_alloca_charge_le) >>
  fs[allocaBudgetPropsTheory.remaining_alloca_budget_def, wordsTheory.dimword_def,
     venomLayoutTheory.dimindex_256] >>
  decide_tac
QED

(* The size row at the inliner's input, from the row at the lowered unit.
   Owed, three legs:
   - SimplifyCFG: frame_sim_raw_origins, frame_reach_ctx_bisim,
     o1_code_end_iter_reach_back (scfg_payload fixes the gas readings and the
     operand value) and frame_reach_raw_reachable;
   - the pair: the context equation;
   - DretDesugar: o2_dret_identity, whose EVERY (fn_ptr_ok P) at u2 is
     o2_lowered_fn_ptr_ok over SimplifyCFG by scfg_fn_ptr_ok_o1, then the
     equation. *)
Theorem o2_pre_inline_dalloca_sizes_upto:
  !deploy mods exps rp runtime_bc unit layouts addr art
   u1 s1 u2 s2 u3 s3 n vs.
    ^lowering_premises /\ ^pre_inline_runs /\
    u2.cu_context = u1.cu_context /\ o1_run_state_ok vs /\
    ^(dalloca_size_row ``unit.cu_context``) ==>
    ^(dalloca_size_row ``u3.cu_context``)
Proof
  rpt gen_tac >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    metis_tac[lowered_source_unit_ok, o1_source_unit_ok_ctx_shape] >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[venomCompilerWfTheory.unit_wf_def, unit_labels_wf_namespace] >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) =
    SOME (u1,s1)` by fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1ContractSimplifyCfgStepTheory.simplify_cfg_step_contract] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all_then strip_assume_tac mapped_pass_stage >>
  drule_all_then strip_assume_tac o2_lowered_src_code >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (fs[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def] >> rpt strip_tac >>
     irule simplify_cfg_fn_ok_no_phi >> fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn))
    unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  `^(subst [``P : string -> num set`` |-> lowered_pmap]
      (every_both ``fn_ptr_ok`` ``unit.cu_context``))` by
    (mp_tac (Q.SPECL [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,
      `unit`,`layouts`,`addr`,`art`] o2_lowered_fn_ptr_ok) >>
     asm_simp_tac bool_ss [EVERY_MEM] >> metis_tac[]) >>
  drule_all_then strip_assume_tac
    (BETA_RULE (Q.INST [`P` |-> `^lowered_pmap`] scfg_fn_ptr_ok_o1)) >>
  `u3.cu_context = u2.cu_context` by
    (qspecl_then [`rp`,`u2`,`s2`,`u3`,`s3`,`^lowered_pmap`] mp_tac o2_dret_identity >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `u3.cu_context = u2.cu_context` SUBST1_TAC >>
  qpat_x_assum `u2.cu_context = u1.cu_context` SUBST1_TAC >>
  rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = DALLOCA` >> simp[memSafeRunTheory.dalloca_size_bound_non_dalloca] >>
  drule_all_then strip_assume_tac simplify_cfg_stage_frame_interface >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  rename1 `raw_reachable vs u1.cu_context fn inst t` >>
  `o1PassLift$frame_origin vs unit.cu_context u1.cu_context fn inst t` by
    (irule o1PassLiftTheory.frame_sim_raw_origins >> asm_rewrite_tac[]) >>
  qpat_x_assum `o1PassLift$frame_origin _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o1PassLiftTheory.frame_origin_def]) >>
  rename1 `lookup_function nm unit.cu_context.ctx_functions = SOME src_fn` >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  `!f. (simplify_cfg_fn f).fn_name = f.fn_name` by
    metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
  `fn = simplify_cfg_fn src_fn` by
    (qpat_x_assum `lookup_function nm u1.cu_context.ctx_functions = SOME fn` mp_tac >>
     asm_simp_tac (srw_ss()) [lookup_function_map]) >>
  `scfg_static src_fn` by
    (qpat_assum `lookup_function nm unit.cu_context.ctx_functions = SOME src_fn`
       (mp_then Any assume_tac lookup_function_MEM) >>
     fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM, scfg_static_def] >>
     metis_tac[fn_shape_ok_scfg_shape]) >>
  `frame_reach unit.cu_context (simplify_cfg_fn src_fn) s0 inst t` by
    metis_tac[frame_reach_ctx_bisim] >>
  `?s. frame_reach unit.cu_context src_fn s0 inst s /\ scfg_payload s t` by
    (irule o1_code_end_iter_reach_back >>
     conj_tac >- ACCEPT_TAC (CONJUNCT1 scfg_collapse_frame_observation_joint) >>
     simp[is_terminator_def] >> qexists_tac `LENGTH src_fn.fn_blocks` >>
     fs[simplifyCfgDefsTheory.simplify_cfg_fn_def,
        simplifyCfgDefsTheory.simplify_cfg_fn_with_labels_def]) >>
  rename1 `scfg_payload s t` >>
  `raw_reachable vs unit.cu_context src_fn inst s` by
    metis_tac[o1PassLiftTheory.frame_reach_raw_reachable] >>
  `o1SafeUpto$gas_cut n vs s` by
    (qpat_assum `scfg_payload s t`
       (mp_tac o AP_TERM ``\st:venom_state. st.vs_gas_readings`` o
        REWRITE_RULE [scfg_payload_def, scfg_ctrl_def]) >>
     fs[o1SafeUptoTheory.gas_cut_def] >>
     disch_then (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `memSafeRun$dalloca_size_bound inst s` by metis_tac[] >>
  fs[memSafeRunTheory.dalloca_size_bound_def] >> metis_tac[scfg_payload_operand]
QED

(* Cut safety at the inliner's input, from cut safety at the lowered unit.
   Owed, three legs: simplify_cfg_stage_safe_upto, the context equation, and
   o2_dret_identity.
   Citers: the first-path caller of o2_pre_walk_stage_inputs, and the proof of
   the cut pre-walk (o2_pre_walk_upto_F), which needs cut safety there too. *)
Theorem o2_pre_inline_safe_upto:
  !deploy mods exps rp runtime_bc unit layouts addr art
   u1 s1 u2 s2 u3 s3 D lo n vs.
    ^lowering_premises /\ ^pre_inline_runs /\
    u2.cu_context = u1.cu_context /\ o1_run_state_ok vs /\
    o1SafeUpto$o1_safe_upto D lo n unit.cu_context vs ==>
    o1SafeUpto$o1_safe_upto D lo n u3.cu_context vs
Proof
  rpt gen_tac >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    metis_tac[lowered_source_unit_ok, o1_source_unit_ok_ctx_shape] >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[venomCompilerWfTheory.unit_wf_def, unit_labels_wf_namespace] >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) =
    SOME (u1,s1)` by fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1ContractSimplifyCfgStepTheory.simplify_cfg_step_contract] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all_then strip_assume_tac mapped_pass_stage >>
  drule_all_then strip_assume_tac o2_lowered_src_code >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (fs[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def] >> rpt strip_tac >>
     irule simplify_cfg_fn_ok_no_phi >> fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  `o1_initial_state_ok vs` by fs[o1_run_state_ok_def] >>
  drule_all_then assume_tac o1SimplifyCfgStageUptoTheory.simplify_cfg_stage_safe_upto >>
  `?P. EVERY (fn_ptr_ok P) u1.cu_context.ctx_functions` by
    (fs[o1SafeUptoTheory.o1_safe_upto_def, o1SafeUptoTheory.o1_ptr_safe_upto_def,
        o1SafeUptoTheory.ptr_discipline_upto_def, EVERY_CONJ] >> metis_tac[]) >>
  `u3.cu_context = u2.cu_context` by metis_tac[o2_dret_identity] >>
  asm_rewrite_tac[]
QED

(* Supplier: NONE.  Owed by an induction along the output run, with
   o2_output_history_prefix_induction as skeleton and
   o2_projected_dalloca_size_bound at each allocation.
   inlined_allocas_fit_frames_fit links the two fit constants. *)
Theorem o2_inliner_output_dalloca_sizes_upto:
  !threshold C C' D lo n vs.
    C' = function_inliner_ctx threshold C /\
    ^(inliner_input_code ``C:venom_context``) /\
    dead_wf D /\ o1_run_state_ok vs /\
    o1SafeUpto$o1_safe_upto D lo n C vs /\
    inlined_allocas_fit vs C' /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s) C' vs /\
    ^(dalloca_sizes_upto ``C:venom_context``) ==>
    ^(dalloca_sizes_upto ``C':venom_context``)
Proof
  cheat
QED

(* The room rows of o2_pre_walk_upto_F at the inliner's output, before the
   n-th gas reading, with the pointer clause in the scoped form.  The whole run
   is n = SUC (LENGTH vs.vs_gas_readings).  The static frame row has no cut.
   The code rows are o2_pre_walk_stage_code's, which asks the count bound at u2;
   the caller has it in lowered_pair_facts.  Cut safety and the size row
   are asked at the inliner's input, as o2_inliner_output_dalloca_sizes_upto
   takes them, so no run row before the inliner is owed here and one text serves
   both paths.  On the first path they are o2_pre_inline_safe_upto and
   o2_pre_inline_dalloca_sizes_upto. *)
Theorem o2_pre_walk_stage_inputs:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold
   u1 s1 u2 s2 u3 s3 u4 s4 D lo n vs.
    ^lowering_premises /\ ^pre_inline_runs /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) u3 s3 = SOME (u4,s4) /\
    ^(inst_count_bound ``u2.cu_context``) /\
    dead_wf D /\ o1_run_state_ok vs /\
    o1SafeUpto$o1_safe_upto D lo n u3.cu_context vs /\
    ^(dalloca_size_row ``u3.cu_context``) /\
    ^(output_room ``u4.cu_context``) /\ ^start_bounds ==>
    inlined_allocas_fit vs u4.cu_context /\
    mem_inv (\ctx fn inst s.
      o1SafeUpto$gas_cut n vs s ==>
      dalloca_no_wrap inst s /\
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s)
      u4.cu_context vs
Proof
  cheat
QED

val o2_walk_src_inv_from_lowering = ``
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs.
    ^lowering_premises /\ ^checked_exports /\
    ^(inst_count_bound ``unit.cu_context``) /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       ^pair_stage;
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold;
       PS_DiscardAnalyses] unit (init_ir_supply unit) = SOME (pre,supply) /\
    fcg = fcg_analyze pre.cu_context /\
    walk = prune_unit_fcg_unreachable pre fcg /\
    dead_wf D /\ o1_run_state_ok vs /\ ^lowered_run_facts /\
    ^(output_room ``pre.cu_context``) /\ ^start_bounds ==>
    src_inv_of F o2_ptr_ok D walk.cu_context vs``

(* ===== Shared pieces ===== *)

val (caller_premises, caller_conclusion) =
  dest_imp (snd (strip_forall o2_walk_src_inv_from_lowering))

(* u1 leaves SimplifyCFG and u2 the pair.  The caller's whole-list run already
   determines both; these equations only name them. *)
val pair_runs = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit (init_ir_supply unit) = SOME (u1,s1) /\
  run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2)``

(* What the caller needs after the pair, at pointer map P and write set Wp, one
   conjunct per conclusion of a pair text and in its wording: o2_pair_src_code
   (two), o2_pair_no_ptr_eq, o2_pair_src_run, o2_pair_fn_eom,
   o2_pair_fn_fmp_signature, o2_pair_global_reserved, o2_pair_inline_ptr_ok,
   and the count bound that o2_pair_inst_count_le gives.  The run facts are a
   carry at every lo because the caller has lo only under an existential. *)
val pair_facts = ``
  EVERY pre_fmp_syntax_ok u2.cu_context.ctx_functions /\
  ^(fn_ptr_ok_carry ``u1.cu_context`` ``u2.cu_context``) /\
  ^(every_both ``no_ptr_eq`` ``u2.cu_context``) /\
  (!lo. ^(run_conj ``u1.cu_context``) ==> ^(run_conj ``u2.cu_context``)) /\
  EVERY (\fn. fn.fn_eom = NONE) u2.cu_context.ctx_functions /\
  EVERY (\fn. fn.fn_fmp_signature = NONE) u2.cu_context.ctx_functions /\
  u2.cu_context.ctx_global_reserved = u1.cu_context.ctx_global_reserved /\
  inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u2.cu_context) /\
  ^(inst_count_bound ``u2.cu_context``)``

val lowered_pair_facts =
  subst [``P : string -> num set`` |-> lowered_pmap,
         ``Wp : string -> num set`` |-> lowered_w] pair_facts

Theorem probe_facts_chain:
  ^(chain ``u1.cu_context``) /\ ^pair_facts ==> ^(chain ``u2.cu_context``)
Proof
  strip_tac >>
  qpat_assum `o1_src_inv _ _ _` (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
  `fixed_region_reserved lo u2.cu_context` by fs[fixed_region_reserved_def] >>
  `fmp_free_ctx u2.cu_context` by fs[fmp_free_ctx_def, EVERY_CONJ] >>
  res_tac >> rewrite_tac[o1_src_inv_parts] >> fs[] >> metis_tac[]
QED

(* ===== 1. The body ===== *)

(* TEMPORARILY CHEATED - o2_pre_walk_stage_inputs is indexed by a readings
   count and no longer gives inliner_input_memory_ok; the inliner lane rebuilds
   this proof over the new texts; original body:
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_pipeline_stages _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [run_pipeline_stages_def, AllCaseEqs(), PULL_EXISTS] >>
  ntac 4 (asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `run_pipeline_stage _ (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
             SOME (u3,s3)` >>
  drule_all o2_lowered_chain >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  drule_all o2_pre_walk_stage_inputs >> strip_tac >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1_source_unit_ok_ctx_shape >> fs[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[unit_wf_def, unit_labels_wf_namespace] >>
  assume_tac (Q.INST [`unit` |-> `unit`] init_ir_supply_inst_ok) >>
  drule_all scfg_chain >> strip_tac >>
  drule scfg_inst_count_bound >> rpt (disch_then drule) >> strip_tac >>
  drule_all o2_pre_walk_stage_code >> strip_tac >>
  `^(subst [``P : string -> num set`` |-> lowered_pmap] (chain ``u2.cu_context``))` by
    (mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.INST [`P` |-> `^lowered_pmap`, `Wp` |-> `^lowered_w`] probe_facts_chain)) >>
     CONV_TAC (DEPTH_CONV BETA_CONV) >>
     RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
     disch_then irule >> asm_rewrite_tac[]) >>
  `!nm. ^lowered_w nm SUBSET ^lowered_pmap nm` by simp[pred_setTheory.SUBSET_DEF] >>
  `EVERY wf_function unit.cu_context.ctx_functions /\ EVERY wf_function u1.cu_context.ctx_functions` by
    fs[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def, o1_ctx_shape_at_def, o1_fn_shape_at_def] >>
  `EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks) unit.cu_context.ctx_functions` by
    (qpat_assum `o1_ctx_shape unit.cu_context` mp_tac >>
     qpat_assum `EVERY (\fn. fn_defs_reach_uses fn /\ _) unit.cu_context.ctx_functions` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >>
     simp[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def, simplifyCfgStaticInterfaceTheory.scfg_static_def,
          cfgTransformTheory.no_phis_def] >> rpt strip_tac >> res_tac
     >- (irule simplifyCfgShapeCoreTheory.fn_shape_ok_scfg_shape >> first_assum ACCEPT_TAC)
     >- (irule simplify_cfg_fn_ok_no_phi >> simp[EVERY_MEM]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> PHI` (qspec_then `inst` mp_tac) >>
     simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `EVERY no_dret u2.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\fn. fn_ptr_ok _ fn /\ _) u2.cu_context.ctx_functions` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >>
     simp[EVERY_MEM, dretDesugarDefsTheory.no_dret_def] >> rpt strip_tac >>
     rename1 `MEM fn u2.cu_context.ctx_functions` >> first_x_assum drule >> strip_tac >>
     qpat_x_assum `fn_ptr_ok _ fn` (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` drule >> gvs[]) >>
  drule_all_then assume_tac (BETA_RULE o2_pre_inline_restore_geometry) >>
  mp_tac (Q.INST [`raw` |-> `unit`, `cfg` |-> `u1`, `copied` |-> `u2`, `src` |-> `u3`,
    `st` |-> `init_ir_supply unit`, `st1` |-> `s1`, `st2` |-> `s2`, `st3` |-> `s3`]
    (BETA_RULE lowered_unit_witness_decode_windows_pre_inliner)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY ^universal_windows (functionInlinerContract$reachable_ctx u3.cu_context).ctx_functions` by
    (qpat_assum `EVERY ^universal_windows u3.cu_context.ctx_functions`
       (fn th => rpt (pop_assum (K ALL_TAC)) >> mp_tac th) >>
     simp[functionInlinerContractTheory.reachable_ctx_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `u3.cu_context = u2.cu_context` by
    (irule o2_dret_identity >> fs[EVERY_MEM] >> metis_tac[]) >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  drule_all_then assume_tac o2_pre_inline_defs_reach_uses >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  mp_tac (Q.INST [`P` |-> `^lowered_pmap`, `C` |-> `u3.cu_context`] src_inv_o2_entry) >>
  impl_tac >- (fs[EVERY_MEM, fmp_free_ctx_def] >> metis_tac[inline_pruned_pre_fmp_syntax_ok]) >> strip_tac >>
  `inliner_o2_input_memory_ok_at F u3.cu_context vs` by
    (qpat_assum `inliner_input_memory_ok _ _` (strip_assume_tac o PURE_REWRITE_RULE
       [inliner_input_memory_ok_def, GSYM ptr_discipline_of_fn_ptr_ok, ptr_discipline_of_run_ok]) >>
     PURE_REWRITE_TAC [inliner_o2_input_memory_ok_at_def, ptr_discipline_of_run_ok] >>
     asm_rewrite_tac[] >> qexists_tac `lo` >> asm_rewrite_tac[] >>
     qexists_tac `^lowered_pmap` >> fs[EVERY_MEM]) >>
  `inliner_scoped_input_guard u3.cu_context` by
    (fs[inliner_input_guard_def, inliner_scoped_input_guard_def, EVERY_MEM] >>
     metis_tac[SIMP_RULE bool_ss [EVERY_MEM]
       functionInlinerRestoreDisciplineTheory.inl_restore_discipline_no_setfmp]) >>
  `inliner_stage_inv_at ShapeO2 D u3.cu_context vs` by
    (rewrite_tac[inliner_stage_inv_at_def] >> asm_rewrite_tac[] >>
     qexistsl_tac [`^lowered_pmap`,`^lowered_w`] >> fs[EVERY_MEM, inliner_fn_row_def,
       functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  `pre.cu_context = function_inliner_ctx threshold u3.cu_context` by
    (qpat_x_assum `run_pipeline_stage _ (PS_InlineFunctions _) _ _ = _` mp_tac >>
     simp[run_pipeline_stage_def] >> strip_tac >> gvs[]) >>
  `wf_invoke_targets (functionInlinerContract$reachable_ctx pre.cu_context) /\
   ctx_wf (functionInlinerContract$reachable_ctx pre.cu_context)` by
    (qspecl_then [`u3.cu_context`, `threshold`, `pre.cu_context`, `^lowered_pmap`,
                  `^lowered_w`]
       mp_tac o2_inliner_output_reachable_wf >>
     impl_tac >- (asm_rewrite_tac[] >> fs[o1_src_inv_parts]) >>
     simp[]) >>
  drule_all_then assume_tac o2_walk_inline_stage_inv_remainder >>
  qspecl_then [`pre`,`fcg_analyze pre.cu_context`,`D`,`vs`] mp_tac
    (REWRITE_RULE [GSYM inliner_stage_inv_at_f_def] o2_inliner_stage_inv_prune_F) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
  simp[inliner_stage_inv_at_def]
QED
*)
Theorem o2_walk_src_inv_from_pair_facts:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^caller_premises /\ ^pair_runs /\ ^lowered_pair_facts ==>
    ^caller_conclusion
Proof
  cheat
QED

(* ===== 2. The first path's supplier ===== *)

(* No pair run and no pair text: the equation and facts at u1. *)
Theorem o2_pair_facts_from_context_eq:
  !u1 u2 P Wp D vs.
    u2.cu_context = u1.cu_context /\
    EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
    ^(every_both ``no_ptr_eq`` ``u1.cu_context``) /\
    EVERY (\fn. fn.fn_eom = NONE) u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u1.cu_context) /\
    ^(inst_count_bound ``u1.cu_context``) ==>
    ^pair_facts
Proof
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[]
QED

(* ===== 3. The strong supplier ===== *)

(* The hypotheses are the union of the pair texts' own, at u1. *)
Theorem o2_pair_facts_from_pair_texts:
  !rp u1 s1 u2 s2 P Wp D vs.
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    o1_ctx_shape_at ShapeO2 u1.cu_context /\
    dead_wf D /\ o1_run_state_ok vs /\ o1_src_inv D u1.cu_context vs /\
    ^(ptr_eq_row ``u1.cu_context``) /\
    EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_eom = NONE) u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions /\
    EVERY all_reachable u1.cu_context.ctx_functions /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
                scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\ fn_inst_wf fn)
      u1.cu_context.ctx_functions /\
    ^(iso_row ``u1.cu_context``) /\
    (!nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
            k NOTIN Wp nm) /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u1.cu_context) /\
    ^(inst_count_bound ``u1.cu_context``) ==>
    ^pair_facts
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_pair_src_code >> strip_tac >>
  drule_all o2_pair_no_ptr_eq >> strip_tac >>
  drule_all o2_pair_fn_eom >> strip_tac >>
  drule_all o2_pair_fn_fmp_signature >> strip_tac >>
  drule o2_pair_global_reserved >> strip_tac >>
  drule_all o2_pair_inline_ptr_ok >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >> drule_all o2_pair_src_run >> simp[])
  >> rpt strip_tac >> drule_all o2_pair_inst_count_le >> strip_tac >>
  res_tac >> decide_tac
QED

(* ===== 4. The two callers ===== *)

(* Today's statement, from 1 and 3. *)
Theorem o2_walk_src_inv_from_lowering:
  ^o2_walk_src_inv_from_lowering
Proof
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `?u1 s1 u2 s2 u3 s3. ^pair_runs /\
     run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 = SOME (u3,s3)` by
    (qpat_x_assum `run_pipeline_stages _ _ _ _ = _` mp_tac >>
     simp_tac (srw_ss()) [run_pipeline_stages_def, AllCaseEqs(), PULL_EXISTS] >> metis_tac[]) >>
  drule_all o2_lowered_chain >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1_source_unit_ok_ctx_shape >> fs[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[unit_wf_def, unit_labels_wf_namespace] >>
  assume_tac (Q.INST [`unit` |-> `unit`] init_ir_supply_inst_ok) >>
  drule_all scfg_chain >> strip_tac >>
  drule scfg_inst_count_bound >> rpt (disch_then drule) >> strip_tac >>
  `inline_ptr_ok ^lowered_pmap ^lowered_w (functionInlinerContract$reachable_ctx u1.cu_context)` by
    (drule_all o2_lowered_inline_ptr_ok >> strip_tac >>
     drule_all o2_lowered_shape_o2 >> strip_tac >>
     `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
        unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
     drule_all o2_simplify_cfg_inline_ptr_ok >> simp[]) >>
  qpat_assum `o1_src_inv D u1.cu_context vs`
    (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
  `EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
   EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions` by
    fs[fmp_free_ctx_def, EVERY_CONJ] >>
  `^(inst_count_bound ``u2.cu_context``)` by
    (rpt strip_tac >> drule_all o2_pair_inst_count_le >> strip_tac >>
     res_tac >> decide_tac) >>
  `o1_ctx_shape_at ShapeO2 u1.cu_context` by (drule_all o2_pre_walk_stage_code >> simp[]) >>
  `!nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
          k NOTIN ^lowered_w nm` by
    (rpt gen_tac >> disch_tac >>
     qspecl_then [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
                  `addr`,`art`,`u1`,`s1`,`nm`,`k`]
       mp_tac o2_lowered_write_set_avoids_readonly >>
     impl_tac >- (asm_rewrite_tac[] >> fs[]) >> disch_then ACCEPT_TAC) >>
  `EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions` by
    (qpat_assum `o1_src_inv D u1.cu_context vs`
       (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
     fs[fmp_free_ctx_def, EVERY_CONJ]) >>
  MAP_EVERY (fn th =>
    qspecl_then [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
                 `addr`,`art`,`u1`,`s1`] mp_tac th >>
    impl_tac >- asm_rewrite_tac[] >> strip_tac)
    [o2_scfg_iso_row, o2_scfg_all_reachable, o2_scfg_outputs_single,
     o2_scfg_param_order_ok] >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn))
     u1.cu_context.ctx_functions` by
    (drule scfg_no_phi >> rpt (disch_then drule) >> disch_then irule >>
     fs[EVERY_CONJ]) >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
               scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\ fn_inst_wf fn)
     u1.cu_context.ctx_functions` by
    (qpat_x_assum `EVERY (\fn. fn_inst_wf fn /\ _) _` mp_tac >>
     qpat_x_assum `EVERY (scfg_opcode_outputs_single _) _` mp_tac >>
     qpat_x_assum `EVERY (\fn. EVERY (\i. _) _) u1.cu_context.ctx_functions` mp_tac >>
     rewrite_tac[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`P` |-> `^lowered_pmap`, `Wp` |-> `^lowered_w`] (SPEC_ALL o2_pair_facts_from_pair_texts)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  first_assum (fn run => mp_tac (Q.SPECL [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,`addr`,`art`,
    `threshold`,`pre`,`supply`,`fcg_analyze pre.cu_context`,
    `prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)`,`D`,`vs`,`u1`,`s1`,`u2`,`s2`]
    o2_walk_src_inv_from_pair_facts)) >>
  impl_tac >- (rpt conj_tac >> TRY REFL_TAC >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

(* The first path, from 1 and 2.  o2_idle_fwd_pre_walk_context
   (o2IdleFwdTexts) concludes the equation. *)
Theorem o2_walk_src_inv_from_lowering_context_eq:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^caller_premises /\ ^pair_runs /\
    u2.cu_context = u1.cu_context ==>
    ^caller_conclusion
Proof
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  drule_all o2_lowered_chain >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1_source_unit_ok_ctx_shape >> fs[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[unit_wf_def, unit_labels_wf_namespace] >>
  assume_tac (Q.INST [`unit` |-> `unit`] init_ir_supply_inst_ok) >>
  drule_all scfg_chain >> strip_tac >>
  drule scfg_inst_count_bound >> rpt (disch_then drule) >> strip_tac >>
  `inline_ptr_ok ^lowered_pmap ^lowered_w (functionInlinerContract$reachable_ctx u1.cu_context)` by
    (drule_all o2_lowered_inline_ptr_ok >> strip_tac >>
     drule_all o2_lowered_shape_o2 >> strip_tac >>
     `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
        unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
     drule_all o2_simplify_cfg_inline_ptr_ok >> simp[]) >>
  qpat_assum `o1_src_inv D u1.cu_context vs`
    (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
  `EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
   EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions` by
    fs[fmp_free_ctx_def, EVERY_CONJ] >>
  mp_tac (Q.INST [`P` |-> `^lowered_pmap`, `Wp` |-> `^lowered_w`] (SPEC_ALL o2_pair_facts_from_context_eq)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  first_assum (fn run => mp_tac (Q.SPECL [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,`addr`,`art`,
    `threshold`,`pre`,`supply`,`fcg_analyze pre.cu_context`,
    `prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)`,`D`,`vs`,`u1`,`s1`,`u2`,`s2`]
    o2_walk_src_inv_from_pair_facts)) >>
  impl_tac >- (rpt conj_tac >> TRY REFL_TAC >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
