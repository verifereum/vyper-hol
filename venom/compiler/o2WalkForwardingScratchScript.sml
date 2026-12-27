(*
 * Scratch, off the first path: the texts over the block and function steps
 * of the two forwarding passes, and what rests on them, up to the walk
 * caller o2_walk_src_inv_from_lowering.  All stood in o2WalkSrcInv, but the
 * last, which stood in o2WalkStageFactsScratch.  Statements and proofs are
 * verbatim.
 *
 * THIS THEORY DOES NOT BUILD: its proved statements over the steps are in the
 * form the steps had before main changed it.  No theory imports it.  A quotation it
 * shares with o2WalkSrcInv is written in both.
 *)
Theory o2WalkForwardingScratch
Ancestors
  copyFwdOpcodes[qualified]
  o2WalkSrcInv o2WalkStageFactsScratch
  o2WalkFirstPathScratch
  o2DallocaRootIsolationDefs
  o2PtrRowBase o2PtrRow taintAgreeReadWindow o2PtrRunDriver o2FunctionInlinerContract
  functionInlinerContract o2PassContract o1PassContract o1ContractSimplifyCfg
  ptrDiscipline unitMemInv unitTransformDefs lowerDloadDefs staticLayoutDefs
  vyperCompiler compileUnit linkedUnitMemory vyperTypeContract venomCompilerWf
  venomPipelineRunner venomPipelineRunnerProps fcgDefs venomWf venomInst
  o1PipelineCompose o1ComposeSupport ctorDeployShapeMods runtimeUnitShapeMods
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

(* The sixth run fact of the lowered unit, from
   lower_vyper_unit_run_facts_mods (o2WalkSrcInv).  o2_lowered_chain does not
   ask it; o2_pre_inline_dload_in_section carries it to the inliner's input. *)
val lowered_in_section = ``
  mem_inv (\ctx fn inst s. memSafeRun$inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
    unit.cu_context vs``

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

(* OWED: ricf_function_step_certificate, a new text.  This theorem and
   ricf_function_step_ids_distinct use the old form of ricf_function_step and
   do not typecheck; they are not retyped. *)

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
   over the current ricf_try_forward.  live is the function the block rule
   reads.  fn0 is the function at the start of the pass's rounds, fn the
   current one. *)
Theorem ricf_forwarded_source_tracked:
  ricf_try_forward rule ctx live bb i = SOME (SOME (svo, sites)) /\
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

(* Typed as in lowering_premises: exports_ok alone leaves the layouts
   polymorphic. *)
fun premise_var tm nm =
  first (fn v => fst (dest_var v) = nm) (free_vars tm)

(* lowering_premises at the address type, which the typing of the getters
   under the word-kind row needs.  Readers: that row and its citers. *)
val address_premises =
  inst [type_of (premise_var lowering_premises "addr") |-> ``:address``]
    lowering_premises
val checked_exports =
  ``exports_ok ^(premise_var address_premises "layouts") addr mods
      ^(premise_var address_premises "exps")``

(* ===== The equality line ===== *)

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

(* ===== Position 2: the forwarding pair ===== *)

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
  !rule fn_meta fns rma fn fn' C P W.
    fn_inst_ids_distinct fn /\
    dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn /\
    o2_ptr_ok P fn /\ all_reachable fn /\ wf_function fn /\ fn_inst_wf fn /\
    scfg_opcode_outputs_single {ALLOCA; DALLOCA} fn /\
    (!nm k. rma_is_readonly rma nm k ==> k NOTIN W nm) /\
    ricf_transform_function rule fn_meta fns rma fn = SOME fn' /\
    inline_ptr_ok P W (C with ctx_functions := [fn]) ==>
    inline_ptr_ok P W (C with ctx_functions := [fn'])
Proof
  cheat
QED

(* ===== Position 3: DretDesugar ===== *)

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
  simp[entry_fn_no_params_def, EVERY_MEM] >> rpt strip_tac >>
  drule copyFwdOpcodesTheory.ricf_opcode_origin >> strip_tac
  >- gvs[is_param_opcode_def] >>
  drule copyFwdOpcodesTheory.ircf_opcode_origin >> strip_tac
  >- gvs[is_param_opcode_def] >>
  metis_tac[]
QED

(* ===== The fold ===== *)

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

(* ===== Stage inputs, up to the n-th gas reading ===== *)

val o2_walk_src_inv_from_lowering = ``
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs.
    ^address_premises /\ ^checked_exports /\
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
    ^lowered_in_section /\ ^(output_room ``pre.cu_context``) /\ ^start_bounds ==>
    src_inv_of F o2_ptr_ok D walk.cu_context vs``

(* ===== Shared pieces ===== *)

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

(* The body and the first path's supplier are in o2WalkFirstPathScratch. *)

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
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `EVERY (\fn. EVERY _ _ /\ _) _`
        (strip_assume_tac o SIMP_RULE bool_ss [listTheory.EVERY_CONJ]) >>
      drule_all o2_pair_src_run >> simp[])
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
     drule_all (cj 5 o2LoweredWalkShapeTheory.o2_lowered_walk_shapes) >> strip_tac >>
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
     Q.ISPECL_THEN [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
                    `addr`,`art`,`u1`,`s1`,`nm`,`k`]
       mp_tac o2_lowered_write_set_avoids_readonly >>
     impl_tac >- (asm_rewrite_tac[] >> fs[]) >> disch_then ACCEPT_TAC) >>
  `EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions` by
    (qpat_assum `o1_src_inv D u1.cu_context vs`
       (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
     fs[fmp_free_ctx_def, EVERY_CONJ]) >>
  MAP_EVERY (fn th =>
    Q.ISPECL_THEN [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,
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

(* ===== The general suppliers of the walk caller over stage facts ===== *)

fun premises_and_conclusion th = dest_imp (snd (strip_forall (concl th)))

fun mentions names c =
  exists (fn v => mem (#1 (dest_var v)) names) (free_vars c)

val (stage_runs, stage_facts) =
  dest_conj (#2 (dest_conj (#1
    (premises_and_conclusion o2_walk_src_inv_from_pair_and_stage_facts))))

fun whole_run_conclusion th =
  subst [``n:num`` |-> ``SUC (LENGTH (vs:venom_state).vs_gas_readings)``]
    (#2 (premises_and_conclusion th))

val at_lowered_maps =
  let
    val (_, inline_ptr) = premises_and_conclusion o2_lowered_inline_ptr_ok
    val lowered_w = hd (tl (#2 (strip_comb inline_ptr)))
  in subst [``P : string -> num set`` |-> lowered_pmap,
            ``Wp : string -> num set`` |-> lowered_w] end

(* The premises of the caller that speak of the lowering and the run state.  Its
   room premise speaks of pre and is asked at u4 below. *)
val lowering_side =
  filter (not o mentions ["pre","supply","fcg","walk","threshold"])
    (strip_conj (#1 (premises_and_conclusion o2_walk_src_inv_from_lowering)))

val room_at_u4 =
  subst [``pre:compilation_unit`` |-> ``u4:compilation_unit``]
    (valOf (List.find TypeBase.is_case
       (strip_conj (#1 (premises_and_conclusion o2_walk_src_inv_from_lowering)))))

val (pair_text_premises, pair_facts) =
  premises_and_conclusion o2_pair_facts_from_pair_texts

(* The general suppliers: o2_pair_facts_from_pair_texts at the lowered maps,
   o2_pre_walk_stage_code_scoped, o2_pre_walk_stage_inputs at the whole run,
   o2_pre_inline_input_memory,
   o2_pre_inline_restore_geometry and o2_pre_inline_defs_reach_uses.
   The in-section row at the inliner's input is a hypothesis, asked at the
   whole run; its supplier is o2_pre_inline_dload_in_section. *)
Theorem o2_pair_and_stage_facts_from_general_texts:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold D vs
   u1 s1 u2 s2 u3 s3 u4 s4.
    ^(list_mk_conj (op_mk_set aconv
        (lowering_side @
         strip_conj ``
           run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
             unit (init_ir_supply unit) = SOME (u1,s1) /\ ^stage_runs`` @
         [room_at_u4] @
         strip_conj (at_lowered_maps pair_text_premises) @
         [whole_run_conclusion o2_pre_inline_dload_in_section]))) ==>
    ^(at_lowered_maps pair_facts) /\ ^stage_facts
Proof
  cheat
QED
