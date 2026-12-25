(*
 * Scratch: texts at the walk's first row that o2WalkFirstPathScratch does
 * not hold.  Every placeholder is admitted with cheat.
 *
 * No text here names the block or function steps of the two forwarding
 * passes.  Those texts, and the walk caller over them,
 * o2_walk_src_inv_from_lowering, are in o2WalkForwardingScratch, off the
 * first path.
 *)
Theory o2WalkSrcInv
Ancestors
  o2WalkExprEq
  bodyIntCallOmittedDefaultsMods compileEnv constSubstCorrect ctorCallFreeRules ctorCallFreeValues exprLoweringProps loweringShapeDefs loweringStateRelDefs ricfDallocaSingletonTrial[qualified] simplifyCfgLiteralParamPrefix[qualified] simplifyCfgParamPrefix[qualified] vyperTypeContractContext vyperTypeContractStaticMaps vyperTypeExternalDefaults
  o2InlinerOutput contextRawReachable[qualified] fcgCorrectnessProof[qualified]
  functionInlinerSiteShape[qualified] frameCfgBoundary[qualified] allocaFrontierBound[qualified]
  frameActivationSeparation[qualified] ctorDeployMemoryFrontier[qualified] allocaFrontierRoom[qualified]
  ctxLookupAgree[qualified] fcgPruning[qualified] functionInlinerOrigin[qualified]
  contextCodegenRel[qualified] allocaBudgetProps[qualified] o1PassLift[qualified,ignore_grammar]
  o1CodeEndCfgRounds o1CodeEndCfgCollapse simplifyCfgControl
  simplifyCfgSimTools simplifyCfgShapeCore simplifyCfgStaticInterface
  simplifyCfgDefs[qualified,ignore_grammar] simplifyCfgLabelProps[qualified,ignore_grammar] o1SimplifyCfgStageUpto[qualified,ignore_grammar]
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

(* The sixth run fact of the lowered unit: each DLOAD reads inside the data
   section, and code and data section are the start state's.  Apart from the
   five, which o2_lowered_chain and o2_pre_inline_input_memory take without
   it.  From lowered_unit_dload_in_section and raw_reachable_code_data, with
   linked_runtime_memory_context at runtime
   (lower_vyper_runtime_unit_dload_in_section_mods) and
   linked_deploy_memory_context at deploy. *)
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
  ACCEPT_TAC ricfDallocaSingletonTrialTheory.dalloca_derived_bp_singleton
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
  simp_tac bool_ss [GSYM AND_IMP_INTRO] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO]
    o2WalkExprEqTheory.compile_expr_word_kind_eq_checked)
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
  rpt gen_tac >> PairCases_on `fid` >> strip_tac >>
  drule check_contract_artifact_fields >> strip_tac >>
  `?sig. FLOOKUP art.cta_fn_sigs (fid0,fid1) = SOME sig` by
    fs[FLOOKUP_DEF] >>
  qpat_x_assum `FLOOKUP art.cta_fn_sigs _ = SOME sig` mp_tac >>
  simp[FLOOKUP_DRESTRICT_SOME] >> strip_tac >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >> strip_tac >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  drule_all default_selected_table >>
  Cases_on `vis = Internal` >> gvs[] >> strip_tac >> gvs[] >>
  `check_function_body_in_mode mode Internal` by simp[check_function_body_in_mode_def] >>
  drule_all check_contract_function_body_MEM >>
  simp[check_function_body_def, LET_THM, defaults_env_function_entry_env] >>
  strip_tac >> qexists_tac `artifact_env art mods fid0` >>
  `well_typed_expr (artifact_env art mods fid0) d` by
    (irule frame_well_typed_exprs_member >>
     qexists_tac `subst_consts_exprs_mods (consts_env_mods mods) dflts` >> simp[]) >>
  asm_simp_tac (srw_ss()) [artifact_env_def]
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
(* TEMPORARILY CHEATED - the cited theory has no such text here
Proof
  ACCEPT_TAC ricfWordKindTrialTheory.compile_for_range_cond_word_kind_eq
QED
*)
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

Triviality stmt_word_kind_frame_refl:
  ^frame_pre ==> word_kind_extension Q cs WK cs WK
Proof
  metis_tac[word_kind_extension_refl]
QED

val array_cond_tail = ``
  do emit_inst ASSIGN [Lit 0w] [idx];
     (if dyn then
        do invalid <- emit_op GT [len_op; Lit (n2w capacity)];
           valid <- emit_op ISZERO [invalid];
           emit_void ASSERT [valid]
        od
      else comp_return ());
     emit_inst JMP [Label cond_lbl] [];
     new_block cond_lbl;
     emit_op EQ [Var idx; len_op] od``

Triviality word_kind_step_array_cond_tail:
  word_kind_step Q (\WK st. not_fresh_at st idx /\ idx IN WK)
    ^array_cond_tail (\r WK st. not_fresh_at st idx /\ idx IN WK)
Proof
  simp[Once comp_ignore_bind_def] >>
  irule word_kind_step_bind_plain >> reverse conj_tac
  >- (simp[combinTheory.K_DEF] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [word_kind_operand_def]
        (Q.INST [`P` |-> `T`, `op` |-> `Lit 0w`] word_kind_step_assign_tracked))) >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `T`] word_kind_step_keep_tracked)) >>
  Cases_on `dyn` >>
  simp[comp_ignore_bind_def, word_kind_keep_return_plain] >>
  REPEAT (FIRST [
    irule word_kind_keep_bind_plain >> conj_tac, gen_tac >> BETA_TAC,
    MATCH_ACCEPT_TAC word_kind_keep_return_plain,
    MATCH_ACCEPT_TAC word_kind_keep_emit_op, MATCH_ACCEPT_TAC word_kind_keep_emit_void,
    MATCH_ACCEPT_TAC word_kind_keep_emit_inst_empty, MATCH_ACCEPT_TAC word_kind_keep_new_block])
QED

Triviality array_condition_new_eq:
  ^array_cond_tail cs = (r,cs') /\ MEM i (state_insts cs') /\
  ~MEM i (state_insts cs) /\ i.inst_opcode = EQ ==>
  i.inst_operands = [Var idx; len_op]
Proof
  Cases_on `dyn` >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, emitHelperTheory.emit_op_def,
       emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def, fresh_id_def, fresh_var_def, emit_def,
       new_block_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
  rpt strip_tac >> gvs[]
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
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `if dynamic then comp_bind (emit_op GT [len_op; Lit (n2w cap)]) _
           else comp_return ()` >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  Cases_on `fresh_var cs` >>
  rename1 `fresh_var cs = (idx,mid)` >>
  `?WM. word_kind_extension Q cs WK mid WM /\ cs.cs_next_var <= mid.cs_next_var /\
       not_fresh_at mid idx /\ idx IN WM` by
    (mp_tac (Q.INST [`P` |-> `T`] word_kind_step_fresh_tracked) >>
     simp[word_kind_step_def] >> metis_tac[]) >>
  `word_kind_extension Q mid WM mid WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[Once comp_bind_def] >>
  mp_tac (Q.INST [`dyn` |-> `dynamic`, `capacity` |-> `cap`]
    word_kind_step_array_cond_tail) >>
  simp[word_kind_step_def] >>
  disch_then (qspecl_then [`mid`,`at_end`,`cs'`,`WM`] mp_tac) >>
  simp[] >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  qexists_tac `Wout` >> conj_tac >- metis_tac[word_kind_extension_trans] >>
  rpt strip_tac >>
  `state_insts mid = state_insts cs` by
    gvs[fresh_var_def, state_insts_def, all_blocks_def] >>
  `~MEM i (state_insts mid)` by simp[] >>
  drule_all array_condition_new_eq >> simp[]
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
  simp_tac bool_ss [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] o2WalkExprEqTheory.compile_binop_word_kind_eq_checked)
QED

(* Line 1: the signed clamp compares the value with its SIGNEXTEND, a fresh
   output of a non-pointer-preserving op; from the ABI decoder of
   compile_expr and of the entry (moduleLowering:328). *)
Theorem compile_abi_clamp_basetype_word_kind_eq:
  !val_op ci cs r cs' Q WK.
    compile_abi_clamp_basetype val_op ci cs = (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  simp_tac bool_ss [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss []
    o2WalkExprEqTheory.compile_abi_clamp_basetype_word_kind_eq_checked)
QED

val stmt_counter = ``\WK st. not_fresh_at st counter /\ (counter IN WK <=> tracked)``

Triviality word_kind_step_loop_inc:
  word_kind_step Q ^stmt_counter
    (do next <- emit_op ADD [Var counter; Lit 1w]; emit_inst ASSIGN [next] [counter] od)
    (K ^stmt_counter)
Proof
  irule word_kind_step_bind >>
  qexists_tac `\opv WK st. ^stmt_counter WK st /\ (tracked ==> word_kind_operand WK opv)` >>
  conj_tac
  >- (gen_tac >> simp[GSYM CONJ_ASSOC, combinTheory.K_DEF] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [combinTheory.K_DEF]
        word_kind_step_assign_tracked)) >>
  `word_kind_step Q ^stmt_counter (emit_op ADD [Var counter; Lit 1w])
    (\op WK st. tracked ==> word_kind_operand WK op)` by
    (irule word_kind_step_emit_cond_word >> simp[]) >>
  fs[word_kind_step_def] >> rpt strip_tac >>
  qpat_x_assum `!cs v cs' WK. _ ==> ?Wout. _`
    (drule_all_then (qx_choose_then `Wout` strip_assume_tac)) >>
  qexists_tac `Wout` >> simp[] >>
  conj_tac >- metis_tac[not_fresh_at_mono] >>
  Cases_on `tracked` >> fs[] >>
  metis_tac[word_kind_extension_reserved, word_kind_extension_def, SUBSET_DEF]
QED

val word_copy_body = ``\done_op.
  do emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
     new_block body_lbl;
     src_off <- (if word_scale load_loc = 1 then emit_op ADD [src; Var idx]
       else do scaled <- emit_op MUL [Var idx; Lit (n2w (word_scale load_loc))];
               emit_op ADD [src; scaled] od);
     val_loaded <- compile_ptr_load is_ctor imm load_loc src_off;
     dst_off <- (if word_scale store_loc = 1 then emit_op ADD [dst; Var idx]
       else do scaled <- emit_op MUL [Var idx; Lit (n2w (word_scale store_loc))];
               emit_op ADD [dst; scaled] od);
     compile_ptr_store is_ctor imm store_loc dst_off val_loaded;
     (do next <- emit_op ADD [Var idx; Lit 1w];
         emit_inst ASSIGN [next] [idx] od);
     emit_inst JMP [Label cond_lbl] [];
     new_block exit_lbl
  od``

val word_copy_after_index = ``
  comp_bind ^(subst [``dyn:bool`` |-> ``F``, ``len_op:operand`` |-> ``count_op:operand``]
                    array_cond_tail) ^word_copy_body``

Triviality split_word_copy_at_index:
  compile_word_copy_loop_base src dst count_op load_loc store_loc is_ctor imm =
  do cond_lbl <- fresh_label "wcopy_cond";
     body_lbl <- fresh_label "wcopy_body";
     exit_lbl <- fresh_label "wcopy_exit";
     idx <- fresh_var;
     ^word_copy_after_index
  od
Proof
  simp[FUN_EQ_THM, contextTheory.compile_word_copy_loop_base_def, LET_THM,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.UNCURRY]
QED

Triviality word_copy_after_index_tracked:
  word_kind_step Q (\WK st. not_fresh_at st idx /\ idx IN WK)
    ^word_copy_after_index (\r WK st. not_fresh_at st idx /\ idx IN WK)
Proof
  irule word_kind_step_bind_plain >> reverse conj_tac
  >- (simp[combinTheory.K_DEF] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`dyn` |-> `F`, `len_op` |-> `count_op`] word_kind_step_array_cond_tail))) >>
  gen_tac >> BETA_TAC >> simp[comp_ignore_bind_def] >>
  REPEAT (FIRST [
    (simp[combinTheory.K_DEF] >>
     MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [combinTheory.K_DEF, comp_ignore_bind_def]
       (Q.INST [`tracked` |-> `T`, `counter` |-> `idx`] word_kind_step_loop_inc))),
    (irule word_kind_step_bind_plain >> conj_tac),
    gen_tac >> BETA_TAC,
    (simp[combinTheory.K_DEF] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.INST [`P` |-> `T`] word_kind_step_keep_tracked)) >>
     simp[word_kind_keep_emit_inst_empty, word_kind_keep_new_block,
          word_kind_keep_compile_ptr_load, word_kind_keep_compile_ptr_store,
          word_kind_keep_scaled_offset] >> NO_TAC)])
QED

Triviality word_copy_after_index_eq:
  ^word_copy_after_index cs = (r,cs') /\ MEM i (state_insts cs') /\
    ~MEM i (state_insts cs) /\ i.inst_opcode = EQ ==>
    i.inst_operands = [Var idx; count_op]
Proof
  qmatch_goalsub_abbrev_tac `comp_bind init copy_rest cs` >>
  Cases_on `init cs` >> rename1 `init cs = (done_op,mid)` >>
  simp[Once comp_bind_def] >> strip_tac >>
  Cases_on `MEM i (state_insts mid)`
  >- (fs[Abbr `init`] >>
      drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`dyn` |-> `F`] array_condition_new_eq)) >>
      simp[]) >>
  `ci_mono mid (SND (copy_rest done_op mid))` by
    (simp_tac std_ss [Abbr `copy_rest`, comp_ignore_bind_def] >>
     REPEAT (FIRST [irule ci_mono_bind >> conj_tac, gen_tac >> BETA_TAC,
      simp[ci_mono_emit_op, ci_mono_emit_inst, ci_mono_new_block,
           ci_mono_compile_ptr_load, ci_mono_compile_ptr_store] >> NO_TAC, IF_CASES_TAC])) >>
  `EVERY (\j. j.inst_opcode <> EQ)
      (state_inst_suffix (LENGTH (state_insts mid)) (SND (copy_rest done_op mid)))` by
    (qunabbrev_tac `copy_rest` >> BETA_TAC >>
     REPEAT (FIRST [irule every_state_insts_bind_suffix,
      irule every_state_insts_ignore_bind_suffix, conj_tac, gen_tac >> BETA_TAC, strip_tac,
      IF_CASES_TAC,
      simp[opcode_every_emit_op_suffix, opcode_every_emit_inst_suffix,
           every_state_insts_new_block_suffix, outcomes_free_ptr_load_suffix,
           outcomes_free_ptr_store, state_inst_suffix_def,
           rich_listTheory.DROP_LENGTH_NIL] >> NO_TAC])) >>
  `SND (copy_rest done_op mid) = cs'` by simp[] >>
  fs[ci_mono_def] >> drule state_insts_cs_extends >>
  disch_then (fn th => fs[Once th, state_inst_suffix_def, EVERY_MEM,
                          rich_listTheory.DROP_LENGTH_APPEND]) >>
  metis_tac[]
QED

(* Line 3: the copy counter starts at a literal. *)
Theorem compile_word_copy_loop_base_word_kind_eq:
  !src dst count load_loc store_loc is_ctor imm cs r cs' Q WK.
    compile_word_copy_loop_base src dst count load_loc store_loc is_ctor imm cs =
      (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all stmt_word_kind_frame_refl >> strip_tac >>
  qpat_x_assum `compile_word_copy_loop_base _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[SIMP_RULE (srw_ss()) [] split_word_copy_at_index] >>
  NTAC 3 (simp[Once comp_bind_def, fresh_label_def]) >>
  qmatch_goalsub_abbrev_tac `comp_bind fresh_var _ labelled` >>
  `word_kind_extension Q cs WK labelled WK /\
   labelled.cs_next_var = cs.cs_next_var /\ state_insts labelled = state_insts cs` by
    (fs[Abbr `labelled`, word_kind_extension_def, not_fresh_at_def, state_insts_def, all_blocks_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `fresh_var labelled` >> rename1 `fresh_var labelled = (idx,mid)` >>
  simp[Once comp_bind_def] >> strip_tac >>
  `word_kind_extension Q labelled WK labelled WK` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?WM. word_kind_extension Q labelled WK mid WM /\ labelled.cs_next_var <= mid.cs_next_var /\
       not_fresh_at mid idx /\ idx IN WM` by
    (mp_tac (Q.INST [`P` |-> `T`] word_kind_step_fresh_tracked) >>
     simp[word_kind_step_def] >> metis_tac[]) >>
  `word_kind_extension Q mid WM mid WM` by
    (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all (SIMP_RULE bool_ss [word_kind_step_def] word_copy_after_index_tracked) >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  `word_kind_extension Q cs WK mid WM` by
    (irule word_kind_extension_trans >> qexistsl_tac [`WK`,`labelled`] >> fs[]) >>
  qexists_tac `Wout` >> conj_tac
  >- (irule word_kind_extension_trans >> qexistsl_tac [`WM`,`mid`] >> fs[]) >>
  `state_insts mid = state_insts cs` by gvs[fresh_var_def, state_insts_def, all_blocks_def] >>
  rpt strip_tac >> `~MEM i (state_insts mid)` by simp[] >>
  drule_all (SIMP_RULE (srw_ss()) [] word_copy_after_index_eq) >> simp[]
QED

val dense_frame = ``\s. (state_insts s, s.cs_next_var)``

Triviality dense_data_emit_frame:
  ^dense_frame (SND (emit_data_item item st)) = ^dense_frame st /\
  ^dense_frame (SND (emit_data_section lbl st)) = ^dense_frame st
Proof
  Cases_on `st.cs_data_sections` >>
  simp[compileEnvTheory.emit_data_item_def, compileEnvTheory.emit_data_section_def,
       loweringShapeDefsTheory.state_insts_def, loweringShapeDefsTheory.all_blocks_def]
QED

Triviality dense_fold_frame:
  !xs k m st.
    (!acc x s. ^dense_frame (SND (k acc x s)) = ^dense_frame (SND (acc s))) ==>
    ^dense_frame (SND (FOLDL k m xs st)) = ^dense_frame (SND (m st))
Proof
  Induct >> gs[] >> metis_tac[]
QED

Triviality dense_data_sections_frame:
  !buckets sz info st.
    ^dense_frame (SND (emit_dense_data_sections buckets sz info st)) = ^dense_frame st
Proof
  Induct >> simp[moduleLoweringTheory.emit_dense_data_sections_def, compileEnvTheory.comp_return_def] >>
  rpt gen_tac >> simp[compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_bind_def,
    pairTheory.ELIM_UNCURRY, LET_THM] >>
  gvs[] >>
  qmatch_goalsub_abbrev_tac `FOLDL fold_body (comp_return ()) mids fold_start` >>
  qspecl_then [`mids`,`fold_body`,`comp_return ()`,`fold_start`] mp_tac dense_fold_frame >>
  impl_tac
  >- simp[Abbr `fold_body`, compileEnvTheory.comp_bind_def, pairTheory.ELIM_UNCURRY, LET_THM,
          SIMP_RULE (srw_ss()) [] dense_data_emit_frame] >>
  simp[Abbr `fold_start`, compileEnvTheory.comp_return_def,
       SIMP_RULE (srw_ss()) [] dense_data_emit_frame]
QED

val dense_eq_frame = ``\initial H WK st. H WK /\
  EVERY (\i. i.inst_opcode = EQ ==>
    !u w. i.inst_operands = [Var u; Var w] ==>
      MEM i initial \/ u IN WK \/ w IN WK) (state_insts st)``

Triviality dense_eq_keep:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) /\
  (!WK st. ^dense_eq_frame initial H WK st ==>
            ^dense_eq_frame initial H WK (SND (m st))) ==>
  word_kind_step Q (^dense_eq_frame initial H) m (K (^dense_eq_frame initial H))
Proof
  simp[word_kind_step_def, word_kind_keep_def, combinTheory.K_DEF] >>
  rpt strip_tac >> qexists_tac `WK` >> first_x_assum (drule_all_then strip_assume_tac) >>
  simp[] >> metis_tac[pairTheory.SND]
QED

Triviality dense_eq_track_shr:
  word_kind_step Q (^dense_eq_frame initial (K T)) (emit_op SHR ops)
    (\op. ^dense_eq_frame initial (\WK. word_kind_operand WK op))
Proof
  mp_tac (Q.INST [`opc` |-> `SHR`, `A` |-> `^dense_eq_frame initial (K T)`]
    word_kind_step_emit_word) >>
  simp[is_pointer_preserving_op_def, word_kind_step_def] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >> qexists_tac `WK'` >> simp[] >>
  `SND (emit_op SHR ops cs) = cs'` by simp[] >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule ctorCallFreeRulesTheory.every_state_insts_emit_op >>
  fs[mk_inst_def, EVERY_MEM, word_kind_extension_def, SUBSET_DEF] >> metis_tac[]
QED

fun dense_eq_atom_tac h =
  simp[combinTheory.K_DEF] >>
  irule (SIMP_RULE (srw_ss()) [combinTheory.K_DEF] (Q.INST [`H` |-> h] dense_eq_keep)) >> conj_tac
  >~ [`!WK. word_kind_keep _ WK _ _ _`] >-
  simp (map (SIMP_RULE (srw_ss()) [combinTheory.K_DEF])
    [word_kind_keep_emit_op, word_kind_keep_emit_void, word_kind_keep_emit_inst_empty,
     word_kind_keep_new_block, word_kind_keep_fresh_label]) >>
  rpt strip_tac >> simp[] >>
  FIRST [irule ctorCallFreeRulesTheory.every_state_insts_emit_op,
         irule ctorCallFreeRulesTheory.every_state_insts_emit_void,
         irule ctorCallFreeRulesTheory.every_state_insts_emit_inst,
         irule ctorCallFreeRulesTheory.every_state_insts_new_block,
         irule ctorCallFreeRulesTheory.every_state_insts_fresh_label] >>
  fs[mk_inst_def, word_kind_operand_def] >> metis_tac[]

fun dense_eq_bind_tac h = irule word_kind_step_bind_plain >>
  reverse conj_tac >- dense_eq_atom_tac h >> gen_tac >> BETA_TAC

Triviality dense_eq_data:
  (!acc x s. ^dense_frame (SND (k acc x s)) = ^dense_frame (SND (acc s))) ==>
  word_kind_step Q (^dense_eq_frame initial H)
    (comp_ignore_bind (emit_data_section lbl)
      (comp_ignore_bind (FOLDL k (comp_return ()) xs)
        (emit_dense_data_sections buckets sz info)))
    (\r. ^dense_eq_frame initial (K T))
Proof
  simp[word_kind_step_def] >> rpt strip_tac >>
  qspecl_then [`xs`, `k`, `comp_return ()`, `SND (emit_data_section lbl cs)`]
    mp_tac dense_fold_frame >>
  simp[compileEnvTheory.comp_return_def, SIMP_RULE (srw_ss()) [] dense_data_emit_frame] >> strip_tac >>
  gs[compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_bind_def, pairTheory.ELIM_UNCURRY] >>
  qmatch_asmsub_abbrev_tac `emit_dense_data_sections buckets sz info mid` >>
  qspecl_then [`buckets`, `sz`, `info`, `mid`] mp_tac dense_data_sections_frame >>
  simp[] >> fs[Abbr `mid`] >> strip_tac >>
  qexists_tac `WK` >> fs[word_kind_extension_def, loweringStateRelDefsTheory.not_fresh_at_def] >>
  first_assum ACCEPT_TAC
QED

(* Line 15: the dense dispatcher compares two SHR outputs. *)
Theorem compile_selector_dispatch_dense_word_kind_eq:
  !selectors bucket_count md_bytes buckets entry_info labels fallback_lbl cs r
   cs' Q WK.
    compile_selector_dispatch_dense selectors bucket_count md_bytes buckets
      entry_info labels fallback_lbl cs = (r, cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_clause
Proof
  rpt strip_tac >>
  `word_kind_step Q (^dense_eq_frame (state_insts cs) (K T))
      (compile_selector_dispatch_dense selectors bucket_count md_bytes buckets
        entry_info labels fallback_lbl)
      (\r. ^dense_eq_frame (state_insts cs) (K T))` by
    (simp_tac std_ss [moduleLoweringTheory.compile_selector_dispatch_dense_def, LET_THM] >>
     simp_tac std_ss [compileEnvTheory.comp_ignore_bind_def] >>
     NTAC 7 (dense_eq_bind_tac `K T`) >>
     irule word_kind_step_bind >> qexists_tac
       `\op. ^dense_eq_frame (state_insts cs) (\WK. word_kind_operand WK op)` >>
     simp[combinTheory.K_DEF, SIMP_RULE (srw_ss()) [combinTheory.K_DEF] dense_eq_track_shr] >>
     qx_gen_tac `method_id` >> BETA_TAC >>
     NTAC 18 (dense_eq_bind_tac `\WK. word_kind_operand WK method_id`) >>
     NTAC 19 (dense_eq_bind_tac `\WK. word_kind_operand WK method_id`) >>
     irule (SIMP_RULE (srw_ss()) [combinTheory.K_DEF, compileEnvTheory.comp_ignore_bind_def]
       (Q.INST [`H` |-> `\WK. word_kind_operand WK method_id`] dense_eq_data)) >>
     simp[compileEnvTheory.comp_bind_def, pairTheory.ELIM_UNCURRY, LET_THM,
          SIMP_RULE (srw_ss()) [] dense_data_emit_frame]) >>
  drule_all word_kind_extension_refl >> strip_tac >>
  fs[word_kind_step_def] >>
  qpat_x_assum `!cs1 cs2 W. _ ==> ?W'. _` (qspecl_then [`cs`, `cs'`, `WK`] mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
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

Theorem o2_param_fresh_append[local]:
  ALL_DISTINCT xs /\ EVERY (\v. ?k. k < n /\ v = STRING #"%" (toString k)) xs /\ n < m ==>
  ALL_DISTINCT (xs ++ [STRING #"%" (toString n)]) /\
  EVERY (\v. ?k. k < m /\ v = STRING #"%" (toString k)) (xs ++ [STRING #"%" (toString n)])
Proof
  simp[ALL_DISTINCT_APPEND, EVERY_APPEND, EVERY_MEM] >> rpt strip_tac
  >- (res_tac >> gvs[])
  >- (res_tac >> qexists_tac `k` >> simp[] >> decide_tac) >>
  qexists_tac `n` >> simp[]
QED

Theorem o2_prologue_args_fresh[local]:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') ==>
    !xs. xs = FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) st.cs_current_insts)) /\
      ALL_DISTINCT xs /\ EVERY (\v. ?k. k < st.cs_next_var /\ v = STRING #"%" (toString k)) xs ==>
      ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) st'.cs_current_insts)))
Proof
  Induct >- simp[moduleLoweringTheory.compile_internal_prologue_args_def,
                 compileEnvTheory.comp_return_def] >>
  Cases >> rpt gen_tac >>
  simp[moduleLoweringTheory.compile_internal_prologue_args_def,
       emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
       compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
       compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  drule intCallPrologueShapeTheory.materialize_internal_params_shape >> strip_tac >>
  first_x_assum drule >> disch_then (fn ih => strip_tac >> irule ih) >>
  rename1 `EVERY (\i. i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) mat` >>
  `FILTER (\i. i.inst_opcode = PARAM) mat = []` by
    (qpat_x_assum `EVERY _ mat` mp_tac >> simp[FILTER_EQ_NIL, EVERY_MEM] >>
     strip_tac >> gen_tac >> disch_tac >> first_x_assum drule >> strip_tac >> simp[]) >>
  gvs[FILTER_APPEND_DISTRIB, MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
  `st.cs_next_var < cs'.cs_next_var` by decide_tac >>
  drule_all o2_param_fresh_append >> simp[EVERY_APPEND]
QED

Theorem o2_internal_prologue_param_fresh[local]:
  intCallCallee$compile_internal_prologue ce params rb rt st = (r,st') /\
  FILTER (\i. i.inst_opcode = PARAM) st.cs_current_insts = [] ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) st'.cs_current_insts)))
Proof
  Cases_on `rb` >> Cases_on `rt` >> Cases_on `0 < ce.ce_returns_count` >>
  simp[intCallCalleeTheory.compile_internal_prologue_def, emitHelperTheory.emit_op_def,
       compileEnvTheory.comp_bind_def, compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
       compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >> strip_tac >> drule o2_prologue_args_fresh >>
  gvs[mk_inst_def, FILTER_APPEND_DISTRIB, MAP_APPEND, FLAT_APPEND,
      contextTheory.compile_alloc_buffer_def, emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
      compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
      compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def]
QED

Theorem o2_function_entry_param_fresh[local]:
  intCallCallee$compile_internal_function_entry ce params rb ctor ilen rt st = (r,st') /\ st.cs_current_insts = [] ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) st'.cs_current_insts)))
Proof
  Cases_on `ctor /\ ilen > 0` >>
  simp[intCallCalleeTheory.compile_internal_function_entry_def,
       contextTheory.compile_fixed_region_with_id_def, compileEnvTheory.comp_bind_def,
       compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
       compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def, compileEnvTheory.emit_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  drule o2_internal_prologue_param_fresh >> simp[mk_inst_def]
QED

Theorem o2_internal_entry_segment_fresh[local]:
  compile_internal_function ce params rb nr key tr vw ctor imm ss rt entry =
    ((),final) /\ entry.cs_current_insts = [] ==>
  ?bb tail. all_blocks final = REVERSE entry.cs_blocks ++ bb::tail /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) bb.bb_instructions)))
Proof
  strip_tac >> Cases_on `intCallCallee$compile_internal_function_entry ce params rb ctor imm rt entry` >>
  drule_all o2_function_entry_param_fresh >> strip_tac >>
  qpat_x_assum `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[intCallCalleeTheory.compile_internal_function_entry_factorization] >>
  simp[Once compileEnvTheory.comp_bind_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `rest front = ((),final)` >>
  `fragExec$cs_appends rest` by
    (simp[Abbr `rest`] >> rpt (FIRST [irule fragExecTheory.cs_appends_bind >> conj_tac,
       irule fragExecTheory.cs_appends_ignore_bind >> conj_tac, gen_tac, IF_CASES_TAC, CASE_TAC,
       CHANGED_TAC (simp[fragExecTheory.cs_appends_emit_helpers, fragExecTheory.cs_appends_return,
         entryCompileIntervalsTheory.cs_appends_nonreentrant, entryCompileIntervalsTheory.cs_appends_comp_get,
         entryCompileIntervalsTheory.cs_appends_stmts])])) >>
  `cs_extends front final` by fs[fragExecTheory.cs_appends_def] >>
  `!n st. EVERY (\i. ~is_param_opcode i.inst_opcode) (ctorCallFreeRules$state_inst_suffix n st) ==>
    EVERY (\i. ~is_param_opcode i.inst_opcode) (ctorCallFreeRules$state_inst_suffix n (SND (rest st)))` by
    (simp[Abbr `rest`, is_param_opcode_iff] >>
     rpt (FIRST [ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_bind_suffix >> conj_tac,
       ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_ignore_bind_suffix >> conj_tac,
       CHANGED_TAC (simp ([ctorCallFreeRulesTheory.every_state_insts_get_suffix,
         ctorCallFreeRulesTheory.every_state_insts_return_suffix,
         SRULE [is_param_opcode_iff] loweringParamPrefixTheory.compile_stmts_no_param_suffix] @
         map (SRULE [is_param_opcode_iff, DISJ_IMP_THM, FORALL_AND_THM] o Q.INST [`P` |-> `\opc. ~is_param_opcode opc`])
           [ctorCallFreeRulesTheory.opcode_every_emit_inst_suffix, loweringFunctionOpcodesTheory.outcomes_free_nonreentrant])),
       IF_CASES_TAC, CASE_TAC, gen_tac])) >>
  `no_param_insts (loweringShapeDefs$added_insts front final)` by
    (first_x_assum (qspecl_then [`LENGTH (state_insts front)`, `front`] mp_tac) >>
     simp[ctorCallFreeRulesTheory.state_inst_suffix_def, loweringShapeDefsTheory.added_insts_def,
          no_param_insts_def]) >>
  drule loweringShapeDefsTheory.cs_extends_block_stream >> strip_tac >>
  rename1 `loweringShapeDefs$added_insts front final = extra ++ _` >>
  `FILTER (\i. i.inst_opcode = PARAM) extra = []` by
    (qpat_x_assum `no_param_insts _` mp_tac >>
     simp[no_param_insts_def, EVERY_APPEND, FILTER_EQ_NIL, EVERY_MEM, is_param_opcode_iff] >>
     metis_tac[]) >>
  qexistsl [`<|bb_label := front.cs_current_bb; bb_instructions := front.cs_current_insts ++ extra|>`, `tail`] >>
  simp[FILTER_APPEND_DISTRIB]
QED

Theorem o2_internal_segments_param_fresh[local]:
  compile_internal_fn_bodies packages start = ((),final) ==>
  ?segments. all_blocks final = all_blocks start ++ FLAT segments /\
    LIST_REL (\d bs. bs <> [] /\ (HD bs).bb_label = FST d /\
      EVERY (\bb. isPREFIX "@" bb.bb_label) (TL bs) /\
      ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
        (FILTER (\i. i.inst_opcode = PARAM) (HD bs).bb_instructions))))
      (internal_fn_descriptors packages) segments
Proof
  strip_tac >> drule bodyFullShadowInternalCodeTheory.compile_internal_fn_bodies_label_segments >>
  strip_tac >> qexists_tac `segments` >> simp[] >>
  rewrite_tac[bodyFullShadowInternalCodeTheory.internal_fn_descriptors_map, LIST_REL_MAP1] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[combinTheory.o_DEF, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  `REVERSE entry.cs_blocks = all_blocks before /\ entry.cs_current_insts = []` by
    gvs[compileEnvTheory.new_block_def, loweringShapeDefsTheory.all_blocks_def, LET_THM] >>
  drule_all o2_internal_entry_segment_fresh >> simp[] >> strip_tac >> gvs[]
QED

Theorem o2_raw_entry_param_nil[local]:
  no_param_insts (state_insts st) ==>
  fn_user_param_insts (mk_raw_function name (order_abi_encode_blocks (all_blocks st))) = []
Proof
  Cases_on `all_blocks st` >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def, mk_raw_function_def,
       NULL_EQ, loweringPackageInstsTheory.order_abi_encode_blocks_entry] >>
  simp[loweringShapeDefsTheory.state_insts_def, no_param_insts_def, FILTER_EQ_NIL,
       EVERY_MEM, is_param_opcode_iff] >> metis_tac[]
QED

Theorem o2_extract_context_param_fresh[local]:
  compile_internal_fn_bodies packages start = ((),final) /\
  no_param_insts (state_insts start) /\
  EVERY (\bb. ~loweringShapeDefs$internal_label_ok bb.bb_label) (all_blocks start) /\
  EVERY (\d. loweringShapeDefs$internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
  extract_context_with_internals name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) ==>
  EVERY (\f. ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts f)))) ctx.ctx_functions
Proof
  strip_tac >> drule o2_internal_segments_param_fresh >> strip_tac >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors packages))` by
    (drule bodyFullShadowInternalCodeTheory.extract_context_internal_names >>
     disch_tac >> fs[ctx_fn_names_def]) >>
  `EVERY (\d. ~isPREFIX "@" (FST d) /\
         ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
      (internal_fn_descriptors packages)` by
    (`!lbl. isPREFIX "@" lbl ==> ~loweringShapeDefs$internal_label_ok lbl` by
       (Cases >> simp[loweringShapeDefsTheory.internal_label_ok_def]) >>
     fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `LIST_REL (\d bs. bs <> [] /\ (HD bs).bb_label = FST d /\
       EVERY (\bb. isPREFIX "@" bb.bb_label) (TL bs))
     (internal_fn_descriptors packages) segments` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  drule_all (Q.SPECL [`internal_fn_descriptors packages`, `segments`, `all_blocks start`, `isPREFIX "@"`]
    internalBlockPackagingPropsTheory.package_internal_blocks_separated_segments) >> strip_tac >>
  qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
  simp[extract_context_with_internals_def, GSYM loweringShapeDefsTheory.all_blocks_def, mk_venom_context_def] >>
  strip_tac >> gvs[] >> simp[o2_raw_entry_param_nil, EVERY_MAP, loweringParamPrefixTheory.order_abi_encode_user_params] >>
  qpat_x_assum `LIST_REL (\d bs. _ /\ _ /\ _ /\ _) _ _` mp_tac >>
  simp[LIST_REL_EL_EQN, EVERY_EL, LENGTH_MAP2, EL_MAP2, EL_MAP, NULL_EQ,
       mk_internal_function_def, mk_raw_function_def, fn_user_param_insts_def,
       fn_entry_insts_def, entry_block_def] >> metis_tac[]
QED

(* The lowering emits each PARAM through emit_op, whose outputs are fresh. *)
Theorem lower_vyper_unit_user_param_outputs_distinct:
  !deploy mods exps rp runtime_bc unit.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (\fn. ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn))))
      unit.cu_context.ctx_functions
Proof
  Cases >> rpt gen_tac >> simp[lower_vyper_deploy_unit_mods_def, lower_vyper_runtime_unit_mods_def]
  >- (pairarg_tac >> simp[] >> rename1 `classify_functions_unit mods exps = (_,_,_,ctor,_)` >>
      Cases_on `ctor` >> simp[] >> pairarg_tac >> simp[AllCaseEqs()] >> strip_tac
      >- (qpat_x_assum `run_deploy_lowering F _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
          simp[run_deploy_lowering_def] >> pairarg_tac >>
          simp[AllCaseEqs(), extract_context_with_internals_def, GSYM loweringShapeDefsTheory.all_blocks_def,
            internal_fn_descriptors_def, package_internal_blocks_def] >> strip_tac >>
          gvs[install_immutable_reservation_def, mk_venom_context_def] >> qmatch_goalsub_rename_tac `all_blocks s` >>
          `no_param_insts (state_insts s)` by metis_tac[loweringParamPrefixTheory.deploy_entry_no_params, pairTheory.SND] >>
          simp[o2_raw_entry_param_nil]) >>
      drule bodyFullShadowInternalRunTheory.deploy_internal_run_labels >> strip_tac >>
      qmatch_asmsub_abbrev_tac `extract_context_with_internals "__deploy" packages final = _` >>
      `unit.cu_context.ctx_functions = raw.ctx_functions` by fs[install_immutable_reservation_def] >>
      simp[] >> irule o2_extract_context_param_fresh >> conj_tac
      >- fs[install_immutable_reservation_def, lowering_context_ok_def, ctx_fn_names_def] >>
      qexistsl [`data`, `final`, `"__deploy"`, `packages`, `start`] >>
      simp[Abbr `packages`, bodyFullShadowInternalRunTheory.unit_package_internal_labels] >>
      metis_tac[loweringParamPrefixTheory.deploy_entry_no_params, pairTheory.SND]) >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac
  >- (drule groupedInternalLabelsTheory.grouped_internal_run_labels >>
      simp[EVERY_MAP, groupedInternalLabelsTheory.package_external_group_unit_labels] >>
      strip_tac >> fs[lowering_context_ok_def] >>
      metis_tac[o2_extract_context_param_fresh, loweringParamPrefixTheory.grouped_entry_no_params, pairTheory.SND,
                bodyFullShadowInternalRunTheory.unit_package_internal_labels]) >>
  drule bodyFullShadowInternalRunTheory.runtime_internal_run_labels >> impl_tac
  >- simp[loweringShapePropsTheory.build_selectors_fn_labels, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
          package_external_fn_unit_def, compileVyperTheory.set_external_package_target_def,
          bodyFullShadowInternalRunTheory.unit_package_internal_labels] >>
  strip_tac >> fs[lowering_context_ok_def] >>
  metis_tac[o2_extract_context_param_fresh, loweringParamPrefixTheory.runtime_entry_no_params, pairTheory.SND,
            bodyFullShadowInternalRunTheory.unit_package_internal_labels]
QED

Theorem o2_scfg_entry_user_params[local]:
  !fn ps suffix. fn.fn_blocks <> [] /\
  (HD fn.fn_blocks).bb_instructions = ps ++ suffix /\ no_param_insts suffix ==>
  fn_user_param_insts fn = FILTER (\i. i.inst_opcode = PARAM) ps
Proof
  strip_tac >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def,
       NULL_EQ, FILTER_APPEND, APPEND_EQ_SELF, FILTER_EQ_NIL] >>
  fs[no_param_insts_def, EVERY_MEM, is_param_opcode_iff]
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
  rpt gen_tac >> strip_tac >>
  `wf_function fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    fs[o1_fn_shape_def] >>
  namedCases_on `fn.fn_blocks` ["", "bb rest"]
  >- fs[wf_function_def, fn_has_entry_def] >>
  `pseudos_prefix bb` by fs[fn_pseudos_prefix_def] >>
  qpat_x_assum `pseudos_prefix bb`
    (strip_assume_tac o REWRITE_RULE [venomWfPropsTheory.pseudos_prefix_split]) >>
  rename1 `bb.bb_instructions = ps ++ input_body` >>
  `no_phis bb` by fs[cfgTransformTheory.no_phis_def, first_block_no_phi_def] >>
  `EVERY (\i. is_param_opcode i.inst_opcode) ps` by
    (`EVERY (\i. i.inst_opcode <> PHI) ps` by
       (qpat_x_assum `no_phis bb` mp_tac >>
        qpat_assum `bb.bb_instructions = ps ++ input_body` (fn th =>
          simp[cfgTransformTheory.no_phis_def, th, EVERY_APPEND])) >>
     fs[EVERY_MEM] >> metis_tac[o1MakeSsaRowsTheory.is_pseudo_not_param]) >>
  `no_param_insts input_body` by
    (fs[no_param_insts_def, EVERY_MEM, fmpStepContractTheory.is_pseudo_param_or_phi] >>
     metis_tac[]) >>
  `fn_user_param_insts fn = FILTER (\i. i.inst_opcode = PARAM) ps` by
    (irule o2_scfg_entry_user_params >> simp[] >> qexists_tac `input_body` >> simp[]) >>
  `~MEM bb.bb_label (MAP (\b. b.bb_label) rest)` by
    fs[wf_function_def, fn_labels_def] >>
  drule (Q.INST [`entry` |-> `(bb:basic_block).bb_label`]
    (BETA_RULE simplifyCfgLiteralParamPrefixTheory.simplify_cfg_iter_literal_param_prefix)) >>
  disch_then (qspecl_then [`bb`, `LENGTH fn.fn_blocks`, `fn`] mp_tac) >>
  simp[GSYM simplifyCfgDefsTheory.simplify_cfg_fn_with_labels_def,
       GSYM simplifyCfgDefsTheory.simplify_cfg_fn_def] >>
  impl_tac
  >- (simp[] >> simp[EVERY_MEM] >> rpt strip_tac >>
      rename1 `MEM b rest` >>
      `b.bb_label <> bb.bb_label` by (fs[MEM_MAP] >> metis_tac[]) >>
      fs[EVERY_MEM]) >>
  qabbrev_tac `g = simplify_cfg_fn fn` >> strip_tac >>
  `g.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `MEM (HD g.fn_blocks) g.fn_blocks` by
    (Cases_on `g.fn_blocks` >> fs[]) >>
  `?suffix. (HD g.fn_blocks).bb_instructions = ps ++ suffix /\ no_param_insts suffix` by
    (qpat_x_assum `EVERY _ g.fn_blocks` mp_tac >>
     simp[EVERY_MEM] >>
     disch_then (qspec_then `HD g.fn_blocks` mp_tac) >> simp[]) >>
  `fn_user_param_insts g = FILTER (\i. i.inst_opcode = PARAM) ps` by
    (irule o2_scfg_entry_user_params >> simp[] >> qexists_tac `suffix` >> simp[]) >>
  fs[]
QED

Theorem o2_param_outputs_trace_distinct[local]:
  !ys. ALL_DISTINCT (FLAT (MAP outs xs)) /\ ALL_DISTINCT (MAP (key:'a -> num) ys) /\
    (!y. MEM y ys ==> ?x. MEM x xs /\ key y = key x /\ outs y = outs x) ==>
    ALL_DISTINCT (FLAT (MAP outs ys))
Proof
  Induct >> simp[ALL_DISTINCT_APPEND] >> rpt gen_tac >> strip_tac >>
  rpt conj_tac
  >- metis_tac[venomFnInstsProofsTheory.all_distinct_flat_map_member]
  >- (fs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      metis_tac[venomFnInstsProofsTheory.all_distinct_flat_map_unique]) >>
  first_x_assum irule >> metis_tac[]
QED

Theorem o2_scfg_param_origin[local]:
  MEM i (fn_insts (simplify_cfg_fn f)) /\ i.inst_opcode = PARAM ==>
  ?j. MEM j (fn_insts f) /\ j.inst_opcode = PARAM /\
      i.inst_id = j.inst_id /\ i.inst_outputs = j.inst_outputs
Proof
  `EVERY (\i. i.inst_opcode = PARAM ==>
     ?j. MEM j (fn_insts f) /\ j.inst_opcode = PARAM /\
         i.inst_id = j.inst_id /\ i.inst_outputs = j.inst_outputs)
     (fn_insts (FST (simplify_cfg_fn_with_labels f)))` suffices_by
    (simp[simplifyCfgDefsTheory.simplify_cfg_fn_def, EVERY_MEM] >> metis_tac[]) >>
  irule simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_every >>
  simp[cfgTransformTheory.subst_label_inst_def,
       cfgTransformPropsTheory.subst_block_labels_inst_shape,
       simplifyCfgShapeTheory.update_phi_bypass_opcode, EVERY_MEM] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `canon_jnz_inst i = i` by
        (irule simplifyCfgShapeTheory.canon_jnz_inst_not_jmp >> simp[]) >> metis_tac[])
  >- (rpt strip_tac >>
      `i.inst_opcode = PARAM` by
        (irule simplifyCfgShapeTheory.fix_phi_inst_opcode_source >> simp[] >> metis_tac[]) >>
      simp[simplifyCfgDefsTheory.fix_phi_inst_def] >> metis_tac[])
  >- metis_tac[] >>
  simp[simplifyCfgDefsTheory.update_phi_bypass_def] >> metis_tac[]
QED

Theorem o2_param_layout_user_insts[local]:
  param_layout_ok f ==> fn_user_param_insts f =
    FILTER (\i. i.inst_opcode = PARAM) (fn_insts f)
Proof
  Cases_on `f.fn_blocks` >>
  simp[paramLayoutTheory.param_layout_ok_def, fn_user_param_insts_def,
       fn_entry_insts_def, entry_block_def, fn_insts_def, fn_insts_blocks_def,
       FILTER_APPEND_DISTRIB, FILTER_EQ_NIL, fn_insts_blocks_MEM,
       no_param_insts_def, EVERY_MEM, is_param_opcode_iff] >> metis_tac[]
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
  rpt gen_tac >> strip_tac >>
  drule lower_vyper_unit_user_param_outputs_distinct >> strip_tac >>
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
  asm_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >>
  `MEM (simplify_cfg_fn f) u1.cu_context.ctx_functions` by
    (simp[MEM_MAP] >> qexists_tac `f` >> simp[]) >>
  `param_layout_ok (simplify_cfg_fn f)` by
    (qpat_assum `EVERY param_layout_ok u1.cu_context.ctx_functions`
       (irule o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `param_layout_ok f` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts f)))` by fs[EVERY_MEM] >>
  irule o2_param_outputs_trace_distinct >>
  qexistsl [`\i:instruction. i.inst_id`, `fn_user_param_insts f`] >> simp[] >>
  simp[o2_param_layout_user_insts, MEM_FILTER] >> conj_tac
  >- metis_tac[o2_scfg_param_origin] >>
  irule dftCorrectnessTheory.all_distinct_map_filter >>
  irule fn_inst_ids_distinct_all_distinct >>
  `wf_function (simplify_cfg_fn f)` by
    (irule lowerDloadPtrRawReachableTheory.o1_ctx_shape_function_wf >>
     qexists_tac `u1.cu_context` >> simp[]) >>
  fs[wf_function_def]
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

Theorem o2_pv_closure_total:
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

Theorem o2_write_step_lookup:
  alist$ALOOKUP (write_params_step C L) nm =
    OPTION_MAP (\f. write_reach_params (ctx_ptr_param_list C f.fn_name)
      (\n. case alist$ALOOKUP L n of NONE => [] | SOME ws => ws) f)
      (lookup_function nm C.ctx_functions)
Proof
  simp[functionInlinerPtrCheckTheory.write_params_step_def, lookup_function_def] >>
  qspec_tac (`C.ctx_functions`, `fns`) >>
  Induct >> simp[alistTheory.ALOOKUP_def, FIND_thm] >> rw[]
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
    ^lowered_run_facts /\ ^lowered_in_section
Proof
  cheat
QED

(* ===== Position 1: SimplifyCFG ===== *)

(* Position 1 runs on the lowered unit, which is O1-shaped (o1_source_unit_ok,
   lowered_source_unit_ok below), so the landed O1 pre-walk contract
   o1_contract_simplify_cfg_pre_walk carries o1_src_inv there (scfg_chain).
   The ShapeO2 carry is the table lowering member's owed row, written then as
   that contract's in-place generalization. *)
Theorem o2_simplify_cfg_guard_parts:
  !rp u sp u' sp'.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u sp =
      SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\ ^(guard_parts ``u.cu_context``) ==>
    ^(guard_parts ``u'.cu_context``)
Proof
  cheat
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

(* ----- Marks equal: every analysis the pair computes is its input's ----- *)
fun contrib_at fns defs i = Term.beta_conv (mk_comb (rma_contrib fns defs, i))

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

Theorem dret_entry_expand_no_params[local]:
  expand_dret_pairs s cursor pairs =
    SOME (DretPairExpansion emitted dsts final_cursor s') ==>
  EVERY (\i. ~is_param_opcode i.inst_opcode) emitted
Proof
  map_every qid_spec_tac
    [`emitted`,`dsts`,`final_cursor`,`s'`,`pairs`,`cursor`,`s`] >>
  recInduct dretDesugarDefsTheory.expand_dret_pairs_ind >> rpt strip_tac >>
  gvs[dretDesugarDefsTheory.expand_dret_pairs_def, AllCaseEqs(),
      mk_inst_def, is_param_opcode_def]
QED

Theorem dret_entry_replace_no_params[local]:
  replace_dret_inst s cursor inst = SOME (out,s') ==>
  EVERY (\i. ~is_param_opcode i.inst_opcode) out
Proof
  simp[dretDesugarDefsTheory.replace_dret_inst_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[mk_inst_def, is_param_opcode_def] >>
  drule_then ACCEPT_TAC dret_entry_expand_no_params
QED

Theorem dret_entry_insts_no_params[local]:
  dret_desugar_insts s cursor insts = SOME (out,s') /\
  EVERY (\i. ~is_param_opcode i.inst_opcode) insts ==>
  EVERY (\i. ~is_param_opcode i.inst_opcode) out
Proof
  map_every qid_spec_tac [`s'`,`out`,`cursor`,`s`] >>
  Induct_on `insts` >> rpt strip_tac >>
  gvs[dretDesugarDefsTheory.dret_desugar_insts_def, AllCaseEqs()] >>
  metis_tac[dret_entry_replace_no_params]
QED

Theorem dret_entry_blocks_no_params[local]:
  dret_desugar_blocks s cursor bbs = SOME (out,s') /\
  EVERY (\bb. EVERY (\i. ~is_param_opcode i.inst_opcode) bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY (\i. ~is_param_opcode i.inst_opcode) bb.bb_instructions) out
Proof
  map_every qid_spec_tac [`s'`,`out`,`cursor`,`s`] >>
  Induct_on `bbs` >> rpt strip_tac >>
  gvs[dretDesugarDefsTheory.dret_desugar_blocks_def, AllCaseEqs()] >>
  metis_tac[dret_entry_insts_no_params]
QED

(* DRET emits only MCOPY, ADD, AND, SETFMP, RETFMP and GETFMP; the landed
   dret_desugar_function_opcode_absence names four other opcodes. *)
Theorem dret_desugar_function_entry_no_params:
  !target s f g t.
    dret_desugar_function target s f = SOME (g,t) /\ entry_fn_no_params f ==>
    entry_fn_no_params g
Proof
  Cases_on `no_dret f` >>
  rpt strip_tac >> gvs[dretDesugarDefsTheory.dret_desugar_function_def, AllCaseEqs()] >>
  gs[entry_fn_no_params_def, fn_insts_def, ctxLookupAgreeHelpersTheory.fn_insts_EVERY_block] >>
  drule dret_entry_blocks_no_params >> simp[] >> strip_tac >>
  `!new insts. EVERY (\i. ~is_param_opcode i.inst_opcode) insts ==>
      insert_after_last_param new insts = new::insts` by
    (gen_tac >> Cases >> simp[dretDesugarDefsTheory.insert_after_last_param_def] >>
     strip_tac >> IF_CASES_TAC >> fs[EVERY_MEM, EXISTS_MEM] >> res_tac) >>
  simp[mk_inst_def, is_param_opcode_def]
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

(* ===== Stage inputs ===== *)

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

(* ===== The fold ===== *)

val universal_windows = ``
  \fn. !opening a mids closing r. extend_decode_window_ok fn opening a mids closing r
``;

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
