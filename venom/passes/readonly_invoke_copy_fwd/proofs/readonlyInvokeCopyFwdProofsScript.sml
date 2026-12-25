(*
 * Readonly Invoke Arg Copy Forwarding — Proofs
 *
 * Proves the fold form of the block pass and function-name preservation.
 * In ricf_witness_ctx, readonly_mem_analyze infers a readonly parameter
 * and the pass forwards a pre-invoke staging MCOPY.
 *)

Theory readonlyInvokeCopyFwdProofs
Ancestors
  invokeCopyFwdTransport
  basePtrDefs basePtrConvergenceOrbit cfgAnalysis
  readonlyInvokeCopyFwdProtectionProducers
  readonlyInvokeCopyFwdHistoryCopyAbort readonlyInvokeCopyFwdHistoryInheritedAccess
  readonlyInvokeCopyFwdHistorySuspension readonlyInvokeCopyFwdOpaqueStep
  readonlyInvokeCopyFwdOperationalEntry readonlyInvokeCopyFwdOrdinaryPremises
  readonlyInvokeCopyFwdSteps
  readonlyInvokeCopyFwdStepsErrors readonlyInvokeCopyFwdStepsHash
  readonlyInvokeCopyFwdStepsMemoryAll readonlyInvokeCopyFwdStepsSelfdestruct
  readonlyInvokeCopyFwdStepsValues
  readonlyInvokeCopyFwdPlan readonlyInvokeCopyFwdDefs internalReturnCopyFwdDefs invokeCopyFwdCommonDefs
  copyForwardingBlockDefs
  readonlyMemoryArgsProps readonlyMemoryArgsDefs callLayoutDefs dfgDefs
  memLocDefs o1PassContract ptrDiscipline unitTransformDefs copyFwdEquiv
  passSharedDefs venomWf venomInst venomInstProps venomExecSemantics
  venomState stateEquiv While list rich_list finite_map pred_set arithmetic
  pair option words ptrSafeRun ptrOkCheck memSafeRun unitMemInv
  taintAgree contextCodegenRel contextCodegenRelProps calleeTransport
  pointerConfinedDefs rawReachableFmp ctxLookupAgree ctxLookupAgreeHelpers

(* Structural transformation facts are exported by readonlyInvokeCopyFwdPlan. *)

(* ==========================================================================
   3. Concrete Non-Vacuity Witness (ricf_witness_ctx)
   ========================================================================== *)

Definition ricf_witness_callee_def:
  ricf_witness_callee : ir_function =
    mk_raw_function "callee" [
      <| bb_label := "callee";
         bb_instructions := [
           mk_inst 10 PARAM [Lit 0w] ["%arg"];
           mk_inst 11 RETPC_PARAM [Lit 1w] ["%retpc"];
           mk_inst 12 MLOAD [Var "%arg"] ["%val"];
           mk_inst 13 RET [Var "%val"; Var "%retpc"] []
         ] |>
    ]
End

Definition ricf_witness_main_def:
  ricf_witness_main : ir_function =
    mk_raw_function "main" [
      <| bb_label := "main";
         bb_instructions := [
           mk_inst 1 ALLOCA [Lit 32w] ["%src"];
           mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
           mk_inst 3 MSTORE [Var "%src"; Lit 99w] [];
           mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [];
           mk_inst 5 INVOKE [Label "callee"; Var "%dst"] ["%res"];
           mk_inst 6 SSTORE [Lit 0w; Var "%res"] [];
           mk_inst 7 STOP [] []
         ] |>
    ]
End

Definition ricf_witness_ctx_def:
  ricf_witness_ctx : venom_context =
    <| ctx_functions := [ricf_witness_callee; ricf_witness_main];
       ctx_entry := SOME "main";
       ctx_global_reserved := [] |>
End

Theorem ricf_witness_main_blocks[simp]:
  ricf_witness_main.fn_blocks = [
    <| bb_label := "main";
       bb_instructions := [
         mk_inst 1 ALLOCA [Lit 32w] ["%src"];
         mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
         mk_inst 3 MSTORE [Var "%src"; Lit 99w] [];
         mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [];
         mk_inst 5 INVOKE [Label "callee"; Var "%dst"] ["%res"];
         mk_inst 6 SSTORE [Lit 0w; Var "%res"] [];
         mk_inst 7 STOP [] []
       ] |>
  ]
Proof
  simp[ricf_witness_main_def, mk_raw_function_def]
QED

Triviality ricf_witness_multi_defined[simp]:
  icf_multi_defined_vars ricf_witness_main = {} /\
  icf_multi_defined_vars ricf_witness_callee = {}
Proof
  conj_tac >> irule icf_multi_defined_vars_ssa >> EVAL_TAC
QED

Theorem ricf_witness_main_aliases[simp]:
  icf_assign_root {}
    (dfg_build_function ricf_witness_main) {} "%dst" = SOME "%dst" /\
  icf_assign_root {}
    (dfg_build_function ricf_witness_main) {} "%src" = SOME "%src" /\
  dfg_get_def (dfg_build_function ricf_witness_main) "%dst" =
    SOME (mk_inst 2 ALLOCA [Lit 32w] ["%dst"]) /\
  dfg_get_def (dfg_build_function ricf_witness_main) "%src" =
    SOME (mk_inst 1 ALLOCA [Lit 32w] ["%src"]) /\
  icf_collect_aliases {}
    (dfg_build_function ricf_witness_main) "%dst" = SOME {"%dst"} /\
  icf_collect_aliases {}
    (dfg_build_function ricf_witness_main) "%src" = SOME {"%src"} /\
  icf_use_positions (dfg_build_function ricf_witness_main) "%src" =
    [(mk_inst 3 MSTORE [Var "%src"; Lit 99w] [], 0);
     (mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [], 1)] /\
  icf_use_positions (dfg_build_function ricf_witness_main) "%dst" =
    [(mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [], 0);
     (mk_inst 5 INVOKE [Label "callee"; Var "%dst"] ["%res"], 1)] /\
  icf_is_readonly_op (FEMPTY |+ ("callee", [T]) |+ ("main", []))
    (mk_inst 5 INVOKE [Label "callee"; Var "%dst"] ["%res"]) 1 = T
Proof
  rpt conj_tac
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC
  >- (irule icf_collect_aliases_no_assign >> EVAL_TAC)
  >- (irule icf_collect_aliases_no_assign >> EVAL_TAC)
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC
QED

Theorem ricf_witness_rma:
  readonly_mem_analyze ricf_witness_ctx =
    FEMPTY |+ ("callee", [T]) |+ ("main", [])
Proof
  simp[readonly_mem_analyze_def, rma_analyze_def, icf_fn_meta_of_def,
       icf_fn_meta_of_fn_def, callLayoutDefsTheory.fn_user_param_insts_def,
       callLayoutDefsTheory.fn_entry_insts_def,
       default_internal_call_abi_def, ricf_witness_ctx_def,
       ricf_witness_callee_def, ricf_witness_main_def, mk_raw_function_def,
       mk_inst_def, entry_block_def,
       collect_param_info_def, has_ret_instruction_def, build_param_index_def,
       rma_init_state_def, FLOOKUP_UPDATE] >>
  qmatch_goalsub_abbrev_tac `fn_var_defs callee_fn` >>
  qabbrev_tac `callee_defs = fn_var_defs callee_fn` >>
  qunabbrev_tac `callee_fn` >>
  qmatch_goalsub_abbrev_tac `fn_var_defs main_fn` >>
  qabbrev_tac `main_defs = fn_var_defs main_fn` >>
  qunabbrev_tac `main_fn` >>
  ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >>
  simp[rma_fixpoint_step_def, FLOOKUP_UPDATE] >>
  simp[rma_analyze_fn_def] >>
  simp[mem_write_ops_def] >>
  simp[FLOOKUP_UPDATE] >>
  ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >>
  simp[]
QED

Definition ricf_witness_bb1_def:
  ricf_witness_bb1 : basic_block =
    <| bb_label := "main";
       bb_instructions := [
         mk_inst 1 ALLOCA [Lit 32w] ["%src"];
         mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
         mk_inst 3 MSTORE [Var "%src"; Lit 99w] [];
         mk_nop_inst (mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] []);
         mk_inst 5 INVOKE [Label "callee"; Var "%src"] ["%res"];
         mk_inst 6 SSTORE [Lit 0w; Var "%res"] [];
         mk_inst 7 STOP [] []
       ] |>
End

Theorem ricf_witness_bp[local]:
  bp_analyze (cfg_analyze ricf_witness_main) ricf_witness_main =
    FEMPTY |+ ("%src", [Ptr (Allocation 1) (SOME 0)])
           |+ ("%dst", [Ptr (Allocation 2) (SOME 0)])
Proof
  irule bp_analyze_eq_first_fixed_pass >>
  `(cfg_analyze ricf_witness_main).cfg_dfs_pre = ["main"]` by EVAL_TAC >>
  simp[] >> conj_tac >> EVAL_TAC >> simp[FUPDATE_EQ, FUPDATE_COMMUTES]
QED

Theorem ricf_witness_try_forward_3[simp]:
  ricf_try_forward
    (icf_pin_block ricf_witness_ctx.ctx_functions)
    (icf_build_ctx (icf_fn_meta_of ricf_witness_ctx)
       ricf_witness_ctx.ctx_functions
       (FEMPTY |+ ("callee", [T]) |+ ("main", []))
       ricf_witness_main)
    ricf_witness_main
    <| bb_label := "main";
       bb_instructions := [
         mk_inst 1 ALLOCA [Lit 32w] ["%src"];
         mk_inst 2 ALLOCA [Lit 32w] ["%dst"];
         mk_inst 3 MSTORE [Var "%src"; Lit 99w] [];
         mk_inst 4 MCOPY [Var "%dst"; Var "%src"; Lit 32w] [];
         mk_inst 5 INVOKE [Label "callee"; Var "%dst"] ["%res"];
         mk_inst 6 SSTORE [Lit 0w; Var "%res"] [];
         mk_inst 7 STOP [] []
       ] |>
    3 =
  SOME (SOME (SOME "%src",
        [(mk_inst 5 INVOKE [Label "callee"; Var "%dst"] ["%res"], 1)]))
Proof
  simp[ricf_try_forward_def, icf_build_ctx_def, ricf_witness_bp,
       icf_is_assign_output_use_def, findi_def, INDEX_FIND_def,
       icf_has_src_clobber_adjacent, icf_assign_root_op_def,
       ricf_has_mutable_sibling_def, ricf_dynamic_source_def] >>
  EVAL_TAC
QED

Theorem ricf_witness_wf:
  o1_ctx_shape ricf_witness_ctx /\
  EVERY wf_ssa ricf_witness_ctx.ctx_functions /\
  EVERY ricf_full_alloca_copies ricf_witness_ctx.ctx_functions /\
  EVERY ricf_no_derived_mutable_sibling ricf_witness_ctx.ctx_functions
Proof
  rpt conj_tac
  >- (simp[o1_ctx_shape_def] >> rpt conj_tac
      >- EVAL_TAC
      >- EVAL_TAC
      >- (simp[ricf_witness_ctx_def] >> conj_tac
          >- (irule single_block_o1_fn_shape >>
              simp[ricf_witness_callee_def, mk_raw_function_def] >> EVAL_TAC)
          >- (irule single_block_o1_fn_shape >>
              simp[ricf_witness_main_def, mk_raw_function_def] >> EVAL_TAC)))
  >- (simp[ricf_witness_ctx_def] >> conj_tac
      >- (irule single_block_wf_ssa >>
          simp[ricf_witness_callee_def, mk_raw_function_def] >> EVAL_TAC)
      >- (irule single_block_wf_ssa >>
          simp[ricf_witness_main_def, mk_raw_function_def] >> EVAL_TAC))
  >- (simp[ricf_witness_ctx_def, ricf_full_alloca_copies_def] >>
      conj_tac
      >- (rw[ricf_witness_callee_def, mk_raw_function_def, mk_inst_def] >> gvs[])
      >- (rw[mk_inst_def] >>
          gvs[icf_assign_root_op_def, icf_matches_alloca_size_def, mk_inst_def]))
  >- (simp[ricf_witness_ctx_def, ricf_no_derived_mutable_sibling_def] >>
      conj_tac
      >- (rw[ricf_witness_callee_def, mk_raw_function_def, mk_inst_def] >> gvs[])
      >- (rw[mk_inst_def] >> gvs[]))
QED

Theorem ricf_block_step_non_mcopy[simp]:
  i < LENGTH cur_bb.bb_instructions /\
  (EL i cur_bb.bb_instructions).inst_opcode <> MCOPY ==>
  ricf_block_step rule ctx fn pre post (changed, cur_bb) i = SOME (changed, cur_bb)
Proof
  rw[ricf_block_step_def]
QED

Theorem ricf_block_step_mcopy[simp]:
  i < LENGTH cur_bb.bb_instructions /\
  (EL i cur_bb.bb_instructions).inst_opcode = MCOPY ==>
  ricf_block_step rule ctx fn pre post (changed, cur_bb) i =
    case ricf_try_forward rule ctx
           (fn with fn_blocks := pre ++ [cur_bb] ++ post) cur_bb i of
      NONE => NONE
    | SOME NONE => SOME (changed, cur_bb)
    | SOME (SOME (src_var_opt, rewrite_sites)) =>
        SOME (T, cur_bb with bb_instructions :=
          ricf_apply_forward cur_bb.bb_instructions i
            (case src_var_opt of
               SOME sv => Var sv
             | NONE => EL 1 (EL i cur_bb.bb_instructions).inst_operands)
            rewrite_sites)
Proof
  rw[ricf_block_step_def]
QED

Theorem ricf_witness_step_1[simp]:
  ricf_function_step
    (icf_pin_block ricf_witness_ctx.ctx_functions)
    (icf_build_ctx (icf_fn_meta_of ricf_witness_ctx)
       ricf_witness_ctx.ctx_functions
       (FEMPTY |+ ("callee", [T]) |+ ("main", []))
       ricf_witness_main)
    ricf_witness_main =
  SOME (T, (icf_build_ctx (icf_fn_meta_of ricf_witness_ctx)
         ricf_witness_ctx.ctx_functions
         (FEMPTY |+ ("callee", [T]) |+ ("main", [])) ricf_witness_main)
        with icf_dfg := dfg_build_function
          (ricf_witness_main with fn_blocks := [ricf_witness_bb1]),
   ricf_witness_main with fn_blocks := [ricf_witness_bb1])
Proof
  `COUNT_LIST 1 = [0]` by EVAL_TAC >>
  `COUNT_LIST 7 = [0; 1; 2; 3; 4; 5; 6]` by EVAL_TAC >>
  simp[ricf_function_step_def, pairTheory.UNCURRY, LET_THM] >>
  qmatch_goalsub_abbrev_tac
    `ricf_pass_block rule ctx0 ricf_witness_main [] [] old_bb` >>
  qabbrev_tac `ctx1 = ctx0 with icf_dfg := dfg_build_function
    (ricf_witness_main with fn_blocks := [ricf_witness_bb1])` >>
  `ricf_pass_block rule ctx0 ricf_witness_main [] [] old_bb =
     SOME (T,ctx1,ricf_witness_bb1)`
    suffices_by (simp[] >> simp[Abbr `ctx1`, Abbr `ctx0`]) >>
  simp[Once ricf_pass_block_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL fold_block (SOME (F,ctx0,old_bb)) _` >>
  `LENGTH old_bb.bb_instructions = 7` by simp[Abbr `old_bb`] >>
  `fold_block (SOME (F,ctx0,old_bb)) 0 = SOME (F,ctx0,old_bb) /\
   fold_block (SOME (F,ctx0,old_bb)) 1 = SOME (F,ctx0,old_bb) /\
   fold_block (SOME (F,ctx0,old_bb)) 2 = SOME (F,ctx0,old_bb)` by
    simp[Abbr `fold_block`, Abbr `old_bb`] >>
  `ricf_witness_main with fn_blocks := [old_bb] = ricf_witness_main` by
    simp[Abbr `old_bb`, ricf_witness_main_def, mk_raw_function_def] >>
  `fold_block (SOME (F,ctx0,old_bb)) 3 = SOME (T,ctx1,ricf_witness_bb1)` by
    (simp[Abbr `fold_block`, Abbr `rule`, Abbr `ctx0`] >>
     simp[Abbr `old_bb`, Abbr `ctx1`, ricf_apply_forward_def,
          ricf_witness_bb1_def, mk_inst_def, mk_nop_inst_def]) >>
  `fold_block (SOME (T,ctx1,ricf_witness_bb1)) 4 = SOME (T,ctx1,ricf_witness_bb1) /\
   fold_block (SOME (T,ctx1,ricf_witness_bb1)) 5 = SOME (T,ctx1,ricf_witness_bb1) /\
   fold_block (SOME (T,ctx1,ricf_witness_bb1)) 6 = SOME (T,ctx1,ricf_witness_bb1)` by
    simp[Abbr `fold_block`, ricf_witness_bb1_def] >>
  simp[]
QED

Theorem ricf_witness_step_2[simp]:
  ricf_function_step rule ctx
    (ricf_witness_main with fn_blocks := [ricf_witness_bb1]) =
  SOME (F, ctx, ricf_witness_main with fn_blocks := [ricf_witness_bb1])
Proof
  EVAL_TAC
QED

Theorem ricf_witness_forwards:
  FLOOKUP (readonly_mem_analyze ricf_witness_ctx) "callee" = SOME [T] /\
  (?fn'.
    ricf_transform_function
      (icf_pin_block ricf_witness_ctx.ctx_functions)
      (icf_fn_meta_of ricf_witness_ctx)
      ricf_witness_ctx.ctx_functions
      (readonly_mem_analyze ricf_witness_ctx)
      ricf_witness_main = SOME fn' /\
    fn' <> ricf_witness_main /\
    EVERY (\bb. EVERY (\i. i.inst_opcode <> MCOPY) bb.bb_instructions)
      fn'.fn_blocks)
Proof
  simp[ricf_witness_rma, FLOOKUP_UPDATE] >>
  simp[ricf_transform_function_def] >>
  ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >>
  simp[] >>
  ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >>
  simp[] >>
  ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >>
  simp[ricf_witness_bb1_def, clear_nops_function_def, clear_nops_block_def,
       mk_nop_inst_def] >>
  simp[ricf_witness_main_def, mk_raw_function_def, mk_inst_def]
QED

Theorem ricf_witness_no_dalloca[local]:
  ~ctx_has_dalloca ricf_witness_ctx
Proof
  EVAL_TAC
QED

Theorem ricf_witness_source_checks[local]:
  EVERY ricf_src_alloca ricf_witness_ctx.ctx_functions /\
  EVERY ricf_param_order_ok ricf_witness_ctx.ctx_functions
Proof
  conj_tac
  >- (simp[ricf_witness_ctx_def, ricf_src_alloca_def] >> conj_tac
      >- (rw[ricf_witness_callee_def, mk_raw_function_def, mk_inst_def] >> gvs[] >>
          `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
      rw[mk_inst_def] >> gvs[] >>
      `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6`
        by decide_tac >> gvs[] >>
      simp[icf_is_alloca_def, mk_inst_def] >> conj_tac
      >- (rw[ricf_witness_main_def, mk_raw_function_def, fn_insts_def,
              fn_insts_blocks_def, mk_inst_def, is_pointer_preserving_op_def] >>
          gvs[is_pointer_preserving_op_def]) >>
      rpt strip_tac >>
      `j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
      gvs[mem_write_ops_def, mk_inst_def]) >>
  EVAL_TAC >> simp[RIGHT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem ricf_witness_ptr_static[local]:
  EVERY (fn_ptr_ok (\nm. if nm = "callee" then {0} else {}))
    ricf_witness_ctx.ctx_functions /\
  EVERY (\f. fn_ptr_ok (\nm. if nm = "callee" then {0} else {})
    (reachable_fn f)) ricf_witness_ctx.ctx_functions /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) ricf_witness_ctx.ctx_functions
Proof
  `reachable_fn ricf_witness_callee = fn_reachable_blocks ricf_witness_callee` by
    (sym_tac >> irule fn_reachable_blocks_reachable_fn >> EVAL_TAC) >>
  `reachable_fn ricf_witness_main = fn_reachable_blocks ricf_witness_main` by
    (sym_tac >> irule fn_reachable_blocks_reachable_fn >> EVAL_TAC) >>
  ` (\nm:string. if nm = "callee" then {0:num} else {}) =
    (\nm. set (if nm = "callee" then [0] else []))` by
    (simp[FUN_EQ_THM] >> gen_tac >> IF_CASES_TAC >> simp[]) >>
  pop_assum SUBST1_TAC >>
  simp[ricf_witness_ctx_def] >> rpt conj_tac
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- (match_mp_tac (BETA_RULE (Q.SPEC `\nm. if nm = "callee" then [0] else []` fn_ptr_ok_check_sound)) >> EVAL_TAC >> simp[])
  >- EVAL_TAC
  >- EVAL_TAC
QED

Theorem ricf_witness_callee_mem_safe[local]:
  !fuel s.
    s.vs_current_bb = "callee" /\ s.vs_params = [32w] /\
    64 <= s.vs_alloca_next ==>
    mem_safe_blocks (SUC fuel) ricf_witness_ctx ricf_witness_callee s
Proof
  rpt gen_tac >> strip_tac >>
  simp[Once mem_safe_blocks_def, ricf_witness_callee_def,
    mk_raw_function_def, lookup_block_def, FIND_thm,
    eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once mem_safe_block_def, Once run_block_non_phis_def,
    get_instruction_def, mem_safe_step_def, inst_mem_below_frontier_def,
    inst_dload_in_section_def, source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, update_var_def,
    is_terminator_def] >>
  simp[Once mem_safe_block_def, Once run_block_non_phis_def,
    get_instruction_def, mem_safe_step_def, inst_mem_below_frontier_def,
    inst_dload_in_section_def, source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, update_var_def,
    is_terminator_def] >>
  simp[Once mem_safe_block_def, Once run_block_non_phis_def,
    get_instruction_def, mem_safe_step_def, inst_mem_below_frontier_def,
    inst_dload_in_section_def, source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, exec_read1_def,
    eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
    update_var_def, is_terminator_def] >>
  simp[Once mem_safe_block_def, Once run_block_non_phis_def,
    get_instruction_def, mem_safe_step_def, inst_mem_below_frontier_def,
    inst_dload_in_section_def, source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, eval_operands_def,
    eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def]
QED

Theorem ricf_witness_main_block_halts[local]:
  ?u. exec_block 2 ricf_witness_ctx (EL 0 ricf_witness_main.fn_blocks)
    (init_venom_state "main") = Halt u
Proof
  simp[ricf_witness_main_def, mk_raw_function_def,
    mk_inst_def, init_venom_state_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_alloca_def, eval_operand_def,
    update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_alloca_def, eval_operand_def,
    update_var_def, is_terminator_def, FLOOKUP_UPDATE] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_write2_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[mstore_def, write_memory_with_expansion_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, eval_operands_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[mcopy_def, write_memory_with_expansion_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    decode_invoke_def, lookup_function_def, ricf_witness_ctx_def,
    ricf_witness_callee_def, mk_raw_function_def, FIND_thm,
    eval_operands_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
    setup_callee_def] >>
  simp[Once run_blocks_def, lookup_block_def, FIND_thm,
    eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, update_var_def, is_terminator_def] >>
  qpat_abbrev_tac `value = mload _ _` >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, eval_operands_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[bind_outputs_def, adopt_return_fmp_def, merge_callee_state_def,
    update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_write2_def, eval_operand_def,
    eval_operands_def, lookup_var_def, FLOOKUP_UPDATE,
    empty_call_context_def, sstore_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, halt_state_def, is_terminator_def]
QED

Theorem ricf_witness_run_no_error[local]:
  !e. run_blocks 3 ricf_witness_ctx ricf_witness_main
    (init_venom_state "main") <> Error e
Proof
  qx_choose_then `u` strip_assume_tac ricf_witness_main_block_halts >>
  fs[Once run_blocks_def, ricf_witness_main_def, mk_raw_function_def,
    lookup_block_def, FIND_thm, eval_phis_def, phi_prefix_length_def,
    mk_inst_def, init_venom_state_def] >>
  qpat_x_assum `Halt u = _` (SUBST1_TAC o SYM) >> simp[]
QED

Theorem ricf_witness_mem_safe_three[local]:
  mem_safe_blocks 3 ricf_witness_ctx ricf_witness_main
    (init_venom_state "main")
Proof
  qx_choose_then `u` strip_assume_tac ricf_witness_main_block_halts >>
  fs[ricf_witness_main_def, mk_raw_function_def, mk_inst_def,
    init_venom_state_def] >>
  simp[Once mem_safe_blocks_def, lookup_block_def, FIND_thm,
    eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  qpat_x_assum `Halt u = _` (SUBST1_TAC o SYM) >> simp[] >>
  simp[Once mem_safe_block_def, get_instruction_def, mem_safe_step_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
    eval_operand_def, update_var_def, is_terminator_def] >>
  simp[Once mem_safe_block_def, get_instruction_def, mem_safe_step_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, exec_alloca_def,
    eval_operand_def, update_var_def, is_terminator_def, FLOOKUP_UPDATE] >>
  simp[Once mem_safe_block_def, get_instruction_def, mem_safe_step_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def,
    step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
    eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[mstore_def, write_memory_with_expansion_def] >>
  simp[Once mem_safe_block_def, get_instruction_def, mem_safe_step_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.sized_source_write_range_def,
    step_inst_def, step_inst_base_opcode_eqs, eval_operands_def,
    eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[mcopy_def, write_memory_with_expansion_def] >>
  simp[Once mem_safe_block_def, mem_safe_step_def,
    get_instruction_def, inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, decode_invoke_def,
    lookup_function_def, ricf_witness_ctx_def, ricf_witness_callee_def,
    mk_raw_function_def, FIND_thm, eval_operands_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, setup_callee_def] >>
  conj_tac
  >- (disj2_tac >> irule (SRULE [ricf_witness_ctx_def, ricf_witness_callee_def,
        mk_raw_function_def] (Q.SPEC `1` ricf_witness_callee_mem_safe)) >> simp[]) >>
  simp[Once run_blocks_def, lookup_block_def, FIND_thm,
    eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, update_var_def, is_terminator_def] >>
  qpat_abbrev_tac `value = mload _ _` >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, eval_operands_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[bind_outputs_def, adopt_return_fmp_def, merge_callee_state_def,
    update_var_def, is_terminator_def] >>
  simp[Once mem_safe_block_def, get_instruction_def, mem_safe_step_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, exec_write2_def,
    eval_operands_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
    empty_call_context_def, sstore_def, is_terminator_def] >>
  simp[Once mem_safe_block_def, get_instruction_def, mem_safe_step_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    step_inst_def, step_inst_base_opcode_eqs, halt_state_def]
QED

val ricf_witness_ptr_clean =
  simp[ptr_inst_ok_def, access_ok_def, taint_ok_def, allocas_from_def,
    ctx_has_dalloca_def, fn_insts_def, fn_insts_blocks_def,
    source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def,
    codegenRelTheory.sized_source_write_range_def,
    mem_read_ops_def, mem_write_ops_def, eval_operand_def, lookup_var_def,
    FLOOKUP_UPDATE, op_prov_def, op_taint_def,
    RIGHT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM];

val ricf_witness_ghost_step =
  NTAC 2 (simp[Once ghost_step_def, step_inst_def, step_inst_base_opcode_eqs,
    update_var_def, is_terminator_def]) >>
  simp[step_taint_def];

Triviality ricf_witness_main_no_decode_stop:
  ~decode_stop G tn ricf_witness_main s
Proof
  irule decodeStopReachTheory.decode_stop_without_assert >>
  simp[ricf_witness_main_def, mk_raw_function_def, mk_inst_def]
QED

Triviality ricf_witness_callee_no_decode_stop:
  ~decode_stop G tn ricf_witness_callee s
Proof
  irule decodeStopReachTheory.decode_stop_without_assert >>
  simp[ricf_witness_callee_def, mk_raw_function_def, mk_inst_def]
QED

Theorem ricf_witness_ptr_safe_three[local]:
  ptr_safe_blocks F
    (<| d_stor := K (K UNIV); d_trans := K (K UNIV);
        d_imm := K UNIV; d_ret := K UNIV |>)
    0 3 ricf_witness_ctx ricf_witness_main [] FEMPTY entry_taint
    (init_venom_state "main")
Proof
  (let
    fun block_eq fn_term no_decode def fn_value =
      let
        val eq = Q.INST [`fn` |-> fn_term] (SPEC_ALL ptr_safe_block_def)
        val ordinary = PURE_REWRITE_RULE [no_decode, AND_CLAUSES, COND_CLAUSES] eq
      in
        [ordinary,
         SIMP_RULE (srw_ss()) [def, mk_raw_function_def, mk_inst_def] ordinary,
         PURE_REWRITE_RULE [fn_value] ordinary]
      end
  in
    markerLib.assume_named_tac "ordinary_blocks" (LIST_CONJ (map GEN_ALL
      (block_eq `ricf_witness_main` ricf_witness_main_no_decode_stop
         ricf_witness_main_def (EVAL ``ricf_witness_main``) @
       block_eq `ricf_witness_callee` ricf_witness_callee_no_decode_stop
         ricf_witness_callee_def (EVAL ``ricf_witness_callee``))))
  end) >>
  simp[Once ptr_safe_blocks_def, ricf_witness_main_def, mk_raw_function_def,
    lookup_block_def, FIND_thm, eval_phis_def, phi_prefix_length_def,
    mk_inst_def, init_venom_state_def] >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``run_blocks``, ``ghost_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  conj_tac
  >- (simp[Once ptr_safe_blocks_def, lookup_block_def, FIND_thm,
        eval_phis_def, phi_prefix_length_def] >>
      markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
      qpat_abbrev_tac `copied_memory : byte list = TAKE 32 _ ++ TAKE 32 _ ++ DROP 64 _` >>
      conj_tac
      >- (simp[Once ptr_safe_step_def] >> ricf_witness_ptr_clean) >>
      ricf_witness_ghost_step >>
      computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
        ``mload``, ``word_to_bytes``, ``read_memory``] >>
      ricf_witness_ptr_clean >>
      markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
      computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
        ``mload``, ``word_to_bytes``, ``read_memory``] >>
      ricf_witness_ptr_clean >>
      markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
      computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
        ``mload``, ``word_to_bytes``, ``read_memory``] >>
      ricf_witness_ptr_clean >>
      markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
      computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
        ``mload``, ``word_to_bytes``, ``read_memory``] >>
      simp[ptr_inst_ok_def, allocas_from_def, ctx_has_dalloca_def,
        fn_insts_def, fn_insts_blocks_def] >>
      simp[access_ok_def, source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def,
        codegenRelTheory.fixed_source_write_range_def,
        codegenRelTheory.sized_source_write_range_def,
        mem_read_ops_def, mem_write_ops_def] >>
      simp[taint_ok_def, eval_operand_def, lookup_var_def,
        FLOOKUP_UPDATE, op_prov_def, op_taint_def,
        RIGHT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM] >>
      ricf_witness_ptr_clean >> simp[EXTENSION] >>
      qx_gen_tac `j` >> Cases_on `j < 32` >> simp[] >>
      `j + 32 < 64` by decide_tac >> simp[]) >>
  simp[Once run_blocks_def, lookup_block_def, FIND_thm,
    eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, update_var_def, is_terminator_def] >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, update_var_def, is_terminator_def] >>
  qpat_abbrev_tac `value = mload _ _` >>
  simp[Once run_block_non_phis_def, get_instruction_def, step_inst_def,
    step_inst_base_opcode_eqs, eval_operands_def, eval_operand_def,
    lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  simp[bind_outputs_def, adopt_return_fmp_def, merge_callee_state_def,
    update_var_def, is_terminator_def] >>
  simp[Once ghost_blocks_def, lookup_block_def, FIND_thm,
    eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once ghost_block_def, get_instruction_def] >>
  ricf_witness_ghost_step >>
  computeLib.RESTR_EVAL_TAC [``ghost_block``, ``ptr_inst_ok``,
    ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  simp[Once ghost_block_def, get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ghost_block``, ``ptr_inst_ok``,
    ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  simp[Once ghost_block_def, get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ghost_block``, ``ptr_inst_ok``,
    ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  simp[Once ghost_block_def, get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >>
  markerLib.label_assum "ordinary_blocks" (ONCE_REWRITE_TAC o CONJUNCTS) >> simp[get_instruction_def] >>
  computeLib.RESTR_EVAL_TAC [``ptr_inst_ok``, ``ptr_safe_block``, ``ptr_safe_blocks``,
    ``mload``, ``word_to_bytes``, ``read_memory``] >>
  ricf_witness_ptr_clean >> simp[EXTENSION] >> decide_tac
QED

Theorem ricf_witness_frontier_package[local]:
  ?J.
    reachability_closed J ricf_witness_ctx /\
    fn_entry_inv J ricf_witness_ctx ricf_witness_main
      (init_venom_state "main") /\
    (!f inst s. J ricf_witness_ctx f inst s ==>
       s.vs_alloca_next <= 64)
Proof
  `!ir st. (adopt_return_fmp ir st).vs_alloca_next = st.vs_alloca_next` by
    (rpt gen_tac >> irule adopt_return_fmp_projection >> simp[]) >>
  qexists_tac `\c f i s.
    (f = ricf_witness_main /\
     s.vs_alloca_next <= 32 * MIN 2 s.vs_inst_idx) \/
    (f = ricf_witness_callee /\ s.vs_alloca_next <= 64)` >>
  simp[reachability_closed_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      gvs[active_inst_def, ricf_witness_main_def, ricf_witness_callee_def,
          mk_raw_function_def, MEM, mk_inst_def] >>
      `s.vs_inst_idx = 0 \/ s.vs_inst_idx = 1 \/
       s.vs_inst_idx = 2 \/ s.vs_inst_idx = 3 \/
       s.vs_inst_idx = 4 \/ s.vs_inst_idx = 5 \/ s.vs_inst_idx = 6`
        by decide_tac >>
      gvs[EL, MIN_DEF, is_terminator_def] >>
      gvs[step_inst_def, step_inst_base_opcode_eqs] >>
      gvs[exec_alloca_def, exec_read1_def, exec_write2_def,
          eval_operands_def, eval_operand_def] >>
      gvs[lookup_var_def, update_var_def, mstore_def, mcopy_def,
          write_memory_with_expansion_def, sstore_def, decode_invoke_def] >>
      gvs[AllCaseEqs()] >>
      drule bind_outputs_shared_fields >> strip_tac >>
      gvs[])
  >- (rpt gen_tac >> strip_tac >>
      gvs[active_inst_def, ricf_witness_main_def, ricf_witness_callee_def,
          mk_raw_function_def, MEM, mk_inst_def] >>
      `s.vs_inst_idx = 0 \/ s.vs_inst_idx = 1 \/
       s.vs_inst_idx = 2 \/ s.vs_inst_idx = 3 \/
       s.vs_inst_idx = 4 \/ s.vs_inst_idx = 5 \/ s.vs_inst_idx = 6`
        by decide_tac >>
      gvs[EL, is_terminator_def] >>
      gvs[step_inst_def, step_inst_base_opcode_eqs] >>
      gvs[eval_operands_def, eval_operand_def, lookup_var_def, halt_state_def] >>
      gvs[AllCaseEqs()])
  >- (rpt gen_tac >> strip_tac >>
      gvs[active_inst_def, ricf_witness_main_def, ricf_witness_callee_def,
          mk_raw_function_def, MEM, mk_inst_def] >>
      `s.vs_inst_idx = 0 \/ s.vs_inst_idx = 1 \/
       s.vs_inst_idx = 2 \/ s.vs_inst_idx = 3 \/
       s.vs_inst_idx = 4 \/ s.vs_inst_idx = 5 \/ s.vs_inst_idx = 6`
        by decide_tac >>
      gvs[EL, decode_invoke_def, lookup_function_def, FIND_thm,
          ricf_witness_ctx_def, ricf_witness_callee_def,
          ricf_witness_main_def, mk_raw_function_def,
          mk_inst_def, setup_callee_def] >>
      simp[fn_entry_inv_def, enters_block_def, lookup_block_def,
          FIND_thm, eval_phis_def, phi_prefix_length_def, mk_inst_def])
  >- (simp[fn_entry_inv_def, enters_block_def, lookup_block_def,
           ricf_witness_main_def, mk_raw_function_def, FIND_thm,
           eval_phis_def, phi_prefix_length_def, mk_inst_def,
           init_venom_state_def] >> rpt strip_tac >> gvs[])
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      `32 * MIN 2 s.vs_inst_idx <= 64` by
        (simp[MIN_DEF] >> rw[] >> decide_tac) >> decide_tac)
QED

(* The pass changes ricf_witness_ctx. D treats every storage, transient,
   immutable and return-data byte as dead, as o1_pipeline_correct
   instantiates it. *)
Theorem ricf_pass_correct_nonvacuity:
  ?D lo vs.
    o1_ctx_shape ricf_witness_ctx /\
    EVERY wf_ssa ricf_witness_ctx.ctx_functions /\
    EVERY ricf_full_alloca_copies ricf_witness_ctx.ctx_functions /\
    EVERY ricf_no_derived_mutable_sibling ricf_witness_ctx.ctx_functions /\
    EVERY ricf_src_alloca ricf_witness_ctx.ctx_functions /\
    EVERY ricf_param_order_ok ricf_witness_ctx.ctx_functions /\
    ptr_discipline F lo ricf_witness_ctx vs /\ mem_inv raw_mem_ok ricf_witness_ctx vs /\
    mem_inv (\ctx fn inst s. s.vs_alloca_next < 2 ** 254) ricf_witness_ctx vs /\
    vs.vs_allocas = FEMPTY /\
    ~vs.vs_halted /\ ~ctx_has_dalloca ricf_witness_ctx /\
    taint_within F D ricf_witness_ctx vs /\ dead_wf D /\
    (?C'. ricf_transform_ctx (icf_pin_block ricf_witness_ctx.ctx_functions)
      (icf_fn_meta_of ricf_witness_ctx)
      (readonly_mem_analyze ricf_witness_ctx) ricf_witness_ctx = SOME C' /\
      C' <> ricf_witness_ctx)
Proof
  `(init_venom_state "main" with
      <| vs_prev_bb := NONE; vs_current_bb := "main";
         vs_inst_idx := 0 |>) = init_venom_state "main" /\
   (init_venom_state "main").vs_alloca_next = 0 /\
   (init_venom_state "main").vs_allocas = FEMPTY /\
   ~(init_venom_state "main").vs_halted` by
    simp[init_venom_state_def] >>
  `!fuel. ptr_safe_blocks F
     (<| d_stor := K (K UNIV); d_trans := K (K UNIV);
         d_imm := K UNIV; d_ret := K UNIV |>)
     0 fuel ricf_witness_ctx ricf_witness_main [] FEMPTY entry_taint
     (init_venom_state "main")` by
    (irule ptr_safe_blocks_all_fuel >> qexists_tac `3` >>
     simp[ricf_witness_ptr_safe_three, ricf_witness_run_no_error]) >>
  `!fuel. mem_safe_blocks fuel ricf_witness_ctx ricf_witness_main
     (init_venom_state "main")` by
    (irule mem_safe_blocks_all_fuel >> qexists_tac `3` >>
     simp[ricf_witness_mem_safe_three, ricf_witness_run_no_error]) >>
  `ricf_witness_ctx.ctx_entry = SOME "main" /\
   lookup_function "main" ricf_witness_ctx.ctx_functions =
     SOME ricf_witness_main /\
   fn_entry_label ricf_witness_main = SOME "main"` by EVAL_TAC >>
  `ptr_discipline F 0 ricf_witness_ctx (init_venom_state "main") /\
   taint_within F
     (<| d_stor := K (K UNIV); d_trans := K (K UNIV);
         d_imm := K UNIV; d_ret := K UNIV |>)
     ricf_witness_ctx (init_venom_state "main")` by
    (match_mp_tac (Q.SPECL
       [`<| d_stor := K (K UNIV); d_trans := K (K UNIV);
            d_imm := K UNIV; d_ret := K UNIV |>`, `0`,
        `\nm. if nm = "callee" then {0} else {}`,
        `ricf_witness_ctx`, `init_venom_state "main"`,
        `"main"`, `ricf_witness_main`, `"main"`]
       ptr_safe_ptr_discipline) >>
     simp[ricf_witness_ptr_static]) >>
  `!fn inst s.
     raw_reachable (init_venom_state "main") ricf_witness_ctx fn inst s ==>
     dalloca_no_wrap inst s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    (`EVERY pre_fmp_syntax_ok ricf_witness_ctx.ctx_functions /\
      ~ctx_has_dalloca ricf_witness_ctx` by EVAL_TAC >>
     rpt gen_tac >> strip_tac >>
     drule raw_reachable_fmp_fixed >> simp[] >> strip_tac >>
     drule raw_reachable_initial_fmp >> strip_tac >>
     `inst.inst_opcode <> DALLOCA` by
       (`EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts fn)` by
          (gvs[ctx_has_dalloca_def, EVERY_MEM, EXISTS_MEM] >> metis_tac[]) >>
        imp_res_tac EVERY_active_inst >> gvs[]) >>
     simp[dalloca_no_wrap_def, init_venom_state_def]) >>
  qx_choose_then `J` strip_assume_tac ricf_witness_frontier_package >>
  `mem_inv (\ctx fn inst s. s.vs_alloca_next < 2 ** 254)
      ricf_witness_ctx (init_venom_state "main")` by
    (simp[mem_inv_def] >> qexists_tac `J` >>
     simp[codegen_reachability_package_def] >>
     rpt strip_tac >> irule LESS_EQ_LESS_TRANS >>
     qexists_tac `64` >> simp[] >>
     first_x_assum (qspecl_then [`fn`,`inst`,`s`] mp_tac) >> simp[]) >>
  `mem_inv raw_mem_ok ricf_witness_ctx (init_venom_state "main")` by
    (simp[raw_unit_memory_ok_mem_inv] >> conj_tac
     >- (match_mp_tac (Q.SPECL
           [`ricf_witness_ctx`, `init_venom_state "main"`, `"main"`,
            `ricf_witness_main`, `"main"`, `J`]
           mem_safe_raw_unit_memory_ok) >>
         simp[ricf_witness_ptr_static] >>
         `64 < dimword (:256)` by simp[dimword_def] >>
         metis_tac[LESS_EQ_LESS_TRANS]) >>
     first_assum ACCEPT_TAC) >>
  qexistsl_tac
    [`<| d_stor := K (K UNIV); d_trans := K (K UNIV);
         d_imm := K UNIV; d_ret := K UNIV |>`, `0`,
     `init_venom_state "main"`] >>
  simp[ricf_witness_wf, ricf_witness_source_checks,
       ricf_witness_no_dalloca, dead_wf_def] >>
  `!rule ctx. ricf_function_step rule ctx ricf_witness_callee =
       SOME (F, ctx, ricf_witness_callee)` by (rpt gen_tac >> EVAL_TAC) >>
  `!rule meta fns rma. ricf_transform_function rule meta fns rma
       ricf_witness_callee = SOME ricf_witness_callee` by
    (simp[ricf_transform_function_def] >>
     ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >> simp[] >>
     ONCE_REWRITE_TAC [WhileTheory.OWHILE_THM] >> simp[]) >>
  mp_tac ricf_witness_forwards >>
  simp[ricf_witness_ctx_def] >> rpt strip_tac >>
  qpat_x_assum `SOME fn' = ricf_transform_function _ _ _ _ _`
    (assume_tac o GSYM) >>
  simp[ricf_transform_ctx_def, ricf_witness_ctx_def, OPT_MMAP_def]
QED

Triviality icf_invoke_targets_member:
  MEM (SOME target) (icf_fn_invoke_targets fns func) ==> MEM target fns
Proof
  simp[icf_fn_invoke_targets_def, MEM_FLAT, MEM_MAP, MEM_FILTER,
       PULL_EXISTS, AllCaseEqs()] >>
  metis_tac[bp_find_some_mem]
QED

Theorem icf_transitive_alloca_sizes_loop_ends:
  ?r. OWHILE (\(stack, visited, sizes, ok). stack <> [])
        (\(stack, visited, sizes, ok).
           if MEM (LAST stack).fn_name visited
           then (FRONT stack, visited, sizes, ok)
           else (FRONT stack ++
                   MAP THE (FILTER IS_SOME
                     (icf_fn_invoke_targets fns (LAST stack))),
                 (LAST stack).fn_name :: visited,
                 sizes ++ icf_fn_alloca_sizes (LAST stack),
                 ok /\ EVERY IS_SOME (icf_fn_invoke_targets fns (LAST stack))))
        ([callee], [], [], T) = SOME r
Proof
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  qabbrev_tac `names = set (MAP (\f. f.fn_name) (callee::fns))` >>
  qabbrev_tac `rank = \(stack : ir_function list, visited : string list,
    sizes : num option list, ok : bool).
      (CARD (names DIFF set visited), LENGTH stack)` >>
  qabbrev_tac `in_scope = \(stack : ir_function list, visited : string list,
    sizes : num option list, ok : bool). EVERY (\f. f.fn_name IN names) stack` >>
  `!st. in_scope st ==> ?r. OWHILE guard advance st = SOME r` suffices_by
    (disch_then (qspec_then `start` mp_tac) >>
     simp[Abbr `start`, Abbr `in_scope`, Abbr `names`]) >>
  `WF (inv_image ($< LEX $<) rank)` by
    simp[relationTheory.WF_inv_image, WF_LEX, prim_recTheory.WF_LESS] >>
  pop_assum (ho_match_mp_tac o MATCH_MP relationTheory.WF_INDUCTION_THM) >>
  gen_tac >> strip_tac >> disch_tac >>
  ONCE_REWRITE_TAC[OWHILE_THM] >> Cases_on `guard st` >> simp[] >>
  first_x_assum (qspec_then `advance st` irule) >>
  PairCases_on `st` >> rename1 `guard (stack,visited,sizes,ok)` >>
  fs[Abbr `guard`, Abbr `advance`, Abbr `in_scope`, Abbr `rank`,
     LEX_DEF_THM] >>
  `EVERY (\f. f.fn_name IN names) (FRONT stack) /\ (LAST stack).fn_name IN names` by
    (fs[EVERY_MEM] >> metis_tac[MEM_FRONT_NOT_NIL, MEM_LAST_NOT_NIL]) >>
  IF_CASES_TAC
  >- (Cases_on `stack` >> fs[LEX_DEF_THM, LENGTH_FRONT]) >>
  `CARD (names DIFF ((LAST stack).fn_name INSERT set visited)) <
     CARD (names DIFF set visited)` by
    (irule CARD_PSUBSET >> simp[Abbr `names`, PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
     qexists_tac `(LAST stack).fn_name` >> fs[]) >>
  simp[LEX_DEF_THM] >>
  simp[EVERY_MEM, MEM_MAP, MEM_FILTER] >> rpt strip_tac >>
  Cases_on `y` >> fs[] >> drule icf_invoke_targets_member >>
  simp[Abbr `names`, MEM_MAP] >> metis_tac[]
QED
