(*
 * Canonical per-function pass dispatcher interface.
 *
 * This theory owns the closed heterogeneous result boundary and executable
 * effect contracts.  Schedule iteration and compilation-unit replacement are
 * deliberately outside this layer.
 *)

Theory venomPassDispatcher
Ancestors
  venomPassSchedule fcgDefs lowerDloadDefs irSupply
  makeSsaDefs singleUseExpansionDefs cfgNormDefs
  simplifyCfgDefs dftDefs dretDesugarDefs
  concretizeMemLocDefs fmpLowerDefs fmpRestoreErase
  affineFoldingDefs[qualified,ignore_grammar]
  algebraicOptDefs[qualified,ignore_grammar]
  assertCombinerDefs[qualified,ignore_grammar]
  assertElimDefs[qualified,ignore_grammar]
  assignElimDefs[qualified,ignore_grammar]
  branchOptDefs[qualified,ignore_grammar]
  copyForwardingBlockDefs[qualified,ignore_grammar]
  cseDefs[qualified,ignore_grammar]
  deadStoreElimRefDefs[qualified,ignore_grammar]
  fmpPruneDefs[qualified,ignore_grammar]
  internalReturnCopyFwdDefs[qualified,ignore_grammar]
  livenessDefs[qualified,ignore_grammar]
  literalsCodesizeDefs[qualified,ignore_grammar]
  loadElimDefs[qualified,ignore_grammar]
  mem2varDefs[qualified,ignore_grammar]
  mmTransformSupply[qualified,ignore_grammar]
  overflowElimDefs[qualified,ignore_grammar]
  phiTransform[qualified,ignore_grammar]
  readonlyInvokeCopyFwdDefs[qualified,ignore_grammar]
  readonlyMemoryArgsDefs[qualified,ignore_grammar]
  removeUnusedDefs[qualified,ignore_grammar]
  rtaDefs[qualified,ignore_grammar]
  sccpDefs[qualified,ignore_grammar]

Datatype:
  fn_pass_output = <|
    fpo_function : ir_function;
    fpo_label_map : (string # string) list;
    fpo_data_relabels : (string # string) list;
    fpo_supply : ir_supply
  |>
End

Type fn_pass_runner =
  ``:resolved_compiler_policy -> configured_fn_pass -> compilation_unit ->
     ir_supply -> ir_function -> fn_pass_output option``

(* These classifications are data, rather than comments, so later scheduler
 * validation can inspect the exact exceptional fields without unfolding the
 * dispatcher or any pass implementation. *)
Datatype:
  fn_metadata_effect =
    FME_PreserveStaticInput
  | FME_ClearForcedAllocPositions
End

Datatype:
  fn_static_layout_effect =
    FSLE_Preserve
  | FSLE_Concretize
  | FSLE_InvalidateOnDload
End

Datatype:
  fn_abi_effect =
    FAE_PreserveFmpConvention
  | FAE_InstallFmpConvention
  | FAE_PruneFmpConvention
End

Datatype:
  global_reservation_effect =
    GRE_Irrelevant
  | GRE_ReadCurrentUnit
End

Definition fn_pass_metadata_effect_def:
  fn_pass_metadata_effect tag =
    case tag of
      VP_ConcretizeMemLoc => FME_ClearForcedAllocPositions
    | VP_CFGNormalization => FME_PreserveStaticInput
    | VP_DFT => FME_PreserveStaticInput
    | VP_DretDesugar => FME_PreserveStaticInput
    | VP_FmpLowering => FME_PreserveStaticInput
    | VP_LowerDload => FME_PreserveStaticInput
    | VP_MakeSSA => FME_PreserveStaticInput
    | VP_SimplifyCFG => FME_PreserveStaticInput
    | VP_SingleUseExpansion => FME_PreserveStaticInput
    | VP_AffineFolding => FME_PreserveStaticInput
    | VP_AlgebraicOptimization => FME_PreserveStaticInput
    | VP_AssertCombiner => FME_PreserveStaticInput
    | VP_AssertElimination => FME_PreserveStaticInput
    | VP_AssignElimination => FME_PreserveStaticInput
    | VP_BranchOptimization => FME_PreserveStaticInput
    | VP_CSE => FME_PreserveStaticInput
    | VP_DeadStoreElimination => FME_PreserveStaticInput
    | VP_FmpPrune => FME_PreserveStaticInput
    | VP_FunctionInliner => FME_PreserveStaticInput
    | VP_InternalReturnCopyForwarding => FME_PreserveStaticInput
    | VP_LoadElimination => FME_PreserveStaticInput
    | VP_Mem2Var => FME_PreserveStaticInput
    | VP_MemMerge => FME_PreserveStaticInput
    | VP_MemoryCopyElision => FME_PreserveStaticInput
    | VP_OverflowElimination => FME_PreserveStaticInput
    | VP_PhiElimination => FME_PreserveStaticInput
    | VP_ReadonlyInvokeArgCopyForwarding => FME_PreserveStaticInput
    | VP_ReduceLiteralsCodesize => FME_PreserveStaticInput
    | VP_RedundantMemoryCopyForwarding => FME_PreserveStaticInput
    | VP_RemoveUnusedVariables => FME_PreserveStaticInput
    | VP_RevertToAssert => FME_PreserveStaticInput
    | VP_SCCP => FME_PreserveStaticInput
    | VP_TailMerge => FME_PreserveStaticInput
End

Definition fn_pass_static_layout_effect_def:
  fn_pass_static_layout_effect tag =
    case tag of
      VP_ConcretizeMemLoc => FSLE_Concretize
    | VP_CFGNormalization => FSLE_Preserve
    | VP_DFT => FSLE_Preserve
    | VP_DretDesugar => FSLE_Preserve
    | VP_FmpLowering => FSLE_Preserve
    | VP_LowerDload => FSLE_InvalidateOnDload
    | VP_MakeSSA => FSLE_Preserve
    | VP_SimplifyCFG => FSLE_Preserve
    | VP_SingleUseExpansion => FSLE_Preserve
    | VP_AffineFolding => FSLE_Preserve
    | VP_AlgebraicOptimization => FSLE_Preserve
    | VP_AssertCombiner => FSLE_Preserve
    | VP_AssertElimination => FSLE_Preserve
    | VP_AssignElimination => FSLE_Preserve
    | VP_BranchOptimization => FSLE_Preserve
    | VP_CSE => FSLE_Preserve
    | VP_DeadStoreElimination => FSLE_Preserve
    | VP_FmpPrune => FSLE_Preserve
    | VP_FunctionInliner => FSLE_Preserve
    | VP_InternalReturnCopyForwarding => FSLE_Preserve
    | VP_LoadElimination => FSLE_Preserve
    | VP_Mem2Var => FSLE_Preserve
    | VP_MemMerge => FSLE_Preserve
    | VP_MemoryCopyElision => FSLE_Preserve
    | VP_OverflowElimination => FSLE_Preserve
    | VP_PhiElimination => FSLE_Preserve
    | VP_ReadonlyInvokeArgCopyForwarding => FSLE_Preserve
    | VP_ReduceLiteralsCodesize => FSLE_Preserve
    | VP_RedundantMemoryCopyForwarding => FSLE_Preserve
    | VP_RemoveUnusedVariables => FSLE_Preserve
    | VP_RevertToAssert => FSLE_Preserve
    | VP_SCCP => FSLE_Preserve
    | VP_TailMerge => FSLE_Preserve
End

Definition fn_pass_abi_effect_def:
  fn_pass_abi_effect tag =
    case tag of
      VP_ConcretizeMemLoc => FAE_PreserveFmpConvention
    | VP_CFGNormalization => FAE_PreserveFmpConvention
    | VP_DFT => FAE_PreserveFmpConvention
    | VP_DretDesugar => FAE_PreserveFmpConvention
    | VP_FmpLowering => FAE_InstallFmpConvention
    | VP_LowerDload => FAE_PreserveFmpConvention
    | VP_MakeSSA => FAE_PreserveFmpConvention
    | VP_SimplifyCFG => FAE_PreserveFmpConvention
    | VP_SingleUseExpansion => FAE_PreserveFmpConvention
    | VP_AffineFolding => FAE_PreserveFmpConvention
    | VP_AlgebraicOptimization => FAE_PreserveFmpConvention
    | VP_AssertCombiner => FAE_PreserveFmpConvention
    | VP_AssertElimination => FAE_PreserveFmpConvention
    | VP_AssignElimination => FAE_PreserveFmpConvention
    | VP_BranchOptimization => FAE_PreserveFmpConvention
    | VP_CSE => FAE_PreserveFmpConvention
    | VP_DeadStoreElimination => FAE_PreserveFmpConvention
    | VP_FmpPrune => FAE_PruneFmpConvention
    | VP_FunctionInliner => FAE_PreserveFmpConvention
    | VP_InternalReturnCopyForwarding => FAE_PreserveFmpConvention
    | VP_LoadElimination => FAE_PreserveFmpConvention
    | VP_Mem2Var => FAE_PreserveFmpConvention
    | VP_MemMerge => FAE_PreserveFmpConvention
    | VP_MemoryCopyElision => FAE_PreserveFmpConvention
    | VP_OverflowElimination => FAE_PreserveFmpConvention
    | VP_PhiElimination => FAE_PreserveFmpConvention
    | VP_ReadonlyInvokeArgCopyForwarding => FAE_PreserveFmpConvention
    | VP_ReduceLiteralsCodesize => FAE_PreserveFmpConvention
    | VP_RedundantMemoryCopyForwarding => FAE_PreserveFmpConvention
    | VP_RemoveUnusedVariables => FAE_PreserveFmpConvention
    | VP_RevertToAssert => FAE_PreserveFmpConvention
    | VP_SCCP => FAE_PreserveFmpConvention
    | VP_TailMerge => FAE_PreserveFmpConvention
End

Definition fn_pass_global_reservation_effect_def:
  fn_pass_global_reservation_effect tag =
    case tag of
      VP_ConcretizeMemLoc => GRE_ReadCurrentUnit
    | VP_CFGNormalization => GRE_Irrelevant
    | VP_DFT => GRE_Irrelevant
    | VP_DretDesugar => GRE_Irrelevant
    | VP_FmpLowering => GRE_Irrelevant
    | VP_LowerDload => GRE_Irrelevant
    | VP_MakeSSA => GRE_Irrelevant
    | VP_SimplifyCFG => GRE_Irrelevant
    | VP_SingleUseExpansion => GRE_Irrelevant
    | VP_AffineFolding => GRE_Irrelevant
    | VP_AlgebraicOptimization => GRE_Irrelevant
    | VP_AssertCombiner => GRE_Irrelevant
    | VP_AssertElimination => GRE_Irrelevant
    | VP_AssignElimination => GRE_Irrelevant
    | VP_BranchOptimization => GRE_Irrelevant
    | VP_CSE => GRE_Irrelevant
    | VP_DeadStoreElimination => GRE_Irrelevant
    | VP_FmpPrune => GRE_Irrelevant
    | VP_FunctionInliner => GRE_Irrelevant
    | VP_InternalReturnCopyForwarding => GRE_Irrelevant
    | VP_LoadElimination => GRE_Irrelevant
    | VP_Mem2Var => GRE_Irrelevant
    | VP_MemMerge => GRE_Irrelevant
    | VP_MemoryCopyElision => GRE_Irrelevant
    | VP_OverflowElimination => GRE_Irrelevant
    | VP_PhiElimination => GRE_Irrelevant
    | VP_ReadonlyInvokeArgCopyForwarding => GRE_Irrelevant
    | VP_ReduceLiteralsCodesize => GRE_Irrelevant
    | VP_RedundantMemoryCopyForwarding => GRE_Irrelevant
    | VP_RemoveUnusedVariables => GRE_Irrelevant
    | VP_RevertToAssert => GRE_Irrelevant
    | VP_SCCP => GRE_Irrelevant
    | VP_TailMerge => GRE_Irrelevant
End

Definition fn_metadata_effect_holds_def:
  fn_metadata_effect_holds tag before after <=>
    fn_identity_metadata_eq after before /\
    case fn_pass_metadata_effect tag of
      FME_PreserveStaticInput => fn_static_input_eq after before
    | FME_ClearForcedAllocPositions =>
        after.fn_forced_alloc_positions = FEMPTY
End

Definition fn_static_layout_effect_holds_def:
  fn_static_layout_effect_holds tag before after <=>
    case fn_pass_static_layout_effect tag of
      FSLE_Preserve => fn_static_layout_eq after before
    | FSLE_Concretize => IS_SOME after.fn_eom
    | FSLE_InvalidateOnDload =>
        after.fn_eom =
          if lower_dload_invalidates_layout before then NONE else before.fn_eom
End

Definition fn_abi_effect_holds_def:
  fn_abi_effect_holds tag before after <=>
    after.fn_call_abi = before.fn_call_abi /\
    case fn_pass_abi_effect tag of
      FAE_PreserveFmpConvention => fn_fmp_convention_eq after before
    | FAE_InstallFmpConvention => IS_SOME after.fn_fmp_signature
    | FAE_PruneFmpConvention =>
        case after.fn_fmp_signature of
          NONE => F
        | SOME sig =>
            before.fn_fmp_signature = SOME sig \/
            (~sig.fms_has_fmp_param /\ ~sig.fms_publishes /\
             before.fn_fmp_signature = SOME (sig with fms_has_fmp_param := T))
End

(* A function result cannot mutate its compilation unit.  This contract makes
 * the sole permitted reservation dependency explicit: concretization reads
 * the reservation list from the current unit; every other tag is independent
 * of it.  The implementation equations establish that dependency directly. *)
Definition fn_global_reservation_effect_holds_def:
  fn_global_reservation_effect_holds tag unit reserved <=>
    case fn_pass_global_reservation_effect tag of
      GRE_Irrelevant => reserved = []
    | GRE_ReadCurrentUnit => reserved = unit.cu_context.ctx_global_reserved
End

Definition fn_pass_effects_hold_def:
  fn_pass_effects_hold tag before out <=>
    fn_metadata_effect_holds tag before out.fpo_function /\
    fn_static_layout_effect_holds tag before out.fpo_function /\
    fn_abi_effect_holds tag before out.fpo_function
End

Definition introduces_no_invoke_edges_def:
  introduces_no_invoke_edges before after <=>
    EVERY
      (\target. MEM target (MAP FST (fcg_scan_function before)))
      (MAP FST (fcg_scan_function after))
End

Definition fmp_lower_function_with_restores_def:
  fmp_lower_function_with_restores ctx s fn =
    let analysis_ctx = strip_ctx_dalloca_restores ctx in
    case analyze_fmp_context analysis_ctx of
      NONE => NONE
    | SOME infos =>
        let erased = erase_dalloca_restores infos fn in
        if erased = strip_dalloca_restores fn
        then fmp_lower_function_with_info infos analysis_ctx s erased
        else NONE
End

Theorem fmp_lower_function_with_restores_strip:
  fmp_lower_function_with_restores ctx s fn = SOME result ==>
  fmp_lower_function (strip_ctx_dalloca_restores ctx) s
    (strip_dalloca_restores fn) = SOME result /\
  (!infos. analyze_fmp_context (strip_ctx_dalloca_restores ctx) = SOME infos ==>
     erase_dalloca_restores infos fn = strip_dalloca_restores fn)
Proof
  simp[fmp_lower_function_with_restores_def, fmpLowerDefsTheory.fmp_lower_function_def] >>
  Cases_on `analyze_fmp_context (strip_ctx_dalloca_restores ctx)` >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Definition fn_pass_output_def:
  fn_pass_output fn s = <| fpo_function := fn; fpo_label_map := [];
                           fpo_data_relabels := []; fpo_supply := s |>
End

Definition execute_configured_fn_pass_def:
  execute_configured_fn_pass rpolicy pass unit s fn =
    case pass of
      CFP_Simple tag =>
        (case tag of
          VP_ConcretizeMemLoc =>
            (case concretize_function_fuel_in_context
                    (concretize_memloc_fuel fn) unit.cu_context
                    unit.cu_context.ctx_global_reserved fn of
               NONE => NONE
             | SOME fn' => SOME <| fpo_function := fn';
                                  fpo_label_map := [];
                                  fpo_data_relabels := [];
                                  fpo_supply := s |>)
        | VP_CFGNormalization =>
            (case cfg_norm_function_supply s fn of
               NONE => NONE
             | SOME (fn',relabels,s') =>
                 SOME <| fpo_function := fn';
                         fpo_label_map := [];
                         fpo_data_relabels := relabels;
                         fpo_supply := s' |>)
        | VP_DFT =>
            SOME <| fpo_function := dft_fn fn;
                    fpo_label_map := [];
                    fpo_data_relabels := [];
                    fpo_supply := s |>
        | VP_DretDesugar =>
            (case dret_desugar_function rpolicy.rpol_target s fn of
               NONE => NONE
             | SOME (fn',s') => SOME <| fpo_function := fn';
                                      fpo_label_map := [];
                                      fpo_data_relabels := [];
                                      fpo_supply := s' |>)
        | VP_FmpLowering =>
            (case fmp_lower_function_with_restores unit.cu_context s fn of
               NONE => NONE
             | SOME (fn',s') => SOME <| fpo_function := fn';
                                      fpo_label_map := [];
                                      fpo_data_relabels := [];
                                      fpo_supply := s' |>)
        | VP_LowerDload =>
            (case lower_dload_function_supply s fn of
               (fn',s') =>
                 (* DLOAD lowering emits Python's canonical code_end symbol.  It
                    is an assembler-owned label rather than a unit data label, so
                    reserve it in the threaded supply at the pass boundary. *)
                 let s'' =
                   if MEM "code_end" s'.irs_used_labels then s'
                   else s' with irs_used_labels :=
                          "code_end" :: s'.irs_used_labels
                 in
                   SOME <| fpo_function := fn';
                           fpo_label_map := [];
                           fpo_data_relabels := [];
                           fpo_supply := s'' |>)
        | VP_MakeSSA =>
            (case make_ssa_current_fn s fn of
               (fn',s') => SOME <| fpo_function := fn';
                                  fpo_label_map := [];
                                  fpo_data_relabels := [];
                                  fpo_supply := s' |>)
        | VP_SimplifyCFG =>
            (case simplify_cfg_fn_with_labels fn of
               (fn',labels) => SOME <| fpo_function := fn';
                                      fpo_label_map := labels;
                                      fpo_data_relabels := [];
                                      fpo_supply := s |>)
        | VP_SingleUseExpansion =>
            (case sue_expand_function_supply s fn of
               (fn',s') => SOME <| fpo_function := fn';
                                  fpo_label_map := [];
                                  fpo_data_relabels := [];
                                  fpo_supply := s' |>)
        | VP_AffineFolding =>
            SOME (fn_pass_output (affineFoldingDefs$af_transform_function fn) s)
        | VP_AlgebraicOptimization =>
            (case algebraicOptDefs$ao_transform_function_supply s fn of
               (fn',s') => SOME (fn_pass_output fn' s'))
        | VP_AssertCombiner =>
            (case assertCombinerDefs$ac_transform_function s fn of
               (fn',s') => SOME (fn_pass_output fn' s'))
        | VP_AssertElimination =>
            SOME (fn_pass_output (assertElimDefs$assert_elim_function fn) s)
        | VP_AssignElimination =>
            SOME (fn_pass_output (assignElimDefs$assign_elim_function fn) s)
        | VP_BranchOptimization =>
            (let live = livenessDefs$liveness_analyze fn in
             case branchOptDefs$branch_opt_function_supply
                (\l. LENGTH (livenessDefs$live_vars_at live l 0)) s fn of
               (fn',s') => SOME (fn_pass_output fn' s'))
        | VP_FmpPrune =>
            OPTION_MAP (\fn'. fn_pass_output fn' s)
              (fmpPruneDefs$fmp_prune_function fn)
        | VP_InternalReturnCopyForwarding =>
            SOME (fn_pass_output
              (internalReturnCopyFwdDefs$ircf_transform_function
                 (readonlyMemoryArgsDefs$icf_fn_meta_of unit.cu_context)
                 unit.cu_context.ctx_functions
                 (readonlyMemoryArgsDefs$readonly_mem_analyze unit.cu_context) fn) s)
        | VP_LoadElimination =>
            (case loadElimDefs$load_elim_function_supplied s fn of
               (fn',s') => SOME (fn_pass_output fn' s'))
        | VP_Mem2Var =>
            OPTION_MAP (\(fn',s'). fn_pass_output fn' s')
              (mem2varDefs$m2v_transform_function_supply s fn)
        | VP_OverflowElimination =>
            SOME (fn_pass_output (overflowElimDefs$overflow_elim_function fn) s)
        | VP_PhiElimination =>
            SOME (fn_pass_output (phiTransform$transform_function fn) s)
        | VP_ReadonlyInvokeArgCopyForwarding =>
            OPTION_MAP (\fn'. fn_pass_output fn' s)
              (readonlyInvokeCopyFwdDefs$ricf_transform_function
                 (copyForwardingBlockDefs$icf_pin_block unit.cu_context.ctx_functions)
                 (readonlyMemoryArgsDefs$icf_fn_meta_of unit.cu_context)
                 unit.cu_context.ctx_functions
                 (readonlyMemoryArgsDefs$readonly_mem_analyze unit.cu_context) fn)
        | VP_ReduceLiteralsCodesize =>
            SOME (fn_pass_output (literalsCodesizeDefs$lit_codesize_function fn) s)
        | VP_RemoveUnusedVariables =>
            SOME (fn_pass_output (removeUnusedDefs$remove_unused_function fn) s)
        | VP_RevertToAssert =>
            (case rtaDefs$rta_transform_function_supply s fn of
               (fn',s') => SOME (fn_pass_output fn' s'))
        | VP_SCCP =>
            OPTION_MAP (\fn'. fn_pass_output fn' s) (sccpDefs$sccp_function fn)
        | _ => NONE)
    | CFP_CSE gas_heuristic =>
        SOME (fn_pass_output (cseDefs$cse_function gas_heuristic fn) s)
    | CFP_MemMerge memory_abstract =>
        if memory_abstract then NONE
        else
          (case mmTransformSupply$transform_function_supply s fn of
             (fn',s') => SOME (fn_pass_output fn' s'))
    | CFP_DeadStoreElimination space =>
        if configured_fn_pass_wf pass then
          SOME (fn_pass_output
            (deadStoreElimRefDefs$dse_ref_function_space space fn) s)
        else NONE
End

Theorem execute_configured_fn_pass_dead_store[simp]:
  execute_configured_fn_pass rpolicy (CFP_DeadStoreElimination space) unit s fn =
    if configured_fn_pass_wf (CFP_DeadStoreElimination space) then
      SOME (fn_pass_output
        (deadStoreElimRefDefs$dse_ref_function_space space fn) s)
    else NONE
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem o2_fn_pass_dispatch_none:
  EVERY (\pass.
    execute_configured_fn_pass rpolicy pass unit s fn = NONE <=>
      (pass = CFP_Simple VP_SCCP /\ sccpDefs$sccp_function fn = NONE) \/
      (pass = CFP_Simple VP_Mem2Var /\
        mem2varDefs$m2v_transform_function_supply s fn = NONE) \/
      (pass = CFP_Simple VP_ReadonlyInvokeArgCopyForwarding /\
        readonlyInvokeCopyFwdDefs$ricf_transform_function
          (copyForwardingBlockDefs$icf_pin_block unit.cu_context.ctx_functions)
          (readonlyMemoryArgsDefs$icf_fn_meta_of unit.cu_context)
          unit.cu_context.ctx_functions
          (readonlyMemoryArgsDefs$readonly_mem_analyze unit.cu_context) fn = NONE) \/
      (pass = CFP_Simple VP_ConcretizeMemLoc /\
        concretize_function_fuel_in_context (concretize_memloc_fuel fn)
          unit.cu_context unit.cu_context.ctx_global_reserved fn = NONE) \/
      (pass = CFP_Simple VP_FmpLowering /\
        fmp_lower_function_with_restores unit.cu_context s fn = NONE) \/
      (pass = CFP_Simple VP_FmpPrune /\ fmpPruneDefs$fmp_prune_function fn = NONE) \/
      (pass = CFP_Simple VP_CFGNormalization /\ cfg_norm_function_supply s fn = NONE))
    o2_fn_passes
Proof
  simp[o2_fn_passes_def, execute_configured_fn_pass_def, configured_fn_pass_wf_def,
       AllCaseEqs(), pairTheory.FORALL_PROD]
QED

Theorem execute_configured_fn_pass_concretize[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_ConcretizeMemLoc) unit s fn =
  case concretize_function_fuel_in_context (concretize_memloc_fuel fn)
         unit.cu_context unit.cu_context.ctx_global_reserved fn of
    NONE => NONE
  | SOME fn' => SOME <| fpo_function := fn'; fpo_label_map := [];
                        fpo_data_relabels := [];
                        fpo_supply := s |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_cfg_normalization[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_CFGNormalization) unit s fn =
  case cfg_norm_function_supply s fn of
    NONE => NONE
  | SOME (fn',relabels,s') =>
      SOME <| fpo_function := fn'; fpo_label_map := [];
              fpo_data_relabels := relabels; fpo_supply := s' |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_dft[simp]:
  execute_configured_fn_pass rpolicy (CFP_Simple VP_DFT) unit s fn =
  SOME <| fpo_function := dft_fn fn; fpo_label_map := [];
          fpo_data_relabels := [];
          fpo_supply := s |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_dret[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_DretDesugar) unit s fn =
  case dret_desugar_function rpolicy.rpol_target s fn of
    NONE => NONE
  | SOME (fn',s') => SOME <| fpo_function := fn'; fpo_label_map := [];
                             fpo_data_relabels := [];
                             fpo_supply := s' |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_fmp[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_FmpLowering) unit s fn =
  case fmp_lower_function_with_restores unit.cu_context s fn of
    NONE => NONE
  | SOME (fn',s') => SOME <| fpo_function := fn'; fpo_label_map := [];
                             fpo_data_relabels := [];
                             fpo_supply := s' |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_lower_dload[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_LowerDload) unit s fn =
  case lower_dload_function_supply s fn of
    (fn',s') =>
      SOME <| fpo_function := fn'; fpo_label_map := [];
              fpo_data_relabels := [];
              fpo_supply :=
                (if MEM "code_end" s'.irs_used_labels then s'
                 else s' with irs_used_labels := "code_end" :: s'.irs_used_labels) |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_make_ssa[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_MakeSSA) unit s fn =
  case make_ssa_current_fn s fn of
    (fn',s') => SOME <| fpo_function := fn'; fpo_label_map := [];
                       fpo_data_relabels := [];
                       fpo_supply := s' |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_simplify_cfg[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_SimplifyCFG) unit s fn =
  case simplify_cfg_fn_with_labels fn of
    (fn',labels) => SOME <| fpo_function := fn'; fpo_label_map := labels;
                           fpo_data_relabels := [];
                           fpo_supply := s |>
Proof
  simp[execute_configured_fn_pass_def]
QED

Theorem execute_configured_fn_pass_sue[simp]:
  execute_configured_fn_pass rpolicy
    (CFP_Simple VP_SingleUseExpansion) unit s fn =
  case sue_expand_function_supply s fn of
    (fn',s') => SOME <| fpo_function := fn'; fpo_label_map := [];
                       fpo_data_relabels := [];
                       fpo_supply := s' |>
Proof
  simp[execute_configured_fn_pass_def]
QED
