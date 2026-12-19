Theory createDeployArmTexts
Ancestors
  linkedRuntimeCertificateFocus gasFocusStaticPrefixDriver gasMaskProjection
  gasEvents gasExplicitSites linkedCallHorizonComposition requestCutLabels
  staticAbortAsmOptCorrect codegenStaticAbort contextRawReachable contextStaticAbortRel
  e2eModsDefs e2eDeployModsDefs compileUnit e2eComposition bodyInvSplit
  linkedCompilePhases linkedCallPremises runtimeUnitShapeMods ctorDeployShapeMods
  linkedCallStorage linkedDeployEntry deployRawVariant linkedRawUnitShape linkedCallEntry
  linkedOutputLayout linkedUnitMemory lowerDloadDefs e2eProducers unitTransformDefs deployRuntimeSuffix
  linkedRuntimeLabelReadiness linkedDeployLabelReadiness sourceLabelFlow
  sourceUnitExecutionMods sourceUnitExecution vyperLoweringCorrect loweringStateRelDefs
  gasFocusPrefixDriver[qualified] gasFocusReplayExit staticAbortDefs codegenSymRel
  abiTypeBoundProps compileEnv vyperTyping
  linkedRuntimeFuel linkedDeployFuel linkedCodegenGas linkedDeployGasTail o1StaticPipelineCorrect[qualified]
  runtimeLabelInvariant gasFocusOptLabelFlow[qualified] venomInst
  venomPipelineDriverProps venomState codegenAsmStaticWf asmSymSem
  o1PipelineCorrect[qualified] ptrDiscipline staticLayoutDefs
  asmCodePrefix asmOptNonemptyFinalizer asmOptimizer codegenAsmProgOk
  stackPlanGen e2eEntry vyperTypeContract
  asmFrameRel codegenEntryRel codegenLabelDisciplined codegenRel frameRel
  ctorDeployFrame deployFrameReplay frameStep vfmExecutionProp venomLayout o1PassContract
  e2eCorrectness[qualified]
  e2eDefs
  vyperInterpreter frameOutcome frameGas callTrace vfmExecution vfmConstants
  vfmContext asmIR list codegenAsmOpt codegenCorrectness passSimulationDefs
  staticShadowDefs staticShadowRun staticShadowO1State o1PipelineCompose
  venomExecSemantics unitMemInv ctorDeployRunBounded unitShapeDefs
  vyperArith contextPlanLayoutProps contextCodegenRel ctorDeployMemoryFrontier
  ptrSafeRun fragGasPathMem fragExec fragGasPathPtr
  linkedRuntimeCalldataReject
  vyperTypeContractSoundness e2eDeployFrame accountsRelProps vfmState
  linkedEmptyDeploySource linkedEmptyDeployTarget o1SafeUpto[qualified]
  linkedEmptyDeployMemory linkedEmptyDeployCode vyperCompiler linkedStructFields
  linkedStorageLocationOrigin[qualified]
  o1OpcodeAbsence[qualified] venomCompilerWf[qualified] vyperTypeContractStaticMaps
  linkedDeployConstructorSource linkedDeployConstructorRun linkedDeployConstructorCode compileVyper
  linkedNonpayableDeploySource bodyFullShadowInternalRun internalBlockPackagingProps
  linkedDeployConstructorReject linkedDeployRevertSize ctorDeployLoweringPrefix
  ctorDeployMemoryRunMemEntryTaskInputs vyperTypeContractContext
  ctorDeployBodyShadow fragExecMem
  linkedConstructorBodyShadowCode linkedDeployShadowBodyInv
  ctorDeployMemoryRunPtrPrefixEntrySemanticMods
  linkedRuntimeDispatchedCertificate linkedRuntimeCertificateExit vyperStorageFootprint
  linkedSubstitutionAbiTargets[qualified]
  exprSimHypsDefs vfmCalldataBound vfmBuffer
  linkedRuntimeDallocaWindows runtimePeakMemoryProof runtimePeakMemoryCode
  loweringBudgetAccountCodes linkedConstructorSourceTrace linkedConstructorRegistrationMetadata
  ctorDeployLoweringEntryPrefix moduleLoweringProps callRawVariant
  createSizeExit sourceUnitCreateSizeRun entryCreateExit[qualified]
  entryCreateReject[qualified] acceptedContextPhi[qualified] venomRunBounded
  vyperTypeContractModes[qualified] e2eDeployEntry[qualified,ignore_grammar]
  vyperImportRefsProps vyperCallFiniteStorage vyperStorageBackend frameRunRaises
  totalBalanceOverflow[qualified] vyperBalanceOverflow[qualified] sourceExemptMods[qualified]

(* Draft text of the deploy arm under the CREATE effects row: the lifted
   deploy body's per-filling goal (e2eModsTopsDraftScript.sml:1586-2036 at
   5b60fa8958) gains a third disjunct, the source result an exception and the
   frame's outcome related to it.  Old and new as literal terms; the new
   one is checked to be the old with only that goal changed, and against
   the derivation.  The lemma is [local] to e2eModsTopsDraft, so no other
   theory can read it; the ancestors stop below that theory (less the gas
   sufficiency cone, which does not build at 5b60fa8958), and the aconv
   against the proved lemma runs inside the draft. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

(* The statement, byte copy of e2eModsTopsDraftScript.sml:1587-2033 at 5b60fa8958. *)
val lifted_old = ``
  (fin ∈ accepted_finalizers) ⇒
  (compile_vyper_mods fin policy mods exps = SOME (deploy_bc,runtime_bc)) ⇒
  (deploy_typing_ok_mods mods exps am tx) ⇒
  (deploy_state_rel_mods mods exps deploy_bc am tx es) ⇒
  (LENGTH (call_trace es) < 2 ** 64) ⇒
  (resolve_o1_policy policy = SOME rpolicy) ⇒
  (lower_vyper_runtime_unit_mods mods exps rpolicy = SOME runtime_unit) ⇒
  ((λrpolicy unit.
          run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit)
         rpolicy runtime_unit = SOME runtime_out) ⇒
  (runtime_out.po_final_assembly = rpolicy.rpol_final_assembly) ⇒
  (finalize_codegen fin rpolicy runtime_out.po_unit = SOME runtime_bc) ⇒
  (lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc =
       SOME deploy_unit) ⇒
  ((λrpolicy unit.
          run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit)
         rpolicy deploy_unit = SOME deploy_out) ⇒
  (deploy_out.po_final_assembly = rpolicy.rpol_final_assembly) ⇒
  (finalize_codegen fin rpolicy deploy_out.po_unit = SOME deploy_bc) ⇒
  (check_contract T am.layouts tx.target mods = SOME deploy_art) ⇒
  (exports_ok am.layouts tx.target mods exps) ⇒
  (machine_well_typed am) ⇒
  (call_tx_well_typed tx) ⇒
  (check_contract F am.layouts tx.target mods = SOME runtime_art) ⇒
  (o1_source_unit_ok deploy_unit) ⇒
  (unit_entry_no_params deploy_unit) ⇒
  (lowering_context_ok deploy_unit.cu_context) ⇒
  (unit_defs_reach_uses deploy_unit) ⇒
  (EVERY (λfn. fn.fn_eom = NONE) deploy_unit.cu_context.ctx_functions) ⇒
  (unit_fmp_unsealed deploy_unit) ⇒
  (deploy_unit.cu_context.ctx_global_reserved =
       if imm_len_mods mods = 0 then [] else [(0,imm_len_mods mods)]) ⇒
  (o1_pipeline rpolicy deploy_unit = SOME deploy_out) ⇒
  (unit_shape_ok deploy_out.po_unit) ⇒
  (deploy_unit.cu_data_segment =
       [<|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>]) ⇒
  (deploy_out.po_unit.cu_data_segment =
       pre ⧺
       [<|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>]) ⇒
  (∀fn inst.
         MEM fn deploy_unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
         source_inst_ok ({"code_end"},T) inst) ⇒
  (label_flow_own_ok deploy_unit.cu_context) ⇒
  (∀fn inst.
         MEM fn deploy_unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
         ¬MEM (Label "code_end") inst.inst_operands) ⇒
  (label_flow_own_ok deploy_out.po_unit.cu_context) ⇒
  (sym_unit_static_ok deploy_out.po_unit) ⇒
  (codegen_ready deploy_out.po_unit.cu_context) ⇒
  (runtime_bc ≠ []) ⇒
  (¬∃t. runtime_bc = 239w::t) ⇒
  (run_call es = SOME (r,es')) ⇒
  (¬creation_resource_starved es r es') ⇒
  (codegen_assembly rpolicy deploy_out.po_unit = SOME prog) ⇒
  (generate_context_plan deploy_out.po_unit.cu_context = SOME cplan) ⇒
  (assembly_target_safe rpolicy.rpol_target prog) ⇒
  (asm_symbols_ok prog) ⇒
  (prog =
       execute_plan cplan.cp_initial_fmp (context_plan_ops cplan) ⧺
       data_segment_asm deploy_out.po_unit.cu_data_segment ⧺
       [AsmDataHeader "code_end"]) ⇒
  (fin rpolicy prog = SOME prog') ⇒
  (assembly_target_safe rpolicy.rpol_target prog') ⇒
  (deploy_bc = assemble prog') ⇒
  (asm_static_wf prog) ⇒
  (FLOOKUP (lo_reloc prog prog') "code_end" =
       SOME (LENGTH (assemble prog'))) ⇒
  (LENGTH (assemble prog') < 65536) ⇒
  (prog =
       pre' ⧺
       [AsmDataHeader "runtime_begin"; AsmDataItem runtime_bc;
        AsmDataHeader "code_end"]) ⇒
  (FLOOKUP (lo_reloc prog prog') "runtime_begin" = SOME off) ⇒
  (DROP off (assemble prog') = runtime_bc) ⇒
  (off ≤ LENGTH (assemble prog')) ⇒
  (off < dimword (:256)) ⇒
  (cplan.cp_initial_fmp < 2 ** 254) ⇒
  (assemble prog' ≠ []) ⇒
  (Abbrev
         (vs =
          opt_entry_state_own prog prog' cplan es with
          vs_alloca_next := imm_len_mods mods)) ⇒
  (deploy_state_rel_mods mods exps (assemble prog') am tx es) ⇒
  (tx with code := vs.vs_code = tx) ⇒
  (fmp_variant_room (SOME fmp) deploy_out.po_unit.cu_context
      (opt_entry_state_own prog prog' cplan es)) ⇒
  (w2n fmp < 2 ** 254) ⇒
  (imm_len_mods mods + unit_alloca_budget deploy_unit.cu_context +
       32 * ctx_dload_count deploy_unit.cu_context ≤ w2n fmp) ⇒
  (w2n (opt_entry_state_own prog prog' cplan es).vs_initial_fmp ≤ w2n fmp) ⇒
  (imm_len_mods mods < dimword (:256)) ⇒
  (fixed_region_reserved (imm_len_mods mods) deploy_unit.cu_context) ⇒
  (reserved_intervals_wf deploy_unit.cu_context.ctx_global_reserved) ⇒
  (vs.vs_code = assemble prog' ⧺ vs.vs_data_section) ⇒
  (codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
         (entry_asm_state vs (shadow_head es))) ⇒
  (asm_frame_rel prog' vs.vs_data_section (shadow_head es)
         (entry_asm_state vs (shadow_head es)) (shadow_head es)) ⇒
  (es.contexts = (ctxt,rb)::rest) ⇒
  (wf_state es) ⇒
  (returndata_bounded es) ⇒
  (balance_bounded (tops 2 256) es) ⇒
  (es.msdomain = Collect d) ⇒
  (account_empty (lookup_account tx.target es.originalAccounts)) ⇒
  (ctxt.jumpDest = NONE) ⇒
  (¬ctxt.msgParams.static) ⇒
  (ctxt.msgParams.outputTo = Code tx.target) ⇒
  (ctxt.msgParams.code = assemble prog' ⧺ args_bytes) ⇒
  (tx.code = ctxt.msgParams.code) ⇒
  (ctxt.msgParams.parsed =
       parse_code 0 FEMPTY (assemble prog' ⧺ args_bytes)) ⇒
  (buffer_to_list ctxt.msgParams.data = []) ⇒
  (tx.calldata = []) ⇒
  (constructor_args_encode_mods mods tx args_bytes) ⇒
  (ctxt.pc = 0) ⇒
  (ctxt.stack = []) ⇒
  (ctxt.logs = []) ⇒
  (ctxt.returnData = []) ⇒
  (buffer_to_list ctxt.memory = []) ⇒
  (value_transfer_ok tx am.accounts) ⇒
  (es.rollback.accounts = accounts_after_transfer tx am.accounts) ⇒
  (es.rollback.tStorage = am.tStorage) ⇒
  (am.logs = []) ⇒
  (es.rollback.toDelete = am.pending_deletions) ⇒
  (ctxt.msgParams.caller = tx.sender) ⇒
  (ctxt.msgParams.callee = tx.target) ⇒
  (ctxt.msgParams.value = tx.value) ⇒
  (tx_block_fields_rel tx es.txParams) ⇒
  (tx.function_name = "__init__") ⇒
  (¬tx.is_static) ⇒
  (tx.created_in_tx) ⇒
  (ALOOKUP am.sources tx.target = NONE) ⇒
  (ALOOKUP mods NONE ≠ NONE) ⇒
  (layouts_agree_mods mods exps am tx) ⇒
  (run_call (shadow_head es) = SOME (sr,sg)) ⇒
  (¬frame_resource_starved (shadow_head es) sr sg) ⇒
  (asm_frame_rel_tail [] prog' vs.vs_data_section (shadow_head es)
          (entry_asm_state vs (shadow_head es)) (shadow_head es)) ⇒
  (gas_readings (shadow_head es) = gas_readings es) ⇒
  (o1_initial_state_ok vs) ⇒
  (¬vs.vs_call_ctx.cc_static) ⇒
  (vs.vs_initial_fmp = n2w cplan.cp_initial_fmp) ⇒
  (vs.vs_fmp = vs.vs_initial_fmp) ⇒
  (vs.vs_alloca_next = imm_len_mods mods) ⇒
  (vs.vs_outcomes = os) ⇒
  (vs.vs_gas_readings = gas_readings es) ⇒
  (fmp_variant_room (SOME fmp) deploy_out.po_unit.cu_context vs) ⇒
  (fin = K SOME ⇒
        initial_ctx_rel cplan prog deploy_out.po_unit.cu_context vs
          (shadow_head es)) ⇒
  (∀fuel.
          o1_lowered_inv deploy_out.po_unit.cu_context vs ∧
          code_end_offset_ok (raw_reachable vs) deploy_out.po_unit.cu_context ⇒
          venom_frame_rel (shadow_head es) sr sg
            (run_context fuel deploy_out.po_unit.cu_context vs)) ⇒
  (Abbrev (os = MAP SND (call_trace es))) ⇒
  (Abbrev
          (deploy_post =
           (λgs res.
              case (load_contract (SOME os) gs am tx mods exps,res) of
                (INL v6,OK v15) => F
              | (INL (installed,rqs),Halt post) =>
                accounts_agree
                  (storage_trace_horizon
                     (SND (load_contract_trace (SOME os) gs am tx mods exps)))
                  tx.target installed.accounts
                  (process_deletions post.vs_pending_deletions
                     (if ALOOKUP installed.sources tx.target = NONE then
                        post.vs_accounts
                      else
                        update_account tx.target
                          (lookup_account tx.target post.vs_accounts with
                           code :=
                             (lookup_account tx.target installed.accounts).code)
                          post.vs_accounts)) ∧
                transient_agree
                  (storage_trace_horizon
                     (SND (load_contract_trace (SOME os) gs am tx mods exps)))
                  tx.target installed.tStorage post.vs_transient ∧
                installed.logs = post.vs_logs ∧
                LIST_REL
                  (request_agree
                     (storage_trace_horizon
                        (SND (load_contract_trace (SOME os) gs am tx mods exps)))
                     tx.target) rqs post.vs_requests ∧
                if ALOOKUP installed.sources tx.target = NONE then
                  post.vs_returndata = [] ∧
                  MEM tx.target post.vs_pending_deletions
                else
                  ∃section.
                    post.vs_returndata = runtime_bc ⧺ section ∧
                    immutables_section_rel_mods mods
                      (account_immutables installed tx.target) section
              | (INL v6,Abort v17 v18) => F
              | (INL v6,IntRet v19 v20) => F
              | (INL v6,Error v21) => F
              | (INR v7,OK v33) => F
              | (INR v7,Halt v34) => F
              | (INR (Error e),Abort a v36) =>
                ∀d. e = RevertData d ⇒ a = Revert_abort ∧ v36.vs_returndata = d
              | (INR (AssertException msg),Abort Revert_abort v36) => T
              | (INR (AssertException msg),Abort ExHalt_abort v36) =>
                msg = "UNREACHABLE"
              | (INR BreakException,Abort a v36) => F
              | (INR ContinueException,Abort a v36) => F
              | (INR (ReturnException v45),Abort a v36) => F
              | (INR HaltException,Abort a v36) => F
              | (INR v7,IntRet v37 v38) => F
              | (INR v7,Error v39) => F))) ⇒
  (classify_functions_unit mods exps =
        (exts,ints,fb,SOME constructor,imp_ctors)) ⇒
  (ALOOKUP mods NONE = SOME tops') ⇒
  (MEM (FunctionDecl Deploy mut F F "__init__" src_args [] NoneT raw_body)
          tops') ⇒
  (mut ≠ Pure) ⇒
  (mut ≠ View) ⇒
  (lookup_function NONE "__init__" Deploy tops' =
        SOME (mut,F,src_args,[],NoneT,raw_body)) ⇒
  (constructor =
        (mut,F,F,"__init__",src_args,[],NoneT,
         subst_consts_stmts_mods (consts_env_mods mods) raw_body)) ⇒
  (LENGTH tx.args = LENGTH src_args) ⇒
  (set_constructor_package_target rpolicy.rpol_target
          (package_constructor_unit mods T (K global_nonreentrant_slot)
             constructor) =
        (cpkg0,cpkg1,mut = Payable,F,global_nonreentrant_slot,T,cpkg6,cpkg7)) ⇒
  (run_deploy_lowering T rpolicy runtime_bc (imm_len_mods mods) cpkg1 0
          internals cpkg0 cpkg6 (mut = Payable) F global_nonreentrant_slot T
          "__deploy" = SOME deploy_unit) ⇒
  (cpkg0.ce_nonreentrant = (F,global_nonreentrant_slot,T,F)) ⇒
  (Abbrev
          (internals =
           MAP
             (set_internal_package_target rpolicy.rpol_target ∘
              package_internal_fn_unit mods T (K global_nonreentrant_slot) T
                (imm_len_mods mods))
             (order_internals_unit
                (deploy_internal_order_unit (SOME constructor)
                   (ints ⧺ imp_ctors)) (ints ⧺ imp_ctors)))) ⇒
  (EVERY (λd. internal_label_ok (FST d))
          (internal_fn_descriptors internals)) ⇒
  ((if mut = Payable then comp_return ()
         else
           do
             cv <- emit_op CALLVALUE [];
             v <- emit_op ISZERO [cv];
             emit_void ASSERT [v]
           od) (initial_compile_state "__deploy") = ((),st_pay)) ⇒
  ((if imm_len_mods mods > 0 then
           do
             r <- compile_fixed_region_with_id (imm_len_mods mods);
             comp_return (SND r).buf_operand
           od
         else comp_return (Lit 0w)) st_pay = (imm,st1)) ⇒
  (compile_register_constructor_args ce_before_registration cpkg1 0 0 st1 =
        (ce1,st2)) ⇒
  ((if F then compile_nonreentrant_lock global_nonreentrant_slot T F
         else comp_return ()) st2 = ((),st2)) ⇒
  (fresh_label "ctor_exit" st2 = (exit_lbl,sa)) ⇒
  (compile_stmts ctor_ce NoLoop NoneT cpkg6 sa = ((),sb)) ⇒
  ((if block_is_terminated sb then comp_return ()
         else emit_inst JMP [Label exit_lbl] []) sb = ((),sj)) ⇒
  (new_block exit_lbl sj = (old_bb,st_exit)) ⇒
  ((if F then compile_nonreentrant_unlock global_nonreentrant_slot T F
         else comp_return ()) st_exit = ((),st_epilogue)) ⇒
  (compile_constructor_epilogue (LENGTH runtime_bc) (imm_len_mods mods)
          imm st_epilogue = ((),st_final)) ⇒
  (lookup_function "__deploy" deploy_unit.cu_context.ctx_functions =
        SOME fn) ⇒
  (fn_entry_label fn = SOME "__deploy") ⇒
  (fn_inst_ids_distinct fn) ⇒
  (fn_has_code (initial_compile_state "__deploy") st_pay fn) ⇒
  (fn_has_code (initial_compile_state "__deploy") sa fn) ⇒
  (fn_has_code sa sb fn) ⇒
  (fn_has_code sb sj fn) ⇒
  (fn_has_code st_exit st_final fn) ⇒
  (¬(mut ≠ Payable ∧ tx.value ≠ 0)) ⇒
  (Abbrev (ctor_ce = ce1 with ce_ctor_exit_label := SOME exit_lbl)) ⇒
  (run_deploy_lowering T rpolicy runtime_bc (imm_len_mods mods) cpkg1 0
          (MAP gas_shadow_internal_package internals) (gas_shadow_env T cpkg0)
          (MAP gas_shadow_stmt cpkg6) (mut = Payable) F
          global_nonreentrant_slot T "__deploy" = SOME shadow_unit) ⇒
  (gas_shadow_context deploy_unit.cu_context shadow_unit.cu_context) ⇒
  (gas_shadow_function fn shadow_fn) ⇒
  (MEM shadow_fn shadow_unit.cu_context.ctx_functions) ⇒
  (compile_stmts (gas_shadow_env T ctor_ce) NoLoop NoneT
          (MAP gas_shadow_stmt cpkg6) sa = ((),shadow_sb)) ⇒
  (gas_shadow_state sa sa) ⇒
  (gas_shadow_state sb shadow_sb) ⇒
  (fn_has_code sa shadow_sb shadow_fn) ⇒
  (immutable_section_layout_mods mods ctor_ce) ⇒
  (ctor_ce.ce_module = NONE) ⇒
  (ctor_ce.ce_is_ctor) ⇒
  (shadow_body_inv_mods mods exps deploy_unit.cu_context
          shadow_unit.cu_context) ⇒
  (es.contexts = (ctxt',rb')::rest') ⇒
  (es.msdomain = Collect d') ⇒
  (ctxt'.jumpDest = NONE) ⇒
  (¬ctxt'.msgParams.static) ⇒
  (ctxt'.msgParams.outputTo = Code tx.target) ⇒
  (ctxt'.msgParams.code = assemble prog' ⧺ args_bytes') ⇒
  (tx.code = ctxt'.msgParams.code) ⇒
  (ctxt'.msgParams.parsed =
        parse_code 0 FEMPTY (assemble prog' ⧺ args_bytes')) ⇒
  (buffer_to_list ctxt'.msgParams.data = []) ⇒
  (constructor_args_encode_mods mods tx args_bytes') ⇒
  (ctxt'.pc = 0) ⇒
  (ctxt'.stack = []) ⇒
  (ctxt'.logs = []) ⇒
  (ctxt'.returnData = []) ⇒
  (buffer_to_list ctxt'.memory = []) ⇒
  (ctxt'.msgParams.caller = tx.sender) ⇒
  (ctxt'.msgParams.callee = tx.target) ⇒
  (ctxt'.msgParams.value = tx.value) ⇒
  (bind_arguments (type_env_all_modules mods) src_args tx.args =
        SOME scope) ⇒
  (vyper_to_abi_list (type_env_all_modules mods) (MAP SND src_args)
          tx.args = SOME avs) ⇒
  (args_bytes =
        enc_tuple
          (head_lengths
             (vyper_to_abi_types (type_env_all_modules mods) (MAP SND src_args))
             0) 0
          (vyper_to_abi_types (type_env_all_modules mods) (MAP SND src_args))
          avs [] []) ⇒
  (params_ok (type_env_all_modules mods) src_args) ⇒
  (contract_namespaces_ok T mods) ⇒
  (fn_allocs_ok_unit mods (NONE,constructor)) ⇒
  (mut = Payable ∨ tx.value = 0) ⇒
  (initial_immutables (type_env_all_modules mods) mods = SOME imms) ⇒
  (am0 =
        am with
        <|immutables updated_by CONS (tx.target,imms);
          exports updated_by CONS (tx.target,exps)|>) ⇒
  (evaluate_module_constants_trace
          (deploy_evaluation_context_mods mods am tx) am0 tx.target
          (constants_order mods) = (SOME am_c,[])) ⇒
  (am_c = am0 with immutables := am_c.immutables) ⇒
  (es0 =
        initial_state am_c [scope] with
        accounts := accounts_after_transfer tx am.accounts) ⇒
  (∀orc gs res st.
          eval_stmts (deploy_evaluation_context_mods mods am tx) raw_body
            (es0 with <|outcomes := orc; gas_obs := gs|>) = (res,st) ⇒
          load_contract_trace orc gs am tx mods exps =
          ((case res of
              INL v1 =>
                INL
                  (finalize_pending_deletions
                     (abstract_machine_from_state am_c.sources am_c.exports
                        am_c.layouts st with
                      sources updated_by CONS (tx.target,mods)),st.requests)
            | INR (Error v6) => INR (Error v6)
            | INR (AssertException v7) => INR (AssertException v7)
            | INR BreakException => INR BreakException
            | INR ContinueException => INR ContinueException
            | INR (ReturnException v) =>
              (case safe_cast NoneTV v of
                 NONE => INR (Error (TypeError "ext cast ret"))
               | SOME v =>
                 INL
                   (finalize_pending_deletions
                      (abstract_machine_from_state am_c.sources am_c.exports
                         am_c.layouts st with
                       sources updated_by CONS (tx.target,mods)),st.requests))
            | INR HaltException =>
              INL
                (finalize_pending_deletions
                   (abstract_machine_from_state am_c.sources am_c.exports
                      am_c.layouts st),st.requests)),st.storage_trace)) ⇒
  (Abbrev
          (ce_before_registration =
           cpkg0 with
           ce_imm_alloca := if imm_len_mods mods > 0 then SOME imm else NONE)) ⇒
  (cpkg6 = subst_consts_stmts_mods (consts_env_mods mods) raw_body) ⇒
  (cpkg7 = NoneT) ⇒
  (fn_allocs_ok_unit mods
          (NONE,mut,F,F,"__init__",src_args,[],NoneT,
           subst_consts_stmts_mods (consts_env_mods mods) raw_body)) ⇒
  (set_constructor_package_target rpolicy.rpol_target
          (package_constructor_unit mods T (K global_nonreentrant_slot)
             (mut,F,F,"__init__",src_args,[],NoneT,
              subst_consts_stmts_mods (consts_env_mods mods) raw_body)) =
        (cpkg0,cpkg1,mut = Payable,F,global_nonreentrant_slot,T,
         subst_consts_stmts_mods (consts_env_mods mods) raw_body,NoneT)) ⇒
  (ce_before_registration =
        cpkg0 with
        ce_imm_alloca := if imm_len_mods mods > 0 then SOME imm else NONE) ⇒
  (cpkg1 = build_positional_args ce_before_registration src_args) ⇒
  (LENGTH avs = LENGTH src_args) ⇒
  (ALL_DISTINCT (MAP FST src_args)) ⇒
  (has_types
          (vyper_to_abi_types (type_env_all_modules mods) (MAP SND src_args))
          avs) ⇒
  (EVERY
          (λa.
             ∃off.
               FLOOKUP ce_before_registration.ce_vars (FST a) =
               SOME
                 (MemLoc off (type_memory_bytes ce_before_registration (SND a))))
          src_args) ⇒
  (EVERY
          (λa.
             type_memory_bytes ce_before_registration (SND a) < dimword (:256))
          src_args) ⇒
  (∀func initial.
          local_ptrs_rel func ce_before_registration [scope] initial) ⇒
  (∀i. i < LENGTH src_args ⇒
            ∃entry.
              lookup_scopes (FST src_args❲i❳) [scope] = SOME entry ∧
              val_wf entry.type entry.value ∧
              type_memory_size entry.type ≤
              type_memory_bytes ce_before_registration (SND src_args❲i❳) ∧
              abi_decoder_coherent ce_before_registration
                (type_env_all_modules mods)
                ce_before_registration.ce_struct_fields (SND src_args❲i❳)
                entry.type ∧
              abi_decoder_metadata ce_before_registration
                (type_env_all_modules mods) (SND src_args❲i❳) entry.type
                (type_to_abi_dec_info ce_before_registration.ce_struct_fields
                   ce_before_registration (SND src_args❲i❳)) avs❲i❳ entry.value) ⇒
  (vs.vs_call_ctx.cc_callvalue = n2w tx.value) ⇒
  (vs.vs_code = tx.code) ⇒
  (vs.vs_data_section = args_bytes) ⇒
  (fn_has_code (initial_compile_state "__deploy") st1 fn) ⇒
  (fn_has_code st1 st2 fn) ⇒
  (∀vi.
          raw_variant fmp vi vs ⇒
          ∃t. fresh_vars_wrt st1 t ∧ ¬t.vs_halted ∧
              t.vs_current_bb = st1.cs_current_bb ∧
              t.vs_inst_idx = LENGTH st1.cs_current_insts ∧
              eval_operand imm t = SOME 0w ∧ vars_pc_only vi t ∧
              gas_path deploy_unit.cu_context fn
                (vi with
                 <|vs_prev_bb := NONE; vs_current_bb := "__deploy";
                   vs_inst_idx := 0|>) 0 (OK t)) ⇒
  (gas_readings_rel (gas_readings es)
         (λgs.
            deploy_storage_ok_mods mods exps am tx os gs ⇒
            deploy_source_exempt_mods mods
              (load_contract (SOME os) gs am tx mods exps) ∨
            ∃fuel.
              o1_lowered_inv deploy_out.po_unit.cu_context vs ∧
              code_end_offset_ok (raw_reachable vs)
                deploy_out.po_unit.cu_context ∧
              deploy_post gs
                (run_context fuel deploy_out.po_unit.cu_context vs)))
``;

(* The same with the third disjunct; the run case is parenthesised so the
   new disjunct sits outside its binder. *)
val lifted_new = ``
  (fin ∈ accepted_finalizers) ⇒
  (compile_vyper_mods fin policy mods exps = SOME (deploy_bc,runtime_bc)) ⇒
  (deploy_typing_ok_mods mods exps am tx) ⇒
  (deploy_state_rel_mods mods exps deploy_bc am tx es) ⇒
  (LENGTH (call_trace es) < 2 ** 64) ⇒
  (resolve_o1_policy policy = SOME rpolicy) ⇒
  (lower_vyper_runtime_unit_mods mods exps rpolicy = SOME runtime_unit) ⇒
  ((λrpolicy unit.
          run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit)
         rpolicy runtime_unit = SOME runtime_out) ⇒
  (runtime_out.po_final_assembly = rpolicy.rpol_final_assembly) ⇒
  (finalize_codegen fin rpolicy runtime_out.po_unit = SOME runtime_bc) ⇒
  (lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc =
       SOME deploy_unit) ⇒
  ((λrpolicy unit.
          run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit)
         rpolicy deploy_unit = SOME deploy_out) ⇒
  (deploy_out.po_final_assembly = rpolicy.rpol_final_assembly) ⇒
  (finalize_codegen fin rpolicy deploy_out.po_unit = SOME deploy_bc) ⇒
  (check_contract T am.layouts tx.target mods = SOME deploy_art) ⇒
  (exports_ok am.layouts tx.target mods exps) ⇒
  (machine_well_typed am) ⇒
  (call_tx_well_typed tx) ⇒
  (check_contract F am.layouts tx.target mods = SOME runtime_art) ⇒
  (o1_source_unit_ok deploy_unit) ⇒
  (unit_entry_no_params deploy_unit) ⇒
  (lowering_context_ok deploy_unit.cu_context) ⇒
  (unit_defs_reach_uses deploy_unit) ⇒
  (EVERY (λfn. fn.fn_eom = NONE) deploy_unit.cu_context.ctx_functions) ⇒
  (unit_fmp_unsealed deploy_unit) ⇒
  (deploy_unit.cu_context.ctx_global_reserved =
       if imm_len_mods mods = 0 then [] else [(0,imm_len_mods mods)]) ⇒
  (o1_pipeline rpolicy deploy_unit = SOME deploy_out) ⇒
  (unit_shape_ok deploy_out.po_unit) ⇒
  (deploy_unit.cu_data_segment =
       [<|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>]) ⇒
  (deploy_out.po_unit.cu_data_segment =
       pre ⧺
       [<|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>]) ⇒
  (∀fn inst.
         MEM fn deploy_unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
         source_inst_ok ({"code_end"},T) inst) ⇒
  (label_flow_own_ok deploy_unit.cu_context) ⇒
  (∀fn inst.
         MEM fn deploy_unit.cu_context.ctx_functions ∧ MEM inst (fn_insts fn) ⇒
         ¬MEM (Label "code_end") inst.inst_operands) ⇒
  (label_flow_own_ok deploy_out.po_unit.cu_context) ⇒
  (sym_unit_static_ok deploy_out.po_unit) ⇒
  (codegen_ready deploy_out.po_unit.cu_context) ⇒
  (runtime_bc ≠ []) ⇒
  (¬∃t. runtime_bc = 239w::t) ⇒
  (run_call es = SOME (r,es')) ⇒
  (¬creation_resource_starved es r es') ⇒
  (codegen_assembly rpolicy deploy_out.po_unit = SOME prog) ⇒
  (generate_context_plan deploy_out.po_unit.cu_context = SOME cplan) ⇒
  (assembly_target_safe rpolicy.rpol_target prog) ⇒
  (asm_symbols_ok prog) ⇒
  (prog =
       execute_plan cplan.cp_initial_fmp (context_plan_ops cplan) ⧺
       data_segment_asm deploy_out.po_unit.cu_data_segment ⧺
       [AsmDataHeader "code_end"]) ⇒
  (fin rpolicy prog = SOME prog') ⇒
  (assembly_target_safe rpolicy.rpol_target prog') ⇒
  (deploy_bc = assemble prog') ⇒
  (asm_static_wf prog) ⇒
  (FLOOKUP (lo_reloc prog prog') "code_end" =
       SOME (LENGTH (assemble prog'))) ⇒
  (LENGTH (assemble prog') < 65536) ⇒
  (prog =
       pre' ⧺
       [AsmDataHeader "runtime_begin"; AsmDataItem runtime_bc;
        AsmDataHeader "code_end"]) ⇒
  (FLOOKUP (lo_reloc prog prog') "runtime_begin" = SOME off) ⇒
  (DROP off (assemble prog') = runtime_bc) ⇒
  (off ≤ LENGTH (assemble prog')) ⇒
  (off < dimword (:256)) ⇒
  (cplan.cp_initial_fmp < 2 ** 254) ⇒
  (assemble prog' ≠ []) ⇒
  (Abbrev
         (vs =
          opt_entry_state_own prog prog' cplan es with
          vs_alloca_next := imm_len_mods mods)) ⇒
  (deploy_state_rel_mods mods exps (assemble prog') am tx es) ⇒
  (tx with code := vs.vs_code = tx) ⇒
  (fmp_variant_room (SOME fmp) deploy_out.po_unit.cu_context
      (opt_entry_state_own prog prog' cplan es)) ⇒
  (w2n fmp < 2 ** 254) ⇒
  (imm_len_mods mods + unit_alloca_budget deploy_unit.cu_context +
       32 * ctx_dload_count deploy_unit.cu_context ≤ w2n fmp) ⇒
  (w2n (opt_entry_state_own prog prog' cplan es).vs_initial_fmp ≤ w2n fmp) ⇒
  (imm_len_mods mods < dimword (:256)) ⇒
  (fixed_region_reserved (imm_len_mods mods) deploy_unit.cu_context) ⇒
  (reserved_intervals_wf deploy_unit.cu_context.ctx_global_reserved) ⇒
  (vs.vs_code = assemble prog' ⧺ vs.vs_data_section) ⇒
  (codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
         (entry_asm_state vs (shadow_head es))) ⇒
  (asm_frame_rel prog' vs.vs_data_section (shadow_head es)
         (entry_asm_state vs (shadow_head es)) (shadow_head es)) ⇒
  (es.contexts = (ctxt,rb)::rest) ⇒
  (wf_state es) ⇒
  (returndata_bounded es) ⇒
  (balance_bounded (tops 2 256) es) ⇒
  (es.msdomain = Collect d) ⇒
  (account_empty (lookup_account tx.target es.originalAccounts)) ⇒
  (ctxt.jumpDest = NONE) ⇒
  (¬ctxt.msgParams.static) ⇒
  (ctxt.msgParams.outputTo = Code tx.target) ⇒
  (ctxt.msgParams.code = assemble prog' ⧺ args_bytes) ⇒
  (tx.code = ctxt.msgParams.code) ⇒
  (ctxt.msgParams.parsed =
       parse_code 0 FEMPTY (assemble prog' ⧺ args_bytes)) ⇒
  (buffer_to_list ctxt.msgParams.data = []) ⇒
  (tx.calldata = []) ⇒
  (constructor_args_encode_mods mods tx args_bytes) ⇒
  (ctxt.pc = 0) ⇒
  (ctxt.stack = []) ⇒
  (ctxt.logs = []) ⇒
  (ctxt.returnData = []) ⇒
  (buffer_to_list ctxt.memory = []) ⇒
  (value_transfer_ok tx am.accounts) ⇒
  (es.rollback.accounts = accounts_after_transfer tx am.accounts) ⇒
  (es.rollback.tStorage = am.tStorage) ⇒
  (am.logs = []) ⇒
  (es.rollback.toDelete = am.pending_deletions) ⇒
  (ctxt.msgParams.caller = tx.sender) ⇒
  (ctxt.msgParams.callee = tx.target) ⇒
  (ctxt.msgParams.value = tx.value) ⇒
  (tx_block_fields_rel tx es.txParams) ⇒
  (tx.function_name = "__init__") ⇒
  (¬tx.is_static) ⇒
  (tx.created_in_tx) ⇒
  (ALOOKUP am.sources tx.target = NONE) ⇒
  (ALOOKUP mods NONE ≠ NONE) ⇒
  (layouts_agree_mods mods exps am tx) ⇒
  (run_call (shadow_head es) = SOME (sr,sg)) ⇒
  (¬frame_resource_starved (shadow_head es) sr sg) ⇒
  (asm_frame_rel_tail [] prog' vs.vs_data_section (shadow_head es)
          (entry_asm_state vs (shadow_head es)) (shadow_head es)) ⇒
  (gas_readings (shadow_head es) = gas_readings es) ⇒
  (o1_initial_state_ok vs) ⇒
  (¬vs.vs_call_ctx.cc_static) ⇒
  (vs.vs_initial_fmp = n2w cplan.cp_initial_fmp) ⇒
  (vs.vs_fmp = vs.vs_initial_fmp) ⇒
  (vs.vs_alloca_next = imm_len_mods mods) ⇒
  (vs.vs_outcomes = os) ⇒
  (vs.vs_gas_readings = gas_readings es) ⇒
  (fmp_variant_room (SOME fmp) deploy_out.po_unit.cu_context vs) ⇒
  (fin = K SOME ⇒
        initial_ctx_rel cplan prog deploy_out.po_unit.cu_context vs
          (shadow_head es)) ⇒
  (∀fuel.
          o1_lowered_inv deploy_out.po_unit.cu_context vs ∧
          code_end_offset_ok (raw_reachable vs) deploy_out.po_unit.cu_context ⇒
          venom_frame_rel (shadow_head es) sr sg
            (run_context fuel deploy_out.po_unit.cu_context vs)) ⇒
  (Abbrev (os = MAP SND (call_trace es))) ⇒
  (Abbrev
          (deploy_post =
           (λgs res.
              case (load_contract (SOME os) gs am tx mods exps,res) of
                (INL v6,OK v15) => F
              | (INL (installed,rqs),Halt post) =>
                accounts_agree
                  (storage_trace_horizon
                     (SND (load_contract_trace (SOME os) gs am tx mods exps)))
                  tx.target installed.accounts
                  (process_deletions post.vs_pending_deletions
                     (if ALOOKUP installed.sources tx.target = NONE then
                        post.vs_accounts
                      else
                        update_account tx.target
                          (lookup_account tx.target post.vs_accounts with
                           code :=
                             (lookup_account tx.target installed.accounts).code)
                          post.vs_accounts)) ∧
                transient_agree
                  (storage_trace_horizon
                     (SND (load_contract_trace (SOME os) gs am tx mods exps)))
                  tx.target installed.tStorage post.vs_transient ∧
                installed.logs = post.vs_logs ∧
                LIST_REL
                  (request_agree
                     (storage_trace_horizon
                        (SND (load_contract_trace (SOME os) gs am tx mods exps)))
                     tx.target) rqs post.vs_requests ∧
                if ALOOKUP installed.sources tx.target = NONE then
                  post.vs_returndata = [] ∧
                  MEM tx.target post.vs_pending_deletions
                else
                  ∃section.
                    post.vs_returndata = runtime_bc ⧺ section ∧
                    immutables_section_rel_mods mods
                      (account_immutables installed tx.target) section
              | (INL v6,Abort v17 v18) => F
              | (INL v6,IntRet v19 v20) => F
              | (INL v6,Error v21) => F
              | (INR v7,OK v33) => F
              | (INR v7,Halt v34) => F
              | (INR (Error e),Abort a v36) =>
                ∀d. e = RevertData d ⇒ a = Revert_abort ∧ v36.vs_returndata = d
              | (INR (AssertException msg),Abort Revert_abort v36) => T
              | (INR (AssertException msg),Abort ExHalt_abort v36) =>
                msg = "UNREACHABLE"
              | (INR BreakException,Abort a v36) => F
              | (INR ContinueException,Abort a v36) => F
              | (INR (ReturnException v45),Abort a v36) => F
              | (INR HaltException,Abort a v36) => F
              | (INR v7,IntRet v37 v38) => F
              | (INR v7,Error v39) => F))) ⇒
  (classify_functions_unit mods exps =
        (exts,ints,fb,SOME constructor,imp_ctors)) ⇒
  (ALOOKUP mods NONE = SOME tops') ⇒
  (MEM (FunctionDecl Deploy mut F F "__init__" src_args [] NoneT raw_body)
          tops') ⇒
  (mut ≠ Pure) ⇒
  (mut ≠ View) ⇒
  (lookup_function NONE "__init__" Deploy tops' =
        SOME (mut,F,src_args,[],NoneT,raw_body)) ⇒
  (constructor =
        (mut,F,F,"__init__",src_args,[],NoneT,
         subst_consts_stmts_mods (consts_env_mods mods) raw_body)) ⇒
  (LENGTH tx.args = LENGTH src_args) ⇒
  (set_constructor_package_target rpolicy.rpol_target
          (package_constructor_unit mods T (K global_nonreentrant_slot)
             constructor) =
        (cpkg0,cpkg1,mut = Payable,F,global_nonreentrant_slot,T,cpkg6,cpkg7)) ⇒
  (run_deploy_lowering T rpolicy runtime_bc (imm_len_mods mods) cpkg1 0
          internals cpkg0 cpkg6 (mut = Payable) F global_nonreentrant_slot T
          "__deploy" = SOME deploy_unit) ⇒
  (cpkg0.ce_nonreentrant = (F,global_nonreentrant_slot,T,F)) ⇒
  (Abbrev
          (internals =
           MAP
             (set_internal_package_target rpolicy.rpol_target ∘
              package_internal_fn_unit mods T (K global_nonreentrant_slot) T
                (imm_len_mods mods))
             (order_internals_unit
                (deploy_internal_order_unit (SOME constructor)
                   (ints ⧺ imp_ctors)) (ints ⧺ imp_ctors)))) ⇒
  (EVERY (λd. internal_label_ok (FST d))
          (internal_fn_descriptors internals)) ⇒
  ((if mut = Payable then comp_return ()
         else
           do
             cv <- emit_op CALLVALUE [];
             v <- emit_op ISZERO [cv];
             emit_void ASSERT [v]
           od) (initial_compile_state "__deploy") = ((),st_pay)) ⇒
  ((if imm_len_mods mods > 0 then
           do
             r <- compile_fixed_region_with_id (imm_len_mods mods);
             comp_return (SND r).buf_operand
           od
         else comp_return (Lit 0w)) st_pay = (imm,st1)) ⇒
  (compile_register_constructor_args ce_before_registration cpkg1 0 0 st1 =
        (ce1,st2)) ⇒
  ((if F then compile_nonreentrant_lock global_nonreentrant_slot T F
         else comp_return ()) st2 = ((),st2)) ⇒
  (fresh_label "ctor_exit" st2 = (exit_lbl,sa)) ⇒
  (compile_stmts ctor_ce NoLoop NoneT cpkg6 sa = ((),sb)) ⇒
  ((if block_is_terminated sb then comp_return ()
         else emit_inst JMP [Label exit_lbl] []) sb = ((),sj)) ⇒
  (new_block exit_lbl sj = (old_bb,st_exit)) ⇒
  ((if F then compile_nonreentrant_unlock global_nonreentrant_slot T F
         else comp_return ()) st_exit = ((),st_epilogue)) ⇒
  (compile_constructor_epilogue (LENGTH runtime_bc) (imm_len_mods mods)
          imm st_epilogue = ((),st_final)) ⇒
  (lookup_function "__deploy" deploy_unit.cu_context.ctx_functions =
        SOME fn) ⇒
  (fn_entry_label fn = SOME "__deploy") ⇒
  (fn_inst_ids_distinct fn) ⇒
  (fn_has_code (initial_compile_state "__deploy") st_pay fn) ⇒
  (fn_has_code (initial_compile_state "__deploy") sa fn) ⇒
  (fn_has_code sa sb fn) ⇒
  (fn_has_code sb sj fn) ⇒
  (fn_has_code st_exit st_final fn) ⇒
  (¬(mut ≠ Payable ∧ tx.value ≠ 0)) ⇒
  (Abbrev (ctor_ce = ce1 with ce_ctor_exit_label := SOME exit_lbl)) ⇒
  (run_deploy_lowering T rpolicy runtime_bc (imm_len_mods mods) cpkg1 0
          (MAP gas_shadow_internal_package internals) (gas_shadow_env T cpkg0)
          (MAP gas_shadow_stmt cpkg6) (mut = Payable) F
          global_nonreentrant_slot T "__deploy" = SOME shadow_unit) ⇒
  (gas_shadow_context deploy_unit.cu_context shadow_unit.cu_context) ⇒
  (gas_shadow_function fn shadow_fn) ⇒
  (MEM shadow_fn shadow_unit.cu_context.ctx_functions) ⇒
  (compile_stmts (gas_shadow_env T ctor_ce) NoLoop NoneT
          (MAP gas_shadow_stmt cpkg6) sa = ((),shadow_sb)) ⇒
  (gas_shadow_state sa sa) ⇒
  (gas_shadow_state sb shadow_sb) ⇒
  (fn_has_code sa shadow_sb shadow_fn) ⇒
  (immutable_section_layout_mods mods ctor_ce) ⇒
  (ctor_ce.ce_module = NONE) ⇒
  (ctor_ce.ce_is_ctor) ⇒
  (shadow_body_inv_mods mods exps deploy_unit.cu_context
          shadow_unit.cu_context) ⇒
  (es.contexts = (ctxt',rb')::rest') ⇒
  (es.msdomain = Collect d') ⇒
  (ctxt'.jumpDest = NONE) ⇒
  (¬ctxt'.msgParams.static) ⇒
  (ctxt'.msgParams.outputTo = Code tx.target) ⇒
  (ctxt'.msgParams.code = assemble prog' ⧺ args_bytes') ⇒
  (tx.code = ctxt'.msgParams.code) ⇒
  (ctxt'.msgParams.parsed =
        parse_code 0 FEMPTY (assemble prog' ⧺ args_bytes')) ⇒
  (buffer_to_list ctxt'.msgParams.data = []) ⇒
  (constructor_args_encode_mods mods tx args_bytes') ⇒
  (ctxt'.pc = 0) ⇒
  (ctxt'.stack = []) ⇒
  (ctxt'.logs = []) ⇒
  (ctxt'.returnData = []) ⇒
  (buffer_to_list ctxt'.memory = []) ⇒
  (ctxt'.msgParams.caller = tx.sender) ⇒
  (ctxt'.msgParams.callee = tx.target) ⇒
  (ctxt'.msgParams.value = tx.value) ⇒
  (bind_arguments (type_env_all_modules mods) src_args tx.args =
        SOME scope) ⇒
  (vyper_to_abi_list (type_env_all_modules mods) (MAP SND src_args)
          tx.args = SOME avs) ⇒
  (args_bytes =
        enc_tuple
          (head_lengths
             (vyper_to_abi_types (type_env_all_modules mods) (MAP SND src_args))
             0) 0
          (vyper_to_abi_types (type_env_all_modules mods) (MAP SND src_args))
          avs [] []) ⇒
  (params_ok (type_env_all_modules mods) src_args) ⇒
  (contract_namespaces_ok T mods) ⇒
  (fn_allocs_ok_unit mods (NONE,constructor)) ⇒
  (mut = Payable ∨ tx.value = 0) ⇒
  (initial_immutables (type_env_all_modules mods) mods = SOME imms) ⇒
  (am0 =
        am with
        <|immutables updated_by CONS (tx.target,imms);
          exports updated_by CONS (tx.target,exps)|>) ⇒
  (evaluate_module_constants_trace
          (deploy_evaluation_context_mods mods am tx) am0 tx.target
          (constants_order mods) = (SOME am_c,[])) ⇒
  (am_c = am0 with immutables := am_c.immutables) ⇒
  (es0 =
        initial_state am_c [scope] with
        accounts := accounts_after_transfer tx am.accounts) ⇒
  (∀orc gs res st.
          eval_stmts (deploy_evaluation_context_mods mods am tx) raw_body
            (es0 with <|outcomes := orc; gas_obs := gs|>) = (res,st) ⇒
          load_contract_trace orc gs am tx mods exps =
          ((case res of
              INL v1 =>
                INL
                  (finalize_pending_deletions
                     (abstract_machine_from_state am_c.sources am_c.exports
                        am_c.layouts st with
                      sources updated_by CONS (tx.target,mods)),st.requests)
            | INR (Error v6) => INR (Error v6)
            | INR (AssertException v7) => INR (AssertException v7)
            | INR BreakException => INR BreakException
            | INR ContinueException => INR ContinueException
            | INR (ReturnException v) =>
              (case safe_cast NoneTV v of
                 NONE => INR (Error (TypeError "ext cast ret"))
               | SOME v =>
                 INL
                   (finalize_pending_deletions
                      (abstract_machine_from_state am_c.sources am_c.exports
                         am_c.layouts st with
                       sources updated_by CONS (tx.target,mods)),st.requests))
            | INR HaltException =>
              INL
                (finalize_pending_deletions
                   (abstract_machine_from_state am_c.sources am_c.exports
                      am_c.layouts st),st.requests)),st.storage_trace)) ⇒
  (Abbrev
          (ce_before_registration =
           cpkg0 with
           ce_imm_alloca := if imm_len_mods mods > 0 then SOME imm else NONE)) ⇒
  (cpkg6 = subst_consts_stmts_mods (consts_env_mods mods) raw_body) ⇒
  (cpkg7 = NoneT) ⇒
  (fn_allocs_ok_unit mods
          (NONE,mut,F,F,"__init__",src_args,[],NoneT,
           subst_consts_stmts_mods (consts_env_mods mods) raw_body)) ⇒
  (set_constructor_package_target rpolicy.rpol_target
          (package_constructor_unit mods T (K global_nonreentrant_slot)
             (mut,F,F,"__init__",src_args,[],NoneT,
              subst_consts_stmts_mods (consts_env_mods mods) raw_body)) =
        (cpkg0,cpkg1,mut = Payable,F,global_nonreentrant_slot,T,
         subst_consts_stmts_mods (consts_env_mods mods) raw_body,NoneT)) ⇒
  (ce_before_registration =
        cpkg0 with
        ce_imm_alloca := if imm_len_mods mods > 0 then SOME imm else NONE) ⇒
  (cpkg1 = build_positional_args ce_before_registration src_args) ⇒
  (LENGTH avs = LENGTH src_args) ⇒
  (ALL_DISTINCT (MAP FST src_args)) ⇒
  (has_types
          (vyper_to_abi_types (type_env_all_modules mods) (MAP SND src_args))
          avs) ⇒
  (EVERY
          (λa.
             ∃off.
               FLOOKUP ce_before_registration.ce_vars (FST a) =
               SOME
                 (MemLoc off (type_memory_bytes ce_before_registration (SND a))))
          src_args) ⇒
  (EVERY
          (λa.
             type_memory_bytes ce_before_registration (SND a) < dimword (:256))
          src_args) ⇒
  (∀func initial.
          local_ptrs_rel func ce_before_registration [scope] initial) ⇒
  (∀i. i < LENGTH src_args ⇒
            ∃entry.
              lookup_scopes (FST src_args❲i❳) [scope] = SOME entry ∧
              val_wf entry.type entry.value ∧
              type_memory_size entry.type ≤
              type_memory_bytes ce_before_registration (SND src_args❲i❳) ∧
              abi_decoder_coherent ce_before_registration
                (type_env_all_modules mods)
                ce_before_registration.ce_struct_fields (SND src_args❲i❳)
                entry.type ∧
              abi_decoder_metadata ce_before_registration
                (type_env_all_modules mods) (SND src_args❲i❳) entry.type
                (type_to_abi_dec_info ce_before_registration.ce_struct_fields
                   ce_before_registration (SND src_args❲i❳)) avs❲i❳ entry.value) ⇒
  (vs.vs_call_ctx.cc_callvalue = n2w tx.value) ⇒
  (vs.vs_code = tx.code) ⇒
  (vs.vs_data_section = args_bytes) ⇒
  (fn_has_code (initial_compile_state "__deploy") st1 fn) ⇒
  (fn_has_code st1 st2 fn) ⇒
  (∀vi.
          raw_variant fmp vi vs ⇒
          ∃t. fresh_vars_wrt st1 t ∧ ¬t.vs_halted ∧
              t.vs_current_bb = st1.cs_current_bb ∧
              t.vs_inst_idx = LENGTH st1.cs_current_insts ∧
              eval_operand imm t = SOME 0w ∧ vars_pc_only vi t ∧
              gas_path deploy_unit.cu_context fn
                (vi with
                 <|vs_prev_bb := NONE; vs_current_bb := "__deploy";
                   vs_inst_idx := 0|>) 0 (OK t)) ⇒
  (gas_readings_rel (gas_readings es)
         (λgs.
            deploy_storage_ok_mods mods exps am tx os gs ⇒
            deploy_source_exempt_mods mods
              (load_contract (SOME os) gs am tx mods exps) ∨
            (∃fuel.
              o1_lowered_inv deploy_out.po_unit.cu_context vs ∧
              code_end_offset_ok (raw_reachable vs)
                deploy_out.po_unit.cu_context ∧
              deploy_post gs
                (run_context fuel deploy_out.po_unit.cu_context vs)) ∨
            ∃exc. load_contract (SOME os) gs am tx mods exps = INR exc ∧
              exception_outcome_rel exc es r es'))
``;

fun is_goal t = is_comb t andalso
  (case strip_comb t of (c, [_, f]) => same_const c ``gas_readings_rel`` andalso is_abs f
                      | _ => false);
val goal = case find_terms is_goal lifted_old of [g] => g | _ => raise Fail "goal not as read";
val (gs, goal_body) = dest_abs (rand goal);
val (storage_ok, old_disj) = dest_imp goal_body;
val (exempt, run_case) = dest_disj old_disj;
val () = if is_exists run_case then () else raise Fail "run case not as read";
val excuse = ``?exc. load_contract (SOME os) gs am tx mods exps = INR exc /\
                     exception_outcome_rel exc es r es'``;
val () = if all (fn v => tmem v (gs :: free_vars lifted_old)) (free_vars excuse) then ()
         else raise Fail "the new disjunct names a variable the statement does not have";
val new_goal = mk_comb (rator goal,
  mk_abs (gs, mk_imp (storage_ok, list_mk_disj [exempt, run_case, excuse])));
val new_goal_lit = case find_terms is_goal lifted_new of [g] => g | _ => raise Fail "new goal";
val () = if aconv new_goal_lit new_goal andalso
            aconv (subst [new_goal_lit |-> goal] lifted_new) lifted_old
         then print "ONLY THE PER-FILLING GOAL MOVES, AS DERIVED\n" else raise Fail "more than the goal moved";
val () = print_text "deploy arm: per-filling goal, OLD" (close_tm goal);
val () = print_text "deploy arm: per-filling goal, NEW" (close_tm new_goal);

fun tyvars_line label t =
  print (label ^ ": " ^ (case type_vars_in_term t of
      [] => "NO TYPE VARIABLES"
    | tvs => "TYPE VARIABLES " ^ String.concatWith " " (map type_to_string tvs) ^ " AT " ^
             String.concatWith ", " (map (fn v => term_to_string v ^ " : " ^ type_to_string (type_of v))
               (filter (fn v => not (null (type_vars (type_of v))))
                 (op_mk_set aconv (find_terms (fn x => is_var x orelse is_const x) t))))) ^ "\n");
val () = List.app (uncurry tyvars_line)
  [("lifted_old", lifted_old), ("lifted_new", lifted_new)];
