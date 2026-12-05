(* Replay the selected creation frame and settle its code deposit. *)
Theory ctorDeployFrame
Ancestors
  ctorDeployDefs deployFrameReplay codegenCorrectness e2eDeployFrame
  frameOutcome vfmRunCall vfmState passSimulationDefs e2eDeployDefs accountsRelProps
  frameGas venomRunBounded e2eComposition
  codegenAsmProgOk frameRunRaises frameStep ctorDeployEntry immutableSectionRel
  unitMemInv ctxLookupAgree stepWriteFootprintBase contextCodegenRel
  o1PassContract venomPipelineDriverProps venomWf venomInst vyperInterpreter
  relation vfmExecution vfmExecutionProp vfmContext vfmHandleStep vfmRunFrame
  vfmStepLength vfmSameFrame vfmStoragePredicates vfmDecreasesGas
  e2eDefs callTrace linkedDeployGasTail

Theorem deploy_shadow_run_not_starved:
  wf_state es /\ es.contexts = (ctxt,rb)::rest /\
  ctxt.msgParams.outputTo = Code a /\
  run_call es = SOME (r,es') /\
  ~creation_resource_starved es r es' ==>
  ?sr sg. run_call (shadow_head es) = SOME (sr,sg) /\
    ~frame_resource_starved (shadow_head es) sr sg
Proof
  strip_tac >>
  qspec_then `shadow_head es` (qx_choosel_then [`sr`,`sg`] assume_tac)
    run_call_total >>
  qexistsl_tac [`sr`,`sg`] >> simp[] >>
  strip_tac >> gvs[frame_resource_starved_def] >>
  drule_all deploy_shadow_exception >> strip_tac >>
  gvs[creation_resource_starved_def] >> metis_tac[]
QED

Theorem deploy_venom_frame:
  !H tops runtime_bc deploy_bc am tx es src res.
    deploy_state_rel tops deploy_bc am tx es /\
    runtime_bc <> [] /\ ~(?t. runtime_bc = 0xEFw :: t) /\
    deploy_venom_result_rel H tops runtime_bc tx src res /\
    (?r g. run_call (shadow_head es) = SOME (r,g) /\
           (frame_resource_starved (shadow_head es) r g \/
            venom_frame_rel (shadow_head es) r g res))
    ==>
    ?r es'. run_call es = SOME (r,es') /\
      (creation_resource_starved es r es' \/
       deploy_result_rel H tops runtime_bc tx es r es' src)
Proof
  rpt strip_tac >>
  `log_entry_corresponds (compiled_event_info tops) (type_env tops) tx.target = $=` by
    simp[FUN_EQ_THM, e2eDefsTheory.log_entry_corresponds_def] >>
  `wf_state es /\ ?entry rb rest. es.contexts = (entry,rb)::rest /\
      entry.msgParams.outputTo = Code tx.target` by gvs[deploy_state_rel_def] >>
  pop_assum strip_assume_tac >>
  `call_requests (shadow_head es) = call_requests es` by
    simp[callTraceTheory.call_requests_def, callTraceTheory.call_trace_def,
         shadow_head_frame_obs] >>
  qpat_x_assum `deploy_state_rel _ _ _ _ _` kall_tac
  >- (gvs[frame_resource_starved_def] >>
      drule_all deploy_shadow_exception >> strip_tac >>
      first_assum (irule_at (Pos hd)) >>
      simp[creation_resource_starved_def] >> metis_tac[]) >>
  namedCases_on `res` ["st","ss","ab st","ret st","msg"] >> gvs[venom_frame_rel_def]
  >~ [`Halt ss`]
  >- (`case ss.vs_returndata of [] => T | h::_ => h <> n2w 0xef` by
        (Cases_on `src` >> gvs[deploy_venom_result_rel_def] >>
         PairCases_on `x` >> Cases_on `ALOOKUP x0.sources tx.target = NONE` >>
         Cases_on `runtime_bc` >> gvs[deploy_venom_result_rel_def]) >>
      drule_all deploy_shadow_halt >> strip_tac >>
      first_assum (irule_at (Pos hd)) >> simp[] >>
      Cases_on `src` >> gvs[deploy_venom_result_rel_def] >>
      PairCases_on `x` >>
      Cases_on `ALOOKUP x0.sources tx.target = NONE` >>
      gvs[deploy_venom_result_rel_def, initial_evaluation_context_def,
          e2eDefsTheory.logs_correspond_def, listTheory.LIST_REL_eq] >>
      simp[deploy_result_rel_def, e2eDefsTheory.effects_agree_def,
           lookup_account_def, update_account_def, combinTheory.APPLY_UPDATE_THM]
      >- (`process_deletions ss.vs_pending_deletions
             (update_account tx.target
                (lookup_account tx.target ss.vs_accounts with code := [])
                ss.vs_accounts) =
           process_deletions ss.vs_pending_deletions ss.vs_accounts` by
            (irule process_deletions_update_mem >> simp[]) >>
          fs[update_account_def, lookup_account_def]) >>
      gvs[lookup_account_def, update_account_def, combinTheory.APPLY_UPDATE_THM] >>
      rw[installed_code_rel_def] >> qexists_tac `section` >> simp[])
  >~ [`Abort ab st`]
  >- (Cases_on `src`
      >- (PairCases_on `x` >> Cases_on `ab` >>
          gvs[deploy_venom_result_rel_def]) >>
      Cases_on `ab` >> gvs[] >>
      drule_all deploy_shadow_exception >> strip_tac >>
      first_assum (irule_at (Pos hd)) >>
      `!out lgs. frame_outcome es r es' (SOME Reverted) out lgs ==>
         frame_raises es Reverted` by
        (rpt strip_tac >>
         `~vfmExecution$vfm_abort (SOME Reverted)` by simp[] >>
         drule_all_then ACCEPT_TAC run_call_frame_outcome_raises) >>
      Cases_on `y` >>
      gvs[deploy_venom_result_rel_def, deploy_result_rel_def,
          e2eDefsTheory.exception_outcome_rel_def] >>
      metis_tac[]) >>
  drule deploy_venom_result_rel_terminates >> simp[terminates_def]
QED

(* The constructor deposits its runtime code and immutable suffix. *)
Theorem deploy_frame_gas_tail:
  !H es ctxt rb rest tx tops runtime_bc src res r es'.
    es.contexts = (ctxt,rb)::rest /\ ctxt.msgParams.outputTo = Code tx.target /\
    wf_state es /\
    (!s op r s'. frame_inst_at (shadow_head es) s op /\ step_inst op s = (r,s') /\
       LENGTH s'.contexts = LENGTH s.contexts ==>
       r <> INR (SOME OutOfGas) /\
       code_deposit_cost * max_code_size <= frame_gas_left s') /\
    run_call (shadow_head es) = SOME (r,es') /\
    (frame_resource_starved (shadow_head es) r es' \/
     venom_frame_rel (shadow_head es) r es' res) /\
    ~deploy_source_exempt tops src /\ deploy_venom_result_rel H tops runtime_bc tx src res
    ==>
    ?r es'. run_call es = SOME (r,es') /\
      (frame_raises es OutOfGas ==> max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!p. res = Halt p ==> LENGTH p.vs_returndata <= LENGTH runtime_bc + imm_len tops` by
    (rpt strip_tac >> Cases_on `src` >> gvs[deploy_venom_result_rel_def] >>
     PairCases_on `x` >> gvs[deploy_venom_result_rel_def] >>
     Cases_on `ALOOKUP x0.sources tx.target = NONE` >> gvs[] >>
     drule immutables_section_rel_length >> simp[immSectionDeadTheory.imm_len_def]) >>
  drule deploy_venom_result_rel_terminates >> strip_tac >>
  `?r ghost exc out lgs. run_call (shadow_head es) = SOME (r,ghost) /\
     frame_outcome (shadow_head es) r ghost exc out lgs /\
     (exc = NONE ==> LENGTH out <= LENGTH runtime_bc + imm_len tops)` by
    (irule venom_frame_bounded_output >> qexists_tac `res` >> metis_tac[]) >>
  drule_all deploy_frame_gas_tail_bounded_output >> simp[]
QED

(* Reserve gas for depositing any runtime code within the size limit. *)
Theorem deploy_frame_gas_sufficient:
  !policy tops deploy_bc runtime_bc rpolicy dunit dout prog cplan fuel M.
    deploy_phases policy tops (deploy_bc, runtime_bc)
      (rpolicy, dunit, dout, prog, cplan) /\
    unit_shape_ok dout.po_unit
    ==>
    ?g. !g' am tx es Inv.
      g <= g' /\ wf_state es /\ deploy_typing_ok tops am tx /\
      deploy_state_rel tops deploy_bc am tx (add_frame_gas g' es) /\
      LENGTH (FST (HD (add_frame_gas g' es).contexts)).msgParams.code
        <= dimword(:256) DIV 2 /\
      codegen_context_obligations Inv dout.po_unit.cu_context cplan /\
      codegen_reachability_package Inv dout.po_unit.cu_context
        (deploy_entry_state prog cplan tops (add_frame_gas g' es)) /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
        dout.po_unit.cu_context
        (deploy_entry_state prog cplan tops (add_frame_gas g' es)) /\
      venom_run_bounded fuel M dout.po_unit.cu_context
        (deploy_entry_state prog cplan tops (add_frame_gas g' es)) /\
      (?H src vfuel.
         ~deploy_source_exempt tops src /\
         deploy_venom_result_rel H tops runtime_bc tx src
           (run_context vfuel dout.po_unit.cu_context
              (deploy_entry_state prog cplan tops (add_frame_gas g' es))))
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (frame_raises (add_frame_gas g' es) OutOfGas ==>
         max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt gen_tac >> strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
   o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
   codegen_assembly rpolicy dout.po_unit = SOME prog /\
   generate_context_plan dout.po_unit.cu_context = SOME cplan` by
    fs[deploy_phases_def] >>
  (* S7g's surplus, with the largest deposit's gas in reserve *)
  qspecl_then [`rpolicy`, `dout.po_unit`, `cplan`, `prog`, `fuel`, `M`,
               `code_deposit_cost * max_code_size`] mp_tac codegen_gas_surplus >>
  impl_tac >- fs[] >> disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  `?ctxt rb rest. (add_frame_gas g' es).contexts = (ctxt,rb)::rest /\
             ctxt.msgParams.outputTo = Code tx.target /\
             wf_state (add_frame_gas g' es)` by fs[deploy_state_rel_def] >>
  `shadow_head (add_frame_gas g' es) = add_frame_gas g' (shadow_head es)` by
    simp[shadow_head_add_frame_gas] >>
  `wf_state (shadow_head (add_frame_gas g' es))` by simp[shadow_head_wf_state] >>
  `g' <= frame_gas_left (shadow_head (add_frame_gas g' es))` by
    metis_tac[wf_state_frame_gas_left, shadow_head_wf_state] >>
  drule_all deploy_entry_state_ok >> strip_tac >>
  qabbrev_tac `vs = deploy_entry_state prog cplan tops (add_frame_gas g' es)` >>
  qabbrev_tac `sh = shadow_head (add_frame_gas g' es)` >>
  `!s op r s'. frame_inst_at sh s op /\ step_inst op s = (r, s') /\
               LENGTH s'.contexts = LENGTH s.contexts ==>
               r <> INR (SOME OutOfGas) /\
               code_deposit_cost * max_code_size <= frame_gas_left s'` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!g' Inv vs es s op r s'. _`
       (qspecl_then [`g'`, `Inv`, `vs`, `shadow_head es`, `s`, `op`, `r`, `s'`]
          mp_tac) >>
     qpat_x_assum `sh = add_frame_gas _ _` (assume_tac o GSYM) >>
     impl_tac >- fs[] >> simp[]) >>
  (* the shadowed frame's run, and how it ends *)
  qspecl_then [`vfuel`, `rpolicy`, `dout.po_unit`, `cplan`, `prog`, `Inv`,
               `vs`, `sh`] mp_tac codegen_correct >>
  impl_tac >- fs[] >>
  disch_then (qx_choosel_then [`r`, `es'`]
                (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qpat_x_assum `sh = add_frame_gas _ _` kall_tac >>
  qspecl_then [`H`, `add_frame_gas g' es`, `ctxt`, `rb`, `rest`, `tx`, `tops`, `runtime_bc`,
               `src`, `run_context vfuel dout.po_unit.cu_context vs`,
               `r`, `es'`] mp_tac deploy_frame_gas_tail >>
  impl_tac >- (fs[Abbr `sh`] >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem proceed_create_deploy_entry:
  proceed_create tx.sender tx.target tx.value tx.code gas factory = (INL (),es) /\
  factory.contexts = (parent,prb)::rest /\
  tx.sender <> tx.target /\ tx.value <> 0 /\
  tx.value <= (lookup_account tx.sender factory.rollback.accounts).balance /\
  (lookup_account tx.target factory.rollback.accounts).balance + tx.value < 2 ** 256 /\
  tx.calldata = [] /\ ~tx.is_static /\ ~tx.is_delegate /\ tx.created_in_tx /\
  tx_block_fields_rel tx factory.txParams /\
  factory.rollback.tStorage tx.target = empty_storage /\
  factory.rollback.tStorage tx.sender <> empty_storage ==>
  ?ctxt rb am.
    es.contexts = (ctxt,rb)::factory.contexts /\
    rb = factory.rollback with accounts updated_by (increment_nonce tx.sender) /\
    ctxt.msgParams.outputTo = Code tx.target /\
    frame_fresh ctxt /\ frame_tx_rel tx es ctxt /\
    am = metadata with <|
      accounts := increment_nonce tx.target (clear_storage tx.target rb.accounts);
      tStorage := rb.tStorage; pending_deletions := rb.toDelete; logs := [] |> /\
    world_rel am tx es /\
    (lookup_account tx.target am.accounts).storage = empty_storage /\
    am.tStorage tx.target = empty_storage /\
    am.tStorage tx.sender <> empty_storage /\
    depth_replay_rel (LENGTH factory.contexts) (Code tx.target) es
      (shadow_depth (LENGTH factory.contexts) es)
Proof
  strip_tac >>
  qpat_x_assum `proceed_create _ _ _ _ _ _ = _` mp_tac >>
  simp[proceed_create_def, get_rollback_def, get_original_def, set_original_def,
       push_context_def, update_accounts_def, bind_def, ignore_bind_def, return_def] >>
  strip_tac >> gvs[] >>
  simp[frame_fresh_def, frame_tx_rel_def, world_rel_def,
       initial_context_def, initial_msg_params_def, accounts_after_transfer_def,
       value_transfer_ok_def, vfmExecutionTheory.transfer_value_def, account_empty_def,
       lookup_account_def, update_account_def, increment_nonce_def, clear_storage_def,
       empty_account_state_def, combinTheory.APPLY_UPDATE_THM,
       depth_replay_rel_def, depth_output_to_def, context_at_depth_def] >>
  fs[lookup_account_def, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  gen_tac >> rename1 `(if tx.target = addr then _ else _) = _` >>
  Cases_on `tx.sender = addr` >> Cases_on `tx.target = addr` >> gvs[]
QED

Theorem factory_shadow_deposit:
  es.contexts = (entry,rb)::parent_entry::entry_rest /\
  entry.msgParams.outputTo = Code a /\
  depth = LENGTH (parent_entry::entry_rest) /\ wf_state es /\
  frame_outcome (shadow_depth depth es) r sg NONE out lgs /\
  (case out of [] => T | h::_ => h <> n2w 0xef) /\ LENGTH out <= max_code_size ==>
  ?mid ctxt parent prb rest es' factory'.
    mid.contexts = (ctxt,rb)::(parent,prb)::rest /\ ctxt.returnData = out /\
    parent = FST parent_entry /\
    run_call es = SOME (INL (),es') /\
    es'.contexts = (factory',prb)::rest /\
    factory'.pc = SUC parent.pc /\ factory'.returnData = [] /\
    if ctxt.gasUsed + code_deposit_cost * LENGTH out <= ctxt.msgParams.gasLimit then
      frame_outcome es (INL ()) es' NONE out lgs /\
      (lookup_account a es'.rollback.accounts).code = out /\
      es'.rollback.tStorage = mid.rollback.tStorage /\
      es'.rollback.toDelete = mid.rollback.toDelete /\
      factory'.stack = w2w a :: parent.stack
    else
      creation_resource_starved es (INL ()) es' /\
      es'.rollback = rb /\ factory'.stack = 0w :: parent.stack
Proof
  strip_tac >> drule_all factory_shadow_halt_mid >> strip_tac >>
  `(case ctxt.returnData of [] => T | h::_ => h <> n2w 0xef) /\
   LENGTH ctxt.returnData <= max_code_size` by fs[] >>
  drule_all factory_deposit_outcome >> strip_tac >>
  qexistsl_tac [`mid`,`ctxt`,`parent`,`prb`,`rest`,`es'`,`factory'`] >>
  gvs[]
QED

Theorem proceed_create_shadow_deposit:
  proceed_create tx.sender tx.target tx.value tx.code gas factory = (INL (),es) /\
  factory.contexts = (parent,prb)::rest /\
  tx.sender <> tx.target /\ tx.value <> 0 /\
  tx.value <= (lookup_account tx.sender factory.rollback.accounts).balance /\
  (lookup_account tx.target factory.rollback.accounts).balance + tx.value < 2 ** 256 /\
  tx.calldata = [] /\ ~tx.is_static /\ ~tx.is_delegate /\ tx.created_in_tx /\
  tx_block_fields_rel tx factory.txParams /\
  factory.rollback.tStorage tx.target = empty_storage /\
  factory.rollback.tStorage tx.sender <> empty_storage /\
  wf_state es /\ frame_outcome (shadow_depth (LENGTH factory.contexts) es) r sg NONE out lgs /\
  (case out of [] => T | h::_ => h <> n2w 0xef) /\ LENGTH out <= max_code_size ==>
  ?am' es' factory' prb' rest'.
    am' = metadata with <|
      accounts := increment_nonce tx.target
        (clear_storage tx.target (increment_nonce tx.sender factory.rollback.accounts));
      tStorage := factory.rollback.tStorage;
      pending_deletions := factory.rollback.toDelete; logs := [] |> /\
    world_rel am' tx es /\
    run_call es = SOME (INL (),es') /\
    es'.contexts = (factory',prb')::rest' /\
    factory'.pc = SUC parent.pc /\ factory'.returnData = [] /\
    ((frame_outcome es (INL ()) es' NONE out lgs /\
      (lookup_account tx.target es'.rollback.accounts).code = out /\
      factory'.stack = w2w tx.target :: parent.stack) \/
     (creation_resource_starved es (INL ()) es' /\
      es'.rollback = factory.rollback with accounts updated_by (increment_nonce tx.sender) /\
      factory'.stack = 0w :: parent.stack))
Proof
  strip_tac >>
  drule_all proceed_create_deploy_entry >>
  disch_then (qspec_then `metadata` strip_assume_tac) >>
  `es.contexts = (ctxt,rb)::(parent,prb)::rest /\
   LENGTH factory.contexts = LENGTH ((parent,prb)::rest)` by simp[] >>
  drule_all factory_shadow_deposit >> strip_tac >>
  Cases_on `ctxt'.gasUsed + code_deposit_cost * LENGTH out <= ctxt'.msgParams.gasLimit` >>
  gvs[] >> metis_tac[]
QED
