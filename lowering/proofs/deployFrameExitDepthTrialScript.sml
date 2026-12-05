Theory deployFrameExitDepthTrial
Ancestors
  deployFrameReplayDepthTrial vfmExecution vfmExecutionProp vfmContext
  vfmState vfmHandleStep vfmRunFrame vfmStepLength vfmSameFrame
  vfmStoragePredicates vfmRunCall While list pair callTrace frameOutcome
  e2eDefs e2eDeployFrame deployFrameReplay frameGas vfmDecreasesGas

Theorem depth_replay_create_deposit[local]:
  depth_replay_judgement depth d (depth_replay_rel depth d)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (do assert prefix_ok InvalidContractPrefix; consume_gas gas;
        assert size_ok OutOfGas; update_accounts f; reraise e od)
    (do assert prefix_ok InvalidContractPrefix; consume_gas gas;
        assert size_ok OutOfGas; update_accounts f; reraise e od)
Proof
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_assert >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_consume_gas >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_assert >>
  irule depth_replay_ignore_bind_exact >> conj_tac
  >- irule depth_replay_update_accounts >>
  irule depth_replay_reraise >> simp[]
QED

Theorem depth_replay_nested_weaken[local]:
  depth_replay_judgement depth d (depth_replay_rel depth d) Q f f ==>
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts) Q f f
Proof
  strip_tac >> irule depth_replay_consequence >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem depth_replay_nested_handle_create:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (handle_create e) (handle_create e)
Proof
  pure_rewrite_tac[handle_create_def] >> irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac
  >- (BETA_TAC >> pure_rewrite_tac[CONJ_ASSOC] >> irule depth_replay_nested_get_return_data) >>
  gen_tac >> BETA_TAC >> irule depth_replay_bind_through >>
  qexists_tac `\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts` >>
  reverse conj_tac >- (BETA_TAC >> irule depth_replay_nested_get_output_to) >>
  qx_gen_tac `outputTo` >> BETA_TAC >> irule depth_replay_nested_weaken >>
  Cases_on `e`
  >- (Cases_on `outputTo` >>
      simp_tac bool_ss[optionTheory.option_case_def, return_destination_case_def,
        pairTheory.pair_case_thm] >> BETA_TAC
      >- (irule depth_replay_reraise >> simp[]) >>
      pure_rewrite_tac[LET_THM] >> BETA_TAC >> irule depth_replay_create_deposit) >>
  Cases_on `outputTo` >>
  simp_tac bool_ss[optionTheory.option_case_def, return_destination_case_def,
    pairTheory.pair_case_thm] >> BETA_TAC >>
  (irule depth_replay_reraise >> simp[])
QED

Theorem depth_replay_nested_handle_step:
  depth_replay_judgement depth d
    (\s t. depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts)
    (\x s y t. x = y /\ depth_replay_rel depth d s t)
    (handle_step e) (handle_step e)
Proof
  pure_rewrite_tac[handle_step_def] >> Cases_on `vfm_abort e` >> asm_rewrite_tac[]
  >- (irule depth_replay_reraise >> simp[]) >>
  irule depth_replay_handle_invariant >> reverse conj_tac
  >- irule depth_replay_nested_handle_create >>
  qexists_tac `\s. SUC depth < LENGTH s.contexts` >> conj_tac
  >- (BETA_TAC >> rpt strip_tac >> drule handle_create_preserves_length >> simp[]) >>
  gen_tac >> BETA_TAC >> irule depth_replay_nested_handle_exception
QED

Theorem depth_replay_length[local]:
  depth_replay_rel depth d s t ==> LENGTH t.contexts = LENGTH s.contexts
Proof
  rw[depth_replay_rel_def, shadow_depth_def] >> simp[shadow_depth_contexts_length]
QED

Theorem depth_replay_step_inner_exact[local]:
  depth_replay_rel depth d s t /\ step_inner s = (r,u) ==>
  ?v. step_inner t = (r,v) /\ depth_replay_rel depth d u v
Proof
  strip_tac >> mp_tac depth_replay_step_body >>
  simp[depth_replay_judgement_def] >> disch_then drule >>
  Cases_on `r` >> Cases_on `step_inner t` >> Cases_on `q` >> simp[]
QED

Theorem depth_replay_nested_handle_step_exact[local]:
  depth_replay_rel depth d s t /\ SUC depth < LENGTH s.contexts /\
  handle_step e s = (r,u) ==>
  ?v. handle_step e t = (r,v) /\ depth_replay_rel depth d u v
Proof
  strip_tac >> mp_tac depth_replay_nested_handle_step >>
  simp[depth_replay_judgement_def] >> disch_then drule >>
  Cases_on `r` >> Cases_on `handle_step e t` >> Cases_on `q` >> simp[]
QED

Theorem handle_create_at_shadow_boundary[local]:
  depth_replay_rel depth d s t /\ LENGTH s.contexts = SUC depth ==>
  handle_create e t = (INR e,t)
Proof
  strip_tac >> Cases_on `s.contexts` >> gvs[depth_replay_rel_def] >>
  PairCases_on `h` >> Cases_on `e` >>
  gvs[shadow_depth_def, shadow_depth_contexts_def,
      handle_create_def, get_return_data_def, get_output_to_def,
      get_current_context_def, bind_def, return_def, reraise_def]
QED

Theorem depth_replay_frame_step[local]:
  depth_replay_rel depth d s t ==>
  (?r u v. step_with (handle_step_frame (SUC depth)) t = (r,v) /\
           step_with (handle_step_frame (SUC depth)) s = (r,u) /\
           step t = (r,v) /\ step s = (r,u) /\
           depth_replay_rel depth d u v /\ r <> INR NONE) \/
  (?e u v. step_with (handle_step_frame (SUC depth)) t = (INR e,v) /\
           step_with (handle_step_frame (SUC depth)) s = handle_create e u /\
           depth_replay_rel depth d u v /\
           LENGTH u.contexts = SUC depth /\ ~vfm_abort e /\
           step s = handle_step e u /\ step t = handle_exception e v)
Proof
  strip_tac >> Cases_on `step_inner s` >>
  drule_all depth_replay_step_inner_exact >> strip_tac >>
  simp[step_with_def, GSYM step_inner_def, step_eq_handle_step_inner, handle_def] >>
  Cases_on `q` >> simp[] >>
  rename1 `step_inner s = (INR e,u)` >>
  `LENGTH v.contexts = LENGTH u.contexts` by metis_tac[depth_replay_length] >>
  Cases_on `vfm_abort e` >-
    (Cases_on `e` >> fs[vfm_abort_def, handle_step_def, handle_step_frame_def, reraise_def]) >>
  simp[handle_step_frame_def, bind_def, get_num_contexts_def, return_def] >>
  Cases_on `LENGTH u.contexts = SUC depth` >> simp[] >-
    (drule_all (INST_TYPE [alpha |-> ``:unit``] handle_create_at_shadow_boundary) >>
     disch_then (qspec_then `e` assume_tac) >>
     disj2_tac >> qexistsl_tac [`e`,`u`,`v`] >>
     simp[handle_step_def, handle_def]) >>
  `SUC depth < LENGTH u.contexts` by
    (fs[depth_replay_rel_def] >> decide_tac) >>
  Cases_on `handle_step e u` >>
  `1 < LENGTH u.contexts` by decide_tac >>
  drule_all depth_replay_nested_handle_step_exact >> strip_tac >>
  `q <> INR NONE` by metis_tac[handle_step_nested_no_halt] >>
  gvs[handle_step_def] >> metis_tac[]
QED

Theorem depth_replay_frame_loop[local]:
  !p result.
    OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND) p =
      SOME result ==>
    (~ISL (FST p) ==> p = result) /\
    !s t. p = (INL (),t) /\ depth_replay_rel depth d s t ==>
      (?e u v. result = (INR e,v) /\
        OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
          (INL (),s) = SOME (INR e,u) /\ depth_replay_rel depth d u v /\ e <> NONE) \/
      (?e u v. result = (INR e,v) /\
        OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
          (INL (),s) = SOME (handle_create e u) /\ depth_replay_rel depth d u v /\
        LENGTH u.contexts = SUC depth /\ ~vfm_abort e)
Proof
  ho_match_mp_tac OWHILE_IND >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> conj_tac >- (Cases_on `FST p` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule depth_replay_frame_step >> strip_tac
  >- (Cases_on `r` >> gvs[] >-
        (`OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
             (INL (),s) =
           OWHILE (ISL o FST) (step_with (handle_step_frame (SUC depth)) o SND)
             (INL (),u)` by
           (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [OWHILE_THM])) >> simp[]) >>
         first_x_assum drule >> strip_tac >> metis_tac[]) >>
      simp[Once OWHILE_THM] >>
      disj1_tac >> qexists_tac `u` >> simp[Once OWHILE_THM]) >>
  gvs[] >> simp[Once OWHILE_THM] >>
  disj2_tac >> qexists_tac `u` >>
  strip_assume_tac (Q.INST [`s` |-> `u`]
    (INST_TYPE [alpha |-> ``:unit``] handle_create_INR)) >>
  simp[Once OWHILE_THM] >> simp[Once OWHILE_THM]
QED

Theorem depth_replay_run_frame:
  depth_replay_rel depth d es shadow /\ LENGTH es.contexts = SUC depth /\
  run_frame shadow = SOME (INR e,ghost) ==>
  (?final. run_frame es = SOME (INR e,final) /\
           depth_replay_rel depth d final ghost /\ e <> NONE) \/
  (?mid. run_frame es = SOME (handle_create e mid) /\
         depth_replay_rel depth d mid ghost /\
         LENGTH mid.contexts = SUC depth /\ ~vfm_abort e)
Proof
  strip_tac >>
  `LENGTH shadow.contexts = SUC depth` by metis_tac[depth_replay_length] >>
  fs[run_frame_def] >> drule (cj 2 depth_replay_frame_loop) >>
  disch_then (qspecl_then [`d`,`es`,`shadow`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem shadow_depth_contexts_map[local]:
  (!c rb. f (c with msgParams updated_by
    (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>),rb) = f (c,rb)) ==>
  !cs. MAP f (shadow_depth_contexts depth cs) = MAP f cs
Proof
  strip_tac >> Induct >> simp[shadow_depth_contexts_def] >>
  Cases_on `h` >> Cases_on `depth = LENGTH cs` >> gvs[shadow_depth_contexts_def]
QED

Theorem shadow_depth_contexts_every[local]:
  (!c rb. P (c,rb) ==> P (c with msgParams updated_by
    (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>),rb)) ==>
  !cs. EVERY P cs ==> EVERY P (shadow_depth_contexts depth cs)
Proof
  strip_tac >> Induct >> simp[shadow_depth_contexts_def] >>
  Cases_on `h` >> Cases_on `depth = LENGTH cs` >> gvs[shadow_depth_contexts_def]
QED

Theorem shadow_depth_all_accounts[local]:
  all_accounts (shadow_depth depth es) = all_accounts es
Proof
  simp[all_accounts_def, shadow_depth_def] >> AP_TERM_TAC >>
  irule shadow_depth_contexts_map >> simp[]
QED

Theorem shadow_depth_stack_room[local]:
  stack_room_ok (shadow_depth depth es) = stack_room_ok es
Proof
  simp[stack_room_ok_def, shadow_depth_def, EVERY_MAP] >>
  Cases_on `es.contexts` >> simp[shadow_depth_contexts_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >>
  simp[shadow_depth_contexts_def] >>
  `MAP (\cr. LENGTH (FST cr).stack < stack_limit) (shadow_depth_contexts depth t) =
   MAP (\cr. LENGTH (FST cr).stack < stack_limit) t` by
    (irule shadow_depth_contexts_map >> simp[]) >>
  pop_assum (mp_tac o AP_TERM ``EVERY I``) >>
  simp[EVERY_MAP, combinTheory.o_DEF]
QED

Theorem shadow_depth_gas_stack[local]:
  gas_stack_ok (shadow_depth depth es) = gas_stack_ok es
Proof
  `MAP (\cr. (FST cr).gasUsed) (shadow_depth_contexts depth es.contexts) =
   MAP (\cr. (FST cr).gasUsed) es.contexts` by
    (irule shadow_depth_contexts_map >> simp[]) >>
  `MAP (\cr. (FST cr).msgParams.gasLimit - (FST cr).gasUsed)
     (shadow_depth_contexts depth es.contexts) =
   MAP (\cr. (FST cr).msgParams.gasLimit - (FST cr).gasUsed) es.contexts` by
    (irule shadow_depth_contexts_map >> simp[]) >>
  simp[gas_stack_ok_def, shadow_depth_def, shadow_depth_contexts_length,
       unused_gas_def, MAP_MAP_o, combinTheory.o_DEF, MAP_TAKE] >>
  eq_tac >> rpt strip_tac >> first_x_assum drule >>
  `EL (SUC i) (MAP (\cr. (FST cr).gasUsed) (shadow_depth_contexts depth es.contexts)) =
   EL (SUC i) (MAP (\cr. (FST cr).gasUsed) es.contexts)` by simp[] >>
  gvs[EL_MAP, shadow_depth_contexts_length, MAP_TAKE]
QED

Theorem shadow_depth_wf_state:
  !es. wf_state es ==> wf_state (shadow_depth depth es)
Proof
  simp_tac bool_ss[wf_state_def, shadow_depth_all_accounts,
    shadow_depth_stack_room, shadow_depth_gas_stack] >>
  gen_tac >> strip_tac >>
  gvs[outputTo_consistent_stack_def, shadow_depth_def,
      shadow_depth_contexts_nil, shadow_depth_contexts_length, EVERY_MAP] >>
  conj_tac
  >- (irule shadow_depth_contexts_every >> simp[wf_context_def]) >>
  irule shadow_depth_contexts_every >> simp[outputTo_consistent_ctx_def]
QED

Theorem proceed_create_deploy_entry:
  proceed_create tx.sender tx.target tx.value tx.code gas factory = (INL (),es) /\
  factory.contexts = (parent,prb)::rest /\
  tx.sender <> tx.target /\ tx.value <> 0 /\
  tx.value <= (lookup_account tx.sender factory.rollback.accounts).balance /\
  (lookup_account tx.target factory.rollback.accounts).balance + tx.value < 2 ** 256 /\
  tx.calldata = [] /\ ~tx.is_static /\ tx.created_in_tx /\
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
       value_transfer_ok_def, transfer_value_def, account_empty_def,
       lookup_account_def, update_account_def, increment_nonce_def, clear_storage_def,
       empty_account_state_def, combinTheory.APPLY_UPDATE_THM,
       depth_replay_rel_def, depth_output_to_def, context_at_depth_def] >>
  fs[lookup_account_def, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  gen_tac >> rename1 `(if tx.target = addr then _ else _) = _` >>
  Cases_on `tx.sender = addr` >> Cases_on `tx.target = addr` >> gvs[]
QED

Theorem factory_deposit_outcome:
  wf_state es /\
  es.contexts = (entry,rb)::parent_entry::entry_rest /\
  entry.msgParams.outputTo = Code a /\
  run_frame es = SOME (handle_create NONE mid) /\
  mid.contexts = (ctxt,rb)::(parent,prb)::rest /\
  mid.txParams = es.txParams /\
  MAP FST ((parent,prb)::rest) = MAP FST (parent_entry::entry_rest) /\
  FRONT ((parent,prb)::rest) = FRONT (parent_entry::entry_rest) /\
  ctxt.msgParams.outputTo = Code a /\ ctxt.logs = entry.logs ++ lgs /\
  (case ctxt.returnData of [] => T | h::_ => h <> n2w 0xef) /\
  LENGTH ctxt.returnData <= max_code_size /\
  ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
  ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit ==>
  ?es' factory'.
    run_call es = SOME (INL (),es') /\
    es'.contexts = (factory',prb)::rest /\
    factory'.pc = SUC parent.pc /\ factory'.returnData = [] /\
    if ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData <=
         ctxt.msgParams.gasLimit then
      frame_outcome es (INL ()) es' NONE ctxt.returnData lgs /\
      (lookup_account a es'.rollback.accounts).code = ctxt.returnData /\
      es'.rollback.tStorage = mid.rollback.tStorage /\
      es'.rollback.toDelete = mid.rollback.toDelete /\
      factory'.stack = w2w a :: parent.stack
    else
      creation_resource_starved es (INL ()) es' /\
      es'.rollback = rb /\ factory'.stack = 0w :: parent.stack
Proof
  strip_tac >>
  drule_all (INST_TYPE [alpha |-> ``:unit``] deploy_create) >>
  simp[] >> disch_then assume_tac >>
  Cases_on `ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData <=
            ctxt.msgParams.gasLimit` >> fs[]
  >- (qmatch_asmsub_abbrev_tac `run_frame es = SOME (INR NONE,pre)` >>
      qabbrev_tac `charged = ctxt with gasUsed :=
        ctxt.gasUsed + code_deposit_cost * LENGTH ctxt.returnData` >>
      `pre.contexts = (charged,rb)::(parent,prb)::rest /\
       charged.msgParams.outputTo = Code a /\
       charged.gasUsed <= charged.msgParams.gasLimit /\
       charged.msgParams.gasLimit - charged.gasUsed <= parent.gasUsed` by
         (gvs[Abbr`pre`, Abbr`charged`] >> decide_tac) >>
      `~vfm_abort NONE` by simp[vfm_abort_def] >>
      drule_all run_frame_call >> strip_tac >>
      mp_tac (Q.INST [`e` |-> `NONE`, `pre` |-> `pre`, `ctxt` |-> `charged`]
                     handle_exception_factory_deposit) >>
      impl_tac >- gvs[] >> strip_tac >> gvs[] >>
      conj_tac
      >- (`pre.txParams = es.txParams` by simp[Abbr`pre`] >>
          simp[frame_outcome_def, vfm_abort_def] >>
          simp[Abbr`charged`]) >>
      simp[Abbr`pre`, vfmProgTheory.lookup_account_update_account_same]) >>
  `~vfm_abort (SOME OutOfGas)` by simp[vfm_abort_def] >>
  drule_all run_frame_call >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `SOME OutOfGas`, `pre` |-> `mid`]
                 handle_exception_factory_deposit) >>
  impl_tac >- gvs[] >> strip_tac >> gvs[] >>
  simp[creation_resource_starved_def, frame_outcome_def, vfm_abort_def] >>
  metis_tac[]
QED

Theorem run_frame_settlement_bounds[local]:
  wf_state es /\ run_frame es = SOME (INR e,pre) /\ ~vfm_abort e /\
  pre.contexts = (ctxt,rb)::(parent,prb)::rest ==>
  ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
  ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
  LENGTH parent.stack < stack_limit
Proof
  strip_tac >> drule_all run_frame_end >> strip_tac >>
  `raw.contexts <> []` by (fs[wf_state_def] >> strip_tac >> gvs[]) >>
  `EVERY (wf_context o FST) raw.contexts` by
    (mp_tac decreases_gas_cred_step_inner >> simp[decreases_gas_cred_def] >>
     disch_then (qspec_then `s` mp_tac) >> gvs[wf_state_def]) >>
  drule_all step_inner_preserves_stack_room_gas_ok >> strip_tac >>
  drule_all handle_create_preserves_wf_contexts >>
  drule_all handle_create_preserves_stack_room_ok >>
  drule_all handle_create_preserves_gas_stack_ok >>
  simp[wf_context_def, stack_room_ok_def, gas_stack_ok_def, unused_gas_def] >>
  rpt strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[]
QED

Theorem depth_replay_at_frame_end[local]:
  depth_replay_rel depth (Code a) mid ghost /\ LENGTH mid.contexts = SUC depth /\
  ghost.contexts = (ctxt,rb)::rest ==>
  ?pre. mid.contexts = (pre,rb)::rest /\
        pre.msgParams.outputTo = Code a /\
        pre.gasUsed = ctxt.gasUsed /\ pre.msgParams.gasLimit = ctxt.msgParams.gasLimit /\
        pre.returnData = ctxt.returnData /\ pre.logs = ctxt.logs /\
        mid.txParams = ghost.txParams
Proof
  strip_tac >> Cases_on `mid.contexts` >> gvs[depth_replay_rel_def] >>
  PairCases_on `h` >>
  gvs[shadow_depth_def, shadow_depth_contexts_def, depth_output_to_def,
      context_at_depth_def]
QED

Theorem factory_shadow_halt_mid:
  es.contexts = (entry,rb)::parent_entry::entry_rest /\
  entry.msgParams.outputTo = Code a /\
  depth = LENGTH (parent_entry::entry_rest) /\
  wf_state es /\
  frame_outcome (shadow_depth depth es) r sg NONE out lgs ==>
  ?mid ctxt parent prb rest ghost.
    run_frame es = SOME (handle_create NONE mid) /\
    run_frame (shadow_depth depth es) = SOME (INR NONE,ghost) /\
    depth_replay_rel depth (Code a) mid ghost /\
    mid.contexts = (ctxt,rb)::(parent,prb)::rest /\
    mid.txParams = es.txParams /\
    MAP FST ((parent,prb)::rest) = MAP FST (parent_entry::entry_rest) /\
    FRONT ((parent,prb)::rest) = FRONT (parent_entry::entry_rest) /\
    ctxt.msgParams.outputTo = Code a /\ ctxt.logs = entry.logs ++ lgs /\
    ctxt.returnData = out /\
    ctxt.gasUsed <= ctxt.msgParams.gasLimit /\
    ctxt.msgParams.gasLimit - ctxt.gasUsed <= parent.gasUsed /\
    LENGTH parent.stack < stack_limit
Proof
  strip_tac >>
  qabbrev_tac `sh = shadow_depth depth es` >>
  `sh.contexts = (entry with msgParams updated_by
      (\mp. mp with outputTo := Memory <|offset := 0; size := 0|>),rb)::
      parent_entry::entry_rest /\ sh.txParams = es.txParams` by
    simp[Abbr`sh`, shadow_depth_def, shadow_depth_contexts_def] >>
  `depth_replay_rel depth (Code a) es sh /\ LENGTH es.contexts = SUC depth` by
    simp[depth_replay_rel_def, depth_output_to_def, context_at_depth_def, Abbr`sh`] >>
  fs[frame_outcome_def] >>
  rename1 `run_frame sh = SOME (INR NONE,ghost)` >>
  rename1 `ghost.contexts = (ret,rb)::parents` >>
  `parents <> []` by (Cases_on `parents` >> gvs[]) >>
  Cases_on `parents` >> gvs[] >> PairCases_on `h` >>
  `LENGTH es.contexts = SUC (SUC (LENGTH entry_rest))` by simp[] >>
  drule_all depth_replay_run_frame >> strip_tac >- fs[] >>
  drule_all depth_replay_at_frame_end >> strip_tac >>
  `wf_state sh` by simp[Abbr`sh`, shadow_depth_wf_state] >>
  `~vfm_abort NONE` by simp[vfm_abort_def] >>
  drule_all run_frame_settlement_bounds >> strip_tac >>
  `ghost.txParams = sh.txParams` by
    (mp_tac (Q.SPEC `ghost` (REWRITE_RULE
       [vfmTxParamsTheory.preserves_txParams_def]
       (Q.INST [`e` |-> `NONE`]
          vfmTxParamsTheory.preserves_txParams_handle_exception))) >> simp[]) >>
  qexistsl_tac [`mid`,`pre`,`h1`,`t`] >> gvs[]
QED

Theorem shadow_depth_current_projection[local]:
  (!c. f (c with msgParams updated_by
    (\mp. mp with outputTo := Memory <| offset := 0; size := 0 |>)) = f c) ==>
  !cs. f (FST (HD (shadow_depth_contexts depth cs))) = f (FST (HD cs))
Proof
  strip_tac >> Cases >> simp[shadow_depth_contexts_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >> simp[shadow_depth_contexts_def]
QED

Theorem shadow_depth_head_observers[local]:
  next_opcode (FST (HD (shadow_depth depth es).contexts)) = next_opcode (FST (HD es.contexts)) /\
  observable_call (FST (HD (shadow_depth depth es).contexts)) = observable_call (FST (HD es.contexts)) /\
  (FST (HD (shadow_depth depth es).contexts)).stack = (FST (HD es.contexts)).stack /\
  (FST (HD (shadow_depth depth es).contexts)).logs = (FST (HD es.contexts)).logs
Proof
  simp[shadow_depth_def] >> rpt conj_tac >>
  irule shadow_depth_current_projection >> simp[next_opcode_def, observable_call_def]
QED

Theorem shadow_depth_request_of[local]:
  request_of (shadow_depth depth es) = request_of es
Proof
  Cases_on `es.contexts` >> simp[shadow_depth_def, shadow_depth_contexts_def, request_of_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >>
  simp[shadow_depth_def, shadow_depth_contexts_def, request_of_def, next_opcode_def]
QED

Theorem shadow_depth_outcome_of[local]:
  outcome_of kind (shadow_depth depth es) n m = outcome_of kind es n m
Proof
  Cases_on `es.contexts` >> simp[shadow_depth_def, shadow_depth_contexts_def, outcome_of_def] >>
  PairCases_on `h` >> Cases_on `depth = LENGTH t` >>
  simp[shadow_depth_def, shadow_depth_contexts_def, outcome_of_def]
QED

Theorem shadow_depth_context_count[local]:
  LENGTH (shadow_depth depth es).contexts = LENGTH es.contexts
Proof
  simp[shadow_depth_def, shadow_depth_contexts_length]
QED

Theorem shadow_depth_observe[local]:
  observe d (shadow_depth depth es) ((INL ():unit + vfmExecution$exception option),shadow_depth depth es') obs =
  observe d es ((INL ():unit + vfmExecution$exception option),es') obs
Proof
  simp[observe_def, shadow_depth_head_observers, shadow_depth_request_of,
       shadow_depth_outcome_of] >>
  simp[shadow_depth_def, shadow_depth_contexts_length]
QED

Theorem frame_obs_tr_terminal_at_depth[local]:
  d <= LENGTH s.contexts /\ (ISR r \/ LENGTH t.contexts < d) ==>
  frame_obs_tr d obs s (r,t) = obs
Proof
  strip_tac >> once_rewrite_tac[frame_obs_tr_def] >>
  Cases_on `r` >> gvs[observe_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> decide_tac
QED

Theorem factory_boundary_stops_step[local]:
  LENGTH u.contexts = SUC depth /\ u.contexts <> [] /\
  ~vfm_abort e ==>
  (ISR (FST (handle_step e u)) \/
   LENGTH (SND (handle_step e u)).contexts < SUC depth) /\
  (ISR (FST (handle_exception e u : unit execution_result)) \/
   LENGTH (SND (handle_exception e u)).contexts < SUC depth)
Proof
  strip_tac >>
  `?err pre. handle_create e u = (INR err : unit + vfmExecution$exception option,pre)` by
    simp[handle_create_INR] >>
  `LENGTH pre.contexts = SUC depth` by metis_tac[handle_create_preserves_length] >>
  `pre.contexts <> []` by (strip_tac >> gvs[]) >>
  simp[handle_step_def, handle_def] >>
  Cases_on `(handle_exception err pre : unit execution_result)` >>
  Cases_on `(handle_exception e u : unit execution_result)` >>
  Cases_on `q` >> Cases_on `q'` >> simp[] >>
  metis_tac[handle_exception_inl_pops, arithmeticTheory.ADD1, prim_recTheory.LESS_SUC_REFL]
QED

Theorem shadow_depth_frame_obs_tr[local]:
  !n obs t r t'.
    !s depth dest. n = SUC depth /\ depth_replay_rel depth dest s t /\
      (r,t') = step t ==>
      frame_obs_tr n obs t (r,t') = frame_obs_tr n obs s (step s)
Proof
  recInduct frame_obs_tr_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule depth_replay_frame_step >> strip_tac
  >- (gvs[] >> Cases_on `r` >> gvs[]
      >- (fs[depth_replay_rel_def] >>
          rpt (qpat_x_assum `shadow_depth _ _ = _` (SUBST_ALL_TAC o SYM)) >>
          once_rewrite_tac[frame_obs_tr_def] >>
          simp[shadow_depth_observe, shadow_depth_context_count] >>
          qpat_x_assum `_ ==> !s. _` mp_tac >>
          simp[shadow_depth_context_count, shadow_depth_observe] >>
          disch_then (qspec_then `u` mp_tac) >> simp[]) >>
      once_rewrite_tac[frame_obs_tr_def] >> simp[observe_def]) >>
  rename1 `step real = handle_step e u` >>
  rename1 `step shadow = handle_exception e v` >>
  `SUC depth <= LENGTH real.contexts /\ SUC depth <= LENGTH shadow.contexts /\
   u.contexts <> [] /\ v.contexts <> [] /\ LENGTH v.contexts = SUC depth` by
    (imp_res_tac depth_replay_length >> fs[depth_replay_rel_def] >>
     Cases_on `u.contexts` >> Cases_on `v.contexts` >> gvs[]) >>
  `ISR (FST (handle_step e u)) \/
   LENGTH (SND (handle_step e u)).contexts < SUC depth` by
    (irule (cj 1 factory_boundary_stops_step) >> simp[]) >>
  `ISR (FST (handle_exception e v : unit execution_result)) \/
   LENGTH (SND (handle_exception e v)).contexts < SUC depth` by
    (irule (cj 2 factory_boundary_stops_step) >> simp[]) >>
  Cases_on `handle_step e u` >> Cases_on `(handle_exception e v : unit execution_result)` >>
  gvs[] >> metis_tac[frame_obs_tr_terminal_at_depth]
QED

Theorem shadow_depth_frame_obs:
  LENGTH es.contexts = SUC depth ==>
  frame_obs (shadow_depth depth es) = frame_obs es
Proof
  strip_tac >> simp[frame_obs_def, shadow_depth_context_count] >>
  Cases_on `step (shadow_depth depth es)` >>
  irule shadow_depth_frame_obs_tr >>
  simp[depth_replay_rel_def]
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
  tx.calldata = [] /\ ~tx.is_static /\ tx.created_in_tx /\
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
