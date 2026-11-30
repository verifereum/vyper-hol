(* The code and source metadata surviving a linked call. *)
Theory linkedCallWorldFrame
Ancestors
  e2eDeployed e2eDefs e2eLifecycle e2eCodeFrame e2eModsDefs
  vfmProg vfmState stackBoundSoundness stackBoundDefs frameOutcome
  vyperTypeInitialState vyperTypeExternalCallMachine

Theorem call_entry_resource_starved:
  call_entry_rel am tx es /\ frame_resource_starved es r es' ==>
  frame_starved es r es'
Proof
  strip_tac >> fs[frame_resource_starved_def] >>
  pure_rewrite_tac[frame_starved_def] >>
  qexistsl_tac [`exc`, `out`, `lgs`] >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `call_entry_rel _ _ _`
    (strip_assume_tac o REWRITE_RULE [call_entry_rel_def, evm_state_ok_def, frame_fresh_def]) >>
  rename1 `es.contexts = (ctxt,rb)::rest` >>
  qspecl_then [`fuel`, `stack_limit`, `ctxt.msgParams.code`, `es`]
    mp_tac bytecode_stack_check_no_overflow >>
  fs[] >> metis_tac[]
QED

Theorem call_world_static_fields:
  (world_after_call am r es').sources = am.sources /\
  (world_after_call am r es').exports = am.exports /\
  (world_after_call am r es').layouts = am.layouts /\
  (world_after_call am r es').immutables = am.immutables
Proof
  Cases_on `r` >- (Cases_on `x` >> simp[world_after_call_def]) >>
  Cases_on `y` >> simp[world_after_call_def]
QED

Theorem call_world_typed_code:
  call_entry_rel am tx es /\ machine_well_typed am /\
  (lookup_account tx.target am.accounts).code <> [] /\
  run_call es = SOME (r,es') /\ ~MEM tx.target es'.rollback.toDelete /\
  (2 <= LENGTH es.contexts ==>
      (SND (HD es.contexts)).accounts = am.accounts) ==>
  machine_well_typed (world_after_call am r es') /\
  (lookup_account tx.target (world_after_call am r es').accounts).code =
    (lookup_account tx.target am.accounts).code
Proof
  strip_tac >>
  `wf_state es /\ balance_bounded (2 ** 256 - 1) es /\
   (?mr. (FST (HD es.contexts)).msgParams.outputTo = Memory mr) /\
   es.rollback.accounts = accounts_after_transfer tx am.accounts` by
    fs[call_entry_rel_def, evm_state_ok_def, world_rel_def] >>
  `accounts_well_typed es'.rollback.accounts` by
    (drule_all run_call_accounts_well_typed >> simp[]) >>
  `(lookup_account tx.target es.rollback.accounts).code =
   (lookup_account tx.target am.accounts).code` by simp[accounts_after_transfer_code] >>
  `(lookup_account tx.target es'.rollback.accounts).code =
   (lookup_account tx.target es.rollback.accounts).code` by
    (irule run_call_preserves_installed_code_at_depth >>
     goal_assum $ drule_at Any >> simp[]) >>
  Cases_on `r`
  >- (Cases_on `x` >> fs[world_after_call_def, machine_well_typed_def]) >>
  Cases_on `y` >>
  fs[world_after_call_def, machine_well_typed_def,
     lookup_account_process_deletions_other, accounts_well_typed_process_deletions]
QED
