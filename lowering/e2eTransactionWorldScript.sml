(* Persistent source worlds between top-level transaction frames. *)
Theory e2eTransactionWorld
Ancestors
  e2eLifecycle e2eDefs vyperRuntimeImmutables vyperInterpreter
  supportedProgram callTrace frameOutcome
  vyperCallFiniteStorage accountsRelProps loweringStateRelDefs
  vyperStorageFootprint vyperLookupStorage vyperStorageBackend vyperStorage
  vfmState vfmExecution

(* A failed top-level frame still contains dirty rollback accounts. *)
Definition transaction_world_def:
  transaction_world am r es' =
    if r = INR NONE then next_source_machine am es' else am
End

Theorem transaction_world_transient_empty:
  am.tStorage a = empty_storage ==>
  (transaction_world am r es').tStorage a = empty_storage
Proof
  rw[transaction_world_def, next_source_machine_def,
     vfmContextTheory.empty_transient_storage_def]
QED

Theorem call_result_rel_at_success_accounts:
  LENGTH es.contexts = 1 /\
  call_external (SOME (MAP SND (call_trace es))) gs am tx = (res, am', rqs) /\
  ~source_exempt tops (call_external (SOME (MAP SND (call_trace es))) gs am tx) /\
  call_result_rel_at gs tops am tx es (INR NONE) es' ==>
  accounts_agree
    (storage_trace_horizon (source_storage_trace am tx
      (MAP SND (call_trace es)) gs))
    tx.target am'.accounts
    (process_deletions es'.rollback.toDelete es'.rollback.accounts)
Proof
  strip_tac >> namedCases_on `res` ["v", "source_exc"] >>
  gvs[call_result_rel_at_def, effects_agree_def, LET_THM] >>
  Cases_on `source_exc` >>
  gvs[exception_outcome_rel_def, source_exempt_def, frame_outcome_def,
      AllCaseEqs()]
QED

Theorem call_external_next_source_machine:
  source_typing_ok tops am tx /\ source_deployment_rel tops am tx /\
  call_external orc gs am tx = (res, am', rqs) ==>
  next_source_machine am' es' = next_source_machine am es'
Proof
  strip_tac >>
  `am'.immutables = am.immutables` by
    (irule call_external_runtime_preserves_immutables >>
     fs[source_typing_ok_def, source_deployment_rel_def] >> metis_tac[]) >>
  drule call_external_static_fields >>
  simp[next_source_machine_def, abstract_machine_component_equality]
QED

Theorem call_preserves_transaction_world:
  call_ready tops runtime_bc am tx.target /\ call_tx_well_typed tx /\
  supported_program tops /\ runtime_bc <> [] /\
  call_state_rel tops runtime_bc am tx es /\ LENGTH es.contexts = 1 /\
  balance_bounded (2 ** 256 - 1) es /\
  run_call es = SOME (r, es') /\ ~MEM tx.target es'.rollback.toDelete ==>
  call_ready tops runtime_bc (transaction_world am r es') tx.target
Proof
  strip_tac >> Cases_on `r = INR NONE` >> simp[transaction_world_def] >>
  `source_typing_ok tops am tx /\ source_deployment_rel tops am tx` by
    fs[call_ready_def] >>
  Cases_on `call_external NONE [] am tx` >>
  rename1 `call_external NONE [] am tx = (res, output)` >>
  PairCases_on `output` >>
  rename1 `call_external NONE [] am tx = (res, am_out, rqs)` >>
  `next_source_machine am_out es' = next_source_machine am es'` by
    (irule call_external_next_source_machine >>
     metis_tac[]) >>
  drule_all call_preserves_call_ready >> simp[]
QED


Theorem transaction_sequence_call_ready:
  LENGTH worlds = SUC (LENGTH calls) /\
  call_ready tops runtime_bc (HD worlds) a /\
  runtime_bc <> [] /\
  (!i tx ret H es r es'.
    i < LENGTH calls /\ EL i calls = (tx, ret, H, es, r, es') /\
    call_ready tops runtime_bc (EL i worlds) a ==>
    tx.target = a /\ call_tx_well_typed tx /\ supported_program tops /\
    call_state_rel tops runtime_bc (EL i worlds) tx es /\
    LENGTH es.contexts = 1 /\ balance_bounded (2 ** 256 - 1) es /\
    run_call es = SOME (r, es') /\ ~MEM a es'.rollback.toDelete /\
    EL (SUC i) worlds = transaction_world (EL i worlds) r es') ==>
  EVERY (\am. call_ready tops runtime_bc am a) worlds
Proof
  strip_tac >>
  `!i. i < LENGTH worlds ==> call_ready tops runtime_bc (EL i worlds) a` by
    (Induct >- (Cases_on `worlds` >> gvs[]) >> strip_tac >>
     `i < LENGTH calls /\ i < LENGTH worlds` by decide_tac >>
     `call_ready tops runtime_bc (EL i worlds) a` by metis_tac[] >>
     Cases_on `EL i calls` >> rename1 `EL i calls = (tx, tail)` >>
     PairCases_on `tail` >>
     rename1 `EL i calls = (tx, ret, H, es, r, es')` >>
     `tx.target = a /\ call_tx_well_typed tx /\ supported_program tops /\
      call_state_rel tops runtime_bc (EL i worlds) tx es /\
      LENGTH es.contexts = 1 /\ balance_bounded (2 ** 256 - 1) es /\
      run_call es = SOME (r, es') /\ ~MEM a es'.rollback.toDelete /\
      EL (SUC i) worlds = transaction_world (EL i worlds) r es'` by
       metis_tac[] >>
     metis_tac[call_preserves_transaction_world]) >>
  simp[listTheory.EVERY_EL]
QED
