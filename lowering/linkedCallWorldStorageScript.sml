(* Handoff of the linked call's storage horizon to the live world. *)
Theory linkedCallWorldStorage
Ancestors
  e2eModsDefs e2eDeployed e2eCorrectness e2eDefs e2eLifecycle
  vyperStorageFootprint vyperCallFiniteStorageSupport vyperInterpreter
  vyperStorageBackend vyperLookupStorage vyperStorage vyperContext
  guardStorageTransport guardTerminalBackend frameOutcome vfmProg vfmState
  loweringStateRelDefs

Theorem gas_readings_rel_exists:
  gas_readings_rel readings P ==> ?gs. P gs
Proof
  rw[gas_readings_rel_def] >>
  `!xs : 'a option list. ?gs. LIST_REL (\x w. x = NONE \/ x = SOME w) xs gs` by
    (Induct >- (qexists_tac `[]` >> simp[]) >>
     pop_assum strip_assume_tac >> Cases_on `h`
     >- (qexists_tac `ARB::gs` >> simp[]) >>
     qexists_tac `x::gs` >> simp[]) >>
  qpat_x_assum `!xs. ?gs. _` (qspec_then `slots` strip_assume_tac) >>
  qexists_tac `gs` >>
  qpat_x_assum `!gobs tail. _` (qspecl_then [`gs`, `[]`] mp_tac) >> simp[]
QED

Theorem linked_call_at_effects:
  call_result_rel_at_mods gs mods exps am tx es r es' /\
  call_external (SOME (MAP SND (call_trace es))) gs am tx = (res,am',rqs) ==>
  ((?out. frame_outcome es r es' NONE out am'.logs) /\
   effects_agree
     (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gs))
     tx (am',rqs) es es') \/
  (?exc out lgs. frame_outcome es r es' (SOME exc) out lgs)
Proof
  strip_tac >> Cases_on `res` >> gvs[call_result_rel_at_mods_def] >-
    metis_tac[] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[exception_outcome_rel_cases] >> metis_tac[]
QED

Theorem failed_call_world_backends:
  frame_outcome es r es' (SOME exc) out lgs /\
  (2 <= LENGTH es.contexts ==>
     (SND (HD es.contexts)).accounts = am.accounts /\
     (SND (HD es.contexts)).tStorage = am.tStorage) ==>
  (world_after_call am r es').accounts = am.accounts /\
  (world_after_call am r es').tStorage = am.tStorage
Proof
  strip_tac >> Cases_on `2 <= LENGTH es.contexts`
  >- (drule_all guard_nested_frame_outcome >> Cases_on `r` >>
      gvs[world_after_call_def] >> Cases_on `x` >> simp[]) >>
  fs[frame_outcome_def] >> Cases_on `rest` >> gvs[world_after_call_def]
QED

Theorem failed_call_world_storage_ok:
  storage_ok H am tx /\ frame_outcome es r es' (SOME exc) out lgs /\
  (2 <= LENGTH es.contexts ==>
     (SND (HD es.contexts)).accounts = am.accounts /\
     (SND (HD es.contexts)).tStorage = am.tStorage) ==>
  storage_ok H (world_after_call am r es') tx
Proof
  strip_tac >> drule_all failed_call_world_backends >> strip_tac >>
  fs[storage_ok_def, storage_well_formed_on_def] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`b`, `slot`, `tv`] mp_tac) >>
  Cases_on `b` >> simp[initial_evaluation_context_def, initial_state_def, get_storage_def]
QED

Theorem linked_call_effects_storage_ok[local]:
  storage_ok H am' tx /\
  storage_observations_ok cx H obs /\
  effects_agree (storage_trace_horizon obs) tx (am',rqs) es es' /\
  ~MEM tx.target es'.rollback.toDelete /\
  frame_outcome es r es' NONE out lgs ==>
  storage_ok H (world_after_call am r es') tx
Proof
  strip_tac >>
  qabbrev_tac `ct = initial_evaluation_context am'.sources am'.layouts tx NONE` >>
  qabbrev_tac `st = initial_state am' []` >>
  qabbrev_tac `post = st with <|
    accounts := process_deletions es'.rollback.toDelete es'.rollback.accounts;
    tStorage := es'.rollback.tStorage |>` >>
  `ct.txn.target = tx.target` by simp[Abbr `ct`, initial_evaluation_context_def] >>
  `horizon_ok H /\ storage_well_formed_on ct st (FST H)` by
    fs[storage_ok_def, Abbr `ct`, Abbr `st`] >>
  `storage_well_formed_on ct post (FST H)` by
    (qmatch_asmsub_abbrev_tac `effects_agree h _ _ _ _` >>
     `regions_consistent (FST H) /\ EVERY (\region. MEM region (FST H)) (FST h)` by
       fs[horizon_ok_def, storage_observations_ok_def, Abbr `h`, storage_trace_horizon_def] >>
     `accounts_agree h ct.txn.target st.accounts post.accounts /\
      transient_agree h ct.txn.target st.tStorage post.tStorage` by
       fs[effects_agree_def, Abbr `post`, Abbr `st`, initial_state_def] >>
     metis_tac[guard_storage_well_formed_transport]) >>
  simp[storage_ok_def] >>
  irule (iffRL storage_well_formed_on_target) >> qexists_tac `ct` >>
  simp[initial_evaluation_context_def] >>
  fs[storage_well_formed_on_def] >> rpt strip_tac >>
  first_x_assum drule >>
  `r = INL () \/ r = INR NONE` by
    (fs[frame_outcome_def] >> Cases_on `rest` >> fs[]) >>
  `(process_deletions es'.rollback.toDelete es'.rollback.accounts tx.target).storage =
   (es'.rollback.accounts tx.target).storage` by
    (drule lookup_account_process_deletions_other >> simp[lookup_account_def]) >>
  rpt strip_tac >> Cases_on `b` >>
  gvs[get_storage_def, world_after_call_def, Abbr `post`, initial_state_def] >>
  irule (CONJUNCT1 slots_in_range_zero_reads) >>
  simp[vfmContextTheory.empty_transient_storage_def, empty_storage_def, read_slot_def, lookup_storage_def]
QED

Theorem linked_calldata_world_storage_ok:
  storage_ok H am tx /\
  call_within_mods H mods exps am tx es /\
  calldata_result_rel_mods H mods exps am tx es r es' /\
  ~MEM tx.target es'.rollback.toDelete /\
  (2 <= LENGTH es.contexts ==>
     (SND (HD es.contexts)).accounts = am.accounts /\
     (SND (HD es.contexts)).tStorage = am.tStorage) ==>
  storage_ok H (world_after_call am r es') tx
Proof
  strip_tac >>
  `!exc out lgs. frame_outcome es r es' (SOME exc) out lgs ==>
     storage_ok H (world_after_call am r es') tx` by
    (rpt strip_tac >> drule_all failed_call_world_storage_ok >> simp[]) >>
  Cases_on `calldata_dispatch_mods mods exps tx.calldata`
  >- (fs[calldata_result_rel_mods_def] >> metis_tac[]) >>
  rename1 `calldata_dispatch_mods mods exps tx.calldata = SOME entry` >>
  PairCases_on `entry` >>
  rename1 `calldata_dispatch_mods mods exps tx.calldata = SOME (f,vals)` >>
  qabbrev_tac `td = tx with <|function_name := f; args := vals|>` >>
  `td.target = tx.target` by simp[Abbr `td`] >>
  qpat_x_assum `calldata_result_rel_mods _ _ _ _ _ _ _ _` mp_tac >>
  simp[calldata_result_rel_mods_def] >>
  qpat_assum `Abbrev (td = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[call_result_rel_mods_def] >>
  disch_then (strip_assume_tac o MATCH_MP gas_readings_rel_exists) >>
  Cases_on `call_external (SOME (MAP SND (call_trace es))) gs am td` >>
  rename1 `call_external _ _ _ _ = (res,p)` >> PairCases_on `p` >>
  gvs[] >> drule_all linked_call_at_effects >> strip_tac >-
    (irule storage_ok_target >> qexists_tac `td` >> simp[] >>
     irule linked_call_effects_storage_ok >>
     fs[call_within_mods_def, Abbr `td`] >> metis_tac[]) >>
  metis_tac[]
QED
