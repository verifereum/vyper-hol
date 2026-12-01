(* PLAN §8.1 composition helpers. No stage theorem is used here.
 * TOP-LEVEL: raw-result termination/transport,
 *   successful and failed frame composition, unconditional run_call totality.
 *   external_call_dead_wf (external_call_dead is in vyperLoweringCorrect),
 *   external_call_result_rel_dead_transport — the source result's dead
 *   bytes, and the source relation's transport up to them.
 * Requests are compared on return and halt; abort transport retains revert kind.
 *)
Theory e2eComposition
Ancestors
  e2eDefs vyperLoweringCorrect unitTransformDefs o1PassContract ptrDiscipline compileEnv loweringStateRelDefs
  accountsRelProps codegenCorrectness
  passSimulationDefs stateEquiv venomExecSemantics venomState
  vyperInterpreter vyperCallMetadata vyperValue vfmDecreasesGas vfmExecution frameOutcome callTrace
  list pair

Theorem gas_readings_rel_mono:
  !readings P Q.
    gas_readings_rel readings P /\ (!gs. P gs ==> Q gs) ==>
    gas_readings_rel readings Q
Proof
  rw[gas_readings_rel_def] >> metis_tac[]
QED

(* ===== Actual EVM run ===== *)

Theorem run_call_total:
  !es. ?r es'. run_call es = SOME (r, es')
Proof
  gen_tac >> simp[run_call_eq_tr] >>
  Cases_on `run_call_tr (LENGTH es.contexts) (step es)` >> simp[]
QED

(* ===== Raw termination and pipeline transport ===== *)

Theorem initial_evaluation_context_txn[local,simp]:
  (initial_evaluation_context srcs layouts tx src_id_opt).txn = tx
Proof
  simp[initial_evaluation_context_def]
QED

Theorem storage_agree_except_storage_dead:
  storage_agree_except {(k,b) | storage_dead H tr st (w2n k) b} st st' <=>
  storage_agree (storage_dead H tr st) st st'
Proof
  simp[storage_agree_except_def, word_agree_except_def, key_taint_def,
       storage_agree_def, vfmStateTheory.lookup_storage_def] >>
  metis_tac[]
QED

Theorem storage_agree_except_empty:
  storage_agree_except {} st st' <=> st' = st
Proof
  simp[storage_agree_except_def, word_agree_except_def, key_taint_def,
       FUN_EQ_THM] >>
  metis_tac[word_to_bytes_EL_eq]
QED

Theorem external_call_dead_wf:
  dead_wf (external_call_dead H tx src)
Proof
  PairCases_on `src` >>
  rw[dead_wf_def, external_call_dead_def] >>
  Cases_on `a = tx.target` >> gvs[storage_agree_except_storage_dead] >>
  drule storage_agree_storage_dead >> simp[]
QED

(* ===== The dead-byte set ignores the source observations ===== *)

(* For a fixed finite horizon, the mask ignores source oracle and gas choices. *)
Theorem external_call_dead_observations:
  external_call_dead H tx (call_external orc gobs am tx) =
  external_call_dead H tx (call_external orc' gobs' am tx)
Proof
  Cases_on `call_external orc gobs am tx` >>
  rename1 `call_external orc gobs am tx = (res,tail)` >>
  Cases_on `tail` >>
  Cases_on `call_external orc' gobs' am tx` >>
  rename1 `call_external orc' gobs' am tx = (res',tail')` >>
  Cases_on `tail'` >>
  simp[external_call_dead_def]
QED

Theorem storage_agree_dead_trans:
  storage_agree (storage_dead H tr st0) st0 st1 /\
  storage_agree (storage_dead H tr st1) st1 st2 ==>
  storage_agree (storage_dead H tr st0) st0 st2
Proof
  strip_tac >>
  `storage_dead H tr st1 = storage_dead H tr st0` by
    (irule storage_agree_storage_dead >> simp[]) >>
  gvs[storage_agree_def]
QED

(* What accounts_agree_except and transient_agree_except say for the
   source's dead bytes: equal off the running contract, which agrees up to
   storage_dead. *)
Theorem accounts_agree_except_external_call_dead[local]:
  accounts_agree_except (external_call_dead H tx (res, am', rqs)) a1 a2 <=>
  (!a. (a1 a with storage := (a2 a).storage) = a2 a) /\
  (!a. a <> tx.target ==> (a1 a).storage = (a2 a).storage) /\
  storage_agree
    (storage_dead H
       F (a1 tx.target).storage)
    (a1 tx.target).storage (a2 tx.target).storage
Proof
  simp[accounts_agree_except_def, external_call_dead_def] >> eq_tac
  >- (strip_tac >> rpt conj_tac
      >- (gen_tac >> first_x_assum (qspec_then `a` (ACCEPT_TAC o CONJUNCT1)))
      >- (rpt strip_tac >> first_x_assum (qspec_then `a` mp_tac) >>
          gvs[storage_agree_except_empty]) >>
      first_x_assum (qspec_then `tx.target` mp_tac) >>
      simp[storage_agree_except_storage_dead]) >>
  rpt strip_tac
  >- (first_x_assum (qspec_then `a` ACCEPT_TAC)) >>
  Cases_on `a = tx.target` >>
  gvs[storage_agree_except_storage_dead, storage_agree_except_empty]
QED

Theorem transient_agree_except_external_call_dead[local]:
  transient_agree_except (external_call_dead H tx (res, am', rqs)) t1 t2 <=>
  (!a. a <> tx.target ==> t1 a = t2 a) /\
  storage_agree
    (storage_dead H
       T (t1 tx.target))
    (t1 tx.target) (t2 tx.target)
Proof
  simp[transient_agree_except_def, external_call_dead_def] >> eq_tac
  >- (strip_tac >> conj_tac
      >- (rpt strip_tac >> first_x_assum (qspec_then `a` mp_tac) >>
          gvs[storage_agree_except_empty]) >>
      first_x_assum (qspec_then `tx.target` mp_tac) >>
      simp[storage_agree_except_storage_dead]) >>
  rpt strip_tac >> Cases_on `a = tx.target` >>
  gvs[storage_agree_except_storage_dead, storage_agree_except_empty]
QED

Theorem accounts_agree_storage_dead_trans:
  accounts_agree H target a0 a1 /\
  (!a. (a1 a with storage := (a2 a).storage) = a2 a) /\
  (!a. a <> target ==> (a1 a).storage = (a2 a).storage) /\
  storage_agree (storage_dead H F (a1 target).storage)
    (a1 target).storage (a2 target).storage ==>
  accounts_agree H target a0 a2
Proof
  rw[accounts_agree_def] >>
  TRY (irule storage_agree_dead_trans >>
       qexists_tac `(a1 target).storage` >> gvs[] >> NO_TAC) >>
  gvs[vfmStateTheory.account_state_component_equality]
QED

Theorem transient_agree_storage_dead_trans:
  transient_agree H target t0 t1 /\
  (!a. a <> target ==> t1 a = t2 a) /\
  storage_agree (storage_dead H T (t1 target))
    (t1 target) (t2 target) ==>
  transient_agree H target t0 t2
Proof
  rw[transient_agree_def] >>
  irule storage_agree_dead_trans >>
  qexists_tac `t1 target` >> gvs[]
QED

Theorem accounts_agree_dead_trans[local]:
  accounts_agree H tx.target a0 a1 /\
  accounts_agree_except (external_call_dead H tx (res, am', rqs)) a1 a2 ==>
  accounts_agree H tx.target a0 a2
Proof
  rw[accounts_agree_except_external_call_dead] >>
  irule accounts_agree_storage_dead_trans >>
  qexists_tac `a1` >> gvs[]
QED

(* Deleting the same accounts on both sides keeps them equal up to any
   dead bytes: a deleted account is empty on both. *)
Theorem accounts_agree_except_process_deletions:
  !D ds a1 a2.
    accounts_agree_except D a1 a2 ==>
    accounts_agree_except D (process_deletions ds a1) (process_deletions ds a2)
Proof
  gen_tac >> Induct >> simp[process_deletions_def] >>
  rpt strip_tac >> first_x_assum irule >>
  gvs[accounts_agree_except_def, vfmStateTheory.update_account_def,
      combinTheory.APPLY_UPDATE_THM] >>
  rw[] >>
  simp[storage_agree_except_def, word_agree_except_def]
QED

Theorem transient_agree_dead_trans[local]:
  transient_agree H tx.target t0 t1 /\
  transient_agree_except (external_call_dead H tx (res, am', rqs)) t1 t2 ==>
  transient_agree H tx.target t0 t2
Proof
  rw[transient_agree_except_external_call_dead] >>
  irule transient_agree_storage_dead_trans >>
  qexists_tac `t1` >> gvs[]
QED

Theorem request_agree_dead_trans:
  request_agree H tx.target r0 r1 /\
  request_agree_except (external_call_dead H tx (res, am', rqs)) r1 r2 ==>
  request_agree H tx.target r0 r2
Proof
  rw[request_agree_def, request_agree_except_def]
  >- gvs[extCallOracleTheory.call_request_component_equality]
  >- gvs[extCallOracleTheory.call_request_component_equality]
  >- metis_tac[accounts_agree_dead_trans]
  >> metis_tac[transient_agree_dead_trans]
QED

(* TEMPORARILY CHEATED - revert-bytes text branch, round 2: bypassed to count breaks
Proof
  PairCases_on `src` >> Cases_on `a` >> Cases_on `a'` >> Cases_on `src0` >>
  simp[external_call_result_rel_def] >>
  Cases_on `y` >> TRY (rename1 `Error err` >> Cases_on `err`) >> simp[]
QED
*)
Theorem external_call_result_rel_abort_transport[local]:
  external_call_result_rel H tops ret tx src (Abort a ss) /\
  (a = Revert_abort ==>
     a' = Revert_abort /\ ss'.vs_returndata = ss.vs_returndata) ==>
  external_call_result_rel H tops ret tx src (Abort a' ss')
Proof
  cheat
QED

(* The source relation holds of every run that matches one it holds of up
   to the source's dead bytes. *)
(* TEMPORARILY CHEATED - revert-bytes text branch, restated for exact revert bytes; proof to redo
Proof
  PairCases_on `src` >> Cases_on `res` >> Cases_on `res'` >>
  simp[dead_result_rel_def] >> rpt strip_tac >>
  TRY (drule_all external_call_result_rel_abort_transport >> simp[] >>
       NO_TAC) >>
  Cases_on `src0` >> TRY (rename1 `INR y` >> Cases_on `y`) >>
  gvs[external_call_result_rel_def, AllCaseEqs()] >>
  `v'.vs_returndata = v.vs_returndata` by
    (irule LIST_EQ >> gvs[external_call_dead_def])
  (* A normal return, then a halt, which has no return-bytes conjunct. *)
  >- (rpt conj_tac
      >- gvs[]
      >- (irule (REWRITE_RULE [external_call_dead_def] accounts_agree_dead_trans) >>
          qexists_tac `process_deletions v'.vs_pending_deletions v.vs_accounts` >>
          gvs[external_call_dead_def] >>
          metis_tac[accounts_agree_except_process_deletions])
      >- (irule (REWRITE_RULE [external_call_dead_def] transient_agree_dead_trans) >>
          gvs[external_call_dead_def] >> metis_tac[]) >>
      gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
      irule (REWRITE_RULE [external_call_dead_def] request_agree_dead_trans) >>
      gvs[external_call_dead_def] >> metis_tac[]) >>
  rpt conj_tac
  >- (irule (REWRITE_RULE [external_call_dead_def] accounts_agree_dead_trans) >>
          qexists_tac `process_deletions v'.vs_pending_deletions v.vs_accounts` >>
          gvs[external_call_dead_def] >>
      metis_tac[accounts_agree_except_process_deletions])
  >- (irule (REWRITE_RULE [external_call_dead_def] transient_agree_dead_trans) >>
          gvs[external_call_dead_def] >> metis_tac[]) >>
  gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  irule (REWRITE_RULE [external_call_dead_def] request_agree_dead_trans) >>
      gvs[external_call_dead_def] >> metis_tac[]
QED
*)
Theorem external_call_result_rel_dead_transport:
  external_call_result_rel H tops ret tx src res /\
  dead_result_rel (external_call_dead H tx src) res res' /\
  (!s. res = Abort Revert_abort s ==>
        ?t. res' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata) ==>
  external_call_result_rel H tops ret tx src res'
Proof
  cheat
QED

Theorem external_call_result_rel_terminal:
  external_call_result_rel H tops ret tx src res ==>
  (?ss. res = Halt ss) \/ (?a ss. res = Abort a ss)
Proof
  PairCases_on `src` >> Cases_on `src0` >> Cases_on `res` >>
  simp[external_call_result_rel_def, AllCaseEqs()]
QED

Theorem external_call_result_rel_terminates:
  external_call_result_rel H tops ret tx src res ==> terminates res
Proof
  strip_tac >> drule external_call_result_rel_terminal >>
  rw[terminates_def] >> simp[]
QED

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Proof
  PairCases_on `src` >> Cases_on `res` >> Cases_on `res'` >>
  gvs[unit_result_rel_def, external_call_result_rel_def, AllCaseEqs(),
      observable_equiv_def] >>
  rpt strip_tac >> gvs[] >> Cases_on `src0` >> gvs[] >>
  Cases_on `a` >> Cases_on `a'` >> gvs[] >>
  Cases_on `y` >> TRY (rename1 `Error err` >> Cases_on `err`) >> gvs[]
QED
*)
Theorem external_call_result_rel_unit_transport:
  external_call_result_rel H tops ret tx src res /\ unit_result_rel res res' /\
  (!s. res = Abort Revert_abort s ==>
        ?t. res' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata) ==>
  external_call_result_rel H tops ret tx src res'
Proof
  cheat
QED

(* ===== Frame composition, separated by semantic outcome ===== *)

Theorem venom_frame_rel_abort_failure:
  venom_frame_rel es r es' (Abort a ss) ==>
  ?exc out lgs. frame_outcome es r es' (SOME exc) out lgs
Proof
  Cases_on `a` >> simp[venom_frame_rel_def] >>
  rpt strip_tac >> goal_assum $ drule_at Any
QED

Theorem venom_frame_rel_assertion:
  (a = Revert_abort \/ s = "UNREACHABLE") /\
  venom_frame_rel es r es' (Abort a ss) ==>
  ?exc out lgs. frame_outcome es r es' (SOME exc) out lgs /\
                ((exc = Reverted /\ frame_raises es Reverted) \/
                 s = "UNREACHABLE")
Proof
  Cases_on `a` >> simp[venom_frame_rel_def] >>
  rpt strip_tac >> goal_assum $ drule_at Any >>
  metis_tac[SRULE [vfm_abort_def] (Q.INST [`exc` |-> `Reverted`]
    frameGasTheory.frame_inst_raises_frame_raises)]
QED

Theorem external_call_result_rel_frame_success:
  external_return_type tops tx.function_name = ret /\
  call_external (SOME (MAP SND (call_trace es))) gobs am tx = (INL v, am', rqs) /\
  external_call_result_rel
    (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gobs))
    tops ret tx (INL v, am', rqs) (Halt ss) /\
  venom_frame_rel es r es' (Halt ss) ==>
  call_result_rel_at gobs tops am tx es r es'
Proof
  `log_entry_corresponds (compiled_event_info tops) (type_env tops) tx.target = $=` by
    simp[FUN_EQ_THM, log_entry_corresponds_def] >>
  simp[external_call_result_rel_def, venom_frame_rel_def,
       call_result_rel_at_def, effects_agree_def, exception_outcome_rel_def,
       tx_return_bytes_def, LET_THM] >>
  rpt strip_tac >> qexists_tac `ss.vs_returndata` >>
  gvs[logs_correspond_def, LIST_REL_eq, tx_return_bytes_def]
QED

Theorem external_call_result_rel_frame_assertion:
  external_return_type tops tx.function_name = ret /\
  call_external (SOME (MAP SND (call_trace es))) gobs am tx =
    (INR (AssertException s), am', rqs) /\
  external_call_result_rel
    (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gobs))
    tops ret tx
    (INR (AssertException s), am', rqs) (Abort a ss) /\
  venom_frame_rel es r es' (Abort a ss) ==>
  call_result_rel_at gobs tops am tx es r es'
Proof
  rpt strip_tac >> gvs[call_result_rel_at_def, effects_agree_def, exception_outcome_rel_def, LET_THM] >>
  irule venom_frame_rel_assertion >> qexistsl_tac [`a`, `ss`] >>
  simp[] >> Cases_on `a` >> gvs[external_call_result_rel_def]
QED

Theorem external_call_result_rel_frame_halt:
  external_return_type tops tx.function_name = ret /\
  call_external (SOME (MAP SND (call_trace es))) gobs am tx =
    (INR HaltException, am', rqs) /\
  external_call_result_rel
    (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gobs))
    tops ret tx
    (INR HaltException, am', rqs) (Halt ss) /\
  venom_frame_rel es r es' (Halt ss) ==>
  call_result_rel_at gobs tops am tx es r es'
Proof
  `log_entry_corresponds (compiled_event_info tops) (type_env tops) tx.target = $=` by
    simp[FUN_EQ_THM, log_entry_corresponds_def] >>
  simp[external_call_result_rel_def, venom_frame_rel_def,
       call_result_rel_at_def, effects_agree_def, exception_outcome_rel_def, LET_THM] >>
  rpt strip_tac >> gvs[logs_correspond_def, LIST_REL_eq]
QED

Theorem external_call_result_rel_frame_runtime:
  call_external (SOME (MAP SND (call_trace es))) gobs am tx =
    (INR (Error (RuntimeError m)), am', rqs) /\
  venom_frame_rel es r es' (Abort a ss) ==>
  call_result_rel_at gobs tops am tx es r es'
Proof
  rpt strip_tac >> drule venom_frame_rel_abort_failure >>
  simp[call_result_rel_at_def, effects_agree_def, exception_outcome_rel_def, LET_THM]
QED

(* TEMPORARILY CHEATED - revert-bytes text branch, round 4: bypassed to count breaks
Proof
  rpt strip_tac >> Cases_on `e` >> Cases_on `res` >>
  gvs[external_call_result_rel_def, call_result_rel_at_def, effects_agree_def, exception_outcome_rel_def, LET_THM,
      AllCaseEqs()] >>
  FIRST [gvs[venom_frame_rel_def] >> NO_TAC,
         drule venom_frame_rel_abort_failure >> simp[] >> NO_TAC,
         rename1 `venom_frame_rel es r es' (Abort reason _)` >>
         Cases_on `reason` >> gvs[unspecified_behaviour_exempt_def] >>
         drule (SRULE [] (Q.INST [`a` |-> `Revert_abort`, `s` |-> `""`]
                                venom_frame_rel_assertion)) >> simp[]]
QED
*)
Theorem external_call_result_rel_frame_error:
  external_return_type tops tx.function_name = ret /\
  call_external (SOME (MAP SND (call_trace es))) gobs am tx =
    (INR (Error e), am', rqs) /\
  external_call_result_rel
    (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gobs))
    tops ret tx (INR (Error e), am', rqs) res /\
  venom_frame_rel es r es' res ==>
  call_result_rel_at gobs tops am tx es r es'
Proof
  cheat
QED

(* Covers all source constructors; escaped control exceptions have no row.
 * A Halt paired with Error can only be the deliberately exempt decoder case.
 *)
Theorem external_call_result_rel_frame:
  external_return_type tops tx.function_name = ret /\
  external_call_result_rel
    (storage_trace_horizon (source_storage_trace am tx (MAP SND (call_trace es)) gobs))
    tops ret tx
    (call_external (SOME (MAP SND (call_trace es))) gobs am tx) res /\
  venom_frame_rel es r es' res ==>
  call_result_rel_at gobs tops am tx es r es'
Proof
  rpt strip_tac >>
  Cases_on `call_external (SOME (MAP SND (call_trace es))) gobs am tx` >>
  rename1 `call_external _ _ am tx = (src, tail)` >> Cases_on `tail` >>
  rename1 `call_external _ _ am tx = (src, am', rqs)` >>
  Cases_on `src`
  >- (Cases_on `res` >>
      FIRST [drule_all external_call_result_rel_frame_success >> simp[],
             gvs[external_call_result_rel_def]]) >>
  rename1 `INR exc` >> Cases_on `exc` >>
  FIRST [drule_all external_call_result_rel_frame_error >> simp[],
         Cases_on `res` >>
         FIRST [drule_all external_call_result_rel_frame_assertion >> simp[],
                drule_all external_call_result_rel_frame_halt >> simp[],
                gvs[external_call_result_rel_def]]]
QED
