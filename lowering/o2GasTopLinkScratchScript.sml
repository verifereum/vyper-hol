(*
 * Scratch: the premises of the gas link of a call that is not static, the
 * half of the first O2 top that reads events.  The link itself,
 * o2_call_gas_link_idle_fwd, is in o2CallSimLinkScratch.
 *
 * vyper_call_correct_mods_o2 splits on txp.is_static.
 * o2_static_call_gas_link_idle_fwd is the static half.  This is the other
 * one, and o2_gas_chain_upto (o2GasTopConsumerScratch) serves it: O1's
 * vyper_call_correct_guarded_mods reaches the same relation through
 * focus_producer_finalizer_static_own, whose premise is, for each readings
 * list, one fuel, a count of marked events and o1_safe_upto up to it.  The O2
 * form of that theorem would cite o2_pre_walk_upto and o2_gas_chain_upto, and
 * has no text.
 *)
Theory o2GasTopLinkScratch
Ancestors
  o2GasTopConsumerScratch[qualified,ignore_grammar]
  o2SourceCutClausesScratch[qualified,ignore_grammar] o2IdleFwdDriver
  o2IdleFwdTexts o2CompileEntry e2eModsDefs e2eDefs gasReadingsMaskScratch
  e2eEntry compileUnit
  vyperCompiler vyperTypeContract sourceUnitExecutionMods gasSummary
  callTrace frameOutcome vfmExecution asmOptimizer o1PassContract
  venomPipelineRunner venomPolicyTypes
  o2UntiedResult o2UntiedMaskResultScratch vyperStorageFootprint vyperContext

val _ = Parse.hide "tops";

(* The static link's premises with txp.is_static negated and the callee's
   starting taint at T in the certificate, as retaint_premises
   (o2GasMaskLinkScratch) has it at step 2.  Giver at the call:
   linked_runtime_certificate_at_T.  The static link's own text keeps the
   ordinary certificate. *)
val premises =
  let
    val static = ``txp.is_static``
    val old = ``source_unit_execution_correct_with_mods``
    val new = ``o2SourceCutClausesScratch$source_unit_execution_correct_retaint T``
    val hyps = strip_conj (fst (dest_imp (snd (strip_forall
                 (concl o2_static_call_gas_link_idle_fwd)))))
    val _ = List.exists (aconv static) hyps orelse
      raise Fail "txp.is_static not found"
    val _ = length (filter (free_in old) hyps) = 1 orelse
      raise Fail "one certificate expected"
  in list_mk_conj (map (fn h => if aconv h static then mk_neg h
                                else Term.subst [old |-> new] h) hyps) end;

(* The source's storage fact at every readings list.  Giver at a top:
   valid_horizon_for_dispatch_mods and valid_horizon_call_storage_ok, from
   storage_ok, call_within_mods and the call's dispatch. *)
val storage_everywhere = ``
  !gobs. call_storage_ok am txp (MAP SND (call_trace es)) gobs``;

(* The two ties of an entry state: the call's code, and the outcomes of a
   variant of it. *)
Theorem call_entry_variant_ties:
  call_state_rel_mods mods exps runtime_bc am tx es /\
  vs0 = entry_venom_state prog cplan es with vs_labels := labels /\
  raw_variant fmp vs vs0 ==>
  tx with code := vs0.vs_code = tx /\ vs.vs_outcomes = MAP SND (call_trace es)
Proof
  strip_tac >>
  drule_then assume_tac callRawVariantTheory.raw_variant_outcomes >>
  qpat_assum `call_state_rel_mods mods exps runtime_bc am tx es`
    (strip_assume_tac o REWRITE_RULE [call_state_rel_mods_def]) >>
  qpat_assum `frame_tx_rel tx es ctxt`
    (strip_assume_tac o REWRITE_RULE [frame_tx_rel_def]) >>
  conj_tac
  >- (qpat_assum `vs0 = _` (fn th => PURE_REWRITE_TAC [th]) >>
      simp[entry_venom_state_frame_fields, vyperContextTheory.call_txn_component_equality]) >>
  qpat_assum `vs.vs_outcomes = vs0.vs_outcomes` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `vs0 = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[entry_venom_state_frame_fields]
QED

(* The certificate's definition with its two focus disjuncts taken out and
   every other word kept. *)
val exit_certificate =
  let
    val (funcs, body) = strip_exists (rhs (concl (SPEC_ALL
      sourceUnitExecutionModsTheory.source_unit_execution_correct_with_mods_def)))
    val (context, arms) = front_last (strip_conj body)
    val (sources, source_arms) = strip_exists (snd (dest_disj arms))
    val (source, result_arms) = dest_conj source_arms
    val exit_arm = snd (dest_disj result_arms)
    val _ = free_in ``exit_result`` exit_arm orelse
      raise Fail "the exit arm was not found"
  in
    list_mk_exists (funcs, list_mk_conj (context @
      [list_mk_exists (sources, mk_conj (source, exit_arm))]))
    |> Term.subst [``tx:call_txn`` |-> ``txp:call_txn``]
  end;

(* No filling is a focus filling: call_state_rel_mods excludes the exempt
   source result, and the storage fact excludes the other focus arm. *)
Theorem o2_call_certificate_exits:
  ^(gen_all ``^premises /\ ^storage_everywhere ==>
  !shadow_ctx marks vs.
    raw_variant fmp vs vs0 /\
    source_unit_execution_correct_with_mods shadow_ctx
      marks mods exps ret am txp unit vs ==>
    ^exit_certificate``)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`prog` |-> `prog'`, `labels` |-> `n2w o_f lo_reloc prog prog'`,
                  `runtime_bc` |-> `assemble prog'`]
    call_entry_variant_ties) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `txp = tx` by (qpat_assum `txp = tx with code := _` (fn th => PURE_REWRITE_TAC [th]) >>
                 first_assum ACCEPT_TAC) >>
  qpat_x_assum `source_unit_execution_correct_with_mods _ marks _ _ _ _ _ _ vs`
    (strip_assume_tac o REWRITE_RULE [source_unit_execution_correct_with_mods_def])
  >- (qpat_x_assum `!tail. ~call_storage_ok am txp _ _` (qspec_then `[]` mp_tac) >>
      qpat_assum `vs.vs_outcomes = _` (fn th => PURE_REWRITE_TAC [th, listTheory.APPEND_NIL]) >>
      qpat_assum `!gobs. call_storage_ok am txp _ gobs`
        (qspec_then `gas_explicit marks vs.vs_gas_readings` (fn th => simp_tac bool_ss [th])))
  >- (`call_external_trace (SOME (MAP SND (call_trace es)))
         (gas_explicit marks vs.vs_gas_readings) am tx = (res,am',rqs,obs)` by
        (qpat_assum `!tail. call_external_trace _ _ _ _ = _` (qspec_then `[]` mp_tac) >>
         qpat_assum `txp = tx` (fn ht => qpat_assum `vs.vs_outcomes = _`
           (fn ho => PURE_REWRITE_TAC [ht,ho,listTheory.APPEND_NIL])) >> simp_tac bool_ss []) >>
      `source_result_ok res` by
        (qpat_assum `call_external_trace _ _ am tx = _` (fn hc =>
         qpat_assum `call_state_rel_mods mods exps (assemble prog') am tx es` (fn hr =>
           ACCEPT_TAC (MATCH_MP totalBalanceOverflowTheory.call_state_rel_mods_no_recipient_overflow
             (CONJ hr hc))))) >>
      qpat_x_assum `source_result_ok res` mp_tac >>
      qpat_x_assum `source_exempt_mods mods (res,am',rqs)` mp_tac >>
      simp_tac (srw_ss()) [vyperBalanceOverflowTheory.source_result_ok_def,
        e2eModsSourceBoundaryTheory.source_exempt_mods_def,
        sourceExemptModsTheory.unspecified_behaviour_exempt_mods_def] >>
      BasicProvers.EVERY_CASE_TAC >> simp[]) >>
  rename1 `exit_result exit` >>
  qexistsl [`func`,`shadow_func`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl [`res`,`am'`,`rqs`,`obs`] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `exit` >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* call_result_rel_from_readings_mods over gas_readings_mask_rel and the untied
   relation. *)
Theorem call_result_rel_o2_untied_from_mask_readings_mods:
  source_typing_ok_mods mods exps am tx /\ source_deployment_rel_mods mods exps am tx /\
  (!gobs. valid_horizon (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am []) H (source_storage_trace am tx (MAP SND (call_trace es)) gobs)) /\
  gas_readings_mask_rel (gas_readings es)
    (\gobs. call_storage_ok am tx (MAP SND (call_trace es)) gobs ==>
            call_result_rel_at_mods_o2_untied gobs mods exps am tx es r es') ==>
  call_result_rel_mods_o2_untied_mask H mods exps am tx es r es'
Proof
  simp[call_result_rel_mods_o2_untied_mask_def] >> strip_tac >>
  drule_all linkedCallPremisesTheory.source_typing_ok_runtime_ready_mods >> strip_tac >>
  drule gas_readings_mask_rel_mono >> disch_then irule >>
  qx_gen_tac `gobs` >> BETA_TAC >> strip_tac >>
  qpat_assum `!gobs. valid_horizon _ _ _ _` (qspec_then `gobs` assume_tac) >>
  conj_tac
  >- (qpat_x_assum `call_storage_ok _ _ _ gobs ==> _` irule >>
      irule guardSourceAlignmentTheory.valid_horizon_call_storage_ok >> qexists_tac `H` >> simp[]) >>
  qabbrev_tac `os = MAP SND (call_trace es)` >>
  Cases_on `call_external_trace (SOME os) gobs am tx` >>
  rename1 `call_external_trace _ _ _ _ = (res,rest)` >>
  PairCases_on `rest` >>
  rename1 `call_external_trace _ _ _ _ = (res,am',rqs,obs)` >>
  drule vyperInterpreterTheory.call_external_trace_result >> strip_tac >>
  drule_all e2eLifecycleTheory.call_external_static_fields >> strip_tac >>
  `valid_horizon (initial_evaluation_context am.sources am.layouts tx NONE)
     (initial_state am []) H obs` by fs[] >>
  drule_all vyperCallFiniteStorageTheory.call_external_storage_well_formed_on >> strip_tac >>
  `!b slot tv. MEM (b,slot,tv) (FST H) ==>
      slots_in_range empty_storage (w2n slot) tv` by
    (rpt strip_tac >>
     irule (CONJUNCT1 vyperLookupStorageTheory.slots_in_range_zero_reads) >>
     simp[vyperStorageTheory.read_slot_def, vfmStateTheory.lookup_storage_def,
          vfmStateTheory.empty_storage_def] >>
     qexistsl_tac [`w2n slot`,
       `vyperStorageBackend$get_storage (initial_evaluation_context am.sources am.layouts tx NONE)
          (initial_state am' []) b`] >>
     qpat_assum `storage_well_formed_on _ (initial_state am' []) (FST H)`
       (mp_tac o Q.SPECL [`b`, `slot`, `tv`] o
        REWRITE_RULE [vyperStorageFootprintTheory.storage_well_formed_on_def]) >>
     simp[]) >>
  fs[e2eCorrectnessTheory.storage_ok_def, e2eCorrectnessTheory.horizon_ok_def,
     valid_horizon_def] >>
  first_assum ACCEPT_TAC
QED
