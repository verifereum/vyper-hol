(* Scratch check of the H7 consumer using the proved source prefix fact
   as a premise to avoid importing the full source proof here. *)
Theory guardCompilerReadingsText
Ancestors
  e2eRequestCutDefs e2eDefs vfmAccountFrame vyperStorageFootprint
  vyperInterpreter vyperState vyperStorageBackend vfmState vfmContext
  callTraceFrameProvenance callTraceFrame callTrace guardReentryCode guardReentryAccounts
  guardPushProjections immutableSectionRel vfmExecution vfmExecutionProp
  e2eCorrectness e2eComposition e2eProducers frameOutcome
  e2eOptEntry immutableCodeLayout ownSymSrcUnit o1PipelineCompose
  asmFrameRel unitTransformDefs guardCompilerReadingsDirect
  guardTerminalBackend guardSourceAlignment asmOptimizer asmOptNonemptyFinalizer
  vfmAccountDeletion e2eEntry
  vyperCallFiniteStorageSupport guardRequestCutAlignment loweringCalldataCorrect
  callRawVariant sourceUnitExecution vyperLoweringCorrect gasSummary
  stackPlanGen
  vfmDecreasesGas relation pair arithmetic list
  gasFocusPacketPipelineStages
  gasMaskProjection gasEvents gasExplicitSites
  venomState sorting
Libs
  stepInstBaseLib

val _ = Parse.hide "tops";

Theorem guard_compiler_readings:
  s1_request_prefix tops ==>
  call_guard_gas_link_stmt /\
  vyper_call_staging fin policy tops runtime_bc am tx ret es /\
  vyper_closed_world fin policy tops runtime_bc am tx H es /\
  run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' ==>
  gas_readings_rel (gas_readings es)
    (\gs.
       (call_storage_ok am tx (MAP SND (call_trace es)) gs ==>
        call_result_rel_at gs tops am tx es r es') /\
       !res am' rqs obs pre rq co sfx.
         call_external_trace (SOME (MAP SND (call_trace es))) gs am tx =
           (res,am',rqs,obs) /\
         obs = pre ++ StorageOutcome rq co :: sfx /\
         valid_horizon (initial_evaluation_context am.sources am.layouts tx NONE)
           (initial_state am []) H pre ==>
         (co.co_accounts = rq.cr_accounts /\ co.co_tStorage = rq.cr_tStorage) \/
         ?rq'. MEM (rq',co) (call_trace es) /\ request_agree H tx.target rq rq')
Proof
  disch_tac >>
  strip_tac >>
  qpat_assum `call_guard_gas_link_stmt`
    (qspecl_then [`fin`, `policy`, `tops`, `runtime_bc`, `am`,
      `tx`, `ret`, `es`, `r`, `es'`] mp_tac o
      REWRITE_RULE [call_guard_gas_link_stmt_def]) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn bridge => match_mp_tac (MATCH_MP
    (REWRITE_RULE [GSYM AND_IMP_INTRO] gas_readings_rel_mono) bridge)) >>
  qx_gen_tac `gs` >> BETA_TAC >>
  disch_then (qx_choosel_then
    [`rpolicy`, `unit`, `out`, `prog`, `prog'`, `cplan`, `fmp`, `vs`, `marks`, `tail`]
    (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `vs0 = opt_entry_state_own prog prog' cplan es` >>
  qabbrev_tac `txp = tx with code := vs0.vs_code` >>
  `txp.target = tx.target` by simp[Abbr `txp`] >>
  qpat_assum `vyper_call_staging _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vyper_call_staging_def]) >>
  `external_return_type tops tx.function_name = ret` by
    (qpat_assum `dispatched_vyper_call _ _ _ _`
       (mp_tac o REWRITE_RULE [dispatched_vyper_call_def]) >>
     strip_tac >> simp[external_return_type_def]) >>
  qpat_assum `vyper_frame_staging _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vyper_frame_staging_def]) >>
  qpat_x_assum `?deploy_bc. compile_vyper _ _ _ = _`
    (qx_choose_then `deploy_bc` assume_tac) >>
  `call_state_rel tops (assemble prog') am tx es` by metis_tac[] >>
  `txp = tx` by
    metis_tac[Abbr `txp`, Abbr `vs0`, opt_entry_own_txp_identity] >>
  conj_tac
  >- (strip_tac >>
      qspecl_then [`fin`, `policy`, `tops`, `deploy_bc`,
        `runtime_bc`, `rpolicy`, `unit`, `out`, `prog`, `prog'`,
        `cplan`, `am`, `tx`, `txp`, `ret`, `es`, `vs0`, `fmp`,
        `vs`, `marks`] mp_tac vyper_call_correct_at_marks_own >>
      impl_tac
      >- (asm_simp_tac bool_ss [Abbr `vs0`, Abbr `txp`] >>
          metis_tac[]) >>
      strip_tac >> gvs[] >> metis_tac[]) >>
  map_every qx_gen_tac [`res`, `am'`, `rqs`, `obs`, `pre`, `rq`,
    `co`, `sfx`] >> strip_tac >>
  `vs.vs_outcomes = MAP SND (call_trace es)` by
    (drule raw_variant_outcomes >>
     simp[Abbr `vs0`, opt_entry_state_own_def, entry_venom_state_frame_fields]) >>
  `~source_exempt tops (res,am',rqs)` by
    (drule call_external_trace_result >> strip_tac >>
     fs[vyper_closed_world_def] >>
     qpat_assum `call_external _ gs am tx = _` (fn source_result =>
       qpat_assum `!gobs. ~source_exempt _ (call_external _ _ _ _)`
         (qspec_then `gs` (ACCEPT_TAC o REWRITE_RULE [source_result])))) >>
  qpat_assum `!tail' res am' rqs obs obs_pre rq outcome sfx H. _`
    (qspecl_then [`tail`, `res`, `am'`, `rqs`, `obs`, `pre`,
      `rq`, `co`, `sfx`, `H`] mp_tac) >>
  impl_tac
  >- (asm_simp_tac bool_ss [Abbr `vs0`, Abbr `txp`] >> metis_tac[]) >>
  strip_tac >> Cases_on `computed_precompile rq` >- gvs[] >>
  qpat_x_assum `~computed_precompile rq ==> _`
    (map_every assume_tac o CONJUNCTS o UNDISCH) >>
  qpat_x_assum `?fn inst s fuel s'. raw_reachable vs _ fn inst s /\ _`
    (qx_choosel_then [`fn`, `inst`, `s`, `fuel`, `s'`]
      (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `k = recorded_outcomes_count pre` >>
  qabbrev_tac `D = cx_dead H
    (initial_evaluation_context am.sources am.layouts txp NONE)` >>
  `k < LENGTH (call_requests es) /\
   request_agree_except D (EL k s'.vs_requests) (EL k (call_requests es)) /\
   s.vs_outcomes <> [] /\
   MEM (EL k (call_requests es), HD s.vs_outcomes) (call_trace es)` by
    (qpat_x_assum `(?fn' inst' t fuel' t'. raw_reachable _ _ fn' inst' t /\ _) \/ _`
       (DISJ_CASES_THEN2
         (qx_choosel_then [`fn'`, `inst'`, `t`, `fuel'`, `t'`] strip_assume_tac)
         assume_tac)
     >- (qspecl_then [`fin`, `tops`, `am`, `tx`, `rpolicy`, `unit`,
      `out`, `prog`, `cplan`, `prog'`, `es`, `r`, `es'`, `vs0`, `D`,
      `k`, `vs`, `fn`, `inst`, `s`, `fuel`, `s'`, `fn'`,
      `inst'`, `t`, `fuel'`, `t'`] mp_tac codegen_request_cut_outcome >>
     asm_simp_tac bool_ss [Abbr `k`, Abbr `D`, Abbr `vs0`, Abbr `txp`] >>
     metis_tac[])
     >- fs[Abbr `k`, Abbr `D`]) >>
  disj2_tac >>
  `D = external_call_dead H tx (res,am',rqs)` by
    simp[Abbr `D`, cx_dead_def, external_call_dead_def, initial_evaluation_context_def] >>
  `request_agree H tx.target rq (EL k s'.vs_requests)` by fs[Abbr `k`] >>
  drule_all_then ACCEPT_TAC guard_compiler_readings_direct_case
QED


val expected_readings = ``
  call_guard_gas_link_stmt /\
  vyper_call_staging fin policy tops runtime_bc am tx ret es /\
  vyper_closed_world fin policy tops runtime_bc am tx H es /\
  run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' ==>
  gas_readings_rel (gas_readings es)
    (\gs.
       (call_storage_ok am tx (MAP SND (call_trace es)) gs ==>
        call_result_rel_at gs tops am tx es r es') /\
       !res am' rqs obs pre rq co sfx.
         call_external_trace (SOME (MAP SND (call_trace es))) gs am tx =
           (res,am',rqs,obs) /\
         obs = pre ++ StorageOutcome rq co :: sfx /\
         valid_horizon (initial_evaluation_context am.sources am.layouts tx NONE)
           (initial_state am []) H pre ==>
         (co.co_accounts = rq.cr_accounts /\ co.co_tStorage = rq.cr_tStorage) \/
         ?rq'. MEM (rq',co) (call_trace es) /\ request_agree H tx.target rq rq')``;
val _ = if aconv (snd (dest_imp (concl guard_compiler_readings))) expected_readings
        then print "guard_compiler_readings aconv true\n"
        else raise Fail "guard_compiler_readings text differs";
