(*
 * Scratch statements: the gas link of a call that is not static, from the
 * run's own facts.  STATED, NOT PROVED.
 *
 * o2_call_sim_link_idle_fwd gives, at each filling, what a composition of
 * linkedCallHorizonComposition asks of the source and target runs.  Its mask
 * source is o2_call_gas_mask_source (o2GasMaskLinkScratch).
 * o2_call_gas_link_idle_fwd follows from it.
 *)
Theory o2CallSimLinkScratch
Ancestors
  o2GasMaskLinkScratch[qualified,ignore_grammar]
  o2GasTopLinkScratch[qualified,ignore_grammar]
  linkedCallHorizonComposition[qualified,ignore_grammar]
  sourceUnitEntryRun[qualified,ignore_grammar]
  vyperInterpreter[qualified,ignore_grammar]
  o2IdleFwdDriver o2IdleFwdTexts o2CompileEntry e2eModsDefs e2eDefs
  gasReadingsMaskScratch e2eEntry compileUnit vyperCompiler vyperTypeContract
  sourceUnitExecutionMods gasSummary callTrace frameOutcome vfmExecution
  asmOptimizer o1PassContract venomPipelineRunner venomPolicyTypes
  vyperStorageFootprint vyperContext vyperLoweringCorrect codegenCorrectness
  venomExecSemantics venomState

val _ = Parse.hide "tops";

(* The two hypotheses of o2_call_certificate_exits. *)
val (premises, storage_everywhere) =
  concl o2GasTopLinkScratchTheory.o2_call_certificate_exits
  |> strip_forall |> snd |> dest_imp |> fst |> dest_conj;

(* The first arm is o1_lowered_inv's in the pipeline's memory disjunction
   (memory_arm, o2IdleFwdDriverTermsLib), with the code end from
   o2_code_end_offset_ok_idle_fwd_nonstatic and the frame from
   codegen_correct_fin_at.  The second is the create_halt_exempt one.  The
   in_static_abort_prefix one is the first at this entry
   (mem_inv_nonstatic_static_abort_prefix). *)
Theorem o2_call_sim_link_idle_fwd:
  ^(gen_all ``^premises /\ ^storage_everywhere ==>
  gas_readings_mask_rel (gas_readings es)
    (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
       ?vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         (ctx_sim
            (external_call_dead
               (storage_trace_horizon
                  (source_storage_trace am txp (MAP SND (call_trace es)) gs))
               txp (call_external (SOME (MAP SND (call_trace es))) gs am txp))
            unit.cu_context out.po_unit.cu_context vs vs0 /\
          (!fuel fuel' post tpost.
             run_context fuel unit.cu_context vs = Abort Revert_abort post /\
             run_context fuel' out.po_unit.cu_context vs0 =
               Abort Revert_abort tpost ==>
             tpost.vs_returndata = post.vs_returndata) /\
          (!n. ?r' es''.
             run_call es = SOME (r',es'') /\
             (frame_resource_starved es r' es'' \/
              venom_frame_rel es r' es''
                (run_context n out.po_unit.cu_context vs0))) \/
          (?exc output lgs. frame_outcome es r es' (SOME exc) output lgs) /\
          (!n. terminates (run_context n unit.cu_context vs) ==>
               ?u. run_context n unit.cu_context vs =
                   Abort ExHalt_abort u)))``)
Proof
  cheat
QED

(* From o2_call_sim_link_idle_fwd: its first arm by
   linked_call_at_horizon_composition, its second by
   linked_call_at_horizon_static_abort_composition, both at the source result
   o2_call_certificate_exits gives. *)
Theorem o2_call_gas_link_idle_fwd:
  ^(gen_all ``^premises /\ ^storage_everywhere ==>
  gas_readings_mask_rel (gas_readings es)
    (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
       ?vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         call_result_rel_at_mods gs mods exps am txp es r es')``)
Proof
  rpt gen_tac >>
  disch_then (fn h =>
    assume_tac (MATCH_MP o2_call_sim_link_idle_fwd h) >>
    assume_tac (MATCH_MP o2GasTopLinkScratchTheory.o2_call_certificate_exits h) >>
    strip_assume_tac h) >>
  drule gas_readings_mask_rel_mono >> disch_then irule >>
  qx_gen_tac `gs` >> BETA_TAC >> disch_tac >> disch_tac >>
  qpat_x_assum `call_storage_ok _ _ _ gs ==> _` mp_tac >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`vs`, `marks`, `tail`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx _ _ _ _ _ _ _ _`
    (qx_choose_then `shadow` assume_tac) >>
  qpat_x_assum `!sh m st. raw_variant _ st _ /\ _ ==> _`
    (qspecl_then [`shadow`, `marks`, `vs`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[]) >> strip_tac >>
  drule_all o2GasTopLinkScratchTheory.call_entry_variant_ties >> strip_tac >>
  qpat_assum `gs = _` (fn filling =>
    qpat_assum `vs.vs_outcomes = _` (fn outcomes =>
      qpat_assum `!xs. call_external_trace _ _ _ _ = _`
        (qspec_then `tail`
          (strip_assume_tac o REWRITE_RULE [GSYM filling, outcomes] o
           MATCH_MP vyperInterpreterTheory.call_external_trace_result)))) >>
  `valid_horizon (initial_evaluation_context am.sources am.layouts txp NONE)
     (initial_state am [])
     (storage_trace_horizon (source_storage_trace am txp (MAP SND (call_trace es)) gs))
     (source_storage_trace am txp (MAP SND (call_trace es)) gs)` by
    (qpat_assum `call_storage_ok _ _ _ gs` mp_tac >>
     simp_tac (srw_ss())
       [call_storage_ok_def, valid_horizon_def, storage_observations_ok_def,
        storage_trace_horizon_def, LET_THM, pairTheory.UNCURRY, listTheory.EVERY_MEM] >>
     tautLib.TAUT_TAC) >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon
      (source_storage_trace am txp (MAP SND (call_trace es)) gs)` mp_tac) >>
  impl_tac
  >- (qpat_assum `source_storage_trace _ _ _ gs = _`
        (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  drule_all sourceUnitEntryRunTheory.gas_origin_entry_exit_run_context >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  `external_call_result_rel_mods
     (storage_trace_horizon (source_storage_trace am txp (MAP SND (call_trace es)) gs))
     mods exps ret txp (call_external (SOME (MAP SND (call_trace es))) gs am txp)
     (run_context fuel unit.cu_context vs)` by
    (qpat_assum `call_external _ gs _ _ = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `run_context fuel _ vs = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  qexistsl_tac [`vs`, `marks`, `tail`] >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qpat_x_assum `ctx_sim _ _ _ _ _ /\ _ \/ _`
    (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (qpat_assum `!n m post tpost. run_context n _ _ = Abort Revert_abort post /\ _ ==> _`
        (qspec_then `fuel` assume_tac) >>
      mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `ctx'` |-> `out.po_unit.cu_context`,
                      `vs'` |-> `vs0`, `tx` |-> `txp`]
        (SPEC_ALL linkedCallHorizonCompositionTheory.linked_call_at_horizon_composition)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `tx` |-> `txp`]
    (SPEC_ALL linkedCallHorizonCompositionTheory.linked_call_at_horizon_static_abort_composition)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
