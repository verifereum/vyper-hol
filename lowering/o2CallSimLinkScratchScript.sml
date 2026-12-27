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
  cheat
QED
