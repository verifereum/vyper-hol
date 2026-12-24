(*
 * Scratch statement: the gas link of a call that is not static, the half of
 * the first O2 top that reads events.  STATED, NOT PROVED.
 *
 * vyper_call_correct_mods_o2_idle_fwd splits on txp.is_static.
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
  o2GasTopConsumerScratch[qualified,ignore_grammar] o2IdleFwdDriver
  o2IdleFwdTexts o2CompileEntry e2eModsDefs e2eDefs e2eEntry compileUnit
  vyperCompiler vyperTypeContract sourceUnitExecutionMods gasSummary
  callTrace frameOutcome vfmExecution asmOptimizer o1PassContract
  venomPipelineRunner venomPolicyTypes

val _ = Parse.hide "tops";

(* The static link's premises with txp.is_static negated. *)
val premises =
  let
    val static = ``txp.is_static``
    val hyps = strip_conj (fst (dest_imp (snd (strip_forall
                 (concl o2_static_call_gas_link_idle_fwd)))))
    val _ = List.exists (aconv static) hyps orelse
      raise Fail "txp.is_static not found"
  in
    list_mk_conj (map (fn h => if aconv h static then mk_neg h else h) hyps)
  end;

Theorem o2_call_gas_link_idle_fwd:
  ^(gen_all ``^premises ==>
  gas_readings_rel (gas_readings es)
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
