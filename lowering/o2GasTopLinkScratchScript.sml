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
  venomPipelineRunner venomPolicyTypes o2PolicySpec functionInlinerContract
  lowerDloadDefs ptrDiscipline irSupply

val _ = Parse.hide "tops";

(* The static link's premises with txp.is_static negated and more room for
   fmp: the margin of the start state, and the budget of the pre-walk's
   output.  Both are o2_start_state_fmp's, where the reserved end is 0 at
   runtime. *)
val premises =
  let
    val static = ``txp.is_static``
    val below = ``w2n (fmp:bytes32) < 2 ** 254``
    val room = ``
      w2n (fmp:bytes32) + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
      (!pre supply.
         run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
           (init_ir_supply unit) = SOME (pre,supply) /\
         ctx_has_dalloca pre.cu_context ==>
         unit_alloca_budget (reachable_ctx pre.cu_context) +
           32 * ctx_dload_count pre.cu_context <= w2n fmp)``
    val hyps = strip_conj (fst (dest_imp (snd (strip_forall
                 (concl o2_static_call_gas_link_idle_fwd)))))
    val _ = List.all (fn t => List.exists (aconv t) hyps) [static, below] orelse
      raise Fail "txp.is_static or the bound on fmp not found"
    fun change h = if aconv h static then mk_neg h
                   else if aconv h below then room else h
  in list_mk_conj (map change hyps) end;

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
