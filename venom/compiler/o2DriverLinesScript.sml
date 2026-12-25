(*
 * Scratch statements of two O2 driver lines the gas stages take.  Every
 * Theorem whose proof is `cheat` below is a statement still to be
 * supplied, not a result.
 *)
Theory o2DriverLines
Ancestors
  loweringShapeProps venomPipelineRunner o1PartialSchedule
  o2MiddleStretchDefs venomPassSchedule venomInst list

(* ===== No DJMP at the walk input ===== *)

(* A pre-walk stage that adds no DJMP: SimplifyCFG, the two copy
   forwardings and DretDesugar emit none, and inlining copies callee
   instructions. *)
Theorem o2_pre_walk_no_djmp:
  run_pipeline_stages rpolicy stages unit supply = SOME (unit', supply') /\
  EVERY (\st. st = PS_DiscardAnalyses \/ (?n. st = PS_InlineFunctions n) \/
              ?ps. st = PS_MapFunctions ps /\
                   EVERY (\p. MEM p [CFP_Simple VP_SimplifyCFG;
                                     CFP_Simple VP_InternalReturnCopyForwarding;
                                     CFP_Simple VP_ReadonlyInvokeArgCopyForwarding;
                                     CFP_Simple VP_DretDesugar]) ps) stages /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit.cu_context.ctx_functions ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* The lowered unit's source shape excludes DJMP, and the pre-walk adds
   none, so every function the walk starts from has none. *)
Theorem o2_walk_input_no_djmp:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  (runtime_bodies_shape_mode_ok static) tops /\
  ALL_DISTINCT (MAP (\p. FST (SND (SND (SND p))))
                  (FST (SND (classify_functions tops)))) /\
  run_pipeline_stages rpolicy stages unit supply = SOME (unit', supply') /\
  EVERY (\st. st = PS_DiscardAnalyses \/ (?n. st = PS_InlineFunctions n) \/
              ?ps. st = PS_MapFunctions ps /\
                   EVERY (\p. MEM p [CFP_Simple VP_SimplifyCFG;
                                     CFP_Simple VP_InternalReturnCopyForwarding;
                                     CFP_Simple VP_ReadonlyInvokeArgCopyForwarding;
                                     CFP_Simple VP_DretDesugar]) ps) stages ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn))
    unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* ===== Stage forms from the schedule's chains ===== *)

(* One form map reads every stage context of the schedule: position k of
   a function is the k-th entry of its chain, under its own name. *)
Theorem o2_chain_form:
  LENGTH chains = LENGTH u.cu_context.ctx_functions /\
  (!i. i < LENGTH chains ==> chain_facts_at shape R rpolicy passes u order chains i) /\
  ALL_DISTINCT (ctx_fn_names u.cu_context) ==>
  ?form.
    (!k. all_at u.cu_context form k = stage_ctx u.cu_context chains k) /\
    (!k i. i < LENGTH chains ==>
       form k (EL i u.cu_context.ctx_functions).fn_name = EL k (FST (EL i chains))) /\
    !k g. k <= LENGTH passes /\ MEM g (ctx_fn_names u.cu_context) ==>
      (form k g).fn_name = g
Proof
  cheat
QED
