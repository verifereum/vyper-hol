(*
 * Scratch: facts of the lowered unit that the O2 driver
 * reads.
 *)
Theory o2LoweredUnitFactsScratch
Ancestors
  ctorDeployShapeMods runtimeUnitShapeMods linkedRawUnitShape
  o2FnRowCheck o2ScfgDjumpSccpRow o2ScfgDjumpAbsence fcgPruning o1PassContract
  compileUnit vyperCompiler vyperTypeContract
  venomPipelineRunner venomPassSchedule venomCompilerTypes venomPolicyTypes
  irSupply fcgDefs venomInst list

val lowering_succeeds = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``

(* ===== No DJMP under linear dispatch ===== *)

(* In the wording of o2_fn_row_no_djmp's second conjunct, so the row at walk
   input 0 reads it as it stands.  scfg_djmp_inv_of_no_djmp asks it only of
   each block's last instruction. *)
fun no_djmp C = ``
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DJMP) (fn_insts fn))
    (^C).ctx_functions``

(* The dispatch condition in the wording of
   linear_dispatch_final_data_refs_empty. *)
Theorem o2_lowered_no_djmp:
  !deploy mods exps rp runtime_bc unit.
    rp.rpol_frontend_dispatch = Linear /\ ^lowering_succeeds ==>
    ^(no_djmp ``unit.cu_context``)
Proof
  cheat
QED

(* DretDesugar is not in o2_fn_passes, so o2_fn_pass_preserves_opcode_absence
   does not cover it.  o2_dret_identity would, given the pointer check. *)
Theorem o2_dret_stage_no_djmp:
  !rp u s u' s'.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u s =
      SOME (u',s') /\
    ^(no_djmp ``u.cu_context``) ==>
    ^(no_djmp ``u'.cu_context``)
Proof
  cheat
QED

(* The function inliner: no landed piece. *)
Theorem o2_inline_stage_no_djmp:
  !rp threshold u s u' s'.
    run_pipeline_stage rp (PS_InlineFunctions threshold) u s = SOME (u',s') /\
    ^(no_djmp ``u.cu_context``) ==>
    ^(no_djmp ``u'.cu_context``)
Proof
  cheat
QED

(* Walk input 0, over the stage list of o2_walk_src_inv_from_lowering.
   SimplifyCFG and the forwarding pair by
   o2_fn_pass_preserves_opcode_absence, then the two stage texts above; the
   analysis discard leaves the context, and the prune only drops functions
   (MEM_prune_unit_fcg_unreachable_functions). *)
Theorem o2_pre_walk_no_djmp:
  !rp threshold unit pre supply.
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold;
       PS_DiscardAnalyses] unit (init_ir_supply unit) = SOME (pre,supply) /\
    ^(no_djmp ``unit.cu_context``) ==>
    ^(no_djmp ``(prune_unit_fcg_unreachable pre
                  (fcg_analyze pre.cu_context)).cu_context``)
Proof
  cheat
QED

(* ===== The three source facts the driver takes ===== *)

(* The driver's own premises and its three conjuncts, in its order.  First two:
   checked_lower_vyper_deploy_unit_source_shape_mods and
   lower_vyper_runtime_unit_source_unit_ok_mods.  Third:
   lower_vyper_deploy_unit_raw_shape_mods and
   lower_vyper_runtime_unit_raw_shape_mods.  All four are landed. *)
Theorem o2_lowered_source_facts:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_succeeds /\
    check_contract deploy layouts addr mods = SOME art ==>
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit
Proof
  rpt gen_tac >> Cases_on `deploy` >> simp[] >> strip_tac
  >- (drule_all checked_lower_vyper_deploy_unit_source_shape_mods >>
      drule lower_vyper_deploy_unit_raw_shape_mods >> strip_tac >> strip_tac >> simp[])
  >- (drule_all lower_vyper_runtime_unit_source_unit_ok_mods >>
      drule lower_vyper_runtime_unit_raw_shape_mods >> strip_tac >> strip_tac >> simp[])
QED
