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
  o1OpcodePassPreservation o1OpcodeRunnerPreservation venomPipelineRunnerProps
  functionInlinerDefs functionInlinerSiteShape[qualified]

val lowering_succeeds = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``

(* ===== No DJMP ===== *)

(* In the wording of o2_fn_row_no_djmp's second conjunct, so the row at walk
   input 0 reads it as it stands.  scfg_djmp_inv_of_no_djmp asks it only of
   each block's last instruction. *)
fun no_djmp C = ``
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DJMP) (fn_insts fn))
    (^C).ctx_functions``

(* From o1_source_unit_ok's instruction shape:
   lowered_deploy_unit_source_shape_mods and
   lowered_runtime_unit_source_shape_mods, which ask nothing of the policy. *)
Theorem o2_lowered_no_djmp:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds ==>
    ^(no_djmp ``unit.cu_context``)
Proof
  cheat
QED

Theorem o2_mapped_stage_no_djmp[local]:
  !passes rp u s u' s'.
    EVERY (\pass. MEM pass o2_fn_passes \/ pass = CFP_Simple VP_DretDesugar)
      passes /\
    run_pipeline_stage rp (PS_MapFunctions passes) u s = SOME (u',s') /\
    ^(no_djmp ``u.cu_context``) ==>
    ^(no_djmp ``u'.cu_context``)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`[PS_MapFunctions passes]`,`u`,`s`,`u'`,`s'`]
    (Q.INST [`selected` |-> `K T`, `P` |-> `\opc. opc <> DJMP`,
             `rpolicy` |-> `rp`] run_pipeline_stages_selected_opcodes)) >>
  simp[run_pipeline_stages_def, EVERY_MEM] >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> gvs[] >>
          Cases_on `pass = CFP_Simple VP_DretDesugar`
          >- metis_tac[SIMP_RULE (srw_ss()) []
                 (Q.INST [`op` |-> `DJMP`] execute_pre_walk_opcode_absence)] >>
          `MEM pass o2_fn_passes` by (fs[EVERY_MEM] >> metis_tac[]) >>
          metis_tac[SIMP_RULE (srw_ss()) [EVERY_MEM]
            (Q.SPEC `DJMP` execute_o2_fn_pass_opcode_absence)]) >>
      fs[EVERY_MEM]) >>
  simp[]
QED

Theorem o2_dret_stage_no_djmp:
  !rp u s u' s'.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u s =
      SOME (u',s') /\
    ^(no_djmp ``u.cu_context``) ==>
    ^(no_djmp ``u'.cu_context``)
Proof
  metis_tac[SIMP_RULE (srw_ss()) []
    (Q.SPEC `[CFP_Simple VP_DretDesugar]` o2_mapped_stage_no_djmp)]
QED

Theorem inline_at_site_no_djmp[local]:
  inline_at_site reach callee site fns ist = (fns',ist') /\
  EVERY (\i. i.inst_opcode <> DJMP) (fn_insts callee) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts f)) fns ==>
  EVERY (\f. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts f)) fns'
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all functionInlinerSiteShapeTheory.inline_at_site_function_origin >>
  strip_tac >- metis_tac[] >>
  CCONTR_TAC >> gvs[] >>
  rename1 `inst.inst_opcode = DJMP` >>
  `inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI`
    by simp[] >>
  drule_all functionInlinerSiteShapeTheory.inline_one_site_opcode_origin >>
  metis_tac[]
QED

Theorem inline_sites_no_djmp[local]:
  !sites fns ist fns' ist'.
    FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
      (fns,ist) sites = (fns',ist') /\
    EVERY (\i. i.inst_opcode <> DJMP) (fn_insts callee) /\
    EVERY (\f. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts f)) fns ==>
    EVERY (\f. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts f)) fns'
Proof
  Induct_on `sites` >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `FOLDL _ (inline_at_site reach callee site.inst_id fns ist) _ = _` >>
  Cases_on `inline_at_site reach callee site.inst_id fns ist` >> gvs[] >>
  first_x_assum irule >> metis_tac[inline_at_site_no_djmp]
QED

Theorem inline_candidate_no_djmp[local]:
  inline_candidate C fcg callee ist = (C',ist') /\
  MEM callee C.ctx_functions /\ ^(no_djmp ``C:venom_context``) ==>
  ^(no_djmp ``C':venom_context``)
Proof
  simp[inline_candidate_def] >> pairarg_tac >> simp[] >>
  strip_tac >> gvs[] >>
  drule inline_sites_no_djmp >> simp[] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem inliner_round_no_djmp[local]:
  function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
  ^(no_djmp ``C:venom_context``) ==> ^(no_djmp ``C':venom_context``)
Proof
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  simp[function_inliner_round_def] >>
  rename1 `select_inline_candidate _ _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> simp[] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >> simp[] >>
  strip_tac >> gvs[] >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all inline_candidate_no_djmp >>
  simp[remove_function_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Theorem inliner_loop_no_djmp[local]:
  !fuel C walk threshold ist.
    ^(no_djmp ``C:venom_context``) ==>
    ^(no_djmp ``function_inliner_loop fuel C walk threshold ist``)
Proof
  Induct >> simp[function_inliner_loop_def] >> rpt gen_tac >>
  Cases_on `function_inliner_round C walk threshold ist` >> simp[] >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  first_x_assum irule >> metis_tac[inliner_round_no_djmp]
QED

Theorem o2_inline_stage_no_djmp:
  !rp threshold u s u' s'.
    run_pipeline_stage rp (PS_InlineFunctions threshold) u s = SOME (u',s') /\
    ^(no_djmp ``u.cu_context``) ==>
    ^(no_djmp ``u'.cu_context``)
Proof
  simp[run_pipeline_stage_def] >> rpt strip_tac >> gvs[] >>
  simp[function_inliner_ctx_def, inliner_loop_no_djmp]
QED

(* Walk input 0, over the stage list of o2_walk_src_inv_from_lowering.
   SimplifyCFG and the forwarding pair by
   execute_o2_fn_pass_opcode_absence, then the two stage texts above; the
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
  rpt gen_tac >> strip_tac >>
  ntac 4 (qpat_x_assum `run_pipeline_stages _ (_::_) _ _ = _`
    (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success)) >>
  qpat_x_assum `run_pipeline_stages _ [PS_DiscardAnalyses] _ _ = _` mp_tac >>
  simp[run_pipeline_stages_def, run_pipeline_stage_def] >>
  strip_tac >> gvs[] >>
  drule_at (Pos (el 2))
    (Q.SPEC `[CFP_Simple VP_SimplifyCFG]` o2_mapped_stage_no_djmp) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule_at (Pos (el 2))
    (Q.SPEC `[CFP_Simple VP_InternalReturnCopyForwarding;
              CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`
      o2_mapped_stage_no_djmp) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule_all o2_dret_stage_no_djmp >> strip_tac >>
  drule_all o2_inline_stage_no_djmp >>
  simp[EVERY_MEM, MEM_prune_unit_fcg_unreachable_functions] >> metis_tac[]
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
