(*
 * SimplifyCFG's two runs against the O1 pass contract.
 *
 * The pass keeps every function's runs (simplify_cfg_fn_correct) and the
 * states its frames reach (simplify_cfg_frame_sim, and away from
 * revert-forward pairs simplify_cfg_frame_sim_rf), given
 * simplify_cfg_fn_ok: no PHI in the first block, PHI outputs written once
 * and covering every reachable predecessor, and definite assignment.
 * o1PassLift lifts both to the stage contract.
 *
 * The pre-walk run gets simplify_cfg_fn_ok from the lowering's output (no
 * PHI, definite assignment: o1_pre_walk_inv) and leaves every block
 * reachable with definite assignment kept (o1_walk_src_inv, MakeSSA's
 * input).  The walk run (stage 5) gets it from wf_ssa, which MakeSSA's
 * second run establishes, and keeps wf_ssa for SUE.
 *)
Theory o1ContractSimplifyCfg
Ancestors
  o1ContractSimplifyCfgParams o1ContractSimplifyCfgSrcStatic o1ContractSimplifyCfgSrcFrame o1ContractSimplifyCfgSrcHeadroom o1ContractSimplifyCfgStep o1PassContract o1ComposeSupport o1PassLift simplifyCfgCorrectness simplifyCfgProof
  simplifyCfgDefs simplifyCfgStruct simplifyCfgInvariant
  unitMemInv ptrDiscipline venomPassSchedule venomCompilerTypes
  venomWf cfgWf simplifyCfgLabelProps venomPassDispatcher
  opcodeClass ctxLookupAgreeHelpers venomExecSemantics venomExecProofs list rich_list arithmetic simplifyCfgPhiProps allocaRemapSSA venomInst

Theorem simplify_cfg_pass_step_function:
  fn_pass_step rpolicy (CFP_Simple VP_SimplifyCFG) observed s fn out ==>
  out.fpo_function = simplify_cfg_fn fn
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_simplify_cfg] >>
  Cases_on `simplify_cfg_fn_with_labels fn` >>
  simp[simplify_cfg_fn_def] >> rpt strip_tac >> gvs[]
QED

Theorem simplify_cfg_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' ==>
  C'.ctx_functions = MAP simplify_cfg_fn C.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  qspec_tac (`C'.ctx_functions`, `ys`) >>
  qspec_tac (`C.ctx_functions`, `xs`) >>
  Induct >> Cases >> simp[] >>
  rpt strip_tac >> gvs[] >>
  drule simplify_cfg_pass_step_function >> simp[]
QED

Theorem simplify_cfg_stage_max_live_eom:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' ==>
  max_live_eom C' = max_live_eom C
Proof
  strip_tac >> drule ctx_pass_stage_max_live_eom >>
  simp[venomPassDispatcherTheory.fn_pass_static_layout_effect_def,
       venomPassScheduleTheory.fn_pass_tag_def]
QED

Theorem exec_block_no_return:
  EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET])
    bb.bb_instructions ==>
  exec_block fuel C bb s <> IntRet vals t
Proof
  qid_spec_tac `s` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >- simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `~MEM inst.inst_opcode [RET; RETFMP; DRET]` by
    (drule_all EVERY_get_instruction >> simp[]) >>
  `!v t. step_inst fuel C inst s <> IntRet v t` by
    metis_tac[step_inst_intret_opcodes] >>
  Cases_on `step_inst fuel C inst s` >> simp[] >>
  rpt IF_CASES_TAC >> simp[] >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    gvs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  qexists_tac `v' with vs_inst_idx := SUC s.vs_inst_idx` >>
  simp[]
QED

Theorem run_block_no_return:
  EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET])
    bb.bb_instructions ==>
  run_block fuel C bb s <> IntRet vals t
Proof
  strip_tac >> simp[run_block_def] >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    eval_phis_ok_or_error_defs >>
  simp[] >> irule exec_block_no_return >> simp[]
QED

Theorem run_blocks_no_return:
  entry_fn_no_return fn ==>
  !fuel C s vals t. run_blocks fuel C fn s <> IntRet vals t
Proof
  strip_tac >> Induct >> rpt gen_tac
  >- simp[Once run_blocks_def] >>
  simp[run_blocks_unfold] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >- simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET])
     bb.bb_instructions` by
    (gvs[entry_fn_no_return_def] >>
     drule_all EVERY_fn_lookup_block >> simp[]) >>
  `!v t. run_block fuel C bb s <> IntRet v t` by
    (rpt gen_tac >> irule run_block_no_return >> simp[]) >>
  Cases_on `run_block fuel C bb s` >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Theorem o1_ctx_shape_no_intret:
  o1_ctx_shape C ==>
  !fuel vs vals t. run_context fuel C vs <> IntRet vals t
Proof
  strip_tac >> rpt gen_tac >> simp[run_context_def] >>
  Cases_on `C.ctx_entry` >- simp[] >>
  Cases_on `lookup_function x C.ctx_functions` >- simp[] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  `MEM fn C.ctx_functions` by
    metis_tac[venomInstTheory.lookup_function_MEM] >>
  `fn.fn_name = name` by
    metis_tac[lookup_function_selected_name] >>
  `entry_fn_no_return fn` by
    (gvs[o1_ctx_shape_def, listTheory.EVERY_MEM] >>
     first_x_assum drule >> simp[o1_fn_shape_def]) >>
  simp[run_function_def] >> Cases_on `fn_entry_label fn` >> simp[] >>
  irule run_blocks_no_return >> simp[]
QED

(* Generic availability/path facts live in venomWfProps. *)

Theorem simplify_cfg_fn_ok_no_phi:
  wf_function fn /\ fn_defs_reach_uses fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  simplify_cfg_fn_ok fn
Proof
  strip_tac >>
  `fn.fn_blocks <> []` by gvs[wf_function_def, fn_has_entry_def] >>
  `!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions ==>
     inst.inst_opcode <> PHI` by
    (rpt gen_tac >> strip_tac >>
     `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
       (irule EVERY_fn_block >> metis_tac[]) >>
     gvs[EVERY_MEM]) >>
  simp[simplify_cfg_fn_ok_def] >> conj_tac
  >- (irule EVERY_fn_block >> qexists_tac `fn` >> Cases_on `fn.fn_blocks` >> gvs[]) >>
  metis_tac[]
QED

Theorem simplify_cfg_fn_ok_ssa:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn ==>
  simplify_cfg_fn_ok fn
Proof
  strip_tac >>
  `fn_defs_reach_uses fn` by metis_tac[venomWfPropsTheory.wf_ssa_defs_reach_uses] >>
  simp[simplify_cfg_fn_ok_def, GSYM first_block_no_phi_def] >>
  conj_tac
  >- (rpt strip_tac >> irule ssa_unique_output >>
      conj_tac
      >- (qexists_tac `fn` >> gvs[wf_ssa_def] >>
          metis_tac[mem_fn_insts_intro]) >>
      qexists_tac `v` >> simp[]) >>
  rpt strip_tac >>
  `phi_edge_uses_wf fn bb inst` by
    (gvs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  `fn_cfg_edge fn pred_bb.bb_label bb.bb_label` by
    (simp[fn_cfg_edge_def] >> metis_tac[]) >>
  qpat_x_assum `phi_edge_uses_wf _ _ _` mp_tac >>
  simp[phi_edge_uses_wf_def] >> strip_tac >>
  `?p. MEM p (phi_pairs inst.inst_operands) /\ FST p = pred_bb.bb_label` by
    metis_tac[] >>
  PairCases_on `p` >> gvs[] >> irule venomWfPropsTheory.phi_pairs_resolve_phi_some >> metis_tac[]
QED

Theorem simplify_cfg_pre_walk_structure:
  o1_fn_shape C fn /\ fn_defs_reach_uses fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  all_reachable (simplify_cfg_fn fn) /\
  fn_defs_reach_uses (simplify_cfg_fn fn) /\
  fn_phi_operands_single_def (simplify_cfg_fn fn) /\
  fn_phis_cover_preds (simplify_cfg_fn fn)
Proof
  strip_tac >>
  `wf_function fn` by gvs[o1_fn_shape_def] >>
  `simplify_cfg_fn_ok fn` by metis_tac[simplify_cfg_fn_ok_no_phi] >>
  `EVERY (\i. i.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn fn))` by
    metis_tac[simplify_cfg_fn_no_phi] >>
  conj_tac >- metis_tac[simplify_cfg_establishes_all_reachable] >>
  conj_tac
  >- (irule simplify_cfg_preserves_defs_reach_uses >> gvs[o1_fn_shape_def]) >>
  `!bb inst. MEM bb (simplify_cfg_fn fn).fn_blocks /\
    MEM inst bb.bb_instructions ==> inst.inst_opcode <> PHI` by
    (rpt gen_tac >> strip_tac >>
     `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
       (irule EVERY_fn_block >> metis_tac[]) >> gvs[EVERY_MEM]) >>
  simp[fn_phi_operands_single_def_def, fn_phis_cover_preds_def] >>
  metis_tac[]
QED

Theorem simplify_cfg_pre_walk_make_ssa_input_ok:
  o1_fn_shape C fn /\ fn_defs_reach_uses fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  make_ssa_input_ok (simplify_cfg_fn fn)
Proof
  strip_tac >> drule_all simplify_cfg_pre_walk_structure >> strip_tac >>
  `wf_function fn` by gvs[o1_fn_shape_def] >>
  `simplify_cfg_fn_ok fn` by metis_tac[simplify_cfg_fn_ok_no_phi] >>
  `EVERY (\i. i.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn fn))` by
    metis_tac[simplify_cfg_fn_no_phi] >>
  `!bb inst. MEM bb (simplify_cfg_fn fn).fn_blocks /\
    MEM inst bb.bb_instructions ==> inst.inst_opcode <> PHI` by
    (rpt gen_tac >> strip_tac >>
     `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
       (irule EVERY_fn_block >> metis_tac[]) >> gvs[EVERY_MEM]) >>
  simp[make_ssa_input_ok_def, fn_phi_outputs_single_def_def,
       fn_phis_non_degenerate_def] >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem simplify_cfg_stage_bisim:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions ==>
  ctx_bisim C C'
Proof
  strip_tac >> drule simplify_cfg_stage_functions >> strip_tac >>
  irule fn_bisim_ctx_bisim >> simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >>
  gvs[o1_ctx_shape_def, EVERY_MEM] >> rpt strip_tac >>
  simp[EL_MAP] >> irule simplify_cfg_fn_correct >>
  metis_tac[o1_fn_shape_def, MEM_EL]
QED

(* SimplifyCFG keeps the fuel.  No transform of the pass adds a block
   step or an INVOKE: unreachable block removal and label substitution
   keep the steps, fix_all_phis and canon_jnz act inside a block, a chain
   merge and a jump bypass each drop a step.  So each function's output
   finishes on its input's fuel (simplify_cfg_fn_correct_fuel), and the
   stage follows via fn_bisim_fuel_run_context and lift_fuel_I. *)
Theorem simplify_cfg_stage_sim_fuel_initial:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  o1_initial_state_ok vs ==> ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule simplify_cfg_stage_functions >> strip_tac >>
     simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >> rpt strip_tac >>
     simp[EL_MAP] >> irule simplify_cfg_fn_correct_fuel >>
     gvs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, MEM_EL]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  rw[ctx_sim_fuel_def] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >>
  simp[lift_fuel_I]
QED


Theorem simplify_cfg_stage_revert_empty:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  o1_run_state_ok vs /\
  run_context fuel C vs = Abort Revert_abort s /\
  s.vs_returndata = [] ==>
  ?t. run_context fuel C' vs = Abort Revert_abort t /\ t.vs_returndata = []
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule simplify_cfg_stage_functions >> strip_tac >>
     simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >> rpt strip_tac >>
     simp[EL_MAP] >> irule simplify_cfg_fn_correct_fuel >>
     gvs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, MEM_EL]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I, passSimulationDefsTheory.terminates_def]) >>
  gvs[] >> drule_all frame_result_rel_revert_empty >> simp[]
QED


(* TEMPORARILY CHEATED - new statement for exact revert bytes; proof to do *)
Theorem simplify_cfg_stage_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  o1_run_state_ok vs /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context fuel C' vs = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule simplify_cfg_stage_functions >> strip_tac >>
     simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >> rpt strip_tac >>
     simp[EL_MAP] >> irule simplify_cfg_fn_correct_fuel >>
     gvs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, MEM_EL]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1_ctx_shape_no_intret] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I, passSimulationDefsTheory.terminates_def]) >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  qpat_x_assum `run_context fuel C vs = _` SUBST1_TAC >>
  disch_then (ACCEPT_TAC o MATCH_MP frame_result_rel_revert_payload)
QED

Theorem simplify_cfg_stage_sim_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  o1_run_state_ok vs ==> ctx_sim_fuel I D C C' vs vs
Proof
  simp[o1_run_state_ok_def] >>
  metis_tac[simplify_cfg_stage_sim_fuel_initial]
QED

(* The raw memory fact exempts revert-forward pairs, so it transfers through
   frame_sim and frame_sim_rf together. *)
Theorem simplify_cfg_stage_mem_inv_rf_initial:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  o1_initial_state_ok vs /\ mem_corr_closed_rf M /\ mem_inv M C vs ==>
  mem_inv M C' vs
Proof
  strip_tac >>
  `ctx_bisim C C'` by metis_tac[simplify_cfg_stage_bisim] >>
  irule frame_sim_rf_mem_inv >>
  gvs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >> simp[] >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  qexists_tac `C` >> simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >>
  rpt gen_tac >> strip_tac >> simp[EL_MAP] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
  `o1_fn_shape C (EL n C.ctx_functions) /\
   simplify_cfg_fn_ok (EL n C.ctx_functions)` by
    gvs[o1_ctx_shape_def, EVERY_MEM] >>
  `fn_bisim (EL n C.ctx_functions) (simplify_cfg_fn (EL n C.ctx_functions))` by
    (irule simplify_cfg_fn_correct >> gvs[o1_fn_shape_def]) >>
  conj_tac >- gvs[fn_bisim_def] >>
  conj_tac >- gvs[fn_bisim_def] >>
  conj_tac >- (irule simplify_cfg_frame_sim >> gvs[o1_fn_shape_def]) >>
  irule simplify_cfg_frame_sim_rf >> gvs[o1_fn_shape_def]
QED

Theorem simplify_cfg_stage_mem_inv_rf:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  o1_run_state_ok vs /\ mem_corr_closed_rf M /\ mem_inv M C vs ==>
  mem_inv M C' vs
Proof
  simp[o1_run_state_ok_def] >>
  metis_tac[simplify_cfg_stage_mem_inv_rf_initial]
QED

(* The source rows that read only the functions' code: no layout end, no
   FMP convention or operation except DALLOCA, the reserved fixed region, and
   fn_ptr_ok of each function and its reachable part.  The pass keeps
   every reachable non-terminator instruction and makes no block
   unreachable, so the pointer variables of the output's reachable part
   are those of the input's.  Admitted for now. *)
Theorem simplify_cfg_stage_src_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_src_inv D C vs ==>
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
  fmp_free_ctx C' /\
  (!lo. fixed_region_reserved lo C ==> fixed_region_reserved lo C') /\
  (!P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
         C.ctx_functions ==>
       EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
         C'.ctx_functions)
Proof
  strip_tac >>
  `C'.ctx_functions = MAP simplify_cfg_fn C.ctx_functions` by
    metis_tac[simplify_cfg_stage_functions] >>
  `C'.ctx_global_reserved = C.ctx_global_reserved` by
    fs[ctx_pass_stage_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
   fmp_free_ctx C' /\
   (!lo. fixed_region_reserved lo C ==> fixed_region_reserved lo C')` by
    (fs[o1_src_inv_def, fmp_free_ctx_def, EVERY_MAP, EVERY_MEM,
        fixed_region_reserved_def] >>
     rpt conj_tac >> rpt strip_tac >> gvs[MEM_MAP]
     >- metis_tac[simplify_cfg_fn_metadata, fn_static_layout_eq_def]
     >- metis_tac[simplify_cfg_fn_metadata, fn_fmp_convention_eq_def]
     >- (simp[pre_fmp_ops_def, simplify_cfg_fn_def] >>
         irule simplify_cfg_fn_with_labels_opcodes >>
         fs[pre_fmp_ops_def, pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]) >>
     metis_tac[]) >> simp[] >>
  gen_tac >> strip_tac >> simp[EVERY_MAP, EVERY_MEM] >>
  gen_tac >> strip_tac >> irule simplify_cfg_fn_shape_ptr_ok >>
  fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]
QED

(* The source rows that read the frames the run reaches: pointer accesses
   and taint at each reachable state, taint only in the dead bytes D, and
   DLOAD offsets that fit after the code.  Each state the output's frames
   reach has one the input's reach with the same ghosts, instruction and
   values; the input only adds jumps.  Admitted for now. *)
Theorem simplify_cfg_stage_frame_interface:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) C.ctx_functions ==>
  C'.ctx_entry = C.ctx_entry /\ ctx_bisim C C' /\
  (!nm f g. lookup_function nm C.ctx_functions = SOME f /\
             lookup_function nm C'.ctx_functions = SOME g ==>
             scfg_function_trace f g) /\
  LIST_REL (\f g. g.fn_name = f.fn_name /\
                    fn_entry_label g = fn_entry_label f /\ frame_sim L C C' f g)
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >>
  `C'.ctx_functions = MAP simplify_cfg_fn C.ctx_functions /\
   C'.ctx_entry = C.ctx_entry` by
    metis_tac[simplify_cfg_stage_functions, ctx_pass_stage_def] >>
  `ctx_bisim C C'` by metis_tac[simplify_cfg_stage_bisim] >>
  `EVERY scfg_static C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM, simplifyCfgStaticInterfaceTheory.scfg_static_def] >>
     metis_tac[o1_fn_shape_def, simplifyCfgShapeCoreTheory.fn_shape_ok_scfg_shape]) >>
  simp[] >> conj_tac
  >- (`LIST_REL (\f g. g.fn_name = f.fn_name /\ scfg_function_trace f g)
        C.ctx_functions C'.ctx_functions` by
        (simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >> rpt gen_tac >> strip_tac >> simp[EL_MAP] >>
         conj_tac
         >- (`fn_bisim (EL n C.ctx_functions)
                 (simplify_cfg_fn (EL n C.ctx_functions))` by
               (irule simplify_cfg_fn_correct >> fs[o1_ctx_shape_def, EVERY_MEM] >>
                metis_tac[o1_fn_shape_def, EL_MEM]) >> fs[fn_bisim_def]) >>
         irule scfg_function_trace_simplify_cfg >>
         fs[EVERY_MEM] >> metis_tac[EL_MEM]) >>
      drule list_rel_lookup_function >> simp[] >> rpt strip_tac >>
      first_x_assum (qspec_then `nm` mp_tac) >> simp[optionTheory.OPTREL_def]) >>
  simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >> rpt gen_tac >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
  `o1_fn_shape C (EL n C.ctx_functions) /\
   simplify_cfg_fn_ok (EL n C.ctx_functions)` by
    fs[o1_ctx_shape_def, EVERY_MEM] >>
  `fn_bisim (EL n C.ctx_functions) (simplify_cfg_fn (EL n C.ctx_functions))` by
    (irule simplify_cfg_fn_correct >> fs[o1_fn_shape_def]) >>
  conj_tac >- fs[fn_bisim_def] >>
  conj_tac >- fs[fn_bisim_def] >>
  irule simplify_cfg_frame_sim >> fs[o1_fn_shape_def] >> metis_tac[]
QED

Theorem simplify_cfg_stage_src_frame_initial:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_initial_state_ok vs /\ o1_src_inv D C vs /\ ptr_discipline lo C vs ==>
  (!stk PG G tn fn inst s.
     frame_reachable vs C' stk PG G tn fn inst s ==>
     access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
     allocas_from lo s /\ (ctx_has_dalloca C' ==> allocas_below_fmp s)) /\
  taint_within D C' vs /\ mem_inv dload_offset_ok C' vs
Proof
  strip_tac >>
  `C' = C with ctx_functions := MAP simplify_cfg_fn C.ctx_functions` by
    (drule simplify_cfg_stage_functions >>
     strip_tac >> fs[ctx_pass_stage_def, venom_context_component_equality]) >>
  `EVERY scfg_static C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM, simplifyCfgStaticInterfaceTheory.scfg_static_def] >>
     metis_tac[o1_fn_shape_def, simplifyCfgShapeCoreTheory.fn_shape_ok_scfg_shape]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `scfg_context_trace C C'` by metis_tac[scfg_context_trace_simplify_cfg] >>
  `taint_within D C vs /\ mem_inv dload_offset_ok C vs` by
    fs[o1_src_inv_def] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by
    metis_tac[scfg_simplify_cfg_no_dalloca] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all scfg_context_trace_frame_rows >> simp[]) >>
  conj_tac >- metis_tac[scfg_context_trace_taint_within] >>
  irule scfg_trace_mem_inv_dload_offset >> simp[] >>
  qexists_tac `C` >> simp[] >>
  `ctx_bisim C C'` by metis_tac[simplify_cfg_stage_bisim] >>
  drule_all simplify_cfg_stage_frame_interface >>
  disch_then (qspec_then `vs.vs_labels` strip_assume_tac) >> gvs[] >>
  first_assum ACCEPT_TAC
QED

Theorem simplify_cfg_stage_src_frame:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_run_state_ok vs /\ o1_src_inv D C vs /\ ptr_discipline lo C vs ==>
  (!stk PG G tn fn inst s.
     frame_reachable vs C' stk PG G tn fn inst s ==>
     access_ok lo G fn inst s /\ taint_ok fn tn inst s /\
     allocas_from lo s /\ (ctx_has_dalloca C' ==> allocas_below_fmp s)) /\
  taint_within D C' vs /\ mem_inv dload_offset_ok C' vs
Proof
  simp[o1_run_state_ok_def] >>
  metis_tac[simplify_cfg_stage_src_frame_initial]
QED

(* LowerDload's alloca headroom: the pass drops jumps and dead blocks, so
   the output has no more DLOADs than the input, and its frames reach no
   alloca frontier the input's don't.  Admitted for now. *)
Theorem simplify_cfg_stage_src_headroom_initial:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_initial_state_ok vs /\ o1_src_inv D C vs ==>
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    gvs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `ctx_dload_count C' <= ctx_dload_count C` by
    (irule simplify_cfg_ctx_dload_count_le >>
     simp[] >> irule simplify_cfg_stage_functions >> goal_assum drule) >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by
    (`C' = C with ctx_functions := MAP simplify_cfg_fn C.ctx_functions` by
       (drule simplify_cfg_stage_functions >>
        strip_tac >> fs[ctx_pass_stage_def, venom_context_component_equality]) >>
     metis_tac[scfg_simplify_cfg_no_dalloca]) >>
  irule dload_headroom_mem_inv_decrease >> qexists_tac `C` >>
  fs[ctx_has_dalloca_def] >>
  irule simplify_cfg_stage_mem_inv_rf_initial >>
  simp[dload_headroom_fixed_corr_closed_rf] >>
  qexistsl_tac [`C`, `rpolicy`, `view`] >> simp[] >>
  irule dload_headroom_mem_inv_freeze >> gvs[o1_src_inv_def]
QED

Theorem simplify_cfg_stage_src_headroom:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_run_state_ok vs /\ o1_src_inv D C vs ==>
  mem_inv dload_headroom_ok C' vs
Proof
  simp[o1_run_state_ok_def] >>
  metis_tac[simplify_cfg_stage_src_headroom_initial]
QED

(* The source rows besides the memory invariant, from the three above. *)
Theorem simplify_cfg_stage_src_extras_initial:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_initial_state_ok vs /\ o1_src_inv D C vs ==>
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
  (?lo. fixed_region_reserved lo C' /\ ptr_discipline lo C' vs) /\
  taint_within D C' vs /\ fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  drule_all simplify_cfg_stage_src_static >> strip_tac >>
  drule_all simplify_cfg_stage_src_headroom_initial >> strip_tac >>
  `?lo. fixed_region_reserved lo C /\ ptr_discipline lo C vs` by
    (qpat_x_assum `o1_src_inv _ _ _` mp_tac >> simp[o1_src_inv_def] >>
     metis_tac[]) >>
  drule_all simplify_cfg_stage_src_frame_initial >> strip_tac >>
  simp[] >> qexists_tac `lo` >> simp[] >>
  gvs[ptrDisciplineTheory.ptr_discipline_def] >> metis_tac[]
QED

Theorem simplify_cfg_stage_src_extras:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  o1_run_state_ok vs /\ o1_src_inv D C vs ==>
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
  (?lo. fixed_region_reserved lo C' /\ ptr_discipline lo C' vs) /\
  taint_within D C' vs /\ fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  simp[o1_run_state_ok_def] >>
  metis_tac[simplify_cfg_stage_src_extras_initial]
QED

(* Pre-walk output: every block reachable, definite assignment kept. *)
Theorem o1_static_pre_walk_simplify_cfg:
  !C C' vs.
    ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
    no_pre C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_pre_walk_inv D C vs ==>
    ctx_sim_fuel (pass_fuel (CFP_Simple VP_SimplifyCFG) C') D C C' vs vs /\
    o1_walk_src_inv D C' vs
Proof
  simp[no_pre_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY simplify_cfg_fn_ok C.ctx_functions` by
    (gvs[o1_ctx_shape_def, o1_pre_walk_inv_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_no_phi >>
     simp[EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  conj_tac >- metis_tac[simplify_cfg_stage_sim_fuel_initial] >>
  simp[o1_walk_src_inv_def] >> conj_tac
  >- (`o1_src_inv D C vs` by gvs[o1_pre_walk_inv_def] >>
      `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
         C.ctx_functions` by
        (gvs[o1_pre_walk_inv_def, EVERY_MEM] >> metis_tac[]) >>
      drule_all simplify_cfg_stage_src_extras_initial >> strip_tac >>
      `mem_inv raw_mem_ok C' vs` by
        (irule simplify_cfg_stage_mem_inv_rf_initial >> gvs[o1_src_inv_def] >>
         metis_tac[mem_corr_closed_rf_raw_mem_ok]) >>
      `C'.ctx_global_reserved = C.ctx_global_reserved` by
        gvs[ctx_pass_stage_def] >>
      gvs[o1_src_inv_def] >> metis_tac[]) >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  simp[EVERY_MEM, MEM_MAP] >> conj_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- (irule simplify_cfg_pre_walk_structure >>
      gvs[o1_ctx_shape_def, o1_pre_walk_inv_def, EVERY_MEM] >>
      metis_tac[]) >>
  irule simplify_cfg_pre_walk_make_ssa_input_ok >>
  gvs[o1_ctx_shape_def, o1_pre_walk_inv_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem simplify_cfg_stage_pre_walk:
  !view. o1_stage_contract rpolicy D (CFP_Simple VP_SimplifyCFG) view no_pre
           (o1_pre_walk_inv D) (o1_walk_src_inv D)
Proof
  simp[o1_stage_contract_def, o1_run_state_ok_def] >>
  metis_tac[o1_static_pre_walk_simplify_cfg]
QED

(* The walk run, stage 5: wf_ssa in, wf_ssa out. *)
Theorem o1_static_stage_simplify_cfg:
  !C C' vs.
    ctx_pass_stage rpolicy (EL 5 o1_fn_passes) (o1_walk_view rpolicy 5) C C' /\
    o1_pre 5 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_inv D 5 C vs ==>
    ctx_sim_fuel (pass_fuel (EL 5 o1_fn_passes) C') D C C' vs vs /\
    o1_inv D (SUC 5) C' vs
Proof
  simp[o1_fn_passes_def, o1_inv_def, o1_pre_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY simplify_cfg_fn_ok C.ctx_functions` by
    (gvs[o1_ctx_shape_def, o1_ssa_inv_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_ssa >>
     metis_tac[o1_fn_shape_def]) >>
  conj_tac >- metis_tac[simplify_cfg_stage_sim_fuel_initial] >>
  simp[o1_ssa_inv_def, GSYM CONJ_ASSOC] >> conj_tac
  >- (gvs[o1_ssa_inv_def, o1_lowered_inv_def] >>
      qexists_tac `eom` >> conj_tac
      >- metis_tac[simplify_cfg_stage_max_live_eom] >>
      irule simplify_cfg_stage_mem_inv_rf_initial >>
      metis_tac[mem_corr_closed_rf_lowered_mem_fact]) >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> conj_tac >> rpt strip_tac
  >- (`simplify_cfg_fn_ok y` by gvs[EVERY_MEM] >>
      irule simplify_cfg_preserves_wf_ssa >>
      gvs[o1_ctx_shape_def, o1_ssa_inv_def, EVERY_MEM] >>
      `o1_fn_shape C y` by metis_tac[] >>
      gvs[o1_fn_shape_def]) >>
  irule simplify_cfg_establishes_all_reachable >>
  gvs[o1_ctx_shape_def, EVERY_MEM] >>
  `o1_fn_shape C y` by metis_tac[] >>
  gvs[o1_fn_shape_def]
QED

Theorem simplify_cfg_stage_walk:
  o1_run_contract rpolicy D 5
Proof
  pure_rewrite_tac [o1_run_contract_def, o1_stage_contract_def,
                    o1_run_state_ok_def] >>
  metis_tac[o1_static_stage_simplify_cfg]
QED

Theorem o1_contract_simplify_cfg_pre_walk:
  o1_step_contract rpolicy (CFP_Simple VP_SimplifyCFG) /\
  (!view. o1_stage_contract rpolicy D (CFP_Simple VP_SimplifyCFG) view no_pre
            (o1_pre_walk_inv D) (o1_walk_src_inv D))
Proof
  simp[simplify_cfg_step_contract, simplify_cfg_stage_pre_walk]
QED

Theorem o1_contract_simplify_cfg:
  o1_step_contract_at 5 rpolicy (CFP_Simple VP_SimplifyCFG) /\
  o1_run_contract rpolicy D 5
Proof
  simp[simplify_cfg_stage_walk] >>
  irule o1_step_contract_at_preserve >>
  simp[simplify_cfg_step_contract, o1_fn_row_def] >> rpt strip_tac >>
  drule fn_pass_step_fmp_sig_no_param >> simp[fn_pass_tag_def] >> strip_tac >>
  drule simplify_cfg_pass_step_function >> strip_tac >>
  `MEM fn observed.cu_context.ctx_functions` by
    (gvs[fn_pass_step_def] >>
     metis_tac[venomFnScheduleRunnerPropsTheory.lookup_unique_function_member]) >>
  `o1_fn_shape observed.cu_context fn` by gvs[o1_ctx_shape_def, EVERY_MEM] >>
  `fn_pseudos_prefix (simplify_cfg_fn fn) /\
   EVERY (\bb. no_param_insts bb.bb_instructions)
     (TL (simplify_cfg_fn fn).fn_blocks)` by
    (drule simplify_cfg_fn_param_prefix >> simp[]) >>
  `wf_ssa (simplify_cfg_fn fn)` by
    (irule simplify_cfg_preserves_wf_ssa >> gvs[o1_fn_shape_def] >>
     irule simplify_cfg_fn_ok_ssa >> gvs[o1_fn_shape_def]) >>
  `all_reachable (simplify_cfg_fn fn)` by
    (irule simplify_cfg_establishes_all_reachable >> gvs[o1_fn_shape_def]) >>
  gvs[simplify_cfg_fn_no_alloca]
QED
