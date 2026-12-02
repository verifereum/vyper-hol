(*
 * MakeSSA, which runs twice (stages 0 and 4), against the O1 pass
 * contract: the admissions o1ContractTheorems re-exports.
 *
 * The per-function facts are MakeSSA's run correspondence and frame
 * simulations (makeSsaCurrentSim, makeSsaCurrentFrameRf), which
 * o1PassLift lifts to the stage simulation and to every memory fact that
 * exempts revert forwarding.  The first run (row 0 to row 1) also keeps
 * the source rows (o1ContractMakeSsa{Ptr,Taint,Src}) and leaves an output
 * that meets MakeSSA's input rows again (makeSsaCurrentInputOk,
 * makeSsaCurrentNonDegenerate), for the second run; the second run (row 4
 * to row 5) leaves SSA (makeSsaCurrentWfSsa).  Both runs take a function
 * with the O1 shape and make_ssa_input_ok, which rows 0 and 4 carry.
 *)
Theory o1ContractMakeSsa
Ancestors
  o1PassContract o1PassLift o1ComposeSupport venomPassSchedule
  venomPassDispatcher venomCompilerTypes venomRetProps unitMemInv
  unitTransformDefs ptrDiscipline ctxLookupAgreeHelpers venomInst venomWf
  makeSsaDefs makeSsaCurrentSim makeSsaCurrentFrameRf
  makeSsaCurrentWfSsa makeSsaCurrentNonDegenerate makeSsaCurrentInputOk
  o1ContractMakeSsaReplay o1ContractMakeSsaStep o1ContractMakeSsaPtr
  o1ContractMakeSsaTaint o1ContractMakeSsaSrc list

(* ===== The stage's functions ===== *)

Theorem make_ssa_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  C'.ctx_global_reserved = C.ctx_global_reserved /\
  LIST_REL (\fn fn'. ?t t'.
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_current_fn t fn = (fn',t'))
    C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >> simp[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >> drule make_ssa_pass_step_replay >> simp[]
QED

(* The n-th output function is MakeSSA's run on the n-th input one, which
   meets the per-function lemmas' premises. *)
Theorem make_ssa_stage_el:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  n < LENGTH C.ctx_functions ==>
  make_ssa_input_ok (EL n C.ctx_functions) /\
  fn_inst_wf (EL n C.ctx_functions) /\ wf_function (EL n C.ctx_functions) /\
  first_block_no_preds (EL n C.ctx_functions) /\
  first_block_no_phi (EL n C.ctx_functions) /\
  ?t t'. ir_supply_covers_fn t (EL n C.ctx_functions) /\
    ir_supply_inst_ok t /\
    make_ssa_current_fn t (EL n C.ctx_functions) = (EL n C'.ctx_functions,t')
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
  `o1_fn_shape C (EL n C.ctx_functions) /\
   make_ssa_input_ok (EL n C.ctx_functions)` by
    metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  gvs[o1_fn_shape_def, LIST_REL_EL_EQN]
QED

Theorem make_ssa_stage_length:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' ==>
  LENGTH C'.ctx_functions = LENGTH C.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  imp_res_tac LIST_REL_LENGTH >> simp[]
QED

(* ===== Simulation and memory facts ===== *)

Theorem make_ssa_stage_bisim:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions ==>
  ctx_bisim C C'
Proof
  strip_tac >> irule fn_bisim_ctx_bisim >>
  drule make_ssa_stage_length >> strip_tac >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  drule_all make_ssa_stage_el >> strip_tac >>
  irule make_ssa_current_fn_fn_bisim >> gvs[make_ssa_input_ok_def] >>
  metis_tac[]
QED

(* MakeSSA keeps the fuel: each function's output finishes on its
   input's fuel, lifted through calls by fn_bisim_fuel_run_context. *)
Theorem make_ssa_stage_sim_fuel:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==> ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule make_ssa_stage_length >> strip_tac >>
     simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     drule_all make_ssa_stage_el >> strip_tac >>
     irule make_ssa_current_fn_fn_bisim_fuel >> gvs[make_ssa_input_ok_def] >>
     metis_tac[]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM,
                 ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     gvs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM,
         entry_fn_no_return_def] >> metis_tac[]) >>
  rw[ctx_sim_fuel_def] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >>
  simp[lift_fuel_I]
QED


Theorem make_ssa_stage_revert_empty:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  run_context fuel C vs = Abort Revert_abort s /\
  s.vs_returndata = [] ==>
  ?t. run_context fuel C' vs = Abort Revert_abort t /\ t.vs_returndata = []
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule make_ssa_stage_length >> strip_tac >>
     simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     drule_all make_ssa_stage_el >> strip_tac >>
     irule make_ssa_current_fn_fn_bisim_fuel >> gvs[make_ssa_input_ok_def] >>
     metis_tac[]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM,
                 ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     gvs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM,
         entry_fn_no_return_def] >> metis_tac[]) >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I, passSimulationDefsTheory.terminates_def]) >>
  gvs[] >> drule_all frame_result_rel_revert_empty >> simp[]
QED


(* TEMPORARILY CHEATED - new statement for exact revert bytes; proof to do *)
Theorem make_ssa_stage_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context fuel C' vs = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule make_ssa_stage_length >> strip_tac >>
     simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     drule_all make_ssa_stage_el >> strip_tac >>
     irule make_ssa_current_fn_fn_bisim_fuel >> gvs[make_ssa_input_ok_def] >>
     metis_tac[]) >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM,
                 ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     gvs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM,
         entry_fn_no_return_def] >> metis_tac[]) >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I, passSimulationDefsTheory.terminates_def]) >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  qpat_x_assum `run_context fuel C vs = _` SUBST1_TAC >>
  disch_then (ACCEPT_TAC o MATCH_MP frame_result_rel_revert_payload)
QED

(* Every memory fact that exempts revert forwarding carries over. *)
Theorem make_ssa_stage_mem_inv:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_corr_closed_rf M /\ mem_inv M C vs ==>
  mem_inv M C' vs
Proof
  strip_tac >>
  `ctx_bisim C C'` by metis_tac[make_ssa_stage_bisim] >>
  `C'.ctx_entry = C.ctx_entry` by gvs[ctx_pass_stage_def] >>
  drule make_ssa_stage_length >> strip_tac >>
  irule frame_sim_rf_mem_inv >> simp[] >>
  qexists_tac `C` >> simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  drule_all make_ssa_stage_el >> strip_tac >>
  `fn_bisim (EL n C.ctx_functions) (EL n C'.ctx_functions)` by
    (irule make_ssa_current_fn_fn_bisim >> gvs[make_ssa_input_ok_def] >>
     metis_tac[])
  >~ [`frame_sim_rf`]
  >- (irule make_ssa_current_fn_frame_sim_rf >> metis_tac[])
  >~ [`frame_sim`]
  >- (irule make_ssa_current_fn_frame_sim >> gvs[make_ssa_input_ok_def] >>
      metis_tac[]) >>
  gvs[fn_bisim_def]
QED

Theorem make_ssa_stage_max_live_eom:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' ==>
  max_live_eom C' = max_live_eom C
Proof
  strip_tac >> drule ctx_pass_stage_max_live_eom >>
  simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]
QED

(* ===== Function rows ===== *)

(* The first run's output meets the second run's input rows. *)
Theorem make_ssa_stage_input_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions ==>
  EVERY make_ssa_input_ok C'.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_length >> strip_tac >>
  simp[EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by gvs[] >>
  drule_all make_ssa_stage_el >> strip_tac >>
  `fn_phis_non_degenerate (EL n C'.ctx_functions)` by
    (irule make_ssa_current_fn_phis_non_degenerate >> metis_tac[]) >>
  drule_all make_ssa_current_fn_input_ok >> strip_tac >>
  rewrite_tac[make_ssa_input_ok_def] >> asm_rewrite_tac[]
QED

(* The second run's output is SSA. *)
Theorem make_ssa_stage_wf_ssa:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions ==>
  EVERY wf_ssa C'.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_length >> strip_tac >>
  simp[EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by gvs[] >>
  drule_all make_ssa_stage_el >> strip_tac >>
  irule make_ssa_current_fn_wf_ssa >> gvs[make_ssa_input_ok_def] >>
  metis_tac[]
QED

(* ===== The two runs ===== *)

(* Row 0 (the walk's source invariant) to row 1 (the source invariant,
   with MakeSSA's input rows for its second run). *)
Theorem o1_static_stage_make_ssa_1:
  !C C' vs.
    ctx_pass_stage rpolicy (EL 0 o1_fn_passes) (o1_walk_view rpolicy 0) C C' /\
    o1_pre 0 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_inv D 0 C vs ==>
    ctx_sim_fuel (pass_fuel (EL 0 o1_fn_passes) C') D C C' vs vs /\
    o1_inv D (SUC 0) C' vs
Proof
  `EL 0 o1_fn_passes = CFP_Simple VP_MakeSSA` by simp[o1_fn_passes_def] >>
  simp[o1_inv_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY make_ssa_input_ok C.ctx_functions /\ o1_src_inv D C vs` by
    fs[o1_walk_src_inv_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_initial_state_ok_def] >>
  conj_tac >- metis_tac[make_ssa_stage_sim_fuel] >>
  `mem_inv raw_mem_ok C' vs` by
    (irule make_ssa_stage_mem_inv >> fs[o1_src_inv_def] >>
     metis_tac[mem_corr_closed_rf_raw_mem_ok]) >>
  `taint_within D C' vs` by metis_tac[make_ssa_stage_taint_initial] >>
  drule_all make_ssa_stage_src_rows_initial >> strip_tac >>
  `EVERY make_ssa_input_ok C'.ctx_functions` by
    metis_tac[make_ssa_stage_input_ok] >>
  `EVERY ssa_form C'.ctx_functions` by
    metis_tac[make_ssa_stage_wf_ssa, wf_ssa_def, EVERY_MEM] >>
  fs[o1_src_inv_def] >>
  `ptr_discipline lo C' vs` by
    (irule make_ssa_stage_ptr_initial >> simp[o1_src_inv_def] >> metis_tac[]) >>
  `C'.ctx_global_reserved = C.ctx_global_reserved` by fs[ctx_pass_stage_def] >>
  fs[fixed_region_reserved_def] >> metis_tac[]
QED

Theorem make_ssa_run_contract_1:
  o1_run_contract rpolicy D 0
Proof
  rewrite_tac[o1_run_contract_def, o1_stage_contract_def] >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`C`, `C'`, `vs`] o1_static_stage_make_ssa_1) >>
  gvs[o1_run_state_ok_def]
QED

(* Row 4 (the lowered memory fact) to row 5 (it, and SSA). *)
Theorem o1_static_stage_make_ssa_2:
  !C C' vs.
    ctx_pass_stage rpolicy (EL 4 o1_fn_passes) (o1_walk_view rpolicy 4) C C' /\
    o1_pre 4 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ o1_inv D 4 C vs ==>
    ctx_sim_fuel (pass_fuel (EL 4 o1_fn_passes) C') D C C' vs vs /\
    o1_inv D (SUC 4) C' vs
Proof
  `EL 4 o1_fn_passes = CFP_Simple VP_MakeSSA` by simp[o1_fn_passes_def] >>
  simp[o1_inv_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_initial_state_ok_def] >>
  conj_tac >- metis_tac[make_ssa_stage_sim_fuel] >>
  simp[o1_ssa_inv_def] >> conj_tac
  >- (gvs[o1_lowered_inv_def] >> qexists_tac `eom` >>
      conj_tac >- metis_tac[make_ssa_stage_max_live_eom] >>
      irule make_ssa_stage_mem_inv >>
      metis_tac[mem_corr_closed_rf_lowered_mem_fact]) >>
  metis_tac[make_ssa_stage_wf_ssa]
QED

Theorem make_ssa_run_contract_2:
  o1_run_contract rpolicy D 4
Proof
  rewrite_tac[o1_run_contract_def, o1_stage_contract_def] >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`C`, `C'`, `vs`] o1_static_stage_make_ssa_2) >>
  gvs[o1_run_state_ok_def]
QED

Theorem o1_contract_make_ssa_1:
  o1_step_contract_at 0 rpolicy (CFP_Simple VP_MakeSSA) /\
  o1_run_contract rpolicy D 0
Proof
  simp[make_ssa_step_contract_at, make_ssa_run_contract_1]
QED

Theorem o1_contract_make_ssa_2:
  o1_step_contract_at 4 rpolicy (CFP_Simple VP_MakeSSA) /\
  o1_run_contract rpolicy D 4
Proof
  simp[make_ssa_step_contract_at, make_ssa_run_contract_2]
QED
