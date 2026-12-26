(*
 * MakeSSA's first O1 run keeps the source rows of o1_inv besides the
 * memory, pointer and taint ones: no layout end, no FMP convention or
 * operation except DALLOCA, the DLOAD offset bound and the alloca headroom
 * LowerDload needs, and the callee-first order.  The pass changes no
 * opcode of an existing instruction but PHIs it cleans up, adds only
 * PHIs and ASSIGNs, and renames variables, so a renamed DLOAD offset
 * holds the original's value.
 *)
Theory o1ContractMakeSsaSrc
Ancestors
  ptrStaticDiscipline
  o2PassContract dftPacketShapeFacts[qualified]
  o2PtrAddrScratch o2PtrAddr o2PtrRow
  makeSsaCurrentPlacementDefs
  o1MakeSsaStageFrame
  o1PassContract ptrDiscipline unitMemInv lowerDloadDefs venomPassSchedule
  list o1PassLift contextRawReachable venomInst venomWf venomFnScheduleRunner
  makeSsaDefs makeSsaCurrentProps makeSsaCurrentSim
  o1ContractMakeSsaReplay o1ContractMakeSsaSrcOpcodes makeSsaCurrentLockstep
  o1FrameLockstep stateFrame venomState option o1ContractMakeSsaPtrOk
  lowerDloadPtrClosure o1LowerDloadClosure pointerConfinedDefs pred_set
  o1ContractMakeSsaObs o1ContractMakeSsaPresort o1CtxShapeProps


(* ===== The stage's functions ===== *)

(* The n-th output function is MakeSSA's run on the n-th input one. *)
Theorem make_ssa_src_stage_el_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ n < LENGTH C.ctx_functions ==>
  n < LENGTH C'.ctx_functions /\
  MEM (EL n C.ctx_functions) C.ctx_functions /\
  o1_fn_shape_at shape C (EL n C.ctx_functions) /\
  ALL_DISTINCT (fn_labels (EL n C.ctx_functions)) /\
  ?t t'. ir_supply_covers_fn t (EL n C.ctx_functions) /\
    ir_supply_inst_ok t /\
    make_ssa_current_fn t (EL n C.ctx_functions) = (EL n C'.ctx_functions,t')
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
  `o1_fn_shape_at shape C (EL n C.ctx_functions)` by
    metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels (EL n C.ctx_functions))` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def, wf_function_def]) >>
  gvs[LIST_REL_EL_EQN]
QED

Theorem make_ssa_src_stage_el:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ n < LENGTH C.ctx_functions ==>
  n < LENGTH C'.ctx_functions /\
  MEM (EL n C.ctx_functions) C.ctx_functions /\
  o1_fn_shape C (EL n C.ctx_functions) /\
  ALL_DISTINCT (fn_labels (EL n C.ctx_functions)) /\
  ?t t'. ir_supply_covers_fn t (EL n C.ctx_functions) /\
    ir_supply_inst_ok t /\
    make_ssa_current_fn t (EL n C.ctx_functions) = (EL n C'.ctx_functions,t')
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_el_at))
QED

Theorem make_ssa_src_stage_fn_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ MEM fn' C'.ctx_functions ==>
  ?fn t t'. MEM fn C.ctx_functions /\ ALL_DISTINCT (fn_labels fn) /\
    make_ssa_current_fn t fn = (fn',t')
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  `?n. n < LENGTH C'.ctx_functions /\ fn' = EL n C'.ctx_functions` by
    metis_tac[MEM_EL] >>
  `n < LENGTH C.ctx_functions` by metis_tac[LIST_REL_LENGTH] >>
  drule_all make_ssa_src_stage_el_at >> strip_tac >> metis_tac[]
QED

Theorem make_ssa_src_stage_fn:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ MEM fn' C'.ctx_functions ==>
  ?fn t t'. MEM fn C.ctx_functions /\ ALL_DISTINCT (fn_labels fn) /\
    make_ssa_current_fn t fn = (fn',t')
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_fn_at))
QED

(* ===== Static rows ===== *)

Theorem make_ssa_src_stage_fmp_free_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  EVERY (\fn. affine_pointer_ops fn (ptr_roots (K {}) fn)) C.ctx_functions /\
  fmp_free_ctx C ==> fmp_free_ctx C'
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  simp[fmp_free_ctx_def, EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by metis_tac[LIST_REL_LENGTH] >>
  drule_all make_ssa_src_stage_el_at >> strip_tac >>
  `EVERY (\fn. fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn)
    C.ctx_functions` by fs[fmp_free_ctx_def] >>
  fs[EVERY_EL]
  >- (drule make_ssa_current_fn_metadata >> simp[fn_fmp_convention_eq_def]) >>
  irule make_ssa_current_fn_pre_fmp_syntax_ok >>
  qexistsl_tac [`EL n C.ctx_functions`, `t`, `t'`] >>
  Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def] >> metis_tac[]
QED

Theorem make_ssa_src_stage_fmp_free:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  EVERY (\fn. affine_pointer_ops fn (ptr_roots (K {}) fn)) C.ctx_functions /\
  fmp_free_ctx C ==> fmp_free_ctx C'
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_fmp_free_at))
QED

Theorem make_ssa_src_stage_callee_first:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ callee_first names C.ctx_functions ==>
  callee_first names C'.ctx_functions
Proof
  rw[callee_first_def] >>
  drule_all make_ssa_src_stage_fn >> strip_tac >>
  `fn_invoke_targets g = fn_invoke_targets fn` by
    (simp[fn_invoke_targets_def] >>
     irule make_ssa_current_fn_invoke_targets >> fs[fn_labels_def] >>
     metis_tac[]) >>
  drule make_ssa_current_fn_metadata >>
  simp[fn_identity_metadata_eq_def] >> metis_tac[]
QED

Theorem make_ssa_src_stage_dload_count_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C ==> ctx_dload_count C' = ctx_dload_count C
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  simp[ctx_dload_count_def] >> AP_TERM_TAC >>
  `LENGTH C'.ctx_functions = LENGTH C.ctx_functions` by
    metis_tac[LIST_REL_LENGTH] >>
  simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
  drule_all make_ssa_src_stage_el_at >> strip_tac >>
  drule_all make_ssa_current_fn_dload_count >> simp[]
QED

Theorem make_ssa_src_stage_dload_count:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C ==> ctx_dload_count C' = ctx_dload_count C
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_dload_count_at))
QED

(* ===== Frame facts ===== *)

Theorem make_ssa_src_stage_named_runs[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                     fn_entry_label fn' = fn_entry_label fn /\
                     ?t t'. make_ssa_current_fn t fn = (fn',t') /\
                       ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
                       make_ssa_precondition fn /\ o1_fn_shape_at shape C fn)
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  `LENGTH C.ctx_functions = LENGTH C'.ctx_functions` by metis_tac[LIST_REL_LENGTH] >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> strip_tac >>
  rename1 `n < LENGTH C'.ctx_functions` >>
  `n < LENGTH C.ctx_functions` by simp[] >>
  drule_all make_ssa_src_stage_el_at >> strip_tac >>
  drule mssa_fields >> strip_tac >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  `make_ssa_precondition (EL n C.ctx_functions)` by fs[EVERY_MEM] >>
  simp[] >> conj_tac >- (
    Cases_on `(EL n C.ctx_functions).fn_blocks` >>
    Cases_on `(EL n C'.ctx_functions).fn_blocks` >>
    gvs[fn_entry_label_def, entry_block_def]) >>
  metis_tac[]
QED

Theorem make_ssa_src_stage_frame_sim:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                     fn_entry_label fn' = fn_entry_label fn /\
                     frame_sim L C C' fn fn')
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule_all make_ssa_stage_named_frame >> disch_then (qspec_then `L` assume_tac) >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]
QED

Theorem make_ssa_src_stage_lookup_labels[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  !name. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
    (lookup_function name C.ctx_functions) (lookup_function name C'.ctx_functions)
Proof
  strip_tac >> drule_all make_ssa_src_stage_named_runs >> strip_tac >>
  drule list_rel_lookup_function >> simp[] >>
  disch_then (fn th => gen_tac >> qspec_then `name` mp_tac th) >>
  Cases_on `lookup_function name C.ctx_functions` >>
  Cases_on `lookup_function name C'.ctx_functions` >> simp[OPTREL_def]
QED

(* The headroom bound reads only the frontier, the initial free-memory
   pointer and the DLOAD count, which the stage keeps; and the stage adds
   no DALLOCA. *)
Theorem make_ssa_src_stage_headroom_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv dload_headroom_ok C vs ==>
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  qabbrev_tac `k = ctx_dload_count C` >>
  qabbrev_tac `d = ctx_has_dalloca C` >>
  `ctx_dload_count C' = k` by metis_tac[make_ssa_src_stage_dload_count_at] >>
  `ctx_has_dalloca C' ==> d` by
    (simp[Abbr `d`, ctx_has_dalloca_def, EXISTS_MEM, MEM_EL, PULL_EXISTS] >>
     rpt strip_tac >>
     `n < LENGTH C.ctx_functions` by
       metis_tac[make_ssa_stage_functions, LIST_REL_LENGTH] >>
     drule_all make_ssa_src_stage_el_at >> strip_tac >>
     `MEM (EL n' (fn_insts (EL n C'.ctx_functions)))
          (fn_insts (EL n C'.ctx_functions))` by simp[EL_MEM] >>
     drule_all make_ssa_current_fn_no_dalloca >>
     metis_tac[MEM_EL]) >>
  fs[mem_inv_raw_reachable] >> conj_tac
  >- (drule_all make_ssa_src_stage_lookup_labels >>
      disch_then (qspec_then `name` mp_tac) >>
      Cases_on `lookup_function name C'.ctx_functions` >>
      fs[OPTREL_def] >> metis_tac[make_ssa_stage_functions]) >>
  rpt gen_tac >> strip_tac >>
  drule_all make_ssa_stage_raw_frame_at >> strip_tac >>
  fs[dload_headroom_ok_def, ctx_has_dalloca_def, Abbr `k`, Abbr `d`,
     execution_frame_def] >>
  metis_tac[]
QED

Theorem make_ssa_src_stage_headroom:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv dload_headroom_ok C vs ==>
  mem_inv dload_headroom_ok C' vs
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_headroom_at))
QED

(* Each function of the output is MakeSSA's run on the input function of
   its name. *)
Theorem make_ssa_src_stage_lookup_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  lookup_function nm C.ctx_functions = SOME fn ==>
  ?fn' t t'. lookup_function nm C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = fn_entry_label fn /\
    make_ssa_current_fn t fn = (fn',t') /\
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_precondition fn /\ o1_fn_shape_at shape C fn
Proof
  strip_tac >> drule_all make_ssa_src_stage_named_runs >> strip_tac >>
  drule list_rel_lookup_function >> impl_tac >- simp[] >>
  disch_then (qspec_then `nm` mp_tac) >> simp[] >>
  Cases_on `lookup_function nm C'.ctx_functions` >>
  simp[optionTheory.OPTREL_def] >> metis_tac[]
QED

Theorem make_ssa_src_stage_lookup:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  lookup_function nm C.ctx_functions = SOME fn ==>
  ?fn' t t'. lookup_function nm C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = fn_entry_label fn /\
    make_ssa_current_fn t fn = (fn',t') /\
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_precondition fn /\ o1_fn_shape C fn
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_lookup_at))
QED

(* A reachable DLOAD reads the offset of the input instruction it renames. *)
Theorem make_ssa_src_stage_dload_ok_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv dload_offset_ok C vs ==>
  mem_inv dload_offset_ok C' vs
Proof
  strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by metis_tac[make_ssa_stage_functions] >>
  fs[mem_inv_raw_reachable] >> conj_tac
  >- (drule_all make_ssa_src_stage_lookup_at >> strip_tac >> metis_tac[]) >>
  rpt strip_tac >> rename1 `raw_reachable vs C' fn' inst' s'` >>
  reverse (Cases_on
    `inst'.inst_opcode = DLOAD \/ inst'.inst_opcode = DLOADBYTES`)
  >- fs[dload_offset_ok_def] >>
  `inst'.inst_opcode <> ASSIGN /\ inst'.inst_opcode <> NOP /\
   ~is_pseudo inst'.inst_opcode` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >> simp[is_pseudo_def]) >>
  drule_all make_ssa_src_stage_observation_at >> strip_tac >>
  `s'.vs_code = s.vs_code /\ s'.vs_data_section = s.vs_data_section` by
    (qpat_x_assum `execution_frame s' = execution_frame s` mp_tac >>
     simp[execution_frame_def, venom_state_component_equality]) >>
  first_x_assum drule >>
  simp[dload_offset_ok_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[LIST_REL_CONS2] >> first_x_assum irule >> metis_tac[]
QED

Theorem make_ssa_src_stage_dload_ok[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv dload_offset_ok C vs ==>
  mem_inv dload_offset_ok C' vs
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_dload_ok_at))
QED

Theorem make_ssa_stage_src_rows_initial_addr[local]:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    src_inv_of F fn_ptr_addr_ok D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
    mem_inv dload_headroom_ok C' vs /\ callee_first names C'.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  fs[src_inv_of_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions` by
    (rw[EVERY_MEM] >> drule_all make_ssa_src_stage_fn >> strip_tac >>
     drule make_ssa_current_fn_metadata >>
     fs[EVERY_MEM, fn_static_layout_eq_def]) >>
  simp[] >> rpt conj_tac
  >- (irule make_ssa_src_stage_fmp_free >>
      goal_assum (drule_at Any) >> simp[] >>
      fs[taintAgreeReadWindowTheory.ptr_discipline_of_def, EVERY_MEM,
         fn_ptr_addr_ok_def, fn_static_o2_ptr_ok_def] >>
      metis_tac[affine_pointer_ops_empty_roots])
  >- (irule make_ssa_src_stage_dload_ok >> metis_tac[])
  >- (irule make_ssa_src_stage_headroom >> metis_tac[]) >>
  metis_tac[make_ssa_src_stage_callee_first]
QED

Theorem make_ssa_stage_src_rows_initial:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
    mem_inv dload_headroom_ok C' vs /\ callee_first names C'.ctx_functions
Proof
  rpt strip_tac >>
  `src_inv_of F fn_ptr_addr_ok D C vs` by
    metis_tac[o1_src_inv_of_fn_ptr_ok, src_inv_of_mono, fn_ptr_ok_addr] >>
  drule_all make_ssa_stage_src_rows_initial_addr >> simp[]
QED

Theorem make_ssa_stage_src_rows:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
    src_inv_of F fn_ptr_addr_ok D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
    mem_inv dload_headroom_ok C' vs /\ callee_first names C'.ctx_functions
Proof
  rw[o1_run_state_ok_def] >>
  drule_all make_ssa_stage_src_rows_initial_addr >> simp[]
QED
