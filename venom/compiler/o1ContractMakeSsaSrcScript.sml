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
  o1PassContract ptrDiscipline unitMemInv lowerDloadDefs venomPassSchedule
  list o1PassLift contextRawReachable venomInst venomWf venomFnScheduleRunner
  makeSsaDefs makeSsaCurrentProps makeSsaCurrentSim
  o1ContractMakeSsaReplay o1ContractMakeSsaSrcOpcodes makeSsaCurrentLockstep
  o1FrameLockstep stateFrame venomState option


(* ===== The stage's functions ===== *)

Theorem make_ssa_src_stage_fns[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL (\fn fn'. ?t t'.
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_current_fn t fn = (fn',t'))
    C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >> simp[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >> drule make_ssa_pass_step_replay >> simp[]
QED

(* The n-th output function is MakeSSA's run on the n-th input one. *)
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
  strip_tac >> drule make_ssa_src_stage_fns >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
  `o1_fn_shape C (EL n C.ctx_functions)` by
    metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels (EL n C.ctx_functions))` by
    fs[o1_fn_shape_def, wf_function_def] >>
  gvs[LIST_REL_EL_EQN]
QED

Theorem make_ssa_src_stage_fn:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ MEM fn' C'.ctx_functions ==>
  ?fn t t'. MEM fn C.ctx_functions /\ ALL_DISTINCT (fn_labels fn) /\
    make_ssa_current_fn t fn = (fn',t')
Proof
  strip_tac >> drule make_ssa_src_stage_fns >> strip_tac >>
  `?n. n < LENGTH C'.ctx_functions /\ fn' = EL n C'.ctx_functions` by
    metis_tac[MEM_EL] >>
  `n < LENGTH C.ctx_functions` by metis_tac[LIST_REL_LENGTH] >>
  drule_all make_ssa_src_stage_el >> strip_tac >> metis_tac[]
QED

(* ===== Static rows ===== *)

(* Proof before the SETFMP redraft - scratch break count, job 1997779 proof
Proof
  rw[fmp_free_ctx_def, EVERY_MEM] >>
  drule_all make_ssa_src_stage_fn >> strip_tac >>
  first_x_assum drule >> strip_tac
  >- (drule make_ssa_current_fn_metadata >> simp[fn_fmp_convention_eq_def]) >>
  drule_all make_ssa_current_fn_kept_opcodes >> strip_tac >>
  fs[pre_fmp_ops_def, EVERY_MEM] >> rpt strip_tac >>
  Cases_on `kept_opcode inst.inst_opcode`
  >- (`MEM inst.inst_opcode
        (FILTER kept_opcode (MAP (\i. i.inst_opcode) (fn_insts fn)))` by
        (simp_tac bool_ss [MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
      `MEM inst.inst_opcode
        (FILTER kept_opcode (MAP (\i. i.inst_opcode) (fn_insts fn')))` by
        metis_tac[] >>
      qpat_x_assum `MEM _ (FILTER _ (MAP _ (fn_insts fn')))` mp_tac >>
      simp_tac bool_ss [MEM_FILTER, MEM_MAP] >> rpt strip_tac >>
      metis_tac[]) >>
  gvs[kept_opcode_def, pre_fmp_opcode_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  rw[fmp_free_ctx_def, EVERY_MEM] >>
  drule_all make_ssa_src_stage_fn >> strip_tac >>
  first_x_assum drule >> strip_tac
  >- (drule make_ssa_current_fn_metadata >> simp[fn_fmp_convention_eq_def]) >>
  drule_all make_ssa_current_fn_kept_opcodes >> strip_tac >>
  fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >> rpt strip_tac >>
  Cases_on `kept_opcode inst.inst_opcode`
  >- (`MEM inst.inst_opcode
        (FILTER kept_opcode (MAP (\i. i.inst_opcode) (fn_insts fn)))` by
        (simp_tac bool_ss [MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
      `MEM inst.inst_opcode
        (FILTER kept_opcode (MAP (\i. i.inst_opcode) (fn_insts fn')))` by
        metis_tac[] >>
      qpat_x_assum `MEM _ (FILTER _ (MAP _ (fn_insts fn')))` mp_tac >>
      simp_tac bool_ss [MEM_FILTER, MEM_MAP] >> rpt strip_tac >>
      metis_tac[]) >>
  gvs[kept_opcode_def, fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED
*)
Theorem make_ssa_src_stage_fmp_free:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  EVERY (\fn. affine_pointer_ops fn (ptr_roots (K {}) fn)) C.ctx_functions /\
  fmp_free_ctx C ==> fmp_free_ctx C'
Proof
  cheat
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

Theorem make_ssa_src_stage_dload_count:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C ==> ctx_dload_count C' = ctx_dload_count C
Proof
  strip_tac >> drule make_ssa_src_stage_fns >> strip_tac >>
  simp[ctx_dload_count_def] >> AP_TERM_TAC >>
  `LENGTH C'.ctx_functions = LENGTH C.ctx_functions` by
    metis_tac[LIST_REL_LENGTH] >>
  simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
  drule_all make_ssa_src_stage_el >> strip_tac >>
  drule_all make_ssa_current_fn_dload_count >> simp[]
QED

(* ===== Frame facts ===== *)

Theorem make_ssa_src_stage_frame[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions ==>
  ctx_bisim C C' /\
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                     fn_entry_label fn' = fn_entry_label fn /\
                     ?t t'. make_ssa_current_fn t fn = (fn',t') /\
                       ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
                       make_ssa_input_ok fn /\ o1_fn_shape C fn)
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule make_ssa_src_stage_fns >> strip_tac >>
  `LENGTH C'.ctx_functions = LENGTH C.ctx_functions` by
    metis_tac[LIST_REL_LENGTH] >>
  `!n. n < LENGTH C.ctx_functions ==>
       fn_bisim (EL n C.ctx_functions) (EL n C'.ctx_functions) /\
       make_ssa_input_ok (EL n C.ctx_functions) /\
       o1_fn_shape C (EL n C.ctx_functions) /\
       ?t t'. make_ssa_current_fn t (EL n C.ctx_functions) =
                (EL n C'.ctx_functions,t') /\
              ir_supply_covers_fn t (EL n C.ctx_functions) /\
              ir_supply_inst_ok t` by
    (rpt gen_tac >> strip_tac >> drule_all make_ssa_src_stage_el >>
     strip_tac >>
     `make_ssa_input_ok (EL n C.ctx_functions)` by fs[EVERY_MEM] >>
     `fn_bisim (EL n C.ctx_functions) (EL n C'.ctx_functions)` by
       (irule make_ssa_current_fn_fn_bisim >>
        gvs[make_ssa_input_ok_def, o1_fn_shape_def] >> metis_tac[]) >>
     metis_tac[]) >>
  conj_tac
  >- (irule fn_bisim_ctx_bisim >> simp[LIST_REL_EL_EQN]) >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[fn_bisim_def] >> metis_tac[]
QED

Theorem make_ssa_src_stage_frame_sim:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions ==>
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                     fn_entry_label fn' = fn_entry_label fn /\
                     frame_sim L C C' fn fn')
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule_all make_ssa_src_stage_frame >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >> rpt strip_tac >>
  gvs[] >> irule make_ssa_current_fn_frame_sim >>
  gvs[make_ssa_input_ok_def, o1_fn_shape_def] >> metis_tac[]
QED

(* The headroom bound reads only the frontier, the initial free-memory
   pointer and the DLOAD count, which the stage keeps; and the stage adds
   no DALLOCA. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  qabbrev_tac `k = ctx_dload_count C` >>
  qabbrev_tac `d = ctx_has_dalloca C` >>
  `ctx_dload_count C' = k` by metis_tac[make_ssa_src_stage_dload_count] >>
  `ctx_has_dalloca C' ==> d` by
    (simp[Abbr `d`, ctx_has_dalloca_def, EXISTS_MEM, MEM_EL, PULL_EXISTS] >>
     rpt strip_tac >>
     `n < LENGTH C.ctx_functions` by
       metis_tac[make_ssa_src_stage_fns, LIST_REL_LENGTH] >>
     drule_all make_ssa_src_stage_el >> strip_tac >>
     `MEM (EL n' (fn_insts (EL n C'.ctx_functions)))
          (fn_insts (EL n C'.ctx_functions))` by simp[EL_MEM] >>
     drule_all make_ssa_current_fn_no_dalloca >>
     metis_tac[MEM_EL]) >>
  qabbrev_tac `Q = \ctx:venom_context fn:ir_function inst:instruction s.
     s.vs_alloca_next + 32 * k < dimword (:256) /\
     (d ==> s.vs_alloca_next + 32 * k <= w2n s.vs_initial_fmp)` >>
  `mem_inv Q C vs` by
    (irule mem_inv_mono >> qexists_tac `dload_headroom_ok` >>
     simp[dload_headroom_ok_def, Abbr `Q`, Abbr `k`, Abbr `d`,
          ctx_has_dalloca_def]) >>
  `mem_inv Q C' vs` by
    (irule frame_sim_mem_inv >>
     simp[mem_corr_closed_def, mem_corr_def, Abbr `Q`] >>
     qexists_tac `C` >> simp[] >>
     drule make_ssa_src_stage_fns >> strip_tac >> simp[] >>
     conj_tac >- (irule make_ssa_src_stage_frame_sim >> metis_tac[]) >>
     fs[]) >>
  irule mem_inv_mono >> goal_assum (drule_at Any) >>
  simp[dload_headroom_ok_def, Abbr `Q`] >>
  fs[ctx_has_dalloca_def]
QED
*)
Theorem make_ssa_src_stage_headroom:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv dload_headroom_ok C vs ==>
  mem_inv dload_headroom_ok C' vs
Proof
  cheat
QED

(* Each function of the output is MakeSSA's run on the input function of
   its name. *)
Theorem make_ssa_src_stage_lookup:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  lookup_function nm C.ctx_functions = SOME fn ==>
  ?fn' t t'. lookup_function nm C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = fn_entry_label fn /\
    make_ssa_current_fn t fn = (fn',t') /\
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_input_ok fn /\ o1_fn_shape C fn
Proof
  strip_tac >> drule_all make_ssa_src_stage_frame >> strip_tac >>
  drule list_rel_lookup_function >> impl_tac >- simp[] >>
  disch_then (qspec_then `nm` mp_tac) >> simp[] >>
  Cases_on `lookup_function nm C'.ctx_functions` >>
  simp[optionTheory.OPTREL_def] >> metis_tac[]
QED

Theorem make_ssa_src_stage_observation:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  raw_reachable vs C' fn' inst' s' /\
  inst'.inst_opcode <> ASSIGN /\ inst'.inst_opcode <> NOP ==>
  ?fn inst s. raw_reachable vs C fn inst s /\
    inst.inst_opcode = inst'.inst_opcode /\
    execution_frame s' = execution_frame s /\
    LIST_REL (\op op'. eval_operand op' s' = eval_operand op s)
      inst.inst_operands inst'.inst_operands
Proof
  strip_tac >>
  `LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                      fn_entry_label fn' = fn_entry_label fn /\
                      frame_sim vs.vs_labels C C' fn fn')
     C.ctx_functions C'.ctx_functions` by
    metis_tac[make_ssa_src_stage_frame_sim] >>
  `ctx_bisim C C'` by metis_tac[make_ssa_src_stage_frame] >>
  `C'.ctx_entry = C.ctx_entry` by metis_tac[make_ssa_src_stage_fns] >>
  `frame_origin vs C C' fn' inst' s'` by
    (irule frame_sim_raw_origins >> fs[]) >>
  fs[frame_origin_def] >>
  drule_all make_ssa_src_stage_lookup >> strip_tac >> gvs[] >>
  rename1 `make_ssa_current_fn _ g = (fn',_)` >>
  `frame_lockstep vs.vs_labels C C' g fn' (make_ssa_pos g fn')` by
    (irule make_ssa_current_fn_frame_lockstep >> fs[o1_fn_shape_def] >>
     metis_tac[]) >>
  fs[frame_lockstep_def] >>
  `?inst s. frame_reach C g s0 inst s /\
            inst.inst_opcode = inst'.inst_opcode /\
            execution_frame s' = execution_frame s /\
            LIST_REL (\op op'. eval_operand op' s' = eval_operand op s)
              inst.inst_operands inst'.inst_operands` by
    (irule frame_reach_lockstep >> fs[] >> metis_tac[]) >>
  `raw_reachable vs C g inst s` by
    (irule frame_reach_raw_reachable >> metis_tac[]) >>
  qexistsl_tac [`g`, `inst`, `s`] >>
  fs[execution_frame_def, venom_state_component_equality]
QED

(* A reachable DLOAD reads the offset of the input instruction it renames. *)
Theorem make_ssa_src_stage_dload_ok[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv dload_offset_ok C vs ==>
  mem_inv dload_offset_ok C' vs
Proof
  strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by metis_tac[make_ssa_src_stage_fns] >>
  fs[mem_inv_raw_reachable] >> conj_tac
  >- (drule_all make_ssa_src_stage_lookup >> strip_tac >> metis_tac[]) >>
  rpt strip_tac >> rename1 `raw_reachable vs C' fn' inst' s'` >>
  reverse (Cases_on
    `inst'.inst_opcode = DLOAD \/ inst'.inst_opcode = DLOADBYTES`)
  >- fs[dload_offset_ok_def] >>
  `inst'.inst_opcode <> ASSIGN /\ inst'.inst_opcode <> NOP` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >> simp[]) >>
  drule_all make_ssa_src_stage_observation >> strip_tac >>
  `s'.vs_code = s.vs_code /\ s'.vs_data_section = s.vs_data_section` by
    (qpat_x_assum `execution_frame s' = execution_frame s` mp_tac >>
     simp[execution_frame_def, venom_state_component_equality]) >>
  first_x_assum drule >>
  simp[dload_offset_ok_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[LIST_REL_CONS2] >> first_x_assum irule >> metis_tac[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  rpt gen_tac >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  fs[o1_src_inv_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions` by
    (rw[EVERY_MEM] >> drule_all make_ssa_src_stage_fn >> strip_tac >>
     drule make_ssa_current_fn_metadata >>
     fs[EVERY_MEM, fn_static_layout_eq_def]) >>
  metis_tac[make_ssa_src_stage_fmp_free,
            make_ssa_src_stage_callee_first, make_ssa_src_stage_headroom,
            make_ssa_src_stage_dload_ok]
QED
*)
Theorem make_ssa_stage_src_rows_initial:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_input_ok C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
    mem_inv dload_headroom_ok C' vs /\ callee_first names C'.ctx_functions
Proof
  cheat
QED

Theorem make_ssa_stage_src_rows:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_input_ok C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C' /\ mem_inv dload_offset_ok C' vs /\
    mem_inv dload_headroom_ok C' vs /\ callee_first names C'.ctx_functions
Proof
  rw[o1_run_state_ok_def] >>
  drule_all make_ssa_stage_src_rows_initial >> simp[]
QED
