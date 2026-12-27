(*
 * SCCP — Correctness proof helpers
 *
 * All intermediate lemmas used by sccpCorrectnessScript.
 * Includes: context infrastructure, dominance invariants,
 * FDOM monotonicity, block-level equality, function-level result_equiv.
 *)

Theory sccpCorrectnessProofs
Ancestors
  sccpProofs sccpProofsBase sccpDefs sccpSound sccpConvergence
  analysisSimDefs analysisSimProps
  venomWf venomFnInstsProofs venomExecSemantics venomExecProofs venomInst venomInstProps venomExecProps
  passSharedDefs passSharedProps
  stateEquiv stateEquivProps execEquivProofs
  passSimulationDefs passSimulationProps passSimulationProofs
  finite_map venomState list
  cfgAnalysisProps cfgDefs
  dfAnalyzeDefs
  passTransform
  venomWfProps gasEvents gasEventsBlockLockstep
Libs
  BasicProvers

Theorem sccp_function_fn_name:
  !f f'. sccp_function f = SOME f' ==> f'.fn_name = f.fn_name
Proof
  rw[sccp_function_def, AllCaseEqs()] >>
  simp[analysis_function_transform_def,
       function_map_transform_def]
QED

Theorem sccp_ctx_fn:
  !f. (case sccp_function f of NONE => f | SOME f' => f').fn_name = f.fn_name
Proof
  rw[] >> Cases_on `sccp_function f` >> simp[] >>
  metis_tac[sccp_function_fn_name]
QED

Theorem lookup_function_sccp_context:
  !entry fns f.
    lookup_function entry fns = SOME f ==>
    lookup_function entry
      (MAP (\fn. case sccp_function fn of NONE => fn | SOME fn' => fn') fns) =
    SOME (case sccp_function f of NONE => f | SOME f' => f')
Proof
  Induct_on `fns` >> rw[lookup_function_def, FIND_thm] >>
  pop_assum mp_tac >>
  PURE_ONCE_REWRITE_TAC[FIND_thm] >> simp[] >>
  `(case sccp_function h of NONE => h | SOME fn' => fn').fn_name =
   h.fn_name` by metis_tac[sccp_ctx_fn] >>
  Cases_on `h.fn_name = entry` >> simp[] >> rw[] >>
  `(case sccp_function f of NONE => f | SOME fn' => fn').fn_name =
   f.fn_name` by metis_tac[sccp_ctx_fn] >>
  fs[lookup_function_def]
QED

(* state_equiv_empty_eq: now in stateEquivPropsTheory *)

(* ================================================================= *)
(*  Part 2: Dominance / path helpers                                 *)
(* ================================================================= *)

(* Bridge: fn_reachable => in cfg_dfs_pre *)
Theorem fn_cfg_edge_in_dfs_pre:
  !f x y.
    wf_function f /\
    fn_cfg_edge f x y /\
    MEM x (cfg_analyze f).cfg_dfs_pre ==>
    MEM y (cfg_analyze f).cfg_dfs_pre
Proof
  rw[fn_cfg_edge_def] >>
  `MEM y (cfg_succs_of (cfg_analyze f) bb.bb_label)` by (
    irule bb_succs_in_cfg_succs >> fs[wf_function_def] >>
    metis_tac[]) >>
  imp_res_tac cfgHelpersTheory.cfg_dfs_pre_succs_closed >>
  fs[EVERY_MEM]
QED

Theorem fn_reachable_in_dfs_pre:
  !f lbl.
    wf_function f /\ fn_reachable f lbl ==>
    MEM lbl (cfg_analyze f).cfg_dfs_pre
Proof
  rpt strip_tac >> fs[fn_reachable_def] >>
  `!x y. (fn_cfg_edge f)^* x y ==>
    MEM x (cfg_analyze f).cfg_dfs_pre ==>
    MEM y (cfg_analyze f).cfg_dfs_pre` by (
    ho_match_mp_tac relationTheory.RTC_INDUCT >> rpt strip_tac >>
    metis_tac[fn_cfg_edge_in_dfs_pre]) >>
  metis_tac[entry_label_in_dfs_pre]
QED

(* ================================================================= *)
(*  Part 6: Block-level execution equality                           *)
(* ================================================================= *)

(* Different blocks, different ctx, fuel-specific per-step equality *)
Theorem exec_block_eq_fuel:
  !n fuel ctx1 ctx2 bb1 bb2 s.
    n = LENGTH bb1.bb_instructions - s.vs_inst_idx /\
    LENGTH bb1.bb_instructions = LENGTH bb2.bb_instructions /\
    bb1.bb_label = bb2.bb_label /\
    (!idx. idx < LENGTH bb1.bb_instructions ==>
      is_terminator (EL idx bb1.bb_instructions).inst_opcode =
      is_terminator (EL idx bb2.bb_instructions).inst_opcode) /\
    (!idx s'.
      idx < LENGTH bb1.bb_instructions /\ s'.vs_inst_idx = idx ==>
      step_inst fuel ctx1 (EL idx bb1.bb_instructions) s' =
      step_inst fuel ctx2 (EL idx bb2.bb_instructions) s') ==>
    exec_block fuel ctx1 bb1 s = exec_block fuel ctx2 bb2 s
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (
    `s.vs_inst_idx >= LENGTH bb1.bb_instructions` by simp[] >>
    ONCE_REWRITE_TAC[exec_block_def] >>
    simp[get_instruction_def])
  >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  `s.vs_inst_idx < LENGTH bb1.bb_instructions` by simp[] >>
  simp[get_instruction_def] >>
  `step_inst fuel ctx1 (EL s.vs_inst_idx bb1.bb_instructions) s =
   step_inst fuel ctx2 (EL s.vs_inst_idx bb2.bb_instructions) s` by
    metis_tac[] >>
  simp[] >>
  Cases_on `step_inst fuel ctx2 (EL s.vs_inst_idx bb2.bb_instructions) s` >>
  simp[] >>
  `is_terminator (EL s.vs_inst_idx bb1.bb_instructions).inst_opcode =
   is_terminator (EL s.vs_inst_idx bb2.bb_instructions).inst_opcode` by
    metis_tac[] >>
  simp[] >>
  Cases_on `is_terminator (EL s.vs_inst_idx bb2.bb_instructions).inst_opcode` >>
  simp[]
QED

(* Same block, different ctx: per-step result_equiv => block result_equiv *)
Theorem exec_block_result_equiv_ctx:
  !n fuel ctx1 ctx2 bb s.
    n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    (!idx s'.
      idx < LENGTH bb.bb_instructions /\ s'.vs_inst_idx = idx ==>
      result_equiv {}
        (step_inst fuel ctx1 (EL idx bb.bb_instructions) s')
        (step_inst fuel ctx2 (EL idx bb.bb_instructions) s')) ==>
    result_equiv {}
      (exec_block fuel ctx1 bb s) (exec_block fuel ctx2 bb s)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (
    `s.vs_inst_idx >= LENGTH bb.bb_instructions` by simp[] >>
    ONCE_REWRITE_TAC[exec_block_def] >>
    simp[get_instruction_def, result_equiv_def])
  >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by simp[] >>
  simp[get_instruction_def] >>
  `result_equiv {}
    (step_inst fuel ctx1 (EL s.vs_inst_idx bb.bb_instructions) s)
    (step_inst fuel ctx2 (EL s.vs_inst_idx bb.bb_instructions) s)` by
    metis_tac[] >>
  Cases_on `step_inst fuel ctx1 (EL s.vs_inst_idx bb.bb_instructions) s` >>
  Cases_on `step_inst fuel ctx2 (EL s.vs_inst_idx bb.bb_instructions) s` >>
  gvs[result_equiv_def] >>
  (* Both OK: state_equiv {} => equal states *)
  imp_res_tac state_equiv_empty_eq >> gvs[] >>
  Cases_on `is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` >>
  simp[] >>
  Cases_on `v.vs_halted` >>
  simp[result_equiv_def, state_equiv_refl, execution_equiv_refl]
QED

(* ================================================================= *)
(*  Part 7: SCCP-specific step_inst equality                         *)
(* ================================================================= *)

(* For non-INVOKE: step_inst is ctx-independent AND sccp transform
   gives same result when operand vars are in FDOM *)
(* ================================================================= *)
(*  Part 8: SCCP transform structural properties                     *)
(* ================================================================= *)

(* Helper: the sccp-transformed function *)
Definition sccp_fn_def:
  sccp_fn f = case sccp_function f of NONE => f | SOME f' => f'
End

Theorem sccp_block_transform_label:
  !f bb. (analysis_block_transform sccp_bottom (sccp_df_analyze f)
    (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst])
    bb).bb_label = bb.bb_label
Proof
  simp[analysis_block_transform_def]
QED

Definition sccp_transform_block_def:
  sccp_transform_block f bb =
    analysis_block_transform sccp_bottom (sccp_df_analyze f)
      (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst]) bb
End

Theorem sccp_fn_blocks:
  !f. (sccp_fn f).fn_blocks =
      case sccp_function f of
        NONE => f.fn_blocks
      | SOME _ => MAP (sccp_transform_block f) f.fn_blocks
Proof
  rpt gen_tac >> Cases_on `sccp_function f` >> simp[sccp_fn_def] >>
  gvs[sccp_function_def, AllCaseEqs(), LET_THM,
      analysis_function_transform_def, function_map_transform_def,
      sccp_transform_block_def] >>
  irule MAP_CONG >> simp[sccp_transform_block_def]
QED

(* sccp_fn preserves fn_name *)
Theorem sccp_fn_fn_name:
  !f. (sccp_fn f).fn_name = f.fn_name
Proof
  rw[sccp_fn_def] >>
  Cases_on `sccp_function f` >> simp[] >>
  metis_tac[sccp_function_fn_name]
QED

(* sccp_fn preserves entry label *)
Theorem sccp_fn_entry_label:
  !f. fn_entry_label (sccp_fn f) = fn_entry_label f
Proof
  rw[sccp_fn_def] >>
  Cases_on `sccp_function f` >> simp[] >>
  gvs[sccp_function_def, AllCaseEqs(), LET_THM] >>
  simp[fn_entry_label_def, entry_block_def,
       analysis_function_transform_def,
       function_map_transform_def, NULL_MAP] >>
  Cases_on `f.fn_blocks` >> gvs[] >>
  simp[analysis_block_transform_def]
QED

(* sccp_fn preserves block non-emptiness *)
Theorem sccp_fn_blocks_nonempty:
  !f. ~NULL f.fn_blocks ==> ~NULL (sccp_fn f).fn_blocks
Proof
  rw[sccp_fn_blocks] >>
  Cases_on `sccp_function f` >> simp[NULL_MAP]
QED

(* setup_callee preserved under sccp_fn *)
Theorem setup_callee_sccp_fn:
  !f args s.
    ~NULL f.fn_blocks ==>
    setup_callee (sccp_fn f) args s = setup_callee f args s
Proof
  rw[sccp_fn_def] >>
  Cases_on `sccp_function f` >> simp[] >>
  gvs[setup_callee_def, sccp_function_def, AllCaseEqs(), LET_THM] >>
  simp[analysis_function_transform_def,
       function_map_transform_def, NULL_MAP] >>
  Cases_on `f.fn_blocks` >> gvs[] >>
  simp[analysis_block_transform_def]
QED

(* lookup_block NONE correspondence for sccp_fn *)
Theorem lookup_block_sccp_fn_none:
  !lbl f.
    lookup_block lbl f.fn_blocks = NONE ==>
    lookup_block lbl (sccp_fn f).fn_blocks = NONE
Proof
  rpt strip_tac >> simp[sccp_fn_blocks] >>
  Cases_on `sccp_function f` >> simp[] >>
  simp[lookup_block_map, sccp_transform_block_def, sccp_block_transform_label]
QED

(* lookup_block SOME correspondence for sccp_fn — gives exact transform *)
Theorem lookup_block_sccp_fn_some:
  !lbl f bb.
    lookup_block lbl f.fn_blocks = SOME bb ==>
    lookup_block lbl (sccp_fn f).fn_blocks =
      SOME (case sccp_function f of
              NONE => bb
            | SOME _ => sccp_transform_block f bb)
Proof
  rpt strip_tac >>
  simp[sccp_fn_blocks] >>
  Cases_on `sccp_function f` >> simp[] >>
  `!bb. (sccp_transform_block f bb).bb_label = bb.bb_label` by
    simp[sccp_transform_block_def, clear_nops_block_def,
         analysis_block_transform_def] >>
  simp[lookup_block_map]
QED

(* ================================================================= *)
(*  Part 9: Main fuel induction — full execution equality            *)
(* =================================================================  *)

(* FIND NONE on MAP when predicate preserved *)
Theorem FIND_NONE_MAP:
  !P f l.
    (!x. P (f x) = P x) ==>
    (FIND P (MAP f l) = NONE <=> FIND P l = NONE)
Proof
  gen_tac >> gen_tac >> Induct >> simp[FIND_thm]
QED

(* lookup_function NONE preserved by MAP sccp_fn *)
Theorem lookup_function_none_sccp_context:
  !name ctx.
    lookup_function name ctx.ctx_functions = NONE ==>
    lookup_function name (sccp_context ctx).ctx_functions = NONE
Proof
  simp[lookup_function_def, sccp_context_def, sccp_fn_def] >>
  rpt strip_tac >>
  qspecl_then [`\f. f.fn_name = name`,
    `\fn. case sccp_function fn of NONE => fn | SOME fn' => fn'`,
    `ctx.ctx_functions`] mp_tac FIND_NONE_MAP >>
  simp[sccp_ctx_fn]
QED

(* Step 1: INVOKE step_inst gives result_equiv for ctx change *)
Theorem step_inst_invoke_result_equiv:
  !fuel ctx inst s.
    inst.inst_opcode = INVOKE /\
    (!f callee_s.
      MEM f ctx.ctx_functions /\
      callee_s.vs_inst_idx = 0 /\
      FDOM callee_s.vs_vars = {} /\
      fn_entry_label f = SOME callee_s.vs_current_bb ==>
      result_equiv {}
        (run_blocks fuel ctx f callee_s)
        (run_blocks fuel (sccp_context ctx) (sccp_fn f) callee_s)) ==>
    result_equiv {}
      (step_inst fuel ctx inst s)
      (step_inst fuel (sccp_context ctx) inst s)
Proof
  rpt strip_tac >>
  ONCE_REWRITE_TAC[step_inst_def] >> simp[] >>
  Cases_on `decode_invoke inst` >> simp[result_equiv_def] >>
  rename1 `SOME cn_args` >> Cases_on `cn_args` >>
  rename1 `SOME (callee_name, arg_ops)` >>
  Cases_on `lookup_function callee_name ctx.ctx_functions`
  >- (
    imp_res_tac lookup_function_none_sccp_context >>
    simp[result_equiv_def])
  >>
  rename1 `_ = SOME f_callee` >>
  `lookup_function callee_name (sccp_context ctx).ctx_functions =
   SOME (sccp_fn f_callee)` by (
    simp[sccp_context_def, sccp_fn_def] >>
    metis_tac[lookup_function_sccp_context]) >>
  simp[] >>
  Cases_on `eval_operands arg_ops s` >> simp[result_equiv_def] >>
  rename1 `_ = SOME args` >>
  `MEM f_callee ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  Cases_on `NULL f_callee.fn_blocks`
  >- (
    (* NULL fn_blocks => setup_callee = NONE on both sides *)
    simp[setup_callee_def, result_equiv_def] >>
    `NULL (sccp_fn f_callee).fn_blocks` by (
      simp[sccp_fn_def] >> Cases_on `sccp_function f_callee` >> simp[] >>
      gvs[sccp_function_def, AllCaseEqs(), LET_THM,
          analysis_function_transform_def,
          function_map_transform_def, NULL_EQ]) >>
    simp[setup_callee_def, result_equiv_def])
  >>
  `setup_callee (sccp_fn f_callee) args s =
   setup_callee f_callee args s` by
    metis_tac[setup_callee_sccp_fn] >>
  simp[] >>
  Cases_on `setup_callee f_callee args s` >> simp[result_equiv_def] >>
  rename1 `_ = SOME callee_s` >>
  `callee_s.vs_inst_idx = 0 /\
   FDOM callee_s.vs_vars = {} /\
   fn_entry_label f_callee = SOME callee_s.vs_current_bb` by (
    qpat_x_assum `setup_callee _ _ _ = SOME _` mp_tac >>
    simp[setup_callee_def] >> strip_tac >> gvs[] >>
    simp[fn_entry_label_def, entry_block_def]) >>
  `result_equiv {}
    (run_blocks fuel ctx f_callee callee_s)
    (run_blocks fuel (sccp_context ctx) (sccp_fn f_callee) callee_s)` by
    metis_tac[] >>
  Cases_on `run_blocks fuel ctx f_callee callee_s` >>
  Cases_on `run_blocks fuel (sccp_context ctx) (sccp_fn f_callee) callee_s` >>
  gvs[result_equiv_def] >>
  TRY (imp_res_tac state_equiv_empty_eq >> gvs[] >>
       simp[result_equiv_def, state_equiv_refl, execution_equiv_refl] >>
       NO_TAC) >>
  (* IntRet case: execution_equiv {} => merge_callee_state equal *)
  `merge_callee_state s v = merge_callee_state s v'` by (
    irule stateFrameTheory.execution_frame_projection >>
    conj_tac
    >- simp[merge_callee_state_def, stateFrameTheory.execution_frame_def] >>
    fs[Excl "core_complete_mask_equality", execution_equiv_def]) >>
  gvs[] >>
  Cases_on `bind_outputs inst.inst_outputs i.iret_values
    (adopt_return_fmp i (merge_callee_state s v'))` >>
  simp[result_equiv_def, state_equiv_refl, execution_equiv_refl]
QED

(* Step 2: Block-level ctx change via exec_block_result_equiv_ctx *)
(* Non-INVOKE: step_inst_ctx_irrel gives equality => result_equiv
   INVOKE: step_inst_invoke_result_equiv gives result_equiv *)
Theorem exec_block_ctx_change:
  !fuel ctx bb s.
    (!f callee_s.
      MEM f ctx.ctx_functions /\
      callee_s.vs_inst_idx = 0 /\
      FDOM callee_s.vs_vars = {} /\
      fn_entry_label f = SOME callee_s.vs_current_bb ==>
      result_equiv {}
        (run_blocks fuel ctx f callee_s)
        (run_blocks fuel (sccp_context ctx) (sccp_fn f) callee_s)) ==>
    result_equiv {}
      (exec_block fuel ctx bb s) (exec_block fuel (sccp_context ctx) bb s)
Proof
  rpt strip_tac >>
  `!idx s'. idx < LENGTH bb.bb_instructions /\ s'.vs_inst_idx = idx ==>
    result_equiv {}
      (step_inst fuel ctx (EL idx bb.bb_instructions) s')
      (step_inst fuel (sccp_context ctx) (EL idx bb.bb_instructions) s')` by (
    rpt strip_tac >>
    Cases_on `(EL idx bb.bb_instructions).inst_opcode = INVOKE`
    >- (
      mp_tac (Q.SPECL [`fuel`, `ctx`,
        `EL idx bb.bb_instructions`, `s'`]
        step_inst_invoke_result_equiv) >>
      simp[])
    >- (
      `step_inst fuel ctx (EL idx bb.bb_instructions) s' =
       step_inst fuel (sccp_context ctx) (EL idx bb.bb_instructions) s'` by
        metis_tac[step_inst_ctx_irrel] >>
      simp[] >>
      Cases_on `step_inst fuel (sccp_context ctx) (EL idx bb.bb_instructions) s'` >>
      simp[result_equiv_def, state_equiv_refl, execution_equiv_refl])) >>
  mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - s.vs_inst_idx`,
    `fuel`, `ctx`, `sccp_context ctx`, `bb`, `s`]
    exec_block_result_equiv_ctx) >>
  simp[]
QED

(* ================================================================= *)
(*  Part 9b: Block-level exact equality for SCCP substitution        *)
(* ================================================================= *)

(* non_terminator_not_last: now in venomExecPropsTheory *)

Triviality sccp_event_operands[local]:
  !ops st s. cond_const_sound st s /\
    (!x. MEM (Var x) ops ==> x IN FDOM s.vs_vars) ==>
    eval_operands (MAP (const_subst_op st) ops) s = eval_operands ops s
Proof
  Induct >> simp[eval_operands_def] >> rpt strip_tac >>
  `eval_operand (const_subst_op st h) s = eval_operand h s` by
     (Cases_on `h` >> simp[const_subst_op_def, const_lookup_def] >>
      rpt CASE_TAC >> fs[cond_const_sound_def, eval_operand_def, lookup_var_def]) >>
  simp[]
QED

Triviality sccp_inst_events[local]:
  cond_const_sound st s /\
  (!x. MEM (Var x) i.inst_operands ==> x IN FDOM s.vs_vars) ==>
  gas_events_step fuel ctx owner (sccp_inst st i) s =
  gas_events_step fuel ctx owner i s
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (simp[sccp_inst_def, gas_events_step_def, decode_invoke_def] >>
      Cases_on `i.inst_operands` >> simp[] >>
      `eval_operands (MAP (const_subst_op st) t) s = eval_operands t s` by
        (irule sccp_event_operands >> fs[] >> metis_tac[]) >>
      Cases_on `h` >> simp[const_subst_op_def, const_lookup_def] >>
      rpt CASE_TAC >> simp[]) >>
  Cases_on `i.inst_opcode = GAS`
  >- simp[sccp_inst_def, gas_events_step_def] >>
  simp[sccp_inst_def, LET_THM] >> rpt CASE_TAC >>
  gvs[gas_events_step_def,mk_nop_inst_def]
QED

(* At a non-PHI instruction, SSA ensures that each variable read was defined
   by a strict dominator or an earlier instruction in this block. *)
Theorem sccp_exec_block_eq:
  !n fuel ctx f bb s.
    n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    strict_dom_vars_defined f s /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ((df_at sccp_bottom (sccp_df_analyze f) bb.bb_label s.vs_inst_idx).sl_executable ==>
      cond_const_sound
        (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label s.vs_inst_idx).sl_vals s) /\
    (!j v. j < s.vs_inst_idx /\ MEM v (EL j bb.bb_instructions).inst_outputs ==>
           v IN FDOM s.vs_vars) /\
    lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
    exec_block fuel ctx bb s = exec_block fuel ctx (sccp_transform_block f bb) s /\
    (!owner. gas_events_block fuel ctx owner bb s =
       gas_events_block fuel ctx owner (sccp_transform_block f bb) s)
Proof
  Induct >> rpt gen_tac >> strip_tac >- fs[] >>
  qabbrev_tac `idx = s.vs_inst_idx` >>
  qabbrev_tac `inst = EL idx bb.bb_instructions` >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx` >>
  qabbrev_tac `inst' = if lat.sl_executable then sccp_inst lat.sl_vals inst else inst` >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `inst_wf inst` by
    (simp[Abbr `inst`] >> fs[fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  `inst.inst_opcode <> PHI ==>
      (!x. MEM (Var x) inst.inst_operands ==> x IN FDOM s.vs_vars)` by (
    unabbrev_all_tac >>
    mp_tac (Q.SPECL [`f`, `bb`, `s.vs_inst_idx`, `s`] operand_vars_in_fdom) >>
    simp[] >> metis_tac[]) >>
  `step_inst fuel ctx inst' s = step_inst fuel ctx inst s` by (
    simp[Abbr `inst'`] >> IF_CASES_TAC >> simp[] >>
    Cases_on `inst.inst_opcode = PHI` >- simp[sccp_inst_phi_identity] >>
    irule sccp_inst_step_correct_cond >>
    `cond_const_sound lat.sl_vals s` by metis_tac[markerTheory.Abbrev_def] >>
    simp[]) >>
  `!owner. gas_events_step fuel ctx owner inst' s = gas_events_step fuel ctx owner inst s` by (
    simp[Abbr `inst'`] >> IF_CASES_TAC >> simp[] >>
    Cases_on `inst.inst_opcode = PHI` >- simp[sccp_inst_phi_identity] >>
    irule sccp_inst_events >> metis_tac[markerTheory.Abbrev_def]) >>
  `is_terminator inst'.inst_opcode = is_terminator inst.inst_opcode` by
    (simp[Abbr `inst'`] >> IF_CASES_TAC >> simp[sccp_inst_is_terminator]) >>
  `get_instruction bb idx = SOME inst /\
    get_instruction (sccp_transform_block f bb) idx = SOME inst'` by
    simp[Abbr `inst'`, Abbr `lat`, Abbr `inst`, get_instruction_def,
         sccp_transform_block_def, sccp_bt_el, sccp_bt_length] >>
  ONCE_REWRITE_TAC[exec_block_def,gas_events_block_def] >>
  `s.vs_inst_idx = idx` by simp[Abbr `idx`] >>
  simp[] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  `v.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `SUC idx < LENGTH bb.bb_instructions` by
    (irule non_terminator_not_last >> fs[Abbr `inst`]) >>
  `FDOM v.vs_vars = FDOM s.vs_vars UNION set inst.inst_outputs` by
    metis_tac[step_inst_fdom, step_inst_ok_imp_not_phi] >>
  `df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (SUC idx) =
    sccp_transfer_inst f inst lat` by
    (simp[Abbr `inst`, Abbr `lat`] >> irule sccp_intra_fwd >> simp[] >> metis_tac[]) >>
  `(sccp_transfer_inst f inst lat).sl_executable ==>
    cond_const_sound (sccp_transfer_inst f inst lat).sl_vals
      (v with vs_inst_idx := SUC idx)` by (
    mp_tac (Q.SPEC `f` sccp_transfer_sound_cond) >>
    simp[transfer_sound_wf_def] >>
    disch_then (qspecl_then [`fuel`, `ctx`, `lat`, `inst`, `s`, `v`] mp_tac) >>
    simp[cond_const_sound_def]) >>
  `strict_dom_vars_defined f (v with vs_inst_idx := SUC idx)` by
    (fs[strict_dom_vars_defined_def, pred_setTheory.IN_UNION] >> metis_tac[]) >>
  first_x_assum irule >> simp[] >>
  rpt strip_tac >> Cases_on `j = idx` >> gvs[markerTheory.Abbrev_def] >>
  `j < s.vs_inst_idx` by decide_tac >> metis_tac[]
QED

(* ================================================================= *)
(*  Part 10: Function-level result_equiv                             *)
(* ================================================================= *)

(* Entry state satisfies nophi_inv, strict_dom_vars_defined, fn_reachable *)
(* FDOM = {} needed for nophi_inv (vacuous universals over vs_vars).
   Always true for callees (setup_callee sets vs_vars := FEMPTY). *)
Theorem callee_entry_preconditions:
  !f s.
    wf_function f /\ wf_ssa f /\
    fn_entry_label f = SOME s.vs_current_bb /\
    FDOM s.vs_vars = {} /\
    s.vs_inst_idx = 0 ==>
    nophi_inv f s /\ strict_dom_vars_defined f s /\
    fn_reachable f s.vs_current_bb
Proof
  rpt gen_tac >> strip_tac >>
  `fn_reachable f s.vs_current_bb` by
    (simp[fn_reachable_def] >> qexists_tac `s.vs_current_bb` >> simp[]) >>
  rpt conj_tac
  >- (simp[nophi_inv_def] >>
      irule fn_reachable_in_dfs_pre >> simp[])
  >- (irule strict_dom_vars_defined_entry >> simp[])
  >- simp[]
QED

(* fn_reachable is preserved by stepping to a successor block *)

Triviality sccp_inst_phi_iff[local]:
  !st inst. (sccp_inst st inst).inst_opcode = PHI <=> inst.inst_opcode = PHI
Proof
  rw[sccp_inst_def, LET_THM, mk_nop_inst_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[mk_nop_inst_def]
QED

Theorem sccp_analysis_block_phi_prefix_length:
  !f bb.
    phi_prefix_length
      (analysis_block_transform sccp_bottom (sccp_df_analyze f)
        (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst]) bb).bb_instructions =
    phi_prefix_length bb.bb_instructions
Proof
  rpt strip_tac >> irule phi_prefix_length_eq_by_el_phi >>
  simp[sccp_bt_length] >> rpt strip_tac >>
  simp[sccp_bt_el] >> IF_CASES_TAC >> simp[sccp_inst_phi_iff]
QED

Theorem sccp_analysis_block_eval_phis:
  !s f bb.
    eval_phis s
      (analysis_block_transform sccp_bottom (sccp_df_analyze f)
        (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst]) bb).bb_instructions =
    eval_phis s bb.bb_instructions
Proof
  rpt strip_tac >> irule EQ_SYM >> irule eval_phis_same_phi_prefix >>
  simp[sccp_analysis_block_phi_prefix_length] >> rpt strip_tac >>
  `i < LENGTH bb.bb_instructions` by
    (`phi_prefix_length bb.bb_instructions <= LENGTH bb.bb_instructions` by
       metis_tac[phi_prefix_length_le] >> decide_tac) >>
  `((EL i bb.bb_instructions).inst_opcode = PHI)` by
    metis_tac[phi_prefix_length_el_phi] >>
  simp[sccp_bt_el, sccp_inst_phi_identity]
QED

Theorem strict_dom_vars_defined_eval_phis:
  !f s bb s_phi.
    strict_dom_vars_defined f s /\
    eval_phis s bb.bb_instructions = OK s_phi ==>
    strict_dom_vars_defined f s_phi
Proof
  rw[strict_dom_vars_defined_def] >>
  `s_phi.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `FDOM s.vs_vars SUBSET FDOM s_phi.vs_vars` by metis_tac[eval_phis_vars_grow] >>
  metis_tac[pred_setTheory.SUBSET_DEF]
QED

Theorem sccp_phi_prefix_df_eq:
  !idx f bb.
    wf_function f /\ MEM bb f.fn_blocks /\
    MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    lookup_block bb.bb_label f.fn_blocks = SOME bb /\
    idx <= phi_prefix_length bb.bb_instructions ==>
    df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx =
    df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `phi_prefix_length bb.bb_instructions <= LENGTH bb.bb_instructions` by
    simp[phi_prefix_length_le] >>
  `idx < LENGTH bb.bb_instructions` by decide_tac >>
  `idx < phi_prefix_length bb.bb_instructions` by decide_tac >>
  `(EL idx bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[phi_prefix_length_el_phi] >>
  `df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (SUC idx) =
    sccp_transfer_inst f (EL idx bb.bb_instructions)
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx)` by
    (irule sccp_intra_fwd >> simp[]) >>
  simp[sccp_transfer_phi_identity]
QED

Triviality sccp_phi_prefix_outputs_in_fdom[local]:
  !f bb s s_phi j v.
    eval_phis s bb.bb_instructions = OK s_phi /\
    j < phi_prefix_length bb.bb_instructions /\
    MEM v (EL j bb.bb_instructions).inst_outputs ==>
    v IN FDOM s_phi.vs_vars
Proof
  rpt strip_tac >>
  irule eval_phis_outputs_in_fdom_mem >>
  qexistsl_tac [`EL j bb.bb_instructions`, `bb.bb_instructions`, `s`] >>
  simp[] >>
  `MEM (EL j bb.bb_instructions)
     (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by (
    simp[MEM_EL] >> qexists_tac `j` >>
    simp[EL_TAKE, phi_prefix_length_le]) >>
  simp[]
QED

Theorem sccp_phi_prefix_outputs_in_fdom_post:
  !idx f bb s s_phi.
    eval_phis s bb.bb_instructions = OK s_phi /\
    idx <= phi_prefix_length bb.bb_instructions ==>
    !j v. j < (s_phi with vs_inst_idx := idx).vs_inst_idx /\
      MEM v (EL j bb.bb_instructions).inst_outputs ==>
      v IN FDOM (s_phi with vs_inst_idx := idx).vs_vars
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`f`, `bb`, `s`, `s_phi`, `j`, `v`]
    sccp_phi_prefix_outputs_in_fdom) >>
  gvs[]
QED

Theorem sccp_exec_block_eq_after_eval_phis:
  !fuel ctx f bb s s_phi.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    strict_dom_vars_defined f s /\
    eval_phis s bb.bb_instructions = OK s_phi /\
    cond_const_sound (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0).sl_vals s_phi /\
    lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
    exec_block fuel ctx bb
      (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
    exec_block fuel ctx
      (analysis_block_transform sccp_bottom (sccp_df_analyze f)
        (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst]) bb)
      (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
    (!owner. gas_events_block fuel ctx owner bb
      (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
      gas_events_block fuel ctx owner
        (analysis_block_transform sccp_bottom (sccp_df_analyze f)
          (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst]) bb)
        (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions))
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `idx = phi_prefix_length bb.bb_instructions` >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `idx < LENGTH bb.bb_instructions` by simp[Abbr `idx`, phi_prefix_length_lt_wf] >>
  `bb.bb_label = s_phi.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `strict_dom_vars_defined f (s_phi with vs_inst_idx := idx)` by (
    drule_all strict_dom_vars_defined_eval_phis >> simp[strict_dom_vars_defined_def]) >>
  `df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx =
    df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0` by
    (irule sccp_phi_prefix_df_eq >> simp[Abbr `idx`] >> metis_tac[]) >>
  `cond_const_sound (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx).sl_vals
     (s_phi with vs_inst_idx := idx)` by fs[cond_const_sound_def] >>
  ONCE_REWRITE_TAC[GSYM sccp_transform_block_def] >>
  irule sccp_exec_block_eq >> simp[] >>
  mp_tac (Q.SPECL [`idx`, `f`, `bb`, `s`, `s_phi`]
    sccp_phi_prefix_outputs_in_fdom_post) >>
  gvs[Abbr `idx`] >> metis_tac[]
QED

Triviality result_equiv_refl_local[local]:
  !vars r. result_equiv vars r r
Proof
  Cases_on `r` >> simp[result_equiv_def, state_equiv_refl, execution_equiv_refl]
QED

Triviality sccp_run_block_analysis_eq[local]:
  !fuel ctx f bb s.
    MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    strict_dom_vars_defined f s /\
    (!s_phi. eval_phis s bb.bb_instructions = OK s_phi ==>
      cond_const_sound
        (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0).sl_vals s_phi) /\
    lookup_block bb.bb_label f.fn_blocks = SOME bb ==>
    run_block fuel ctx bb s = run_block fuel ctx (sccp_transform_block f bb) s /\
    (!owner.
      (case eval_phis s bb.bb_instructions of
         OK p => gas_events_block fuel ctx owner bb
                   (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
       | _ => []) =
      (case eval_phis s (sccp_transform_block f bb).bb_instructions of
         OK p => gas_events_block fuel ctx owner (sccp_transform_block f bb)
                   (p with vs_inst_idx := phi_prefix_length
                      (sccp_transform_block f bb).bb_instructions)
       | _ => []))
Proof
  rpt gen_tac >> strip_tac >>
  simp[run_block_def, sccp_transform_block_def,
       sccp_analysis_block_phi_prefix_length, sccp_analysis_block_eval_phis] >>
  DISJ_CASES_TAC (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  gvs[] >> irule sccp_exec_block_eq_after_eval_phis >> metis_tac[]
QED

Triviality sccp_run_block_ctx_change[local]:
  !fuel ctx bb s.
    (!f' callee_s.
      MEM f' ctx.ctx_functions /\ callee_s.vs_inst_idx = 0 /\
      FDOM callee_s.vs_vars = EMPTY /\
      fn_entry_label f' = SOME callee_s.vs_current_bb ==>
      result_equiv {}
        (run_blocks fuel ctx f' callee_s)
        (run_blocks fuel (sccp_context ctx) (sccp_fn f') callee_s)) ==>
    result_equiv {}
      (run_block fuel ctx bb s)
      (run_block fuel (sccp_context ctx) bb s)
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[run_block_def] >>
  DISJ_CASES_TAC (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  gvs[result_equiv_def] >>
  irule exec_block_ctx_change >> simp[]
QED

Triviality sccp_run_block_result_equiv_some[local]:
  !fuel ctx f bb s.
    MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    s.vs_inst_idx = 0 /\ MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions /\
    strict_dom_vars_defined f s /\
    (!s_phi. eval_phis s bb.bb_instructions = OK s_phi ==>
      cond_const_sound
        (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0).sl_vals s_phi) /\
    sccp_function f <> NONE /\
    (!f' callee_s.
      MEM f' ctx.ctx_functions /\ callee_s.vs_inst_idx = 0 /\
      FDOM callee_s.vs_vars = EMPTY /\
      fn_entry_label f' = SOME callee_s.vs_current_bb ==>
      result_equiv {}
        (run_blocks fuel ctx f' callee_s)
        (run_blocks fuel (sccp_context ctx) (sccp_fn f') callee_s)) ==>
    result_equiv {}
      (run_block fuel ctx bb s)
      (run_block fuel (sccp_context ctx) (sccp_transform_block f bb) s)
Proof
  rpt strip_tac >>
  `lookup_block bb.bb_label f.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `result_equiv {} (run_block fuel ctx bb s)
    (run_block fuel ctx (sccp_transform_block f bb) s)` by (
    drule_all_then strip_assume_tac sccp_run_block_analysis_eq >>
    simp[result_equiv_refl_local]) >>
  `result_equiv {} (run_block fuel ctx (sccp_transform_block f bb) s)
    (run_block fuel (sccp_context ctx) (sccp_transform_block f bb) s)` by
    (irule sccp_run_block_ctx_change >> simp[]) >>
  metis_tac[result_equiv_trans]
QED

(* An abstract value must cover every defined concrete value. Labels denote
   addresses in the concrete state's label map. *)
Definition sccp_value_agrees_def:
  sccp_value_agrees CL_Top labels w = F /\
  sccp_value_agrees CL_Bottom labels w = T /\
  sccp_value_agrees (CL_Const c) labels w = (c = w) /\
  sccp_value_agrees (CL_Label lbl) labels w = (FLOOKUP labels lbl = SOME w)
End

Definition sccp_values_agree_def:
  sccp_values_agree vals s <=>
    !x w. FLOOKUP s.vs_vars x = SOME w ==>
      sccp_value_agrees (const_lookup vals x) s.vs_labels w
End

Triviality sccp_agree_meet[local]:
  !a b labels w.
    sccp_value_agrees a labels w \/ sccp_value_agrees b labels w ==>
    sccp_value_agrees (const_meet a b) labels w
Proof
  Cases >> Cases >> simp[const_meet_def, sccp_value_agrees_def] >>
  rw[] >> gvs[sccp_value_agrees_def]
QED

Theorem sccp_agree_cond_const:
  !vals s. sccp_values_agree vals s ==> cond_const_sound vals s
Proof
  rw[sccp_values_agree_def, cond_const_sound_def] >>
  Cases_on `FLOOKUP s.vs_vars x` >- fs[flookup_thm] >>
  res_tac >> gvs[const_lookup_def, sccp_value_agrees_def]
QED

Triviality sccp_agree_coverage[local]:
  !vals s. sccp_values_agree vals s ==>
    !x. x IN FDOM s.vs_vars ==> x IN FDOM vals /\ FLOOKUP vals x <> SOME CL_Top
Proof
  rw[sccp_values_agree_def] >>
  Cases_on `FLOOKUP s.vs_vars x` >- fs[flookup_thm] >>
  res_tac >> Cases_on `FLOOKUP vals x` >>
  gvs[const_lookup_def, sccp_value_agrees_def, flookup_thm] >>
  strip_tac >> fs[sccp_value_agrees_def]
QED

Theorem sccp_operand_agrees:
  !vals s op w.
    sccp_values_agree vals s /\ eval_operand op s = SOME w ==>
    sccp_value_agrees (const_eval_operand vals op) s.vs_labels w
Proof
  Cases_on `op` >> simp[eval_operand_def, lookup_var_def, const_eval_operand_def,
                        sccp_value_agrees_def, sccp_values_agree_def] >>
  metis_tac[]
QED

Triviality sccp_operand_agrees_label[local]:
  !vals s op lbl.
    sccp_values_agree vals s /\ const_eval_operand vals op = CL_Label lbl ==>
    eval_operand op s = NONE \/ eval_operand op s = FLOOKUP s.vs_labels lbl
Proof
  rpt strip_tac >> Cases_on `eval_operand op s` >> simp[] >>
  drule_all sccp_operand_agrees >> simp[sccp_value_agrees_def]
QED

Theorem sccp_transfer_label_output:
  !f inst lat x lbl.
    inst_wf inst /\ lat.sl_executable /\ MEM x inst.inst_outputs /\
    ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI /\
    FLOOKUP (sccp_transfer_inst f inst lat).sl_vals x = SOME (CL_Label lbl) ==>
    ?op. inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [x] /\
         inst.inst_operands = [op] /\ const_eval_operand lat.sl_vals op = CL_Label lbl
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (gvs[inst_wf_def, sccp_transfer_inst_def, LENGTH_EQ_NUM_compute,
          FLOOKUP_UPDATE] >> metis_tac[]) >>
  Cases_on `inst.inst_outputs` >- fs[] >>
  Cases_on `t`
  >- (Cases_on `is_sccp_foldable inst.inst_opcode` >>
      gvs[sccp_transfer_inst_def, FLOOKUP_UPDATE, const_try_fold_def, AllCaseEqs()]) >>
  `FLOOKUP (FOLDL (\m v. m |+ (v, CL_Bottom)) lat.sl_vals inst.inst_outputs) x =
     SOME CL_Bottom` by metis_tac[cj 1 foldl_fupdate_bottom] >>
  gvs[sccp_transfer_inst_def]
QED

Triviality sccp_transfer_labels_agree[local]:
  !f inst lat fuel ctx s v x lbl w.
    inst_wf inst /\ lat.sl_executable /\ sccp_values_agree lat.sl_vals s /\
    step_inst fuel ctx inst s = OK v /\
    FLOOKUP (sccp_transfer_inst f inst lat).sl_vals x = SOME (CL_Label lbl) /\
    FLOOKUP v.vs_vars x = SOME w ==>
    FLOOKUP v.vs_labels lbl = SOME w
Proof
  rpt strip_tac >>
  `v.vs_labels = s.vs_labels` by metis_tac[step_inst_preserves_labels_always] >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (fs[sccp_transfer_terminator_vals] >>
      `FLOOKUP v.vs_vars x = FLOOKUP s.vs_vars x` by
        metis_tac[step_terminator_preserves_vars, lookup_var_def] >>
      qpat_x_assum `sccp_values_agree _ _` (mp_tac o REWRITE_RULE [sccp_values_agree_def]) >>
      disch_then (qspecl_then [`x`, `w`] mp_tac) >>
      gvs[const_lookup_def, sccp_value_agrees_def]) >>
  reverse (Cases_on `MEM x inst.inst_outputs`)
  >- (imp_res_tac sccp_transfer_non_output_flookup >>
      `lookup_var x v = lookup_var x s` by metis_tac[step_preserves_non_output_vars] >>
      qpat_x_assum `sccp_values_agree _ _` (mp_tac o REWRITE_RULE [sccp_values_agree_def]) >>
      disch_then (qspecl_then [`x`, `w`] mp_tac) >>
      gvs[lookup_var_def, const_lookup_def, sccp_value_agrees_def]) >>
  `inst.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  drule_all sccp_transfer_label_output >> strip_tac >>
  drule_all step_assign_result >> strip_tac >>
  gvs[update_var_def, FLOOKUP_UPDATE] >>
  drule_all sccp_operand_agrees >> simp[sccp_value_agrees_def]
QED

Theorem sccp_transfer_values_agree:
  !f inst lat fuel ctx s v.
    inst_wf inst /\ lat.sl_executable /\ sccp_values_agree lat.sl_vals s /\
    step_inst fuel ctx inst s = OK v ==>
    sccp_values_agree (sccp_transfer_inst f inst lat).sl_vals v
Proof
  rpt strip_tac >>
  `cond_const_sound lat.sl_vals s` by metis_tac[sccp_agree_cond_const] >>
  `!x. x IN FDOM s.vs_vars ==> x IN FDOM lat.sl_vals /\
       FLOOKUP lat.sl_vals x <> SOME CL_Top` by metis_tac[sccp_agree_coverage] >>
  `cond_const_sound (sccp_transfer_inst f inst lat).sl_vals v` by (
    mp_tac (Q.SPEC `f` sccp_transfer_sound_cond) >> simp[transfer_sound_wf_def] >>
    disch_then (qspecl_then [`fuel`, `ctx`, `lat`, `inst`, `s`, `v`] mp_tac) >>
    simp[sccp_transfer_executable]) >>
  `!x. x IN FDOM v.vs_vars ==> x IN FDOM (sccp_transfer_inst f inst lat).sl_vals /\
       FLOOKUP (sccp_transfer_inst f inst lat).sl_vals x <> SOME CL_Top` by (
    mp_tac (Q.SPEC `f` sccp_transfer_sound_fdom) >> simp[transfer_sound_wf_def] >>
    disch_then (qspecl_then [`fuel`, `ctx`, `lat`, `inst`, `s`, `v`] mp_tac) >>
    simp[sccp_transfer_executable]) >>
  rw[sccp_values_agree_def] >>
  `x IN FDOM v.vs_vars` by metis_tac[flookup_thm] >>
  qabbrev_tac `vals = (sccp_transfer_inst f inst lat).sl_vals` >>
  `x IN FDOM vals /\ FLOOKUP vals x <> SOME CL_Top` by metis_tac[] >>
  Cases_on `FLOOKUP vals x` >- fs[flookup_thm] >>
  rename1 `FLOOKUP vals x = SOME cv` >>
  Cases_on `cv` >> gvs[const_lookup_def, sccp_value_agrees_def] >>
  qpat_x_assum `Abbrev (vals = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
  >- (qpat_x_assum `cond_const_sound (sccp_transfer_inst _ _ _).sl_vals _`
        (mp_tac o REWRITE_RULE [cond_const_sound_def]) >>
      disch_then (qspecl_then [`x`, `c`] mp_tac) >> simp[])
  >> drule_all sccp_transfer_labels_agree >> simp[]
QED

Triviality sccp_values_agree_index[simp,local]:
  sccp_values_agree vals (s with vs_inst_idx := idx) = sccp_values_agree vals s
Proof
  simp[sccp_values_agree_def]
QED

Theorem sccp_term_successor:
  !f lat inst fuel ctx s v.
    inst_wf inst /\ is_terminator inst.inst_opcode /\
    lat.sl_executable /\ sccp_values_agree lat.sl_vals s /\
    step_inst fuel ctx inst s = OK v ==>
    v.vs_current_bb IN FDOM (sccp_transfer_inst f inst lat).sl_targets
Proof
  rpt strip_tac >>
  `inst.inst_opcode <> INVOKE` by
    (strip_tac >> fs[is_terminator_def]) >>
  `step_inst_base inst s = OK v` by metis_tac[step_inst_non_invoke] >>
  `cond_const_sound lat.sl_vals s` by metis_tac[sccp_agree_cond_const] >>
  irule sccp_transfer_term_succ_in_targets >> simp[] >>
  qexists_tac `s` >> simp[] >> rpt strip_tac >>
  drule_all sccp_operand_agrees_label >>
  strip_tac >> simp[] >>
  qpat_x_assum `step_inst_base inst s = OK v` mp_tac >>
  simp[Once step_inst_base_def]
QED

Triviality sccp_block_exit_values_agree[local]:
  !n f bb fuel ctx s v.
    n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
    lookup_block bb.bb_label f.fn_blocks = SOME bb /\
    MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    s.vs_inst_idx <= LENGTH bb.bb_instructions /\
    (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label s.vs_inst_idx).sl_executable /\
    sccp_values_agree
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label s.vs_inst_idx).sl_vals s /\
    exec_block fuel ctx bb s = OK v ==>
    (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)).sl_executable /\
    sccp_values_agree
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)).sl_vals v /\
    v.vs_current_bb IN FDOM
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)).sl_targets
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (`s.vs_inst_idx = LENGTH bb.bb_instructions` by decide_tac >>
      qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
      simp[Once exec_block_def, get_instruction_def]) >>
  qabbrev_tac `idx = s.vs_inst_idx` >>
  `idx < LENGTH bb.bb_instructions` by decide_tac >>
  qabbrev_tac `inst = EL idx bb.bb_instructions` >>
  qabbrev_tac `lat = df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx` >>
  `inst_wf inst` by (fs[fn_inst_wf_def, Abbr `inst`] >> metis_tac[MEM_EL]) >>
  `df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (SUC idx) =
     sccp_transfer_inst f inst lat` by
    (simp[Abbr `inst`, Abbr `lat`] >> irule sccp_intra_fwd >> simp[]) >>
  `get_instruction bb idx = SOME inst` by simp[Abbr `inst`, get_instruction_def] >>
  qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
  `s.vs_inst_idx = idx` by simp[Abbr `idx`] >>
  simp[Once exec_block_def] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  rename1 `step_inst fuel ctx inst s = OK t` >>
  `sccp_values_agree (sccp_transfer_inst f inst lat).sl_vals t` by
    metis_tac[sccp_transfer_values_agree] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[]
  >- (Cases_on `t.vs_halted` >> simp[] >> strip_tac >>
      `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
      `idx = PRE (LENGTH bb.bb_instructions)` by (
        qpat_x_assum `bb_well_formed bb` (mp_tac o REWRITE_RULE [bb_well_formed_def]) >>
        strip_tac >> qpat_x_assum `!i. _ /\ is_terminator _ ==> _` (qspec_then `idx` mp_tac) >>
        simp[] >> metis_tac[markerTheory.Abbrev_def]) >>
      `LENGTH bb.bb_instructions = SUC idx` by decide_tac >>
      `v.vs_current_bb IN FDOM (sccp_transfer_inst f inst lat).sl_targets` by
        metis_tac[sccp_term_successor] >>
      metis_tac[sccp_transfer_executable]) >>
  strip_tac >>
  first_x_assum irule >> simp[] >>
  qexistsl_tac [`ctx`, `fuel`, `t with vs_inst_idx := SUC idx`] >>
  simp[sccp_transfer_executable] >> decide_tac
QED

Theorem sccp_phi_pairs_resolve:
  !pred ops.
    resolve_phi pred ops =
      OPTION_MAP SND (FIND (\(lbl, op). lbl = pred) (sccp_phi_pairs ops))
Proof
  recInduct resolve_phi_ind >>
  rw[resolve_phi_def, sccp_phi_pairs_def, FIND_thm]
QED

Triviality sccp_phi_value_agrees[local]:
  !s inst out w pred vals.
    eval_one_phi s inst = SOME (out,w) /\ s.vs_prev_bb = SOME pred /\
    sccp_values_agree vals s ==>
    ?cv. sccp_eval_phi_for_edge pred vals inst = SOME (out,cv) /\
         sccp_value_agrees cv s.vs_labels w
Proof
  rpt strip_tac >>
  fs[eval_one_phi_def, AllCaseEqs()] >>
  simp[sccp_eval_phi_for_edge_def] >>
  qpat_x_assum `resolve_phi _ _ = SOME _` mp_tac >>
  simp[sccp_phi_pairs_resolve] >> BasicProvers.EVERY_CASE_TAC >>
  gvs[] >> metis_tac[sccp_operand_agrees]
QED

Triviality sccp_eval_phis_agrees_at[local]:
  !insts s u pred src_vals lat x w.
    (!i j. i < j /\ j < LENGTH insts /\ (EL j insts).inst_opcode = PHI ==>
       (EL i insts).inst_opcode = PHI) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) /\
    eval_phis s insts = OK u /\ s.vs_prev_bb = SOME pred /\
    sccp_values_agree src_vals s /\
    (!v. FLOOKUP s.vs_vars x = SOME v ==>
         sccp_value_agrees (const_lookup lat.sl_vals x) s.vs_labels v) /\
    FLOOKUP u.vs_vars x = SOME w ==>
    sccp_value_agrees
      (const_lookup (sccp_eval_phis_for_edge pred src_vals insts lat).sl_vals x)
      s.vs_labels w
Proof
  Induct >- simp[eval_phis_def, sccp_eval_phis_for_edge_def] >>
  simp[eval_phis_def] >> rpt gen_tac >> strip_tac >>
  reverse (Cases_on `h.inst_opcode = PHI`)
  >- (`!inst. MEM inst insts /\ inst.inst_opcode = PHI ==> ~MEM x inst.inst_outputs` by (
        rpt strip_tac >>
        `?i. i < LENGTH insts /\ EL i insts = inst` by metis_tac[MEM_EL] >>
        qpat_x_assum `!i j. _ ==> _` (qspecl_then [`0`, `SUC i`] mp_tac) >>
        simp[]) >>
      qpat_x_assum `(if _ then _ else _) = OK _` mp_tac >>
      simp[sccp_eval_phis_cons, const_lookup_def, sccp_eval_phis_preserves_non_phi] >>
      strip_tac >> gvs[const_lookup_def] >> metis_tac[]) >>
  `?out v s'. eval_one_phi s h = SOME (out,v) /\ eval_phis s insts = OK s' /\
     u = update_var out v s'` by
    (fs[AllCaseEqs()] >> every_case_tac >> gvs[]) >>
  drule_all sccp_phi_value_agrees >> strip_tac >>
  simp[sccp_eval_phis_cons] >>
  Cases_on `x = out`
  >- (gvs[update_var_def, FLOOKUP_UPDATE] >>
      `MEM out h.inst_outputs` by metis_tac[eval_one_phi_output_mem] >>
      `!inst. MEM inst insts /\ inst.inst_opcode = PHI ==> ~MEM out inst.inst_outputs` by
        (fs[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
      simp[const_lookup_def, sccp_eval_phis_preserves_non_phi, FLOOKUP_UPDATE]) >>
  `!i j. i < j /\ j < LENGTH insts /\ (EL j insts).inst_opcode = PHI ==>
     (EL i insts).inst_opcode = PHI` by (
    rpt strip_tac >>
    qpat_x_assum `!i j. _ ==> _` (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
  qpat_x_assum `!s u pred vals lat x w. _ ==> _`
    (qspecl_then [`s`, `s'`, `pred`, `src_vals`,
      `lat with sl_vals := lat.sl_vals |+ (out,cv)`, `x`, `w`] mp_tac) >>
  gvs[update_var_def, FLOOKUP_UPDATE, const_lookup_def, ALL_DISTINCT_APPEND] >>
  metis_tac[]
QED

Definition sccp_lattice_agrees_def:
  sccp_lattice_agrees lat s <=> lat.sl_executable /\ sccp_values_agree lat.sl_vals s
End

Triviality sccp_join_agrees[local]:
  !a b s. sccp_lattice_agrees a s \/ sccp_lattice_agrees b s ==>
    sccp_lattice_agrees (sccp_join a b) s
Proof
  simp[sccp_lattice_agrees_def, sccp_values_agree_def, const_lookup_sccp_join] >>
  rpt gen_tac >> strip_tac >> simp[sccp_join_def] >> rpt strip_tac >>
  irule sccp_agree_meet >> metis_tac[]
QED

Triviality sccp_fold_join_agrees[local]:
  !edges acc s.
    (sccp_lattice_agrees acc s \/ ?e. MEM e edges /\ sccp_lattice_agrees e s) ==>
    sccp_lattice_agrees (FOLDL sccp_join acc edges) s
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[sccp_join_agrees]
QED

Theorem sccp_joined_agrees:
  !f st src dst s.
    MEM src (cfg_preds_of (cfg_analyze f) dst) /\
    sccp_lattice_agrees
      (sccp_edge_transfer f src dst (df_boundary sccp_bottom st src)) s ==>
    sccp_lattice_agrees (sccp_joined f st dst) s
Proof
  rpt strip_tac >>
  qabbrev_tac `edges = MAP (\p. sccp_edge_transfer f p dst (df_boundary sccp_bottom st p))
    (cfg_preds_of (cfg_analyze f) dst)` >>
  `?e. MEM e edges /\ sccp_lattice_agrees e s` by (
    qexists_tac `sccp_edge_transfer f src dst (df_boundary sccp_bottom st src)` >>
    simp[Abbr `edges`, MEM_MAP] >> metis_tac[]) >>
  `sccp_lattice_agrees (FOLDL sccp_join sccp_bottom edges) s` by
    metis_tac[sccp_fold_join_agrees] >>
  ONCE_REWRITE_TAC[sccp_joined_def] >> simp[LET_THM] >>
  `edges = MAP (\p. sccp_edge_transfer f p dst (df_boundary sccp_bottom st p))
    (cfg_preds_of (cfg_analyze f) dst)` by simp[Abbr `edges`] >>
  pop_assum (fn th => REWRITE_TAC[GSYM th]) >>
  Cases_on `edges` >> fs[] >>
  Cases_on `fn_entry_label f` >> simp[] >> IF_CASES_TAC >> simp[] >>
  irule sccp_join_agrees >> simp[]
QED

Theorem sccp_edge_phis_executable:
  !insts pred vals lat.
    (sccp_eval_phis_for_edge pred vals insts lat).sl_executable = lat.sl_executable
Proof
  Induct >- simp[sccp_eval_phis_for_edge_def] >>
  simp[sccp_eval_phis_cons] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> every_case_tac >> simp[]
QED

Theorem sccp_selected_edge_agrees:
  !f bb src lat s u.
    wf_ssa f /\ MEM bb f.fn_blocks /\ bb_well_formed bb /\
    lookup_block bb.bb_label f.fn_blocks = SOME bb /\
    bb.bb_label IN FDOM lat.sl_targets /\ s.vs_prev_bb = SOME src /\
    sccp_lattice_agrees lat s /\ eval_phis s bb.bb_instructions = OK u ==>
    sccp_lattice_agrees (sccp_edge_transfer f src bb.bb_label lat) u
Proof
  rpt strip_tac >>
  `FLOOKUP lat.sl_targets bb.bb_label <> NONE` by simp[flookup_thm] >>
  `u.vs_labels = s.vs_labels` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (mp_tac o AP_TERM ``\u:venom_state. u.vs_labels``) >> simp[]) >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))` by
    metis_tac[wf_ssa_def, ssa_form_block_outputs_distinct] >>
  fs[sccp_lattice_agrees_def] >>
  simp[sccp_edge_transfer_def, sccp_lattice_agrees_def, sccp_edge_phis_executable,
       sccp_values_agree_def] >>
  rpt strip_tac >>
  mp_tac (Q.SPECL [`bb.bb_instructions`, `s`, `u`, `src`, `lat.sl_vals`,
    `lat with sl_targets := FEMPTY`, `x`, `w`] sccp_eval_phis_agrees_at) >>
  fs[bb_well_formed_def, sccp_values_agree_def] >> metis_tac[]
QED

Theorem sccp_boundary_exit_agrees:
  !f bb s.
    wf_function f /\ lookup_block bb.bb_label f.fn_blocks = SOME bb /\
    MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    sccp_lattice_agrees
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)) s /\
    s.vs_current_bb IN FDOM
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)).sl_targets ==>
    sccp_lattice_agrees (df_boundary sccp_bottom (sccp_df_analyze f) bb.bb_label) s /\
    s.vs_current_bb IN FDOM
      (df_boundary sccp_bottom (sccp_df_analyze f) bb.bb_label).sl_targets
Proof
  rpt strip_tac >>
  qabbrev_tac `boundary = df_boundary sccp_bottom (sccp_df_analyze f) bb.bb_label` >>
  qabbrev_tac `exit = df_at sccp_bottom (sccp_df_analyze f) bb.bb_label
      (LENGTH bb.bb_instructions)` >>
  `sccp_join boundary exit = boundary` by
    (unabbrev_all_tac >> metis_tac[sccp_boundary_fixpoint]) >>
  ALL_TAC >- metis_tac[sccp_join_agrees] >>
  `FDOM (sccp_join boundary exit).sl_targets = FDOM boundary.sl_targets` by simp[] >>
  fs[sccp_join_def] >> metis_tac[pred_setTheory.IN_UNION]
QED

Definition sccp_state_agrees_def:
  sccp_state_agrees f s <=>
    MEM s.vs_current_bb (cfg_analyze f).cfg_dfs_pre /\
    !bb u. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
      eval_phis s bb.bb_instructions = OK u ==>
      sccp_lattice_agrees (df_at sccp_bottom (sccp_df_analyze f) s.vs_current_bb 0) u
End

Theorem sccp_state_agrees_entry:
  !f s.
    wf_function f /\ fn_inst_wf f /\ fn_entry_label f = SOME s.vs_current_bb /\
    FDOM s.vs_vars = {} ==> sccp_state_agrees f s
Proof
  rw[sccp_state_agrees_def]
  >- metis_tac[entry_label_in_dfs_pre] >>
  `MEM s.vs_current_bb (cfg_analyze f).cfg_dfs_pre` by metis_tac[entry_label_in_dfs_pre] >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  `df_at sccp_bottom (sccp_df_analyze f) s.vs_current_bb 0 =
     sccp_joined f (sccp_df_analyze f) s.vs_current_bb` by
    (irule sccp_inter_fwd >> metis_tac[]) >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[lookup_block_MEM]) >>
  `u = s` by (
    Cases_on `bb.bb_instructions` >> gvs[eval_phis_def] >>
    Cases_on `h.inst_opcode = PHI` >> gvs[AllCaseEqs(), eval_one_phi_def, inst_wf_def] >>
    drule_all resolve_phi_well_formed >> strip_tac >>
    gvs[eval_operand_def, lookup_var_def, flookup_thm]) >>
  simp[sccp_lattice_agrees_def, sccp_joined_def, sccp_join_def, sccp_values_agree_def,
       flookup_thm]
QED

Theorem sccp_state_agrees_step:
  !f ctx s t bb fuel.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    run_block fuel ctx bb s = OK t /\ sccp_state_agrees f s ==>
    sccp_state_agrees f t
Proof
  rpt strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `EVERY inst_wf bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[fn_inst_wf_def]) >>
  `bb.bb_instructions <> [] /\
    (!i. i < LENGTH bb.bb_instructions - 1 ==>
        ~is_terminator (EL i bb.bb_instructions).inst_opcode)` by (
    fs[bb_well_formed_def] >> rpt strip_tac >>
    `i = PRE (LENGTH bb.bb_instructions)` by (first_x_assum irule >> simp[]) >>
    decide_tac) >>
  `MEM t.vs_current_bb (bb_succs bb)` by metis_tac[run_block_current_bb_in_succs] >>
  `t.vs_prev_bb = SOME s.vs_current_bb` by metis_tac[run_block_ok_prev_bb_exact] >>
  `MEM t.vs_current_bb (cfg_succs_of (cfg_analyze f) s.vs_current_bb)` by
    metis_tac[cfgAnalysisPropsTheory.bb_succs_in_cfg_succs, wf_function_def] >>
  `MEM s.vs_current_bb (cfg_preds_of (cfg_analyze f) t.vs_current_bb)` by
    metis_tac[cfgAnalysisPropsTheory.cfg_edge_symmetry_uncond] >>
  fs[sccp_state_agrees_def] >>
  `MEM t.vs_current_bb (cfg_analyze f).cfg_dfs_pre` by
    (imp_res_tac cfgHelpersTheory.cfg_dfs_pre_succs_closed >> fs[EVERY_MEM]) >>
  qabbrev_tac `idx = phi_prefix_length bb.bb_instructions` >>
  `idx < LENGTH bb.bb_instructions` by simp[Abbr `idx`, phi_prefix_length_lt_wf] >>
  `?u. eval_phis s bb.bb_instructions = OK u /\
      exec_block fuel ctx bb (u with vs_inst_idx := idx) = OK t` by
    (qpat_x_assum `run_block _ _ _ _ = OK _` mp_tac >>
     qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
     simp[Once run_block_def, Abbr `idx`]) >>
  `sccp_lattice_agrees (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0) u` by
    metis_tac[] >>
  `df_at sccp_bottom (sccp_df_analyze f) bb.bb_label idx =
    df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0` by
    (irule sccp_phi_prefix_df_eq >> simp[Abbr `idx`] >> metis_tac[]) >>
  `sccp_lattice_agrees
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)) t /\
    t.vs_current_bb IN FDOM
      (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label (LENGTH bb.bb_instructions)).sl_targets` by (
    mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - idx`, `f`, `bb`, `fuel`, `ctx`,
      `u with vs_inst_idx := idx`, `t`] sccp_block_exit_values_agree) >>
    gvs[sccp_lattice_agrees_def]) >>
  mp_tac (Q.SPECL [`f`, `bb`, `t`] sccp_boundary_exit_agrees) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> simp[] >>
  rpt strip_tac >> rename1 `lookup_block t.vs_current_bb f.fn_blocks = SOME next_bb` >>
  `next_bb.bb_label = t.vs_current_bb` by metis_tac[lookup_block_label] >>
  `MEM next_bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed next_bb` by metis_tac[wf_function_bb_well_formed] >>
  `df_at sccp_bottom (sccp_df_analyze f) t.vs_current_bb 0 =
     sccp_joined f (sccp_df_analyze f) t.vs_current_bb` by
    (irule sccp_inter_fwd >> metis_tac[]) >>
  simp[] >> irule sccp_joined_agrees >>
  qexists_tac `s.vs_current_bb` >> simp[] >>
  mp_tac (Q.SPECL [`f`, `next_bb`, `s.vs_current_bb`,
    `df_boundary sccp_bottom (sccp_df_analyze f) bb.bb_label`, `t`, `u'`]
    sccp_selected_edge_agrees) >> gvs[]
QED

Theorem sccp_state_agrees_trace:
  !f ctx entry s.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    fn_entry_label f = SOME entry.vs_current_bb /\ FDOM entry.vs_vars = {} /\
    RTC (\a b. ?bb steps.
      lookup_block a.vs_current_bb f.fn_blocks = SOME bb /\
      run_block steps ctx bb a = OK b /\ ~b.vs_halted) entry s ==>
    sccp_state_agrees f s
Proof
  rpt strip_tac >>
  irule relationTheory.RTC_ALT_RIGHT_INDUCT >>
  qexistsl_tac [`\a b. ?bb steps.
    lookup_block a.vs_current_bb f.fn_blocks = SOME bb /\
    run_block steps ctx bb a = OK b /\ ~b.vs_halted`, `entry`] >>
  simp[] >> conj_tac
  >- metis_tac[sccp_state_agrees_entry]
  >> rpt strip_tac >> irule sccp_state_agrees_step >> metis_tac[]
QED

Triviality run_block_fdom_mono_local[local]:
  !fuel ctx bb s s'.
    run_block fuel ctx bb s = OK s' /\
    bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions ==>
    FDOM s.vs_vars SUBSET FDOM s'.vs_vars
Proof
  rpt strip_tac >>
  qpat_x_assum `run_block _ _ _ _ = OK _` mp_tac >>
  ONCE_REWRITE_TAC[run_block_def] >>
  DISJ_CASES_TAC (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  gvs[] >> rename1 `eval_phis s bb.bb_instructions = OK s_phi` >> strip_tac >>
  `FDOM s.vs_vars SUBSET FDOM s_phi.vs_vars` by
    metis_tac[eval_phis_vars_grow] >>
  `FDOM (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_vars
     SUBSET FDOM s'.vs_vars` by
    metis_tac[exec_block_fdom_mono] >>
  gvs[pred_setTheory.SUBSET_DEF]
QED

Triviality run_block_outputs_in_fdom_local[local]:
  !fuel ctx bb s s' idx v.
    run_block fuel ctx bb s = OK s' /\
    bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions /\
    idx < LENGTH bb.bb_instructions /\
    ~is_terminator (EL idx bb.bb_instructions).inst_opcode /\
    MEM v (EL idx bb.bb_instructions).inst_outputs ==>
    v IN FDOM s'.vs_vars
Proof
  rpt strip_tac >>
  qpat_x_assum `run_block _ _ _ _ = OK _` mp_tac >>
  ONCE_REWRITE_TAC[run_block_def] >>
  DISJ_CASES_TAC (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  gvs[] >> rename1 `eval_phis s bb.bb_instructions = OK s_phi` >> strip_tac >>
  Cases_on `idx < phi_prefix_length bb.bb_instructions`
  >- (
    `v IN FDOM s_phi.vs_vars` by
      metis_tac[sccp_phi_prefix_outputs_in_fdom] >>
    `FDOM (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_vars
       SUBSET FDOM s'.vs_vars` by
      metis_tac[exec_block_fdom_mono] >>
    gvs[pred_setTheory.SUBSET_DEF])
  >- (
    `phi_prefix_length bb.bb_instructions <= idx` by simp[] >>
    mp_tac (Q.SPECL [`bb`, `idx`, `v`,
      `LENGTH bb.bb_instructions - phi_prefix_length bb.bb_instructions`,
      `fuel`, `ctx`,
      `s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`, `s'`]
      exec_block_output_in_fdom_aux) >>
    simp[])
QED

Theorem strict_dom_vars_defined_preserved_run_block:
  !f bb s s' fuel ctx.
    wf_function f /\ ssa_form f /\
    MEM bb f.fn_blocks /\
    bb.bb_label = s.vs_current_bb /\
    run_block fuel ctx bb s = OK s' /\
    s.vs_inst_idx = 0 /\
    ~s'.vs_halted /\
    strict_dom_vars_defined f s /\
    fn_reachable f s.vs_current_bb /\
    bb_well_formed bb /\
    EVERY inst_wf bb.bb_instructions ==>
    strict_dom_vars_defined f s'
Proof
  rw[strict_dom_vars_defined_def] >> rpt strip_tac >>
  Cases_on `d_bb.bb_label = s.vs_current_bb`
  >- (
    `d_bb.bb_label = bb.bb_label` by simp[] >>
    `d_bb = bb` by metis_tac[same_label_same_block] >>
    gvs[] >>
    `?idx. idx < LENGTH bb.bb_instructions /\
           EL idx bb.bb_instructions = d_inst` by
      metis_tac[MEM_EL] >>
    `~is_terminator d_inst.inst_opcode` by (
      spose_not_then assume_tac >>
      `d_inst.inst_outputs = []` by
        metis_tac[terminator_no_outputs, EVERY_MEM] >>
      fs[]) >>
    irule run_block_outputs_in_fdom_local >>
    qexistsl_tac [`bb`, `ctx`, `fuel`, `idx`, `s`] >> simp[])
  >- (
    `MEM s'.vs_current_bb (bb_succs bb)` by (
      mp_tac (Q.SPECL [`fuel`, `ctx`, `bb`, `s`, `s'`]
        run_block_current_bb_in_succs) >>
      simp[] >> disch_then irule >>
      fs[bb_well_formed_def] >>
      rpt strip_tac >> spose_not_then assume_tac >>
      res_tac >> fs[]) >>
    `fn_cfg_edge f s.vs_current_bb s'.vs_current_bb` by
      (simp[fn_cfg_edge_def] >> metis_tac[]) >>
    `fn_dominates f d_bb.bb_label s.vs_current_bb` by
      metis_tac[fn_dominates_predecessor] >>
    `v IN FDOM s.vs_vars` by metis_tac[] >>
    `FDOM s.vs_vars SUBSET FDOM s'.vs_vars` by
      metis_tac[run_block_fdom_mono_local] >>
    metis_tac[pred_setTheory.SUBSET_DEF])
QED

(* Main theorem: result_equiv {} at every fuel, unconditionally.
   Key improvement: no Error∨ escape, enabling direct pass_correct. *)
Triviality sccp_block_successor[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
  MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  strict_dom_vars_defined f s /\ s.vs_inst_idx = 0 /\
  fn_reachable f s.vs_current_bb /\ run_block fuel ctx bb s = OK s' /\
  ~s'.vs_halted ==>
  s'.vs_inst_idx = 0 /\ strict_dom_vars_defined f s' /\
  fn_reachable f s'.vs_current_bb
Proof
  strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def] >> simp[EVERY_MEM] >> metis_tac[]) >>
  `s'.vs_inst_idx = 0` by metis_tac[run_block_OK_inst_idx_0] >>
  `strict_dom_vars_defined f s'` by (
    mp_tac (Q.SPECL [`f`, `bb`, `s`, `s'`, `fuel`, `ctx`]
      strict_dom_vars_defined_preserved_run_block) >>
    (impl_tac >- fs[wf_ssa_def]) >> simp[]) >>
  `MEM s'.vs_current_bb (bb_succs bb)` by (
    mp_tac (Q.SPECL [`fuel`, `ctx`, `bb`, `s`, `s'`]
      run_block_current_bb_in_succs) >>
    simp[] >> disch_then irule >>
    fs[bb_well_formed_def] >>
    rpt strip_tac >>
    `i = PRE (LENGTH bb.bb_instructions)` by
      (qpat_x_assum `!i. _ /\ is_terminator _ ==> _` irule >> simp[]) >>
    decide_tac) >>
  `fn_reachable f s'.vs_current_bb` by (
    irule fn_reachable_step >> qexists_tac `s.vs_current_bb` >> simp[] >>
    simp[fn_cfg_edge_def] >> qexists_tac `bb` >> simp[]) >>
  simp[]
QED

Theorem sccp_run_blocks_equiv:
  !fuel ctx.
    venom_wf ctx /\
    (!f. MEM f ctx.ctx_functions ==> wf_ssa f) ==>
    !f s.
      MEM f ctx.ctx_functions /\
      s.vs_inst_idx = 0 /\
      strict_dom_vars_defined f s /\
      fn_reachable f s.vs_current_bb /\
      (?entry_s.
        fn_entry_label f = SOME entry_s.vs_current_bb /\
        entry_s.vs_inst_idx = 0 /\ FDOM entry_s.vs_vars = {} /\
        RTC (\a b. ?bb steps.
          lookup_block a.vs_current_bb f.fn_blocks = SOME bb /\
          run_block steps ctx bb a = OK b /\ ~b.vs_halted) entry_s s) ==>
      result_equiv {}
        (run_blocks fuel ctx f s)
        (run_blocks fuel (sccp_context ctx) (sccp_fn f) s)
Proof
  Induct >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (
    (* Base: fuel = 0 — both return Error "out of fuel" *)
    simp[run_blocks_def, result_equiv_def])
  >>
  (* Inductive step *)
  ONCE_REWRITE_TAC[run_blocks_unfold] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (
    (* NONE — both return Error "block not found" *)
    `lookup_block s.vs_current_bb (sccp_fn f).fn_blocks = NONE` by
      metis_tac[lookup_block_sccp_fn_none] >>
    simp[result_equiv_def])
  >>
  rename1 `_ = SOME bb` >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  `wf_function f` by fs[venom_wf_def] >>
  `wf_ssa f` by metis_tac[] >>
  `fn_inst_wf f` by fs[venom_wf_def] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `EVERY inst_wf bb.bb_instructions` by (
    fs[fn_inst_wf_def] >> simp[EVERY_MEM] >> metis_tac[]) >>
  (* Get the exact transformed block *)
  `lookup_block s.vs_current_bb (sccp_fn f).fn_blocks =
   SOME (case sccp_function f of NONE => bb
         | SOME _ => sccp_transform_block f bb)` by
    metis_tac[lookup_block_sccp_fn_some] >>
  simp[] >>
  qabbrev_tac `bt_bb = case sccp_function f of NONE => bb
    | SOME _ => sccp_transform_block f bb` >>
  (* Block in dfs_pre *)
  `MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre` by
    metis_tac[fn_reachable_in_dfs_pre] >>
  `!f' s'. MEM f' ctx.ctx_functions /\ s'.vs_inst_idx = 0 /\
    strict_dom_vars_defined f' s' /\ fn_reachable f' s'.vs_current_bb /\
    (?entry_s. fn_entry_label f' = SOME entry_s.vs_current_bb /\
      entry_s.vs_inst_idx = 0 /\ FDOM entry_s.vs_vars = {} /\
      RTC (\a b. ?bb steps. lookup_block a.vs_current_bb f'.fn_blocks = SOME bb /\
        run_block steps ctx bb a = OK b /\ ~b.vs_halted) entry_s s') ==>
    result_equiv {} (run_blocks fuel ctx f' s')
      (run_blocks fuel (sccp_context ctx) (sccp_fn f') s')` by (
    rpt strip_tac >>
    first_x_assum (qspec_then `ctx` mp_tac) >> simp[] >>
    disch_then (qspecl_then [`f'`, `s'`] mp_tac) >> simp[] >> metis_tac[]) >>
  (* Callee result_equiv — needed by exec_block_ctx_change *)
  `!f' callee_s. MEM f' ctx.ctx_functions /\
    callee_s.vs_inst_idx = 0 /\ FDOM callee_s.vs_vars = EMPTY /\
    fn_entry_label f' = SOME callee_s.vs_current_bb ==>
    result_equiv {} (run_blocks fuel ctx f' callee_s)
      (run_blocks fuel (sccp_context ctx) (sccp_fn f') callee_s)` by (
    rpt strip_tac >>
    `wf_function f'` by fs[venom_wf_def] >>
    `wf_ssa f'` by metis_tac[] >>
    `strict_dom_vars_defined f' callee_s /\ fn_reachable f' callee_s.vs_current_bb` by
      metis_tac[callee_entry_preconditions] >>
    qpat_assum `!f' s'. MEM f' ctx.ctx_functions /\ _ ==> _`
      (qspecl_then [`f'`, `callee_s`] irule) >>
    rpt conj_tac >> simp[relationTheory.RTC_REFL] >>
    qexists_tac `callee_s` >> simp[relationTheory.RTC_REFL]) >>
  `sccp_state_agrees f s` by
    (irule sccp_state_agrees_trace >> metis_tac[]) >>
  `!s_phi. eval_phis s bb.bb_instructions = OK s_phi ==>
    cond_const_sound (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0).sl_vals s_phi` by (
    fs[sccp_state_agrees_def, sccp_lattice_agrees_def] >>
    metis_tac[sccp_agree_cond_const]) >>
  (* Establish result_equiv for the run_block wrapper. *)
  `result_equiv {} (run_block fuel ctx bb s)
    (run_block fuel (sccp_context ctx) bt_bb s)` by (
    Cases_on `sccp_function f`
    >- (
      `bt_bb = bb` by simp[Abbr `bt_bb`] >>
      simp[] >> irule sccp_run_block_ctx_change >>
      first_x_assum ACCEPT_TAC)
    >- (
      `bt_bb = sccp_transform_block f bb` by simp[Abbr `bt_bb`] >>
      simp[] >> irule sccp_run_block_result_equiv_some >> simp[] >>
      first_x_assum ACCEPT_TAC)) >>
  (* Case split on original block result. *)
  Cases_on `run_block fuel ctx bb s` >>
  Cases_on `run_block fuel (sccp_context ctx) bt_bb s` >>
  fs[result_equiv_def]
  >- (
    (* OK / OK — state_equiv {} implies equality, then recurse. *)
    imp_res_tac state_equiv_empty_eq >> BasicProvers.VAR_EQ_TAC >>
    rename1 `run_block fuel ctx bb s = OK s'` >>
    Cases_on `s'.vs_halted` >> simp[]
    >- simp[result_equiv_def, execution_equiv_refl]
    >>
    drule_all_then strip_assume_tac sccp_block_successor >>
    qpat_assum `!f' s'. MEM f' ctx.ctx_functions /\ s'.vs_inst_idx = 0 /\
      strict_dom_vars_defined f' s' /\ _ ==> _`
      (qspecl_then [`f`, `s'`] irule) >> simp[] >>
    qexists_tac `entry_s` >> simp[] >>
    irule (cj 2 relationTheory.RTC_RULES_RIGHT1) >> simp[] >>
    qexists_tac `s` >> simp[] >>
    metis_tac[])
  >> simp[result_equiv_def, execution_equiv_refl]
QED

Theorem sccp_run_blocks_equiv_same_context:
  !fuel ctx f entry s.
    wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
    fn_entry_label f = SOME entry.vs_current_bb /\ FDOM entry.vs_vars = {} /\
    s.vs_inst_idx = 0 /\ strict_dom_vars_defined f s /\
    fn_reachable f s.vs_current_bb /\
    RTC (\a b. ?bb steps.
      lookup_block a.vs_current_bb f.fn_blocks = SOME bb /\
      run_block steps ctx bb a = OK b /\ ~b.vs_halted) entry s ==>
    result_equiv {}
      (run_blocks fuel ctx f s) (run_blocks fuel ctx (sccp_fn f) s)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- simp[run_blocks_def, result_equiv_def] >>
  ONCE_REWRITE_TAC[run_blocks_unfold] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (`lookup_block s.vs_current_bb (sccp_fn f).fn_blocks = NONE` by
        metis_tac[lookup_block_sccp_fn_none] >>
      simp[result_equiv_def]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def] >> simp[EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `bt_bb = case sccp_function f of NONE => bb
    | SOME _ => sccp_transform_block f bb` >>
  `lookup_block s.vs_current_bb (sccp_fn f).fn_blocks = SOME bt_bb` by
    simp[Abbr `bt_bb`, lookup_block_sccp_fn_some] >>
  simp[] >>
  `sccp_state_agrees f s` by metis_tac[sccp_state_agrees_trace] >>
  `MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre /\
    !s_phi. eval_phis s bb.bb_instructions = OK s_phi ==>
      cond_const_sound
        (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0).sl_vals s_phi` by
    (fs[sccp_state_agrees_def, sccp_lattice_agrees_def] >>
     metis_tac[sccp_agree_cond_const]) >>
  `result_equiv {} (run_block fuel ctx bb s) (run_block fuel ctx bt_bb s)` by
    (Cases_on `sccp_function f` >>
     simp[Abbr `bt_bb`, result_equiv_refl_local] >>
     mp_tac (Q.SPECL [`fuel`,`ctx`,`f`,`bb`,`s`] sccp_run_block_analysis_eq) >>
     impl_tac >- fs[] >> strip_tac >> simp[result_equiv_refl_local]) >>
  Cases_on `run_block fuel ctx bb s` >>
  Cases_on `run_block fuel ctx bt_bb s` >>
  fs[result_equiv_def]
  >- (
    imp_res_tac state_equiv_empty_eq >> BasicProvers.VAR_EQ_TAC >>
    rename1 `run_block fuel ctx bb s = OK next` >>
    Cases_on `next.vs_halted` >> simp[result_equiv_def, execution_equiv_refl] >>
    `next.vs_inst_idx = 0` by metis_tac[run_block_OK_inst_idx_0] >>
    `strict_dom_vars_defined f next` by
      (mp_tac (Q.SPECL [`f`, `bb`, `s`, `next`, `fuel`, `ctx`]
         strict_dom_vars_defined_preserved_run_block) >>
       (impl_tac >- fs[wf_ssa_def]) >> simp[]) >>
    `MEM next.vs_current_bb (bb_succs bb)` by (
      mp_tac (Q.SPECL [`fuel`, `ctx`, `bb`, `s`, `next`]
        run_block_current_bb_in_succs) >>
      simp[] >> disch_then irule >>
      fs[bb_well_formed_def] >>
      rpt strip_tac >>
      `i = PRE (LENGTH bb.bb_instructions)` by
        (qpat_x_assum `!i. _ /\ is_terminator _ ==> _` irule >> simp[]) >>
      decide_tac) >>
    `fn_reachable f next.vs_current_bb` by
      (irule fn_reachable_step >> qexists_tac `s.vs_current_bb` >> simp[] >>
       simp[fn_cfg_edge_def] >> qexists_tac `bb` >> simp[]) >>
    first_x_assum (qspecl_then [`ctx`, `f`, `entry`, `next`] mp_tac) >> simp[] >>
    disch_then irule >>
    irule (cj 2 relationTheory.RTC_RULES_RIGHT1) >> simp[] >>
    qexists_tac `s` >> simp[] >>
    metis_tac[])
  >> simp[result_equiv_def, execution_equiv_refl]
QED

Theorem sccp_function_events:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
  sccp_function f = SOME g /\ s.vs_inst_idx = 0 /\
  FDOM s.vs_vars = {} /\ fn_entry_label f = SOME s.vs_current_bb ==>
  gas_events_blocks fuel ctx g s = gas_events_blocks fuel ctx f s
Proof
  strip_tac >>
  `sccp_fn f = g` by simp[sccp_fn_def] >>
  mp_tac (Q.INST [`R` |-> `\u v. u = v /\ u.vs_inst_idx = 0 /\
      strict_dom_vars_defined f u /\ fn_reachable f u.vs_current_bb /\
      (?entry. fn_entry_label f = SOME entry.vs_current_bb /\
       FDOM entry.vs_vars = {} /\
       RTC (\a b. ?bb steps. lookup_block a.vs_current_bb f.fn_blocks = SOME bb /\
           run_block steps ctx bb a = OK b /\ ~b.vs_halted) entry u)`,
      `f'` |-> `g`, `X` |-> `ctx`, `X'` |-> `ctx`]
      gas_events_blocks_block_lockstep) >>
  simp_tac bool_ss [] >> impl_tac >-
    (conj_tac >- metis_tac[sccp_function_fn_name] >>
     rpt gen_tac >> strip_tac >> gvs[] >>
     rename1 `strict_dom_vars_defined f v` >>
     Cases_on `lookup_block v.vs_current_bb f.fn_blocks`
     >- metis_tac[lookup_block_sccp_fn_none] >>
     rename1 `_ = SOME bb` >>
     `lookup_block v.vs_current_bb (sccp_fn f).fn_blocks = SOME (sccp_transform_block f bb)`
       by (drule lookup_block_sccp_fn_some >> simp[]) >>
     `MEM bb f.fn_blocks /\ bb.bb_label = v.vs_current_bb`
       by metis_tac[lookup_block_MEM,lookup_block_label] >>
     `MEM bb.bb_label (cfg_analyze f).cfg_dfs_pre`
       by metis_tac[fn_reachable_in_dfs_pre] >>
     `sccp_state_agrees f v` by metis_tac[sccp_state_agrees_trace] >>
     `!p. eval_phis v bb.bb_instructions = OK p ==>
       cond_const_sound (df_at sccp_bottom (sccp_df_analyze f) bb.bb_label 0).sl_vals p`
       by (fs[sccp_state_agrees_def,sccp_lattice_agrees_def] >>
           metis_tac[sccp_agree_cond_const]) >>
     mp_tac (Q.SPECL [`n`,`ctx`,`f`,`bb`,`v`] sccp_run_block_analysis_eq) >>
     impl_tac >- fs[] >> strip_tac >>
     simp[] >>
     Cases_on `run_block n ctx (sccp_transform_block f bb) v` >> simp[] >>
     rpt strip_tac >>
     `run_block n ctx bb v = OK v'` by metis_tac[] >>
     drule_all_then strip_assume_tac sccp_block_successor >> simp[] >>
     qexists_tac `entry` >> simp[] >> irule (cj 2 relationTheory.RTC_RULES_RIGHT1) >>
     simp[] >> qexists_tac `v` >> simp[] >> metis_tac[]) >>
  disch_then (qspecl_then [`fuel`,`s`] mp_tac) >>
  simp[] >> impl_tac >-
    (rpt conj_tac >- metis_tac[callee_entry_preconditions]
     >- metis_tac[callee_entry_preconditions] >>
     qexists_tac `s` >> simp[relationTheory.RTC_REFL]) >>
  simp[]
QED

Theorem entry_block_sccp_fn_none:
  !fn. entry_block fn = NONE ==> entry_block (sccp_fn fn) = NONE
Proof
  rpt strip_tac >>
  `fn_entry_label (sccp_fn fn) = NONE` by
    simp[sccp_fn_entry_label, fn_entry_label_def] >>
  Cases_on `entry_block (sccp_fn fn)` >> gvs[fn_entry_label_def]
QED

(* Helper: entry_block SOME propagates through sccp_fn with same label *)
Theorem entry_block_sccp_fn_some:
  !fn entry_bb.
    entry_block fn = SOME entry_bb ==>
    ?entry_bb'. entry_block (sccp_fn fn) = SOME entry_bb' /\
                entry_bb'.bb_label = entry_bb.bb_label
Proof
  rpt strip_tac >>
  `~NULL fn.fn_blocks` by gvs[entry_block_def] >>
  `~NULL (sccp_fn fn).fn_blocks` by metis_tac[sccp_fn_blocks_nonempty] >>
  qexists_tac `HD (sccp_fn fn).fn_blocks` >>
  simp[entry_block_def, listTheory.NULL_EQ] >>
  `fn_entry_label (sccp_fn fn) = fn_entry_label fn` by
    simp[sccp_fn_entry_label] >>
  gvs[fn_entry_label_def, entry_block_def, listTheory.NULL_EQ]
QED

(* ================================================================= *)
(*  Context-level pass_correct                                       *)
(* ================================================================= *)

Theorem sccp_pass_correct_fn:
  !ctx entry.
    venom_wf ctx /\
    (!f. MEM f ctx.ctx_functions ==> wf_ssa f) /\
    lookup_function entry ctx.ctx_functions <> NONE ==>
    let ctx' = sccp_context ctx in
    ?f f'.
      lookup_function entry ctx.ctx_functions = SOME f /\
      lookup_function entry ctx'.ctx_functions = SOME f' /\
      !s. s.vs_inst_idx = 0 /\ fn_entry_label f = SOME s.vs_current_bb /\
          FDOM s.vs_vars = {} ==>
          pass_correct (state_equiv {}) (execution_equiv {}) (execution_equiv {})
            (\fuel. run_blocks fuel ctx f s)
            (\fuel. run_blocks fuel ctx' f' s)
Proof
  rpt gen_tac >> strip_tac >>
  simp[LET_THM] >>
  Cases_on `lookup_function entry ctx.ctx_functions` >> fs[] >>
  rename1 `lookup_function entry ctx.ctx_functions = SOME f` >>
  qexists_tac `sccp_fn f` >>
  conj_tac >- (
    simp[sccp_context_def, sccp_fn_def] >>
    metis_tac[lookup_function_sccp_context]) >>
  rpt strip_tac >>
  `MEM f ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function f /\ fn_inst_wf f` by fs[venom_wf_def] >>
  `wf_ssa f` by metis_tac[] >>
  irule lift_result_implies_pass_correct >>
  simp[] >> rpt conj_tac
  >- (
    rpt strip_tac >>
    `!e. run_blocks fuel ctx f s <> Error e` by
      (Cases_on `run_blocks fuel ctx f s` >> fs[terminates_def]) >>
    `!e. run_blocks fuel' ctx f s <> Error e` by
      (Cases_on `run_blocks fuel' ctx f s` >> fs[terminates_def]) >>
    Cases_on `fuel <= fuel'`
    >- metis_tac[fuel_mono]
    >- (`fuel' <= fuel` by simp[] >> metis_tac[fuel_mono]))
  >- (
    rpt strip_tac >>
    `!e. run_blocks fuel (sccp_context ctx) (sccp_fn f) s <> Error e` by
      (Cases_on `run_blocks fuel (sccp_context ctx) (sccp_fn f) s` >>
       fs[terminates_def]) >>
    `!e. run_blocks fuel' (sccp_context ctx) (sccp_fn f) s <> Error e` by
      (Cases_on `run_blocks fuel' (sccp_context ctx) (sccp_fn f) s` >>
       fs[terminates_def]) >>
    Cases_on `fuel <= fuel'`
    >- metis_tac[fuel_mono]
    >- (`fuel' <= fuel` by simp[] >> metis_tac[fuel_mono]))
  >- (
    gen_tac >>
    mp_tac (Q.SPECL [`fuel`, `ctx`] sccp_run_blocks_equiv) >>
    simp[] >> disch_then (qspecl_then [`f`, `s`] mp_tac) >>
    simp[] >>
    (impl_tac >- (
      rpt conj_tac
      >- metis_tac[callee_entry_preconditions]
      >- metis_tac[callee_entry_preconditions]
      >> qexists_tac `s` >> simp[relationTheory.RTC_REFL])) >>
    simp[result_equiv_is_lift_result])
QED

(* ================================================================= *)
(*  Top-level: ctx_pass_correct for SCCP                             *)
(* ================================================================= *)

Theorem sccp_pass_correct:
  !ctx s.
    venom_wf ctx /\
    (!f. MEM f ctx.ctx_functions ==> wf_ssa f) /\
    FDOM s.vs_vars = {} ==>
    ctx_pass_correct sccp_context (state_equiv {}) (execution_equiv {}) ctx s
Proof
  rpt strip_tac >>
  simp[ctx_pass_correct_def, run_context_def, run_function_def, fn_entry_label_def] >>
  `(sccp_context ctx).ctx_entry = ctx.ctx_entry` by simp[sccp_context_def] >>
  simp[] >>
  (Cases_on `ctx.ctx_entry` >- simp[pass_correct_def, terminates_def]) >>
  simp[] >> rename1 `ctx.ctx_entry = SOME entry_name` >>
  (Cases_on `lookup_function entry_name ctx.ctx_functions` >- (
    `lookup_function entry_name (sccp_context ctx).ctx_functions = NONE` by
      metis_tac[lookup_function_none_sccp_context] >>
    simp[pass_correct_def, terminates_def])) >>
  simp[] >> rename1 `_ = SOME fn` >>
  `lookup_function entry_name (sccp_context ctx).ctx_functions =
   SOME (sccp_fn fn)` by
    (simp[sccp_context_def, sccp_fn_def] >>
     irule lookup_function_sccp_context >> simp[]) >>
  simp[] >>
  (Cases_on `entry_block fn` >- (
    imp_res_tac entry_block_sccp_fn_none >>
    simp[pass_correct_def, terminates_def])) >>
  simp[] >> rename1 `entry_block fn = SOME entry_bb` >>
  imp_res_tac entry_block_sccp_fn_some >>
  gvs[] >>
  mp_tac (Q.SPECL [`ctx`, `entry_name`] sccp_pass_correct_fn) >>
  simp[LET_THM] >> strip_tac >> gvs[] >>
  first_x_assum irule >>
  gvs[fn_entry_label_def, entry_block_def, listTheory.NULL_EQ]
QED
