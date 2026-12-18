(*
 * Assign Elimination — Correctness Statement
 *
 * Copy propagation preserves semantics: replacing Var x with Var y
 * where x := assign y gives the same value because copy_sound ensures
 * lookup_var x s = lookup_var y s at every use site.
 *
 * Variables that are outputs of NOP'd ASSIGNs are excluded from
 * equivalence (assign_elim_eliminated_vars). These variables are dead
 * after copy propagation substitutes all their uses with the source.
 *
 * The error disjunct covers the edge case where a forwardable ASSIGN's
 * Var source is undefined at runtime. In SSA programs with proper
 * dominance, this is unreachable, but we don't have a formal dominance
 * predicate so it appears as a disjunct.
 *
 * Preconditions:
 *   wf_function fn — well-formed function (unique labels, entry, bb_well_formed)
 *   fn_inst_wf fn — all instructions structurally well-formed
 *   s.vs_inst_idx = 0 — standard execution entry point
 *   fn_entry_label fn = SOME s.vs_current_bb — execution starts at entry
 *   non-terminator interior — no non-last instruction is a terminator
 *   operand_cond — no instruction in the substituted function reads
 *     an eliminated variable (holds in SSA form)
 *)

Theory assignElimCorrectness
Ancestors
  assignElimProofs passSharedProps passSimulationProps
  assignElimDefs passSharedDefs venomWf venomInst venomState
  passSimulationDefs analysisSimDefs
  assignElimConvergence dfAnalyzeProofs
  assignElimSound venomInstProps analysisSimProps analysisSimProofsBase stateEquiv stateEquivProps execEquivParamDefs execEquivParamProps venomExecSemantics venomExecProofs dfAnalyzeDefs cfgHelpers worklistDefs cfgAnalysisProps finite_map list pred_set arithmetic analysisSimProofsSound cfgCorrectnessProof
Libs
  indexedListsTheory

Theorem assign_elim_function_correct:
  !fuel ctx fn s.
    let elim = assign_elim_eliminated_vars fn in
    let result = copy_prop_analyze fn in
    let fn_subst = analysis_function_transform NONE result
                     (\v inst. [assign_subst_inst v inst]) fn in
    wf_function fn /\
    fn_inst_wf fn /\
    s.vs_inst_idx = 0 /\
    fn_entry_label fn = SOME s.vs_current_bb /\
    (!bb. MEM bb fn.fn_blocks ==>
      !i. i < LENGTH bb.bb_instructions - 1 ==>
        ~is_terminator (EL i bb.bb_instructions).inst_opcode) /\
    (!bb inst x.
       MEM bb fn_subst.fn_blocks /\ MEM inst bb.bb_instructions /\
       MEM (Var x) inst.inst_operands ==> x NOTIN elim)
    ==>
    (?e. run_blocks fuel ctx fn s = Error e) \/
    lift_result (state_equiv elim) (execution_equiv elim) (execution_equiv elim)
      (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx (assign_elim_function fn) s)
Proof
  rpt GEN_TAC >> simp_tac std_ss [LET_THM] >> rpt strip_tac >>
  (* Phase 1: fn → fn_subst gives state_equiv {} (or fn errors) *)
  mp_tac (SIMP_RULE std_ss [LET_THM]
    (ISPECL [``fuel:num``, ``ctx:venom_context``,
             ``fn:ir_function``, ``s:venom_state``]
     assign_subst_function_eq)) >>
  impl_tac >- (fs[wf_function_def]) >>
  strip_tac >- (
    simp[]
  ) >>
  mp_tac (SIMP_RULE std_ss [LET_THM]
    (ISPECL [``fuel:num``, ``ctx:venom_context``,
             ``fn:ir_function``, ``s:venom_state``]
     assign_nop_dead_writes_correct)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >- (
    Cases_on `run_blocks fuel ctx fn s` >>
    fs[lift_result_def]
  ) >>
  DISJ2_TAC >>
  (* Phase 3: clear_nops gives result_equiv {} *)
  qabbrev_tac `fn_elim = analysis_function_transform NONE
     (copy_prop_analyze fn)
     (\v inst. [assign_elim_inst (phi_used_vars fn) v inst]) fn` >>
  `assign_elim_function fn = clear_nops_function fn_elim` by
    simp[assign_elim_function_def, Abbr `fn_elim`] >>
  `!bb. MEM bb fn_elim.fn_blocks ==> bb_well_formed bb` by
    (simp[Abbr `fn_elim`] >> metis_tac[assign_elim_analysis_blocks_wf]) >>
  `result_equiv {}
     (run_blocks fuel ctx fn_elim s)
     (run_blocks fuel ctx (assign_elim_function fn) s)` by (
    qpat_x_assum `assign_elim_function fn = clear_nops_function fn_elim`
      (fn th => REWRITE_TAC [th]) >>
    irule clear_nops_function_correct_blocks_wf >> simp[]) >>
  fs[result_equiv_is_lift_result] >>
  `lift_result (state_equiv (assign_elim_eliminated_vars fn))
     (execution_equiv (assign_elim_eliminated_vars fn))
                  (execution_equiv (assign_elim_eliminated_vars fn))
     (run_blocks fuel ctx fn s)
     (run_blocks fuel ctx
        (analysis_function_transform NONE (copy_prop_analyze fn)
           (\v inst. [assign_subst_inst v inst]) fn) s)` by (
    irule passSimulationPropsTheory.lift_result_weaken >>
    qexistsl_tac [`state_equiv {}`, `execution_equiv {}`] >>
    simp[] >> rpt strip_tac >>
    metis_tac[state_equiv_subset, execution_equiv_subset, EMPTY_SUBSET]
  ) >>
  `lift_result (state_equiv (assign_elim_eliminated_vars fn))
     (execution_equiv (assign_elim_eliminated_vars fn))
                  (execution_equiv (assign_elim_eliminated_vars fn))
     (run_blocks fuel ctx fn s)
     (run_blocks fuel ctx fn_elim s)` by (
    irule lift_result_trans >>
    conj_tac >- (rpt strip_tac >> metis_tac[state_equiv_trans]) >>
    conj_tac >- (rpt strip_tac >> metis_tac[execution_equiv_trans]) >>
    qexists_tac `run_blocks fuel ctx
      (analysis_function_transform NONE (copy_prop_analyze fn)
         (\v inst. [assign_subst_inst v inst]) fn) s` >>
    simp[]) >>
  irule lift_result_trans >>
  conj_tac >- (rpt strip_tac >> metis_tac[state_equiv_trans]) >>
  conj_tac >- (rpt strip_tac >> metis_tac[execution_equiv_trans]) >>
  qexists_tac `run_blocks fuel ctx fn_elim s` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule passSimulationPropsTheory.lift_result_weaken >>
  qexistsl_tac [`state_equiv {}`, `execution_equiv {}`] >>
  simp[] >> rpt strip_tac >>
  metis_tac[state_equiv_subset, execution_equiv_subset, EMPTY_SUBSET]
QED

(* ===== Per-instruction structural properties ===== *)

Triviality aei_preserves_id[local]:
  !pv v inst. (assign_elim_inst pv v inst).inst_id = inst.inst_id
Proof
  rw[assign_elim_inst_def, LET_THM, mk_nop_inst_def]
QED

Triviality aei_outputs[local]:
  !pv v inst. (assign_elim_inst pv v inst).inst_outputs = inst.inst_outputs \/
              (assign_elim_inst pv v inst).inst_outputs = []
Proof
  rpt strip_tac >>
  simp[assign_elim_inst_def, LET_THM] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[] >>
  Cases_on `is_forwardable_assign pv inst` >> simp[mk_nop_inst_def]
QED

Triviality aei_terminator_and_phi[local]:
  !pv v inst.
    (is_terminator (assign_elim_inst pv v inst).inst_opcode =
     is_terminator inst.inst_opcode) /\
    ((assign_elim_inst pv v inst).inst_opcode = PHI <=> inst.inst_opcode = PHI)
Proof
  rpt gen_tac >>
  Cases_on `inst.inst_opcode = PHI` >> simp[assign_elim_inst_def, LET_THM] >>
  Cases_on `is_forwardable_assign pv inst` >> simp[mk_nop_inst_def] >>
  `inst.inst_opcode = ASSIGN` by fs[is_forwardable_assign_def] >>
  simp[is_terminator_def]
QED

(* Copy propagation may forward a label as a data operand. In a terminator,
   get_successors would count that label as a new control-flow target. *)
Definition assign_elim_terminator_label_safe_def:
  assign_elim_terminator_label_safe fn <=>
    !bb idx v l.
      MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
      is_terminator (EL idx bb.bb_instructions).inst_opcode /\
      MEM (Var v) (EL idx bb.bb_instructions).inst_operands ==>
      FLOOKUP (unwrap_copies (df_at NONE (copy_prop_analyze fn)
        bb.bb_label idx)) v <> SOME (Label l)
End

Definition assign_elim_input_label_safe_def:
  assign_elim_input_label_safe fn <=>
    ?vars.
      (!inst v. MEM inst (fn_insts fn) /\ is_terminator inst.inst_opcode /\
                MEM (Var v) inst.inst_operands ==> v IN vars) /\
      (!inst dst src. MEM inst (fn_insts fn) /\
           is_forwardable_assign (phi_used_vars fn) inst /\
           inst.inst_outputs = [dst] /\ inst.inst_operands = [src] /\
           dst IN vars ==>
         case src of Var v => v IN vars | Lit _ => T | Label _ => F)
End

(* ===== Obligations ===== *)

Triviality subst_op_map_preserves_get_label[local]:
  !copies op.
    (!k l. op = Var k ==> FLOOKUP copies k <> SOME (Label l)) ==>
    get_label (subst_op_map copies op) = get_label op
Proof
  rpt strip_tac >>
  Cases_on `op` >> simp[subst_op_map_def, get_label_def] >>
  Cases_on `FLOOKUP copies s` >> simp[get_label_def] >>
  rename1 `FLOOKUP copies s = SOME value` >> Cases_on `value` >> gvs[get_label_def]
QED

Triviality map_get_label_subst[local]:
  !copies ops.
    (!k l. MEM (Var k) ops ==> FLOOKUP copies k <> SOME (Label l)) ==>
    MAP get_label (MAP (subst_op_map copies) ops) = MAP get_label ops
Proof
  gen_tac >> Induct >> simp[] >> rpt strip_tac >>
  metis_tac[subst_op_map_preserves_get_label]
QED

Triviality aei_get_successors[local]:
  !pv v inst.
    (!k l. is_terminator inst.inst_opcode /\ MEM (Var k) inst.inst_operands ==>
           FLOOKUP (unwrap_copies v) k <> SOME (Label l)) ==>
    get_successors (assign_elim_inst pv v inst) = get_successors inst
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >-
    simp[assign_elim_inst_def, LET_THM] >>
  Cases_on `is_forwardable_assign pv inst` >- (
    `inst.inst_opcode = ASSIGN` by fs[is_forwardable_assign_def] >>
    simp[assign_elim_inst_def, LET_THM, mk_nop_inst_def,
         get_successors_def, is_terminator_def]) >>
  simp[assign_elim_inst_def, LET_THM, get_successors_def] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  `MAP get_label (MAP (subst_op_map (unwrap_copies v)) inst.inst_operands) =
   MAP get_label inst.inst_operands` by
    (irule map_get_label_subst >> simp[]) >>
  simp[]
QED

Triviality ae_bb_succs[local]:
  !fn bb. assign_elim_terminator_label_safe fn /\ MEM bb fn.fn_blocks /\
          bb_well_formed bb ==>
    bb_succs (bb with bb_instructions :=
      MAPi (\idx inst. assign_elim_inst (phi_used_vars fn)
        (df_at NONE (copy_prop_analyze fn) bb.bb_label idx) inst)
        bb.bb_instructions) = bb_succs bb
Proof
  rpt strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  simp[bb_succs_def] >>
  `LAST (MAPi (\idx inst. assign_elim_inst (phi_used_vars fn)
    (df_at NONE (copy_prop_analyze fn) bb.bb_label idx) inst) (h::t)) =
   assign_elim_inst (phi_used_vars fn)
    (df_at NONE (copy_prop_analyze fn) bb.bb_label (LENGTH t))
    (LAST (h::t))` by simp[last_mapi] >>
  gvs[] >>
  AP_TERM_TAC >>
  irule aei_get_successors >>
  rpt strip_tac >>
  qpat_x_assum `assign_elim_terminator_label_safe fn` mp_tac >>
  simp[assign_elim_terminator_label_safe_def] >>
  qexistsl [`bb`, `LENGTH t`, `k`, `l`] >>
  fs[listTheory.LAST_EL]
QED

Theorem assign_elim_preserves_wf_function:
  ∀fn. wf_function fn ∧ fn_inst_wf fn ∧ assign_elim_terminator_label_safe fn ⇒
       wf_function (assign_elim_function fn)
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC[assign_elim_function_def, LET_DEF] >> BETA_TAC >>
  irule clear_nops_function_preserves_wf >>
  PURE_ONCE_REWRITE_TAC[aft_singleton_eq_fmt_mapi] >>
  qmatch_goalsub_abbrev_tac `function_map_transform bt fn` >>
  `fn_inst_ids_distinct (function_map_transform bt fn)` by
    (qunabbrev_tac `bt` >> fs[wf_function_def] >>
     ho_match_mp_tac mapi_transform_fn_inst_ids_bb >> simp[aei_preserves_id]) >>
  `function_map_transform (\bb. if MEM bb fn.fn_blocks then bt bb else bb) fn =
   function_map_transform bt fn` by
    simp[passTransformTheory.function_map_transform_def,
         venomInstTheory.ir_function_component_equality, MAP_EQ_f] >>
  qpat_assum `function_map_transform _ fn = function_map_transform bt fn`
    (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  irule fmt_preserves_wf_function >> simp[] >>
  rpt conj_tac
  >- (gen_tac >> Cases_on `MEM bb fn.fn_blocks` >> simp[Abbr `bt`])
  >- (rpt strip_tac >> Cases_on `MEM bb fn.fn_blocks` >> simp[Abbr `bt`] >>
      ho_match_mp_tac mapi_transform_bb_well_formed >>
      simp[aei_terminator_and_phi])
  >> rpt strip_tac >> Cases_on `MEM bb fn.fn_blocks` >>
  simp[Abbr `bt`, ae_bb_succs]
QED

Theorem assign_elim_preserves_ssa_form:
  ∀fn. wf_function fn ∧ fn_inst_wf fn ∧ ssa_form fn ⇒ ssa_form (assign_elim_function fn)
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC[assign_elim_function_def, LET_DEF] >> BETA_TAC >>
  irule clear_nops_function_preserves_ssa >>
  PURE_ONCE_REWRITE_TAC[aft_singleton_eq_fmt_mapi] >>
  ho_match_mp_tac (SIMP_RULE std_ss [AND_IMP_INTRO]
    (SIMP_RULE std_ss [GSYM AND_IMP_INTRO] fmt_preserves_ssa_form_general)) >>
  rpt strip_tac
  >- (gvs[indexedListsTheory.MEM_MAPi] >>
      rename1 `idx < LENGTH bb.bb_instructions` >>
      qexists_tac `EL idx bb.bb_instructions` >>
      simp[listTheory.MEM_EL] >>
      conj_tac >- (qexists_tac `idx` >> simp[]) >>
      metis_tac[aei_outputs, aei_preserves_id])
  >- (fs[wf_function_def] >>
      ho_match_mp_tac mapi_transform_fn_inst_ids_bb >> simp[aei_preserves_id])
  >- fs[wf_function_def]
  >> simp[]
QED

Definition copy_prop_label_absent_def:
  copy_prop_label_absent name copies <=>
  Label name NOTIN FRANGE (unwrap_copies copies)
End

Triviality copy_prop_join_label_absent:
  copy_prop_label_absent name a /\ copy_prop_label_absent name b ==>
  copy_prop_label_absent name (copy_prop_join a b)
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[copy_prop_label_absent_def, copy_prop_join_def, unwrap_copies_def,
       copy_prop_join_raw_def, FRANGE_FLOOKUP, FLOOKUP_DRESTRICT] >>
  metis_tac[]
QED

Triviality copy_prop_transfer_label_absent:
  (inst.inst_opcode = ASSIGN ==> inst.inst_operands <> [Label name]) /\
  copy_prop_label_absent name copies ==>
  copy_prop_label_absent name (copy_prop_transfer pv inst copies)
Proof
  Cases_on `copies` >>
  simp[copy_prop_label_absent_def, copy_prop_transfer_def, LET_THM,
       unwrap_copies_def, FRANGE_FLOOKUP] >>
  rpt strip_tac >> BasicProvers.every_case_tac >>
  gvs[is_forwardable_assign_def, AllCaseEqs(), FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  metis_tac[]
QED

Triviality copy_prop_fold_invariant:
  P NONE /\ P (SOME FEMPTY) /\
  (!a b. P a /\ P b ==> P (copy_prop_join a b)) /\
  (!i copies. MEM i (fn_insts fn) /\ P copies ==>
              P (copy_prop_transfer (phi_used_vars fn) i copies)) /\
  (!k copies. FLOOKUP st.ds_boundary k = SOME copies ==> P copies) /\
  df_fold_block Forward (copy_prop_transfer (phi_used_vars fn)) lbl
    (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
    (df_joined_val Forward NONE copy_prop_join copy_prop_edge_transfer
      (phi_used_vars fn) (OPTION_MAP (\l. (l, SOME FEMPTY)) (fn_entry_label fn))
      (cfg_analyze fn) st lbl) = (last, points) ==>
  P last /\ (!k copies. FLOOKUP points k = SOME copies ==> P copies)
Proof
  strip_tac >>
  ho_match_mp_tac (INST_TYPE [alpha |-> ``:instruction``]
    df_fold_block_forward_invariant) >>
  qexistsl_tac [`copy_prop_transfer (phi_used_vars fn)`, `lbl`,
    `case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions`,
    `df_joined_val Forward NONE copy_prop_join copy_prop_edge_transfer
        (phi_used_vars fn) (OPTION_MAP (\l. (l, SOME FEMPTY)) (fn_entry_label fn))
        (cfg_analyze fn) st lbl`] >>
  simp[] >> conj_tac
  >- (match_mp_tac df_joined_val_P >>
      simp[copy_prop_edge_transfer_def] >>
      rpt conj_tac
      >- (Cases_on `fn_entry_label fn` >> simp[])
      >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  qpat_x_assum `!i copies. _ ==> P (copy_prop_transfer _ i copies)` irule >>
  simp[] >>
  Cases_on `lookup_block lbl fn.fn_blocks` >> gvs[] >>
  metis_tac[venomInstTheory.selected_block_mem,
    venomInstTheory.fmp_fn_insts_blocks_intro, fn_insts_def]
QED

Triviality copy_prop_process_invariant:
  P NONE /\ P (SOME FEMPTY) /\
  (!a b. P a /\ P b ==> P (copy_prop_join a b)) /\
  (!i copies. MEM i (fn_insts fn) /\ P copies ==>
              P (copy_prop_transfer (phi_used_vars fn) i copies)) /\
  (!k copies. FLOOKUP st.ds_boundary k = SOME copies ==> P copies) ==>
  !k copies.
    FLOOKUP
      (df_process_block Forward NONE copy_prop_join copy_prop_transfer
        copy_prop_edge_transfer (phi_used_vars fn)
        (OPTION_MAP (\l. (l, SOME FEMPTY)) (fn_entry_label fn))
        (cfg_analyze fn) fn.fn_blocks lbl st).ds_boundary k = SOME copies ==>
    P copies
Proof
  strip_tac >>
  simp_tac std_ss [df_process_block_accumulating, LET_THM] >>
  pairarg_tac >> simp[] >> IF_CASES_TAC
  >- metis_tac[] >>
  simp[] >>
  sg `P (df_boundary NONE st lbl)`
  >- (simp[df_boundary_def] >> CASE_TAC >> simp[] >> metis_tac[]) >>
  drule_all copy_prop_fold_invariant >> strip_tac >>
  rw[FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality copy_prop_populate_invariant:
  P NONE /\ P (SOME FEMPTY) /\
  (!a b. P a /\ P b ==> P (copy_prop_join a b)) /\
  (!i copies. MEM i (fn_insts fn) /\ P copies ==>
              P (copy_prop_transfer (phi_used_vars fn) i copies)) /\
  (!k copies. FLOOKUP st.ds_boundary k = SOME copies ==> P copies) /\
  (!k copies. FLOOKUP st.ds_inst k = SOME copies ==> P copies) ==>
  !k copies.
    FLOOKUP (df_populate_inst Forward NONE copy_prop_join copy_prop_transfer
      copy_prop_edge_transfer (phi_used_vars fn)
      (OPTION_MAP (\l. (l, SOME FEMPTY)) (fn_entry_label fn)) (cfg_analyze fn)
      fn.fn_blocks labels st).ds_inst k = SOME copies ==>
    P copies
Proof
  simp_tac std_ss [df_populate_inst_def, df_populate_inst_with_def,
                   GSYM df_joined_val_def] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL add_points _ _` >>
  sg `!ls acc.
    (!k v. FLOOKUP acc.ds_inst k = SOME v ==> P v) ==>
    !k v. FLOOKUP (FOLDL add_points acc ls).ds_inst k = SOME v ==>
          P v`
  >- (Induct >> simp[] >> rpt gen_tac >> strip_tac >>
      first_x_assum match_mp_tac >>
      simp_tac std_ss [Abbr `add_points`, LET_THM] >>
      pairarg_tac >> gvs[FLOOKUP_FUNION] >>
      drule_all copy_prop_fold_invariant >> strip_tac >>
      rpt strip_tac >> gvs[AllCaseEqs()] >> res_tac) >>
  metis_tac[]
QED

Triviality copy_prop_at_invariant:
  P NONE /\ P (SOME FEMPTY) /\
  (!a b. P a /\ P b ==> P (copy_prop_join a b)) /\
  (!i copies. MEM i (fn_insts fn) /\ P copies ==>
              P (copy_prop_transfer (phi_used_vars fn) i copies)) ==>
  P (df_at NONE (copy_prop_analyze fn) lbl idx)
Proof
  strip_tac >>
  simp_tac std_ss [df_at_def, copy_prop_analyze_def, df_analyze_accumulating,
                   LET_THM, direction_case_def] >>
  qmatch_goalsub_abbrev_tac `wl_iterate changed process deps wl0 start` >>
  qabbrev_tac `state_ok = \st:copy_lattice option df_state.
    copy_prop_measure_inv fn st /\ st.ds_inst = FEMPTY /\
    !k copies. FLOOKUP st.ds_boundary k = SOME copies ==> P copies` >>
  sg `state_ok (SND (wl_iterate changed process deps wl0 start))`
  >- (qspecl_then [`copy_prop_measure fn`, `copy_prop_measure_bound fn`,
        `changed`, `process`, `deps`, `wl0`, `start`, `state_ok`,
        `\lbl. MEM lbl wl0`] mp_tac
        (INST_TYPE [alpha |-> ``:copy_lattice option df_state``,
                    beta |-> ``:string``]
          worklistProofsTheory.wl_iterate_invariant_process_restricted) >>
      simp[Abbr `changed`, Abbr `process`, Abbr `state_ok`,
           SRULE [LET_THM] df_process_changed_equiv,
           df_process_block_inst_unchanged] >>
      impl_tac
      >- (rpt conj_tac
          >- (rpt strip_tac >> irule copy_prop_measure_monotone >> fs[])
          >- (rpt strip_tac
              >| [irule copy_prop_measure_inv_preserved >> simp[],
                  drule_all copy_prop_process_invariant >> simp[]])
          >- simp[Abbr `start`, copy_prop_measure_inv_initial]
          >- simp[Abbr `start`, init_df_state_def]
          >- (simp[Abbr `start`, init_df_state_def] >> rpt strip_tac >>
              imp_res_tac foldl_fempty_val >> gvs[])
          >- (rpt strip_tac >> irule copy_prop_measure_bounded >>
              fs[copy_prop_measure_inv_def])
          >- simp[EVERY_MEM]
          >> simp[Abbr `deps`, Abbr `wl0`, cfgHelpersTheory.cfg_dfs_pre_succs_closed]) >>
      simp[]) >>
  fs[Abbr `state_ok`] >>
  CASE_TAC >- simp[] >>
  sg `!k copies.
        FLOOKUP (SND (wl_iterate changed process deps wl0 start)).ds_inst k =
          SOME copies ==> P copies`
  >- simp[] >>
  drule_all copy_prop_populate_invariant >> simp[]
QED

Triviality copy_prop_at_label_absent:
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN ==>
       i.inst_operands <> [Label name]) ==>
  copy_prop_label_absent name (df_at NONE (copy_prop_analyze fn) lbl idx)
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE (Q.INST [`P` |-> `copy_prop_label_absent name`]
    copy_prop_at_invariant)) >>
  `copy_prop_label_absent name NONE /\
   copy_prop_label_absent name (SOME FEMPTY)` by
    simp[copy_prop_label_absent_def, unwrap_copies_def] >>
  simp[copy_prop_join_label_absent] >> rpt strip_tac >>
  irule copy_prop_transfer_label_absent >> metis_tac[]
QED

Triviality copy_prop_transfer_label_safe:
  (!dst src. is_forwardable_assign pv inst /\ inst.inst_outputs = [dst] /\
             inst.inst_operands = [src] /\ dst IN vars ==>
      case src of Var v => v IN vars | Lit _ => T | Label _ => F) /\
  (!v l. v IN vars ==> FLOOKUP (unwrap_copies copies) v <> SOME (Label l)) /\
  v IN vars ==>
  FLOOKUP (unwrap_copies (copy_prop_transfer pv inst copies)) v <> SOME (Label l)
Proof
  Cases_on `copies` >>
  simp[copy_prop_transfer_def, LET_THM, unwrap_copies_def] >>
  rpt strip_tac >> BasicProvers.every_case_tac >>
  gvs[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED

Triviality copy_prop_at_label_safe:
  (!inst dst src. MEM inst (fn_insts fn) /\
       is_forwardable_assign (phi_used_vars fn) inst /\
       inst.inst_outputs = [dst] /\ inst.inst_operands = [src] /\ dst IN vars ==>
       case src of Var v => v IN vars | Lit _ => T | Label _ => F) ==>
  !v l. v IN vars ==>
    FLOOKUP (unwrap_copies (df_at NONE (copy_prop_analyze fn) lbl idx)) v <>
      SOME (Label l)
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE (Q.INST [`P` |->
      `\copies. !v l. v IN vars ==>
        FLOOKUP (unwrap_copies copies) v <> SOME (Label l)`]
     copy_prop_at_invariant)) >>
  simp[unwrap_copies_def] >> conj_tac
  >- (rpt gen_tac >> Cases_on `a` >> Cases_on `b` >>
      simp[copy_prop_join_def, unwrap_copies_def, copy_prop_join_raw_def,
           FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`pv` |-> `phi_used_vars fn`, `inst` |-> `i`,
    `vars` |-> `vars`, `copies` |-> `copies`, `v` |-> `v`, `l` |-> `l`]
    copy_prop_transfer_label_safe) >>
  simp[unwrap_copies_def] >> metis_tac[]
QED

Theorem assign_elim_input_label_safe_imp:
  assign_elim_input_label_safe fn ==> assign_elim_terminator_label_safe fn
Proof
  rw[assign_elim_input_label_safe_def, assign_elim_terminator_label_safe_def] >>
  `MEM (EL idx bb.bb_instructions) (fn_insts fn)` by
    metis_tac[fn_insts_def, fmp_fn_insts_blocks_intro, EL_MEM] >>
  drule copy_prop_at_label_safe >> metis_tac[]
QED

Theorem assign_elim_preserves_wf_function_input_label_safe:
  wf_function fn /\ fn_inst_wf fn /\ assign_elim_input_label_safe fn ==>
  wf_function (assign_elim_function fn)
Proof
  metis_tac[assign_elim_preserves_wf_function, assign_elim_input_label_safe_imp]
QED

Triviality assign_elim_inst_label_origin:
  MEM (Label name)
    (assign_elim_inst (phi_used_vars fn)
      (df_at NONE (copy_prop_analyze fn) lbl idx) inst).inst_operands ==>
  MEM (Label name) inst.inst_operands \/
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
      i.inst_operands = [Label name]
Proof
  simp[assign_elim_inst_def, LET_THM, mk_nop_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> simp[MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  Cases_on `y` >> gvs[subst_op_map_def, AllCaseEqs()] >>
  CCONTR_TAC >> fs[] >>
  sg `copy_prop_label_absent name (df_at NONE (copy_prop_analyze fn) lbl idx)`
  >- (irule copy_prop_at_label_absent >> metis_tac[]) >>
  fs[copy_prop_label_absent_def, FRANGE_FLOOKUP] >> metis_tac[]
QED

Theorem assign_elim_function_label_origin:
  MEM out (fn_insts (assign_elim_function fn)) /\
  MEM (Label name) out.inst_operands ==>
  ?inst. MEM inst (fn_insts fn) /\ MEM (Label name) inst.inst_operands
Proof
  simp[assign_elim_function_def, LET_THM] >> strip_tac >>
  drule clear_nops_fn_insts_subset >>
  gvs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
      passTransformTheory.analysis_function_transform_def,
      passTransformTheory.analysis_block_transform_def,
      passTransformTheory.function_map_transform_def, indexedListsTheory.MEM_MAPi,
      MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  drule assign_elim_inst_label_origin >>
  simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
  metis_tac[MEM, EL_MEM]
QED
