Theory cseAvailabilityProps
Ancestors cseHistoryProps cseExecutionProps cseCanonProps availExprDefs
  availOverwriteProofs dfgDefs cfgDefs basePtrDefs venomExecSemantics
  cseReplayProps cseObservationProps cseSsaProps dfgAnalysisProps
  cfgAnalysisProps cfgCorrectnessProof cfgHelpers
  venomWf venomInstIdsProps venomFnInstsProofs venomExecProps
  venomInst venomState venomEffects finite_map stateEquiv stateFrame
  execEquivProofs instIdxIndep venomInstProps passSharedSubst passSharedDefs
  cseRootReplayProps venomWfProps cseLocationProps loadElimKeyRead
  loadElimBPEmpty words venomInstProofs1 memLocDefs venomLayout availExprProofs
  cseZeroReplayProps cseMemoryExtentProps codegenRel
  execMemoryLength[qualified,ignore_grammar] passSharedFrame[qualified,ignore_grammar]
Libs cseReplayLib

Definition avail_ref_opt_def:
  (avail_ref_opt (cr : num -> instruction) s (ExprRef t) =
     case (cr t).inst_outputs of [y] => lookup_var y s | _ => NONE) ∧
  (avail_ref_opt cr s (ExprVar x) = lookup_var x s) ∧
  (avail_ref_opt cr s (ExprLit w) = SOME w) ∧
  (avail_ref_opt cr s (ExprLabel l) = FLOOKUP s.vs_labels l) ∧
  (avail_ref_opt cr s (ExprOp opc args) = NONE)
End

Definition avail_aligned_def:
  avail_aligned cr s key inst ⇔
    ∃args. key = ExprOp inst.inst_opcode args ∧
      (MAP (λop. eval_operand op s) inst.inst_operands =
         MAP (avail_ref_opt cr s) args ∨
       is_commutative inst.inst_opcode ∧ LENGTH args = 2 ∧
       MAP (λop. eval_operand op s) inst.inst_operands =
         REVERSE (MAP (avail_ref_opt cr s) args))
End

Definition avail_refs_below_def:
  avail_refs_below n key ⇔
    ∀opc args t. key = ExprOp opc args ∧ MEM (ExprRef t) args ⇒ t < n
End

Definition avail_holds_def:
  avail_holds st t (d : instruction) ⇔
    FLOOKUP st.aw_reps d.inst_id = SOME t ∨
    ∃i sn. FLOOKUP st.aw_snapshots i = SOME sn ∧
           FLOOKUP sn.as_reps d.inst_id = SOME t
End

Definition avail_key_before_def:
  avail_key_before fn cr key id ⇔
    ∀opc args. key = ExprOp opc args ⇒
      (∀t. MEM (ExprRef t) args ⇒
         MEM (cr t) (fn_insts fn) ∧
         cse_path_preorder fn (cr t).inst_id id ∧ (cr t).inst_id ≠ id) ∧
      (∀v dv. MEM (ExprVar v) args ∧
         FLOOKUP (dfg_build_function fn).dfg_defs v = SOME dv ⇒
         cse_path_preorder fn dv.inst_id id ∧ dv.inst_id ≠ id)
End

Definition cse_token_binding_def:
  cse_token_binding fn cr st ⇔
    ∀t key d.
      FLOOKUP st.aw_keys t = SOME key ∧ MEM d (fn_insts fn) ∧ avail_holds st t d ⇒
      cse_path_preorder fn (cr t).inst_id d.inst_id ∧
      (∃args. key = ExprOp d.inst_opcode args) ∧
      (∀ctx fuel0 s0 events n bb s.
         cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
         get_instruction bb s.vs_inst_idx = SOME d ⇒
         avail_aligned cr s key d) ∧
      (∀ctx fuel0 s0 pre m db u v y.
         cse_prefix ctx fn fuel0 s0 pre (CseExec m db u) ∧
         get_instruction db u.vs_inst_idx = SOME d ∧
         step_inst m ctx d u = OK v ∧ d.inst_outputs = [y] ⇒
         ∃z. (cr t).inst_outputs = [z] ∧ lookup_var z v = lookup_var y v)
End

Definition avail_member_aligned_def:
  avail_member_aligned fn cr (tbl : avail_exprs) ⇔
    ∀key xs src. FLOOKUP tbl key = SOME xs ∧ MEM src xs ⇒
      ∀ctx fuel0 s0 events n bb s.
        cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
        get_instruction bb s.vs_inst_idx = SOME src ⇒
        avail_aligned cr s key src
End

Definition avail_table_holds_def:
  avail_table_holds ctx fn cr (tbl : avail_exprs) fuel0 s0 events s ⇔
    ∀key xs. FLOOKUP tbl key = SOME xs ⇒
      (∃w. (∀fuel i y t.
              inst_wf i ∧ i.inst_outputs = [y] ∧ avail_aligned cr s key i ∧
              step_inst fuel ctx i s = OK t ⇒ lookup_var y t = SOME w) ∧
           ∀src. MEM src xs ⇒
             ∃u y. cse_live_run ctx fn fuel0 s0 events src u ∧
                   src.inst_outputs = [y] ∧ lookup_var y s = SOME w) ∨
      ((∀fuel i t.
          inst_wf i ∧ i.inst_outputs = [] ∧ avail_aligned cr s key i ∧
          step_inst fuel ctx i s = OK t ⇒ t = s) ∧
       ∀src. MEM src xs ⇒
         src.inst_outputs = [] ∧
         ∃u. cse_live_run ctx fn fuel0 s0 events src u ∧
             u.vs_call_ctx = s.vs_call_ctx ∧
             (src.inst_opcode = RETURNDATACOPY ⇒ u.vs_returndata = s.vs_returndata))
End

Definition avail_cse_ctx_def:
  avail_cse_ctx fn =
    <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|>
End

Definition avail_table_ok_def:
  avail_table_ok fn cr tbl p ⇔
    avail_member_aligned fn cr tbl ∧
    (∀key xs. FLOOKUP tbl key = SOME xs ⇒ xs ≠ []) ∧
    (∀key xs src. FLOOKUP tbl key = SOME xs ∧ MEM src xs ⇒
       MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode ∧
       src.inst_opcode ≠ ASSIGN ∧ ¬is_terminator src.inst_opcode ∧
       LENGTH src.inst_outputs ≤ 1 ∧ ¬avail_nonidempotent src.inst_opcode ∧
       ¬avail_self_conflict (avail_cse_ctx fn) src ∧
       (∃args. key = ExprOp src.inst_opcode args) ∧
       avail_key_before fn cr key src.inst_id) ∧
    (∀key xs src ps.
       FLOOKUP tbl key = SOME xs ∧ MEM src xs ∧
       cse_static_trace fn ps ∧ LAST ps = p ⇒
       ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id) ∧
    ∀ctx fuel0 s0 events ph.
      cse_prefix ctx fn fuel0 s0 events ph ∧ cse_table_point events ph p ⇒
      avail_table_holds ctx fn cr tbl fuel0 s0 events (cse_phase_state ph)
End

Definition avail_cse_inv_def:
  avail_cse_inv fn cr st ⇔
    avail_keys_bounded st ∧
    (∀d. MEM d (fn_insts fn) ⇒
       cr d.inst_id = d ∧ d.inst_id < st.aw_next ∧
       ∀t. t ∈ FDOM st.aw_keys ⇒ d.inst_id < t) ∧
    (∀t key. FLOOKUP st.aw_keys t = SOME key ⇒
       MEM (cr t) (fn_insts fn) ∧
       avail_refs_below t key ∧ avail_key_before fn cr key (cr t).inst_id) ∧
    (∀id t. FLOOKUP st.aw_reps id = SOME t ⇒ t ∈ FDOM st.aw_keys) ∧
    (∀i sn id t. FLOOKUP st.aw_snapshots i = SOME sn ∧
       FLOOKUP sn.as_reps id = SOME t ⇒ t ∈ FDOM st.aw_keys) ∧
    cse_token_binding fn cr st ∧
    (∀lbl tbl bb.
       FLOOKUP st.aw_outputs lbl = SOME tbl ∧
       lookup_block lbl fn.fn_blocks = SOME bb ⇒
       (∀key. key ∈ FDOM tbl ⇒ avail_refs_below st.aw_next key) ∧
       avail_table_ok fn cr tbl (lbl, LENGTH bb.bb_instructions)) ∧
    (∀bb idx i sn.
       MEM bb fn.fn_blocks ∧ get_instruction bb idx = SOME i ∧
       FLOOKUP st.aw_snapshots i.inst_id = SOME sn ⇒
       (∀key. key ∈ FDOM sn.as_exprs ⇒ avail_refs_below st.aw_next key) ∧
       avail_table_ok fn cr sn.as_exprs (bb.bb_label, idx))
End

Theorem avail_aligned_cr_agree[local]:
 avail_refs_below n key ∧ (∀t. t < n ⇒ cr' t = cr t) ⇒
 (avail_aligned cr' s key inst ⇔ avail_aligned cr s key inst)
Proof
 Cases_on `key` >> simp[avail_aligned_def] >> strip_tac >>
 rename1 `avail_refs_below n (ExprOp opc args)` >>
 `MAP (avail_ref_opt cr' s) args = MAP (avail_ref_opt cr s) args` suffices_by simp[] >>
 simp[listTheory.MAP_EQ_f] >> Cases >> simp[avail_ref_opt_def] >>
 metis_tac[avail_refs_below_def]
QED

Theorem avail_key_before_cr_agree[local]:
 avail_refs_below n key ∧ (∀t. t < n ⇒ cr' t = cr t) ⇒
 (avail_key_before fn cr' key id ⇔ avail_key_before fn cr key id)
Proof
 simp[avail_key_before_def, avail_refs_below_def] >> metis_tac[]
QED

Theorem avail_table_ok_cr_agree[local]:
 (∀key. key ∈ FDOM tbl ⇒ avail_refs_below n key) ∧
 (∀t. t < n ⇒ cr' t = cr t) ⇒
 (avail_table_ok fn cr' tbl p ⇔ avail_table_ok fn cr tbl p)
Proof
 strip_tac >>
 `∀key xs. FLOOKUP tbl key = SOME xs ⇒
     (∀s i. avail_aligned cr' s key i ⇔ avail_aligned cr s key i) ∧
     ∀id. avail_key_before fn cr' key id ⇔ avail_key_before fn cr key id` by
   (rpt strip_tac >>
    `avail_refs_below n key` by metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME] >>
    metis_tac[avail_aligned_cr_agree, avail_key_before_cr_agree]) >>
 simp[avail_table_ok_def, avail_member_aligned_def, avail_table_holds_def] >>
 metis_tac[]
QED

Theorem avail_cse_inv_cr_agree:
 avail_cse_inv fn cr st ∧ (∀t. t < st.aw_next ⇒ cr' t = cr t) ⇒
 avail_cse_inv fn cr' st
Proof
 strip_tac >> fs[avail_cse_inv_def, avail_keys_bounded_def] >>
 `∀t key. FLOOKUP st.aw_keys t = SOME key ⇒
    t < st.aw_next ∧ avail_refs_below st.aw_next key` by
   (rpt strip_tac >>
    `t ∈ FDOM st.aw_keys` by metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME] >>
    gvs[avail_refs_below_def] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
 `cse_token_binding fn cr' st` by
   (fs[cse_token_binding_def] >> rpt strip_tac >>
    `cr' t = cr t` by metis_tac[] >>
    `∀s i. avail_aligned cr' s key i ⇔ avail_aligned cr s key i` by
      metis_tac[avail_aligned_cr_agree] >>
    metis_tac[]) >>
 simp[avail_cse_inv_def, avail_keys_bounded_def] >> rpt conj_tac
 >- metis_tac[avail_key_before_cr_agree]
 >- metis_tac[avail_table_ok_cr_agree] >>
 metis_tac[avail_table_ok_cr_agree]
QED

Theorem avail_cse_inv_initial:
 wf_function fn ∧ (∀d. MEM d (fn_insts fn) ⇒ d.inst_id < next) ⇒
 avail_cse_inv fn (λn. @d. MEM d (fn_insts fn) ∧ d.inst_id = n)
   <|aw_inputs := FEMPTY; aw_outputs := FEMPTY; aw_snapshots := FEMPTY;
     aw_reps := FEMPTY; aw_keys := FEMPTY; aw_next := next|>
Proof
 simp[avail_cse_inv_def, avail_keys_bounded_def, cse_token_binding_def,
      wf_function_def] >>
 rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac[fn_inst_ids_distinct_inj]
QED

Theorem avail_snapshot_member_replay:
 wf_function fn ∧ fn_inst_wf fn ∧ avail_cse_inv fn cr result ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 FLOOKUP result.aw_snapshots inst.inst_id = SOME sn ∧
 avail_result_key result inst = SOME key ∧
 FLOOKUP sn.as_exprs key = SOME xs ∧ MEM src xs ∧
 step_inst n ctx inst s = OK t ⇒
 (∀x. inst.inst_outputs = [x] ⇒
    ∃y w. src.inst_outputs = [y] ∧ lookup_var y s = SOME w ∧ lookup_var x t = SOME w) ∧
 (inst.inst_outputs = [] ⇒ src.inst_outputs = [] ∧ t = s)
Proof
 strip_tac >> drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst bb.bb_instructions` by
   (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[listTheory.EL_MEM]) >>
 `MEM inst (fn_insts fn) ∧ inst_wf inst` by
   metis_tac[MEM_fn_insts, fn_inst_wf_def] >>
 fs[avail_cse_inv_def] >>
 `avail_table_ok fn cr sn.as_exprs (bb.bb_label,s.vs_inst_idx)` by metis_tac[] >>
 `avail_aligned cr s key inst` by
   (fs[avail_result_key_def, optionTheory.OPTION_BIND_EQUALS_OPTION,
       avail_holds_def, cse_token_binding_def] >> metis_tac[]) >>
 `MEM src (fn_insts fn) ∧ ¬avail_nonidempotent src.inst_opcode ∧
   src.inst_opcode = inst.inst_opcode` by
   (fs[avail_table_ok_def, avail_aligned_def] >>
    metis_tac[avail_expr_11]) >>
 `inst_wf src` by metis_tac[fn_insts_mem_block, fn_inst_wf_def] >>
 `inst.inst_opcode ≠ INVOKE` by
   (strip_tac >> gvs[avail_nonidempotent_def, is_nonidempotent_def]) >>
 `LENGTH inst.inst_outputs = LENGTH src.inst_outputs` by
   metis_tac[inst_wf_same_opcode_output_length] >>
 `avail_table_holds ctx fn cr sn.as_exprs fuel0 s0 events s` by
   (fs[avail_table_ok_def] >>
    qpat_x_assum `∀ctx fuel0 s0 events ph. _`
      (qspecl_then [`ctx`, `fuel0`, `s0`, `events`, `CseExec n bb s`] mp_tac) >>
    simp[cse_table_point_def, cse_phase_state_def]) >>
 qpat_x_assum `avail_table_holds _ _ _ _ _ _ _ _` mp_tac >>
 simp[avail_table_holds_def] >>
 disch_then (qspecl_then [`key`, `xs`] mp_tac) >> simp[] >>
 strip_tac >> first_x_assum drule >> strip_tac >>
 Cases_on `inst.inst_outputs` >> gvs[] >> metis_tac[]
QED

Theorem avail_key_last_run_values:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 cse_prefix ctx fn fuel0 s0 events ph ∧ cse_table_point events ph p ∧
 cse_last_run ctx fn fuel0 s0 events pre m db src u v post ∧
 (∀ps. cse_static_trace fn ps ∧ LAST ps = p ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id) ∧
 MEM src (fn_insts fn) ∧ avail_key_before fn cr (ExprOp opc args) src.inst_id ⇒
 MAP (avail_ref_opt cr (cse_phase_state ph)) args = MAP (avail_ref_opt cr u) args
Proof
 strip_tac >>
 `cse_prefix ctx fn fuel0 s0 pre (CseExec m db u) ∧
  events = pre ++ ([CseStep m db src u v] ++ post)` by fs[cse_last_run_def] >>
 simp[listTheory.MAP_EQ_f] >> Cases >> simp[avail_ref_opt_def] >> rpt strip_tac
 >- (rename1 `MEM (ExprVar x) args` >>
     Cases_on `FLOOKUP (dfg_build_function fn).dfg_defs x`
     >- (`∀ev. MEM ev events ⇒ ¬cse_event_writes ev x` by
          (rpt strip_tac >> drule_all cse_prefix_writing_occurrence >> strip_tac >>
           `MEM inst (fn_insts fn)` by
             (fs[get_instruction_def, AllCaseEqs()] >>
              metis_tac[MEM_fn_insts, listTheory.EL_MEM]) >>
           drule_all dfg_build_function_defs_complete >> simp[dfg_get_def_def]) >>
         `∀ev. MEM ev pre ⇒ ¬cse_event_writes ev x` by metis_tac[listTheory.MEM_APPEND] >>
         qpat_assum `cse_prefix _ _ _ _ events ph`
           (mp_then Any mp_tac (Q.INST [`v` |-> `x`] cse_prefix_initial_binding)) >>
         qpat_assum `cse_prefix _ _ _ _ pre (CseExec m db u)`
           (mp_then Any mp_tac (Q.INST [`v` |-> `x`] cse_prefix_initial_binding)) >>
         simp[listTheory.EVERY_MEM, cse_phase_state_def]) >>
     rename1 `FLOOKUP (dfg_build_function fn).dfg_defs x = SOME definer` >>
     `MEM x definer.inst_outputs ∧ MEM definer (fn_insts fn)` by
        metis_tac[dfg_get_def_def, dfg_build_function_correct] >>
     fs[avail_key_before_def] >> metis_tac[cse_last_run_dominator_value])
 >- (`cse_prefix ctx fn fuel0 s0 (pre ++ ([CseStep m db src u v] ++ post)) ph` by
       metis_tac[] >>
     drule_all (Q.INST [`ph0` |-> `CseExec m db u`, `ph1` |-> `ph`,
            `post` |-> `[CseStep m db src u v] ++ post`]
           cse_prefix_interval_fixed_observation) >>
     simp[cse_fixed_observation_def, cse_phase_state_def]) >>
 rename1 `MEM (ExprRef tok) args` >>
 Cases_on `(cr tok).inst_outputs` >> simp[] >>
 rename1 `(cr tok).inst_outputs = out::tail` >> Cases_on `tail` >> simp[] >>
 fs[avail_key_before_def] >> metis_tac[cse_last_run_dominator_value, listTheory.MEM]
QED

Theorem avail_predecessor_table_ok:
 wf_function fn ∧ avail_cse_inv fn cr st ∧ MEM pred (cfg_preds_of (cfg_analyze fn) lbl) ∧
 FLOOKUP st.aw_outputs pred = SOME tbl ⇒
 ∃bb. lookup_block pred fn.fn_blocks = SOME bb ∧
      (∀key. key ∈ FDOM tbl ⇒ avail_refs_below st.aw_next key) ∧
      avail_table_ok fn cr tbl (pred,LENGTH bb.bb_instructions)
Proof
 strip_tac >> drule_all cfg_analyze_pred_labels >> strip_tac >>
 `∃bb. lookup_block pred fn.fn_blocks = SOME bb` by
   (fs[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
 qexists_tac `bb` >> fs[avail_cse_inv_def] >> metis_tac[]
QED

Theorem avail_block_input_sources:
 wf_function fn ∧ avail_cse_inv fn cr st ∧
 FLOOKUP (avail_block_input (cfg_analyze fn) (fn_entry_label fn) st lbl) key = SOME xs ⇒
   xs ≠ [] ∧ fn_entry_label fn ≠ SOME lbl ∧ cfg_preds_of (cfg_analyze fn) lbl ≠ [] ∧
   ∀pred. MEM pred (cfg_preds_of (cfg_analyze fn) lbl) ⇒
      ∃tbl ys bb. FLOOKUP st.aw_outputs pred = SOME tbl ∧ FLOOKUP tbl key = SOME ys ∧
        (∀src. MEM src xs ⇒ MEM src ys) ∧
        lookup_block pred fn.fn_blocks = SOME bb ∧
        (∀key. key ∈ FDOM tbl ⇒ avail_refs_below st.aw_next key) ∧
        avail_table_ok fn cr tbl (pred,LENGTH bb.bb_instructions)
Proof
 strip_tac >>
 `xs ≠ []` by
   (strip_tac >>
    `∀pred tbl. MEM pred (cfg_preds_of (cfg_analyze fn) lbl) ∧
       FLOOKUP st.aw_outputs pred = SOME tbl ⇒ FLOOKUP tbl key ≠ SOME []` by
      metis_tac[avail_predecessor_table_ok, avail_table_ok_def] >>
    drule avail_block_input_nonempty >>
    disch_then (qspecl_then [`fn_entry_label fn`] mp_tac) >> simp[]) >>
 Cases_on `xs` >> gvs[] >>
 `fn_entry_label fn ≠ SOME lbl ∧ cfg_preds_of (cfg_analyze fn) lbl ≠ [] ∧
  ∀src pred. MEM src (h::t) ∧ MEM pred (cfg_preds_of (cfg_analyze fn) lbl) ⇒
     ∃ys. FLOOKUP (avail_block_output st pred) key = SOME ys ∧ MEM src ys` by
   metis_tac[avail_block_input_source, listTheory.MEM] >>
 simp[] >> rpt strip_tac >>
 `∃ys. FLOOKUP (avail_block_output st pred) key = SOME ys ∧ MEM h ys` by
   metis_tac[listTheory.MEM] >>
 Cases_on `FLOOKUP st.aw_outputs pred` >>
 gvs[avail_block_output_def, avail_empty_def] >>
 drule_all avail_predecessor_table_ok >> strip_tac >>
 qexists_tac `bb` >> simp[] >> rpt strip_tac >> simp[] >>
 qpat_x_assum `∀src pred. _` (qspecl_then [`src`, `pred`] mp_tac) >> simp[]
QED

Theorem avail_block_input_trace_source:
 wf_function fn ∧ avail_cse_inv fn cr st ∧
 FLOOKUP (avail_block_input (cfg_analyze fn) (fn_entry_label fn) st lbl) key = SOME xs ∧
 MEM src xs ∧ cse_static_trace fn ps ∧ LAST ps = (lbl,k) ⇒
 ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id
Proof
 strip_tac >> drule_all avail_block_input_sources >> strip_tac >>
 drule_all cse_static_trace_incoming_exit >> strip_tac >>
 `pre ≠ []` by metis_tac[cse_static_trace_nonempty] >>
 `MEM pred (cfg_analyze fn).cfg_dfs_pre` by
   (`MEM (pred,LENGTH bb.bb_instructions) pre` by
      metis_tac[rich_listTheory.MEM_LAST, listTheory.list_CASES] >>
    mp_tac (Q.SPECL [`fn`, `pre`] cse_static_trace_reachable) >>
    simp[] >> disch_then (qspecl_then [`pred`, `LENGTH bb.bb_instructions`] mp_tac) >>
    simp[]) >>
 `MEM pred (cfg_preds_of (cfg_analyze fn) lbl)` by
   (rewrite_tac[GSYM cfg_edge_symmetry_uncond] >>
    fs[venomWfTheory.fn_cfg_edge_def] >>
    mp_tac (Q.SPECL [`fn`, `bb'`, `lbl`] cfgHelpersTheory.bb_succs_in_cfg_succs) >>
    fs[venomWfTheory.wf_function_def]) >>
 qpat_x_assum `∀pred. _` (qspec_then `pred` mp_tac) >> simp[] >> strip_tac >>
 `∃q. MEM q (FRONT pre) ∧ cse_point_has_id fn q src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[optionTheory.SOME_11]) >>
 gvs[rich_listTheory.FRONT_APPEND_NOT_NIL, listTheory.MEM_APPEND] >>
 metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL]
QED

Theorem cse_step_replay_var_frame[local]:
 s' = s with <|vs_vars := s'.vs_vars; vs_inst_idx := s'.vs_inst_idx|> ∧
 MAP (λop. eval_operand op s') i.inst_operands =
   MAP (λop. eval_operand op s) i.inst_operands ∧
 i.inst_opcode ≠ INVOKE ∧ ¬is_terminator i.inst_opcode ∧
 step_inst n ctx i s' = OK t' ⇒
 ∃t. step_inst n ctx i s = OK t ∧
     (t = s ∧ i.inst_outputs = [] ⇒ t' = s')
Proof
 strip_tac >>
 qabbrev_tac `u = s with vs_inst_idx := s'.vs_inst_idx` >>
 qabbrev_tac `mask = {x | lookup_var x u ≠ lookup_var x s'}` >>
 `state_equiv mask u s'` by
   (simp[state_equiv_frame, Abbr `mask`] >>
    qpat_assum `s' = _` (mp_tac o AP_TERM ``state_frame``) >>
    simp[state_frame_def, Abbr `u`, EQ_SYM_EQ]) >>
 `∀x. MEM (Var x) i.inst_operands ⇒ x ∉ mask` by
   (simp[Abbr `mask`, Abbr `u`, lookup_var_def] >> rpt strip_tac >>
    qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o REWRITE_RULE [listTheory.MAP_EQ_f]) >>
    disch_then (qspec_then `Var x` mp_tac) >>
    simp[eval_operand_def, lookup_var_def]) >>
 `result_equiv mask (step_inst n ctx i u) (OK t')` by
   metis_tac[step_inst_result_equiv_full] >>
 mp_tac (Q.SPECL [`n`, `ctx`, `i`, `s'`, `t'`] step_preserves_non_output_vars) >>
 simp[] >> strip_tac >>
 Cases_on `step_inst n ctx i s` >>
 gvs[Abbr `u`, step_inst_non_invoke, step_inst_inst_idx_indep,
     exec_result_map_def, result_equiv_def] >>
 rpt strip_tac >>
 `t'.vs_vars = s'.vs_vars` by
   (`∀x. lookup_var x t' = lookup_var x s'` by
      fs[] >>
    fs[lookup_var_def] >> metis_tac[FLOOKUP_EXT]) >>
 fs[state_equiv_frame, state_frame_def, Abbr `mask`, venom_state_component_equality]
QED

Theorem cse_query_subst_wf[local]:
 inst_wf i ∧ ¬is_pseudo i.inst_opcode ∧ ¬is_terminator i.inst_opcode ∧
 ¬avail_nonidempotent i.inst_opcode ⇒ inst_wf (subst_operands_map subs i)
Proof
 simp[subst_operands_map_def] >>
 Cases_on `i.inst_opcode` >>
 simp[venomInstTheory.is_pseudo_def, venomInstTheory.is_terminator_def,
      avail_nonidempotent_def, is_nonidempotent_def] >>
 PURE_REWRITE_TAC[inst_wf_def] >>
 qpat_assum `i.inst_opcode = _` (fn th => PURE_REWRITE_TAC
   [th, instruction_accfupds, opcode_case_def, listTheory.LENGTH_MAP]) >>
 strip_tac >> simp[subst_op_map_def]
QED

Theorem cse_query_operands_closed[local]:
 inst_wf i ∧ ¬is_pseudo i.inst_opcode ∧ ¬is_terminator i.inst_opcode ∧
 ¬avail_nonidempotent i.inst_opcode ∧ s.vs_labels = s'.vs_labels ⇒
 ∃j. j.inst_opcode = i.inst_opcode ∧ j.inst_outputs = i.inst_outputs ∧
     inst_wf j ∧ step_inst fuel ctx j s' = step_inst fuel ctx i s' ∧
     MAP (λop. eval_operand op s) j.inst_operands =
       MAP (λop. eval_operand op s') i.inst_operands ∧
     MAP (λop. eval_operand op s') j.inst_operands =
       MAP (λop. eval_operand op s') i.inst_operands
Proof
 strip_tac >>
 `∃fresh : string. fresh ∈ UNIV ∧
    fresh ∉ (FDOM s.vs_vars UNION FDOM s'.vs_vars)` by
   (irule pred_setTheory.IN_INFINITE_NOT_FINITE >> simp[stringTheory.INFINITE_STR_UNIV]) >>
 fs[] >>
 qabbrev_tac `ops = set (MAP (λop. case op of Var x => x | _ => fresh) i.inst_operands)` >>
 qabbrev_tac `value = λx. case lookup_var x s' of SOME w => Lit w | NONE => Var fresh` >>
 qabbrev_tac `subs = FUN_FMAP value ops` >>
 `FINITE ops` by simp[Abbr `ops`] >>
 `∀x. eval_operand (value x) s = lookup_var x s' ∧
      eval_operand (value x) s' = lookup_var x s'` by
   (gen_tac >> Cases_on `lookup_var x s'` >>
    gvs[Abbr `value`, eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
 `inst_wf (subst_operands_map subs i)` by
   metis_tac[cse_query_subst_wf] >>
 `step_inst fuel ctx (subst_operands_map subs i) s' = step_inst fuel ctx i s'` by
   (irule subst_operands_map_correct_wf >> simp[] >>
    conj_tac
    >- (simp[Abbr `subs`, FLOOKUP_FUN_FMAP, AllCaseEqs(), eval_operand_def] >>
        metis_tac[]) >>
    strip_tac >> gvs[venomInstTheory.is_pseudo_def]) >>
 qexists_tac `subst_operands_map subs i` >>
 simp[] >> simp[subst_operands_map_def, listTheory.MAP_MAP_o, combinTheory.o_DEF,
      listTheory.MAP_EQ_f] >>
 conj_tac >> Cases >>
 simp[subst_op_map_def, eval_operand_def, Abbr `subs`, FLOOKUP_FUN_FMAP] >>
 rpt strip_tac >> rename1 `MEM (Var x) i.inst_operands` >>
 `x ∈ ops` by
   (simp[Abbr `ops`, listTheory.MEM_MAP] >> qexists_tac `Var x` >> simp[]) >>
 simp[]
QED

Theorem cse_query_replay_vars[local]:
 inst_wf i ∧ ¬is_pseudo i.inst_opcode ∧ i.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator i.inst_opcode ∧ ¬avail_nonidempotent i.inst_opcode ∧
 s' = s with <|vs_vars := s'.vs_vars; vs_inst_idx := s'.vs_inst_idx|> ∧
 (∀op. MEM op args ⇒ avail_ref_opt cr s op = avail_ref_opt cr s' op) ∧
 avail_aligned cr s' (ExprOp i.inst_opcode args) i ∧ step_inst fuel ctx i s' = OK t' ⇒
 ∃j t. inst_wf j ∧ j.inst_outputs = i.inst_outputs ∧
       avail_aligned cr s (ExprOp i.inst_opcode args) j ∧ step_inst fuel ctx j s = OK t ∧
       (∀y. i.inst_outputs = [y] ⇒ lookup_var y t = lookup_var y t') ∧
       (i.inst_outputs = [] ∧ t = s ⇒ t' = s')
Proof
 strip_tac >>
 `s.vs_labels = s'.vs_labels` by
   (qpat_assum `s' = _` (mp_tac o AP_TERM ``venom_state_vs_labels``) >> simp[]) >>
 drule_all cse_query_operands_closed >>
 disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
 `j.inst_opcode ≠ INVOKE ∧ ¬is_alloca_op i.inst_opcode` by
   (fs[] >>
    qpat_assum `¬avail_nonidempotent i.inst_opcode` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `i.inst_opcode` >>
    simp[avail_nonidempotent_def, is_nonidempotent_def, is_alloca_op_def]) >>
 mp_tac (Q.INST [`i` |-> `j`, `n` |-> `fuel`, `s` |-> `s`,
                 `s'` |-> `s'`, `t'` |-> `t'`, `ctx` |-> `ctx`] cse_step_replay_var_frame) >>
 simp[] >> strip_tac >>
 qexistsl [`j`, `t`] >> simp[] >> conj_tac
 >- (`MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr s') args` by
       simp[listTheory.MAP_EQ_f] >>
     fs[avail_aligned_def]) >>
 rpt strip_tac >>
 irule cse_singleton_two_state_replay >>
 qexistsl [`ctx`, `j`, `fuel`, `fuel`, `s`, `i`, `s'`] >> simp[] >>
 fs[venom_state_component_equality, contract_storage_def]
QED

Theorem avail_live_key_values[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 cse_prefix ctx fn fuel0 s0 events ph ∧ cse_table_point events ph p ∧
 cse_live_run ctx fn fuel0 s0 events src u ∧
 (∀ps. cse_static_trace fn ps ∧ LAST ps = p ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id) ∧
 MEM src (fn_insts fn) ∧ avail_key_before fn cr (ExprOp opc args) src.inst_id ⇒
 MAP (avail_ref_opt cr (cse_phase_state ph)) args = MAP (avail_ref_opt cr u) args
Proof
 simp[cse_live_run_def] >> rpt strip_tac >> metis_tac[avail_key_last_run_values]
QED

Theorem avail_table_source_preorder[local]:
 wf_function fn ∧ avail_table_ok fn cr tbl p ∧
 FLOOKUP tbl key = SOME xs ∧ MEM src xs ∧ cse_point_has_id fn p id ⇒
 cse_path_preorder fn src.inst_id id
Proof
 strip_tac >> simp[cse_path_preorder_def] >> rpt strip_tac >>
 `LAST ps = p` by metis_tac[cse_point_has_id_injective] >>
 `∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL, cse_static_trace_nonempty]
QED

Theorem avail_key_step_values[local]:
 wf_function fn ∧ cse_reachable_wf_ssa fn ∧
 cse_static_trace fn ps ∧ cse_point_has_id fn (LAST ps) inst.inst_id ∧
 MEM inst (fn_insts fn) ∧ cse_path_preorder fn src.inst_id inst.inst_id ∧
 avail_key_before fn cr (ExprOp opc args) src.inst_id ∧
 step_inst n ctx inst s = OK t ⇒
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args
Proof
 strip_tac >>
 `∀d. cse_path_preorder fn d.inst_id src.inst_id ∧ d.inst_id ≠ src.inst_id ⇒
       d.inst_id ≠ inst.inst_id` by
   (rpt strip_tac >> gvs[] >> metis_tac[cse_path_preorder_reachable_antisym]) >>
 `ssa_form fn` by fs[cse_reachable_wf_ssa_def] >>
 `∀x. ¬MEM x inst.inst_outputs ⇒ lookup_var x s = lookup_var x t` by
   (rpt strip_tac >> Cases_on `is_terminator inst.inst_opcode`
    >- metis_tac[step_terminator_preserves_vars] >>
    metis_tac[step_preserves_non_output_vars]) >>
 `s.vs_labels = t.vs_labels` by
   (drule cse_step_fixed_observation >> simp[cse_fixed_observation_def]) >>
 simp[listTheory.MAP_EQ_f] >> Cases >> simp[avail_ref_opt_def] >>
 rw[]
 >- (rename1 `MEM (ExprVar x) args` >>
     first_x_assum irule >> strip_tac >>
     `∃d. FLOOKUP (dfg_build_function fn).dfg_defs x = SOME d` by
       metis_tac[dfg_build_function_defs_complete, dfg_get_def_def] >>
     `MEM x d.inst_outputs ∧ MEM d (fn_insts fn)` by
       metis_tac[dfg_build_function_correct, dfg_get_def_def] >>
     `d = inst` by
       (irule ssa_outputs_same_inst >>
        fs[fn_insts_def] >> conj_tac >- (qexists_tac `fn` >> simp[]) >>
        qexists_tac `x` >> simp[]) >>
     fs[avail_key_before_def] >> metis_tac[])
 >> rename1 `MEM (ExprRef k) args`
 >> Cases_on `(cr k).inst_outputs` >> simp[]
 >> rename1 `(cr k).inst_outputs = y::ys` >> Cases_on `ys` >> simp[]
 >> first_x_assum irule >> strip_tac
 >> `MEM (cr k) (fn_insts fn)` by
      (fs[avail_key_before_def] >> metis_tac[])
 >> `cr k = inst` by
      (irule ssa_outputs_same_inst >> fs[fn_insts_def] >>
       qexists_tac `fn` >> simp[])
 >> fs[avail_key_before_def] >> metis_tac[]
QED

Theorem avail_table_key_step_values[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP tbl (ExprOp opc args) = SOME xs ∧ MEM src xs ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ step_inst n ctx inst s = OK t ⇒
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args
Proof
 strip_tac >> drule_all cse_prefix_exec_control >> strip_tac >>
 `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by simp[] >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst bb.bb_instructions ∧
   cse_point_has_id fn (bb.bb_label,s.vs_inst_idx) inst.inst_id` by
   (gvs[cse_point_has_id_def, get_instruction_def, AllCaseEqs()] >>
    metis_tac[listTheory.EL_MEM]) >>
 `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
 drule_all avail_table_source_preorder >> strip_tac >>
 `avail_key_before fn cr (ExprOp opc args) src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `cse_static_trace fn (cse_project_trace events (CseExec n bb s))` by
   (drule cse_prefix_project_trace >> simp[]) >>
 irule avail_key_step_values >>
 qexistsl [`ctx`, `fn`, `inst`, `n`, `opc`,
           `cse_project_trace events (CseExec n bb s)`, `src`] >>
 simp[cse_project_trace_last, cse_phase_point_def] >> metis_tac[]
QED

Theorem avail_table_source_value_step[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP tbl key = SOME xs ∧ MEM src xs ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ step_inst n ctx inst s = OK t ∧
 src.inst_outputs = [y] ∧ lookup_var y s = SOME w ∧
 (∀fuel i v. inst_wf i ∧ i.inst_outputs = [y] ∧ avail_aligned cr s key i ∧
              step_inst fuel ctx i s = OK v ⇒ lookup_var y v = SOME w) ⇒
 lookup_var y (t with vs_inst_idx := k) = SOME w
Proof
 strip_tac >> simp[lookup_var_def] >>
 `lookup_var y t = SOME w` suffices_by simp[lookup_var_def] >>
 drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst bb.bb_instructions` by
   (gvs[get_instruction_def, AllCaseEqs()] >> metis_tac[listTheory.EL_MEM]) >>
 `MEM inst (fn_insts fn) ∧ inst_wf inst` by
   metis_tac[MEM_fn_insts, fn_inst_wf_def] >>
 Cases_on `src = inst`
 >- (gvs[] >> fs[avail_table_ok_def, avail_member_aligned_def] >> metis_tac[]) >>
 `MEM src (fn_insts fn) ∧ ssa_form fn` by
   (fs[avail_table_ok_def, cse_reachable_wf_ssa_def] >> metis_tac[]) >>
 Cases_on `is_terminator inst.inst_opcode`
 >- metis_tac[step_terminator_preserves_vars] >>
 `¬MEM y inst.inst_outputs` by
   (strip_tac >> `src = inst` by
      (irule ssa_outputs_same_inst >> fs[fn_insts_def] >>
       qexists_tac `fn` >> simp[]) >> gvs[]) >>
 metis_tac[step_preserves_non_output_vars]
QED


Theorem cse_query_wrapper_success[local]:
 (∀f i s t v.
    MAP (λop. eval_operand op s) i.inst_operands =
    MAP (λop. eval_operand op t) i.inst_operands ∧
    exec_pure1 f i t = OK v ⇒ ∃u. exec_pure1 f i s = OK u) ∧
 (∀f i s t v.
    MAP (λop. eval_operand op s) i.inst_operands =
    MAP (λop. eval_operand op t) i.inst_operands ∧
    exec_pure2 f i t = OK v ⇒ ∃u. exec_pure2 f i s = OK u) ∧
 (∀f i s t v.
    MAP (λop. eval_operand op s) i.inst_operands =
    MAP (λop. eval_operand op t) i.inst_operands ∧
    exec_pure3 f i t = OK v ⇒ ∃u. exec_pure3 f i s = OK u) ∧
 (∀f i s t v. exec_read0 f i t = OK v ⇒ ∃u. exec_read0 f i s = OK u) ∧
 (∀f i s t v.
    MAP (λop. eval_operand op s) i.inst_operands =
    MAP (λop. eval_operand op t) i.inst_operands ∧
    exec_read1 f i t = OK v ⇒ ∃u. exec_read1 f i s = OK u) ∧
 ∀f i s t v.
    MAP (λop. eval_operand op s) i.inst_operands =
    MAP (λop. eval_operand op t) i.inst_operands ∧
    exec_write2 f i t = OK v ⇒ ∃u. exec_write2 f i s = OK u
Proof
 simp[exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read0_def,
      exec_read1_def, exec_write2_def, AllCaseEqs()] >>
 rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem cse_query_base_success[local]:
 ¬is_pseudo i.inst_opcode ∧ ¬is_terminator i.inst_opcode ∧
 ¬avail_nonidempotent i.inst_opcode ∧ ¬is_alloca_op i.inst_opcode ∧
 i.inst_opcode ≠ ASSIGN ∧
 MAP (λop. eval_operand op s) i.inst_operands =
 MAP (λop. eval_operand op t) i.inst_operands ∧
 s.vs_call_ctx = t.vs_call_ctx ∧
 (i.inst_opcode = RETURNDATACOPY ⇒ s.vs_returndata = t.vs_returndata) ∧
 step_inst_base i t = OK v ⇒ ∃u. step_inst_base i s = OK u
Proof
 strip_tac >>
 Cases_on `i.inst_opcode` >>
 gvs[is_pseudo_def, is_terminator_def, avail_nonidempotent_def,
     is_nonidempotent_def, is_alloca_op_def] >>
 cseReplayLib.selected_base_tac >>
 FIRST (map (fn th => irule th >> qexistsl_tac [`t`, `v`] >> simp[])
     (CONJUNCTS cse_query_wrapper_success) @ [ALL_TAC]) >>
 gvs[eval_operands_def, AllCaseEqs()] >>
 FIRST (map (fn th => irule th >> qexistsl_tac [`t`, `v`] >> simp[])
     (CONJUNCTS cse_query_wrapper_success) @ [ALL_TAC]) >>
 gvs[exec_write2_def, eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem cse_nonlocation_writes[local]:
 DISJOINT (root_effects (ExprOp opc args))
          (write_effects inst.inst_opcode DIFF avail_loc_effects) ⇒
 (Eff_BALANCE ∈ read_effects opc ⇒ Eff_BALANCE ∉ write_effects inst.inst_opcode) ∧
 (Eff_EXTCODE ∈ read_effects opc ⇒ Eff_EXTCODE ∉ write_effects inst.inst_opcode) ∧
 (Eff_IMMUTABLES ∈ read_effects opc ⇒ Eff_IMMUTABLES ∉ write_effects inst.inst_opcode) ∧
 (Eff_IMMUTABLES ∈ write_effects opc ⇒ Eff_IMMUTABLES ∉ write_effects inst.inst_opcode) ∧
 (Eff_RETURNDATA ∈ read_effects opc ⇒ Eff_RETURNDATA ∉ write_effects inst.inst_opcode) ∧
 (Eff_FMP ∈ read_effects opc ⇒ Eff_FMP ∉ write_effects inst.inst_opcode)
Proof
 simp[pred_setTheory.DISJOINT_ALT, root_effects_def, avail_loc_effects_def] >>
 disch_then (fn th =>
   MAP_EVERY (fn tm => mp_tac (Q.SPEC tm th))
     [`Eff_BALANCE`, `Eff_EXTCODE`, `Eff_IMMUTABLES`, `Eff_RETURNDATA`, `Eff_FMP`]) >>
 simp[]
QED

Theorem cse_step_fmp_frame[local]:
 step_inst fuel ctx inst s = OK t ∧
 ¬is_alloca_op inst.inst_opcode ∧
 ¬is_terminator inst.inst_opcode ∧ Eff_FMP ∉ write_effects inst.inst_opcode ⇒
 t.vs_fmp = s.vs_fmp
Proof
 strip_tac >>
 `inst.inst_opcode ≠ INVOKE ∧ inst.inst_opcode ≠ SETFMP ∧ inst.inst_opcode ≠ DALLOCA` by
   (Cases_on `inst.inst_opcode` >> gvs[write_effects_def, all_effects_def, empty_effects_def]) >>
 gvs[step_inst_non_invoke] >>
 drule_all step_inst_base_preserves_all >> simp[]
QED

Theorem avail_cse_ctx_empty[local]:
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ⇒
 ∀v. bp_get_ptrs (avail_cse_ctx fn).ac_bp v = []
Proof
 simp[avail_cse_ctx_def] >> strip_tac >>
 irule le_bp_analyze_empty >> rpt strip_tac >>
 `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
 qpat_x_assum `EVERY _ _`
   (qspec_then `inst` mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
 qpat_x_assum `∀i. MEM i (fn_insts fn) ⇒ _ ∧ _` (qspec_then `inst` mp_tac) >>
 gvs[is_alloca_op_def]
QED

Theorem cse_location_slot_read_step[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬avail_loc_conflict actx inst src ∧ step_inst fuel ctx inst s = OK t ∧
 MAP (λop. eval_operand op u) src.inst_operands = [SOME a] ⇒
 (src.inst_opcode = SLOAD ⇒ sload a t = sload a s) ∧
 (src.inst_opcode = TLOAD ⇒ tload a t = tload a s)
Proof
 simp[listTheory.MAP_EQ_CONS] >> strip_tac >>
 rename1 `src.inst_operands = [h]` >>
 conj_tac >> strip_tac
 >- (mp_tac (Q.INST [`space` |-> `AddrSp_Storage`, `load` |-> `SLOAD`,
                     `store` |-> `SSTORE`, `eff` |-> `Eff_STORAGE`,
                     `slot_op` |-> `h`, `x` |-> `a`] cse_retained_slot_step) >>
     simp[le_read_address_def, wordsTheory.n2w_w2n] >> metis_tac[]) >>
 mp_tac (Q.INST [`space` |-> `AddrSp_Transient`, `load` |-> `TLOAD`,
                 `store` |-> `TSTORE`, `eff` |-> `Eff_TRANSIENT`,
                 `slot_op` |-> `h`, `x` |-> `a`] cse_retained_slot_step) >>
 simp[le_read_address_def, wordsTheory.n2w_w2n] >> metis_tac[]
QED

Theorem cse_location_mload_step[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬avail_loc_conflict actx inst src ∧ step_inst fuel ctx inst s = OK t ∧
 (src.inst_opcode = MLOAD ∨ src.inst_opcode = ILOAD) ∧
 MAP (λop. eval_operand op u) src.inst_operands = [SOME a] ⇒
 mload (w2n a) s = mload (w2n a) t
Proof
 simp[listTheory.MAP_EQ_CONS] >> strip_tac >>
 rename1 `src.inst_operands = [h]` >>
 qabbrev_tac `access = <|iao_ofst := h; iao_size := SOME (Lit 32w);
                            iao_max_size := SOME (Lit 32w)|>` >>
 `mem_read_ops src = SOME access` by fs[mem_read_ops_def, Abbr `access`] >>
 `w2n (32w:256 word) = 32` by
   (simp[dimword_def, venomLayoutTheory.dimindex_256] >> EVAL_TAC) >>
 mp_tac (Q.INST [`a` |-> `a`, `actx` |-> `actx`, `ctx` |-> `ctx`,
                 `fuel` |-> `fuel`, `inst` |-> `inst`, `k` |-> `32w`,
                 `s` |-> `s`, `t` |-> `t`, `u` |-> `u`,
                 `src` |-> `src`, `access` |-> `access`,
                 `size_op` |-> `Lit 32w`] cse_retained_memory_read_step) >>
 simp[Abbr `access`, eval_operand_def, mload_def, read_memory_def] >>
 metis_tac[]
QED

Theorem cse_location_sized_read_step[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬avail_loc_conflict actx inst src ∧ step_inst fuel ctx inst s = OK t ∧
 ((src.inst_opcode = SHA3 ∧
   MAP (λop. eval_operand op u) src.inst_operands = [SOME a; SOME k]) ∨
  (src.inst_opcode = MCOPY ∧
   MAP (λop. eval_operand op u) src.inst_operands = [SOME dst; SOME a; SOME k])) ⇒
 read_memory (w2n a) (w2n k) s = read_memory (w2n a) (w2n k) t
Proof
 simp[listTheory.MAP_EQ_CONS] >> strip_tac >>
 `∃access size_op. mem_read_ops src = SOME access ∧
    eval_operand access.iao_ofst u = SOME a ∧ access.iao_size = SOME size_op ∧
    eval_operand size_op u = SOME k` by
   (fs[mem_read_ops_def] >> metis_tac[]) >>
 `MEM src.inst_opcode [MLOAD; ILOAD; SHA3; MCOPY]` by fs[] >>
 drule_all cse_retained_memory_read_step >> simp[]
QED

Theorem avail_retained_head_no_conflict[local]:
 FLOOKUP (avail_remove_conflicts actx inst tbl) (ExprOp src.inst_opcode args) =
   SOME (src::rest) ∧
 root_effects (ExprOp src.inst_opcode args) ≠ empty_effects ⇒
 ¬avail_loc_conflict actx inst src
Proof
 simp[avail_remove_conflicts_lookup] >> rpt strip_tac >> gvs[] >>
 fs[avail_loc_conflict_def, avail_loc_spaces_def, pairTheory.UNCURRY,
    pred_setTheory.DISJOINT_ALT, avail_loc_effects_def] >>
 metis_tac[]
QED

Theorem avail_retained_query_pre[local]:
 ¬is_pseudo i.inst_opcode ∧ ¬is_terminator i.inst_opcode ∧
 ¬avail_nonidempotent i.inst_opcode ∧ i.inst_opcode ≠ ASSIGN ∧
 s.vs_labels = t.vs_labels ∧ s.vs_call_ctx = t.vs_call_ctx ∧
 (i.inst_opcode = RETURNDATACOPY ⇒ s.vs_returndata = t.vs_returndata) ∧
 inst_wf i ∧ avail_aligned cr t (ExprOp i.inst_opcode args) i ∧
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args ∧
 step_inst fuel ctx i t = OK out ⇒
 ∃j v. inst_wf j ∧ j.inst_opcode = i.inst_opcode ∧ j.inst_outputs = i.inst_outputs ∧
     MAP (λop. eval_operand op s) j.inst_operands =
       MAP (λop. eval_operand op t) j.inst_operands ∧
     avail_aligned cr s (ExprOp i.inst_opcode args) j ∧
     step_inst fuel ctx j s = OK v ∧ step_inst fuel ctx j t = OK out
Proof
 strip_tac >> drule_all cse_query_operands_closed >>
 disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
 `j.inst_opcode ≠ INVOKE ∧ ¬is_alloca_op j.inst_opcode` by
   (fs[] >> Cases_on `i.inst_opcode` >>
    gvs[avail_nonidempotent_def, is_nonidempotent_def, is_alloca_op_def]) >>
 `step_inst_base j t = OK out` by fs[step_inst_non_invoke] >>
 `∃v. step_inst_base j s = OK v` by
   (irule cse_query_base_success >> simp[] >> qexistsl [`t`, `out`] >> simp[]) >>
 qexistsl [`j`, `v`] >> simp[step_inst_non_invoke] >>
 fs[avail_aligned_def]
QED

Theorem cse_retained_singleton_replay[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬is_alloca_op inst.inst_opcode ∧ ¬is_terminator inst.inst_opcode ∧
 step_inst n ctx inst s = OK t ∧
 FLOOKUP (avail_remove_conflicts actx inst tbl) (ExprOp src.inst_opcode args) =
   SOME (src::rest) ∧
 inst_wf j ∧ j.inst_opcode = src.inst_opcode ∧ j.inst_outputs = [y] ∧
 ¬is_pseudo j.inst_opcode ∧ ¬is_terminator j.inst_opcode ∧
 ¬avail_nonidempotent j.inst_opcode ∧ j.inst_opcode ≠ ASSIGN ∧
 MAP (λop. eval_operand op s) j.inst_operands =
   MAP (λop. eval_operand op (t with vs_inst_idx := k)) j.inst_operands ∧
 (¬is_commutative src.inst_opcode ⇒
   MAP (λop. eval_operand op u) src.inst_operands =
   MAP (λop. eval_operand op s) j.inst_operands) ∧
 step_inst fuel ctx j s = OK v ∧ step_inst fuel ctx j (t with vs_inst_idx := k) = OK w ⇒
 lookup_var y w = lookup_var y v
Proof
 strip_tac >>
 `¬is_alloca_op j.inst_opcode` by
   (Cases_on `j.inst_opcode` >> gvs[is_alloca_op_def, avail_nonidempotent_def]) >>
 `DISJOINT (root_effects (ExprOp src.inst_opcode args))
    (write_effects inst.inst_opcode DIFF avail_loc_effects)` by
   fs[avail_remove_conflicts_lookup] >>
 drule cse_nonlocation_writes >> strip_tac >>
 qpat_assum `step_inst n ctx inst s = OK t` (mp_tac o MATCH_MP cse_step_fixed_observation) >>
 simp[cse_fixed_observation_def] >> strip_tac >>
 `MEM src.inst_opcode [MLOAD; ILOAD; SHA3; SLOAD; TLOAD] ⇒
    ¬avail_loc_conflict actx inst src` by
   (strip_tac >> drule avail_retained_head_no_conflict >>
    gvs[root_effects_def, read_effects_def, write_effects_def, empty_effects_def]) >>
 mp_tac (Q.INST [`ctx` |-> `ctx`, `inst` |-> `j`, `src` |-> `j`,
                 `m` |-> `fuel`, `n` |-> `fuel`, `u` |-> `s`,
                 `s` |-> `t with vs_inst_idx := k`, `v` |-> `v`,
                 `t` |-> `w`, `x` |-> `y`] cse_singleton_footprint_replay) >>
 impl_tac >| [ALL_TAC, simp[]] >>
 simp[] >>
 rpt conj_tac
 >- (strip_tac >> rpt gen_tac >> strip_tac >>
     `¬is_commutative src.inst_opcode` by gvs[is_commutative_def] >>
     `MAP (λop. eval_operand op u) src.inst_operands = [SOME a]` by
       (qpat_assum `¬is_commutative _ ⇒ _` drule >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
        simp[] >> metis_tac[]) >>
     `mload (w2n a) s = mload (w2n a) t` by
       (irule cse_location_mload_step >>
        qexistsl [`actx`, `ctx`, `n`, `inst`, `src`, `u`] >> fs[]) >>
     fs[mload_def])
 >- (rpt strip_tac >> `¬is_commutative src.inst_opcode` by gvs[is_commutative_def] >>
     rename1 `_ = [SOME a; SOME len]` >>
     `MAP (λop. eval_operand op u) src.inst_operands = [SOME a; SOME len]` by
       (qpat_assum `¬is_commutative _ ⇒ _` drule >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
        simp[] >> metis_tac[]) >>
     `read_memory (w2n a) (w2n len) s = read_memory (w2n a) (w2n len) t` by
       (mp_tac (Q.INST [`actx` |-> `actx`, `ctx` |-> `ctx`, `inst` |-> `inst`,
                        `fuel` |-> `n`, `src` |-> `src`, `u` |-> `u`,
                        `a` |-> `a`, `k` |-> `len`, `dst` |-> `0w`,
                        `s` |-> `s`, `t` |-> `t`] cse_location_sized_read_step) >>
        fs[]) >>
     fs[read_memory_def])
 >- (rpt strip_tac >> `¬is_commutative src.inst_opcode` by gvs[is_commutative_def] >>
     `MAP (λop. eval_operand op u) src.inst_operands = [SOME a]` by
       (qpat_assum `¬is_commutative _ ⇒ _` drule >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
        simp[] >> metis_tac[]) >>
     `¬avail_loc_conflict actx inst src` by fs[] >>
     drule_all cse_location_slot_read_step >> simp[sload_def, contract_storage_def] >>
     metis_tac[])
 >- (rpt strip_tac >> `¬is_commutative src.inst_opcode` by gvs[is_commutative_def] >>
     `MAP (λop. eval_operand op u) src.inst_operands = [SOME a]` by
       (qpat_assum `¬is_commutative _ ⇒ _` drule >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
        simp[] >> metis_tac[]) >>
     `¬avail_loc_conflict actx inst src` by fs[] >>
     drule_all cse_location_slot_read_step >> simp[tload_def, contract_transient_def] >>
     metis_tac[])
 >- (rpt strip_tac >> metis_tac[cse_step_balance_account_frame])
 >- (rpt strip_tac >> metis_tac[cse_step_extcode_frame])
 >- (strip_tac >> metis_tac[write_effects_sound_immutables])
 >- (strip_tac >> metis_tac[write_effects_sound_returndata])
 >> strip_tac >> metis_tac[cse_step_fmp_frame]
QED

Theorem cse_retained_zero_store_slots[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬avail_loc_conflict actx inst src ∧ step_inst fuel ctx inst s = OK t ∧
 MAP (λop. eval_operand op u) src.inst_operands = [SOME a; SOME w] ⇒
 (src.inst_opcode = SSTORE ⇒ sload a t = sload a s) ∧
 (src.inst_opcode = TSTORE ⇒ tload a t = tload a s)
Proof
 simp[listTheory.MAP_EQ_CONS] >> strip_tac >> fs[] >>
 rename1 `src.inst_operands = [slot_op; value_op]` >>
 conj_tac >> strip_tac
 >- (mp_tac (Q.INST [`space` |-> `AddrSp_Storage`, `load` |-> `SLOAD`,
                     `store` |-> `SSTORE`, `eff` |-> `Eff_STORAGE`,
                     `slot_op` |-> `slot_op`, `x` |-> `a`] cse_retained_slot_step) >>
     simp[le_read_address_def, wordsTheory.n2w_w2n] >> metis_tac[]) >>
 mp_tac (Q.INST [`space` |-> `AddrSp_Transient`, `load` |-> `TLOAD`,
                 `store` |-> `TSTORE`, `eff` |-> `Eff_TRANSIENT`,
                 `slot_op` |-> `slot_op`, `x` |-> `a`] cse_retained_slot_step) >>
 simp[le_read_address_def, wordsTheory.n2w_w2n] >> metis_tac[]
QED

Theorem cse_retained_zero_replay[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬is_alloca_op inst.inst_opcode ∧ ¬is_terminator inst.inst_opcode ∧
 step_inst n ctx inst s = OK t ∧
 FLOOKUP (avail_remove_conflicts actx inst tbl) (ExprOp src.inst_opcode args) =
   SOME (src::rest) ∧
 inst_wf j ∧ j.inst_opcode = src.inst_opcode ∧ j.inst_outputs = [] ∧
 ¬is_pseudo j.inst_opcode ∧ ¬is_terminator j.inst_opcode ∧
 ¬avail_nonidempotent j.inst_opcode ∧ j.inst_opcode ≠ ASSIGN ∧
 MAP (λop. eval_operand op s) j.inst_operands =
   MAP (λop. eval_operand op (t with vs_inst_idx := k)) j.inst_operands ∧
 MAP (λop. eval_operand op u) src.inst_operands =
   MAP (λop. eval_operand op s) j.inst_operands ∧
 step_inst fuel ctx j s = OK s ∧ step_inst fuel ctx j (t with vs_inst_idx := k) = OK out ⇒
 out = t with vs_inst_idx := k
Proof
 strip_tac >>
 `src.inst_opcode ≠ INVOKE` by (strip_tac >> gvs[avail_nonidempotent_def, is_nonidempotent_def]) >>
 `j.inst_opcode ≠ INVOKE` by metis_tac[] >>
 `step_inst_base j s = OK s ∧ step_inst_base j (t with vs_inst_idx := k) = OK out` by
   fs[step_inst_non_invoke] >>
 `MEM src.inst_opcode
    [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY; DLOADBYTES;
     CODECOPY; EXTCODECOPY; MCOPY; SSTORE; TSTORE; NOP; ASSERT; ASSERT_UNREACHABLE]` by
   (qpat_x_assum `inst_wf j` mp_tac >> Cases_on `src.inst_opcode` >>
    gvs[is_pseudo_def, is_terminator_def, avail_nonidempotent_def, is_nonidempotent_def] >>
    simp[inst_wf_def]) >>
 Cases_on `src.inst_opcode = NOP`
 >- (gvs[] >> cseReplayLib.selected_base_tac >> gvs[]) >>
 Cases_on `src.inst_opcode = ASSERT ∨ src.inst_opcode = ASSERT_UNREACHABLE`
 >- (irule cse_selected_assert_identity >> qexists_tac `j` >> fs[]) >>
 `¬avail_loc_conflict actx inst src` by
   (drule avail_retained_head_no_conflict >>
    gvs[root_effects_def, read_effects_def, write_effects_def, empty_effects_def]) >>
 `∀a w. MAP (λop. eval_operand op s) j.inst_operands = [SOME a; SOME w] ⇒
   (src.inst_opcode = SSTORE ⇒ sload a (t with vs_inst_idx := k) = sload a s) ∧
   (src.inst_opcode = TSTORE ⇒ tload a (t with vs_inst_idx := k) = tload a s)` by
   (rpt strip_tac >>
    `MAP (λop. eval_operand op u) src.inst_operands = [SOME a; SOME w]` by metis_tac[] >>
    drule_all cse_retained_zero_store_slots >>
    simp[sload_def, tload_def, contract_storage_def, contract_transient_def]) >>
 Cases_on `src.inst_opcode = SSTORE`
 >- (irule cse_selected_SSTORE_slot_replay >>
     qexistsl [`j`, `j`, `s`, `s`] >> simp[]) >>
 Cases_on `src.inst_opcode = TSTORE`
 >- (irule cse_selected_TSTORE_slot_replay >>
     qexistsl [`j`, `j`, `s`, `s`] >> simp[]) >>
 `MEM src.inst_opcode
   [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY;
    DLOADBYTES; CODECOPY; EXTCODECOPY; MCOPY]` by fs[] >>
 `∀off len. MEM (off,len) (source_memory_write_ranges j s) ⇒
   read_memory off len (t with vs_inst_idx := k) = read_memory off len s ∧
   off + len ≤ LENGTH t.vs_memory` by
   (rpt strip_tac >>
    `MEM (off,len) (source_memory_write_ranges src u)` by
      metis_tac[cse_direct_write_ranges_congruent] >>
    drule_all cse_retained_direct_write_step >> simp[read_memory_def] >>
    `MEM j.inst_opcode
      [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY;
       DLOADBYTES; CODECOPY; EXTCODECOPY; MCOPY]` by fs[] >>
    drule_all cse_selected_write_extent >>
    qpat_assum `step_inst n ctx inst s = OK t`
      (mp_tac o MATCH_MP execMemoryLengthTheory.step_inst_memory_length) >>
    rpt strip_tac >> irule arithmeticTheory.LESS_EQ_TRANS >>
    qexists_tac `LENGTH s.vs_memory` >> fs[arithmeticTheory.ADD_COMM]) >>
 Cases_on `src.inst_opcode = MCOPY`
 >- (mp_tac (Q.INST [`src` |-> `j`, `inst` |-> `j`, `u` |-> `s`, `v` |-> `s`,
                      `s` |-> `t with vs_inst_idx := k`, `t` |-> `out`]
                cse_selected_MCOPY_replay) >>
     impl_tac >| [ALL_TAC, simp[]] >>
     simp[] >> rpt gen_tac >> disch_tac >>
     `MAP (λop. eval_operand op s) j.inst_operands = [SOME dst; SOME ofs; SOME sz]` by
       metis_tac[] >>
     `MAP (λop. eval_operand op u) src.inst_operands = [SOME dst; SOME ofs; SOME sz]` by
       metis_tac[] >>
     `read_memory (w2n ofs) (w2n sz) s = read_memory (w2n ofs) (w2n sz) t` by
       (mp_tac (Q.INST [`actx` |-> `actx`, `ctx` |-> `ctx`, `inst` |-> `inst`,
                        `fuel` |-> `n`, `src` |-> `src`, `u` |-> `u`,
                        `a` |-> `ofs`, `k` |-> `sz`, `dst` |-> `dst`,
                        `s` |-> `s`, `t` |-> `t`] cse_location_sized_read_step) >>
        simp[]) >>
     `MEM (w2n dst,w2n sz) (source_memory_write_ranges j s)` by
       (qpat_x_assum `MAP (λop. eval_operand op s) j.inst_operands = [SOME dst; SOME ofs; SOME sz]`
          mp_tac >>
        simp[listTheory.MAP_EQ_CONS] >> rpt strip_tac >>
        gvs[] >> simp[source_memory_write_ranges_def, sized_source_write_range_def] >>
        MAP_EVERY (fn tm => qpat_assum tm (fn th => rewrite_tac[GSYM th]))
          [`SOME dst = eval_operand _ s`, `SOME ofs = eval_operand _ s`,
           `SOME sz = eval_operand _ s`] >> simp[]) >>
     qpat_x_assum `∀off len. MEM (off,len) (source_memory_write_ranges j s) ⇒ _ ∧ _`
       drule >> fs[read_memory_def]) >>
 `DISJOINT (root_effects (ExprOp src.inst_opcode args))
    (write_effects inst.inst_opcode DIFF avail_loc_effects)` by
   fs[avail_remove_conflicts_lookup] >>
 drule cse_nonlocation_writes >> strip_tac >>
 qpat_assum `step_inst n ctx inst s = OK t` (mp_tac o MATCH_MP cse_step_fixed_observation) >>
 simp[cse_fixed_observation_def] >> strip_tac >>
 mp_tac (Q.INST [`src` |-> `j`, `inst` |-> `j`, `u` |-> `s`, `v` |-> `s`,
                 `s` |-> `t with vs_inst_idx := k`, `t` |-> `out`]
           cse_selected_memory_write_replay) >>
 simp[] >> impl_tac >| [ALL_TAC, simp[]] >>
 rpt conj_tac >> rpt strip_tac
 >- fs[]
 >- (qpat_assum `∀off len. MEM (off,len) (source_memory_write_ranges j s) ⇒ _ ∧ _`
       (fn th => mp_tac (Q.SPECL [`off`, `len`] th)) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> decide_tac)
 >- (fs[write_effects_def] >> metis_tac[write_effects_sound_immutables])
 >- (fs[read_effects_def] >> metis_tac[write_effects_sound_returndata])
 >> fs[read_effects_def] >> metis_tac[cse_step_extcode_frame]
QED

Theorem avail_live_source_operands[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP tbl (ExprOp src.inst_opcode args) = SOME xs ∧ MEM src xs ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 cse_live_run ctx fn fuel0 s0 events src u ⇒
 avail_aligned cr u (ExprOp src.inst_opcode args) src ∧
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr u) args
Proof
 strip_tac >>
 `∀ps. cse_static_trace fn ps ∧ LAST ps = (bb.bb_label,s.vs_inst_idx) ⇒
   ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `MEM src (fn_insts fn) ∧ avail_key_before fn cr (ExprOp src.inst_opcode args) src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `cse_table_point events (CseExec n bb s) (bb.bb_label,s.vs_inst_idx)` by
   simp[cse_table_point_def] >>
 drule_all avail_live_key_values >> simp[cse_phase_state_def] >> strip_tac >>
 fs[avail_table_ok_def, avail_member_aligned_def, cse_live_run_def, cse_last_run_def] >>
 metis_tac[]
QED

Theorem avail_key_idx_update[local]:
 MAP (avail_ref_opt cr (s with vs_inst_idx := k)) args =
 MAP (avail_ref_opt cr s) args
Proof
 simp[listTheory.MAP_EQ_f] >> Cases >> simp[avail_ref_opt_def, lookup_var_def] >>
 Cases_on `(cr n).inst_outputs` >> simp[] >>
 rename1 `(cr n).inst_outputs = y::ys` >> Cases_on `ys` >> simp[lookup_var_def]
QED

Theorem avail_retained_aligned_query[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP (avail_remove_conflicts (avail_cse_ctx fn) inst tbl) (ExprOp src.inst_opcode args) =
   SOME (src::rest) ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 ¬is_terminator inst.inst_opcode ∧ step_inst n ctx inst s = OK t ∧
 cse_live_run ctx fn fuel0 s0 events src u ∧
 inst_wf i ∧ avail_aligned cr (t with vs_inst_idx := k) (ExprOp src.inst_opcode args) i ∧
 step_inst fuel ctx i (t with vs_inst_idx := k) = OK v ⇒
 ¬is_alloca_op inst.inst_opcode ∧
 ∃j old. inst_wf j ∧ j.inst_opcode = src.inst_opcode ∧ j.inst_outputs = i.inst_outputs ∧
   ¬is_pseudo j.inst_opcode ∧ ¬is_terminator j.inst_opcode ∧
   ¬avail_nonidempotent j.inst_opcode ∧ j.inst_opcode ≠ ASSIGN ∧
   MAP (λop. eval_operand op s) j.inst_operands =
     MAP (λop. eval_operand op (t with vs_inst_idx := k)) j.inst_operands ∧
   avail_aligned cr s (ExprOp src.inst_opcode args) j ∧
   (¬is_commutative src.inst_opcode ⇒
     MAP (λop. eval_operand op u) src.inst_operands =
     MAP (λop. eval_operand op s) j.inst_operands) ∧
   step_inst fuel ctx j s = OK old ∧ step_inst fuel ctx j (t with vs_inst_idx := k) = OK v
Proof
 strip_tac >>
 `FLOOKUP tbl (ExprOp src.inst_opcode args) = SOME (src::rest)` by
   fs[avail_remove_conflicts_lookup] >>
 `MEM src (src::rest)` by simp[] >>
 `¬is_pseudo src.inst_opcode ∧ ¬is_terminator src.inst_opcode ∧
   ¬avail_nonidempotent src.inst_opcode ∧ src.inst_opcode ≠ ASSIGN` by
   (fs[avail_table_ok_def] >>
    qpat_x_assum `∀key xs src. FLOOKUP tbl key = SOME xs ∧ MEM src xs ⇒ MEM src _ ∧ _`
      (qspecl_then [`ExprOp src.inst_opcode args`, `src::rest`, `src`] mp_tac) >>
    simp[]) >>
 drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >>
    metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 `¬is_alloca_op inst.inst_opcode` by fs[listTheory.EVERY_MEM] >>
 drule_all avail_live_source_operands >> strip_tac >>
 drule_all avail_table_key_step_values >> strip_tac >>
 qpat_assum `step_inst n ctx inst s = OK t`
   (mp_tac o MATCH_MP cse_step_fixed_observation) >>
 simp[cse_fixed_observation_def] >> strip_tac >>
 `src.inst_opcode = RETURNDATACOPY ⇒ s.vs_returndata = t.vs_returndata` by
   (`DISJOINT (root_effects (ExprOp src.inst_opcode args))
      (write_effects inst.inst_opcode DIFF avail_loc_effects)` by
      fs[avail_remove_conflicts_lookup] >>
    drule cse_nonlocation_writes >> strip_tac >>
    strip_tac >> fs[read_effects_def] >>
    metis_tac[write_effects_sound_returndata]) >>
 `i.inst_opcode = src.inst_opcode` by fs[avail_aligned_def] >>
 `MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr (t with vs_inst_idx := k)) args` by
   simp[avail_key_idx_update] >>
 `∃j old. inst_wf j ∧ j.inst_opcode = i.inst_opcode ∧ j.inst_outputs = i.inst_outputs ∧
   MAP (λop. eval_operand op s) j.inst_operands =
     MAP (λop. eval_operand op (t with vs_inst_idx := k)) j.inst_operands ∧
   avail_aligned cr s (ExprOp src.inst_opcode args) j ∧
   step_inst fuel ctx j s = OK old ∧ step_inst fuel ctx j (t with vs_inst_idx := k) = OK v` by
   (mp_tac (Q.INST [`s` |-> `s`, `t` |-> `t with vs_inst_idx := k`,
                    `i` |-> `i`, `fuel` |-> `fuel`, `ctx` |-> `ctx`,
                    `out` |-> `v`, `cr` |-> `cr`, `args` |-> `args`]
              avail_retained_query_pre) >> simp[]) >>
 `¬is_commutative src.inst_opcode ⇒
    MAP (λop. eval_operand op u) src.inst_operands =
    MAP (λop. eval_operand op s) j.inst_operands` by
   (fs[avail_aligned_def] >> metis_tac[]) >>
 simp[] >> qexistsl [`j`, `old`] >> fs[]
QED

Theorem avail_retained_singleton_query[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP (avail_remove_conflicts (avail_cse_ctx fn) inst tbl) (ExprOp src.inst_opcode args) =
   SOME (src::rest) ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 ¬is_terminator inst.inst_opcode ∧ step_inst n ctx inst s = OK t ∧
 cse_live_run ctx fn fuel0 s0 events src u ∧
 (∀fuel i y v.
    inst_wf i ∧ i.inst_outputs = [y] ∧ avail_aligned cr s (ExprOp src.inst_opcode args) i ∧
    step_inst fuel ctx i s = OK v ⇒ lookup_var y v = SOME w) ⇒
 ∀fuel i y v.
   inst_wf i ∧ i.inst_outputs = [y] ∧
   avail_aligned cr (t with vs_inst_idx := k) (ExprOp src.inst_opcode args) i ∧
   step_inst fuel ctx i (t with vs_inst_idx := k) = OK v ⇒ lookup_var y v = SOME w
Proof
 strip_tac >> rpt gen_tac >> strip_tac >>
 drule_all avail_retained_aligned_query >> strip_tac >>
 `j.inst_outputs = [y] ∧ lookup_var y old = SOME w` by metis_tac[] >>
 `∀v. bp_get_ptrs (avail_cse_ctx fn).ac_bp v = []` by
   (irule avail_cse_ctx_empty >> simp[]) >>
 mp_tac (Q.INST [`actx` |-> `avail_cse_ctx fn`, `inst` |-> `inst`,
                 `n` |-> `n`, `ctx` |-> `ctx`, `s` |-> `s`, `t` |-> `t`,
                 `tbl` |-> `tbl`, `src` |-> `src`, `args` |-> `args`,
                 `rest` |-> `rest`, `j` |-> `j`, `y` |-> `y`,
                 `k` |-> `k`, `u` |-> `u`, `fuel` |-> `fuel`,
                 `v` |-> `old`, `w` |-> `v`] cse_retained_singleton_replay) >>
 simp[]
QED

Theorem avail_retained_zero_query[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP (avail_remove_conflicts (avail_cse_ctx fn) inst tbl) (ExprOp src.inst_opcode args) =
   SOME (src::rest) ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 ¬is_terminator inst.inst_opcode ∧ step_inst n ctx inst s = OK t ∧
 cse_live_run ctx fn fuel0 s0 events src u ∧
 (∀fuel i v.
    inst_wf i ∧ i.inst_outputs = [] ∧ avail_aligned cr s (ExprOp src.inst_opcode args) i ∧
    step_inst fuel ctx i s = OK v ⇒ v = s) ⇒
 ∀fuel i v.
   inst_wf i ∧ i.inst_outputs = [] ∧
   avail_aligned cr (t with vs_inst_idx := k) (ExprOp src.inst_opcode args) i ∧
   step_inst fuel ctx i (t with vs_inst_idx := k) = OK v ⇒ v = t with vs_inst_idx := k
Proof
 strip_tac >> rpt gen_tac >> strip_tac >>
 drule_all avail_retained_aligned_query >> strip_tac >>
 `j.inst_outputs = [] ∧ old = s` by metis_tac[] >>
 `¬is_commutative src.inst_opcode` by metis_tac[cse_zero_not_commutative] >>
 `∀v. bp_get_ptrs (avail_cse_ctx fn).ac_bp v = []` by
   (irule avail_cse_ctx_empty >> simp[]) >>
 mp_tac (Q.INST [`actx` |-> `avail_cse_ctx fn`, `inst` |-> `inst`,
                 `n` |-> `n`, `ctx` |-> `ctx`, `s` |-> `s`, `t` |-> `t`,
                 `tbl` |-> `tbl`, `src` |-> `src`, `args` |-> `args`,
                 `rest` |-> `rest`, `j` |-> `j`,
                 `k` |-> `k`, `u` |-> `u`, `fuel` |-> `fuel`,
                 `out` |-> `v`] cse_retained_zero_replay) >>
 simp[]
QED

Theorem avail_retained_singleton_row[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_table_ok fn cr tbl (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP (avail_remove_conflicts (avail_cse_ctx fn) inst tbl) key = SOME xs ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 ¬is_terminator inst.inst_opcode ∧ step_inst n ctx inst s = OK t ∧
 (∀fuel i y v.
    inst_wf i ∧ i.inst_outputs = [y] ∧ avail_aligned cr s key i ∧
    step_inst fuel ctx i s = OK v ⇒ lookup_var y v = SOME w) ∧
 (∀src. MEM src xs ⇒
    ∃u y. cse_live_run ctx fn fuel0 s0 events src u ∧
          src.inst_outputs = [y] ∧ lookup_var y s = SOME w) ⇒
 (∀fuel i y v.
   inst_wf i ∧ i.inst_outputs = [y] ∧
   avail_aligned cr (t with vs_inst_idx := k) key i ∧
   step_inst fuel ctx i (t with vs_inst_idx := k) = OK v ⇒ lookup_var y v = SOME w) ∧
 ∀src. MEM src xs ⇒
   ∃u y. cse_live_run ctx fn fuel0 s0 (events ++ [CseStep n bb inst s t]) src u ∧
         src.inst_outputs = [y] ∧ lookup_var y (t with vs_inst_idx := k) = SOME w
Proof
 strip_tac >>
 `FLOOKUP tbl key = SOME xs` by fs[avail_remove_conflicts_lookup] >>
 Cases_on `xs`
 >- (fs[avail_table_ok_def] >> metis_tac[]) >>
 rename1 `FLOOKUP tbl key = SOME (head::rest)` >>
 `∀src. MEM src (head::rest) ⇒ MEM src (fn_insts fn) ∧ ∃args. key = ExprOp src.inst_opcode args` by
   (rpt strip_tac >> fs[avail_table_ok_def] >>
    qpat_x_assum `∀key xs src. FLOOKUP tbl key = SOME xs ∧ MEM src xs ⇒ MEM src _ ∧ _`
      (qspecl_then [`key`, `head::rest`, `src`] mp_tac) >>
    simp[]) >>
 `MEM head (head::rest)` by simp[] >>
 `∃args. key = ExprOp head.inst_opcode args` by metis_tac[] >>
 gvs[] >>
 conj_tac
 >- (`∃u. cse_live_run ctx fn fuel0 s0 events head u` by metis_tac[] >>
     mp_tac (Q.INST [`fn` |-> `fn`, `cr` |-> `cr`, `tbl` |-> `tbl`,
                     `bb` |-> `bb`, `s` |-> `s`, `t` |-> `t`, `k` |-> `k`,
                     `src` |-> `head`, `args` |-> `args`, `rest` |-> `rest`,
                     `ctx` |-> `ctx`, `fuel0` |-> `fuel0`, `s0` |-> `s0`,
                     `events` |-> `events`, `n` |-> `n`, `inst` |-> `inst`,
                     `u` |-> `u`, `w` |-> `w`] avail_retained_singleton_query) >>
     simp[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
 `ssa_form fn` by fs[cse_reachable_wf_ssa_def] >>
 drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >>
    metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 gen_tac >> disch_tac >>
 `MEM src (fn_insts fn)` by metis_tac[] >>
 `∃u y. cse_live_run ctx fn fuel0 s0 events src u ∧
        src.inst_outputs = [y] ∧ lookup_var y s = SOME w` by metis_tac[] >>
 mp_tac (Q.INST [`fn` |-> `fn`, `src` |-> `src`, `inst` |-> `inst`,
                 `ctx` |-> `ctx`, `fuel0` |-> `fuel0`, `s0` |-> `s0`,
                 `events` |-> `events`, `n` |-> `n`, `bb` |-> `bb`,
                 `s` |-> `s`, `t` |-> `t`] cse_live_run_step) >>
 impl_tac >- (simp[] >> qexists_tac `u` >> simp[]) >>
 disch_then (qx_choose_then `active` assume_tac) >>
 qexistsl [`active`, `y`] >> simp[] >>
 mp_tac (Q.INST [`fn` |-> `fn`, `cr` |-> `cr`, `tbl` |-> `tbl`,
                 `bb` |-> `bb`, `s` |-> `s`, `t` |-> `t`, `k` |-> `k`,
                 `key` |-> `ExprOp head.inst_opcode args`, `xs` |-> `head::rest`,
                 `src` |-> `src`, `ctx` |-> `ctx`, `fuel0` |-> `fuel0`,
                 `s0` |-> `s0`, `events` |-> `events`, `n` |-> `n`,
                 `inst` |-> `inst`, `y` |-> `y`, `w` |-> `w`]
           avail_table_source_value_step) >>
 simp[] >> impl_tac
 >- (rpt gen_tac >>
     qpat_assum `∀fuel i y v. inst_wf i ∧ _ ⇒ lookup_var y v = SOME w`
       (qspecl_then [`fuel`, `i`, `y`, `v`] ACCEPT_TAC)) >>
 simp[]
QED

Theorem avail_table_holds_step:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_table_ok fn cr ae (bb.bb_label,s.vs_inst_idx) ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 ¬is_terminator inst.inst_opcode ∧ step_inst n ctx inst s = OK t ⇒
 avail_table_holds ctx fn cr (avail_remove_conflicts (avail_cse_ctx fn) inst ae)
   fuel0 s0 (events ++ [CseStep n bb inst s t]) (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
 strip_tac >>
 `avail_table_holds ctx fn cr ae fuel0 s0 events s` by
   (fs[avail_table_ok_def] >>
    qpat_x_assum `∀ctx fuel0 s0 events ph. _`
      (qspecl_then [`ctx`, `fuel0`, `s0`, `events`, `CseExec n bb s`] mp_tac) >>
    simp[cse_table_point_def, cse_phase_state_def]) >>
 simp[Once avail_table_holds_def] >> rpt gen_tac >> disch_tac >>
 `FLOOKUP ae key = SOME xs` by fs[avail_remove_conflicts_lookup] >>
 qpat_x_assum `avail_table_holds ctx fn cr ae fuel0 s0 events s`
   (qspecl_then [`key`, `xs`] mp_tac o REWRITE_RULE [avail_table_holds_def]) >>
 simp[] >> strip_tac
 >- (disj1_tac >> qexists_tac `w` >>
     mp_tac (Q.INST [`fn` |-> `fn`, `cr` |-> `cr`, `tbl` |-> `ae`,
                     `bb` |-> `bb`, `s` |-> `s`, `t` |-> `t`,
                     `k` |-> `SUC s.vs_inst_idx`, `key` |-> `key`, `xs` |-> `xs`,
                     `ctx` |-> `ctx`, `fuel0` |-> `fuel0`, `s0` |-> `s0`,
                     `events` |-> `events`, `n` |-> `n`, `inst` |-> `inst`,
                     `w` |-> `w`] avail_retained_singleton_row) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
 disj2_tac >>
 `xs ≠ []` by (fs[avail_table_ok_def] >> metis_tac[]) >>
 Cases_on `xs` >> fs[] >> rename1 `FLOOKUP ae key = SOME (head::rest)` >>
 `∀src. MEM src (head::rest) ⇒ MEM src (fn_insts fn) ∧ ∃args. key = ExprOp src.inst_opcode args` by
   (rpt strip_tac >> fs[avail_table_ok_def] >>
    qpat_x_assum `∀key xs src. FLOOKUP ae key = SOME xs ∧ MEM src xs ⇒ MEM src _ ∧ _`
      (qspecl_then [`key`, `head::rest`, `src`] mp_tac) >> fs[]) >>
 `MEM head (head::rest)` by simp[] >>
 `∃args. key = ExprOp head.inst_opcode args` by metis_tac[] >>
 conj_tac
 >- (gvs[] >>
     `∃u. cse_live_run ctx fn fuel0 s0 events head u` by metis_tac[] >>
     mp_tac (Q.INST [`fn` |-> `fn`, `cr` |-> `cr`, `tbl` |-> `ae`,
                     `bb` |-> `bb`, `s` |-> `s`, `t` |-> `t`,
                     `k` |-> `SUC s.vs_inst_idx`, `src` |-> `head`, `args` |-> `args`,
                     `rest` |-> `rest`, `ctx` |-> `ctx`, `fuel0` |-> `fuel0`,
                     `s0` |-> `s0`, `events` |-> `events`, `n` |-> `n`,
                     `inst` |-> `inst`, `u` |-> `u`] avail_retained_zero_query) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
 `ssa_form fn` by fs[cse_reachable_wf_ssa_def] >>
 drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >>
    metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 gen_tac >> disch_tac >> conj_tac
 >- (fs[] >> metis_tac[]) >>
 `MEM src (fn_insts fn) ∧
   ∃u. cse_live_run ctx fn fuel0 s0 events src u ∧
       u.vs_call_ctx = s.vs_call_ctx ∧
       (src.inst_opcode = RETURNDATACOPY ⇒ u.vs_returndata = s.vs_returndata)` by
   metis_tac[listTheory.MEM] >>
 qpat_assum `step_inst n ctx inst s = OK t`
   (mp_tac o MATCH_MP cse_step_fixed_observation) >>
 simp[cse_fixed_observation_def] >> strip_tac >>
 `src.inst_opcode = RETURNDATACOPY ⇒ s.vs_returndata = t.vs_returndata` by
   (`DISJOINT (root_effects (ExprOp head.inst_opcode args))
      (write_effects inst.inst_opcode DIFF avail_loc_effects)` by
      fs[avail_remove_conflicts_lookup] >>
    drule cse_nonlocation_writes >> strip_tac >>
    `src.inst_opcode = head.inst_opcode` by metis_tac[avail_expr_11, listTheory.MEM] >>
    strip_tac >>
    `Eff_RETURNDATA ∈ read_effects head.inst_opcode` by metis_tac[read_effects_def, pred_setTheory.IN_SING] >>
    `¬is_alloca_op inst.inst_opcode` by
      (qpat_assum `EVERY (λi. ¬is_alloca_op i.inst_opcode) _`
        (qspec_then `inst` mp_tac o SIMP_RULE (srw_ss()) [listTheory.EVERY_MEM]) >> simp[]) >>
    ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule write_effects_sound_returndata >>
    qexistsl_tac [`ctx`, `n`, `inst`] >> simp[]) >>
 qexists_tac `if src = inst then s else u` >>
 conj_tac >- (irule cse_live_run_step_input >> simp[]) >>
 Cases_on `src = inst` >> fs[]
QED

Theorem avail_kept_phi_source[local]:
 cse_reachable_wf_ssa fn ∧ MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode ∧
 MEM bb fn.fn_blocks ∧ eval_phis s bb.bb_instructions = OK t ∧
 cse_live_run ctx fn fuel0 s0 events src u ⇒
 cse_live_run ctx fn fuel0 s0 (events ++ [CsePhi n bb s t]) src u ∧
 ∀x. MEM x src.inst_outputs ⇒
   lookup_var x (t with vs_inst_idx := k) = lookup_var x s
Proof
 strip_tac >>
 `ssa_form fn ∧ src.inst_opcode ≠ PHI` by
   (fs[cse_reachable_wf_ssa_def] >> strip_tac >> gvs[is_pseudo_def]) >>
 drule_all cse_live_run_phi >> simp[lookup_var_def]
QED

Theorem avail_table_holds_phi[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 cse_prefix ctx fn fuel0 s0 pre (CseRun (SUC n) s) ∧
 lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ∧
 eval_phis s bb.bb_instructions = OK t ∧
 cse_table_point pre (CseRun (SUC n) s) p ∧ avail_table_ok fn cr older p ∧
 (∀key xs. FLOOKUP tbl key = SOME xs ⇒
    xs ≠ [] ∧ ∃ys. FLOOKUP older key = SOME ys ∧ (∀src. MEM src xs ⇒ MEM src ys)) ∧
 (∀key xs src ps. FLOOKUP tbl key = SOME xs ∧ MEM src xs ∧ cse_static_trace fn ps ∧
    LAST ps = (bb.bb_label,phi_prefix_length bb.bb_instructions) ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id) ⇒
 avail_table_holds ctx fn cr tbl fuel0 s0 (pre ++ [CsePhi n bb s t])
   (t with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
 strip_tac >>
 `avail_table_holds ctx fn cr older fuel0 s0 pre s` by
   (fs[avail_table_ok_def] >>
    qpat_x_assum `∀ctx fuel0 s0 events ph. _` (qspecl_then
      [`ctx`, `fuel0`, `s0`, `pre`, `CseRun (SUC n) s`] mp_tac) >>
    simp[cse_phase_state_def]) >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 qabbrev_tac `s' = t with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
 qabbrev_tac `events = pre ++ [CsePhi n bb s t]` >>
 `cse_prefix ctx fn fuel0 s0 events (CseExec n bb s') ∧
  cse_table_point events (CseExec n bb s') (bb.bb_label,phi_prefix_length bb.bb_instructions)` by
   simp[Abbr `events`, Abbr `s'`, cse_prefix_phi_extend, cse_table_point_def] >>
 `s' = s with <|vs_vars := s'.vs_vars; vs_inst_idx := s'.vs_inst_idx|>` by
   (drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
    simp[Abbr `s'`] >>
    disch_then (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
 simp[avail_table_holds_def] >> rpt strip_tac >>
 `xs ≠ [] ∧ ∃ys. FLOOKUP older key = SOME ys ∧ (∀src. MEM src xs ⇒ MEM src ys)` by metis_tac[] >>
 namedCases_on `xs` ["", "h tail"] >> gvs[] >>
 `FLOOKUP older key = SOME ys ∧ MEM h ys` by metis_tac[listTheory.MEM] >>
 `MEM h (fn_insts fn) ∧ ¬is_pseudo h.inst_opcode ∧ h.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator h.inst_opcode ∧ ¬avail_nonidempotent h.inst_opcode ∧
  (∃args. key = ExprOp h.inst_opcode args) ∧ avail_key_before fn cr key h.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `∀src u. MEM src (h::tail) ∧ cse_live_run ctx fn fuel0 s0 pre src u ⇒
    cse_live_run ctx fn fuel0 s0 events src u ∧
    ∀x. MEM x src.inst_outputs ⇒ lookup_var x s' = lookup_var x s` by
   (rpt strip_tac >>
    `MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode` by
      (fs[avail_table_ok_def] >> metis_tac[]) >>
    fs[Abbr `events`, Abbr `s'`] >> metis_tac[avail_kept_phi_source]) >>
 `∃u. cse_live_run ctx fn fuel0 s0 pre h u` by
   (fs[avail_table_holds_def] >> metis_tac[]) >>
 `cse_live_run ctx fn fuel0 s0 events h u` by metis_tac[listTheory.MEM] >>
 `MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr s') args` by
   (`MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr u) args` by
      (mp_tac (Q.INST [`ph` |-> `CseRun (SUC n) s`, `events` |-> `pre`,
                       `src` |-> `h`, `opc` |-> `h.inst_opcode`] avail_live_key_values) >>
       simp[cse_phase_state_def] >>
       fs[avail_table_ok_def] >> metis_tac[]) >>
    `MAP (avail_ref_opt cr s') args = MAP (avail_ref_opt cr u) args` by
      (mp_tac (Q.INST [`ph` |-> `CseExec n bb s'`, `src` |-> `h`,
                       `p` |-> `(bb.bb_label,phi_prefix_length bb.bb_instructions)`,
                       `opc` |-> `h.inst_opcode`] avail_live_key_values) >>
       simp[cse_phase_state_def] >> metis_tac[listTheory.MEM]) >>
    simp[]) >>
 `FLOOKUP older (ExprOp h.inst_opcode args) = SOME ys` by metis_tac[] >>
 qpat_x_assum `avail_table_holds _ _ _ _ _ _ _ _` mp_tac >>
 simp[avail_table_holds_def] >>
 disch_then (qspecl_then [`ExprOp h.inst_opcode args`, `ys`] mp_tac) >> simp[] >>
 `∀i fuel t'. inst_wf i ∧ avail_aligned cr s' (ExprOp h.inst_opcode args) i ∧
    step_inst fuel ctx i s' = OK t' ⇒
    ∃j v. inst_wf j ∧ j.inst_outputs = i.inst_outputs ∧
          avail_aligned cr s (ExprOp h.inst_opcode args) j ∧ step_inst fuel ctx j s = OK v ∧
          (∀y. i.inst_outputs = [y] ⇒ lookup_var y v = lookup_var y t') ∧
          (i.inst_outputs = [] ∧ v = s ⇒ t' = s')` by
   (rpt strip_tac >> `i.inst_opcode = h.inst_opcode` by fs[avail_aligned_def] >>
    mp_tac cse_query_replay_vars >> fs[listTheory.MAP_EQ_f]) >>
 strip_tac
 >- (disj1_tac >> qexists_tac `w` >> conj_tac
     >- (rpt strip_tac >>
         rename1 `step_inst fuel ctx i s' = OK query` >>
         qpat_x_assum `∀i fuel t'. _` (qspecl_then [`i`, `fuel`, `query`] mp_tac) >>
         simp[] >> metis_tac[]) >>
     rpt strip_tac >> metis_tac[listTheory.MEM]) >>
 disj2_tac >> conj_tac
 >- (rpt strip_tac >>
     rename1 `step_inst fuel ctx i s' = OK query` >>
     qpat_x_assum `∀i fuel t'. _` (qspecl_then [`i`, `fuel`, `query`] mp_tac) >>
     simp[] >> metis_tac[]) >>
 rpt strip_tac >>
 `s'.vs_call_ctx = s.vs_call_ctx ∧ s'.vs_returndata = s.vs_returndata` by
   (qpat_assum `s' = s with <|vs_vars := s'.vs_vars; vs_inst_idx := s'.vs_inst_idx|>` (fn th => ONCE_REWRITE_TAC[th]) >> simp[]) >>
 metis_tac[listTheory.MEM]
QED

Theorem avail_block_input_table_ok:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_cse_inv fn cr st ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
 k ≤ phi_prefix_length bb.bb_instructions ⇒
 avail_table_ok fn cr
   (avail_block_input (cfg_analyze fn) (fn_entry_label fn) st lbl) (lbl,k)
Proof
 strip_tac >> qabbrev_tac `tbl = avail_block_input (cfg_analyze fn) (fn_entry_label fn) st lbl` >>
 `∀key xs. FLOOKUP tbl key = SOME xs ⇒
    xs ≠ [] ∧ fn_entry_label fn ≠ SOME lbl ∧ cfg_preds_of (cfg_analyze fn) lbl ≠ [] ∧
    ∀pred. MEM pred (cfg_preds_of (cfg_analyze fn) lbl) ⇒
      ∃older ys db. FLOOKUP st.aw_outputs pred = SOME older ∧ FLOOKUP older key = SOME ys ∧
        (∀src. MEM src xs ⇒ MEM src ys) ∧ lookup_block pred fn.fn_blocks = SOME db ∧
        (∀key. key ∈ FDOM older ⇒ avail_refs_below st.aw_next key) ∧
        avail_table_ok fn cr older (pred,LENGTH db.bb_instructions)` by
   (rpt strip_tac >> fs[Abbr `tbl`] >> metis_tac[avail_block_input_sources]) >>
 `∀key xs. FLOOKUP tbl key = SOME xs ⇒
    ∃older ys p. FLOOKUP older key = SOME ys ∧ (∀src. MEM src xs ⇒ MEM src ys) ∧
      avail_table_ok fn cr older p` by
   (rpt strip_tac >>
    Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> gvs[] >> metis_tac[]) >>
 simp[avail_table_ok_def] >> rpt conj_tac
 >- (fs[avail_member_aligned_def, avail_table_ok_def] >> metis_tac[])
 >- metis_tac[]
 >- (fs[avail_table_ok_def] >> metis_tac[])
 >- (fs[Abbr `tbl`] >> metis_tac[avail_block_input_trace_source]) >>
 rpt strip_tac >> Cases_on `ph` >> gvs[cse_table_point_def]
 >- metis_tac[cse_prefix_exit_after_phis, cse_table_point_def, arithmeticTheory.NOT_LESS] >>
 rename1 `cse_prefix ctx fn fuel0 s0 events (CseExec n exec_bb s)` >>
 `lookup_block exec_bb.bb_label fn.fn_blocks = SOME exec_bb` by
   metis_tac[cse_prefix_exec_control] >>
 gvs[] >>
 drule_all cse_prefix_at_phi_exit >> strip_tac >>
 Cases_on `fn_entry_label fn = SOME bb.bb_label`
 >- simp[Abbr `tbl`, avail_block_input_def, avail_empty_def,
         avail_table_holds_def, cse_phase_state_def] >>
 rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` >>
 `u.vs_current_bb = bb.bb_label` by metis_tac[lookup_block_label] >>
 mp_tac (Q.INST [`s` |-> `u`, `n` |-> `SUC n`, `events` |-> `pre`]
   cse_prefix_run_table_point) >> simp[] >> strip_tac >>
 rename1 `lookup_block pred fn.fn_blocks = SOME incoming` >>
 Cases_on `FLOOKUP st.aw_outputs pred`
 >- (simp[avail_table_holds_def, cse_phase_state_def] >> rpt strip_tac >>
     qpat_x_assum `∀key xs. FLOOKUP tbl key = SOME xs ⇒ xs ≠ [] ∧ _`
       (qspecl_then [`key`, `xs`] mp_tac) >>
     simp[] >> strip_tac >>
     qpat_x_assum `∀pred. _` (qspec_then `pred` mp_tac) >> simp[]) >>
 rename1 `FLOOKUP st.aw_outputs pred = SOME older` >>
 `avail_table_ok fn cr older (pred,LENGTH incoming.bb_instructions)` by
   (fs[avail_cse_inv_def] >> metis_tac[]) >>
 `∀key xs. FLOOKUP tbl key = SOME xs ⇒
    xs ≠ [] ∧ ∃ys. FLOOKUP older key = SOME ys ∧ (∀src. MEM src xs ⇒ MEM src ys)` by
   (rpt strip_tac >>
    qpat_x_assum `∀key xs. FLOOKUP tbl key = SOME xs ⇒ xs ≠ [] ∧ _`
      (qspecl_then [`key`, `xs`] mp_tac) >>
    simp[] >> strip_tac >>
    qpat_x_assum `∀pred. _` (qspec_then `pred` mp_tac) >> simp[] >> metis_tac[]) >>
 `∀key xs src ps. FLOOKUP tbl key = SOME xs ∧ MEM src xs ∧ cse_static_trace fn ps ∧
    LAST ps = (bb.bb_label,phi_prefix_length bb.bb_instructions) ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by
   (fs[Abbr `tbl`] >> metis_tac[avail_block_input_trace_source]) >>
 mp_tac (Q.INST [`s` |-> `u`, `p` |-> `(pred,LENGTH incoming.bb_instructions)`]
   avail_table_holds_phi) >> simp[cse_phase_state_def] >> metis_tac[]
QED

Theorem cse_trace_before_instruction[local]:
 cse_static_trace fn ps ∧ LAST ps = (lbl,SUC idx) ⇒
 ∃pre. ps = pre ++ [(lbl,SUC idx)] ∧ pre ≠ [] ∧
       cse_static_trace fn pre ∧ LAST pre = (lbl,idx)
Proof
 strip_tac >>
 qpat_x_assum `cse_static_trace fn ps`
   (strip_assume_tac o PURE_ONCE_REWRITE_RULE [cse_static_trace_cases]) >>
 gvs[GSYM rich_listTheory.SNOC_APPEND, listTheory.LAST_SNOC] >> metis_tac[cse_static_trace_nonempty]
QED

Theorem cse_prefix_before_instruction[local]:
 wf_function fn ∧ fn_inst_wf fn ∧
 lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
 phi_prefix_length bb.bb_instructions ≤ idx ∧
 get_instruction bb idx = SOME inst ∧
 cse_prefix ctx fn fuel0 s0 events ph ∧ cse_table_point events ph (bb.bb_label,SUC idx) ⇒
 ∃pre n s t.
   events = pre ++ [CseStep n bb inst s t] ∧
   cse_prefix ctx fn fuel0 s0 pre (CseExec n bb s) ∧ s.vs_inst_idx = idx ∧
   step_inst n ctx inst s = OK t ∧
   ((¬is_terminator inst.inst_opcode ∧
      ph = CseExec n bb (t with vs_inst_idx := SUC idx)) ∨
    (is_terminator inst.inst_opcode ∧ ¬t.vs_halted ∧ ph = CseRun n t))
Proof
 strip_tac >> Cases_on `ph` >> fs[cse_table_point_def]
 >- (qpat_x_assum `cse_prefix _ _ _ _ _ (CseRun _ _)`
       (strip_assume_tac o PURE_ONCE_REWRITE_RULE [cse_prefix_cases]) >>
     gvs[rich_listTheory.SNOC_APPEND] >>
     drule_all cse_prefix_exec_control >> strip_tac >>
     drule_all cse_terminator_boundary >> strip_tac >>
     `s.vs_inst_idx = idx` by decide_tac >> gvs[]) >>
 qpat_x_assum `cse_prefix _ _ _ _ _ (CseExec _ _ _)`
   (strip_assume_tac o PURE_ONCE_REWRITE_RULE [cse_prefix_cases]) >>
 gvs[]
 >- (drule lookup_block_label >> strip_tac >> gvs[] >> decide_tac) >>
 drule_all cse_prefix_exec_control >> strip_tac >> gvs[]
QED

Theorem avail_step_static[local]:
 avail_table_ok fn cr ae (lbl,idx) ∧ FLOOKUP ae key = SOME xs ⇒
 xs ≠ [] ∧
 ∀src. MEM src xs ⇒
   MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode ∧
   src.inst_opcode ≠ ASSIGN ∧ ¬is_terminator src.inst_opcode ∧
   LENGTH src.inst_outputs ≤ 1 ∧ ¬avail_nonidempotent src.inst_opcode ∧
   ¬avail_self_conflict (avail_cse_ctx fn) src ∧
   (∃args. key = ExprOp src.inst_opcode args) ∧
   avail_key_before fn cr key src.inst_id ∧
   ∀ps. cse_static_trace fn ps ∧ LAST ps = (lbl,SUC idx) ⇒
     ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id
Proof
 strip_tac >> fs[avail_table_ok_def] >>
 conj_tac >- (strip_tac >> metis_tac[]) >> gen_tac >> disch_tac >>
 qpat_assum `∀key xs src. FLOOKUP ae key = SOME xs ∧ MEM src xs ⇒ _`
   (qspecl_then [`key`, `xs`, `src`] mp_tac) >>
 simp[] >> strip_tac >> gen_tac >> strip_tac >>
 drule_all cse_trace_before_instruction >> strip_tac >>
 qpat_assum `∀key xs src ps. _` (qspecl_then [`key`, `xs`, `src`, `pre`] mp_tac) >>
 simp[GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC] >>
 metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL]
QED

Theorem cse_continuing_terminator_jump[local]:
 is_terminator inst.inst_opcode ∧ ¬t.vs_halted ∧ step_inst n ctx inst s = OK t ⇒
 t = jump_to t.vs_current_bb s
Proof
 strip_tac >>
 `inst.inst_opcode ≠ INVOKE` by
   (Cases_on `inst.inst_opcode` >> gvs[is_terminator_def]) >>
 gvs[step_inst_non_invoke] >>
 Cases_on `inst.inst_opcode` >> gvs[is_terminator_def] >>
 cseReplayLib.selected_base_tac >> gvs[AllCaseEqs()] >> simp[jump_to_def] >>
 pairarg_tac >> gvs[]
QED

val eval_operand_after_jump =
  MP (CONV_RULE (LAND_CONV (SIMP_CONV (srw_ss()) [jump_to_def, lookup_var_def]))
        (Q.SPECL [`op`, `jump_to lbl s`, `s`]
          passSharedFrameTheory.eval_operand_agree)) TRUTH;

Theorem cse_eval_operands_jump[local]:
 eval_operands ops (jump_to lbl s) = eval_operands ops s
Proof
 irule venomStateTheory.eval_operands_agree >> simp[eval_operand_after_jump]
QED

Theorem cse_exec_query_jump[local]:
 (exec_pure1 f inst (jump_to lbl s) = OK t ⇒
   ∃u. exec_pure1 f inst s = OK u ∧ t = jump_to lbl u) ∧
 (exec_pure2 g inst (jump_to lbl s) = OK t ⇒
   ∃u. exec_pure2 g inst s = OK u ∧ t = jump_to lbl u) ∧
 (exec_pure3 h inst (jump_to lbl s) = OK t ⇒
   ∃u. exec_pure3 h inst s = OK u ∧ t = jump_to lbl u)
Proof
 simp[exec_pure1_def, exec_pure2_def, exec_pure3_def,
      eval_operand_after_jump, cse_eval_operands_jump, AllCaseEqs()] >>
 rpt strip_tac >> gvs[jump_to_def, update_var_def]
QED

Theorem cse_query_jump[local]:
 ¬is_pseudo inst.inst_opcode ∧ ¬is_terminator inst.inst_opcode ∧
 ¬avail_nonidempotent inst.inst_opcode ∧ step_inst_base inst (jump_to lbl s) = OK t ⇒
 ∃u. step_inst_base inst s = OK u ∧ t = jump_to lbl u
Proof
 strip_tac >>
 Cases_on `inst.inst_opcode` >>
 fs[is_pseudo_def, is_terminator_def, avail_nonidempotent_def, is_nonidempotent_def] >>
 cseReplayLib.selected_base_tac >>
 FIRST [drule (cj 1 cse_exec_query_jump) >> simp[],
        drule (cj 2 cse_exec_query_jump) >> simp[],
        drule (cj 3 cse_exec_query_jump) >> simp[], ALL_TAC] >>
 gvs[exec_read0_def, exec_read1_def, exec_write2_def,
     eval_operand_after_jump, cse_eval_operands_jump, AllCaseEqs()] >>
 gvs[jump_to_def, update_var_def, halt_state_def, set_returndata_def,
     mload_def, sload_def, tload_def, mstore_def, mstore8_def, sstore_def, tstore_def,
     mcopy_def, istore_def, write_memory_with_expansion_def,
     contract_storage_def, contract_transient_def]
QED

Theorem avail_aligned_jump[local]:
 avail_aligned cr (jump_to lbl s) key i ⇔ avail_aligned cr s key i
Proof
 `∀r. avail_ref_opt cr (jump_to lbl s) r = avail_ref_opt cr s r` by
   (Cases >> simp[avail_ref_opt_def, jump_to_def, lookup_var_def] >>
    Cases_on `(cr n).inst_outputs` >> simp[] >>
    rename1 `(cr n).inst_outputs = y::ys` >> Cases_on `ys` >> simp[lookup_var_def]) >>
 `avail_ref_opt cr (jump_to lbl s) = avail_ref_opt cr s` by simp[FUN_EQ_THM] >>
 simp[avail_aligned_def, eval_operand_after_jump]
QED

Theorem avail_table_holds_branch[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_table_ok fn cr ae (bb.bb_label,s.vs_inst_idx) ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 is_terminator inst.inst_opcode ∧ ¬t.vs_halted ∧ step_inst n ctx inst s = OK t ⇒
 avail_table_holds ctx fn cr ae fuel0 s0 (events ++ [CseStep n bb inst s t]) t
Proof
 strip_tac >>
 drule_all cse_continuing_terminator_jump >>
 qabbrev_tac `lbl = t.vs_current_bb` >> disch_tac >>
 `avail_table_holds ctx fn cr ae fuel0 s0 events s` by
   (fs[avail_table_ok_def] >>
    qpat_x_assum `∀ctx fuel0 s0 events ph. _`
      (qspecl_then [`ctx`, `fuel0`, `s0`, `events`, `CseExec n bb s`] mp_tac) >>
    simp[cse_table_point_def, cse_phase_state_def]) >>
 `ssa_form fn` by fs[cse_reachable_wf_ssa_def] >>
 drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >>
    metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 simp[Once avail_table_holds_def] >> rpt gen_tac >> disch_tac >>
 `∀src. MEM src xs ⇒ MEM src (fn_insts fn) ∧
     ¬is_pseudo src.inst_opcode ∧ ¬is_terminator src.inst_opcode ∧
     ¬avail_nonidempotent src.inst_opcode ∧ ∃args. key = ExprOp src.inst_opcode args` by
   (gen_tac >> disch_tac >> fs[avail_table_ok_def] >>
    qpat_assum `∀key xs src. FLOOKUP ae key = SOME xs ∧ MEM src xs ⇒ _`
      (qspecl_then [`key`, `xs`, `src`] mp_tac) >> simp[]) >>
 `∀i fuel out. avail_aligned cr (jump_to lbl s) key i ∧
     step_inst fuel ctx i (jump_to lbl s) = OK out ⇒
    ∃u. avail_aligned cr s key i ∧ step_inst fuel ctx i s = OK u ∧ out = jump_to lbl u` by
   (rpt gen_tac >> strip_tac >>
    `∃src. MEM src xs` by
      (Cases_on `xs` >> fs[] >> fs[avail_table_ok_def] >> metis_tac[]) >>
    first_x_assum drule >> strip_tac >>
    `i.inst_opcode = src.inst_opcode` by fs[avail_aligned_def] >>
    `i.inst_opcode ≠ INVOKE` by
      (strip_tac >> gvs[avail_nonidempotent_def, is_nonidempotent_def]) >>
    `avail_aligned cr s key i` by fs[avail_aligned_jump] >>
    `step_inst_base i (jump_to lbl s) = OK out` by metis_tac[step_inst_non_invoke] >>
    `¬is_pseudo i.inst_opcode ∧ ¬is_terminator i.inst_opcode ∧
     ¬avail_nonidempotent i.inst_opcode` by fs[] >>
    drule_all cse_query_jump >> strip_tac >>
    qexists_tac `u` >> simp[step_inst_non_invoke]) >>
 `∀src. MEM src xs ∧ (∃u. cse_live_run ctx fn fuel0 s0 events src u) ⇒
     ∃u. cse_live_run ctx fn fuel0 s0 (events ++ [CseStep n bb inst s t]) src u` by
   (rpt strip_tac >> irule cse_live_run_step >> simp[] >>
    metis_tac[]) >>
 qpat_x_assum `avail_table_holds ctx fn cr ae fuel0 s0 events s`
   (qspecl_then [`key`, `xs`] mp_tac o REWRITE_RULE [avail_table_holds_def]) >>
 simp[] >> strip_tac
 >- (disj1_tac >> qexists_tac `w` >> conj_tac
     >- (rpt gen_tac >> strip_tac >> qpat_assum `∀i fuel out. avail_aligned cr (jump_to lbl s) key i ∧ _ ⇒ _` drule_all >>
         strip_tac >>
         simp[jump_to_def, lookup_var_def] >> metis_tac[lookup_var_def]) >>
     rpt strip_tac >> fs[jump_to_def, lookup_var_def] >> metis_tac[]) >>
 disj2_tac >> conj_tac
 >- (rpt gen_tac >> strip_tac >> qpat_assum `∀i fuel out. avail_aligned cr (jump_to lbl s) key i ∧ _ ⇒ _` drule_all >>
         strip_tac >>
     metis_tac[]) >>
 rpt strip_tac >>
 `src.inst_outputs = [] ∧ MEM src (fn_insts fn) ∧ src ≠ inst` by metis_tac[] >>
 `∃u. cse_live_run ctx fn fuel0 s0 events src u ∧
       u.vs_call_ctx = s.vs_call_ctx ∧
       (src.inst_opcode = RETURNDATACOPY ⇒ u.vs_returndata = s.vs_returndata)` by metis_tac[] >>
 simp[] >> qexists_tac `u` >> simp[jump_to_def] >>
 metis_tac[cse_live_run_step_input]
QED

Theorem avail_step_table_ok:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
 phi_prefix_length bb.bb_instructions ≤ idx ∧ get_instruction bb idx = SOME inst ∧
 avail_table_ok fn cr ae (bb.bb_label,idx) ⇒
 avail_table_ok fn cr
   (if is_terminator inst.inst_opcode then ae else avail_remove_conflicts (avail_cse_ctx fn) inst ae)
   (bb.bb_label,SUC idx)
Proof
 strip_tac >>
 qabbrev_tac `next = if is_terminator inst.inst_opcode then ae
   else avail_remove_conflicts (avail_cse_ctx fn) inst ae` >>
 `∀key xs. FLOOKUP next key = SOME xs ⇒ FLOOKUP ae key = SOME xs` by
   (simp[Abbr `next`] >> Cases_on `is_terminator inst.inst_opcode` >>
    simp[avail_remove_conflicts_lookup]) >>
 simp[avail_table_ok_def] >> rpt conj_tac
 >- (fs[avail_table_ok_def, avail_member_aligned_def] >> metis_tac[])
 >- metis_tac[avail_step_static]
 >- (fs[avail_table_ok_def] >> metis_tac[])
 >- (rpt gen_tac >> strip_tac >>
     `FLOOKUP ae key = SOME xs` by metis_tac[] >>
     drule_all avail_step_static >> simp[] >> metis_tac[]) >>
 rpt gen_tac >> strip_tac >> drule_all cse_prefix_before_instruction >>
 strip_tac >> gvs[Abbr `next`, cse_phase_state_def]
 >- (irule avail_table_holds_step >> simp[]) >>
 irule avail_table_holds_branch >> simp[]
QED

Theorem avail_operand_key_leaf[local]:
 (∀opc args. avail_operand_key dfg reps op ≠ ExprOp opc args)
Proof
 rpt gen_tac >> simp[avail_operand_key_def] >>
 Cases_on `operand_producer dfg {} op` >>
 Cases_on `mk_operand_expr dfg [] op` >> simp[] >>
 metis_tac[operand_producer_none_leaf_empty, TypeBase.distinct_of ``:avail_expr``]
QED

Theorem avail_key_operands[local]:
 ∃args. avail_key dfg reps inst = ExprOp inst.inst_opcode args ∧
 (if is_commutative inst.inst_opcode
  then PERM args (MAP (avail_operand_key dfg reps) inst.inst_operands)
  else args = MAP (avail_operand_key dfg reps) inst.inst_operands)
Proof
 `MAP canon_expr (MAP (avail_operand_key dfg reps) inst.inst_operands) =
   MAP (avail_operand_key dfg reps) inst.inst_operands` by
   (simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, listTheory.MAP_EQ_f] >>
    rpt strip_tac >> Cases_on `avail_operand_key dfg reps x` >>
    simp[canon_expr_def] >> metis_tac[avail_operand_key_leaf]) >>
 simp[avail_key_def, Once canon_expr_def] >>
 Cases_on `is_commutative inst.inst_opcode` >> simp[] >>
 metis_tac[sortingTheory.QSORT_PERM, sortingTheory.PERM_SYM]
QED

Theorem avail_operand_ref_producer[local]:
 fn_inst_wf fn ∧ avail_operand_key (dfg_build_function fn) reps op = ExprRef t ⇒
 ∃id. operand_producer (dfg_build_function fn) {} op = SOME id ∧
      t = canonical_id reps id
Proof
 strip_tac >>
 Cases_on `operand_producer (dfg_build_function fn) {} op`
 >- (drule operand_producer_none_leaf_empty >> fs[avail_operand_key_def]) >>
 drule_all fn_operand_producer_expression_shape >> strip_tac >>
 Cases_on `is_pseudo inst.inst_opcode ∨ 1 < LENGTH inst.inst_outputs` >>
 gvs[avail_operand_key_def, arithmeticTheory.NOT_LESS]
QED

Theorem avail_transfer_key_before:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_cse_inv fn cr st ∧ MEM bb fn.fn_blocks ∧
 MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
 get_instruction bb idx = SOME inst ∧ inst.inst_opcode ≠ PHI ⇒
 avail_key_before fn cr (avail_key (dfg_build_function fn) st.aw_reps inst)
   inst.inst_id
Proof
 strip_tac >>
 `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
   (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
 `idx < LENGTH bb.bb_instructions ∧ EL idx bb.bb_instructions = inst` by
   fs[get_instruction_def, AllCaseEqs()] >>
 `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts, listTheory.EL_MEM] >>
 `fn_reachable fn bb.bb_label` by metis_tac[cfg_dfs_pre_imp_fn_reachable] >>
 `idx ≤ LENGTH bb.bb_instructions` by decide_tac >>
 drule_all cse_static_trace_at >> strip_tac >>
 `cse_point_has_id fn (LAST ps) inst.inst_id` by simp[cse_point_has_id_def] >>
 mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`, `reps` |-> `st.aw_reps`]
           avail_key_operands) >>
 strip_tac >>
 `∀e. MEM e args ⇒ ∃op. MEM op inst.inst_operands ∧
         e = avail_operand_key (dfg_build_function fn) st.aw_reps op` by
   (Cases_on `is_commutative inst.inst_opcode` >> fs[] >>
    metis_tac[sortingTheory.PERM_MEM_EQ, listTheory.MEM_MAP]) >>
 simp[avail_key_before_def] >> conj_tac
 >- (gen_tac >> disch_then assume_tac >>
     `∃op. MEM op inst.inst_operands ∧
           avail_operand_key (dfg_build_function fn) st.aw_reps op = ExprRef t` by metis_tac[] >>
     drule_all avail_operand_ref_producer >> strip_tac >>
     drule_all cse_static_operand_producer_order >> strip_tac >>
     Cases_on `FLOOKUP st.aw_reps id`
     >- (fs[canonical_id_def, avail_cse_inv_def] >> metis_tac[]) >>
     rename1 `FLOOKUP st.aw_reps id = SOME rep` >>
     `t = rep` by fs[canonical_id_def] >>
     `∃key. FLOOKUP st.aw_keys rep = SOME key` by
       (fs[avail_cse_inv_def] >> metis_tac[FLOOKUP_DEF]) >>
     `MEM (cr rep) (fn_insts fn)` by (fs[avail_cse_inv_def] >> metis_tac[]) >>
     `cse_path_preorder fn (cr rep).inst_id id` by
       (fs[avail_cse_inv_def, cse_token_binding_def, avail_holds_def] >> metis_tac[]) >>
     `cse_path_preorder fn (cr rep).inst_id inst.inst_id ∧
       (cr rep).inst_id ≠ inst.inst_id` by
       (irule cse_path_preorder_reachable_strict_chain >> metis_tac[]) >>
     simp[]) >>
 rpt gen_tac >> disch_then strip_assume_tac >>
 `∃op. MEM op inst.inst_operands ∧
       avail_operand_key (dfg_build_function fn) st.aw_reps op = ExprVar v` by metis_tac[] >>
 `mk_operand_expr (dfg_build_function fn) [] op = ExprVar v` by
   (qpat_x_assum `avail_operand_key _ _ _ = ExprVar _` mp_tac >>
    simp[avail_operand_key_def, AllCaseEqs()] >> metis_tac[]) >>
 drule_all cse_static_key_var_order >> simp[]
QED

Theorem avail_transfer_rep_key_opcode:
 avail_cse_inv fn cr st ∧ avail_table_ok fn cr ae p ∧
 OPTION_BIND (avail_get_source ae (avail_key (dfg_build_function fn) st.aw_reps inst))
   (λsrc. OPTION_BIND (FLOOKUP st.aw_reps src.inst_id)
     (λtoken. OPTION_MAP ($, token) (FLOOKUP st.aw_keys token))) = existing ⇒
 ∃args. (case existing of NONE => avail_key (dfg_build_function fn) st.aw_reps inst
                         | SOME (token,key) => key) = ExprOp inst.inst_opcode args
Proof
 strip_tac >> Cases_on `existing` >- (simp[] >> metis_tac[avail_key_operands]) >>
 PairCases_on `x` >>
 fs[optionTheory.OPTION_BIND_EQUALS_OPTION, optionTheory.OPTION_MAP_EQ_SOME] >>
 rename1 `avail_get_source ae _ = SOME src` >>
 `∃xs. FLOOKUP ae (avail_key (dfg_build_function fn) st.aw_reps inst) =
          SOME xs ∧ MEM src xs` by
   (qpat_x_assum `avail_get_source _ _ = SOME src` mp_tac >>
    simp[avail_get_source_def, AllCaseEqs()] >> metis_tac[listTheory.MEM]) >>
 `MEM src (fn_insts fn) ∧ inst.inst_opcode = src.inst_opcode` by
   (fs[avail_table_ok_def] >>
    metis_tac[avail_key_operands, avail_expr_11]) >>
 fs[avail_cse_inv_def, cse_token_binding_def, avail_holds_def] >>
 metis_tac[]
QED

Theorem avail_transfer_key_bounded:
 fn_inst_wf fn ∧ avail_cse_inv fn cr st ⇒
 avail_refs_below st.aw_next (avail_key (dfg_build_function fn) st.aw_reps inst)
Proof
 strip_tac >>
 mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`, `reps` |-> `st.aw_reps`]
           avail_key_operands) >> strip_tac >>
 simp[avail_refs_below_def] >>
 rpt strip_tac >>
 `MEM (ExprRef t) (MAP (avail_operand_key (dfg_build_function fn) st.aw_reps)
                      inst.inst_operands)` by
   (Cases_on `is_commutative inst.inst_opcode` >> fs[] >>
    metis_tac[sortingTheory.PERM_MEM_EQ]) >>
 fs[listTheory.MEM_MAP] >>
 qpat_x_assum `ExprRef t = _` (assume_tac o SYM) >>
 drule_all avail_operand_ref_producer >> strip_tac >>
 Cases_on `FLOOKUP st.aw_reps id`
 >- (fs[canonical_id_def] >>
     `∃d. MEM d (fn_insts fn) ∧ d.inst_id = id` by
       metis_tac[fn_operand_producer_expression_shape] >>
     fs[avail_cse_inv_def] >> metis_tac[]) >>
 fs[canonical_id_def, avail_cse_inv_def, avail_keys_bounded_def] >>
 metis_tac[]
QED

Theorem avail_live_rep_value[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_cse_inv fn cr st ∧ FLOOKUP st.aw_keys rep = SOME key ∧ avail_holds st rep src ∧
 cse_prefix ctx fn fuel0 s0 events ph ∧ cse_table_point events ph p ∧
 cse_last_run ctx fn fuel0 s0 events pre m db src u v post ∧
 (∀ps. cse_static_trace fn ps ∧ LAST ps = p ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id) ∧
 MEM src (fn_insts fn) ∧ src.inst_outputs = [x] ⇒
 lookup_var x (cse_phase_state ph) = avail_ref_opt cr (cse_phase_state ph) (ExprRef rep)
Proof
 strip_tac >>
 `events = pre ++ [CseStep m db src u v] ++ post ∧
  cse_prefix ctx fn fuel0 s0 pre (CseExec m db u) ∧
  get_instruction db u.vs_inst_idx = SOME src` by fs[cse_last_run_def] >>
 `step_inst m ctx src u = OK v` by
   (qpat_assum `cse_prefix _ _ _ _ events ph` (mp_then Any mp_tac cse_prefix_event_provenance) >> simp[] >>
    disch_then (qspec_then `CseStep m db src u v` mp_tac) >> simp[listTheory.MEM_APPEND]) >>
 `MEM (cr rep) (fn_insts fn) ∧ cse_path_preorder fn (cr rep).inst_id src.inst_id ∧
   ∃z. (cr rep).inst_outputs = [z] ∧ lookup_var z v = lookup_var x v` by
   (fs[avail_cse_inv_def, cse_token_binding_def] >> metis_tac[]) >>
 `lookup_var x (cse_phase_state ph) = lookup_var x v` by
   (qpat_assum `cse_prefix _ _ _ _ events ph`
      (mp_then Any mp_tac cse_prefix_suffix_binding) >>
    disch_then (qspecl_then [`pre`, `CseStep m db src u v`, `post`, `x`] mp_tac) >>
    fs[cse_last_run_def, cse_event_output_def]) >>
 simp[avail_ref_opt_def] >>
 Cases_on `(cr rep).inst_id = src.inst_id`
 >- (`cr rep = src` by (irule fn_inst_ids_distinct_inj >> fs[wf_function_def] >> metis_tac[]) >>
     gvs[]) >>
 `MEM z (cr rep).inst_outputs` by simp[] >>
 `lookup_var z (cse_phase_state ph) = lookup_var z u` by
   (drule_all (Q.INST [`a` |-> `cr rep`, `x` |-> `z`] cse_last_run_dominator_value) >>
    simp[]) >>
 `¬MEM z src.inst_outputs` by
   (strip_tac >>
    `cr rep = src` by
      (irule ssa_outputs_same_inst >> fs[cse_reachable_wf_ssa_def, fn_insts_def] >>
       conj_tac >- (qexists_tac `fn` >> simp[]) >>
       qpat_x_assum `MEM z src.inst_outputs` mp_tac >> simp[listTheory.MEM] >> metis_tac[]) >>
    gvs[]) >>
 `lookup_var z u = lookup_var z v` by
   (Cases_on `is_terminator src.inst_opcode`
    >- metis_tac[step_terminator_preserves_vars] >>
    metis_tac[step_preserves_non_output_vars]) >>
 simp[]
QED

Theorem avail_ref_operand_value[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧ avail_cse_inv fn cr st ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ inst.inst_opcode ≠ PHI ∧
 MEM op inst.inst_operands ∧
 operand_producer (dfg_build_function fn) {} op = SOME d.inst_id ∧
 MEM d (fn_insts fn) ∧ d.inst_opcode ≠ PHI ∧ d.inst_outputs = [x] ⇒
 eval_operand op s =
   avail_ref_opt cr s (ExprRef (canonical_id st.aw_reps d.inst_id))
Proof
 strip_tac >> Cases_on `FLOOKUP st.aw_reps d.inst_id`
 >- (simp[canonical_id_def, avail_ref_opt_def] >>
     `cr d.inst_id = d` by (fs[avail_cse_inv_def] >> metis_tac[]) >>
     drule_all cse_prefix_some_operand_single_output_binding >> simp[]) >>
 rename1 `FLOOKUP st.aw_reps d.inst_id = SOME rep` >>
 `∃key. FLOOKUP st.aw_keys rep = SOME key` by
   (fs[avail_cse_inv_def] >> metis_tac[FLOOKUP_DEF]) >>
 drule_all cse_prefix_some_operand_live_writer >> strip_tac >>
 `cse_last_run ctx fn fuel0 s0 events pre m db d u t post` by
   (simp[cse_last_run_def] >> fs[listTheory.EVERY_MEM] >>
     rpt strip_tac >> first_x_assum (qspec_then `CseStep n' b' d s' t'` mp_tac) >>
     gvs[cse_event_writes_def, listTheory.MEM]) >>
 `cse_table_point events (CseExec n bb s) (bb.bb_label,s.vs_inst_idx)` by
   simp[cse_table_point_def] >>
 `cse_point_has_id fn (bb.bb_label,s.vs_inst_idx) inst.inst_id` by
   (qpat_assum `cse_prefix _ _ _ _ _ (CseExec n bb s)`
      (mp_then Any mp_tac cse_prefix_exec_control) >> simp[] >> strip_tac >>
    fs[cse_point_has_id_def, get_instruction_def, AllCaseEqs()]) >>
 `cse_path_preorder fn d.inst_id inst.inst_id ∧ d.inst_id ≠ inst.inst_id` by
   (drule_all cse_prefix_some_operand_current_binding >> strip_tac >> simp[] >>
    `definer = d` by (irule fn_inst_ids_distinct_inj >> fs[wf_function_def] >> metis_tac[]) >>
    gvs[]) >>
 `∀ps. cse_static_trace fn ps ∧ LAST ps = (bb.bb_label,s.vs_inst_idx) ⇒
    ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q d.inst_id` by
   (rpt strip_tac >>
    `∃q. MEM q ps ∧ cse_point_has_id fn q d.inst_id` by
      (fs[cse_path_preorder_def] >> metis_tac[]) >>
    `q ≠ LAST ps` by (strip_tac >> gvs[cse_point_has_id_def] >> metis_tac[]) >>
    qexists_tac `q` >> simp[] >>
    `FRONT ps ++ [LAST ps] = ps` by
      (irule listTheory.APPEND_FRONT_LAST >> metis_tac[cse_static_trace_nonempty]) >>
    qpat_assum `MEM q ps` mp_tac >>
    pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM th]))) >>
    simp[listTheory.MEM_APPEND]) >>
 `avail_holds st rep d` by simp[avail_holds_def] >>
 drule_all avail_live_rep_value >>
 simp[cse_phase_state_def, canonical_id_def]
QED

Theorem avail_operand_key_value[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧ avail_cse_inv fn cr st ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ inst.inst_opcode ≠ PHI ∧
 MEM op inst.inst_operands ⇒
 eval_operand op s =
 avail_ref_opt cr s (avail_operand_key (dfg_build_function fn) st.aw_reps op)
Proof
 strip_tac >> Cases_on `operand_producer (dfg_build_function fn) {} op`
 >- (drule_all cse_prefix_operand_producer_none_rewind >> strip_tac >>
     `s.vs_labels = u.vs_labels` by metis_tac[cse_prefix_exec_labels] >>
     gvs[avail_operand_key_def, avail_ref_opt_def, eval_operand_def]) >>
 drule_all fn_operand_producer_expression_shape >> strip_tac >>
 rename1 `operand_producer (dfg_build_function fn) {} op = SOME k` >>
 Cases_on `is_pseudo inst'.inst_opcode ∨ 1 < LENGTH inst'.inst_outputs`
 >- (`operand_producer (dfg_build_function fn) {} op = SOME inst'.inst_id` by simp[] >>
     drule_all cse_prefix_opaque_operand_current_binding >> strip_tac >>
     fs[avail_operand_key_def, avail_ref_opt_def]) >>
 `¬is_pseudo inst'.inst_opcode ∧ LENGTH inst'.inst_outputs ≤ 1` by
   fs[arithmeticTheory.NOT_LESS] >>
 `∃x. inst'.inst_outputs = [x]` by
   (Cases_on `inst'.inst_outputs` >> gvs[] >> Cases_on `t` >> gvs[]) >>
 `inst'.inst_opcode ≠ PHI` by (strip_tac >> fs[is_pseudo_def]) >>
 `operand_producer (dfg_build_function fn) {} op = SOME inst'.inst_id` by simp[] >>
 drule_all avail_ref_operand_value >> strip_tac >>
 fs[avail_operand_key_def]
QED

Theorem avail_transfer_key_aligned:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧ avail_cse_inv fn cr st ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ inst.inst_opcode ≠ PHI ⇒
 avail_aligned cr s (avail_key (dfg_build_function fn) st.aw_reps inst) inst
Proof
 strip_tac >>
 `MAP (λop. eval_operand op s) inst.inst_operands =
   MAP (avail_ref_opt cr s) (MAP (avail_operand_key (dfg_build_function fn) st.aw_reps)
                                inst.inst_operands)` by
   (simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, listTheory.MAP_EQ_f] >>
    rpt strip_tac >> drule_all avail_operand_key_value >> simp[]) >>
 mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`, `reps` |-> `st.aw_reps`]
           avail_key_operands) >> strip_tac >>
 simp[avail_aligned_def] >>
 Cases_on `is_commutative inst.inst_opcode` >> fs[] >>
 `inst_wf inst` by
   (drule_all cse_prefix_exec_control >> strip_tac >>
    fs[fn_inst_wf_def, get_instruction_def, AllCaseEqs()] >>
    metis_tac[lookup_block_MEM, listTheory.EL_MEM]) >>
 `LENGTH inst.inst_operands = 2` by
   (Cases_on `inst.inst_opcode` >> gvs[is_commutative_def, inst_wf_def]) >>
 `∃a b. inst.inst_operands = [a;b]` by
   (Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[]) >>
 `LENGTH args = 2` by (drule sortingTheory.PERM_LENGTH >> fs[]) >>
 `∃c d. args = [c;d]` by
   (Cases_on `args` >> gvs[] >> Cases_on `t` >> gvs[]) >>
 fs[listTheory.REVERSE_DEF] >>
 Cases_on `c = avail_operand_key (dfg_build_function fn) st.aw_reps a`
 >- gvs[sortingTheory.PERM_CONS_IFF, sortingTheory.PERM_SING] >>
 `c = avail_operand_key (dfg_build_function fn) st.aw_reps b` by
   metis_tac[sortingTheory.PERM_MEM_EQ, listTheory.MEM] >>
 `d = avail_operand_key (dfg_build_function fn) st.aw_reps a` by
   metis_tac[sortingTheory.PERM_MEM_EQ, listTheory.MEM] >>
 gvs[]
QED

Theorem avail_key_before_forward[local]:
 wf_function fn ∧ cse_static_trace fn ps ∧
 cse_point_has_id fn (LAST ps) id ∧ cse_path_preorder fn src id ∧
 avail_key_before fn cr key src ⇒ avail_key_before fn cr key id
Proof
 strip_tac >> Cases_on `src = id` >> gvs[] >>
 fs[avail_key_before_def] >> metis_tac[cse_path_preorder_reachable_strict_chain]
QED

Theorem avail_aligned_transfer[local]:
 avail_aligned cr u key src ∧ avail_aligned cr u rep_key src ∧
 avail_aligned cr s key inst ∧
 (∀opc args. key = ExprOp opc args ∨ rep_key = ExprOp opc args ⇒
     MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr u) args) ⇒
 avail_aligned cr s rep_key inst
Proof
 simp[avail_aligned_def] >> rpt strip_tac >>
 gvs[] >> metis_tac[listTheory.REVERSE_REVERSE, listTheory.LENGTH_MAP,
                    listTheory.LENGTH_REVERSE]
QED

Theorem avail_hit_source_order[local]:
 wf_function fn ∧ avail_table_ok fn cr ae p ∧
 FLOOKUP ae key = SOME xs ∧ MEM src xs ∧ cse_point_has_id fn p id ∧
 cse_static_trace fn ps ∧ LAST ps = p ⇒
 cse_path_preorder fn src.inst_id id ∧ src.inst_id ≠ id
Proof
 strip_tac >> drule_all avail_table_source_preorder >> strip_tac >> simp[] >>
 spose_not_then assume_tac >>
 `cse_point_has_id fn (LAST ps) id` by simp[] >>
 drule_all cse_static_trace_first_id >> strip_tac >>
 `p' = p` by metis_tac[cse_point_has_id_injective] >>
 fs[avail_table_ok_def] >>
 qpat_assum `∀key xs src ps. _`
   (qspecl_then [`key`, `xs`, `src`, `pre ++ [p]`] mp_tac) >>
 fs[GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC,
    listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem avail_hit_trace[local]:
 wf_function fn ∧ avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 FLOOKUP ae key = SOME xs ∧ MEM src xs ∧
 MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
 get_instruction bb idx = SOME inst ⇒
 cse_path_preorder fn src.inst_id inst.inst_id ∧ src.inst_id ≠ inst.inst_id ∧
 ∃ps. cse_static_trace fn ps ∧ cse_point_has_id fn (LAST ps) inst.inst_id
Proof
 strip_tac >>
 `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
   (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
 `idx ≤ LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
 `fn_reachable fn bb.bb_label` by metis_tac[cfg_dfs_pre_imp_fn_reachable] >>
 drule_all cse_static_trace_at >> strip_tac >>
 `cse_point_has_id fn (LAST ps) inst.inst_id` by
   fs[cse_point_has_id_def, get_instruction_def, AllCaseEqs()] >>
 `cse_path_preorder fn src.inst_id inst.inst_id ∧ src.inst_id ≠ inst.inst_id` by
   metis_tac[avail_hit_source_order] >>
 simp[] >> qexists_tac `ps` >> simp[]
QED

Theorem avail_table_ok_exec[local]:
 avail_table_ok fn cr ae (bb.bb_label,s.vs_inst_idx) ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ⇒
 avail_table_holds ctx fn cr ae fuel0 s0 events s
Proof
 simp[avail_table_ok_def] >> strip_tac >>
 qpat_x_assum `∀ctx fuel0 s0 events ph. _ ⇒ avail_table_holds _ _ _ _ _ _ _ _`
   (qspecl_then [`ctx`,`fuel0`,`s0`,`events`,`CseExec n bb s`] mp_tac) >>
 simp[cse_table_point_def, cse_phase_state_def]
QED

Theorem avail_hit_key_runtime[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_cse_inv fn cr st ∧
 avail_table_ok fn cr ae (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP ae (avail_key (dfg_build_function fn) st.aw_reps inst) = SOME xs ∧
 MEM src xs ∧ FLOOKUP st.aw_reps src.inst_id = SOME rep ∧
 FLOOKUP st.aw_keys rep = SOME rep_key ∧
 avail_key_before fn cr rep_key src.inst_id ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ inst.inst_opcode ≠ PHI ⇒
 avail_aligned cr s rep_key inst
Proof
 strip_tac >>
 qabbrev_tac `key = avail_key (dfg_build_function fn) st.aw_reps inst` >>
 `MEM src (fn_insts fn) ∧ avail_key_before fn cr key src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 drule_all avail_table_ok_exec >> strip_tac >>
 `∃u. cse_live_run ctx fn fuel0 s0 events src u` by
   (fs[avail_table_holds_def] >> metis_tac[]) >>
 fs[cse_live_run_def] >>
 `cse_prefix ctx fn fuel0 s0 pre (CseExec m db u) ∧
   get_instruction db u.vs_inst_idx = SOME src` by fs[cse_last_run_def] >>
 `avail_aligned cr u key src` by
   (fs[avail_table_ok_def, avail_member_aligned_def] >> metis_tac[]) >>
 `avail_aligned cr u rep_key src` by
   (`avail_holds st rep src` by simp[avail_holds_def] >>
    fs[avail_cse_inv_def, cse_token_binding_def] >> metis_tac[]) >>
 `avail_aligned cr s key inst` by
   (simp[Abbr `key`] >> irule avail_transfer_key_aligned >> metis_tac[]) >>
 irule avail_aligned_transfer >> qexistsl_tac [`key`, `src`, `u`] >>
 simp[] >> rpt strip_tac >>
 `cse_table_point events (CseExec n bb s) (bb.bb_label,s.vs_inst_idx)` by
   simp[cse_table_point_def] >>
 `∀ps. cse_static_trace fn ps ∧ LAST ps = (bb.bb_label,s.vs_inst_idx) ⇒
     ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 gvs[] >>
 drule_all (SIMP_RULE (srw_ss()) [cse_phase_state_def]
     (Q.INST [`ph` |-> `CseExec n bb s`] avail_key_last_run_values)) >> simp[]
QED


Theorem avail_hit_binding_step[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_cse_inv fn cr st ∧
 avail_table_ok fn cr ae (bb.bb_label,s.vs_inst_idx) ∧
 FLOOKUP ae (avail_key (dfg_build_function fn) st.aw_reps inst) = SOME xs ∧
 MEM src xs ∧ FLOOKUP st.aw_reps src.inst_id = SOME rep ∧
 FLOOKUP st.aw_keys rep = SOME rep_key ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧ inst.inst_opcode ≠ PHI ∧
 step_inst n ctx inst s = OK t ∧ inst.inst_outputs = [y] ⇒
 ∃z. (cr rep).inst_outputs = [z] ∧ lookup_var z t = lookup_var y t
Proof
 strip_tac >>
 qabbrev_tac `key = avail_key (dfg_build_function fn) st.aw_reps inst` >>
 drule_all avail_table_ok_exec >> strip_tac >>
 `MEM src (fn_insts fn) ∧ MEM (cr rep) (fn_insts fn)` by
   (fs[avail_table_ok_def, avail_cse_inv_def] >> metis_tac[]) >>
 qpat_assum `cse_prefix _ _ _ _ _ (CseExec _ _ _)`
   (mp_then Any mp_tac cse_prefix_exec_control) >> simp[] >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn) ∧
   cse_point_has_id fn (bb.bb_label,s.vs_inst_idx) inst.inst_id` by
   (fs[get_instruction_def, AllCaseEqs(), cse_point_has_id_def] >>
    metis_tac[MEM_fn_insts, listTheory.EL_MEM]) >>
 `inst_wf inst ∧ inst_wf src` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
 `avail_aligned cr s key inst` by
   (simp[Abbr `key`] >> irule avail_transfer_key_aligned >> metis_tac[]) >>
 `src.inst_opcode = inst.inst_opcode ∧ ¬avail_nonidempotent src.inst_opcode` by
   (fs[avail_table_ok_def, avail_aligned_def] >> metis_tac[avail_expr_11]) >>
 `inst.inst_opcode ≠ INVOKE` by
   (strip_tac >> gvs[avail_nonidempotent_def, is_nonidempotent_def]) >>
 `LENGTH src.inst_outputs = LENGTH inst.inst_outputs` by
   metis_tac[inst_wf_same_opcode_output_length] >>
 `∃x. src.inst_outputs = [x]` by
   (Cases_on `src.inst_outputs` >> gvs[] >>
    rename1 `src.inst_outputs = out::rest` >> Cases_on `rest` >> gvs[]) >>
 `∃w u. cse_live_run ctx fn fuel0 s0 events src u ∧
        lookup_var x s = SOME w ∧ lookup_var y t = SOME w` by
   (qpat_x_assum `avail_table_holds _ _ _ _ _ _ _ _` mp_tac >>
    simp[avail_table_holds_def] >>
    disch_then (qspecl_then [`key`, `xs`] mp_tac) >> simp[] >>
    strip_tac
    >- (qpat_x_assum `∀fuel i y t. _` (qspecl_then [`n`, `inst`, `y`, `t`] mp_tac) >>
        simp[] >> disch_tac >>
        qpat_x_assum `∀src. MEM src xs ⇒ _` (qspec_then `src` mp_tac) >>
        simp[]) >>
    qpat_x_assum `∀src. MEM src xs ⇒ _` (qspec_then `src` mp_tac) >>
    simp[]) >>
 `avail_holds st rep src` by simp[avail_holds_def] >>
 `cse_table_point events (CseExec n bb s) (bb.bb_label,s.vs_inst_idx)` by
   simp[cse_table_point_def] >>
 `∀ps. cse_static_trace fn ps ∧ LAST ps = (bb.bb_label,s.vs_inst_idx) ⇒
     ∃q. MEM q (FRONT ps) ∧ cse_point_has_id fn q src.inst_id` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `lookup_var x s = avail_ref_opt cr s (ExprRef rep)` by
   (fs[cse_live_run_def] >>
    drule_all (SIMP_RULE (srw_ss()) [cse_phase_state_def]
      (Q.INST [`ph` |-> `CseExec n bb s`] avail_live_rep_value)) >> simp[]) >>
 `∃z. (cr rep).inst_outputs = [z] ∧ lookup_var z s = SOME w` by
   (qpat_x_assum `lookup_var x s = avail_ref_opt _ _ _` mp_tac >>
    simp[avail_ref_opt_def, AllCaseEqs()] >> metis_tac[]) >>
 `cse_static_trace fn (cse_project_trace events (CseExec n bb s)) ∧
   LAST (cse_project_trace events (CseExec n bb s)) = (bb.bb_label,s.vs_inst_idx)` by
   (drule cse_prefix_project_trace >> simp[cse_project_trace_last, cse_phase_point_def]) >>
 `cse_path_preorder fn src.inst_id inst.inst_id ∧ src.inst_id ≠ inst.inst_id` by
   metis_tac[avail_hit_source_order] >>
 `cse_path_preorder fn (cr rep).inst_id src.inst_id` by
   (fs[avail_cse_inv_def, cse_token_binding_def] >> metis_tac[]) >>
 `(cr rep).inst_id ≠ inst.inst_id` by
   metis_tac[cse_path_preorder_reachable_strict_chain] >>
 `cr rep ≠ inst` by metis_tac[] >>
 `ssa_form fn` by fs[cse_reachable_wf_ssa_def] >>
 `¬MEM z inst.inst_outputs` by
   (strip_tac >> `cr rep = inst` by
      (irule ssa_outputs_same_inst >> fs[fn_insts_def] >>
       conj_tac >- (qexists_tac `fn` >> simp[]) >> gvs[]) >> gvs[]) >>
 qexists_tac `z` >> simp[] >>
 Cases_on `is_terminator inst.inst_opcode`
 >- metis_tac[step_terminator_preserves_vars] >>
 metis_tac[step_preserves_non_output_vars]
QED

Theorem avail_hit_binding[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 avail_cse_inv fn cr st ∧ avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
 get_instruction bb idx = SOME inst ∧ inst.inst_opcode ≠ PHI ∧
 FLOOKUP ae (avail_key (dfg_build_function fn) st.aw_reps inst) = SOME xs ∧
 MEM src xs ∧ FLOOKUP st.aw_reps src.inst_id = SOME rep ∧
 FLOOKUP st.aw_keys rep = SOME key ⇒
 cse_path_preorder fn (cr rep).inst_id inst.inst_id ∧
 avail_key_before fn cr key inst.inst_id ∧
 (∀ctx fuel0 s0 events n db s.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr s key inst) ∧
 (∀ctx fuel0 s0 events n db s t y.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ∧
    step_inst n ctx inst s = OK t ∧ inst.inst_outputs = [y] ⇒
    ∃z. (cr rep).inst_outputs = [z] ∧ lookup_var z t = lookup_var y t)
Proof
 strip_tac >>
 `avail_holds st rep src ∧ MEM src (fn_insts fn)` by
   (simp[avail_holds_def] >> fs[avail_table_ok_def] >> metis_tac[]) >>
 `cse_path_preorder fn (cr rep).inst_id src.inst_id ∧
   avail_key_before fn cr key (cr rep).inst_id` by
   (fs[avail_cse_inv_def, cse_token_binding_def] >> metis_tac[]) >>
 drule_all avail_hit_trace >> strip_tac >>
 `cse_path_preorder fn (cr rep).inst_id inst.inst_id` by
   metis_tac[cse_path_preorder_reachable_strict_chain] >>
 `∃qs. cse_static_trace fn qs ∧ cse_point_has_id fn (LAST qs) src.inst_id` by
   (`cse_path_preorder fn src.inst_id inst.inst_id` by simp[] >>
    fs[cse_path_preorder_def] >>
    `∃q. MEM q ps ∧ cse_point_has_id fn q src.inst_id` by metis_tac[] >>
    drule_all cse_static_trace_member_prefix >> metis_tac[]) >>
 `avail_key_before fn cr key src.inst_id ∧ avail_key_before fn cr key inst.inst_id` by
   metis_tac[avail_key_before_forward] >>
 simp[] >>
 `∀ctx fuel0 s0 events n db s.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ⇒
    db = bb ∧ s.vs_inst_idx = idx` by
   (rpt strip_tac >> drule_all cse_prefix_exec_control >> strip_tac >>
    `MEM db fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
    `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
      (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
    `lookup_block db.bb_label fn.fn_blocks = SOME db` by metis_tac[] >>
    `cse_point_has_id fn (bb.bb_label,idx) inst.inst_id ∧
      cse_point_has_id fn (db.bb_label,s.vs_inst_idx) inst.inst_id` by
      fs[cse_point_has_id_def, get_instruction_def, AllCaseEqs()] >>
    `(bb.bb_label,idx) = (db.bb_label,s.vs_inst_idx)` by
      metis_tac[cse_point_has_id_injective] >>
    qpat_x_assum `(bb.bb_label,idx) = _` mp_tac >>
    simp[] >> metis_tac[optionTheory.SOME_11]) >>
 conj_tac >> rpt gen_tac >> strip_tac >>
 qpat_x_assum `∀ctx fuel0 s0 events n db s. _ ⇒ db = bb ∧ _`
   (qspecl_then [`ctx`,`fuel0`,`s0`,`events`,`n`,`db`,`s`] mp_tac) >>
 simp[] >> strip_tac >> gvs[]
 >- (irule avail_hit_key_runtime >> metis_tac[]) >>
 irule avail_hit_binding_step >> metis_tac[]
QED


Theorem avail_record_token_binding[local]:
 wf_function fn ∧ MEM inst (fn_insts fn) ∧ cse_token_binding fn cr st ∧
 (∀t key. FLOOKUP keys t = SOME key ⇒
    FLOOKUP st.aw_keys t = SOME key ∨ t = rep ∧ key = rep_key) ∧
 (rep ∈ FDOM st.aw_keys ⇒ FLOOKUP st.aw_keys rep = SOME rep_key) ∧
 (rep ∉ FDOM st.aw_keys ⇒ ¬∃d. avail_holds st rep d) ∧
 cse_path_preorder fn (cr rep).inst_id inst.inst_id ∧
 (∃args. rep_key = ExprOp inst.inst_opcode args) ∧
 (∀ctx fuel0 s0 events n db s.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr s rep_key inst) ∧
 (∀ctx fuel0 s0 events n db s t y.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ∧
    step_inst n ctx inst s = OK t ∧ inst.inst_outputs = [y] ⇒
    ∃z. (cr rep).inst_outputs = [z] ∧ lookup_var z t = lookup_var y t) ⇒
 cse_token_binding fn cr (st with <|
    aw_snapshots := st.aw_snapshots |+ (inst.inst_id, <|as_exprs := ae; as_reps := st.aw_reps|>);
    aw_reps := st.aw_reps |+ (inst.inst_id, rep);
    aw_keys := keys; aw_next := next |>)
Proof
 strip_tac >> simp[cse_token_binding_def] >>
 rpt gen_tac >> strip_tac >>
 `avail_holds st t d ∨ d.inst_id = inst.inst_id ∧ t = rep` by
   (qpat_x_assum `avail_holds _ t d` mp_tac >>
    simp[avail_holds_def, FLOOKUP_UPDATE, AllCaseEqs()] >>
    rw[] >> gvs[] >> metis_tac[])
 >- (`FLOOKUP st.aw_keys t = SOME key` by
      (qpat_x_assum `∀t key. FLOOKUP keys t = SOME key ⇒ _`
         (qspecl_then [`t`, `key`] mp_tac) >>
       simp[] >> strip_tac >> gvs[] >>
       `rep ∈ FDOM st.aw_keys` by metis_tac[] >> simp[]) >>
     qpat_x_assum `cse_token_binding fn cr st` mp_tac >>
     simp[cse_token_binding_def] >>
     disch_then (qspecl_then [`t`,`key`,`d`] mp_tac) >> simp[] >> strip_tac >> gvs[] >> metis_tac[]) >>
 `d = inst` by (irule fn_inst_ids_distinct_inj >> fs[wf_function_def] >> metis_tac[]) >>
 `key = rep_key` by
   (qpat_x_assum `∀t key. FLOOKUP keys t = SOME key ⇒ _`
       (qspecl_then [`t`, `key`] mp_tac) >>
    simp[] >> strip_tac >> gvs[] >>
    `rep ∈ FDOM st.aw_keys` by fs[FLOOKUP_DEF] >>
    metis_tac[optionTheory.SOME_11]) >>
 gvs[] >> metis_tac[]
QED

Theorem avail_refs_below_mono[local]:
 avail_refs_below n key ∧ n ≤ m ⇒ avail_refs_below m key
Proof
 simp[avail_refs_below_def] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]
QED

Theorem avail_record_cse_inv[local]:
 wf_function fn ∧ avail_cse_inv fn cr st ∧ MEM bb fn.fn_blocks ∧
 get_instruction bb idx = SOME inst ∧ avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 (∀key. key ∈ FDOM ae ⇒ avail_refs_below st.aw_next key) ∧
 st.aw_next ≤ next ∧ rep ∈ FDOM keys ∧ st.aw_keys ⊑ keys ∧
 (∀t. t ∈ FDOM keys ⇒ t < next ∧ ∀d. MEM d (fn_insts fn) ⇒ d.inst_id < t) ∧
 (∀t key. FLOOKUP keys t = SOME key ⇒
    FLOOKUP st.aw_keys t = SOME key ∨
    MEM (cr t) (fn_insts fn) ∧ avail_refs_below t key ∧
    avail_key_before fn cr key (cr t).inst_id) ∧
 cse_token_binding fn cr (st with <|
    aw_snapshots := st.aw_snapshots |+ (inst.inst_id, <|as_exprs := ae; as_reps := st.aw_reps|>);
    aw_reps := st.aw_reps |+ (inst.inst_id, rep);
    aw_keys := keys; aw_next := next |>) ⇒
 avail_cse_inv fn cr (st with <|
    aw_snapshots := st.aw_snapshots |+ (inst.inst_id, <|as_exprs := ae; as_reps := st.aw_reps|>);
    aw_reps := st.aw_reps |+ (inst.inst_id, rep);
    aw_keys := keys; aw_next := next |>)
Proof
 strip_tac >>
 `FDOM st.aw_keys ⊆ FDOM keys` by (fs[SUBMAP_DEF, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
 fs[avail_cse_inv_def, avail_keys_bounded_def] >>
 simp[avail_cse_inv_def, avail_keys_bounded_def, FLOOKUP_UPDATE] >>
 rpt conj_tac
 >- (rpt strip_tac >> res_tac >> decide_tac)
 >- metis_tac[]
 >- (rpt strip_tac >> Cases_on `inst.inst_id = id` >> gvs[] >>
     metis_tac[pred_setTheory.SUBSET_DEF])
 >- (rpt strip_tac >> Cases_on `inst.inst_id = i` >> gvs[] >>
     metis_tac[pred_setTheory.SUBSET_DEF])
 >- metis_tac[avail_refs_below_mono] >>
 rpt gen_tac >> strip_tac >>
 Cases_on `inst.inst_id = i.inst_id`
 >- (`MEM i (fn_insts fn) ∧ MEM inst (fn_insts fn)` by
      (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_fn_insts, listTheory.EL_MEM]) >>
     `i = inst` by
       (irule fn_inst_ids_distinct_inj >> fs[wf_function_def] >> metis_tac[]) >>
     `lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
       lookup_block bb'.bb_label fn.fn_blocks = SOME bb'` by
       (conj_tac >> irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     `cse_point_has_id fn (bb.bb_label,idx) inst.inst_id ∧
       cse_point_has_id fn (bb'.bb_label,idx') inst.inst_id` by
       fs[cse_point_has_id_def, get_instruction_def, AllCaseEqs()] >>
     `(bb.bb_label,idx) = (bb'.bb_label,idx')` by metis_tac[cse_point_has_id_injective] >>
     qpat_x_assum `(if _ then _ else _) = SOME sn` mp_tac >>
     qpat_assum `inst.inst_id = i.inst_id` (fn th => PURE_REWRITE_TAC [EQT_INTRO th,
       COND_CLAUSES, optionTheory.SOME_11]) >>
     disch_then (SUBST1_TAC o SYM) >>
     `bb'.bb_label = bb.bb_label ∧ idx' = idx` by metis_tac[pairTheory.PAIR_EQ] >>
     qpat_assum `bb'.bb_label = bb.bb_label` (fn th => PURE_REWRITE_TAC [th, avail_state_accessors]) >>
     qpat_assum `idx' = idx` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [] >> conj_tac >- metis_tac[avail_refs_below_mono] >> first_assum ACCEPT_TAC) >>
 `FLOOKUP st.aw_snapshots i.inst_id = SOME sn` by
   (qpat_x_assum `(if _ then _ else _) = SOME sn` mp_tac >>
    qpat_assum `inst.inst_id ≠ i.inst_id` (fn th => PURE_REWRITE_TAC [EQF_INTRO th, COND_CLAUSES]) >>
    disch_then ACCEPT_TAC) >>
 metis_tac[avail_refs_below_mono]
QED


Theorem avail_mint_cse_inv[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧ avail_cse_inv fn cr st ∧
 avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 (∀key. key ∈ FDOM ae ⇒ avail_refs_below st.aw_next key) ∧
 MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
 get_instruction bb idx = SOME inst ∧ inst.inst_opcode ≠ PHI ∧
 key = avail_key (dfg_build_function fn) st.aw_reps inst ⇒
 ∃cr'. (∀t. t < st.aw_next ⇒ cr' t = cr t) ∧
   avail_cse_inv fn cr' (st with <|
     aw_snapshots := st.aw_snapshots |+ (inst.inst_id, <|as_exprs := ae; as_reps := st.aw_reps|>);
     aw_reps := st.aw_reps |+ (inst.inst_id, st.aw_next);
     aw_keys := st.aw_keys |+ (st.aw_next, key); aw_next := SUC st.aw_next |>) ∧
   avail_key_before fn cr' key inst.inst_id ∧
   ∀ctx fuel0 s0 events n db s.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr' s key inst
Proof
 strip_tac >>
 qabbrev_tac `cr' = λt. if t = st.aw_next then inst else cr t` >>
 `∀t. t < st.aw_next ⇒ cr' t = cr t` by (simp[Abbr `cr'`] >> decide_tac) >>
 `cr' st.aw_next = inst` by simp[Abbr `cr'`] >>
 `avail_cse_inv fn cr' st` by metis_tac[avail_cse_inv_cr_agree] >>
 `avail_refs_below st.aw_next key` by metis_tac[avail_transfer_key_bounded] >>
 `avail_key_before fn cr' key inst.inst_id` by metis_tac[avail_transfer_key_before] >>
 `avail_table_ok fn cr' ae (bb.bb_label,idx)` by metis_tac[avail_table_ok_cr_agree] >>
 `∀ctx fuel0 s0 events n db s.
    cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
    get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr' s key inst` by
   (rpt gen_tac >> strip_tac >>
    qpat_x_assum `key = avail_key _ _ _` (fn th => PURE_REWRITE_TAC [th]) >>
    irule avail_transfer_key_aligned >> metis_tac[]) >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_fn_insts, listTheory.EL_MEM]) >>
 `st.aw_next ∉ FDOM st.aw_keys` by
   (fs[avail_cse_inv_def, avail_keys_bounded_def] >> strip_tac >> res_tac >> decide_tac) >>
 `∀d. ¬avail_holds st st.aw_next d` by
   (fs[avail_cse_inv_def, avail_holds_def] >> metis_tac[]) >>
 qexists_tac `cr'` >> simp[] >> conj_tac >| [ALL_TAC, metis_tac[]] >>
 irule avail_record_cse_inv >>
 simp[FDOM_FUPDATE, SUBMAP_FUPDATE] >> rpt conj_tac
 >- (simp[FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[])
 >- (fs[avail_cse_inv_def, avail_keys_bounded_def] >>
     rpt strip_tac >> res_tac >> decide_tac)
 >- (irule (Q.INST [`rep_key` |-> `key`] avail_record_token_binding) >>
     simp[FLOOKUP_UPDATE, AllCaseEqs()] >>
     rpt conj_tac
     >- (qexists_tac `key` >> simp[] >> conj_tac >- metis_tac[] >>
         metis_tac[avail_key_operands])
     >- metis_tac[cse_path_preorder_reflexive, relationTheory.reflexive_def]
     >> fs[avail_cse_inv_def]) >>
 qexistsl_tac [`bb`, `idx`] >> simp[]
QED

Theorem avail_reuse_cse_inv[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧ avail_cse_inv fn cr st ∧
 avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 (∀key. key ∈ FDOM ae ⇒ avail_refs_below st.aw_next key) ∧
 MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
 get_instruction bb idx = SOME inst ∧ inst.inst_opcode ≠ PHI ∧
 FLOOKUP ae (avail_key (dfg_build_function fn) st.aw_reps inst) = SOME xs ∧
 MEM src xs ∧ FLOOKUP st.aw_reps src.inst_id = SOME rep ∧
 FLOOKUP st.aw_keys rep = SOME key ⇒
 avail_cse_inv fn cr (st with <|
   aw_snapshots := st.aw_snapshots |+ (inst.inst_id, <|as_exprs := ae; as_reps := st.aw_reps|>);
   aw_reps := st.aw_reps |+ (inst.inst_id, rep)|>) ∧
 avail_key_before fn cr key inst.inst_id ∧
 ∀ctx fuel0 s0 events n db s.
   cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
   get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr s key inst
Proof
 strip_tac >> drule_all avail_hit_binding >> strip_tac >>
 `∃args. key = ExprOp inst.inst_opcode args` by
   (`MEM src (fn_insts fn) ∧ avail_holds st rep src` by
      (fs[avail_table_ok_def, avail_holds_def] >> metis_tac[]) >>
    `src.inst_opcode = inst.inst_opcode` by
      (fs[avail_table_ok_def] >> metis_tac[avail_key_operands, avail_expr_11]) >>
    fs[avail_cse_inv_def, cse_token_binding_def] >> metis_tac[]) >>
 `rep ∈ FDOM st.aw_keys` by fs[FLOOKUP_DEF] >>
 simp[] >> conj_tac >| [ALL_TAC, metis_tac[]] >>
 mp_tac (Q.INST [`next` |-> `st.aw_next`, `keys` |-> `st.aw_keys`,
     `bb` |-> `bb`, `idx` |-> `idx`, `inst` |-> `inst`, `rep` |-> `rep`,
     `ae` |-> `ae`, `cr` |-> `cr`, `fn` |-> `fn`] avail_record_cse_inv) >>
 simp[] >> disch_then irule >> conj_tac
 >- fs[avail_cse_inv_def, avail_keys_bounded_def] >>
 mp_tac (Q.INST [`next` |-> `st.aw_next`, `keys` |-> `st.aw_keys`,
     `rep_key` |-> `key`, `inst` |-> `inst`, `rep` |-> `rep`,
     `ae` |-> `ae`, `cr` |-> `cr`, `fn` |-> `fn`] avail_record_token_binding) >>
 simp[] >> disch_then irule >> conj_tac
 >- (fs[avail_cse_inv_def] >> metis_tac[]) >>
 conj_tac >- metis_tac[] >>
 conj_tac
 >- (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_fn_insts, listTheory.EL_MEM]) >>
 fs[avail_cse_inv_def]
QED

Theorem avail_aligned_pair[local]:
 avail_aligned cr s (ExprOp opc args) src ∧
 avail_aligned cr t (ExprOp opc args) inst ∧
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args ⇒
 src.inst_opcode = inst.inst_opcode ∧
 (MAP (λop. eval_operand op s) src.inst_operands =
    MAP (λop. eval_operand op t) inst.inst_operands ∨
  (is_commutative inst.inst_opcode ∧
   LENGTH src.inst_operands = 2 ∧ LENGTH inst.inst_operands = 2 ∧
   MAP (λop. eval_operand op s) src.inst_operands =
     REVERSE (MAP (λop. eval_operand op t) inst.inst_operands)))
Proof
 simp[avail_aligned_def] >> rpt strip_tac >> gvs[] >>
 metis_tac[listTheory.LENGTH_MAP, listTheory.LENGTH_REVERSE,
           listTheory.REVERSE_REVERSE]
QED

Theorem cse_singleton_repeat_succeeds[local]:
 inst_wf src ∧ src.inst_outputs = [x] ∧
 ¬is_pseudo src.inst_opcode ∧ src.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator src.inst_opcode ∧ ¬avail_nonidempotent src.inst_opcode ∧
 ¬is_alloca_op src.inst_opcode ∧ step_inst n ctx src s = OK t ⇒
 ∀k. ∃j v. inst_wf j ∧ j.inst_opcode = src.inst_opcode ∧ j.inst_outputs = [x] ∧
   MAP (λop. eval_operand op (t with vs_inst_idx := k)) j.inst_operands =
     MAP (λop. eval_operand op s) src.inst_operands ∧
   step_inst n ctx j (t with vs_inst_idx := k) = OK v
Proof
 strip_tac >> gen_tac >>
 `∃w. t = update_var x w s` by
   (mp_tac (Q.INST [`inst` |-> `src`, `x` |-> `x`, `s` |-> `s`,
                   `n` |-> `n`, `ctx` |-> `ctx`] cse_singleton_result_shape) >>
    simp[]) >>
 `t.vs_labels = s.vs_labels` by simp[update_var_def] >>
 mp_tac (Q.INST [`i` |-> `src`, `s` |-> `t with vs_inst_idx := k`,
                  `s'` |-> `s`, `fuel` |-> `n`, `ctx` |-> `ctx`] cse_query_operands_closed) >>
 impl_tac >- simp[update_var_def] >> strip_tac >>
 `j.inst_opcode ≠ INVOKE` by
   (strip_tac >> gvs[avail_nonidempotent_def, is_nonidempotent_def]) >>
 `step_inst_base j s = OK t` by fs[step_inst_non_invoke] >>
 `∃v. step_inst_base j (t with vs_inst_idx := k) = OK v` by
   (irule cse_query_base_success >> simp[] >> qexistsl [`s`, `t`] >>
    fs[update_var_def]) >>
 qexistsl [`j`, `v`] >> fs[step_inst_non_invoke]
QED

Theorem avail_new_singleton_query[local]:
 inst_wf src ∧ src.inst_outputs = [x] ∧
 ¬is_pseudo src.inst_opcode ∧ src.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator src.inst_opcode ∧ ¬avail_nonidempotent src.inst_opcode ∧
 ¬is_alloca_op src.inst_opcode ∧ step_inst n ctx src s = OK t ∧
 avail_aligned cr s (ExprOp opc args) src ∧
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args ⇒
 ∃w. lookup_var x t = SOME w ∧
     ∀fuel i y v k.
       inst_wf i ∧ i.inst_outputs = [y] ∧
       avail_aligned cr (t with vs_inst_idx := k) (ExprOp opc args) i ∧
       step_inst fuel ctx i (t with vs_inst_idx := k) = OK v ⇒
       lookup_var y v = SOME w
Proof
 strip_tac >>
 `∃w. t = update_var x w s` by
   (mp_tac (Q.INST [`inst` |-> `src`, `x` |-> `x`, `s` |-> `s`,
                   `n` |-> `n`, `ctx` |-> `ctx`] cse_singleton_result_shape) >>
    simp[]) >>
 qexists_tac `w` >> conj_tac
 >- simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
 rpt gen_tac >> strip_tac >>
 `MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr (t with vs_inst_idx := k)) args`
   by simp[avail_key_idx_update] >>
 drule_all avail_aligned_pair >> strip_tac >>
 mp_tac (Q.INST [`src` |-> `src`, `inst` |-> `i`, `y` |-> `x`, `x` |-> `y`,
      `u` |-> `s`, `v` |-> `t`, `s` |-> `t with vs_inst_idx := k`, `t` |-> `v`,
      `m` |-> `n`, `n` |-> `fuel`, `ctx` |-> `ctx`] cse_singleton_footprint_replay) >>
 qpat_assum `src.inst_opcode = i.inst_opcode` (fn th => rewrite_tac[GSYM th]) >>
 simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE, mload_def,
      read_memory_def, sload_def, tload_def, contract_storage_def, contract_transient_def]
QED

Theorem avail_new_zero_replay[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 inst_wf src ∧ src.inst_outputs = [] ∧
 ¬is_pseudo src.inst_opcode ∧ src.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator src.inst_opcode ∧ ¬avail_nonidempotent src.inst_opcode ∧
 ¬is_alloca_op src.inst_opcode ∧ ¬avail_self_conflict actx src ∧
 inst.inst_opcode = src.inst_opcode ∧
 MAP (λop. eval_operand op s) src.inst_operands =
   MAP (λop. eval_operand op (t with vs_inst_idx := k)) inst.inst_operands ∧
 step_inst n ctx src s = OK t ∧
 step_inst fuel ctx inst (t with vs_inst_idx := k) = OK out ⇒
 out = t with vs_inst_idx := k
Proof
 strip_tac >>
 `src.inst_opcode ≠ INVOKE` by
   (strip_tac >> fs[avail_nonidempotent_def, is_nonidempotent_def]) >>
 `inst.inst_opcode ≠ INVOKE` by simp[] >>
 `step_inst_base src s = OK t ∧
  step_inst_base inst (t with vs_inst_idx := k) = OK out` by fs[step_inst_non_invoke] >>
 `MEM src.inst_opcode
    [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY; DLOADBYTES;
     CODECOPY; EXTCODECOPY; MCOPY; SSTORE; TSTORE; NOP; ASSERT; ASSERT_UNREACHABLE]` by
   (qpat_x_assum `inst_wf src` mp_tac >> Cases_on `src.inst_opcode` >>
    gvs[is_pseudo_def, is_terminator_def, avail_nonidempotent_def, is_nonidempotent_def] >>
    simp[inst_wf_def]) >>
 Cases_on `src.inst_opcode = NOP`
 >- (gvs[] >> cseReplayLib.selected_base_tac >> gvs[]) >>
 Cases_on `src.inst_opcode = ASSERT ∨ src.inst_opcode = ASSERT_UNREACHABLE`
 >- (irule cse_selected_assert_identity >> qexists_tac `inst` >> fs[]) >>
 Cases_on `src.inst_opcode = SSTORE`
 >- (irule cse_selected_SSTORE_slot_replay >>
     qexistsl [`inst`, `src`, `s`, `t`] >> simp[sload_def, contract_storage_def]) >>
 Cases_on `src.inst_opcode = TSTORE`
 >- (irule cse_selected_TSTORE_slot_replay >>
     qexistsl [`inst`, `src`, `s`, `t`] >> simp[tload_def, contract_transient_def]) >>
 `MEM src.inst_opcode
   [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY;
    DLOADBYTES; CODECOPY; EXTCODECOPY; MCOPY]` by fs[] >>
 `∀off len. MEM (off,len) (source_memory_write_ranges src s) ⇒
    off + len ≤ LENGTH t.vs_memory` by
   (rpt strip_tac >> drule_all cse_selected_write_extent >> simp[]) >>
 Cases_on `src.inst_opcode = MCOPY`
 >- (irule cse_selected_MCOPY_replay >>
     qexistsl [`inst`, `src`, `s`, `t`] >> simp[] >>
     rpt gen_tac >> disch_tac >>
     `MAP (λop. eval_operand op s) src.inst_operands = [SOME dst; SOME ofs; SOME sz]` by simp[] >>
     `read_memory (w2n ofs) (w2n sz) t = read_memory (w2n ofs) (w2n sz) s` by
       (drule_all cse_mcopy_self_read >> simp[]) >>
     `MEM (w2n dst,w2n sz) (source_memory_write_ranges src s)` by
       (qpat_x_assum `MAP (λop. eval_operand op s) src.inst_operands = [SOME dst; SOME ofs; SOME sz]`
          mp_tac >>
        simp[listTheory.MAP_EQ_CONS] >> rpt strip_tac >>
        gvs[] >> simp[source_memory_write_ranges_def, sized_source_write_range_def] >>
        MAP_EVERY (fn tm => qpat_assum tm (fn th => rewrite_tac[GSYM th]))
          [`SOME dst = eval_operand _ s`, `SOME ofs = eval_operand _ s`,
           `SOME sz = eval_operand _ s`] >> simp[]) >>
     qpat_x_assum `∀off len. MEM (off,len) (source_memory_write_ranges src s) ⇒ _`
       drule >> fs[read_memory_def]) >>
 qpat_assum `step_inst n ctx src s = OK t`
   (mp_tac o MATCH_MP cse_step_fixed_observation) >>
 simp[cse_fixed_observation_def] >> strip_tac >>
 `src.inst_opcode = RETURNDATACOPY ⇒ t.vs_returndata = s.vs_returndata` by
   (strip_tac >> irule write_effects_sound_returndata >>
    qexistsl [`ctx`, `n`, `src`] >> simp[write_effects_def]) >>
 `src.inst_opcode = EXTCODECOPY ⇒
    ∀addr. (lookup_account addr t.vs_accounts).code =
           (lookup_account addr s.vs_accounts).code` by
   (strip_tac >>
    `Eff_EXTCODE ∉ write_effects src.inst_opcode` by simp[write_effects_def] >>
    drule_all cse_step_extcode_frame >> simp[]) >>
 irule cse_selected_memory_write_replay >>
 qexistsl [`inst`, `src`, `s`, `t`] >> fs[read_memory_def]
QED

Theorem avail_add_lookup_row[local]:
 FLOOKUP (avail_add ae key inst) k = SOME xs ⇔
 if k = key then xs = option_CASE (FLOOKUP ae key) [] I ++ [inst]
 else FLOOKUP ae k = SOME xs
Proof
 Cases_on `k = key` >> Cases_on `FLOOKUP ae key` >> simp[avail_add_def, FLOOKUP_UPDATE, EQ_SYM_EQ]
QED

Theorem avail_add_table_holds[local]:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 inst_wf src ∧ LENGTH src.inst_outputs ≤ 1 ∧
 (∀xs d. FLOOKUP ae (ExprOp opc args) = SOME xs ∧ MEM d xs ⇒
      inst_wf d ∧ d.inst_opcode = src.inst_opcode) ∧
 ¬is_pseudo src.inst_opcode ∧ src.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator src.inst_opcode ∧ ¬avail_nonidempotent src.inst_opcode ∧
 ¬is_alloca_op src.inst_opcode ∧ ¬avail_self_conflict actx src ∧
 step_inst n ctx src s = OK t ∧ avail_aligned cr s (ExprOp opc args) src ∧
 MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args ∧
 cse_live_run ctx fn fuel0 s0 events src s ∧
 avail_table_holds ctx fn cr ae fuel0 s0 events (t with vs_inst_idx := k) ⇒
 avail_table_holds ctx fn cr (avail_add ae (ExprOp opc args) src)
   fuel0 s0 events (t with vs_inst_idx := k)
Proof
 strip_tac >>
 qabbrev_tac `old = option_CASE (FLOOKUP ae (ExprOp opc args)) [] I` >>
 `∀d. MEM d old ⇒
      ∃xs. FLOOKUP ae (ExprOp opc args) = SOME xs ∧ MEM d xs` by
   (simp[Abbr `old`] >> Cases_on `FLOOKUP ae (ExprOp opc args)` >> simp[]) >>
 `∀d. MEM d old ⇒ LENGTH d.inst_outputs = LENGTH src.inst_outputs` by
   (rpt strip_tac >> `inst_wf d ∧ d.inst_opcode = src.inst_opcode` by metis_tac[] >>
    `src.inst_opcode ≠ INVOKE` by
       (strip_tac >> fs[avail_nonidempotent_def, is_nonidempotent_def]) >>
    qpat_x_assum `inst_wf d` mp_tac >>
    qpat_x_assum `inst_wf src` mp_tac >>
    qpat_assum `d.inst_opcode = src.inst_opcode` (fn th => PURE_REWRITE_TAC[inst_wf_def, th]) >>
    Cases_on `src.inst_opcode` >> simp[] >> rpt strip_tac >> fs[]) >>
 fs[avail_table_holds_def] >>
 rpt gen_tac >> Cases_on `key = ExprOp opc args`
 >- (
     simp[avail_add_lookup_row] >>
     qpat_assum `Abbrev (old = _)`
       (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     disch_then SUBST1_TAC >> simp[listTheory.MEM_APPEND] >>
     Cases_on `src.inst_outputs`
     >- (disj2_tac >> conj_tac
         >- (rpt gen_tac >> strip_tac >>
             `MAP (avail_ref_opt cr s) args =
               MAP (avail_ref_opt cr (t with vs_inst_idx := k)) args` by
               simp[avail_key_idx_update] >>
             `¬is_commutative i.inst_opcode` by metis_tac[cse_zero_not_commutative] >>
             drule_all avail_aligned_pair >> simp[] >> strip_tac >>
             irule avail_new_zero_replay >>
             qexistsl_tac [`actx`, `ctx`, `fuel`, `i`, `n`, `s`, `src`] >> simp[]) >>
         `s.vs_call_ctx = t.vs_call_ctx` by
           (drule cse_step_fixed_observation >> simp[cse_fixed_observation_def]) >>
         `src.inst_opcode = RETURNDATACOPY ⇒ s.vs_returndata = t.vs_returndata` by
           (strip_tac >> `Eff_RETURNDATA ∉ write_effects src.inst_opcode` by simp[write_effects_def] >>
            metis_tac[write_effects_sound_returndata]) >>
         qx_gen_tac `d` >> Cases_on `d = src` >- (simp[] >> qexists_tac `s` >> simp[]) >>
         strip_tac >> `LENGTH d.inst_outputs = 0` by metis_tac[listTheory.LENGTH] >>
         `d.inst_outputs = []` by fs[] >> simp[] >>
         `∃xs. FLOOKUP ae (ExprOp opc args) = SOME xs ∧ MEM d xs` by metis_tac[] >>
         qpat_x_assum `∀key xs. FLOOKUP ae key = SOME xs ⇒ _`
           (qspecl_then [`ExprOp opc args`, `xs`] mp_tac) >>
         simp[] >> strip_tac >> metis_tac[listTheory.NOT_CONS_NIL]) >>
     rename1 `src.inst_outputs = x::rest` >> `rest = []` by (Cases_on `rest` >> fs[]) >> gvs[] >>
     drule_all avail_new_singleton_query >> strip_tac >>
     disj1_tac >> qexists_tac `w` >> conj_tac
     >- (qx_genl_tac [`fuel`, `i`, `y`, `out`] >> strip_tac >>
         qpat_assum `∀fuel i y v k. _ ⇒ lookup_var y v = SOME w`
           (qspecl_then [`fuel`, `i`, `y`, `out`, `k`] mp_tac) >> simp[]) >>
     qx_gen_tac `d` >> Cases_on `d = src` >- (gvs[] >> qexists_tac `s` >> fs[lookup_var_def]) >>
     strip_tac >>
     `∃xs. FLOOKUP ae (ExprOp opc args) = SOME xs ∧ MEM d xs` by metis_tac[] >>
     `LENGTH d.inst_outputs = 1` by metis_tac[listTheory.LENGTH] >>
     qpat_x_assum `∀key xs. FLOOKUP ae key = SOME xs ⇒ _`
       (qspecl_then [`ExprOp opc args`, `xs`] mp_tac) >>
     simp[] >> disch_then (DISJ_CASES_THEN (fn th =>
       if boolSyntax.is_exists (concl th) then
         qx_choose_then `old_value` strip_assume_tac th
       else strip_assume_tac th >>
         qpat_x_assum `∀d. MEM d xs ⇒ d.inst_outputs = [] ∧ _`
           (qspec_then `d` mp_tac) >> simp[] >> strip_tac >> fs[])) >>
     drule_all cse_singleton_repeat_succeeds >>
     disch_then (qspec_then `k` strip_assume_tac) >>
     `avail_aligned cr (t with vs_inst_idx := k) (ExprOp opc args) j` by
       fs[avail_aligned_def, avail_key_idx_update] >>
     `lookup_var x v = SOME w` by metis_tac[] >>
     `lookup_var x v = SOME old_value` by metis_tac[] >>
     `old_value = w` by fs[] >> metis_tac[]) >>
 simp[avail_add_lookup_row]
QED

Theorem avail_add_table_ok[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
 phi_prefix_length bb.bb_instructions ≤ idx ∧ get_instruction bb idx = SOME inst ∧
 ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
 ¬avail_nonidempotent inst.inst_opcode ∧ ¬avail_self_conflict (avail_cse_ctx fn) inst ∧
 key = ExprOp inst.inst_opcode args ∧ avail_key_before fn cr key inst.inst_id ∧
 (∀ctx fuel0 s0 events n db s.
   cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
   get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr s key inst) ∧
 avail_table_ok fn cr ae (bb.bb_label,SUC idx) ⇒
 avail_table_ok fn cr (avail_add ae key inst) (bb.bb_label,SUC idx)
Proof
 strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 `cse_point_has_id fn (bb.bb_label,idx) inst.inst_id` by
   (fs[cse_point_has_id_def, get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
 simp[avail_table_ok_def] >> rpt conj_tac
 >- (fs[avail_table_ok_def, avail_member_aligned_def] >>
     simp[GSYM RIGHT_EXISTS_AND_THM, GSYM LEFT_FORALL_IMP_THM] >>
     metis_tac[avail_add_source_member])
 >- (rpt gen_tac >> simp[avail_add_lookup_row] >>
     Cases_on `key' = key` >> simp[] >> fs[avail_table_ok_def] >> metis_tac[])
 >- (fs[avail_table_ok_def] >> metis_tac[avail_add_source_member])
 >- (rpt gen_tac >> strip_tac >>
     `(∃ys. FLOOKUP ae key' = SOME ys ∧ MEM src ys) ∨ (key' = key ∧ src = inst)` by
       metis_tac[avail_add_source_member]
     >- (fs[avail_table_ok_def] >> metis_tac[]) >>
     drule_all cse_trace_before_instruction >> strip_tac >>
     qexists_tac `(bb.bb_label,idx)` >>
     gvs[GSYM rich_listTheory.SNOC_APPEND, listTheory.FRONT_SNOC] >>
     metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]) >>
 rpt gen_tac >> strip_tac >>
 drule_all cse_prefix_before_instruction >> strip_tac >> gvs[cse_phase_state_def] >>
 `avail_table_holds ctx fn cr ae fuel0 s0 (pre ++ [CseStep n bb inst s t])
    (t with vs_inst_idx := SUC s.vs_inst_idx)` by
   (irule avail_table_ok_exec >> qexistsl [`bb`, `n`] >> simp[]) >>
 `get_instruction bb s.vs_inst_idx = SOME inst` by simp[] >>
 `avail_aligned cr s (ExprOp inst.inst_opcode args) inst` by metis_tac[] >>
 `cse_static_trace fn (cse_project_trace pre (CseExec n bb s)) ∧
   LAST (cse_project_trace pre (CseExec n bb s)) = (bb.bb_label,s.vs_inst_idx)` by
   metis_tac[cse_prefix_project_exec] >>
 `cse_path_preorder fn inst.inst_id inst.inst_id` by
   metis_tac[cse_path_preorder_reflexive, relationTheory.reflexive_def] >>
 `MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr t) args` by
   (mp_tac (Q.INST [`ps` |-> `cse_project_trace pre (CseExec n bb s)`,
                    `src` |-> `inst`, `opc` |-> `inst.inst_opcode`] avail_key_step_values) >> simp[]) >>
 `cse_live_run ctx fn fuel0 s0 (pre ++ [CseStep n bb inst s t]) inst s` by
   (simp[cse_live_run_def, cse_last_run_def] >>
    qexistsl [`pre`, `n`, `bb`, `t`, `[]`] >> simp[]) >>
 `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
 `¬is_alloca_op inst.inst_opcode` by fs[listTheory.EVERY_MEM] >>
 `∀v. bp_get_ptrs (avail_cse_ctx fn).ac_bp v = []` by
   (irule avail_cse_ctx_empty >> simp[]) >>
 irule avail_add_table_holds >> simp[] >>
 conj_tac
 >- (fs[avail_table_ok_def] >> rpt strip_tac >>
     `MEM d (fn_insts fn) ∧ ∃args'. ExprOp inst.inst_opcode args = ExprOp d.inst_opcode args'`
       by metis_tac[] >>
     fs[] >> metis_tac[fn_inst_wf_def, fn_insts_mem_block]) >>
 conj_tac >- (qexists_tac `avail_cse_ctx fn` >> simp[]) >>
 qexistsl [`n`, `s`] >> simp[]
QED

Theorem avail_remove_pseudo_assign[local]:
 is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ⇒
 avail_remove_conflicts ctx inst ae = ae
Proof
 Cases_on `inst.inst_opcode` >>
 simp[is_pseudo_def, avail_remove_conflicts_def, avail_remove_effect_def,
      write_effects_def, empty_effects_def]
QED

Theorem avail_transfer_table[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
 phi_prefix_length bb.bb_instructions ≤ idx ∧ get_instruction bb idx = SOME inst ∧
 ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
 avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 (∃args. key = ExprOp inst.inst_opcode args) ∧ avail_key_before fn cr key inst.inst_id ∧
 (∀ctx fuel0 s0 events n db s.
   cse_prefix ctx fn fuel0 s0 events (CseExec n db s) ∧
   get_instruction db s.vs_inst_idx = SOME inst ⇒ avail_aligned cr s key inst) ∧
 (∀key. key ∈ FDOM ae ⇒ avail_refs_below next key) ∧ avail_refs_below next key ∧
 out = (if avail_nonidempotent inst.inst_opcode ∨ avail_self_conflict (avail_cse_ctx fn) inst
          then avail_remove_conflicts (avail_cse_ctx fn) inst ae
          else avail_add (avail_remove_conflicts (avail_cse_ctx fn) inst ae) key inst) ⇒
 avail_table_ok fn cr out (bb.bb_label,SUC idx) ∧
 (∀key. key ∈ FDOM out ⇒ avail_refs_below next key)
Proof
 strip_tac >>
 drule_all avail_step_table_ok >> simp[] >> strip_tac >>
 `∀k. k ∈ FDOM (avail_remove_conflicts (avail_cse_ctx fn) inst ae) ⇒
      avail_refs_below next k` by
   metis_tac[avail_remove_conflicts_FDOM_SUBSET, pred_setTheory.SUBSET_DEF] >>
 Cases_on `avail_nonidempotent inst.inst_opcode ∨ avail_self_conflict (avail_cse_ctx fn) inst`
 >- fs[] >>
 gvs[avail_add_FDOM] >>
 conj_tac >| [ALL_TAC, metis_tac[]] >>
 irule (Q.INST [`args` |-> `args`] avail_add_table_ok) >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem avail_transfer_cse_inv:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_cse_inv fn cr st ∧
 avail_table_ok fn cr ae (bb.bb_label,idx) ∧
 (∀key. key ∈ FDOM ae ⇒ avail_refs_below st.aw_next key) ∧
 MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
 phi_prefix_length bb.bb_instructions ≤ idx ∧
 get_instruction bb idx = SOME inst ∧
 avail_transfer_inst (avail_cse_ctx fn) (ae,st) inst = (ae',st') ⇒
 ∃cr'. (∀t. t < st.aw_next ⇒ cr' t = cr t) ∧
   avail_cse_inv fn cr' st' ∧
   avail_table_ok fn cr' ae' (bb.bb_label,SUC idx) ∧
   (∀key. key ∈ FDOM ae' ⇒ avail_refs_below st'.aw_next key)
Proof
 strip_tac >>
 `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
   (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
 drule_all avail_step_table_ok >> strip_tac >>
 Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
          is_terminator inst.inst_opcode`
 >- (gvs[avail_transfer_inst_def] >> qexists_tac `cr` >> simp[] >>
     Cases_on `is_terminator inst.inst_opcode` >> fs[avail_remove_pseudo_assign]) >>
 gvs[] >>
 Cases_on `1 < LENGTH inst.inst_outputs`
 >- (gvs[avail_transfer_inst_def] >> qexists_tac `cr` >> simp[] >>
     metis_tac[avail_remove_conflicts_FDOM_SUBSET, pred_setTheory.SUBSET_DEF]) >>
 `LENGTH inst.inst_outputs ≤ 1 ∧ inst.inst_opcode ≠ PHI ∧
   (avail_cse_ctx fn).ac_dfg = dfg_build_function fn` by
   (fs[avail_cse_ctx_def] >> strip_tac >> fs[is_pseudo_def]) >>
 qabbrev_tac `key = avail_key (dfg_build_function fn) st.aw_reps inst` >>
 qabbrev_tac `existing = OPTION_BIND (avail_get_source ae key)
   (λsrc. OPTION_BIND (FLOOKUP st.aw_reps src.inst_id)
     (λtoken. OPTION_MAP ($,token) (FLOOKUP st.aw_keys token)))` >>
 `∃args. (case existing of NONE => key | SOME (rep,rep_key) => rep_key) =
         ExprOp inst.inst_opcode args` by
   (mp_tac (Q.INST [`p` |-> `(bb.bb_label,idx)`] avail_transfer_rep_key_opcode) >>
    simp[Abbr `key`, Abbr `existing`]) >>
 qpat_x_assum `avail_transfer_inst _ _ _ = _` mp_tac >>
 qpat_assum `Abbrev (key = _)` (fn k =>
   qpat_assum `Abbrev (existing = _)` (fn ex =>
     simp[avail_transfer_inst_def,
          GSYM (REWRITE_RULE[markerTheory.Abbrev_def] k),
          GSYM (REWRITE_RULE[markerTheory.Abbrev_def] ex)])) >>
 Cases_on `existing`
 >- (simp[] >> strip_tac >>
     `key = avail_key (dfg_build_function fn) st.aw_reps inst` by simp[Abbr `key`] >>
     drule_all avail_mint_cse_inv >>
     disch_then (qx_choose_then `cr_new` strip_assume_tac) >>
     `avail_table_ok fn cr_new ae (bb.bb_label,idx)` by metis_tac[avail_table_ok_cr_agree] >>
     `avail_refs_below st.aw_next key` by metis_tac[avail_transfer_key_bounded] >>
     qpat_x_assum `(_ : avail_work_state) = st'` (SUBST_ALL_TAC o SYM) >>
     qexists_tac `cr_new` >> simp[] >>
     irule (Q.INST [`next` |-> `SUC st.aw_next`, `inst` |-> `inst`] avail_transfer_table) >>
     simp[] >> qexistsl [`ae`, `key`] >> rpt conj_tac
     >- metis_tac[avail_refs_below_mono, arithmeticTheory.LESS_EQ_SUC_REFL]
     >- first_assum ACCEPT_TAC
     >- (qexists_tac `args` >>
         qpat_assum `(case NONE of NONE => key | SOME (rep,k) => k) = _` mp_tac >>
         simp_tac (srw_ss()) [])
     >- first_assum (ACCEPT_TAC o SYM)
     >- metis_tac[avail_refs_below_mono, arithmeticTheory.LESS_EQ_SUC_REFL] >>
     first_assum ACCEPT_TAC) >>
 rename1 `Abbrev (SOME hit = _)` >>
 PairCases_on `hit` >> rename1 `Abbrev (SOME (rep,rep_key) = _)` >>
 simp[] >> strip_tac >>
 `∃src xs. FLOOKUP ae key = SOME xs ∧ MEM src xs ∧
     FLOOKUP st.aw_reps src.inst_id = SOME rep ∧ FLOOKUP st.aw_keys rep = SOME rep_key` by
   (qpat_x_assum `Abbrev (SOME (rep,rep_key) = _)`
      (mp_tac o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
    simp[optionTheory.OPTION_BIND_EQUALS_OPTION, optionTheory.OPTION_MAP_EQ_SOME] >>
    simp[avail_get_source_def, AllCaseEqs()] >> metis_tac[listTheory.MEM]) >>
 `FLOOKUP ae (avail_key (dfg_build_function fn) st.aw_reps inst) = SOME xs` by fs[Abbr `key`] >>
 drule_all avail_reuse_cse_inv >> strip_tac >>
 `avail_refs_below st.aw_next rep_key` by
   (fs[avail_cse_inv_def, avail_keys_bounded_def] >>
    `rep ∈ FDOM st.aw_keys` by fs[FLOOKUP_DEF] >>
    metis_tac[avail_refs_below_mono, arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
 qpat_x_assum `(_ : avail_work_state) = st'` (SUBST_ALL_TAC o SYM) >>
 qexists_tac `cr` >> simp[] >>
 irule (Q.INST [`next` |-> `st.aw_next`, `key` |-> `rep_key`,
                `inst` |-> `inst`, `ae` |-> `ae`] avail_transfer_table) >>
 fs[] >> metis_tac[]
QED

Theorem avail_fold_past_phis[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ⇒
 ∀insts cr ae st idx out final.
    insts = DROP idx bb.bb_instructions ∧
    phi_prefix_length bb.bb_instructions ≤ idx ∧ idx ≤ LENGTH bb.bb_instructions ∧
    avail_cse_inv fn cr st ∧ avail_table_ok fn cr ae (bb.bb_label,idx) ∧
    (∀key. key ∈ FDOM ae ⇒ avail_refs_below st.aw_next key) ∧
    FOLDL (avail_transfer_inst (avail_cse_ctx fn)) (ae,st) insts = (out,final) ⇒
    ∃cr'. avail_cse_inv fn cr' final ∧
      avail_table_ok fn cr' out (bb.bb_label,LENGTH bb.bb_instructions) ∧
      (∀key. key ∈ FDOM out ⇒ avail_refs_below final.aw_next key)
Proof
 strip_tac >> Induct
 >- (simp[] >> rpt strip_tac >>
     `idx = LENGTH bb.bb_instructions` by decide_tac >>
     qexists_tac `cr` >> fs[]) >>
 simp[] >>
 qx_genl_tac [`inst`, `cr`, `ae`, `st`, `idx`, `out`, `final`] >>
 strip_tac >>
 `idx < LENGTH bb.bb_instructions` by
   (CCONTR_TAC >> fs[listTheory.DROP_LENGTH_TOO_LONG]) >>
 drule rich_listTheory.DROP_EL_CONS >> strip_tac >>
 `get_instruction bb idx = SOME inst ∧ insts = DROP (SUC idx) bb.bb_instructions` by
   fs[get_instruction_def, arithmeticTheory.ADD1] >>
 Cases_on `avail_transfer_inst (avail_cse_ctx fn) (ae,st) inst` >>
 rename1 `avail_transfer_inst _ _ _ = (mid,mid_st)` >>
 drule_all avail_transfer_cse_inv >> strip_tac >>
 first_x_assum (qspecl_then [`cr'`, `mid`, `mid_st`, `SUC idx`, `out`, `final`] mp_tac) >>
 simp[]
QED

Theorem avail_phi_fold[local]:
 ∀phis state.
   EVERY (λi. i.inst_opcode = PHI) phis ⇒
   FOLDL (avail_transfer_inst ac) state phis = state
Proof
 Induct >> simp[] >> Cases_on `state` >> simp[avail_transfer_inst_def, is_pseudo_def]
QED

Theorem avail_output_update_inv[local]:
 avail_cse_inv fn cr st ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
 avail_table_ok fn cr out (lbl,LENGTH bb.bb_instructions) ∧
 (∀key. key ∈ FDOM out ⇒ avail_refs_below st.aw_next key) ⇒
 avail_cse_inv fn cr (st with <|
   aw_inputs := st.aw_inputs |+ (lbl,input); aw_outputs := st.aw_outputs |+ (lbl,out)|>)
Proof
 simp[avail_cse_inv_def, avail_keys_bounded_def, cse_token_binding_def,
      avail_holds_def, FLOOKUP_UPDATE] >>
 strip_tac >> rpt conj_tac >> rpt strip_tac >>
 gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem avail_process_block_cse_inv:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_cse_inv fn cr st ∧ MEM lbl (cfg_analyze fn).cfg_dfs_pre ⇒
 ∃cr'. avail_cse_inv fn cr'
   (avail_process_block (avail_cse_ctx fn) (cfg_analyze fn)
      (fn_entry_label fn) fn.fn_blocks lbl st)
Proof
 strip_tac >>
 simp[avail_process_block_def] >> IF_CASES_TAC >- metis_tac[] >>
 Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >- metis_tac[] >>
 rename1 `lookup_block lbl fn.fn_blocks = SOME bb` >>
 `bb.bb_label = lbl ∧ MEM bb fn.fn_blocks` by metis_tac[lookup_block_label, lookup_block_MEM] >>
 qabbrev_tac `input = avail_block_input (cfg_analyze fn) (fn_entry_label fn) st lbl` >>
 qabbrev_tac `idx = phi_prefix_length bb.bb_instructions` >>
 `avail_table_ok fn cr input (lbl,idx)` by
   (simp[Abbr `input`, Abbr `idx`] >> irule avail_block_input_table_ok >>
    simp[] >> metis_tac[]) >>
 `∀key. key ∈ FDOM input ⇒ avail_refs_below st.aw_next key` by
   (rpt strip_tac >>
    `∃xs. FLOOKUP input key = SOME xs` by fs[FLOOKUP_DEF] >>
    fs[Abbr `input`] >> drule_all avail_block_input_sources >> strip_tac >>
    Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >- fs[] >>
    fs[] >> metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME]) >>
 `idx ≤ LENGTH bb.bb_instructions` by simp[Abbr `idx`, venomExecProofsTheory.phi_prefix_length_le] >>
 `EVERY (λi. i.inst_opcode = PHI) (TAKE idx bb.bb_instructions)` by
   (simp[Abbr `idx`, listTheory.EVERY_MEM] >> metis_tac[phi_prefix_mem]) >>
 `FOLDL (avail_transfer_inst (avail_cse_ctx fn)) (input,st) bb.bb_instructions =
  FOLDL (avail_transfer_inst (avail_cse_ctx fn)) (input,st) (DROP idx bb.bb_instructions)` by
   (mp_tac (Q.ISPECL [`avail_transfer_inst (avail_cse_ctx fn)`, `(input : avail_exprs, st : avail_work_state)`,
                   `TAKE idx bb.bb_instructions`, `DROP idx bb.bb_instructions`]
              rich_listTheory.FOLDL_APPEND) >>
    simp[avail_phi_fold]) >>
 simp[] >> pairarg_tac >> simp[] >>
 rename1 `FOLDL _ (input,st) (DROP idx _) = (out,final)` >>
 mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`] avail_fold_past_phis) >>
 simp[] >> disch_then (qspecl_then [`cr`, `input`,
                                   `st`, `idx`, `out`, `final`] mp_tac) >>
 simp[Abbr `idx`] >> disch_then (qx_choose_then `cr_new` strip_assume_tac) >>
 qexists_tac `cr_new` >>
 irule (Q.INST [`bb` |-> `bb`] avail_output_update_inv) >> simp[]
QED

Theorem avail_analyze_cse_inv:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_analyze fn = SOME result ⇒
 ∃cr. avail_cse_inv fn cr result
Proof
 strip_tac >>
 mp_tac (Q.INST [`invariant` |-> `λst. ∃cr. avail_cse_inv fn cr st`]
   avail_analyze_invariant) >>
 simp[GSYM avail_cse_ctx_def] >>
 disch_then irule >>
 conj_tac
 >- metis_tac[avail_process_block_cse_inv]
 >> qexists_tac `λn. @d. MEM d (fn_insts fn) ∧ d.inst_id = n` >>
 irule avail_cse_inv_initial >>
 simp[GSYM rich_listTheory.FOLDL_MAP, GSYM arithmeticTheory.LESS_EQ_IFF_LESS_SUC] >>
 rpt strip_tac >> irule irSupplyTheory.foldl_max_bound >>
 simp[listTheory.MEM_MAP] >> metis_tac[]
QED

Theorem avail_final_member_replay:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_analyze fn = SOME result ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 FLOOKUP result.aw_snapshots inst.inst_id = SOME sn ∧
 avail_result_key result inst = SOME key ∧
 FLOOKUP sn.as_exprs key = SOME xs ∧ MEM src xs ∧
 step_inst n ctx inst s = OK t ⇒
 (∀x. inst.inst_outputs = [x] ⇒
    ∃y w. src.inst_outputs = [y] ∧ lookup_var y s = SOME w ∧ lookup_var x t = SOME w) ∧
 (inst.inst_outputs = [] ⇒ src.inst_outputs = [] ∧ t = s)
Proof
 strip_tac >> drule_all avail_analyze_cse_inv >> strip_tac >>
 drule_all avail_snapshot_member_replay >> simp[]
QED

Theorem cse_zero_repeat_result[local]:
 inst_wf inst ∧ inst.inst_outputs = [] ∧
 ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator inst.inst_opcode ∧ ¬avail_nonidempotent inst.inst_opcode ∧
 ¬is_alloca_op inst.inst_opcode ∧ inst.inst_opcode ≠ BUMP ∧
 src.inst_opcode = inst.inst_opcode ∧ step_inst m ctx src u = OK v ∧
 MAP (λop. eval_operand op u) src.inst_operands =
 MAP (λop. eval_operand op s) inst.inst_operands ∧
 u.vs_call_ctx = s.vs_call_ctx ∧
 (inst.inst_opcode = RETURNDATACOPY ⇒ u.vs_returndata = s.vs_returndata) ⇒
 (∃e. step_inst n ctx inst s = Error e) ∨ (∃t. step_inst n ctx inst s = OK t)
Proof
 strip_tac >>
 Cases_on `inst.inst_opcode = MCOPY`
 >- (simp[step_inst_non_invoke] >> cseReplayLib.selected_base_tac >>
     rpt (CASE_TAC >> gvs[])) >>
 `¬has_conflicting_effects inst.inst_opcode` by
   (Cases_on `inst.inst_opcode` >>
    gvs[is_pseudo_def, is_terminator_def, avail_nonidempotent_def,
        is_nonidempotent_def, is_alloca_op_def] >>
    gvs[inst_wf_def, has_conflicting_effects_def, read_effects_def, write_effects_def,
        empty_effects_def, pred_setTheory.EXTENSION]) >>
 irule cse_zero_result_normal >>
 qexistsl_tac [`ctx`, `inst`, `m`, `n`, `s`, `src`, `u`, `v`] >> simp[]
QED

Theorem avail_final_zero_result:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_analyze fn = SOME result ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ∧
 FLOOKUP result.aw_snapshots inst.inst_id = SOME sn ∧
 avail_result_key result inst = SOME key ∧
 FLOOKUP sn.as_exprs key = SOME xs ∧ MEM src xs ∧ inst.inst_outputs = [] ⇒
 (∃e. step_inst n ctx inst s = Error e) ∨ (∃t. step_inst n ctx inst s = OK t)
Proof
 strip_tac >>
 drule_all avail_analyze_cse_inv >> strip_tac >>
 drule_all cse_prefix_exec_control >> strip_tac >>
 `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 `inst_wf inst ∧ ¬is_alloca_op inst.inst_opcode ∧ inst.inst_opcode ≠ BUMP` by
   (fs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[fn_insts_mem_block]) >>
 fs[avail_cse_inv_def] >>
 `avail_table_ok fn cr sn.as_exprs (bb.bb_label,s.vs_inst_idx)` by metis_tac[] >>
 `avail_aligned cr s key inst` by
   (fs[avail_result_key_def, optionTheory.OPTION_BIND_EQUALS_OPTION,
       avail_holds_def, cse_token_binding_def] >> metis_tac[]) >>
 `∃args. key = ExprOp src.inst_opcode args` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `inst.inst_opcode = src.inst_opcode` by fs[avail_aligned_def] >>
 `¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
   ¬is_terminator inst.inst_opcode ∧ ¬avail_nonidempotent inst.inst_opcode` by
   (fs[avail_table_ok_def] >> metis_tac[]) >>
 `avail_table_holds ctx fn cr sn.as_exprs fuel0 s0 events s` by
   (fs[avail_table_ok_def] >>
    qpat_x_assum `∀ctx fuel0 s0 events ph. _`
      (qspecl_then [`ctx`, `fuel0`, `s0`, `events`, `CseExec n bb s`] mp_tac) >>
    simp[cse_table_point_def, cse_phase_state_def]) >>
 `inst_wf src` by (fs[avail_table_ok_def, fn_inst_wf_def] >> metis_tac[fn_insts_mem_block]) >>
 `src.inst_outputs = []` by
   (`inst.inst_opcode ≠ INVOKE` by
      (strip_tac >> gvs[avail_nonidempotent_def, is_nonidempotent_def]) >>
    `LENGTH src.inst_outputs = LENGTH inst.inst_outputs` by
      metis_tac[inst_wf_same_opcode_output_length] >> Cases_on `src.inst_outputs` >> gvs[]) >>
 `∃u. cse_live_run ctx fn fuel0 s0 events src u ∧
       u.vs_call_ctx = s.vs_call_ctx ∧
       (src.inst_opcode = RETURNDATACOPY ⇒ u.vs_returndata = s.vs_returndata)` by
   (fs[avail_table_holds_def] >>
    qpat_x_assum `∀key xs. FLOOKUP sn.as_exprs key = SOME xs ⇒ _`
      (qspecl_then [`key`, `xs`] mp_tac) >>
    simp[] >> strip_tac >> metis_tac[listTheory.NOT_CONS_NIL]) >>
 `avail_aligned cr u key src ∧
   MAP (avail_ref_opt cr s) args = MAP (avail_ref_opt cr u) args` by
   (qpat_assum `key = ExprOp src.inst_opcode args` (fn th => SUBST_ALL_TAC th) >>
    drule_all avail_live_source_operands >> simp[]) >>
 `¬is_commutative inst.inst_opcode` by metis_tac[cse_zero_not_commutative] >>
 `MAP (λop. eval_operand op u) src.inst_operands =
   MAP (λop. eval_operand op s) inst.inst_operands` by
   (fs[avail_aligned_def] >> metis_tac[avail_expr_11]) >>
 fs[cse_live_run_def, cse_last_run_def] >>
 `MEM (CseStep m db src u t) events` by simp[listTheory.MEM_APPEND] >>
 `step_inst m ctx src u = OK t` by
   (drule_all cse_prefix_event_provenance >> simp[]) >>
 irule cse_zero_repeat_result >>
 simp[] >> qexistsl_tac [`m`, `src`, `u`, `t`] >> simp[]
QED
