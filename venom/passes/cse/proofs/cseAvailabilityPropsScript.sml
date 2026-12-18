Theory cseAvailabilityProps
Ancestors cseHistoryProps cseExecutionProps cseCanonProps availExprDefs
  availOverwriteProofs dfgDefs cfgDefs basePtrDefs venomExecSemantics
  cseReplayProps cseObservationProps cseSsaProps dfgAnalysisProps
  cfgAnalysisProps cfgCorrectnessProof cfgHelpers
  venomWf venomInstIdsProps venomFnInstsProofs venomExecProps
  venomInst venomState venomEffects finite_map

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
              i.inst_outputs = [y] ∧ avail_aligned cr s key i ∧
              step_inst fuel ctx i s = OK t ⇒ lookup_var y t = SOME w) ∧
           ∀src. MEM src xs ⇒
             ∃u y. cse_live_run ctx fn fuel0 s0 events src u ∧
                   src.inst_outputs = [y] ∧ lookup_var y s = SOME w) ∨
      ((∀fuel i t.
          i.inst_outputs = [] ∧ avail_aligned cr s key i ∧
          step_inst fuel ctx i s = OK t ⇒ t = s) ∧
       ∀src. MEM src xs ⇒
         src.inst_outputs = [] ∧ ∃u. cse_live_run ctx fn fuel0 s0 events src u)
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
