(*
 * SCCP — Convergence Proofs
 *
 * Measure definitions, invariant preservation, and monotonicity
 * for the sccp_lattice. Proves that sccp analysis terminates.
 *
 * EXPORTED: sccp_join_absorption, cfg_edge_symmetry_sccp,
 *   sccp_measure_bounded, sccp_measure_monotone,
 *   sccp_measure_inv_preserved, sccp_worklist_initial
 *)

Theory sccpConvergence
Ancestors
  sccpDefs dfAnalyzeProps dfAnalyzeProofs cfgAnalysisProps
  venomInst venomWf venomState finite_map list pred_set arithmetic
  dfAnalyzeDefs latticeDefs worklistDefs worklistWfProofs option
  venomFnInstsProofs
Libs
  BasicProvers

(* ===== Per-value measure ===== *)

(* Measure for a single const_val.
   CL_Top = 0 (no information yet).
   CL_Const/CL_Label = 1 (partial information).
   CL_Bottom = 2 (conflicting/unknown).
   This INCREASES monotonically under const_meet. *)
Definition const_val_measure_def:
  const_val_measure CL_Top = (0:num) /\
  const_val_measure (CL_Const _) = 1 /\
  const_val_measure (CL_Label _) = 1 /\
  const_val_measure CL_Bottom = 2
End

(* const_meet absorption — key lattice property *)
Theorem const_meet_absorption[local]:
  !a b. const_meet (const_meet a b) b = const_meet a b
Proof
  Cases >> Cases >> simp[const_meet_def] >> rw[] >> simp[const_meet_def]
QED

(* const_val_measure is monotone under const_meet *)
Theorem const_val_measure_mono[local]:
  !a b. const_val_measure a <= const_val_measure (const_meet a b)
Proof
  Cases >> Cases >> simp[const_meet_def, const_val_measure_def] >>
  rw[] >> simp[const_val_measure_def]
QED

(* const_val_measure is strictly increasing when const_meet changes *)
Theorem const_val_measure_strict[local]:
  !a b. const_meet a b <> a ==>
        const_val_measure a < const_val_measure (const_meet a b)
Proof
  Cases >> Cases >> simp[const_meet_def, const_val_measure_def] >>
  rw[] >> simp[const_val_measure_def]
QED

(* ===== sccp_join properties ===== *)

(* sccp_join absorption: join(join(a,b), b) = join(a,b) *)
Theorem sccp_join_absorption:
  !a b. sccp_join (sccp_join a b) b = sccp_join a b
Proof
  rpt gen_tac >>
  simp[sccp_join_def, sccp_lattice_component_equality,
       GSYM FUNION_ASSOC, GSYM DISJ_ASSOC] >>
  simp[fmap_eq_flookup, FLOOKUP_FMAP_MAP2, FLOOKUP_FUNION] >>
  gen_tac >>
  Cases_on `FLOOKUP a.sl_vals x` >> Cases_on `FLOOKUP b.sl_vals x` >>
  gvs[FLOOKUP_FMAP_MAP2, FLOOKUP_FUNION, const_lookup_def,
      const_meet_def, const_meet_absorption] >>
  rename1 `const_meet cv cv = cv` >> Cases_on `cv` >> simp[const_meet_def]
QED

(* Use cfg_edge_symmetry_uncond from cfgAnalysisPropsTheory *)

(* ===== Invariant ===== *)

Definition sccp_label_universe_def:
  sccp_label_universe fn =
    fn_labels fn ++
    MAP THE (FILTER IS_SOME
      (FLAT (MAP (\inst. MAP get_label inst.inst_operands) (fn_insts fn))))
End

Definition sccp_lattice_bounded_def:
  sccp_lattice_bounded fn (lat : sccp_lattice) <=>
    FDOM lat.sl_vals SUBSET set (fn_all_assignments fn) /\
    FDOM lat.sl_targets SUBSET set (sccp_label_universe fn) /\
    (!v lbl. FLOOKUP lat.sl_vals v = SOME (CL_Label lbl) ==>
       MEM lbl (sccp_label_universe fn))
End

Definition sccp_state_inv_def:
  sccp_state_inv fn (st : sccp_lattice df_state) <=>
    (!lbl lat. FLOOKUP st.ds_boundary lbl = SOME lat ==>
       sccp_lattice_bounded fn lat) /\
    (!k lat. FLOOKUP st.ds_inst k = SOME lat ==>
       sccp_lattice_bounded fn lat)
End

(* Extended invariant for convergence *)
Definition sccp_measure_inv_def:
  sccp_measure_inv fn (st : sccp_lattice df_state) <=>
    wf_function fn /\
    sccp_state_inv fn st /\
    (let transfer = sccp_transfer_inst fn in
     let instrs_of lbl = case lookup_block lbl fn.fn_blocks of
                           NONE => [] | SOME bb => bb.bb_instructions in
     (* C3: fold coherence *)
     (!lbl v0. FLOOKUP st.ds_inst (lbl, 0n) = SOME v0 ==>
        !k v. FLOOKUP (SND (df_fold_block Forward transfer
                 lbl (instrs_of lbl) v0)) k = SOME v ==>
          FLOOKUP st.ds_inst k = SOME v) /\
     (* C4: key closure *)
     (!lbl j. (lbl, j) IN FDOM st.ds_inst ==>
        (lbl, 0n) IN FDOM st.ds_inst) /\
     (* C5: processed implies boundary exists *)
     (!lbl. (lbl, 0n) IN FDOM st.ds_inst ==>
        lbl IN FDOM st.ds_boundary))
End

(* ===== Measure definitions ===== *)

(* Per-boundary-value measure: sum of const_val_measures over all
   assignment variables + domain size + target count + executability.
   Domain size is needed because FDOM can grow with CL_Top entries
   which don't change const_lookup but do change the fmap.
   Uses const_lookup which returns CL_Top for missing keys. *)
Definition sccp_val_measure_def:
  sccp_val_measure fn (lat : sccp_lattice) =
    SUM (MAP (\v. const_val_measure (const_lookup lat.sl_vals v))
             (fn_all_assignments fn)) +
    CARD (FDOM lat.sl_vals INTER set (fn_all_assignments fn)) +
    CARD (FDOM lat.sl_targets INTER set (sccp_label_universe fn)) +
    (if lat.sl_executable then 1 else 0)
End

(* Boundary measure: sum over all worklist-processable labels *)
Definition sccp_boundary_measure_def:
  sccp_boundary_measure fn (st : sccp_lattice df_state) =
    SUM (MAP (\lbl. sccp_val_measure fn (df_boundary sccp_bottom st lbl))
             (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre))
End

(* Joined value for SCCP at a label *)
Definition sccp_joined_def:
  sccp_joined fn st lbl =
    let cfg = cfg_analyze fn in
    let edge_vals = MAP (\nbr. sccp_edge_transfer fn nbr lbl
                                 (df_boundary sccp_bottom st nbr))
                        (cfg_preds_of cfg lbl) in
    let base = (case edge_vals of
                  [] => sccp_bottom
                | _ => FOLDL sccp_join sccp_bottom edge_vals) in
    case fn_entry_label fn of
      NONE => base
    | SOME ev_lbl =>
        if lbl = ev_lbl then
          sccp_join (sccp_bottom with sl_executable := T) base
        else base
End

(* Fresh count: labels whose stored v0 matches current joined value *)
Definition sccp_fresh_count_def:
  sccp_fresh_count fn (st : sccp_lattice df_state) =
    CARD {lbl | MEM lbl (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre) /\
                (lbl, 0n) IN FDOM st.ds_inst /\
                FLOOKUP st.ds_inst (lbl, 0n) =
                SOME (sccp_joined fn st lbl)}
End

(* Full measure:
   W * boundary_sum + inst_slots + fresh_count + dfs_visited *)
Definition sccp_measure_def:
  sccp_measure fn (st : sccp_lattice df_state) =
    let dfs_pre = (cfg_analyze fn).cfg_dfs_pre in
    let all_count = LENGTH (fn_labels fn) + LENGTH dfs_pre in
    (all_count + 1) * sccp_boundary_measure fn st +
    CARD (FDOM st.ds_inst INTER df_valid_inst_keys fn.fn_blocks) +
    sccp_fresh_count fn st +
    CARD (FDOM st.ds_boundary INTER set dfs_pre)
End

(* Upper bound *)
Definition sccp_measure_bound_def:
  sccp_measure_bound fn =
    let nlabels = LENGTH (fn_labels fn) in
    let total_slots = df_total_inst_slots fn.fn_blocks in
    let ndfs = LENGTH (cfg_analyze fn).cfg_dfs_pre in
    let all_count = nlabels + ndfs in
    let max_vars = LENGTH (fn_all_assignments fn) in
    let max_labels = LENGTH (sccp_label_universe fn) in
    let per_val_bound = 2 * max_vars + max_vars + max_labels + 1 in
    (all_count + 1) * (per_val_bound * (nlabels + ndfs)) +
    total_slots +
    (nlabels + ndfs) +
    ndfs
End

(* ===== sccp_val_measure is bounded ===== *)

Theorem sccp_val_measure_bounded[local]:
  !fn lat.
    FDOM lat.sl_vals SUBSET set (fn_all_assignments fn) /\
    FDOM lat.sl_targets SUBSET set (sccp_label_universe fn) ==>
    sccp_val_measure fn lat <=
    2 * LENGTH (fn_all_assignments fn) +
    LENGTH (fn_all_assignments fn) + LENGTH (sccp_label_universe fn) + 1
Proof
  rpt strip_tac >>
  simp[sccp_val_measure_def] >>
  `SUM (MAP (\v. const_val_measure (const_lookup lat.sl_vals v))
           (fn_all_assignments fn)) <=
   2 * LENGTH (fn_all_assignments fn)` by (
    irule sum_map_le_bound >>
    simp[EVERY_MEM] >> rpt strip_tac >>
    Cases_on `const_lookup lat.sl_vals x` >>
    simp[const_val_measure_def]) >>
  `CARD (FDOM lat.sl_vals INTER set (fn_all_assignments fn)) <=
   LENGTH (fn_all_assignments fn)` by (
    irule LESS_EQ_TRANS >>
    qexists_tac `CARD (set (fn_all_assignments fn))` >>
    simp[CARD_LIST_TO_SET] >>
    irule CARD_SUBSET >> simp[FINITE_LIST_TO_SET]) >>
  `CARD (FDOM lat.sl_targets INTER set (sccp_label_universe fn)) <=
   LENGTH (sccp_label_universe fn)` by (
    irule LESS_EQ_TRANS >>
    qexists_tac `CARD (set (sccp_label_universe fn))` >>
    simp[CARD_LIST_TO_SET] >>
    irule CARD_SUBSET >> simp[FINITE_LIST_TO_SET]) >>
  Cases_on `lat.sl_executable` >> simp[]
QED

(* Bottom satisfies the invariant *)
Theorem sccp_bottom_inv[local]:
  !fn. sccp_lattice_bounded fn sccp_bottom
Proof
  simp[sccp_bottom_def, sccp_lattice_bounded_def]
QED

(* df_boundary for sccp *)
Triviality sccp_df_boundary_inv[local]:
  !fn st lbl.
    sccp_state_inv fn st ==>
    sccp_lattice_bounded fn (df_boundary sccp_bottom st lbl)
Proof
  rpt strip_tac >> simp[df_boundary_def] >>
  Cases_on `FLOOKUP st.ds_boundary lbl` >> simp[sccp_bottom_inv] >>
  fs[sccp_state_inv_def] >> res_tac
QED

(* ===== Measure bounded ===== *)

Triviality sccp_val_measure_boundary_le[local]:
  !fn st lbl.
    sccp_state_inv fn st ==>
    sccp_val_measure fn (df_boundary sccp_bottom st lbl) <=
    3 * LENGTH (fn_all_assignments fn) + LENGTH (sccp_label_universe fn) + 1
Proof
  rpt strip_tac >> irule LESS_EQ_TRANS >>
  irule_at Any sccp_val_measure_bounded >> simp[] >>
  drule_then (qspec_then `lbl` mp_tac) sccp_df_boundary_inv >>
  simp[sccp_lattice_bounded_def]
QED

Theorem sccp_measure_bounded:
  !fn st.
    sccp_state_inv fn st ==>
    sccp_measure fn st <= sccp_measure_bound fn
Proof
  rpt strip_tac >>
  (* Bound 1: boundary measure *)
  `sccp_boundary_measure fn st <=
   (3 * LENGTH (fn_all_assignments fn) + LENGTH (sccp_label_universe fn) + 1) *
   LENGTH (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre)` by (
    simp_tac std_ss [sccp_boundary_measure_def, LET_THM] >>
    irule LESS_EQ_TRANS >>
    irule_at Any sum_map_le_bound >>
    qexists_tac `3 * LENGTH (fn_all_assignments fn) +
                 LENGTH (sccp_label_universe fn) + 1` >>
    simp_tac std_ss [EVERY_MEM, LESS_EQ_REFL] >>
    metis_tac[sccp_val_measure_boundary_le]) >>
  fs[LENGTH_APPEND] >>
  (* Bound 2: inst CARD *)
  `CARD (FDOM st.ds_inst INTER df_valid_inst_keys fn.fn_blocks) <=
   (df_total_inst_slots fn.fn_blocks : num)` by (
    match_mp_tac LESS_EQ_TRANS >>
    qexists_tac `CARD (df_valid_inst_keys fn.fn_blocks)` >>
    simp[dfAnalyzeProofsTheory.df_valid_inst_keys_card] >>
    ONCE_REWRITE_TAC[INTER_COMM] >>
    irule CARD_INTER_LESS_EQ >>
    simp[dfAnalyzeProofsTheory.df_valid_inst_keys_finite]) >>
  (* Bound 3: fresh count *)
  `sccp_fresh_count fn st <=
   LENGTH (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre)` by (
    simp_tac std_ss [sccp_fresh_count_def, LET_THM] >>
    match_mp_tac LESS_EQ_TRANS >>
    qexists_tac `CARD (set (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre))` >>
    conj_tac >- (
      irule CARD_SUBSET >> simp[FINITE_LIST_TO_SET, SUBSET_DEF]) >>
    simp[CARD_LIST_TO_SET]) >>
  fs[LENGTH_APPEND] >>
  (* Bound 4: dfs_visited *)
  `CARD (FDOM st.ds_boundary INTER set (cfg_analyze fn).cfg_dfs_pre) <=
   LENGTH (cfg_analyze fn).cfg_dfs_pre` by (
    match_mp_tac LESS_EQ_TRANS >>
    qexists_tac `CARD (set (cfg_analyze fn).cfg_dfs_pre)` >>
    simp[CARD_LIST_TO_SET] >>
    ONCE_REWRITE_TAC[INTER_COMM] >>
    irule CARD_INTER_LESS_EQ >>
    simp[FINITE_LIST_TO_SET]) >>
  (* Combine *)
  simp_tac std_ss [sccp_measure_def, sccp_measure_bound_def, LET_THM] >>
  irule LESS_EQ_LESS_EQ_MONO >>
  REVERSE conj_tac >- first_assum ACCEPT_TAC >>
  irule LESS_EQ_LESS_EQ_MONO >>
  REVERSE conj_tac >- first_assum ACCEPT_TAC >>
  irule LESS_EQ_LESS_EQ_MONO >>
  REVERSE conj_tac >- first_assum ACCEPT_TAC >>
  irule LESS_MONO_MULT2 >> simp[]
QED

(* ===== sccp_join preserves invariant ===== *)

Triviality sccp_join_fdom_subset[local]:
  !a b bound.
    FDOM a.sl_vals SUBSET bound /\
    FDOM b.sl_vals SUBSET bound ==>
    FDOM (sccp_join a b).sl_vals SUBSET bound
Proof
  simp[sccp_join_def, FMAP_MAP2_THM, SUBSET_DEF] >> metis_tac[]
QED

Triviality sccp_join_targets_subset[local]:
  !a b bound.
    FDOM a.sl_targets SUBSET bound /\
    FDOM b.sl_targets SUBSET bound ==>
    FDOM (sccp_join a b).sl_targets SUBSET bound
Proof
  simp[sccp_join_def, SUBSET_DEF] >> metis_tac[]
QED

Triviality const_meet_label:
  const_meet a b = CL_Label label ==> a = CL_Label label \/ b = CL_Label label
Proof
  Cases_on `a` >> Cases_on `b` >> simp[const_meet_def] >>
  rw[] >> gvs[]
QED

Triviality sccp_join_bounded:
  sccp_lattice_bounded fn a /\ sccp_lattice_bounded fn b ==>
  sccp_lattice_bounded fn (sccp_join a b)
Proof
  rw[sccp_lattice_bounded_def]
  >- (irule sccp_join_fdom_subset >> simp[])
  >- (irule sccp_join_targets_subset >> simp[]) >>
  gvs[sccp_join_def, FLOOKUP_FMAP_MAP2, FLOOKUP_FUNION, const_lookup_def] >>
  Cases_on `FLOOKUP a.sl_vals v` >> Cases_on `FLOOKUP b.sl_vals v` >>
  gvs[const_meet_def] >> res_tac >>
  qpat_x_assum `CL_Label _ = const_meet _ _` (mp_tac o MATCH_MP const_meet_label o SYM) >>
  strip_tac >> gvs[] >> res_tac
QED

Triviality foldl_sccp_join_inv:
  !l fn init.
    sccp_lattice_bounded fn init /\ EVERY (sccp_lattice_bounded fn) l ==>
    sccp_lattice_bounded fn (FOLDL sccp_join init l)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  irule sccp_join_bounded >> simp[]
QED

(* Helper: sccp_eval_phi_for_edge output is from inst_outputs *)
Theorem sccp_eval_phi_output_bound:
  !src_lbl src_vals inst out v.
    sccp_eval_phi_for_edge src_lbl src_vals inst = SOME (out, v) ==>
    MEM out inst.inst_outputs
Proof
  rpt strip_tac >>
  fs[sccp_eval_phi_for_edge_def] >>
  every_case_tac >> fs[]
QED

(* Helper: instructions from lookup_block have outputs in fn_all_assignments *)
Triviality lookup_block_outputs_bound[local]:
  !lbl fn bb.
    lookup_block lbl fn.fn_blocks = SOME bb ==>
    EVERY (\inst. set inst.inst_outputs SUBSET set (fn_all_assignments fn))
      bb.bb_instructions
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks` by
    (fs[lookup_block_def] >> imp_res_tac FIND_MEM >> simp[]) >>
  simp[EVERY_MEM, SUBSET_DEF] >> rpt strip_tac >>
  simp[fn_all_assignments_def, MEM_nub, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       inst_defs_def] >>
  metis_tac[]
QED

Triviality sccp_clear_targets_bounded:
  sccp_lattice_bounded fn lat ==>
  sccp_lattice_bounded fn (lat with sl_targets := FEMPTY)
Proof
  rw[sccp_lattice_bounded_def] >> res_tac
QED

Triviality sccp_put_bounded:
  sccp_lattice_bounded fn lat /\
  MEM out (fn_all_assignments fn) /\
  (!lbl. value = CL_Label lbl ==> MEM lbl (sccp_label_universe fn)) ==>
  sccp_lattice_bounded fn (lat with sl_vals := lat.sl_vals |+ (out,value))
Proof
  rw[sccp_lattice_bounded_def, FDOM_FUPDATE, INSERT_SUBSET] >>
  fs[FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

Triviality sccp_label_operand_bound:
  MEM inst (fn_insts fn) /\ MEM (Label lbl) inst.inst_operands ==>
  MEM lbl (sccp_label_universe fn)
Proof
  rpt strip_tac >>
  simp[sccp_label_universe_def, MEM_MAP, MEM_FILTER, MEM_FLAT, PULL_EXISTS] >>
  disj2_tac >> qexistsl_tac [`inst`, `Label lbl`] >>
  simp[get_label_def]
QED

Triviality sccp_eval_label_bounded:
  sccp_lattice_bounded fn lat /\
  (!lbl. operand = Label lbl ==> MEM lbl (sccp_label_universe fn)) /\
  const_eval_operand lat.sl_vals operand = CL_Label target ==>
  MEM target (sccp_label_universe fn)
Proof
  Cases_on `operand` >>
  rw[const_eval_operand_def, const_lookup_def] >>
  gvs[AllCaseEqs(), sccp_lattice_bounded_def] >> res_tac
QED

Triviality sccp_phi_pair_operand:
  !ops lbl operand. MEM (lbl,operand) (sccp_phi_pairs ops) ==> MEM operand ops
Proof
  ho_match_mp_tac sccp_phi_pairs_ind >>
  simp[sccp_phi_pairs_def] >> metis_tac[]
QED

Triviality sccp_phi_label_bound:
  MEM inst (fn_insts fn) /\ sccp_lattice_bounded fn src_lat /\
  sccp_eval_phi_for_edge src src_lat.sl_vals inst = SOME (out,CL_Label label) ==>
  MEM label (sccp_label_universe fn)
Proof
  simp[sccp_eval_phi_for_edge_def, AllCaseEqs(), PULL_EXISTS, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >>
  drule_then assume_tac FIND_MEM >>
  drule_then assume_tac sccp_phi_pair_operand >>
  metis_tac[sccp_eval_label_bounded, sccp_label_operand_bound]
QED

Triviality sccp_eval_phis_inv:
  !instrs fn src src_lat lat.
    sccp_lattice_bounded fn src_lat /\ sccp_lattice_bounded fn lat /\
    EVERY (\inst. MEM inst (fn_insts fn) /\
                   set inst.inst_outputs SUBSET set (fn_all_assignments fn)) instrs ==>
    sccp_lattice_bounded fn (sccp_eval_phis_for_edge src src_lat.sl_vals instrs lat)
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >>
  rpt strip_tac >>
  first_x_assum (irule o REWRITE_RULE [sccp_eval_phis_for_edge_def]) >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `sccp_eval_phi_for_edge src src_lat.sl_vals h` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  irule sccp_put_bounded >> simp[] >>
  conj_tac
  >- metis_tac[sccp_phi_label_bound]
  >> fs[SUBSET_DEF] >> metis_tac[sccp_eval_phi_output_bound]
QED

Triviality sccp_edge_transfer_inv:
  !fn src dst lat.
    sccp_lattice_bounded fn lat ==>
    sccp_lattice_bounded fn (sccp_edge_transfer fn src dst lat)
Proof
  rpt strip_tac >> simp[sccp_edge_transfer_def, sccp_bottom_inv] >>
  IF_CASES_TAC >> simp[sccp_bottom_inv] >>
  Cases_on `lookup_block dst fn.fn_blocks` >>
  simp[sccp_eval_phis_for_edge_def, sccp_clear_targets_bounded] >>
  irule (REWRITE_RULE [sccp_eval_phis_for_edge_def] sccp_eval_phis_inv) >>
  simp[sccp_clear_targets_bounded] >>
  drule_then assume_tac lookup_block_outputs_bound >>
  fs[lookup_block_def, EVERY_MEM] >>
  drule_then assume_tac FIND_MEM >>
  metis_tac[MEM_fn_insts]
QED

Triviality sccp_put_bottoms_bounded:
  !outs fn lat.
    sccp_lattice_bounded fn lat /\
    set outs SUBSET set (fn_all_assignments fn) ==>
    sccp_lattice_bounded fn
      (lat with sl_vals := FOLDL (\fm out. fm |+ (out,CL_Bottom)) lat.sl_vals outs)
Proof
  Induct >> simp[INSERT_SUBSET] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`fn`,`lat with sl_vals := lat.sl_vals |+ (h,CL_Bottom)`] mp_tac) >>
  simp[] >> impl_tac >> simp[] >>
  irule sccp_put_bounded >> simp[]
QED

Triviality sccp_add_targets_bounded:
  sccp_lattice_bounded fn lat /\ set targets SUBSET set (sccp_label_universe fn) ==>
  sccp_lattice_bounded fn
    (lat with sl_targets := lat.sl_targets |++ MAP (\dst. (dst,())) targets)
Proof
  rw[sccp_lattice_bounded_def, FDOM_FUPDATE_LIST, MAP_MAP_o, combinTheory.o_DEF] >>
  res_tac
QED

Triviality sccp_get_label_some:
  get_label operand = SOME label <=> operand = Label label
Proof
  Cases_on `operand` >> simp[get_label_def]
QED

Triviality sccp_list_targets_bounded:
  MEM inst (fn_insts fn) /\ set ops SUBSET set inst.inst_operands ==>
  set (MAP THE (FILTER IS_SOME (MAP get_label ops))) SUBSET set (sccp_label_universe fn)
Proof
  simp[SUBSET_DEF, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `IS_SOME (get_label operand)` >>
  Cases_on `get_label operand` >> gvs[sccp_get_label_some] >>
  metis_tac[sccp_label_operand_bound]
QED

Triviality sccp_transfer_term_bounded:
  MEM inst (fn_insts fn) /\ sccp_lattice_bounded fn lat /\
  is_terminator inst.inst_opcode ==>
  sccp_lattice_bounded fn (sccp_transfer_inst fn inst lat)
Proof
  rpt strip_tac >> simp[sccp_transfer_inst_def] >>
  IF_CASES_TAC >> simp[] >>
  irule sccp_add_targets_bounded >> simp[] >>
  Cases_on `inst.inst_opcode = JMP`
  >- (gvs[] >>
      rpt (BasicProvers.PURE_TOP_CASE_TAC >> gvs[]) >>
      irule sccp_label_operand_bound >> qexists_tac `inst` >> simp[]) >>
  Cases_on `inst.inst_opcode = JNZ`
  >- (gvs[] >>
      rpt (BasicProvers.PURE_TOP_CASE_TAC >> gvs[]) >>
      rpt conj_tac >>
      irule sccp_label_operand_bound >> qexists_tac `inst` >> simp[]) >>
  Cases_on `inst.inst_opcode = DJMP` >> gvs[]
  >- (Cases_on `inst.inst_operands` >> gvs[] >>
      Cases_on `const_eval_operand lat.sl_vals h` >> simp[]
      >~ [`MEM _ (sccp_label_universe _)`]
      >- (`!lbl. h = Label lbl ==> MEM lbl (sccp_label_universe fn)` by
            (rw[] >> irule sccp_label_operand_bound >> qexists_tac `inst` >> simp[]) >>
          metis_tac[sccp_eval_label_bounded]) >>
      irule sccp_list_targets_bounded >> qexists_tac `inst` >> simp[SUBSET_DEF]) >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> gvs[])
QED

Triviality sccp_fold_result_not_label:
  const_try_fold opc vals ops <> CL_Label lbl
Proof
  simp[const_try_fold_def] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> simp[])
QED

Triviality sccp_transfer_nonterm_bounded:
  MEM inst (fn_insts fn) /\ sccp_lattice_bounded fn lat /\
  set inst.inst_outputs SUBSET set (fn_all_assignments fn) /\
  ~is_terminator inst.inst_opcode ==>
  sccp_lattice_bounded fn (sccp_transfer_inst fn inst lat)
Proof
  rpt strip_tac >> simp[sccp_transfer_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> gvs[INSERT_SUBSET]) >>
  TRY (qmatch_goalsub_rename_tac `FOLDL _ _ _` >>
       mp_tac (Q.SPECL [`inst.inst_outputs`, `fn`, `lat`] sccp_put_bottoms_bounded) >>
       simp[INSERT_SUBSET]) >>
  irule sccp_put_bounded >> simp[sccp_fold_result_not_label] >>
  rpt strip_tac >>
  rename1 `const_eval_operand lat.sl_vals operand = CL_Label _` >>
  `!lbl. operand = Label lbl ==> MEM lbl (sccp_label_universe fn)` by
    (rw[] >> irule sccp_label_operand_bound >> qexists_tac `inst` >> simp[]) >>
  metis_tac[sccp_eval_label_bounded]
QED

Triviality sccp_transfer_inv:
  !fn lbl inst lat.
    wf_function fn /\
    MEM inst (case lookup_block lbl fn.fn_blocks of NONE => []
              | SOME bb => bb.bb_instructions) /\
    sccp_lattice_bounded fn lat ==>
    sccp_lattice_bounded fn (sccp_transfer_inst fn inst lat)
Proof
  rpt gen_tac >> Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >>
  rpt strip_tac >>
  drule_then assume_tac lookup_block_outputs_bound >>
  fs[lookup_block_def, EVERY_MEM] >>
  drule_then assume_tac FIND_MEM >>
  metis_tac[MEM_fn_insts, sccp_transfer_term_bounded, sccp_transfer_nonterm_bounded]
QED

(* ===== Bridge: df_process_block for SCCP ===== *)

Theorem sccp_process_eq:
  !fn lbl st.
    df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer
      fn (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
      (cfg_analyze fn) fn.fn_blocks lbl st =
    (\(fv, _).
       (\new_bnd.
          if new_bnd = df_boundary sccp_bottom st lbl then st
          else st with ds_boundary := st.ds_boundary |+ (lbl, new_bnd))
         (sccp_join (df_boundary sccp_bottom st lbl) fv))
      (df_fold_block Forward (sccp_transfer_inst fn) lbl
         (case lookup_block lbl fn.fn_blocks of
            NONE => [] | SOME bb => bb.bb_instructions)
         (sccp_joined fn st lbl))
Proof
  rw[dfAnalyzeProofsTheory.df_process_block_accumulating,
     dfAnalyzeProofsTheory.df_joined_val_accumulating] >>
  simp_tac std_ss [LET_THM, direction_case_def] >>
  simp[sccp_joined_def, LET_THM] >>
  Cases_on `fn_entry_label fn` >> simp[sccp_edge_transfer_def]
QED

(* ===== inst_map properties (from df_fold_block) ===== *)

Theorem sccp_fold_inst_map_props:
  !lbl instrs v0 fv inst_map.
    df_fold_block Forward (sccp_transfer_inst fn) lbl instrs v0 =
      (fv, inst_map) ==>
    (!k. k IN FDOM inst_map ==> FST k = lbl) /\
    (lbl, 0n) IN FDOM inst_map /\
    FLOOKUP inst_map (lbl, 0n) = SOME v0
Proof
  rpt strip_tac >> imp_res_tac dfAnalyzeProofsTheory.df_fold_block_fdom
  >- fs[IN_IMAGE, IN_COUNT]
  >- simp[IN_IMAGE, IN_COUNT]
  >- (qpat_x_assum `_ = (fv, inst_map)` mp_tac >>
      simp[df_fold_block_def, df_fold_forward_def, direction_case_def] >>
      strip_tac >> imp_res_tac dfAnalyzeProofsTheory.df_fold_forward_at >> fs[])
QED

(* ===== sccp_val_measure strict when join differs ===== *)

(* const_lookup on sccp_join *)
Theorem const_lookup_sccp_join:
  !a b v.
    const_lookup (sccp_join a b).sl_vals v =
    const_meet (const_lookup a.sl_vals v) (const_lookup b.sl_vals v)
Proof
  rpt gen_tac >>
  simp[sccp_join_def, const_lookup_def, FLOOKUP_FMAP_MAP2, FLOOKUP_FUNION] >>
  Cases_on `FLOOKUP a.sl_vals v` >> Cases_on `FLOOKUP b.sl_vals v` >>
  simp[const_meet_def]
QED

(* Per-variable measure: sccp_join weakly increases each variable *)
Triviality sccp_join_per_var_mono[local]:
  !a b v.
    const_val_measure (const_lookup a.sl_vals v) <=
    const_val_measure (const_lookup (sccp_join a b).sl_vals v)
Proof
  rpt strip_tac >>
  simp[const_lookup_sccp_join, const_val_measure_mono]
QED

(* When the weighted component strictly increases, it dominates any decrease
   in the bounded component c (bounded by k). b and d must be monotone. *)
Triviality mult_strict_bound[local]:
  !(k:num) a a'. a < a' ==> (k + 1) * a + k < (k + 1) * a'
Proof
  Induct_on `k` >- simp[] >>
  rpt strip_tac >>
  first_x_assum (drule_then assume_tac) >>
  simp_tac std_ss [MULT_CLAUSES, ADD_CLAUSES] >> DECIDE_TAC
QED

Triviality weighted_four_component_strict[local]:
  !(k:num) a a' b b' c c' d d'.
    a < a' /\ b <= b' /\ c <= k /\ d <= d' ==>
    (k + 1) * a + b + c + d < (k + 1) * a' + b' + c' + d'
Proof
  rpt strip_tac >>
  `(k + 1) * a + k < (k + 1) * a'` by (irule mult_strict_bound >> simp[]) >>
  DECIDE_TAC
QED

Triviality const_lookup_in_dom[local]:
  !fm v. v IN FDOM fm ==> const_lookup fm v = fm ' v
Proof
  rw[const_lookup_def, FLOOKUP_DEF]
QED

(* If sccp_join a b ≠ a, the measure strictly increases *)
Triviality sccp_val_measure_join_strict[local]:
  !fn a b.
    FDOM a.sl_vals SUBSET set (fn_all_assignments fn) /\
    FDOM a.sl_targets SUBSET set (sccp_label_universe fn) /\
    FDOM b.sl_vals SUBSET set (fn_all_assignments fn) /\
    FDOM b.sl_targets SUBSET set (sccp_label_universe fn) /\
    sccp_join a b <> a ==>
    sccp_val_measure fn a < sccp_val_measure fn (sccp_join a b)
Proof
  rpt strip_tac >>
  qabbrev_tac `joined = sccp_join a b` >>
  `FDOM joined.sl_vals = FDOM a.sl_vals UNION FDOM b.sl_vals /\
   FDOM joined.sl_targets = FDOM a.sl_targets UNION FDOM b.sl_targets /\
   joined.sl_executable = (a.sl_executable \/ b.sl_executable)` by
    simp[Abbr `joined`, sccp_join_def, FMAP_MAP2_THM] >>
  `FDOM joined.sl_vals SUBSET set (fn_all_assignments fn) /\
   FDOM joined.sl_targets SUBSET set (sccp_label_universe fn)` by
    simp[UNION_SUBSET] >>
  `SUM (MAP (\v. const_val_measure (const_lookup a.sl_vals v)) (fn_all_assignments fn)) <=
   SUM (MAP (\v. const_val_measure (const_lookup joined.sl_vals v)) (fn_all_assignments fn))` by
    (irule sum_map_le >> simp[EVERY_MEM, Abbr `joined`, sccp_join_per_var_mono]) >>
  `FDOM a.sl_vals SUBSET FDOM joined.sl_vals /\
   FDOM a.sl_targets SUBSET FDOM joined.sl_targets` by simp[SUBSET_DEF] >>
  `CARD (FDOM a.sl_vals) <= CARD (FDOM joined.sl_vals) /\
   CARD (FDOM a.sl_targets) <= CARD (FDOM joined.sl_targets)` by
    (conj_tac >> irule CARD_SUBSET >> simp[]) >>
  qpat_x_assum `FDOM joined.sl_vals = _` kall_tac >>
  qpat_x_assum `FDOM joined.sl_targets = _` kall_tac >>
  simp_tac std_ss [sccp_val_measure_def, iffLR SUBSET_INTER_ABSORPTION] >>
  Cases_on `a.sl_executable = joined.sl_executable`
  >| [ALL_TAC,
      `~a.sl_executable /\ joined.sl_executable` by metis_tac[] >>
      qpat_x_assum `joined.sl_executable = (_ \/ _)` kall_tac >>
      simp[iffLR SUBSET_INTER_ABSORPTION] >> DECIDE_TAC] >>
  qpat_x_assum `joined.sl_executable = (_ \/ _)` kall_tac >>
  simp[iffLR SUBSET_INTER_ABSORPTION] >>
  Cases_on `FDOM joined.sl_vals = FDOM a.sl_vals`
  >- (
    Cases_on `FDOM joined.sl_targets = FDOM a.sl_targets`
    >- (
      `joined.sl_targets = a.sl_targets` by
        (simp[fmap_EXT] >> Cases_on `(joined.sl_targets : string |-> unit) ' x` >>
         simp[]) >>
      `?v. v IN FDOM a.sl_vals /\ joined.sl_vals ' v <> a.sl_vals ' v` by
        metis_tac[sccp_lattice_component_equality, fmap_EXT] >>
      `SUM (MAP (\v. const_val_measure (const_lookup a.sl_vals v)) (fn_all_assignments fn)) <
       SUM (MAP (\v. const_val_measure (const_lookup joined.sl_vals v)) (fn_all_assignments fn))` by
        (irule sum_map_lt >> simp[EVERY_MEM] >>
         reverse conj_tac
         >- simp[Abbr `joined`, sccp_join_per_var_mono] >>
         qexists_tac `v` >>
         `MEM v (fn_all_assignments fn)` by fs[SUBSET_DEF] >>
         `v IN FDOM joined.sl_vals` by fs[] >>
         `const_lookup joined.sl_vals v <> const_lookup a.sl_vals v` by
           fs[const_lookup_in_dom] >>
         fs[Abbr `joined`, const_lookup_sccp_join] >>
         irule const_val_measure_strict >> simp[]) >>
      DECIDE_TAC) >>
    `CARD (FDOM a.sl_targets) < CARD (FDOM joined.sl_targets)` by
      (irule CARD_PSUBSET >> simp[PSUBSET_DEF] >> metis_tac[]) >>
    DECIDE_TAC) >>
  `CARD (FDOM a.sl_vals) < CARD (FDOM joined.sl_vals)` by
    (irule CARD_PSUBSET >> simp[PSUBSET_DEF] >> metis_tac[]) >>
  DECIDE_TAC
QED

(* ===== Boundary measure strict ===== *)

Triviality boundary_measure_strict[local]:
  !fn lbl st new_val.
    sccp_state_inv fn st /\
    MEM lbl (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre) /\
    sccp_val_measure fn (df_boundary sccp_bottom st lbl) <
    sccp_val_measure fn new_val ==>
    sccp_boundary_measure fn st <
    sccp_boundary_measure fn (st with ds_boundary := st.ds_boundary |+ (lbl, new_val))
Proof
  rpt strip_tac >>
  simp[sccp_boundary_measure_def, LET_THM] >>
  ntac 2 (once_rewrite_tac[GSYM MAP_APPEND]) >>
  irule sum_map_lt >> simp[] >>
  `!x. sccp_val_measure fn
         (df_boundary sccp_bottom
            (st with ds_boundary := st.ds_boundary |+ (lbl, new_val)) x) =
       if x = lbl then sccp_val_measure fn new_val
       else sccp_val_measure fn (df_boundary sccp_bottom st x)` by
    (rpt strip_tac >> simp[df_boundary_def, FLOOKUP_UPDATE] >>
     IF_CASES_TAC >> simp[]) >>
  rpt conj_tac >>
  TRY (simp[EVERY_MEM] >> rpt strip_tac >>
       IF_CASES_TAC >> simp[] >> NO_TAC) >>
  qexists_tac `lbl` >> fs[MEM_APPEND]
QED

(* ===== Fresh count helpers ===== *)

(* fresh_count bounded *)
Triviality fresh_count_bounded[local]:
  !fn st.
    sccp_fresh_count fn st <=
    LENGTH (fn_labels fn) + LENGTH (cfg_analyze fn).cfg_dfs_pre
Proof
  rpt strip_tac >>
  simp_tac std_ss [sccp_fresh_count_def, LET_THM] >>
  match_mp_tac LESS_EQ_TRANS >>
  qexists_tac `CARD (set (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre))` >>
  conj_tac >- (
    irule CARD_SUBSET >> simp[FINITE_LIST_TO_SET, SUBSET_DEF]) >>
  match_mp_tac LESS_EQ_TRANS >>
  qexists_tac `LENGTH (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre)` >>
  simp[CARD_LIST_TO_SET, LENGTH_APPEND]
QED

(* ===== Invariant preservation ===== *)

Triviality sccp_fold_inv:
  !fn lbl init fv im.
    wf_function fn /\ sccp_lattice_bounded fn init /\
    df_fold_block Forward (sccp_transfer_inst fn) lbl
      (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
      init = (fv,im) ==>
    sccp_lattice_bounded fn fv /\
    (!k v. FLOOKUP im k = SOME v ==> sccp_lattice_bounded fn v)
Proof
  rpt strip_tac >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] df_fold_block_forward_invariant) >>
  disch_then (qspec_then `sccp_lattice_bounded fn` mp_tac) >>
  simp[] >> metis_tac[sccp_transfer_inv]
QED

Triviality case_foldl_inv:
  EVERY (sccp_lattice_bounded fn) edges ==>
  sccp_lattice_bounded fn
    (case edges of [] => sccp_bottom | _ => FOLDL sccp_join sccp_bottom edges)
Proof
  Cases_on `edges` >> simp[sccp_bottom_inv] >>
  strip_tac >> irule foldl_sccp_join_inv >> simp[] >>
  irule sccp_join_bounded >> simp[sccp_bottom_inv]
QED

Triviality sccp_joined_inv:
  !fn st lbl.
    sccp_state_inv fn st ==>
    sccp_lattice_bounded fn (sccp_joined fn st lbl)
Proof
  rpt strip_tac >>
  simp[sccp_joined_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `case edges of [] => _ | _ => _` >>
  `EVERY (sccp_lattice_bounded fn) edges` by
    (simp[Abbr `edges`, EVERY_MAP, EVERY_MEM] >>
     metis_tac[sccp_edge_transfer_inv, sccp_df_boundary_inv]) >>
  drule_then assume_tac case_foldl_inv >>
  Cases_on `fn_entry_label fn` >> gs[Abbr `edges`] >>
  IF_CASES_TAC >> gvs[] >>
  irule sccp_join_bounded >> simp[] >>
  simp[sccp_lattice_bounded_def, sccp_bottom_def]
QED

Triviality sccp_inv_preserved:
  !fn lbl st.
    wf_function fn /\ sccp_state_inv fn st ==>
    sccp_state_inv fn
      (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
         sccp_edge_transfer
         fn (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
         (cfg_analyze fn) fn.fn_blocks lbl st)
Proof
  rpt strip_tac >>
  simp[sccp_process_eq] >>
  simp_tac std_ss [LET_THM] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `sccp_lattice_bounded fn fv` by
    metis_tac[sccp_fold_inv, sccp_joined_inv] >>
  `sccp_lattice_bounded fn (sccp_join (df_boundary sccp_bottom st lbl) fv)` by
    metis_tac[sccp_join_bounded, sccp_df_boundary_inv] >>
  fs[sccp_state_inv_def, FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

(* measure_inv preservation *)
Theorem sccp_measure_inv_preserved:
  !fn lbl st.
    sccp_measure_inv fn st ==>
    sccp_measure_inv fn
      (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
         sccp_edge_transfer
         fn (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
         (cfg_analyze fn) fn.fn_blocks lbl st)
Proof
  rpt strip_tac >>
  simp[sccp_measure_inv_def] >>
  conj_tac >- fs[sccp_measure_inv_def] >>
  conj_tac >- (
    irule sccp_inv_preserved >>
    fs[sccp_measure_inv_def]) >>
  (* New df_process_block only updates ds_boundary, ds_inst unchanged.
     So C3-C5 (about ds_inst) are trivially preserved. *)
  simp[sccp_process_eq] >>
  simp_tac std_ss [LET_THM] >>
  pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  fs[sccp_measure_inv_def] >> metis_tac[]
QED

(* ===== Monotonicity ===== *)

Theorem sccp_measure_monotone:
  !fn lbl st.
    MEM lbl (fn_labels fn ++ (cfg_analyze fn).cfg_dfs_pre) /\
    sccp_measure_inv fn st /\
    df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer
      fn (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
      (cfg_analyze fn) fn.fn_blocks lbl st <> st ==>
    sccp_measure fn st <
    sccp_measure fn
      (df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
         sccp_edge_transfer
         fn (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
         (cfg_analyze fn) fn.fn_blocks lbl st)
Proof
  rpt strip_tac >>
  rewrite_tac[sccp_process_eq] >>
  simp_tac std_ss [LET_THM] >>
  pairarg_tac >> simp[] >>
  qabbrev_tac `joined = sccp_joined fn st lbl` >>
  qabbrev_tac `instrs = case lookup_block lbl fn.fn_blocks of
                           NONE => [] | SOME bb => bb.bb_instructions` >>
  qabbrev_tac `new_bnd = sccp_join (df_boundary sccp_bottom st lbl) fv` >>
  (* New df_process_block: if boundary unchanged, result = st.
     Since result <> st, boundary must have changed. *)
  `new_bnd <> df_boundary sccp_bottom st lbl` by (
    strip_tac >>
    qpat_x_assum `_ <> st` mp_tac >> simp[] >>
    rewrite_tac[sccp_process_eq] >>
    simp_tac std_ss [LET_THM] >>
    qunabbrev_tac `instrs` >> qunabbrev_tac `joined` >>
    qpat_x_assum `df_fold_block _ _ _ _ _ = _` (fn th => simp[th]) >>
    fs[markerTheory.Abbrev_def]) >>
  (* Result is st with updated boundary only — ds_inst unchanged *)
  (* lbl is now directly in fn_labels ++ dfs_pre from hypothesis *)
  `sccp_state_inv fn st` by fs[sccp_measure_inv_def] >>
  qunabbrev_tac `joined` >> qunabbrev_tac `instrs` >> qunabbrev_tac `new_bnd` >>
  `sccp_lattice_bounded fn (df_boundary sccp_bottom st lbl)` by
    metis_tac[sccp_df_boundary_inv] >>
  `sccp_lattice_bounded fn fv` by
    (fs[sccp_measure_inv_def] >> metis_tac[sccp_fold_inv, sccp_joined_inv]) >>
  fs[sccp_lattice_bounded_def] >>
  drule_all sccp_val_measure_join_strict >> strip_tac >>
  `sccp_boundary_measure fn st <
   sccp_boundary_measure fn
     (st with ds_boundary := st.ds_boundary |+ (lbl, sccp_join (df_boundary sccp_bottom st lbl) fv))` by
    (irule boundary_measure_strict >> simp[MEM_APPEND]) >>
  (* Component: fc bounded by all_count *)
  assume_tac (Q.SPECL [`fn`, `st`] fresh_count_bounded) >>
  (* Component: bc monotone *)
  `CARD (FDOM st.ds_boundary INTER set (cfg_analyze fn).cfg_dfs_pre) <=
   CARD (FDOM (st.ds_boundary |+ (lbl,
     sccp_join (df_boundary sccp_bottom st lbl) fv)) INTER
     set (cfg_analyze fn).cfg_dfs_pre)` by (
    irule CARD_SUBSET >> simp[FINITE_INTER, FDOM_FUPDATE] >>
    simp[SUBSET_DEF, IN_INTER] >> metis_tac[IN_INSERT]) >>
  (* Use weighted_four_component_strict for the final arithmetic.
     ds_inst unchanged so ic_old = ic_new, fc bounded, bm strict, bc mono *)
  simp_tac std_ss [sccp_measure_def, LET_THM] >>
  irule weighted_four_component_strict >>
  gvs[FDOM_FUPDATE]
QED

(* ===== Helpers for df_populate_inst structural properties ===== *)

(* Step 1: monotonicity — if m ⊑ acc and disjoint, then m ⊑ FOLDL *)
Triviality foldl_funion_preserves_submap[local]:
  !lbls (f : string -> ('a # num, 'b) fmap) acc m.
    m SUBMAP acc /\
    (!l. MEM l lbls ==> DISJOINT (FDOM (f l)) (FDOM m)) ==>
    m SUBMAP FOLDL (\st' l. FUNION (f l) st') acc lbls
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> rpt conj_tac >>
  metis_tac[SUBMAP_FUNION, DISJOINT_SYM]
QED

(* Step 2: FOLDL of FUNION submap — if MEM and ALL_DISTINCT, component ⊑ result *)
Triviality foldl_funion_submap[local]:
  !lbls (f : string -> ('a # num, 'b) fmap) acc lbl.
    MEM lbl lbls /\ ALL_DISTINCT lbls /\
    (!l1 l2. MEM l1 lbls /\ MEM l2 lbls /\ l1 <> l2 ==>
             DISJOINT (FDOM (f l1)) (FDOM (f l2))) ==>
    f lbl SUBMAP FOLDL (\acc l. FUNION (f l) acc) acc lbls
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >> gvs[]
  >- (irule foldl_funion_preserves_submap >>
      simp[SUBMAP_FUNION_ID] >> metis_tac[MEM])
QED

(* Helper: FOLDL FUNION membership — if k in FDOM (FOLDL FUNION),
   then k came from some f(l) with MEM l lbls *)
Triviality foldl_funion_mem[local]:
  !lbls (f : string -> ('a # num, 'b) fmap) acc k.
    k IN FDOM (FOLDL (\acc l. FUNION (f l) acc) acc lbls) /\
    k NOTIN FDOM acc ==>
    ?l. MEM l lbls /\ k IN FDOM (f l)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  gvs[FUNION_DEF] >> metis_tac[MEM]
QED

(* FLOOKUP from FOLDL of disjoint FUNIONs: value came from exactly one f(l) *)
(* df_fold_block Forward stores init_val at (lbl, 0) *)
Triviality df_fold_block_at_zero[local]:
  !transfer lbl instrs init_val fv im.
    df_fold_block Forward transfer lbl instrs init_val = (fv, im) ==>
    FLOOKUP im (lbl, 0n) = SOME init_val
Proof
  rw[dfAnalyzeDefsTheory.df_fold_block_def] >>
  drule dfAnalyzeProofsTheory.df_fold_forward_at >> simp[]
QED

Triviality foldl_funion_flookup[local]:
  !lbls (f : string -> ('a # num, 'b) fmap) k v.
    FLOOKUP (FOLDL (\acc l. FUNION (f l) acc) FEMPTY lbls) k = SOME v /\
    ALL_DISTINCT lbls /\
    (!l1 l2. MEM l1 lbls /\ MEM l2 lbls /\ l1 <> l2 ==>
       DISJOINT (FDOM (f l1)) (FDOM (f l2))) ==>
    ?l. MEM l lbls /\ FLOOKUP (f l) k = SOME v
Proof
  rpt strip_tac >>
  `k IN FDOM (FOLDL (\acc l. FUNION (f l) acc) FEMPTY lbls)` by
    fs[FLOOKUP_DEF] >>
  drule foldl_funion_mem >> simp[] >> strip_tac >>
  qexists `l` >> simp[] >>
  `f l SUBMAP FOLDL (\acc l. FUNION (f l) acc) FEMPTY lbls` by (
    irule foldl_funion_submap >> metis_tac[]) >>
  fs[SUBMAP_FLOOKUP_EQN, FLOOKUP_DEF]
QED

(* All inst keys in populated result have (lbl,0) present (key closure) *)

Triviality populate_inst_key_closure[local]:
  !dir bottom join transfer edge_transfer ctx entry_val cfg bbs lbls st lbl j.
    (lbl, j) IN FDOM (df_populate_inst dir bottom join transfer edge_transfer
                        ctx entry_val cfg bbs lbls st).ds_inst /\
    ALL_DISTINCT lbls /\
    st.ds_inst = FEMPTY ==>
    (lbl, 0n) IN FDOM (df_populate_inst dir bottom join transfer edge_transfer
                         ctx entry_val cfg bbs lbls st).ds_inst
Proof
  rpt strip_tac >>
  (* Abbreviate the ds_inst result to avoid alpha-variant FOLDL issues *)
  qabbrev_tac `R = (df_populate_inst dir bottom join transfer edge_transfer
    ctx entry_val cfg bbs lbls st).ds_inst` >>
  gvs[dfAnalyzeProofsTheory.populate_inst_ds_inst] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  qpat_x_assum `Abbrev (R = _)` mp_tac >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  strip_tac >>
  (* Now goal is (lbl,0) IN FDOM R, with R abbreviated.
     Hypothesis: (lbl,j) IN FDOM R and R = FOLDL ... FEMPTY ... *)
  qpat_x_assum `Abbrev (R = _)` (strip_assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qabbrev_tac `f = \l. SND (df_fold_block dir (transfer ctx) l
    (case lookup_block l bbs of NONE => [] | SOME bb => bb.bb_instructions)
    (df_joined_val dir bottom join edge_transfer ctx entry_val cfg st l))` >>
  `R = FOLDL (\acc l. FUNION (f l) acc) FEMPTY lbls` by
    (simp[Abbr `f`]) >>
  (* Step 1: find which f(l) contains (lbl,j) *)
  `?l. MEM l lbls /\ (lbl,j) IN FDOM (f l)` by (
    `(lbl,j) IN FDOM (FOLDL (\acc l. FUNION (f l) acc) FEMPTY lbls)` by
      fs[] >>
    drule foldl_funion_mem >> simp[]) >>
  suspend "main"
QED

Resume populate_inst_key_closure[main]:
  (* Case-split df_fold_block for l *)
  Cases_on `df_fold_block dir (transfer ctx) l
    (case lookup_block l bbs of NONE => [] | SOME bb => bb.bb_instructions)
    (df_joined_val dir bottom join edge_transfer ctx entry_val cfg st l)` >>
  rename1 `df_fold_block _ _ l _ _ = (fv_l, im_l)` >>
  `f l = im_l` by simp[Abbr `f`] >>
  (* Step 1: lbl = l *)
  `lbl = l` by (
    drule dfAnalyzeProofsTheory.df_fold_block_keys >>
    disch_then (qspec_then `(lbl,j)` mp_tac) >>
    simp[] >> impl_tac >- fs[FLOOKUP_DEF] >> simp[]) >>
  fs[] >> (* substitute lbl=l but keep im_l *)
  (* Step 2: (l,0) in im_l *)
  `(l, 0n) IN FDOM im_l` by (
    Cases_on `dir` >> fs[]
    >- (drule dfAnalyzeProofsTheory.df_fold_block_fdom >>
        simp[IN_IMAGE, IN_COUNT])
    >- (drule dfAnalyzeProofsTheory.df_fold_block_fdom_backward >>
        simp[IN_IMAGE, IN_COUNT])) >>
  (* Step 3: im_l = f l SUBMAP R, so (l,0) IN FDOM R *)
  `f l SUBMAP R` by (
    qpat_x_assum `R = FOLDL _ _ _` (fn th => REWRITE_TAC [th]) >>
    irule foldl_funion_submap >> simp[] >> rw[Abbr `f`] >>
    irule dfAnalyzeProofsTheory.fold_block_keys_disjoint >> simp[]) >>
  `(l, 0n) IN FDOM (f l)` by fs[] >>
  metis_tac[SUBMAP_DEF, FLOOKUP_DEF]
QED

Finalise populate_inst_key_closure[local]

(* Helper: FOLDL |+ accumulates FDOM *)
Triviality foldl_fupdate_fdom[local]:
  !lbls (bottom : 'a) acc.
    FDOM (FOLDL (\m lbl. m |+ (lbl, bottom)) acc lbls) =
    FDOM acc UNION set lbls
Proof
  Induct >> simp[FDOM_FUPDATE] >>
  simp[EXTENSION] >> metis_tac[]
QED

(* init_df_state boundary contains all labels *)
Triviality init_df_state_boundary_fdom[local]:
  !bottom lbls.
    FDOM (init_df_state bottom lbls).ds_boundary = set lbls
Proof
  simp[init_df_state_def, foldl_fupdate_fdom]
QED

Theorem sccp_worklist_initial:
  wf_function fn ==>
  sccp_measure_inv fn (init_df_state sccp_bottom (fn_labels fn)) /\
  set (fn_labels fn) SUBSET (FDOM (init_df_state sccp_bottom (fn_labels fn)).ds_boundary) /\
  EVERY (\lbl. MEM lbl (fn_labels fn))
    (case fn_entry_label fn of NONE => [] | SOME lbl => [lbl])
Proof
  strip_tac >> simp[init_df_state_boundary_fdom] >> conj_tac
  >- (simp[sccp_measure_inv_def, init_df_state_def, sccp_state_inv_def] >>
      metis_tac[foldl_fempty_val, sccp_bottom_inv]) >>
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def, fn_labels_def]
QED

(* populate_inst_mem: key in populated ds_inst implies MEM label *)
Triviality populate_inst_mem[local]:
  !dir bottom join transfer edge_transfer ctx entry_val cfg bbs lbls st lbl j.
    (lbl, j) IN FDOM (df_populate_inst dir bottom join transfer edge_transfer
                        ctx entry_val cfg bbs lbls st).ds_inst /\
    (lbl, j) NOTIN FDOM st.ds_inst ==>
    MEM lbl lbls
Proof
  rpt strip_tac >>
  qpat_x_assum `_ IN FDOM _` mp_tac >>
  simp[dfAnalyzeProofsTheory.populate_inst_ds_inst] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  qho_match_abbrev_tac `(lbl,j) IN FDOM (FOLDL (\acc l. FUNION (f l) acc)
    st.ds_inst lbls) ==> _` >>
  strip_tac >>
  drule foldl_funion_mem >> (impl_tac >- fs[]) >> strip_tac >>
  (* f(l) = SND(df_fold_block ...), and (lbl,j) IN FDOM (f l) *)
  Cases_on `df_fold_block dir (transfer ctx) l
    (case lookup_block l bbs of NONE => [] | SOME bb => bb.bb_instructions)
    (df_joined_val dir bottom join edge_transfer ctx entry_val cfg st l)` >>
  `f l = r` by simp[Abbr `f`] >>
  `lbl = l` by (
    drule dfAnalyzeProofsTheory.df_fold_block_keys >>
    disch_then (qspec_then `(lbl,j)` mp_tac) >>
    simp[] >> impl_tac >- fs[FLOOKUP_DEF] >> simp[]) >>
  gvs[]
QED

Definition sccp_worklist_step_def:
  sccp_worklist_step fn =
    wl_step
      (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl)
      (\lbl st. st with ds_boundary := st.ds_boundary |+
        (lbl, sccp_join (df_boundary sccp_bottom st lbl)
          (FST (df_fold_block Forward (sccp_transfer_inst fn) lbl
            (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions)
            (sccp_joined fn st lbl)))))
      (cfg_succs_of (cfg_analyze fn))
End

Theorem sccp_joined_eq:
  df_joined_val Forward sccp_bottom sccp_join sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) st lbl = sccp_joined fn st lbl
Proof
  Cases_on `fn_entry_label fn` >>
  simp[dfAnalyzeProofsTheory.df_joined_val_accumulating,
       sccp_joined_def, LET_THM, direction_case_def]
QED

Theorem sccp_worklist_step_eq:
  lbl IN FDOM st.ds_boundary /\
  df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks lbl st = next ==>
  sccp_worklist_step fn (lbl::todo,st) =
    (if next = st then (todo,st)
     else (todo ++ cfg_succs_of (cfg_analyze fn) lbl,next))
Proof
  rpt strip_tac >>
  qabbrev_tac `changed = \lbl (old:sccp_lattice df_state) new.
    df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl` >>
  `changed lbl st next <=> next <> st` by
    (qunabbrev_tac `changed` >>
     qpat_x_assum `df_process_block _ _ _ _ _ _ _ _ _ _ _ = next` (SUBST1_TAC o SYM) >>
     simp[SIMP_RULE std_ss [LET_THM] df_process_changed_equiv]) >>
  simp[sccp_worklist_step_def, wl_step_def] >>
  qpat_x_assum `df_process_block _ _ _ _ _ _ _ _ _ _ _ = next` mp_tac >>
  simp_tac std_ss [sccp_process_eq, LET_THM] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  strip_tac >>
  `st.ds_boundary |+ (lbl, df_boundary sccp_bottom st lbl) = st.ds_boundary` by
    (irule FUPDATE_ELIM >> fs[df_boundary_def, FLOOKUP_DEF]) >>
  gvs[Abbr `changed`] >>
  IF_CASES_TAC >> gvs[]
QED

Theorem sccp_worklist_converges:
  !fn process queue initial result.
  wf_function fn /\
  process = df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
    sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks /\
  queue = (case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]) /\
  initial = init_df_state sccp_bottom (fn_labels fn) /\
  result = wl_iterate (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl) process
    (cfg_succs_of (cfg_analyze fn)) queue initial ==>
  (?n. FST (FUNPOW (wl_step (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl) process
          (cfg_succs_of (cfg_analyze fn))) n (queue,initial)) = []) /\
  sccp_measure_inv fn (SND result) /\
  set (fn_labels fn) SUBSET FDOM (SND result).ds_boundary /\
  (SND result).ds_inst = FEMPTY /\
  WHILE (\p. FST p <> []) (sccp_worklist_step fn) (queue,initial) = result
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `valid = \lbl. MEM lbl (fn_labels fn)` >>
  qabbrev_tac `P = \state. sccp_measure_inv fn state /\
    set (fn_labels fn) SUBSET FDOM state.ds_boundary /\ state.ds_inst = FEMPTY` >>
  qabbrev_tac `deps = cfg_succs_of (cfg_analyze fn)` >>
  qabbrev_tac `changed = (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl)` >>
  qabbrev_tac `advance = wl_step changed process deps` >>
  `!lbl state. changed lbl state (process lbl state) <=>
      process lbl state <> state` by
    simp[Abbr `changed`, SIMP_RULE std_ss [LET_THM] df_process_changed_equiv] >>
  `P initial /\ EVERY valid queue` by
    (fs[Abbr `P`, Abbr `valid`, sccp_worklist_initial] >>
     simp[init_df_state_def]) >>
  `!l. valid l ==> EVERY valid (deps l)` by
    (simp[Abbr `valid`, Abbr `deps`, EVERY_MEM] >>
     metis_tac[cfgCorrectnessProofTheory.cfg_analyze_succ_labels]) >>
  `!l state. P state ==> P (process l state)` by
    (simp[Abbr `P`] >> rpt strip_tac
     >- simp[sccp_measure_inv_preserved]
     >- (simp_tac std_ss [sccp_process_eq, LET_THM] >>
         pairarg_tac >> simp[] >> IF_CASES_TAC >>
         fs[FDOM_FUPDATE, SUBSET_DEF])
     >> simp[df_process_block_inst_unchanged]) >>
  `!l state. valid l /\ P state /\ process l state <> state ==>
      sccp_measure_bound fn - sccp_measure fn (process l state) <
      sccp_measure_bound fn - sccp_measure fn state` by (
    rpt strip_tac >>
    `sccp_measure fn state < sccp_measure fn (process l state)` by
      (gvs[Abbr `P`, Abbr `valid`] >>
       irule sccp_measure_monotone >> simp[MEM_APPEND]) >>
    `sccp_measure fn (process l state) <= sccp_measure_bound fn` by
      (irule sccp_measure_bounded >> fs[Abbr `P`, sccp_measure_inv_def]) >>
    DECIDE_TAC) >>
  `?n. FST (FUNPOW advance n (queue,initial)) = []` by
    (qunabbrev_tac `advance` >>
     qspecl_then [`($<):num -> num -> bool`,
       `\state:sccp_lattice df_state. sccp_measure_bound fn - sccp_measure fn state`,
       `changed`, `process`, `deps`, `P`, `valid`] mp_tac wl_terminates_wf >>
     impl_tac
     >- (BETA_TAC >> rpt conj_tac
         >- ACCEPT_TAC prim_recTheory.WF_LESS
         >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC
         >- (rpt strip_tac >> qpat_assum `!l state. P state ==> P (process l state)` irule >>
             first_assum ACCEPT_TAC)
         >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`queue`, `initial`] mp_tac) >> simp[]) >>
  suspend "result"
QED

Resume sccp_worklist_converges[result]:
  qabbrev_tac `loop_inv = \p. P (SND p) /\ EVERY valid (FST p)` >>
  `loop_inv (queue,initial)` by (simp_tac std_ss [Abbr `loop_inv`] >> metis_tac[]) >>
  `!p. loop_inv p ==> loop_inv (advance p) /\ sccp_worklist_step fn p = advance p` by (
    qx_gen_tac `work` >> PairCases_on `work` >>
    rename1 `loop_inv (todo,work_state) ==> _` >> Cases_on `todo`
    >- simp[Abbr `advance`, wl_step_def, sccp_worklist_step_def] >>
    rename1 `loop_inv (lbl::rest,work_state) ==> _` >>
    strip_tac >>
    `lbl IN FDOM work_state.ds_boundary` by
      fs[Abbr `loop_inv`, Abbr `P`, Abbr `valid`, SUBSET_DEF] >>
    `sccp_worklist_step fn (lbl::rest,work_state) =
     if process lbl work_state = work_state then (rest,work_state)
     else (rest ++ deps lbl,process lbl work_state)` by
      (simp[Abbr `deps`] >> irule sccp_worklist_step_eq >> simp[]) >>
    qpat_x_assum `process = _` (K ALL_TAC) >>
    Cases_on `process lbl work_state = work_state` >>
    fs[Abbr `loop_inv`, Abbr `advance`, wl_step_def, EVERY_APPEND]) >>
  `loop_inv result` by (
    qunabbrev_tac `advance` >>
    qspecl_then [`changed`, `process`, `deps`, `queue`, `initial`, `loop_inv`]
      mp_tac wl_iterate_exit_invariant >>
    metis_tac[]) >>
  `!n. FUNPOW advance n (queue,initial) =
       FUNPOW (sccp_worklist_step fn) n (queue,initial)` by (
    gen_tac >> irule arithmeticTheory.FUNPOW_CONG >> rpt strip_tac >>
    `loop_inv (FUNPOW advance m (queue,initial))` by
      (irule arithmeticTheory.FUNPOW_invariant >> metis_tac[]) >>
    metis_tac[]) >>
  `WHILE (\p. FST p <> []) (sccp_worklist_step fn) (queue,initial) =
   WHILE (\p. FST p <> []) advance (queue,initial)` by (
    qpat_x_assum `queue = _` (K ALL_TAC) >>
    qpat_x_assum `initial = _` (K ALL_TAC) >>
    qspecl_then [`\p. FST p <> []`, `sccp_worklist_step fn`, `(queue,initial)`]
      mp_tac (Q.GENL [`P`, `f`, `s`] WhileTheory.WHILE_FUNPOW) >>
    qspecl_then [`\p. FST p <> []`, `advance`, `(queue,initial)`]
      mp_tac (Q.GENL [`P`, `f`, `s`] WhileTheory.WHILE_FUNPOW) >>
    simp_tac std_ss [] >>
    `FST (FUNPOW (sccp_worklist_step fn) n (queue,initial)) = []` by
      metis_tac[] >>
    `?k. FST (FUNPOW advance k (queue,initial)) = []` by
      (qexists_tac `n` >> first_assum ACCEPT_TAC) >>
    `?k. FST (FUNPOW (sccp_worklist_step fn) k (queue,initial)) = []` by
      (qexists_tac `n` >> first_assum ACCEPT_TAC) >>
    simp[] >> metis_tac[]) >>
  fs[Abbr `loop_inv`, Abbr `P`, Abbr `advance`, Abbr `deps`, Abbr `changed`, wl_iterate_def] >>
  qexists_tac `n` >> gvs[]
QED

Finalise sccp_worklist_converges

Theorem sccp_analysis_worklist:
  sccp_df_analyze fn =
  df_populate_inst Forward sccp_bottom sccp_join sccp_transfer_inst sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks (fn_labels fn)
    (SND (WHILE (\p. FST p <> []) (sccp_worklist_step fn)
      ((case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]),
       init_df_state sccp_bottom (fn_labels fn))))
Proof
  `(\lbl old new.
      (df_boundary sccp_bottom old lbl).sl_executable =
        (df_boundary sccp_bottom new lbl).sl_executable ==>
      (df_boundary sccp_bottom old lbl).sl_vals = (df_boundary sccp_bottom new lbl).sl_vals ==>
      (df_boundary sccp_bottom old lbl).sl_targets <> (df_boundary sccp_bottom new lbl).sl_targets) =
    (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl)` by
    (simp_tac std_ss [FUN_EQ_THM, sccp_lattice_component_equality] >> metis_tac[]) >>
  simp_tac std_ss [sccp_df_analyze_def, LET_THM, sccp_worklist_step_def,
                   wl_iterate_def, fn_labels_def, df_fold_block_def, direction_case_def,
                   sccp_joined_eq] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  asm_rewrite_tac[]
QED

Triviality df_accumulating_entry_only[local]:
  df_joined_val_with (df_accumulating_iteration with di_entry_only := T) =
    df_joined_val /\
  df_process_block_with (df_accumulating_iteration with di_entry_only := T) =
    df_process_block /\
  df_populate_inst_with (df_accumulating_iteration with di_entry_only := T) =
    df_populate_inst
Proof
  simp[FUN_EQ_THM, df_accumulating_iteration_def, df_joined_val_def,
       df_joined_val_with_def, df_process_block_def, df_process_block_with_def,
       df_populate_inst_def, df_populate_inst_with_def]
QED

Triviality sccp_analyze_entry_only[local]:
  wf_function fn ==>
  sccp_df_analyze fn =
    df_analyze_with (df_accumulating_iteration with di_entry_only := T)
      Forward sccp_bottom sccp_join sccp_transfer_inst sccp_edge_transfer fn
      (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn)) fn
Proof
  strip_tac >>
  simp_tac std_ss [sccp_analysis_worklist, df_analyze_with_def, LET_THM,
                   df_accumulating_entry_only, direction_case_def, GSYM fn_labels_def] >>
  simp[df_accumulating_iteration_def] >>
  qmatch_goalsub_abbrev_tac `SND (wl_iterate changed process deps queue initial)` >>
  mp_tac (Q.SPECL [`fn`, `process`, `queue`, `initial`,
    `wl_iterate changed process deps queue initial`] sccp_worklist_converges) >>
  simp[Abbr `changed`, Abbr `process`, Abbr `deps`, Abbr `queue`, Abbr `initial`]
QED

Theorem sccp_analysis_fold_submap:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
  SND (df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions
         (sccp_joined fn (sccp_df_analyze fn) lbl)) SUBMAP
    (sccp_df_analyze fn).ds_inst
Proof
  strip_tac >>
  simp[GSYM sccp_joined_eq, sccp_analyze_entry_only] >>
  qspecl_then [`df_accumulating_iteration with di_entry_only := T`,
    `Forward`, `sccp_bottom`, `sccp_join`, `sccp_transfer_inst`,
    `sccp_edge_transfer`, `fn`,
    `OPTION_MAP (\l. (l, sccp_bottom with sl_executable := T)) (fn_entry_label fn)`,
    `fn`, `lbl`, `bb`] mp_tac df_analyze_with_inst_submap >>
  simp[df_accumulating_entry_only]
QED

(* The measure invariant holds at the fixpoint. *)
Theorem sccp_measure_inv_at_fixpoint:
  !fn. wf_function fn ==>
    sccp_measure_inv fn (sccp_df_analyze fn)
Proof
  gen_tac >> strip_tac >>
  rewrite_tac[sccp_analysis_worklist] >>
  qmatch_goalsub_abbrev_tac `SND (WHILE _ _ work)` >>
  qabbrev_tac `wl_result = SND (WHILE (\p. FST p <> []) (sccp_worklist_step fn) work)` >>
  `sccp_measure_inv fn wl_result /\ wl_result.ds_inst = FEMPTY /\
   set (MAP (\bb. bb.bb_label) fn.fn_blocks) SUBSET FDOM wl_result.ds_boundary` by (
    qunabbrev_tac `wl_result` >>
    qabbrev_tac `process = df_process_block Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer fn
      (OPTION_MAP (\lbl. (lbl, sccp_bottom with sl_executable := T)) (fn_entry_label fn))
      (cfg_analyze fn) fn.fn_blocks` >>
    qabbrev_tac `queue = case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]` >>
    qabbrev_tac `initial = init_df_state sccp_bottom (fn_labels fn)` >>
    mp_tac (Q.SPECL [`fn`, `process`, `queue`, `initial`,
      `wl_iterate (\lbl old new. df_boundary sccp_bottom new lbl <> df_boundary sccp_bottom old lbl) process
        (cfg_succs_of (cfg_analyze fn)) queue initial`] sccp_worklist_converges) >>
    simp[Abbr `work`] >>
    fs[Abbr `queue`, Abbr `initial`, Abbr `process`, fn_labels_def] >>
    metis_tac[]) >>
  qabbrev_tac `result = df_populate_inst Forward sccp_bottom sccp_join
    sccp_transfer_inst sccp_edge_transfer fn
    (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks (fn_labels fn) wl_result` >>
  simp[sccp_measure_inv_def] >>
  conj_tac
  >- suspend "state_inv"
  >> simp[LET_THM] >>
  rpt conj_tac
  >- suspend "C3"
  >- suspend "C4"
  >> suspend "C5"
QED

Resume sccp_measure_inv_at_fixpoint[state_inv]:
  fs[fn_labels_def] >> simp[sccp_state_inv_def] >> conj_tac
  (* boundary part: result.ds_boundary = wl_result.ds_boundary *)
  >- (qunabbrev_tac `result` >> simp[df_populate_inst_boundary] >>
      fs[sccp_measure_inv_def, sccp_state_inv_def])
  (* inst part: each value in result.ds_inst satisfies FDOM bounds.
     result.ds_inst = FOLDL of fold results over FEMPTY.
     Each fold result satisfies bounds by sccp_fold_inv + sccp_joined_inv. *)
  >> rpt gen_tac >> disch_tac >>
  (* Unfold result abbreviation *)
  qpat_x_assum `Abbrev (result = _)` (mp_tac o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  strip_tac >>
  qpat_x_assum `FLOOKUP result.ds_inst k = SOME lat` mp_tac >>
  qpat_x_assum `result = _` (fn th => REWRITE_TAC [th]) >>
  (* Derive MEM lbl *)
  strip_tac >>
  `MEM (FST k) (MAP (\bb. bb.bb_label) fn.fn_blocks)` by (
    Cases_on `k` >> gvs[] >>
    `(q,r) IN FDOM (df_populate_inst Forward sccp_bottom sccp_join
        sccp_transfer_inst sccp_edge_transfer fn
        (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label fn))
        (cfg_analyze fn) fn.fn_blocks
        (MAP (\bb. bb.bb_label) fn.fn_blocks) wl_result).ds_inst` by
      fs[FLOOKUP_DEF] >>
    drule populate_inst_mem >> simp[]) >>
  (* unfold to FOLDL *)
  qpat_x_assum `FLOOKUP (df_populate_inst _ _ _ _ _ _ _ _ _ _ _).ds_inst
                  k = SOME lat` mp_tac >>
  simp[dfAnalyzeProofsTheory.populate_inst_ds_inst] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  qho_match_abbrev_tac `FLOOKUP (FOLDL (\acc l. FUNION (f l) acc) FEMPTY _)
                          k = SOME lat ==> _` >>
  strip_tac >>
  (* lat came from some f(l) for MEM l *)
  (* Use foldl_funion_flookup to find which f(l) contains k *)
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    fs[wf_function_def, fn_labels_def] >>
  `!l1 l2. MEM l1 (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
            MEM l2 (MAP (\bb. bb.bb_label) fn.fn_blocks) /\ l1 <> l2 ==>
            DISJOINT (FDOM (f l1)) (FDOM (f l2))` by (
    rw[Abbr `f`] >> irule dfAnalyzeProofsTheory.fold_block_keys_disjoint >> simp[]) >>
  drule_all foldl_funion_flookup >> strip_tac >>
  (* f(l) = SND(df_fold_block ...) and lat ∈ f(l), so lat satisfies P *)
  (* Decompose f(l) via Cases_on *)
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) l
    (case lookup_block l fn.fn_blocks of NONE => []
     | SOME bb => bb.bb_instructions)
    (df_joined_val Forward sccp_bottom sccp_join sccp_edge_transfer fn
       (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label fn))
       (cfg_analyze fn) wl_result l)` >>
  rename1 `df_fold_block _ _ l _ _ = (fv_l, im_l)` >>
  `f l = im_l` by simp[Abbr `f`] >>
  `FLOOKUP im_l k = SOME lat` by fs[] >>
  (* Convert df_joined_val to sccp_joined for sccp_fold_inv *)
  `df_joined_val Forward sccp_bottom sccp_join sccp_edge_transfer fn
     (OPTION_MAP (\lbl. (lbl,sccp_bottom with sl_executable := T)) (fn_entry_label fn))
     (cfg_analyze fn) wl_result l = sccp_joined fn wl_result l` by (
    simp[sccp_joined_eq]) >>
  fs[] >>
  `sccp_state_inv fn wl_result` by fs[sccp_measure_inv_def] >>
  drule_then assume_tac sccp_joined_inv >>
  metis_tac[sccp_fold_inv]
QED

Resume sccp_measure_inv_at_fixpoint[C3]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM lbl (fn_labels fn)` by (
    `(lbl, 0n) IN FDOM result.ds_inst` by fs[flookup_thm] >>
    qpat_assum `Abbrev (result = _)` (strip_assume_tac o
      REWRITE_RULE [markerTheory.Abbrev_def]) >> fs[] >>
    drule populate_inst_mem >> simp[]) >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    metis_tac[dfAnalyzeProofsTheory.lookup_block_exists, fn_labels_def] >>
  `result = sccp_df_analyze fn` by
    simp_tac std_ss [sccp_analysis_worklist, Abbr `result`,
                    Abbr `wl_result`, Abbr `work`] >>
  `sccp_joined fn result lbl = sccp_joined fn wl_result lbl` by
    simp[sccp_joined_def, df_boundary_def, Abbr `result`, df_populate_inst_boundary] >>
  qabbrev_tac `input = sccp_joined fn wl_result lbl` >>
  Cases_on `df_fold_block Forward (sccp_transfer_inst fn) lbl bb.bb_instructions input` >>
  rename1 `df_fold_block _ _ _ _ _ = (out, insts)` >>
  `insts SUBMAP result.ds_inst` by
    metis_tac[sccp_analysis_fold_submap, pairTheory.SND] >>
  `FLOOKUP insts (lbl,0) = SOME input` by
    (drule df_fold_block_at_zero >> simp[]) >>
  `v0 = input` by metis_tac[SUBMAP_FLOOKUP_EQN, optionTheory.SOME_11] >>
  gvs[sccp_joined_eq] >>
  metis_tac[SUBMAP_FLOOKUP_EQN, pairTheory.SND]
QED

Resume sccp_measure_inv_at_fixpoint[C4]:
  fs[fn_labels_def] >>
  (* Goal: (lbl,j) ∈ FDOM result.ds_inst ⇒ (lbl,0) ∈ FDOM result.ds_inst *)
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `Abbrev (result = _)` (strip_assume_tac o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `result = _` (fn th =>
    fs[th] >> assume_tac (SYM th)) >>
  irule populate_inst_key_closure >>
  gvs[wf_function_def, fn_labels_def] >>
  metis_tac[]
QED

Resume sccp_measure_inv_at_fixpoint[C5]:
  fs[fn_labels_def] >>
  (* Goal: (lbl,0) ∈ FDOM result.ds_inst ⇒ lbl ∈ FDOM result.ds_boundary *)
  rpt gen_tac >> strip_tac >>
  (* result.ds_boundary = wl_result.ds_boundary *)
  `result.ds_boundary = wl_result.ds_boundary` by
    (qunabbrev_tac `result` >> simp[df_populate_inst_boundary]) >>
  simp[] >>
  (* (lbl,0) ∈ FDOM result.ds_inst implies MEM lbl (MAP ...) *)
  `MEM lbl (MAP (\bb. bb.bb_label) fn.fn_blocks)` by (
    qpat_assum `Abbrev (result = _)` (strip_assume_tac o
      REWRITE_RULE [markerTheory.Abbrev_def]) >> fs[] >>
    drule populate_inst_mem >> simp[]) >>
  (* boundary FDOM already proved in Step 1 *)
  fs[SUBSET_DEF]
QED

Finalise sccp_measure_inv_at_fixpoint

(* Corollary: domain of analysis is bounded by fn_all_assignments. *)
Theorem sccp_state_inv_at_fixpoint:
  !fn. wf_function fn ==>
    sccp_state_inv fn (sccp_df_analyze fn)
Proof
  rpt strip_tac >>
  imp_res_tac sccp_measure_inv_at_fixpoint >>
  fs[sccp_measure_inv_def]
QED
