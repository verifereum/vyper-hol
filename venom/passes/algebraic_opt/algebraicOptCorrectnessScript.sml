Theory algebraicOptCorrectness
Ancestors
  algebraicOptProofs algebraicOptWfProofs algebraicOptSsaProofs algebraicOptWfSsa unitShapeDefs
  venomWf venomFnScheduleRunner
  algebraicOptDefs algebraicOptOffsetProofs algebraicOptMainRunProofs
  algebraicOptCmpRunProofs algebraicOptMainShapeProofs algebraicOptFoldStepScratch

(* When the original run is not an error, an OK result may differ in
   variables taken from the supply. Terminal and abort results agree on
   the execution frame. *)
Theorem ao_transform_function_correct:
  !fuel ctx fn s sup fn' sup'.
    wf_function fn /\
    wf_ssa fn /\
    fn_inst_wf fn /\
    all_reachable fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_inst_ok sup /\
    ir_supply_covers_fn sup fn /\
    ao_transform_function_supply sup fn = (fn', sup') /\
    s.vs_inst_idx = 0 /\
    s.vs_prev_bb = NONE /\
    fn_entry_label fn = SOME s.vs_current_bb /\
    (!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs ==>
       lookup_var x s = NONE) ==>
    (?e. run_blocks fuel ctx fn s = Error e) \/
    lift_result
      (state_equiv (set sup'.irs_used_vars DIFF set sup.irs_used_vars))
      (execution_equiv UNIV)
      (execution_equiv UNIV)
      (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx fn' s)
Proof
  map_every qx_gen_tac [`fuel`, `ctx`, `fn`, `s`, `supply0`, `fn'`, `supply1`] >> strip_tac >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  `wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0` by
    metis_tac[ao_offset_function_well_formed, ao_offset_function_ssa,
              ao_offset_function_inst_wf, ao_offset_all_reachable, markerTheory.Abbrev_def] >>
  `EVERY o2_label_positions_ok (fn_insts f0) /\ ir_supply_covers_fn supply0 f0` by
    metis_tac[ao_offset_function_label_contract, ao_offset_function_coverage, markerTheory.Abbrev_def] >>
  `fn_entry_label f0 = SOME s.vs_current_bb` by simp[Abbr `f0`, ao_offset_entry_label] >>
  `!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==> lookup_var x s = NONE` by
    metis_tac[ao_offset_function_initial_absence, markerTheory.Abbrev_def] >>
  `ao_ranges_sound ctx f0 s (range_analyze fn)` by
    (mp_tac (Q.INST [`ctx` |-> `ctx`, `s0` |-> `s`, `fn` |-> `fn`] ao_offset_ranges_sound) >>
     simp[Abbr `f0`] >> metis_tac[]) >>
  `ao_place_inv ctx f0 s {} {} (ao_places f0) f0 supply0` by
    (irule ao_place_inv_start >> asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
  `ao_visit_tracks ctx f0 s (range_analyze fn) (K T)` by
    simp[ao_visit_tracks_all, ao_visit_comparator_tracks] >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets f0))
              (f0,supply0) (ao_places f0)` >>
  rename1 `FOLDL _ _ _ = (g,last)` >>
  `fn' = ao_post_flip_cmp_function g /\ supply1 = last` by
    (qpat_x_assum `ao_transform_function_supply supply0 fn = _` mp_tac >>
     simp[ao_transform_function_supply_def, LET_THM] >>
     qpat_assum `Abbrev (f0 = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     asm_simp_tac (srw_ss()) []) >>
  `run_blocks fuel ctx fn' s = run_blocks fuel ctx g s` by simp[ao_post_flip_cmp_run_blocks] >>
  `run_blocks fuel ctx fn s = run_blocks fuel ctx f0 s` by simp[Abbr `f0`, ao_offset_run_blocks] >>
  drule_all ao_fold_tracks >> simp[] >> strip_tac >>
  drule_all ao_place_inv_run >> simp[]
QED

Theorem ao_preserves_ssa_form:
  !sup fn fn' sup'.
    wf_function fn /\
    ssa_form fn /\
    ir_supply_covers_fn sup fn /\
    ao_transform_function_supply sup fn = (fn', sup') ==>
    ssa_form fn'
Proof
  ACCEPT_TAC ao_preserves_ssa_form_proof
QED

Theorem ao_preserves_wf_function:
  !sup fn fn' sup'.
    wf_function fn /\
    fn_inst_wf fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_inst_ok sup /\
    ir_supply_covers_fn sup fn /\
    ao_transform_function_supply sup fn = (fn', sup') ==>
    wf_function fn'
Proof
  map_every qx_gen_tac [`s`,`fn`,`out`,`t`] >> strip_tac >>
  qabbrev_tac `fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions)
      fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `out = ao_post_flip_cmp_function mid` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  simp[ao_post_flip_cmp_function_wf] >>
  qspecl_then [`fn`,`fn0`,`s`,`mid`,`s1`] mp_tac ao_main_function_wf_and_bound >>
  simp[Abbr `fn0`]
QED

Theorem ao_preserves_wf_ssa:
  !sup fn fn' sup'.
    wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ all_reachable fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_inst_ok sup /\ ir_supply_covers_fn sup fn /\
    ao_transform_function_supply sup fn = (fn',sup') ==> wf_ssa fn'
Proof
  map_every qx_gen_tac [`supply`,`fn`,`out`,`t`] >> strip_tac >>
  `ssa_form out` by (irule ao_preserves_ssa_form_proof >> fs[wf_ssa_def] >> metis_tac[]) >>
  qabbrev_tac `f0 = ao_offset_function fn` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets f0))
    (f0,supply) (ao_places f0)` >>
  rename1 `FOLDL _ _ _ = (g,last)` >>
  `out = ao_post_flip_cmp_function g` by
    (qpat_x_assum `ao_transform_function_supply supply fn = _` mp_tac >>
     simp[ao_transform_function_supply_def, LET_THM] >>
     qpat_assum `Abbrev (f0 = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     asm_simp_tac (srw_ss()) []) >>
  `!ctx s0. ao_visit_tracks ctx f0 s0 (range_analyze fn) is_comparator` by
    simp[ao_visit_comparator_tracks] >>
  qpat_assum `Abbrev (f0 = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all ao_fold_wf >> simp[] >> strip_tac >>
  fs[wf_ssa_def] >> irule ao_post_flip_dominance >> simp[]
QED
