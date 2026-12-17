(* LoadElimination preserves the CFG and instruction outputs, and extends
   the variable supply for the PHIs that its five rounds insert. *)

Theory loadElimWf
Ancestors
  loadElimDefs loadElimKeyShapeInvariant loadElimRoundStructure
  loadElimRoundUniqueness loadElimRoundNames venomWf venomInst cfgTransform
  venomWfProps list pred_set

Theorem load_elim_function_preserves_wf:
  !fn. wf_function fn ==> wf_function (load_elim_function fn)
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [load_elim_function_def, load_elim_function_supplied_def,
             LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  rpt (irule le_round_preserves_wf_function >> conj_tac
       >- simp[le_configured_context_def,
            mk_load_context_def, config_addr_space_def, memory_config_def,
            transient_config_def, storage_config_def, dload_config_def, calldataload_config_def]) >>
  first_assum ACCEPT_TAC
QED

Theorem le_round_preserves_ssa_disjoint:
  !su ctx g result original fn.
    wf_function fn /\ ssa_form fn /\
    DISJOINT (load_elim_one_fresh su ctx g result original fn) (set (fn_all_vars fn)) ==>
    ssa_form (FST (load_elim_one su ctx g result original fn))
Proof
  rpt strip_tac >> irule le_round_preserves_ssa_form >> simp[] >>
  rpt strip_tac >>
  `pa.pa_phi_out IN load_elim_one_fresh su ctx g result original fn` by
    (Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
        ctx g result original fn` >>
     PairCases_on `r` >>
     fs[load_elim_one_fresh_def, load_elim_fresh_vars_def, MEM_MAP] >>
     metis_tac[]) >>
  `~MEM pa.pa_phi_out (fn_all_vars fn)` by
    (fs[IN_DISJOINT] >> metis_tac[]) >>
  `MEM pa.pa_phi_out (fn_all_vars fn)` suffices_by metis_tac[] >>
  simp[NoAsms, fn_all_vars_def, MEM_FLAT, MEM_MAP, MEM_APPEND, PULL_EXISTS] >>
  gvs[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
  qexistsl [`bb`, `i`] >> simp[]
QED

Triviality le_round_ssa_supply_step:
  wf_function original /\ le_configured_context ctx /\
  (wf_function fn /\ ssa_form fn /\ fn_labels fn = fn_labels original /\
   le_round_name_bound original fn su) ==>
  wf_function (FST (load_elim_one su ctx g (load_analyze snapshot original) original fn)) /\
  ssa_form (FST (load_elim_one su ctx g (load_analyze snapshot original) original fn)) /\
  fn_labels (FST (load_elim_one su ctx g (load_analyze snapshot original) original fn)) =
    fn_labels original /\
  le_round_name_bound original
    (FST (load_elim_one su ctx g (load_analyze snapshot original) original fn))
    (SND (load_elim_one su ctx g (load_analyze snapshot original) original fn))
Proof
  strip_tac >> simp[le_round_preserves_wf_function] >>
  conj_tac
  >- (irule le_round_preserves_ssa_disjoint >> simp[] >>
      metis_tac[le_round_name_bound_disjoint]) >>
  irule le_round_name_bound_step >> simp[] >>
  metis_tac[le_round_current_label_lookup]
QED

Theorem load_elim_function_preserves_ssa:
  !fn. wf_function fn /\ ssa_form fn ==>
       ssa_form (load_elim_function fn)
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [load_elim_function_def, load_elim_function_supplied_def,
             LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `ssa_form (FST (load_elim_one su ctx g result fn current))` >>
  `wf_function (FST (load_elim_one su ctx g result fn current)) /\
   ssa_form (FST (load_elim_one su ctx g result fn current)) /\
   fn_labels (FST (load_elim_one su ctx g result fn current)) = fn_labels fn /\
   le_round_name_bound fn (FST (load_elim_one su ctx g result fn current))
     (SND (load_elim_one su ctx g result fn current))` suffices_by simp[] >>
  unabbrev_all_tac >>
  rpt (match_mp_tac le_round_ssa_supply_step >>
       conj_tac >- first_assum ACCEPT_TAC >>
       conj_tac >- simp[le_configured_context_def, mk_load_context_def,
                        config_addr_space_def, memory_config_def, transient_config_def,
                        storage_config_def, dload_config_def, calldataload_config_def]) >>
  simp[le_round_name_bound_initial]
QED
