Theory loadElimRoundNames
Ancestors
  loadElimDefs irSupply loadElimOriginHelpers loadElimPhiCapture
  loadElimAllBlockPopulation loadElimConvergence loadElimSolverHelpers
  loadElimSupportHelpers loadElimGeneratedSupport loadElimActionFreshness
  localPtrsProps venomFnScheduleRunner
  dfgAnalysisProps cfgTransform removeUnusedSsaProofs venomWfProps livenessTransferProofs
  venomInst venomWf venomExecProps cfgDefs cfgAnalysisProps list rich_list finite_map pred_set indexedLists

Theorem le_generated_var_source:
  Var v IN le_generated_operands (fn_insts fn) ==>
  MEM v (fn_all_vars fn)
Proof
  simp[le_generated_operands_def, fn_insts_def, fn_insts_blocks_flat,
       cfgTransformTheory.fn_all_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[MEM_MAP] >>
  qexistsl [`bb`, `i`] >> simp[] >> disj2_tac >>
  qexists `Var v` >> simp[]
QED

Theorem le_analyze_all_point_invariant:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  P NONE /\ P (SOME FEMPTY) /\
  (!a b. P a /\ P b ==> P (load_join a b)) /\
  (!i ll. MEM i (fn_insts fn) /\ P ll ==> P (load_transfer ctx i ll)) ==>
  P (df_at NONE (load_analyze ctx fn) lbl n)
Proof
  strip_tac >> drule_all le_analyze_all_block_prefix >>
  disch_then (qspec_then `ctx` SUBST1_TAC) >>
  irule le_transfer_fold_invariant >>
  conj_tac >- metis_tac[le_analyze_invariant] >>
  qexists_tac `fn_insts fn` >> simp[EVERY_MEM] >>
  metis_tac[MEM_TAKE, lookup_block_mem, allocaRemapSSATheory.mem_fn_insts_intro]
QED

Theorem le_analyze_all_point_supported:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions ==>
  le_lattice_supported (le_generated_keys ctx (fn_insts fn))
    (le_generated_operands (fn_insts fn))
    (df_at NONE (load_analyze ctx fn) lbl n)
Proof
  strip_tac >> irule le_analyze_all_point_invariant >>
  simp[le_join_supported, le_transfer_supported] >> metis_tac[]
QED

Theorem le_analyze_point_var_source:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME vs /\
  MEM (Var v) vs ==> MEM v (fn_all_vars fn)
Proof
  strip_tac >> drule_all le_analyze_all_point_supported >>
  disch_then (qspec_then `ctx` mp_tac) >>
  simp[le_lattice_supported_def, EVERY_MEM] >> strip_tac >>
  irule le_generated_var_source >> first_x_assum drule >> simp[]
QED

Theorem le_analyze_boundary_var_source:
  wf_function fn /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) lbl)) k = SOME vs /\
  MEM (Var v) vs ==> MEM v (fn_all_vars fn)
Proof
  strip_tac >> drule le_analyze_boundary_supported >>
  disch_then (qspecl_then [`lbl`, `ctx`] mp_tac) >>
  simp[le_lattice_supported_def, EVERY_MEM] >> strip_tac >>
  irule le_generated_var_source >> first_x_assum drule >> simp[]
QED

Theorem le_phi_pairs_var_member:
  !pairs v. MEM (Var v) (mk_phi_ops_from_pairs pairs) <=>
    ?lbl. MEM (lbl,v) pairs
Proof
  Induct >> simp[mk_phi_ops_from_pairs_def] >>
  Cases_on `h` >> simp[mk_phi_ops_from_pairs_def] >> metis_tac[]
QED

Theorem le_collected_phi_operand_source:
  wf_function fn /\
  MEM pa (FST (collect_phi_actions su m ctx g (load_analyze snapshot fn) fn current)) /\
  MEM (Var v) pa.pa_phi_ops ==> MEM v (fn_all_vars fn)
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  gvs[le_phi_pairs_var_member, EVERY_MEM] >>
  first_x_assum drule >> simp[] >> strip_tac >>
  irule le_analyze_boundary_var_source >> metis_tac[MEM]
QED

Theorem le_inst_var_bound:
  (!vs k v. FLOOKUP (unwrap_load_lattice ll) k = SOME vs /\ MEM (Var v) vs ==>
    v IN names) /\
  (!pa v. MEM pa actions /\ v = pa.pa_phi_out ==> v IN names) /\
  MEM v (inst_ir_vars (load_elim_inst ctx actions ll i)) ==>
  MEM v (inst_ir_vars i) \/ v IN names
Proof
  strip_tac >> Cases_on `load_elim_inst ctx actions ll i = i` >- gvs[] >>
  mp_tac (Q.INST [`inst` |-> `i`, `transformed` |->
    `load_elim_inst ctx actions ll i`] load_elim_inst_changed) >>
  simp[] >> disch_then strip_assume_tac >>
  gvs[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var,
      passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
  metis_tac[phi_action_lookup_member, MEM]
QED

Triviality le_mem_fn_vars:
  MEM v (fn_all_vars fn) <=>
  ?bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v (inst_ir_vars i)
Proof
  simp[GSYM le_fn_ir_vars_eq, fn_ir_vars_def, block_ir_vars_def,
       MEM_FLAT, MEM_MAP, PULL_EXISTS]
QED

Theorem le_round_vars_bound:
  wf_function original /\
  (!bb. MEM bb fn.fn_blocks ==> ?orig.
    lookup_block bb.bb_label original.fn_blocks = SOME orig) /\
  MEM v (fn_all_vars (FST (load_elim_one su ctx g
    (load_analyze snapshot original) original fn))) ==>
  MEM v (fn_all_vars fn) \/ MEM v (fn_all_vars original) \/
  v IN load_elim_one_fresh su ctx g (load_analyze snapshot original) original fn
Proof
  strip_tac >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `round_id = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)` >>
  qabbrev_tac `collected = collect_phi_actions su round_id ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => assume_tac (MATCH_MP le_collected_block_bodies (SYM th)) >>
      qpat_x_assum `MEM v _` mp_tac >> mp_tac (SYM th)) >>
  simp[load_elim_one_def, load_elim_one_fresh_def] >>
  qpat_x_assum `result = _` (fn result_eq =>
    PURE_REWRITE_TAC [SYM result_eq] >>
    qpat_x_assum `round_id = _` (fn id_eq =>
      PURE_REWRITE_TAC [SYM id_eq] >>
      disch_then (fn receipt =>
        assume_tac (SIMP_RULE (srw_ss()) [SYM result_eq, receipt]
          (GENL [Term `pa:phi_action`, Term `v:string`]
            (Q.INST [`fn` |-> `original`, `current` |-> `fn`,
                     `m` |-> `round_id`] le_collected_phi_operand_source))) >>
        simp[receipt, load_elim_fresh_vars_def,
             passTransformTheory.function_map_transform_def]) >>
      assume_tac id_eq) >>
    assume_tac result_eq) >>
  simp[le_mem_fn_vars, MEM_MAP, PULL_EXISTS,
       load_elim_block_def, load_phi_prepend_def] >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  gvs[MEM_APPEND]
  >- (drule phis_for_block_member >> strip_tac >>
      gvs[le_mem_fn_vars, inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
      metis_tac[])
  >- (drule MEM_TAKE >> strip_tac >> simp[] >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM pair (MAPi _ _)` >> PairCases_on `pair` >>
  gvs[MEM_MAPi] >>
  rename1 `MEM v (inst_ir_vars (load_elim_inst _ _ (df_at _ _ _ n) _))` >>
  qpat_x_assum `!b. MEM b fn.fn_blocks ==> _`
    (qspec_then `bb` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `orig` assume_tac) >> fs[] >>
  qmatch_asmsub_abbrev_tac `EL n suffix_instrs` >>
  `MEM (EL n suffix_instrs) bb.bb_instructions` by
    (qunabbrev_tac `suffix_instrs` >>
     irule MEM_DROP_IMP >>
     qexists_tac `LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
     irule EL_MEM >> simp[LENGTH_DROP]) >>
  `n <= LENGTH orig.bb_instructions` by
    (fs[Abbr `suffix_instrs`, LENGTH_DROP] >> decide_tac) >>
  `!k vs w. FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze snapshot original) bb.bb_label n)) k = SOME vs /\
     MEM (Var w) vs ==>
     w IN (set (fn_all_vars original) UNION set (MAP (\pa. pa.pa_phi_out) collected0))` by
    (rpt strip_tac >> simp[] >> disj1_tac >>
     irule le_analyze_point_var_source >> simp[] >>
     qexistsl [`orig`, `snapshot`, `k`, `bb.bb_label`, `n`, `vs`] >> simp[]) >>
  `!pa w. MEM pa selected /\ w = pa.pa_phi_out ==>
     w IN (set (fn_all_vars original) UNION set (MAP (\pa. pa.pa_phi_out) collected0))` by
    (gvs[SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  `MEM v (inst_ir_vars (EL n suffix_instrs)) \/
   v IN (set (fn_all_vars original) UNION set (MAP (\pa. pa.pa_phi_out) collected0))` by
    (irule le_inst_var_bound >>
     qexistsl [`selected`, `ctx with lctx_dfg := graph`,
               `df_at NONE (load_analyze snapshot original) bb.bb_label n`] >>
     fs[] >> metis_tac[]) >>
  fs[MEM_MAP, le_mem_fn_vars] >> metis_tac[]
QED

Definition le_round_name_bound_def:
  le_round_name_bound original fn su <=>
    set (fn_all_vars original) SUBSET set su.irs_used_vars /\
    set (fn_all_vars fn) SUBSET set su.irs_used_vars
End

Theorem le_round_name_bound_initial:
  le_round_name_bound fn fn (load_elim_census_supply fn)
Proof
  simp[le_round_name_bound_def, load_elim_census_supply_def, le_fn_ir_vars_eq]
QED

Theorem le_round_name_bound_covers_fn:
  ir_supply_covers_fn su fn ==> le_round_name_bound fn fn su
Proof
  simp[ir_supply_covers_fn_def, venomFnScheduleRunnerTheory.list_subset_def,
       le_round_name_bound_def, GSYM le_fn_ir_vars_eq, EVERY_MEM, SUBSET_DEF]
QED

Theorem le_round_name_bound_step:
  le_round_name_bound original fn su /\ wf_function original /\
  (!bb. MEM bb fn.fn_blocks ==> ?orig.
    lookup_block bb.bb_label original.fn_blocks = SOME orig) ==>
  le_round_name_bound original
    (FST (load_elim_one su ctx g (load_analyze snapshot original) original fn))
    (SND (load_elim_one su ctx g (load_analyze snapshot original) original fn))
Proof
  strip_tac >>
  `!v. MEM v (fn_all_vars (FST (load_elim_one su ctx g
       (load_analyze snapshot original) original fn))) ==>
     MEM v (fn_all_vars fn) \/ MEM v (fn_all_vars original) \/
     v IN load_elim_one_fresh su ctx g (load_analyze snapshot original) original fn` by
    metis_tac[le_round_vars_bound] >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g (load_analyze snapshot original) original fn` >>
  PairCases_on `r` >> drule le_collected_action_freshness >> strip_tac >>
  fs[le_round_name_bound_def, SUBSET_DEF, load_elim_one_def,
      load_elim_one_fresh_def, load_elim_fresh_vars_def] >>
  metis_tac[]
QED

Theorem le_round_name_bound_disjoint:
  le_round_name_bound original fn su ==>
  DISJOINT (load_elim_one_fresh su ctx g result original fn) (set (fn_all_vars fn))
Proof
  strip_tac >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn` >>
  PairCases_on `r` >> drule le_collected_action_freshness >> strip_tac >>
  fs[le_round_name_bound_def, SUBSET_DEF, IN_DISJOINT, load_elim_one_fresh_def,
     load_elim_fresh_vars_def] >>
  metis_tac[]
QED
