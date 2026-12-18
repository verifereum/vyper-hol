Theory o2FmpHandoffDynRoots
Ancestors
  o2FmpLoweringHandoffDefs[qualified] dftGasFromListTraceDefs ptrDiscipline o1FrameLockstep
  fmpLowerExec runInstsProps venomExecProofs venomExecSemantics
  venomLayout venomInst venomState words finite_map arithmetic rich_list list

Theorem fmp_dyn_gen_derived_operand:
  o2FmpLoweringHandoffDefs$gen_derived_root vars inst = SOME gen ==>
  ?v. MEM (Var v) inst.inst_operands /\ FLOOKUP vars v = SOME gen
Proof
  rw[o2FmpLoweringHandoffDefsTheory.gen_derived_root_def, AllCaseEqs()] >>
  gvs[o2FmpLoweringHandoffDefsTheory.op_root_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_dyn_gen_step_old_origin:
  FLOOKUP (o2FmpLoweringHandoffDefs$gen_step i s R).re_vars v = SOME gen /\
  (!site. o2FmpLoweringHandoffDefs$dyn_alloc_site i s = SOME site ==>
    gen <> (i.inst_id, SUC (option_CASE (FLOOKUP R.re_counts i.inst_id) 0 I))) ==>
  ?u. (u = v /\ ~MEM v i.inst_outputs \/ MEM (Var u) i.inst_operands) /\
    FLOOKUP R.re_vars u = SOME gen
Proof
  Cases_on `o2FmpLoweringHandoffDefs$dyn_alloc_site i s`
  >- (simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_set_prov, AllCaseEqs()] >>
      metis_tac[fmp_dyn_gen_derived_operand]) >>
  Cases_on `i.inst_outputs` >> simp[o2FmpLoweringHandoffDefsTheory.gen_step_def]
  >- (simp[FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  rename1 `i.inst_outputs = h::rest` >>
  Cases_on `MEM h rest` >>
  simp[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_dyn_visit_roots_site_fields[simp]:
  (o2FmpLoweringHandoffDefs$visit_roots R visit).re_sites = R.re_sites /\
  (o2FmpLoweringHandoffDefs$visit_roots R visit).re_counts = R.re_counts
Proof
  PairCases_on `visit` >>
  simp[o2FmpLoweringHandoffDefsTheory.visit_roots_def, o2FmpLoweringHandoffDefsTheory.entry_roots_def,
    COND_RAND] >> CASE_TAC >> simp[]
QED

Theorem fmp_dyn_gen_step_site_count:
  (!aid k site. FLOOKUP R.re_sites (aid,k) = SOME site ==>
    k <= option_CASE (FLOOKUP R.re_counts aid) 0 I) ==>
  !aid k site. FLOOKUP (o2FmpLoweringHandoffDefs$gen_step i s R).re_sites (aid,k) = SOME site ==>
    k <= option_CASE (FLOOKUP (o2FmpLoweringHandoffDefs$gen_step i s R).re_counts aid) 0 I
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `o2FmpLoweringHandoffDefs$dyn_alloc_site i s` >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_UPDATE, LET_THM] >>
  Cases_on `aid = i.inst_id` >> simp[] >>
  IF_CASES_TAC >> simp[] >> rpt strip_tac >> res_tac >> decide_tac
QED

Theorem fmp_dyn_gen_step_preserves_site:
  (!aid k site. FLOOKUP R.re_sites (aid,k) = SOME site ==>
    k <= option_CASE (FLOOKUP R.re_counts aid) 0 I) /\
  FLOOKUP R.re_sites gen = SOME site ==>
  FLOOKUP (o2FmpLoweringHandoffDefs$gen_step i s R).re_sites gen = SOME site
Proof
  PairCases_on `gen` >> strip_tac >>
  Cases_on `o2FmpLoweringHandoffDefs$dyn_alloc_site i s` >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_UPDATE, LET_THM] >>
  IF_CASES_TAC >> gvs[] >> res_tac >> fs[]
QED

Theorem fmp_dyn_fold_site_count:
  !vs R.
    (!aid k site. FLOOKUP R.re_sites (aid,k) = SOME site ==>
      k <= option_CASE (FLOOKUP R.re_counts aid) 0 I) ==>
    !aid k site. FLOOKUP (FOLDL o2FmpLoweringHandoffDefs$visit_step R vs).re_sites (aid,k) = SOME site ==>
      k <= option_CASE (FLOOKUP (FOLDL o2FmpLoweringHandoffDefs$visit_step R vs).re_counts aid) 0 I
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[o2FmpLoweringHandoffDefsTheory.visit_step_def] >>
  rpt strip_tac >> first_x_assum irule >>
  simp[fmp_dyn_gen_step_site_count]
QED

Theorem fmp_dyn_roots_at_site_count:
  FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs j).re_sites (aid,k) = SOME site ==>
  k <= option_CASE (FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs j).re_counts aid) 0 I
Proof
  simp[o2FmpLoweringHandoffDefsTheory.roots_at_def] >>
  qspecl_then [`TAKE j vs`, `o2FmpLoweringHandoffDefs$empty_roots`] mp_tac fmp_dyn_fold_site_count >>
  simp[o2FmpLoweringHandoffDefsTheory.empty_roots_def] >> metis_tac[]
QED

Theorem fmp_dyn_phi_roots_as_prov:
  o2FmpLoweringHandoffDefs$phis_roots prev vars insts = phis_prov prev vars insts
Proof
  Induct_on `insts` >>
  simp[o2FmpLoweringHandoffDefsTheory.phis_roots_def, phis_prov_def] >> gen_tac >>
  `o2FmpLoweringHandoffDefs$phi_root prev vars h = phi_prov prev vars h` suffices_by simp[] >>
  Cases_on `prev` >>
  simp[o2FmpLoweringHandoffDefsTheory.phi_root_def, phi_prov_def] >>
  Cases_on `resolve_phi x h.inst_operands` >> simp[o2FmpLoweringHandoffDefsTheory.op_root_def, op_prov_def]
QED

Theorem fmp_dyn_derived_root_prov:
  o2FmpLoweringHandoffDefs$gen_derived_root (vars : string |-> num # num) inst = SOME gen /\
  (!v g. MEM (Var v) inst.inst_operands /\ FLOOKUP vars v = SOME g ==>
    ?site. FLOOKUP rmap g = SOME site /\ FLOOKUP G v = SOME site) /\
  (inst.inst_opcode = ADD ==>
    !x y. inst.inst_operands = [x;y] ==> op_prov G x = NONE \/ op_prov G y = NONE) ==>
  ?site. FLOOKUP rmap gen = SOME site /\ out_prov PG G inst s = SOME site
Proof
  simp[o2FmpLoweringHandoffDefsTheory.gen_derived_root_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  gvs[o2FmpLoweringHandoffDefsTheory.op_root_def, AllCaseEqs(), out_prov_def, first_prov_def, op_prov_def] >>
  res_tac >> gvs[] >> metis_tac[optionTheory.NOT_NONE_SOME, optionTheory.SOME_11]
QED

Theorem fmp_dyn_gen_step_kept_prov:
  o2FmpLoweringHandoffDefs$dyn_alloc_site inst t = NONE /\
  FLOOKUP (o2FmpLoweringHandoffDefs$gen_step inst t R).re_vars v = SOME gen /\
  (!u g. (u = v /\ ~MEM v inst.inst_outputs \/ MEM (Var u) inst.inst_operands) /\
    FLOOKUP R.re_vars u = SOME g ==>
    ?site. FLOOKUP rmap g = SOME site /\ FLOOKUP G u = SOME site) /\
  (inst.inst_opcode = ADD ==>
    !x y. inst.inst_operands = [x;y] ==> op_prov G x = NONE \/ op_prov G y = NONE) ==>
  ?site. FLOOKUP rmap gen = SOME site /\ FLOOKUP (step_prov PG G inst s) v = SOME site
Proof
  Cases_on `o2FmpLoweringHandoffDefs$dyn_alloc_site inst t` >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, step_prov_def, FLOOKUP_set_prov] >>
  Cases_on `MEM v inst.inst_outputs` >> simp[]
  >- (Cases_on `inst.inst_outputs = [v]` >> simp[] >>
      DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`vars` |-> `R.re_vars`, `gen` |-> `gen`,
        `rmap` |-> `rmap`, `inst` |-> `inst`, `G` |-> `G`,
        `PG` |-> `PG`, `s` |-> `s`] fmp_dyn_derived_root_prov) >>
      simp[]) >>
  metis_tac[]
QED

Theorem fmp_dyn_dalloca_bump_site:
  eval_operand size_op t = SOME sz /\
  lookup_var runner t = SOME (n2w c) /\
  ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
  c + venomLayout$ceil32 (w2n sz) < dimword (:256) /\
  run_insts fuel ctx
    [mk_inst ai ADD [size_op;Lit 31w] [plus31];
     mk_inst ni NOT [Lit 31w] [mask];
     mk_inst mi AND [Var plus31;Var mask] [aligned]] t = OK u ==>
  o2FmpLoweringHandoffDefs$dyn_alloc_site
    (mk_inst bi BUMP [Var runner;Var aligned] [out;runner])
    (u with vs_inst_idx := idx) = SOME (c,venomLayout$ceil32 (w2n sz))
Proof
  strip_tac >>
  qabbrev_tac `prefix = [mk_inst ai ADD [size_op;Lit 31w] [plus31];
                        mk_inst ni NOT [Lit 31w] [mask];
                        mk_inst mi AND [Var plus31;Var mask] [aligned]]` >>
  qabbrev_tac `bump = mk_inst bi BUMP [Var runner;Var aligned] [out;runner]` >>
  qabbrev_tac `final = update_var runner (n2w c + n2w (venomLayout$ceil32 (w2n sz)))
    (update_var out (n2w c)
      (update_var aligned (n2w (venomLayout$ceil32 (w2n sz)))
        (update_var mask (~31w) (update_var plus31 (sz + 31w) t))))` >>
  `run_insts fuel ctx (prefix ++ [bump]) t = OK final` by
    (qspecl_then [`fuel`, `ctx`, `t`, `size_op`, `sz`, `n2w c`,
       `runner`, `plus31`, `mask`, `aligned`, `out`, `ai`, `ni`, `mi`, `bi`]
       mp_tac dalloca_expansion_exec >>
     simp[Abbr `prefix`, Abbr `bump`, Abbr `final`]) >>
  `step_inst fuel ctx bump u = OK final` by
    (qpat_assum `run_insts fuel ctx (prefix ++ [bump]) t = OK final` mp_tac >>
     rewrite_tac [run_insts_append] >>
     qpat_assum `run_insts fuel ctx prefix t = OK u` (fn th => rewrite_tac [th]) >>
     simp[run_insts_singleton]) >>
  pop_assum mp_tac >>
  simp[Abbr `bump`, step_inst_non_invoke, mk_inst_def,
     step_inst_base_opcode_eqs, eval_operand_def] >>
  Cases_on `lookup_var runner u` >> Cases_on `lookup_var aligned u` >> simp[] >>
  rename1 `lookup_var runner u = SOME base_word` >>
  rename1 `lookup_var aligned u = SOME size_word` >>
  disch_tac >>
  `lookup_var out (update_var runner (base_word + size_word) (update_var out base_word u)) = SOME (n2w c)` by
    (qpat_assum `update_var _ _ _ = final` SUBST1_TAC >> fs[Abbr `final`, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `lookup_var aligned (update_var runner (base_word + size_word) (update_var out base_word u)) =
     SOME (n2w (venomLayout$ceil32 (w2n sz)))` by
    (qpat_assum `update_var _ _ _ = final` SUBST1_TAC >>
     fs[Abbr `final`, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  qpat_x_assum `update_var _ _ _ = final` kall_tac >>
  `runner <> aligned /\ out <> aligned` by fs[ALL_DISTINCT, EQ_SYM_EQ] >>
  `base_word = n2w c /\ size_word = n2w (venomLayout$ceil32 (w2n sz))` by
    (qpat_x_assum `lookup_var out (_ : venom_state) = _` mp_tac >>
     qpat_x_assum `lookup_var aligned (update_var _ _ _) = _` mp_tac >>
     fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `c < dimword (:256) /\ venomLayout$ceil32 (w2n sz) < dimword (:256)` by decide_tac >>
  fs[o2FmpLoweringHandoffDefsTheory.dyn_alloc_site_def, mk_inst_def,
     eval_operand_def, lookup_var_def, w2n_n2w, LESS_MOD]
QED

Theorem fmp_dyn_roots_at_suc:
  SUC k < LENGTH vs ==>
  o2FmpLoweringHandoffDefs$roots_at vs (SUC k) =
    o2FmpLoweringHandoffDefs$visit_roots
      (o2FmpLoweringHandoffDefs$gen_step (FST (SND (SND (EL k vs))))
        (SND (SND (SND (EL k vs)))) (o2FmpLoweringHandoffDefs$roots_at vs k)) (EL (SUC k) vs)
Proof
  strip_tac >> qabbrev_tac `visit = EL k vs` >> PairCases_on `visit` >>
  `TAKE (SUC k) vs = TAKE k vs ++ [EL k vs]` by
    (`k < LENGTH vs` by decide_tac >> simp[TAKE_SUC_BY_TAKE, SNOC_APPEND]) >>
  PURE_REWRITE_TAC [o2FmpLoweringHandoffDefsTheory.roots_at_def] >>
  fs[FOLDL_APPEND, markerTheory.Abbrev_def] >>
  qpat_assum `_ = EL k vs` (SUBST1_TAC o GSYM) >>
  simp[o2FmpLoweringHandoffDefsTheory.visit_step_def]
QED

Theorem fmp_dyn_roots_at_site_mono:
  k <= j /\ j < LENGTH vs ==>
  (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites SUBMAP (o2FmpLoweringHandoffDefs$roots_at vs j).re_sites
Proof
  Induct_on `j`
  >- simp[] >>
  strip_tac >> Cases_on `k = SUC j` >> simp[] >>
  `k <= j /\ j < LENGTH vs` by decide_tac >>
  first_x_assum drule_all >> strip_tac >>
  irule SUBMAP_TRANS >> qexists_tac `(o2FmpLoweringHandoffDefs$roots_at vs j).re_sites` >> simp[] >>
  simp[fmp_dyn_roots_at_suc, SUBMAP_FLOOKUP_EQN] >>
  metis_tac[fmp_dyn_roots_at_site_count, fmp_dyn_gen_step_preserves_site]
QED

Theorem fmp_dyn_roots_at_append:
  j < LENGTH right ==>
  o2FmpLoweringHandoffDefs$roots_at (left ++ right) (LENGTH left + j) =
  o2FmpLoweringHandoffDefs$visit_roots
    (FOLDL o2FmpLoweringHandoffDefs$visit_step
      (FOLDL o2FmpLoweringHandoffDefs$visit_step o2FmpLoweringHandoffDefs$empty_roots left) (TAKE j right))
    (EL j right)
Proof
  strip_tac >>
  `TAKE (LENGTH left + j) (left ++ right) = left ++ TAKE j right` by
    (PURE_REWRITE_TAC [TAKE_APPEND] >> simp[]) >>
  simp[o2FmpLoweringHandoffDefsTheory.roots_at_def, EL_APPEND2, FOLDL_APPEND]
QED

Theorem fmp_dyn_demanded_split:
  o2FmpLoweringHandoffDefs$gen_demanded vs k gen ==>
  o2FmpLoweringHandoffDefs$gen_demanded vs j gen \/
  ?m r. k <= m /\ m < j /\ m < LENGTH vs /\
    o2FmpLoweringHandoffDefs$gen_access (o2FmpLoweringHandoffDefs$roots_at vs m) (EL m vs) gen r
Proof
  simp[o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >> rpt strip_tac >>
  Cases_on `j <= j'` >> metis_tac[NOT_LESS_EQUAL]
QED

Theorem fmp_dyn_roots_at_in_block:
  SUC k < LENGTH vs /\
  EL k vs = (ev,fn,inst,s) /\ EL (SUC k) vs = (ev',fn,inst',t) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode <> PHI /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx < t.vs_inst_idx ==>
  o2FmpLoweringHandoffDefs$roots_at vs (SUC k) =
    o2FmpLoweringHandoffDefs$gen_step inst s (o2FmpLoweringHandoffDefs$roots_at vs k)
Proof
  strip_tac >>
  `phi_prefix_length bb.bb_instructions <= s.vs_inst_idx` by
    (gvs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[NOT_LESS, venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  simp[fmp_dyn_roots_at_suc, o2FmpLoweringHandoffDefsTheory.visit_roots_def,
       o2FmpLoweringHandoffDefsTheory.block_entry_visit_def] >>
  gvs[] >> decide_tac
QED

Theorem fmp_dyn_roots_at_fresh_step:
  SUC k < LENGTH vs /\
  EL k vs = (ev,fn,inst,s) /\ EL (SUC k) vs = (ev',fn,inst',t) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode <> PHI /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx < t.vs_inst_idx /\
  o2FmpLoweringHandoffDefs$dyn_alloc_site inst s = NONE ==>
  (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_sites = (o2FmpLoweringHandoffDefs$roots_at vs k).re_sites /\
  (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_counts = (o2FmpLoweringHandoffDefs$roots_at vs k).re_counts /\
  !v. ~MEM v inst.inst_outputs ==>
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs (SUC k)).re_vars v =
    FLOOKUP (o2FmpLoweringHandoffDefs$roots_at vs k).re_vars v
Proof
  strip_tac >> drule_all fmp_dyn_roots_at_in_block >>
  simp[o2FmpLoweringHandoffDefsTheory.gen_step_def, FLOOKUP_set_prov]
QED

Theorem fmp_dyn_no_gen_access:
  mem_read_ops inst = NONE /\ mem_write_ops inst = NONE ==>
  ~o2FmpLoweringHandoffDefs$gen_access R (ev,fn,inst,s) gen r
Proof
  Cases_on `r` >> simp[o2FmpLoweringHandoffDefsTheory.gen_access_def]
QED

Theorem fmp_dyn_roots_at_zero[simp]:
  o2FmpLoweringHandoffDefs$roots_at vs 0 = o2FmpLoweringHandoffDefs$empty_roots
Proof
  `!op. o2FmpLoweringHandoffDefs$op_root (FEMPTY : (string,num # num) fmap) op = NONE` by
    (Cases >> simp[o2FmpLoweringHandoffDefsTheory.op_root_def]) >>
  `!prev inst. o2FmpLoweringHandoffDefs$phi_root prev (FEMPTY : (string,num # num) fmap) inst = NONE` by
    (Cases >> simp[o2FmpLoweringHandoffDefsTheory.phi_root_def] >>
     gen_tac >> Cases_on `resolve_phi x inst.inst_operands` >> simp[]) >>
  `!xs prev. o2FmpLoweringHandoffDefs$phis_roots prev (FEMPTY : (string,num # num) fmap) xs = FEMPTY` by
    (Induct >> simp[o2FmpLoweringHandoffDefsTheory.phis_roots_def] >>
     Cases_on `h.inst_outputs` >> simp[set_prov_def]) >>
  qabbrev_tac `visit = EL 0 vs` >> PairCases_on `visit` >>
  simp[o2FmpLoweringHandoffDefsTheory.roots_at_def] >>
  fs[markerTheory.Abbrev_def, o2FmpLoweringHandoffDefsTheory.visit_roots_def,
     o2FmpLoweringHandoffDefsTheory.entry_roots_def, o2FmpLoweringHandoffDefsTheory.empty_roots_def] >>
  CASE_TAC >> simp[] >>
  qpat_assum `!xs prev. o2FmpLoweringHandoffDefs$phis_roots prev (FEMPTY : (string,num # num) fmap) xs = FEMPTY`
    (fn th => REWRITE_TAC [th]) >> simp[]
QED
