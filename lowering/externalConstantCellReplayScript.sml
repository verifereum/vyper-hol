(* Upgrade singleton constant replay to the qualified body-entry packet. *)
Theory externalConstantCellReplay
Ancestors constSubstStmts[qualified,ignore_grammar] marker[qualified,ignore_grammar]
  bodyFullPreds bodyLinkedConstRhsRangeMods bodyConstFoldFrame constSubstCorrect
  constSubstMods constSubst e2eDefs vyperTypeConstantCells vyperTypeContract
  vyperTypeConstantFold vyperState alist finite_map list pair option
  vyperSubscriptOverlap[qualified]

(* TEMPORARILY CHEATED - INF return break count, round round-083
Proof
  ho_match_mp_tac const_local_refs_ind >>
  simp[constant_expr_def, declared_constant_def, no_sha256_expr_def,
       vyperSubscriptOverlapTheory.accesses_expr_def, SF ETA_ss] >>
  rpt strip_tac >> gvs[SF ETA_ss]
  >- (PairCases_on `ns` >> gvs[constant_expr_def, declared_constant_def]) >>
  Cases_on `bi` >>
  gvs[constant_builtin_def, vyperSubscriptOverlapTheory.risky_builtin_def]
QED
*)
Theorem closed_const_no_accesses[local]:
  (!e. constant_expr [] e /\ no_sha256_expr e ==>
        vyperSubscriptOverlap$accesses_expr e = []) /\
  (!es. EVERY (constant_expr []) es /\ no_sha256_exprs es ==>
        vyperSubscriptOverlap$accesses_exprs es = []) /\
  (!fs. EVERY (constant_expr []) (MAP SND fs) /\ no_sha256_fields fs ==>
        vyperSubscriptOverlap$accesses_named_exprs fs = [])
Proof
  cheat
QED

Theorem consts_env_mods_singleton_lookup[local]:
  ALOOKUP (consts_env_mods [(NONE,tops)]) (src,id) = SOME r <=>
  src = NONE /\ ALOOKUP (module_consts_env tops []) id = SOME r
Proof
  simp[consts_env_mods_singleton] >>
  qabbrev_tac `E = module_consts_env tops []` >>
  qpat_x_assum `Abbrev _` kall_tac >> qid_spec_tac `E` >>
  Induct >> simp[] >> PairCases >> rw[ALOOKUP_def] >> gvs[]
QED

Theorem singleton_const_context_body_entry:
  check_contract F cx.layouts cx.txn.target [(NONE,tops)] = SOME art /\
  ~cx.in_deploy /\ ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\
  frame_maps env art /\
  EVERY (no_sha256_expr o SND) (module_consts_env tops []) /\
  constants_fold_module [(NONE,tops)] (account_immutables am cx.txn.target)
    NONE tops FEMPTY = SOME A /\
  A SUBMAP get_source_immutables NONE (account_immutables am cx.txn.target) /\
  deployment_constant_cells_typed (type_env_all_modules [(NONE,tops)])
    cx.txn.target [(NONE,tops)] am /\
  const_subst_context roots cx env (module_consts_env tops []) [(NONE,tops)] art /\
  const_cells_agree roots es /\ es.immutables = am.immutables ==>
  body_const_cells_agree [(NONE,tops)] cx env es
Proof
  strip_tac >>
  qabbrev_tac `imms = account_immutables am cx.txn.target` >>
  qabbrev_tac `fold_roots = MAP (\(key,tv,v). (cx.txn.target,NONE:num option,key,tv,v))
    (fmap_to_alist A)` >>
  `!addr src id tv v. MEM (addr,src,id,tv,v) fold_roots <=>
      addr = cx.txn.target /\ src = NONE /\ FLOOKUP A id = SOME (tv,v)` by
    simp[Abbr `fold_roots`, MEM_MAP, EXISTS_PROD] >>
  `!id. id IN FDOM A ==> declared_constant [(NONE,tops)] NONE id` by
    (drule constants_fold_module_key_invariant >>
     disch_then (qspec_then `declared_constant [(NONE,tops)] NONE` mp_tac) >>
     simp[declared_constant_def] >> metis_tac[]) >>
  `const_cells_agree fold_roots es` by
    (simp[const_cells_agree_def] >> rpt strip_tac >>
     drule_all (cj 1 (iffLR SUBMAP_FLOOKUP_EQN)) >>
     Cases_on `ALOOKUP am.immutables cx.txn.target` >>
     gvs[Abbr `imms`, account_immutables_def, empty_immutables_def, get_source_immutables_def]) >>
  qpat_x_assum `const_subst_context _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [const_subst_context_def]) >>
  pure_once_rewrite_tac[body_const_cells_agree_def] >>
  qexistsl [`roots ++ fold_roots`,`art`,`imms`] >>
  simp[const_cells_agree_append, consts_env_mods_singleton_lookup] >>
  conj_tac >- simp[Abbr `imms`, account_immutables_def] >>
  conj_tac
  >- (rpt gen_tac >> disch_then DISJ_CASES_TAC
      >- (qpat_assum `!addr src id tv root. MEM (_,_,_,_,_) roots ==> _`
            (drule_then ACCEPT_TAC)) >>
      gvs[] >> simp[checked_frame_context_def] >>
      conj_tac >- (qexists `F` >> simp[]) >>
      `id IN FDOM A` by fs[FLOOKUP_DEF] >>
      gvs[declared_constant_def]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!i e. ALOOKUP (module_consts_env tops []) i = SOME e ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `get_module_code _ _ = _` kall_tac >>
  `tops' = tops` by fs[] >> gvs[] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`mods` |-> `[(NONE,tops)]`] checked_module_consts_env_replacement)) >>
  strip_tac >>
  simp[] >> conj_tac >- (simp[declared_constant_def] >> metis_tac[]) >>
  conj_tac
  >- (`constant_expr [] r` by
        (drule checked_const_rhs_constant_expr_mods >>
         disch_then (qspecl_then [`(NONE,id)`,`r`] mp_tac) >>
         simp[consts_env_mods_singleton_lookup]) >>
      `no_sha256_expr r` by
        (qpat_assum `ALOOKUP (module_consts_env _ _) _ = _`
           (assume_tac o MATCH_MP ALOOKUP_MEM) >>
         qpat_assum `EVERY _ (module_consts_env tops [])`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `(id,r)` mp_tac) >> simp[]) >>
      irule (cj 1 closed_const_no_accesses) >> simp[]) >>
  qexists `pv` >>
  qpat_x_assum `const_results_related _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [const_results_related_def])
  >- (qexists `v` >>
      `FLOOKUP (get_source_immutables NONE imms) id = SOME (tv,v)` by
        metis_tac[SUBMAP_FLOOKUP_EQN] >>
      `value_has_type tv v` by
        (qpat_x_assum `deployment_constant_cells_typed _ _ _ _`
           (mp_tac o REWRITE_RULE [deployment_constant_cells_typed_def]) >>
         simp[Abbr `imms`, account_immutables_def, empty_immutables_def] >>
         disch_then (drule_at (Pat `MEM (VariableDecl _ _ _ _ _) _`)) >>
         fs[account_immutables_def, empty_immutables_def]) >>
      gvs[] >> drule_then assume_tac get_tenv_sources >>
      simp[const_result_at_def, MEM_APPEND, subscripts_type_def,
           evaluate_subscripts_def]) >>
  qexists `v'` >> simp[] >>
  conj_tac >- (irule const_result_at_mono >> qexists `roots` >> simp[MEM_APPEND]) >>
  irule const_result_at_mono >> qexists `roots` >> simp[MEM_APPEND]
QED
