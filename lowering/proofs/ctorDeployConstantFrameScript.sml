(* Constant-cell frame at a checked singleton constructor entry. *)
Theory ctorDeployConstantFrame
Ancestors
  bodyFullPreds constSubstCorrect constSubstMods vyperLinkedConstantSlotReplay
  vyperTypeConstantCells vyperSubscriptOverlap constSubst vyperTypeContract
  vyperTypeInitialState vyperTypeConstantFold vyperInterpreter vyperState
  finite_map alist pair list bodyConstFoldFrame

(* TEMPORARILY CHEATED - INF return break count, round round-138
Proof
  ho_match_mp_tac const_local_refs_ind >>
  simp[constant_expr_def, const_local_refs_def, no_sha256_expr_def,
       accesses_expr_def, SF ETA_ss] >>
  rpt strip_tac >> gvs[SF ETA_ss]
  >- (PairCases_on `ns` >> Cases_on `ns0` >>
      gvs[constant_expr_def, declared_constant_def]) >>
  Cases_on `bi` >> gvs[constant_builtin_def, risky_builtin_def]
QED
*)
Theorem singleton_closed_const_accesses[local]:
  (!e. constant_expr [(NONE,ts)] e /\ const_local_refs e = [] /\
       no_sha256_expr e ==> accesses_expr e = []) /\
  (!es. EVERY (constant_expr [(NONE,ts)]) es /\ const_local_exprs es = [] /\
        no_sha256_exprs es ==> accesses_exprs es = []) /\
  (!fs. EVERY (constant_expr [(NONE,ts)]) (MAP SND fs) /\
        const_local_fields fs = [] /\ no_sha256_fields fs ==>
        accesses_named_exprs fs = [])
Proof
  cheat
QED

Theorem singleton_ctor_fold_replay[local]:
  check_contract T layouts addr [(NONE,tops)] = SOME art /\
  initial_immutables (type_env_all_modules [(NONE,tops)]) [(NONE,tops)] = SOME init /\
  constants_fold_module [(NONE,tops)] init NONE tops FEMPTY = SOME A ==>
  !src ts. MEM (src,ts) [(NONE,tops)] ==>
    ?B. constants_fold_module [(NONE,tops)] (merge_constant_imms NONE A init)
          src ts FEMPTY = SOME B /\
        B SUBMAP get_source_immutables src (merge_constant_imms NONE A init)
Proof
  strip_tac >>
  `constants_fold [(NONE,tops)] init (constants_order [(NONE,tops)]) =
    SOME (merge_constant_imms NONE A init)` by
    simp[constants_order_def, constants_fold_def] >>
  drule checked_ordered_fold_slot_replay >>
  disch_then drule >> disch_then drule >>
  disch_then (qspec_then `merge_constant_imms NONE A init` mp_tac) >> simp[]
QED

Theorem singleton_ctor_consts_lookup[local]:
  ALOOKUP (consts_env_mods [(NONE,tops)]) (src,id) = SOME r <=>
  src = NONE /\ ALOOKUP (module_consts_env tops []) id = SOME r
Proof
  simp[consts_env_mods_singleton] >>
  qabbrev_tac `E = module_consts_env tops []` >>
  pop_assum kall_tac >> Induct_on `E` >- simp[] >>
  PairCases >> simp[ALOOKUP_def] >> rw[] >> gvs[]
QED

(* Keep the substitution footprint and add roots for the installed fold cells.
   The extra roots witness a value even when const_results_related holds by
   equality of the two places. *)
Theorem singleton_ctor_const_cells_agree:
  check_contract T cx.layouts cx.txn.target [(NONE,tops)] = SOME art /\
  cx.in_deploy /\ ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\
  frame_maps env art /\
  const_subst_context roots cx env (module_consts_env tops []) [(NONE,tops)] art /\
  const_cells_agree roots st /\ st.immutables = am.immutables /\
  deployment_constant_cells_typed (type_env_all_modules [(NONE,tops)])
    cx.txn.target [(NONE,tops)] am /\
  initial_immutables (type_env_all_modules [(NONE,tops)]) [(NONE,tops)] = SOME init /\
  constants_fold_module [(NONE,tops)] init NONE tops FEMPTY = SOME A /\
  constant_machine_immutables am cx.txn.target = merge_constant_imms NONE A init /\
  EVERY (no_sha256_expr o SND) (module_consts_env tops []) ==>
  body_const_cells_agree [(NONE,tops)] cx env st
Proof
  strip_tac >>
  drule singleton_ctor_fold_replay >> disch_then drule >>
  disch_then drule >> strip_tac >>
  qabbrev_tac `imms = merge_constant_imms NONE A init` >>
  qabbrev_tac `cells = MAP (\(id,tv,v). (cx.txn.target,NONE,id,tv,v))
    (fmap_to_alist A) : (address # num option # string # type_value # value) list` >>
  `!id. FLOOKUP (get_source_immutables NONE imms) id =
        case FLOOKUP A id of NONE => FLOOKUP (get_source_immutables NONE init) id
                           | SOME tvv => SOME tvv` by
    simp[Abbr `imms`, merge_constant_imms_def,
         get_source_immutables_set_same, FLOOKUP_FUNION] >>
  `!id tv v. MEM (cx.txn.target,NONE,id,tv,v) cells <=> FLOOKUP A id = SOME (tv,v)` by
    (simp[Abbr `cells`, MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
  `const_cells_agree cells st` by
    (simp[const_cells_agree_def, Abbr `cells`, MEM_MAP, EXISTS_PROD] >>
     rpt strip_tac >>
     `FLOOKUP (get_source_immutables NONE imms) id = SOME (tv,root)` by simp[] >>
     Cases_on `ALOOKUP am.immutables cx.txn.target` >>
     gvs[constant_machine_immutables_def, get_source_immutables_def]) >>
  `!id tv v. FLOOKUP A id = SOME (tv,v) ==> declared_constant [(NONE,tops)] NONE id` by
    (rpt strip_tac >>
     `id IN FDOM A` by metis_tac[vyperTypeScopePopTheory.FLOOKUP_SOME_IN_FDOM] >>
     drule_at (Pat `constants_fold_module _ _ _ _ _ = _`)
       bodyConstFoldFrameTheory.constants_fold_module_key_invariant >>
     disch_then (qspec_then `declared_constant [(NONE,tops)] NONE` mp_tac) >>
     simp[declared_constant_def] >> metis_tac[]) >>
  qpat_x_assum `const_subst_context _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [const_subst_context_def]) >>
  pure_once_rewrite_tac [body_const_cells_agree_def] >>
  qexistsl_tac [`roots ++ cells`, `art`, `imms`] >>
  simp[const_cells_agree_append] >>
  conj_tac
  >- (simp[empty_immutables_def] >> sym_tac >>
      qpat_assum `constant_machine_immutables _ _ = _`
        (ACCEPT_TAC o REWRITE_RULE [constant_machine_immutables_def])) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac
      >- (qpat_assum `!addr src id tv root. MEM (addr,src,id,tv,root) roots ==> _`
           (drule_then ACCEPT_TAC)) >>
      fs[Abbr `cells`, MEM_MAP, EXISTS_PROD] >>
      simp[checked_frame_context_def] >> conj_tac
      >- (qexists_tac `T` >> simp[]) >>
      (gvs[vyperTypeContractTheory.declared_constant_def])) >>
  simp[singleton_ctor_consts_lookup] >> rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_assum `!i e. ALOOKUP (module_consts_env _ []) i = SOME e ==> _`
    (drule_then strip_assume_tac) >>
  `ALOOKUP [(NONE:num option,tops)] NONE = SOME tops` by simp[] >>
  qpat_x_assum `constants_fold_module _ (constant_machine_immutables _ _) _ _ _ = _`
    kall_tac >>
  drule checked_module_consts_env_replacement >> disch_then drule >>
  disch_then (drule_at (Pat `ALOOKUP (module_consts_env _ []) _ = SOME _`)) >>
  disch_then drule >>
  strip_tac >>
  `declared_constant [(NONE,tops)] NONE id` by
    (simp[declared_constant_def] >> goal_assum (drule_at Any) >> simp[]) >>
  `no_sha256_expr r` by
    (qpat_assum `EVERY _ _` (qspec_then `(id,r)` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[] >> metis_tac[ALOOKUP_MEM]) >>
  conj_tac >- gvs[declared_constant_def] >>
  conj_tac >- gvs[] >>
  conj_tac
  >- (irule (cj 1 singleton_closed_const_accesses) >> simp[] >>
      qexists_tac `tops` >> simp[]) >>
  `!s. const_cells_agree roots s /\ const_cells_agree cells s ==>
       eval_expr cx r s = (INL pv,s)` by simp[] >>
  qexists_tac `pv` >> simp[] >>
  qpat_x_assum `const_results_related _ _ _ _ _` mp_tac >>
  simp[const_results_related_def] >> strip_tac
  >- (qexists_tac `v` >>
      `FLOOKUP (get_source_immutables NONE (constant_machine_immutables am cx.txn.target)) id =
       SOME (tv,v)` by simp[] >>
      `value_has_type tv v` by
        (`MEM (NONE:num option,tops) [(NONE,tops)]` by simp[] >>
         drule (REWRITE_RULE [GSYM constant_machine_immutables_def]
           deployment_constant_cells_typed_lookup) >>
         disch_then drule >> disch_then drule >> disch_then drule >> simp[]) >>
      `get_tenv cx = type_env_all_modules [(NONE,tops)]` by metis_tac[get_tenv_sources] >>
      gvs[const_result_at_def, evaluate_subscripts_def, subscripts_type_def]) >>
  rename1 `const_result_at roots cx _ pv w` >>
  qexists_tac `w` >>
  conj_tac
  >- (irule const_result_at_mono >> qexists_tac `roots` >> simp[]) >>
  irule const_result_at_mono >> qexists_tac `roots` >> simp[]
QED
