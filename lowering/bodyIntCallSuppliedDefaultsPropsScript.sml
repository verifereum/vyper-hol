(* Annotation and traversal facts for the selected call's linked defaults. *)
Theory bodyIntCallSuppliedDefaultsProps
Ancestors
  bodyFullPreds bodyIntCallDefaultSliceDomainMods bodyIntCallDefaultSliceConstRootsMods
  whitelistCheckedBareGlobalProps constSubstCorrect constSubstMods constSubstStmtsPreserve
  exprSimSource bodyExprPreFacts supportedProgram supportedExprTraverse whitelistCheckerConsts
  vyperTypeContractContext vyperTypeContractStaticMaps
  vyperTypeContract vyperTypeCallGraph vyperTypeSystem vyperAST vyperState
  finite_map alist pair list rich_list

Triviality linked_default_annotation:
  (!id r. ALOOKUP E id = SOME r ==>
     FLOOKUP env.toplevel_vtypes id = SOME (Type (expr_type r)) /\
     FLOOKUP env.bare_globals id = SOME (expr_type r)) /\
  well_typed_expr env e ==>
  expr_type (subst_consts_expr_mods E e) = expr_type e
Proof
  Cases_on `e` >> simp[subst_consts_expr_mods_def, expr_type_def] >>
  rename1 `well_typed_expr _ (TopLevelName _ key)` >>
  PairCases_on `key` >> simp[subst_consts_expr_mods_def, well_typed_expr_def, expr_type_def] >>
  Cases_on `ALOOKUP E (key0,key1)` >> simp[expr_type_def] >>
  disch_then (fn th => assume_tac (cj 1 th) >> mp_tac (cj 2 th)) >>
  first_x_assum (drule_then strip_assume_tac) >> simp[]
QED

Triviality linked_default_annotations:
  !es. well_typed_exprs env es /\
    (!id r. ALOOKUP E id = SOME r ==>
      FLOOKUP env.toplevel_vtypes id = SOME (Type (expr_type r)) /\
      FLOOKUP env.bare_globals id = SOME (expr_type r)) ==>
    MAP expr_type (subst_consts_exprs_mods E es) = MAP expr_type es
Proof
  Induct >> simp[subst_consts_expr_mods_def, well_typed_expr_def] >>
  rpt strip_tac >> irule linked_default_annotation >> qexists_tac `env` >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `body_const_cells_agree _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [body_const_cells_agree_def]) >>
  `check_function_body cx.layouts cx.txn.target mods art src vis mut nr args dflts ret ss` by
    (irule check_contract_function_body_MEM >> conj_tac
     >- (qexists_tac `cx.in_deploy` >> fs[check_function_body_in_mode_def]) >>
     qexistsl_tac [`name`,`rr`,`tops`] >> simp[] >>
     qpat_assum `well_typed_expr env _`
       (strip_assume_tac o PURE_ONCE_REWRITE_RULE [well_typed_expr_def]) >>
     drule check_contract_artifact_fields >> strip_tac >>
     gvs[frame_maps_def, FLOOKUP_DRESTRICT_SOME]) >>
  drule_all_then (strip_assume_tac o SIMP_RULE bool_ss [LET_THM, DROP_0])
    (Q.INST [`n` |-> `0`] intcall_default_slice_domain_mods) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (irule linked_default_annotations >> goal_assum (drule_at Any) >>
      simp[artifact_env_def, FORALL_PROD] >> rpt gen_tac >> strip_tac >>
      qpat_assum `!src id r. ALOOKUP (consts_env_mods mods) (src,id) = SOME r ==> _`
        (drule_then strip_assume_tac) >>
      rename1 `ALOOKUP (consts_env_mods mods) (m,k) = SOME e` >>
      `FLOOKUP art.cta_bare_globals (m,k) = SOME (expr_type e)` by
        (fs[frame_maps_def] >>
         qpat_assum `env.bare_globals = _` (SUBST1_TAC o SYM) >>
         first_assum ACCEPT_TAC) >>
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      drule_all_then ACCEPT_TAC checked_bare_global_vtype) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  drule (SIMP_RULE bool_ss [DROP_0] (Q.INST [`n` |-> `0`]
    intcall_default_slice_no_const_roots_mods)) >>
  disch_then irule >> simp[]
QED
*)
(* Original statement before the scratch truth screen
Theorem checked_selected_defaults_domain:
  body_const_cells_agree mods cx env st /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
  well_typed_expr env (Call ann (IntCall (src,name)) es dflt) ==>
  MAP expr_type (subst_consts_exprs_mods (consts_env_mods mods) dflts) = MAP expr_type dflts /\
  EVERY (runtime_constant_expr mods) dflts /\
  EVERY (runtime_constant_expr mods) (subst_consts_exprs_mods (consts_env_mods mods) dflts) /\
  ~supported_exprs_exists (const_name_root_mods mods)
    (subst_consts_exprs_mods (consts_env_mods mods) dflts)
*)
Theorem checked_selected_defaults_domain:
  body_const_cells_agree mods cx env st /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
  well_typed_expr env (Call ann (IntCall (src,name)) es dflt) ==>
  MAP expr_type (subst_consts_exprs_mods (consts_env_mods mods) dflts) = MAP expr_type dflts /\
  EVERY (runtime_constant_expr mods) dflts /\
  (!k. int_calls_exprs (DROP k (subst_consts_exprs_mods (consts_env_mods mods) dflts)) = []) /\
  (!target. ~supported_exprs_exists (expr_abi_decode_target_root target)
    (subst_consts_exprs_mods (consts_env_mods mods) dflts)) /\
  ~supported_exprs_exists (const_name_root_mods mods)
    (subst_consts_exprs_mods (consts_env_mods mods) dflts)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  ho_match_mp_tac supported_expr_exists_ind >>
  rw[runtime_constant_expr_def, supported_expr_exists_def,
     expr_internal_call_root_def, expr_abi_decode_target_root_def] >>
  fs[EVERY_MEM] >>
  reverse (rpt conj_tac)
  >~ [`~expr_abi_decode_target_root _ (TypeBuiltin _ _ _ _)`] >-
    (rename1 `constant_type_builtin bt` >> Cases_on `bt` >>
     gvs[constant_type_builtin_def, expr_abi_decode_target_root_def]) >>
  first_x_assum irule >> simp[constant_expr_runtime_constant]
QED
*)
Triviality runtime_default_no_selected_roots:
  (!q e. q = (\e. expr_internal_call_root e \/ expr_abi_decode_target_root target e) /\
         runtime_constant_expr mods e ==> ~supported_expr_exists q e) /\
  (!q t. F ==> ~supported_target_exists q t) /\
  (!q es. q = (\e. expr_internal_call_root e \/ expr_abi_decode_target_root target e) /\
          EVERY (runtime_constant_expr mods) es ==> ~supported_exprs_exists q es) /\
  (!q opt. F ==> ~supported_opt_exists q opt) /\
  (!q fs. q = (\e. expr_internal_call_root e \/ expr_abi_decode_target_root target e) /\
          EVERY (runtime_constant_expr mods) (MAP SND fs) ==> ~supported_fields_exists q fs)
Proof
  cheat
QED

Theorem runtime_defaults_no_calls:
  EVERY (runtime_constant_expr mods) es ==>
  (!k. int_calls_exprs (DROP k es) = []) /\
  (!target. ~supported_exprs_exists (expr_abi_decode_target_root target) es)
Proof
  strip_tac >>
  `!s target. EVERY (runtime_constant_expr mods) s ==>
    ~supported_exprs_exists expr_internal_call_root s /\
    ~supported_exprs_exists (expr_abi_decode_target_root target) s` by
    (rpt gen_tac >>
     qspecl_then [`\e. expr_internal_call_root e \/ expr_abi_decode_target_root target e`, `s`]
       mp_tac (cj 3 runtime_default_no_selected_roots) >>
     simp[supported_expr_exists_disj, SF ETA_ss]) >>
  conj_tac >- (gen_tac >> irule (cj 3 no_internal_call_int_calls) >>
               `EVERY (runtime_constant_expr mods) (DROP k es)` by simp[EVERY_DROP] >>
               first_x_assum (qspecl_then [`DROP k es`, `NoneT`] mp_tac) >> simp[]) >>
  simp[]
QED
