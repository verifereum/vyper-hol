(* Preservation of checked module constant folds under protected-cell frames. *)
Theory bodyConstFoldFrame
Ancestors
  constSubstCorrect vyperConstantFoldReplay vyperTypeContractStaticMaps
  vyperTypeContract vyperTypeContractContext vyperState vyperAST alist finite_map pred_set list option

Theorem constants_fold_module_key_invariant:
  !mods imms src tops acc out (P : string -> bool).
    constants_fold_module mods imms src tops acc = SOME out /\
    (!id. id IN FDOM acc ==> P id) /\
    (!vis e gb id ty slot. MEM (VariableDecl vis (Constant e gb) id ty slot) tops ==>
       P id) ==>
    !id. id IN FDOM out ==> P id
Proof
  ho_match_mp_tac constants_fold_module_ind >>
  rw[constants_fold_module_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >>
  metis_tac[]
QED

Theorem protected_cell_frame_present_lookup:
  protected_cell_frame addr src id st st' /\
  IS_SOME (FLOOKUP (get_source_immutables src
    (case ALOOKUP st.immutables addr of
       NONE => empty_immutables | SOME cells => cells)) id) ==>
  FLOOKUP (get_source_immutables src
    (case ALOOKUP st'.immutables addr of
       NONE => empty_immutables | SOME cells => cells)) id =
  FLOOKUP (get_source_immutables src
    (case ALOOKUP st.immutables addr of
       NONE => empty_immutables | SOME cells => cells)) id
Proof
  Cases_on `ALOOKUP st.immutables addr` >>
  Cases_on `ALOOKUP st'.immutables addr` >>
  simp[protected_cell_frame_def, empty_immutables_def, get_source_immutables_def]
QED

Theorem protected_cell_frame_account_lookup:
  protected_cell_frame addr src id st st' ==>
  FLOOKUP (get_source_immutables src
    (case ALOOKUP st'.immutables addr of NONE => empty_immutables | SOME m => m)) id =
  FLOOKUP (get_source_immutables src
    (case ALOOKUP st.immutables addr of NONE => empty_immutables | SOME m => m)) id
Proof
  Cases_on `ALOOKUP st.immutables addr` >>
  Cases_on `ALOOKUP st'.immutables addr` >>
  simp[protected_cell_frame_def, empty_immutables_def, get_source_immutables_def]
QED

Theorem checked_constant_folds_protected:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  imms = (case ALOOKUP st.immutables cx.txn.target of
            NONE => empty_immutables | SOME cells => cells) /\
  imms' = (case ALOOKUP st'.immutables cx.txn.target of
             NONE => empty_immutables | SOME cells => cells) /\
  (!src id. declared_constant mods src id ==>
     protected_cell_frame cx.txn.target src id st st') /\
  MEM (src,tops) mods /\
  constants_fold_module mods imms src tops FEMPTY = SOME A /\
  A SUBMAP get_source_immutables src imms ==>
  constants_fold_module mods imms' src tops FEMPTY = SOME A /\
  A SUBMAP get_source_immutables src imms'
Proof
  strip_tac >>
  `!sid id. declared_constant mods sid id /\
      IS_SOME (FLOOKUP (get_source_immutables sid imms) id) ==>
      FLOOKUP (get_source_immutables sid imms') id =
      FLOOKUP (get_source_immutables sid imms) id` by
    (rpt strip_tac >> gvs[] >> irule protected_cell_frame_present_lookup >> simp[]) >>
  conj_tac
  >- (irule constants_fold_module_replay_present >>
      (reverse conj_tac >- (qexists `imms` >> simp[])) >>
      `contract_namespaces_ok F mods` by metis_tac[check_contract_runtime_namespaces] >>
      `ALL_DISTINCT (MAP FST mods)` by fs[contract_namespaces_ok_def] >>
      `ALOOKUP mods src = SOME tops` by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
      rpt strip_tac >>
      drule_all checked_const_decl_typed >> simp[]) >>
  `!id. id IN FDOM A ==> declared_constant mods src id` by
    (drule constants_fold_module_key_invariant >>
     disch_then (qspec_then `declared_constant mods src` mp_tac) >>
     simp[declared_constant_def] >> metis_tac[]) >>
  simp[SUBMAP_FLOOKUP_EQN] >> rpt strip_tac >>
  `x IN FDOM A` by metis_tac[flookup_thm] >>
  metis_tac[FLOOKUP_SUBMAP, IS_SOME_EXISTS]
QED

Theorem checked_constant_folds_declared_frame:
  check_contract mode layouts addr mods = SOME art /\
  (!src id. declared_constant mods src id ==> protected_cell_frame addr src id st st') /\
  old = (case ALOOKUP st.immutables addr of NONE => empty_immutables | SOME m => m) /\
  (!src tops. MEM (src,tops) mods ==>
    ?A. constants_fold_module mods old src tops FEMPTY = SOME A /\
        A SUBMAP get_source_immutables src old) ==>
  !src tops. MEM (src,tops) mods ==>
    ?A. constants_fold_module mods
          (case ALOOKUP st'.immutables addr of NONE => empty_immutables | SOME m => m)
          src tops FEMPTY = SOME A /\
        A SUBMAP get_source_immutables src
          (case ALOOKUP st'.immutables addr of NONE => empty_immutables | SOME m => m)
Proof
  strip_tac >>
  qabbrev_tac `new = case ALOOKUP st'.immutables addr of NONE => empty_immutables | SOME m => m` >>
  `!src id. declared_constant mods src id ==>
     FLOOKUP (get_source_immutables src new) id =
     FLOOKUP (get_source_immutables src old) id` by
    metis_tac[protected_cell_frame_account_lookup] >>
  `ALL_DISTINCT (MAP FST mods)` by
    (drule check_contract_runtime_namespaces >> simp[contract_namespaces_ok_def]) >>
  rpt gen_tac >> strip_tac >>
  `ALOOKUP mods src = SOME tops` by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  qpat_assum `!src tops. MEM (src,tops) mods ==> _`
    (drule_then strip_assume_tac) >>
  qexists `A` >> conj_tac
  >- (irule constants_fold_module_replay_present >>
      conj_tac
      >- (rpt strip_tac >> drule_all check_contract_toplevel_decl_MEM_checked >>
          simp[check_toplevel_decl_def]) >>
      qexists `old` >> simp[]) >>
  `!id. id IN FDOM A ==> declared_constant mods src id` by
    (ho_match_mp_tac constants_fold_module_key_invariant >>
     qexistsl [`mods`,`old`,`src`,`tops`,`FEMPTY`] >>
     simp[] >> metis_tac[declared_constant_def]) >>
  simp[SUBMAP_FLOOKUP_EQN] >> rpt strip_tac >>
  `x IN FDOM A` by metis_tac[flookup_thm] >>
  metis_tac[SUBMAP_FLOOKUP_EQN]
QED

Triviality fold_submap_transport:
  !mods ref src ts acc env dst.
    constants_fold_module mods ref src ts acc = SOME env /\
    env SUBMAP get_source_immutables src ref /\
    (!id. id IN FDOM acc ==> declared_constant mods src id) /\
    (!vis e gb id ty slot. MEM (VariableDecl vis (Constant e gb) id ty slot) ts ==>
      declared_constant mods src id) /\
    (!id. declared_constant mods src id ==>
      FLOOKUP (get_source_immutables src dst) id =
      FLOOKUP (get_source_immutables src ref) id) ==>
    env SUBMAP get_source_immutables src dst
Proof
  ho_match_mp_tac constants_fold_module_ind >>
  rw[constants_fold_module_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [AllCaseEqs()]) >> gvs[]
  >- (simp[SUBMAP_FLOOKUP_EQN] >> rpt strip_tac >>
      metis_tac[SUBMAP_FLOOKUP_EQN, flookup_thm]) >>
  metis_tac[]
QED

Theorem checked_constant_fold_cells_frame:
  check_contract mode layouts addr mods = SOME art /\
  MEM (src,tops) mods /\
  constants_fold_module mods imms src tops FEMPTY = SOME cells /\
  cells SUBMAP get_source_immutables src imms /\
  (!s id. declared_constant mods s id /\
          IS_SOME (FLOOKUP (get_source_immutables s imms) id) ==>
    FLOOKUP (get_source_immutables s dst) id =
    FLOOKUP (get_source_immutables s imms) id) ==>
  constants_fold_module mods dst src tops FEMPTY = SOME cells /\
  cells SUBMAP get_source_immutables src dst
Proof
  strip_tac >> conj_tac
  >- (irule constants_fold_module_replay_present >>
      `ALOOKUP mods src = SOME tops` by
        (drule check_contract_namespaces_ok >>
         simp[contract_namespaces_ok_def] >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM]) >>
      conj_tac >- (rpt strip_tac >> metis_tac[checked_const_decl_typed]) >>
      qexists `imms` >> simp[]) >>
  `!id. id IN FDOM cells ==> declared_constant mods src id` by
    (drule constants_fold_module_key_invariant >>
     disch_then (qspec_then `declared_constant mods src` mp_tac) >>
     simp[] >> metis_tac[declared_constant_def]) >>
  fs[SUBMAP_FLOOKUP_EQN] >> rpt strip_tac >>
  `declared_constant mods src x` by metis_tac[flookup_thm] >>
  metis_tac[optionTheory.IS_SOME_DEF]
QED

Theorem checked_constant_folds_frame:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  frame_maps env art /\
  (!s id. checked_frame_context cx mods art s id env ==>
    protected_cell_frame cx.txn.target s id st st') /\
  (!src tops. MEM (src,tops) mods ==>
    ?A. constants_fold_module mods
          (case ALOOKUP st.immutables cx.txn.target of
             NONE => empty_immutables | SOME m => m) src tops FEMPTY = SOME A /\
        A SUBMAP get_source_immutables src
          (case ALOOKUP st.immutables cx.txn.target of
             NONE => empty_immutables | SOME m => m)) ==>
  !src tops. MEM (src,tops) mods ==>
    ?A. constants_fold_module mods
          (case ALOOKUP st'.immutables cx.txn.target of
             NONE => empty_immutables | SOME m => m) src tops FEMPTY = SOME A /\
        A SUBMAP get_source_immutables src
          (case ALOOKUP st'.immutables cx.txn.target of
             NONE => empty_immutables | SOME m => m)
Proof
  strip_tac >>
  qabbrev_tac `ref = case ALOOKUP st.immutables cx.txn.target of
                     NONE => empty_immutables | SOME m => m` >>
  qabbrev_tac `dst = case ALOOKUP st'.immutables cx.txn.target of
                     NONE => empty_immutables | SOME m => m` >>
  `!s id. declared_constant mods s id ==>
          FLOOKUP (get_source_immutables s dst) id =
          FLOOKUP (get_source_immutables s ref) id` by
    (rpt strip_tac >> simp[Abbr `dst`, Abbr `ref`] >>
     irule protected_cell_frame_account_lookup >>
     first_x_assum irule >> simp[checked_frame_context_def] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `!src tops. MEM (src,tops) mods ==> _` drule >>
  disch_then (qx_choose_then `A` strip_assume_tac) >>
  qexists `A` >>
  conj_tac
  >- (irule constants_fold_module_replay_present >>
      conj_tac
      >- (`ALOOKUP mods src = SOME tops` by
            (drule check_contract_runtime_namespaces >>
             simp[contract_namespaces_ok_def] >>
             metis_tac[ALOOKUP_ALL_DISTINCT_MEM]) >>
          rpt strip_tac >> drule check_contract_toplevel_decl_MEM_checked >>
          disch_then drule >> disch_then drule >> simp[check_toplevel_decl_def]) >>
      metis_tac[]) >>
  irule fold_submap_transport >>
  qexistsl [`FEMPTY`,`mods`,`ref`,`tops`] >> simp[] >>
  simp[declared_constant_def] >> metis_tac[]
QED
