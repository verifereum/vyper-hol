(* Linked constant-cell agreement at a typed expression/read cut. *)
Theory bodySliceConstantFrame
Ancestors
  bodyFullPreds constSubstCorrect vyperConstantFoldReplay
  vyperTypeContract vyperState vyperStatePreservation vyperInterpreter
  vyperCallOutcomeFrame alist list pred_set finite_map

Theorem checked_constant_initializer_member[local]:
  check_contract mode layouts addr mods = SOME art /\
  MEM (src,tops) mods /\ MEM (VariableDecl vis (Constant e) id ty slot) tops ==>
  constant_expr mods e
Proof
  strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x mods ==> check_module _ _ _ _ _ _ x` drule >>
  simp[check_module_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x tops ==> check_toplevel_decl _ _ _ x` drule >>
  simp[check_toplevel_decl_def]
QED

Theorem folded_constant_keys[local]:
  !mods imms src ts acc out.
    constants_fold_module mods imms src ts acc = SOME out /\
    (!vis e id ty slot. MEM (VariableDecl vis (Constant e) id ty slot) ts ==>
      declared_constant mods src id) /\
    (!id. id IN FDOM acc ==> declared_constant mods src id) ==>
    !id. id IN FDOM out ==> declared_constant mods src id
Proof
  ho_match_mp_tac constants_fold_module_ind >>
  rw[constants_fold_module_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
  qpat_x_assum `?tv. _ /\ _` strip_assume_tac >>
  qpat_x_assum `!tv v. _ ==> !out. _`
    (qspecl_then [`tv`,`v`] mp_tac) >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  (impl_tac >- metis_tac[]) >> simp[]
QED

Theorem linked_fold_submap_frame[local]:
  check_contract mode layouts addr mods = SOME art /\
  MEM (src,tops) mods /\
  constants_fold_module mods before src tops FEMPTY = SOME A /\
  A SUBMAP get_source_immutables src before /\
  (!s id. declared_constant mods s id ==>
     FLOOKUP (get_source_immutables s after) id =
     FLOOKUP (get_source_immutables s before) id) ==>
  constants_fold_module mods after src tops FEMPTY = SOME A /\
  A SUBMAP get_source_immutables src after
Proof
  strip_tac >> conj_tac
  >- (irule constants_fold_module_replay_present >> conj_tac
      >- (rpt strip_tac >> metis_tac[checked_constant_initializer_member]) >>
      qexists `before` >> simp[]) >>
  `!id. id IN FDOM A ==> declared_constant mods src id` by
    (drule folded_constant_keys >> simp[] >>
     `!vis e id ty slot. MEM (VariableDecl vis (Constant e) id ty slot) tops ==>
        declared_constant mods src id` by (simp[declared_constant_def] >> metis_tac[]) >>
     metis_tac[]) >>
  fs[SUBMAP_FLOOKUP_EQN] >> rpt strip_tac >>
  `x IN FDOM A` by metis_tac[FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >> metis_tac[]
QED

Theorem protected_cells_lookup_frame[local]:
  protected_cell_frame addr src id st st' ==>
  FLOOKUP (get_source_immutables src
    (case ALOOKUP st'.immutables addr of NONE => empty_immutables | SOME m => m)) id =
  FLOOKUP (get_source_immutables src
    (case ALOOKUP st.immutables addr of NONE => empty_immutables | SOME m => m)) id
Proof
  Cases_on `ALOOKUP st.immutables addr` >> Cases_on `ALOOKUP st'.immutables addr` >>
  simp[protected_cell_frame_def, empty_immutables_def, get_source_immutables_def]
QED

Theorem slice_const_cells_agree_typed_expr_read:
  body_const_cells_agree mods cx env st /\ well_typed_expr env e /\
  bind (eval_expr cx e) (read_result cx) st = (INL v,st') ==>
  body_const_cells_agree mods cx env st'
Proof
  strip_tac >>
  drule bind_split >> simp[] >> strip_tac >>
  drule read_result_state >> strip_tac >> gvs[] >>
  qpat_x_assum `body_const_cells_agree _ _ _ _` mp_tac >>
  rewrite_tac[body_const_cells_agree_def] >> strip_tac >>
  `!addr src id. checked_frame_context cx mods art src id env ==>
       protected_cell_frame addr src id st st'` by
    (gen_tac >> gen_tac >> gen_tac >> strip_tac >>
     drule_all checked_eval_expr_protected_cell_frame >>
     simp[state_rel_frame_result] >> metis_tac[]) >>
  `const_cells_agree roots st'` by
    (irule protected_cell_frame_cells_agree >> qexists `st` >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `imms' = case ALOOKUP st'.immutables cx.txn.target of
                         NONE => empty_immutables | SOME cells => cells` >>
  `!src tops. MEM (src,tops) mods ==> ?A.
     constants_fold_module mods imms' src tops FEMPTY = SOME A /\
     A SUBMAP get_source_immutables src imms'` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!src tops. MEM (src,tops) mods ==> ?A. _`
        (drule_then strip_assume_tac) >> qexists `A` >>
     irule (INST_TYPE [alpha |-> ``:160 word``] linked_fold_submap_frame) >>
     conj_tac
     >- (qexistsl [`cx.txn.target`,`art`,`cx.layouts`,`cx.in_deploy`] >> simp[]) >>
     simp[] >> qexists `imms` >> simp[] >> rpt strip_tac >>
     qpat_assum `imms = _` (fn th => simp[Abbr `imms'`, th]) >>
     irule protected_cells_lookup_frame >>
     first_x_assum irule >> simp[checked_frame_context_def] >> metis_tac[]) >>
  qexistsl [`roots`,`art`,`imms'`] >>
  simp[Abbr `imms'`, NoAsms] >> metis_tac[]
QED
