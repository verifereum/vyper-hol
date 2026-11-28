(* Source facts for replaying a marked create operand. *)
Theory bodyCreateOperandSource
Ancestors
  bodySimStmtFacts exprBodyPreProps exprSimSource exprSimDefs gasContext
  vyperTypeEvalSoundness vyperExprNoControl vyperStorageTrace vyperTypeExprResult
  vyperStorageFootprint exprSimHypsDefs vyperState vyperTypeExprSoundness
  vyperTypeInvariants
  bodyFullPreds constSubstCorrect vyperConstantFoldReplay vyperTypeContract
  vyperTypeInitialState vyperAST vyperCallOutcomeFrame finite_map alist

Theorem create_operand_admissible_mods:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  strip_tac >> rw[gas_admissible_def] >>
  Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `INR exc` >>
  `no_type_error_result (INR exc : value + exception)` by
    (drule_at (Pat `bind _ _ _ = _`)
       (CONV_RULE (DEPTH_CONV ETA_CONV) eval_expr_read_type_sound) >>
     disch_then (qspec_then `env` mp_tac) >>
     fs[expr_body_pre_mods_def, expr_sim_inv_mods_def]) >>
  `no_control_exc exc` by
    (qpat_assum `bind _ _ _ = _` mp_tac >>
     simp[NoAsms, bind_def, AllCaseEqs()] >> strip_tac >>
     metis_tac[cj 1 eval_expr_no_control, read_result_no_control]) >>
  Cases_on `exc` >> gvs[expr_res_ok_def, no_control_exc_def, no_type_error_result_def] >>
  rename1 `Error err` >> Cases_on `err` >> gvs[]
QED

Theorem create_operand_typed_endpoint:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
    (INL v,ee with gas_obs := tail) ==>
  expr_sim_inv_mods mods cenv cx env ee /\ expr_result_typed env e (Value v)
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    (fs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all (CONV_RULE (DEPTH_CONV ETA_CONV) expr_body_pre_eval_mods) >>
  simp[expr_sim_inv_mods_def, expr_result_typed_def,
       expr_runtime_typed_def, value_runtime_typed_def, value_result_typed_def] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Every entry installed in a module's constant map comes from a
   declaration of that module, or was carried in the fold's accumulator. *)
Theorem operand_constant_fold_domain[local]:
  !mods imms src ts acc out.
    constants_fold_module mods imms src ts acc = SOME out ==>
    FDOM out SUBSET (FDOM acc UNION
      {id | ?vis e ty slot. MEM (VariableDecl vis (Constant e) id ty slot) ts})
Proof
  ho_match_mp_tac constants_fold_module_ind >>
  rw[constants_fold_module_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
  gvs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem create_operand_decl_const[local]:
  check_contract mode cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALL_DISTINCT (MAP FST mods) /\ MEM (src,ts) mods ==>
  !vis e id ty slot.
    MEM (VariableDecl vis (Constant e) id ty slot) ts ==>
    constant_expr mods e
Proof
  strip_tac >> rpt strip_tac >>
  `ALOOKUP mods src = SOME ts` by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  drule_all checked_const_decl_typed >> simp[]
QED

Theorem create_operand_fold_frame[local]:
  ALL_DISTINCT (MAP FST mods) /\ MEM (src,ts) mods /\
  (!vis e id ty slot.
    MEM (VariableDecl vis (Constant e) id ty slot) ts ==>
    constant_expr mods e) /\
  constants_fold_module mods ref src ts FEMPTY = SOME A /\
  A SUBMAP get_source_immutables src ref /\
  (!s id. declared_constant mods s id ==>
    FLOOKUP (get_source_immutables s dst) id = FLOOKUP (get_source_immutables s ref) id) ==>
  constants_fold_module mods dst src ts FEMPTY = SOME A /\
  A SUBMAP get_source_immutables src dst
Proof
  strip_tac >> conj_tac
  >- (irule constants_fold_module_replay_present >> conj_tac
      >- first_assum ACCEPT_TAC
      >- (qexists_tac `ref` >> conj_tac
          >- (rpt strip_tac >> metis_tac[])
          >> first_assum ACCEPT_TAC)) >>
  rw[SUBMAP_FLOOKUP_EQN] >>
  drule operand_constant_fold_domain >> simp[pred_setTheory.SUBSET_DEF] >>
  strip_tac >>
  `x IN FDOM A` by metis_tac[flookup_thm] >>
  qpat_x_assum `!x'. x' IN FDOM A ==> _` (drule_at Any) >> strip_tac >>
  `declared_constant mods src x` by metis_tac[declared_constant_def] >>
  drule_all FLOOKUP_SUBMAP >> metis_tac[]
QED

Theorem create_operand_checked_context[local]:
  check_contract mode cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  frame_maps env art /\
  declared_constant mods src id ==>
  checked_frame_context cx mods art src id env
Proof
  strip_tac >> rw[checked_frame_context_def] >> metis_tac[]
QED

Theorem create_operand_constant_cells:
  ALL_DISTINCT (MAP FST mods) /\
  body_const_cells_agree mods cx env es /\ well_typed_expr env e /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
    (INL v,ee with gas_obs := tail) ==>
  body_const_cells_agree mods cx env ee
Proof
  strip_tac >>
  drule (CONV_RULE (DEPTH_CONV ETA_CONV) eval_expr_read_INL) >>
  strip_tac >> drule read_result_state >> strip_tac >> gvs[] >>
  `body_const_cells_agree mods cx env (es with gas_obs := gs)` by simp[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [body_const_cells_agree_def]) >>
  `body_const_cells_agree mods cx env (ee with gas_obs := tail)` suffices_by simp[] >>
  pure_once_rewrite_tac [body_const_cells_agree_def] >>
  qexistsl_tac [`roots`, `art`] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> res_tac >> qexists_tac `A` >>
      irule create_operand_fold_frame >> rpt (goal_assum (drule_at Any)) >> simp[] >>
      rpt strip_tac
      >- (drule_all create_operand_decl_const >> strip_tac >> first_assum ACCEPT_TAC)
      >- (qexists_tac `imms` >> conj_tac
          >- (rpt strip_tac >>
              `checked_frame_context cx mods art s id env` by
                (irule create_operand_checked_context >>
                 rpt (goal_assum (drule_at Any)) >> simp[]) >>
              drule_all (REWRITE_RULE [state_rel_frame_result]
                checked_eval_expr_protected_cell_frame) >>
              strip_tac >>
              qpat_x_assum `!addr. protected_cell_frame addr s id _ _`
                (qspec_then `cx.txn.target` mp_tac) >>
              Cases_on `ALOOKUP ee.immutables cx.txn.target` >>
              Cases_on `ALOOKUP es.immutables cx.txn.target` >>
              simp[protected_cell_frame_def, empty_immutables_def,
                   get_source_immutables_def])
          >- (conj_tac
              >- first_assum ACCEPT_TAC
              >- first_assum ACCEPT_TAC))) >>
  (metis_tac[checked_eval_expr_const_cells_agree])
QED
