(* Replay linked constant substitution in the omitted argument expressions. *)
Theory bodyIntCallDefaultsReplay
Ancestors bodyFullPreds linkedExprListReplay constSubstCorrect constSubstStmts
  vyperTypeSystem vyperTypeContract vyperTypeContractContext
  vyperTypeContractStaticMaps vyperTypeConstantFold vyperTypeEvalProofs vyperTypeArgFits
  vyperLookupStorage vyperContext vyperState vyperAST list rich_list pair alist finite_map
  constSubstMods[qualified] vyperSubscriptOverlap[qualified]

Triviality checked_selected_function_body:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  frame_maps env art /\
  well_typed_expr env (Call ty (IntCall abstract (src,fn)) es drv) /\
  ALOOKUP mods src = SOME tops /\
  lookup_callable_function cx.in_deploy fn tops = SOME (mut,nr,args,dflts,ret,ss) ==>
  ?vis. check_function_body cx.layouts cx.txn.target mods art src vis mut nr args dflts ret ss
Proof
  strip_tac >>
  qpat_x_assum `well_typed_expr _ _` mp_tac >>
  simp[Once well_typed_expr_def] >> strip_tac >>
  fs[frame_maps_def] >>
  drule check_contract_artifact_fields >> strip_tac >>
  `FLOOKUP (build_contract_type_artifact cx.in_deploy mods).cta_fn_sigs
       (src,fn) = SOME sig /\
   function_live cx.layouts cx.txn.target mods
     (live_functions cx.layouts cx.txn.target mods) (src,fn)` by
     gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >> strip_tac >>
  gvs[] >>
  `check_function_body_in_mode cx.in_deploy vis` by
    (Cases_on `vis` >> gvs[check_function_body_in_mode_def, include_fn_sig_def]) >>
  drule_all check_contract_function_body_MEM >> strip_tac >>
  qexists `vis` >> first_assum ACCEPT_TAC
QED

Triviality checked_defaults_suffix:
  check_function_body layouts addr mods art src vis mut nr args dflts ret ss ==>
  well_typed_exprs (defaults_env (function_entry_env art mods src vis args)) (DROP k dflts) /\
  EVERY (\e. expr_type e <> NoneT) (DROP k dflts)
Proof
  disch_then (map_every assume_tac o CONJUNCTS o
              SIMP_RULE (srw_ss()) [check_function_body_def, LET_THM]) >> conj_tac
  >- (fs[frame_well_typed_exprs_every] >> irule EVERY_DROP >> simp[]) >>
  irule EVERY_DROP >>
  `EVERY (\ty. ty <> NoneT) (MAP SND args)` by
    (gvs[params_ok_def, EVERY_MAP, EVERY_MEM, FORALL_PROD] >>
     metis_tac[assignable_type_not_NoneT]) >>
  `EVERY (\ty. ty <> NoneT) (MAP SND (DROP (LENGTH args - LENGTH dflts) args))` by
    (simp[MAP_DROP] >> irule EVERY_DROP >> simp[]) >>
  simp[EVERY_EL] >> qx_gen_tac `i` >> strip_tac >>
  qpat_assum `LIST_REL _ (MAP expr_type dflts) _`
    (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  `i < LENGTH (DROP (LENGTH args - LENGTH dflts) args)` by fs[] >>
  CCONTR_TAC >> fs[] >>
  `SND (EL i (DROP (LENGTH args - LENGTH dflts) args)) = NoneT` by
    (qpat_assum `!j. j < LENGTH dflts ==> _` (qspec_then `i` mp_tac) >>
     fs[EL_MAP, type_widens_to_NoneT]) >>
  qpat_assum `EVERY _ (MAP SND (DROP _ args))`
    (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_EL]) >>
  fs[EL_MAP]
QED

Triviality defaults_entry_static_fields:
  (defaults_env (function_entry_env art mods src vis args)).toplevel_vtypes =
    art.cta_toplevel_vtypes /\
  (defaults_env (function_entry_env art mods src vis args)).type_defs =
    type_env_all_modules mods
Proof
  simp[defaults_env_def, function_entry_env_def, artifact_env_def,
       FOLDL_extend_local_args_static]
QED

Triviality checked_constant_entry_type:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  frame_maps env art /\
  FLOOKUP env.bare_globals (src,id) = SOME ty ==>
  FLOOKUP art.cta_bare_globals (src,id) = SOME ty /\
  FLOOKUP art.cta_toplevel_vtypes (src,id) = SOME (Type ty)
Proof
  simp[frame_maps_def] >> strip_tac >> gvs[] >>
  drule check_contract_bare_globals_consistent_checked >>
  disch_then (qspecl_then [`cx.txn`,`cx.sources`,`cx.layouts`] mp_tac) >>
  simp[] >> disch_then drule >> strip_tac >> simp[]
QED

Triviality const_result_at_stack:
  const_result_at roots (cx with stk := stk) ty pv v = const_result_at roots cx ty pv v
Proof
  simp[const_result_at_def, get_tenv_stk]
QED

Theorem body_intcall_defaults_replay_mods:
  ALOOKUP mods src = SOME tops /\
  body_const_cells_agree mods cx env st /\
  well_typed_expr env (Call ann (IntCall abstract (src,name)) es dflt) /\
  lookup_callable_function cx.in_deploy name tops = SOME (mut,nr,args,dflts,ret,ss) ==>
  !gs. eval_exprs (cx with stk updated_by CONS (src,name))
          (DROP k (constSubstMods$subst_consts_exprs_mods (constSubstMods$consts_env_mods mods) dflts))
          (st with gas_obs := gs) =
       eval_exprs (cx with stk updated_by CONS (src,name)) (DROP k dflts)
          (st with gas_obs := gs)
Proof
  strip_tac >> gen_tac >>
  qpat_x_assum `body_const_cells_agree _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [body_const_cells_agree_def]) >>
  drule_all checked_selected_function_body >> strip_tac >>
  `ALL_DISTINCT (MAP FST mods)` by
    (drule check_contract_artifact_fields >> simp[contract_namespaces_ok_def]) >>
  simp[linked_subst_exprs_drop] >>
  `cx with stk updated_by CONS (src,name) = cx with stk := (src,name)::cx.stk` by
    simp[evaluation_context_component_equality] >> pop_assum SUBST1_TAC >>
  drule_then (qspec_then `k` strip_assume_tac) checked_defaults_suffix >>
  `EVERY (\e. ~is_inf_bytestring_type (expr_type e)) (DROP k dflts)` by
    (irule EVERY_DROP >>
     qpat_assum `check_function_body _ _ _ _ _ _ _ _ _ _ _ _`
       (map_every assume_tac o CONJUNCTS o
        SIMP_RULE (srw_ss()) [check_function_body_def,LET_THM]) >>
     `EVERY (assignable_type (type_env_all_modules mods)) (MAP SND args)` by
       (gvs[params_ok_def, EVERY_MAP, EVERY_MEM, FORALL_PROD] >> metis_tac[]) >>
     `EVERY (assignable_type (type_env_all_modules mods))
       (MAP SND (DROP (LENGTH args - LENGTH dflts) args))` by
       (simp[MAP_DROP] >> irule EVERY_DROP >> simp[]) >>
     qpat_assum `LIST_REL _ (MAP expr_type dflts) _`
       (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     simp[EVERY_EL] >> qx_gen_tac `i` >> strip_tac >>
     qpat_assum `!j. j < LENGTH (MAP expr_type dflts) ==> _` (qspec_then `i` mp_tac) >>
     qpat_assum `EVERY _ (MAP SND (DROP _ args))`
       (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     fs[EL_MAP,type_widens_to_def] >>
     Cases_on `expr_type (EL i dflts)` >> simp[] >>
     rename1 `BaseT bt` >> Cases_on `bt` >> simp[] >>
     Cases_on `SND (EL i (DROP (LENGTH args - LENGTH dflts) args))` >>
     simp[assignable_type_def,arg_type_fits_def] >>
     rename1 `arg_type_fits _ (BaseT dest)` >> Cases_on `dest` >> simp[arg_type_fits_def]) >>
  `EVERY (\e. expr_type e <> NoneT /\ ~is_inf_bytestring_type (expr_type e))
     (DROP k dflts)` by fs[EVERY_CONJ] >>
  irule const_subst_eval_exprs_mods >> simp[] >>
  qexistsl_tac [`art`,`defaults_env (function_entry_env art mods src vis args)`,
                `cx.in_deploy`,`roots`] >>
  simp[defaults_entry_static_fields, get_tenv_stk] >>
  rpt conj_tac
  >- (rpt strip_tac >> irule checked_frame_context_transport >> simp[] >>
      metis_tac[])
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
      drule_all checked_constant_entry_type >> strip_tac >>
      simp[function_entry_constant_maps] >>
      qexistsl_tac [`pv`,`v`] >> simp[const_result_at_stack] >>
      drule_then (fn th => simp[th, lookup_global_stk]) constant_expr_eval_stk)
  >- (drule get_tenv_sources >> simp[])
  >- fs[const_cells_agree_def]
QED
