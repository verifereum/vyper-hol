Theory bodyFullRawCallSourceAction
Ancestors
  exprSimRawCall bodySimStmtFacts exprSimHypsDefs exprBodyPreProps bodyRawRequestInputsMods
  exprSimPrecompiles exprSimHash exprLoweringProps loweringPosts
  exprSimSource exprSimWordArgs bodyAppendLocalSource
  supportedExprTraverse vyperTypeSystem vyperTypeCallGraph vyperTypeInvariants
  allocLimits vyperValue vyperInterpreter vyperState valueEncodingDefs
  venomExecSemantics venomMemProps venomState words list
  vyperTypeExprSoundness vyperTyping compileEnv valueEncoding
Libs
  monadsyntax

(* The static call checks descend to every operand, including at a later
   source state reached after earlier operands have run. *)

Theorem raw_call_action_address[local]:
  value_has_type (BaseTV AddressT) av /\ expr_val_rel cx (BaseT AddressT) av addr t ==>
  ?target. dest_AddressV av = SOME target /\ eval_operand addr t = SOME (w2w target)
Proof
  Cases_on `av` >>
  simp[value_has_type_def,expr_val_rel_def,is_word_type_def,
       vyperValueTheory.evaluate_type_def,typed_val_to_w256_def,dest_AddressV_def] >>
  strip_tac >>
  qspec_then `l` mp_tac
    (venomMemPropsTheory.w2w_word_of_bytes_be_pad_left
      |> INST_TYPE [alpha |-> ``:160``, beta |-> ``:256``]) >>
  simp[dividesTheory.compute_divides,fcpLib.INDEX_CONV ``dimindex(:160)``,EQ_SYM_EQ]
QED

Theorem raw_call_action_typed_words[local]:
  typed_args_post H ctx func cenv cx es sa s0 ee args xs vs s /\
  EVERY (\e. expr_type e = BaseT (UintT 256)) args ==>
  LIST_REL (\x v. eval_operand x s = SOME
    (typed_val_to_w256 (BaseTV (UintT 256)) v)) xs vs
Proof
  simp[typed_args_post_def, EVERY_EL, LIST_REL_EL_EQN, LENGTH_ZIP] >>
  rpt strip_tac >> gvs[] >>
  simp[EL_ZIP,vyperValueTheory.evaluate_type_def]
QED

Theorem raw_call_action_read[local]:
  expr_body_pre_mods mods cenv cx env e st /\
  bind (eval_expr cx e) (read_result cx) st = (INL v,fin) ==>
  expr_sim_inv_mods mods cenv cx env fin /\
  (?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v)
Proof
  strip_tac >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >>
  simp[value_runtime_typed_def] >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >> simp[env_consistent_def,env_context_consistent_def]) >>
  metis_tac[]
QED

Theorem raw_call_action_uint_values[local]:
  !args st vs fin.
    (!e s. MEM e args /\ expr_sim_inv_mods mods cenv cx env s ==>
           expr_type e = BaseT (UintT 256) /\ expr_body_pre_mods mods cenv cx env e s) /\
    expr_sim_inv_mods mods cenv cx env st /\ eval_exprs cx args st = (INL vs,fin) ==>
    EVERY (value_has_type (BaseTV (UintT 256))) vs /\
    LENGTH vs = LENGTH args /\ expr_sim_inv_mods mods cenv cx env fin
Proof
  Induct >- simp[eval_exprs_nil] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  drule eval_exprs_cons_cases >> strip_tac >> gvs[] >>
  Cases_on `rr` >> gvs[] >>
  `expr_type h = BaseT (UintT 256) /\ expr_body_pre_mods mods cenv cx env h st` by
    (qpat_assum `!e s. _ ==> expr_type e = _ /\ _` (qspecl_then [`h`,`st`] mp_tac) >> simp[]) >>
  qpat_x_assum `(do r <- eval_expr _ _; read_result _ r od) _ = _`
    (assume_tac o REWRITE_RULE [ETA_AX]) >>
  drule_all raw_call_action_read >>
  simp[vyperValueTheory.evaluate_type_def] >> strip_tac >>
  qpat_x_assum `!st' vs' fin'. _` (qspecl_then [`es1`,`x`,`fin`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem raw_call_action_source_ready:
  expr_body_pre_mods mods cenv cx env (Call ann (RawCallTarget flags) (a::d::kws) NONE) es /\
  bind (eval_expr cx a) (read_result cx) (es with gas_obs := gsA) = (INL av,esA) /\
  bind (eval_expr cx d) (read_result cx) (esA with gas_obs := gsD) = (INL (BytesV bs),esD) /\
  eval_exprs cx kws (esD with gas_obs := gsK) = (INL kvs,esK) /\
  expr_val_rel cx (BaseT AddressT) av addr t /\
  typed_args_post H ctx func cenv cx esD s4 tm esK kws xs kvs tk /\
  (!x w. MEM x xs /\ eval_operand x tk = SOME w ==> eval_operand x t = SOME w) ==>
  ?target amount.
    dest_AddressV av = SOME target /\ eval_operand addr t = SOME (w2w target) /\
    raw_call_value flags.rcf_kws kvs = SOME amount /\
    eval_operand (case ext_call_kwarg EKValue flags.rcf_kws xs of
      NONE => Lit 0w | SOME x => x) t = SOME (n2w amount) /\
    amount < dimword (:256) /\ ((flags.rcf_is_delegate \/ flags.rcf_is_static) ==> amount = 0) /\
    LENGTH kvs = LENGTH flags.rcf_kws /\ expr_sim_inv_mods mods cenv cx env esD /\
    expr_sim_inv_mods mods cenv cx env esK
Proof
  strip_tac >>
  drule expr_body_pre_mods_well_typed >> simp[well_typed_expr_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  `!e st. MEM e (a::d::kws) /\ expr_sim_inv_mods mods cenv cx env st ==>
          expr_body_pre_mods mods cenv cx env e st` by
    (rpt strip_tac >> irule request_operand_pre_mods >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env a (es with gas_obs := gsA)` by
    simp[expr_sim_inv_mods_update_gas_obs] >>
  drule_all raw_call_action_read >> simp[vyperValueTheory.evaluate_type_def] >> strip_tac >>
  drule_all raw_call_action_address >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env d (esA with gas_obs := gsD)` by
    simp[expr_sim_inv_mods_update_gas_obs] >>
  qpat_assum `expr_body_pre_mods _ _ _ _ d _` (mp_then Any mp_tac raw_call_action_read) >>
  simp[] >> strip_tac >>
  `EVERY (\e. expr_type e = BaseT (UintT 256)) kws` by
    (drule raw_call_kwargs_types >> simp[]) >>
  `EVERY (value_has_type (BaseTV (UintT 256))) kvs /\ LENGTH kvs = LENGTH kws /\
   expr_sim_inv_mods mods cenv cx env esK` by
    (irule raw_call_action_uint_values >> reverse conj_tac
     >- (qexists_tac `esD with gas_obs := gsK` >> simp[expr_sim_inv_mods_update_gas_obs]) >>
     rpt strip_tac >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all raw_call_action_typed_words >> strip_tac >>
  drule_all raw_call_value_operand >>
  disch_then (qspec_then `flags.rcf_kws` strip_assume_tac) >>
  qexists_tac `amount` >> simp[] >> rpt conj_tac
  >- (Cases_on `ext_call_kwarg EKValue flags.rcf_kws xs` >> gvs[eval_operand_def] >>
      `MEM x xs` by metis_tac[raw_call_kwarg_mem] >> metis_tac[])
  >- (disch_tac >> `~MEM EKValue flags.rcf_kws` by fs[raw_call_kws_ok_def] >>
      fs[raw_call_value_def, vyperTypeExtCallSoundnessTheory.ext_call_kwarg_not_mem]) >>
  decide_tac
QED
