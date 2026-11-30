(* Source replay of the send operand list, before the CALL changes accounts. *)
Theory bodyFullSendSource
Ancestors
  bodyRawRequestInputsMods bodySimStmtFacts exprBodyPreProps exprSimSend
  exprSimWordArgs exprSimHypsDefs vyperTypeExprSoundness vyperTypeInvariants
  vyperTypeExtCallCore vyperStorageTrace vyperStorageFootprint gasOutcomeFull
  list compileEnv vyperState vyperTypeSystem vyperValue exprSimPrecompiles vyperInterpreter

Theorem send_full_linked_types:
  expr_body_pre_mods mods cenv cx env (Call ann (Send hg) args dflt) es ==>
  ann = NoneT /\
  MAP expr_type args = BaseT AddressT :: BaseT (UintT 256) ::
    (if hg then [BaseT (UintT 256)] else []) /\
  LENGTH args = (if hg then 3 else 2) /\
  EVERY (\e. is_word_type (expr_type e)) args
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >>
  simp[Once vyperTypeSystemTheory.well_typed_expr_def] >> strip_tac >>
  qpat_assum `MAP expr_type args = _`
    (mp_tac o AP_TERM ``LENGTH : type list -> num``) >>
  Cases_on `hg` >> simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM (expr_type e) (MAP expr_type args)` by (simp[MEM_MAP] >> metis_tac[]) >>
  pop_assum mp_tac >> asm_rewrite_tac[] >> rw[] >> simp[is_word_type_def]
QED

Theorem send_full_member_pre:
  expr_body_pre_mods mods cenv cx env (Call ann (Send hg) args dflt) es /\
  EVERY (\e. is_word_type (expr_type e)) args ==>
  !e ee. MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
    expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)
Proof
  rpt strip_tac
  >- (irule request_operand_pre_mods >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  fs[EVERY_MEM]
QED

Theorem send_full_replay_types[local]:
  !args st vs fin.
    (!e s. MEM e args /\ expr_sim_inv_mods mods cenv cx env s ==>
           expr_body_pre_mods mods cenv cx env e s) /\
    expr_sim_inv_mods mods cenv cx env st /\ eval_exprs cx args st = (INL vs,fin) ==>
    expr_sim_inv_mods mods cenv cx env fin /\
    LIST_REL (value_runtime_typed env) (MAP expr_type args) vs
Proof
  Induct >- simp[eval_exprs_nil] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  drule eval_exprs_cons_cases >> strip_tac >> gvs[] >>
  Cases_on `rr` >> gvs[] >>
  `expr_body_pre_mods mods cenv cx env h st` by simp[] >>
  drule_all expr_body_pre_eval_mods >> strip_tac >> simp[] >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[]
QED

Theorem send_full_replay:
  (!e ee. MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
    expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)) /\
  expr_sim_inv_mods mods cenv cx env es /\
  eval_exprs cx args (es with gas_obs := gs) = (INL vs,mid with gas_obs := []) ==>
  outcomes_accounts_typed mid.outcomes /\ accounts_runtime_well_typed mid.accounts /\
  LIST_REL (\ty v. ?tv. evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v)
    (MAP expr_type args) vs /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==> valid_horizon cx st0 H es.storage_trace)
Proof
  strip_tac >>
  `expr_sim_inv_mods mods cenv cx env (es with gas_obs := gs)` by
    simp[expr_sim_inv_mods_gas_obs] >>
  `!e ee. MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
    expr_body_pre_mods mods cenv cx env e ee` by metis_tac[] >>
  drule_all send_full_replay_types >>
  simp[expr_sim_inv_mods_gas_obs] >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >> simp[env_consistent_def,env_context_consistent_def]) >>
  rpt conj_tac
  >- gvs[expr_sim_inv_mods_def]
  >- (rewrite_tac[accounts_runtime_well_typed_accounts_well_typed] >>
      qpat_assum `expr_sim_inv_mods _ _ _ _ mid`
        (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
      first_assum ACCEPT_TAC)
  >- (`value_runtime_typed env =
        (\ty v. ?tv. evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v)` by
        simp[FUN_EQ_THM,value_runtime_typed_def] >>
      fs[]) >>
  `storage_trace_frame (eval_exprs cx args)` by simp[evaluate_storage_trace_frame] >>
  drule_all storage_trace_frame_prefix >> simp[] >>
  metis_tac[valid_horizon_append]
QED

(* Translate the typed operand list into the scalar inputs of the CALL. *)
Theorem send_full_operand_words:
  MAP expr_type args = BaseT AddressT :: BaseT (UintT 256) ::
    (if hg then [BaseT (UintT 256)] else []) /\
  LIST_REL (\ty v. ?tv. evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v)
    (MAP expr_type args) vs /\
  typed_args_post H ctx func cenv cx es sa s0 mid args
    ([addr;amount] ++ (if hg then [gas] else [])) vs t /\
  (~hg ==> gas = Lit 0w) ==>
  ?av vv gs aw vw gw. vs = av::vv::gs /\ LENGTH gs = (if hg then 1 else 0) /\
    eval_operand addr t = SOME aw /\ dest_AddressV av = SOME (w2w aw) /\
    eval_operand amount t = SOME vw /\ dest_NumV vv = SOME (w2n vw) /\
    eval_operand gas t = SOME gw /\
    w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gs) dest_NumV of
                NONE => 0 | SOME g => g)
Proof
  strip_tac >>
  `LENGTH args = (if hg then 3 else 2)` by
    (qpat_assum `MAP expr_type args = _` (mp_tac o AP_TERM ``LENGTH : type list -> num``) >>
     Cases_on `hg` >> simp[]) >>
  Cases_on `hg` >> gvs[LENGTH_EQ_NUM_compute,typed_args_post_def] >>
  gvs[vyperValueTheory.evaluate_type_def,ext_call_kwarg_def,venomStateTheory.eval_operand_def,
      address_typed_dest,uint256_typed_dest]
QED
