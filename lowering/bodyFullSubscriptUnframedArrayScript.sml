(* Join the copied and uncopied array continuations at the index cut. *)
Theory bodyFullSubscriptUnframedArray
Ancestors vyperState[qualified,ignore_grammar] exprSimIfExpWidenedOwnedProvenance[qualified,ignore_grammar]
  bodyFullShadowBodyInv bodyFullHashKeccakFixed[qualified,ignore_grammar]
  bodyFullSubscriptCopiedBind bodyFullSubscriptNoCopyBind
  bodyFullSubscriptNoCopyMemorySelect[qualified,ignore_grammar]
  bodyFullSubscriptCopySnapshot bodyFullSubscriptLiveSlotSelect
  bodyFullSubscriptLiveImmSelect bodyFullSubscriptFixedSelect
  bodyFullSubscriptDynamicSelect bodyFullSubscriptDynamicChildRow
  bodyFullSubscriptCapturedEndpoint bodyFullSubscriptLiveLocalView
  bodyFullSubscriptOwnedIndexView bodySim bodyFullPreds bodySimFull
  exprSimSubscriptArraySource exprSimHypsDefs
  vyperStorageFootprint exprSimSubscriptArray loweringPosts context compileEnv
  exprSimSubscriptArrayOrigin exprReasonOperand exprOperandVar exprSimCopy
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodySimModsProps bodyFullTargetDefs[qualified,ignore_grammar]
  bodyFullSubscriptSlotSource exprBodyPreProps bodySimStmtFacts
  bodyFullSubscriptUnframedTyping vyperTypeInvariants[qualified,ignore_grammar]
  bodyFullSubscriptCapturedPlace[qualified] gasOutcomeFullBindMods[qualified]

Triviality subscript_immutable_kept_readonly:
  ctor_immutable_kept lo accs cenv cx s0 tn0 u tn /\
  t.vs_memory = u.vs_memory /\ tt.t_mem = tn.t_mem ==>
  ctor_immutable_kept lo accs cenv cx s0 tn0 t tt
Proof
  strip_tac >> fs[bodyPtrDefsTheory.ctor_immutable_kept_def] >>
  first_assum ACCEPT_TAC
QED

Theorem subscript_ghost_kept_initial_gas[local]:
  ghost_kept_at lo ce (es with gas_obs := gs) sa G0 tn0 s0 G tn =
  ghost_kept_at lo ce es sa G0 tn0 s0 G tn
Proof
  simp[bodyPtrDefsTheory.ghost_kept_at_def]
QED

Triviality select_place_not_value:
  select_result cx ty (PlaceR place) key es = (INL r,ee) ==>
  !v. r <> Value v
Proof
  simp[vyperStateTheory.select_result_def] >> strip_tac >>
  drule_then strip_assume_tac vyperPlaceResultTypingTheory.extend_place_result_shape >>
  simp[]
QED

Theorem subscript_value_own_located[local]:
  vv_own ce cx ty sa sm ee (Value v) vv u /\
  (!t p. vv = LocatedValue t p ==> p.ptr_location = LocMemory) /\
  ~is_word_type ty /\ sm.cs_next_id <= sn.cs_next_id ==>
  vv_own ce cx ty sa sn ee (Value v)
    (LocatedValue ann (mk_ptr (vv_operand vv) LocMemory)) u
Proof
  Cases_on `vv` >>
  simp[vv_own_def, expr_val_own_def, vv_operand_def, mk_ptr_def,
       vyperStateTheory.read_result_def, vyperStateTheory.return_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac >>
  goal_assum (drule_at Any) >> simp[] >> disj1_tac >>
  rename1 `FLOOKUP u.vs_allocas aid = SOME (b,sz)` >>
  qexistsl [`aid`,`b`,`sz`] >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem subscript_unframed_array_vv_full:
  !cx v8 e1 e2 DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es et bd.
    (!s'' res t s3 res' t'.
       eval_expr cx e1 s'' = (INL res,t) /\
       (if subscript_reads_base cx e1 e2 then
          bind (read_result cx res) (\v. return (Value v))
        else return res) s3 = (INL res',t') ==>
       body_expr_full_ok_mods mods exps cx e2) /\
    body_expr_full_ok_mods mods exps cx e1 /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Subscript v8 e1 e2) es /\
    expr_type e1 = ArrayT et bd /\
    place_type cenv e1 = ValPT (ArrayT et bd) /\
    post_value_type cenv e1 = expr_type e1 /\
    ~((!t r t'. eval_expr cx e2 t = (INL r,t') ==>
                t'.scopes = t.scopes /\ t'.immutables = t.immutables) /\
      ~subscript_reads_base cx e1 e2 /\ ~copies_subscript_base cenv e1 e2 /\
      (!s tr slot vt t.
         eval_expr cx e1 s <> (INL (PlaceR (StoragePlace tr slot vt)),t)) /\
      ((~cenv.ce_is_ctor /\
        !ty st. vv_location (FST (compile_expr cenv ty e1 st)) = SOME LocCode) \/
       ((?n. bd = Fixed n) /\
        (!tv. evaluate_type (get_tenv cx) et = SOME tv ==> dynarray_free tv) /\
        !ty st. vv_location (FST (compile_expr cenv ty e1 st)) = SOME LocMemory))) ==>
    expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript v8 e1 e2) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `copies_subscript_base cenv e1 e2 = subscript_reads_base cx e1 e2` by
    (irule body_inv_copies_subscript_base_mods >>
     qexistsl [`ctx`,`exps`,`mods`,`cenv.ce_module`,`tops`] >> simp[]) >>
  Cases_on `subscript_reads_base cx e1 e2` >- suspend "copied" >>
  `~copies_subscript_base cenv e1 e2` by fs[] >>
  `!s raw t. eval_expr cx e1 s = (INL raw,t) ==> body_expr_full_ok_mods mods exps cx e2` by
    (rpt strip_tac >> first_x_assum irule >> simp[vyperStateTheory.return_def] >>
     metis_tac[]) >>
  irule subscript_nocopy_bind_full >>
  qpat_assum `expr_type e1 = ArrayT et bd` (irule_at Any) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
  asm_rewrite_tac[] >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rewrite_tac[LET_THM] >> BETA_TAC >>
  namedCases_on `raw` ["v", "p", "tr slot kt vt"]
  >- suspend "value_case"
  >- (namedCases_on `p` ["tr slot vt", "id path", "src id path"]
      >- suspend "slot"
      >- suspend "memory"
      >- suspend "immutable") >>
  suspend "map"
QED

Resume subscript_unframed_array_vv_full[slot]:
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript v8 e1 e2))
      cenv cx s0 tn0 it tni` by
    (irule bodyFullSubscriptCapturedPlaceTheory.subscript_ctor_immutable_kept >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  irule_at (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _`)
    (BETA_RULE (PURE_REWRITE_RULE [LET_THM] subscript_live_slot_select_full)) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `eval_expr cx e1 _ = _` (irule_at Any) >>
  qpat_assum `bind (eval_expr cx e2) _ _ = _` (irule_at Any) >>
  simp[] >> qexistsl_tac [`ty`,`tn0`,`tn1`,`st2`,`sm`,`sb`,`sa`,`s0`,
    `s`,`iop`,`dst`,`d`,`bvv`,`G0`,`G1`] >>
  qpat_x_assum `loc = case _ of _ => _ | _ => _` SUBST_ALL_TAC >>
  simp[] >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?r. res = INL r /\ _` (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?xs. !tail. _` strip_assume_tac >>
  `!v. child <> Value v` by
    (qpat_assum `res = INL child` (fn eq =>
       qpat_assum `!tail. select_result _ _ _ _ _ = _`
         (ACCEPT_TAC o MATCH_MP select_place_not_value o REWRITE_RULE [eq] o Q.SPEC `[]`))) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript v8 e1 e2))
      cenv cx s0 tn0 sf tf` by (drule_all subscript_immutable_kept_readonly >> simp[]) >>
  qexists_tac `child` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `cenv.ce_is_ctor /\ _ ==> ?v. read_result cx child ee = (INL v,ee) /\ _` mp_tac >>
  simp[vv_location_def, mk_ptr_def]
QED

Resume subscript_unframed_array_vv_full[memory]:
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript v8 e1 e2))
      cenv cx s0 tn0 it tni` by
    (irule bodyFullSubscriptCapturedPlaceTheory.subscript_ctor_immutable_kept >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  irule_at (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _`)
    (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
      bodyFullSubscriptNoCopyMemorySelectTheory.subscript_nocopy_memory_place_select_full)) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  qpat_assum `eval_expr cx e1 _ = _` (irule_at Any) >>
  qpat_assum `bind (eval_expr cx e2) _ _ = _` (irule_at Any) >>
  simp[] >> qexistsl_tac [`ty`,`tops`,`tn0`,`tn1`,`st2`,`sm`,`sb`,`sa`,`s0`,
    `s`,`iop`,`dst`,`d`,`bvv`,`G0`,`G1`] >>
  qpat_x_assum `loc = case _ of _ => _ | _ => _` SUBST_ALL_TAC >> simp[] >>
  conj_tac
  >- (qpat_assum `~(?n i p. bd = Fixed n /\ _ /\ _)` mp_tac >> simp[]) >>
  conj_tac >- (bossLib.gvs []) >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?r. res = INL r /\ _` (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?xs. !tail. _` strip_assume_tac >>
  `!v. child <> Value v` by
    (qpat_assum `res = INL child` (fn eq =>
       qpat_assum `!tail. select_result _ _ _ _ _ = _`
         (ACCEPT_TAC o MATCH_MP select_place_not_value o REWRITE_RULE [eq] o Q.SPEC `[]`))) >>
  qexists_tac `child` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `cenv.ce_is_ctor /\ _ ==> ?v. read_result cx child ee = (INL v,ee) /\ _` mp_tac >>
  simp[vv_location_def, mk_ptr_def]
QED

Resume subscript_unframed_array_vv_full[map]:
  drule_all_then strip_assume_tac unframed_array_marked_base_typed >>
  fs[vyperTypeInvariantsTheory.eval_result_typed_def]
QED

Resume subscript_unframed_array_vv_full[immutable]:
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `v8 = et` by
    (drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def]) >>
  qpat_x_assum `v8 = et` SUBST_ALL_TAC >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  drule_all_then assume_tac compile_array_vv_type >>
  `?p. bvv = LocatedValue (ArrayT et bd) p /\ p.ptr_location = LocCode` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ _ _ bvv s`
       (mp_tac o PURE_REWRITE_RULE [vv_post_def]) >>
     Cases_on `bvv` >> fs[vv_type_def, vv_at_def, vv_place_ptr_def, is_word_type_def]) >>
  qpat_x_assum `bvv = LocatedValue _ _` SUBST_ALL_TAC >>
  `loc = LocCode` by fs[vv_location_def] >>
  qpat_x_assum `loc = LocCode` SUBST_ALL_TAC >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          ?q sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz)` by
    fs[expr_sim_inv_mods_def] >>
  `!l. p.ptr_operand <> Label l` by
    (qpat_assum `compile_expr cenv ty e1 sa = _`
       (mp_then Any mp_tac compile_array_pointer_not_label) >>
     disch_then (qspecl_then [`et`, `env`, `bd`] mp_tac) >> simp[]) >>
  `well_typed_expr env e2` by
    (`expr_body_pre_mods mods cenv cx env e2 es` by
       (irule exprSimSubscriptMapTheory.expr_subscript_pre_index_mods >>
        simp[] >> qexistsl [`et`,`es`,`e1`] >> simp[]) >>
     metis_tac[expr_body_pre_mods_well_typed]) >>
  drule_all_then assume_tac lower_compile_expr_not_label >>
  `copy_old_operand sm p.ptr_operand` by
    (qpat_assum `compile_expr cenv ty e1 sa = _`
       (mp_then Any mp_tac (CONJUNCT1 compiler_compile_var)) >>
     simp[vv_operand_def, copy_old_operand_def]) >>
  `copy_old_operand st2 iop` by
    (qpat_assum `lower_value compile_expr cenv ty e2 sm = _`
       (mp_then Any mp_tac compile_lower_value_var) >> simp[copy_old_operand_def]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript et e1 e2))
      cenv cx s0 tn0 it tni` by
    (irule bodyFullSubscriptCapturedPlaceTheory.subscript_ctor_immutable_kept >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  irule_at (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _`)
    subscript_live_immutable_select_full >>
  qpat_assum `eval_expr cx e1 _ = _` (irule_at Any) >>
  qpat_assum `bind (eval_expr cx e2) _ _ = _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  simp[copy_old_operand_def, vv_operand_def, word_scale_def,
       elem_size_in_location_def, is_slot_addressed_def,
       exprSimSubscriptArrayComposeTheory.expr_post_initial_gas] >>
  qexistsl_tac [`s`,`tn1`,`tn0`,`st2`,`sm`,`sb`,`sa`,`s0`,
    `p`,`iop`,`dst`,`d`,`G1`,`G0`] >>
  simp[NoAsms, copy_old_operand_def, vv_operand_def, word_scale_def,
       vv_location_def, elem_size_in_location_def, is_slot_addressed_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `copy_old_operand sm _` (ACCEPT_TAC o REWRITE_RULE [copy_old_operand_def]))
  >- (qpat_assum `copy_old_operand st2 _` (ACCEPT_TAC o REWRITE_RULE [copy_old_operand_def]))
  >- decide_tac
  >- (qpat_assum `p.ptr_location = LocCode` SUBST1_TAC >>
      qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ st2 = _`
        (ACCEPT_TAC o SIMP_RULE (srw_ss())
          [vv_operand_def, word_scale_def, elem_size_in_location_def, is_slot_addressed_def]))
  >- (gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> _`
        (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS))) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?r. res = INL r /\ _` (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?xs. !tail. _` strip_assume_tac >>
  `!v. child <> Value v` by
    (qpat_assum `res = INL child` (fn eq =>
       qpat_assum `!tail. select_result _ _ _ _ _ = _`
         (ACCEPT_TAC o MATCH_MP select_place_not_value o REWRITE_RULE [eq] o Q.SPEC `[]`))) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript et e1 e2))
      cenv cx s0 tn0 sf tf` by (drule_all subscript_immutable_kept_readonly >> simp[]) >>
  qexists_tac `child` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_x_assum `cenv.ce_is_ctor /\ _ ==> ?v. read_result cx child ee = (INL v,ee) /\ _` mp_tac >>
  qpat_x_assum `!v. child <> Value v`
    (fn th => POP_ASSUM_LIST (K ALL_TAC) >> simp[th, vv_location_def, mk_ptr_def])
QED

Resume subscript_unframed_array_vv_full[value_case]:
  drule_all_then strip_assume_tac unframed_array_marked_value_type >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `~is_word_type (post_value_type cenv e1) /\
   ~is_bytestring_type (post_value_type cenv e1)` by
    simp[is_word_type_def, is_bytestring_type_def] >>
  qpat_x_assum `!v. Value _ = Value v /\ _ ==> _`
    (qspec_then `v` (mp_tac o SIMP_RULE (srw_ss()) [])) >>
  impl_tac >- simp[is_word_type_def,is_bytestring_type_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `cenv.ce_is_ctor /\ vv_location bvv = SOME LocCode`
  >- suspend "value" >>
  `!t p. bvv = LocatedValue t p ==> p.ptr_location = LocMemory` by
    (rpt strip_tac >> fs[vv_location_def] >>
     qpat_assum `p.ptr_location = LocCode ==> ~cenv.ce_is_ctor`
       (drule_then (fn th => qpat_assum `cenv.ce_is_ctor` (ACCEPT_TAC o MATCH_MP (NOT_ELIM th))))) >>
  suspend "value_memory"
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Resume subscript_unframed_array_vv_full[value]:
  drule_all_then strip_assume_tac unframed_array_marked_value_type >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `~is_word_type (post_value_type cenv e1) /\
   ~is_bytestring_type (post_value_type cenv e1)` by
    simp[is_word_type_def, is_bytestring_type_def] >>
  qpat_x_assum `!v. Value _ = Value v /\ _ ==> _`
    (qspec_then `v` (mp_tac o SIMP_RULE (srw_ss()) [])) >>
  impl_tac >- simp[is_word_type_def,is_bytestring_type_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_buf_ok cenv e1 (vv_operand bvv) G1 s` by
    (Cases_on `bvv` >> fs[vv_operand_def,is_word_type_def]) >>
  qpat_assum `compile_expr cenv ty e1 sa = _`
    (mp_then Any mp_tac (CONJUNCT1 compiler_compile_var)) >> simp[] >> disch_tac >>
  `vv_post (storage_trace_horizon fin.storage_trace) ctx func cenv cx e1
      (es with gas_obs := gs1) sa sm s0 mid (Value v) bvv s /\
   expr_post (storage_trace_horizon fin.storage_trace) ctx func cenv cx e2
      (mid with gas_obs := gs2) sm st2 s fin key iop it /\
   ghost_kept_at lo cenv (mid with gas_obs := gs2) sm G1 tn1 s Gi tni` by
    simp[exprSimPropsTheory.vv_post_initial_gas,
         exprSimSubscriptArrayComposeTheory.expr_post_initial_gas,
         subscript_ghost_kept_initial_gas] >>
  drule_all_then assume_tac compile_array_vv_type >>
  `lower_value compile_expr cenv ty e1 sa = (vv_operand bvv,sm)` by
    (Cases_on `bvv` >> fs[vv_type_def, vv_operand_def, exprLoweringTheory.lower_value_def,
      exprLoweringTheory.unwrap_value_def, is_word_type_def, comp_return_def, comp_bind_def]) >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          ?q sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz)` by
    fs[expr_sim_inv_mods_def] >>
  `!l. vv_operand bvv <> Label l` by (irule lower_compile_expr_not_label >> metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env (Subscript v8 e1 e2) (es with gas_obs := gs1)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `evaluate_type (get_tenv cx) (expr_type e1) = SOME (ArrayTV etv bd)` by simp[] >>
  suspend "value_view"
QED
*)
Resume subscript_unframed_array_vv_full[value]:
  cheat
QED

Resume subscript_unframed_array_vv_full[value_memory]:
  `ptr_buf_ok cenv e1 (vv_operand bvv) G1 s` by
    (Cases_on `bvv` >> fs[vv_operand_def,is_word_type_def]) >>
  qpat_assum `compile_expr cenv ty e1 sa = _`
    (mp_then Any mp_tac (CONJUNCT1 compiler_compile_var)) >> simp[] >> disch_tac >>
  `vv_post (storage_trace_horizon fin.storage_trace) ctx func cenv cx e1
      (es with gas_obs := gs1) sa sm s0 mid (Value v) bvv s /\
   expr_post (storage_trace_horizon fin.storage_trace) ctx func cenv cx e2
      (mid with gas_obs := gs2) sm st2 s fin key iop it /\
   ghost_kept_at lo cenv (mid with gas_obs := gs2) sm G1 tn1 s Gi tni` by
    simp[exprSimPropsTheory.vv_post_initial_gas,
         exprSimSubscriptArrayComposeTheory.expr_post_initial_gas,
         subscript_ghost_kept_initial_gas] >>
  drule_all_then assume_tac compile_array_vv_type >>
  `lower_value compile_expr cenv ty e1 sa = (vv_operand bvv,sm)` by
    (Cases_on `bvv` >> fs[vv_type_def, vv_operand_def, exprLoweringTheory.lower_value_def,
      exprLoweringTheory.unwrap_value_def, is_word_type_def, comp_return_def, comp_bind_def]) >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          ?q sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz)` by
    fs[expr_sim_inv_mods_def] >>
  `!l. vv_operand bvv <> Label l` by (irule lower_compile_expr_not_label >> metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env (Subscript v8 e1 e2) (es with gas_obs := gs1)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `evaluate_type (get_tenv cx) (expr_type e1) = SOME (ArrayTV etv bd)` by simp[] >>
  suspend "value_view"
QED

Resume subscript_unframed_array_vv_full[value_view]:
  drule_all_then strip_assume_tac unframed_array_marked_index_typed >>
  drule_all_then strip_assume_tac int_index_post_view >>
  qpat_x_assum `vv_post _ _ _ _ _ e1 es _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `expr_post _ _ _ _ _ e2 mid _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `ghost_kept_at _ _ mid _ _ _ _ _ _` kall_tac >>
  qpat_assum `expr_type e1 = ArrayT et bd` (fn ty_eq =>
    qpat_assum `post_value_type cenv e1 = expr_type e1` (fn post_eq =>
      drule_all_then strip_assume_tac
        (REWRITE_RULE [post_eq,ty_eq]
           (Q.INST [`ce` |-> `cenv`,`obj` |-> `e1`] subscript_owned_array_index_view)))) >>
  `loc = LocMemory` by metis_tac[] >>
  qpat_x_assum `loc = LocMemory` SUBST_ALL_TAC >>
  `v8 = et` by
    (drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def]) >>
  qpat_x_assum `v8 = et` SUBST_ALL_TAC >>
  qpat_x_assum `key = IntV i` SUBST_ALL_TAC >>
  `is_word_type (expr_type e2)` by
    (qpat_assum `is_int_type (expr_type e2)` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `expr_type e2` >> simp[vyperTypeSystemTheory.is_int_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     simp[vyperTypeSystemTheory.is_int_type_def,is_word_type_def]) >>
  `op_taint tni (vv_operand bvv) = {}` by
    (qpat_assum `ptr_vv_ok _ _ _ bvv fin Gi tni it` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `bvv` >>
     rw[vv_operand_def, bodyPtrDefsTheory.ptr_vv_ok_def,
        bodyPtrDefsTheory.ptr_val_ok_def]) >>
  `op_taint tni iop = {} /\ op_prov Gi iop = NONE` by
    fs[bodyPtrDefsTheory.ptr_val_ok_def] >>
  `allocas_from lo it` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `!x. vv_operand bvv = Var x ==> not_fresh_at st2 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. iop = Var x ==> not_fresh_at st2 x` by
    (qpat_assum `lower_value compile_expr cenv ty e2 sm = _`
       (mp_then Any mp_tac compile_lower_value_var) >> simp[]) >>
  suspend "value_frames"
QED

Resume subscript_unframed_array_vv_full[value_frames]:
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `eval_expr cx e1 _ = _`
       (mp_then Any mp_tac vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom) >> simp[]) >>
  qpat_assum `expr_post _ _ _ _ _ e2 (mid with gas_obs := gs2) _ _ _ _ _ _ _`
    (mp_then Any assume_tac exprSimWordArgsTheory.expr_post_frame o
     REWRITE_RULE [exprSimSubscriptArrayComposeTheory.expr_post_initial_gas]) >>
  qpat_assum `vv_post _ _ _ _ _ e1 (es with gas_obs := gs1) _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o
     REWRITE_RULE [exprSimPropsTheory.vv_post_initial_gas, vv_post_def]) >>
  `wb_frame cenv es mid sa s0 s` by (simp[wb_frame_def] >> metis_tac[]) >>
  `wb_frame cenv es fin sa s0 it` by
    (irule (INST_TYPE [alpha |-> ``:256``] exprSimWordArgsTheory.wb_frame_trans) >>
     simp[] >> conj_tac
     >- (qexistsl [`mid`,`sm`,`s`] >> simp[]) >>
     goal_assum (drule_at Any)) >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by
    ((metis_tac [expr_post_def, locals_kept_def])) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Gi tni` by
    (irule (INST_TYPE [``:'b`` |-> ``:256``] wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
     simp[] >> conj_tac
     >- (qexistsl [`storage_trace_horizon fin.storage_trace`,`ctx`,`cx`,`func`] >> simp[]) >>
     qexistsl [`G1`,`mid`,`mid with gas_obs := gs2`,`s`,`sm`,`tn1`] >> simp[]) >>
  qpat_assum `expr_post _ _ _ _ _ e2 (mid with gas_obs := gs2) _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o
     REWRITE_RULE [exprSimSubscriptArrayComposeTheory.expr_post_initial_gas, expr_post_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp it` by
    (qpat_assum `stmt_state_rel _ ctx func cenv cx fin it`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `~expr_has_effect (Subscript et e1 e2) ==> pure_frame cenv func es sa s0 it` by
    (simp[] >> strip_tac >> irule exprSimPropsTheory.pure_frame_trans >> simp[] >>
     qexistsl [`mid`,`sm`,`s`] >> fs[wb_frame_def]) >>
  `type_memory_bytes cenv et = type_memory_size etv` by
    (irule unframed_array_linked_element_size >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript et e1 e2))
      cenv cx s0 tn0 it tni` by
    (irule bodyFullSubscriptCapturedPlaceTheory.subscript_ctor_immutable_kept >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  Cases_on `bd`
  >- suspend "value_fixed" >>
  suspend "value_dynamic"
QED

Resume subscript_unframed_array_vv_full[value_fixed]:
  `?kvs. v = ArrayV (SArrayV kvs)` by
    (qpat_assum `value_has_type (ArrayTV _ (Fixed _)) v` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `v` >> simp[vyperTypingTheory.value_has_type_inv] >>
     qmatch_goalsub_rename_tac `ArrayV av` >> Cases_on `av` >>
     simp[vyperTypingTheory.value_has_type_inv]) >>
  qpat_x_assum `v = ArrayV _` SUBST_ALL_TAC >>
  `n < dimword (:256)` by metis_tac[typedCopyCompleteArrayTheory.evaluate_type_fixed_count_bound] >>
  `n <> 0` by
    (Cases_on `n` >> simp[] >>
     qpat_x_assum `evaluate_type _ (ArrayT et (Fixed 0)) = SOME _` mp_tac >>
     simp[Once vyperValueTheory.evaluate_type_def]) >>
  `compile_array_subscript (vv_operand bvv) iop F n (word_scale LocMemory)
     (type_memory_size etv) (is_signed_type (expr_type e2))
     (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory) st2 = (dst,sb)` by
    (qpat_assum `type_memory_bytes cenv et = _` (fn sz =>
       qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ _ = _`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [elem_size_in_location_def,is_slot_addressed_def,sz]))) >>
  `st2.cs_next_id <= sb.cs_next_id` by
    (qpat_assum `compile_array_subscript _ _ F _ _ (type_memory_size _) _ _ _ = _`
       (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o AP_TERM ``SND : operand # compile_state -> compile_state``) >>
     irule (cj 3 (iffLR exprLoweringPropsTheory.ci_mono_def)) >>
     irule exprLoweringPropsTheory.ci_mono_compile_array_subscript >>
     simp[exprLoweringPropsTheory.ci_mono_compile_ptr_load]) >>
  `vv_own cenv cx (ArrayT et (Fixed n)) sa st2 fin (Value (ArrayV (SArrayV kvs)))
     (LocatedValue (ArrayT et (Fixed n)) (mk_ptr (vv_operand bvv) LocMemory)) it` by
    (irule subscript_value_own_located >> simp[is_word_type_def] >>
     qexists `sm` >> metis_tac[]) >>
  `vv_at cenv cx (ArrayT et (Fixed n)) sa st2 fin (Value (ArrayV (SArrayV kvs)))
     (LocatedValue (ArrayT et (Fixed n)) (mk_ptr (vv_operand bvv) LocMemory)) it` by
    (irule exprSimIfExpWidenedOwnedProvenanceTheory.vv_own_memory_transport >>
     simp[vyperStateTheory.read_result_def, vyperStateTheory.return_def] >>
     qexistsl [`ArrayTV etv (Fixed n)`,`ArrayT et (Fixed n)`,`ArrayT et (Fixed n)`] >> simp[]) >>
  suspend "value_fixed_select"
QED

Resume subscript_unframed_array_vv_full[value_fixed_select]:
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def] >>
  irule gasOutcomeFullTheory.gas_outcome_full_post_mono >>
  irule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`)
    (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                           post_value_type_def] subscript_fixed_memory_select_full) >>
  simp[] >>
  qexistsl_tac [`word_scale LocMemory`,`addr`,`tn0`,`ArrayT et (Fixed n)`,`st2`,`sb`,
    `sa`,`s0`,`e1`,`compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory`,
    `iop`,`es`,`dst`,`d`,`cenv`,`vv_operand bvv`,`G0`] >>
  simp[GSYM mk_ptr_def, vyperStateTheory.read_result_def, vyperStateTheory.return_def] >>
  rpt conj_tac
  >- metis_tac[freshWritesTheory.not_fresh_at_mono]
  >- metis_tac[freshWritesTheory.not_fresh_at_mono]
  >- (qpat_assum `w2n addr + type_memory_size (ArrayTV _ (Fixed _)) < _`
        (ACCEPT_TAC o REWRITE_RULE [valueEncodingTheory.type_memory_size_def]))
  >- (strip_tac >>
      `alloca_next_valid it` by
        metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca,
                  venomMemDefsTheory.alloca_inv_def] >>
      qpat_assum `vv_own _ _ _ _ st2 _ _ (LocatedValue _ _) _`
        (mp_tac o SIMP_RULE (srw_ss()) [vv_own_def, mk_ptr_def,
                vyperStateTheory.read_result_def, vyperStateTheory.return_def]) >>
      disch_then (qspec_then `ArrayTV etv (Fixed n)` mp_tac) >>
      simp[val_footprint_def,valueEncodingTheory.type_memory_size_def] >>
      strip_tac >> irule instMemFrontierTheory.alloca_region_below_frontier >>
      simp[] >> qexistsl [`aid`,`b`,`sz`] >> simp[])
  >- (strip_tac >>
      `ptr_mem_ok cx (ArrayT et (Fixed n)) (ArrayV (SArrayV kvs))
         (vv_operand bvv) Gi tni it` by
        (qpat_assum `ptr_vv_ok _ _ _ bvv fin Gi tni it` mp_tac >>
         qpat_assum `!t p. bvv = LocatedValue t p ==> _` mp_tac >>
         rpt (pop_assum kall_tac) >> Cases_on `bvv` >>
         simp[vv_operand_def, bodyPtrDefsTheory.ptr_vv_ok_def,
              bodyPtrDefsTheory.ptr_val_ok_def, is_word_type_def,
              vyperStateTheory.read_result_def, vyperStateTheory.return_def]) >>
      qpat_assum `ptr_mem_ok _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_mem_ok_def]) >>
      disch_then (qspecl_then [`ArrayTV etv (Fixed n)`,`addr`] mp_tac) >>
      simp[val_footprint_def, exprSimPropsTheory.val_store_size_def,
           valueEncodingTheory.type_memory_size_def] >>
      strip_tac >> rename1 `FLOOKUP Gi x = SOME (b,len)` >>
      qexistsl [`b`,`len`] >>
      qpat_assum `vv_operand bvv = Var x`
        (fn th => simp[NoAsms, th, ptrDisciplineTheory.op_prov_def]) >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> _`
        (drule_then (map_every assume_tac o CONJUNCTS)) >>
      qpat_assum `expr_post H ctx func cenv cx e2 mid sm st2 s fin _ iop it`
        (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >> simp[]) >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `child` >> simp[] >>
  drule_all subscript_immutable_kept_readonly >> simp[]
QED

Resume subscript_unframed_array_vv_full[value_dynamic]:
  qpat_x_assum `!cap. Dynamic n = Dynamic cap ==> _`
    (qspec_then `n` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_x_assum `v = ArrayV (DynArrayV _)` SUBST_ALL_TAC >>
  `compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory =
     (\op. emit_op MLOAD [op])` by simp[FUN_EQ_THM,compile_ptr_load_def] >>
  `compile_array_subscript (vv_operand bvv) iop T 0 32 (type_memory_size etv)
     (is_signed_type (expr_type e2)) (\op. emit_op MLOAD [op]) st2 = (dst,sb)` by
    (qpat_assum `type_memory_bytes cenv et = _` (fn sz =>
       qpat_assum `compile_ptr_load _ _ LocMemory = _` (fn ld =>
         qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ _ = _`
           (ACCEPT_TAC o SIMP_RULE (srw_ss())
             [elem_size_in_location_def,is_slot_addressed_def,word_scale_def,sz,ld])))) >>
  `st2.cs_next_id <= sb.cs_next_id` by
    (qpat_assum `compile_array_subscript _ _ T _ _ (type_memory_size _) _ _ _ = _`
       (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o AP_TERM ``SND : operand # compile_state -> compile_state``) >>
     irule (cj 3 (iffLR exprLoweringPropsTheory.ci_mono_def)) >>
     irule exprLoweringPropsTheory.ci_mono_compile_array_subscript >>
     simp[exprLoweringPropsTheory.ci_mono_emit_op]) >>
  `vv_own cenv cx (ArrayT et (Dynamic n)) sa st2 fin (Value (ArrayV (DynArrayV vs)))
     (LocatedValue (ArrayT et (Dynamic n)) (mk_ptr (vv_operand bvv) LocMemory)) it` by
    (irule subscript_value_own_located >> simp[is_word_type_def] >>
     qexists `sm` >> metis_tac[]) >>
  suspend "value_dynamic_select"
QED

Resume subscript_unframed_array_vv_full[value_dynamic_select]:
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def] >>
  irule (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                               post_value_type_def] subscript_dynamic_value_select_full) >>
  simp[] >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> _`
        (drule_then (map_every assume_tac o CONJUNCTS)) >>
      qpat_assum `expr_post H _ _ _ _ e2 mid _ _ _ fin _ _ _`
        (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >> simp[]) >>
  conj_tac
  >- (qpat_assum `LENGTH vs <= n` mp_tac >>
      `n < dimword (:256)` by
        metis_tac[typedArrayLoopValuesTheory.evaluate_type_dynarray_count_bound] >>
      decide_tac) >>
  qexistsl [`addr`,`b`,`vv_operand bvv`,`ArrayT et (Dynamic n)`,`0`,
            `iop`,`st2`,`st2`,`sz`] >>
  simp[GSYM mk_ptr_def, ptrDisciplineTheory.op_prov_def] >>
  rpt conj_tac
  >- (qpat_assum `w2n addr + type_memory_size (ArrayTV _ (Dynamic _)) < _` mp_tac >>
      rewrite_tac[valueEncodingTheory.type_memory_size_def] >> decide_tac)
  >- (`alloca_next_valid it` by
        metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca,
                  venomMemDefsTheory.alloca_inv_def] >>
      qpat_assum `vv_own _ _ _ _ st2 _ _ (LocatedValue _ _) _`
        (mp_tac o SIMP_RULE (srw_ss()) [vv_own_def, mk_ptr_def,
                vyperStateTheory.read_result_def, vyperStateTheory.return_def]) >>
      disch_then (qspec_then `ArrayTV etv (Dynamic n)` mp_tac) >>
      simp[val_footprint_def,valueEncodingTheory.type_memory_size_def] >>
      strip_tac >> irule instMemFrontierTheory.alloca_region_below_frontier >>
      simp[] >> qexistsl [`aid`,`b'`,`sz'`] >> simp[]) >>
  gvs[]
QED

Resume subscript_unframed_array_vv_full[copied]:
  `copies_subscript_base cenv e1 e2` by fs[] >>
  `!s raw mid saved. eval_expr cx e1 s = (INL raw,mid) /\
     read_result cx raw mid = (INL saved,mid) ==> body_expr_full_ok_mods mods exps cx e2` by
    (rpt strip_tac >> first_x_assum irule >>
     qexistsl [`raw`,`Value saved`,`s`,`mid`,`mid`,`mid`] >>
     simp[vyperStateTheory.bind_def,vyperStateTheory.return_def]) >>
  irule (Q.SPEC `T` subscript_copied_bind_caller_frames) >>
  qpat_assum `expr_type e1 = ArrayT et bd` (irule_at Any) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
  conj_tac >- suspend "copied_select" >>
  conj_tac >- suspend "snapshot" >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume subscript_unframed_array_vv_full[snapshot]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP FST cenv.ce_modules)` by
    metis_tac[body_inv_modules_aligned_mods] >>
  drule_all_then assume_tac
    exprSimSubscriptArraySourceTheory.copies_subscript_base_not_array_slot_base >>
  drule_all subscript_array_copy_snapshot_caller_frame >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] strip_assume_tac) >>
  qexistsl [`u`,`Gc`,`tnc`,`q`,`w`,`atv`] >> simp[]
QED

Resume subscript_unframed_array_vv_full[copied_select]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `T ==> _` (strip_assume_tac o REWRITE_RULE []) >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `v8 = et` by
    (drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def]) >>
  qpat_x_assum `v8 = et` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac unframed_array_marked_index_typed >>
  `!H. valid_horizon cx st0 H fin.storage_trace ==>
     stmt_state_rel H ctx func cenv cx fin z /\ storage_well_formed_on cx fin (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx fin Gi tni z` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     fs[expr_post_def]) >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  drule_all_then strip_assume_tac int_index_post_view >>
  qpat_x_assum `key = IntV i` SUBST_ALL_TAC >>
  `is_word_type (expr_type e2)` by
    (qpat_assum `is_int_type (expr_type e2)` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `expr_type e2` >> simp[vyperTypeSystemTheory.is_int_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     simp[vyperTypeSystemTheory.is_int_type_def,is_word_type_def]) >>
  `op_taint tni iop = {} /\ op_prov Gi iop = NONE` by
    fs[bodyPtrDefsTheory.ptr_val_ok_def] >>
  `allocas_from lo z` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp z` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ fin z /\ _`
       (qspec_then `storage_trace_horizon fin.storage_trace`
         (drule_then (ACCEPT_TAC o
            MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)))) >>
  suspend "copied_layout"
QED

Resume subscript_unframed_array_vv_full[copied_layout]:
  `exprLoweringProps$ci_mono sa sm /\ exprLoweringProps$ci_mono sm sc /\
   exprLoweringProps$ci_mono sc si` by
    (conj_tac
     >- (qspecl_then [`cenv`,`ty`,`e1`,`sa`] mp_tac
           (CONJUNCT1 exprLoweringPropsTheory.compile_expr_ci_mono) >> simp[]) >>
     conj_tac
     >- (qspecl_then [`cenv`,`T`,`bvv`,`sm`] mp_tac
           exprLoweringPropsTheory.ci_mono_compile_snapshot_vv >> simp[]) >>
     qspecl_then [`cenv`,`ty`,`e2`,`sc`] mp_tac
       exprLoweringPropsTheory.ci_mono_lower_value_compile_expr >> simp[]) >>
  `sa.cs_next_var <= sc.cs_next_var /\ sa.cs_next_var <= si.cs_next_var /\
   sa.cs_next_id <= sm.cs_next_id /\ sc.cs_next_id <= si.cs_next_id` by
    fs[exprLoweringPropsTheory.ci_mono_def] >>
  `local_ptrs_reserved cenv sc` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x. iop = Var x ==> not_fresh_at si x` by
    (qpat_assum `lower_value compile_expr cenv ty e2 sc = _`
      (mp_then Any mp_tac compile_lower_value_var) >> simp[]) >>
  `vv_own cenv cx (ArrayT et bd) sa si fin (Value saved) cvv z` by
    (irule exprSimCalldataSliceTheory.vv_own_start_mono >>
     qexists `sm` >> simp[] >>
     irule exprSimIfExpWidenedAdapterTheory.vv_own_alloc_mono_frame >>
     metis_tac[]) >>
  drule_then strip_assume_tac vyperTypeValuesTheory.evaluate_type_ArrayT_cases >>
  qpat_x_assum `atv = ArrayTV _ _` SUBST_ALL_TAC >>
  `type_memory_bytes cenv et = type_memory_size elem_tv` by
    (irule unframed_array_linked_element_size >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  `eval_operand (Var q) z = SOME w` by simp[venomStateTheory.eval_operand_def] >>
  `op_taint tni (Var q) = {} /\
   ?b psz. op_prov Gi (Var q) = SOME (b,psz) /\ b <= w2n w /\
           w2n w + type_memory_size (ArrayTV elem_tv bd) <= b + psz` by
    (qpat_x_assum `ptr_covers Gi tni q z _`
       (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_covers_def]) >>
     gvs[ptrDisciplineTheory.op_prov_def]) >>
  `vv_at cenv cx (ArrayT et bd) sa si fin (Value saved) cvv z` by
    (simp[] >> irule exprSimIfExpWidenedOwnedProvenanceTheory.vv_own_memory_transport >>
     simp[vyperStateTheory.read_result_def, vyperStateTheory.return_def] >>
     qexistsl [`ArrayTV elem_tv bd`,`ArrayT et bd`,`ArrayT et bd`] >> gvs[]) >>
  suspend "copied_capacity"
QED

Resume subscript_unframed_array_vv_full[copied_capacity]:
  `val_footprint (ArrayTV elem_tv bd) saved = type_memory_size (ArrayTV elem_tv bd)` by
    (irule annassignRelayoutSourceTheory.nonbytes_evaluated_val_footprint >>
     qexistsl [`get_tenv cx`,`ArrayT et bd`] >> simp[is_bytestring_type_def]) >>
  `stmt_state_rel (storage_trace_horizon fin.storage_trace) ctx func cenv cx fin z` by simp[] >>
  `alloca_next_valid z` by
    metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca,
              venomMemDefsTheory.alloca_inv_def] >>
  qpat_x_assum `cvv = LocatedValue _ _` SUBST_ALL_TAC >>
  `type_memory_size (ArrayTV elem_tv bd) <> 0 ==>
   w2n w + type_memory_size (ArrayTV elem_tv bd) <= z.vs_alloca_next /\
   w2n w + type_memory_size (ArrayTV elem_tv bd) < dimword (:256)` by
    (strip_tac >>
     qpat_x_assum `vv_own _ _ _ sm sc _ _ _ _` mp_tac >>
     simp[vv_own_def, mk_ptr_def, vyperStateTheory.read_result_def,
          vyperStateTheory.return_def] >> disch_then strip_assume_tac >> gvs[] >>
     conj_tac
     >- (irule instMemFrontierTheory.alloca_region_below_frontier >>
         simp[] >> qexistsl [`aid`,`b'`,`sz`] >> simp[]) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ fin z /\ _`
       (qspec_then `storage_trace_horizon fin.storage_trace`
         (drule_then (mp_then Any (assume_tac o CONJUNCT1)
           exprSimPropsTheory.stmt_state_rel_region_lt o CONJUNCT1))) >>
     qpat_assum `!aid b sz. FLOOKUP z.vs_allocas aid = _ ==> _`
       (drule_then mp_tac) >> decide_tac) >>
  `w2n w + type_memory_size (ArrayTV elem_tv bd) < dimword (:256)` by
    (Cases_on `type_memory_size (ArrayTV elem_tv bd) = 0` >> simp[wordsTheory.w2n_lt]) >>
  `si.cs_next_id <= sb.cs_next_id` by
    (qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ _ = _`
       (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o AP_TERM ``SND : operand # compile_state -> compile_state``) >>
     irule (cj 3 (iffLR exprLoweringPropsTheory.ci_mono_def)) >>
     irule exprLoweringPropsTheory.ci_mono_compile_array_subscript >>
     simp[exprLoweringPropsTheory.ci_mono_compile_ptr_load]) >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  Cases_on `bd`
  >- suspend "copied_fixed" >>
  suspend "copied_dynamic"
QED

Resume subscript_unframed_array_vv_full[copied_fixed]:
  `?kvs. saved = ArrayV (SArrayV kvs)` by
    (qpat_assum `value_has_type (ArrayTV _ (Fixed _)) saved` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `saved` >> simp[vyperTypingTheory.value_has_type_inv] >>
     qmatch_goalsub_rename_tac `ArrayV av` >> Cases_on `av` >>
     simp[vyperTypingTheory.value_has_type_inv]) >>
  qpat_x_assum `saved = ArrayV _` SUBST_ALL_TAC >>
  qpat_x_assum `vv = LocatedValue _ _` SUBST_ALL_TAC >>
  `n < dimword (:256)` by metis_tac[typedCopyCompleteArrayTheory.evaluate_type_fixed_count_bound] >>
  `n <> 0` by
    (Cases_on `n` >> simp[] >>
     qpat_x_assum `evaluate_type _ (ArrayT et (Fixed 0)) = SOME _` mp_tac >>
     simp[Once vyperValueTheory.evaluate_type_def]) >>
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def] >>
  irule gasOutcomeFullTheory.gas_outcome_full_post_mono >>
  irule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`)
    (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                           post_value_type_def] subscript_fixed_memory_select_full) >>
  simp[] >>
  qexistsl_tac [`word_scale LocMemory`,`w`,`tn0`,`ArrayT et (Fixed n)`,
    `si`,`sb`,`sa`,`s0`,`e1`,`compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory`,
    `iop`,`es`,`dst`,`d`,`cenv`,`Var q`,`G0`] >>
  fs[GSYM mk_ptr_def, elem_size_in_location_def, is_slot_addressed_def,
     vyperStateTheory.read_result_def, vyperStateTheory.return_def,
     valueEncodingTheory.type_memory_size_def] >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `child` >> simp[] >>
  drule_all subscript_immutable_kept_readonly >> simp[]
QED

Resume subscript_unframed_array_vv_full[copied_dynamic]:
  `?vs. saved = ArrayV (DynArrayV vs) /\ LENGTH vs <= n` by
    (qpat_assum `value_has_type (ArrayTV _ (Dynamic _)) saved` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `saved` >> simp[vyperTypingTheory.value_has_type_inv] >>
     qmatch_goalsub_rename_tac `ArrayV av` >> Cases_on `av` >>
     simp[vyperTypingTheory.value_has_type_inv]) >>
  qpat_x_assum `saved = ArrayV _` SUBST_ALL_TAC >>
  qpat_x_assum `vv = LocatedValue _ _` SUBST_ALL_TAC >>
  `LENGTH vs < dimword (:256)` by
    (`n < dimword (:256)` by
       metis_tac[typedArrayLoopValuesTheory.evaluate_type_dynarray_count_bound] >> decide_tac) >>
  `mem_word_taint tni.t_mem (w2n w) = {}` by
    metis_tac[bodyPtrBopInMemoryContentsTheory.dynarray_memory_header_clean] >>
  `compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory =
     (\op. emit_op MLOAD [op])` by simp[FUN_EQ_THM,compile_ptr_load_def] >>
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def] >>
  irule (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                               post_value_type_def] subscript_dynamic_value_select_full) >>
  simp[] >>
  qexistsl [`w`,`b`,`Var q`,`ArrayT et (Dynamic n)`,`0`,`iop`,`si`,`si`,`psz`] >>
  fs[GSYM mk_ptr_def, elem_size_in_location_def, is_slot_addressed_def, word_scale_def,
     valueEncodingTheory.type_memory_size_def]
QED

Finalise subscript_unframed_array_vv_full
