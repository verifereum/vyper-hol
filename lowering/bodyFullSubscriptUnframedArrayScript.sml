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
  exprSimIfExpCompat[qualified,ignore_grammar]
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodySimModsProps bodyFullTargetDefs[qualified,ignore_grammar]
  bodyFullSubscriptSlotSource exprBodyPreProps bodySimStmtFacts
  bodyFullSubscriptUnframedTyping vyperTypeInvariants[qualified,ignore_grammar]
  bodyFullSubscriptCapturedPlace[qualified] gasOutcomeFullBindMods[qualified]
  immutableRegionWriteProps[qualified] bodyPtrMakeArrayMemoryFrame[qualified]
  bodyFullIfExpReach[qualified] bodyGhostSiteFragment[qualified] loweringShapeDefs[qualified]
  ctorCallFreeValues[qualified] ctorCallFreeRules[qualified]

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

Triviality code_value_from_pop:
  (!obj idx. copies_subscript_base cenv obj idx = subscript_reads_base cx obj idx) ==>
  !e ty sa s v t.
    vv_location (FST (compile_expr cenv ty e sa)) = SOME LocCode /\
    eval_expr cx e s = (INL (Value v),t) ==>
    base_from_pop e
Proof
  strip_tac >> completeInduct_on `expr_size e` >> rpt gen_tac >>
  strip_tac >> Cases_on `e` >> fs[allocLimitsTheory.base_from_pop_def] >>
  rpt gen_tac >> strip_tac
  >~ [`base_from_pop obj`, `eval_expr cx (Subscript _ obj _) _ = _`] >-
    (rename1 `eval_expr cx (Subscript ann obj idx) s = _` >>
     qpat_x_assum `vv_location _ = _` mp_tac >>
     pure_once_rewrite_tac[cj 1 exprLoweringTheory.compile_expr_raw_def] >>
     simp[exprLoweringTheory.compile_expr_body_def, vyperASTTheory.expr_type_def] >>
     disch_then (mp_tac o MATCH_MP compile_subscript_code_origin_uncopied) >>
     simp[exprCallBoundsTheory.expr_child_callback_def,vyperASTTheory.expr_size_def] >>
     strip_tac >>
     `~subscript_reads_base cx obj idx` by simp[] >>
     qpat_x_assum `eval_expr cx (Subscript ann obj idx) s = _` mp_tac >>
     Cases_on `eval_expr cx obj s` >> rename1 `eval_expr cx obj s = (rr,mid)` >>
     Cases_on `rr` >> simp[eval_expr_subscript_bind, Once vyperStateTheory.bind_def] >>
     Cases_on `bind (eval_expr cx idx) (read_result cx) mid` >>
     rename1 `bind (eval_expr cx idx) (read_result cx) mid = (ir,fin)` >>
     Cases_on `ir` >> simp[Once vyperStateTheory.bind_def] >> strip_tac >>
     rename1 `eval_expr cx obj s = (INL raw,mid)` >>
     qpat_assum `select_result _ _ raw _ _ = (INL (Value _),_)`
       (strip_assume_tac o MATCH_MP select_value_source) >>
     gvs[vyperStateTheory.select_result_def] >>
     qpat_assum `!n. n < _ ==> _` (qspec_then `expr_size obj` mp_tac) >>
     impl_tac >- simp[vyperASTTheory.expr_size_def] >>
     disch_then (qspec_then `obj` mp_tac) >> simp[] >> metis_tac[])
  >~ [`base_from_pop obj`, `eval_expr cx (Attribute _ obj _) _ = _`] >-
    (rename1 `eval_expr cx (Attribute ann obj fld) es0 = _` >>
     qpat_x_assum `vv_location _ = _` mp_tac >>
     pure_once_rewrite_tac[cj 1 exprLoweringTheory.compile_expr_raw_def] >>
     simp[exprLoweringTheory.compile_expr_body_def, vyperASTTheory.expr_type_def] >>
     disch_then (mp_tac o MATCH_MP compile_attribute_code_origin) >>
     simp[exprCallBoundsTheory.expr_child_callback_def,vyperASTTheory.expr_size_def] >>
     strip_tac >>
     qpat_x_assum `eval_expr cx (Attribute ann obj fld) es0 = _` mp_tac >>
     Cases_on `eval_expr cx obj es0` >> rename1 `eval_expr cx obj es0 = (rr,mid)` >>
     Cases_on `rr` >> simp[Once vyperInterpreterTheory.evaluate_def, vyperStateTheory.bind_def] >>
     strip_tac >> rename1 `eval_expr cx obj es0 = (INL raw,mid)` >>
     qpat_assum `select_result _ _ raw _ _ = (INL (Value _),_)`
       (strip_assume_tac o MATCH_MP select_value_source) >>
     gvs[vyperStateTheory.select_result_def] >>
     qpat_assum `!n. n < _ ==> _` (qspec_then `expr_size obj` mp_tac) >>
     impl_tac >- simp[vyperASTTheory.expr_size_def] >>
     disch_then (qspec_then `obj` mp_tac) >> simp[] >> metis_tac[])
  >~ [`vv_location (FST (compile_expr _ _ (IfExp _ _ _ _) _)) = SOME LocCode`] >-
    (qpat_x_assum `vv_location _ = _` mp_tac >>
     simp[Once (cj 1 exprLoweringTheory.compile_expr_raw_def), compile_ifexp_not_code])
  >~ [`vv_location (FST (compile_expr _ _ (Call _ _ _ _) _)) = SOME LocCode`] >-
    (qpat_x_assum `vv_location _ = _` mp_tac >>
     simp[Once (cj 1 exprLoweringTheory.compile_expr_raw_def),
          exprLoweringTheory.compile_expr_body_def, compile_call_not_code])
  >~ [`vv_location (FST (compile_expr _ _ (Builtin _ _ _) _)) = SOME LocCode`] >-
    (rename1 `Builtin ann bi args` >> Cases_on `names_builtin bi args`
     >- (`vyperTypeSystem$expr_writes_ok (\_. F) (Builtin ann bi args)` by
           (qpat_x_assum `names_builtin bi args` mp_tac >>
            Cases_on `args` >> simp[names_builtin_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
            rename1 `names_builtin bi (arg1 :: rest1)` >>
            Cases_on `arg1` >> simp[names_builtin_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
            Cases_on `rest1` >> simp[names_builtin_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
            rename1 `names_builtin bi (_ :: arg2 :: rest2)` >>
            Cases_on `arg2` >> simp[names_builtin_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
            Cases_on `rest2` >> simp[names_builtin_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
            rename1 `names_builtin bi (_ :: _ :: arg3 :: rest3)` >>
            Cases_on `arg3` >> simp[names_builtin_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
            Cases_on `rest3` >> simp[names_builtin_def,
                vyperTypeSystemTheory.expr_writes_ok_def]) >>
         qpat_assum `!obj idx. copies_subscript_base _ _ _ = _`
           (mp_then Any mp_tac write_free_code_expr_not_value) >>
         disch_then drule_all >> simp[]) >>
     qpat_x_assum `vv_location _ = _` mp_tac >> simp[compile_expr_builtin_dispatch] >>
     pure_once_rewrite_tac[cj 2 exprLoweringTheory.compile_expr_raw_def] >>
     qmatch_goalsub_abbrev_tac `FST res` >>
     Cases_on `res` >> fs[markerTheory.Abbrev_def] >>
     qpat_assum `(_,_) = compile_builtin_dispatch_body _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP builtin_dispatch_not_code o SYM) >> simp[])
  >~ [`vv_location (FST (compile_expr _ _ (TypeBuiltin _ _ _ _) _)) = SOME LocCode`] >-
    (qpat_x_assum `vv_location _ = _` mp_tac >>
     pure_once_rewrite_tac[cj 1 exprLoweringTheory.compile_expr_raw_def] >>
     simp[exprLoweringTheory.compile_expr_body_def, vyperASTTheory.expr_type_def] >>
     pure_once_rewrite_tac[cj 3 exprLoweringTheory.compile_expr_raw_def] >>
     qmatch_goalsub_abbrev_tac `FST res` >>
     Cases_on `res` >> fs[markerTheory.Abbrev_def] >>
     qpat_assum `(_,_) = compile_type_builtin_dispatch_body _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP type_builtin_dispatch_not_code o SYM) >> simp[])
  >~ [`vv_location (FST (compile_expr _ _ (StructLit _ _ _) _)) = SOME LocCode`] >-
    (qpat_x_assum `vv_location _ = _` mp_tac >>
     simp[Once (cj 1 exprLoweringTheory.compile_expr_raw_def),
          exprLoweringTheory.compile_expr_body_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> simp[vv_location_def, mk_ptr_def, base_ptr_def]) >>
  qpat_assum `!obj idx. copies_subscript_base _ _ _ = _`
    (mp_then Any mp_tac write_free_code_expr_not_value) >>
  disch_then match_mp_tac >> simp[vyperTypeSystemTheory.expr_writes_ok_def] >>
  qexistsl_tac [`ty`,`sa`] >> first_assum ACCEPT_TAC
QED

Triviality nonconstant_state_read:
  !mods accs src id.
    MEM (StateRef (src,id)) (nonconstant_reads mods accs) <=>
    MEM (ReadAcc (StateRef (src,id))) accs /\
    !tops. ALOOKUP mods src = SOME tops ==> ~constant_decl id tops
Proof
  recInduct vyperSubscriptOverlapTheory.nonconstant_reads_ind >>
  rw[vyperSubscriptOverlapTheory.nonconstant_reads_def] >> gvs[] >>
  rename1 `ALOOKUP mods owner` >>
  Cases_on `ALOOKUP mods owner` >> gvs[] >>
  all_tac >~ [`if _ then _ else _`]
  >- (IF_CASES_TAC >> Cases_on `src' = owner` >> Cases_on `id' = id` >> gvs[]) >>
  Cases_on `src' = owner` >> Cases_on `id' = id` >> gvs[]
QED

Triviality subscript_reads_object:
  MEM (StateRef (src,id)) (nonconstant_reads mods (expr_accesses mods obj)) ==>
  MEM (StateRef (src,id)) (nonconstant_reads mods (expr_accesses mods (Subscript ann obj idx)))
Proof
  simp[nonconstant_state_read,vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,vyperSubscriptOverlapTheory.reached_functions_def,
       vyperTypeCallGraphTheory.int_calls_expr_def,listTheory.MEM_FLAT,listTheory.MEM_MAP] >>
  metis_tac[]
QED

Triviality pop_base_has_effect:
  !e. base_from_pop e ==> expr_has_effect e
Proof
  completeInduct_on `expr_size e` >> Cases_on `e` >>
  fs[allocLimitsTheory.base_from_pop_def,expr_has_effect_thm] >> strip_tac >>
  qpat_assum `!m. m < _ ==> _` (qspec_then `expr_size e` mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (qspec_then `e` mp_tac) >> simp[]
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
  qpat_assum `contract_inv mods exps ctx cenv cx` (irule_at Any) >>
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
    (gen_tac >> disch_then (fn v =>
       qpat_assum `res = INL child` (fn eq =>
         qpat_assum `!tail. select_result _ _ _ _ _ = _`
           (mp_tac o MATCH_MP select_value_source o
            REWRITE_RULE [eq,v] o Q.SPEC `[]`))) >> simp[]) >>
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
  conj_tac >- (bossLib.gvs []) >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?r. res = INL r /\ _` (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?xs. !tail. _` strip_assume_tac >>
  `!v. child <> Value v` by
    (gen_tac >> disch_then (fn v =>
       qpat_assum `res = INL child` (fn eq =>
         qpat_assum `!tail. select_result _ _ _ _ _ = _`
           (mp_tac o MATCH_MP select_value_source o
            REWRITE_RULE [eq,v] o Q.SPEC `[]`))) >> simp[]) >>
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
     simp[vyperTypeSystemTheory.subscript_type_ok_def,
         vyperTypeSystemTheory.subscript_vtype_def]) >>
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
  rpt conj_tac >> asm_rewrite_tac []
  >- (qpat_assum `copy_old_operand sm _` (ACCEPT_TAC o REWRITE_RULE [copy_old_operand_def]))
  >- (qpat_assum `copy_old_operand st2 _` (ACCEPT_TAC o REWRITE_RULE [copy_old_operand_def]))
  >- decide_tac
  >- (qpat_assum `p.ptr_location = LocCode` (fn loc =>
        qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ st2 = _` (fn compile =>
          simp[NoAsms,vv_location_def,loc] >>
          ACCEPT_TAC (SIMP_RULE (srw_ss())
            [vv_operand_def, word_scale_def, elem_size_in_location_def,
             is_slot_addressed_def, vv_location_def, loc] compile))))
  >- (gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> _`
        (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS))) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qx_genl_tac [`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?r. res = INL r /\ _` (qx_choose_then `child` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?xs. !tail. _` strip_assume_tac >>
  `!v. child <> Value v` by
    (gen_tac >> disch_then (fn v =>
       qpat_assum `res = INL child` (fn eq =>
         qpat_assum `!tail. select_result _ _ _ _ _ = _`
           (mp_tac o MATCH_MP select_value_source o
            REWRITE_RULE [eq,v] o Q.SPEC `[]`))) >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript et e1 e2))
      cenv cx s0 tn0 sf tf` by (drule_all subscript_immutable_kept_readonly >> simp[]) >>
  qexists_tac `child` >> rpt conj_tac >>
  ASSUM_LIST (fn ths => PURE_REWRITE_TAC (map EQT_INTRO ths))
  >~ [`read_result (* sg *)`]
  >- (qpat_x_assum `cenv.ce_is_ctor /\ _ ==> ?v. read_result cx child ee = (INL v,ee) /\ _` mp_tac >>
      qpat_x_assum `!v. child <> Value v`
        (fn th => POP_ASSUM_LIST (K ALL_TAC) >> simp[th, vv_location_def, mk_ptr_def])) >>
  simp[vv_location_def,mk_ptr_def]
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

Resume subscript_unframed_array_vv_full[value]:
  qpat_x_assum `cenv.ce_is_ctor /\ vv_location bvv = SOME LocCode` strip_assume_tac >>
  `?p. bvv = LocatedValue (ArrayT et bd) p /\ p.ptr_location = LocCode` by
    (drule_all_then assume_tac compile_array_vv_type >>
     Cases_on `bvv` >> fs[vv_type_def, vv_location_def]) >>
  `?w. eval_operand (vv_operand bvv) s = SOME w /\
       immutable_holds cenv cx (ArrayT et bd) (Value v) w mid s` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ sa sm s0 mid (Value v) bvv s`
       (mp_tac o cj 3 o REWRITE_RULE [vv_post_def]) >>
     simp[vv_holds_def,vv_operand_def]) >>
  `!obj idx. copies_subscript_base cenv obj idx = subscript_reads_base cx obj idx` by
    (rpt gen_tac >> irule body_inv_copies_subscript_base_mods >>
     qexistsl_tac [`ctx`,`exps`,`mods`,`cenv.ce_module`,`tops`] >> simp[]) >>
  `base_from_pop e1` by
    (qpat_assum `!obj idx. copies_subscript_base _ _ _ = _`
       (mp_then Any mp_tac code_value_from_pop) >>
     disch_then (qspec_then `e1` match_mp_tac) >>
     qexistsl_tac [`ty`,`sa`,`es with gas_obs := gs1`,`v`,`mid`] >> simp[vv_location_def]) >>
  qpat_assum `cenv.ce_is_ctor /\ vv_location bvv = SOME LocCode ==> ?val. _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `base_val` strip_assume_tac) >>
  qpat_x_assum `!rt a. evaluate_type _ (ArrayT et bd) = SOME rt /\ _ ==> _`
    (qspecl_then [`ArrayTV etv bd`,`w`] mp_tac) >>
  impl_tac >- simp[] >>
  `base_val = v` by fs[vyperStateTheory.read_result_def, vyperStateTheory.return_def] >>
  qpat_x_assum `base_val = v` SUBST_ALL_TAC >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?src id off root_ty root_rt. MEM (StateRef (src,id)) _ /\ _`
    (qx_choosel_then [`src`,`id`,`off`,`root_ty`,`root_rt`] strip_assume_tac) >>
  `~MEM (WriteAcc (StateRef (src,id))) (expr_accesses cenv.ce_modules e2)` by
    (`~pop_subscript_overlap cenv.ce_modules e1 e2` by
       (qpat_assum `expr_body_pre_mods mods cenv cx env (Subscript v8 e1 e2) es`
          (mp_tac o cj 4 o REWRITE_RULE [expr_body_pre_mods_def]) >>
        simp[allocLimitsTheory.alloc_limits_expr_def]) >>
     `nonconstant_reads cenv.ce_modules (expr_accesses cenv.ce_modules e1) <> []` by
       (strip_tac >> qpat_x_assum `MEM (StateRef (src,id)) _` mp_tac >> simp[]) >>
     qpat_x_assum `~pop_subscript_overlap _ _ _` mp_tac >>
     simp[allocLimitsTheory.pop_subscript_overlap_def,
          vyperASTTheory.is_ArrayT_def,targetOverlapAccessTheory.any_written_MEM] >>
     strip_tac >> first_x_assum (qspecl_then [`StateRef (src,id)`] mp_tac) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env es` by drule_then ACCEPT_TAC expr_body_pre_mods_inv >>
  qabbrev_tac `H0 = storage_trace_horizon fin.storage_trace` >>
  `dead_lo_ok_mods H0 (DF H0) lo cenv cx` by
    simp[dead_lo_ok_mods_def, GSYM bodyPtrDefsTheory.dead_lo_ok_def] >>
  drule_all_then strip_assume_tac immutableRegionWritePropsTheory.immutable_slot_span_mods >>
  `val_wf (ArrayTV etv bd) v` by
    drule_then ACCEPT_TAC valueTypingMemoryPropsTheory.value_has_type_memory_wf >>
  `!mem. mem_agree_outside tni.t_mem it.vs_memory mem ==>
    val_in_memory (ArrayTV etv bd) v (w2n w) mem` by
    (qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e2) _ _ _ _ _ _`
       (qspecl_then [`src`,`id`,`off`,`root_ty`,`root_rt`] mp_tac o
        REWRITE_RULE [bodyPtrDefsTheory.ctor_immutable_kept_def]) >>
     impl_tac >- simp[] >> strip_tac >>
     qspecl_then [`ArrayTV etv bd`,`v`,`w2n w`,`type_memory_size (ArrayTV etv bd)`,
                  `tn1.t_mem`,`tni.t_mem`,`s.vs_memory`,`it.vs_memory`]
       MATCH_MP_TAC bodyPtrMakeArrayMemoryFrameTheory.robust_val_in_memory_shrinking_frame >>
     simp[exprSimPropsTheory.val_footprint_le] >>
     qpat_assum `mem_bytes_at off _ it.vs_memory = _`
       (mp_then Any mp_tac valueEncodingProofsTheory.mem_bytes_at_agree_window) >>
     disch_then (mp_tac o cj 1) >>
     disch_then (qspecl_then [`w2n w`,`type_memory_size (ArrayTV etv bd)`] mp_tac) >>
     impl_tac >- simp[] >> disch_then (ACCEPT_TAC o SYM)) >>
  `expr_sim_inv_mods mods cenv cx env mid` by
    (irule expr_sim_inv_mods_eval_result >>
     qexistsl_tac [`e1`,`es with gas_obs := gs1`,`INL (Value v)`] >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e2 (mid with gas_obs := gs2)` by
    (`expr_body_pre_mods mods cenv cx env e2 mid` by
       (irule exprSimSubscriptMapTheory.expr_subscript_pre_index_mods >>
        simp[] >> qexistsl_tac [`v8`,`es`,`e1`] >> simp[]) >>
     simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs]) >>
  `expr_sim_inv_mods mods cenv cx env fin` by
    (qpat_assum `expr_body_pre_mods mods cenv cx env e2 (mid with gas_obs := gs2)` (fn pre =>
       qpat_assum `bind (eval_expr cx e2) (read_result cx) (mid with gas_obs := gs2) = (INL key,fin)`
         (ACCEPT_TAC o cj 1 o MATCH_MP (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) o CONJ pre))) >>
  `stmt_state_rel H0 ctx func cenv cx fin it` by
    (qpat_assum `expr_post H0 _ _ _ _ e2 _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o MATCH_MP exprSimWordArgsTheory.expr_post_state)) >>
  `allocas_from lo it /\ lo <= it.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF H0) lo d cenv cx fin Gi tni it`
       (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >> simp[]) >>
  `lo < dimword (:256)` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx fin it`
       (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_alloca_room) >>
     simp[exprLoweringPropsTheory.alloca_room_def,
          wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region it = SOME 0w` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx fin it`
      (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
     simp[loweringStateRelDefsTheory.immutable_base_zero_def]) >>
  `immutable_holds cenv cx (ArrayT et bd) (Value v) w fin it` by
    (`?imms old. ALOOKUP fin.immutables cx.txn.target = SOME imms /\
        FLOOKUP (get_source_immutables src imms) id = SOME (root_rt,old)` by
       (drule expr_sim_inv_mods_env >>
        simp[vyperTypeInvariantsTheory.env_consistent_def] >>
        strip_tac >>
        qpat_x_assum `env_immutables_consistent env cx fin` mp_tac >>
        simp[vyperTypeInvariantsTheory.env_immutables_consistent_def] >>
        strip_tac >> Cases_on `ALOOKUP fin.immutables cx.txn.target` >>
        qpat_x_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty ==> _`
          (drule_then mp_tac) >>
        simp[optionTheory.IS_SOME_EXISTS, vyperStateTheory.get_source_immutables_def] >>
        disch_then (qx_choose_then `entry` assume_tac) >>
        PairCases_on `entry` >> gvs[vyperStateTheory.get_source_immutables_def] >>
        qpat_assum `!src id ty tv v. FLOOKUP env.bare_globals _ = SOME ty /\ _ ==> _`
          (qspecl_then [`src`,`id`,`root_ty`,`entry0`,`entry1`] mp_tac) >> simp[]) >>
     `IS_SOME (ALOOKUP cenv.ce_modules src)` by
       (drule bodyInvCodePropsTheory.contract_inv_cenv_modules >>
        qpat_assum `immutable_region_mods mods src id off _`
          (mp_tac o REWRITE_RULE [bodyInvSplitTheory.immutable_region_mods_def]) >>
        rpt strip_tac >> simp[]) >>
     `(w2n w - off) + off = w2n w` by decide_tac >>
     `off + type_memory_size root_rt < dimword (:256)` by decide_tac >>
     pure_rewrite_tac [immutable_holds_def] >>
     qexistsl_tac [`src`,`id`,`off`,`root_rt`,`old`,`w2n w - off`,`ArrayTV etv bd`,`v`] >>
     simp[vyperStateTheory.read_result_def,vyperStateTheory.return_def] >>
     disj2_tac >>
     qexists_tac `0w` >>
     Cases_on `cenv.ce_imm_alloca` >> simp[] >>
     qpat_assum `!mem. mem_agree_outside tni.t_mem it.vs_memory mem ==> _`
       (qspec_then `it.vs_memory` mp_tac) >>
     simp[bodyPtrDefsTheory.mem_agree_outside_def,wordsTheory.WORD_ADD_0]) >>
  `?av. v = ArrayV av` by
    (qpat_x_assum `value_has_type (ArrayTV _ _) v` mp_tac >>
     Cases_on `v` >> simp[vyperTypingTheory.value_has_type_inv]) >>
  qpat_x_assum `v = ArrayV av` SUBST_ALL_TAC >>
  `v8 = et` by
    (drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def,
         vyperTypeSystemTheory.subscript_vtype_def]) >>
  qpat_x_assum `v8 = et` SUBST_ALL_TAC >>
  `loc = LocCode` by fs[vv_location_def] >>
  qpat_x_assum `loc = LocCode` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac unframed_array_marked_index_typed >>
  drule_all_then strip_assume_tac int_index_post_view >>
  `is_word_type (expr_type e2)` by
    (qpat_assum `is_int_type (expr_type e2)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `expr_type e2` >> simp[vyperTypeSystemTheory.is_int_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     simp[vyperTypeSystemTheory.is_int_type_def,is_word_type_def]) >>
  `type_memory_bytes cenv et = type_memory_size etv` by
    (irule unframed_array_linked_element_size >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qabbrev_tac `cnt = array_length (ArrayTV etv bd) av` >>
  `cnt < dimword (:256)` by
    (simp[Abbr `cnt`] >> drule_all targetSubscriptMemoryTheory.target_memory_array_length_bound >> simp[]) >>
  `valid_index (ArrayTV etv bd) av i <=> idx_in_range (is_signed_type (expr_type e2)) iw (n2w cnt)` by
    (unabbrev_all_tac >> irule exprSimSubscriptArraySuffixTheory.array_index_word_bounds >> simp[]) >>
  qabbrev_tac `dyn = case bd of Fixed _ => F | Dynamic _ => T` >>
  `compile_array_subscript (vv_operand bvv) iop dyn (if dyn then 0 else cnt) 32
      (type_memory_size etv) (is_signed_type (expr_type e2))
      (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocCode) st2 = (dst,sb)` by
    (Cases_on `bd` >> fs[Abbr `dyn`, Abbr `cnt`, word_scale_def, elem_size_in_location_def,
      is_slot_addressed_def, vyperValueOperationTheory.array_length_def] >>
     qpat_assum `value_has_type (ArrayTV etv _) (ArrayV av)` mp_tac >>
     Cases_on `av` >>
     simp[NoAsms, vyperTypingTheory.value_has_type_inv, vyperValueOperationTheory.array_length_def] >>
     strip_tac >> first_assum ACCEPT_TAC)
  >>
  suspend "value_code_run"
QED

Resume subscript_unframed_array_vv_full[value_code_run]:
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          ?x sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var x) sz)` by
    (qpat_assum `expr_sim_inv_mods mods cenv cx env es` mp_tac >>
     simp[NoAsms,expr_sim_inv_mods_def]) >>
  `!l. vv_operand bvv <> Label l` by
    (qpat_assum `bvv = LocatedValue _ p` SUBST_ALL_TAC >> qx_gen_tac `lab` >>
     qpat_assum `compile_expr cenv ty e1 sa = _`
       (mp_then Any mp_tac compile_array_pointer_not_label) >>
     disch_then (qspecl_then [`et`,`env`,`bd`,`lab`] mp_tac) >>
     impl_tac >-
       (reverse (rpt conj_tac)
        >- (disj2_tac >> first_assum ACCEPT_TAC) >>
        first_assum ACCEPT_TAC) >>
     simp[NoAsms,vv_operand_def]) >>
  `well_typed_expr env e2` by
    (qpat_assum `expr_body_pre_mods mods cenv cx env e2 _`
       (ACCEPT_TAC o MATCH_MP expr_body_pre_mods_well_typed)) >>
  drule_all_then assume_tac lower_compile_expr_not_label >>
  `copy_old_operand sm (vv_operand bvv)` by
    (qpat_assum `compile_expr cenv ty e1 sa = _`
       (mp_then Any mp_tac (cj 1 compiler_compile_var)) >>
     simp[copy_old_operand_def]) >>
  `copy_old_operand st2 (vv_operand bvv)` by
    (irule copy_old_operand_mono >> qexists_tac `sm` >> simp[]) >>
  `copy_old_operand st2 iop` by
    (qpat_assum `lower_value compile_expr cenv ty e2 sm = _`
       (mp_then Any mp_tac compile_lower_value_var) >> simp[copy_old_operand_def]) >>
  `op_taint tn1 (vv_operand bvv) = {} /\ op_prov G1 (vv_operand bvv) = NONE` by
    fs[bodyPtrDefsTheory.ptr_vv_ok_def, vv_operand_def] >>
  `wb_frame cenv mid fin sm s it` by
    (qpat_assum `expr_post H0 _ _ _ _ e2 mid sm st2 s fin key iop it`
       (ACCEPT_TAC o MATCH_MP exprSimWordArgsTheory.expr_post_frame)) >>
  `eval_operand (vv_operand bvv) it = SOME w /\
    op_taint tni (vv_operand bvv) = {} /\ op_prov Gi (vv_operand bvv) = NONE` by
    (qpat_assum `eval_operand (vv_operand bvv) s = SOME w` mp_tac >>
     qpat_assum `op_taint tn1 (vv_operand bvv) = {}` mp_tac >>
     qpat_assum `op_prov G1 (vv_operand bvv) = NONE` mp_tac >>
     qpat_assum `copy_old_operand sm (vv_operand bvv)` mp_tac >>
     qpat_assum `wb_frame cenv mid fin sm s it`
       (mp_tac o cj 1 o REWRITE_RULE [wb_frame_def]) >>
     qpat_assum `ghost_kept_at lo cenv mid sm G1 tn1 s Gi tni`
       (mp_tac o cj 1 o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
     Cases_on `vv_operand bvv` >>
     simp[NoAsms,copy_old_operand_def,venomStateTheory.eval_operand_def,
          ptrDisciplineTheory.op_taint_def,ptrDisciplineTheory.op_prov_def] >>
     all_tac >~ [`!l. Label _ <> Label l`]
     >- (rename1 `vv_operand bvv = Label lab` >>
         qpat_assum `!l. Label lab <> Label l` (qspec_then `lab` (mp_tac o REWRITE_RULE [])) >>
         simp[NoAsms]) >>
     rpt strip_tac >>
     asm_rewrite_tac [] >>
     qpat_assum `!x. not_fresh_at sm x ==> _` (drule_then strip_assume_tac) >>
     simp[]) >>
  `post_value_type cenv e2 = expr_type e2` by simp[post_value_type_word] >>
  `op_taint tni iop = {} /\ op_prov Gi iop = NONE` by
    fs[bodyPtrDefsTheory.ptr_val_ok_def] >>
  `dyn ==> immutable_copy_read cenv.ce_is_ctor w it = n2w cnt /\
    w2n w + 32 <= lo /\ mem_word_taint tni.t_mem (w2n w) = {} /\
    (!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region it = SOME 0w /\
         copy_old_operand st2 region /\ op_taint tni region = {} /\ op_prov Gi region = NONE)` by
    (Cases_on `bd` >> simp[Abbr `dyn`,Abbr `cnt`] >>
     `read_result cx (Value (ArrayV av)) fin = (INL (ArrayV av),fin)` by
       simp[vyperStateTheory.read_result_def,vyperStateTheory.return_def] >>
     `cenv.ce_is_ctor ==> w2n w + type_memory_size (ArrayTV etv (Dynamic n)) <= lo /\
       !mem. mem_agree_outside tni.t_mem it.vs_memory mem ==>
             val_in_memory (ArrayTV etv (Dynamic n)) (ArrayV av) (w2n w) mem` by simp[] >>
     drule_all current_immutable_dynamic_header >>
     simp[vyperStateTheory.read_result_def,vyperStateTheory.return_def] >>
     strip_tac >> simp[] >> qx_gen_tac `region` >> strip_tac >>
     `lo <> 0` by decide_tac >>
     Cases_on `region` >> simp[copy_old_operand_def,ptrDisciplineTheory.op_taint_def,
                                 ptrDisciplineTheory.op_prov_def] >>
     rename1 `cenv.ce_imm_alloca = SOME (Var x)` >>
     conj_tac
     >- (irule exprLoweringPropsTheory.local_ptrs_reserved_imm_base >>
         qexists_tac `cenv` >> simp[]) >>
     qpat_assum `ghost_inv_at (DF H0) lo d cenv cx fin Gi tni it`
       (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >>
     strip_tac >> qpat_assum `!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> _`
       (qspec_then `x` mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[NoAsms,ptrDisciplineTheory.op_taint_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp it` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx fin it`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `eval_operand iop it = SOME (n2w (w2n iw))` by simp[] >>
  qpat_x_assum `eval_operand iop it = SOME iw` kall_tac >>
  `!l. vv_operand bvv <> Label l /\ iop <> Label l` by simp[] >>
  `dyn ==> immutable_copy_read cenv.ce_is_ctor w it = n2w cnt /\
    (cenv.ce_is_ctor ==> w2n w + 32 <= lo /\ mem_word_taint tni.t_mem (w2n w) = {} /\
      (!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region it = SOME 0w /\
        copy_old_operand st2 region /\ op_taint tni region = {} /\ op_prov Gi region = NONE)) /\
    (~cenv.ce_is_ctor ==> w2n w <= LENGTH it.vs_data_section)` by simp[] >>
  drule_all live_code_select_joint >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choosel_then [`Gf`,`tnf`,`q`] (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
  Cases_on `idx_in_range (is_signed_type (expr_type e2)) iw (n2w cnt)`
  >- suspend "value_code_valid" >>
  suspend "value_code_invalid"
QED

Resume subscript_unframed_array_vv_full[value_code_invalid]:
  `~valid_index (ArrayTV etv bd) av i` by
    (qpat_assum `valid_index _ _ _ <=> idx_in_range _ _ _` SUBST1_TAC >>
     first_assum ACCEPT_TAC) >>
  `evaluate_subscripts (ArrayTV etv bd) (ArrayV av) [ValueSubscript (IntV i)] =
     INR (RuntimeError "evaluate_subscripts array_index")` by
    (irule exprSimSubscriptArraySourceTheory.evaluate_array_subscript_oob >>
     simp[] >> rpt strip_tac >> Cases_on `bd` >> simp[] >>
     qpat_assum `value_has_type (ArrayTV etv _) (ArrayV av)` mp_tac >>
     qpat_assum `av = SArrayV _` (fn th => simp[NoAsms,th,vyperTypingTheory.value_has_type_def])) >>
  qpat_x_assum `i = if _ then _ else _` kall_tac >>
  qpat_x_assum `key = IntV i` SUBST_ALL_TAC >>
  irule gasOutcomeFullIntroModsTheory.gas_outcome_full_mods_intro >>
  qexistsl_tac [`Gf`,`fin`,`[]`,`Abort Revert_abort q`,
            `INR (Error (RuntimeError "evaluate_subscripts array_index"))`,`tnf`] >>
  conj_tac
  >- (gen_tac >>
      qpat_assum `evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd)`
        (fn th => simp[NoAsms,MATCH_MP select_value_result th,gasSummaryTheory.gas_explicit_def]) >>
      qpat_assum `evaluate_subscripts (ArrayTV etv bd) (ArrayV av) _ = INR _`
        (fn th => simp[NoAsms,th,vyperStateTheory.bind_def,
             vyperStateTheory.lift_sum_def,vyperStateTheory.raise_def])) >>
  conj_tac >- (gen_tac >> strip_tac >>
    conj_tac
    >- (qpat_assum `!D. gas_origin_ptr_path (D,_,_,_,_,_) _ _ _`
          (qspec_then `DF H` mp_tac) >>
        qpat_assum `~idx_in_range _ _ _` (fn th => simp[NoAsms,th])) >>
    simp[NoAsms,fragExecTheory.exit_result_def,exprSimDefsTheory.expr_exit_def,
         exprSimDefsTheory.halt_exit_def]) >>
  first_assum ACCEPT_TAC
QED

Resume subscript_unframed_array_vv_full[value_code_valid]:
  `valid_index (ArrayTV etv bd) av i` by
    (qpat_assum `valid_index _ _ _ <=> idx_in_range _ _ _` SUBST1_TAC >>
     first_assum ACCEPT_TAC) >>
  `Num i = w2n iw` by
    (`0 <= i` by (qpat_assum `valid_index (ArrayTV etv bd) av i`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [vyperArrayTheory.valid_index_def])) >>
     qpat_assum `0 <= i` mp_tac >>
     qpat_assum `i = if _ then _ else _` SUBST1_TAC >>
     Cases_on `is_signed_type (expr_type e2)` >> asm_rewrite_tac [] >>
     simp[NoAsms,Once EQ_SYM_EQ,overflowElimHelpersTheory.nonneg_w2i_eq_w2n]) >>
  qpat_x_assum `i = if _ then _ else _` kall_tac >>
  drule_then (qx_choose_then `child_val` assume_tac)
    (REWRITE_RULE [optionTheory.IS_SOME_EXISTS] vyperArrayTheory.array_index_valid) >>
  qpat_assum `idx_in_range _ _ _ ==> _` (drule_then strip_assume_tac) >>
  qabbrev_tac `j = (case bd of Fixed _ => 0 | Dynamic _ => 32) + Num i * type_memory_size etv` >>
  `eval_operand dst q = SOME (w + n2w j)` by
    (Cases_on `bd` >> fs[Abbr `j`,Abbr `dyn`, IgnAsm `i = _`]) >>
  `sub_layout (ArrayTV etv bd) (ArrayV av) j etv child_val` by
    (`sub_layout (ArrayTV etv bd) (ArrayV av) 0 (ArrayTV etv bd) (ArrayV av)` by simp[sub_layout_def] >>
     drule_all exprSimSubscriptArrayFramedTheory.sub_layout_array_element >> simp[Abbr `j`]) >>
  `value_has_type etv child_val` by
    (`well_formed_type_value etv` by
       drule_then ACCEPT_TAC vyperTypeValuesTheory.evaluate_type_well_formed_type_value >>
     irule vyperAssignPreservesTypeTheory.array_index_has_type >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`av`,`bd`,`i`,`ArrayTV etv bd`] >> simp[]) >>
  `j + type_memory_size etv <= type_memory_size (ArrayTV etv bd)` by
    (qpat_assum `sub_layout _ _ j etv child_val`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [sub_layout_def])) >>
  `w2n (w + n2w j) = w2n w + j` by
    (irule exprSimAttributePropsTheory.field_ptr_w2n >>
     qexistsl_tac [`type_memory_size etv`,`type_memory_size (ArrayTV etv bd)`] >>
     simp[] >> decide_tac) >>
  `!mem. mem_agree_outside tnf.t_mem q.vs_memory mem ==>
     val_in_memory etv child_val (w2n (w + n2w j)) mem` by
    (qpat_assum `sub_layout _ _ j etv child_val`
       (mp_tac o cj 2 o REWRITE_RULE [sub_layout_def]) >>
     disch_then (qspec_then `w2n w` assume_tac) >>
     asm_rewrite_tac [] >> gen_tac >> disch_tac >>
     qpat_assum `!mem. val_in_memory (ArrayTV etv bd) _ _ mem ==> _` irule >>
     qpat_assum `!mem. mem_agree_outside tni.t_mem it.vs_memory mem ==> _`
       (drule_then ACCEPT_TAC)) >>
  `stmt_state_rel H0 ctx func cenv cx fin q` by
    (qpat_assum `!H cenv cx es. stmt_state_rel H ctx func cenv cx es it /\ _ ==> _`
       (irule o Q.SPECL [`H0`,`cenv`,`cx`,`fin`]) >> simp[]) >>
  `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region q = SOME 0w` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx fin q`
      (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
     simp[loweringStateRelDefsTheory.immutable_base_zero_def]) >>
  `immutable_holds cenv cx (ArrayT et bd) (Value (ArrayV av)) w fin q` by
    (mp_tac (Q.INST [`s` |-> `it`,`s'` |-> `q`,`t` |-> `ArrayT et bd`,
       `tv` |-> `Value (ArrayV av)`,`es` |-> `fin`] exprSimPropsTheory.immutable_holds_memory_cong) >>
     impl_tac >-
       (conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
        qpat_assum `stmt_state_rel H0 ctx func cenv cx fin it`
          (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
        simp[loweringStateRelDefsTheory.immutable_base_zero_def]) >>
     simp[]) >>
  `immutable_holds cenv cx et (Value child_val) (w + n2w j) fin q` by
    (mp_tac (Q.SPECL [`cenv`,`cx`,`ArrayT et bd`,`Value (ArrayV av)`,`w`,`fin`,`q`,
        `ArrayTV etv bd`,`ArrayV av`,`j`,`et`,`etv`,`child_val`,`Value child_val`]
       exprSimPropsTheory.immutable_holds_sub) >>
     impl_tac >-
       (simp[vyperStateTheory.read_result_def,vyperStateTheory.return_def] >>
        disj2_tac >> Cases_on `cenv.ce_imm_alloca` >> simp[wordsTheory.WORD_ADD_0] >> decide_tac) >>
     simp[NoAsms]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `eval_expr cx e1 _ = _`
       (mp_then Any mp_tac vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom) >> simp[]) >>
  `wb_frame cenv es mid sa s0 s` by
    (qpat_assum `vv_post H0 _ _ _ _ e1 es sa sm s0 mid _ bvv s` mp_tac >>
     simp[NoAsms,vv_post_def,wb_frame_def] >> strip_tac >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Gi tni` by
    (drule_all wordArgsPtrTheory.ghost_kept_at_wb_trans >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x it /\
     FLOOKUP Gf x = FLOOKUP Gi x /\ op_taint tnf (Var x) = op_taint tni (Var x)` by
    (gen_tac >> disch_tac >> qpat_assum `!v. not_fresh_at st2 v ==> _` irule >>
     irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[] >> decide_tac) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Gf tnf` by
    (irule bodyFullUnwrapRunTheory.ghost_kept_at_clean_suffix >>
     qexistsl_tac [`Gi`,`tni`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript et e1 e2)) cenv cx s0 tn0 q tnf` by
    (irule subscript_immutable_kept_readonly >> qexistsl_tac [`tni`,`it`] >> simp[] >>
     irule bodyFullSubscriptCapturedPlaceTheory.subscript_ctor_immutable_kept >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  `expr_has_effect e1` by drule_then ACCEPT_TAC pop_base_has_effect >>
  `MEM (StateRef (src,id)) (nonconstant_reads cenv.ce_modules
       (expr_accesses cenv.ce_modules (Subscript et e1 e2)))` by
    (irule subscript_reads_object >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `key = IntV i` SUBST_ALL_TAC >>
  qpat_assum `idx_in_range _ _ _` (fn ok =>
    qpat_x_assum `!D. gas_origin_ptr_path (D,_,_,_,_,_) _ _ _` (assume_tac o REWRITE_RULE [ok])) >>
  irule gasOutcomeFullIntroModsTheory.gas_outcome_full_mods_intro >>
  qexistsl_tac [`Gf`,`fin`,`[]`,`OK q`,`INL (Value child_val)`,`tnf`] >>
  conj_tac
  >- (gen_tac >>
      qpat_assum `evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd)`
        (fn th => simp[NoAsms,MATCH_MP select_value_result th,gasSummaryTheory.gas_explicit_def]) >>
      qpat_assum `array_index (ArrayTV etv bd) av i = SOME child_val`
        (fn th => simp[NoAsms,th,vyperStateTheory.evaluate_subscripts_def,
             vyperStateTheory.bind_def,vyperStateTheory.lift_sum_def,vyperStateTheory.return_def])) >>
  conj_tac >- (qx_gen_tac `H` >> disch_tac >> suspend "value_code_post") >>
  first_assum ACCEPT_TAC
QED

Resume subscript_unframed_array_vv_full[value_code_post]:
  conj_tac
  >- (qpat_assum `!D. gas_origin_ptr_path (D,_,_,_,_,_) _ _ _`
        (qspec_then `DF H` mp_tac) >> simp[NoAsms]) >>
  `fin with gas_obs := [] = fin` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  simp[NoAsms,fragExecTheory.exit_result_def,exprSimDefsTheory.halt_exit_def] >>
  qpat_assum `fin with gas_obs := [] = fin` SUBST1_TAC >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `stmt_state_rel H ctx func cenv cx fin it` by
    (qpat_assum `expr_post H _ _ _ _ e2 _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o MATCH_MP exprSimWordArgsTheory.expr_post_state)) >>
  `stmt_state_rel H ctx func cenv cx fin q` by
    (qpat_assum `!H cenv cx es. stmt_state_rel H ctx func cenv cx es it /\ _ ==> _`
       (irule o Q.SPECL [`H`,`cenv`,`cx`,`fin`]) >> simp[]) >>
  `expr_post H ctx func cenv cx e2 mid sm st2 s fin (IntV i) iop q` by
    (irule exprSimSubscriptArrayEndpointTheory.word_expr_post_readonly_tail >>
     simp[] >> qexistsl_tac [`it`,`st2`] >> fs[copy_old_operand_def] >>
     rpt strip_tac >> qpat_assum `!v. not_fresh_at st2 v ==> _` (drule_then strip_assume_tac) >>
     simp[]) >>
  `wb_frame cenv es fin sa s0 q` by
    (qpat_assum `expr_post H ctx func cenv cx e2 mid sm st2 s fin _ iop q`
       (assume_tac o MATCH_MP exprSimWordArgsTheory.expr_post_frame) >>
     drule_all exprSimWordArgsTheory.wb_frame_trans >> simp[]) >>
  `alloca_history func q` by
    (qpat_assum `!D. gas_origin_ptr_path (D,_,_,_,_,_) _ _ _` (qspec_then `DF H` assume_tac) >>
     `alloca_inv it` by
       (qpat_assum `stmt_state_rel H ctx func cenv cx fin it`
          (ACCEPT_TAC o cj 2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)) >>
     drule_all_then ACCEPT_TAC bodyFullPathHistoryTheory.body_full_path_alloca_history) >>
  `ghost_sites_placed ctx Gf q` by
    (qpat_assum `idx_in_range _ _ _ /\ ghost_sites_placed ctx Gi it ==> ghost_sites_placed ctx Gf q`
       irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ghost_inv_at (DF H) lo d cenv cx fin Gf tnf q` by
    (irule bodyFullGhostFrameTheory.ghost_inv_at_exterior_frame >>
     qexistsl_tac [`Gi`,`fin`,`it`,`sa`,`tni`] >> simp[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp q` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx fin q`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `storage_well_formed_on cx fin (FST H)` by
    (qpat_assum `expr_post H _ _ _ _ e2 _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms,expr_post_def]) >>
  `expr_has_effect (Subscript et e1 e2)` by
    (qpat_assum `expr_has_effect e1` (fn th => simp[NoAsms,Once expr_has_effect_thm,th])) >>
  conj_tac
  >- (irule exprSimHashTheory.vv_post_frame_intro >>
      qpat_assum `expr_has_effect (Subscript et e1 e2)` (fn th =>
        simp[NoAsms,th,vv_holds_def,vv_at_def,vv_place_ptr_def,mk_ptr_def,
             post_value_type_def,vyperASTTheory.expr_type_def]) >>
      rpt conj_tac >> asm_rewrite_tac [] >>
      qexists_tac `w + n2w j` >> simp[NoAsms] >> first_assum ACCEPT_TAC) >>
  simp[NoAsms,vv_location_def,vv_operand_def,mk_ptr_def,exprSimMemDefsTheory.vv_store_bound_nonmem,
       vv_own_def,bodyPtrDefsTheory.ptr_vv_ok_def,vyperASTTheory.expr_type_def,
       vyperStateTheory.read_result_def,vyperStateTheory.return_def] >>
  asm_rewrite_tac [] >>
  `s0.vs_alloca_next <= it.vs_alloca_next` by decide_tac >>
  asm_rewrite_tac [] >> simp[NoAsms] >>
  rpt conj_tac
  >- (asm_rewrite_tac [] >> decide_tac)
  >- (qpat_x_assum `!mem. mem_agree_outside tnf.t_mem q.vs_memory mem ==>
         val_in_memory etv child_val (w2n (w + n2w j)) mem` mp_tac >>
      asm_rewrite_tac [] >> simp[NoAsms]) >>
  qexistsl_tac [`src`,`id`,`off`,`root_ty`,`root_rt`] >>
  asm_rewrite_tac [] >> decide_tac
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
      drule_all_then (map_every assume_tac o CONJUNCTS)
        (REWRITE_RULE [post_eq,ty_eq]
           (Q.INST [`ce` |-> `cenv`,`obj` |-> `e1`] subscript_value_array_index_view)))) >>
  qpat_x_assum `?addr. eval_operand (vv_operand bvv) s = SOME addr /\ _` strip_assume_tac >>
  `loc = LocMemory` by metis_tac[] >>
  qpat_x_assum `loc = LocMemory` SUBST_ALL_TAC >>
  `v8 = et` by
    (drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def,
         vyperTypeSystemTheory.subscript_vtype_def]) >>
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
  `vv_at cenv cx (ArrayT et bd) sa st2 fin (Value v)
      (LocatedValue (ArrayT et bd) (mk_ptr (vv_operand bvv) LocMemory)) it` by
    (irule exprSimVVFrameTheory.vv_at_vars_frame >>
     qexistsl [`it`,`sm`] >> simp[mk_ptr_def, vv_operand_def, vv_refs_def]) >>
  Q.SUBGOAL_THEN
    `vv_own cenv cx (ArrayT et bd) sa st2 fin (Value v)
      (LocatedValue (ArrayT et bd) (mk_ptr (vv_operand bvv) LocMemory)) it \/
    (~vyperTypeSystem$expr_writes_ok (\_. F) e1 /\
     vv_detached_local cenv cx (ArrayT et bd) fin v
      (LocatedValue (ArrayT et bd) (mk_ptr (vv_operand bvv) LocMemory)) it)` ASSUME_TAC
  >- (qpat_assum `vv_own _ _ _ _ sm fin _ _ it \/ _` strip_assume_tac
     >- (disj1_tac >> irule exprSimVVFrameTheory.vv_own_alloc_mono_frame >>
         qexistsl [`it`,`sm`] >> simp[]) >>
     simp[]) >>
  suspend "value_frames"
QED

val array_select_code_facts_tac =
  `exprLoweringProps$ci_mono st2 sb` by
    (qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ st2 = (dst,sb)`
       (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o
        Q.AP_TERM `SND : operand # compile_state -> compile_state`) >>
     irule exprLoweringPropsTheory.ci_mono_compile_array_subscript >>
     simp[exprLoweringPropsTheory.ci_mono_compile_ptr_load]) >>
  `cs_extends st2 sb` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `EVERY (\i. i.inst_opcode <> PARAM) (loweringShapeDefs$added_insts st2 sb)` by
    drule_then ACCEPT_TAC array_subscript_ptr_load_no_param;

fun array_select_placement_tac from =
  `ghost_sites_placed ctx Gf sf` by
    (qpat_assum `gas_origin_ptr_path _ (_,Gi,tni) _ (OK sf,Gf,tf)` (fn path =>
       qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
         mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           (Q.INST [`sa` |-> from,`sb` |-> `sb`]
             bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment)) path) inv))) >>
     disch_then (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC);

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
  `alloca_inv it` by
    (qpat_assum `stmt_state_rel _ ctx func cenv cx fin it`
       (ACCEPT_TAC o cj 2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)) >>
  array_select_code_facts_tac >>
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
  suspend "value_fixed_select"
QED

Resume subscript_unframed_array_vv_full[value_fixed_select]:
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def] >>
  irule bodyFullIfExpReachTheory.gas_outcome_full_post_path >>
  irule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`)
    (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                           post_value_type_def]
       (Q.INST [`allow_detached` |-> `T`] subscript_fixed_memory_select_full)) >>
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
      irule (REWRITE_RULE [valueEncodingTheory.type_memory_size_def]
        (Q.INST [`bd` |-> `Fixed n`, `tv` |-> `etv`]
          (INST_TYPE [alpha |-> ``:256``] subscript_array_value_frontier))) >>
      qpat_assum `vv_at _ _ _ _ st2 fin _ _ it` (irule_at Any) >>
      qexistsl [`func`,`ctx`,`storage_trace_horizon fin.storage_trace`] >>
      simp[])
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
  qx_genl_tac [`marks`,`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `child` (map_every assume_tac o CONJUNCTS))) >>
  array_select_placement_tac `st2` >>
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
  suspend "value_dynamic_select"
QED

Resume subscript_unframed_array_vv_full[value_dynamic_select]:
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def] >>
  irule bodyFullIfExpReachTheory.gas_outcome_full_post_path >>
  irule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`)
    (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def, post_value_type_def]
      (Q.INST [`allow_detached` |-> `T`, `ce` |-> `cenv`, `obj` |-> `e1`,
        `es` |-> `es`, `s0` |-> `s0`, `sa` |-> `sa`, `sb` |-> `sb`,
        `G0` |-> `G0`, `tn0` |-> `tn0`, `d` |-> `d`, `dst` |-> `dst`,
        `a` |-> `addr`, `b` |-> `b`, `sz` |-> `sz`, `bop` |-> `vv_operand bvv`,
        `bt` |-> `ArrayT et (Dynamic n)`, `cnt` |-> `0`, `iop` |-> `iop`,
        `sn` |-> `st2`, `sm` |-> `st2`] subscript_dynamic_value_select_full)) >>
  simp[GSYM mk_ptr_def, ptrDisciplineTheory.op_prov_def] >>
  qexistsl [`tn0`,`sz`,`st2`,`sb`,`sa`,`s0`,`n`,`iop`,`es`,`e1`,
    `dst`,`d`,`cenv`,`bvv`,`b`,`addr`,`G0`] >>
  simp[GSYM mk_ptr_def] >>
  rpt conj_tac
  >- (`n < dimword (:256)` by
        metis_tac[typedArrayLoopValuesTheory.evaluate_type_dynarray_count_bound] >>
      decide_tac)
  >- (qpat_assum `op_prov Gi iop = NONE` (ACCEPT_TAC o REWRITE_RULE [ptrDisciplineTheory.op_prov_def]))
  >- (qpat_assum `w2n addr + type_memory_size (ArrayTV _ (Dynamic _)) < _` mp_tac >>
      rewrite_tac[valueEncodingTheory.type_memory_size_def] >> decide_tac)
  >- (`w2n addr + type_memory_size (ArrayTV etv (Dynamic n)) <= it.vs_alloca_next`
        suffices_by (rewrite_tac[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
      irule (INST_TYPE [alpha |-> ``:256``] subscript_array_value_frontier) >>
      qpat_assum `vv_at _ _ _ _ st2 fin _ _ it` (irule_at Any) >>
      qexistsl [`func`,`ctx`,`storage_trace_horizon fin.storage_trace`] >>
      simp[valueEncodingTheory.type_memory_size_def])
  >- (gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> _`
        (drule_then (map_every assume_tac o CONJUNCTS)) >>
      qpat_assum `expr_post H _ _ _ _ e2 mid _ _ _ fin _ _ _`
        (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >> simp[]) >>
  qx_genl_tac [`marks`,`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `child` (map_every assume_tac o CONJUNCTS))) >>
  array_select_placement_tac `st2` >>
  qexists_tac `child` >> simp[]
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
  `ghost_sites_placed ctx Gc u` by
    (`alloca_inv s` by
       (qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
          (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
        (impl_tac >- fs[storage_trace_domain_def]) >>
        disch_then (ACCEPT_TAC o cj 2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o
                    cj 1 o REWRITE_RULE [vv_post_def] o cj 1)) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (loweringShapeDefs$added_insts sm sc)` by
       (rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
        mp_tac (Q.INST [`P` |-> `\opc. opc <> PARAM`, `allow_params` |-> `F`,
          `prefix_len` |-> `LENGTH (state_insts sm)`, `ce` |-> `cenv`,
          `copy` |-> `T`, `vv` |-> `bvv`, `st` |-> `sm`]
          ctorCallFreeValuesTheory.opcode_every_snapshot_vv) >>
        simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
     `cs_extends sm sc` by
       (mp_tac (Q.SPECL [`cenv`, `T`, `bvv`, `sm`]
          exprLoweringPropsTheory.ci_mono_compile_snapshot_vv) >>
        simp[exprLoweringPropsTheory.ci_mono_def]) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path _ (s,G1,tn1) [] (OK u,Gc,tnc) /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     (impl_tac >- fs[storage_trace_domain_def]) >>
     disch_then (assume_tac o cj 1) >>
     irule bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment >>
     qpat_assum `gas_origin_ptr_path _ (s,G1,tn1) [] (OK u,Gc,tnc)` (irule_at Any) >>
     qpat_assum `contract_inv mods exps ctx cenv cx` (irule_at Any) >>
     qpat_assum `cs_extends sm sc` (irule_at Any) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`u`,`Gc`,`tnc`,`q`,`w`,`atv`] >> simp[]
QED

Resume subscript_unframed_array_vv_full[copied_select]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `T ==> _` (strip_assume_tac o REWRITE_RULE []) >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `v8 = et` by
    (drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def,
         vyperTypeSystemTheory.subscript_vtype_def]) >>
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
     irule exprSimVVFrameTheory.vv_own_alloc_mono_frame >>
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
    (irule exprSimIfExpCompatTheory.nonbytes_evaluated_val_footprint >>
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
  `alloca_inv z` by
    (qpat_assum `stmt_state_rel _ ctx func cenv cx fin z`
       (ACCEPT_TAC o cj 2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (loweringShapeDefs$added_insts si sb)` by
    drule_then ACCEPT_TAC array_subscript_ptr_load_no_param >>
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
  irule bodyFullIfExpReachTheory.gas_outcome_full_post_path >>
  irule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`)
    (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                           post_value_type_def]
       (Q.INST [`allow_detached` |-> `F`] subscript_fixed_memory_select_full)) >>
  simp[] >>
  qexistsl_tac [`word_scale LocMemory`,`w`,`tn0`,`ArrayT et (Fixed n)`,
    `si`,`sb`,`sa`,`s0`,`e1`,`compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory`,
    `iop`,`es`,`dst`,`d`,`cenv`,`Var q`,`G0`] >>
  fs[GSYM mk_ptr_def, elem_size_in_location_def, is_slot_addressed_def,
     vyperStateTheory.read_result_def, vyperStateTheory.return_def,
     valueEncodingTheory.type_memory_size_def] >>
  qx_genl_tac [`marks`,`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `child` (map_every assume_tac o CONJUNCTS))) >>
  array_select_placement_tac `si` >>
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
  irule bodyFullIfExpReachTheory.gas_outcome_full_post_path >>
  irule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`) (SIMP_RULE (srw_ss()) [mk_ptr_def, vv_location_def, vv_operand_def,
                               post_value_type_def]
       (Q.INST [`allow_detached` |-> `F`] subscript_dynamic_value_select_refs_full)) >>
  simp[] >>
  qexistsl [`tn0`,`psz`,`si`,`si`,`sb`,`sa`,`s0`,`[Var q;iop;Lit 1w]`,`e1`,
    `iop`,`es`,`dst`,`d`,`0`,`cenv`,`ArrayT et (Dynamic n)`,`Var q`,`b`,`w`,`G0`] >>
  fs[GSYM mk_ptr_def, elem_size_in_location_def, is_slot_addressed_def, word_scale_def,
     valueEncodingTheory.type_memory_size_def, venomStateTheory.eval_operand_def] >>
  qx_genl_tac [`marks`,`H`,`res`,`ee`,`Gf`,`tf`,`sf`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `child` (map_every assume_tac o CONJUNCTS))) >>
  array_select_placement_tac `si` >>
  qexists_tac `child` >> simp[]
QED

Finalise subscript_unframed_array_vv_full
