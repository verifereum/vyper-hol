(* A ternary at the joint judgments, on finite horizons: the condition's
   value, the JNZ into the selected arm's block, the arm (no copy, a
   bytestring widening copy, or a widened internal call's typed copy), the
   ASSIGN and the JMP.  The value judgment follows from the vv judgment by
   expr_sim_full_of_vv (bodyFullOfVV).

   The helper lemmas the arm steps take as premises are discharged here:
   the generic ALLOCA/bytestring ones from bodyFullAllocGeneric, the joint
   typed copy from typedCopyOriginPtr.

 *
 * TOP-LEVEL:
 *   ifexp_expr_full_ok -- the IfExp case of the full body simulation
 *)
Theory bodyFullIfExp
Ancestors
  bodyFullIfExpWiden bodyFullIfExpWidenCall
  bodyFullIfExpFinish bodyFullIfExpShadow bodyFullAllocGeneric typedCopyOriginPtr
  bodyFullIfExpPrepare bodyFullOfVV bodyFullUnwrap bodyFullPreds
  bodySimFull gasOutcomeFullCompose gasOutcomeFull gasOutcomeFullGuarded gasShadowCompile
  gasShadowCompileHelpers exprSimMemorySource exprSimIfExp exprSimDefs
  exprSimMemDefs bodyPtrDefs loweringPosts exprLowering exprLoweringProps
  typedCopyDomain vyperTypeSystem compileEnv context vyperAST
  vyperInterpreter vyperState venomState
  bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  bodySimFullMainWidenedFacts[qualified,ignore_grammar]
  bodyInvCodeProps[qualified] exprBodyPreProps[qualified]
  bodySimStmtFacts[qualified] exprSimAbiDecodeCompose[qualified]
  bodyFullIfExpSourceTyping[qualified] internalReturnMemoryMem[qualified,ignore_grammar]
  bodyFullBopRestWordSource[qualified] allocLimits[qualified] exprSimHyps[qualified]
  exprSimHypsDefs[qualified] bodyCopyReadPhysicalTypeMods[qualified]
  forArrayIteratorSource[qualified] vyperTypeEvalCaseProofs[qualified]
  typedMemoryCopy[qualified] typedCopyCompatibility[qualified]
  assignRelayoutLinkedTyping[qualified] memoryLocalRhsProps[qualified]
  vyperTypeArgFits[qualified] exprSimLayoutTransport[qualified]
  bodyGhostSiteFragment compilerInstructionSuffix ctorCallFreeValues ctorCallFreeRules
  stateRelProj ptrDiscipline vyperStorageFootprint fragGasOriginPtr gasExplicitSites
  tuplePlaceLinkedSource[qualified]

val _ = Parse.hide "body";

(* Use only the simulation clause of the linked child judgment. *)
fun use_ifexp_child child =
  qpat_assum child (strip_assume_tac o ONCE_REWRITE_RULE
    [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
      _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ expr_vv_sim_full_mods F _ _ _ _ _ _`
    (mp_tac o SIMP_RULE bool_ss [IMP_CONJ_THM, FORALL_AND_THM]) >>
  strip_tac >> first_x_assum irule >> metis_tac[];

Theorem ifexp_result_arm_kind[local]:
  expr_body_pre_mods mods ce cx env (IfExp t c a b) es /\
  (e = a \/ e = b) /\ evaluate_type (get_tenv cx) t = SOME rty ==>
  (is_word_type (post_value_type ce e) ==> is_word_type (expr_type e)) /\
  (post_value_type ce e = t /\
   (is_word_type t \/
    expr_type e = t /\ same_memory_layout ce (lowered_value_type ce e) t /\
    (?rtp. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME rtp)) \/
   ~is_word_type t /\ ~is_bytestring_type t /\
   ~same_memory_layout ce (lowered_value_type ce e) t /\
   post_value_type ce e = lowered_value_type ce e /\
   type_widens_to (get_tenv cx) (lowered_value_type ce e) t /\
   (?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv) \/
   expr_type e <> t /\ ~is_word_type t /\ ~is_bytestring_type t /\
   same_memory_layout ce (lowered_value_type ce e) t /\
   post_value_type ce e = lowered_value_type ce e /\
   type_widens_to (get_tenv cx) (lowered_value_type ce e) t /\
   (?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv) \/
   expr_type e = t /\ ~is_word_type t /\ post_value_type ce e <> t /\
   post_value_type ce e = lowered_value_type ce e /\
   same_memory_layout ce (lowered_value_type ce e) t /\
   type_widens_to (get_tenv cx) (lowered_value_type ce e) t /\
   (?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv) \/
   ~is_word_type t /\ is_bytestring_type t /\ is_bytestring_type (lowered_value_type ce e) /\
   arg_type_fits (lowered_value_type ce e) t /\ is_bytestring_type (post_value_type ce e) /\
   arg_type_fits (post_value_type ce e) t /\
   (?ptv. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME ptv) /\
   (~same_memory_layout ce (lowered_value_type ce e) t \/ expr_type e <> t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac ifexp_body_pre_children >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
  drule_then assume_tac exprSimAbiDecodeEntryTypingTheory.abi_decode_inv_type_env >>
  `expr_body_pre_mods mods ce cx env e es /\ type_widens_to (get_tenv cx) (expr_type e) t` by
    metis_tac[] >>
  qpat_assum `expr_body_pre_mods mods ce cx env e es`
    (map_every assume_tac o CONJUNCTS o MATCH_MP ifexp_body_arm_kind) >>
  asm_rewrite_tac[] >>
  `arg_type_fits (expr_type e) t` by fs[type_widens_to_def] >>
  Cases_on `is_word_type t`
  >- (`expr_type e = t` by
        drule_all_then MATCH_ACCEPT_TAC compileEnvTheory.type_widens_to_word >>
      fs[]) >>
  `~is_word_type (expr_type e)` by metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule bodyCopyReadPhysicalTypeModsTheory.copy_lowered_fits_mods >>
     metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed]) >>
  `arg_type_fits (lowered_value_type ce e) t` by
    metis_tac[cj 1 typedCopyCompatibilityTheory.arg_type_fits_trans] >>
  `alloc_limits_expr ce (IfExp t c a b)` by
    fs[exprSimHypsDefsTheory.expr_body_pre_mods_def] >>
  Cases_on `is_bytestring_type t`
  >- suspend "bytes" >>
  suspend "aggregate"
QED

Resume ifexp_result_arm_kind[bytes]:
  `is_bytestring_type (expr_type e) /\ is_bytestring_type (lowered_value_type ce e)` by
    metis_tac[compileEnvTheory.arg_type_fits_bytestring_source] >>
  `post_value_type ce e = expr_type e` by simp[] >>
  `?ptv. evaluate_type (get_tenv cx) (expr_type e) = SOME ptv` by
    metis_tac[bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates,
              optionTheory.IS_SOME_EXISTS] >>
  Cases_on `expr_type e = t /\ same_memory_layout ce (lowered_value_type ce e) t` >>
  gvs[] >>
  `type_memory_bytes ce (lowered_value_type ce e) < 2 ** 64` by
    fs[same_memory_layout_def, Once allocLimitsTheory.alloc_limits_expr_def,
       allocLimitsTheory.type_alloc_ok_def] >>
  metis_tac[memoryLocalRhsPropsTheory.bytestring_memory_bound_evaluates]
QED

Resume ifexp_result_arm_kind[aggregate]:
  `~is_bytestring_type (expr_type e)` by metis_tac[typedMemoryCopyTheory.type_widens_from_bytestring] >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) t` by
    fs[type_widens_to_def, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
  `post_value_type ce e = lowered_value_type ce e /\
   ?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv` by
    (Cases_on `lowered_value_type ce e = expr_type e`
     >- (qpat_assum `expr_body_pre_mods mods ce cx env e es`
           (mp_tac o MATCH_MP bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates) >>
         simp[post_value_type_lowered, optionTheory.IS_SOME_EXISTS]) >>
     `expr_sim_inv_mods mods ce cx env es /\ well_typed_expr env e` by
       metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed] >>
     `~(lowered_value_type ce e = expr_type e \/
        is_bytestring_type (expr_type e) /\
        is_bytestring_type (lowered_value_type ce e) /\
        arg_type_fits (lowered_value_type ce e) (expr_type e))` by simp[] >>
     drule_all assignRelayoutLinkedTypingTheory.linked_relayout_source_classify >> simp[]) >>
  Cases_on `same_memory_layout ce (lowered_value_type ce e) t` >>
  simp[] >>
  Cases_on `expr_type e = t` >> Cases_on `lowered_value_type ce e = t` >> gvs[]
QED

Finalise ifexp_result_arm_kind[local]

Theorem ifexp_expr_full_ok_from_root[local]:
  (!c a b t cenv cx rty DF lo d ctx shadow_ctx PG func shadow_func es ty env.
    contract_inv mods exps ctx cenv cx /\ expr_type c = BaseT BoolT /\
    (!e. (e = a \/ e = b) ==>
      (is_word_type (post_value_type cenv e) ==> is_word_type (expr_type e)) /\
      (post_value_type cenv e = t /\
       (is_word_type t \/
        expr_type e = t /\ same_memory_layout cenv (lowered_value_type cenv e) t /\
        (?rtp. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rtp)) \/
       ~is_word_type t /\ ~is_bytestring_type t /\
       ~same_memory_layout cenv (lowered_value_type cenv e) t /\
       post_value_type cenv e = lowered_value_type cenv e /\
       type_widens_to (get_tenv cx) (lowered_value_type cenv e) t /\
       (?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv) \/
       expr_type e <> t /\ ~is_word_type t /\ ~is_bytestring_type t /\
       same_memory_layout cenv (lowered_value_type cenv e) t /\
       post_value_type cenv e = lowered_value_type cenv e /\
       type_widens_to (get_tenv cx) (lowered_value_type cenv e) t /\
       (?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv) \/
       expr_type e = t /\ ~is_word_type t /\ post_value_type cenv e <> t /\
       post_value_type cenv e = lowered_value_type cenv e /\
       same_memory_layout cenv (lowered_value_type cenv e) t /\
       type_widens_to (get_tenv cx) (lowered_value_type cenv e) t /\
       (?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv) \/
       ~is_word_type t /\ is_bytestring_type t /\ is_bytestring_type (lowered_value_type cenv e) /\
       arg_type_fits (lowered_value_type cenv e) t /\ is_bytestring_type (post_value_type cenv e) /\
       arg_type_fits (post_value_type cenv e) t /\
       (?ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv) /\
       (~same_memory_layout cenv (lowered_value_type cenv e) t \/ expr_type e <> t))) /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
    (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\
      EVERY (\(fname,fty,sz). !tv.
        evaluate_type (get_tenv cx) fty = SOME tv ==> sz = type_memory_size tv) fields) /\
    (!ty' tvt. evaluate_type (get_tenv cx) ty' = SOME tvt ==>
      type_memory_bytes cenv ty' = type_memory_size tvt) /\
    (!tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ ~is_word_type t ==>
      type_memory_size tvt < 2 ** 64) /\
    evaluate_type (get_tenv cx) t = SOME rty /\
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (BaseT BoolT) c es /\
    (!gs v es1.
      bind (eval_expr cx c) (read_result cx) (es with gas_obs := gs) = (INL v,es1) ==>
      expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty a es1 /\
      expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty b es1 /\
      (!e gs' raw ee. (e = a \/ e = b) /\
        eval_expr cx e (es1 with gas_obs := gs') = (INL raw,ee) ==>
        eval_result_typed (env,cx,ee) raw (Type (expr_type e)) /\
        (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
          cenv.ce_var_type id = SOME root_ty ==>
          evaluate_type (get_tenv cx) root_ty = SOME entry.type)) /\
      !e gs' v' es2.
        (e = a \/ e = b) /\
        bind (eval_expr cx e) (read_result cx) (es1 with gas_obs := gs') = (INL v',es2) ==>
        value_has_type rty v' /\
        !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
          value_has_type ptv v') ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty (IfExp t c a b) es) ==>
  !cx v5 e1 e2 e3.
    (!s'' tv t. eval_expr cx e1 s'' = (INL tv,t) ==> body_expr_full_ok_mods mods exps cx e2) /\
    (!s'' tv t. eval_expr cx e1 s'' = (INL tv,t) ==> body_expr_full_ok_mods mods exps cx e3) /\
    body_expr_full_ok_mods mods exps cx e1 ==>
    body_expr_full_ok_mods mods exps cx (IfExp v5 e1 e2 e3)
Proof
  disch_then (assume_tac o GEN_ALL) >> rpt gen_tac >> strip_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_then strip_assume_tac ifexp_body_pre_children >>
      `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
      drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
      disch_then (fn th => rewrite_tac[th,bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
      qpat_assum `expr_body_pre_mods _ _ _ _ (IfExp _ _ _ _) _`
        (strip_assume_tac o MATCH_MP internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout o
          MATCH_MP exprBodyPrePropsTheory.expr_body_pre_mods_inv) >>
      `?rty. evaluate_type (get_tenv cx) v5 = SOME rty` by
        (qpat_assum `expr_body_pre_mods _ _ _ _ (IfExp _ _ _ _) _`
           (mp_tac o MATCH_MP bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates) >>
         simp[expr_type_def, optionTheory.IS_SOME_EXISTS]) >>
      `type_memory_bytes cenv v5 = type_memory_size rty` by
        (qpat_assum `!ty tv. evaluate_type _ ty = _ ==> type_memory_bytes _ _ = _`
           (drule_then ACCEPT_TAC)) >>
      `!rt. evaluate_type (get_tenv cx) v5 = SOME rt /\ ~is_word_type v5 ==>
         type_memory_size rt < 2 ** 64` by
        (qpat_assum `expr_body_pre_mods _ _ _ _ (IfExp _ _ _ _) _` mp_tac >>
         simp[NoAsms, exprSimHypsDefsTheory.expr_body_pre_mods_def] >> strip_tac >>
         drule exprSimHypsTheory.alloc_limits_expr_type_alloc_ok >>
         simp[expr_type_def, allocLimitsTheory.type_alloc_ok_def]) >>
      reverse conj_asm2_tac
      >- (qpat_x_assum `!c a b t cenv cx rty DF lo d ctx shadow_ctx PG func shadow_func es ty env. _` irule >>
          drule_then assume_tac bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >>
          simp[] >> conj_tac
          >- (rpt gen_tac >> disch_tac >> drule_all ifexp_result_arm_kind >> simp[]) >>
          conj_tac
          >- (rpt gen_tac >> strip_tac >>
              qpat_assum `!name fields. FLOOKUP cenv.ce_struct_fields name = _ ==> _`
                (drule_then ACCEPT_TAC)) >>
          conj_tac
          >- (qexists `env` >> suspend "arms") >>
          rewrite_tac[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
          use_ifexp_child `body_expr_full_ok_mods mods exps cx e1`) >>
      irule bodyFullOfVVTheory.expr_sim_full_of_vv >>
      simp[post_value_type_def, expr_type_def] >>
      rpt gen_tac >> strip_tac >>
      `expr_body_pre_mods mods cenv cx env (IfExp v5 e1 e2 e3) (es with gas_obs := gs)` by
        simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
      `bind (eval_expr cx (IfExp v5 e1 e2 e3)) (read_result cx)
         (es with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
      drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_read_typed >>
      simp[expr_type_def]) >>
  metis_tac[]
QED

Resume ifexp_expr_full_ok_from_root[arms]:
  rpt gen_tac >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e1 (es with gas_obs := gs)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods mods cenv cx env es1` by
    (drule_all (REWRITE_RULE [ETA_AX] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  `body_const_cells_agree mods cx env es1` by
    (irule body_const_cells_agree_expr_read >>
     qpat_assum `bind (eval_expr cx e1) _ _ = (_,es1)` (irule_at Any) >>
     simp[] >> metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed]) >>
  `expr_body_pre_mods mods cenv cx env e2 es1 /\ expr_body_pre_mods mods cenv cx env e3 es1` by simp[] >>
  `body_expr_full_ok_mods mods exps cx e2 /\ body_expr_full_ok_mods mods exps cx e3` by
    (drule (REWRITE_RULE [ETA_AX] exprSimSourceTheory.eval_expr_read_INL) >> metis_tac[]) >>
  drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
  disch_then (fn th => rewrite_tac[GSYM th]) >>
  conj_tac >- use_ifexp_child `body_expr_full_ok_mods mods exps cx e2` >>
  conj_tac >- use_ifexp_child `body_expr_full_ok_mods mods exps cx e3` >>
  conj_tac
  >- (rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
      `expr_body_pre_mods mods cenv cx env e (es1 with gas_obs := gs')` by
        (simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >> metis_tac[]) >>
      conj_tac >-
        (drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_eval_typed >> simp[]) >>
      drule_all bodySimStmtFactsTheory.expr_body_pre_eval_result_mods >>
      strip_tac >> rpt strip_tac >>
      mp_tac (Q.INST [`mods` |-> `mods`, `cenv` |-> `cenv`, `cx` |-> `cx`,
          `env` |-> `env`, `st` |-> `ee`, `id` |-> `id`, `entry` |-> `entry`,
          `ty` |-> `root_ty`] tuplePlaceLinkedSourceTheory.tuple_place_linked_entry_type) >> simp[]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  `expr_body_pre_mods mods cenv cx env e (es1 with gas_obs := gs')` by
    (simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >> metis_tac[]) >>
  conj_tac
  >- (drule_then assume_tac exprSimAbiDecodeEntryTypingTheory.abi_decode_inv_type_env >>
      `type_widens_to (get_tenv cx) (expr_type e) v5` by metis_tac[] >>
      drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_read_typed >>
      strip_tac >> drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> simp[]) >>
  rpt strip_tac >> drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_read_post_typed >> simp[]
QED

Finalise ifexp_expr_full_ok_from_root[local]

(* body_inv and expr_body_pre, the word agreement by the contrapositive of
   post_value_type_nonword. *)
Theorem ifexp_expr_full_ok:
  !cx v5 e1 e2 e3.
    (!s'' tv t. eval_expr cx e1 s'' = (INL tv,t) ==> body_expr_full_ok_mods mods exps cx e2) /\
    (!s'' tv t. eval_expr cx e1 s'' = (INL tv,t) ==> body_expr_full_ok_mods mods exps cx e3) /\
    body_expr_full_ok_mods mods exps cx e1 ==>
    body_expr_full_ok_mods mods exps cx (IfExp v5 e1 e2 e3)
Proof
  match_mp_tac ifexp_expr_full_ok_from_root >>
  rpt gen_tac >> strip_tac >> irule ifexp_vv_full_root_uniform >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl [`env`,`rty`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!e. e = a \/ e = b ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  drule_all ifexp_selected_arm_step_full_kept >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`c`,`PG`]
    (qx_choosel_then [`v`,`z'`,`Gz`,`tf`] (map_every assume_tac o CONJUNCTS))) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[storage_trace_domain_def] >>
  `alloca_inv z` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ z /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca o
         CONJUNCT1 o REWRITE_RULE [vv_post_def] o CONJUNCT1))) >>
  `cs_extends sm sb` by
    (mp_tac (Q.SPECL [`cenv`,`t`,`lowered_value_type cenv e`,`av`,`sm`]
       ci_mono_compile_ifexp_arm) >> simp[ci_mono_def]) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
    (mp_tac (Q.INST [`allow_params` |-> `F`,`P` |-> `\opc. opc <> PARAM`,
       `prefix_len` |-> `LENGTH (state_insts sm)`,`st` |-> `sm`,
       `ce` |-> `cenv`,`rty` |-> `t`,`aty` |-> `lowered_value_type cenv e`,
       `vv` |-> `av`] opcode_every_ifexp_arm) >>
     simp[loweringShapeDefsTheory.added_insts_def,state_inst_suffix_def,listTheory.DROP_LENGTH_NIL]) >>
  `ghost_sites_placed ctx Gz z'` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (drule_then (fn facts =>
          qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
            qpat_assum `cs_extends sm sb`
              (mp_then (Pat `cs_extends _ _`) mp_tac (MATCH_MP (MATCH_MP
                (REWRITE_RULE [GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment)
                (CONJUNCT1 facts)) inv))))) >>
     asm_rewrite_tac[]) >>
  qexistsl [`v`,`z'`,`Gz`,`tf`] >> simp[]
QED
