(* Join the saved argument values and the custom-error exit at one horizon. *)
Theory bodyFullRaiseCustomError
Ancestors
  bodyActiveStmtCallsMods[qualified]
  bodyFullCustomErrorSource bodyFullCustomErrorLayout bodyFullCustomErrorExit
  bodyFullCustomErrorTailMods gasOutcomeFullBindMods gasExemptCertMods
  createCtorEncoderReadMods bodyFullBopRestWordSource
  bodyFullCustomErrorEncode bodyFullExtCallPosList bodyFullExtCallBufferSetup
  bodyFullExtCallRequestPostGasPacking bodyFullHashKeccakFixed[qualified,ignore_grammar]
  contractABI abiDecoderMembers vyperTypeSystem gasContext
  bodyFullShadowBodyInv bodyFullPreds bodySimFull bodySim bodyInvMetadataProps
  bodyCustomErrorWindowBounds exprSimHyps exprBodyPreProps augAssignFullRhsSaved
  exprSimHypsDefs exprSimSource exprSimDefs stmtSimDefs stmtSimProps reasonCopySourcePtr
  gasOutcomeFullCompose gasOutcomeFull gasExemptCert gasSummary gasShadow gasShadowState
  gasShadowCompilePure bodyMemoryDefs bodyPtrDefs bodyFullShared
  stmtLowering exprLowering exprLoweringProps compileEnv context
  allocLimits loweringPosts stateRelProj
  vyperInterpreter vyperState vyperStorageTrace vyperStorageFootprint
  vyperABIRoundtrip vyperABI vyperTypeArgFits vyperTypeExprSoundness vyperTypeInvariants
  vyperContext selectorDispatch selectorCompilerProps valueEncoding
  ptrDiscipline venomMemDefs fragGasOriginPtrLoop fragExec
  list pair words arithmetic
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified]


Theorem compile_raise_custom_frag_full:
  !cx err DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env
    env' ret_ty lctx RetQ es.
    (!id pos kw error_tops params args.
       err = CustomError id pos kw /\
       get_module_code cx (FST id) = SOME error_tops /\
       lookup_custom_error_args_in (SND id) error_tops = SOME params /\
       order_custom_error_args params err = SOME args ==>
       body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (Raise (RaiseCustomError err)) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Raise (RaiseCustomError err)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (Raise (RaiseCustomError err)) = SOME env' /\
    stmt_exprs_ok cenv (Raise (RaiseCustomError err)) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (Raise (RaiseCustomError err)) /\
    call_evaluation_safe cx (int_calls_stmt (Raise (RaiseCustomError err))) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Raise (RaiseCustomError err)))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty
        (gas_shadow_stmt (Raise (RaiseCustomError err))))
      (eval_stmt cx (Raise (RaiseCustomError err))) es
Proof
  rpt gen_tac >> strip_tac >> Cases_on `err` >> rename1 `CustomError id pos kw` >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (Raise (RaiseCustomError (CustomError id pos kw))))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  drule_all custom_error_raise_source >>
  disch_then (qx_choosel_then [`etops`,`params`,`args`] strip_assume_tac) >>
  `body_exprs_full_ok_mods mods exps cx args` by metis_tac[] >>
  `cenv.ce_modules = mods` by metis_tac[bodyInvCodePropsTheory.contract_inv_cenv_modules] >>
  pure_rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  fs[gas_shadow_stmt_def, gas_shadow_raise_reason_def] >>
  qabbrev_tac `tys = MAP (lowered_value_type cenv) args` >>
  mp_tac (Q.INST [`ce` |-> `cenv`, `ta` |-> `shadow_sa`,
    `tb` |-> `shadow_sb`, `sfunc` |-> `shadow_func`, `ty` |-> `ret_ty`,
    `ca` |-> `cenv'`, `ct` |-> `gas_shadow_env T cenv'`]
    compile_raise_custom_layout_full) >>
  impl_tac >- simp[Abbr `tys`] >>
  disch_then (qx_choosel_then [`saved`,`se`,`te`,`buf`,`sm`,`ss`]
    strip_assume_tac) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    metis_tac[ret_pc_ok_def] >>
  mp_tac (Q.INST [`kw_es` |-> `[]:expr list`, `xs` |-> `args`,
     `svs` |-> `saved`, `sb` |-> `se`, `shadow_sb` |-> `te`]
     (Q.SPEC `F` extcall_request_positional_packing_outcome_named)) >>
  simp[NoAsms, MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss] >>
  impl_tac
  >- (rpt conj_tac
      >~ [`compile_ext_call_args compile_expr _ [] _ (MAP gas_shadow_expr args) _ = _ (* g *)`]
      >- simp[Abbr `tys`]
      >~ [`compile_ext_call_args compile_expr _ [] _ args _ = _ (* g *)`]
      >- simp[Abbr `tys`] >>
      first_assum ACCEPT_TAC) >>
  disch_then (fn th =>
    qpat_assum `cenv.ce_modules = mods`
      (fn hm => assume_tac (PURE_REWRITE_RULE [hm] th))) >>
  qpat_assum `eval_stmt cx (Raise (RaiseCustomError _)) = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  irule gas_outcome_full_mods_bind_all >>
  rpt conj_tac
  >~ [`storage_trace_frame (eval_exprs _ _)`]
  >- simp[cj 6 evaluate_storage_trace_frame]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_lifts, storage_trace_frame_raise])
  >~ [`gas_marked_exec _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_values >>
      goal_assum (drule_at Any) >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_values >> simp[]) >>
  qexists_tac `extcall_positional_post F DF lo d ctx func cenv cx env
    [] args saved sa se es s0 G0 tn0` >>
  reverse conj_tac
  >- (qpat_assum `args = custom_error_exprs _`
        (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
      irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ _ _` (irule_at Any) >>
      conj_tac >- simp[] >>
      rpt gen_tac >> strip_tac >> Cases_on `res`
      >- fs[expr_exit_def] >>
      pop_assum (strip_assume_tac o BETA_RULE) >>
      simp[] >> drule_all augassign_expr_exit_to_stmt_exit >>
      disch_then (qspecl_then [`gt`,`RetQ`] strip_assume_tac) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "arguments"
QED

Resume compile_raise_custom_frag_full[arguments]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`u`] >>
  BETA_TAC >> strip_tac >>
  qpat_assum `args = custom_error_exprs _` (fn eq =>
    qpat_x_assum `!tail. eval_exprs _ _ _ = _`
      (assume_tac o PURE_REWRITE_RULE [GSYM eq])) >>
  qabbrev_tac `H0 = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 H0 mid.storage_trace` by
    fs[Abbr `H0`, storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> extcall_positional_post F DF lo d ctx func cenv cx env [] args saved sa se es s0 G0 tn0 H _ _ _ _ _`
    (qspec_then `H0` (drule_then
        (strip_assume_tac o SIMP_RULE bool_ss [extcall_positional_post_def]))) >>
  qpat_x_assum `res = INL vs` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `vs` >> simp[] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid u /\ storage_well_formed_on cx mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 u` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> extcall_positional_post F DF lo d ctx func cenv cx env [] args saved sa se es s0 G0 tn0 H _ _ _ _ _`
       (qspec_then `H` (drule_then
         (strip_assume_tac o SIMP_RULE bool_ss [extcall_positional_post_def]))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `allocas_from lo u /\ lo <= u.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `sa.cs_next_var <= se.cs_next_var` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv se /\
   (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x)` by
    metis_tac[local_ptrs_reserved_next_var, freshWritesTheory.not_fresh_at_mono] >>
  qabbrev_tac `selector = function_selector (SND id)
    (vyper_to_abi_types (get_tenv cx) (MAP SND params))` >>
  `LENGTH selector = 4` by simp[Abbr `selector`, function_selector_length] >>
  `n2w (cenv.ce_method_id (SND id) (MAP SND params)) = calldata_method_id selector` by
    (drule_then assume_tac contract_inv_type_env >>
     fs[bodyInvSplitTheory.contract_inv_def, bodyInvSplitTheory.cenv_module_pins_mods_def,
        Abbr `selector`]) >>
  qabbrev_tac `abi = abi_size_bound cenv.ce_struct_fields (TupleT tys)` >>
  qabbrev_tac `n = abi + 32` >>
  `32 <= n /\ n < dimword (:256)` by
    (Cases_on `id` >> gvs[Abbr `n`, Abbr `abi`, Abbr `tys`,
        custom_error_alloc_ok_def, dimword_def] >> decide_tac) >>
  Cases_on `NULL args`
  >- (qpat_assum `NULL args` (fn is_null =>
        qpat_x_assum `if NULL args then _ else _`
          (qx_choosel_then [`offset`,`sn`] strip_assume_tac o REWRITE_RULE [is_null])) >>
      suspend "nullary") >>
  qpat_assum `~NULL args` (fn nonempty =>
    qpat_x_assum `if NULL args then _ else _`
      (qx_choosel_then [`dst`,`st`,`payload_len`,`en`,`offset`,`sr`,`len`,`sn`]
        strip_assume_tac o REWRITE_RULE [nonempty])) >>
  suspend "payload"
QED
Resume compile_raise_custom_frag_full[nullary]:
  `args = []` by fs[NULL_EQ] >>
  `vs = []` by
    (qpat_assum `args = []` (fn eq =>
       qpat_assum `!tail. eval_exprs cx args _ = _`
         (mp_tac o PURE_ONCE_REWRITE_RULE [eq] o Q.SPEC `[]`)) >>
     simp_tac bool_ss [Once evaluate_def, return_def, pairTheory.PAIR_EQ, sumTheory.INL_11] >>
     strip_tac >> sym_tac >> first_assum ACCEPT_TAC) >>
  `params = []` by fs[Abbr `tys`] >>
  `build_custom_error_data (get_tenv cx) (SND id) (MAP SND params) [] =
      SOME selector` by
    simp[Abbr `selector`, build_custom_error_data_def, vyper_to_abi_def,
         vyper_to_abi_type_def, enc_def, REV_DEF] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u /\
    u.vs_alloca_next + pending_alloca_size func u <= w2n u.vs_initial_fmp` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid u`
       (fn rel => assume_tac (MATCH_MP stmt_state_rel_fmp_room rel) >>
                  assume_tac (MATCH_MP
                    bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp rel)) >>
     simp[] >> strip_tac >> fs[fmp_room_def] >> decide_tac) >>
  mp_tac (Q.INST [`H0` |-> `H0`, `bs` |-> `selector`, `cenv` |-> `cenv`,
      `sa` |-> `se`, `sb` |-> `sm`, `sc` |-> `ss`, `es` |-> `mid`,
      `s` |-> `u`, `G` |-> `G1`, `tn` |-> `tn1`, `shared` |-> `buf`,
      `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `n` |-> `n`]
    extcall_direct_request_buffer) >>
  impl_tac
  >- (rpt conj_tac
      >~ [`compile_alloc_buffer _ _ = _ (* g *)`]
      >- simp[Abbr `n`, Abbr `abi`]
      >~ [`emit_void MSTORE _ _ = _ (* g *)`]
      >- (qpat_assum `n2w _ = calldata_method_id selector` (fn th =>
            qpat_assum `emit_void MSTORE _ sm = _` (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
      first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`root`,`w`,`v`,`Gv`,`tv`] strip_assume_tac) >>
  qpat_assum `buf.buf_operand = Var root` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp v` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  mp_tac (Q.INST [`encoded` |-> `NONE:operand option`,`k` |-> `0`,
     `a` |-> `ss`,`b` |-> `sn`,`c` |-> `sn`,`en` |-> `sb`,
     `len` |-> `Lit 4w`,`s` |-> `v`,`G` |-> `Gv`,`tn` |-> `tv`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] custom_error_terminal_path) >>
  simp[] >>
  impl_tac >-
    (`v.vs_alloca_next < dimword (:256)` by
       metis_tac[stateRelProjTheory.stmt_state_rel_alloca_room, alloca_room_next_lt] >>
     `ptr_covers Gv tv root v 32` by metis_tac[ptr_covers_mono] >>
     `w2n w + 32 <= v.vs_alloca_next` by decide_tac >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`t`,`Gexit`,`tt`] strip_assume_tac) >>
  irule custom_error_tail_outcome_mods >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gexit`,`selector`,`t`,`tt`] >>
  conj_tac
  >- (gen_tac >> irule gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gv`,`v`,`tv`] >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac >- simp[] >>
  qpat_assum `params = []` (fn hp =>
    qpat_assum `build_custom_error_data _ _ _ _ = SOME selector`
      (ACCEPT_TAC o REWRITE_RULE [hp, MAP]))
QED

fun push_saved_row () =
  qpat_assum `LENGTH args = LENGTH saved` (fn same =>
    qpat_assum `i < LENGTH args` (fn bound =>
      let
        val zip_len = CONJUNCT1
          (MATCH_MP (Q.SPECL [`args`,`saved`] LENGTH_ZIP) same)
        val zip_el = MATCH_MP (Q.SPECL [`args`,`saved`,`i`] EL_ZIP)
          (CONJ same bound)
      in
        qpat_assum `LIST_REL _ (ZIP (args,saved)) vs` (fn rows =>
          let
            val indexed = Q.SPEC `i` (cj 2 (REWRITE_RULE [LIST_REL_EL_EQN,zip_len] rows))
          in
            mp_tac (SIMP_RULE (srw_ss()) [zip_el] (MATCH_MP indexed bound))
          end)
      end));

Resume compile_raise_custom_frag_full[payload]:
  `expr_sim_inv_mods mods cenv cx env mid` by
    (qpat_assum `cenv.ce_modules = mods` (fn hm =>
       qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env mid`
         (ACCEPT_TAC o PURE_REWRITE_RULE [hm]))) >>
  `env.type_defs = get_tenv cx` by
    (drule_then assume_tac expr_sim_inv_mods_env >>
     drule_then ACCEPT_TAC vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv) >>
  `LIST_REL (\e v. value_runtime_typed env (lowered_value_type cenv e) v) args vs` by
    (irule ctor_eval_exprs_lowered_typed_mods >>
     qexistsl_tac [`cx`,`es with gas_obs := gas_explicit marks s0.vs_gas_readings`,
                   `mid with gas_obs := []`,`mods`] >>
     reverse conj_tac
     >- (simp[EVERY_MEM] >> rpt strip_tac >>
         first_x_assum irule >> simp[]) >>
     qpat_assum `!tail. eval_exprs cx args _ = _`
       (ACCEPT_TAC o PURE_REWRITE_RULE [APPEND_NIL] o Q.SPEC `[]`)) >>
  `LENGTH args = LENGTH vs /\ LENGTH args = LENGTH (MAP SND params)` by
    (drule LIST_REL_LENGTH >> simp[] >>
     qpat_assum `MAP expr_type args = _`
       (mp_tac o Q.AP_TERM `LENGTH:type list -> num`) >> simp[]) >>
  `arg_types_fit (MAP expr_type args) (MAP SND params)` by
    (qpat_assum `MAP expr_type args = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp[arg_types_fit_LIST_REL, LIST_REL_refl, arg_type_fits_refl]) >>
  `EVERY (well_formed_type (get_tenv cx)) (MAP SND params)` by
    (qpat_assum `MAP expr_type args = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp[NoAsms, EVERY_MAP, EVERY_MEM, well_formed_type_def] >>
     rpt strip_tac >> irule expr_body_pre_mods_type_evaluates >>
     qexistsl_tac [`cenv`,`env`,`es`,`mods`] >> metis_tac[]) >>
  `sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx)` by
    (drule_then (ACCEPT_TAC o CONJUNCT1)
       internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout) >>
  mp_tac (Q.INST [`xs` |-> `args`, `vs` |-> `vs`, `av` |-> `saved`,
     `ats` |-> `MAP SND (params : (string # type) list)`, `pos` |-> `es`, `ee` |-> `mid`, `t` |-> `u`,
     `G` |-> `G1`, `tn` |-> `tn1`] post_gas_indexed_rows) >>
  impl_tac
  >- (reverse (rpt conj_tac)
      >- (qx_gen_tac `i` >> strip_tac >>
          `LENGTH args = LENGTH saved` by (sym_tac >> first_assum ACCEPT_TAC) >>
          push_saved_row () >>
          disch_then (CONJUNCTS_THEN2
            (qx_choosel_then [`si`,`row_mid`,`row_end`,`vv`,`raw`,`copy`]
              (MAP_EVERY assume_tac o CONJUNCTS))
            (MAP_EVERY assume_tac o CONJUNCTS)) >>
          qexistsl_tac [`EL i args`,`EL i saved`,`EL i vs`,`raw`,`si`,`row_mid`,
            `row_end`,`vv`,`copy`] >>
          simp_tac bool_ss [] >> rpt conj_tac
          >~ [`!H. valid_horizon _ _ H _ ==> vv_storage_live H _ _ _ _ (* g *)`]
          >- (qx_gen_tac `H` >> strip_tac >>
              qpat_x_assum `LIST_REL _ (ZIP (args,saved)) vs` (K ALL_TAC) >>
              qpat_assum `!H. valid_horizon _ _ H _ ==> extcall_positional_post F DF lo d ctx func cenv cx env [] args saved sa se es s0 G0 tn0 H _ _ _ _ _`
                (qspec_then `H` (drule_then
                  (strip_assume_tac o SIMP_RULE bool_ss [extcall_positional_post_def]))) >>
              qpat_x_assum `INL vs = INL _`
                (SUBST_ALL_TAC o SYM o SIMP_RULE bool_ss [sumTheory.INL_11]) >>
              push_saved_row () >> disch_then (ACCEPT_TAC o cj 2))
          >~ [`_ ==> ptr_buf_ok _ _ _ _ _ (* g *)`]
          >- (qpat_assum `!tag op. EL i saved = StackValue tag op /\ _ ==> _` mp_tac >>
              qpat_assum `!tag p. EL i saved = LocatedValue tag p /\ _ ==> _` mp_tac >>
              POP_ASSUM_LIST (K ALL_TAC) >>
              Cases_on `EL i saved` >> simp[vv_operand_def]) >>
          first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  strip_tac >>
  (* Keep the clean payload interval from the same encoder execution that
     supplies the bytes, cursor state and pointer ghosts. *)
  `LENGTH tys = LENGTH args /\ LENGTH tys = LENGTH saved` by
    simp[Abbr `tys`] >>
  Q.SUBGOAL_THEN `?avs ats bytes.
    vyper_to_abi_list (get_tenv cx) tys vs = SOME avs /\
    ats = vyper_to_abi_types (get_tenv cx) tys /\
    bytes = enc (Tuple ats) (ListV avs) /\
    build_ext_calldata (get_tenv cx) (SND id) (MAP SND params) vs =
      SOME (function_selector (SND id) (vyper_to_abi_types (get_tenv cx) (MAP SND params)) ++ bytes) /\
    LENGTH bytes <= abi_size_bound cenv.ce_struct_fields (TupleT tys) /\
    LIST_REL abi_encoder_layout_valid ats avs /\
    LIST_REL (\row at. abi_embedded_static_size cenv.ce_struct_fields (SND row) =
                        abi_member_head_size at) (ZIP (saved,tys)) ats`
    (qx_choosel_then [`avs`,`ats`,`bytes`] strip_assume_tac)
  >- (irule bodyFullExtCallDirectLayoutTheory.extcall_direct_args_layout >>
      rpt conj_tac
      >- (qx_gen_tac `i` >> strip_tac >>
          `i < LENGTH args` by decide_tac >>
          qpat_assum `!i. i < LENGTH args ==> ?e sv v raw si sm ss vv tv param_tv copy. _`
            (qspec_then `i` (drule_then
              (qx_choosel_then [`e`,`sv`,`v`,`raw`,`si`,`smi`,`ssi`,`vv`,`tv`,`param_tv`,`copy`]
                (MAP_EVERY assume_tac o CONJUNCTS)))) >>
          qexistsl_tac [`tv`,`param_tv`] >>
          simp_tac bool_ss [Abbr `tys`] >>
          qpat_assum `i < LENGTH args` (fn th => PURE_REWRITE_TAC [MATCH_MP EL_MAP th]) >>
          qpat_assum `e = EL i args` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
          qpat_assum `v = EL i vs` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >~ [`sfields_tenv_consistent _ _`]
      >- first_assum ACCEPT_TAC >>
      qpat_assum `LENGTH tys = LENGTH args` SUBST1_TAC >>
      metis_tac[]) >>
  Q.SUBGOAL_THEN `?H. valid_horizon cx st0 H mid.storage_trace` assume_tac
  >- (qexists_tac `H0` >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid u` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> stmt_state_rel H _ _ _ _ _ u /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  `emit_void MSTORE [buf.buf_operand;Lit (calldata_method_id selector)] sm = ((),ss)` by
    (qpat_assum `n2w _ = calldata_method_id selector` (fn th =>
       qpat_assum `emit_void MSTORE _ sm = _` (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
  mp_tac (Q.INST [`ce` |-> `cenv`, `capacity` |-> `n`, `selector` |-> `selector`,
    `ba` |-> `buf`, `sb` |-> `sm`, `sm` |-> `ss`, `payload` |-> `dst`,
    `s` |-> `u`, `G` |-> `G1`, `tn` |-> `tn1`, `ee` |-> `mid`, `disp` |-> `d`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    bodyFullExtCallDirectStartTheory.extcall_direct_request_start) >>
  impl_tac >- (asm_rewrite_tac[] >> qexists_tac `H0` >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`root`,`p`,`w`,`v`,`Gv`,`tv`,`inst`] strip_assume_tac) >>
  qpat_x_assum `dst = Var p` SUBST_ALL_TAC >>
  `ci_mono se sm /\ ci_mono sm ss /\ ci_mono ss st` by
    metis_tac[ci_mono_compile_alloc_buffer, ci_mono_emit_void, ci_mono_emit_op, SND] >>
  `se.cs_next_var <= st.cs_next_var /\ se.cs_next_id <= se.cs_next_id` by
    (fs[ci_mono_def] >> decide_tac) >>
  `extcall_direct_state ctx func cenv cx st0 mid DF lo d se u G1 tn1
    se.cs_next_id (w2n w) n root p selector st v Gv tv` by
    simp[bodyFullExtCallDirectStateTheory.extcall_direct_state_def, venomStateTheory.eval_operand_def] >>
  qabbrev_tac `rows = ZIP (saved,tys)` >>
  qabbrev_tac `hl = head_lengths ats 0` >>
  `hl = head_lengths ats 0` by simp_tac bool_ss [Abbr `hl`] >>
  `compile_abi_encode_values_to_buf cenv (Var p) rows st = (payload_len,en)` by
    simp[Abbr `rows`] >>
  `LIST_REL (\row at. abi_embedded_static_size cenv.ce_struct_fields (SND row) =
                      abi_member_head_size at) rows ats` by simp[Abbr `rows`] >>
  `LENGTH rows = LENGTH args /\ LENGTH ats = LENGTH args` by
    simp[Abbr `rows`, LENGTH_ZIP, abiDecoderMembersTheory.vyper_to_abi_types_MAP] >>
  `LENGTH avs = LENGTH args` by
    (qpat_assum `LIST_REL abi_encoder_layout_valid ats avs`
       (assume_tac o MATCH_MP LIST_REL_LENGTH) >> decide_tac) >>
  `LENGTH bytes <= abi` by simp[Abbr `abi`] >>
  mp_tac (Q.INST [`ce` |-> `cenv`, `disp` |-> `d`, `shared` |-> `se.cs_next_id`,
    `pbase` |-> `w2n (w:bytes32)`, `capacity` |-> `n`, `payload_var` |-> `p`,
    `ee` |-> `mid`, `s` |-> `u`, `G` |-> `G1`, `tn` |-> `tn1`,
    `u` |-> `v`, `Gu` |-> `Gv`, `tu` |-> `tv`, `alen` |-> `payload_len`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    bodyFullExtCallDirectEncodeTheory.extcall_direct_values_execute) >>
  impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> suspend "encode_rows") >>
  disch_then (qx_choosel_then [`q`,`Gq`,`tq`] strip_assume_tac) >>
  `alloca_inv q /\ alloca_room ctx func q /\ allocas_from lo q /\
   ~q.vs_halted /\ q.vs_current_bb = en.cs_current_bb /\
   q.vs_inst_idx = LENGTH en.cs_current_insts` by
    (drule_all_then strip_assume_tac bodyFullExtCallDirectStateTheory.extcall_direct_state_resources >>
     asm_rewrite_tac[]) >>
  qpat_assum `extcall_direct_state ctx func cenv cx st0 mid DF lo d se u G1 tn1
    se.cs_next_id (w2n w) n root p selector en q Gq tq`
    (strip_assume_tac o REWRITE_RULE [bodyFullExtCallDirectStateTheory.extcall_direct_state_def]) >>
  `lookup_var root q = SOME w` by
    (qpat_assum `eval_operand (Var root) q = _`
       (ACCEPT_TAC o REWRITE_RULE [venomStateTheory.eval_operand_def, n2w_w2n])) >>
  `w2n w + n <= q.vs_alloca_next` by
    (irule allocaSiteResourceTheory.alloca_site_registered_below >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `se.cs_next_id` >> first_assum ACCEPT_TAC) >>
  `q.vs_alloca_next < dimword (:256)` by drule_then ACCEPT_TAC alloca_room_next_lt >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp q` by
    (qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> stmt_state_rel H _ _ _ _ _ q /\ _`
       (qspec_then `H0` (drule_then
         (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)))) >>
  `32 + LENGTH bytes <= n` by (simp_tac bool_ss [Abbr `n`] >> decide_tac) >>
  `!i. w2n w + 28 <= i /\ i < w2n w + 32 + LENGTH bytes ==> i NOTIN tq.t_mem` by
    (gen_tac >> strip_tac >> Cases_on `i < w2n w + 32`
     >- (qpat_assum `!i. w2n w + 28 <= i /\ i < w2n w + 32 ==> _` irule >> simp[]) >>
     qpat_assum `!i. w2n w + 32 <= i /\ i < w2n w + 32 + LENGTH bytes ==> _` irule >>
     decide_tac) >>
  `read_memory (w2n w + 28) (4 + LENGTH bytes) q = selector ++ bytes` by
    (`w2n w + 28 + 4 = w2n w + 32` by decide_tac >>
     once_rewrite_tac [memoryReadPropsTheory.read_memory_split] >>
     qpat_assum `w2n w + 28 + 4 = w2n w + 32` SUBST1_TAC >>
     qpat_assum `read_memory (w2n w + 28) 4 q = selector` SUBST1_TAC >>
     pure_rewrite_tac[memoryReadPropsTheory.read_memory_eq_mem_bytes_at] >>
     qpat_assum `mem_bytes_at (w2n w + 32) (LENGTH bytes) q.vs_memory = bytes` SUBST1_TAC >>
     REFL_TAC) >>
  `LENGTH vs = LENGTH (MAP SND params)` by
    (qpat_assum `LENGTH args = LENGTH vs` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `TAKE (LENGTH vs) (MAP SND params) = MAP SND params` by
    (qpat_assum `LENGTH vs = LENGTH (MAP SND params)` SUBST1_TAC >> simp[TAKE_LENGTH_ID_rwt]) >>
  `build_custom_error_data (get_tenv cx) (SND id) (MAP SND params) vs = SOME (selector ++ bytes)` by
    (qpat_assum `build_ext_calldata _ _ _ _ = _` mp_tac >>
     qpat_assum `LENGTH vs = LENGTH (MAP SND params)` (fn lengths =>
       qpat_assum `TAKE (LENGTH vs) (MAP SND params) = _` (fn take =>
         simp_tac bool_ss [build_custom_error_data_def, build_ext_calldata_def,
           Abbr `selector`, lengths, take, LET_THM]))) >>
  qpat_assum `buf.buf_operand = Var root` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `ptr_covers Gq tq root q (32 + LENGTH bytes)` by
    (irule ptr_covers_mono >> qexists_tac `n` >>
     rpt conj_tac >- decide_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`encoded` |-> `SOME payload_len`, `k` |-> `LENGTH (bytes : word8 list)`,
      `a` |-> `en`, `b` |-> `sr`, `c` |-> `sn`, `en` |-> `sb`,
      `s` |-> `q`, `G` |-> `Gq`, `tn` |-> `tq`,
      `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] custom_error_terminal_path) >>
  `w2n w + 32 + LENGTH bytes <= q.vs_alloca_next` by decide_tac >>
  simp_tac bool_ss [optionTheory.option_case_def] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`t`,`Gexit`,`tt`] strip_assume_tac) >>
  irule custom_error_tail_outcome_mods >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gexit`,`selector ++ bytes`,`t`,`tt`] >>
  conj_tac
  >- (gen_tac >> irule gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gq`,`q`,`tq`] >> reverse conj_tac >- first_assum MATCH_ACCEPT_TAC >>
      irule gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gv`,`v`,`tv`] >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `t.vs_returndata = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Resume compile_raise_custom_frag_full[encode_rows]:
  map_every qx_gen_tac [`ci`,`cursor_var`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  map_every qx_gen_tac [`i`,`a`,`c`,`vvstate`,`Gcur`,`tcur`,`cursor`,`slot`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i < LENGTH args /\ i < LENGTH saved /\ i < LENGTH tys /\ i < LENGTH vs /\
   i < LENGTH ats` by decide_tac >>
  qpat_assum `!i. i < LENGTH args ==> ?e sv v raw si sm ss vv tv param_tv copy. _`
    (qspec_then `i` (drule_then
      (qx_choosel_then [`e`,`sv`,`vl`,`raw`,`si`,`smi`,`ssi`,`vv`,`tvl`,`ptv`,`copy`]
        (MAP_EVERY assume_tac o CONJUNCTS)))) >>
  qabbrev_tac `ty = lowered_value_type cenv e` >>
  qabbrev_tac `at = EL i ats` >> qabbrev_tac `av = EL i avs` >>
  qabbrev_tac `h = SUM (MAP (abi_embedded_static_size cenv.ce_struct_fields o SND) (TAKE i rows))` >>
  qabbrev_tac `ofst = hl + LENGTH (FLAT (abi_tuple_tails (TAKE i ats) (TAKE i avs)))` >>
  `EL i tys = ty` by
    (simp_tac bool_ss [Abbr `tys`, Abbr `ty`] >>
     qpat_assum `i < LENGTH args` (fn th => PURE_REWRITE_TAC [MATCH_MP EL_MAP th]) >>
     qpat_assum `e = EL i args` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >> REFL_TAC) >>
  `EL i rows = (sv,ty) /\ at = vyper_to_abi_type (get_tenv cx) ty` by
    (qpat_assum `ats = vyper_to_abi_types _ tys` (fn th =>
       simp_tac bool_ss [Abbr `at`, Abbr `rows`, th, abiDecoderMembersTheory.vyper_to_abi_types_MAP]) >>
     asm_simp_tac bool_ss [EL_ZIP, EL_MAP]) >>
  `vyper_to_abi (get_tenv cx) ty vl = SOME av` by
    (qpat_assum `vyper_to_abi_list _ tys vs = SOME avs`
      (assume_tac o cj 3 o MATCH_MP vyperABIRoundtripTheory.vyper_to_abi_list_EL) >>
     simp_tac bool_ss [Abbr `av`] >>
     qpat_assum `EL i tys = ty` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `vl = EL i vs` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `!j. j < LENGTH vs ==> vyper_to_abi _ _ _ = _`
       (qspec_then `i` (drule_then ACCEPT_TAC))) >>
  `h = SUM (MAP (abi_embedded_static_size cenv.ce_struct_fields o SND) (TAKE i rows))` by
    simp_tac bool_ss [Abbr `h`] >>
  `ofst = hl + LENGTH (FLAT (abi_tuple_tails (TAKE i ats) (TAKE i avs)))` by
    simp_tac bool_ss [Abbr `ofst`] >>
  `at = EL i ats /\ av = EL i avs` by simp_tac bool_ss [Abbr `at`, Abbr `av`] >>
  `LENGTH bytes = LENGTH (enc (Tuple ats) (ListV avs))` by
    (qpat_assum `bytes = enc _ _` SUBST1_TAC >> REFL_TAC) >>
  `h = LENGTH (FLAT (abi_tuple_heads hl 0 (TAKE i ats) (TAKE i avs))) /\
   hl <= ofst /\ ofst <= LENGTH bytes /\ h + abi_member_head_size at <= hl /\
   (is_dynamic at ==> ofst + LENGTH (enc at av) <= LENGTH bytes) /\
   (~is_dynamic at ==> LENGTH (enc at av) = abi_member_head_size at) /\
   abi_encoder_layout_valid at av /\ LIST_REL abi_encoder_layout_valid (TAKE i ats) (TAKE i avs)` by
    (match_mp_tac (Q.INST [`off` |-> `ofst`, `n` |-> `LENGTH (bytes:word8 list)`,
       `sf` |-> `cenv.ce_struct_fields`]
       (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:string``, gamma |-> ``:num``]
          abiEncodeValuesMetadataTheory.abi_encode_values_index_bounds)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `LENGTH ats = LENGTH avs /\ ofst <= n-32` by
    (simp_tac bool_ss [Abbr `n`] >> decide_tac) >>
  `(is_dynamic at ==> ofst + LENGTH (enc at av) <= n-32)` by
    (strip_tac >>
     qpat_assum `is_dynamic at ==> ofst + LENGTH (enc at av) <= LENGTH bytes`
       (drule_then assume_tac) >> simp_tac bool_ss [Abbr `n`] >> decide_tac) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid u /\ vv_storage_live H cx sv mid u` by
    (gen_tac >> strip_tac >> conj_tac >> first_assum (drule_then ACCEPT_TAC)) >>
  `compile_abi_encode_value_rows cenv (Var p) cursor h [(sv,ty)] a = ((),c)` by
    (qpat_assum `EL i rows = (sv,ty)` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp_tac bool_ss [Abbr `h`] >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [Abbr `ty`] >>
  mp_tac (Q.INST [`ce` |-> `cenv`, `pbase` |-> `w2n (w:bytes32)`, `capacity` |-> `n`,
    `ty` |-> `lowered_value_type cenv e`,
    `dst` |-> `p`, `saved` |-> `sv`, `sm` |-> `smi`, `ss` |-> `ssi`, `loc` |-> `st.cs_next_id`,
    `su` |-> `a`, `en` |-> `c`, `ee` |-> `mid`, `s` |-> `u`, `G` |-> `G1`, `tn` |-> `tn1`,
    `u` |-> `vvstate`, `Gu` |-> `Gcur`, `tu` |-> `tcur`, `tv` |-> `tvl`, `v` |-> `vl`,
    `shared` |-> `se.cs_next_id`, `off` |-> `ofst`, `cursor_inst` |-> `ci`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    bodyFullExtCallDirectRowTheory.abi_encode_direct_row) >>
  simp_tac bool_ss [] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Finalise compile_raise_custom_frag_full
