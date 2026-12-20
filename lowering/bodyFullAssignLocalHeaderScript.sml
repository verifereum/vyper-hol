(* Full local header store after a source RHS that returns the default value
 * without changing state. The machine step has no constant-cell dependency. *)
Theory bodyFullAssignLocalHeader
Ancestors
  bodyFullAssignLocalEmpty bodyFullMemoryFrames bodySimFull codegenRel
  exprLoweringProps fragGasOriginPtr gasOutcomeInitialDomainMods
  gasOutcomeFullMods[qualified] bodyInvSplit[qualified]
  bodyFullShadowBodyInv[qualified] bodyPtrDefs stateRelProj
  stmtSimAssignMem stmtSimProps vyperStorageTrace vyperStorageFootprint
  vyperTypeSystem vyperTypeInvariants vyperLookup wordLoadStorePtr
  vyperTyping vyperState stmtLowering bodyFullPreds
  allocaFootprint arithmetic assignBasePtrLocalBodyFacts augAssignFullStore
  bodyBinopFragMemory bodyFullUnwrapRun bodyMemoryDefs
  bodyPtrBytestringBuiltinsUintGhost bodyPtrPrecompileBuiltinsArithmeticValue
  bodyFullShared context contextCodegenRel emitHelperProps
  exprPtrCtorImmStore exprPtrUnwrapCopyEdges exprSimCopy exprSimHypsDefs fragExec
  fragExecMem fragGasOriginPtrDead fragGasOriginPtrLoop fragGasSeqPtr
  gasOutcomeFullCompose immutableCopyExecution immutableDeployOperandTransfer
  loweringPosts loweringStateRelDefs memSafeRun memoryLocalRhsProps memoryValueEncoding
  option ptrDiscipline reasonCopySourcePtr stmtSimDeclMem stmtSimDefs targetPlaceSim
  unitTransformDefs valueEncodingProps venomExecSemantics venomInst venomState
  vyperStorageBackend vyperInterpreter gasShadow words
  placeMemoryProtectedFrame finite_map list pair pred_set sum
Libs
  monadsyntax

Theorem assign_local_default_header_full:
  contract_inv mods exps ctx cenv cx /\
  expr_sim_inv_mods mods cenv cx env0 es /\
  lookup_scopes id es.scopes = SOME ent /\
  evaluate_type (get_tenv cx) ty = SOME ent.type /\
  has_length_word ty /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
  has_length_word (expr_type e) /\ is_empty_value_expr e /\
  (!gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
           (INL (default_value ent.type), es with gas_obs := gs)) ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Assign (BaseTarget (NameTarget id)) e]) (stmt_env cenv lctx ret_ty (Assign (BaseTarget (NameTarget id)) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty
      (gas_shadow_stmt (Assign (BaseTarget (NameTarget id)) e)))
    (eval_stmt cx (Assign (BaseTarget (NameTarget id)) e)) es
Proof
  strip_tac >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  conj_tac >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  conj_tac >- simp[] >> strip_tac >>
  drule_all assign_local_identity_rhs_all_tails >> strip_tac >>
  `?vtyp. cenv.ce_var_type id = SOME vtyp /\
          evaluate_type (get_tenv cx) vtyp = SOME ent.type` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
     fs[env_consistent_def, env_scopes_consistent_def, IS_SOME_EXISTS] >>
     metis_tac[]) >>
  `has_length_word vtyp` by
    (Cases_on `ty` >> fs[has_length_word_def, compileEnvTheory.is_bytestring_type_def]
     >- (drule abiValueEncodingTheory.evaluate_type_base_result >> strip_tac >>
         qpat_assum `ent.type = BaseTV _` (fn eq =>
           qpat_assum `evaluate_type _ vtyp = _`
             (SUBST1_TAC o MATCH_MP memoryValueAbiStaticTheory.evaluate_type_BaseTV_result o
              REWRITE_RULE [eq])) >>
         simp[has_length_word_def]) >>
     rename1 `ArrayT et bd` >> Cases_on `bd` >>
     fs[has_length_word_def, compileEnvTheory.is_bytestring_type_def] >>
     drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> strip_tac >>
     qpat_assum `ent.type = ArrayTV _ _` (fn eq =>
       qpat_assum `evaluate_type _ vtyp = _`
         (strip_assume_tac o MATCH_MP memoryValueAbiStaticTheory.evaluate_type_ArrayTV_result o
          REWRITE_RULE [eq])) >>
     simp[has_length_word_def]) >>
  `(case cenv.ce_var_type id of NONE => T | SOME tv => has_length_word tv)` by simp[] >>
  drule_all assign_local_empty_code_parts >> strip_tac >>
  qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC >>
  `ent = entry` by metis_tac[find_containing_scope_lookup, SOME_11] >>
  qpat_x_assum `ent = entry` SUBST_ALL_TAC >>
  qabbrev_tac `H0 = storage_trace_horizon es.storage_trace` >>
  `valid_horizon cx st0 H0 es.storage_trace` by
    fs[Abbr `H0`, vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> _`
    (qspec_then `H0` (fn th => drule th)) >> strip_tac >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  drule_all local_ptr_below_frontier >> strip_tac >>
  `type_memory_size entry.type <= sz` by
    (qpat_assum `local_ptrs_rel _ _ _ _`
       (qspecl_then [`id`,`entry`,`p`,`sz`] mp_tac o
        CONJUNCT1 o REWRITE_RULE [local_ptrs_rel_def]) >> simp[]) >>
  `val_in_memory entry.type (default_value entry.type) (w2n w)
      (mstore (w2n w) 0w s0).vs_memory /\
   val_wf entry.type (default_value entry.type) /\
   32 <= type_memory_size entry.type` by
    (irule memory_length_word_layout >>
     simp[mstore_mem_word_at_same] >> qexistsl_tac [`get_tenv cx`,`ty`] >> simp[]) >>
  `ptr_covers G0 tn0 p s0 sz /\ allocas_from lo s0 /\ lo <= s0.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF H0) lo d cenv cx es G0 tn0 s0`
       (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     simp[] >>
     qpat_assum `!name entry p sz. lookup_scopes name es.scopes = SOME entry /\ _ ==> _`
       (qspecl_then [`id`,`entry`,`p`,`sz`] mp_tac) >> simp[]) >>
  `32 <= sz` by decide_tac >>
  `ptr_covers G0 tn0 p s0 32` by metis_tac[ptr_covers_mono] >>
  `op_taint tn0 (Var p) = {}` by fs[ptr_covers_def] >>
  `w2n w + 32 <= s0.vs_alloca_next` by decide_tac >>
  `compile_store_at_loc cenv.ce_imm_alloca (Var p) (Lit 0w) (SOME LocMemory)
       sa = ((),sb)` by simp[compile_store_at_loc_def] >>
  `eval_operand (Var p) s0 = SOME w` by simp[eval_operand_def] >>
  drule_at (Pat `compile_store_at_loc _ _ _ _ _ = _`) body_assign_empty_scalar_suffix >>
  disch_then (qspecl_then [`w`,`tn0`,`s0`,`lo`,`func`,
    `gas_explicit_sites ctx shadow_ctx`,`ctx`,`PG`,`G0`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `t` (qx_choose_then `Gf` (qx_choose_then `tf`
    (map_every assume_tac o CONJUNCTS o SRULE [])))) >>
  suspend "endpoint"
QED

Resume assign_local_default_header_full[endpoint]:
  qabbrev_tac `ee = es with scopes := pre ++
    (env |+ (id,entry with value := default_value entry.type)) :: rest` >>
  `ee.storage_trace = es.storage_trace` by simp[Abbr `ee`] >>
  rewrite_tac[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >>
  qexists_tac `[]` >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`INL ()`,`ee`,`OK t`,`Gf`,`tf`] >>
  conj_tac >-
    simp[gasSummaryTheory.gas_explicit_def, Abbr `ee`, vyperStateTheory.evaluation_state_fupdcanon] >>
  conj_tac >- simp[] >> gen_tac >>
  rewrite_tac[] >> qpat_assum `ee.storage_trace = _` (rewrite_tac o single) >> strip_tac >>
  conj_tac >- simp[] >> disj1_tac >>
  qexists_tac `t` >> rewrite_tac[] >> BETA_TAC >> qexists_tac `cenv` >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> _`
    (qspec_then `H` (fn th => drule th)) >> strip_tac >>
  `~block_is_terminated sb` by
    (irule emit_void_nonterminator_open >> goal_assum (drule_at Any) >>
     simp[is_terminator_def]) >>
  `local_region cenv es.scopes s0 id (w2n w) sz` by
    (simp[local_region_def] >> metis_tac[]) >>
  `MAP FDOM ee.scopes = MAP FDOM es.scopes` by
    (drule find_containing_scope_structure >> strip_tac >>
     simp[Abbr `ee`, PULL_EXISTS] >>
     `id IN FDOM env` by fs[FLOOKUP_DEF] >>
     simp[pred_setTheory.ABSORPTION_RWT]) >>
  `return_buf_sep d cenv (ee with gas_obs := []) t` by suspend "separation" >>
  `stmt_state_rel H ctx func cenv cx ee t` by
    (simp[Abbr `ee`, stmt_state_rel_inst_idx] >>
     irule local_header_store_state >> simp[] >>
     irule val_in_memory_memory_value_rel >> simp[vyperTypingTheory.default_value_well_typed]) >>
  `return_buf_frame d cenv sb t` by suspend "ret" >>
  `0 < sz` by decide_tac >>
  `lo <= w2n w` by
    (`immutable_decl_sep_mods cenv cx es.scopes s0.vs_vars s0.vs_allocas s0.vs_alloca_next` by
       (rw[bodyInvSplitTheory.immutable_decl_sep_mods_def] >>
        `immutable_alloca_sep func (cenv with ce_module := src) cx es s0` by
          (irule (INST_TYPE [alpha |-> ``:256``]
                    stmt_state_rel_immutable_alloca_sep_source) >> simp[] >>
           qexistsl_tac [`H`,`ctx`] >> first_assum ACCEPT_TAC) >>
        fs[immutable_alloca_sep_def]) >>
     `dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
     `dead_lo_ok_mods H (DF H) lo cenv cx` by
       fs[bodyFullShadowBodyInvTheory.dead_lo_ok_mods_def, dead_lo_ok_def] >>
     drule_all_then ACCEPT_TAC body_full_local_region_lower_bound_mods) >>
  `ghost_inv_at (DF H) lo d cenv cx (ee with gas_obs := []) Gf tf t` by
    suspend "ghost" >>
  `alloca_frame cenv es sa s0 cenv ee t` by suspend "allocation" >>
  `!b. get_storage cx (ee with gas_obs := []) b = get_storage cx es b` by
    (gen_tac >> Cases_on `b` >> simp[Abbr `ee`, get_storage_def]) >>
  `storage_well_formed_on cx (ee with gas_obs := []) (FST H)` by
    (pure_rewrite_tac[storage_well_formed_on_def] >>
     qpat_assum `!b. get_storage cx (ee with gas_obs := []) b = _`
       (pure_rewrite_tac o single) >>
     qpat_assum `storage_well_formed_on cx es (FST H)`
       (ACCEPT_TAC o PURE_REWRITE_RULE [storage_well_formed_on_def])) >>
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Assign (BaseTarget (NameTarget id)) e])
     cenv cx s0 tn0 t tf` by
    (simp[ctor_immutable_kept_def] >>
     rpt gen_tac >> strip_tac >>
     `off + type_memory_size itv <= w2n w` by decide_tac >>
     irule mstore_mem_bytes_at_disjoint >> simp[]) >>
  simp[stmt_lands_def, stmtSimPropsTheory.cenv_top_ext_refl,
       stmt_state_rel_start_gas_obs, alloca_frame_gas_obs] >>
  gvs[pred_setTheory.SUBSET_DEF,ghost_sites_placed_def,mstore_def] >>
  first_assum ACCEPT_TAC
QED


Resume assign_local_default_header_full[separation]:
  simp[return_buf_sep_gas_obs] >>
  irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
  conj_tac
  >- (Cases_on `d` >- simp[] >>
      rename1 `return_buf_sep (SOME buf) _ _ _` >> PairCases_on `buf` >>
      qpat_assum `return_buf_sep (SOME (buf0,buf1)) cenv es s0`
        (mp_tac o CONJUNCT1 o REWRITE_RULE [return_buf_sep_def]) >>
      simp[allocas_from_def, mstore_def]) >>
  qexistsl_tac [`H`,`ctx`,`cx`,`es`,`func`,`s0`,`sa`] >>
  simp[lookup_var_def, mstore_def]
QED

Resume assign_local_default_header_full[ret]:
  irule return_buf_frame_frame >>
  qexistsl_tac [`cenv`,`s0`,`sa`] >>
  drule emitted_insts_emit_void >> strip_tac >> simp[] >>
  rpt strip_tac >>
  qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `x` mp_tac) >> simp[]
QED

Resume assign_local_default_header_full[ghost]:
  `dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
  `stor_taint_ok_at (DF H) tf t` by
    (qpat_assum `ghost_inv_at (DF H) _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     fs[stor_taint_ok_at_def, mstore_def]) >>
  `mem_bytes_at 0 lo t.vs_memory = mem_bytes_at 0 lo s0.vs_memory` by
    (simp[] >> irule mstore_mem_bytes_at_disjoint >> simp[]) >>
  `!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
     val_in_memory entry.type (default_value entry.type) (w2n w) mem` by
    (rpt strip_tac >>
     `mem_word_at (w2n w) mem = 0w` by metis_tac[clean_word_mem_agree] >>
     metis_tac[memory_length_word_layout]) >>
  simp[Abbr `ee`, vyperStateTheory.evaluation_state_fupdcanon] >>
  qmatch_goalsub_abbrev_tac `es' with scopes := _` >>
  `ghost_inv_at (DF H) lo d cenv cx es' G0 tn0 s0` by
    (fs[Abbr `es'`, ghost_inv_at_def] >> metis_tac[ghost_inv_at_def]) >>
  `find_containing_scope id es'.scopes = SOME (pre,env,entry,rest) /\
   local_ptrs_rel func cenv es'.scopes s0 /\
   local_region cenv es'.scopes s0 id (w2n w) sz` by simp[Abbr `es'`] >>
  irule body_full_local_scope_ghost_post >>
  ntac 4 (conj_tac >- gvs[]) >>
  qexistsl_tac [`G0`,`w`,`func`,`32`,`p`,`s0`,`sa`,`sz`,`tn0`] >>
  gnvs[ret_pc_ok_def, pred_setTheory.SUBSET_DEF] >>
  first_assum ACCEPT_TAC
QED

Resume assign_local_default_header_full[allocation]:
  `alloca_frame cenv es sa s0 cenv es s0` by simp[alloca_frame_same] >>
  drule_then irule alloca_frame_region_write >>
  simp[] >> conj_tac >- simp[lookup_var_def, mstore_def] >>
  qexistsl_tac [`w2n w`,`id`,`sz`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  irule mstore_mem_bytes_at_disjoint >> decide_tac
QED

Finalise assign_local_default_header_full
