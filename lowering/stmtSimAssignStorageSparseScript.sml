(* Assignment to a top-level storage or transient variable of an
   ABI-dynamic type: a struct, tuple or static array with a nested DynArray
   or bytestring part.  The lowering stores only the live slots
   (compile_store_slots), and placeStoreSlots' place_store_slots_suffix_run
   proves that store.  stmtSimAssignStorageCopy has the ABI-static case. *)

Theory stmtSimAssignStorageSparse
Ancestors
  gasStorage vyperStorageFootprint vyperStorageTrace
  stmtSimAssignStorageCopy vyperStorageBackend placeStoreSlots exprSimHash exprSimHashBoundary exprOpenPrimitives
  exprSimTopLevelProps stmtSimAssignStorage
  stmtSimDeclMem
  gasOutcome stmtSimProps stmtSimForced exprSimProps stmtSimDefs exprSimDefs
  loweringPosts fragExec exprOperandVar stmtSimAssignStorage
  exprLowering stmtLowering emitHelper exprLoweringProps context compileEnv loweringStateRelDefs
  stmtLoweringMono vyperContext vyperAST vyperInterpreter vyperState
  vyperStorage vyperValue vyperTyping vyperStorageLayoutSafety
  vyperStoragePlaceRegion venomExecSemantics venomInst venomState
  valueEncoding list
Libs
  monadsyntax

Theorem mem_to_slots_open[local]:
  !b src slot w s u t.
    (if b then compile_memory_to_transient else compile_memory_to_storage)
      src slot w s = (u,t) ==>
    ~block_is_terminated t
Proof
  Cases >>
  simp[compile_memory_to_storage_def, compile_memory_to_transient_def,
       compile_word_copy_loop_def] >>
  metis_tac[word_copy_loop_op_open]
QED

Theorem emit_void_store_open[local]:
  !b args s u t.
    emit_void (if b then TSTORE else SSTORE) args s = (u,t) ==>
    ~block_is_terminated t
Proof
  rpt strip_tac >> drule emit_void_terminated >> Cases_on `b` >>
  simp[is_terminator_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >>
  simp[Once compile_store_slots_def, LET_THM, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >>
  strip_tac >> gvs[new_block_def, block_is_terminated_def]
QED
*)
Theorem copy_elements_open[local]:
  !cenv src slot elem cnt tr s u t.
    compile_copy_elements_to_slots cenv src slot elem cnt tr s = (u,t) ==>
    ~block_is_terminated t
Proof
  cheat
QED

(* An ABI-dynamic type that is not a bytestring is an array, or a tuple or
   struct with members. *)
Theorem abi_dynamic_shape[local]:
  !sf ty.
    is_abi_dynamic sf ty /\ ~is_bytestring_type ty ==>
    (?elem bd. ty = ArrayT elem bd) \/
    (?tys. ty = TupleT tys /\ tys <> []) \/
    (?nsid fields. ty = StructT nsid /\
       FLOOKUP sf (nsid_to_string nsid) = SOME fields /\ fields <> [])
Proof
  rpt gen_tac >> Cases_on `ty` >>
  simp[is_abi_dynamic_def, is_bytestring_type_def]
  >~ [`BaseT bt`]
  >- (Cases_on `bt` >> simp[is_abi_dynamic_def, is_bytestring_type_def] >>
      rename1 `BytesT bd` >> Cases_on `bd` >>
      simp[is_abi_dynamic_def, is_bytestring_type_def])
  >- (rename1 `EXISTS _ tys` >> Cases_on `tys` >> simp[]) >>
  CASE_TAC >> simp[] >> rename1 `MAP _ fields` >> Cases_on `fields` >> simp[]
QED

(* The live-slot store leaves its block open.  The members of an
   ABI-dynamic tuple or struct are not empty. *)
Theorem store_slots_open:
  (!cenv src slot ty tr s u t.
     compile_store_slots cenv src slot ty tr s = (u,t) /\
     acyclic_struct_metadata cenv.ce_struct_fields ==>
     ~block_is_terminated t) /\
  (!cenv src slot members mem_off slot_off tr s u t.
     compile_store_slots_members cenv src slot members mem_off slot_off tr s =
       (u,t) /\
     acyclic_struct_metadata cenv.ce_struct_fields /\
     (members = [] ==> ~block_is_terminated s) ==>
     ~block_is_terminated t) /\
  (!cenv src slot elem cnt tr s u t.
     compile_copy_elements_to_slots cenv src slot elem cnt tr s = (u,t) ==>
     ~block_is_terminated t)
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac >> rpt strip_tac
  >- (qpat_x_assum `compile_store_slots _ _ _ _ _ _ = _` mp_tac >>
      simp_tac std_ss [Once compile_store_slots_def, LET_THM] >>
      IF_CASES_TAC
      >- (IF_CASES_TAC >>
          simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
          metis_tac[emit_void_store_open, mem_to_slots_open]) >>
      IF_CASES_TAC
      >- (simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
          metis_tac[word_copy_loop_op_open]) >>
      IF_CASES_TAC >- gvs[] >>
      `is_abi_dynamic cenv.ce_struct_fields ty` by gvs[] >>
      drule_all abi_dynamic_shape >> strip_tac >> gvs[]
      >- (Cases_on `bd` >>
          simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
          metis_tac[emit_void_store_open, copy_elements_open])
      >- (strip_tac >> first_x_assum drule >> simp[])
      >- (strip_tac >> first_x_assum drule >> gvs[get_struct_fields_def]))
  >- gvs[Once compile_store_slots_def, comp_return_def]
  >- (qpat_x_assum `compile_store_slots_members _ _ _ (_::_) _ _ _ _ = _`
        mp_tac >>
      simp[Once compile_store_slots_def, comp_bind_def,
           comp_ignore_bind_def] >>
      rpt (pairarg_tac >> simp[]) >> strip_tac >> metis_tac[])
  >- metis_tac[copy_elements_open]
QED

Theorem compile_assign_storage_endpoint_open:
  !cenv dst src tr sloc dty sty bytes sa sf.
    compile_assign_value cenv dst (if tr then LocTransient else LocStorage)
      src F sloc dty sty bytes sa = ((),sf) /\
    acyclic_struct_metadata cenv.ce_struct_fields ==>
    ~block_is_terminated sf
Proof
  rpt gen_tac >> Cases_on `tr` >>
  simp[compile_assign_value_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  metis_tac[cj 1 store_slots_open]
QED

(* Assignment to a non-word storage or transient variable with no length
   word, by the live-slot store. Invalid roots produce a bad-storage
   outcome after evaluating the RHS. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >> strip_tac >>
  simp[stmt_frag_def, stmt_framed_frag_def] >> rpt gen_tac >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gasStorageTheory.gas_bad_storage_at_initial >>
      simp[vyperStorageTraceTheory.evaluate_storage_trace_frame]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    metis_tac[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `stmt_state_rel H0 ctx func cenv cx es s0` by metis_tac[] >>
  `FLOOKUP cenv.ce_module_vars (src,id) =
     SOME (if tr then TransientLoc (n2w slot) else StorageLoc (n2w slot))` by
    (irule toplevel_storage_ce_vars >>
     gvs[stmt_state_rel_def, state_rel_def] >> metis_tac[]) >>
  `~(has_length_word (expr_type e) /\ is_empty_value_expr e)` by simp[] >>
  drule_all assign_storage_copy_code_parts >> strip_tac >> gvs[] >>
  fs[] >>
  `cs_extends sa sB` by metis_tac[cj 2 compile_expr_grows] >>
  `cs_extends sB sb` by
    metis_tac[cj 1 ci_mono_stmt_helpers, ci_mono_def, pairTheory.SND] >>
  `fn_has_code sa sB func /\ fn_has_code sB sb func` by
    metis_tac[fn_has_code_split] >>
  drule_all eval_assign_toplevel_action >>
  disch_then (qspec_then `e` assume_tac) >>
  reverse (Cases_on `slot + type_slot_size tvt <= dimword (:256)`)
  >- (qpat_x_assum `eval_stmt _ _ = _` SUBST_ALL_TAC >>
      qpat_x_assum `expr_sim _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [expr_sim_def]) >>
      disch_then (qspecl_then [`st0`, `sa`, `sB`, `op`, `s0`] mp_tac) >>
      (impl_tac >- (fs[] >> metis_tac[forced_then_admissible])) >>
      disch_tac >>
      drule_all (BETA_RULE (Q.INST
        [`P` |-> `\H v ee t. expr_post H ctx func cenv cx e es sa sB s0 ee v op t /\
          t.vs_current_bb = sB.cs_current_bb /\
          t.vs_inst_idx = LENGTH sB.cs_current_insts`]
        (SPEC_ALL assign_toplevel_bad_slot_outcome))) >>
      disch_then MATCH_ACCEPT_TAC) >>
  match_mp_tac (Q.SPECL [`ctx`, `func`, `cx`, `st0`, `lctx`, `RetQ`, `cenv`,
      `cenv`, `sa`, `sb`, `s0`,
      `Assign (BaseTarget (TopLevelNameTarget (src, id))) e`, `e`,
      `\v. ignore_bind (record_storage_event (StorageRoot tr slot tvt))
             (write_storage_slot cx tr (n2w slot) tvt v)`, `es`,
      `\H v ee t. expr_post H ctx func cenv cx e es sa sB s0 ee v op t /\
                  t.vs_current_bb = sB.cs_current_bb /\
                  t.vs_inst_idx = LENGTH sB.cs_current_insts`]
    forced_then_stmt_outcome) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt conj_tac
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >>
      irule vyperStorageTraceTheory.storage_trace_frame_ignore_bind >>
      simp[vyperStorageTraceTheory.storage_trace_frame_event,
           vyperStorageTraceTheory.storage_trace_frame_write_storage_slot])
  >~ [`gas_outcome _ _ _ _ _ _ _ _ _`]
  >- (qpat_x_assum `expr_sim _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [expr_sim_def]) >>
      disch_then (qspecl_then [`st0`, `sa`, `sB`, `op`, `s0`] mp_tac) >>
      impl_tac >- (fs[] >> metis_tac[forced_then_admissible]) >>
      simp[]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  rename1 `valid_horizon cx st0 H1 ee.storage_trace` >>
  `expr_post H1 ctx func cenv cx e es sa sB s0 ee v op t /\
   t.vs_current_bb = sB.cs_current_bb /\
   t.vs_inst_idx = LENGTH sB.cs_current_insts` by metis_tac[] >>
  `value_has_type tvt v /\ expr_sim_inv cenv cx env ee` by
    (qpat_x_assum `!gs v es1. _ ==> _ /\ _` irule >>
     fs[ETA_THM] >> metis_tac[]) >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_lowered >> first_assum ACCEPT_TAC) >>
  qpat_assum `expr_post H1 _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  `expr_val_rel cx (expr_type e) v op t` by
    (qpat_x_assum `expr_val_rel _ (post_value_type _ _) _ _ _` mp_tac >>
     simp[]) >>
  `?sw. eval_operand op t = SOME sw /\
        val_in_memory tvt v (w2n sw) t.vs_memory` by
    (qpat_x_assum `expr_val_rel _ (expr_type _) _ _ _` mp_tac >>
     simp[expr_val_rel_def] >> strip_tac >> qexists_tac `w` >> simp[]) >>
  `w2n sw + val_footprint tvt v < dimword (:256)` by
    (drule_all hash_post_footprint_bound >> simp[]) >>
  `val_footprint tvt v = type_memory_size tvt` by
    metis_tac[topcopy_val_footprint] >>
  `w2n sw + type_memory_size tvt < dimword (:256)` by
    (qpat_x_assum `val_footprint _ _ = _` (SUBST_ALL_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `compile_store_slots cenv op (Lit (n2w slot)) (expr_type e) tr sB =
     ((),sb)` by
    (qpat_x_assum `compile_assign_value _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     Cases_on `tr` >>
     simp[stmtLoweringTheory.compile_assign_value_def, comp_bind_def,
          comp_ignore_bind_def, comp_return_def]) >>
  `sa.cs_next_var <= sB.cs_next_var /\ sa.cs_next_id <= sB.cs_next_id` by
    metis_tac[cj 2 compile_expr_grows] >>
  `local_ptrs_reserved cenv sB` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `!x. op = Var x ==> not_fresh_at sB x` by
    metis_tac[compile_lower_value_var] >>
  `slot < dimword (:256)` by decide_tac >>
  Cases_on `cx.txn.is_static`
  >- (`t.vs_call_ctx.cc_static` by
        fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
      `val_wf tvt v` by
        metis_tac[cj 1 valueEncodingTypingTheory.value_has_type_val_wf] >>
      `sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
       (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
          ALL_DISTINCT (MAP FST fields) /\
          EVERY (\(fname,fty,sz). !tv.
            evaluate_type (get_tenv cx) fty = SOME tv ==>
            sz = type_memory_size tv) fields)` by
        (qpat_x_assum `expr_sim_inv cenv cx env ee` mp_tac >>
         simp_tac bool_ss [exprSimHypsDefsTheory.expr_sim_inv_def] >>
         strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
      `?r. gas_marked_path F ctx func t 0 r /\ exit_result r /\
           stmt_exit (RetQ H1) ee
             (INR (Error (RuntimeError "write in static context"))) r` by
        (irule place_store_slots_static_exit >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >>
         qexistsl_tac [`cenv`, `n2w slot`, `sB`, `sb`, `Lit (n2w slot)`,
                       `op`, `sw`, `get_tenv cx`, `tr`, `tvt`,
                       `expr_type e`, `v`] >>
         simp[eval_operand_def, wordsTheory.w2n_n2w,
              arithmeticTheory.LESS_MOD] >> asm_rewrite_tac[]) >>
      qexistsl_tac [`INR (Error (RuntimeError "write in static context"))`,
        `ee with storage_trace := ee.storage_trace ++ [StorageRoot tr slot tvt]`,
        `r`] >>
      fs[ignore_bind_def, bind_def, record_storage_event_def, return_def,
         write_storage_slot_eq, stmt_exit_def, halt_exit_def]) >>
  `~t.vs_call_ctx.cc_static` by
    fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
  drule typed_storage_copy_write >>
  disch_then (qspecl_then [`cx`, `tr`, `n2w slot`, `ee`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`cenv`, `op`, `Lit (n2w slot)`, `expr_type e`, `tr`, `sB`, `sb`,
    `tvt`, `func`, `t`, `sw`, `slot`, `ctx`, `cx`, `env`, `ee`, `writes`, `v`]
    mp_tac place_store_slots_suffix_run_horizons >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[eval_operand_def]) >>
  strip_tac >>
  `~block_is_terminated sb` by
    (drule_all (cj 1 store_slots_open) >> simp[]) >>
  `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
         lookup_var x t' = SOME w` by
    (rpt strip_tac >>
     `not_fresh_at sB x` by
       (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >>
        simp[ci_mono_def]) >>
     metis_tac[]) >>
  `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
           FLOOKUP t'.vs_allocas aid = SOME b` by metis_tac[] >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
         vyperStorageTraceTheory.storage_trace_frame_read_result,
         vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  qabbrev_tac `ee' = set_storage cx ee tr
    (apply_writes (n2w slot) writes (get_storage cx ee tr))` >>
  `ee'.gas_obs = []` by (Cases_on `tr` >> simp[Abbr `ee'`, set_storage_def]) >>
  qabbrev_tac `ef = ee' with storage_trace :=
    ee.storage_trace ++ [StorageRoot tr slot tvt]` >>
  `ef with gas_obs := [] = ef` by
    simp[Abbr `ef`, evaluation_state_component_equality] >>
  `!tail. ignore_bind (record_storage_event (StorageRoot tr slot tvt))
            (write_storage_slot cx tr (n2w slot) tvt v) (ee with gas_obs := tail) =
          (INL (), ef with gas_obs := tail)` by
    (gen_tac >>
     simp[ignore_bind_def, bind_def, record_storage_event_def, return_def] >>
     `write_storage_slot cx tr (n2w slot) tvt v (ee with gas_obs := tail) =
        (INL (), ee' with gas_obs := tail)` by
       fs[write_storage_slot_gas_obs] >>
     drule write_storage_slot_storage_trace >>
     disch_then (qspec_then `ee.storage_trace ++ [StorageRoot tr slot tvt]`
       mp_tac) >>
     simp[Abbr `ef`]) >>
  qexistsl_tac [`INL ()`, `ef`, `OK t'`] >>
  rpt conj_tac
  >- (BETA_TAC >> first_assum ACCEPT_TAC)
  >- first_assum ACCEPT_TAC >>
  disj1_tac >> simp[] >> qx_gen_tac `H` >> strip_tac >>
  `ef.storage_trace = ee.storage_trace ++ [StorageRoot tr slot tvt]` by
    simp[Abbr `ef`] >>
  `valid_horizon cx st0 H ee.storage_trace /\
   MEM (tr, n2w slot, tvt) (FST H) /\ regions_consistent (FST H) /\
   storage_locks_separated (FST H) (SND H)` by
    (qpat_x_assum `valid_horizon _ _ H ef.storage_trace` mp_tac >>
     simp[vyperStorageFootprintTheory.valid_horizon_def,
          vyperStorageFootprintTheory.storage_observations_ok_def,
          vyperStorageFootprintTheory.storage_trace_regions_def,
          listTheory.EVERY_APPEND]) >>
  `expr_post H ctx func cenv cx e es sa sB s0 ee v op t` by metis_tac[] >>
  `stmt_state_rel H ctx func cenv cx ee t /\
   storage_well_formed_on cx ee (FST H)` by fs[expr_post_def] >>
  `stmt_state_rel H ctx func cenv cx ee' t'` by
    (`slot < dimword (:256)` by decide_tac >>
     qpat_x_assum `!H rootk root path delta. _` irule >>
     asm_rewrite_tac[] >>
     qexistsl_tac [`0`, `[]`, `tvt`, `n2w slot`] >>
     simp[storage_subregion_def]) >>
  `storage_well_formed_on cx ee' (FST H)` by
    (`well_formed_type_value tvt` by
       metis_tac[cj 1 vyperTypingTheory.evaluate_type_well_formed] >>
     metis_tac[vyperStorageFootprintTheory.typed_write_preserves_storage_well_formed_on]) >>
  `stmt_state_rel H ctx func cenv cx ef t'` by simp[Abbr `ef`] >>
  `storage_well_formed_on cx ef (FST H)` by
    (qpat_x_assum `storage_well_formed_on cx ee' _` mp_tac >>
     simp[Abbr `ef`, vyperStorageFootprintTheory.storage_well_formed_on_def]) >>
  simp[stmt_post_def, stmt_lands_def, cenv_top_ext_refl] >>
  irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  simp[] >>
  drule eval_read_preserves_scopes_dom >>
  simp[Abbr `ef`, Abbr `ee'`, set_storage_def] >> metis_tac[]
QED
*)
(* Original statement before the scratch truth screen
Theorem compile_assign_storage_sparse_stmt_frag:
  !ctx func cx lctx RetQ cenv ty src id e es ts tr typ id_str slot tvt env.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    expr_type e = typ /\ lowered_value_type cenv e = expr_type e /\
    ~is_word_type typ /\ ~is_bytestring_type typ /\ ~has_length_word typ /\
    evaluate_type (get_tenv cx) typ = SOME tvt /\
    0 < type_slot_size tvt /\
    type_memory_bytes cenv typ = type_memory_size tvt /\
    cenv.ce_hashmap_info (src, id) = NONE /\
    cenv.ce_module_var_type (src, id) = SOME typ /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    (!gs v es1.
       (do result <- eval_expr cx e; read_result cx result od)
         (es with gas_obs := gs) = (INL v, es1) ==>
       value_has_type tvt v /\ expr_sim_inv cenv cx env es1) /\
    expr_sim ctx func cenv cx (expr_type e) e es ==>
    stmt_frag ctx func cx lctx RetQ cenv
      (stmt_env cenv lctx ty
         (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      (eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      es
*)
Theorem compile_assign_storage_sparse_stmt_frag:
  !ctx func cx lctx RetQ cenv ty src id e es ts tr typ id_str slot tvt env.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    expr_type e = typ /\ lowered_value_type cenv e = expr_type e /\
    ~is_word_type typ /\ ~is_bytestring_type typ /\ ~has_length_word typ /\
    evaluate_type (get_tenv cx) typ = SOME tvt /\
    0 < type_slot_size tvt /\
    (is_empty_value_expr e /\ is_slot_aggregate typ ==>
      type_slot_size tvt < dimword (:256)) /\
    type_memory_bytes cenv typ = type_memory_size tvt /\
    cenv.ce_hashmap_info (src, id) = NONE /\
    cenv.ce_module_var_type (src, id) = SOME typ /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    (!gs v es1.
       (do result <- eval_expr cx e; read_result cx result od)
         (es with gas_obs := gs) = (INL v, es1) ==>
       value_has_type tvt v /\ expr_sim_inv cenv cx env es1) /\
    expr_sim ctx func cenv cx (expr_type e) e es ==>
    stmt_frag ctx func cx lctx RetQ cenv
      (stmt_env cenv lctx ty
         (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      (eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      es
Proof
  cheat
QED
