(*
 * Statement simulation: Assign to a storage or transient variable (#637)
 *
 * self.x = e for a module variable x in storage or transient storage that
 * the lowering holds in one word (its ce_var_type is a word type), with e
 * of a word type.  The source evaluates e, looks x up (lookup_global: a
 * StoragePlace at x's layout slot), reads e's value and writes its
 * encoding at x's declared type at the slot (write_storage_slot).  The
 * lowering evaluates e, takes x's slot as a literal (no code), unwraps the
 * value and stores it with one SSTORE or TSTORE.  Storage and transient
 * storage agree on both sides but at dead bytes (accounts_rel); a write of
 * the word encode_value gives to a one-slot declared region keeps them so,
 * since it leaves the dead bytes as they are.
 *
 * TOP-LEVEL:
 *   eval_assign_toplevel             — the source run: the forced value of
 *                                      e, then write_storage_slot at x's
 *                                      slot
 *   stmt_state_rel_write_storage_word — a one-slot write on both sides
 *                                      that keeps the dead bytes keeps
 *                                      stmt_state_rel
 *   compile_assign_storage_stmt_frag — self.x = e for a storage or
 *                                      transient x held in one word and a
 *                                      word-typed e whose word is x's
 *                                      encoding of e's value, every outcome
 *   compile_assign_storage_typed_stmt_frag — the same when e has x's
 *                                      declared word type and its values
 *                                      are of that type
 *
 * encode_value_word_typed and compile_get_target_ptr_toplevel live in
 * stmtSimAssignStorageFacts.
 *
 * Helpers: assign_storage_word_code_parts,
 *   assign_storage_store_run, assign_storage_word_success_run
 *)

Theory stmtSimAssignStorage
Ancestors
  gasOutcome gasStorage vyperStorageFootprint vyperStorageTrace
  stmtSimAssignStorageFacts stmtSimForced stmtSimDeclPath gasContext fragGasMode
  stmtSimProps
  stmtSimDefs
  exprSimDefs
  loweringPosts
  list rich_list finite_map pred_set
  fragExec stmtSimDeclMem storageStoreFrame
  stmtSimAssign stmtSimAssignMem accountsRelProps exprSimTopLevelProps
  exprLowering stmtLowering emitHelper emitHelperProps exprLoweringProps
  compileEnv loweringStateRelDefs valueEncoding valueEncodingProofs
  vyperInterpreter vyperState vyperStorage vyperStorageBackend vyperValue
  vyperTyping vyperExprNoControl
  venomExecSemantics venomInst venomState
Libs
  monadsyntax

(* ===== The source ===== *)

(* self.x = e for a storage or transient variable x: e's forced value r,
   and on an error that error, on a value v the write of v at x's slot. *)
Theorem eval_assign_toplevel:
  !cx src id e es res es' ts tr typ id_str slot tvt.
    eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src, id))) e) es =
      (res, es') /\
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    evaluate_type (get_tenv cx) typ = SOME tvt ==>
    ?r es1.
      (do result <- eval_expr cx e; read_result cx result od) es = (r, es1) /\
      (!ex. r = INR ex ==> res = INR ex /\ es' = es1 /\ no_control_exc ex) /\
      (!v. r = INL v ==>
           write_storage_slot cx tr (n2w slot) tvt v
             (es1 with storage_trace :=
                es1.storage_trace ++ [StorageRoot tr slot tvt]) = (res, es'))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def] >>
  Cases_on `eval_expr cx e es` >> rename1 `eval_expr cx e es = (r1, es1)` >>
  Cases_on `r1` >> simp[]
  >- (Cases_on `read_result cx x es1` >>
      rename1 `read_result cx x es1 = (r2, es2)` >>
      imp_res_tac read_result_state >> gvs[] >>
      Cases_on `r2` >> simp[]
      >- (simp[Once evaluate_def, bind_def] >>
          simp[Once evaluate_def, lookup_global_def, bind_def,
               lift_option_type_def, return_def, LET_THM, get_place_def,
               ignore_bind_def, record_storage_event_def] >>
          simp[write_place_def] >> strip_tac >> gvs[]) >>
      strip_tac >> gvs[] >>
      drule read_result_no_control >> simp[]) >>
  strip_tac >> gvs[] >>
  imp_res_tac (cj 1 eval_expr_no_control) >> simp[]
QED

Theorem local_ptrs_rel_storage_fields[local]:
  !func cenv sc s a t.
    local_ptrs_rel func cenv sc (s with <|vs_accounts := a|>) =
      local_ptrs_rel func cenv sc s /\
    local_ptrs_rel func cenv sc (s with <|vs_transient := t|>) =
      local_ptrs_rel func cenv sc s
Proof
  simp[local_ptrs_rel_def, local_backed_def, local_region_def,
       lookup_var_def]
QED

(* The source writes the one-slot encoding w of v at slot, a declared
   region of one slot, and Venom stores w there: stmt_state_rel holds after
   both. *)
Theorem stmt_state_rel_write_storage_word:
  !H func cenv cx es s tr slot tvt v w res es' ctx.
    stmt_state_rel H ctx func cenv cx es s /\
    (!u st. storage_dead H tr (update_storage slot u st) =
            storage_dead H tr st) /\
    ~cx.txn.is_static /\
    write_storage_slot cx tr slot tvt v es = (res, es') /\
    encode_value tvt v = SOME [(0, w)] ==>
    res = INL () /\
    stmt_state_rel H ctx func cenv cx es'
      (if tr then tstore slot w s else sstore slot w s)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[write_storage_slot_eq, apply_writes_def, LET_THM] >>
  `s.vs_call_ctx.cc_address = cx.txn.target /\ accounts_rel H cx es s` by
    fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
  qmatch_goalsub_abbrev_tac `stmt_state_rel H ctx _ _ _ es1 s1` >>
  `accounts_rel H cx es1 s1` by
    (Cases_on `tr` >> gvs[Abbr `s1`, Abbr `es1`]
     >- (irule accounts_rel_tstore >>
         simp[] >> qexists_tac `es` >>
         gvs[set_storage_backend_eq, get_storage_def, vfmStateTheory.lookup_account_def]) >>
     irule accounts_rel_sstore >>
     simp[] >>
     qexists_tac `es` >>
     gvs[set_storage_backend_eq, get_storage_def, vfmStateTheory.lookup_account_def]) >>
  `s1.vs_call_ctx = s.vs_call_ctx` by
    (Cases_on `tr` >> simp[Abbr `s1`, sstore_def, tstore_def, LET_THM]) >>
  drule accounts_rel_storage_transient >> strip_tac >>
  `state_rel H func cenv cx es1 s1` by
    (Cases_on `tr` >> gvs[Abbr `s1`, Abbr `es1`] >>
     fs[stmt_state_rel_def, state_rel_def, sstore_def, tstore_def, LET_THM,
        set_storage_def, local_ptrs_rel_storage_fields, immutables_rel_def,
        logs_rel_def] >> gvs[] >> metis_tac[]) >>
  `immutable_alloca_sep func cenv cx es1 s1` by
    (`immutable_alloca_sep func cenv cx es s` by fs[stmt_state_rel_def] >>
     irule immutable_alloca_sep_fields >> qexistsl [`s`, `es`] >>
     simp[] >> Cases_on `tr` >>
     simp[Abbr `s1`, Abbr `es1`, sstore_def, tstore_def, LET_THM,
          set_storage_def, local_region_def, lookup_var_def] >>
     metis_tac[]) >>
  `immutable_base_zero cenv s1` by
    (`immutable_base_zero cenv s` by fs[stmt_state_rel_def] >>
     irule immutable_base_zero_frame >> qexists_tac `s` >>
     Cases_on `tr` >> simp[Abbr `s1`, sstore_def, tstore_def, LET_THM, lookup_var_def]) >>
  `!src tops. ALOOKUP cenv.ce_modules src = SOME tops ==>
     immutable_alloca_sep func (cenv with ce_module := src) cx es1 s1` by
    (rpt strip_tac >>
     irule immutable_alloca_sep_fields >> qexistsl [`s`, `es`] >>
     qpat_assum `stmt_state_rel _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [stmt_state_rel_def]) >>
     Cases_on `tr` >>
     simp[Abbr `s1`, Abbr `es1`, sstore_def, tstore_def, LET_THM,
          set_storage_def, local_region_def, lookup_var_def] >> metis_tac[]) >>
  irule stmt_state_rel_allocas_frame >>
  qpat_assum `immutable_base_zero cenv _` (irule_at Any) >> simp[] >>
  qexistsl [`s`, `es`] >> simp[] >>
  Cases_on `tr` >> simp[Abbr `s1`, sstore_def, tstore_def, LET_THM]
QED

(* ===== The lowering ===== *)

(* The code of self.x = e for a storage or transient x the lowering holds
   in one word and word-typed e: e's value, then one SSTORE or TSTORE at
   x's slot. *)
Theorem assign_storage_word_code_parts:
  !cenv lctx ty nsid e sa sf c func tr slot vtyp.
    stmt_env cenv lctx ty (Assign (BaseTarget (TopLevelNameTarget nsid)) e)
      sa = (c, sf) /\
    FLOOKUP cenv.ce_module_vars nsid =
      SOME (if tr then TransientLoc slot else StorageLoc slot) /\
    cenv.ce_hashmap_info nsid = NONE /\
    cenv.ce_module_var_type nsid = SOME vtyp /\ is_word_type vtyp /\
    is_word_type (expr_type e) /\ fn_has_code sa sf func ==>
    c = cenv /\
    ?sb op.
      lower_value compile_expr cenv (expr_type e) e sa = (op, sb) /\
      emit_void (if tr then TSTORE else SSTORE) [Lit slot; op] sb = ((), sf) /\
      cs_extends sa sb /\ cs_extends sb sf /\
      fn_has_code sa sb func /\ fn_has_code sb sf func
Proof
  rpt gen_tac >> strip_tac >>
  `~has_length_word (expr_type e)` by
    metis_tac[is_word_type_no_length_word] >>
  `~is_slot_aggregate (expr_type e)` by
    (Cases_on `expr_type e` >> gvs[is_word_type_def, is_slot_aggregate_def]) >>
  drule_all compile_get_target_ptr_toplevel >> strip_tac >>
  `?st2 src_vv sb op.
     compile_expr cenv (expr_type e) e sa = (src_vv, st2) /\
     unwrap_value cenv src_vv st2 = (op, sb) /\
     emit_void (if tr then TSTORE else SSTORE) [Lit slot; op] sb = ((), sf) /\
     c = cenv` by
    (drule stmt_env_assign >> strip_tac >>
     qpat_x_assum `c = cenv` SUBST_ALL_TAC >>
     qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
     asm_simp_tac (srw_ss())
       [compile_stmt_def, exprLoweringTheory.expr_can_mutate_def,
     vyperSubscriptOverlapTheory.target_to_expr_def, compile_assign_value_def, comp_bind_def,
        comp_ignore_bind_def, comp_return_def, LET_THM] >>
     Cases_on `compile_expr cenv (expr_type e) e sa` >>
     rename1 `compile_expr _ _ _ _ = (src_vv, st2)` >>
     Cases_on `unwrap_value cenv src_vv st2` >>
     rename1 `unwrap_value _ _ _ = (op, sb)` >>
     Cases_on `tr` >> simp[]
     >- (Cases_on `emit_void TSTORE [Lit slot; op] sb` >>
         rename1 `emit_void _ _ _ = (u, sc)` >> Cases_on `u` >>
         simp[] >> strip_tac >> gvs[comp_bind_def, comp_return_def]) >>
     Cases_on `emit_void SSTORE [Lit slot; op] sb` >>
     rename1 `emit_void _ _ _ = (u, sc)` >> Cases_on `u` >>
     simp[] >> strip_tac >> gvs[comp_bind_def, comp_return_def]) >>
  `lower_value compile_expr cenv (expr_type e) e sa = (op, sb)` by
    simp[lower_value_def, comp_bind_def] >>
  `cs_extends sa sb` by
    metis_tac[cj 2 exprLoweringPropsTheory.compile_expr_grows] >>
  `cs_extends sb sf` by metis_tac[cs_appends_emit_helpers, cs_appends_def] >>
  `fn_has_code sa sb func /\ fn_has_code sb sf func` by
    metis_tac[fn_has_code_split] >>
  metis_tac[]
QED

(* The SSTORE or TSTORE of w at slot, run: it reaches its end, related at
   es' when the store is, with every variable and allocation kept. *)
Theorem assign_storage_store_run:
  !H ctx func cenv cx es' s tr slot op w st st'.
    emit_void (if tr then TSTORE else SSTORE) [Lit slot; op] st = ((), st') /\
    fn_has_code st st' func /\ ~s.vs_halted /\
    ~s.vs_call_ctx.cc_static /\
    s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts /\
    eval_operand op s = SOME w /\
    stmt_state_rel H ctx func cenv cx es'
      (if tr then tstore slot w s else sstore slot w s) ==>
    ?t. stmt_state_rel H ctx func cenv cx es' t /\
        ~t.vs_halted /\ t.vs_current_bb = st'.cs_current_bb /\
        t.vs_inst_idx = LENGTH st'.cs_current_insts /\
        (!x. lookup_var x t = lookup_var x s) /\
        (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==>
                 FLOOKUP t.vs_allocas aid = SOME b) /\
        !fuel r. run_from fuel ctx func t = r /\ (!e. r <> Error e) ==>
                 ?fuel'. run_from fuel' ctx func s = r
Proof
  rpt strip_tac >>
  `eval_operand (Lit slot) s = SOME slot` by simp[eval_operand_def] >>
  drule_all storage_emit_frame_run >> metis_tac[]
QED

(* As an action, self.x = e is e's forced value written at x's slot:
   looking x up reads only cx and records x's root. *)
Theorem eval_assign_toplevel_action:
  !cx src id e ts tr typ id_str slot tvt.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    evaluate_type (get_tenv cx) typ = SOME tvt ==>
    eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src, id))) e) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v. ignore_bind (record_storage_event (StorageRoot tr slot tvt))
             (write_storage_slot cx tr (n2w slot) tvt v))
Proof
  rpt gen_tac >> strip_tac >> simp[FUN_EQ_THM] >> gen_tac >>
  simp[Once evaluate_def, bind_def] >>
  Cases_on `eval_expr cx e x` >> rename1 `eval_expr cx e x = (r1, es1)` >>
  Cases_on `r1` >> simp[] >>
  Cases_on `read_result cx x' es1` >>
  rename1 `read_result cx _ es1 = (r2, es2)` >>
  Cases_on `r2` >> simp[] >>
  simp[Once evaluate_def, bind_def] >>
  simp[Once evaluate_def, lookup_global_def, bind_def,
       lift_option_type_def, return_def, LET_THM, get_place_def,
       write_place_def, ignore_bind_def, record_storage_event_def]
QED

Theorem write_storage_slot_storage_trace:
  write_storage_slot cx tr slot tv v st = (res, st') ==>
  write_storage_slot cx tr slot tv v (st with storage_trace := obs) =
    (res, st' with storage_trace := obs)
Proof
  simp[write_storage_slot_eq] >> Cases_on `tr` >>
  rw[] >> gvs[AllCaseEqs(), set_storage_def, get_storage_def]
QED

(* A storage write reads no gas. *)
Theorem write_storage_slot_gas_obs:
  !cx tr slot tv v es g.
    write_storage_slot cx tr slot tv v (es with gas_obs := g) =
    (FST (write_storage_slot cx tr slot tv v es),
     SND (write_storage_slot cx tr slot tv v es) with gas_obs := g)
Proof
  rpt gen_tac >> simp[write_storage_slot_eq] >>
  Cases_on `cx.txn.is_static` >> Cases_on `encode_value tv v` >>
  Cases_on `tr` >> simp[set_storage_def, get_storage_def]
QED

(* The SSTORE or TSTORE of e's word at x's slot reads no gas. *)
Theorem assign_storage_store_path:
  !ctx func s tr slot op w st st'.
    emit_void (if tr then TSTORE else SSTORE) [Lit slot; op] st = ((), st') /\
    fn_has_code st st' func /\ ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
    s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts /\
    eval_operand op s = SOME w ==>
    gas_marked_path F ctx func s 0
      (OK ((if tr then tstore slot w s else sstore slot w s)
             with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  rpt strip_tac >> irule emit_inst_zero_marked_path >> simp[] >>
  qexistsl_tac [`[Lit slot; op]`, `if tr then TSTORE else SSTORE`, `[]`,
                `st`, `st'`] >>
  Cases_on `tr` >> gvs[emit_void_def, emit_inst_def, is_terminator_def] >>
  simp[step_inst_base_opcode_eqs, mk_inst_def] >>
  fs[mk_inst_def, exec_write2_def, eval_operand_def]
QED

(* From e's post at a value whose word is x's encoding of it: the write
   at x's slot and the store land past the store, and at every horizon
   where e's post holds and x's root is observed they keep
   stmt_state_rel. *)
Theorem assign_storage_word_suffix:
  !H0 ctx func cx lctx cenv e es ee v op t sa sb sf s0 src id ts tr typ id_str
   slot tvt etv.
    expr_post H0 ctx func cenv cx e es sa sb s0 ee v op t /\
    ~cx.txn.is_static /\
    stmt_state_rel H0 ctx func cenv cx es s0 /\ local_ptrs_reserved cenv sa /\
    MAP FDOM ee.scopes = MAP FDOM es.scopes /\
    t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    evaluate_type (get_tenv cx) typ = SOME tvt /\ type_slot_size tvt = 1 /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME etv /\
    is_word_type (expr_type e) /\
    encode_value tvt v = SOME [(0, typed_val_to_w256 etv v)] /\
    emit_void (if tr then TSTORE else SSTORE) [Lit (n2w slot); op] sb =
      ((), sf) /\
    fn_has_code sb sf func /\ ~t.vs_halted /\ ee.gas_obs = [] ==>
    ?ee' t'.
      (!tail. write_storage_slot cx tr (n2w slot) tvt v
                (ee with gas_obs := tail) = (INL (), ee' with gas_obs := tail)) /\
      gas_marked_path F ctx func t 0 (OK t') /\
      !H. expr_post H ctx func cenv cx e es sa sb s0 ee v op t /\
          MEM (tr, n2w slot, tvt) (FST H) /\ regions_consistent (FST H) /\
          value_has_type tvt v ==>
          stmt_post H ctx func cx lctx cenv cenv sa sf es s0 (INL ())
            (ee' with gas_obs := []) t'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all expr_post_alloca_frame >> strip_tac >>
  qpat_x_assum `expr_post H0 _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  `eval_operand op t = SOME (typed_val_to_w256 etv v)` by
    (gvs[expr_val_rel_def] >> metis_tac[]) >>
  Cases_on `write_storage_slot cx tr (n2w slot) tvt v ee` >>
  rename1 `_ = (res, ee')` >>
  `~t.vs_call_ctx.cc_static /\ ~cx.txn.is_static` by
    fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
  `res = INL ()` by
    (qpat_x_assum `write_storage_slot _ _ _ _ _ _ = _` mp_tac >>
     simp[write_storage_slot_eq]) >>
  pop_assum SUBST_ALL_TAC >>
  drule_all assign_storage_store_path >>
  disch_then (qspec_then `ctx` assume_tac) >>
  `ee'.gas_obs = [] /\ ee'.scopes = ee.scopes` by
    (qpat_x_assum `write_storage_slot _ _ _ _ _ _ = _` mp_tac >>
     simp[write_storage_slot_eq] >> Cases_on `tr` >>
     simp[set_storage_def] >> strip_tac >> gvs[]) >>
  `ee' with gas_obs := [] = ee'` by
    simp[evaluation_state_component_equality] >>
  `alloca_frame cenv es sa s0 cenv ee'
     ((if tr then tstore (n2w slot) (typed_val_to_w256 etv v) t
       else sstore (n2w slot) (typed_val_to_w256 etv v) t)
      with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule alloca_frame_same_state >> qexists_tac `t` >>
     Cases_on `tr` >> simp[sstore_def, tstore_def, LET_THM] >>
     qpat_x_assum `alloca_frame _ _ _ _ _ ee t` mp_tac >>
     simp[alloca_frame_def]) >>
  qexistsl_tac [`ee'`,
    `(if tr then tstore (n2w slot) (typed_val_to_w256 etv v) t
      else sstore (n2w slot) (typed_val_to_w256 etv v) t)
     with vs_inst_idx := SUC t.vs_inst_idx`] >>
  conj_tac >- fs[write_storage_slot_gas_obs] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `H` >> strip_tac >>
  drule_all storage_dead_update_word_region >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx ee t /\
   storage_well_formed_on cx ee (FST H)` by fs[expr_post_def] >>
  drule_all stmt_state_rel_write_storage_word >> strip_tac >>
  `storage_well_formed_on cx ee' (FST H)` by
    (`well_formed_type_value tvt` by
       metis_tac[cj 1 vyperTypingTheory.evaluate_type_well_formed] >>
     metis_tac[vyperStorageFootprintTheory.typed_write_preserves_storage_well_formed_on]) >>
  `sf.cs_current_bb = sb.cs_current_bb /\
   LENGTH sf.cs_current_insts = SUC (LENGTH sb.cs_current_insts)` by
    (Cases_on `tr` >>
     gvs[emit_void_def, comp_bind_def, fresh_id_def,
         comp_ignore_bind_def, comp_return_def, emit_def]) >>
  `~block_is_terminated sf` by
    (Cases_on `tr` >> gvs[] >> drule emit_void_nonterminator_open >>
     simp[is_terminator_def]) >>
  simp[stmt_post_def, stmt_lands_def, cenv_top_ext_refl,
       stmt_state_rel_inst_idx] >>
  Cases_on `tr` >>
  gvs[sstore_def, tstore_def, lookup_var_def, LET_THM]
QED

Theorem stmt_post_storage_trace:
  stmt_post H ctx func cx lctx old c sa sf es0 s0 res
    (ee with storage_trace := obs) t =
  stmt_post H ctx func cx lctx old c sa sf es0 s0 res ee t
Proof
  simp[stmt_post_def, alloca_frame_def,
       vyperStorageFootprintTheory.storage_well_formed_on_def]
QED

(* self.x = e for a storage or transient variable x the lowering holds in
   one word (is_word_type vtyp) and e of a word type, for every outcome:
   e's errors exit, and on a value its word is stored at x's slot.  x's
   declared type tvt is constrained by the encoding premise, that e's word
   is how tvt encodes e's value, and by e's values having type tvt, which
   keeps x's root well formed.  compile_assign_storage_typed_stmt_frag
   discharges both when e has x's declared type. *)
Theorem compile_assign_storage_stmt_frag:
  !ctx func cx lctx RetQ cenv ty src id e es ts tr typ id_str slot
   tvt vtyp etv.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    evaluate_type (get_tenv cx) typ = SOME tvt /\ type_slot_size tvt = 1 /\
    cenv.ce_hashmap_info (src, id) = NONE /\
    cenv.ce_module_var_type (src, id) = SOME vtyp /\
    is_word_type vtyp /\ is_word_type (expr_type e) /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME etv /\
    (!gs v es1.
       (do result <- eval_expr cx e; read_result cx result od)
         (es with gas_obs := gs) = (INL v, es1) ==>
       value_has_type tvt v /\
       encode_value tvt v = SOME [(0, typed_val_to_w256 etv v)]) /\
    expr_sim ctx func cenv cx (expr_type e) e es ==>
    stmt_frag ctx func cx lctx RetQ cenv
      (stmt_env cenv lctx ty
         (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      (eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      es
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
  `FLOOKUP cenv.ce_module_vars (src, id) =
     SOME (if tr then TransientLoc (n2w slot) else StorageLoc (n2w slot))` by
    (irule toplevel_storage_ce_vars >>
     gvs[stmt_state_rel_def, state_rel_def] >> metis_tac[]) >>
  drule_all assign_storage_word_code_parts >> strip_tac >>
  rename1 `lower_value _ _ _ _ sa = (op, sB)` >> gvs[] >>
  drule_all eval_assign_toplevel_action >>
  disch_then (qspec_then `e` assume_tac) >>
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
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
         vyperStorageTraceTheory.storage_trace_frame_read_result,
         vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H (es with gas_obs := gs).storage_trace`
       suffices_by simp[] >>
     metis_tac[vyperStorageFootprintTheory.valid_horizon_frame]) >>
  `expr_post H1 ctx func cenv cx e es sa sB s0 ee v op t /\
   t.vs_current_bb = sB.cs_current_bb /\
   t.vs_inst_idx = LENGTH sB.cs_current_insts` by metis_tac[] >>
  `stmt_state_rel H1 ctx func cenv cx es s0` by metis_tac[] >>
  `value_has_type tvt v /\
   encode_value tvt v = SOME [(0, typed_val_to_w256 etv v)]` by
    (qpat_x_assum `!gs v es1. _ ==> value_has_type _ _ /\ _` irule >>
     fs[ETA_THM] >> metis_tac[]) >>
  `MAP FDOM ee.scopes = MAP FDOM es.scopes` by
    (qpat_x_assum `_ (es with gas_obs := gs) = (INL v, ee)`
       (mp_tac o MATCH_MP stmtSimDefsTheory.eval_read_preserves_scopes_dom) >>
     simp[]) >>
  Cases_on `cx.txn.is_static`
  >- (`eval_operand op t = SOME (typed_val_to_w256 etv v)` by
        (gvs[expr_post_def, expr_val_rel_def] >> metis_tac[]) >>
      `t.vs_call_ctx.cc_static` by
        fs[expr_post_def, stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
      `eval_operand (Lit (n2w slot)) t = SOME (n2w slot)` by
        simp[eval_operand_def] >>
      drule_all storage_emit_static_path >>
      disch_then (qspec_then `ctx` assume_tac) >>
      qexistsl_tac [`INR (Error (RuntimeError "write in static context"))`,
        `ee with storage_trace := ee.storage_trace ++ [StorageRoot tr slot tvt]`,
        `Abort ExHalt_abort (halt_state (set_returndata [] t))`] >>
      simp[ignore_bind_def, bind_def, record_storage_event_def, return_def,
           write_storage_slot_eq, exit_result_def, stmt_exit_def, expr_exit_def,
           halt_exit_def]) >>
  drule_all assign_storage_word_suffix >>
  disch_then (qspec_then `lctx` strip_assume_tac) >>
  qexistsl_tac [`INL ()`,
    `ee' with storage_trace := ee.storage_trace ++ [StorageRoot tr slot tvt]`,
    `OK t'`] >>
  rpt conj_tac
  >- (gen_tac >>
      simp[ignore_bind_def, bind_def, record_storage_event_def, return_def] >>
      first_x_assum (qspec_then `tail` assume_tac) >>
      drule write_storage_slot_storage_trace >>
      disch_then (qspec_then `ee.storage_trace ++ [StorageRoot tr slot tvt]`
        mp_tac) >>
      simp[])
  >- first_assum ACCEPT_TAC >>
  disj1_tac >> simp[] >> qx_gen_tac `H` >> strip_tac >>
  `valid_horizon cx st0 H ee.storage_trace /\
   MEM (tr, n2w slot, tvt) (FST H) /\ regions_consistent (FST H)` by
    fs[vyperStorageFootprintTheory.valid_horizon_def,
       vyperStorageFootprintTheory.storage_observations_ok_def,
       listTheory.EVERY_APPEND,
       vyperStorageFootprintTheory.storage_trace_regions_def] >>
  `stmt_post H ctx func cx lctx cenv cenv sa sb es s0 (INL ()) ee' t'`
    suffices_by simp[stmtSimDeclComposeTheory.stmt_post_end_gas_obs,
                     stmt_post_storage_trace] >>
  `stmt_post H ctx func cx lctx cenv cenv sa sb es s0 (INL ())
     (ee' with gas_obs := []) t'` by
    (first_x_assum irule >> metis_tac[]) >>
  fs[stmtSimDeclComposeTheory.stmt_post_end_gas_obs]
QED

(* self.x = e when e has x's declared word type typ and its values are of
   that type: the encoding premise is encode_value_word_typed. *)
Theorem compile_assign_storage_typed_stmt_frag:
  !ctx func cx lctx RetQ cenv ty src id e es ts tr typ id_str slot
   tvt vtyp.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr typ, id_str) /\
    lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
    expr_type e = typ /\ is_word_type typ /\
    evaluate_type (get_tenv cx) typ = SOME tvt /\
    cenv.ce_hashmap_info (src, id) = NONE /\
    cenv.ce_module_var_type (src, id) = SOME vtyp /\
    is_word_type vtyp /\
    (!gs v es1.
       (do result <- eval_expr cx e; read_result cx result od)
         (es with gas_obs := gs) = (INL v, es1) ==>
       value_has_type tvt v) /\
    expr_sim ctx func cenv cx (expr_type e) e es ==>
    stmt_frag ctx func cx lctx RetQ cenv
      (stmt_env cenv lctx ty
         (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      (eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src, id))) e))
      es
Proof
  rpt strip_tac >>
  `!gs v es1.
     (do result <- eval_expr cx e; read_result cx result od)
       (es with gas_obs := gs) = (INL v, es1) ==>
     value_has_type tvt v /\
     encode_value tvt v = SOME [(0, typed_val_to_w256 tvt v)]` by
    (rpt gen_tac >> strip_tac >> conj_tac >- metis_tac[] >>
     irule encode_value_word_typed >> metis_tac[]) >>
  drule_all exprSimUnwrapTheory.word_type_slot_size >> strip_tac >>
  gvs[] >> drule_all compile_assign_storage_stmt_frag >> simp[]
QED
