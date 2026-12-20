(* The Range body request prefix at a fixed condition-label layout. *)
Theory s1PrefixForRangeCons
Ancestors
  bodyFullForRange bodyFullShared[qualified,ignore_grammar]
  s1PrefixForHandlers s1PrefixCompose s1PrefixInvalidTraceDomain
  s1PrefixDefs s1PrefixPreds bodyFullPreds vyperState vyperStorageTrace
  bodyFullPredsMods[qualified] gasOutcomeFullMods[qualified]
  s1PrefixStmtFullApply[qualified]
Libs rangeRoundEntryLib[qualified]

val _ = Parse.hide "body";

(* Extract only the fixed-layout entry premises and the full rule's Inv
   equation, source and input. Do not carry its outcome postconditions over. *)
local
  fun require test msg = if test then () else raise Fail ("Range cons: " ^ msg)
  fun named name vars =
    case List.filter (fn v => #1 (dest_var v) = name) vars of
      [v] => v
    | _ => raise Fail ("Range cons: expected exactly one binder named " ^ name)
  fun headed c tm = same_const c (#1 (strip_comb tm))
  fun same_vars xs ys = length xs = length ys andalso ListPair.allEq (uncurry aconv) (xs,ys)
  fun distinct [] = true
    | distinct (x::xs) = not (List.exists (aconv x) xs) andalso distinct xs
  fun select pred ts =
    case List.filter pred ts of
      [t] => t
    | _ => raise Fail "Range cons: expected exactly one matching clause"
  fun boundary tm =
    let
      val (static_vars, rule) = strip_forall tm
      val (static, result) = dest_imp rule
      val (layout_vars, pkg) = strip_exists result
    in (static_vars, static, layout_vars, pkg) end
  val entry_statement = concl (Q.INST [`retaint` |-> `F`] range_full_body_entry)
  val (entry_static_vars, _, entry_layout_vars, entry) = boundary entry_statement
  val (full_helpers, full_result) = dest_imp (concl (PURE_REWRITE_RULE [boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] (Q.INST [`keep_ctor` |-> `F`, `retaint` |-> `F`] range_full_round)))
  val _ = require (List.exists (aconv entry_statement)
                    (strip_conj full_helpers)) "wrong full entry assumption"
  val (static_vars, static, layout_vars, full_pkg) = boundary full_result
  (* These exports deliberately use the very same typed binders. Require
     that here, so their free occurrences compose without any substitution. *)
  val _ = require (same_vars entry_static_vars static_vars andalso
                   same_vars entry_layout_vars layout_vars) "layout binders changed"
  val entry_rule = List.last (strip_conj entry)
  val (entry_vars, entry_imp) = strip_forall entry_rule
  val (entry_pre, entry_post) = dest_imp entry_imp
  val _ = require (is_conj entry_post andalso
                   List.exists (headed ``gas_admissible``) (strip_conj entry_pre) andalso
                   List.exists (headed ``body_stmts_full_ok_mods``) (strip_conj entry_post) andalso
                   List.exists (fn v => #1 (dest_var v) = "k") entry_vars)
                  "expected a cons-to-body entry rule"
  val (range_vars, range_imp) = strip_forall (List.last (strip_conj full_pkg))
  val (geometry, inv_rule) = dest_imp range_imp
  val (inv_vars, inv_imp) = strip_forall inv_rule
  val (invariants, cons_rule) = dest_imp inv_imp
  val inv = named "Inv" inv_vars
  val inv_eq = select (fn p => is_eq p andalso aconv (lhs p) inv) (strip_conj invariants)
  val (cons_vars, cons_imp) = strip_forall cons_rule
  val (cons_pre, outcome) = dest_imp cons_imp
  val (outcome_head, [_, params, _, cx, st0, source, states, _, _]) = strip_comb outcome
  val _ = require (same_const outcome_head ``gas_outcome_full_mods``) "wrong full conclusion"
  val lookup = fn n => named n (static_vars @ range_vars @ cons_vars)
  val a = lookup "a"
  val rs = lookup "rs"
  val es = lookup "es"
  val s = lookup "s"
  val g = lookup "G"
  val tn = lookup "tn"
  val id = lookup "id"
  val tyv = lookup "tyv"
  val body = lookup "body"
  val lctx = lookup "lctx"
  val _ = require (aconv states ``(^es,^s,^g,^tn)`` andalso
    aconv source ``do v <- read_result ^cx ^a;
      push_scope_with_var ^id ^tyv v;
      finally (try (do eval_stmts ^cx ^body; return F od)
                   handle_loop_exception) pop_scope od``) "wrong round source or input"
  val _ = require (List.exists (aconv
    ``gas_admissible (eval_for ^cx ^tyv ^id ^body NONE (^a :: ^rs))
         (stmt_res_ok ^lctx) ^es``) (strip_conj cons_pre)) "wrong round guard"
  val (_, [_,_,_,_,_,_,_,vs]) =
    strip_comb (select (headed ``body_for_full_ok_mods``) (strip_conj geometry))
  (* The prefix tree is single-module: fix the module list to [(NONE,tops)]. *)
  val [mods, exps] = map (fn name => named name (free_vars entry_statement)) ["mods", "exps"]
  val tops = lookup "tops"
  val one_module = subst
    [mods |-> ``[(NONE,^tops)] : ^(ty_antiq (type_of mods))``,
     exps |-> ``[] : ^(ty_antiq (type_of exps))``]
  val vars = static_vars @ layout_vars @ range_vars @ [inv] @ cons_vars
  val _ = require (distinct vars) "duplicate binder"
  val statement = list_mk_forall (static_vars, one_module (
    mk_imp (static, list_mk_forall (layout_vars, mk_imp (entry,
      list_mk_forall (range_vars @ [inv],
        mk_imp (``^geometry /\ body_for_prefix_ok ^cx ^tyv ^id ^body ^vs /\ ^inv_eq``,
          list_mk_forall (cons_vars,
            mk_imp (cons_pre, ``gas_prefix_full ^params ^cx ^st0 ^source ^states``)))))))))
in
  val range_cons_prefix_statement =
    (require (null (free_vars statement)) "a binder escaped"; statement)
end

Theorem range_cons_prefix:
  ^range_cons_prefix_statement
Proof
  rpt gen_tac >> strip_tac >>
  map_every qx_gen_tac rangeRoundEntryLib.layout_names >>
  disch_then rangeRoundEntryLib.assume_layout >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `clean =
    finally (try (do eval_stmts cx body; return F od) handle_loop_exception) pop_scope` >>
  `storage_trace_frame clean` by
    (simp[NoAsms, Abbr `clean`] >>
     irule storage_trace_frame_finally >> simp[NoAsms, storage_trace_frame_pop_scope] >>
     irule storage_trace_frame_try >> simp[NoAsms, storage_trace_frame_loop_handler] >>
     irule storage_trace_frame_ignore_bind >>
     simp[NoAsms, storage_trace_frame_return, cj 2 evaluate_storage_trace_frame]) >>
  Cases_on `storage_trace_domain cx st0 es.storage_trace`
  >- suspend "enter" >>
  irule gas_prefix_full_invalid_trace_domain >>
  asm_rewrite_tac [] >>
  irule storage_trace_frame_bind_all >>
  simp[NoAsms, storage_trace_frame_read_result] >> gen_tac >>
  irule storage_trace_frame_ignore_bind >>
  simp[storage_trace_frame_state_updates]
QED

Resume range_cons_prefix[enter]:
  rangeRoundEntryLib.establish_invariant >>
  (* Pin the runtime state before matching the many entry premises. *)
  asm_x "enter_cons" (fn entry =>
    qpat_assum `alloca_frame cenv es0 sa s0 cenv es s`
      (mp_then (Pat `alloca_frame _ _ _ _ _ _ _`) mp_tac entry)) >>
  disch_then (drule_all_then
    (strip_assume_tac o CONV_RULE (TOP_DEPTH_CONV BETA_CONV) o
     PURE_REWRITE_RULE [LET_THM])) >>
  `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` by
    drule_then ACCEPT_TAC contractInvContextPropsTheory.contract_inv_singleton_source_modules >>
  `cenv.ce_module = NONE` by
    (qpat_assum `module_body_inv _ cenv.ce_module _ cenv cx`
       (mp_tac o MATCH_MP bodyInvModulePropsTheory.module_body_inv_lookup) >>
     Cases_on `cenv.ce_module` >> simp[]) >>
  `bc.ce_module = NONE` by
    (qpat_assum `module_body_inv _ bc.ce_module _ bc cx`
       (mp_tac o MATCH_MP bodyInvModulePropsTheory.module_body_inv_lookup) >>
     Cases_on `bc.ce_module` >> simp[]) >>
  `body_inv tops ctx cenv cx` by
    (drule_then (fn single => PURE_REWRITE_TAC [single])
       bodyFullPredsModsTheory.body_inv_singleton >> simp[]) >>
  `immutable_section_layout_mods [(NONE,tops)] bc` by
    (qpat_assum `contract_inv _ _ ctx bc cx`
       (ACCEPT_TAC o MATCH_MP bodyInvSplitTheory.contract_inv_immutable_section_layout)) >>
  drule_all_then (fn single => qpat_assum `expr_sim_inv_mods _ bc cx _ _`
      (assume_tac o PURE_REWRITE_RULE [single]))
    bodyFullPostsModsTheory.expr_sim_inv_mods_singleton >>
  rangeRoundEntryLib.name_frame >>
  rangeRoundEntryLib.frame_at_horizons >> suspend "scoped_frame"
QED

Resume range_cons_prefix[scoped_frame]:
  rangeRoundEntryLib.prepare_locals
    bodyFullSharedTheory.return_buf_allocas_path
    bodyFullSharedTheory.return_buf_sep_allocated_local >>
  suspend "scoped_entry"
QED

Resume range_cons_prefix[scoped_entry]:
  `body_stmts_prefix_ok cx body` by
    (qpat_x_assum `body_for_prefix_ok _ _ _ _ _`
       (mp_tac o PURE_ONCE_REWRITE_RULE [body_for_prefix_ok_def]) >>
     impl_tac >- (`0 < N /\ N <> 0` by decide_tac >>
       qexists_tac `es` >>
       qpat_assum `0 < N` (fn pos => qpat_assum `N <> 0` (fn nz =>
         simp[NoAsms, pos, nz, listTheory.GENLIST_EQ_NIL, listTheory.HD_GENLIST_COR,
              read_result_def, return_def]))) >>
     disch_then ACCEPT_TAC) >>
  `body_inv tops ctx bc cx` by
    (drule_then (fn single => PURE_REWRITE_TAC [single])
       bodyFullPredsModsTheory.body_inv_singleton >> simp[]) >>
  `bc.ce_modules = [(NONE,tops)]` by
    (qpat_assum `contract_inv _ _ ctx bc cx`
       (ACCEPT_TAC o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules)) >>
  `shadow_body_inv tops ctx shadow_ctx` by
    simp[bodyFullShadowBodyInvTheory.shadow_body_inv_split_def] >>
  `frame_ret_ok_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty` by
    (drule_all_then (fn single => PURE_REWRITE_TAC [GSYM single])
       bodyFullPostsModsTheory.frame_ret_ok_full_mods_singleton >> first_assum ACCEPT_TAC) >>
  `supported_stmts tops bindings body` by
    (qpat_assum `supported_stmts (main_module [(NONE,tops)]) bindings body` mp_tac >>
     simp[NoAsms, compileUnitTheory.main_module_def]) >>
  `!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) body ==>
     occurs_abi_decode_target target tops` by
    qpat_assum `!target. supported_stmts_expr_exists _ body ==> EXISTS _ _`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [listTheory.EXISTS_DEF]) >>
  `body_stmts_full_ok cx body` by
    (drule_then (fn single => PURE_REWRITE_TAC [GSYM single])
       bodyFullPredsModsTheory.body_stmts_full_ok_mods_singleton >> first_assum ACCEPT_TAC) >>
  suspend "body_contracts"
QED

Resume range_cons_prefix[body_contracts]:
  `ghost_sites_placed ctx Gentry t` by
    (qpat_assum `ghost_sites_placed ctx G s`
       (mp_tac o REWRITE_RULE [ptrDisciplineTheory.ghost_sites_placed_def]) >>
     simp[NoAsms, ptrDisciplineTheory.ghost_sites_placed_def,
          Abbr `Gentry`, Abbr `t`, Abbr `s_store`, Abbr `s_jnz`, Abbr `s_eq`,
          ptrDisciplineTheory.step_prov_def, ptrDisciplineTheory.set_prov_def,
          ptrDisciplineTheory.out_prov_def, venomInstTheory.mk_inst_def,
          venomStateTheory.jump_to_def, venomStateTheory.update_var_def,
          venomStateTheory.mstore_def, finite_mapTheory.FLOOKUP_DRESTRICT,
          AllCaseEqs()] >>
     metis_tac[]) >>
  `stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
       cx (InLoop exit_lbl incr_lbl) RetQ bc
       (bodyPtrDefs$stmts_accesses [(NONE,tops)] body)
       (stmts_env bc (InLoop exit_lbl incr_lbl) ret_ty body)
       (stmts_env (gas_shadow_env T bc) (InLoop exit_lbl incr_lbl) ret_ty
          (MAP gas_shadow_stmt body)) (eval_stmts cx body) ep` by
    (qpat_assum `body_stmts_full_ok cx body`
       (irule o MATCH_MP s1PrefixStmtFullApplyTheory.body_stmts_full_ok_apply) >>
     rpt conj_tac >> asm_rewrite_tac []
     >~ [`supported_stmts tops _ body`]
     >- (qexists_tac `bindings` >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`extend_local env id typ F`, `body_env'`] >>
     simp[NoAsms, body_const_cells_agree_extend_local] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `stmt_frag_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cx (InLoop exit_lbl incr_lbl) RetQ bc
     (stmts_env bc (InLoop exit_lbl incr_lbl) ret_ty body)
     (stmts_env (gas_shadow_env T bc) (InLoop exit_lbl incr_lbl) ret_ty
        (MAP gas_shadow_stmt body)) (eval_stmts cx body) ep` by
    (qpat_assum `body_stmts_prefix_ok cx body`
       (mp_tac o Q.SPECL [`DF`,`lo`,`d`,`PG`,`tops`,`bindings`,`ctx`,`shadow_ctx`,
          `func`,`shadow_func`,`bc`,`extend_local env id typ F`,`body_env'`,
          `ret_ty`,`InLoop exit_lbl incr_lbl`,`RetQ`,`ep`]
        o PURE_ONCE_REWRITE_RULE [body_stmts_prefix_ok_def]) >>
     impl_tac
     >- (simp[NoAsms, body_const_cells_agree_extend_local] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `stmt_frag_full F _ _ _ _ _ _ _ _ _ _`
    (qspecl_then [`st0`,`sb0`,`sb1`,`shadow_sb0`,`shadow_sb1`,`t`,`Gentry`,`tt`,`body_cenv`]
       mp_tac o PURE_ONCE_REWRITE_RULE [bodySimFullTheory.stmt_frag_full_def]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `bc.ce_modules = [(NONE,tops)]` (fn modules =>
    disch_then (assume_tac o PURE_REWRITE_RULE
      [modules, GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def])) >>
  qpat_x_assum `stmt_frag_prefix _ _ _ _ _ _ _ _ _`
    (qspecl_then [`st0`,`sb0`,`sb1`,`shadow_sb0`,`shadow_sb1`,`t`,`Gentry`,`tt`,`body_cenv`]
       mp_tac o PURE_ONCE_REWRITE_RULE [stmt_frag_prefix_def]) >>
  impl_tac >- (simp[NoAsms, stmt_frag_full_pre_def] >>
               rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_tac >> suspend "attach"
QED

Resume range_cons_prefix[attach]:
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 clean (ep,t,Gentry,tt)` by
    (qunabbrev_tac `clean` >> irule for_body_cleanup_prefix >>
     qpat_assum `gas_outcome_full F _ _ _ _ (eval_stmts cx body) (ep,t,Gentry,tt) _ _`
       (irule_at Any) >>
     conj_tac >- simp[NoAsms, Abbr `ep`] >> first_assum ACCEPT_TAC) >>
  `ep.storage_trace = es.storage_trace` by simp[NoAsms, Abbr `ep`] >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 clean (ep,s,G,tn)` by
    (irule gas_prefix_full_zero_prefix_guarded >>
     qpat_assum `gas_prefix_full _ _ _ clean (ep,t,Gentry,tt)` (irule_at Any) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `ep.storage_trace = es.storage_trace` SUBST1_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==>
                      gas_origin_ptr_path F _ (s,G,tn) [] (OK t,Gentry,tt) /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  `!obs. (do v <- read_result cx a; push_scope_with_var id tyv v; clean od)
           (es with gas_obs := obs) = clean (ep with gas_obs := obs)` by
    (qpat_assum `a = Value _` SUBST1_TAC >>
     simp[NoAsms, Abbr `ep`, bind_def, ignore_bind_def, read_result_def,
          return_def, push_scope_with_var_def] >> gen_tac >> AP_TERM_TAC >>
     simp[evaluation_state_component_equality]) >>
  `ep.requests = es.requests` by simp[NoAsms, Abbr `ep`] >>
  qpat_x_assum `gas_prefix_full _ _ _ clean (ep,s,G,tn)` mp_tac >>
  qpat_assum `ep.storage_trace = es.storage_trace` (fn tr =>
    qpat_assum `ep.requests = es.requests` (fn req =>
      qpat_assum `!obs. bind (read_result cx a) _ _ = _` (fn run =>
        simp[NoAsms, gas_prefix_full_def, tr, req, run])))
QED

Finalise range_cons_prefix
