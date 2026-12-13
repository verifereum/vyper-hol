(* Supported internal calls as transformers of the caller argument frame. *)
Theory targetPureWalkInternalFrame
Ancestors
  targetPureWalkCallees vyperReadOnlyEval vyperReadOnlyTargetCallFree vyperMachineFrame
  vyperCallOutcomeFrame vyperReadOnlyCalls vyperInterpreter vyperState
  vyperEvalFrame exprLowering compileVyper vyperTypeContract
  targetPureWalkTraversal list rich_list vyperTypeCallGraph
  bodyInvSplit bodyInvCodeProps bodyCallSupport vyperContext finite_map alist
  vyperTypeContractStaticMaps
Libs monadsyntax

val () = monadsyntax.enable_monad "vyper_evaluation";
val _ = Parse.hide "body";

(* Transfer the existing primitive interface to the weaker, log-free frame. *)
val machine_leaf = irule state_rel_frame_machine >>
  conj_tac >- simp[machine_frame_def];

Theorem target_walk_callee_frames[local]:
  (!vis mut nr rr fn args dflts ret body.
     MEM (FunctionDecl vis mut nr rr fn args dflts ret body) (cx_tops cx) ==>
     function_mutability_ok [(NONE,cx_tops cx)] vis mut nr dflts body) /\
  supported_program (cx_tops cx) /\
  IS_SOME (supported_function_decl (cx_tops cx) (NONE,name) Internal) /\
  get_module_code cx NONE = SOME (cx_tops cx) /\
  (!src. get_module_code cx (SOME src) = NONE) /\
  lookup_callable_function cx.in_deploy name (cx_tops cx) =
     SOME (mut,nr,args,dflts,ret,body) /\
  (mut = View \/ mut = Pure) ==>
  !f n.
    state_rel_frame machine_frame (eval_exprs (cx with stk updated_by f) (DROP n dflts)) /\
    state_rel_frame machine_frame (eval_stmts (cx with stk updated_by f) body)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`get_module_code cx`, `cx.in_deploy`, `[(NONE,cx_tops cx)]`,
    `\c. FST c = NONE ==> IS_SOME (supported_function_decl (cx_tops cx) c Internal)`]
    evaluate_read_only_calls) >>
  impl_tac
  >- (mp_tac (Q.INST [`tops` |-> `cx_tops cx`,
        `module_code` |-> `get_module_code cx`, `in_deploy` |-> `cx.in_deploy`]
        target_walk_supported_call_context) >>
      simp[CONJ_ASSOC] >>
      disch_then (fn th => first_assum (ACCEPT_TAC o MATCH_MP th))) >>
  strip_tac >>
  drule_all target_walk_read_only_syntax >> strip_tac >>
  rpt gen_tac >> conj_tac >> first_assum irule >>
  fs[EVERY_DROP, int_calls_exprs_FLAT_MAP, EVERY_FLAT, EVERY_MAP, FUN_EQ_THM,
     vyperTypeEvalProofsTheory.get_module_code_stk_irrelevant]
QED

Theorem target_walk_internal_frame_from_callee[local]:
  get_module_code cx src = SOME ts /\
  lookup_callable_function cx.in_deploy name ts = SOME (mut,nr,args,dflts,ret,body) /\
  (mut = View \/ mut = Pure) /\
  (!f n.
    state_rel_frame machine_frame (eval_exprs (cx with stk updated_by f) (DROP n dflts)) /\
    state_rel_frame machine_frame (eval_stmts (cx with stk updated_by f) body)) /\
  state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
    (eval_exprs cx actuals) ==>
  state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
    (eval_expr cx (Call ty (IntCall abstract (src,name)) actuals fallback))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `mut = View \/ mut = Pure` strip_assume_tac >> gvs[] >> (
  simp[Once evaluate_def, ignore_bind_def] >>
  match_mp_tac walk_bind >>
  conj_tac >- (machine_leaf >> simp[machine_frame_primitives]) >>
  gen_tac >>
  simp[Once lift_option_type_def, lift_option_def, bind_return] >>
  simp[Once lift_option_type_def, lift_option_def, bind_return] >>
  match_mp_tac walk_bind >>
  conj_tac >- (machine_leaf >> simp[machine_frame_primitives]) >>
  gen_tac >> suspend "after_lookup")
QED
Resume target_walk_internal_frame_from_callee[after_lookup]:
  markerLib.RESUME_TAC >> rpt strip_tac >> BETA_TAC >> (
  match_mp_tac walk_bind >> conj_tac >- (first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> match_mp_tac walk_bind >>
  conj_tac >- (machine_leaf >> simp[machine_frame_primitives]) >>
  gen_tac >> BETA_TAC >>
  match_mp_tac walk_bind >>
  conj_tac >- (machine_leaf >>
    match_mp_tac state_rel_frame_finally >>
    conj_tac >- metis_tac[machine_frame_trans] >>
    simp[machine_frame_primitives] >>
    match_mp_tac machine_frame_bind >> simp[machine_frame_primitives]) >>
  gen_tac >> BETA_TAC >> machine_leaf >>
  match_mp_tac machine_frame_bind >>
  conj_tac >- simp[machine_frame_primitives] >>
  gen_tac >> BETA_TAC >> match_mp_tac machine_frame_bind >>
  conj_tac >- simp[machine_frame_primitives] >>
  gen_tac >> BETA_TAC >> match_mp_tac machine_frame_bind >>
  conj_tac >- (Cases_on `nr` >> simp[machine_frame_primitives] >>
    Cases_on `cx.nonreentrant_slot` >> simp[machine_frame_primitives] >>
    match_mp_tac machine_frame_bind >>
    simp[machine_frame_view_lock, machine_frame_primitives]) >>
  gen_tac >> BETA_TAC >> irule state_rel_frame_bind_guarded >>
  simp[machine_frame_def, machine_frame_push_function] >>
  rpt strip_tac >> fs[push_function_def, return_def] >>
  qpat_x_assum `cx with stk updated_by _ = _` (SUBST_ALL_TAC o SYM) >>
  match_mp_tac machine_frame_bind >>
  conj_tac >- (match_mp_tac state_rel_frame_finally_unless_halt >>
    conj_tac >- metis_tac[machine_frame_trans] >>
    simp[machine_frame_primitives] >>
    match_mp_tac state_rel_frame_finally >>
    conj_tac >- metis_tac[machine_frame_trans] >>
    simp[machine_frame_pop_function] >>
    match_mp_tac state_rel_frame_try >>
    conj_tac >- metis_tac[machine_frame_trans] >>
    simp[machine_frame_handlers] >>
    match_mp_tac machine_frame_bind >> simp[machine_frame_primitives]) >>
  gen_tac >> BETA_TAC >> match_mp_tac machine_frame_bind >>
  simp[machine_frame_primitives])
QED
Finalise target_walk_internal_frame_from_callee[local]

Theorem target_walk_internal_frame:
  cenv.ce_func_mutability = build_func_mutability (cx_tops cx) /\
  (!vis mut nr rr fn args dflts ret body.
     MEM (FunctionDecl vis mut nr rr fn args dflts ret body) (cx_tops cx) ==>
     function_mutability_ok [(NONE,cx_tops cx)] vis mut nr dflts body) /\
  get_module_code cx NONE = SOME (cx_tops cx) /\
  (!src. get_module_code cx (SOME src) = NONE) ==>
  !ty name actuals fallback abstract.
    supported_program (cx_tops cx) /\
    IS_SOME (supported_function_decl (cx_tops cx) (NONE,name) Internal) /\
    ~call_can_mutate cenv (IntCall abstract (NONE,name)) /\
    state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
      (eval_exprs cx actuals) ==>
    state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
      (eval_expr cx (Call ty (IntCall abstract (NONE,name)) actuals fallback))
Proof
  rpt strip_tac >>
  Cases_on `lookup_callable_function cx.in_deploy name (cx_tops cx)`
  >- (once_rewrite_tac[evaluate_def] >>
      simp[ignore_bind_def, lift_option_type_def,
           lift_option_def, bind_def, type_check_def, assert_def,
           return_def, raise_def, state_rel_frame_def, machine_frame_def] >>
      Cases_on `MEM (NONE,name) cx.stk` >> simp[]) >>
  PairCases_on `x` >>
  rename1 `lookup_callable_function cx.in_deploy name (cx_tops cx) =
           SOME (mut,nr,args,dflts,ret,body)` >>
  drule_all target_walk_callee_mutability >>
  disch_then assume_tac >>
  drule_all target_walk_callee_frames >> strip_tac >>
  irule target_walk_internal_frame_from_callee >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem target_walk_internal_frame_nested:
  cenv.ce_func_mutability = build_func_mutability (cx_tops cx) /\
  (!vis mut nr rr fn args dflts ret body.
     MEM (FunctionDecl vis mut nr rr fn args dflts ret body) (cx_tops cx) ==>
     function_mutability_ok [(NONE,cx_tops cx)] vis mut nr dflts body) /\
  get_module_code cx NONE = SOME (cx_tops cx) /\
  (!src. get_module_code cx (SOME src) = NONE) ==>
  !ty name actuals fallback abstract.
    supported_program (cx_tops cx) /\
    IS_SOME (supported_function_decl (cx_tops cx) (NONE,name) Internal) /\
    ~call_can_mutate cenv (IntCall abstract (NONE,name)) /\
    (?mut nr args dflts ret body.
       lookup_callable_function cx.in_deploy name (cx_tops cx) =
         SOME (mut,nr,args,dflts,ret,body) /\
       (int_calls_exprs dflts <> [] \/ int_calls_stmts body <> [])) /\
    state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
      (eval_exprs cx actuals) ==>
    state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
      (eval_expr cx (Call ty (IntCall abstract (NONE,name)) actuals fallback))
Proof
  metis_tac[target_walk_internal_frame]
QED

Theorem target_walk_callee_frames_mods[local]:
  check_contract F cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  context_function_live cx (src,name) /\
  ALOOKUP mods src = SOME ts /\
  lookup_callable_function F name ts = SOME (mut,nr,args,dflts,ret,body) /\
  (mut = View \/ mut = Pure) ==>
  !f n.
    state_rel_frame machine_frame (eval_exprs (cx with stk updated_by f) (DROP n dflts)) /\
    state_rel_frame machine_frame (eval_stmts (cx with stk updated_by f) body)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!src. get_module_code cx src = ALOOKUP mods src` by simp[get_module_code_def] >>
  `(src,name) IN FDOM art.cta_fn_sigs` by
    (drule check_contract_artifact_fields >> strip_tac >>
     drule_all build_contract_type_artifact_fn_sigs_complete >> strip_tac >>
     rfs[context_function_live_def, FLOOKUP_DEF, FDOM_DRESTRICT]) >>
  mp_tac (Q.SPECL [`get_module_code cx`, `cx.in_deploy`, `mods`,
    `\c. c IN FDOM art.cta_fn_sigs`] evaluate_read_only_calls) >>
  impl_tac
  >- (qx_genl_tac [`sid`, `callee`, `tops`] >> simp[] >> strip_tac >>
      drule target_walk_checked_callee_context_mods >>
      disch_then (qspecl_then [`sid`, `callee`, `tops`, `cx.in_deploy`] mp_tac) >>
      simp[] >> strip_tac >>
      qpat_x_assum `lookup_callable_function _ callee tops = _`
        (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq])) >>
      first_assum ACCEPT_TAC) >>
  strip_tac >>
  drule target_walk_checked_callee_context_mods >>
  disch_then (qspecl_then [`src`, `name`, `ts`, `cx.in_deploy`] mp_tac) >>
  simp[] >> strip_tac >> res_tac >>
  rpt gen_tac >> conj_tac >> first_assum irule >>
  fs[EVERY_DROP, int_calls_exprs_FLAT_MAP, EVERY_FLAT, EVERY_MAP, FUN_EQ_THM,
     vyperTypeEvalProofsTheory.get_module_code_stk_irrelevant]
QED

Theorem target_walk_internal_frame_mods:
  contract_inv mods exps ctx cenv cx /\
  check_contract F cx.layouts cx.txn.target mods = SOME art /\
  source_body_call_supported cx (src,name) /\
  context_function_live cx (src,name) /\
  ~call_can_mutate cenv (IntCall abstract (src,name)) /\
  state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
    (eval_exprs cx actuals) ==>
  state_rel_frame (\s t. machine_frame (s with logs := t.logs) t)
    (eval_expr cx (Call ty (IntCall abstract (src,name)) actuals fallback))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all target_walk_callee_lookup_mods >> strip_tac >>
  `ALOOKUP cx.sources cx.txn.target = SOME mods` by fs[contract_inv_def] >>
  `!f n.
     state_rel_frame machine_frame (eval_exprs (cx with stk updated_by f) (DROP n dflts)) /\
     state_rel_frame machine_frame (eval_stmts (cx with stk updated_by f) ss)` by
    (match_mp_tac (Q.INST [`body` |-> `ss`] target_walk_callee_frames_mods) >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  irule target_walk_internal_frame_from_callee >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED
