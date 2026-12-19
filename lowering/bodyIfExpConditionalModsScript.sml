(* Linked gas outcome of a selected conditional arm. *)
Theory bodyIfExpConditionalMods
Ancestors
  bodySimFull gasOutcomeFullCompose bodyPtrIfExpConditionalSource exprSimIfExp
  gasOutcomeFullBindMods vyperEvalExprPreservesScopesDom fragGasOriginPtrExec
  bodyFullHashKeccakFixed gasContext gasExemptCertMods gasSummary
  vyperState vyperInterpreter exprSimDefs vyperStorageTrace vyperStorageFootprint
  context exprLowering exprSimMemDefs loweringPosts bodyPtrDefs fragExec
  vyperAST words ptrDiscipline allocaHistory contextRawReachable compileEnv
  venomState gasShadow gasShadowState fragGasOriginPtr gasOutcomeFullMods exprSimMemorySource
Libs
  monadsyntax

Theorem ifexp_arm_conditional_from_step_refs:
  (!gs ee tv z G tn.
    eval_expr cx e (es1 with gas_obs := gs) = (INL tv,ee) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
    MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
    (!id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
      same_memory_layout cenv (lowered_value_type cenv e) t) /\
    storage_trace_domain cx st0 ee.storage_trace /\
    eval_result_typed (env,cx,ee) tv (Type (expr_type e)) /\
    (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
      cenv.ce_var_type id = SOME root_ty ==>
      evaluate_type (get_tenv cx) root_ty = SOME entry.type) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      vv_post H ctx func cenv cx e es1 sa sm u ee tv vv z /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn z) /\
    vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv z /\
    z.vs_current_bb = sm.cs_current_bb /\
    z.vs_inst_idx = LENGTH sm.cs_current_insts /\ ~z.vs_halted /\
    alloca_history func z /\ u.vs_alloca_next <= z.vs_alloca_next /\
    (!v. tv = Value v /\ ~is_word_type (post_value_type cenv e) /\
      ~is_bytestring_type (post_value_type cenv e) ==>
        (vv_own cenv cx (post_value_type cenv e) sa sm ee tv vv z \/
         (~expr_writes_ok (\_. F) e /\
          post_value_type cenv e = expr_type e /\
          vv_detached_local cenv cx (post_value_type cenv e) ee v vv z) \/
         vv_widened_local cenv cx e (post_value_type cenv e) ee v vv z)) /\
    ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn z /\
    (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
      ptr_buf_ok cenv e op0 G z) /\
    (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok cenv e p.ptr_operand G z) /\
    (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
      ?val. read_result cx tv ee = (INL val,ee) /\
        !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) z = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
            val_in_memory rt val (w2n w) mem)) /\
    ghost_kept_at lo cenv es1 sa G1 tn1 u G tn /\
    (!v. read_result cx tv ee = (INL v,ee) ==>
      value_has_type rty v /\
      !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
        value_has_type ptv v) ==>
    ?v z' Gz tf.
      read_result cx tv ee = (INL v,ee) /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (z,G,tn) [] (OK z',Gz,tf) /\
        expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z' /\
        ghost_inv_at (DF H) lo d cenv cx ee Gz tf z') /\
      (~is_word_type t ==>
        vv_at cenv cx t sa sb ee (if expr_type e = t then tv else Value v)
          (LocatedValue t (mk_ptr op LocMemory)) z') /\
      (~is_word_type t ==> !id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
        vv_place_ptr cenv cx ee z' tv (LocatedValue t (mk_ptr op LocMemory))) /\
      (!ctv v. (if expr_type e = t then conditional_result cx
                else \r. bind (read_result cx r) (\v. return (Value v))) tv ee = (INL ctv,ee) /\
        ctv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
        (vv_own cenv cx t sa sb ee ctv (LocatedValue t (mk_ptr op LocMemory)) z' \/
         (~expr_writes_ok (\_. F) (IfExp t c a b) /\
          vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z') \/
         vv_widened_local cenv cx (IfExp t c a b) t ee v
            (LocatedValue t (mk_ptr op LocMemory)) z')) /\
      expr_store_bound cx t v op z' /\
      z'.vs_current_bb = sb.cs_current_bb /\
      z'.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func z' /\ u.vs_alloca_next <= z'.vs_alloca_next /\
      ptr_val_ok cx t v op Gz tf z' /\
      (~is_word_type t ==>
        !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op Gz z') /\
      (~is_word_type t ==>
        !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op z' = SOME w ==>
          type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z'.vs_alloca_next) /\
      ghost_kept_at lo cenv es1 sa G1 tn1 u Gz tf /\
      ctor_immutable_kept lo [] cenv cx z tn z' tf) /\
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es1 /\
  compile_expr cenv ty e sa = (vv,sm) /\
  compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa = (vv,shadow_sm) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  (!fn inst s. frag_reachable ctx func u fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  gas_admissible (bind (eval_expr cx e) (if expr_type e = t then conditional_result cx
                  else \r. bind (read_result cx r) (\v. return (Value v)))) expr_vv_res_ok es1 /\
  return_buf_frame d cenv sa u /\ alloca_history func u /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es1 u /\
    storage_well_formed_on cx es1 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es1 G1 tn1 u) /\
  ~u.vs_halted /\ u.vs_current_bb = sa.cs_current_bb /\
  u.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!gs raw ee. eval_expr cx e (es1 with gas_obs := gs) = (INL raw,ee) ==>
    eval_result_typed (env,cx,ee) raw (Type (expr_type e)) /\
    (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
      cenv.ce_var_type id = SOME root_ty ==>
      evaluate_type (get_tenv cx) root_ty = SOME entry.type)) /\
  (!gs v ee. bind (eval_expr cx e) (read_result cx) (es1 with gas_obs := gs) =
    (INL v,ee) ==>
    value_has_type rty v /\
    !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
      value_has_type ptv v) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (bind (eval_expr cx e) (if expr_type e = t then conditional_result cx
                  else \r. bind (read_result cx r) (\v. return (Value v))))
    (es1,u,G1,tn1)
    (\H res ee G tn z. ?tv v. res = INL tv /\
      read_result cx tv ee = (INL v,ee) /\
      MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
      expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z /\
      (~is_word_type t ==>
        vv_at cenv cx t sa sb ee tv (LocatedValue t (mk_ptr op LocMemory)) z) /\
      (~is_word_type t ==>
        vv_place_ptr cenv cx ee z tv (LocatedValue t (mk_ptr op LocMemory))) /\
      (!v. tv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
        (vv_own cenv cx t sa sb ee tv (LocatedValue t (mk_ptr op LocMemory)) z \/
         (~expr_writes_ok (\_. F) (IfExp t c a b) /\
          vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z) \/
         vv_widened_local cenv cx (IfExp t c a b) t ee v
            (LocatedValue t (mk_ptr op LocMemory)) z)) /\
      expr_store_bound cx t v op z /\
      z.vs_current_bb = sb.cs_current_bb /\
      z.vs_inst_idx = LENGTH sb.cs_current_insts /\ ~z.vs_halted /\
      alloca_history func z /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
      u.vs_alloca_next <= z.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn z /\
      ptr_val_ok cx t v op G tn z /\
      (~is_word_type t ==>
        !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G z) /\
      (~is_word_type t ==>
        !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op z = SOME w ==>
          type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next) /\
      EVERY (\r. IS_SOME (eval_operand r z))
        (ifexp_arm_refs cenv t (lowered_value_type cenv e) vv) /\
      ghost_kept_at lo cenv es1 sa G1 tn1 u G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx u tn1 z tn)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es1` by
    (Cases_on `expr_type e = t` >> fs[] >>
     metis_tac[ifexp_arm_raw_admissible, ifexp_read_arm_raw_admissible]) >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`vv`,`u`,`G1`,`tn1`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]])) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ armQ armR` >>
  irule gas_outcome_full_mods_bind_all >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
      goal_assum (drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >- (gen_tac >> simp[COND_RATOR, ifexp_eval_arm_frame]) >>
  qexists `\H res ee G tn z. armQ H res ee G tn z /\ ~z.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ armQ armR` (irule_at Any) >>
      conj_tac >- simp[] >>
      simp[Abbr `armR`] >> rpt strip_tac >> Cases_on `res` >> fs[expr_exit_def]) >>
  suspend "selected"
QED

Resume ifexp_arm_conditional_from_step_refs[selected]:
  qx_genl_tac [`marks`,`res`,`ee`,`G`,`tn`,`z`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  simp[Abbr `armQ`] >> BETA_TAC >> strip_tac >>
  rule_assum_tac BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `res = INL _` SUBST_ALL_TAC >>
  disj1_tac >> qexists `tv` >> simp[] >>
  `ee with gas_obs := [] = ee` by simp[evaluation_state_component_equality] >>
  `eval_expr cx e (es1 with gas_obs := gas_explicit marks u.vs_gas_readings) = (INL tv,ee)` by
    (qpat_assum `!tail. eval_expr _ _ _ = _` (qspec_then `[]` mp_tac) >>
     pure_rewrite_tac[listTheory.APPEND_NIL] >>
     qpat_assum `ee with gas_obs := [] = ee` (fn th => pure_rewrite_tac[th]) >>
     disch_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!gs raw ee. eval_expr _ _ _ = _ ==> eval_result_typed _ _ _ /\ _`
    (qspecl_then [`gas_explicit marks u.vs_gas_readings`,`tv`,`ee`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `MAP FDOM es1.scopes = MAP FDOM ee.scopes` by
    (drule eval_expr_preserves_scopes_dom >> simp[]) >>
  `!v. read_result cx tv ee = (INL v,ee) ==>
     value_has_type rty v /\
     !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
       value_has_type ptv v` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!gs v ee. bind _ _ _ = _ ==> _`
       (qspecl_then [`gas_explicit marks u.vs_gas_readings`,`v`,`ee`] mp_tac) >> simp[bind_def]) >>
  `!id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
    same_memory_layout cenv (lowered_value_type cenv e) t` by
    (rpt strip_tac >> gvs[] >> drule ifexp_raw_place_layout >> simp[]) >>
  qpat_x_assum `!H. valid_horizon _ _ H ee.storage_trace ==> (?tv. _) /\ _`
    (assume_tac o SIMP_RULE (srw_ss()) [FORALL_AND_THM, IMP_CONJ_THM]) >>
  qpat_x_assum `!gs ee tv z G tn. _`
    (qspecl_then [`gas_explicit marks u.vs_gas_readings`,`ee`,`tv`,`z`,`G`,`tn`] mp_tac) >>
  impl_tac >-
   (simp[] >>
    conj_tac
    >- (rpt strip_tac >>
        qpat_assum `!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
            cenv.ce_var_type id = SOME root_ty ==> _`
          (drule_all_then ACCEPT_TAC)) >>
    qpat_assum `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?val. _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> simp[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  strip_tac >>
  suspend "pure"
QED

Resume ifexp_arm_conditional_from_step_refs[pure]:
  qabbrev_tac `arm_action = if expr_type e = t then conditional_result cx
               else \r. bind (read_result cx r) (\v. return (Value v))` >>
  Cases_on `arm_action tv ee` >>
  rename1 `arm_action tv ee = (cr,ces)` >>
  `expr_vv_res_ok cr` by
    (qpat_x_assum `gas_admissible (bind _ _) _ _`
      (qspec_then `gas_explicit marks u.vs_gas_readings` mp_tac o
       REWRITE_RULE [gas_admissible_def]) >> simp[bind_def]) >>
  `?ctv. (!tail. arm_action tv (ee with gas_obs := tail) = (INL ctv,ee with gas_obs := tail)) /\
         read_result cx ctv ee = (INL v,ee)` by
    (Cases_on `expr_type e = t` >> gvs[Abbr `arm_action`]
     >- metis_tac[ifexp_conditional_source_success] >>
     qexists `Value v` >> drule read_result_gas_obs >>
     simp[bind_def, return_def, read_result_def]) >>
  `arm_action tv ee = (INL ctv,ee)` by
    (qpat_assum `!tail. arm_action _ _ = _` (qspec_then `[]` mp_tac) >>
     qpat_assum `ee with gas_obs := [] = ee` (fn th => pure_rewrite_tac[th]) >>
     simp[]) >>
  rename1 `expr_store_bound cx t v op zf` >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Gz`,`ee`,`INL ctv`,`zf`,`tf`] >>
  simp[] >> suspend "post"
QED

Theorem conditional_value_or_memory[local]:
  conditional_result cx raw ee = (INL tv,ee) /\
  read_result cx tv ee = (INL v,ee) ==>
  tv = Value v \/ (tv = raw /\ ?id path. tv = PlaceR (MemoryPlace id path))
Proof
  strip_tac >> drule ifexp_conditional_result_place >>
  strip_tac >> gvs[read_result_def,return_def]
QED

Resume ifexp_arm_conditional_from_step_refs[post]:
  qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp zf` by
    (qpat_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ zf` mp_tac >>
     simp[NoAsms,expr_post_def] >> strip_tac >>
     drule stmt_state_rel_allocas_below_fmp >> simp[]) >>
  `~zf.vs_halted` by
    (drule gas_origin_ptr_path_exec >> simp[exit_result_def] >> strip_tac) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx u tn1 zf tf` by
    (qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx u tn1 z tn`
       (fn prefix =>
         qpat_assum `ctor_immutable_kept lo [] cenv cx z tn zf tf`
           (ACCEPT_TAC o REWRITE_RULE [listTheory.APPEND_NIL] o
            MATCH_MP ctor_immutable_kept_append o CONJ prefix))) >>
  `EVERY (\r. IS_SOME (eval_operand r z))
     (ifexp_arm_refs cenv t (lowered_value_type cenv e) vv)` by
    (qpat_assum `vv_post (storage_trace_horizon _) _ _ _ _ e _ _ _ _ _ _ vv z`
       (assume_tac o cj 4 o REWRITE_RULE [vv_post_def]) >>
     Cases_on `vv` >>
     fs[vv_at_def, ifexp_arm_refs_def, memory_refs_def,
        vv_location_def, vv_refs_def, COND_RAND, COND_RATOR] >>
     strip_tac >> fs[]) >>
  `EVERY (\r. IS_SOME (eval_operand r zf))
     (ifexp_arm_refs cenv t (lowered_value_type cenv e) vv)` by
    (drule_all gasOriginPtrLabelsTheory.gas_origin_ptr_path_defined_operands >> simp[]) >>
  Q.SUBGOAL_THEN `ctv = Value v \/
   (expr_type e = t /\ ctv = tv /\ ?id path. ctv = PlaceR (MemoryPlace id path))` assume_tac
  >- (Cases_on `expr_type e = t` >> fs[Abbr `arm_action`, bind_def, return_def]
      >- (drule_all conditional_value_or_memory >> simp[]) >>
      Cases_on `read_result cx tv ee` >> Cases_on `q` >>
      gvs[read_result_def, return_def]) >>
  simp[] >>
  conj_tac
  >- (strip_tac >> irule ifexp_vv_at_conditional >>
      qexistsl [`if expr_type e = t then tv else Value v`,`v`] >>
      Cases_on `expr_type e = t` >> gvs[read_result_def, return_def] >> metis_tac[]) >>
  conj_tac
  >- (strip_tac >> gvs[vv_place_ptr_def,mk_ptr_def] >> metis_tac[]) >>
  conj_tac
  >- (qx_gen_tac `cv` >> strip_tac >>
      qpat_assum `!ctv v. _ ==> (vv_own _ _ _ _ _ _ ctv _ _ \/ _)`
        (qspecl_then [`ctv`,`cv`] mp_tac) >> gvs[]) >>
  strip_tac >> qx_genl_tac [`result_ty`,`addr`] >> strip_tac >>
  qpat_assum `~is_word_type t ==> !rt w. _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`result_ty`,`addr`] mp_tac) >>
  (impl_tac >- simp[]) >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Finalise ifexp_arm_conditional_from_step_refs

Theorem ifexp_arm_conditional_from_step:
  (!gs ee tv z G tn.
    eval_expr cx e (es1 with gas_obs := gs) = (INL tv,ee) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
    MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
    (!id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
      same_memory_layout cenv (lowered_value_type cenv e) t) /\
    storage_trace_domain cx st0 ee.storage_trace /\
    eval_result_typed (env,cx,ee) tv (Type (expr_type e)) /\
    (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
      cenv.ce_var_type id = SOME root_ty ==>
      evaluate_type (get_tenv cx) root_ty = SOME entry.type) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      vv_post H ctx func cenv cx e es1 sa sm u ee tv vv z /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn z) /\
    vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv z /\
    z.vs_current_bb = sm.cs_current_bb /\
    z.vs_inst_idx = LENGTH sm.cs_current_insts /\ ~z.vs_halted /\
    alloca_history func z /\ u.vs_alloca_next <= z.vs_alloca_next /\
    (!v. tv = Value v /\ ~is_word_type (post_value_type cenv e) /\
      ~is_bytestring_type (post_value_type cenv e) ==>
        (vv_own cenv cx (post_value_type cenv e) sa sm ee tv vv z \/
         (~expr_writes_ok (\_. F) e /\
          post_value_type cenv e = expr_type e /\
          vv_detached_local cenv cx (post_value_type cenv e) ee v vv z) \/
         vv_widened_local cenv cx e (post_value_type cenv e) ee v vv z)) /\
    ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn z /\
    (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
      ptr_buf_ok cenv e op0 G z) /\
    (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok cenv e p.ptr_operand G z) /\
    (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
      ?val. read_result cx tv ee = (INL val,ee) /\
        !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) z = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
            val_in_memory rt val (w2n w) mem)) /\
    ghost_kept_at lo cenv es1 sa G1 tn1 u G tn /\
    (!v. read_result cx tv ee = (INL v,ee) ==>
      value_has_type rty v /\
      !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
        value_has_type ptv v) ==>
    ?v z' Gz tf.
      read_result cx tv ee = (INL v,ee) /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (z,G,tn) [] (OK z',Gz,tf) /\
        expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z' /\
        ghost_inv_at (DF H) lo d cenv cx ee Gz tf z') /\
      (~is_word_type t ==>
        vv_at cenv cx t sa sb ee (if expr_type e = t then tv else Value v)
          (LocatedValue t (mk_ptr op LocMemory)) z') /\
      (~is_word_type t ==> !id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
        vv_place_ptr cenv cx ee z' tv (LocatedValue t (mk_ptr op LocMemory))) /\
      (!ctv v. (if expr_type e = t then conditional_result cx
                else \r. bind (read_result cx r) (\v. return (Value v))) tv ee = (INL ctv,ee) /\
        ctv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
        (vv_own cenv cx t sa sb ee ctv (LocatedValue t (mk_ptr op LocMemory)) z' \/
         (~expr_writes_ok (\_. F) (IfExp t c a b) /\
          vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z') \/
         vv_widened_local cenv cx (IfExp t c a b) t ee v
            (LocatedValue t (mk_ptr op LocMemory)) z')) /\
      expr_store_bound cx t v op z' /\
      z'.vs_current_bb = sb.cs_current_bb /\
      z'.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func z' /\ u.vs_alloca_next <= z'.vs_alloca_next /\
      ptr_val_ok cx t v op Gz tf z' /\
      (~is_word_type t ==>
        !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op Gz z') /\
      (~is_word_type t ==>
        !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op z' = SOME w ==>
          type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z'.vs_alloca_next) /\
      ghost_kept_at lo cenv es1 sa G1 tn1 u Gz tf /\
      ctor_immutable_kept lo [] cenv cx z tn z' tf) /\
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es1 /\
  compile_expr cenv ty e sa = (vv,sm) /\
  compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa = (vv,shadow_sm) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  (!fn inst s. frag_reachable ctx func u fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  gas_admissible (bind (eval_expr cx e) (if expr_type e = t then conditional_result cx
                  else \r. bind (read_result cx r) (\v. return (Value v)))) expr_vv_res_ok es1 /\
  return_buf_frame d cenv sa u /\ alloca_history func u /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es1 u /\
    storage_well_formed_on cx es1 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es1 G1 tn1 u) /\
  ~u.vs_halted /\ u.vs_current_bb = sa.cs_current_bb /\
  u.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!gs raw ee. eval_expr cx e (es1 with gas_obs := gs) = (INL raw,ee) ==>
    eval_result_typed (env,cx,ee) raw (Type (expr_type e)) /\
    (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
      cenv.ce_var_type id = SOME root_ty ==>
      evaluate_type (get_tenv cx) root_ty = SOME entry.type)) /\
  (!gs v ee. bind (eval_expr cx e) (read_result cx) (es1 with gas_obs := gs) =
    (INL v,ee) ==>
    value_has_type rty v /\
    !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
      value_has_type ptv v) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (bind (eval_expr cx e) (if expr_type e = t then conditional_result cx
                  else \r. bind (read_result cx r) (\v. return (Value v))))
    (es1,u,G1,tn1)
    (\H res ee G tn z. ?tv v. res = INL tv /\
      read_result cx tv ee = (INL v,ee) /\
      MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
      expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z /\
      (~is_word_type t ==>
        vv_at cenv cx t sa sb ee tv (LocatedValue t (mk_ptr op LocMemory)) z) /\
      (~is_word_type t ==>
        vv_place_ptr cenv cx ee z tv (LocatedValue t (mk_ptr op LocMemory))) /\
      (!v. tv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
        (vv_own cenv cx t sa sb ee tv (LocatedValue t (mk_ptr op LocMemory)) z \/
         (~expr_writes_ok (\_. F) (IfExp t c a b) /\
          vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z) \/
         vv_widened_local cenv cx (IfExp t c a b) t ee v
            (LocatedValue t (mk_ptr op LocMemory)) z)) /\
      expr_store_bound cx t v op z /\
      z.vs_current_bb = sb.cs_current_bb /\
      z.vs_inst_idx = LENGTH sb.cs_current_insts /\ ~z.vs_halted /\
      alloca_history func z /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
      u.vs_alloca_next <= z.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn z /\
      ptr_val_ok cx t v op G tn z /\
      (~is_word_type t ==>
        !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G z) /\
      (~is_word_type t ==>
        !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op z = SOME w ==>
          type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next) /\
      ghost_kept_at lo cenv es1 sa G1 tn1 u G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx u tn1 z tn)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  disch_then (fn th => mp_tac (MATCH_MP ifexp_arm_conditional_from_step_refs th)) >>
  disch_then (mp_then Any irule gas_outcome_full_mods_post_mono) >>
  simp[] >> metis_tac[]
QED
