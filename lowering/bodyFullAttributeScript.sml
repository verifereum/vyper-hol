(* The attribute read over the finite-horizon joint judgments: the base's
   value judgment, then one ADD of the field offset, with the source GAS
   marks, memory posts and pointer ghosts on one witness at (DF H, lo).
   The value judgment comes from the vv one by bodyFullOfVV.
 *
 * TOP-LEVEL:
 *   attribute_vv_sim_full -- the vv judgment of e.fld from that of e
 *   attribute_expr_full_ok -- body_expr_full_ok of e.fld from that of e
 *)
Theory bodyFullAttribute
Ancestors
  bodyFullAttributeAdd bodyFullAttributeFields bodyPtrAttributeSelection
  bodyAttributeMemory gasOutcomeFullCompose exprSimHyps exprLoweringProps
  bodyFullOfVV bodyFullPreds bodyFullSimProjection bodySimFull
  exprSimAttribute exprSimHypsDefs gasShadow
  gasShadowState gasShadowCompile gasExemptCert vyperStorageTrace vyperStorageFootprint
  emitHelperProps fragExec exprSimUnwrap
  loweringPosts compileEnv valueEncoding vyperTyping
  vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyAttributePreMods bodyAttributeValueTyping
  bodySimFullMainWidenedFacts bodyInvSplit bodyFullPostsMods
  bodyFullAssignAttrStorageSource gasOutcomeFullBindMods gasExemptCertMods
  bodyAttributeCountedSelection bodyAttributePlacePtrMods exprSimAttributeFields
  bodyPtrAttributeSource bodyPtrAttributeFields bodyPtrAttributeCase
  exprSimAttributeProps allocaHistory stateRelProj exprSimAbiDecodeCompose
  exprSimPopNestedLocalMemory exprSimVVFrame vyperPlaceWriteSoundness
  bodyFullSubscriptArrayCodeOps

val _ = Parse.hide "body";

Theorem attribute_vv_sim_full:
  !DF lo d ctx shadow_ctx PG func shadow_func cenv cx env ty ann obj fld es.
    expr_body_pre_mods mods cenv cx env (Attribute ann obj fld) es /\
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty obj es ==>
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Attribute ann obj fld) es
Proof
  rpt gen_tac >> strip_tac >> drule_then assume_tac attribute_pre_child_mods >>
  simp[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule compile_expr_attribute >> strip_tac >> gvs[] >>
  rename1 `compile_expr cenv ty obj sa = (bvv,sm)` >>
  drule attr_extends >> strip_tac >>
  drule compile_expr_extends >> strip_tac >>
  drule_all fn_has_code_split >> strip_tac >>
  `gas_shadow_compiles (compile_expr cenv ty obj)
     (compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr obj))` by
    irule (cj 1 gas_shadow_compile_expr_env |> SPEC_ALL |>
           Q.INST [`shadow` |-> `T`] |> REWRITE_RULE [COND_CLAUSES]) >>
  `?shadow_sm. compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr obj) shadow_sa =
      (bvv,shadow_sm) /\ gas_shadow_state sm shadow_sm` by
    (qpat_x_assum `gas_shadow_compiles _ _`
       (qspecl_then [`sa`, `shadow_sa`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr obj) shadow_sa` >>
     simp[]) >>
  `cs_extends shadow_sa shadow_sm /\ cs_extends shadow_sm shadow_sb` by
    (drule compile_expr_extends >> strip_tac >>
     qpat_x_assum `compile_expr _ _ (gas_shadow_expr (Attribute _ _ _)) _ = _`
       mp_tac >> simp[gas_shadow_expr_def] >>
     disch_then (strip_assume_tac o MATCH_MP compile_expr_attribute) >>
     gvs[] >> drule attr_extends >> simp[]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func` by
    (drule_all fn_has_code_split >> simp[]) >>
  `gas_admissible (eval_expr cx obj) expr_vv_res_ok es` by
    (irule assign_attr_rhs_admissible_mods >> goal_assum (drule_at Any)) >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ obj _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `shadow_sm`,
                          `bvv`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ baseQ baseR` >>
  `eval_expr cx (Attribute ann obj fld) =
   bind (eval_expr cx obj) (\r. select_result cx (expr_type obj) r (AttrSubscript fld))` by
    simp[FUN_EQ_THM, eval_expr_attribute] >>
  asm_rewrite_tac[] >>
  irule gas_outcome_full_mods_bind_all >>
  `!res : eval_result + exception. !r.
     (?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r) <=> expr_exit res r` by
    (Cases >> simp[exprSimDefsTheory.expr_exit_def]) >>
  simp[] >>
  rpt conj_tac
  >~ [`storage_trace_frame (select_result _ _ _ _)`]
  >- simp[storage_trace_frame_select]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[evaluate_storage_trace_frame] >>
  qexists_tac `\H res ee G tn t. baseQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "selected" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  simp[Abbr `baseR`] >>
  rpt gen_tac >> Cases_on `res` >> simp[exprSimDefsTheory.expr_exit_def]
QED

Resume attribute_vv_sim_full[selected]:
  qx_genl_tac [`marks`, `res`, `mid`, `G1`, `tn1`, `s`] >>
  strip_tac >> fs[] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    gvs[storage_trace_domain_def] >>
  `baseQ (storage_trace_horizon mid.storage_trace) res mid G1 tn1 s` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> baseQ H _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     simp[]) >>
  qpat_x_assum `baseQ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `baseQ`, NoAsms] >>
  disch_then strip_assume_tac >> gvs[] >>
  `vv_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx obj es sa sm s0 mid tv bvv s` by metis_tac[] >>
  `~s.vs_halted /\ mid.gas_obs = []` by metis_tac[] >>
  `eval_expr cx obj (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL tv,mid)` by
    (qpat_x_assum `!tail. eval_expr _ _ _ = _` (qspec_then `[]` mp_tac) >> simp[] >>
     `mid with gas_obs := [] = mid` by
       (qpat_x_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >> simp[]) >>
  drule_all_then strip_assume_tac attribute_counted_selection >>
  `op_taint tn1 (vv_operand bvv) = {}` by
    (Cases_on `bvv` >> gvs[bodyPtrDefsTheory.ptr_vv_ok_def,
       bodyPtrDefsTheory.ptr_val_ok_def, contextTheory.vv_operand_def]) >>
  qabbrev_tac `out = STRING #"%" (toString sm.cs_next_var)` >>
  qabbrev_tac `i = mk_inst sm.cs_next_id ADD
    [vv_operand bvv; Lit (n2w (attr_offset cenv (expr_type obj) (vv_loc bvv) fld))] [out]` >>
  qabbrev_tac `u = update_var out (w + n2w (attr_offset cenv (expr_type obj) (vv_loc bvv) fld)) s` >>
  qabbrev_tac `t = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `G2 = step_prov PG G1 i u` >>
  qabbrev_tac `tn2 = step_taint i s u tn1` >>
  rule_assum_tac (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all attribute_add_full_frame >> strip_tac >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`G2`, `mid`, `INL tv'`, `t`, `tn2`] >>
  simp[NoAsms] >>
  conj_tac
  >- simp[bodyPtrAttributeObservationTheory.select_attr_gas_update] >>
  qx_gen_tac `H` >> strip_tac >>
  `vv_post H ctx func cenv cx obj es sa sm s0 mid tv bvv s /\
   ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 s` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ _ /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  pop_assum SUBST1_TAC >>
  conj_tac
  >- (first_assum irule >> fs[bodyPtrDefsTheory.ghost_inv_at_def]) >>
  suspend "endpoint_posts"
QED

Resume attribute_vv_sim_full[endpoint_posts]:
  qpat_x_assum `vv_post (storage_trace_horizon mid.storage_trace) _ _ _ _ obj _ _ sm _ _ _ bvv s`
    kall_tac >>
  `t = update_var (STRING #"%" (toString sm.cs_next_var))
      (w + n2w (attr_offset cenv (expr_type obj) (vv_loc bvv) fld)) s
      with vs_inst_idx := SUC s.vs_inst_idx` by simp[] >>
  drule_all (Q.INST [`H` |-> `H`]
    bodyPtrAttributeCaseTheory.attribute_add_vv_post) >>
  disch_then (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >> strip_tac >>
  `eval_operand p t = SOME (w + n2w (attr_offset cenv (expr_type obj) (vv_loc bvv) fld))` by
    simp[venomStateTheory.eval_operand_def, venomStateTheory.update_var_def,
         venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  `!v. read_result cx tv mid = (INL v,mid) ==> value_has_type (StructTV fs) v` by
    simp[vyperTypingTheory.value_has_type_def] >>
  `vv_place_ptr cenv cx mid t tv' (LocatedValue ann (mk_ptr p (vv_loc bvv)))` by
    suspend "place_ptr" >>
  `vv_post H ctx func cenv cx (Attribute ann obj fld) es sa sb s0 mid tv'
         (LocatedValue ann (mk_ptr p (vv_loc bvv))) t` by
    suspend "selected_post" >>
  `?pv. select_result cx (expr_type obj) tv (AttrSubscript fld) mid = (INL pv,mid) /\
    ptr_vv_ok cx ann pv (LocatedValue ann (mk_ptr p (vv_loc bvv))) mid G2 tn2 t /\
    (vv_loc bvv = LocMemory ==> ptr_buf_ok cenv (Attribute ann obj fld) p G2 t)` by
    suspend "pointer_posts" >>
  `pv = tv'` by gvs[vyperASTTheory.type_11] >>
  qpat_x_assum `pv = tv'` SUBST_ALL_TAC >>
  conj_tac
  >- (irule exprSimVVFrameTheory.vv_post_mk_ptr_refs >> conj_tac
      >- (qpat_assum `vv_post H _ _ _ _ obj _ _ sb _ _ _ bvv t` mp_tac >>
          rpt (pop_assum kall_tac) >> Cases_on `bvv` >>
          simp[vv_post_def, vv_at_def, exprSimAttributePropsTheory.vv_loc_def,
               contextTheory.vv_location_def, contextTheory.vv_refs_def] >>
          metis_tac[]) >>
      first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "store_bound" >>
  conj_tac >- suspend "current_bb" >>
  conj_tac >- suspend "inst_idx" >>
  conj_tac >- suspend "alloca_history" >>
  conj_tac >- (strip_tac >>
               fs[ptrDisciplineTheory.allocas_below_fmp_def,
                  venomStateTheory.update_var_def] >>
               first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `G2 = step_prov _ _ _ _` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `i = mk_inst _ _ _ _` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `u = update_var _ _ _` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `out = STRING _ _` (fn eq => rewrite_tac[eq]) >>
     asm_rewrite_tac[] >> irule ghost_sites_placed_scalar_binop >> simp[]) >>
  conj_tac >- simp[venomStateTheory.update_var_def] >>
  conj_tac >- suspend "ghost_inv" >>
  conj_tac >- suspend "selected_ptr" >>
  conj_tac >- suspend "owned_value" >>
  conj_tac >- suspend "code_field" >>
  conj_tac >- suspend "ptr_buf" >>
  suspend "ghost_kept"
QED

Resume attribute_vv_sim_full[place_ptr]:
  `vv_place_ptr cenv cx mid t tv bvv` by fs[vv_post_def] >>
  `!tag op. bvv = StackValue tag op ==> !pl. tv <> PlaceR pl` by
    (rpt strip_tac >> gvs[] >>
     qpat_x_assum `vv_post H _ _ _ _ obj _ _ sb _ _ _ _ t` mp_tac >>
     simp[vv_post_def, vv_at_def, compileEnvTheory.is_word_type_def]) >>
  `eval_operand p t = SOME (w + n2w (attr_offset cenv (StructT sid) (vv_loc bvv) fld))` by simp[] >>
  irule attribute_field_place_ptr_from_mods >>
  qexistsl_tac [`mid`,`env`,`fld`,`fs`,`ftv`,`mods`,`tv`,`sid`,`mid`,`w`] >>
  simp[NoAsms] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume attribute_vv_sim_full[selected_post]:
  `post_value_type cenv obj = expr_type obj` by simp[] >>
  `eval_operand p t = SOME (w + n2w (attr_offset cenv (StructT sid) (vv_loc bvv) fld))` by simp[] >>
  `!vl. read_result cx tv mid = (INL (StructV vl),mid) ==>
     ?v. ALOOKUP vl fld = SOME v /\ read_result cx tv' mid = (INL v,mid)` by simp[] >>
  drule_then assume_tac exprSimPropsTheory.select_result_memory_place >>
  `vv_loc bvv = LocCode /\
    ~immutable_holds (cenv with ce_is_ctor := F) cx (StructT sid) tv w mid t ==>
    (!vl v. read_result cx tv mid = (INL (StructV vl),mid) /\
      ALOOKUP vl fld = SOME v ==> tv' = Value v) /\
    w2n w + attr_offset cenv (StructT sid) LocCode fld < dimword (:256)` by
    (strip_tac >> drule_all_then strip_assume_tac attribute_code_selection_guard >>
     simp[] >> rpt strip_tac >> gvs[]) >>
  drule_all attr_vv_post >> simp[]
QED

Resume attribute_vv_sim_full[current_bb]:
  drule emitted_insts_emit_op >> strip_tac >>
  gvs[emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
      compileEnvTheory.fresh_var_def, compileEnvTheory.fresh_id_def,
      compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
      compileEnvTheory.emit_def, venomStateTheory.update_var_def]
QED

Resume attribute_vv_sim_full[inst_idx]:
  drule emitted_insts_emit_op >> strip_tac >>
  gvs[emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
      compileEnvTheory.fresh_var_def, compileEnvTheory.fresh_id_def,
      compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
      compileEnvTheory.emit_def]
QED

Resume attribute_vv_sim_full[store_bound]:
  `t.vs_alloca_next = s.vs_alloca_next` by simp[venomStateTheory.update_var_def] >>
  `vv_store_bound cx (StructT sid) (lowered_value_type cenv obj) mid tv bvv s` by
    (qpat_assum `post_value_type cenv obj = StructT sid` (fn eq =>
       qpat_assum `vv_store_bound _ (post_value_type _ _) _ _ tv bvv s`
         (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  `eval_operand p t = SOME (w + n2w (attr_offset cenv (StructT sid) (vv_loc bvv) fld))` by simp[] >>
  drule_all attr_field_store_bound >>
  simp[expr_type_def, exprLoweringTheory.lowered_value_type_def,
       exprSimMemDefsTheory.vv_store_bound_def, contextTheory.mk_ptr_def]
QED

Resume attribute_vv_sim_full[ghost_inv]:
  qpat_x_assum `out = STRING _ _` SUBST_ALL_TAC >>
  drule_all attribute_fresh_full_ghost_update >> strip_tac >>
  gvs[]
QED

Resume attribute_vv_sim_full[ghost_kept]:
  conj_tac
  >- (qpat_x_assum `out = STRING _ _` SUBST_ALL_TAC >>
      drule_all attribute_fresh_full_ghost_update >> strip_tac >>
      qpat_x_assum `!w s'' n. _` (qspecl_then [`w`, `s`, `0`] mp_tac) >>
      simp[]) >>
  `t.vs_memory = s.vs_memory` by simp[venomStateTheory.update_var_def] >>
  `expr_accesses cenv.ce_modules (Attribute ann obj fld) =
   expr_accesses cenv.ce_modules obj` by
    simp[vyperSubscriptOverlapTheory.expr_accesses_def,
         vyperSubscriptOverlapTheory.accesses_expr_def,
         vyperSubscriptOverlapTheory.reached_functions_def,
         vyperTypeCallGraphTheory.int_calls_expr_def] >>
  qpat_assum `t.vs_memory = _` (fn mem =>
    qpat_assum `tn2.t_mem = _` (fn taint =>
      pop_assum (fn accesses => REWRITE_TAC[bodyPtrDefsTheory.ctor_immutable_kept_def, mem, taint, accesses]))) >>
  qpat_assum `ctor_immutable_kept _ _ _ _ s0 tn0 s tn1`
    (ACCEPT_TAC o REWRITE_RULE [bodyPtrDefsTheory.ctor_immutable_kept_def])
QED

Resume attribute_vv_sim_full[owned_value]:
  qx_gen_tac `child` >> strip_tac >>
  `?sv. tv = Value sv` by
    (Cases_on `tv` >> simp[] >>
     qpat_x_assum `select_result _ _ _ _ _ = (INL tv',_)`
       (mp_tac o MATCH_MP vyperPlaceResultTypingTheory.extend_place_result_shape o
        REWRITE_RULE [select_result_def]) >> simp[]) >>
  qpat_assum `!v. tv = Value v /\ _ ==> _` (qspec_then `sv` mp_tac) >>
  (impl_tac >- simp[compileEnvTheory.is_word_type_def, compileEnvTheory.is_bytestring_type_def]) >>
  disch_then (CONJUNCTS_THEN assume_tac) >>
  `vv_loc bvv <> LocMemory ==> cenv.ce_is_ctor /\ vv_loc bvv = LocCode` by
    (qpat_assum `!ty ptr. bvv = LocatedValue ty ptr ==> _` mp_tac >>
     Cases_on `bvv` >>
     simp[NoAsms, exprSimAttributePropsTheory.vv_loc_def, contextTheory.vv_location_def] >>
     rpt strip_tac >> asm_rewrite_tac []) >>
  reverse (Cases_on `vv_loc bvv = LocMemory`)
  >- (qpat_assum `vv_loc bvv <> LocMemory ==> _` (drule_then strip_assume_tac) >>
      simp[vv_own_def, contextTheory.mk_ptr_def]) >>
  `!x. not_fresh_at sa x ==> x <> out` by
    (rpt strip_tac >> gvs[loweringStateRelDefsTheory.not_fresh_at_def] >>
     first_x_assum (qspec_then `sm.cs_next_var` mp_tac) >> simp[]) >>
  `!n lb sz. local_region cenv mid.scopes t n lb sz ==>
             local_region cenv mid.scopes s n lb sz` by
    (rpt strip_tac >>
     qpat_x_assum `local_region _ _ t _ _ _` mp_tac >>
     simp[loweringStateRelDefsTheory.local_region_def,
          venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
          finite_mapTheory.FLOOKUP_UPDATE] >>
     rpt strip_tac >>
     qmatch_asmsub_rename_tac `PtrVar (Var local_ptr) sz` >>
     `not_fresh_at sa local_ptr` by
       (fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >> metis_tac[]) >>
     gvs[] >> metis_tac[]) >>
  `w2n (w + n2w (struct_field_offset
       (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld)) =
     w2n w + struct_field_offset
       (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld` by
    (drule_all bodyPtrAttributeSourceTheory.attribute_memory_field_address >> simp[]) >>
  reverse (Cases_on `vv_own cenv cx (StructT sid) sa sm mid tv bvv s`)
  >- (`tv = Value (StructV vals) /\ child = fv` by
        gvs[read_result_def, vyperStateTheory.return_def] >>
      Cases_on `vv_widened_local cenv cx obj (StructT sid) mid (StructV vals) bvv s`
      >- (`?base_ann memory_ptr. bvv = LocatedValue base_ann memory_ptr` by
            fs[vv_widened_local_def] >>
          `vv_widened_local cenv cx obj (StructT sid) mid (StructV vals)
            (LocatedValue (StructT sid) (mk_ptr (vv_operand bvv) LocMemory)) t` by
            (irule vv_widened_local_frame >>
             qpat_assum `bvv = LocatedValue base_ann memory_ptr` SUBST_ALL_TAC >>
             qpat_assum `vv_widened_local _ _ _ _ _ _ _ s` (irule_at Any) >>
             `locals_kept cenv mid mid s t` by
               simp[exprSimPropsTheory.locals_kept_mem, venomStateTheory.update_var_def] >>
             simp[contextTheory.mk_ptr_def, contextTheory.vv_operand_def] >>
             conj_tac
             >- (rpt strip_tac >> irule exprSimPropsTheory.local_region_frame_fwd >>
                 qexistsl_tac [`s`, `sa`, `mid.scopes`] >>
                 simp[venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
                      finite_mapTheory.FLOOKUP_UPDATE] >> rpt strip_tac >>
                 `x <> out` by metis_tac[] >>
                 qpat_assum `out = STRING _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
                 simp[Once EQ_SYM_EQ]) >>
             gvs[contextTheory.vv_operand_def]) >>
          `vv_widened_local cenv cx (Attribute ann obj fld) ann mid child
            (LocatedValue ann (mk_ptr p LocMemory with ptr_refs := vv_refs bvv)) t` by
            (irule vv_widened_local_project >>
             qpat_assum `vv_widened_local _ _ _ _ _ _ _ t` (irule_at Any) >>
             qabbrev_tac `offset = struct_field_offset
               (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld` >>
             qexistsl_tac [`w`, `AttrSubscript fld`, `StructTV fs`, `offset`,
               `w + n2w offset`, `ftv`] >>
             simp[exprSimAttributePropsTheory.attr_offset_def, contextTheory.mk_ptr_def,
                  vyperStateTheory.evaluate_subscripts_def, mem_step_offset_def,
                  Abbr `offset`] >>
             rpt conj_tac >| [
               qpat_assum `evaluate_type _ (StructT sid) = SOME (StructTV fs)`
                 (ACCEPT_TAC o MATCH_MP vyperTypeValuesTheory.evaluate_type_well_formed_type_value),
               qpat_assum `eval_operand (vv_operand bvv) t = SOME w` mp_tac >>
               qpat_assum `t = u with vs_inst_idx := _` (fn step =>
               qpat_assum `u = update_var _ _ _` (fn update =>
               qpat_assum `out = STRING _ _` (fn out =>
               qpat_assum `vv_loc bvv = LocMemory` (fn loc =>
               qpat_assum `expr_type obj = StructT sid` (fn ty =>
               qpat_assum `bvv = LocatedValue base_ann memory_ptr` (fn base =>
                 simp[NoAsms, step, update, out, loc, ty, base,
                      exprSimAttributePropsTheory.attr_offset_def])))))),
               irule exprSimAttributeFieldsTheory.mem_field_offset_layout >> simp[]
             ]) >>
          qpat_assum `vv_loc bvv = LocMemory` (fn loc =>
            simp[NoAsms, loc, vyperASTTheory.expr_type_def, contextTheory.mk_ptr_def]) >>
          disj2_tac >> disj2_tac >>
          qpat_assum `vv_widened_local _ _ (Attribute ann obj fld) _ _ _ _ _` mp_tac >>
          simp[NoAsms, contextTheory.mk_ptr_def]) >>
      `~expr_writes_ok (\_. F) obj /\
       vv_detached_local cenv cx (StructT sid) mid (StructV vals) bvv s` by
        (qpat_assum `vv_own _ _ _ _ _ _ _ _ s \/ _` mp_tac >> gvs[]) >>
      `?base_ann memory_ptr. bvv = LocatedValue base_ann memory_ptr` by
        fs[vv_detached_local_def] >>
      `vv_detached_local cenv cx (StructT sid) mid (StructV vals)
        (LocatedValue (StructT sid) (mk_ptr (vv_operand bvv) LocMemory)) t` by
        (irule vv_detached_local_frame >>
         qpat_assum `bvv = LocatedValue base_ann memory_ptr` SUBST_ALL_TAC >>
         qpat_assum `vv_detached_local _ _ _ _ _ _ _` (irule_at Any) >>
         `locals_kept cenv mid mid s t` by
           simp[exprSimPropsTheory.locals_kept_mem, venomStateTheory.update_var_def] >>
         simp[contextTheory.mk_ptr_def, contextTheory.vv_operand_def] >>
         conj_tac
         >- (rpt strip_tac >> irule exprSimPropsTheory.local_region_frame_fwd >>
             qexistsl_tac [`s`, `sa`, `mid.scopes`] >>
             simp[venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
                  finite_mapTheory.FLOOKUP_UPDATE] >> rpt strip_tac >>
             `x <> out` by metis_tac[] >>
             qpat_assum `out = STRING _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
             simp[Once EQ_SYM_EQ]) >>
         gvs[contextTheory.vv_operand_def]) >>
      `vv_detached_local cenv cx ann mid child
         (LocatedValue ann (mk_ptr p LocMemory with ptr_refs := vv_refs bvv)) t` by
        (irule vv_detached_local_project >>
         qpat_assum `vv_detached_local _ _ _ _ _ (LocatedValue (StructT sid) _) t` (irule_at Any) >>
         qabbrev_tac `offset = struct_field_offset
           (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld` >>
         qexistsl_tac [`w`, `AttrSubscript fld`, `StructTV fs`, `offset`,
           `w + n2w offset`, `ftv`] >>
         simp[exprSimAttributePropsTheory.attr_offset_def,
              vyperStateTheory.evaluate_subscripts_def,
              mutable_place_path_def, mem_step_offset_def, Abbr `offset`] >>
         metis_tac[exprSimAttributeFieldsTheory.mem_field_offset_layout,
                   vyperTypeValuesTheory.evaluate_type_well_formed_type_value]) >>
      simp[vyperASTTheory.expr_type_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
      gvs[contextTheory.mk_ptr_def]) >>
  `vv_own cenv cx (StructT sid) sa sb mid tv bvv t` by
    (irule exprSimVVFrameTheory.vv_own_vars_frame >>
     qexistsl_tac [`s`, `sm`] >>
     simp[venomStateTheory.update_var_def] >>
     drule emitted_insts_emit_op >> simp[]) >>
  `vv_own cenv cx (StructT sid) sa sb mid tv
     (LocatedValue (StructT sid) (mk_ptr (vv_operand bvv) LocMemory)) t` by
    (qpat_x_assum `vv_own _ _ _ sa sb _ _ _ t` mp_tac >>
     qpat_x_assum `vv_loc bvv = LocMemory` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `bvv` >>
     simp[vv_own_def, expr_val_own_def, contextTheory.mk_ptr_def,
         contextTheory.vv_operand_def, exprSimAttributePropsTheory.vv_loc_def,
         contextTheory.vv_location_def, compileEnvTheory.is_word_type_def] >>
     metis_tac[]) >>
  `struct_field_offset
       (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld +
     val_footprint ftv fv <= val_footprint (StructTV fs) (StructV vals)` by
    (`val_footprint ftv fv <= type_memory_size ftv` by
       simp[exprSimPropsTheory.val_footprint_le] >>
     drule_all exprSimFieldLayoutTheory.struct_field_offset_le >>
     strip_tac >>
     CONV_TAC (RAND_CONV (SIMP_CONV (srw_ss())
       [val_footprint_def, valueEncodingTheory.type_memory_size_def])) >>
     decide_tac) >>
  qpat_assum `vv_loc bvv = LocMemory`
    (fn th => rewrite_tac[th, vyperASTTheory.expr_type_def]) >>
  reverse conj_tac >- simp[contextTheory.mk_ptr_def] >>
  disj1_tac >>
  `!refs. vv_own cenv cx ann sa sb mid (Value child)
            (LocatedValue ann ((mk_ptr p LocMemory) with ptr_refs := refs)) t <=>
          vv_own cenv cx ann sa sb mid (Value child)
            (LocatedValue ann (mk_ptr p LocMemory)) t` by
    simp[vv_own_def, contextTheory.mk_ptr_def] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  irule exprSimVVFrameTheory.vv_own_memory_slice >>
  qexistsl_tac [`StructT sid`, `ftv`, `fv`,
                `w + n2w (attr_offset cenv (StructT sid) (vv_loc bvv) fld)`,
                `struct_field_offset
                  (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld`,
                `vv_operand bvv`, `tv`, `StructTV fs`, `StructT sid`,
                `StructV vals`, `w`] >>
  simp[exprSimAttributePropsTheory.attr_offset_def, contextTheory.mk_ptr_def] >>
  qpat_assum `tv' = Value child` (fn eq =>
    qpat_assum `read_result cx tv' mid = (INL fv,mid)`
      (ACCEPT_TAC o REWRITE_RULE [eq]))
QED

Resume attribute_vv_sim_full[code_field]:
  `t.vs_memory = s.vs_memory` by simp[venomStateTheory.update_var_def] >>
  strip_tac >>
  `vv_loc bvv = LocCode /\ vv_location bvv = SOME LocCode` by
    (Cases_on `bvv` >> fs[vv_loc_def, contextTheory.vv_location_def, contextTheory.mk_ptr_def]) >>
  qpat_assum `vv_post H ctx func cenv cx obj es sa sm s0 mid tv bvv s`
    (mp_then (Pos (el 3)) assume_tac attribute_code_field_full) >>
  `?val. read_result cx tv' mid = (INL val,mid) /\
      !rt a. evaluate_type (get_tenv cx) ann = SOME rt /\
        eval_operand (vv_operand (LocatedValue ann (mk_ptr p (vv_loc bvv)))) t = SOME a ==>
        w2n a + type_memory_size rt <= lo /\
        (!mem. mem_agree_outside tn2.t_mem t.vs_memory mem ==>
               val_in_memory rt val (w2n a) mem)` by
    (qpat_assum `!w tv' tn' tn t mods lo fld es0 env dst ann. _`
       (qspecl_then [`w`, `tv'`, `tn2`, `tn1`, `t`, `mods`, `lo`, `fld`,
                    `es with gas_obs := gas_explicit marks s0.vs_gas_readings`, `env`, `p`, `ann`] mp_tac) >>
     impl_tac
     >- (simp[abi_decode_pre_mods_gas_obs] >>
         qpat_x_assum `cenv.ce_is_ctor /\ vv_location bvv = SOME LocCode ==> ?val. _` mp_tac >>
         simp[contextTheory.vv_location_def, contextTheory.mk_ptr_def] >> metis_tac[]) >>
     simp[vyperASTTheory.expr_type_def]) >>
  rename1 `read_result cx tv' mid = (INL field_val,mid)` >>
  `field_val = fv` by fs[] >>
  qpat_x_assum `field_val = fv` SUBST_ALL_TAC >>
  qexists_tac `fv` >> conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, vyperASTTheory.expr_type_def] >>
  qx_genl_tac [`rt`, `a`] >> strip_tac >>
  qpat_x_assum `!rt a. evaluate_type _ ann = SOME rt /\ _ ==> _`
    (qspecl_then [`rt`, `a`] mp_tac) >>
  impl_tac >-
    fs[contextTheory.vv_operand_def, contextTheory.mk_ptr_def,
       venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
       venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_UPDATE_SAME] >>
  strip_tac >>
  conj_tac >- (once_rewrite_tac[arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  `?v. tv = Value v` by
    (Cases_on `tv` >> gvs[select_result_def, raise_def] >>
     drule_then strip_assume_tac vyperPlaceResultTypingTheory.extend_place_result_shape >> gvs[]) >>
  `w2n w + type_memory_size (StructTV fs) < dimword (:256)` by
    (`immutable_holds cenv cx (StructT sid) tv w mid s` by
       (qpat_assum `vv_post _ _ _ _ _ obj _ sa sm s0 mid tv bvv s`
          (mp_tac o cj 3 o REWRITE_RULE [vv_post_def]) >>
        Cases_on `bvv` >> gvs[vv_holds_def, contextTheory.vv_location_def,
                               contextTheory.vv_operand_def]) >>
     qpat_assum `tv = Value _` SUBST_ALL_TAC >>
     drule_all exprSimCopyTheory.immutable_holds_bounds >> simp[]) >>
  `w2n a = w2n w + attr_offset cenv (StructT sid) LocCode fld /\
    attr_offset cenv (StructT sid) LocCode fld + type_memory_size ftv <=
      type_memory_size (StructTV fs)` by
    (`attr_offset cenv (StructT sid) LocCode fld + type_memory_size ftv <=
       type_memory_size (StructTV fs)` by
       (drule_all exprSimFieldLayoutTheory.struct_field_offset_le >>
        simp[attr_offset_def, valueEncodingTheory.type_memory_size_def]) >>
     `a = w + n2w (attr_offset cenv (StructT sid) LocCode fld)` by
       fs[contextTheory.vv_operand_def, contextTheory.mk_ptr_def] >>
     simp[] >> irule field_ptr_w2n >>
     qexistsl_tac [`type_memory_size ftv`, `type_memory_size (StructTV fs)`] >> simp[]) >>
  qpat_assum `cenv.ce_is_ctor /\ vv_location bvv = SOME LocCode ==> ?val. _` mp_tac >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `base_val` strip_assume_tac) >>
  qpat_x_assum `!rt a. evaluate_type _ (post_value_type cenv obj) = SOME rt /\ _ ==> _`
    (qspecl_then [`StructTV fs`, `w`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `(?v. tv = Value v) ==> ?src id off root_ty root_rt. _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`src`, `id`, `off`, `root_ty`, `root_rt`] strip_assume_tac) >>
  `rt = ftv` by fs[] >>
  qexistsl_tac [`src`, `id`, `off`, `root_ty`, `root_rt`] >> simp[] >>
  qpat_x_assum `MEM (StateRef (src,id)) _` mp_tac >>
  simp[vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,
       vyperSubscriptOverlapTheory.reached_functions_def,
       vyperTypeCallGraphTheory.int_calls_expr_def]
QED
Resume attribute_vv_sim_full[alloca_history]:
  drule emitted_insts_emit_op >> strip_tac >>
  `sb.cs_current_bb = sm.cs_current_bb` by
    gvs[emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
        compileEnvTheory.fresh_var_def, compileEnvTheory.fresh_id_def,
        compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
        compileEnvTheory.emit_def] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb (LENGTH sm.cs_current_insts) = SOME i` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `step_inst_base i s = OK u` by
    simp[venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_pure2_def,
         venomStateTheory.eval_operand_def] >>
  `stmt_state_rel H ctx func cenv cx mid s` by fs[vv_post_def] >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb s.vs_inst_idx = SOME i` by simp[] >>
  drule_all allocaHistoryTheory.alloca_history_base_step >>
  simp[venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def]
QED

Resume attribute_vv_sim_full[selected_ptr]:
  gvs[vyperASTTheory.expr_type_def, bodyPtrDefsTheory.ptr_vv_ok_def,
      contextTheory.mk_ptr_def]
QED

Resume attribute_vv_sim_full[ptr_buf]:
  gvs[contextTheory.mk_ptr_def]
QED

Resume attribute_vv_sim_full[pointer_posts]:
  `vv_loc bvv = LocCode ==> op_prov G2 p = NONE` by
    (strip_tac >>
     `op_prov G1 (vv_operand bvv) = NONE` by
       (Cases_on `bvv` >>
        gvs[bodyPtrDefsTheory.ptr_vv_ok_def, exprSimAttributePropsTheory.vv_loc_def,
            contextTheory.vv_location_def, contextTheory.vv_operand_def]) >>
     gvs[ptrDisciplineTheory.op_prov_def]) >>
  `!x b sz. vv_operand bvv = Var x /\ FLOOKUP G1 x = SOME (b,sz) ==>
     ?y. p = Var y /\ FLOOKUP G2 y = SOME (b,sz)` by
    (rpt strip_tac >> qexists_tac `out` >>
     gvs[ptrDisciplineTheory.op_prov_def]) >>
  `ptr_vv_ok cx (StructT sid) tv bvv mid G1 tn1 s` by gvs[] >>
  qexists_tac `tv'` >> conj_tac >- simp[] >>
  Cases_on `vv_loc bvv = LocMemory`
  >- (`w2n (w + n2w (struct_field_offset
          (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld)) =
        w2n w + struct_field_offset
          (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld` by
        (drule_all attribute_memory_field_address >> simp[]) >>
      `type_memory_bytes cenv (lowered_value_type cenv (Attribute ann obj fld)) =
          type_memory_size ftv` by simp[exprLoweringTheory.lowered_value_type_def, expr_type_def] >>
      `eval_operand p t = SOME (w + n2w (struct_field_offset
         (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld))` by
        (qpat_assum `eval_operand p t = SOME _` mp_tac >> simp[attr_offset_def]) >>
      `t.vs_memory = s.vs_memory` by simp[venomStateTheory.update_var_def] >>
      qpat_assum `vv_loc bvv = LocMemory` (fn th => REWRITE_TAC [th]) >>
      `val_wf ftv fv` by simp[] >>
      simp[NoAsms] >> drule_all attribute_memory_field_ptr >> simp[]) >>
  reverse conj_tac >- simp[] >>
  `t.vs_accounts = s.vs_accounts /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_transient = s.vs_transient` by simp[venomStateTheory.update_var_def] >>
  `eval_operand p t = SOME (w + n2w (attr_offset cenv (StructT sid) (vv_loc bvv) fld))` by simp[] >>
  drule_all attribute_nonmemory_endpoint_ptr >> simp[]
QED

Finalise attribute_vv_sim_full


Theorem attribute_expr_full_ok:
  !cx v9 e id. body_expr_full_ok_mods mods exps cx e ==> body_expr_full_ok_mods mods exps cx (Attribute v9 e id)
Proof
  rpt gen_tac >> strip_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac attribute_pre_child_mods >>
  `expr_vv_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx ty e es` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ e`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     metis_tac[]) >>
  `cenv_module_pins_mods mods cenv` by fs[contract_inv_def] >>
  drule_all expr_vv_sim_full_mods_wide >> strip_tac >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx ty (Attribute v9 e id) es` by
    (irule attribute_vv_sim_full >> metis_tac[]) >>
  reverse conj_tac >- simp[] >>
  simp[expr_sim_full_mods_widened] >>
  drule_then strip_assume_tac attribute_value_of_vv_typing_mods >>
  irule expr_sim_full_of_vv >>
  simp[expr_type_def] >> metis_tac[]
QED
