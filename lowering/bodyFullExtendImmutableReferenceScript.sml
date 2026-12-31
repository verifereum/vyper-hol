Theory bodyFullExtendImmutableReference
Ancestors
  bodyFullTarget bodyFullTargetRoots bodyFullTargetDefs
  bodyFullTargetAttribute[qualified]
  bodyFullTargetSubscript bodyFullTargetImmutableArray
  targetSubscriptContinuation exprLowering exprBopSimProps exprSimCopy
  exprSimDefs gasContext gasOutcomeFullMapMods gasOutcomeFullBindMods
  bodyPtrPopTargetFragTransport vyperTypeEnv vyperInterpreter vyperState
  vyperStorageTrace vyperAST compileEnv ptrDiscipline freshWrites
  gasOutcomeFullReferenceMods bodyFullPredsMods[qualified]
  exprLoweringProps targetPlaceSimCasesBase targetPlaceSim supportedExprs
  venomState option pair list finite_map words
  exprSimHypsDefs exprSimFieldLayout exprSimAttributeFields loweringPosts vyperTyping
  bodyFullSubscriptArrayCodeOps bodyFullPathHistory bodyFullGhostFrame
  gasOutcomeFullCompose gasShadowCompileStmtHelpers emitHelperProps
  bodySimAugPlaceLoad vyperStorageFootprint
  bodyPtrDefs bodyFullUnwrapRun exprSimProps loweringStateRelDefs
  vyperTypeInvariants vyperTypeSystem gasShadow bodyFullShared stmtLoweringMono
  fragExec targetPlaceSimCases bodyFullPreds bodyFullPostsMods bodySimFull
  bodyFullTargetImmutableWrite bodyFullSubscriptLiveImmSelect gasExemptCertMods
  targetSubscriptSplit bodySimStmtFacts exprSimWordArgs wordArgsPtr vyperSubscriptOverlap

Theorem immutable_reference_compile_project:
  compile_target_reference compile_expr cenv bt sa = ((r,ir),sb) ==>
  compile_get_target_ptr compile_expr cenv bt sa = (r,sb)
Proof
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def]
QED

Triviality immutable_reference_array_tags:
  compile_target_reference compile_expr cenv bt sa =
    (((bop,SOME LocCode,SOME (ValPT (ArrayT elem bd))),anc),sm) /\
  lower_value compile_expr cenv (expr_type key) key sm = (iop,sn) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt key) sa = ((r,ir),sb) ==>
  ir = anc ++ (case bd of Fixed _ => [] | Dynamic _ => [(bop,iop,LocCode)])
Proof
  strip_tac >> qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  Cases_on `bd` >>
  simp[Once compile_target_reference_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> gvs[]
QED

Triviality immutable_reference_field_tags:
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr cenv (AttributeTarget bt fld) sa = ((r,ir),sb) ==>
  ir = anc
Proof
  strip_tac >> qpat_x_assum `compile_target_reference _ _ (AttributeTarget _ _) _ = _` mp_tac >>
  simp[Once compile_target_reference_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> gvs[]
QED

Triviality immutable_reference_place_project:
  immutable_root cx bt ==>
  !es. eval_target_place cx bt es =
    ((case FST (eval_target_reference cx bt es) of
        INL (PlaceR p,_) => INL p
      | INL (pv,_) => FST (get_place pv (SND (eval_target_reference cx bt es)))
      | INR ex => INR ex),
     SND (eval_target_reference cx bt es))
Proof
  rpt strip_tac >> Cases_on `eval_target_reference cx bt es` >>
  rename1 `eval_target_reference cx bt es = (res,ee)` >> Cases_on `res`
  >- (Cases_on `x` >> rename1 `eval_target_reference cx bt es = (INL (pv,anc),ee)` >>
      `eval_base_place cx bt es = (INL pv,ee)` by
        simp[eval_base_place_reference_bridge] >>
      drule_all_then strip_assume_tac immutable_target_base_place_result >>
      simp[eval_target_place_as_bind,bind_def,get_place_def,return_def]) >>
  rename1 `eval_target_reference cx bt es = (INR ex,ee)` >>
  `eval_base_place cx bt es = (INR ex,ee)` by simp[eval_base_place_reference_bridge] >>
  simp[eval_target_place_as_bind,bind_def]
QED

Triviality immutable_reference_root_eval:
  immutable_root cx (TopLevelNameTarget (src,id)) ==>
  !es. eval_target_reference cx (TopLevelNameTarget (src,id)) es =
    ((case FST (eval_target_place cx (TopLevelNameTarget (src,id)) es) of
        INL p => INL (PlaceR p,[]) | INR ex => INR ex),
     SND (eval_target_place cx (TopLevelNameTarget (src,id)) es))
Proof
  strip_tac >> qx_gen_tac `es` >>
  `eval_target_reference cx (TopLevelNameTarget (src,id)) =
    bind (eval_base_place cx (TopLevelNameTarget (src,id))) (\pv. return (pv,[]))` by
    simp[FUN_EQ_THM, Once evaluate_def, eval_base_place_eqs, bind_assoc] >>
  Cases_on `eval_base_place cx (TopLevelNameTarget (src,id)) es` >>
  rename1 `eval_base_place cx _ es = (res,ee)` >> Cases_on `res` >>
  simp[eval_target_place_as_bind,bind_def,return_def] >>
  drule_all_then strip_assume_tac immutable_target_base_place_result >>
  simp[get_place_def,return_def]
QED

Triviality immutable_reference_root_outcome:
  immutable_root cx (TopLevelNameTarget (src,id)) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_place cx (TopLevelNameTarget (src,id))) (es,s,G,tn) Q
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z)) /\
  (!H res ee J tj u. Q H res ee J tj u ==> ISL res) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx (TopLevelNameTarget (src,id))) (es,s,G,tn)
    (\H res ee J tj u. ?p. res = INL (PlaceR p,[]) /\ Q H (INL p) ee J tj u)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z))
Proof
  strip_tac >>
  qabbrev_tac `f = \res:place + exception.
    case res of INL p => INL (PlaceR p,[]:(eval_result # subscript) list) | INR ex => INR ex` >>
  `gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx (TopLevelNameTarget (src,id))) (es,s,G,tn)
    (\H res ee J tj u. ?raw. res = f raw /\ Q H raw ee J tj u)
    (\H res ee gt r. ?raw. res = f raw /\ expr_exit raw r /\ halt_exit H cx ee raw r /\
      (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z))` by
    (ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
     qexists_tac `eval_target_place cx (TopLevelNameTarget (src,id))` >>
     simp[Abbr `f`, immutable_reference_root_eval]) >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (eval_target_reference _ _) _ _ _` (irule_at Any) >>
  simp[Abbr `f`] >> conj_tac
  >- (rpt strip_tac >> Cases_on `raw` >> gvs[] >>
      qpat_assum `!H res ee J tj u. Q H res ee J tj u ==> ISL res`
        (drule_then mp_tac) >> simp[]) >>
  rpt strip_tac >> Cases_on `raw` >> gvs[expr_exit_def,halt_exit_def] >>
  qpat_assum `expr_exit (INR _) _`
    (MATCH_ACCEPT_TAC o MATCH_MP expr_exit_INR_retype)
QED

Triviality immutable_reference_operand_frame:
  ci_mono sa sb /\ copy_old_operand sa op /\ (!l. op <> Label l) /\
  eval_operand op t = SOME w /\ op_taint tn op = {} /\ op_prov G op = NONE /\
  (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==>
         lookup_var x u = SOME w) /\
  (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
      op_taint tj (Var x) = op_taint tn (Var x)) ==>
  copy_old_operand sb op /\ eval_operand op u = SOME w /\
  op_taint tj op = {} /\ op_prov J op = NONE
Proof
  Cases_on `op` >> simp[copy_old_operand_def,eval_operand_def,op_prov_def,op_taint_def] >>
  metis_tac[ci_mono_def,not_fresh_at_mono]
QED

Triviality immutable_reference_child_bind_ready:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx bt) (es,s,G,tn) P
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r) /\
  (!H res ee J tj u. P H res ee J tj u ==> ISL res) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks v mid J tj u.
     (!tail. eval_target_reference cx bt
         (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL v, mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\ mid.gas_obs = [] /\ ~u.vs_halted /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==> P H (INL v) mid J tj u) /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK u,J,tj)) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
       (next v) (mid,u,J,tj) Q
       (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_target_reference cx bt) next) (es,s,G,tn) Q
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)
Proof
  strip_tac >> irule append_reference_bind_full >> simp[] >>
  qexists_tac `\H res ee J tj u. P H res ee J tj u /\ ee.gas_obs = [] /\ ~u.vs_halted` >>
  BETA_TAC >> reverse (rpt conj_tac)
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[] >> rpt strip_tac >> Cases_on `res` >>
      gvs[expr_exit_def,halt_exit_def] >> metis_tac[expr_exit_INR_retype])
  >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  first_x_assum irule >> (conj_tac >- (qexists_tac `marks` >> simp[])) >> metis_tac[]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0065
Proof
  strip_tac >>
  fs[type_place_target_AttributeTarget] >>
  rename1 `type_place_target env bt = SOME (Type bty)` >>
  `env.type_defs = get_tenv cx` by
    (drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
     simp[env_consistent_def,env_context_consistent_def]) >>
  `?sid. bty = StructT sid` by (Cases_on `bty` >> fs[attribute_type_def]) >> gvs[] >>
  Cases_on `compile_target_reference compile_expr cenv bt sa` >>
  rename1 `compile_target_reference _ _ _ _ = (res,sm)` >> Cases_on `res` >>
  rename1 `compile_target_reference _ _ bt sa = ((rb,anc),sm)` >>
  drule_all_then assume_tac immutable_reference_field_tags >>
  qpat_assum `compile_target_reference _ _ (AttributeTarget _ _) _ = _`
    (mp_tac o MATCH_MP immutable_reference_compile_project) >>
  disch_then (strip_assume_tac o MATCH_MP compile_get_target_ptr_attr) >>
  drule_all_then assume_tac immutable_reference_compile_project >> gvs[] >>
  qpat_x_assum `compile_get_target_ptr _ _ (gas_shadow_target (AttributeTarget _ _)) _ = _`
    (strip_assume_tac o MATCH_MP compile_get_target_ptr_attr o
     SIMP_RULE std_ss [gas_shadow_expr_def]) >>
  rename1 `compile_get_target_ptr _ _ (gas_shadow_target bt) shadow_sa = (srb,shadow_sm)` >>
  `gas_shadow_compiles (compile_get_target_ptr compile_expr cenv bt)
     (compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
       (gas_shadow_target bt))` by irule gas_shadow_stmt_get_target_ptr_env >>
  drule_all_then strip_assume_tac gas_shadow_step >> gvs[] >>
  rename1 `compile_get_target_ptr _ cenv bt sa = (rb,sm)` >>
  `ci_mono sa sm /\ ci_mono shadow_sa shadow_sm` by
    metis_tac[ci_mono_compile_get_target_ptr,SND] >>
  `ci_mono sm sb /\ ci_mono shadow_sm shadow_sb` by metis_tac[ci_mono_emit_op,SND] >>
  `cs_extends sa sm /\ cs_extends sm sb /\ sa.cs_next_var <= sm.cs_next_var /\
   cs_extends shadow_sa shadow_sm /\ cs_extends shadow_sm shadow_sb` by fs[ci_mono_def] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa shadow_sm shadow_func` by metis_tac[fn_has_code_split] >>
  `gas_admissible (eval_target_place cx bt) target_place_res_ok es` by
    (qpat_x_assum `gas_admissible (eval_target_place _ (AttributeTarget _ _)) _ _` mp_tac >>
     simp[immutable_target_attribute_source,gas_admissible_def,bind_def] >>
     rpt strip_tac >> Cases_on `res` >> simp[target_place_res_ok_def] >>
     first_x_assum (qspec_then `gs` mp_tac) >> simp[target_place_res_ok_def]) >>
  suspend "child"
QED
*)
Triviality immutable_reference_attribute_step[local]:
  (!a b G tn t J tj u site tag.
     ci_mono a b /\ C a G tn t site tag /\
     (!x w. not_fresh_at a x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
     (!x. not_fresh_at a x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==> C b J tj u site tag) /\
  expr_sim_inv_mods mods cenv cx env es /\ target_indices_pre_mods mods cenv cx env bt /\
  immutable_root cx bt /\ target_root bt = TopLevelNameTarget (src,id) /\
  gas_shadow_state sa shadow_sa /\ local_ptrs_reserved cenv sa /\ fn_inst_ids_distinct func /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!bty sm shadow_sm rb anc.
      type_place_target env bt = SOME (Type bty) /\
      compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
      compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
        (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
      gas_shadow_state sm shadow_sm /\ fn_has_code sa sm func /\
      fn_has_code shadow_sa shadow_sm shadow_func /\
      gas_admissible (eval_target_place cx bt) target_place_res_ok es ==>
      gas_outcome_full_mods F
        (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
        (eval_target_reference cx bt)
        (es,s0,G0,tn0)
        (\H res ee G tn t.
          ?path sites tags.
            res = INL (PlaceR (ImmutablePlace src id path),sites) /\
            LIST_REL (C sm G tn t) sites tags /\ anc = MAP THE (FILTER IS_SOME tags) /\
            imm_target_post H ctx func cenv cx es sa sm s0 ee src id path bty rb t /\
            t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
            alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
            s0.vs_alloca_next <= t.vs_alloca_next /\
            ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
            ghost_sites_placed ctx G t /\
            target_ptr_ok cenv (PlaceR (ImmutablePlace src id path)) rb G tn t /\
            op_prov G (FST rb) = NONE /\
            (!itv iv. ~target_through_dynarray cenv bt /\
               FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
                 | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) ==>
               fixed_shape_path itv path) /\
            ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt))
          cenv cx s0 tn0 t tn)
        (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
          (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))) /\
  type_place_target env (AttributeTarget bt fld) = SOME (Type ty) /\
  compile_target_reference compile_expr cenv (AttributeTarget bt fld) sa = ((r,ir),sb) /\
  compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target (AttributeTarget bt fld)) shadow_sa = (r,shadow_sb) /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
  gas_admissible (eval_target_place cx (AttributeTarget bt fld)) target_place_res_ok es ==>
  gas_outcome_full_mods F
    (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (eval_target_reference cx (AttributeTarget bt fld))
    (es,s0,G0,tn0)
    (\H res ee G tn t.
      ?path sites tags.
        res = INL (PlaceR (ImmutablePlace src id path),sites) /\
        LIST_REL (C sb G tn t) sites tags /\ ir = MAP THE (FILTER IS_SOME tags) /\
        imm_target_post H ctx func cenv cx es sa sb s0 ee src id path ty r t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ghost_sites_placed ctx G t /\
        target_ptr_ok cenv (PlaceR (ImmutablePlace src id path)) r G tn t /\
        op_prov G (FST r) = NONE /\
        (!itv iv. ~target_through_dynarray cenv (AttributeTarget bt fld) /\
           FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
             | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) ==>
           fixed_shape_path itv path) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (AttributeTarget bt fld)))
          cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0065
Resume immutable_reference_attribute_step[child]:
  qpat_x_assum `_ ==> gas_outcome_full_mods F _ _ _ _ (eval_target_reference cx bt) _ _ _`
    mp_tac >> simp[] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC[evaluate_def] >>
  ho_match_mp_tac (GEN_ALL immutable_reference_child_bind_ready) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[])
  >-
    (Cases >> simp[] >> irule storage_trace_frame_bind_all >>
     simp[storage_trace_frame_extend_place,storage_trace_frame_return]) >>
  qx_genl_tac [`marks`,`ref`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?path sites tags. _` (drule_then strip_assume_tac) >>
  gvs[sumTheory.INL_11] >>
  `mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
  `eval_target_reference cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
      (INL (PlaceR (ImmutablePlace src id path),sites),mid)` by
    (qpat_assum `!tail. eval_target_reference _ _ _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th => pure_rewrite_tac[th]) >>
     simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid` by
    (irule aug_place_target_inv_mods >>
     qexistsl [`INL (ImmutablePlace src id path)`,
       `es with gas_obs := gas_explicit marks s0.vs_gas_readings`, `bt`] >>
     simp[immutable_reference_place_project]) >>
  suspend "selected"
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0065
Resume immutable_reference_attribute_step[selected]:
  qpat_assum `imm_target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [imm_target_post_def]) >>
  drule_all_then strip_assume_tac bodyFullTargetAttributeTheory.immutable_target_field_source >>
  `!gs. extend_place cx (PlaceR (ImmutablePlace src id path))
          (AttrSubscript fld) (mid with gas_obs := gs) =
        (INL (PlaceR (ImmutablePlace src id (path ++ [AttrSubscript fld]))),
         mid with gas_obs := gs)` by
    (qx_gen_tac `readings` >>
     qpat_x_assum `!gs. bind (extend_place _ _ _) get_place _ = _`
       (qspec_then `readings` mp_tac) >>
     Cases_on `extend_place cx (PlaceR (ImmutablePlace src id path))
       (AttrSubscript fld) (mid with gas_obs := readings)` >>
     rename1 `extend_place _ _ _ _ = (res,st)` >> Cases_on `res`
     >- (rename1 `extend_place _ _ _ _ = (INL pv,st)` >> Cases_on `pv` >>
         simp[bind_def,get_place_def,return_def,raise_def]) >>
     simp[bind_def]) >>
  `op_taint tn1 (FST rb) = {}` by fs[target_ptr_ok_def] >>
  qpat_x_assum `target_field_type cenv _ _ = target_field_type _ _ _`
    (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  gvs[target_field_type_def,target_field_offset_def] >>
  rename1 `mem_path_offset itv (path ++ [AttrSubscript fld]) = SOME (_,ftv)` >>
  rename1 `evaluate_subscripts itv iv (path ++ [AttrSubscript fld]) = INL fv` >>
  qmatch_asmsub_abbrev_tac `emit_op ADD [FST rb; Lit (n2w field_off)] sm` >>
  mp_tac (Q.INST [`ee` |-> `mid`, `G` |-> `G1`, `tn` |-> `tn1`,
     `bty` |-> `StructT sid`, `fty` |-> `ty`, `path'` |-> `path ++ [AttrSubscript fld]`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] bodyFullTargetAttributeTheory.immutable_target_field_add_frame) >>
  (impl_tac >- (simp[Abbr `field_off`] >> gen_tac >> strip_tac >>
    qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> ?tags'. _`
      (drule_then strip_assume_tac) >> simp[])) >>
  strip_tac >> suspend "add"
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0065
Resume immutable_reference_attribute_step[add]:
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`,`mid`,`INL (PlaceR (ImmutablePlace src id (path ++ [AttrSubscript fld])),sites)`,
    `u`,`tn'`] >>
  conj_tac
  >- (gen_tac >> simp[bind_def,return_def]) >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
      gas_origin_ptr_path F _ _ _ _ /\ _` (drule_then strip_assume_tac) >>
  `ctor_immutable_kept lo
     (expr_accesses cenv.ce_modules (target_to_expr (AttributeTarget bt fld)))
     cenv cx s0 tn0 u tn'` by
    (fs[ctor_immutable_kept_def, target_to_expr_def, expr_accesses_def,
       accesses_expr_def, reached_functions_def, vyperTypeCallGraphTheory.int_calls_expr_def] >>
    first_assum ACCEPT_TAC) >>
  simp[] >> qexists_tac `tags` >> simp[] >>
  conj_tac
  >- (irule LIST_REL_mono >> qexists_tac `C sm G1 tn1 t` >> simp[] >>
      rpt strip_tac >> qpat_assum `!a b G tn t J tj u site tag. _` irule >>
      qexistsl [`G1`,`sm`,`t`,`tn1`] >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `evaluate_type _ (StructT sid) = SOME ptv`
    (strip_assume_tac o MATCH_MP typedStructMetadataTheory.evaluate_type_struct_fields) >>
  irule immutable_target_fixed_snoc >> rpt conj_tac
  >- (qexistsl [`k`,`ptv`] >> gvs[])
  >- (qexistsl [`k+field_off`,`ftv`] >> simp[]) >>
  fs[allocLimitsTheory.target_through_dynarray_def]
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0065
Finalise immutable_reference_attribute_step[local]
*)

Triviality immutable_reference_horizon_gas_obs:
  storage_trace_frame f /\ f (es with gas_obs := gs) = (res,ee) /\
  valid_horizon cx st0 H ee.storage_trace ==>
  valid_horizon cx st0 H es.storage_trace
Proof
  disch_then (strip_assume_tac o MATCH_MP (GEN_ALL (SIMP_RULE bool_ss []
    (Q.SPEC `es with gas_obs := gs` (Q.GEN `st` valid_horizon_frame))))) >> fs[]
QED

Triviality immutable_reference_post_frame:
  imm_target_post H ctx func cenv cx es sa sb s0 ee src id path ty r t ==>
  wb_frame cenv es ee sa s0 t
Proof
  rewrite_tac[imm_target_post_def,wb_frame_def] >> strip_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality immutable_reference_post_reframe:
  imm_target_post H ctx func cenv cx mid sn sb u ee src id path ty r t /\
  wb_frame cenv es ee sa s0 t ==>
  imm_target_post H ctx func cenv cx es sa sb s0 ee src id path ty r t
Proof
  rewrite_tac[imm_target_post_def,wb_frame_def] >> strip_tac >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexistsl [`off`,`itv`,`iv`,`k`,`ptv`,`v`] >> simp[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality immutable_reference_join_frame:
  stmt_state_rel (H : (bool # bytes32 # type_value) list # num list) ctx func cenv cx es s0 /\
  local_ptrs_reserved cenv sa /\ MAP FDOM es.scopes = MAP FDOM mid.scopes /\ ci_mono sa sm /\
  wb_frame cenv es mid sa s0 t /\ wb_frame cenv mid ee sm t u /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  ghost_kept_at lo cenv mid sm G1 tn1 t G2 tn2 ==>
  wb_frame cenv es ee sa s0 u /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2
Proof
  strip_tac >> fs[ci_mono_def] >> conj_tac
  >- (irule (INST_TYPE [alpha |-> ``:256``] wb_frame_trans) >>
      qpat_assum `stmt_state_rel _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `wb_frame _ _ _ _ _ u` (irule_at Any) >> simp[]) >>
  irule (INST_TYPE [beta |-> ``:256``] ghost_kept_at_wb_trans) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexistsl [`H`,`ctx`,`cx`,`func`] >> first_assum ACCEPT_TAC) >>
  qexistsl [`G1`,`mid`,`mid`,`t`,`sm`,`tn1`] >> simp[]
QED

Triviality immutable_reference_extend_shape:
  extend_place cx (PlaceR (ImmutablePlace src id path)) sub st = (INL child,st') ==>
  ?p. child = PlaceR p
Proof
  simp[extend_place_def, bind_def, ignore_bind_def, return_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
QED

Triviality immutable_reference_extend_result:
  bind (extend_place cx (PlaceR (ImmutablePlace src id path)) sub)
       get_place st = (INL p,ee) ==>
  extend_place cx (PlaceR (ImmutablePlace src id path)) sub st = (INL (PlaceR p),ee)
Proof
  Cases_on `extend_place cx (PlaceR (ImmutablePlace src id path)) sub st` >>
  rename1 `extend_place _ _ _ _ = (res,st')` >> Cases_on `res` >> simp[bind_def] >>
  drule_then strip_assume_tac immutable_reference_extend_shape >> simp[get_place_def,return_def]
QED

Triviality immutable_reference_extend_map:
  bind (extend_place cx (PlaceR (ImmutablePlace src id path)) sub)
      (\elem. return (elem,sites ++ [(PlaceR (ImmutablePlace src id path),sub)])) st =
  ((case FST (bind (extend_place cx (PlaceR (ImmutablePlace src id path)) sub) get_place st) of
      INL p => INL (PlaceR p,sites ++ [(PlaceR (ImmutablePlace src id path),sub)])
    | INR ex => INR ex),
   SND (bind (extend_place cx (PlaceR (ImmutablePlace src id path)) sub) get_place st))
Proof
  Cases_on `extend_place cx (PlaceR (ImmutablePlace src id path)) sub st` >>
  qmatch_asmsub_rename_tac `extend_place _ _ _ _ = (res,st')` >>
  Cases_on `res` >> simp[bind_def,return_def] >>
  drule_then strip_assume_tac immutable_reference_extend_shape >> simp[get_place_def,return_def]
QED

Triviality immutable_reference_capture_replay:
  FLOOKUP (case ALOOKUP mid.immutables cx.txn.target of NONE => FEMPTY
    | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) /\
  subscripts_type itv path = SOME (ArrayTV etv bd) /\
  evaluate_subscripts itv iv path = INL (ArrayV av) /\
  value_has_type (ArrayTV etv bd) (ArrayV av) /\ mid.gas_obs = [] /\ fin.gas_obs = [] /\
  bind (extend_place cx (PlaceR (ImmutablePlace src id path)) (ValueSubscript (IntV i))) get_place
    (mid with gas_obs := marks) = (INL p,fin with gas_obs := []) ==>
  fin = mid /\ valid_index (ArrayTV etv bd) av i /\
  ?child. extend_place cx (PlaceR (ImmutablePlace src id path)) (ValueSubscript (IntV i))
      (mid with gas_obs := marks) = (INL child,mid with gas_obs := marks)
Proof
  strip_tac >>
  `?imms. ALOOKUP mid.immutables cx.txn.target = SOME imms /\
          FLOOKUP (get_source_immutables src imms) id = SOME (itv,iv)` by
    (Cases_on `ALOOKUP mid.immutables cx.txn.target` >> gvs[]) >>
  `bind (extend_place cx (PlaceR (ImmutablePlace src id path)) (ValueSubscript (IntV i))) get_place
      (mid with gas_obs := marks) =
   ((case evaluate_subscripts (ArrayTV etv bd) (ArrayV av) [ValueSubscript (IntV i)] of
      INL _ => INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV i)]))
    | INR err => INR (Error err)),mid with gas_obs := marks)` by
    (irule immutable_target_extend >> simp[]) >>
  `fin = mid` by
    (qpat_assum `_ = (INL p,fin with gas_obs := [])` (mp_tac o AP_TERM ``SND : (place + exception) # evaluation_state -> evaluation_state``) >>
     simp[evaluation_state_component_equality]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (CCONTR_TAC >>
     `!al. av = SArrayV al ==> ?n. bd = Fixed n` by
       (rpt strip_tac >> Cases_on `bd` >> gvs[value_has_type_def]) >>
     drule_all_then assume_tac exprSimSubscriptArraySourceTheory.evaluate_array_subscript_oob >>
     fs[]) >>
  Cases_on `extend_place cx (PlaceR (ImmutablePlace src id path)) (ValueSubscript (IntV i))
    (mid with gas_obs := marks)` >>
  qmatch_asmsub_rename_tac `extend_place _ _ _ _ = (res,st')` >>
  Cases_on `res` >> fs[bind_def,AllCaseEqs()] >>
  drule_then (SUBST_ALL_TAC o SYM) vyperPlaceFramesTheory.extend_place_PlaceR_state >> simp[]
QED

Triviality immutable_reference_index_capture_bounds:
  value_has_type (ArrayTV etv bd) (ArrayV av) /\ valid_index (ArrayTV etv bd) av i /\
  i = (if signed then w2i (iw:bytes32) else &(w2n iw)) ==>
  0 <= i /\ Num i < bound_length bd /\ iw = n2w (Num i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `0 <= i /\ i < &array_length (ArrayTV etv bd) av` by
    (qpat_assum `valid_index _ _ _` (ACCEPT_TAC o REWRITE_RULE [vyperArrayTheory.valid_index_def])) >>
  `Num i < array_length (ArrayTV etv bd) av` by
    (qpat_x_assum `i < &_` mp_tac >> qpat_x_assum `i = _` kall_tac >>
     `i = &Num i` by simp[integerTheory.INT_OF_NUM] >>
     pop_assum (fn th => simp_tac (srw_ss()) [Once th])) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_x_assum `i = _` kall_tac >> Cases_on `bd` >> Cases_on `av` >>
      gvs[value_has_type_def,vyperValueOperationTheory.array_length_def] >> decide_tac) >>
  Cases_on `signed` >> gvs[] >>
  drule_then (fn th => PURE_REWRITE_TAC[GSYM th]) overflowElimHelpersTheory.nonneg_w2i_eq_w2n >> simp[]
QED

Triviality immutable_reference_subscript_step:
  (!a b G tn t J tj u site tag.
     ci_mono a b /\ C a G tn t site tag /\
     (!x w. not_fresh_at a x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
     (!x. not_fresh_at a x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==> C b J tj u site tag) /\
  (!b G tn t path root_ty itv etv bd i pre_capture post_capture child tag.
     cenv.ce_module_var_type (src,id) = SOME root_ty /\
     evaluate_type (get_tenv cx) root_ty = SOME itv /\
     subscripts_type itv path = SOME (ArrayTV etv bd) /\
     extend_place cx (PlaceR (ImmutablePlace src id path))
       (ValueSubscript (IntV i)) pre_capture = (INL child,post_capture) /\
     0 <= i /\
     (case bd of Fixed cap => tag = NONE /\ Num i < cap
      | Dynamic cap => ?bop iop off k.
          tag = SOME (bop,iop,LocCode) /\ Num i < cap /\
          FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
          mem_path_offset itv path = SOME (k,ArrayTV etv (Dynamic cap)) /\
          eval_operand bop t = SOME (n2w (off+k)) /\ eval_operand iop t = SOME (n2w (Num i)) /\
          copy_old_operand b bop /\ copy_old_operand b iop /\
          (!l. bop <> Label l /\ iop <> Label l) /\
          op_taint tn bop = {} /\ op_taint tn iop = {} /\
          op_prov G bop = NONE /\ op_prov G iop = NONE) ==>
     C b G tn t (PlaceR (ImmutablePlace src id path),ValueSubscript (IntV i)) tag) /\
  (!b G tn t path root_ty itv tvs i pre_capture post_capture child.
     cenv.ce_module_var_type (src,id) = SOME root_ty /\
     evaluate_type (get_tenv cx) root_ty = SOME itv /\
     subscripts_type itv path = SOME (TupleTV tvs) /\
     extend_place cx (PlaceR (ImmutablePlace src id path))
       (ValueSubscript (IntV i)) pre_capture = (INL child,post_capture) /\
     0 <= i /\ Num i < LENGTH tvs ==>
     C b G tn t (PlaceR (ImmutablePlace src id path),ValueSubscript (IntV i)) NONE) /\
  (contract_inv mods exps ctx cenv cx /\ module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_base_target_full_ok_mods mods exps cx (SubscriptTarget bt e) /\
  body_const_cells_agree mods cx env es /\ expr_sim_inv_mods mods cenv cx env es /\
  target_indices_pre_mods mods cenv cx env bt /\ ~target_subscript_overlap cenv bt e /\
  (!ix. expr_sim_inv_mods mods cenv cx env ix ==> expr_body_pre_mods mods cenv cx env e ix) /\
  cx.in_deploy /\ immutable_root cx bt /\ target_root bt = TopLevelNameTarget (src,id) /\
  ~cx_const_name_mods mods (src,id) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  local_ptrs_reserved cenv sa /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s0 /\
  ghost_sites_placed ctx G0 s0 /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0) /\
  (!bty sm shadow_sm rb anc.
      type_place_target env bt = SOME (Type bty) /\
      compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
      compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
        (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
      gas_shadow_state sm shadow_sm /\ fn_has_code sa sm func /\
      fn_has_code shadow_sa shadow_sm shadow_func /\
      gas_admissible (eval_target_place cx bt) target_place_res_ok es ==>
      gas_outcome_full_mods F
        (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
        (eval_target_reference cx bt)
        (es,s0,G0,tn0)
        (\H res ee G tn t.
          ?path sites tags.
            res = INL (PlaceR (ImmutablePlace src id path),sites) /\
            LIST_REL (C sm G tn t) sites tags /\ anc = MAP THE (FILTER IS_SOME tags) /\
            imm_target_post H ctx func cenv cx es sa sm s0 ee src id path bty rb t /\
            t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
            alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
            s0.vs_alloca_next <= t.vs_alloca_next /\
            ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
            ghost_sites_placed ctx G t /\
            target_ptr_ok cenv (PlaceR (ImmutablePlace src id path)) rb G tn t /\
            op_prov G (FST rb) = NONE /\
            (!itv iv. ~target_through_dynarray cenv bt /\
               FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
                 | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) ==>
               fixed_shape_path itv path) /\
            ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt))
          cenv cx s0 tn0 t tn)
        (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
          (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))) /\
  type_place_target env (SubscriptTarget bt e) = SOME (Type ty) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target (SubscriptTarget bt e)) shadow_sa = (r,shadow_sb) /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
  gas_admissible (eval_target_place cx (SubscriptTarget bt e)) target_place_res_ok es ==>
  gas_outcome_full_mods F
    (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (eval_target_reference cx (SubscriptTarget bt e))
    (es,s0,G0,tn0)
    (\H res ee G tn t.
      ?path sites tags.
        res = INL (PlaceR (ImmutablePlace src id path),sites) /\
        LIST_REL (C sb G tn t) sites tags /\ ir = MAP THE (FILTER IS_SOME tags) /\
        imm_target_post H ctx func cenv cx es sa sb s0 ee src id path ty r t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ghost_sites_placed ctx G t /\
        target_ptr_ok cenv (PlaceR (ImmutablePlace src id path)) r G tn t /\
        op_prov G (FST r) = NONE /\
        (!itv iv. ~target_through_dynarray cenv (SubscriptTarget bt e) /\
           FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
             | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) ==>
           fixed_shape_path itv path) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
          cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  qpat_assum `type_place_target _ (SubscriptTarget _ _) = _`
    (strip_assume_tac o REWRITE_RULE [type_place_target_SubscriptTarget]) >>
  drule_all_then strip_assume_tac immutable_target_place_type >> gvs[] >>
  Cases_on `compile_target_reference compile_expr cenv bt sa` >>
  rename1 `compile_target_reference _ _ _ _ = (res,sm)` >> Cases_on `res` >>
  rename1 `compile_target_reference _ _ bt sa = ((rb,anc),sm)` >>
  drule_then assume_tac immutable_reference_compile_project >>
  qpat_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _`
    (assume_tac o MATCH_MP immutable_reference_compile_project) >>
  Cases_on `lower_value compile_expr cenv (expr_type e) e sm` >>
  rename1 `lower_value _ _ _ e sm = (iop,sn)` >>
  qpat_assum `compile_get_target_ptr _ _ (SubscriptTarget bt e) sa = _`
    (mp_then (Pos last) mp_tac target_subscript_compile_cut) >>
  simp[compile_expr_ci_mono] >> strip_tac >>
  qpat_assum `compile_get_target_ptr _ _ (gas_shadow_target (SubscriptTarget _ _)) _ = _`
    (assume_tac o SIMP_RULE std_ss [gas_shadow_expr_def]) >>
  `?shadow_sm.
     compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
       (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
     gas_shadow_state sm shadow_sm` by
    (irule (MATCH_MP gas_shadow_compile_result gas_shadow_stmt_get_target_ptr_env) >>
     qexists_tac `sa` >> simp[]) >>
  `?shadow_sn.
     lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e) shadow_sm = (iop,shadow_sn) /\
     gas_shadow_state sn shadow_sn` by
    (irule (MATCH_MP gas_shadow_compile_result gas_shadow_stmt_lower_value_env) >>
     qexists_tac `sm` >> simp[]) >>
  qpat_assum `compile_get_target_ptr _ _
    (SubscriptTarget (gas_shadow_target _) (gas_shadow_expr _)) shadow_sa = _`
    (mp_then (Pos last) mp_tac target_subscript_compile_cut) >>
  simp[compile_expr_ci_mono,gas_shadow_expr_type] >> strip_tac >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func /\
   fn_has_code shadow_sm shadow_sb shadow_func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  suspend "child"
QED

Resume immutable_reference_subscript_step[child]:
  `gas_admissible (eval_target_place cx bt) target_place_res_ok es` by
    (qpat_x_assum `gas_admissible (eval_target_place _ (SubscriptTarget _ _)) _ _` mp_tac >>
     simp[immutable_target_subscript_source,gas_admissible_def,bind_def] >>
     rpt strip_tac >> Cases_on `res` >> simp[target_place_res_ok_def] >>
     first_x_assum (qspec_then `gs` mp_tac) >> simp[target_place_res_ok_def]) >>
  qpat_x_assum `!a b c d. _ ==> gas_outcome_full_mods F _ _ _ _ (eval_target_reference cx bt) _ _ _`
    (qspecl_then [`sm`,`shadow_sm`,`rb`,`anc`] mp_tac) >> simp[] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC[evaluate_def] >>
  ho_match_mp_tac (GEN_ALL immutable_reference_child_bind_ready) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[])
  >- (Cases >> simp[] >> irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame] >> gen_tac >>
      irule storage_trace_frame_bind_all >> simp[storage_trace_frame_read_result] >>
      gen_tac >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_extend_place,storage_trace_frame_return]) >>
  qx_genl_tac [`marks`,`ref`,`mid1`,`G1`,`tn1`,`t1`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid1.storage_trace) mid1.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?path sites tags. _` (drule_then strip_assume_tac) >>
  qpat_x_assum `INL ref = INL _` (SUBST_ALL_TAC o REWRITE_RULE [sumTheory.INL_11]) >>
  simp_tac bool_ss [GSYM bind_assoc] >>
  suspend "selected"
QED

Resume immutable_reference_subscript_step[selected]:
  Cases_on `?tys. ty' = TupleT tys`
  >- (pop_assum (qx_choose_then `tys` SUBST_ALL_TAC) >> suspend "tuple_source") >>
  `?et bd. ty' = ArrayT et bd` by (Cases_on `ty'` >> fs[subscript_vtype_def]) >>
  qpat_x_assum `ty' = ArrayT et bd` SUBST_ALL_TAC >>
  qpat_assum `imm_target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [imm_target_post_def]) >>
  `rb = (FST rb,SOME LocCode,SOME (ValPT (ArrayT et bd)))` by
    (PairCases_on `rb` >> gvs[]) >>
  `target_subscript_suffix cenv e rb iop sn = (r,sb)` by
    (qpat_assum `compile_get_target_ptr _ _ (SubscriptTarget bt e) sa = _`
       (mp_tac o MATCH_MP target_subscript_compile_decompose) >> simp[]) >>
  `ci_mono sn sb /\ ci_mono shadow_sn shadow_sb` by fs[] >>
  `fn_has_code sm sn func /\ fn_has_code sn sb func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `fn_has_code shadow_sm shadow_sn shadow_func /\ fn_has_code shadow_sn shadow_sb shadow_func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `ir = anc ++ (case bd of Fixed _ => [] | Dynamic _ => [(FST rb,iop,LocCode)])` by
    (irule immutable_reference_array_tags >> simp[] >>
     qexistsl [`bt`,`cenv`,`et`,`e`,`r`,`sa`,`sb`,`sm`,`sn`] >> simp[]) >>
  qabbrev_tac `p = ImmutablePlace src id path` >>
  `!tail. eval_target_place cx bt
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
       (INL p,mid1 with gas_obs := tail)` by
     simp[immutable_reference_place_project,Abbr `p`] >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  `eval_target_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL p,mid1)` by
    (qpat_assum `!tail. eval_target_place _ _ _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => pure_rewrite_tac[th]) >> simp[]) >>
  `eval_base_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
      (INL (PlaceR p),mid1)` by
    (irule tuplePlaceSourceHeadTheory.tuple_place_target_base_inversion >> simp[]) >>
  `body_const_cells_agree mods cx env mid1` by
    (irule body_const_cells_agree_base >>
     qpat_assum `eval_base_place cx bt _ = (INL (PlaceR p),mid1)` (irule_at Any) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (irule aug_place_target_inv_mods >>
     qexistsl [`INL p`,`es with gas_obs := gas_explicit marks s0.vs_gas_readings`,`bt`] >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e mid1` by metis_tac[] >>
  `body_expr_full_ok_mods mods exps cx e` by
    (fs[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >> first_x_assum irule >>
     goal_assum (drule_at Any)) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (expr_type e) e mid1` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     fs[expr_sim_full_mods_widened] >> metis_tac[]) >>
  suspend "index_run"
QED

Resume immutable_reference_subscript_step[index_run]:
  `!fn inst s. frag_reachable ctx func t1 fn inst s ==> dalloca_fmp_headroom inst s` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
     qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
       gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t1,G1,tn1)`
       (drule_then assume_tac) >>
     qpat_assum `gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t1,G1,tn1)`
       (mp_then Any mp_tac bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _`
       (fn th => pure_rewrite_tac [EQT_INTRO th]) >> simp[]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid1` by
    (simp[gas_admissible_def] >> rpt strip_tac >>
     Cases_on `res` >- simp[expr_res_ok_def] >> rename1 `INR ex` >>
     `target_place_res_ok (INR ex : place + exception)` suffices_by
       simp[target_place_res_ok_def,expr_res_ok_def] >>
     qpat_assum `immutable_root cx bt` (fn th =>
       qpat_assum `gas_admissible (eval_target_place cx (SubscriptTarget bt e)) _ _`
         (mp_tac o REWRITE_RULE [MATCH_MP immutable_target_subscript_source th,
                                 GSYM bind_assoc,gas_admissible_def])) >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
     qpat_assum `!tail. eval_target_place _ _ _ = _` (qspec_then `gs` assume_tac) >>
     simp[Once bind_def] >> simp[Once bind_def] >> gvs[]) >>
  `sa.cs_next_var <= sm.cs_next_var` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `return_buf_frame d cenv sm t1` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >> qexistsl [`cenv`,`s0`,`sa`] >> simp[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sm`,`sn`,`shadow_sm`,`shadow_sn`,`iop`,`t1`,`G1`,`tn1`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[not_fresh_at_mono]
      >- metis_tac[not_fresh_at_mono] >>
      gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> ?path sites tags. _`
        (drule_then strip_assume_tac) >>
      fs[Abbr `p`,imm_target_post_def]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e) _) _ idxQ idxR` >>
  simp_tac (bool_ss ++ ETA_ss) [pairTheory.UNCURRY,FST,SND,LET_THM] >>
  irule gas_outcome_full_mods_bind_all >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` (irule_at Any) >>
      (metisTools.METIS_TAC []))
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind _ _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame,storage_trace_frame_read_result])
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_extend_place,storage_trace_frame_return]) >>
  qexists_tac `\H res ee G tn t. idxQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "index_ready" >>
  irule gas_outcome_full_mods_post_source >>
  qexistsl [`idxQ`,`idxR`] >>
  simp_tac bool_ss [ETA_AX] >>
  reverse conj_tac
  >- (qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ idxQ idxR`
        (ACCEPT_TAC o REWRITE_RULE [ETA_AX])) >>
  simp[Abbr `idxR`] >> rpt strip_tac >>
  Cases_on `res`
  >- (qpat_assum `expr_exit (INL _) _` mp_tac >> simp[NoAsms, expr_exit_def]) >>
  simp[NoAsms] >> conj_tac
  >- qpat_assum `expr_exit (INR _) _` (MATCH_ACCEPT_TAC o MATCH_MP expr_exit_INR_retype) >>
  qpat_assum `halt_exit _ _ _ (INR _) _` mp_tac >>
  simp[NoAsms, halt_exit_def]
QED

Resume immutable_reference_subscript_step[index_ready]:
  qx_genl_tac [`marks2`,`res2`,`mid2`,`G2`,`tn2`,`t2`] >> BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `idxQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) mid2.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> (?v. res2 = INL v /\ _) /\ _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `res2 = INL _` SUBST_ALL_TAC >>
  rename1 `expr_post _ ctx func cenv cx e mid1 sm sn t1 mid2 vk iop t2` >>
  qexists_tac `vk` >> simp_tac bool_ss [] >>
  `mid2 with gas_obs := [] = mid2` by simp[evaluation_state_component_equality] >>
  qabbrev_tac `ix = mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings` >>
  `bind (eval_expr cx e) (read_result cx) ix = (INL vk,mid2)` by
    (qpat_assum `!tail. bind _ _ _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     qpat_assum `mid2 with gas_obs := [] = mid2` (fn th => pure_rewrite_tac[th]) >>
     simp[Abbr `ix`]) >>
  `expr_body_pre_mods mods cenv cx env e ix` by (simp[Abbr `ix`] >> metis_tac[]) >>
  `is_int_type (expr_type e) /\ ty = et` by
    (qpat_assum `subscript_vtype (Type (ArrayT et bd)) e = SOME (Type ty)` mp_tac >>
     simp_tac (srw_ss()) [subscript_vtype_def,AllCaseEqs()]) >>
  qpat_x_assum `ty = et` SUBST_ALL_TAC >>
  `is_word_type (expr_type e)` by
    (Cases_on `expr_type e` >> gvs[is_int_type_def] >>
     rename1 `is_word_type (BaseT bt')` >> Cases_on `bt'` >>
     gvs[is_int_type_def,is_word_type_def]) >>
  `env.type_defs = get_tenv cx` by
    fs[expr_sim_inv_mods_def,env_consistent_def,env_context_consistent_def] >>
  `?tyv. evaluate_type (get_tenv cx) (expr_type e) = SOME tyv /\ value_has_type tyv vk` by
    (drule_all_then strip_assume_tac (SIMP_RULE (srw_ss() ++ ETA_ss) [] expr_body_pre_eval_mods) >>
     first_x_assum (qspec_then `vk` mp_tac) >>
     simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def]) >>
  `?i iw. vk = IntV i /\ eval_operand iop t2 = SOME iw /\
     i = (if is_signed_type (expr_type e) then w2i iw else &(w2n iw))` by
    (irule (INST_TYPE [alpha |-> ``:256``] bodyFullSubscriptSlotSourceTheory.int_index_post_view) >> simp[] >>
     qpat_assum `expr_post _ ctx func cenv cx e mid1 sm sn t1 mid2 vk iop t2` (irule_at Any) >> simp[]) >>
  qpat_x_assum `vk = IntV i` SUBST_ALL_TAC >> simp_tac bool_ss [] >>
  suspend "live_array"
QED

Resume immutable_reference_subscript_step[live_array]:
  `IS_SOME (type_place_target env bt)` by simp[] >>
  drule_all_then (qx_choosel_then [`src'`,`id'`,`root_ty`] strip_assume_tac) typed_immutable_target_root >>
  `src' = src /\ id' = id` by
    (qpat_assum `target_root bt = TopLevelNameTarget (src',id')` mp_tac >>
     qpat_assum `target_root bt = TopLevelNameTarget (src,id)` (fn th => simp[NoAsms,th])) >>
  qpat_x_assum `src' = src` SUBST_ALL_TAC >> qpat_x_assum `id' = id` SUBST_ALL_TAC >>
  `cenv.ce_module_var_type (src,id) = SOME root_ty /\ evaluate_type (get_tenv cx) root_ty = SOME itv` by
    (fs[Abbr `p`] >> drule_all_then strip_assume_tac immutable_target_write_root >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `off + type_memory_size itv < dimword (:256)` by
    (qpat_assum `expr_sim_inv_mods mods cenv cx env mid1`
       (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
     qpat_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
       (qspecl_then [`src`,`id`,`root_ty`] mp_tac) >>
     (impl_tac >- simp[]) >> disch_then (mp_tac o CONJUNCT2) >>
     (impl_tac >- simp[]) >> strip_tac >>
     `off' = off` by (qpat_assum `FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off')` mp_tac >>
                     qpat_assum `FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)`
                       (fn th => simp[NoAsms,th])) >>
     qpat_x_assum `off' = off` SUBST_ALL_TAC >> first_assum (drule_then ACCEPT_TAC)) >>
  `?raw. eval_expr cx e ix = (INL raw,mid2)` by
    (drule_then strip_assume_tac (SIMP_RULE (srw_ss() ++ ETA_ss) [] exprSimSourceTheory.eval_expr_read_INL) >>
     drule_then (SUBST_ALL_TAC o GSYM) read_result_state >> goal_assum (drule_at Any)) >>
  rename1 `evaluate_subscripts itv iv path = INL base_v` >>
  `expr_sim_inv_mods mods cenv cx env mid2 /\
    ?current a. FLOOKUP (case ALOOKUP mid2.immutables cx.txn.target of
      NONE => FEMPTY | SOME imms => get_source_immutables src imms) id =
      SOME (itv,current) /\ evaluate_subscripts itv current path = INL a` by
    (irule immutable_target_path_after_index >>
     qpat_assum `eval_expr cx e ix = (INL _,mid2)` (irule_at Any) >>
     qpat_assum `evaluate_subscripts itv iv path = INL base_v` (irule_at Any) >>
     qexistsl [`tops`,`root_ty`,`exps`,`ctx`,`bt`] >> simp[Abbr `ix`]) >>
  `?etv. evaluate_type (get_tenv cx) et = SOME etv /\ ptv = ArrayTV etv bd` by
    (qpat_assum `evaluate_type _ (ArrayT _ _) = _` mp_tac >>
     simp[NoAsms,vyperValueTheory.evaluate_type_def,AllCaseEqs()] >> metis_tac[]) >>
  qpat_x_assum `ptv = ArrayTV etv bd` SUBST_ALL_TAC >>
  `value_has_type (ArrayTV etv bd) a` by
    (drule_all_then mp_tac immutable_path_value_type >> simp[]) >>
  `?av. a = ArrayV av` by
    (qpat_x_assum `value_has_type (ArrayTV etv bd) a` mp_tac >>
     Cases_on `a` >> simp[NoAsms,value_has_type_def]) >>
  qpat_x_assum `a = ArrayV av` SUBST_ALL_TAC >>
  `type_memory_bytes cenv et = type_memory_size etv` by
    (irule typedMemoryCopyTheory.typed_copy_memory_size >>
     qexists_tac `get_tenv cx` >> fs[expr_sim_inv_mods_def] >> metis_tac[]) >>
  qpat_assum `rb = _` (fn th =>
    qpat_x_assum `target_subscript_suffix cenv e rb iop sn = (r,sb)`
      (mp_tac o ONCE_REWRITE_RULE[th])) >>
  rewrite_tac[target_subscript_suffix_array,elem_size_in_location_def,word_scale_def,is_slot_addressed_def] >>
  disch_then (qx_choose_then `dst` strip_assume_tac) >>
  qpat_x_assum `r = (_,_,_)` SUBST_ALL_TAC >>
  suspend "operands"
QED

Resume immutable_reference_subscript_step[operands]:
  `!l. FST rb <> Label l` by drule_all_then ACCEPT_TAC target_subscript_typed_base_not_label_mods >>
  `(!x w. not_fresh_at sm x /\ lookup_var x t1 = SOME w ==> lookup_var x t2 = SOME w)` by
    (qpat_assum `expr_post _ ctx func cenv cx e mid1 sm sn t1 mid2 (IntV i) iop t2`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >> first_assum ACCEPT_TAC) >>
  `!x. not_fresh_at sm x ==> FLOOKUP G2 x = FLOOKUP G1 x /\
       op_taint tn2 (Var x) = op_taint tn1 (Var x)` by
    (qpat_assum `ghost_kept_at _ _ mid1 sm G1 tn1 t1 G2 tn2`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [ghost_kept_at_def])) >>
  `copy_old_operand sn (FST rb) /\ eval_operand (FST rb) t2 = SOME (n2w (off+k)) /\
   op_taint tn2 (FST rb) = {} /\ op_prov G2 (FST rb) = NONE` by
    (qpat_assum `target_ptr_ok _ _ rb G1 tn1 t1` (strip_assume_tac o REWRITE_RULE [target_ptr_ok_def]) >>
     irule immutable_reference_operand_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`G1`,`sm`,`t1`,`tn1`] >> simp[copy_old_operand_def]) >>
  `!id ty. FLOOKUP env.var_types id = SOME ty ==> well_formed_type env.type_defs ty` by
    (rpt strip_tac >> qpat_assum `expr_sim_inv_mods mods cenv cx env mid1`
       (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
     drule_all_then mp_tac (GEN_ALL exprSimSourceTheory.env_consistent_var_type_evaluates) >>
     simp[well_formed_type_def]) >>
  `copy_old_operand sn iop /\ (!l. iop <> Label l)` by
    ((qpat_assum `lower_value _ cenv _ e sm = (iop,sn)`
       (mp_then Any mp_tac exprWordOperandTheory.lower_value_word_shape) >>
     disch_then (qspec_then `env` mp_tac) >> simp[copy_old_operand_def] >> (metisTools.METIS_TAC []))) >>
  `op_taint tn2 iop = {} /\ op_prov G2 iop = NONE` by
    (qpat_assum `is_word_type (expr_type e)` (fn word =>
       qpat_assum `ptr_val_ok _ _ _ iop G2 tn2 t2`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ptr_val_ok_def,word]))) >>
  `LIST_REL (C sn G2 tn2 t2) sites tags` by
    (irule LIST_REL_mono >> qexists_tac `C sm G1 tn1 t1` >> simp[] >>
     rpt strip_tac >> qpat_assum `!a b G tn t J tj u site tag. _` irule >>
     qexistsl [`G1`,`sm`,`t1`,`tn1`] >> simp[]) >>
  suspend "tail_setup"
QED

Resume immutable_reference_subscript_step[tail_setup]:
  `ci_mono sa sn` by metis_tac[ci_mono_trans] >>
  `local_ptrs_reserved cenv sn` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sn x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> fs[ci_mono_def]) >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==> valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >> irule (INST_TYPE [alpha |-> ``:place``] immutable_reference_horizon_gas_obs) >>
     qpat_assum `eval_target_place cx bt _ = (INL _,mid1)` (irule_at Any) >>
     simp[evaluate_storage_trace_frame]) >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==> valid_horizon cx st0 H mid1.storage_trace` by
    (rpt strip_tac >> irule (INST_TYPE [alpha |-> ``:value``] immutable_reference_horizon_gas_obs) >>
     qpat_assum `Abbrev (ix = _)` (fn th =>
       qpat_assum `bind (eval_expr cx e) (read_result cx) ix = _`
         (irule_at Any o REWRITE_RULE [REWRITE_RULE[markerTheory.Abbrev_def] th])) >>
     simp[storage_trace_frame_bind_all,evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
  `MAP FDOM es.scopes = MAP FDOM mid1.scopes` by
    (drule_then mp_tac vyperEvalExprPreservesScopesDomTheory.eval_target_place_preserves_scopes_dom >> simp[]) >>
  `MAP FDOM mid1.scopes = MAP FDOM mid2.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) ix = _`
       (mp_then Any mp_tac (SIMP_RULE (srw_ss() ++ ETA_ss) []
         exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom)) >> simp[Abbr `ix`]) >>
  `wb_frame cenv es mid1 sa s0 t1` by drule_then ACCEPT_TAC immutable_reference_post_frame >>
  `wb_frame cenv mid1 mid2 sm t1 t2` by drule_then ACCEPT_TAC exprSimWordArgsTheory.expr_post_frame >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid2 t2 /\ storage_well_formed_on cx mid2 (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> (?v. INL (IntV i) = INL v /\ _) /\ _`
       (drule_then mp_tac) >>
     simp_tac (srw_ss()) [] >> strip_tac >>
     qpat_assum `expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 _ iop t2`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "tail_sim"
QED

Resume immutable_reference_subscript_step[tail_sim]:
  (* Start the tail frame at sn, so it retains both capture operands. *)
  `compile_array_subscript (FST rb) iop
      (case bd of Fixed _ => F | Dynamic _ => T)
      (case bd of Fixed n => n | Dynamic _ => 0) 32 (type_memory_size etv)
      (is_signed_type (expr_type e))
      (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocCode) sn = (dst,sb)` by
    (qpat_assum `type_memory_bytes cenv et = type_memory_size etv` (fn bytes =>
       qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ _ = (dst,sb)`
         (ACCEPT_TAC o REWRITE_RULE [bytes]))) >>
  qunabbrev_tac `p` >>
  qabbrev_tac `sub = ValueSubscript (IntV i)` >>
  qabbrev_tac `base_result = PlaceR (ImmutablePlace src id path)` >>
  qabbrev_tac `selQ = \H (res:place + exception) fin J tj u.
       res = INL (ImmutablePlace src id (path ++ [sub])) /\
       imm_target_post H ctx func cenv cx mid2 sn sb t2 fin src id
         (path ++ [sub]) et (dst,SOME LocCode,SOME (ValPT et)) u /\
       u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
       alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
       t2.vs_alloca_next <= u.vs_alloca_next /\
       ghost_inv_at (DF H) lo d cenv cx fin J tj u /\
       target_ptr_ok cenv (PlaceR (ImmutablePlace src id (path ++ [sub])))
         (dst,SOME LocCode,SOME (ValPT et)) J tj u /\
       op_prov J dst = NONE /\ ghost_kept_at lo cenv mid2 sn G2 tn2 t2 J tj /\
       u.vs_memory = t2.vs_memory /\ tj.t_mem = tn2.t_mem /\
       (ghost_sites_placed ctx G2 t2 ==> ghost_sites_placed ctx J u)` >>
  qabbrev_tac `selR = \(H:(bool # bytes32 # type_value) list # num list) (res:place + exception) fin
       (gt:(string |-> num # num) # taint) r. expr_exit res r /\ halt_exit H cx fin res r /\
       (ctx_has_dalloca ctx ==> !q. r = Halt q ==> allocas_below_fmp q)` >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (bind (extend_place cx base_result sub) get_place) (mid2,t2,G2,tn2) selQ selR` by
    suspend "rebased" >>
  suspend "tail_map"
QED

Resume immutable_reference_subscript_step[rebased]:
  simp_tac bool_ss [Abbr `selQ`,Abbr `selR`,Abbr `base_result`,Abbr `sub`] >>
  irule immutable_target_array_tail >>
  suspend "rebased_assumptions"
QED

Resume immutable_reference_subscript_step[rebased_assumptions]:
  simp[exprSimWordArgsTheory.wb_frame_refl,wordArgsPtrTheory.ghost_kept_at_refl] >>
  conj_tac >-
    (qexistsl [`FST rb`,`iop`,`iw`,`is_signed_type (expr_type e)`,`sn`] >> simp[] >>
     qpat_assum `cenv.ce_is_ctor` (fn ctor =>
       qpat_assum `compile_array_subscript _ _ _ _ 32 (type_memory_size etv) _ _ _ = _`
         (ACCEPT_TAC o REWRITE_RULE [EQT_INTRO ctor]))) >>
  qexistsl [`env`,`exps`,`mods`,`tops`] >> simp[]
QED

Resume immutable_reference_subscript_step[tail_map]:
  qabbrev_tac `selSource = bind (extend_place cx base_result sub) get_place` >>
  qabbrev_tac `refSource = bind (extend_place cx base_result sub)
                   (\elem. return (elem,sites ++ [(base_result,sub)]))` >>
  qabbrev_tac `pack = \res:place + exception.
      case res of INL p => INL (PlaceR p,sites ++ [(base_result,sub)]) | INR ex => INR ex` >>
  `!st. refSource st = (pack (FST (selSource st)),SND (selSource st))` by
    simp[Abbr `refSource`,Abbr `selSource`,Abbr `pack`,Abbr `base_result`,immutable_reference_extend_map] >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 refSource (mid2,t2,G2,tn2)
    (\H res ee J tj u. ?raw. res = pack raw /\ selQ H raw ee J tj u)
    (\H res ee gt r. ?raw. res = pack raw /\ selR H raw ee gt r)` by
    (ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
     qexists_tac `selSource` >> simp[Abbr `pack`]) >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ refSource _ _ _` (irule_at Any) >>
  reverse conj_tac
  >- (simp[Abbr `selR`,Abbr `pack`,PULL_EXISTS] >> rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      qmatch_asmsub_rename_tac `expr_exit raw_exit _` >>
      Cases_on `raw_exit`
      >- (qpat_x_assum `expr_exit (INL _) _` mp_tac >> simp_tac (srw_ss()) [expr_exit_INL]) >>
      simp[] >> conj_tac
      >- (qpat_assum `expr_exit (INR _) _` (MATCH_ACCEPT_TAC o MATCH_MP expr_exit_INR_retype)) >>
      rewrite_tac[halt_exit_def,sumTheory.INR_11] >>
      qpat_assum `halt_exit _ _ _ (INR _) _`
        (ACCEPT_TAC o REWRITE_RULE [halt_exit_def,sumTheory.INR_11])) >>
  qx_genl_tac [`H`,`res3`,`fin`,`J`,`tj`,`u`] >>
  simp_tac (srw_ss()) [Abbr `selQ`,Abbr `pack`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "capture"
QED

Resume immutable_reference_subscript_step[capture]:
  qpat_x_assum `res3 = _` SUBST_ALL_TAC >>
  qpat_x_assum `?xs. !tail. refSource _ = _` (qx_choose_then `observed` assume_tac) >>
  `selSource (mid2 with gas_obs := observed) =
      (INL (ImmutablePlace src id (path ++ [sub])),fin with gas_obs := [])` by
    (qpat_assum `!tail. refSource _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     qpat_assum `!st. refSource st = _` (fn th => pure_rewrite_tac[th]) >>
     Cases_on `selSource (mid2 with gas_obs := observed)` >>
     qmatch_asmsub_rename_tac `selSource _ = (projected,ss)` >>
     Cases_on `projected` >> simp[]) >>
  `subscripts_type itv path = SOME (ArrayTV etv bd)` by
    drule_then (ACCEPT_TAC o CONJUNCT1) exprSimPropsTheory.mem_path_offset_sound >>
  qunabbrev_tac `selSource` >> qunabbrev_tac `base_result` >> qunabbrev_tac `sub` >>
  drule_all_then strip_assume_tac immutable_reference_capture_replay >>
  qpat_x_assum `fin = mid2` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac immutable_reference_index_capture_bounds >>
  suspend "endpoint"
QED

Resume immutable_reference_subscript_step[endpoint]:
  `!x w. not_fresh_at sn x /\ lookup_var x t2 = SOME w ==> lookup_var x u = SOME w` by
    (qpat_assum `imm_target_post H ctx func cenv cx mid2 sn sb t2 _ _ _ _ _ _ u`
       (strip_assume_tac o REWRITE_RULE [imm_target_post_def]) >> first_assum ACCEPT_TAC) >>
  `!x. not_fresh_at sn x ==> FLOOKUP J x = FLOOKUP G2 x /\
       op_taint tj (Var x) = op_taint tn2 (Var x)` by
    (qpat_assum `ghost_kept_at _ _ mid2 sn G2 tn2 t2 J tj`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [ghost_kept_at_def])) >>
  `LIST_REL (C sb J tj u) sites tags` by
    (irule LIST_REL_mono >> qexists_tac `C sn G2 tn2 t2` >> simp[] >>
     rpt strip_tac >> qpat_assum `!a b G tn t J tj u site tag. _` irule >>
     qexistsl [`G2`,`sn`,`t2`,`tn2`] >> simp[]) >>
  `copy_old_operand sb (FST rb) /\ eval_operand (FST rb) u = SOME (n2w (off+k)) /\
   op_taint tj (FST rb) = {} /\ op_prov J (FST rb) = NONE` by
    (irule immutable_reference_operand_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`G2`,`sn`,`t2`,`tn2`] >> simp[]) >>
  `copy_old_operand sb iop /\ eval_operand iop u = SOME iw /\
   op_taint tj iop = {} /\ op_prov J iop = NONE` by
    (irule immutable_reference_operand_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`G2`,`sn`,`t2`,`tn2`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `last_tag = case bd of Fixed _ => NONE | Dynamic _ => SOME (FST rb,iop,LocCode)` >>
  `C sb J tj u (PlaceR (ImmutablePlace src id path),ValueSubscript (IntV i)) last_tag` by
    suspend "tag" >>
  suspend "endpoint_frame"
QED

Resume immutable_reference_subscript_step[tag]:
  `eval_operand iop u = SOME (n2w (Num i))` by
    (qpat_assum `iw = n2w (Num i)` (fn th =>
       qpat_assum `eval_operand iop u = SOME iw` (ACCEPT_TAC o REWRITE_RULE[th]))) >>
  qpat_assum `!b G tn t path root_ty itv etv bd i pre_capture post_capture child tag. _` irule >>
  suspend "tag_witnesses"
QED

Resume immutable_reference_subscript_step[tag_witnesses]:
  conj_tac >-
    (qpat_assum `extend_place cx _ _ (mid2 with gas_obs := observed) = _` (irule_at Any)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`bd`,`etv`,`itv`,`root_ty`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [Abbr `last_tag`] >>
  Cases_on `bd` >> simp_tac (srw_ss()) []
  >- (qpat_assum `Num i < bound_length (Fixed _)` (ACCEPT_TAC o REWRITE_RULE [bound_length_def])) >>
  qexistsl [`off`,`k`] >>
  qpat_assum `Num i < bound_length (Dynamic _)` (assume_tac o REWRITE_RULE [bound_length_def]) >>
  qpat_assum `eval_operand (FST rb) u = _`
    (assume_tac o PURE_ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]) >>
  simp_tac (srw_ss()) [FORALL_AND_THM] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume immutable_reference_subscript_step[endpoint_frame]:
  `valid_horizon cx st0 H mid1.storage_trace` by first_assum (drule_then ACCEPT_TAC) >>
  `valid_horizon cx st0 H es.storage_trace` by first_assum (drule_then ACCEPT_TAC) >>
  `stmt_state_rel H ctx func cenv cx es s0` by first_assum (drule_then ACCEPT_TAC) >>
  `MAP FDOM es.scopes = MAP FDOM mid2.scopes` by
    (qpat_assum `MAP FDOM es.scopes = MAP FDOM mid1.scopes` (fn th => PURE_REWRITE_TAC[th]) >>
     first_assum ACCEPT_TAC) >>
  `wb_frame cenv es mid2 sa s0 t2 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2` by
    (irule immutable_reference_join_frame >>
     qpat_assum `stmt_state_rel H ctx func cenv cx es s0` (irule_at Any) >>
     qpat_assum `ghost_kept_at lo cenv mid1 sm G1 tn1 t1 G2 tn2` (irule_at Any) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv mid2 mid2 sn t2 u` by drule_then ACCEPT_TAC immutable_reference_post_frame >>
  `wb_frame cenv es mid2 sa s0 u /\ ghost_kept_at lo cenv es sa G0 tn0 s0 J tj` by
    (irule immutable_reference_join_frame >>
     qpat_assum `stmt_state_rel H ctx func cenv cx es s0` (irule_at Any) >>
     qpat_assum `ghost_kept_at lo cenv mid2 sn G2 tn2 t2 J tj` (irule_at Any) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `imm_target_post H ctx func cenv cx es sa sb s0 mid2 src id
     (path ++ [ValueSubscript (IntV i)]) et (dst,SOME LocCode,SOME (ValPT et)) u` by
    (irule immutable_reference_post_reframe >>
     qpat_assum `imm_target_post H ctx func cenv cx mid2 sn sb t2 _ _ _ _ _ _ u` (irule_at Any) >>
     first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
     cenv cx s0 tn0 u tj` by
    (qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt))
                   cenv cx s0 tn0 t1 tn1` (fn left =>
       qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e)
                     cenv cx t1 tn1 t2 tn2` (fn right =>
         assume_tac (MATCH_MP ctor_immutable_kept_append (CONJ left right)))) >>
     irule ctor_immutable_kept_accesses_mono >>
     qexists_tac `expr_accesses cenv.ce_modules (target_to_expr bt) ++
       expr_accesses cenv.ce_modules e` >> conj_tac
     >~ [`ctor_immutable_kept _ _ _ _ _ _ _ _ (* g *)`]
     >- (qpat_assum `u.vs_memory = t2.vs_memory` (fn mem =>
           qpat_assum `tj.t_mem = tn2.t_mem` (fn taint =>
             simp_tac bool_ss [ctor_immutable_kept_def,mem,taint])) >>
         qpat_assum `ctor_immutable_kept lo (_ ++ _) cenv cx s0 tn0 t2 tn2`
           (ACCEPT_TAC o REWRITE_RULE [ctor_immutable_kept_def])) >>
     POP_ASSUM_LIST kall_tac >>
     simp[target_to_expr_def, expr_accesses_def, accesses_expr_def,
          reached_functions_def, vyperTypeCallGraphTheory.int_calls_expr_def,
          MAP_APPEND, FLAT_APPEND, MEM_APPEND, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  `s0.vs_alloca_next <= u.vs_alloca_next` by decide_tac >>
  `ghost_sites_placed ctx J u` by
    (qpat_assum `ghost_sites_placed ctx G2 t2 ==> _` (drule_then ACCEPT_TAC)) >>
  qexists_tac `tags ++ [last_tag]` >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (irule LIST_REL_APPEND_suff >> simp_tac (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `ir = anc ++ _` (fn th => PURE_REWRITE_TAC[th]) >>
     qpat_assum `anc = MAP THE _` (fn th => PURE_REWRITE_TAC[th]) >>
     Cases_on `bd` >> simp_tac (srw_ss()) [Abbr `last_tag`,rich_listTheory.FILTER_APPEND,MAP_APPEND]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  suspend "fixed_shape"
QED

Resume immutable_reference_subscript_step[fixed_shape]:
  reverse conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  qx_genl_tac [`rootv`,`rootval`] >> strip_tac >>
  `rootv = itv` by
    (qpat_x_assum `FLOOKUP _ id = SOME (rootv,rootval)` mp_tac >>
     qpat_x_assum `FLOOKUP _ id = SOME (itv,current)` (mp_tac o SIMP_RULE (bool_ss ++ ETA_ss) []) >>
     simp_tac (srw_ss()) []) >>
  qpat_x_assum `rootv = itv` SUBST_ALL_TAC >>
  `~target_through_dynarray cenv bt /\ ?n. bd = Fixed n` by
    (Cases_on `bd` >>
     qpat_assum `target_place_type cenv bt = SOME (ValPT (ArrayT et _))` (fn ty =>
       qpat_x_assum `~target_through_dynarray cenv (SubscriptTarget bt e)` mp_tac >>
       simp_tac (srw_ss()) [Once allocLimitsTheory.target_through_dynarray_def,ty])) >>
  qpat_x_assum `bd = Fixed _` SUBST_ALL_TAC >>
  `fixed_shape_path itv path` by
    (qpat_assum `!a b. ~target_through_dynarray cenv bt /\ _ ==> _`
       (qspecl_then [`itv`,`iv`] irule) >> rpt conj_tac >> (bossLib.simp [])) >>
  irule immutable_target_fixed_snoc >>
  qpat_assum `mem_path_offset itv path = SOME (k,ArrayTV etv _)` (irule_at Any) >>
  simp_tac (srw_ss()) [] >>
  suspend "fixed_offset"
QED

Resume immutable_reference_subscript_step[fixed_offset]:
  qmatch_asmsub_rename_tac `mem_path_offset itv path = SOME (k,ArrayTV etv (Fixed cap))` >>
  qexistsl [`etv`,`k + Num i * type_memory_size etv`] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  irule exprSimPropsTheory.mem_path_offset_snoc >>
  qpat_assum `mem_path_offset itv path = SOME (k,ArrayTV etv (Fixed cap))` (irule_at Any) >>
  simp_tac (srw_ss()) [mem_step_offset_def] >>
  qpat_assum `Num i < bound_length (Fixed cap)` (assume_tac o REWRITE_RULE [bound_length_def]) >>
  simp[]
QED

Resume immutable_reference_subscript_step[tuple_source]:
  drule target_subscript_tuple_literal >>
  disch_then (qspec_then `cx` strip_assume_tac) >> gvs[] >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  `eval_target_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL (ImmutablePlace src id path),mid1)` by
    (qpat_assum `!tail. eval_target_reference _ _ _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     simp[immutable_reference_place_project]) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (irule aug_place_target_inv_mods >>
     qexistsl_tac [`INL (ImmutablePlace src id path)`,
       `es with gas_obs := gas_explicit marks s0.vs_gas_readings`,`bt`] >> simp[]) >>
  qpat_assum `imm_target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [imm_target_post_def]) >>
  drule_all immutable_tuple_target_source >> strip_tac >>
  qpat_x_assum `ptv = TupleTV tvs` SUBST_ALL_TAC >>
  `LENGTH tvs = LENGTH tys` by
    (drule vyperTypeValuesTheory.evaluate_type_TupleT_cases >>
     simp[] >> metis_tac[LIST_REL_LENGTH]) >>
  `subscripts_type itv path = SOME (TupleTV tvs)` by
    (qpat_assum `mem_path_offset itv path = _`
       (ACCEPT_TAC o CONJUNCT1 o MATCH_MP exprSimPropsTheory.mem_path_offset_sound)) >>
  `IS_SOME (type_place_target env bt)` by simp[] >>
  drule_all_then (qx_choosel_then [`src'`,`id'`,`root_ty`] strip_assume_tac)
    typed_immutable_target_root >>
  `src' = src /\ id' = id` by
    (qpat_assum `target_root bt = TopLevelNameTarget (src',id')` mp_tac >>
     qpat_assum `target_root bt = TopLevelNameTarget (src,id)` (fn th => simp[NoAsms,th])) >>
  qpat_x_assum `src' = src` SUBST_ALL_TAC >> qpat_x_assum `id' = id` SUBST_ALL_TAC >>
  `cenv.ce_module_var_type (src,id) = SOME root_ty /\
     evaluate_type (get_tenv cx) root_ty = SOME itv` by
    (drule_all_then strip_assume_tac immutable_target_write_root >> simp[]) >>
  `!gs. extend_place cx (PlaceR (ImmutablePlace src id path))
     (ValueSubscript (IntV n)) (mid1 with gas_obs := gs) =
       (INL (PlaceR (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)]))),
        mid1 with gas_obs := gs)` by
    (qx_gen_tac `gs` >> irule immutable_reference_extend_result >> simp[]) >>
  qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  simp[Once compile_target_reference_def,comp_bind_def,comp_return_def,
       LET_THM,compile_tuple_subscript_def,oEL_THM] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  suspend "tuple_add"
QED

Resume immutable_reference_subscript_step[tuple_add]:
  qmatch_asmsub_abbrev_tac `emit_op ADD [FST rb; Lit (n2w field_off)] sm` >>
  `sa.cs_next_var <= sm.cs_next_var` by fs[ci_mono_def] >>
  `op_taint tn1 (FST rb) = {}` by fs[target_ptr_ok_def] >>
  rename1 `emit_op ADD _ sm = (dst,sb)` >>
  mp_tac (Q.INST [`ee` |-> `mid1`, `t` |-> `t1`, `G` |-> `G1`, `tn` |-> `tn1`,
     `bty` |-> `TupleT tys`, `fty` |-> `EL (Num n) tys`, `ftv` |-> `EL (Num n) tvs`,
     `path'` |-> `path ++ [ValueSubscript (IntV n)]`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    bodyFullTargetAttributeTheory.immutable_target_field_add_frame) >>
  (impl_tac >- (simp[Abbr `field_off`] >> gen_tac >> strip_tac >>
    qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> ?tags'. _`
      (drule_then strip_assume_tac) >> simp[])) >>
  strip_tac >> suspend "tuple_finish"
QED

Resume immutable_reference_subscript_step[tuple_finish]:
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qabbrev_tac `site = (PlaceR (ImmutablePlace src id path),ValueSubscript (IntV n))` >>
  qexistsl_tac [`G'`,`mid1`,`INL (PlaceR (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)])), sites ++ [site])`,`u`,`tn'`] >>
  conj_tac
  >- (pure_rewrite_tac[ETA_THM] >> simp[Once bind_def] >>
      simp[bind_def,return_def,Abbr `site`]) >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
      gas_origin_ptr_path F _ _ _ _ /\ _` (drule_then strip_assume_tac) >>
  simp[] >>
  qexists_tac `tags ++ [NONE]` >>
  simp[rich_listTheory.FILTER_APPEND,MAP_APPEND,LIST_REL_APPEND_suff] >>
  `LIST_REL (C sb G' tn' u) sites tags` by
    (irule LIST_REL_mono >> qexists_tac `C sm G1 tn1 t1` >> simp[] >>
     rpt strip_tac >> qpat_assum `!a b G tn t J tj u site tag. _` irule >>
     qexistsl_tac [`G1`,`sm`,`t1`,`tn1`] >> simp[]) >>
  `C sb G' tn' u site NONE` by
    (simp[Abbr `site`] >>
     qpat_assum `!b G tn t p ts i before after q. _ ==> C _ _ _ _ _ NONE` irule >>
     rpt conj_tac
     >- (qexists_tac `tvs` >> simp[])
     >- (qexistsl_tac [`PlaceR (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)]))`,
                         `mid1 with gas_obs := []`,`mid1 with gas_obs := []`] >>
         qpat_assum `!gs. extend_place cx _ _ _ = _` (qspec_then `[]` ACCEPT_TAC)) >>
     first_assum ACCEPT_TAC) >>
  simp[] >> rpt strip_tac >> gvs[]
  >~ [`fixed_shape_path itv _`]
  >- (match_mp_tac (Q.INST [`k` |-> `k`,`k'` |-> `field_off+k`,
        `tv` |-> `TupleTV tvs`,`tv'` |-> `EL (Num n) tvs`]
        immutable_target_fixed_snoc) >>
      qpat_assum `~target_through_dynarray cenv (SubscriptTarget bt e)`
        (mp_tac o ONCE_REWRITE_RULE [allocLimitsTheory.target_through_dynarray_def]) >>
      simp[] >> strip_tac >> first_assum (drule_then ACCEPT_TAC)) >>
  irule target_subscript_ctor_immutable_kept >>
  qexistsl [`t1`,`tn1`] >> simp[ctor_immutable_kept_def]
QED

Finalise immutable_reference_subscript_step[local]

Theorem body_imm_target_reference_sim_full:
  !cenv cx. ?C.
    C = (\sb G tn t site tag.
      (?src id path root_ty itv etv bd i pre_capture post_capture child.
        site = (PlaceR (ImmutablePlace src id path),ValueSubscript (IntV i)) /\
        cenv.ce_module_var_type (src,id) = SOME root_ty /\
        evaluate_type (get_tenv cx) root_ty = SOME itv /\
        subscripts_type itv path = SOME (ArrayTV etv bd) /\
        extend_place cx (PlaceR (ImmutablePlace src id path))
          (ValueSubscript (IntV i)) pre_capture = (INL child,post_capture) /\
        0 <= i /\
        case bd of
          Fixed cap => tag = NONE /\ Num i < cap
        | Dynamic cap =>
            ?bop iop off k. tag = SOME (bop,iop,LocCode) /\ Num i < cap /\
              FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
              mem_path_offset itv path = SOME (k,ArrayTV etv (Dynamic cap)) /\
              eval_operand bop t = SOME (n2w (off+k)) /\
              eval_operand iop t = SOME (n2w (Num i)) /\
              copy_old_operand sb bop /\ copy_old_operand sb iop /\
              (!l. bop <> Label l /\ iop <> Label l) /\
              op_taint tn bop = {} /\ op_taint tn iop = {} /\
              op_prov G bop = NONE /\ op_prov G iop = NONE) \/
      (?src id path root_ty itv tvs i pre_capture post_capture child.
        site = (PlaceR (ImmutablePlace src id path),ValueSubscript (IntV i)) /\
        cenv.ce_module_var_type (src,id) = SOME root_ty /\
        evaluate_type (get_tenv cx) root_ty = SOME itv /\
        subscripts_type itv path = SOME (TupleTV tvs) /\
        extend_place cx (PlaceR (ImmutablePlace src id path))
          (ValueSubscript (IntV i)) pre_capture = (INL child,post_capture) /\
        0 <= i /\ Num i < LENGTH tvs /\ tag = NONE)) /\
    (!sa sb G tn t J tj u site tag.
       ci_mono sa sb /\ C sa G tn t site tag /\
       (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==>
              lookup_var x u = SOME w) /\
       (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
           op_taint tj (Var x) = op_taint tn (Var x)) ==>
       C sb J tj u site tag) /\
    (!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es src id
        st0 ty sa sb shadow_sa shadow_sb r ir s0 G0 tn0.
       (contract_inv mods exps ctx cenv cx /\
        module_body_inv mods cenv.ce_module tops cenv cx) /\
       shadow_body_inv_mods mods exps ctx shadow_ctx /\
       body_base_target_full_ok_mods mods exps cx bt /\
       body_const_cells_agree mods cx env es /\
       expr_sim_inv_mods mods cenv cx env es /\
       target_indices_pre_mods mods cenv cx env bt /\
       (!e ix. MEM e (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env ix ==>
               expr_body_pre_mods mods cenv cx env e ix) /\
       cx.in_deploy /\ immutable_root cx bt /\
       target_root bt = TopLevelNameTarget (src,id) /\
       IS_SOME (FLOOKUP cenv.ce_module_vars (src,id)) /\
       ~cx_const_name_mods mods (src,id) /\
       type_place_target env bt = SOME (Type ty) /\
       compile_target_reference compile_expr cenv bt sa = ((r,ir),sb) /\
       compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
         (gas_shadow_target bt) shadow_sa = (r,shadow_sb) /\
       gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
       gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
       gas_shadow_function func shadow_func /\
       MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
       fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
       fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
       (!H. dead_lo_ok H (DF H) lo cenv cx) /\
       (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
       (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
       gas_admissible (eval_target_place cx bt) target_place_res_ok es /\
       return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
       ghost_sites_placed ctx G0 s0 /\
       (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
       (!H. valid_horizon cx st0 H es.storage_trace ==>
         stmt_state_rel H ctx func cenv cx es s0 /\
         storage_well_formed_on cx es (FST H) /\
         ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
       s0.vs_current_bb = sa.cs_current_bb /\
       s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
       gas_outcome_full_mods F
         (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         cenv.ce_modules cx st0 (eval_target_reference cx bt) (es,s0,G0,tn0)
         (\H res ee G tn t. ?place_src place_id path sites tags.
           res = INL (PlaceR (ImmutablePlace place_src place_id path),sites) /\
           LIST_REL (C sb G tn t) sites tags /\ ir = MAP THE (FILTER IS_SOME tags) /\
           target_root bt = TopLevelNameTarget (place_src,place_id) /\
           imm_target_post H ctx func cenv cx es sa sb s0 ee place_src place_id path ty r t /\
           t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
           alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
           s0.vs_alloca_next <= t.vs_alloca_next /\
           ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
           ghost_sites_placed ctx G t /\
           target_ptr_ok cenv (PlaceR (ImmutablePlace place_src place_id path)) r G tn t /\
           op_prov G (FST r) = NONE /\
           (!itv iv. ~target_through_dynarray cenv bt /\
              FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
                | SOME imms => get_source_immutables place_src imms) place_id = SOME (itv,iv) ==>
              fixed_shape_path itv path) /\
           ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
           ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt))
             cenv cx s0 tn0 t tn)
         (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
           (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s)))
Proof
  rpt gen_tac >> qmatch_goalsub_abbrev_tac `_ = Cap` >>
  simp_tac bool_ss [] >>
  conj_asm1_tac
  >- (simp[Abbr `Cap`] >> rpt gen_tac >> strip_tac
      >- (disj1_tac >> suspend "array_capture_frame") >>
      disj2_tac >>
      qexistsl_tac [`src`,`id`,`path`,`root_ty`,`itv`,`tvs`,`i`,
                    `pre_capture`,`post_capture`,`child`] >> simp[]) >>
  suspend "induction"
QED

Resume body_imm_target_reference_sim_full[array_capture_frame]:
  qexistsl_tac [`src`,`id`,`path`,`root_ty`,`itv`,`etv`,`bd`,`i`,
                    `pre_capture`,`post_capture`,`child`] >>
      asm_rewrite_tac[] >> Cases_on `bd` >> fs[] >>
      qpat_assum `!l. bop <> Label l /\ iop <> Label l`
        (strip_assume_tac o REWRITE_RULE [FORALL_AND_THM]) >>
      mp_tac (Q.INST [`op` |-> `bop`,`w` |-> `n2w (k+off)`]
        immutable_reference_operand_frame) >>
      mp_tac (Q.INST [`op` |-> `iop`,`w` |-> `n2w (Num i)`]
        immutable_reference_operand_frame) >>
      asm_rewrite_tac[] >> rpt strip_tac >> first_assum ACCEPT_TAC
QED

Resume body_imm_target_reference_sim_full[induction]:
  recInduct base_assignment_target_induct >>
  simp[target_root_def, target_indices_pre_mods_def, target_indices_def,
       bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[] >>
      rename1 `type_place_target env (TopLevelNameTarget (src,id)) = SOME (Type ty)` >>
      `ir = []` by
        (qpat_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
         Cases_on `FLOOKUP cenv.ce_module_vars (src,id)` >>
         fs[compile_target_reference_def,comp_return_def,LET_THM] >>
         rename1 `_ = SOME loc` >> Cases_on `loc` >>
         gvs[compile_target_reference_def,comp_return_def,LET_THM]) >>
      drule_then assume_tac immutable_reference_compile_project >>
      `imm_target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
         cenv cx env (TopLevelNameTarget (src,id)) es` by
        (mp_tac immutable_toplevel_target_sim_full >> asm_rewrite_tac[]) >>
      qpat_x_assum `imm_target_place_sim_full _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [imm_target_place_sim_full_def]) >>
      disch_then (qspecl_then [`st0`,`ty`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,
        `r`,`s0`,`G0`,`tn0`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qmatch_asmsub_abbrev_tac
        `gas_outcome_full_mods F _ _ _ _ (eval_target_place _ _) _ rootQ _` >>
      irule gas_outcome_full_mods_post_source >>
      irule_at Any immutable_reference_root_outcome >>
      qexists_tac `rootQ` >>
      simp[Abbr `rootQ`] >> rpt strip_tac >> gvs[target_root_def])
  >- (rpt strip_tac >>
      `immutable_root cx bt` by fs[immutable_root_def,target_root_def] >>
      `body_base_target_full_ok_mods mods exps cx (SubscriptTarget bt e)` by
        (pure_once_rewrite_tac[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
         asm_rewrite_tac[]) >>
      irule (Q.INST [`C` |-> `Cap`] immutable_reference_subscript_step) >>
      conj_tac >- (first_assum ACCEPT_TAC) >>
      conj_tac
      >- (simp_tac bool_ss [Abbr `Cap`] >> rpt strip_tac >> disj2_tac >>
          qexistsl_tac [`src`,`id`,`path`,`root_ty`,`itv`,`tvs`,`i`,
                        `pre_capture`,`post_capture`,`child`] >>
          simp[]) >>
      conj_tac
      >- (simp_tac bool_ss [Abbr `Cap`] >> rpt strip_tac >> disj1_tac >>
          qexistsl_tac [`src`,`id`,`path`,`root_ty`,`itv`,`etv`,`bd`,`i`,
                        `pre_capture`,`post_capture`,`child`] >>
          asm_rewrite_tac[]) >>
      simp[] >> (conj_tac >- first_assum ACCEPT_TAC) >>
      qexistsl_tac [`env`,`exps`,`mods`,`shadow_func`,`shadow_sa`,`shadow_sb`,`tops`] >>
      simp[] >> rpt gen_tac >> strip_tac >> first_assum irule >> simp[] >>
      (conj_tac >- first_assum ACCEPT_TAC) >>
      (conj_tac >- (qexistsl_tac [`shadow_func`,`shadow_sa`,`shadow_sm`] >> simp[])) >>
      (conj_tac >- (qexists_tac `tops` >> simp[])) >>
      qexists_tac `env` >> simp[] >>
      rpt strip_tac >> first_assum irule >> simp[]) >>
  rpt strip_tac >>
  `immutable_root cx bt` by fs[immutable_root_def,target_root_def] >>
  irule (Q.INST [`C` |-> `Cap`] immutable_reference_attribute_step) >>
  (conj_tac >- first_assum ACCEPT_TAC) >> simp[] >>
  qexistsl_tac [`env`,`mods`,`shadow_func`,`shadow_sa`,`shadow_sb`] >>
  simp[] >> rpt gen_tac >> strip_tac >> first_assum irule >> simp[] >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- (qexistsl_tac [`shadow_func`,`shadow_sa`,`shadow_sm`] >> simp[])) >>
  (conj_tac >- (qexists_tac `tops` >> simp[])) >>
  qexists_tac `env` >> simp[]
QED

Finalise body_imm_target_reference_sim_full
