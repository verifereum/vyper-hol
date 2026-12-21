(* Bind the constructor-row traversal to its successful continuation. *)
Theory s1PrefixCreateCtorRowsBind
Ancestors
  bodyFullCreateHeld s1PrefixCompose s1PrefixDefs s1PrefixProps
  bodyFullPreds exprSimHypsDefs exprBodyPreProps exprLowering
  builtinCreate compileEnv gasShadow gasShadowState fragExec
  fragGasOriginPtr gasOutcomeFull gasStorage vyperStorageTrace
  vyperStorageFootprint vyperTypeSystem vyperInterpreter vyperState
  venomState stmtSimDefs stmtSimProps[qualified] exprSimDefs[qualified]
  exprLoweringProps loweringStateRelDefs bodyPtrDefs gasShadowCompileHelpers
  memLocDefs codegenRel contextCodegenRel allocLimits finite_map list sum

Theorem create_ctor_rows_bind_prefix_from_traversal:
  body_const_cells_agree [(NONE,tops)] cx env es /\
  body_exprs_full_ok cx xs /\ body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\ expr_sim_inv cenv cx env es /\
  (!e st. MEM e xs /\ expr_sim_inv cenv cx env st ==>
     expr_body_pre cenv cx env e st) /\
  compile_create_ctor_args compile_expr cenv xs sa = (svs,sb) /\
  compile_create_ctor_args compile_expr (gas_shadow_env T cenv) (MAP gas_shadow_expr xs)
    shadow_sa = (svs,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!fn inst z. frag_reachable ctx func s0 fn inst z ==> dalloca_fmp_headroom inst z) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  ghost_sites_placed ctx G0 s0 /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!vs. storage_trace_frame (next vs)) /\
  gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cx st0 (eval_exprs cx xs) (es,s0,G0,tn0) /\
  (!marks vs ee G tn t.
    (!tail. eval_exprs cx xs (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
            (INL vs,ee with gas_obs := tail)) /\
    storage_trace_domain cx st0 ee.storage_trace /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) marks (OK t,G,tn)) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      LENGTH svs = LENGTH xs /\
      LIST_REL (\(e,sv) v.
        (?si sm ss vv raw copy.
          compile_expr cenv (expr_type e) e si = (vv,sm) /\
          compile_snapshot_vv cenv copy
            (ext_call_arg_value (lowered_value_type cenv e) vv) sm = (sv,ss) /\
          (copy /\ ~is_word_type (lowered_value_type cenv e) ==>
            ?p w tv. vv_location sv = SOME LocMemory /\ vv_operand sv = Var p /\
              eval_operand (vv_operand sv) t = SOME w /\
              evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv /\
              val_wf tv v /\ FLOOKUP t.vs_allocas sm.cs_next_id =
                SOME (w2n w,type_memory_size tv) /\
              sm.cs_next_id < ss.cs_next_id /\
              (!n b sz. local_region cenv ee.scopes t n b sz ==>
                regions_disjoint (w2n w) (type_memory_size tv) b sz)) /\
          sa.cs_next_var <= si.cs_next_var /\ sa.cs_next_id <= si.cs_next_id /\
          sm.cs_next_var <= sb.cs_next_var /\ sm.cs_next_id <= sb.cs_next_id /\
          ss.cs_next_var <= sb.cs_next_var /\ ss.cs_next_id <= sb.cs_next_id /\
          local_ptrs_reserved cenv si /\
          (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x) /\
          (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x) /\
          ((?tag op0. sv = StackValue tag op0) \/
           (?p. sv = LocatedValue (lowered_value_type cenv e) p /\
             ~is_word_type (lowered_value_type cenv e) /\ p.ptr_location = LocMemory) \/
           (?p. sv = LocatedValue (lowered_value_type cenv e) p /\
             ~is_word_type (lowered_value_type cenv e) /\ p.ptr_location <> LocMemory /\
             lowered_value_type cenv e = expr_type e /\ sv = vv)) /\
          read_result cx raw ee = (INL v,ee) /\
          vv_holds cenv cx (lowered_value_type cenv e) raw sv ee t /\
          vv_at cenv cx (lowered_value_type cenv e) si ss ee raw sv t /\
          ptr_vv_ok cx (lowered_value_type cenv e) raw sv ee G tn t /\
          vv_store_bound cx (lowered_value_type cenv e) (lowered_value_type cenv e) ee raw sv t) /\
        vv_storage_live H cx sv ee t /\
        (!tag op. sv = StackValue tag op /\ ~is_word_type (lowered_value_type cenv e) ==>
          ptr_buf_ok cenv e op G t) /\
        (!tag p. sv = LocatedValue tag p /\ p.ptr_location = LocMemory ==>
          ptr_buf_ok cenv e p.ptr_operand G t) /\
        (cenv.ce_is_ctor /\ vv_location sv = SOME LocCode ==>
          !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
            eval_operand (vv_operand sv) t = SOME w ==>
            w2n w + type_memory_size rt <= lo /\
            (!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==>
              val_in_memory rt v (w2n w) mem))) (ZIP (xs,svs)) vs /\
      EVERY (\sv. !x. vv_operand sv = Var x ==> not_fresh_at sb x) svs /\
      stmt_state_rel H ctx func cenv cx ee t /\
      storage_well_formed_on cx ee (FST H) /\
      return_buf_frame d cenv sb t /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ghost_sites_placed ctx G t /\
      alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      wb_frame cenv es ee sa s0 t /\ MAP FDOM ee.scopes = MAP FDOM es.scopes /\
      expr_sim_inv cenv cx env ee /\
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x t = SOME w) /\
      (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP t.vs_allocas aid = SOME b)) ==>
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (next vs) (ee,t,G,tn)) ==>
  gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cx st0 (bind (eval_exprs cx xs) next) (es,s0,G0,tn0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule bodySimTheory.body_inv_contract >> strip_tac >>
  drule bodyInvCodePropsTheory.contract_inv_cenv_modules >> strip_tac >>
  drule bodyInvCodePropsTheory.body_inv_main_code >> strip_tac >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by
    fs[bodySimTheory.body_inv_split_def, bodyInvSplitTheory.module_body_inv_def] >>
  `body_exprs_full_ok_mods [(NONE,tops)] [] cx xs` by
    (`ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` by
       metis_tac[contractInvContextPropsTheory.contract_inv_singleton_source_modules] >>
     drule bodyFullPredsModsTheory.body_expr_full_ok_mods_singleton >> simp[]) >>
  `shadow_body_inv_mods [(NONE,tops)] [] ctx shadow_ctx` by
    fs[bodyFullShadowBodyInvTheory.shadow_body_inv_split_def] >>
  (* The extra bare-global clause depends on the environment, not the state. *)
  `!st. expr_sim_inv_mods [(NONE,tops)] cenv cx env st <=> expr_sim_inv cenv cx env st` by
    (qpat_x_assum `expr_sim_inv cenv cx env es`
       (strip_assume_tac o REWRITE_RULE[expr_sim_inv_split_def]) >>
     qpat_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
       (fn th => simp[expr_sim_inv_split_def, EQT_INTRO th])) >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by simp[] >>
  `!e st. MEM e xs /\ expr_sim_inv_mods [(NONE,tops)] cenv cx env st ==>
    expr_body_pre_mods [(NONE,tops)] cenv cx env e st` by
    (simp[] >> rpt strip_tac >> irule body_inv_expr_body_pre_mods >>
     metis_tac[]) >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`]
            bodyFullCreateHeldTheory.create_ctor_rows_outcome) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[GSYM gas_outcome_full_singleton_def] >> disch_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full F _ _ _ _ _ _ rowQ rowR` >>
  irule gas_prefix_full_bind_replay >>
  simp[evaluate_requests_outcomes_frame, evaluate_storage_trace_frame] >>
  qexistsl [`rowQ`, `rowR`, `tops`] >>
  simp[Abbr `rowR`] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!marks vs ee G tn t. _ ==> gas_prefix_full _ _ _ _ _` irule >>
      reverse conj_tac
      >- (simp[] >> qexists `marks` >> simp[] >>
          rpt strip_tac >>
          qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
            (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `H` >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >>
      fs[Abbr `rowQ`]) >>
  rpt gen_tac >> Cases_on `res` >> simp[exprSimDefsTheory.halt_exit_def]
QED
