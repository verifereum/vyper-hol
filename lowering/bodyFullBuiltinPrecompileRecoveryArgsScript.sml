(* Joint evaluation of the scalar arguments of ECRecover. *)
Theory bodyFullBuiltinPrecompileRecoveryArgs
Ancestors
  bodyFullShadowBodyInv
  bodyFullWordArgs exprSimPrecompiles exprSimSource list
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] bodyECRecoverOperandReadyMods[qualified]

(* Original application anchors typing; the suffix post uses its own start. *)
Theorem ecrecover_args_suffix_full:
  !todo DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty
    ann args done entry es st0 sa sm shadow_sa shadow_sm xs s0 G0 tn0.
    expr_body_pre_mods mods cenv cx env (Builtin ann ECRecover args) entry /\
    args = done ++ todo /\ body_exprs_full_ok_mods mods exps cx todo /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    body_const_cells_agree mods cx env es /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\ expr_sim_inv_mods mods cenv cx env es /\
    lower_word_args cenv (\e. ty) todo sa = (xs,sm) /\
    lower_word_args (gas_shadow_env T cenv) (\e. ty) (MAP gas_shadow_expr todo) shadow_sa =
      (xs,shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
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
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_exprs cx todo) (es,s0,G0,tn0)
      (\H rr mid G tn t. ?vs. rr = INL vs /\
        typed_args_post H ctx func cenv cx es sa s0 mid todo xs vs t /\
        t.vs_current_bb = sm.cs_current_bb /\
        t.vs_inst_idx = LENGTH sm.cs_current_insts /\
        ghost_sites_placed ctx G t /\
        alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx mid G tn t /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        EVERY (\x. op_taint tn x = {}) xs)
      (\H rr mid gt r. wb_args_exit rr r /\ halt_exit H cx mid rr r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  rpt gen_tac >> strip_tac >>
  `!e ee. MEM e todo /\ expr_sim_inv_mods mods cenv cx env ee ==>
          expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)` by
    (rpt gen_tac >> strip_tac >>
     drule_then strip_assume_tac
       bodyECRecoverOperandReadyModsTheory.ecrecover_operand_ready_mods >>
     `MEM e args` by fs[MEM_APPEND] >>
     qpat_x_assum `!e. MEM e args ==> _` drule >> simp[]) >>
  qspecl_then [`todo`, `DF`, `lo`, `d`, `ctx`, `shadow_ctx`, `PG`, `tops`,
    `func`, `shadow_func`, `cenv`, `env`, `cx`, `\e. ty`, `es`, `st0`,
    `sa`, `sm`, `shadow_sa`, `shadow_sm`, `xs`, `s0`, `G0`, `tn0`]
    (mp_tac o BETA_RULE) lower_word_args_by_type_sim_full_kept >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  disch_then (mp_then Any irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono) >>
  simp[] >> rpt strip_tac >> qexists_tac `vs` >> simp[]
QED
