Theory bodyFullExtCallTargetOutcome
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds exprSimSource exprSimWordArgs exprSimHash exprSafeOperand
  gasOutcomeFullCompose fragGasOriginPtr fragGasSeqPtr contextRawReachable
  unitMemInv venomMemProps byte divides loweringPosts compileEnv valueEncoding
  vyperTyping vyperValue bodySimFull vyperState vyperInterpreter gasOutcomeFull
  bodyMemoryDefs exprSimDefs list
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified]
  gasOutcomeFullSourceMapMods gasOutcomeInitialDomainMods gasOutcomeFullBindMods
  bodyFullBopOperandEntry bodyAppendLocalSource bodySimStmtFacts
  bodyFullHashKeccakFixed vyperStorageTrace vyperStorageFootprint
  exprSimAbiDecodeCompose vyperTypeExprSoundness haltExitProj stmtSimProps

Theorem target_word_decode[local]:
  value_has_type (BaseTV AddressT) v /\
  expr_val_rel cx (BaseT AddressT) v op t ==>
  ?target aw. dest_AddressV v = SOME target /\ eval_operand op t = SOME aw /\
              w2w aw = target
Proof
  strip_tac >> Cases_on `v` >> gvs[value_has_type_def] >>
  gvs[expr_val_rel_def, is_word_type_def,
      vyperValueTheory.evaluate_type_def, typed_val_to_w256_def] >>
  simp[dest_AddressV_def] >>
  `word_to_bytes (word_of_bytes_be l : address) T = l` by
    (simp[byteTheory.word_of_bytes_be_def] >>
     irule word_bytes_roundtrip >>
     simp[byteTheory.word_of_bytes_be_def, divides_def,
          fcpLib.INDEX_CONV ``dimindex(:160)``]) >>
  simp[] >>
  qspec_then `l` mp_tac
    (w2w_word_of_bytes_be_pad_left
     |> INST_TYPE [alpha |-> ``:160``, beta |-> ``:256``]) >>
  simp[compute_divides, fcpLib.INDEX_CONV ``dimindex(:160)``] >>
  disch_then (rewrite_tac o single o SYM) >> wordsLib.WORD_DECIDE_TAC
QED

Theorem extcall_request_head_halt_outcome_kept:
  expr_type addr = BaseT AddressT /\
  body_exprs_full_ok_mods mods exps cx [addr] /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env addr es /\
  lower_value compile_expr cenv (BaseT AddressT) addr sa = (ao,sb) /\
  lower_value compile_expr (gas_shadow_env T cenv) (BaseT AddressT) (gas_shadow_expr addr)
    shadow_sa = (ao,shadow_sb) /\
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
  ghost_sites_placed ctx G0 s0 /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome_full_mods F
    (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (eval_exprs cx [addr]) (es,s0,G0,tn0)
    (\H res ee G tn t. ?v target aw.
      res = INL [v] /\ dest_AddressV v = SOME target /\
      eval_operand ao t = SOME aw /\ w2w aw = target /\ safe_operand sb ao /\
      expr_sim_inv_mods mods cenv cx env ee /\
      expr_post H ctx func cenv cx addr es sa sb s0 ee v ao t /\
      expr_store_bound cx (BaseT AddressT) v ao t /\
      ptr_val_ok cx (BaseT AddressT) v ao G tn t /\
      return_buf_frame d cenv sb t /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      ghost_sites_placed ctx G t /\
      alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules addr) cenv cx s0 tn0 t tn /\
      ~t.vs_halted /\ ee.gas_obs = [])
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace)
     es.storage_trace` by fs[storage_trace_domain_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s0` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon es.storage_trace` (drule_then strip_assume_tac)) >>
     drule_then ACCEPT_TAC stmt_state_rel_allocas_below_fmp) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx (BaseT AddressT) addr es` by
    (irule bop_operand_sim_full_mods >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
     simp[GSYM CONJ_ASSOC, SimpLHS, bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
     metis_tac[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  drule_then assume_tac expr_body_pre_mods_value_admissible >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`ao`,
    `s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (assume_tac o MATCH_MP gas_outcome_full_mods_eval_exprs_singleton) >>
  irule gas_outcome_full_mods_post_source >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  reverse conj_tac
  >- (simp[] >> rpt gen_tac >> disch_then (qx_choose_then `raw` strip_assume_tac) >>
      Cases_on `raw` >> gvs[expr_exit_def] >>
      metis_tac[stmtSimPropsTheory.expr_exit_INR_type, halt_exit_INR_type]) >>
  simp[] >> rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!tail. eval_exprs _ _ _ = _`
    (qspec_then `[]` (strip_assume_tac o MATCH_MP eval_exprs_cons_cases)) >>
  gvs[eval_exprs_nil] >>
  `(ee with gas_obs := []) = ee` by simp[evaluation_state_component_equality] >>
  qpat_assum `ee with gas_obs := [] = ee` (fn clear =>
    qpat_x_assum `bind _ _ _ = _` (assume_tac o REWRITE_RULE [clear])) >>
  `expr_body_pre_mods mods cenv cx env addr (es with gas_obs := xs)` by
    simp[abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods mods cenv cx env ee /\ value_has_type (BaseTV AddressT) v` by
    (drule_all expr_body_pre_eval_mods >>
     simp[value_runtime_typed_def, vyperValueTheory.evaluate_type_def]) >>
  `is_word_type (expr_type addr)` by simp[is_word_type_def] >>
  drule_all expr_body_pre_mods_lower_value_word_shape >> strip_tac >>
  qhdtm_assum `expr_post` (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  `return_buf_frame d cenv sb t` by
    (irule return_buf_frame_frame >> qexistsl [`cenv`,`s0`,`sa`] >> simp[]) >>
  gvs[] >> drule_all target_word_decode >> strip_tac >>
  qexists_tac `aw` >> gvs[safe_operand_def]
QED

Theorem extcall_request_head_halt_outcome:
  expr_type addr = BaseT AddressT /\
  body_exprs_full_ok_mods mods exps cx [addr] /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env addr es /\
  lower_value compile_expr cenv (BaseT AddressT) addr sa = (ao,sb) /\
  lower_value compile_expr (gas_shadow_env T cenv) (BaseT AddressT) (gas_shadow_expr addr)
    shadow_sa = (ao,shadow_sb) /\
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
  ghost_sites_placed ctx G0 s0 /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome_full_mods F
    (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (eval_exprs cx [addr]) (es,s0,G0,tn0)
    (\H res ee G tn t. ?v target aw.
      res = INL [v] /\ dest_AddressV v = SOME target /\
      eval_operand ao t = SOME aw /\ w2w aw = target /\ safe_operand sb ao /\
      expr_sim_inv_mods mods cenv cx env ee /\
      expr_post H ctx func cenv cx addr es sa sb s0 ee v ao t /\
      expr_store_bound cx (BaseT AddressT) v ao t /\
      ptr_val_ok cx (BaseT AddressT) v ao G tn t /\
      return_buf_frame d cenv sb t /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      ghost_sites_placed ctx G t /\
      alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ~t.vs_halted /\ ee.gas_obs = [])
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  irule_at Any extcall_request_head_halt_outcome_kept >>
  qexistsl_tac [`tops`,`shadow_sb`,`shadow_sa`,`shadow_func`,`sb`,`sa`,
                `mods`,`exps`,`env`,`d`,`ao`] >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> qexistsl_tac [`v`,`aw`] >> simp[]
QED
