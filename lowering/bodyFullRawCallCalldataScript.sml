(*
 * raw_call with calldata over the finite-horizon joint judgment.
 * Its lowering emits a DALLOCA into the function.
 *
 * TOP-LEVEL:
 *   raw_call_calldata_expr_full_ok -- the raw_call-with-calldata case
 *)
Theory bodyFullRawCallCalldata
Ancestors
  bodyFullPreds bodySimFull rawCallCalldataDalloca exprSimHypsDefs exprSimHyps fragExec
  ptrDiscipline exprLowering exprSimSend builtinSystem compileEnv context emitHelper
  exprSimRawCall bodyFullWordArgs bodyFullRawCallRequestGas exprSimSource
  exprSimHash vyperTyping valueEncoding exprSimWordArgs exprSimPrecompiles exprLoweringProps loweringPosts
  vyperTypeExtCallSoundness vyperTypeSystem vyperAST vyperValue vyperInterpreter
  vyperState venomState words list option
  bodyFullRawCall bodyFullRawCallCalldataCopy bodyFullOfVV bodyFullRawCallGas
  bodyFullRawCallGeneratedPrefix bodyFullRawCallOutbuf bodyFullPathHistory
  bodyFullShadowBodyInv bodyFullRawCallHeader bodyFullHashKeccakFixed bodyPtrDefs bodyMemoryDefs
  gasOutcomeFullCompose gasExemptCert gasShadowCompileHelpers gasShadowCompileStmtHelpers
  gasShadowCompile gasShadowState gasShadow fragGasOriginPtr
  vyperStorageFootprint exprSafeOperand stateRelProj loweringStateRelDefs allocaHistory
  finite_map pred_set arithmetic bodyEvalExprsTypingMods exprBodyPreProps
  exprBodyPreCallSafetyProps vyperTypeBindArguments bodyRawRequestInputsMods[qualified]
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyFullPostsMods[qualified] bodySimFullMainWidenedFacts[qualified]
  bodyFullBopRestWordSource[qualified] bodySimStmtFacts[qualified]
  typedMemoryCopy[qualified] valueCopy[qualified]
  vyperSubscriptOverlap vyperTypeCallGraph vyperReadOnlyEval
  gasOutcomeFullBindMods[qualified] gasExemptCertMods[qualified] gasFullGeneratedPrefix
  bodyGhostSiteFragment compilerInstructionSuffix ctorCallFreeRules loweringCallOpcodes loweringShapeDefs
Libs
  monadsyntax

val _ = Parse.hide "body";

Theorem raw_call_calldata_compile:
  compile_expr cenv ty (Call ann (RawCallCalldataTarget flags) (a::kws) dflt) sa =
    (vv,sb) ==>
  ?addr vo go ignored gas ov op dp len result s1 s2 s3 s4 s5.
    lower_value compile_expr cenv (BaseT AddressT) a sa = (addr,s1) /\
    compile_ext_call_kwargs compile_expr cenv NoneT flags.rcf_kws kws s1 =
      ((vo,go,ignored),s2) /\
    (case go of SOME g => (g,s2) | NONE => emit_op GAS [] s2) = (gas,s3) /\
    compile_raw_call_outbuf flags.rcf_max_outsize s3 = ((ov,op),s4) /\
    compile_msg_data_to_memory s4 = ((dp,len),s5) /\
    compile_raw_call_finish addr dp len gas
      (case vo of SOME v => v | NONE => Lit 0w)
      (if flags.rcf_is_delegate then DelegateCall
       else if flags.rcf_is_static then StaticCall else RegularCall)
      flags.rcf_max_outsize flags.rcf_revert_on_failure ov op s5 = (result,sb) /\
    vv = (if flags.rcf_max_outsize = 0 then StackValue ann result
          else LocatedValue ann (mk_ptr result LocMemory))
Proof
  simp[compile_expr_call, compile_call_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rpt (goal_assum (drule_at Any) >> simp[]) >>
  Cases_on `flags.rcf_max_outsize = 0` >> gvs[]
QED

Theorem raw_call_calldata_pre:
  expr_body_pre_mods mods cenv cx env (Call ann (RawCallCalldataTarget flags) args dflt) es ==>
  ?a kws. args = a::kws /\ expr_type a = BaseT AddressT /\
    LENGTH kws = LENGTH flags.rcf_kws /\ raw_call_kws_ok flags kws /\
    ann = raw_call_return_type flags /\ dflt = NONE /\
    ~(flags.rcf_is_delegate /\ flags.rcf_is_static) /\
    flags.rcf_max_outsize < dimword (:256)
Proof
  disch_then (mp_tac o MATCH_MP expr_body_pre_mods_well_typed) >>
  Cases_on `args` >> simp[well_typed_expr_def]
QED

Theorem raw_call_calldata_word_args:
  !kws sa. EVERY (\e. expr_type e = BaseT (UintT 256)) kws ==>
    lower_word_args cenv expr_type kws sa =
      lower_word_args cenv (K (BaseT (UintT 256))) kws sa
Proof
  Induct >> simp[exprSimWordArgsTheory.lower_word_args_def] >>
  rpt strip_tac >>
  simp[comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem raw_call_calldata_args_ready:
  expr_body_pre_mods mods cenv cx env
    (Call ann (RawCallCalldataTarget flags) (a::kws) NONE) es ==>
  !e ee. MEM e (a::kws) /\ expr_sim_inv_mods mods cenv cx env ee ==>
    expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)
Proof
  rpt strip_tac
  >- metis_tac[bodyRawRequestInputsModsTheory.request_operand_pre_mods] >>
  drule expr_body_pre_mods_well_typed >>
  simp[Once well_typed_expr_def] >> strip_tac >>
  drule_then strip_assume_tac raw_call_kwargs_types >>
  qpat_assum `MEM e (a::kws)` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  fs[is_word_type_def, EVERY_MEM]
QED

Theorem raw_call_calldata_source_ready:
  expr_body_pre_mods mods cenv cx env
    (Call ann (RawCallCalldataTarget flags) (a::kws) NONE) es /\
  eval_exprs cx (a::kws) (es with gas_obs := gs) = (INL vs,mid) /\
  typed_args_post H ctx func cenv cx es sa s0 mid (a::kws) (addr::xs) vs t ==>
  ?target av kvs amount.
    vs = av::kvs /\ dest_AddressV av = SOME target /\ LENGTH kvs = LENGTH flags.rcf_kws /\
    expr_sim_inv_mods mods cenv cx env mid /\ eval_operand addr t = SOME (w2w target) /\
    raw_call_value flags.rcf_kws kvs = SOME amount /\
    eval_operand (case ext_call_kwarg EKValue flags.rcf_kws xs of
                   NONE => Lit 0w | SOME p => p) t = SOME (n2w amount) /\
    amount < dimword (:256) /\
    ((flags.rcf_is_delegate \/ flags.rcf_is_static) ==> amount = 0) /\
    (!g. OPTION_BIND (ext_call_kwarg EKGas flags.rcf_kws kvs) dest_NumV = SOME g ==>
      ?p w. ext_call_kwarg EKGas flags.rcf_kws xs = SOME p /\
            eval_operand p t = SOME w /\ g = w2n w)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_then assume_tac expr_body_pre_mods_call_evaluation_safe >>
  `well_typed_exprs env (a::kws) /\ expr_type a = BaseT AddressT /\
   LENGTH kws = LENGTH flags.rcf_kws /\ raw_call_kws_ok flags kws` by
    (qpat_x_assum `well_typed_expr _ (Call _ _ _ _)` mp_tac >> simp[well_typed_expr_def]) >>
  `call_evaluation_safe cx (int_calls_exprs (a::kws))` by
    fs[vyperTypeCallGraphTheory.int_calls_expr_def] >>
  `expr_sim_inv_mods mods cenv cx env (es with gas_obs := gs)` by simp[] >>
  drule_all_then strip_assume_tac eval_exprs_typed_mods >>
  drule_then (assume_tac o CONJUNCT2) raw_call_kwargs_types >>
  drule_then assume_tac exprs_runtime_typed_value_expr_LIST_REL >>
  Cases_on `vs` >> gvs[LIST_REL_CONS2, vyperValueTheory.evaluate_type_def] >>
  rename1 `typed_args_post _ _ _ _ _ _ _ _ _ _ (addr::xs) (av::kvs) t` >>
  `EVERY (value_has_type (BaseTV (UintT 256))) kvs /\ LENGTH kvs = LENGTH kws` by
    (fs[EVERY_EL, LIST_REL_EL_EQN] >>
     qx_gen_tac `i` >> strip_tac >>
     `i < LENGTH kvs /\ i < LENGTH kws` by decide_tac >>
     `expr_type (EL i kws) = BaseT (UintT 256)` by metis_tac[] >>
     qpat_x_assum `!j. j < LENGTH kvs ==> ?tv. _` (qspec_then `i` mp_tac) >>
     simp[vyperValueTheory.evaluate_type_def]) >>
  `?target. dest_AddressV av = SOME target /\
    typed_val_to_w256 (BaseTV AddressT) av = w2w target` by
    (qpat_assum `value_has_type (BaseTV AddressT) av` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `av` >> simp[value_has_type_def,dest_AddressV_def] >>
     strip_tac >> simp[typed_val_to_w256_def] >>
     qspec_then `l` mp_tac
       (INST_TYPE [alpha |-> ``:160``, beta |-> ``:256``]
         venomMemPropsTheory.w2w_word_of_bytes_be_pad_left) >>
     simp[dividesTheory.compute_divides, fcpLib.INDEX_CONV ``dimindex(:160)``, EQ_SYM_EQ]) >>
  `eval_operand addr t = SOME (w2w target) /\
    LIST_REL (\x v. eval_operand x t = SOME
      (typed_val_to_w256 (BaseTV (UintT 256)) v)) xs kvs` by
    (fs[typed_args_post_def, vyperValueTheory.evaluate_type_def] >>
     fs[EVERY_EL, LIST_REL_EL_EQN, LENGTH_ZIP, EL_ZIP, vyperValueTheory.evaluate_type_def]) >>
  drule_all raw_call_value_operand >>
  disch_then (qspec_then `flags.rcf_kws` strip_assume_tac) >>
  qexistsl [`target`,`amount`] >> simp[] >>
  conj_tac
  >- (strip_tac >> `~MEM EKValue flags.rcf_kws` by fs[raw_call_kws_ok_def] >>
      qpat_x_assum `raw_call_value flags.rcf_kws kvs = SOME amount` mp_tac >>
      simp[raw_call_value_def, ext_call_kwarg_not_mem]) >>
  `LIST_REL (\x v. ?w. eval_operand x t = SOME w /\ dest_NumV v = SOME (w2n w))
    xs kvs` by
    (qpat_assum `LIST_REL (\x v. eval_operand x t = _) xs kvs` mp_tac >>
     qpat_assum `EVERY (value_has_type (BaseTV (UintT 256))) kvs` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[EVERY_EL, LIST_REL_EL_EQN] >> metis_tac[uint256_typed_dest]) >>
  Cases_on `ext_call_kwarg EKGas flags.rcf_kws kvs` >> simp[] >>
  drule_all raw_call_selected_gas_word >> metis_tac[optionTheory.SOME_11]
QED

Theorem raw_call_calldata_eval:
  eval_expr cx (Call ann (RawCallCalldataTarget flags) args NONE) =
  bind (eval_exprs cx args) (\vs. do
    type_check (LENGTH vs = 1 + LENGTH flags.rcf_kws) "raw_call calldata args";
    target <- lift_option_type (dest_AddressV (EL 0 vs)) "raw_call target";
    amount <- lift_option_type (raw_call_value flags.rcf_kws (DROP 1 vs)) "raw_call value";
    eval_raw_call cx flags target cx.txn.calldata amount
      (ext_call_kwarg EKGas flags.rcf_kws (DROP 1 vs))
  od)
Proof
  simp[Once evaluate_def]
QED

Theorem raw_call_calldata_input_bound[local]:
  expr_sim_inv_mods mods cenv cx env es ==> LENGTH cx.txn.calldata < dimword (:256)
Proof
  simp[expr_sim_inv_mods_def, vyperTypeInvariantsTheory.context_well_typed_def,
       dimword_def]
QED

(* Share the exact finish-entry contract with the full continuation. *)
val calldata_call_full = REWRITE_RULE [post_value_type_def]
  (Q.INST [`e` |-> `Call (raw_call_return_type flags) (RawCallCalldataTarget flags) (a::kws) NONE`,
    `vv` |-> `if flags.rcf_max_outsize = 0 then StackValue (raw_call_return_type flags) result
      else LocatedValue (raw_call_return_type flags) (mk_ptr result LocMemory)`,
    `bs` |-> `cx.txn.calldata`, `s6` |-> `s3`, `sout` |-> `s4`, `s7` |-> `s5`]
      raw_call_continuation_full_kept);
val calldata_call_pre = fst (dest_imp (concl calldata_call_full));

fun calldata_placement_from_path start finish path =
  let
    val rule = REWRITE_RULE [GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment
    val tail = PART_MATCH (fst o dest_imp) rule (concl path)
  in
    mp_tac (MP (Q.INST [`sa` |-> start, `sb` |-> finish,
      `mods` |-> `mods`, `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path) >>
    asm_rewrite_tac[]
  end;

Theorem raw_call_calldata_word_success_to_call_kept:
  expr_body_pre_mods mods cenv cx env
    (Call (raw_call_return_type flags) (RawCallCalldataTarget flags) (a::kws) NONE) es /\
  type_alloc_ok cenv (raw_call_return_type flags) /\
  flags.rcf_max_outsize < dimword (:256) /\
  compile_expr cenv ty
    (Call (raw_call_return_type flags) (RawCallCalldataTarget flags) (a::kws) NONE) sa = (vv,sb) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ gas_shadow_context ctx shadow_ctx /\
  gas_shadow_function func shadow_func /\ ctx_inst_ids_distinct ctx /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_frame dframe cenv sa s0 /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0) /\
  (case go of NONE => emit_op GAS [] s2 | SOME g => (g,s2)) = (gas,s3) /\
  (case go of NONE => emit_op GAS [] h2 | SOME g => (g,h2)) = (gas,h3) /\
  gas_shadow_state s2 h2 /\ fn_has_code h2 h3 shadow_func /\
  vo = ext_call_kwarg EKValue flags.rcf_kws xs /\ go = ext_call_kwarg EKGas flags.rcf_kws xs /\
  compile_raw_call_outbuf flags.rcf_max_outsize s3 = ((ov,op),s4) /\
  compile_msg_data_to_memory s4 = ((dp,len),s5) /\
  compile_raw_call_finish addr dp len gas (case vo of NONE => Lit 0w | SOME v => v)
    (if flags.rcf_is_delegate then DelegateCall
     else if flags.rcf_is_static then StaticCall else RegularCall)
    flags.rcf_max_outsize flags.rcf_revert_on_failure ov op s5 = (result,sb) /\
  ci_mono sa s2 /\ ci_mono s2 s3 /\ ci_mono s3 s4 /\ ci_mono s4 s5 /\
  fn_has_code s2 s3 func /\ fn_has_code s3 s4 func /\ fn_has_code s4 s5 func /\
  EVERY (safe_operand s2) (addr::xs) /\
  (!tail. eval_exprs cx (a::kws)
    (es with gas_obs := gas_explicit marksK s0.vs_gas_readings ++ tail) =
      (INL vs,esK with gas_obs := tail)) /\
  storage_trace_domain cx st0 esK.storage_trace /\
  (!H. valid_horizon cx st0 H esK.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s0,G0,tn0) marksK (OK tk,GK,tnK)) /\
  (!H. valid_horizon cx st0 H esK.storage_trace ==>
    typed_args_post H ctx func cenv cx es sa s0 esK (a::kws) (addr::xs) vs tk /\
    ghost_inv_at (DF H) lo dframe cenv cx esK GK tnK tk) /\
  tk.vs_current_bb = s2.cs_current_bb /\ tk.vs_inst_idx = LENGTH s2.cs_current_insts /\
  alloca_history func tk /\ s0.vs_alloca_next <= tk.vs_alloca_next /\
  ghost_sites_placed ctx GK tk /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 GK tnK /\
  EVERY (\x. op_taint tnK x = {}) (addr::xs) /\ ~tk.vs_halted /\ esK.gas_obs = [] ==>
  ?n tg GG tnG t7 G7 tn7 av kvs target amount gw ib ob.
    vs = av::kvs /\ dest_AddressV av = SOME target /\
    LENGTH kvs = LENGTH flags.rcf_kws /\ raw_call_value flags.rcf_kws kvs = SOME amount /\
    (case go of NONE => n = 1 | SOME g => gas = g /\ n = 0) /\
    (!H. valid_horizon cx st0 H esK.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (tk,GK,tnK) (REPLICATE n F) (OK tg,GG,tnG)) /\
    (!H. valid_horizon cx st0 H esK.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (tg,GG,tnG) [] (OK t7,G7,tn7)) /\
    (^calldata_call_pre) /\ ctor_immutable_kept lo [] cenv cx tk tnK t7 tn7
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon esK.storage_trace)
     esK.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H esK.storage_trace ==> typed_args_post _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `eval_exprs cx (a::kws)
    (es with gas_obs := gas_explicit marksK s0.vs_gas_readings) = (INL vs,esK)` by
    (`esK with gas_obs := [] = esK` by simp[evaluation_state_component_equality] >>
     qpat_assum `esK with gas_obs := [] = esK` (fn obs =>
       qpat_assum `!tail. eval_exprs cx (a::kws) _ = _`
         (qspec_then `[]` (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL,obs])))) >>
  drule_all raw_call_calldata_source_ready >>
  disch_then (qx_choosel_then [`target`,`av`,`kvs`,`amount`]
    (map_every assume_tac o CONJUNCTS)) >>
  `!H. valid_horizon cx st0 H esK.storage_trace ==>
     stmt_state_rel H ctx func cenv cx esK tk /\
     storage_well_formed_on cx esK (FST H) /\
     ghost_inv_at (DF H) lo dframe cenv cx esK GK tnK tk` by
    (qpat_assum `!H. valid_horizon _ _ H esK.storage_trace ==> typed_args_post _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[NoAsms,typed_args_post_def] >> metis_tac[]) >>
  `stmt_state_rel (storage_trace_horizon esK.storage_trace) ctx func cenv cx esK tk /\
    wb_frame cenv es esK sa s0 tk` by fs[typed_args_post_def] >>
  `!H. valid_horizon cx st0 H esK.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     impl_tac >-
       (qpat_assum `eval_exprs cx (a::kws) _ = (INL vs,esK)`
          (mp_then (Pat `f st = (res, st')`) mp_tac valid_horizon_frame) >>
        simp[cj 6 vyperStorageTraceTheory.evaluate_storage_trace_frame]) >>
     simp[]) >>
  `stmt_state_rel (storage_trace_horizon esK.storage_trace) ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon cx st0 H esK.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0`
       (qspec_then `storage_trace_horizon esK.storage_trace` mp_tac) >> simp[]) >>
  `allocas_from lo tk /\ lo <= tk.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF _) lo dframe cenv cx esK GK tnK tk`
       (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >> simp[]) >>
  `return_buf_frame dframe cenv sa tk` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl [`cenv`,`s0`,`sa`] >> simp[] >>
     rpt strip_tac >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`wb_frame cenv es esK sa s0 tk`, `not_fresh_at sa x`, `lookup_var x s0 = SOME w`] >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[exprSimWordArgsTheory.wb_frame_vars]) >>
  `ci_mono sa s3 /\ ci_mono sa s4 /\ ci_mono sa s5 /\ ci_mono s3 s5` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`ci_mono sa s2`, `ci_mono s2 s3`, `ci_mono s3 s4`, `ci_mono s4 s5`] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[ci_mono_trans]) >>
  `local_ptrs_reserved cenv s2 /\ local_ptrs_reserved cenv s3 /\ local_ptrs_reserved cenv s4 /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
       not_fresh_at s2 x /\ not_fresh_at s3 x /\ not_fresh_at s4 x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
       not_fresh_at s2 x /\ not_fresh_at s3 x /\ not_fresh_at s4 x)` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_reserved,
              exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  qabbrev_tac `vop = case ext_call_kwarg EKValue flags.rcf_kws xs of NONE => Lit 0w | SOME v => v` >>
  `!p. MEM p (addr::xs) ==> ?w. eval_operand p tk = SOME w /\ op_taint tnK p = {}` by
    (qpat_assum `typed_args_post _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `EVERY (\p. op_taint tnK p = {}) (addr::xs)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[typed_args_post_def, EVERY_MEM] >> rpt strip_tac
     >- simp[] >>
     drule_all LIST_REL_MEM_IMP >> metis_tac[]) >>
  `?tg GG tnG gw n.
      (!H. valid_horizon cx st0 H esK.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (tk,GK,tnK) (REPLICATE n F) (OK tg,GG,tnG) /\
        stmt_state_rel H ctx func cenv cx esK tg /\
        storage_well_formed_on cx esK (FST H) /\
        ghost_inv_at (DF H) lo dframe cenv cx esK GG tnG tg) /\
      eval_operand gas tg = SOME gw /\ op_taint tnG gas = {} /\
      (!p. safe_operand s2 p ==> eval_operand p tg = eval_operand p tk /\
                               op_taint tnG p = op_taint tnK p) /\
      (case go of NONE => n=1 | SOME g => gas=g /\ n=0) /\
      ~tg.vs_halted /\ tg.vs_current_bb = s3.cs_current_bb /\
      tg.vs_inst_idx = LENGTH s3.cs_current_insts /\ alloca_history func tg /\
      tg.vs_memory = tk.vs_memory /\ tg.vs_allocas = tk.vs_allocas /\
      tg.vs_alloca_next = tk.vs_alloca_next /\
      tnG.t_mem = tnK.t_mem /\ tnG.t_stor = tnK.t_stor /\
      tnG.t_trans = tnK.t_trans /\ tnG.t_imm = tnK.t_imm /\
      (!x. not_fresh_at s2 x ==> lookup_var x tg = lookup_var x tk /\
        FLOOKUP GG x = FLOOKUP GK x /\ op_taint tnG (Var x) = op_taint tnK (Var x))` by
    (Cases_on `go`
     >- (mp_tac (Q.INST [`go` |-> `NONE`, `shadow_go` |-> `NONE`,
           `sa` |-> `s2`, `sb` |-> `s3`, `shadow_sa` |-> `h2`, `shadow_sb` |-> `h3`,
           `shadow_gas` |-> `gas`, `s` |-> `tk`, `G` |-> `GK`, `tn` |-> `tnK`,
           `es` |-> `esK`, `d` |-> `dframe`] raw_call_optional_gas_joint) >>
         impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
         strip_tac >> qexistsl [`t`,`G6`,`tn6`,`gw`,`1`] >>
         simp[EVAL ``REPLICATE 1 F``] >> conj_tac
         >- (gen_tac >> disch_tac >>
             qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
               (drule_then (map_every assume_tac o CONJUNCTS o
                 REWRITE_RULE [optionTheory.option_case_def])) >>
             rpt conj_tac >> first_assum ACCEPT_TAC) >>
         Cases >> simp[safe_operand_def,eval_operand_def,op_taint_def]) >>
     qpat_assum `(case SOME _ of NONE => _ | SOME _ => _) = (gas,s3)` mp_tac >>
     simp_tac std_ss [] >> disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) >>
     `MEM gas (addr::xs)` by metis_tac[raw_call_kwarg_mem,MEM] >>
     qpat_assum `!p. MEM p (addr::xs) ==> _` drule >> strip_tac >>
     qexistsl [`tk`,`GK`,`tnK`,`w`] >>
     simp[EVAL ``REPLICATE 0 F``,gas_origin_ptr_path_rules]) >>
  suspend "output_buffer"
QED

Resume raw_call_calldata_word_success_to_call_kept[output_buffer]:
  `ci_mono s2 s4 /\ ci_mono s3 s5` by metis_tac[ci_mono_trans] >>
  `sa.cs_next_var <= s2.cs_next_var /\ sa.cs_next_var <= s3.cs_next_var /\
    sa.cs_next_var <= s4.cs_next_var /\
    s2.cs_next_var <= s3.cs_next_var /\ s2.cs_next_var <= s4.cs_next_var /\
    s3.cs_next_var <= s4.cs_next_var /\ s4.cs_next_var <= s5.cs_next_var` by
    fs[ci_mono_def] >>
  `wb_frame cenv es esK sa s0 tg` by
    (irule wb_frame_readonly_tail >> qexistsl [`s2`,`tk`] >>
     simp[] >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `return_buf_frame dframe cenv sa tg` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl [`cenv`,`tk`,`sa`] >> simp[] >>
     rpt strip_tac >> `not_fresh_at s2 x` by metis_tac[stmtFragPtrTheory.not_fresh_at_mono] >>
     simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 GG tnG` by
    (irule bodyFullUnwrapRunTheory.ghost_kept_at_clean_suffix >>
     qexistsl [`GK`,`tnK`] >> simp[] >> rpt strip_tac >>
     `not_fresh_at s2 x` by metis_tac[stmtFragPtrTheory.not_fresh_at_mono] >> simp[]) >>
  `stmt_state_rel (storage_trace_horizon esK.storage_trace) ctx func cenv cx esK tg` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon esK.storage_trace` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  `ghost_sites_placed ctx GG tg` by
    (`alloca_inv tk` by
       qpat_assum `stmt_state_rel _ ctx func cenv cx esK tk`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
     `cs_extends s2 s3` by fs[ci_mono_def] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s2 s3)` by
       (rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
        mp_tac (Q.INST [`P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts s2)`, `st` |-> `s2`,
          `gas` |-> `go`] opcode_every_default_gas) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (tk,GK,tnK) _ _ /\ _`
       (drule_then (calldata_placement_from_path `s2` `s3` o CONJUNCT1))) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp tg /\
    tg.vs_alloca_next + pending_alloca_size func tg <= w2n tg.vs_initial_fmp` by
    (strip_tac >> qpat_assum `stmt_state_rel _ ctx func cenv cx esK tg` (fn rel =>
       conj_tac >- (match_mp_tac (MATCH_MP stmt_state_rel_allocas_below_fmp rel) >> simp[]) >>
       mp_tac (MATCH_MP stateRelProjTheory.stmt_state_rel_fmp_room rel)) >>
     qpat_assum `ctx_has_dalloca ctx` (fn has => simp[NoAsms,fmp_room_def,has]) >>
     decide_tac) >>
  `allocas_from lo tg /\ lo <= tg.vs_alloca_next` by
    (qpat_assum `allocas_from lo tk` (mp_tac o REWRITE_RULE [allocas_from_def]) >>
     simp[allocas_from_def]) >>
  qabbrev_tac `cap = flags.rcf_max_outsize` >>
  qabbrev_tac `payload = if cap = 0 then 0 else ((cap+31) DIV 32)*32+32` >>
  `payload < dimword (:256)` by
    (Cases_on `flags.rcf_max_outsize = 0` >- simp[Abbr `payload`, Abbr `cap`] >>
     simp[Abbr `payload`, Abbr `cap`] >>
     qpat_assum `type_alloc_ok cenv (raw_call_return_type flags)` mp_tac >>
     qpat_assum `flags.rcf_max_outsize <> 0` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `flags.rcf_revert_on_failure` >>
     simp[raw_call_return_type_def, allocLimitsTheory.type_alloc_ok_def,
          compileEnvTheory.is_word_type_def, compileEnvTheory.type_memory_bytes_def] >>
     qabbrev_tac `rounded = 32 * ((flags.rcf_max_outsize + 31) DIV 32)` >>
     rpt strip_tac >> irule arithmeticTheory.LESS_TRANS >>
     qexists_tac `2 ** 64` >> conj_tac
     >- (simp[] >> decide_tac) >>
     simp[wordsTheory.dimword_def]) >>
  `?u. run_inst_seq (emitted_insts s3 s4) tg = OK u` by
    (Cases_on `cap = 0`
     >- (qpat_x_assum `cap = 0` SUBST_ALL_TAC >>
         drule_all raw_call_outbuf_zero_run >>
         POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
     `0 < cap` by decide_tac >>
     `((cap+31) DIV 32)*32 + 32 < dimword (:256)` by
       (qpat_assum `payload < dimword (:256)` mp_tac >> simp[Abbr `payload`]) >>
     drule_all raw_call_outbuf_positive_run >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id ==>
       off + sz <= tg.vs_alloca_next` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ es s0`
       (mp_tac o MATCH_MP (cj 2 stmt_state_rel_local_ptrs_alloca)) >>
     qpat_assum `s0.vs_alloca_next <= tk.vs_alloca_next` mp_tac >>
     qpat_assum `tg.vs_alloca_next = tk.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[venomMemDefsTheory.alloca_inv_def,venomMemDefsTheory.alloca_next_valid_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `!name lb sz. local_region cenv es.scopes s0 name lb sz ==>
       lb + sz <= tg.vs_alloca_next` by
    metis_tac[bodyMemoryDefsTheory.body_local_region_frontier,arithmeticTheory.LESS_EQ_TRANS] >>
  qabbrev_tac `tout = u with vs_inst_idx := LENGTH s4.cs_current_insts` >>
  mp_tac (Q.INST [`sa` |-> `s3`, `sb` |-> `s4`, `sk` |-> `sa`,
    `es0` |-> `es`, `es` |-> `esK`, `s` |-> `tg`, `d` |-> `dframe`,
    `G` |-> `GG`, `tn` |-> `tnG`, `M` |-> `cap`, `n` |-> `payload`,
    `t7` |-> `tout`] raw_call_outbuf_joint) >>
  impl_tac >-
    (simp[Abbr `payload`, Abbr `tout`] >> rpt conj_tac >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  disch_then (qx_choose_then `Gout` (qx_choose_then `tnout`
    (qx_choose_then `ob` (map_every assume_tac o CONJUNCTS)))) >>
  `ghost_sites_placed ctx Gout tout` by
    (`alloca_inv tg` by
       qpat_assum `stmt_state_rel _ ctx func cenv cx esK tg`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
     `cs_extends s3 s4` by fs[ci_mono_def] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s3 s4)` by
       (rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts s3)`,
          `n` |-> `flags.rcf_max_outsize`] opcode_every_raw_call_outbuf) >>
        simp[] >> disch_then (qspec_then `s3` mp_tac) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (tg,GG,tnG) [] _`
       (qspecl_then [`DF (storage_trace_horizon esK.storage_trace)`,
         `gas_explicit_sites ctx shadow_ctx`] (calldata_placement_from_path `s3` `s4`))) >>
  `ctor_immutable_kept lo [] cenv cx tk tnK tout tnout` by
    (rewrite_tac[ctor_immutable_kept_def] >> simp[NoAsms] >>
     rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `tout.vs_memory = tg.vs_memory` (fn eq => rewrite_tac[eq]) >>
         qpat_assum `tg.vs_memory = tk.vs_memory` (fn eq => rewrite_tac[eq])) >>
     gen_tac >> strip_tac >>
     qpat_assum `!i. i IN tnout.t_mem <=> _` (qspec_then `i` mp_tac) >>
     qpat_assum `tnG.t_mem = tnK.t_mem` (fn eq => rewrite_tac[eq]) >>
     disch_then (drule_then (DISJ_CASES_THEN ASSUME_TAC) o fst o EQ_IMP_RULE)
     >- first_assum ACCEPT_TAC >>
     decide_tac) >>
  suspend "input_buffer"
QED

Resume raw_call_calldata_word_success_to_call_kept[input_buffer]:
  `ctx_has_dalloca ctx` by
    (qpat_assum `compile_expr cenv ty (Call _ (RawCallCalldataTarget flags) _ _) sa = _`
       (mp_then (Pat `compile_expr _ _ _ _ = _`) mp_tac compile_expr_raw_call_calldata_dalloca) >>
     qpat_assum `fn_has_code sa sb func` mp_tac >>
     qpat_assum `MEM func ctx.ctx_functions` mp_tac >>
     simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
  qabbrev_tac `H0 = storage_trace_horizon esK.storage_trace` >>
  `stmt_state_rel H0 ctx func cenv cx esK tout /\
    ghost_inv_at (DF H0) lo dframe cenv cx esK Gout tnout tout` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ _ tout /\ _`
       (qspec_then `H0` mp_tac) >> simp[Abbr `H0`]) >>
  `allocas_below_fmp tout /\
    w2n tout.vs_initial_fmp <= w2n tout.vs_fmp /\ lo <= tout.vs_alloca_next` by
    (`allocas_below_fmp tout` by
       (qpat_assum `stmt_state_rel H0 ctx func cenv cx esK tout`
          (mp_tac o MATCH_MP stmt_state_rel_allocas_below_fmp) >> simp[]) >>
     conj_tac >- first_assum ACCEPT_TAC >> conj_tac
     >- qpat_assum `allocas_below_fmp tout`
          (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [allocas_below_fmp_def]) >>
     qpat_assum `ghost_inv_at (DF H0) lo dframe cenv cx esK Gout tnout tout`
       (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS (REWRITE_RULE [ghost_inv_at_def] th))))) >>
  `lo <= w2n tout.vs_fmp` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx esK tout`
       (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_fmp_room) >>
     qpat_assum `ctx_has_dalloca ctx` (fn has => simp[NoAsms,fmp_room_def,has]) >>
     strip_tac >> decide_tac) >>
  `tout.vs_call_ctx.cc_calldata = cx.txn.calldata /\
    LENGTH tout.vs_call_ctx.cc_calldata < dimword (:256)` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx esK tout`
       (mp_tac o MATCH_MP state_rel_call_ctx_rel o MATCH_MP stmt_state_rel_state_rel) >>
     drule raw_call_calldata_input_bound >>
     simp[NoAsms,call_ctx_rel_def]) >>
  `gas_origin_ptr_path F (DF H0,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     (s0,G0,tn0) (marksK ++ REPLICATE n F) (OK tout,Gout,tnout)` by
    (`gas_origin_ptr_path F (DF H0,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) marksK (OK tk,GK,tnK)` by
       (qpat_assum `!H. valid_horizon _ _ H esK.storage_trace ==> gas_origin_ptr_path F _ (s0,G0,tn0) _ _`
         (qspec_then `H0` mp_tac) >> simp[Abbr `H0`]) >>
     `gas_origin_ptr_path F (DF H0,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (tk,GK,tnK) (REPLICATE n F) (OK tg,GG,tnG)` by
       (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (tk,GK,tnK) _ _ /\ _`
         (qspec_then `H0` mp_tac) >> simp[Abbr `H0`]) >>
     `gas_origin_ptr_path F (DF H0,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) (marksK ++ REPLICATE n F) (OK tg,GG,tnG)` by
        metis_tac[gas_origin_ptr_path_append] >>
     dxrule gas_origin_ptr_path_append >>
     disch_then (qspecl_then [`tg`,`GG`,`tnG`,`[]`,`OK tout`,`Gout`,`tnout`] mp_tac) >> simp[]) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `contract_inv mods exps ctx cenv cx` mp_tac >>
     qpat_assum `MEM func ctx.ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods]) >>
  mp_tac (Q.INST [`sa` |-> `s4`,`sb` |-> `s5`,`s` |-> `tout`,`G` |-> `Gout`,
    `tn` |-> `tnout`,`dl` |-> `len`,
    `D0` |-> `DF (H0 : (bool # 256 word # type_value) list # num list)`,
    `explicit0` |-> `gas_explicit_sites ctx shadow_ctx`,
    `marks` |-> `marksK ++ REPLICATE n F`] calldata_memory_joint_run_no_phi) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `t7` (qx_choose_then `G7` (qx_choose_then `tn7`
    (qx_choose_then `p` (map_every assume_tac o CONJUNCTS))))) >>
  `ctor_immutable_kept lo [] cenv cx tout tnout t7 tn7` by
    (rewrite_tac[ctor_immutable_kept_def] >> simp[NoAsms] >>
     rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `t7.vs_memory = _` (fn eq => rewrite_tac[eq]) >>
         irule valueCopyTheory.mem_bytes_at_write_disjoint >>
         simp[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
     gen_tac >> strip_tac >>
     qpat_assum `tn7.t_mem = _` (fn eq =>
       qpat_assum `i IN tn7.t_mem` (mp_tac o REWRITE_RULE [eq])) >>
     simp[NoAsms,IN_DIFF,IN_UNION,GSPECIFICATION] >> decide_tac) >>
  `ctor_immutable_kept lo [] cenv cx tk tnK t7 tn7` by
    (irule (REWRITE_RULE [APPEND_NIL] (Q.INST [`as1` |-> `[]`,`as2` |-> `[]`]
      ctor_immutable_kept_append)) >> qexistsl_tac [`tout`,`tnout`] >> simp[]) >>
  `s0.vs_alloca_next <= tout.vs_alloca_next` by decide_tac >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at s4 x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at s4 x)` by
    (conj_tac >> rpt gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  `!H. valid_horizon cx st0 H esK.storage_trace ==>
     stmt_state_rel H ctx func cenv cx esK t7 /\
     storage_well_formed_on cx esK (FST H) /\
     ghost_inv_at (DF H) lo dframe cenv cx esK G7 tn7 t7 /\
     wb_frame cenv es esK sa s0 t7 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G7 tn7 /\
     return_buf_frame dframe cenv sa t7` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ _ tout /\ _`
       (qspec_then `H` (fn frame =>
         qpat_assum `valid_horizon cx st0 H esK.storage_trace`
           (map_every assume_tac o CONJUNCTS o MATCH_MP frame))) >>
     let
       val frames = Q.INST [`t` |-> `t7`,`sm` |-> `s4`,
         `G'` |-> `G7`,`tn'` |-> `tn7`] calldata_memory_frames
     in
       qpat_assum `ghost_inv_at (DF H) lo dframe cenv cx esK Gout tnout tout`
         (mp_then (Pat `ghost_inv_at _ _ _ _ _ _ _ _ _`)
           (qspecl_then [`tn7`,`tn0`,`t7`,`sa`,`s4`,`s0`,`func`,`es`,
             `ctx`,`H0`,`H`,`G7`,`G0`] mp_tac) frames)
     end >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H esK.storage_trace ==>
     gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (tg,GG,tnG) [] (OK t7,G7,tn7)` by
    (rpt strip_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
     qexistsl [`Gout`,`tout`,`tnout`] >> simp[]) >>
  suspend "call"
QED

Resume raw_call_calldata_word_success_to_call_kept[call]:
  `t7.vs_alloca_next = tout.vs_alloca_next /\ t7.vs_allocas = tout.vs_allocas /\
    t7.vs_initial_fmp = tout.vs_initial_fmp` by
    (qpat_assum `_ with <|vs_vars := _; vs_inst_idx := _; vs_memory := _; vs_fmp := _|> = _`
      (fn th => map_every (mp_tac o C AP_TERM th)
        [``venom_state_vs_alloca_next``,``venom_state_vs_allocas``,``venom_state_vs_initial_fmp``]) >>
     simp[]) >>
  `alloca_inv tout` by
    qpat_assum `stmt_state_rel H0 ctx func cenv cx esK tout`
      (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
  `ghost_sites_placed ctx G7 t7` by
    (`cs_extends s4 s5` by fs[ci_mono_def] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s4 s5)` by
       (rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts s4)`] opcode_every_msg_data_to_memory) >>
        simp[] >> disch_then (qspec_then `s4` mp_tac) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (tout,Gout,tnout) [] _`
       (qspecl_then [`DF H0`, `gas_explicit_sites ctx shadow_ctx`]
         (calldata_placement_from_path `s4` `s5`))) >>
  `alloca_history func t7` by
    (qpat_assum `!D explicit. gas_origin_ptr_path F _ (tout,Gout,tnout) [] (OK t7,G7,tn7)`
       (mp_tac o Q.SPECL [`DF H0`,`gas_explicit_sites ctx shadow_ctx`]) >>
     disch_then
       (mp_then (Pat `gas_origin_ptr_path F _ _ _ _`) mp_tac
          (Q.INST [`retaint` |-> `F`] body_full_path_alloca_history)) >>
     simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ _ t7 /\ _`
    (qspec_then `H0` (fn frame =>
      qpat_assum `valid_horizon cx st0 H0 esK.storage_trace`
        (map_every assume_tac o CONJUNCTS o MATCH_MP frame))) >>
  `allocas_from lo t7 /\ s0.vs_alloca_next <= t7.vs_alloca_next /\ lo <= t7.vs_alloca_next` by
    (rpt conj_tac
     >- (rewrite_tac[allocas_from_def] >>
         qpat_assum `t7.vs_allocas = tout.vs_allocas` (fn th => rewrite_tac[th]) >>
         qpat_assum `allocas_from lo tout` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
     qpat_assum `t7.vs_alloca_next = tout.vs_alloca_next` (fn th => rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  `!p. safe_operand s4 p ==> eval_operand p t7 = eval_operand p tout /\
      op_prov G7 p = op_prov Gout p /\ op_taint tn7 p = op_taint tnout p` by
    (qpat_assum `!x. not_fresh_at s4 x ==> _ /\ _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >> Cases >>
     simp[safe_operand_def,eval_operand_def,op_prov_def,op_taint_def]) >>
  `!p. safe_operand s3 p ==> eval_operand p tout = eval_operand p tg /\
      op_taint tnout p = op_taint tnG p` by
    (qpat_assum `!x. not_fresh_at s3 x ==> _ /\ _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >> Cases >>
     simp[safe_operand_def,eval_operand_def,op_taint_def]) >>
  `safe_operand s3 gas` by
    (Cases_on `go` >> fs[] >>
     metis_tac[emit_op_safe_operand,raw_call_kwarg_mem,safe_operand_mono,EVERY_MEM]) >>
  `safe_operand s2 vop` by
    (Cases_on `ext_call_kwarg EKValue flags.rcf_kws xs` >> simp[Abbr `vop`] >>
     qpat_assum `ext_call_kwarg EKValue flags.rcf_kws xs = SOME _`
       (mp_tac o MATCH_MP (SPEC_ALL raw_call_kwarg_mem)) >>
     qpat_assum `EVERY (safe_operand s2) (addr::xs)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
  `safe_operand s4 ov /\ safe_operand s4 op` by
    (qpat_assum `!x. ov = Var x \/ op = Var x ==> _` mp_tac >>
     qpat_assum `op_prov Gout ov = _` mp_tac >>
     qpat_assum `op_prov Gout op = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `ov` >> Cases_on `op` >>
     simp[safe_operand_def,op_prov_def]) >>
  `safe_operand s5 len /\ safe_operand s5 dp` by
    (qpat_assum `compile_msg_data_to_memory s4 = ((dp,len),s5)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> disch_tac >>
     drule dallocaCalldataTheory.calldata_memory_insts >> strip_tac >>
     drule calldata_memory_placement >> strip_tac >>
     simp[not_fresh_at_def,safe_operand_def,ASCIInumbersTheory.toString_11] >>
     decide_tac) >>
  `safe_operand s2 addr` by
    qpat_assum `EVERY (safe_operand s2) (addr::xs)`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [EVERY_DEF]) >>
  `EVERY (safe_operand s5) [addr;len;dp;gas;vop;ov;op]` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`safe_operand s2 addr`,`safe_operand s2 vop`,`safe_operand s3 gas`,
        `safe_operand s4 ov`,`safe_operand s4 op`,`safe_operand s5 dp`,`safe_operand s5 len`,
        `s2.cs_next_var <= s4.cs_next_var`,`s3.cs_next_var <= s4.cs_next_var`,
        `s4.cs_next_var <= s5.cs_next_var`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[] >> metis_tac[safe_operand_mono,arithmeticTheory.LESS_EQ_TRANS]) >>
  `!p. safe_operand s2 p ==> eval_operand p t7 = eval_operand p tk /\
     op_taint tn7 p = op_taint tnK p` by
    (qx_gen_tac `arg_op` >> disch_tac >>
     `safe_operand s3 arg_op /\ safe_operand s4 arg_op` by
       (map_every (fn pat => qpat_assum pat mp_tac)
         [`safe_operand s2 arg_op`,`s2.cs_next_var <= s3.cs_next_var`,`s2.cs_next_var <= s4.cs_next_var`] >>
        POP_ASSUM_LIST (K all_tac) >> metis_tac[safe_operand_mono]) >>
     map_every (fn (frame, safe) => qpat_assum frame (fn th =>
       qpat_assum safe (mp_tac o MATCH_MP th)))
       [(`!p. safe_operand s4 p ==> _`,`safe_operand s4 arg_op`),
        (`!p. safe_operand s3 p ==> _`,`safe_operand s3 arg_op`),
        (`!p. safe_operand s2 p ==> eval_operand p tg = _ /\ _`,`safe_operand s2 arg_op`)] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `safe_operand s4 gas` by (irule safe_operand_mono >> qexists_tac `s3` >> simp[]) >>
  `eval_operand gas t7 = SOME gw /\ op_taint tn7 gas = {}` by
    (map_every (fn (frame, safe) => qpat_assum frame (fn th =>
       qpat_assum safe (mp_tac o MATCH_MP th)))
       [(`!p. safe_operand s4 p ==> _`,`safe_operand s4 gas`),
        (`!p. safe_operand s3 p ==> _`,`safe_operand s3 gas`)] >>
     simp[]) >>
  `eval_operand addr t7 = SOME (w2w target) /\
    eval_operand vop t7 = SOME (n2w amount)` by
    (qpat_assum `!p. safe_operand s2 p ==> eval_operand p t7 = _ /\ _` (fn frame =>
      map_every (fn pat => qpat_assum pat (mp_tac o MATCH_MP frame))
        [`safe_operand s2 addr`,`safe_operand s2 vop`]) >>
     simp[Abbr `vop`]) >>
  `!g. OPTION_BIND (ext_call_kwarg EKGas flags.rcf_kws kvs) dest_NumV = SOME g ==>
      g = w2n gw` by
    (gen_tac >> disch_tac >>
     qpat_assum `!g. OPTION_BIND _ _ = _ ==> ?p w. _`
       (drule_then (qx_choose_then `gas_op` (qx_choose_then `gas_word`
         (map_every assume_tac o CONJUNCTS)))) >>
     `go = SOME gas_op` by
       (qpat_assum `go = ext_call_kwarg EKGas flags.rcf_kws xs` (fn th => rewrite_tac[th]) >>
        first_assum ACCEPT_TAC) >>
     `gas = gas_op` by
       (qpat_assum `go = SOME gas_op` mp_tac >>
        qpat_assum `(case go of NONE => emit_op GAS [] s2 | SOME chosen => (chosen,s2)) = (gas,s3)` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> Cases_on `go` >> simp[] >> metis_tac[]) >>
     `safe_operand s2 gas_op` by
       (qpat_assum `ext_call_kwarg EKGas flags.rcf_kws xs = SOME gas_op`
          (mp_tac o MATCH_MP (SPEC_ALL raw_call_kwarg_mem)) >>
        qpat_assum `EVERY (safe_operand s2) (addr::xs)` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
     qpat_assum `!p. safe_operand s2 p ==> eval_operand p t7 = _ /\ _`
       (fn frame => qpat_assum `safe_operand s2 gas_op` (mp_tac o CONJUNCT1 o MATCH_MP frame)) >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`eval_operand gas_op tk = SOME gas_word`,`eval_operand gas t7 = SOME gw`,
        `gas = gas_op`,`g = w2n gas_word`] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[optionTheory.SOME_11]) >>
  `cap = 0 ==> ov = op` by
    (qpat_assum `compile_raw_call_outbuf cap s3 = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `cap = 0` >>
     simp[compile_raw_call_outbuf_def, comp_bind_def, comp_return_def] >>
     pairarg_tac >> simp[] >> metis_tac[]) >>
  `FLOOKUP t7.vs_allocas s3.cs_next_id = SOME (ob,payload)` by
    (qpat_assum `t7.vs_allocas = tout.vs_allocas` (fn th => rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`H` |-> `H0`, `s` |-> `t7`, `es` |-> `esK`,
    `sa` |-> `s3`, `sb` |-> `s4`]
    (INST_TYPE [alpha |-> ``:256``] raw_call_outbuf_separated)) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `tout.vs_call_ctx.cc_calldata = cx.txn.calldata`
    (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq])) >>
  `w2n tout.vs_fmp + LENGTH cx.txn.calldata <= w2n t7.vs_fmp` by
    (qpat_assum `w2n t7.vs_fmp = _` (fn th => rewrite_tac[th]) >>
     simp[venomLayoutTheory.ceil32_ge]) >>
  `!j. w2n tout.vs_fmp <= j /\ j < w2n tout.vs_fmp + LENGTH cx.txn.calldata ==>
       j NOTIN tn7.t_mem` by simp[] >>
  `op_taint tnK vop = {}` by
    (Cases_on `ext_call_kwarg EKValue flags.rcf_kws xs` >> simp[Abbr `vop`,op_taint_def] >>
     qpat_assum `ext_call_kwarg EKValue flags.rcf_kws xs = SOME _`
       (mp_tac o MATCH_MP (SPEC_ALL raw_call_kwarg_mem)) >>
     qpat_assum `EVERY (\x. op_taint tnK x = {}) (addr::xs)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM,op_taint_def] >> metis_tac[]) >>
  `op_taint tnK addr = {}` by
    (qpat_assum `EVERY (\x. op_taint tnK x = {}) (addr::xs)`
       (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE bool_ss [EVERY_DEF])) >>
  `EVERY (\x. op_taint tn7 x = {}) [addr;len;dp;gas;vop]` by
    (qpat_assum `!p. safe_operand s2 p ==> eval_operand p t7 = _ /\ _` (fn frame =>
      map_every (fn pat => qpat_assum pat (mp_tac o CONJUNCT2 o MATCH_MP frame))
        [`safe_operand s2 addr`,`safe_operand s2 vop`]) >>
     simp[]) >>
  `~(flags.rcf_is_delegate /\ flags.rcf_is_static)` by
    (qpat_assum `expr_body_pre_mods mods cenv cx env (Call _ (RawCallCalldataTarget flags) _ _) es`
       (mp_tac o MATCH_MP raw_call_calldata_pre) >>
     simp[NoAsms]) >>
  qpat_assum `!p. safe_operand s4 p ==> eval_operand p t7 = _ /\ _` (fn frame =>
    map_every (fn pat => qpat_assum pat (map_every assume_tac o CONJUNCTS o MATCH_MP frame))
      [`safe_operand s4 ov`,`safe_operand s4 op`]) >>
  qunabbrev_tac `cap` >> qunabbrev_tac `payload` >> qunabbrev_tac `vop` >>
  qexistsl_tac [`n`,`tg`,`GG`,`tnG`,`t7`,`G7`,`tn7`,`av`,`kvs`,`target`,`amount`,
                `gw`,`w2n tout.vs_fmp`,`ob`] >>
  ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (tk,GK,tnK) _ _ /\ _`
        (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `vo = ext_call_kwarg EKValue flags.rcf_kws xs` SUBST_ALL_TAC >>
  suspend "continuation"
QED

Resume raw_call_calldata_word_success_to_call_kept[continuation]:
  qpat_assum `flags.rcf_is_delegate \/ flags.rcf_is_static ==> amount = 0`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [DISJ_IMP_THM]) >>
  qpat_assum `~(flags.rcf_is_delegate /\ flags.rcf_is_static)`
    (assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  qpat_assum `!g. OPTION_BIND (ext_call_kwarg EKGas _ _) _ = SOME g ==> _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `EVERY (\x. op_taint tn7 x = {}) [addr;len;dp;gas;_]`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE bool_ss [EVERY_DEF]) >>
  qpat_assum `EVERY (safe_operand s5) [addr;len;dp;gas;_;ov;op]`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE bool_ss [EVERY_DEF]) >>
  `!x. MEM (Var x) [addr;len;dp;gas;
       (case ext_call_kwarg EKValue flags.rcf_kws xs of NONE => Lit 0w | SOME v => v);ov;op] ==>
       not_fresh_at s5 x` by
    (qx_gen_tac `x` >> disch_tac >>
     qpat_assum `EVERY (safe_operand s5) [addr;len;dp;gas;_;ov;op]` (fn every =>
       qpat_assum `MEM (Var x) _`
         (mp_tac o CONJUNCT1 o REWRITE_RULE [safe_operand_def] o
          MATCH_MP (REWRITE_RULE [EVERY_MEM] every))) >>
     simp[]) >>
  qpat_assum `!x. MEM (Var x) _ ==> not_fresh_at s5 x`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `!H. valid_horizon cx st0 H esK.storage_trace ==>
    stmt_state_rel H ctx func cenv cx esK t7 /\
    storage_well_formed_on cx esK (FST H) /\
    ghost_inv_at (DF H) lo dframe cenv cx esK G7 tn7 t7` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon cx st0 H esK.storage_trace ==> stmt_state_rel _ _ _ _ _ _ t7 /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `w2n t7.vs_initial_fmp <= w2n tout.vs_fmp` by
    (qpat_assum `t7.vs_initial_fmp = tout.vs_initial_fmp` (fn th => rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  `cx.txn.calldata <> [] ==> ?x. dp = Var x /\ ptr_covers G7 tn7 x t7 (LENGTH cx.txn.calldata)` by
    (disch_tac >> qexists_tac `p` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  map_every (fn pat => qpat_assum pat (fn th => RULE_ASSUM_TAC (REWRITE_RULE [SYM th])))
    [`eval_operand ov t7 = eval_operand ov tout`,`eval_operand op t7 = eval_operand op tout`,
     `op_prov G7 ov = op_prov Gout ov`,`op_prov G7 op = op_prov Gout op`,
     `op_taint tn7 ov = op_taint tnout ov`,`op_taint tn7 op = op_taint tnout op`] >>
  simp[NoAsms,expr_has_effect_thm,lowered_value_type_def,vyperASTTheory.expr_type_def,w2n_lt] >>
  PURE_ONCE_REWRITE_TAC
    [Q.SPECL [`32`,`(flags.rcf_max_outsize + 31) DIV 32`] MULT_COMM,
     Q.SPECL [`LENGTH cx.txn.calldata`,`w2n tout.vs_fmp`] ADD_COMM] >>
  rpt conj_tac >> asm_rewrite_tac [] >>
   disj2_tac >> disj2_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise raw_call_calldata_word_success_to_call_kept

Theorem raw_call_calldata_word_success_to_call:
  expr_body_pre_mods mods cenv cx env
    (Call (raw_call_return_type flags) (RawCallCalldataTarget flags) (a::kws) NONE) es /\
  type_alloc_ok cenv (raw_call_return_type flags) /\
  flags.rcf_max_outsize < dimword (:256) /\
  compile_expr cenv ty
    (Call (raw_call_return_type flags) (RawCallCalldataTarget flags) (a::kws) NONE) sa = (vv,sb) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ gas_shadow_context ctx shadow_ctx /\
  gas_shadow_function func shadow_func /\ ctx_inst_ids_distinct ctx /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_frame dframe cenv sa s0 /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0) /\
  (case go of NONE => emit_op GAS [] s2 | SOME g => (g,s2)) = (gas,s3) /\
  (case go of NONE => emit_op GAS [] h2 | SOME g => (g,h2)) = (gas,h3) /\
  gas_shadow_state s2 h2 /\ fn_has_code h2 h3 shadow_func /\
  vo = ext_call_kwarg EKValue flags.rcf_kws xs /\ go = ext_call_kwarg EKGas flags.rcf_kws xs /\
  compile_raw_call_outbuf flags.rcf_max_outsize s3 = ((ov,op),s4) /\
  compile_msg_data_to_memory s4 = ((dp,len),s5) /\
  compile_raw_call_finish addr dp len gas (case vo of NONE => Lit 0w | SOME v => v)
    (if flags.rcf_is_delegate then DelegateCall
     else if flags.rcf_is_static then StaticCall else RegularCall)
    flags.rcf_max_outsize flags.rcf_revert_on_failure ov op s5 = (result,sb) /\
  ci_mono sa s2 /\ ci_mono s2 s3 /\ ci_mono s3 s4 /\ ci_mono s4 s5 /\
  fn_has_code s2 s3 func /\ fn_has_code s3 s4 func /\ fn_has_code s4 s5 func /\
  EVERY (safe_operand s2) (addr::xs) /\
  (!tail. eval_exprs cx (a::kws)
    (es with gas_obs := gas_explicit marksK s0.vs_gas_readings ++ tail) =
      (INL vs,esK with gas_obs := tail)) /\
  storage_trace_domain cx st0 esK.storage_trace /\
  (!H. valid_horizon cx st0 H esK.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s0,G0,tn0) marksK (OK tk,GK,tnK)) /\
  (!H. valid_horizon cx st0 H esK.storage_trace ==>
    typed_args_post H ctx func cenv cx es sa s0 esK (a::kws) (addr::xs) vs tk /\
    ghost_inv_at (DF H) lo dframe cenv cx esK GK tnK tk) /\
  tk.vs_current_bb = s2.cs_current_bb /\ tk.vs_inst_idx = LENGTH s2.cs_current_insts /\
  alloca_history func tk /\ s0.vs_alloca_next <= tk.vs_alloca_next /\
  ghost_sites_placed ctx GK tk /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 GK tnK /\
  EVERY (\x. op_taint tnK x = {}) (addr::xs) /\ ~tk.vs_halted /\ esK.gas_obs = [] ==>
  ?n tg GG tnG t7 G7 tn7 av kvs target amount gw ib ob.
    vs = av::kvs /\ dest_AddressV av = SOME target /\
    LENGTH kvs = LENGTH flags.rcf_kws /\ raw_call_value flags.rcf_kws kvs = SOME amount /\
    (case go of NONE => n = 1 | SOME g => gas = g /\ n = 0) /\
    (!H. valid_horizon cx st0 H esK.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (tk,GK,tnK) (REPLICATE n F) (OK tg,GG,tnG)) /\
    (!H. valid_horizon cx st0 H esK.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (tg,GG,tnG) [] (OK t7,G7,tn7)) /\
    (^calldata_call_pre)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac raw_call_calldata_word_success_to_call_kept >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then
    [`n`,`tg`,`GG`,`tnG`,`t7`,`G7`,`tn7`,`av`,`kvs`,`target`,`amount`,`gw`,`ib`,`ob`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`,`tg`,`GG`,`tnG`,`t7`,`G7`,`tn7`,`av`,`kvs`,`target`,`amount`,`gw`,`ib`,`ob`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED


Theorem raw_calldata_operand_body_pre_mods[local]:
  expr_body_pre_mods mods cenv cx env
    (Call ann (RawCallCalldataTarget flags) args NONE) es /\
  MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
  expr_body_pre_mods mods cenv cx env e ee
Proof
  strip_tac >>
  gvs[expr_body_pre_mods_def, well_typed_expr_def, vyperTypeCallGraphTheory.int_calls_expr_def,
      byte_widths_expr_def, allocLimitsTheory.alloc_limits_expr_def,
      supportedExprTraverseTheory.supported_expr_exists_def,
      supportedExprTraverseTheory.supported_exprs_exists_every, EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[supportedExprTraverseTheory.expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem]
QED

Theorem raw_calldata_compiler_word_cuts[local]:
  compile_expr cenv ty (Call ann (RawCallCalldataTarget flags) (a::kws) NONE) sa =
    (vv,sb) /\ expr_type a = BaseT AddressT /\
  EVERY (\e. expr_type e = BaseT (UintT 256)) kws /\
  LENGTH kws = LENGTH flags.rcf_kws /\
  EVERY (\k. k = EKValue \/ k = EKGas) flags.rcf_kws ==>
  ?addr xs gas ov op dp len result s2 s3 s4 s5.
    lower_word_args cenv expr_type (a::kws) sa = (addr::xs,s2) /\
    (case ext_call_kwarg EKGas flags.rcf_kws xs of
       SOME g => (g,s2) | NONE => emit_op GAS [] s2) = (gas,s3) /\
    compile_raw_call_outbuf flags.rcf_max_outsize s3 = ((ov,op),s4) /\
    compile_msg_data_to_memory s4 = ((dp,len),s5) /\
    compile_raw_call_finish addr dp len gas
      (case ext_call_kwarg EKValue flags.rcf_kws xs of SOME v => v | NONE => Lit 0w)
      (if flags.rcf_is_delegate then DelegateCall
       else if flags.rcf_is_static then StaticCall else RegularCall)
      flags.rcf_max_outsize flags.rcf_revert_on_failure ov op s5 = (result,sb) /\
    vv = (if flags.rcf_max_outsize = 0 then StackValue ann result
          else LocatedValue ann (mk_ptr result LocMemory)) /\
    ci_mono sa s2 /\ ci_mono s2 s3 /\ ci_mono s3 s4 /\ ci_mono s4 s5 /\
    cs_extends s5 sb
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac raw_call_calldata_compile >>
  drule_all_then strip_assume_tac raw_call_kwargs_word_args >>
  `lower_word_args cenv expr_type (a::kws) sa = (addr::xs,s2)` by
    simp[lower_word_args_cons, raw_call_calldata_word_args] >>
  `ci_mono sa s2` by metis_tac[ci_mono_lower_word_args] >>
  `ci_mono s2 s3` by
    (Cases_on `go` >> gvs[] >>
     metis_tac[ci_mono_emit_op,ci_mono_refl,pairTheory.SND]) >>
  `ci_mono s3 s4` by
    (qspecl_then [`flags.rcf_max_outsize`,`s3`] mp_tac
      ci_mono_compile_raw_call_outbuf >> simp[]) >>
  `ci_mono s4 s5` by
    (qspec_then `s4` mp_tac ci_mono_compile_msg_data_to_memory >> simp[]) >>
  `cs_extends s5 sb` by
    metis_tac[ci_mono_compile_raw_call_finish,ci_mono_def,pairTheory.SND] >>
  qexistsl_tac [`addr`,`xs`,`gas`,`ov`,`op`,`dp`,`len`,`result`,
                `s2`,`s3`,`s4`,`s5`] >>
  qpat_assum `go = _` (rewrite_tac o single o SYM) >>
  qpat_assum `vo = _` (rewrite_tac o single o SYM) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem raw_calldata_gas_cut_shadow[local]:
  (case go of SOME g => (g,s) | NONE => emit_op GAS [] s) = (gas,t) /\
  (case go of SOME g => (g,h) | NONE => emit_op GAS [] h) = (gas',t') /\
  gas_shadow_state s h ==> gas = gas' /\ gas_shadow_state t t'
Proof
  Cases_on `go` >> simp[] >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`opc` |-> `GAS`, `opc'` |-> `GAS`, `ops` |-> `[]`]
    gas_shadow_compiles_emit_op) >>
  rewrite_tac[gas_shadow_compiles_def] >>
  disch_then (qspecl_then [`s`,`h`] mp_tac) >> simp[]
QED

Theorem raw_call_calldata_word_schedule:
  expr_body_pre_mods mods cenv cx env (Call ann (RawCallCalldataTarget flags) args dflt) es /\
  compile_expr cenv ty (Call ann (RawCallCalldataTarget flags) args dflt) sa = (vv,sb) /\
  compile_expr (gas_shadow_env T cenv) ty
    (gas_shadow_expr (Call ann (RawCallCalldataTarget flags) args dflt)) shadow_sa =
      (vv,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  ?a kws addr xs vo go gas ov op dp len result s2 s3 s4 s5 h2 h3.
    args = a::kws /\ dflt = NONE /\ ann = raw_call_return_type flags /\
    flags.rcf_max_outsize < dimword (:256) /\
    expr_sim_inv_mods mods cenv cx env es /\ type_alloc_ok cenv (raw_call_return_type flags) /\
    (!e ee. MEM e (a::kws) /\ expr_sim_inv_mods mods cenv cx env ee ==>
      expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)) /\
    lower_word_args cenv expr_type (a::kws) sa = (addr::xs,s2) /\
    lower_word_args (gas_shadow_env T cenv) expr_type
      (MAP gas_shadow_expr (a::kws)) shadow_sa = (addr::xs,h2) /\
    vo = ext_call_kwarg EKValue flags.rcf_kws xs /\
    go = ext_call_kwarg EKGas flags.rcf_kws xs /\
    (case go of SOME g => (g,s2) | NONE => emit_op GAS [] s2) = (gas,s3) /\
    (case go of SOME g => (g,h2) | NONE => emit_op GAS [] h2) = (gas,h3) /\
    compile_raw_call_outbuf flags.rcf_max_outsize s3 = ((ov,op),s4) /\
    compile_msg_data_to_memory s4 = ((dp,len),s5) /\
    compile_raw_call_finish addr dp len gas
      (case vo of SOME v => v | NONE => Lit 0w)
      (if flags.rcf_is_delegate then DelegateCall
       else if flags.rcf_is_static then StaticCall else RegularCall)
      flags.rcf_max_outsize flags.rcf_revert_on_failure ov op s5 = (result,sb) /\
    vv = (if flags.rcf_max_outsize = 0 then StackValue ann result
          else LocatedValue ann (mk_ptr result LocMemory)) /\
    gas_shadow_state s2 h2 /\ gas_shadow_state s3 h3 /\
    EVERY (safe_operand s2) (addr::xs) /\
    ci_mono sa s2 /\ ci_mono s2 s3 /\ ci_mono s3 s4 /\ ci_mono s4 s5 /\
    ci_mono shadow_sa h2 /\ ci_mono h2 h3 /\
    cs_extends s5 sb /\ cs_extends h3 shadow_sb /\
    fn_has_code sa s2 func /\ fn_has_code s2 s3 func /\
    fn_has_code s3 s4 func /\ fn_has_code s4 s5 func /\
    fn_has_code shadow_sa h2 shadow_func /\ fn_has_code h2 h3 shadow_func
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?a kws. args = a::kws /\ expr_type a = BaseT AddressT /\
     LENGTH kws = LENGTH flags.rcf_kws /\ raw_call_kws_ok flags kws /\
     ann = raw_call_return_type flags /\ dflt = NONE /\
     flags.rcf_max_outsize < dimword (:256)` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     Cases_on `args` >> simp[well_typed_expr_def]) >>
  gvs[] >> drule_then strip_assume_tac raw_call_kwargs_types >>
  `expr_sim_inv_mods mods cenv cx env es /\
   type_alloc_ok cenv (raw_call_return_type flags)` by
    fs[expr_body_pre_mods_def, allocLimitsTheory.alloc_limits_expr_def] >>
  `!e ee. MEM e (a::kws) /\ expr_sim_inv_mods mods cenv cx env ee ==>
    expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- metis_tac[raw_calldata_operand_body_pre_mods]
     >> fs[EVERY_MEM, is_word_type_def]) >>
  `wb_args_shape cenv expr_type (a::kws)` by
    (rewrite_tac[wb_args_shape_def] >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!e ee. MEM e (a::kws) /\ _ ==> _`
       (qspecl_then [`e`,`es`] mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
     drule_all_then ACCEPT_TAC bodyAppendLocalSourceTheory.expr_body_pre_mods_lower_value_word_shape) >>
  drule_all_then strip_assume_tac raw_calldata_compiler_word_cuts >>
  drule_all_then strip_assume_tac lower_word_args_shape_ready >>
  `EVERY (safe_operand s2) (addr::xs)` by
    (qpat_assum `EVERY _ (addr::xs)` mp_tac >>
     pure_rewrite_tac[EVERY_MEM,safe_operand_def] >> simp[]) >>
  qpat_x_assum `compile_expr cenv _ _ sa = _` kall_tac >>
  qpat_x_assum `compile_expr _ _ (gas_shadow_expr _) _ = _`
    (assume_tac o PURE_REWRITE_RULE [gas_shadow_expr_def, MAP, OPTION_MAP_DEF]) >>
  `expr_type (gas_shadow_expr a) = BaseT AddressT /\
   EVERY (\e. expr_type e = BaseT (UintT 256)) (MAP gas_shadow_expr kws)` by
    simp[gas_shadow_expr_type, EVERY_MAP, combinTheory.o_DEF] >>
  `LENGTH (MAP gas_shadow_expr kws) = LENGTH flags.rcf_kws` by simp[] >>
  drule_all_then (qx_choose_then `haddr`
    (qx_choose_then `hxs` (qx_choose_then `hgas` strip_assume_tac)))
    raw_calldata_compiler_word_cuts >>
  rename1 `lower_word_args _ _ _ shadow_sa = (haddr::hxs,h2)` >>
  rename1 `ci_mono h2 h3` >>
  `addr = haddr /\ xs = hxs /\ gas_shadow_state s2 h2` by
    (`gas_shadow_compiles (lower_word_args cenv expr_type (a::kws))
        (lower_word_args (gas_shadow_env T cenv) expr_type (MAP gas_shadow_expr (a::kws)))` by
       simp[gas_shadow_compiles_lower_word_args, gas_shadow_expr_type] >>
     qpat_x_assum `gas_shadow_compiles _ _`
       (mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
     disch_then (qspecl_then [`sa`,`shadow_sa`] mp_tac) >> simp[]) >>
  qpat_x_assum `addr = haddr` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `xs = hxs` (SUBST_ALL_TAC o SYM) >>
  drule_all_then strip_assume_tac raw_calldata_gas_cut_shadow >>
  `cs_extends h3 shadow_sb` by
    metis_tac[ci_mono_def, cs_extends_trans] >>
  qexistsl_tac [`addr`,`xs`,`gas`,`ov`,`op`,`dp`,`len`,`result`,
                `s2`,`s3`,`s4`,`s5`,`h2`,`h3`] >>
  fs[ci_mono_def] >> rpt conj_tac
  >- metis_tac[]
  >> metis_tac[fn_has_code_mid,cs_extends_trans,cs_extends_refl]
QED

Theorem raw_call_calldata_vv_full[local]:
  body_exprs_full_ok_mods mods exps cx args /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env (Call ann (RawCallCalldataTarget flags) args dflt) es ==>
  expr_vv_sim_full F (DF,lo,dframe,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Call ann (RawCallCalldataTarget flags) args dflt) es
Proof
  strip_tac >> rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule_all raw_call_calldata_word_schedule >>
  disch_then (qx_choosel_then
    [`a`,`kws`,`addr`,`xs`,`vo`,`go`,`gas`,`ov`,`op`,`dp`,`len`,`result`,
     `s2`,`s3`,`s4`,`s5`,`h2`,`h3`] (strip_assume_tac)) >>
  `cenv.ce_modules = mods` by metis_tac[bodyInvCodePropsTheory.contract_inv_cenv_modules] >>
  qpat_x_assum `args = a::kws` SUBST_ALL_TAC >>
  qpat_x_assum `ann = raw_call_return_type flags` SUBST_ALL_TAC >>
  qpat_x_assum `dflt = NONE` SUBST_ALL_TAC >>
  rewrite_tac[raw_call_calldata_eval] >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all_path >>
  BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_values >>
      qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` (irule_at Any) >> gvs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_values >> simp[])
  >~ [`storage_trace_frame (eval_exprs _ _)`]
  >- simp[cj 6 vyperStorageTraceTheory.evaluate_storage_trace_frame]
  >~ [`storage_trace_frame _`]
  >- (rpt gen_tac >> irule vyperStorageTraceTheory.storage_trace_frame_ignore_bind >>
      simp[vyperStorageTraceTheory.storage_trace_frame_checks] >>
      irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[vyperStorageTraceTheory.storage_trace_frame_lifts] >> gen_tac >>
      irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[vyperStorageTraceTheory.storage_trace_frame_lifts,
           vyperStorageTraceTheory.storage_trace_frame_raw_call]) >>
  qabbrev_tac `PK = (\H (rr : value list + vyperState$exception) mid G tn t.
    (?vs. rr = INL vs /\
      typed_args_post H ctx func cenv cx es sa s0 mid (a::kws) (addr::xs) vs t /\
      t.vs_current_bb = s2.cs_current_bb /\
      t.vs_inst_idx = LENGTH s2.cs_current_insts /\
      ghost_sites_placed ctx G t /\
      alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo dframe cenv cx mid G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      EVERY (\x. op_taint tn x = {}) (addr::xs) /\
      ctor_immutable_kept lo (FLAT (MAP (expr_accesses cenv.ce_modules) (a::kws)))
        cenv cx s0 tn0 t tn) /\ ~t.vs_halted /\ mid.gas_obs = [])` >>
  qexists_tac `PK` >> reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      irule_at Any lower_word_args_by_type_sim_full_kept >>
      qexistsl_tac [`addr::xs`,`expr_type`,`tops`,`s2`,`h2`,`shadow_sa`,
        `shadow_func`,`sa`,`mods`,`exps`,`env`,`dframe`] >>
      simp[Abbr `PK`,gas_shadow_expr_type] >>
      conj_tac
      >- (qpat_assum `!e ee. MEM e (a::kws) /\ _ ==> _` mp_tac >> simp[]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qx_genl_tac [`H`,`rr`,`ee`,`r`] >> Cases_on `rr` >>
      simp[wb_args_exit_def,stmtSimPropsTheory.expr_exit_INR_type,
           exprSimDefsTheory.halt_exit_def]) >>
  qx_genl_tac [`marksK`,`resK`,`esK`,`GK`,`tnK`,`tk`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon esK.storage_trace)
     esK.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_x_assum `!H. valid_horizon _ _ H esK.storage_trace ==> PK _ _ _ _ _ _`
    (fn th => qpat_x_assum `Abbrev (PK = _)`
       (fn ab => assume_tac (BETA_RULE
          (REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] ab] th)))) >>
  qpat_assum `!H. valid_horizon _ _ H esK.storage_trace ==> (?vs. _) /\ _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `resK = INL vs` SUBST_ALL_TAC >>
  `!H. valid_horizon cx st0 H esK.storage_trace ==>
    typed_args_post H ctx func cenv cx es sa s0 esK (a::kws) (addr::xs) vs tk /\
    ghost_inv_at (DF H) lo dframe cenv cx esK GK tnK tk` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H esK.storage_trace ==> (?vs. _) /\ _`
       (qspec_then `H` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then strip_assume_tac >> gvs[]) >>
  mp_tac raw_call_calldata_word_success_to_call_kept >>
  impl_tac >- (asm_simp_tac std_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then
    [`n`,`tg`,`GG`,`tnG`,`t7`,`G7`,`tn7`,`av`,`kvs`,`target`,`amount`,`gw`,`ib`,`ob`]
    (map_every assume_tac o CONJUNCTS)) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules
     (Call (raw_call_return_type flags) (RawCallCalldataTarget flags) (a::kws) NONE))
     cenv cx s0 tn0 t7 tn7` by
    (irule ctor_immutable_kept_accesses_mono >>
     qexists_tac `FLAT (MAP (expr_accesses cenv.ce_modules) (a::kws))` >>
     reverse conj_tac
     >- (irule (REWRITE_RULE [APPEND_NIL] (Q.INST [`as2` |-> `[]`]
           ctor_immutable_kept_append)) >> qexistsl_tac [`tk`,`tnK`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     POP_ASSUM_LIST (K all_tac) >>
     `!xs e. MEM e xs ==> !acc. MEM acc (accesses_expr e) ==>
        MEM acc (accesses_exprs xs)` by
       (Induct >> simp[accesses_expr_def] >> metis_tac[]) >>
     simp[expr_accesses_def,reached_functions_def,accesses_expr_def,
          int_calls_expr_def,int_calls_exprs_FLAT_MAP,
          MEM_nub,MAP_APPEND,FLAT_APPEND,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
     metis_tac[]) >>
  disj1_tac >> qexists_tac `vs` >>
  conj_tac >- REFL_TAC >>
  qpat_x_assum `vs = av::kvs` SUBST_ALL_TAC >>
  `!err. vyperState$assert T err = vyperState$return ()` by
    simp[FUN_EQ_THM,vyperStateTheory.assert_def,vyperStateTheory.return_def] >>
  qpat_assum `!err. vyperState$assert T err = vyperState$return ()` (fn pass =>
    simp[vyperStateTheory.type_check_def,vyperStateTheory.lift_option_type_def,
         vyperStateTheory.ignore_bind_def,vyperStateTheory.bind_return,pass]) >>
  `storage_trace_frame (eval_raw_call cx flags target cx.txn.calldata amount
    (ext_call_kwarg EKGas flags.rcf_kws kvs))` by
    simp[vyperStorageTraceTheory.storage_trace_frame_raw_call] >>
  irule gas_outcome_full_mods_generated_prefix >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`GG`,`n`,`tg`,`tnG`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule gas_outcome_full_mods_generated_prefix >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G7`,`0`,`t7`,`tn7`] >>
  conj_tac >- simp[] >>
  mp_tac calldata_call_full >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `cenv.ce_modules = mods` (fn eq => PURE_REWRITE_TAC [SYM eq]) >>
  disch_then (mp_then Any irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono) >>
  Cases_on `flags.rcf_max_outsize = 0` >>
  simp[lowered_value_type_def,vyperASTTheory.expr_type_def,vv_location_def,mk_ptr_def] >>
  rpt gen_tac >> disch_then (qx_choose_then `tv` strip_assume_tac) >>
  qexists_tac `tv` >> simp[] >>
  irule (REWRITE_RULE [APPEND_NIL] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
  qexistsl_tac [`t7`,`tn7`] >>
  qpat_assum `cenv.ce_modules = mods` (fn eq => pure_rewrite_tac[SYM eq]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem raw_call_calldata_expr_full_ok:
  !cx ty flags es v19.
    body_exprs_full_ok_mods mods exps cx es ==>
    body_expr_full_ok_mods mods exps cx (Call ty (RawCallCalldataTarget flags) es v19)
Proof
  map_every qx_gen_tac [`cx`,`ann`,`flags`,`args`,`dflt`] >> disch_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  map_every qx_gen_tac
    [`DF`,`lo`,`dframe`,`PG`,`src`,`tops`,`ctx`,`shadow_ctx`,`func`,`shadow_func`,
     `cenv`,`env`,`ty`,`es`] >> strip_tac >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >> gvs[] >>
  drule_all_then assume_tac raw_call_calldata_vv_full >>
  conj_tac
  >- (simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
      irule bodyFullOfVVTheory.expr_sim_full_of_vv >> simp[] >>
      conj_tac
      >- (rpt strip_tac >>
          `type_memory_bytes cenv ann = type_memory_size rt` by
            (irule typedMemoryCopyTheory.typed_copy_memory_size >>
             qexists_tac `get_tenv cx` >> fs[vyperASTTheory.expr_type_def] >>
             drule expr_body_pre_mods_inv >>
             disch_then (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
             simp[] >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
          `alloc_limits_expr cenv (Call ann (RawCallCalldataTarget flags) args dflt)` by
            fs[expr_body_pre_mods_def] >>
          drule alloc_limits_expr_type_alloc_ok >>
          simp[vyperASTTheory.expr_type_def, allocLimitsTheory.type_alloc_ok_def]) >>
      drule bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
      simp[optionTheory.IS_SOME_EXISTS, vyperASTTheory.expr_type_def] >> strip_tac >>
      qexists_tac `x` >> simp[] >> rpt strip_tac >>
      `env.type_defs = get_tenv cx` by
        (drule expr_body_pre_mods_inv >>
         disch_then (mp_tac o MATCH_MP expr_sim_inv_mods_env) >>
         fs[vyperTypeInvariantsTheory.env_consistent_def,
            vyperTypeInvariantsTheory.env_context_consistent_def]) >>
      `expr_body_pre_mods mods cenv cx env (Call ann (RawCallCalldataTarget flags) args dflt)
        (es with gas_obs := gs)` by fs[expr_body_pre_mods_def] >>
      `bind (eval_expr cx (Call ann (RawCallCalldataTarget flags) args dflt))
         (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
        simp[vyperStateTheory.bind_def] >>
      drule_all (REWRITE_RULE [ETA_THM] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
      simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def,
           vyperASTTheory.expr_type_def]) >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >> simp[]
QED
