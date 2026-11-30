(* Static inputs for the linked Send and raw-request operand runs. *)
Theory bodyRawRequestInputsMods
Ancestors
  exprBodyPreProps exprSimHypsDefs exprSimSource allocLimits compileEnv words
  supportedExprTraverse vyperTypeSystem vyperTypeCallGraph
  vyperTypeCallStackSoundness vyperAST list arithmetic

Theorem request_operand_pre_mods:
  (tgt = Send has_gas \/ tgt = RawCallTarget flags \/
   tgt = RawCallCalldataTarget flags) /\
  expr_body_pre_mods mods cenv cx env (Call ann tgt args dflt) es /\
  MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
  expr_body_pre_mods mods cenv cx env e ee
Proof
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ (Call _ _ _ _) _` mp_tac >>
  simp[expr_body_pre_mods_def, Once well_typed_expr_def, int_calls_expr_def,
       byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
       supported_exprs_exists_every, expr_has_evm_run_thm, EXISTS_MEM] >>
  strip_tac >>
  drule_all_then assume_tac well_typed_exprs_member >>
  drule_all_then assume_tac byte_widths_exprs_mem >>
  drule_all_then assume_tac alloc_limits_exprs_mem >>
  drule_all_then assume_tac call_evaluation_safe_exprs_mem >>
  drule_all_then assume_tac int_calls_exprs_every_mem >>
  simp[] >> metis_tac[]
QED
Theorem raw_call_pre_operands_flags_mods:
  expr_body_pre_mods mods cenv cx env (Call ann (RawCallTarget flags) args dflt) es ==>
  flags.rcf_max_outsize < dimword (:256) /\
  LENGTH args = 2 + LENGTH flags.rcf_kws /\
  ann = raw_call_return_type flags /\ dflt = NONE /\
  ~(flags.rcf_is_delegate /\ flags.rcf_is_static) /\
  ?a d kws n. args = a::d::kws /\
    expr_type a = BaseT AddressT /\ expr_type d = BaseT (BytesT (Dynamic n)) /\
    LENGTH kws = LENGTH flags.rcf_kws /\ raw_call_kws_ok flags kws
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >>
  namedCases_on `args` ["", "a rest"] >- simp[Once well_typed_expr_def] >>
  Cases_on `rest` >> simp[Once well_typed_expr_def]
QED

