Theory ctorCallFreeBoolChain
Ancestors
  list pair arithmetic vyperAST compileEnv context emitHelper venomInst
  exprLowering loweringShapeDefs ctorCallFreeRules vyperCompiler
  boolChainOperandsGuarded boolChainOperandsSupported exprCallBounds
  supportedExprTraverse ctorCallFreeCallbacks

Theorem bool_chain_operand_size:
  MEM child (bool_chain_operands d k e) ==> expr_size child <= expr_size e
Proof
  `!b k e. expr_size e <= b ==>
    EVERY (\child. expr_size child <= b) (bool_chain_operands d k e)` by
    (gen_tac >> ho_match_mp_tac (Q.INST [`G` |-> `\c:expr. T`] bool_chain_operands_guarded) >>
     simp[expr_size_def] >> decide_tac) >>
  gvs[EVERY_MEM] >> metis_tac[LESS_EQ_REFL]
QED

Theorem opcode_every_bool_chain_ops_suffix:
  P ASSIGN /\ P JMP /\ P JNZ ==>
  !es. EVERY (\e. !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len
      (SND (lower_value cfn cenv (BaseT BoolT) e st)))) es ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len
      (SND (compile_bool_chain_ops cfn cenv is_and result exit es st)))
Proof
  strip_tac >> Induct_on `es`
  >- simp[compile_bool_chain_ops_def, every_state_insts_return_suffix] >>
  gen_tac >> simp[EVERY_DEF] >> strip_tac >>
  rename1 `compile_bool_chain_ops _ _ _ _ _ (e::es)` >>
  Cases_on `es` >> Cases_on `is_and` >>
  once_rewrite_tac[compile_bool_chain_ops_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    CHANGED_TAC (simp[every_state_insts_return_suffix, every_state_insts_fresh_label_suffix,
      every_state_insts_new_block_suffix, opcode_every_emit_inst_suffix]), gen_tac])
QED

Theorem opcode_every_bool_chain_ops =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] opcode_every_bool_chain_ops_suffix)


Theorem opcode_every_bool_chain_children:
  (!e ety st. expr_size e < list_size expr_size args /\
      ~supported_expr_exists R e /\ ~supported_expr_exists Q e ==>
    EVERY P (state_inst_suffix prefix_len st) ==>
    EVERY P (state_inst_suffix prefix_len (SND (cfn cenv ety e st)))) /\
  (!vv st. EVERY P (state_inst_suffix prefix_len st) ==>
    EVERY P (state_inst_suffix prefix_len (SND (unwrap_value cenv vv st)))) /\
  ~supported_exprs_exists R args /\ ~supported_exprs_exists Q args /\
  MEM arg args ==>
  EVERY (\e. !st. EVERY P (state_inst_suffix prefix_len st) ==>
    EVERY P (state_inst_suffix prefix_len (SND (lower_value cfn cenv (BaseT BoolT) e st))))
    (bool_chain_operands d k arg)
Proof
  strip_tac >>
  `expr_size arg < list_size expr_size args` by simp[expr_list_member_bound] >>
  `~supported_expr_exists R arg /\ ~supported_expr_exists Q arg` by
    (fs[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[]) >>
  `EVERY (\e. ~supported_expr_exists R e) (bool_chain_operands d k arg) /\
   EVERY (\e. ~supported_expr_exists Q e) (bool_chain_operands d k arg)` by
    simp[bool_chain_operands_supported] >>
  once_rewrite_tac[EVERY_MEM] >> qx_gen_tac `child` >> strip_tac >>
  `expr_size child <= expr_size arg` by metis_tac[bool_chain_operand_size] >>
  `expr_size child < list_size expr_size args` by decide_tac >>
  BETA_TAC >> ho_match_mp_tac every_state_insts_lower_value >> simp[] >>
  rpt strip_tac >>
  qpat_assum `!e ety st. expr_size e < _ /\ _ ==> _` irule >>
  fs[EVERY_MEM]
QED
