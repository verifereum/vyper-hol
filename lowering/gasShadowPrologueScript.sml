Theory gasShadowPrologue
Ancestors
  gasShadowCompileStmtBase gasShadowCompileBase gasShadowState moduleLowering compileEnv

Theorem gas_shadow_internal_prologue_args:
  (!ps ce. gas_shadow_compiles_env sd (materialize_internal_params ce ps)
      (materialize_internal_params (gas_shadow_env sd ce) ps)) ==>
  !ps ce idx s t. gas_shadow_state s t ==>
    FST (compile_internal_prologue_args (gas_shadow_env sd ce) ps idx t) =
      (\p. (gas_shadow_env sd (FST p), SND p))
        (FST (compile_internal_prologue_args ce ps idx s)) /\
    gas_shadow_state (SND (compile_internal_prologue_args ce ps idx s))
      (SND (compile_internal_prologue_args (gas_shadow_env sd ce) ps idx t))
Proof
  strip_tac >>
  rewrite_tac[GSYM gas_shadow_compiles_mapped_result_iff] >>
  Induct >> rpt gen_tac
  >- simp[compile_internal_prologue_args_def, gas_shadow_compiles_def,
          comp_return_def, comp_bind_def] >>
  PairCases_on `h` >>
  simp[compile_internal_prologue_args_def, comp_bind_assoc] >>
  ho_match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_emit_op] >>
  gen_tac >> BETA_TAC >> rewrite_tac[comp_bind_assoc] >>
  ho_match_mp_tac gas_shadow_compiles_env_bind >>
  asm_simp_tac std_ss [] >>
  gen_tac >> first_x_assum (qspecl_then [`cenv'`, `idx + 1`] (ACCEPT_TAC o BETA_RULE))
QED
