Theory abiEncodeArgsCase
Ancestors
  exprSimHyps exprSimSource exprSimHypsDefs vyperTypeInvariants
  vyperTypeSystem compileEnv arithmetic valueInfMemory[qualified]

Theorem abi_args_fits_memory_bytes:
  (!t u. arg_type_fits t u ==>
    type_memory_bytes ce t <= type_memory_bytes ce u) /\
  (!ts us. arg_types_fit ts us ==>
    SUM (MAP (type_memory_bytes ce) ts) <=
    SUM (MAP (type_memory_bytes ce) us))
Proof
  ho_match_mp_tac arg_type_fits_ind >>
  simp[arg_type_fits_def, type_memory_bytes_def] >> rpt strip_tac >>
  gvs[]
  >- (irule DIV_LE_MONOTONE >> simp[])
  >- (irule DIV_LE_MONOTONE >> simp[])
  >- (irule LESS_MONO_MULT2 >> simp[]) >>
  metis_tac[LESS_MONO_MULT2]
QED

Theorem abi_args_success_ready:
  expr_body_pre ce cx env e es /\
  (do r <- eval_expr cx e; read_result cx r od) es = (INL v,es') /\
  (!tv. ~is_word_type (expr_type e) /\
        evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv ==>
        ?off mem. val_in_memory tv v off mem) ==>
  expr_sim_inv ce cx env es' /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  (~is_word_type (expr_type e) ==>
    ?tv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv /\
         value_has_type tv v /\ val_wf tv v /\
         type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv /\
         type_memory_size tv < 2 ** 64 /\
         type_memory_size tv + 64 < dimword (:256))
Proof
  strip_tac >>
  `expr_sim_inv ce cx env es'` by metis_tac[expr_body_pre_eval] >>
  `MAP FDOM es.scopes = MAP FDOM es'.scopes` by
    (drule exprSimSourceTheory.eval_expr_read_INL >> strip_tac >>
     `es' = t` by metis_tac[vyperStateTheory.read_result_state] >> gvs[] >>
     metis_tac[vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom]) >>
  simp[] >> strip_tac >>
  drule_all memory_rhs_read_lowered_typed_unwidened >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_body_pre_def, expr_sim_inv_def,
        vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >>
  simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >> strip_tac >>
  `val_wf tv v` by metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf] >>
  qexists `tv` >> simp[] >>
  `type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv` by
    metis_tac[expr_sim_inv_memory_size] >> simp[] >>
  `type_memory_bytes ce (lowered_value_type ce e) <=
     type_memory_bytes ce (expr_type e)` by
    metis_tac[expr_body_pre_lowered_fits, abi_args_fits_memory_bytes] >>
  `type_memory_bytes ce (expr_type e) < 2 ** 64` by
    (gvs[expr_body_pre_def] >>
     drule alloc_limits_expr_type_alloc_ok >>
     simp[allocLimitsTheory.type_alloc_ok_def]) >>
  gvs[wordsTheory.dimword_def] >> decide_tac
QED

Theorem abi_args_body_pre_arg:
  expr_body_pre ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  MEM e args /\ expr_sim_inv ce cx env es' ==>
  expr_body_pre ce cx env e es'
Proof
  rw[expr_body_pre_def, vyperTypeSystemTheory.well_typed_expr_def,
     vyperTypeCallGraphTheory.int_calls_expr_def,
     byte_widths_expr_def, allocLimitsTheory.alloc_limits_expr_def,
     supportedExprTraverseTheory.supported_expr_exists_def,
     supportedExprTraverseTheory.supported_exprs_exists_every, listTheory.EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[supportedExprTraverseTheory.expr_has_evm_run_thm, listTheory.EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem]
QED
