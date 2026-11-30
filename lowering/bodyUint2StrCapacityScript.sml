(* Allocation and result bounds for uint2str, independent of the source module table. *)
Theory bodyUint2StrCapacity
Ancestors
  exprSimUint2Str allocLimits compileEnv exprLowering valueEncoding vfmConstants
  words vyperValue vyperAST

Theorem u2s_result_capacity:
  alloc_limits_expr cenv (Builtin (BaseT (StringT n)) (Uint2Str n) args) /\
  X < dimword(:256) /\ LENGTH (num_to_dec_string X) <= n ==>
  ~is_word_type (expr_type (Builtin (BaseT (StringT n)) (Uint2Str n) args)) /\
  evaluate_type (get_tenv cx)
    (expr_type (Builtin (BaseT (StringT n)) (Uint2Str n) args)) = SOME (BaseTV (StringT n)) /\
  type_memory_bytes cenv
    (lowered_value_type cenv (Builtin (BaseT (StringT n)) (Uint2Str n) args)) =
      type_memory_size (BaseTV (StringT n)) /\
  type_memory_size (BaseTV (StringT n)) = type_memory_bytes cenv (BaseT (StringT n)) /\
  32 <= type_memory_bytes cenv (BaseT (StringT n)) /\
  type_memory_bytes cenv (BaseT (StringT n)) + n < dimword(:256) /\
  val_wf (BaseTV (StringT n)) (StringV (num_to_dec_string X)) /\
  LENGTH (num_to_dec_string X) + 32 <= type_memory_size (BaseTV (StringT n)) /\
  val_footprint (BaseTV (StringT n)) (StringV (num_to_dec_string X)) <=
    type_memory_bytes cenv (BaseT (StringT n))
Proof
  strip_tac >>
  `0 < n` by (Cases_on `num_to_dec_string X` >> gvs[] >> decide_tac) >>
  drule_all uint2str_result_memory_bounds >> strip_tac >>
  `type_memory_bytes cenv (BaseT (StringT n)) < 2 ** 64` by
    fs[alloc_limits_expr_def, type_alloc_ok_def, is_word_type_def] >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def, vyperValueTheory.evaluate_type_def,
       type_slot_size_def, lowered_value_type_def, type_memory_size_def,
       type_memory_bytes_def, word_size_def] >>
  gvs[type_memory_bytes_def, word_size_def, dimword_def] >> decide_tac
QED
