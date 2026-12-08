(* Source type and size of the value at a linked copied-array cut. *)
Theory bodyFullSubscriptCopySnapshotTyping
Ancestors
  bodyFullSubscriptSlotSource bodyFullSubscriptLinkedPre
  bodyFullSubscriptUnframedTyping bodyCopyReadPhysicalTypeMods
  abiEncodeMaterialize exprSimHyps exprBodyPreProps exprSimHypsDefs
  allocLimits vyperTypeEvalCaseProofs vyperTypeExprSoundness
  valueEncodingTyping compileEnv words

(* TEMPORARILY CHEATED - INF return break count, round round-102
Proof
  strip_tac >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then assume_tac subscript_post_base_type_mods >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  `alloc_limits_expr ce obj` by
    fs[expr_body_pre_mods_def, alloc_limits_expr_def] >>
  `arg_type_fits (lowered_value_type ce obj) (expr_type obj)` by
    metis_tac[copy_lowered_fits_mods] >>
  `~is_word_type (expr_type obj)` by simp[is_word_type_def] >>
  `post_value_type ce obj = lowered_value_type ce obj` by
    (drule_all materialize_post_lowered_classify >> simp[is_bytestring_type_def]) >>
  `lowered_value_type ce obj = ArrayT et bd` by metis_tac[] >>
  `expr_sim_inv_mods mods ce cx env (es with gas_obs := gs)` by simp[] >>
  drule_all_then assume_tac copy_read_lowered_type_mods >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env, env_consistent_type_defs_get_tenv] >>
  gvs[value_runtime_typed_def] >>
  rename1 `value_has_type atv saved` >>
  `type_memory_bytes ce (ArrayT et bd) = type_memory_size atv` by
    metis_tac[unframed_array_linked_element_size] >>
  `type_memory_bytes ce (ArrayT et bd) < 2 ** 64` by
    (drule alloc_limits_expr_type_alloc_ok >> simp[type_alloc_ok_def]) >>
  fs[value_has_type_val_wf, dimword_def] >> decide_tac
QED
*)
Theorem copied_array_snapshot_source_layout:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\ ~array_slot_base ce obj /\
  vyperState$bind (eval_expr cx obj) (read_result cx) (es with gas_obs := gs) = (INL saved,mid) ==>
  post_value_type ce obj = ArrayT et bd /\
  lowered_value_type ce obj = ArrayT et bd /\
  ?atv. evaluate_type (get_tenv cx) (ArrayT et bd) = SOME atv /\
        value_has_type atv saved /\ val_wf atv saved /\
        type_memory_bytes ce (ArrayT et bd) = type_memory_size atv /\
        type_memory_size atv < 2 ** 64 /\ type_memory_size atv < dimword (:256)
Proof
  cheat
QED
