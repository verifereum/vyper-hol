(* Linked source reads and physical size bounds for constructor encoder rows. *)
Theory createCtorEncoderReadMods
Ancestors
  bodyCopyReadPhysicalTypeMods bodyCopyArgReadTypesMods
  exprBodyPreProps exprSimHypsDefs exprSimHyps vyperTypeEvalCaseProofs
  vyperTypeExprSoundness
  abiEncodeArgsCase entryDecodeStaticProps typedMemoryCopy
  createCtorEncoderOperandMods abiEncodeSnapshotOperandProps
  exprLowering compileEnv context allocLimits list

Theorem ctor_eval_exprs_lowered_typed_mods:
  EVERY (\e. expr_body_pre_mods mods ce cx env e entry) args /\
  eval_exprs cx args entry = (INL vs,fin) ==>
  LIST_REL (\e v. value_runtime_typed env (lowered_value_type ce e) v) args vs
Proof
  Cases_on `args`
  >- simp[Once vyperInterpreterTheory.evaluate_def,vyperStateTheory.return_def] >>
  strip_tac >>
  `expr_body_pre_mods mods ce cx env h entry` by fs[EVERY_DEF] >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  `!e. MEM e (h::t) ==> well_typed_expr env e /\
       alloc_limits_expr ce e /\ call_evaluation_safe cx (int_calls_expr e)` by
    (gen_tac >> disch_tac >>
     qpat_assum `EVERY _ (h::t)`
       (qspec_then `e` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[expr_body_pre_mods_def]) >>
  irule copy_arg_read_types_from_members_mods >>
  qexistsl_tac [`cx`,`fin`,`mods`,`entry`] >>
  asm_rewrite_tac[EVERY_MEM] >>
  reverse conj_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!e. MEM e _ ==> well_typed_expr _ e /\ _`
    (drule_then strip_assume_tac) >>
  drule_all copy_read_lowered_type_mods >> simp[]
QED

Theorem ctor_encoder_lowered_layout_mods:
  expr_body_pre_mods mods ce cx env e ee /\
  value_runtime_typed env (lowered_value_type ce e) v ==>
  ?tv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv /\
       value_has_type tv v /\
       type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv /\
       type_memory_size tv < 2**64
Proof
  strip_tac >> drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_then assume_tac env_consistent_type_defs_get_tenv >>
  qpat_x_assum `value_runtime_typed _ _ _` mp_tac >>
  simp[value_runtime_typed_def] >> disch_then (qx_choose_then `tv` strip_assume_tac) >>
  `type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv` by
    (irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >> simp[] >>
     qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
     simp[] >> rpt strip_tac >>
     qpat_assum `!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==> _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule copy_lowered_fits_mods >> qexistsl_tac [`cx`,`env`,`ee`,`mods`] >>
     fs[expr_body_pre_mods_def]) >>
  drule_then (qspec_then `ce` assume_tac) (cj 1 abi_args_fits_memory_bytes) >>
  `type_alloc_ok ce (expr_type e)` by
    (irule alloc_limits_expr_type_alloc_ok >> fs[expr_body_pre_mods_def]) >>
  qexists_tac `tv` >> simp[] >>
  Cases_on `is_word_type (expr_type e)` >>
  fs[type_alloc_ok_def,cj 3 word_type_dec_sizes] >> decide_tac
QED

Theorem ctor_encoder_snapshot_nonlabel_mods:
  expr_body_pre_mods mods ce cx env e ee /\
  compile_expr ce (expr_type e) e si = (vv,sm) /\
  compile_snapshot_vv ce copy (ext_call_arg_value ty vv) sm = (sv,ss) ==>
  !l. vv_operand sv <> Label l
Proof
  strip_tac >>
  `!l. vv_operand vv <> Label l` by
    (irule ctor_encoder_compile_not_label >> goal_assum (drule_at Any) >>
     qexists_tac `env` >> fs[expr_body_pre_mods_def,expr_sim_inv_mods_def]) >>
  drule_all abi_snapshot_operand_not_label >> simp[]
QED
