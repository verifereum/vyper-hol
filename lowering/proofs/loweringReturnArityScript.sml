Theory loweringReturnArity
Ancestors
  stmtLowering stmtLoweringMono compileEnv context emitHelper venomInst callLayoutDefs
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeStmtReturns loweringShapeDefs
  loweringFunctionOpcodes compilerInstructionSuffix exprLoweringProps vyperAST
  arithmetic list pair rich_list vyperTypeSystem loweringInterleavedParam
  moduleLowering memLocDefs loweringShapeProps supportedExprTraverse
  supportedTraverseFalse unitShapeDefs intCallCallee intCallCalleeInterleavedStatic
  externalEntryShape

Overload cenv_shape_mode_ok[local] = ``loweringShapeProps$cenv_shape_mode_ok (combin$K T)``

Triviality compile_load_tuple_elements_length:
  !types ce base offset st.
    LENGTH (FST (compile_load_tuple_elements ce base types offset st)) =
      LENGTH types
Proof
  Induct >> simp[compile_load_tuple_elements_def, comp_return_def] >>
  rpt gen_tac >> simp[comp_bind_def] >>
  rpt (pairarg_tac >> simp[comp_return_def]) >>
  metis_tac[FST]
QED

Triviality internal_return_element_count:
  !ce ty.
    ce.ce_returns_count = returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty ==>
    ce.ce_returns_count = 0 \/
    ce.ce_returns_count =
      (case ty of TupleT tys => if tys = [] then 1 else LENGTH tys
       | StructT nsid =>
           (\tys. if tys = [] then 1 else LENGTH tys)
             (get_struct_fields ce.ce_struct_fields (nsid_to_string nsid))
       | _ => 1)
Proof
  gen_tac >> Cases >> simp[returns_stack_count_def, tuple_like_stack_count_def] >>
  rpt strip_tac >> gvs[] >> rpt IF_CASES_TAC >> gvs[]
QED

val returns_with_arity = ``\count i.
  is_raw_return_opcode i.inst_opcode ==> raw_return_user_arity i = SOME count``

Triviality compile_internal_return_emitted_arity:
  !ce value pc rc ty src_ty elems buf input.
    (rc = 0 \/ rc = (if elems = [] then 1 else LENGTH elems)) ==>
    EVERY (^returns_with_arity rc)
      (added_insts input
        (SND (compile_internal_return ce (SOME value) pc rc ty src_ty elems buf input)))
Proof
  BETA_TAC >> qx_genl_tac [`ce`, `value`, `pc`, `expected`, `ty`,
    `src_ty`, `elems`, `buf`, `input`] >> disch_then assume_tac >>
  simp_tac bool_ss [added_insts_def, GSYM state_inst_suffix_def] >>
  `state_inst_suffix (LENGTH (state_insts input)) input = []`
    by simp[state_inst_suffix_def] >>
  Cases_on `expected = 0`
  >- (gvs[compile_internal_return_def] >> Cases_on `buf` >>
      simp[every_state_insts_emit_inst_suffix, mk_inst_def, raw_return_user_arity_def] >>
      rename1 `compile_store_memory ce value dst ty src_ty` >>
      Cases_on `compile_store_memory ce value dst ty src_ty input` >>
      simp[comp_ignore_bind_def, comp_bind_def] >>
      rename1 `compile_store_memory ce value dst ty src_ty input = (v,cut)` >>
      irule every_state_insts_emit_inst_suffix >>
      simp[mk_inst_def, raw_return_user_arity_def] >>
      mp_tac (BETA_RULE (Q.INST [`P` |-> `\opc. ~is_raw_return_opcode opc`,
        `ce` |-> `ce`, `src` |-> `value`, `dst` |-> `dst`,
        `dt` |-> `ty`, `st` |-> `src_ty`, `s` |-> `input`,
        `prefix_len` |-> `LENGTH (state_insts input)`] outcomes_free_store_memory)) >>
      simp[is_raw_return_opcode_def, EVERY_MEM, DISJ_IMP_THM, FORALL_AND_THM] >>
      metis_tac[]) >>
  `0 < expected` by decide_tac >>
  Cases_on `elems = []` >>
  gvs[compile_internal_return_def, every_state_insts_emit_inst_suffix,
      mk_inst_def, raw_return_user_arity_def] >>
  Cases_on `compile_load_tuple_elements ce value elems 0 input` >> simp[comp_bind_def] >>
  rename1 `compile_load_tuple_elements ce value elems 0 input = (ops,cut)` >>
  `LENGTH ops = LENGTH elems` by metis_tac[compile_load_tuple_elements_length, FST] >>
  irule every_state_insts_emit_inst_suffix >>
  simp[mk_inst_def, raw_return_user_arity_def, NULL_EQ] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\opc. ~is_raw_return_opcode opc`,
    `prefix_len` |-> `LENGTH (state_insts input)`]
    outcomes_free_compile_load_tuple_elements)) >>
  simp[is_raw_return_opcode_def] >>
  disch_then (qspecl_then [`elems`, `ce`, `value`, `0`, `input`] mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Triviality return_unlock_emitted_arity:
  !ce input rc.
    EVERY (^returns_with_arity rc)
      (added_insts input (SND (compile_return_unlock ce input)))
Proof
  BETA_TAC >> rpt gen_tac >>
  simp[compile_return_unlock_def, added_insts_def, GSYM state_inst_suffix_def] >>
  pairarg_tac >> simp[] >> IF_CASES_TAC >> simp[comp_return_def, state_inst_suffix_def] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\opc. ~is_raw_return_opcode opc`,
    `key` |-> `nkey`, `trans` |-> `use_transient`, `view` |-> `is_view`,
    `s` |-> `input`, `prefix_len` |-> `LENGTH (state_insts input)`]
    (cj 2 outcomes_free_nonreentrant))) >>
  simp[is_raw_return_opcode_def, EVERY_MEM, state_inst_suffix_def] >> metis_tac[]
QED

Theorem compile_internal_return_from_env_emitted_arity:
  !ce ty src_ty value pc input.
    ce.ce_returns_count = returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty ==>
    EVERY (^returns_with_arity ce.ce_returns_count)
      (added_insts input (SND (compile_internal_return_from_env ce ty src_ty value pc input)))
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac internal_return_element_count >>
  simp[compile_internal_return_from_env_def, comp_bind_def, comp_ignore_bind_def] >>
  Cases_on `compile_return_unlock ce input` >> simp[] >>
  rename1 `compile_return_unlock ce input = (unlocked,cut)` >>
  `EVERY (^returns_with_arity ce.ce_returns_count) (added_insts input cut)` by
    (BETA_TAC >> metis_tac[BETA_RULE return_unlock_emitted_arity, SND]) >>
  `cs_extends input cut` by
    metis_tac[ci_mono_compile_return_unlock, ci_mono_def, SND] >>
  qmatch_goalsub_abbrev_tac `SND (_ (get_buf cut))` >>
  Cases_on `get_buf cut` >> simp[comp_return_def] >>
  rename1 `get_buf cut = (ret_buffer:operand option,post_buf)` >>
  `cs_extends cut post_buf /\
   EVERY (^returns_with_arity ce.ce_returns_count) (added_insts cut post_buf)` by
    (Cases_on `ce.ce_return_buf` >> gvs[Abbr `get_buf`, comp_return_def,
       cs_extends_refl, added_insts_def] >>
     Cases_on `x` >>
     gvs[comp_bind_def, comp_return_def, cs_extends_refl, added_insts_def] >>
     rpt (pairarg_tac >> gvs[comp_return_def]) >>
     drule added_insts_emit_op >> strip_tac >> gvs[ci_mono_def, mk_inst_def, is_raw_return_opcode_def, added_insts_def]) >>
  qmatch_goalsub_abbrev_tac `compile_internal_return ce (SOME value) pc _ ty src_ty elems ret_buffer post_buf` >>
  qpat_x_assum `ce.ce_returns_count = returns_stack_count _ _`
    (fn th => REWRITE_TAC [GSYM th]) >>
  qmatch_goalsub_abbrev_tac `added_insts input final` >>
  `EVERY (^returns_with_arity ce.ce_returns_count) (added_insts post_buf final)` by
    (BETA_TAC >> simp[Abbr `final`] >>
     irule (BETA_RULE compile_internal_return_emitted_arity) >>
     Cases_on `ty` >> gvs[Abbr `elems`]) >>
  `cs_extends post_buf final` by
    metis_tac[cj 1 ci_mono_return_helpers, ci_mono_def] >>
  `added_insts input final =
   added_insts input cut ++ added_insts cut post_buf ++ added_insts post_buf final`
    by metis_tac[added_insts_append, cs_extends_trans, APPEND_ASSOC] >>
  gvs[EVERY_APPEND]
QED

Theorem compile_internal_function_retpc:
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret_ty start = ((),end_fn) /\
  fn_has_code start end_fn func /\ start.cs_current_insts = [] /\
  entry_block func = SOME entry /\ entry.bb_label = start.cs_current_bb ==>
  IS_SOME (fn_retpc_param func)
Proof
  strip_tac >> drule_all internal_function_parameter_prefix_with_retpc >>
  strip_tac >> fs[fn_retpc_param_def, fn_entry_insts_def] >>
  `MEM i cut.cs_current_insts` by
    (qpat_x_assum `FILTER _ cut.cs_current_insts = users ++ [i]` (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
     simp[MEM_FILTER]) >>
  `!(p : instruction -> bool) xs. EXISTS p xs ==> IS_SOME (FIND p xs)` by
    (gen_tac >> Induct >> simp[FIND_thm] >> rw[]) >>
  first_x_assum irule >> simp[EXISTS_MEM] >> qexists_tac `i` >>
  pure_rewrite_tac[callLayoutDefsTheory.fn_entry_insts_def] >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem compile_void_internal_return_arity:
  type_stmt env src_ty (Return NONE) = SOME env' /\
  ce.ce_return_pc = SOME (PtrVar pc n) ==>
  EVERY (^returns_with_arity (returns_stack_count
            (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) src_ty))
    (added_insts input (SND (compile_stmt ce lc ty (Return NONE) input)))
Proof
  simp[type_stmt_def, AllCaseEqs(), compile_stmt_def, returns_stack_count_def] >>
  strip_tac >> Cases_on `compile_return_unlock ce input` >>
  simp[comp_bind_def, comp_ignore_bind_def] >>
  rename1 `compile_return_unlock ce input = (unlocked,cut)` >>
  `EVERY (^returns_with_arity 0) (added_insts input cut)` by
    metis_tac[BETA_RULE return_unlock_emitted_arity, SND] >>
  gs[added_insts_def, GSYM state_inst_suffix_def] >>
  irule every_state_insts_emit_inst_suffix >>
  simp[mk_inst_def, raw_return_user_arity_def]
QED

Triviality lower_value_return_free_shape:
  shape_mode_step F F compiler_label (\st. cenv_shape_mode_ok F st ty_env)
    (lower_value compile_expr ty_env ty expr) (\v st. plain_operand st v)
Proof
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  mp_tac (Q.INST [`VP` |-> `K T`, `R` |-> `\st. T`, `internal` |-> `F`, `static` |-> `F`,
      `cfn` |-> `compile_expr`, `cenv` |-> `ty_env`, `e` |-> `expr`]
    (INST_TYPE [alpha |-> ``:type``] lower_value_callback_shape_mode)) >>
  asm_simp_tac (srw_ss()) [supported_exists_false, shape_mode_stable_def] >>
  mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_expr_shape_mode)) >>
  simp[supported_exists_false]
QED

Triviality lower_value_return_free:
  lower_value compile_expr ce ty expr input = (result,cut) /\
  shape_state input /\ cenv_shape_mode_ok F input ce ==>
  EVERY (\i. ~is_raw_return_opcode i.inst_opcode) (added_insts input cut) /\
  cs_extends input cut
Proof
  strip_tac >>
  mp_tac (Q.INST [`ty_env` |-> `ce`,`ty` |-> `ty`,`expr` |-> `expr`]
    lower_value_return_free_shape) >>
  simp[shape_mode_step_def] >>
  disch_then (qspecl_then [`input`,`result`,`cut`] mp_tac) >>
  simp[shape_mode_extends_def, EVERY_MEM] >>
  rw[] >> res_tac >>
  fs[lowered_inst_mode_ok_def, lowered_restore_ok_def, raw_opcode_ok_def,
     is_raw_return_opcode_def]
QED

Theorem compile_value_internal_return_arity:
  ce.ce_return_pc = SOME (PtrVar pc n) /\
  shape_state input /\ cenv_shape_mode_ok F input ce /\
  ce.ce_returns_count = returns_stack_count
      (\s. MAP (FST o SND) (get_struct_fields ce.ce_struct_fields s)) ty ==>
  EVERY (^returns_with_arity ce.ce_returns_count)
    (added_insts input (SND (compile_stmt ce lc ty (Return (SOME expr)) input)))
Proof
  BETA_TAC >> strip_tac >>
  simp[compile_stmt_def, comp_bind_def] >>
  Cases_on `lower_value compile_expr ce ty expr input` >> simp[] >>
  rename1 `lower_value compile_expr ce ty expr input = (value,cut)` >>
  drule_all lower_value_return_free >> strip_tac >>
  qmatch_goalsub_abbrev_tac `added_insts input final` >>
  `cs_extends cut final` by
    (qunabbrev_tac `final` >> metis_tac[ci_mono_def, cj 2 ci_mono_return_helpers]) >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[EVERY_APPEND] >> conj_tac >- (fs[EVERY_MEM] >> metis_tac[]) >>
  qunabbrev_tac `final` >>
  mp_tac (Q.SPECL [`ce`, `ty`, `lowered_value_type ce expr`, `value`, `pc`, `cut`]
    (BETA_RULE compile_internal_return_from_env_emitted_arity)) >>
  asm_rewrite_tac[]
QED

Theorem compile_internal_function_return_arity_at_body:
  !expected_arity : num.
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret input = ((),final) /\
  (ret = NONE ==> expected_arity = 0) /\
  (!env pc imm entry body_input.
    compile_internal_function_entry ce params has_buf ctor ilen ret input =
      ((env,pc,imm),entry) /\
    body_input = SND ((if nr then compile_nonreentrant_lock key trans view
                       else return ()) entry) /\
    EVERY (^returns_with_arity expected_arity) (added_insts input body_input) /\
    env.ce_returns_count = ce.ce_returns_count /\
    env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = SOME (PtrVar pc 0) ==>
    EVERY (^returns_with_arity expected_arity) (added_insts input
      (SND (compile_stmts (env with <|ce_imm_alloca := imm; ce_alloca_locals := T|>) NoLoop
        (case ret of SOME ty => ty | NONE => BaseT BoolT) stmts body_input)))) ==>
  EVERY (^returns_with_arity expected_arity) (added_insts input final)
Proof
  qx_gen_tac `expected_arity` >> BETA_TAC >> rewrite_tac[compile_internal_function_entry_factorization] >>
  Cases_on `compile_internal_function_entry ce params has_buf ctor ilen ret input` >>
  PairCases_on `q` >>
  simp[comp_bind_def, LET_THM, comp_ignore_bind_def, comp_return_def, comp_get_def,
       pairTheory.ELIM_UNCURRY] >>
  rename1 `compile_internal_function_entry _ _ _ _ _ _ _ = ((env,pc,imm),entry)` >>
  qabbrev_tac `locked = SND ((if nr then compile_nonreentrant_lock key trans view
                             else return ()) entry)` >>
  qabbrev_tac `body_env = env with <|ce_imm_alloca := imm; ce_alloca_locals := T|>` >>
  qabbrev_tac `body_end = SND (compile_stmts body_env NoLoop
    (case ret of SOME ty => ty | NONE => BaseT BoolT) stmts locked)` >>
  strip_tac >>
  drule_then strip_assume_tac internal_function_entry_opcodes >>
  drule_then strip_assume_tac intcall_callee_interleaved_env_frame >>
  `state_insts entry = state_insts input ++ code` by
    simp[state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  `EVERY (\i. ~is_raw_return_opcode i.inst_opcode) (added_insts input entry)` by
    (simp[added_insts_def, DROP_LENGTH_APPEND, EVERY_MEM] >>
     gen_tac >> strip_tac >>
     qpat_assum `EVERY _ code` (drule o REWRITE_RULE [EVERY_MEM]) >>
     simp[is_raw_return_opcode_def] >> rpt strip_tac >> gvs[]) >>
  `EVERY (\i. ~is_raw_return_opcode i.inst_opcode) (added_insts input locked)` by
    (Cases_on `nr` >> gvs[Abbr `locked`, comp_return_def] >>
     mp_tac (BETA_RULE (Q.INST [`P` |-> `\opc. ~is_raw_return_opcode opc`,
       `s` |-> `entry`, `prefix_len` |-> `LENGTH (state_insts input)`]
       (cj 1 outcomes_free_nonreentrant))) >>
     gvs[added_insts_def, state_inst_suffix_def, DROP_LENGTH_APPEND,
        is_raw_return_opcode_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `EVERY (^returns_with_arity expected_arity) (added_insts input body_end)` by
    (simp[Abbr `body_end`, Abbr `body_env`] >>
     qpat_assum `EVERY _ (added_insts input locked) /\ _ ==> _` irule >>
     simp[] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `cs_extends input body_end` by
    (`cs_extends input entry` by metis_tac[intcall_callee_interleaved_entry_shape] >>
     `cs_extends entry locked` by
       (Cases_on `nr` >> simp[Abbr `locked`, comp_return_def,
        cs_extends_refl, compile_nonreentrant_lock_labels]) >>
     `cs_extends locked body_end` by
       metis_tac[markerTheory.Abbrev_def, cj 2 compile_stmt_ci_mono, ci_mono_def] >>
     metis_tac[cs_extends_trans]) >>
  Cases_on `block_is_terminated body_end`
  >- gvs[comp_return_def] >>
  qabbrev_tac `unlocked = SND ((if nr then compile_nonreentrant_unlock key trans view
                               else return ()) body_end)` >>
  `EVERY (\i. ~is_raw_return_opcode i.inst_opcode) (added_insts body_end unlocked)` by
    (simp[Abbr `unlocked`, added_insts_def, GSYM state_inst_suffix_def] >>
     Cases_on `nr` >> simp[comp_return_def, state_inst_suffix_def] >>
     mp_tac (BETA_RULE (Q.INST [`P` |-> `\opc. ~is_raw_return_opcode opc`,
       `s` |-> `body_end`, `prefix_len` |-> `LENGTH (state_insts body_end)`]
       (cj 2 outcomes_free_nonreentrant))) >>
     simp[state_inst_suffix_def, is_raw_return_opcode_def]) >>
  `cs_extends body_end unlocked` by
    (simp[Abbr `unlocked`] >> Cases_on `nr` >> simp[comp_return_def, cs_extends_refl] >>
     metis_tac[cj 6 ci_mono_context_helpers, ci_mono_def]) >>
  `EVERY (^returns_with_arity expected_arity) (added_insts input unlocked)` by
    (BETA_TAC >> drule_all added_insts_append >> gs[EVERY_APPEND, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `SND _ = final` mp_tac >> simp[] >> Cases_on `ret` >>
  simp[comp_ignore_bind_def, comp_bind_def, pairTheory.ELIM_UNCURRY] >>
  qpat_assum `Abbrev (unlocked = _)`
    (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  strip_tac >> gvs[added_insts_def, GSYM state_inst_suffix_def] >>
  irule every_state_insts_emit_inst_suffix >>
  simp[mk_inst_def, raw_return_user_arity_def, is_raw_return_opcode_def]
QED

Theorem compile_internal_function_return_arity_from_body:
  !expected_arity : num.
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret input = ((),final) /\
  (ret = NONE ==> expected_arity = 0) /\
  (!body_env body_input.
    EVERY (^returns_with_arity expected_arity) (added_insts input body_input) /\
    body_env.ce_returns_count = ce.ce_returns_count /\
    body_env.ce_struct_fields = ce.ce_struct_fields /\
    (?pc. body_env.ce_return_pc = SOME (PtrVar pc 0)) ==>
    EVERY (^returns_with_arity expected_arity) (added_insts input
      (SND (compile_stmts body_env NoLoop
        (case ret of SOME ty => ty | NONE => BaseT BoolT) stmts body_input)))) ==>
  EVERY (^returns_with_arity expected_arity) (added_insts input final)
Proof
  BETA_TAC >> qx_gen_tac `expected_arity` >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPEC `expected_arity` compile_internal_function_return_arity_at_body)) >>
  simp[]
QED
