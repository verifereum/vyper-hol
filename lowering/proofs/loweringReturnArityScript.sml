Theory loweringReturnArity
Ancestors
  stmtLowering stmtLoweringMono compileEnv context emitHelper venomInst callLayoutDefs
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeStmtReturns loweringShapeDefs
  loweringFunctionOpcodes compilerInstructionSuffix exprLoweringProps vyperAST
  arithmetic list pair rich_list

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
