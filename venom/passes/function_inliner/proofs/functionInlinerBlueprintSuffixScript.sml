Theory functionInlinerBlueprintSuffix
Ancestors
  dallocaCreateGeometry blueprintDallocaEmissionSlices
  exprLoweringProps emitHelperProps emitHelper context compileEnv venomInst venomState venomExecSemantics
  functionInlinerDecodeHeadroom decodeAbortDefs opcodeClass vfmConstants
  list rich_list words

Theorem inl_blueprint_chunk_middle:
  create_blueprint_dalloca_chunk chunk 1 /\
  chunk = sum :: alloc :: (middle ++ [effect]) ==>
  MEM effect.inst_opcode [CREATE; CREATE2] /\
  EVERY (\j. MEM j.inst_opcode [EXTCODECOPY; ADD; MCOPY]) middle
Proof
  simp[create_blueprint_dalloca_chunk_def] >>
  rpt strip_tac >> Cases_on `salt` >> Cases_on `args_len = Lit 0w` >>
  gvs[compile_alloc_dynamic_def, compile_copy_memory_dynamic_def,
      emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  qpat_x_assum `_ = emitted_insts _ _` mp_tac >>
  simp_tac pure_ss [emitted_insts_def, compile_state_accfupds,
    combinTheory.K_THM, DROP_LENGTH_APPEND, CONS_11] >> strip_tac >>
  qpat_x_assum `middle ++ [effect] = _` (fn th =>
    mp_tac (AP_TERM ``FRONT : instruction list -> instruction list`` th) >>
    mp_tac (AP_TERM ``LAST : instruction list -> instruction`` th)) >>
  simp[FRONT_APPEND, mk_inst_def]
QED

Triviality inl_blueprint_suffix_effect:
  (case salt of NONE => emit_op CREATE [value;dst_op;len_op]
   | SOME q => emit_op CREATE2 [value;dst_op;len_op;q]) sc = (created,sd) /\
  [effect] = emitted_insts sc sd /\
  eval_operand len_op ready = SOME large /\
  w2n large > 2 * max_code_size /\
  IS_SOME (eval_operand dst_op ready) /\ IS_SOME (eval_operand value ready) /\
  (case salt of NONE => T | SOME q => IS_SOME (eval_operand q ready)) ==>
  step_inst_base effect ready = Abort ExHalt_abort (halt_state (set_returndata [] ready))
Proof
  Cases_on `salt` >> simp[] >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  Cases_on `eval_operand value ready` >>
  Cases_on `eval_operand dst_op ready` >>
  gvs[step_inst_base_opcode_eqs, mk_inst_def, eval_operands_def,
      AllCaseEqs(), exec_create_abort_iff] >>
  Cases_on `eval_operand x ready` >>
  gvs[exec_create_abort_iff, eval_operands_def, AllCaseEqs()]
QED

Theorem inl_blueprint_oversized_suffix:
  create_blueprint_dalloca_chunk chunk 1 /\
  chunk = sum :: alloc :: (middle ++ [effect]) /\
  alloc.inst_operands = [size_op] /\
  eval_operand size_op pre = SOME large /\ w2n large > 2 * max_code_size /\
  run_inst_seq (alloc :: middle) pre = OK ready /\
  IS_SOME (eval_operands effect.inst_operands ready) ==>
  !tail. run_inst_seq ((alloc :: middle) ++ effect :: tail) pre =
    Abort ExHalt_abort (halt_state (set_returndata [] ready))
Proof
  strip_tac >> drule (iffLR create_blueprint_dalloca_chunk_def) >>
  strip_tac >>
  SUBGOAL_THEN ``?body. sc.cs_current_insts = sn.cs_current_insts ++ body``
    assume_tac
  >- (drule emit_void_extends >> strip_tac >>
      Cases_on `args_len = Lit 0w`
      >- (fs[] >> goal_assum (drule_at Any)) >>
      qpat_x_assum `if _ then _ else _` mp_tac >>
      simp[compile_copy_memory_dynamic_def] >> strip_tac >>
      qpat_assum `emit_op ADD [alloc_ptr;code] se = _`
        (strip_assume_tac o MATCH_MP emit_op_extends) >>
      qpat_assum `emit_void MCOPY _ _ = _`
        (strip_assume_tac o MATCH_MP emit_void_extends) >>
      qexists_tac `emitted_insts sn se ++ emitted_insts se sx ++
                   emitted_insts sx sc` >>
      pure_asm_rewrite_tac[GSYM APPEND_ASSOC] >> REFL_TAC) >>
  `emitted_insts sa sd = sum :: alloc :: (middle ++ [effect])` by metis_tac[] >>
  drule_all blueprint_dalloca_emission_slices >> strip_tac >>
  `run_inst_seq (emitted_insts sm sc) pre = OK ready` by metis_tac[] >>
  drule_all create_blueprint_allocation_geometry >> strip_tac >>
  `size' = size_op` by metis_tac[CONS_11] >>
  `sz = large` by metis_tac[optionTheory.SOME_11] >>
  `IS_SOME (eval_operand alloc_ptr ready) /\
    IS_SOME (eval_operand value ready) /\
    (case salt of NONE => T | SOME q => IS_SOME (eval_operand q ready))` by
    (Cases_on `salt` >> Cases_on `eval_operand value ready` >>
     gvs[eval_operands_def, AllCaseEqs()] >>
     Cases_on `eval_operand x ready` >> gvs[]) >>
  `step_inst_base effect ready =
    Abort ExHalt_abort (halt_state (set_returndata [] ready))` by
    (mp_tac (Q.INST [`dst_op` |-> `alloc_ptr`, `len_op` |-> `size'`]
       inl_blueprint_suffix_effect) >> simp[]) >>
  gen_tac >>
  mp_tac (Q.SPECL [`alloc :: middle`, `effect :: tail`, `pre`, `ready`]
    run_inst_seq_append) >>
  asm_rewrite_tac[] >> simp[run_inst_seq_def, comp_bind_def]
QED

Theorem inl_blueprint_suffix_no_decode:
  create_blueprint_dalloca_chunk chunk 1 /\
  chunk = sum :: alloc :: (middle ++ [effect]) /\
  DROP start bb.bb_instructions = middle ++ effect :: tail /\
  start <= s.vs_inst_idx /\ s.vs_inst_idx <= start + LENGTH middle ==>
  ~decode_abort_prefix_at bb s /\
  EVERY (\j. j.inst_opcode <> DALLOCA) (middle ++ [effect])
Proof
  strip_tac >> drule_all inl_blueprint_chunk_middle >> strip_tac >>
  conj_tac
  >- (`s.vs_inst_idx = (s.vs_inst_idx - start) + start /\
       s.vs_inst_idx - start <= LENGTH middle` by decide_tac >>
      irule inl_decode_no_stop_through_effect >>
      qexistsl_tac [`effect`, `s.vs_inst_idx - start`, `start`, `middle`, `tail`] >>
      fs[EVERY_MEM] >> rpt strip_tac >>
      qpat_assum `!j. MEM j middle ==> _` (qspec_then `i` mp_tac) >>
      simp[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  qpat_assum `!j. MEM j middle ==> _` (qspec_then `j` mp_tac) >> simp[]
QED
