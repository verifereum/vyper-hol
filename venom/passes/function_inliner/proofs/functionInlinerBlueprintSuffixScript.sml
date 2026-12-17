Theory functionInlinerBlueprintSuffix
Ancestors
  dallocaCreateGeometry exprLoweringProps emitHelper context compileEnv venomInst
  vfmConstants list rich_list words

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
