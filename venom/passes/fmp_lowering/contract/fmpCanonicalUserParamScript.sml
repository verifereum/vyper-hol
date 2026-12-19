Theory fmpCanonicalUserParam
Ancestors
  fnFrameBoundaryInvoke fnFrameBoundaryEntryParams callLayoutDefs venomInst
  venomInstProofs o1PassContract list rich_list

Theorem canonical_user_param_index:
  canonical_param_prefix fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = PARAM ==>
  ?j. inst.inst_operands = [Lit (n2w j)] /\
      j < LENGTH (fn_user_param_insts fn) /\ LENGTH inst.inst_outputs = 1
Proof
  strip_tac >>
  drule (iffLR canonical_param_prefix_iff) >> strip_tac >>
  `fn_user_param_insts fn = users` by
    metis_tac[canonical_param_prefix_queries] >>
  `MEM inst users` by
    (gvs[venomInstTheory.fn_insts_def, fn_insts_blocks_MEM,
         no_param_insts_def, EVERY_MEM, MEM_APPEND,
         venomInstTheory.is_param_opcode_def] >>
     metis_tac[venomInstTheory.is_param_opcode_def]) >>
  fs[param_insts_from_append] >>
  qpat_x_assum `MEM inst users` mp_tac >>
  rewrite_tac[MEM_EL] >> strip_tac >>
  drule_all fnFrameBoundaryEntryParamsTheory.param_insts_from_el >>
  simp[param_inst_at_def] >> strip_tac >>
  qexists_tac `n` >> simp[]
QED
