Theory loadElimReachedStore
Ancestors
  loadElimOccurrenceInvariants loadElimReplacementSound
  loadElimStructuralCurrentness loadElimReachedNormalize
  loadElimHomogeneousCurrentness loadElimDefs loadElimOccurrence
  loadElimKeyShapeInvariant loadElimKeyRead finite_map
  dfgCorrectnessProof basePtrDefs memoryCopyElisionSound
  dfAnalyzeDefs cfgAnalysis list
  loadElimConfiguredGeneration loadElimGenerationSound venomWf

Theorem le_configured_store_nop_test:
  le_configured_context ctx /\
  ctx.lctx_config.lc_store = SOME i.inst_opcode /\
  load_elim_inst ctx actions ll i = mk_nop_inst i ==>
  ?addr value vs.
    i.inst_operands = [addr; value] /\
    FLOOKUP (unwrap_load_lattice ll)
      (load_get_write_key ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand ctx.lctx_dfg []) i) = SOME vs /\
    vs <> [] /\
    EVERY (\a. case (a,value) of (Var _,Var _) =>
      normalize_operand ctx.lctx_dfg [] a = normalize_operand ctx.lctx_dfg [] value
      | _ => a = value) vs
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> ctx.lctx_config.lc_load /\
   i.inst_opcode <> NOP` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, dload_config_def, calldataload_config_def] >>
  `i <> mk_nop_inst i` by
    (strip_tac >> pop_assum (mp_tac o AP_TERM ``\j:instruction. j.inst_opcode``) >>
     simp[passSharedDefsTheory.mk_nop_inst_def]) >>
  qpat_x_assum `load_elim_inst _ _ _ _ = _` mp_tac >>
  simp[load_elim_inst_def] >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem le_configured_store_opcode:
  le_configured_context ctx /\ ctx.lctx_config.lc_store = SOME i.inst_opcode ==>
  MEM (i.inst_opcode,ctx.lctx_addr_space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)]
Proof
  strip_tac >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def]
QED

Theorem le_configured_store_outputs:
  le_configured_context ctx /\ ctx.lctx_config.lc_store = SOME i.inst_opcode /\
  inst_wf i ==> i.inst_outputs = []
Proof
  strip_tac >> drule_all le_configured_store_opcode >>
  simp[] >> strip_tac >> fs[inst_wf_def]
QED
