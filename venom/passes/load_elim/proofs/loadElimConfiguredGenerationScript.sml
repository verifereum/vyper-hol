Theory loadElimConfiguredGeneration
Ancestors
  loadElimGenerationSound loadElimKeyShapeInvariant loadElimTransferProvenance
  loadElimOperandValidity loadElimKeyReadOperational loadElimKeyRead
  dfgCorrectnessProof loadElimDefs venomExecSemantics venomState list words finite_map
  memLocDefs codegenRel contextCodegenRel

Theorem le_configured_load_opcode:
  le_configured_context ctx /\ inst.inst_opcode = ctx.lctx_config.lc_load ==>
  MEM (inst.inst_opcode,ctx.lctx_addr_space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata);
     (DLOAD,AddrSp_Data)]
Proof
  simp[le_configured_context_def] >> strip_tac >>
  gvs[memory_config_def, storage_config_def, transient_config_def,
      dload_config_def, calldataload_config_def]
QED

Theorem le_configured_store_opcode:
  le_configured_context ctx /\
  ctx.lctx_config.lc_store = SOME inst.inst_opcode ==>
  MEM (inst.inst_opcode,ctx.lctx_addr_space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)]
Proof
  simp[le_configured_context_def] >> strip_tac >>
  gvs[memory_config_def, storage_config_def, transient_config_def,
      dload_config_def, calldataload_config_def]
QED

Theorem le_generating_load_address_exists:
  MEM (inst.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata);
     (DLOAD,AddrSp_Data)] /\
  inst.inst_operands = [addr] /\ step_inst fuel C inst s = OK t ==>
  ?w. eval_operand addr s = SOME w
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  simp[step_inst_base_opcode_eqs, exec_read1_def] >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem le_generating_store_address_exists:
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
  inst.inst_operands = [addr;value] /\ step_inst fuel C inst s = OK t ==>
  ?w. eval_operand addr s = SOME w
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  simp[step_inst_base_opcode_eqs, exec_write2_def] >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem le_configured_generation_evaluates_address:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op /\
  step_inst fuel C inst s = OK t ==>
  ?w. eval_operand (HD inst.inst_operands) s = SOME w
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      drule_all le_generating_load_address_exists >> simp[]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_generating_store_address_exists >> simp[]
QED

Theorem le_configured_generation_read_local:
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_inst_operands_valid ctx.lctx_dfg inst s /\
  le_transfer_generates ctx inst key op /\
  step_inst fuel C inst s = OK t /\
  (!a. key = LK_Op (Var a) ==> ~MEM a inst.inst_outputs) ==>
  le_key_read ctx.lctx_addr_space key t = eval_operand op t
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      drule_all le_generating_load_address_exists >> strip_tac >>
      `eval_operand (normalize_operand ctx.lctx_dfg [] addr) s = SOME w` by
        metis_tac[le_inst_operands_valid_eval, MEM] >>
      simp[eval_operand_def] >> irule le_generating_load_key >> simp[] >>
      conj_tac >- (gvs[] >> metis_tac[]) >> metis_tac[]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_generating_store_address_exists >> strip_tac >>
  `eval_operand (normalize_operand ctx.lctx_dfg [] addr) s = SOME w` by
    metis_tac[le_inst_operands_valid_eval, MEM] >>
  irule le_generating_store_key >> simp[] >> metis_tac[]
QED

Theorem le_configured_generation_read:
  le_configured_context ctx /\ (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  dfg_assigns_sound ctx.lctx_dfg s /\
  le_transfer_generates ctx inst key op /\
  step_inst fuel C inst s = OK t /\
  (!a. key = LK_Op (Var a) ==> ~MEM a inst.inst_outputs) ==>
  le_key_read ctx.lctx_addr_space key t = eval_operand op t
Proof
  metis_tac[le_configured_generation_read_local,
            le_dfg_sound_inst_operands_valid]
QED

Triviality le_key_address_at_update_var:
  (!a. key = LK_Op (Var a) ==> a <> out) ==>
  le_key_address_at sites space key (update_var out v s) =
  le_key_address_at sites space key s
Proof
  namedCases_on `key` ["operand", "loc"] >> simp[le_key_address_at_def] >>
  Cases_on `operand` >>
  simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Triviality le_key_address_at_store_bindings:
  t.vs_vars = s.vs_vars /\ t.vs_labels = s.vs_labels ==>
  le_key_address_at sites space key t = le_key_address_at sites space key s
Proof
  namedCases_on `key` ["operand", "loc"] >> simp[le_key_address_at_def] >>
  Cases_on `operand` >> simp[eval_operand_def, lookup_var_def]
QED

Theorem le_configured_generation_address_at:
  le_configured_context ctx /\
  le_inst_operands_valid ctx.lctx_dfg inst s /\
  le_transfer_generates ctx inst key op /\ step_inst fuel C inst s = OK t /\
  (!a. key = LK_Op (Var a) ==> ~MEM a inst.inst_outputs) /\
  (!ml w. key = LK_Loc ml /\ eval_operand (HD inst.inst_operands) s = SOME w ==>
    le_location_range sites ml (w2n w) (addr_space_word_scale ctx.lctx_addr_space)) ==>
  ?a. eval_operand (HD inst.inst_operands) s = SOME (n2w a) /\
      a < dimword (:256) /\
      le_key_address_at sites ctx.lctx_addr_space key s = SOME a /\
      le_key_address_at sites ctx.lctx_addr_space key t = SOME a
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      drule_all le_generating_load_address_exists >> strip_tac >>
      `eval_operand (normalize_operand ctx.lctx_dfg [] addr) s = SOME w` by
        metis_tac[le_inst_operands_valid_eval, MEM] >>
      `le_key_address_at sites ctx.lctx_addr_space key s = SOME (w2n w)` by
        (Cases_on `inst.inst_opcode = DLOAD`
         >- gvs[load_get_read_key_def, use_memloc_for_read_def, le_key_address_at_def] >>
         qpat_assum `key = load_get_read_key _ _ _ _ _` SUBST1_TAC >>
         irule le_configured_read_key_address_at >> simp[] >>
         rpt strip_tac >>
         `use_memloc_for_read ctx.lctx_addr_space` by
           gvs[use_memloc_for_read_def] >>
         fs[load_get_read_key_def] >> metis_tac[]) >>
      drule_all le_generating_load_state >> strip_tac >>
      `le_key_address_at sites ctx.lctx_addr_space key t =
       le_key_address_at sites ctx.lctx_addr_space key s` by
        (qpat_x_assum `t = update_var _ _ _` SUBST1_TAC >>
         irule le_key_address_at_update_var >> metis_tac[MEM]) >>
      qexists_tac `w2n w` >> simp[w2n_lt] >> metis_tac[]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all le_generating_store_address_exists >> strip_tac >>
  `eval_operand (normalize_operand ctx.lctx_dfg [] addr) s = SOME w` by
    metis_tac[le_inst_operands_valid_eval, MEM] >>
  `le_key_address_at sites ctx.lctx_addr_space key s = SOME (w2n w)` by
    (qpat_assum `key = load_get_write_key _ _ _ _ _` SUBST1_TAC >>
     irule le_configured_write_key_address_at >> simp[] >>
     rpt strip_tac >>
     `use_memloc_for_write ctx.lctx_addr_space` by
       gvs[use_memloc_for_write_def] >>
     fs[load_get_write_key_def] >> metis_tac[]) >>
  drule_all le_generating_store_state >> strip_tac >>
  qexists_tac `w2n w` >> simp[w2n_lt] >>
  metis_tac[le_key_address_at_store_bindings]
QED

Theorem le_configured_generation_location:
  le_configured_context ctx /\ le_transfer_generates ctx inst (LK_Loc ml) op ==>
  ml = operand_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
    (HD inst.inst_operands)
Proof
  simp[le_transfer_generates_def] >> strip_tac
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      Cases_on `inst.inst_opcode = DLOAD`
      >- gvs[load_get_read_key_def, use_memloc_for_read_def] >>
      `MEM (inst.inst_opcode,ctx.lctx_addr_space)
         [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
          (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)]` by fs[] >>
      drule_all (Q.SPEC `ctx.lctx_dfg` le_configured_read_location) >> strip_tac >>
      gvs[load_get_read_key_def, le_word_segment_location, AllCaseEqs()]) >>
  drule_all le_configured_store_opcode >> strip_tac >>
  drule_all (Q.SPEC `ctx.lctx_dfg` le_configured_write_location) >> strip_tac >>
  gvs[load_get_write_key_def, le_word_segment_location, AllCaseEqs()]
QED

Theorem le_configured_generation_operand_key:
  le_transfer_generates ctx inst (LK_Op addr) gen ==>
  normalize_operand ctx.lctx_dfg [] (HD inst.inst_operands) = addr
Proof
  simp[le_transfer_generates_def] >> rpt strip_tac >>
  gvs[load_get_read_key_def, load_get_write_key_def, AllCaseEqs()]
QED

Theorem le_configured_generation_key_memloc:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op ==>
  load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key =
    operand_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space (HD inst.inst_operands) \/
  load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key =
    operand_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand ctx.lctx_dfg [] (HD inst.inst_operands))
Proof
  namedCases_on `key` ["addr", "ml"] >> simp[load_key_to_memloc_def]
  >- metis_tac[le_configured_generation_operand_key] >>
  metis_tac[le_configured_generation_location]
QED

Theorem le_configured_generation_allocated_address:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
    SOME (Allocation aid) ==>
  ?v off.
    (HD inst.inst_operands = Var v \/
     normalize_operand ctx.lctx_dfg [] (HD inst.inst_operands) = Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) off) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v
Proof
  strip_tac >> drule_all le_configured_generation_key_memloc >> strip_tac >>
  metis_tac[le_operand_memloc_allocation]
QED

Theorem le_configured_memory_generation_range:
  le_configured_context ctx /\ ctx.lctx_addr_space = AddrSp_Memory /\
  le_transfer_generates ctx inst key op /\ step_inst fuel C inst s = OK t /\
  eval_operand (HD inst.inst_operands) s = SOME w ==>
  (inst.inst_opcode = MLOAD /\
   (?ops. mem_read_ops inst = SOME ops /\ ops.iao_ofst = HD inst.inst_operands) /\
   source_memory_read_ranges inst s = [(w2n w,32)]) \/
  (inst.inst_opcode = MSTORE /\
   (?ops. mem_write_ops inst = SOME ops /\ ops.iao_ofst = HD inst.inst_operands) /\
   source_memory_write_ranges inst s = [(w2n w,32)])
Proof
  strip_tac >> fs[le_transfer_generates_def]
  >- (drule_all le_configured_load_opcode >> strip_tac >>
      gvs[mem_read_ops_def, source_memory_read_ranges_def]) >>
  drule_all le_configured_store_opcode >> strip_tac >> gvs[] >>
  `eval_operand addr s = SOME w` by fs[] >>
  `?value. eval_operand op s = SOME value` by
    (mp_tac (Q.INST [`space` |-> `AddrSp_Memory`,
                     `value` |-> `op`, `ctx` |-> `C`] le_generating_store_state) >>
     simp[] >> metis_tac[]) >>
  gvs[mem_write_ops_def, source_memory_write_ranges_def, fixed_source_write_range_def]
QED

Theorem le_configured_generation_location_range:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op /\
  le_inst_operands_valid ctx.lctx_dfg inst s /\
  eval_operand (HD inst.inst_operands) s = SOME w /\
  (!v aid delta.
    (HD inst.inst_operands = Var v \/
     normalize_operand ctx.lctx_dfg [] (HD inst.inst_operands) = Var v) /\
    load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key =
      operand_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space (Var v) /\
    bp_ptr_from_op ctx.lctx_bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root ctx.lctx_dfg ctx.lctx_bp [] v ==>
    ?b z. sites aid = SOME (b,z) /\ b <= w2n w /\
       w2n w + addr_space_word_scale ctx.lctx_addr_space <= b + z /\
       (!d. delta = SOME d ==> w2n w = b + d)) ==>
  le_location_range sites (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key)
    (w2n w) (addr_space_word_scale ctx.lctx_addr_space)
Proof
  strip_tac >>
  `MEM (HD inst.inst_operands) inst.inst_operands` by fs[le_transfer_generates_def] >>
  drule_all le_inst_operands_valid_eval >> strip_tac >>
  drule_all le_configured_generation_key_memloc >> strip_tac >>
  qpat_x_assum `load_key_to_memloc _ _ _ _ = _` SUBST_ALL_TAC >>
  irule le_operand_location_range >> simp[] >> metis_tac[]
QED

Theorem le_configured_unrooted_generation_range:
  le_configured_context ctx /\ le_transfer_generates ctx inst key op /\
  le_inst_operands_valid ctx.lctx_dfg inst s /\
  eval_operand (HD inst.inst_operands) s = SOME w /\
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca = NONE ==>
  le_location_range sites (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key)
    (w2n w) (addr_space_word_scale ctx.lctx_addr_space)
Proof
  strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `ctx`, `inst` |-> `inst`, `key` |-> `key`, `op` |-> `op`,
    `s` |-> `s`, `sites` |-> `sites`, `w` |-> `w`] le_configured_generation_location_range) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  gvs[operand_to_memloc_def, basePtrDefsTheory.bp_segment_from_ops_def]
QED
