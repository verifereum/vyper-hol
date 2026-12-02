Theory lowerDloadMloadProducer
Ancestors
  lowerDloadMemoryExecution lowerDloadShiftProducer lowerDloadVariableTransport
  lowerDloadMaskBounds lowerDloadParamProducer lowerDloadOpaqueExecution
  lowerDloadReachableDiscipline lowerDloadPairedBoundary lowerDloadOwnership
  lowerDloadProvenanceSupport o1PassContract
  lowerDloadTargetGeometry lowerDloadAllocation ptrDiscipline
  pointerConfinedDefs contextCodegenRel memLocDefs venomInst
  venomExecSemantics venomState finite_map list pred_set words codegenRel

Theorem ld_mload_update:
  i.inst_opcode = MLOAD /\ i.inst_outputs = [out] /\
  step_inst fuel C i s = OK s' ==> ?w. s' = update_var out w s
Proof
  strip_tac >> qpat_x_assum `step_inst fuel C i s = OK s'` mp_tac >>
  simp[Once step_inst_non_invoke, SimpLHS] >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  qpat_assum `i.inst_opcode = _` (fn th => pure_rewrite_tac[th]) >>
  simp[exec_read1_def, SimpLHS] >>
  strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem ld_mload_taint_nonvar:
  i.inst_opcode = MLOAD /\ i.inst_outputs = [out] /\
  step_inst fuel C i s = OK s' ==>
  (step_taint i s s' tn).t_mem = tn.t_mem /\
  (step_taint i s s' tn).t_stor = tn.t_stor /\
  (step_taint i s s' tn).t_trans = tn.t_trans /\
  (step_taint i s s' tn).t_imm = tn.t_imm
Proof
  strip_tac >> drule_all ld_mload_update >> strip_tac >> gvs[] >>
  simp[step_taint_def, mem_taint_def, new_site_bytes_def,
    written_taint_def, step_writes_def, source_memory_write_ranges_def,
    store_taint_def, imm_taint_def, adopt_reset_def, update_var_def,
    range_bytes_def, EXTENSION, FLOOKUP_DEF] >>
  simp[SF CONJ_ss] >>
  namedCases_on `i.inst_operands` ["", "a ops1"] >> simp[] >>
  namedCases_on `ops1` ["", "b ops2"] >> simp[] >>
  namedCases_on `ops2` ["", "c ops3"] >> simp[] >>
  Cases_on `ops3` >> simp[]
QED

Theorem ld_mload_live_backward:
  i.inst_opcode = MLOAD /\ i.inst_operands = [op] /\
  i.inst_outputs = [out] /\
  ld_owned_vars V E AG AH tn un s t /\
  (!v. op = Var v ==> v IN V) /\ op_taint tn op = {} /\
  access_ok lo G fn i s /\
  (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
  (!v b z. FLOOKUP AG v = NONE /\ FLOOKUP G v = SOME (b,z) ==>
     fl <= b /\ b + z < dimword (:256)) /\
  ~in_revert_forward fn s /\
  (!v owner bs sz. FLOOKUP AG v = SOME(owner,(bs,sz)) ==>
    owner IN live /\ bs+sz < dimword(:256)) /\
  (!owner bs bt sz. owner IN live /\ ld_site_entry E owner bs bt sz ==>
    bt+sz < dimword(:256)) /\
  (!a. a < lo ==> R a a) /\
  (!a. fl <= a /\ a < dimword (:256) ==> R a a) /\
  (!a b. ld_site_bytes E live a b ==> R a b) /\
  ld_byte_rel R tn.t_mem un.t_mem
    (\a. read_memory a 1 s) (\b. read_memory b 1 t) /\
  step_inst fuelT CT i t = OK t' ==>
  ?s'. step_inst fuelS CS i s = OK s' /\
    ld_owned_vars V E (ld_step_prov AP AG L i) (ld_step_prov BP AH H i)
      (step_taint i s s' tn) (step_taint i t t' un) s' t'
Proof
  strip_tac >>
  `!u. step_inst fuelS CS i u = step_inst fuelT CT i u` by
    (gen_tac >> simp[step_inst_non_invoke] >>
     pure_once_rewrite_tac[step_inst_base_def] >>
     qpat_assum `i.inst_opcode = MLOAD` (fn th => pure_rewrite_tac[th]) >> simp[]) >>
  simp[] >> irule ld_owned_mload_backward >>
  simp[] >> qexists_tac `R` >> simp[] >>
  rpt strip_tac >> drule_all ld_owned_mload_live_range >> simp[]
QED

