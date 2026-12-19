Theory makeSsaPresortOrigin
Ancestors
  makeSsaCurrentOrigin makeSsaCurrentSourceCuts makeSsaCurrentTreeTrace
  makeSsaOriginCleanup makeSsaOriginInvariant venomFnScheduleRunner irSupply
  makeSsaDefs venomInst venomWf unitShapeDefs list

Theorem make_ssa_presort_inst_origin:
  current_structural_certificate s fn fn0 s' A H events /\
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_covers_fn s fn /\
  ir_supply_inst_ok s /\ MEM i (fn_insts fn0) /\
  ~MEM i.inst_opcode [PHI; ASSIGN; NOP] ==>
  ?j orig. MEM j (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\
    j.inst_operands = MAP (\op. case op of Var u => Var (orig u) | _ => op)
      i.inst_operands
Proof
  strip_tac >>
  qpat_x_assum `current_structural_certificate _ _ _ _ _ _ _` mp_tac >>
  simp[current_structural_certificate_def] >> strip_tac >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  drule_all make_ssa_current_rename_origins >> strip_tac >>
  drule origin_cleanup_blocks >>
  disch_then (qspec_then `blocks_have_leading_phi fn.fn_blocks` mp_tac) >>
  simp[EVERY_MEM] >> strip_tac >>
  `origin_after_cleanup fn orig i` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  fs[origin_after_cleanup_def, origin_ordinary_def, origin_phi_def] >>
  metis_tac[]
QED
