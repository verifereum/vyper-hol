Theory dftPacketShapeFacts
Ancestors
  o2PassContract o1PassContract o2UnitShapeDefs unitShapeDefs
  venomWf venomInst list

Theorem dft_packet_shape_member_fn:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions ==>
  o1_fn_shape_at shape C fn
Proof
  Cases_on `shape` >>
  simp[o1_ctx_shape_at_def, o1_ctx_shape_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem dft_packet_shape_member_wf:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions ==> wf_function fn
Proof
  strip_tac >> drule_all dft_packet_shape_member_fn >>
  Cases_on `shape` >> simp[o1_fn_shape_at_def, o1_fn_shape_def]
QED

Theorem inv_source_inst_shape_at:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions ==>
  EVERY (inst_shape_ok_at shape) (fn_insts fn)
Proof
  strip_tac >> drule_all dft_packet_shape_member_fn >>
  Cases_on `shape` >>
  simp[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_at_def, fn_shape_ok_def]
QED

Theorem dft_packet_shape_member_block:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks ==>
  EVERY (inst_shape_ok_at shape) bb.bb_instructions
Proof
  strip_tac >> drule_all_then assume_tac inv_source_inst_shape_at >>
  fs[EVERY_MEM, fn_insts_def] >> rpt strip_tac >>
  first_x_assum irule >> irule fmp_fn_insts_blocks_intro >>
  qexists_tac `bb` >> simp[]
QED
