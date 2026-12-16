Theory dftPacketPseudoSuccessorCursor
Ancestors
  dftPacketShapeFacts dftGasToListReachBoundary dftRunRel venomInstProps
  venomWf venomInst rich_list list

Theorem dft_packet_retained_pseudo_cursor_at:
  LIST_REL (\f g. g = dft_fn f) C7.ctx_functions C8.ctx_functions /\
  o1_ctx_shape_at shape C8 /\ MEM sf C7.ctx_functions /\ fn = dft_fn sf /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bt /\
  get_instruction bt s.vs_inst_idx = SOME inst /\
  bt.bb_instructions = ps ++ ys /\ EVERY (\i. is_pseudo i.inst_opcode) ps /\
  s.vs_inst_idx < LENGTH ps /\ ~is_terminator inst.inst_opcode /\
  step_inst fuel C8 inst s = OK u /\
  s1 = u with vs_inst_idx := SUC s.vs_inst_idx /\ active_inst fn i1 s1 ==>
  is_pseudo inst.inst_opcode /\ get_instruction bt s1.vs_inst_idx = SOME i1
Proof
  strip_tac >> conj_tac
  >- (`s.vs_inst_idx < LENGTH (ps ++ ys)` by simp[] >>
      `inst = EL s.vs_inst_idx ps` by fs[get_instruction_def, EL_APPEND1] >>
      fs[EVERY_EL]) >>
  `MEM fn C8.ctx_functions` by (drule_all LIST_REL_MEM_IMP >> simp[]) >>
  `wf_function fn` by (drule_all dft_packet_shape_member_wf >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac active_inst_lookup_distinct >>
  `s1.vs_current_bb = s.vs_current_bb` by
    (drule_all venomInstPropsTheory.step_preserves_control_flow >> simp[]) >>
  gvs[]
QED
