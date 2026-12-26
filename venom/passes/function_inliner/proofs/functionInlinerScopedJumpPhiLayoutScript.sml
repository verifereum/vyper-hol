Theory functionInlinerScopedJumpPhiLayout
Ancestors
  functionInlinerSiteReachBranchPhiInputs functionInlinerSiteRun functionInlinerDefs list

Theorem scoped_jump_caller_phi_edit:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ f.if_fn = site.site_caller /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME pb /\
  f.if_state.vs_inst_idx = PRE (LENGTH pb.bb_instructions) /\ MEM l (bb_succs pb) /\
  lookup_block l f.if_fn.fn_blocks = SOME sb /\
  lookup_block l a.ia_fn.fn_blocks = SOME tb /\
  (!i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI ==>
    EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels f.if_fn)) i.inst_operands) ==>
  (l = site.site_block.bb_label ==> phi_prefix_length sb.bb_instructions <= site.site_index) /\
  (?edit.
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
      MAP (inline_inst_fields o edit) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
    !i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI /\ phi_well_formed i.inst_operands ==>
      (edit i).inst_outputs = MAP f.if_var i.inst_outputs /\
      resolve_phi a.ia_state.vs_current_bb (edit i).inst_operands =
        OPTION_MAP (inl_map_operand f.if_var) (resolve_phi f.if_state.vs_current_bb i.inst_operands))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[inl_site_frame_position_def] >>
  `lookup_block l site.site_target.fn_blocks = SOME tb` by metis_tac[] >>
  drule_all caller_phi_prefix_fields >> strip_tac >>
  drule_all caller_branch_position >> strip_tac >>
  simp[] >>
  qexists `if MEM l (bb_succs site.site_block) then
             subst_label_inst site.site_block.bb_label site.site_return else I` >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `~MEM (Label site.site_return) i.inst_operands` by
    (strip_tac >>
     `MEM site.site_return (fn_labels site.site_caller)` by
       (qpat_x_assum `!i. MEM i sb.bb_instructions /\ _ ==> _`
          (qspec_then `i` mp_tac) >> simp[EVERY_MEM]) >>
     fs[inl_site_layout_def,LET_THM]) >>
  drule_all caller_phi_selector >> simp[LET_THM]
QED

Theorem scoped_jump_cloned_phi_edit:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f (g::gs) a /\
  lookup_block l f.if_fn.fn_blocks = SOME sb /\
  lookup_block (STRCAT site.site_prefix l) a.ia_fn.fn_blocks = SOME tb /\
  (!i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI ==>
    EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels f.if_fn)) i.inst_operands) ==>
  ?edit.
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
      MAP (inline_inst_fields o edit) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
    !i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI /\ phi_well_formed i.inst_operands ==>
      (edit i).inst_outputs = MAP f.if_var i.inst_outputs /\
      resolve_phi a.ia_state.vs_current_bb (edit i).inst_operands =
        OPTION_MAP (inl_map_operand f.if_var) (resolve_phi f.if_state.vs_current_bb i.inst_operands)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_site_frame_position_def,inl_clone_pc_def] >>
  `lookup_block (STRCAT site.site_prefix l) site.site_target.fn_blocks = SOME tb` by metis_tac[] >>
  `lookup_block l site.site_callee.fn_blocks = SOME sb` by metis_tac[] >>
  drule_all clone_phi_prefix_fields >> strip_tac >>
  qexists `clone_instruction site.site_prefix (fn_labels site.site_callee)` >>
  simp[clone_instruction_def] >> rpt gen_tac >> strip_tac >>
  conj_tac >- simp[listTheory.MAP_EQ_f] >>
  irule clone_phi_selector >> metis_tac[]
QED
