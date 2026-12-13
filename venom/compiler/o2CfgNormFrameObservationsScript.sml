(* Static memory and revert-forward observations at aligned CFG cursors. *)
Theory o2CfgNormFrameObservations
Ancestors
  o2CfgNormCut o2CfgNormPrimitive o2CfgNormShape o2DataLayout
  o1ContractCfgNorm o1PassLift cfgNormSupplySim contextCodegenRel codegenRel
  unitMemInv unitTransformDefs venomExecProofs venomFnInstsProofs venomInst
  stateFrame list rich_list

Theorem o2_frame_no_ranges[local]:
  MEM i.inst_opcode [PHI; JMP; JNZ; DJMP; ASSIGN; INVOKE] ==>
  inst_mem_ranges i t = []
Proof
  simp[MEM, DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >>
  simp[inst_mem_ranges_def, contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem o2_image_index[local]:
  k < LENGTH bb.bb_instructions ==>
  (EL k (o2_split_image e bb).bb_instructions).inst_opcode =
    (EL k bb.bb_instructions).inst_opcode /\
  (EL k (o2_split_image e bb).bb_instructions).inst_outputs =
    (EL k bb.bb_instructions).inst_outputs /\
  supply_inst_image e.ocs_pred.bb_label e.ocs_target.bb_label
    e.ocs_forward.bb_label e.ocs_repls (EL k bb.bb_instructions)
    (EL k (o2_split_image e bb).bb_instructions)
Proof
  simp[o2_split_image_def, supply_block_image_index, supply_block_image_index_image]
QED

(* The raw image can substitute in any terminator. The edge's read invariant
   rules out the split target in the value operands of non-jump terminators. *)
Theorem o2_edge_no_target_value[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  MEM bb f.fn_blocks /\ MEM i bb.bb_instructions ==>
  ~MEM (Label e.ocs_target.bb_label) (inst_value_operands i)
Proof
  strip_tac >> `MEM i (fn_insts f)` by metis_tac[MEM_fn_insts] >>
  `MEM e.ocs_target.bb_label (fn_labels f)` by
    (fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def, fn_labels_def, MEM_MAP] >>
     metis_tac[]) >>
  fs[o2_cfg_split_edge_def, o2_cfg_reads_def] >> metis_tac[]
QED

Theorem o2_image_length[local,simp]:
  LENGTH (o2_split_image e bb).bb_instructions = LENGTH bb.bb_instructions
Proof
  simp[o2_split_image_def, supply_block_image_length]
QED

Theorem o2_image_uncut_inst[local]:
  supply_inst_image pred old new repls i j /\
  ~MEM i.inst_opcode [PHI; JMP; JNZ; DJMP] /\
  ~MEM (Label old) (inst_value_operands i) ==> j = i
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- fs[supply_inst_image_def, is_terminator_def] >>
  irule o2_plain_inst_image >> simp[MEM] >>
  fs[] >> metis_tac[]
QED

Theorem o2_edge_image_get_unchanged[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  get_instruction bb k = SOME i /\ ~MEM i.inst_opcode [PHI; JMP; JNZ; DJMP] ==>
  get_instruction (o2_split_image e bb) k = SOME i
Proof
  strip_tac >> fs[get_instruction_def, AllCaseEqs()] >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  drule_all o2_edge_no_target_value >> strip_tac >>
  drule_then (qspec_then `e` strip_assume_tac) o2_image_index >>
  gvs[] >> drule_then irule o2_image_uncut_inst >> simp[]
QED

Theorem o2_split_frame_mem_index:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  get_instruction bb k = SOME i /\
  get_instruction (o2_split_image e bb) k = SOME j /\
  inst_mem_ranges j t <> [] ==> i = j
Proof
  strip_tac >>
  `i.inst_opcode = j.inst_opcode` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[o2_image_index]) >>
  `~MEM j.inst_opcode [PHI; JMP; JNZ; DJMP; ASSIGN; INVOKE]` by
    metis_tac[o2_frame_no_ranges] >>
  `~MEM i.inst_opcode [PHI; JMP; JNZ; DJMP]` by
    (qpat_x_assum `~MEM j.inst_opcode _` mp_tac >> simp[] >> metis_tac[]) >>
  drule_all o2_edge_image_get_unchanged >> simp[]
QED

Theorem o2_frame_mem_same_inst:
  supply_state_agree f s (t with vs_labels := s.vs_labels) /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) /\
  inst_mem_ranges i t <> [] ==> mem_corr i s i t
Proof
  strip_tac >>
  `~MEM i.inst_opcode [PHI; JMP; JNZ; DJMP; ASSIGN; INVOKE]` by
    metis_tac[o2_frame_no_ranges] >>
  `inst_value_operands i = i.inst_operands` by
    (Cases_on `i.inst_opcode` >> fs[inst_value_operands_def]) >>
  `s.vs_call_entry_fmp = t.vs_call_entry_fmp /\
   s.vs_alloca_next = t.vs_alloca_next /\ s.vs_allocas = t.vs_allocas /\
   s.vs_initial_fmp = t.vs_initial_fmp /\ s.vs_gas_readings = t.vs_gas_readings /\
   s.vs_fmp = t.vs_fmp` by
    fs[supply_state_agree_def, execution_frame_def] >>
  `inst_mem_ranges i s = inst_mem_ranges i t` by
    (irule supply_inst_mem_ranges_cong >> fs[]) >>
  simp[mem_corr_def, dalloca_no_wrap_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[MEM]
QED

Theorem o2_image_assign_rel[local]:
  LIST_REL (\a b.
    a.inst_opcode = b.inst_opcode /\ a.inst_outputs = b.inst_outputs /\
    (b.inst_opcode = ASSIGN ==> a = b))
    (o2_split_image e bb).bb_instructions bb.bb_instructions
Proof
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  simp[o2_split_image_def, supply_block_image_index, supply_block_image_body_index,
       is_terminator_def]
QED

Theorem o2_image_revert_forward_pair[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ MEM bb f.fn_blocks /\
  revert_forward_pair bb i j ==> revert_forward_pair (o2_split_image e bb) i j
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair _ _ _` mp_tac >>
  simp[revert_forward_pair_def] >> strip_tac >>
  `get_instruction (o2_split_image e bb) i = SOME inst1 /\
   get_instruction (o2_split_image e bb) j = SOME inst2` by
    (conj_tac >> irule o2_edge_image_get_unchanged >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> fs[get_instruction_def, AllCaseEqs()] >>
      `k < LENGTH bb.bb_instructions` by
        fs[o2_split_image_def, supply_block_image_length] >>
      drule_then (qspec_then `e` strip_assume_tac) o2_image_index >> metis_tac[]) >>
  qexistsl [`inst1`,`inst2`,`p`,`src`,`rds`,`p'`,`rds'`] >>
  `!k m op.
     resolve_block_assigns
       (REVERSE (TAKE k (DROP m (o2_split_image e bb).bb_instructions))) op =
     resolve_block_assigns (REVERSE (TAKE k (DROP m bb.bb_instructions))) op` by
    (rpt gen_tac >> irule supply_resolve_block_assigns_cong >>
     irule LIST_REL_REVERSE >> irule LIST_REL_TAKE >> irule LIST_REL_DROP >>
     irule o2_image_assign_rel) >>
  `!k op1 op2.
     same_after_assigns (REVERSE (TAKE k (o2_split_image e bb).bb_instructions)) op1 op2 =
     same_after_assigns (REVERSE (TAKE k bb.bb_instructions)) op1 op2` by
    (rpt gen_tac >> irule supply_same_after_assigns_cong >>
     irule LIST_REL_REVERSE >> irule LIST_REL_TAKE >> irule o2_image_assign_rel) >>
  simp[]
QED

Theorem o2_split_frame_revert_forward:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME (o2_split_image e bb) /\
  s.vs_inst_idx = t.vs_inst_idx /\ in_revert_forward f s ==>
  in_revert_forward g t
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >> strip_tac >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >> gvs[] >>
  drule_all o2_image_revert_forward_pair >> metis_tac[]
QED

Theorem o2_forward_frame_no_ranges:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\
  MEM j e.ocs_forward.bb_instructions ==> inst_mem_ranges j t = []
Proof
  simp[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >> strip_tac >>
  drule supply_split_opcodes >> simp[EVERY_MEM] >>
  disch_then drule >> strip_tac >> irule supply_inst_mem_ranges_empty >> simp[]
QED
