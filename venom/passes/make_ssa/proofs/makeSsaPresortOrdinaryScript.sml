Theory makeSsaPresortOrdinary
Ancestors
  makeSsaCurrentSourceCuts makeSsaCurrentFinalBlock makeSsaCurrentCleanupShape
  makeSsaCurrentTreeTrace makeSsaDefs venomExecProofs venomInst venomInstProofs
  venomWf unitShapeDefs makeSsaCurrentTreePaths makeSsaCurrentRenameTrace
  makeSsaCurrentTraceCertificate makeSsaCurrentProps makeSsaRfTransport
  list rich_list

Theorem current_certificate_event_for_block[local]:
  current_structural_certificate s fn fn0 s' A H events /\
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  MEM bb fn.fn_blocks ==>
  ?ev. MEM ev events /\ current_event_label ev = bb.bb_label
Proof
  strip_tac >>
  `MEM bb.bb_label (fn_labels fn)` by (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all current_actual_tree_label_member >> strip_tac >>
  fs[current_structural_certificate_def] >>
  `MAP (\b. b.bb_label) ins = MAP (\b. b.bb_label) fn.fn_blocks` by
    metis_tac[add_phi_nodes_supply_labels] >>
  metis_tac[current_actual_tree_lookup_coverage, current_tree_trace_event_coverage]
QED

Theorem make_ssa_presort_ordinary_member:
  current_structural_certificate s fn fn0 s' A H events /\
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode <> PHI ==>
  ?inst' rs. MEM inst' (fn_insts fn0) /\ inst'.inst_opcode = inst.inst_opcode /\
    inst'.inst_operands = rename_current_operands rs inst.inst_operands
Proof
  strip_tac >> fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  drule_all current_certificate_event_for_block >> strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  qspec_then `bb.bb_instructions`
    (qx_choose_then `pre` (qx_choose_then `tail` assume_tac)) rf_phi_partition_exists >>
  `MEM inst tail` by (gvs[EVERY_MEM] >> metis_tac[]) >>
  `?j. j < LENGTH tail /\ EL j tail = inst` by metis_tac[MEM_EL] >>
  `?before after. events = before ++ ev::after` by metis_tac[MEM_SPLIT] >>
  PairCases_on `ev` >> fs[current_event_label_def] >>
  `(EL j tail).inst_opcode <> PHI` by simp[] >>
  mp_tac (Q.INST [
    `s` |-> `s`, `fn` |-> `fn`, `fn'` |-> `fn0`, `s'` |-> `s'`,
    `A` |-> `A`, `H` |-> `H`, `events` |-> `events`, `eb` |-> `eb`,
    `before` |-> `before`, `l` |-> `ev0`, `bb` |-> `ev1`, `s0` |-> `ev2`,
    `rs0` |-> `(ev3,ev4)`, `H0` |-> `ev5`, `E0` |-> `ev6`, `ren` |-> `ev7`,
    `s1` |-> `ev8`, `rs1` |-> `(ev9,ev10)`, `H1` |-> `ev11`, `E1` |-> `ev12`,
    `bbs1` |-> `ev13`, `bbs2` |-> `ev14`, `after` |-> `after`,
    `old` |-> `bb`, `phis` |-> `pre`, `tail` |-> `tail`,
    `j` |-> `j`, `i` |-> `LENGTH (pre:instruction list) + j`] current_certificate_ordinary_position) >>
  simp[] >> strip_tac >>
  `EL (LENGTH (pre:instruction list) + j) bb.bb_instructions = inst` by
    simp[EL_APPEND_EQN] >>
  fs[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM] >>
  qmatch_asmsub_abbrev_tac `current_inst_no_id (EL k out.bb_instructions)` >>
  drule current_inst_trace_opcode >> strip_tac >>
  drule current_inst_trace_operands >> strip_tac >>
  `k < LENGTH ev7` by
    (qpat_assum `current_source_cut _ _ (SUC _) _ _`
       (strip_assume_tac o REWRITE_RULE [current_source_cut_def]) >>
     gvs[] >> decide_tac) >>
  `LENGTH out.bb_instructions = LENGTH ev7` by
    (drule current_structural_certificate_final_event >>
     disch_then (qspecl_then
       [`(bb.bb_label,ev1,ev2,(ev3,ev4),ev5,ev6,ev7,ev8,(ev9,ev10),ev11,ev12,ev13,ev14)`,
        `eb`, `before`, `after`] mp_tac) >>
     simp[current_event_label_def, current_event_renamed_block_def] >>
     Cases_on `blocks_have_leading_phi fn.fn_blocks` >>
     fs[current_cleanup_block_length, current_replay_edges_length]) >>
  qexistsl [`EL k out.bb_instructions`, `rs`] >>
  fs[current_inst_no_id_def, instruction_component_equality] >>
  metis_tac[lookup_block_MEM, MEM_EL]
QED
