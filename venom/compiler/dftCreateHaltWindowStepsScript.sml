Theory dftCreateHaltWindowSteps
Ancestors
  dftRunRel dftCorrectness venomExecSemantics venomEffects venomInst venomState
  venomWf dftGasOracleDefs dftScheduleOrder dftShape dftStructural dftDefs
  o1PassContract passSharedDefs venomExecProofs finite_map rich_list list arithmetic
Libs
  stepInstBaseLib

Theorem create_halt_window_empty_write_ok:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  write_effects i.inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op i.inst_opcode /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  (!op. MEM op i.inst_operands ==> ?v. eval_operand op s = SOME v) ==>
  ?u. step_inst_base i s = OK u
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  fs[is_terminator_def, is_pseudo_def, is_alloca_op_def, write_effects_def,
     empty_effects_def, all_effects_def] >>
  fs[inst_wf_def] >>
  with_opcode_clause simp >>
  gvs[LENGTH_EQ_NUM_compute, DISJ_IMP_THM, FORALL_AND_THM] >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  Cases_on `s.vs_gas_readings` >> simp[]
QED

Theorem create_halt_window_output_nonpseudo:
  dft_fn_rel fn fn' /\ fn' = dft_fn fn /\ MEM bb fn'.fn_blocks /\
  bb.bb_instructions = front ++ obs::(ws ++ back) /\
  ~is_pseudo obs.inst_opcode ==>
  EVERY (\i. ~is_pseudo i.inst_opcode) (obs::ws)
Proof
  strip_tac >>
  `fn_pseudos_prefix fn'` by
    metis_tac[dft_fn_rel_def, dft_fn_pseudos_prefix] >>
  `pseudos_prefix bb` by metis_tac[fn_pseudos_prefix_def] >>
  simp[listTheory.EVERY_EL] >> rpt strip_tac >>
  qpat_x_assum `pseudos_prefix bb` mp_tac >> simp[pseudos_prefix_def] >>
  qexistsl_tac [`LENGTH front`, `LENGTH front + SUC n`] >>
  simp[EL_APPEND_EQN]
QED


Triviality window_source_value_label:
  from_block bi i /\ MEM (Label l) i.inst_operands /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> CODECOPY /\
  ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode ==>
  ?a. MEM a bi /\ MEM (Label l) a.inst_operands /\
      a.inst_opcode <> INVOKE /\ a.inst_opcode <> CODECOPY /\
      ~is_terminator a.inst_opcode /\ ~is_pseudo a.inst_opcode
Proof
  rw[from_block_def] >> gvs[]
  >- (qexists_tac `i` >> simp[]) >>
  qexists_tac `j` >> gvs[dftShapeTheory.flip_operands_operand_mem,
                           flip_operands_is_terminator] >>
  gvs[is_flippable_def, is_comparator_def] >>
  Cases_on `j.inst_opcode` >> gvs[is_commutative_def]
QED

Theorem create_halt_window_labels_bound:
  ctx_labels_bound C initial.vs_labels /\ MEM fn C.ctx_functions /\
  dft_fn_rel fn fn' /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  bb'.bb_instructions = front ++ ws ++ c::back /\
  ev_reachable orc initial C' p d fn' inst
    (t with vs_gas_readings := initial.vs_gas_readings) /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
              i.inst_opcode <> INVOKE /\
              Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
  MEM c.inst_opcode [CREATE; CREATE2] ==>
  !i l. MEM i (ws ++ [c]) /\ MEM (Label l) i.inst_operands ==>
        l IN FDOM ((t with vs_outcomes := TAKE n t.vs_outcomes).vs_labels)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> simp[] >>
  `t.vs_labels = initial.vs_labels` by
    (drule ev_reachable_labels >> simp[]) >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> CODECOPY /\
   ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode` by
    (Cases_on `MEM i ws`
     >- (qpat_x_assum `EVERY _ ws` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `i` mp_tac) >> simp[] >>
         Cases_on `i.inst_opcode = CODECOPY` >> simp[write_effects_def])
     >> gvs[MEM_APPEND, is_pseudo_def, is_terminator_def]) >>
  `MEM i bb'.bb_instructions` by (simp[MEM_APPEND] >> fs[MEM_APPEND]) >>
  qpat_x_assum `bb'.bb_instructions = front ++ ws ++ c::back` kall_tac >>
  drule_all dft_fn_rel_lookup_order >>
  simp[dftScheduleOrderTheory.dft_block_rel_def] >> strip_tac >>
  `from_block bb.bb_instructions i` by
    (qpat_x_assum `MEM i bb'.bb_instructions` mp_tac >>
     simp[MEM_APPEND, MEM_FILTER] >> fs[EVERY_MEM]) >>
  drule_all window_source_value_label >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  fs[ctx_labels_bound_def] >> metis_tac[]
QED
