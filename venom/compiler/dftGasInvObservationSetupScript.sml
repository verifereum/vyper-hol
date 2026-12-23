Theory dftGasInvObservationSetup
Ancestors
  o2PassContract o2UnitShapeDefs
  dftPacketShapeFacts
  dftGasInvPairedHistory dftGasInvPairedPrefix dftGasInvTraceOrder
  dftGasInvCrossingProbe dftStaticReachAvailability
  dftGasInvFlexibleTrace dftGasOracleDefs dftRunRel dftScheduleOrder
  dftStructural dftDefs dftWf passSharedDefs o1PassContract unitShapeDefs contextCodegenRel
  venomEffects venomExecSemantics venomExecProofs venomInst venomState venomWf
  list rich_list sorting

Theorem inv_memory_observation_nonpseudo:
  inv_memory_observation opc ==> ~is_pseudo opc
Proof
  simp[inv_memory_observation_def] >> strip_tac >> gvs[is_pseudo_def]
QED

Theorem inv_flipped_memory_impossible[local]:
  is_flippable i.inst_opcode ==> ~inv_memory_observation (flip_operands i).inst_opcode
Proof
  Cases_on `i.inst_opcode` >>
  simp[is_flippable_def, is_commutative_def, is_comparator_def] >>
  namedCases_on `i.inst_operands` ["", "a rest"] >> simp[flip_operands_def, inv_memory_observation_def] >>
  namedCases_on `rest` ["", "b more"] >> simp[flip_operands_def, inv_memory_observation_def] >>
  Cases_on `more` >>
  simp[flip_operands_def, is_comparator_def, flip_comparison_opcode_def,
       inv_memory_observation_def]
QED

Theorem inv_memory_observation_original:
  from_block bi inst /\ inv_memory_observation inst.inst_opcode ==> MEM inst bi
Proof
  simp[from_block_def] >> strip_tac >> gvs[] >>
  metis_tac[inv_flipped_memory_impossible]
QED

Theorem inv_observation_normalized_setup_at:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn s0 startinst bb bb' pseudos srcpre srcpost consumed later.
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc initial C p d fn startinst s0 /\
    lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
    s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
    MEM bb fn.fn_blocks /\
    bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
    EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
    EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
    EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
    MAP (\i. i.inst_id) bb'.bb_instructions =
      MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
    ALL_DISTINCT (srcpre ++ inst::srcpost) /\
    PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
    dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
    inv_ev_ftrace orc p d C consumed s0 t /\
    t.vs_inst_idx = LENGTH pseudos + LENGTH consumed
Proof
  strip_tac >> drule inv_paired_history_static_at >>
  disch_then (qspecl_then [`shape`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all inv_paired_prefix_cut >> strip_tac
  >- metis_tac[inv_memory_observation_nonpseudo] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos /\
   FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = sourcebody` by
    (`FILTER (\i. is_pseudo i.inst_opcode) pseudos = pseudos /\
      FILTER (\i. ~is_pseudo i.inst_opcode) pseudos = [] /\
      FILTER (\i. is_pseudo i.inst_opcode) sourcebody = [] /\
      FILTER (\i. ~is_pseudo i.inst_opcode) sourcebody = sourcebody` by
       (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
     asm_rewrite_tac[FILTER_APPEND_DISTRIB, APPEND_NIL, APPEND]) >>
  `from_block bb.bb_instructions inst` by
    (drule_all dft_fn_rel_lookup_order >> simp[dft_block_rel_def] >>
     strip_tac >> gvs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `MEM inst bb.bb_instructions` by metis_tac[inv_memory_observation_original] >>
  `MEM inst sourcebody` by
    (gvs[EVERY_MEM] >> metis_tac[MEM_APPEND, inv_memory_observation_nonpseudo]) >>
  `?srcpre srcpost. sourcebody = srcpre ++ inst::srcpost` by metis_tac[MEM_SPLIT] >>
  `EVERY (inst_shape_ok_at shape) bb.bb_instructions` by
    (drule_all dft_packet_shape_member_block >> simp[]) >>
  `dft_remaining_inv fn bb sourcebody s0` by
    (`s0.vs_inst_idx = LENGTH (FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions)` by simp[] >>
     drule_all inv_ev_reachable_source_initialized_static >> simp[]) >>
  suspend "normalize"
QED

Resume inv_observation_normalized_setup_at[normalize]:
  drule_all dft_fn_rel_lookup_order >> strip_tac >>
  `EVERY (from_block bb.bb_instructions) scheduled /\
   EVERY (from_block bb.bb_instructions) targetpost` by
    (qpat_x_assum `dft_block_rel _ _` mp_tac >>
     simp[dft_block_rel_def] >> strip_tac >> gvs[] >>
     metis_tac[APPEND_ASSOC, APPEND]) >>
  drule_all inv_ftrace_original_representatives >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C originals s0 t` >>
  qpat_assum `EVERY (from_block _) targetpost`
    (mp_tac o MATCH_MP inv_from_block_representatives) >> strip_tac >>
  rename1 `MAP (\i. i.inst_id) later = MAP (\i. i.inst_id) targetpost` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, wf_fn_block_inst_ids_distinct] >>
  `PERM (originals ++ inst::later) (srcpre ++ inst::srcpost)` by
    (irule inv_original_ids_perm >> conj_tac
     >- (qexists_tac `bb.bb_instructions` >>
         fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     qpat_x_assum `dft_block_rel _ _` mp_tac >>
     simp[dft_block_rel_def] >> strip_tac >> gvs[] >>
     asm_rewrite_tac[MAP_APPEND, MAP] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  `ALL_DISTINCT (srcpre ++ inst::srcpost)` by
    metis_tac[dft_remaining_inv_def] >>
  `MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (originals ++ inst::later)` by
    (asm_rewrite_tac[MAP_APPEND, MAP] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  `s0.vs_current_bb = t.vs_current_bb` by metis_tac[lookup_block_label] >>
  `t.vs_inst_idx = LENGTH pseudos + LENGTH originals` by
    (drule inv_ev_ftrace_idx >> simp[]) >>
  qexistsl [`fn`, `s0`, `startinst`, `bb`, `bb'`, `pseudos`,
            `srcpre`, `srcpost`, `originals`, `later`] >> gvs[] >>
  metis_tac[APPEND_ASSOC, APPEND]
QED

Finalise inv_observation_normalized_setup_at

Theorem inv_observation_normalized_setup:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn s0 startinst bb bb' pseudos srcpre srcpost consumed later.
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc initial C p d fn startinst s0 /\
    lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
    s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
    MEM bb fn.fn_blocks /\
    bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
    EVERY inst_shape_ok bb.bb_instructions /\
    EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
    EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
    MAP (\i. i.inst_id) bb'.bb_instructions =
      MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
    ALL_DISTINCT (srcpre ++ inst::srcpost) /\
    PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
    dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
    inv_ev_ftrace orc p d C consumed s0 t /\
    t.vs_inst_idx = LENGTH pseudos + LENGTH consumed
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_observation_normalized_setup_at))
QED
