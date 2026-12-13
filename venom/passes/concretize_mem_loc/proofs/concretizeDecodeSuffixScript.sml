Theory concretizeDecodeSuffix
Ancestors
  concretizePtrLifetime concretizePtrChronologicalHistory
  frameJointRevert contextCodegenRel ptrDiscipline decodeAbortDefs
  venomExecSemantics venomInst venomState venomInstProofs1 venomInstProofs3
  venomMemProofs oracleExecProps opcodeClass codegenRel venomEffects
  finite_map pred_set list rich_list arithmetic

Theorem decode_suffix_pure_head:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (!t. step_inst_base inst s = OK t ==>
    pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  fs[get_instruction_def] >>
  drule rich_listTheory.DROP_EL_CONS >> strip_tac >>
  fs[Once pure_decode_run_def, ADD1] >> rpt strip_tac >>
  gvs[decode_fault_at_def, step_inst_base_opcode_eqs]
QED

Theorem decode_suffix_op[local]:
  pure_decode_opcode op \/ MEM op [ASSERT; MLOAD; ILOAD; SHA3] ==>
  ~is_terminator op /\ op <> INVOKE /\ op <> ALLOCA /\
  ~is_alloca_op op /\ op <> SETFMP /\ op <> DALLOCA /\
  op <> CALL /\ op <> STATICCALL /\ op <> DELEGATECALL /\
  op <> CREATE /\ op <> CREATE2 /\ op <> MSTORE /\ op <> MCOPY /\
  op <> ISTORE /\ op <> SSTORE /\ op <> TSTORE /\
  Eff_MEMORY NOTIN write_effects op /\
  !i s. i.inst_opcode = op ==> source_memory_write_ranges i s = []
Proof
  Cases_on `op` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def,
    is_alloca_op_def, write_effects_def, empty_effects_def, source_memory_write_ranges_def]
QED

Theorem ptr_decode_suffix_step[local]:
  ptr_chrono_step C a b /\
  ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  (pure_decode_run (DROP a.po_state.vs_inst_idx bb.bb_instructions) a.po_state \/
   (MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?t. step_inst_base a.po_inst a.po_state = OK t /\
        pure_decode_run (DROP (SUC a.po_state.vs_inst_idx) bb.bb_instructions)
          (t with vs_inst_idx := SUC a.po_state.vs_inst_idx))) ==>
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state /\
  b.po_fn = a.po_fn /\ b.po_stack = a.po_stack /\
  b.po_state.vs_current_bb = a.po_state.vs_current_bb /\
  b.po_state.vs_inst_idx = SUC a.po_state.vs_inst_idx /\
  b.po_state.vs_memory = a.po_state.vs_memory /\
  b.po_state.vs_allocas = a.po_state.vs_allocas /\
  b.po_state.vs_fmp = a.po_state.vs_fmp /\
  b.po_state.vs_initial_fmp = a.po_state.vs_initial_fmp /\
  b.po_taint.t_mem = a.po_taint.t_mem /\ b.po_taint.t_stor = a.po_taint.t_stor /\
  b.po_taint.t_trans = a.po_taint.t_trans /\ b.po_taint.t_imm = a.po_taint.t_imm
Proof
  simp[Once ptr_chrono_step_cases, ptr_observe_def] >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac (map_every assume_tac o CONJUNCTS)) >>
  gvs[] >>
  imp_res_tac forwarding_active_lookup >>
  imp_res_tac decode_suffix_pure_head >>
  imp_res_tac (SIMP_RULE (srw_ss()) [DISJ_IMP_THM, FORALL_AND_THM] decode_suffix_op) >>
  gvs[step_inst_non_invoke] >>
  imp_res_tac step_inst_base_intret_opcodes >>
  TRY (qpat_assum `step_inst_base _ _ = IntRet _ _` (K (gvs[is_terminator_def]))) >>
  drule step_inst_base_preserves_all >>
  simp[is_terminator_def, is_alloca_op_def] >> strip_tac >>
  drule step_inst_base_preserves_memory >>
  simp[is_terminator_def, is_alloca_op_def, write_effects_def, empty_effects_def] >>
  strip_tac >>
  `s'.vs_allocas = s.vs_allocas` by
    (irule step_inst_base_preserves_allocas >> simp[] >> qexists_tac `inst` >> simp[]) >>
  `source_memory_write_ranges inst s = []` by metis_tac[] >>
  simp[step_taint_def, adopt_reset_def, store_taint_def, imm_taint_def,
       mem_taint_def, step_writes_def, new_site_bytes_def, range_bytes_def] >>
  `written_taint tn inst s = {}` by
    (simp[written_taint_def] >> rpt CASE_TAC >> simp[]) >>
  fs[Once EXTENSION, FLOOKUP_DEF] >>
  gen_tac >> eq_tac >> strip_tac >> gvs[]
QED

Theorem ptr_decode_suffix_index[local]:
  ptr_chrono_history vs C h endpoint /\
  j <= k /\ k < LENGTH h /\ cut = EL j h /\ obs = EL k h /\
  ALL_DISTINCT (fn_labels cut.po_fn) /\
  lookup_block cut.po_state.vs_current_bb cut.po_fn.fn_blocks = SOME bb /\
  (pure_decode_run (DROP cut.po_state.vs_inst_idx bb.bb_instructions) cut.po_state \/
   (MEM cut.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?t. step_inst_base cut.po_inst cut.po_state = OK t /\
        pure_decode_run (DROP (SUC cut.po_state.vs_inst_idx) bb.bb_instructions)
          (t with vs_inst_idx := SUC cut.po_state.vs_inst_idx))) ==>
  (j = k \/ pure_decode_run (DROP obs.po_state.vs_inst_idx bb.bb_instructions) obs.po_state) /\
  obs.po_fn = cut.po_fn /\ obs.po_stack = cut.po_stack /\
  obs.po_state.vs_current_bb = cut.po_state.vs_current_bb /\
  obs.po_state.vs_inst_idx = cut.po_state.vs_inst_idx + (k - j) /\
  obs.po_state.vs_memory = cut.po_state.vs_memory /\
  obs.po_state.vs_allocas = cut.po_state.vs_allocas /\
  obs.po_state.vs_fmp = cut.po_state.vs_fmp /\
  obs.po_state.vs_initial_fmp = cut.po_state.vs_initial_fmp /\
  obs.po_taint.t_mem = cut.po_taint.t_mem /\
  obs.po_taint.t_stor = cut.po_taint.t_stor /\
  obs.po_taint.t_trans = cut.po_taint.t_trans /\
  obs.po_taint.t_imm = cut.po_taint.t_imm
Proof
  MAP_EVERY qid_spec_tac [`obs`,`k`] >> Induct >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS)
  >- gvs[] >>
  Cases_on `j = SUC k` >- gvs[] >>
  `j <= k /\ k < LENGTH h` by decide_tac >>
  first_x_assum (qspec_then `EL k h` mp_tac) >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ptr_chrono_history_adjacent >>
  disch_then (qspec_then `k` mp_tac) >> simp[] >> disch_tac >>
  mp_tac (Q.INST [`a` |-> `EL k h`, `b` |-> `EL (SUC k) h`] ptr_decode_suffix_step) >>
  (impl_tac >- (
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- metis_tac[] >>
     conj_tac >- metis_tac[] >>
     Cases_on `j = k`
     >- (qpat_x_assum `j = k` SUBST_ALL_TAC >>
         qpat_x_assum `cut = EL k h` SUBST_ALL_TAC >>
         first_assum ACCEPT_TAC) >>
     disj1_tac >> qpat_x_assum `j = k \/ _` mp_tac >> simp[Excl "MEM"])) >>
  strip_tac >>
  qpat_x_assum `obs = EL (SUC k) h` SUBST_ALL_TAC >>
  qpat_x_assum `cut = EL j h` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >> decide_tac
QED

Theorem ptr_chrono_decode_suffix_distinct:
  ptr_chrono_history vs C h endpoint /\
  j <= k /\ k < LENGTH h /\
  cut = EL j h /\ obs = EL k h /\
  ALL_DISTINCT (fn_labels cut.po_fn) /\
  lookup_block cut.po_state.vs_current_bb cut.po_fn.fn_blocks = SOME bb /\
  (pure_decode_run (DROP cut.po_state.vs_inst_idx bb.bb_instructions)
      cut.po_state \/
   (MEM cut.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?t. step_inst_base cut.po_inst cut.po_state = OK t /\
        pure_decode_run (DROP (SUC cut.po_state.vs_inst_idx) bb.bb_instructions)
          (t with vs_inst_idx := SUC cut.po_state.vs_inst_idx))) ==>
  obs.po_fn = cut.po_fn /\ obs.po_stack = cut.po_stack /\
  obs.po_state.vs_current_bb = cut.po_state.vs_current_bb /\
  obs.po_state.vs_inst_idx = cut.po_state.vs_inst_idx + (k - j) /\
  obs.po_state.vs_memory = cut.po_state.vs_memory /\
  obs.po_state.vs_allocas = cut.po_state.vs_allocas /\
  obs.po_state.vs_fmp = cut.po_state.vs_fmp /\
  obs.po_state.vs_initial_fmp = cut.po_state.vs_initial_fmp /\
  obs.po_taint.t_mem = cut.po_taint.t_mem /\
  obs.po_taint.t_stor = cut.po_taint.t_stor /\
  obs.po_taint.t_trans = cut.po_taint.t_trans /\
  obs.po_taint.t_imm = cut.po_taint.t_imm /\
  (pure_decode_opcode obs.po_inst.inst_opcode \/ obs.po_inst.inst_opcode = ASSERT \/
   (j = k /\ MEM obs.po_inst.inst_opcode [MLOAD; ILOAD; SHA3])) /\
  source_memory_write_ranges obs.po_inst obs.po_state = [] /\
  (!fuel t. step_inst fuel C obs.po_inst obs.po_state = OK t ==>
    t.vs_requests = obs.po_state.vs_requests) /\
  (!fuel t. step_inst fuel C obs.po_inst obs.po_state <> Halt t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_decode_suffix_index >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  `ptr_observation_reachable vs C obs` by
    (drule ptr_chrono_history_reachable >> simp[EVERY_EL] >> strip_tac >>
     qpat_x_assum `obs = EL k h` SUBST_ALL_TAC >> simp[]) >>
  `active_inst obs.po_fn obs.po_inst obs.po_state` by
    (qpat_x_assum `ptr_observation_reachable _ _ _` mp_tac >>
     simp[ptr_observation_reachable_def, Once frame_reachable_cases] >>
     metis_tac[]) >>
  `get_instruction bb obs.po_state.vs_inst_idx = SOME obs.po_inst` by
    (irule forwarding_active_lookup >> qexists_tac `cut.po_fn` >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  sg `pure_decode_opcode obs.po_inst.inst_opcode \/ obs.po_inst.inst_opcode = ASSERT \/
      (j = k /\ MEM obs.po_inst.inst_opcode [MLOAD; ILOAD; SHA3])`
  >- (Cases_on `j = k`
      >- (qpat_x_assum `j = k` SUBST_ALL_TAC >>
          `obs = cut` by metis_tac[] >> fs[Excl "MEM"] >>
          metis_tac[decode_suffix_pure_head]) >>
      `pure_decode_run (DROP obs.po_state.vs_inst_idx bb.bb_instructions) obs.po_state`
        by metis_tac[] >>
      drule_all decode_suffix_pure_head >> simp[]) >>
  conj_tac >- simp[] >>
  mp_tac (Q.INST [`op` |-> `obs.po_inst.inst_opcode`] decode_suffix_op) >>
  (impl_tac >- simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[step_inst_non_invoke] >>
  metis_tac[step_inst_base_no_halt, step_inst_base_oracle]
QED

Theorem pure_decode_run_of_take[local]:
  !xs n s. pure_decode_run (TAKE n xs) s ==> pure_decode_run xs s
Proof
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> Cases_on `n` >>
  simp[pure_decode_run_def] >> metis_tac[]
QED

Theorem ptr_chrono_decode_abort_successor_fields:
  ptr_chrono_step C a b /\ ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb a.po_state ==>
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state /\
  b.po_state.vs_fmp = a.po_state.vs_fmp /\
  b.po_state.vs_initial_fmp = a.po_state.vs_initial_fmp
Proof
  strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
     simp[Once ptr_chrono_step_cases, ptr_observe_def] >>
     strip_tac >> gvs[]) >>
  drule_all forwarding_active_lookup >> strip_tac >>
  drule_all decodeStopReachTheory.decode_abort_window >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_terminator a.po_inst.inst_opcode /\ a.po_inst.inst_opcode <> INVOKE` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
  simp[Once ptr_chrono_step_cases, ptr_observe_def] >>
  strip_tac >> gvs[step_inst_non_invoke] >>
  imp_res_tac opcodeClassTheory.step_inst_base_no_intret >> gvs[] >>
  drule step_inst_base_preserves_all >> simp[] >> strip_tac >>
  `s'.vs_fmp = s.vs_fmp` by
    (irule step_inst_base_preserves_fmp_ordinary >> qexists_tac `inst` >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def,
         is_alloca_op_def, is_ext_call_op_def, is_terminator_def]) >>
  `s'.vs_initial_fmp = s.vs_initial_fmp` by
    metis_tac[ctxLookupAgreeHelpersTheory.step_inst_base_initial_fmp] >>
  simp[] >> metis_tac[pure_decode_run_of_take]
QED

Theorem ptr_chrono_decode_abort_successor:
  ptr_chrono_step C a b /\ ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  decode_abort_prefix_at bb a.po_state ==>
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state
Proof
  strip_tac >>
  drule_all ptr_chrono_decode_abort_successor_fields >> simp[]
QED

Theorem ptr_chrono_pure_decode_successor:
  ptr_chrono_step C a b /\ ALL_DISTINCT (fn_labels a.po_fn) /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP a.po_state.vs_inst_idx bb.bb_instructions) a.po_state ==>
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP b.po_state.vs_inst_idx bb.bb_instructions) b.po_state
Proof
  strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
     simp[Once ptr_chrono_step_cases, ptr_observe_def] >> strip_tac >> gvs[]) >>
  drule_all forwarding_active_lookup >> strip_tac >>
  drule_all decode_suffix_pure_head >>
  disch_then (assume_tac o CONJUNCT1) >>
  `~MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  `decode_abort_prefix_at bb a.po_state` by
    gvs[decode_abort_prefix_at_def, get_instruction_def] >>
  drule_all ptr_chrono_decode_abort_successor >> simp[]
QED

Theorem ptr_chrono_decode_front:
  !vs C h a. ptr_chrono_history vs C h a ==>
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h) ==>
  ?bb. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    pure_decode_run (DROP a.po_state.vs_inst_idx bb.bb_instructions) a.po_state
Proof
  ho_match_mp_tac ptr_chrono_history_strongind >> simp[rich_listTheory.FRONT_APPEND] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `ptr_chrono_history vs C h a` >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (drule ptr_chrono_history_reachable >>
     simp[ptr_observation_reachable_def] >> strip_tac >>
     drule frameAllocationOwnershipTheory.frame_reachable_functions_member >> fs[EVERY_MEM]) >>
  Cases_on `decode_stop a.po_prov a.po_taint a.po_fn a.po_state`
  >- (qpat_x_assum `decode_stop _ _ _ _` mp_tac >>
      simp[ptrDisciplineTheory.decode_stop_def, in_decode_abort_prefix_def] >>
      strip_tac >> drule_all ptr_chrono_decode_abort_successor >> metis_tac[]) >>
  `h = FRONT h ++ [a]` by
    (drule ptr_chrono_history_end >> strip_tac >>
     metis_tac[APPEND_FRONT_LAST]) >>
  `EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h)` by
    (qpat_assum `h = FRONT h ++ [a]` (fn th =>
       qpat_x_assum `EXISTS _ h` (mp_tac o PURE_ONCE_REWRITE_RULE [th])) >>
     simp[EXISTS_APPEND]) >>
  qpat_x_assum `_ /\ _ ==> ?bb. _` (drule_all_then strip_assume_tac) >>
  drule_all ptr_chrono_pure_decode_successor >> metis_tac[]
QED
