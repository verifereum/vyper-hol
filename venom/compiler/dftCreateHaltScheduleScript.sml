Theory dftCreateHaltSchedule
Ancestors
  dftGasInvCreateCrossing dftGasInvInversion dftGasInvTraceOrder
  dftCreateHaltReference dftRunRel dftSsaPreserve dftScheduleOrder dftDefs
  dftStructural dftShape dftAvailability dftCorrectness dftWf venomExecProofs passSharedDefs venomEffects venomInst venomWf
  venomWfProps list sorting pred_set

Triviality halt_write_effects_subset:
  write_effects opc SUBSET all_effects
Proof
  Cases_on `opc` >> simp[write_effects_def, empty_effects_def, all_effects_def,
                          SUBSET_DEF, IN_DIFF, DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem create_halt_swap_after_create:
  MEM c.inst_opcode [CREATE; CREATE2] /\ dft_gas_swap_pair c i ==>
  write_effects i.inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [CREATE; CREATE2] /\ i.inst_opcode <> INVOKE
Proof
  strip_tac >>
  `read_effects c.inst_opcode = all_effects` by
    (fs[MEM] >> simp[read_effects_def]) >>
  `write_effects i.inst_opcode = empty_effects` by
    (qpat_x_assum `dft_gas_swap_pair c i` mp_tac >>
     simp[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT,
          empty_effects_def, EXTENSION] >>
     mp_tac (Q.INST [`opc` |-> `i.inst_opcode`] halt_write_effects_subset) >>
     simp[SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `write_effects i.inst_opcode = empty_effects` mp_tac >>
  Cases_on `i.inst_opcode` >>
  simp[write_effects_def, all_effects_def, empty_effects_def, EXTENSION] >> metis_tac[]
QED

Theorem create_halt_window_inversions:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = ps ++ (pre ++ c::after) /\ MEM obs after /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (pre ++ c::after) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) (ps ++ (consumed ++ obs::(mid ++ c::back))) /\
  PERM (consumed ++ obs::(mid ++ c::back)) (pre ++ c::after) /\
  ALL_DISTINCT (pre ++ c::after) /\
  inv_memory_observation obs.inst_opcode /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
  EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
              i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode)
        (obs::mid) /\
  (!i. MEM i (obs::mid) /\ ~MEM i pre ==>
       dft_gas_swap_pair c i /\ write_effects i.inst_opcode = empty_effects /\
       ~MEM i.inst_opcode [CREATE; CREATE2]) /\
  (!i. MEM i (obs::mid) /\ MEM i pre ==> dft_gas_swap_pair i obs)
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::(mid ++ c::back))` by metis_tac[ALL_DISTINCT_PERM] >>
  `!x. MEM x (pre ++ c::after) <=> MEM x (consumed ++ obs::(mid ++ c::back))` by
    metis_tac[PERM_MEM_EQ] >>
  `!i. MEM i (obs::mid) ==> MEM i bb.bb_instructions /\ ~is_pseudo i.inst_opcode` by
    (fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `MEM c bb.bb_instructions /\ MEM obs bb.bb_instructions /\
   ~is_pseudo c.inst_opcode /\ ~is_pseudo obs.inst_opcode` by fs[EVERY_MEM, MEM_APPEND] >>
  `!i. MEM i (obs::mid) /\ ~MEM i pre ==> MEM i after` by
    (fs[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[]) >>
  `!i. MEM i pre ==> i <> obs` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `!i. MEM i (obs::mid) ==>
       (if MEM i pre then dft_gas_swap_pair i obs else dft_gas_swap_pair c i) /\ inst_wf i` by
    (gen_tac >> strip_tac >>
     `MEM i bb.bb_instructions /\ ~is_pseudo i.inst_opcode` by metis_tac[] >>
     Cases_on `MEM i pre`
     >- (`id_before (MAP (\i. i.inst_id) bb.bb_instructions) i.inst_id obs.inst_id /\
          id_before (MAP (\i. i.inst_id) bb'.bb_instructions) obs.inst_id i.inst_id` by
           (`MEM i mid` by metis_tac[MEM] >>
            asm_rewrite_tac[MAP_APPEND, MAP] >>
            simp[dftSsaPreserveTheory.id_before_append,
                 dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
         drule_all (Q.INST [`x` |-> `i`, `y` |-> `obs`] inv_lookup_inversion_swap) >> simp[]) >>
     `MEM i after` by metis_tac[] >>
     `i = obs \/ MEM i mid` by fs[] >>
     `id_before (MAP (\i. i.inst_id) bb.bb_instructions) c.inst_id i.inst_id /\
      id_before (MAP (\i. i.inst_id) bb'.bb_instructions) i.inst_id c.inst_id` by
       (asm_rewrite_tac[MAP_APPEND, MAP] >>
        simp[dftSsaPreserveTheory.id_before_append,
             dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
     drule_all (Q.INST [`x` |-> `c`, `y` |-> `i`] inv_lookup_inversion_swap) >> simp[]) >>
  `!i. MEM i (obs::mid) /\ ~MEM i pre ==>
       dft_gas_swap_pair c i /\ write_effects i.inst_opcode = empty_effects /\
       ~MEM i.inst_opcode [CREATE; CREATE2] /\ i.inst_opcode <> INVOKE` by
    (rpt strip_tac >> metis_tac[create_halt_swap_after_create]) >>
  PURE_REWRITE_TAC[EVERY_MEM] >> conj_tac
  >- (qx_gen_tac `i` >> strip_tac >> Cases_on `MEM i pre`
      >- (`dft_gas_swap_pair i obs /\ inst_wf i` by
            (qpat_assum `!i. MEM i (obs::mid) ==> (if _ then _ else _) /\ _`
               (fn th => qpat_assum `MEM i (obs::mid)` (mp_tac o MATCH_MP th)) >>
             asm_rewrite_tac[COND_CLAUSES]) >>
          metis_tac[inv_crossed_memory_effect, inv_crossed_request_opcode, dft_gas_swap_pair_def]) >>
      `dft_gas_swap_pair c i /\ inst_wf i` by
        (qpat_assum `!i. MEM i (obs::mid) ==> (if _ then _ else _) /\ _`
           (fn th => qpat_assum `MEM i (obs::mid)` (mp_tac o MATCH_MP th)) >>
             asm_rewrite_tac[COND_CLAUSES]) >>
      drule_all create_halt_swap_after_create >>
      simp[empty_effects_def] >> metis_tac[dft_gas_swap_pair_def]) >>
  conj_tac >- metis_tac[] >>
  qx_gen_tac `i` >> strip_tac >>
  qpat_assum `!i. MEM i (obs::mid) ==> (if _ then _ else _) /\ _`
    (fn th => qpat_assum `MEM i (obs::mid)` (mp_tac o MATCH_MP th)) >>
  asm_rewrite_tac[COND_CLAUSES] >> metis_tac[]
QED

Triviality halt_empty_outputs:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  write_effects i.inst_opcode = empty_effects /\ i.inst_outputs = [] ==>
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE; NOP]
Proof
  strip_tac >> qpat_x_assum `inst_wf i` (mp_tac o REWRITE_RULE [inst_wf_def]) >>
  Cases_on `i.inst_opcode` >> fs[is_terminator_def] >>
  fs[write_effects_def, all_effects_def, empty_effects_def, EXTENSION] >>
  metis_tac[]
QED

Theorem create_halt_window_dirty:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  ALL_DISTINCT (pre ++ c::after) /\ bb.bb_instructions = ps ++ (pre ++ c::after) /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  EVERY (\i. inst_wf i /\ MEM i (pre ++ after) /\ ~is_pseudo i.inst_opcode) ws /\
  (!i. MEM i ws /\ ~MEM i pre ==> dft_gas_swap_pair c i) /\
  dirty = set (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. ~MEM i pre) ws))) ==>
  DISJOINT (set (inst_uses c)) dirty /\
  EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
              ~DISJOINT (set (inst_uses i)) dirty ==>
              set i.inst_outputs SUBSET dirty /\ write_effects i.inst_opcode = empty_effects /\
              ~MEM i.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op i.inst_opcode) ws /\
  (!i. MEM i ws ==>
     (~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\ DISJOINT (set i.inst_outputs) dirty <=>
      ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\ (MEM i pre \/ i.inst_opcode = NOP)))
Proof
  strip_tac >>
  `!v. v IN dirty <=> ?d. MEM d ws /\ ~MEM d pre /\ MEM v d.inst_outputs` by
    (simp[MEM_FLAT, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `!i. MEM i ws /\ MEM i pre ==>
       DISJOINT (set i.inst_outputs) dirty /\ DISJOINT (set (inst_uses i)) dirty` by
    (rpt strip_tac >>
     `!d. MEM d ws /\ ~MEM d pre ==>
          MEM i bb.bb_instructions /\ MEM d bb.bb_instructions /\
          ~is_pseudo i.inst_opcode /\ d <> i /\
          id_before (MAP (\i. i.inst_id) bb.bb_instructions) i.inst_id d.inst_id` by
       (rpt strip_tac >>
        `MEM d after /\ MEM i (pre ++ after) /\ ~is_pseudo i.inst_opcode` by
          (fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
        asm_rewrite_tac[MAP_APPEND, MAP] >>
        simp[dftSsaPreserveTheory.id_before_append,
             dftSsaPreserveTheory.id_before_cons, MEM_APPEND, MEM_MAP] >> metis_tac[]) >>
     PURE_REWRITE_TAC[IN_DISJOINT] >> rpt strip_tac >>
     `?d. MEM d ws /\ ~MEM d pre /\ MEM x d.inst_outputs` by metis_tac[] >>
     `DISJOINT (set (inst_defs d)) (set (inst_uses i)) /\
      DISJOINT (set (inst_defs d)) (set (inst_defs i))` by
       metis_tac[dft_reverse_dependency_disjoint, ssa_disjoint_defs, wf_ssa_def] >>
     fs[inst_defs_def, IN_DISJOINT] >> metis_tac[]) >>
  `!i. MEM i ws /\ ~MEM i pre ==> set i.inst_outputs SUBSET dirty` by
    (simp[SUBSET_DEF] >> metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[IN_DISJOINT] >> rpt strip_tac >>
      `?d. MEM d ws /\ ~MEM d pre /\ MEM x d.inst_outputs` by metis_tac[] >>
      `dft_gas_swap_pair c d` by metis_tac[] >>
      fs[dft_gas_swap_pair_def, inst_defs_def, IN_DISJOINT] >> metis_tac[]) >>
  conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      `~MEM i pre` by metis_tac[] >>
      `dft_gas_swap_pair c i` by metis_tac[] >>
      drule_all create_halt_swap_after_create >>
      fs[dft_gas_swap_pair_def] >> metis_tac[]) >>
  rpt strip_tac >> Cases_on `MEM i pre` >- metis_tac[] >>
  `set i.inst_outputs SUBSET dirty` by metis_tac[] >>
  `dft_gas_swap_pair c i` by metis_tac[] >>
  `write_effects i.inst_opcode = empty_effects /\ i.inst_opcode <> INVOKE` by
    metis_tac[create_halt_swap_after_create] >>
  `inst_wf i /\ ~is_terminator i.inst_opcode` by
    (fs[EVERY_MEM, dft_gas_swap_pair_def] >> metis_tac[]) >>
  `DISJOINT (set i.inst_outputs) dirty <=> i.inst_outputs = []` by
    (Cases_on `i.inst_outputs` >> fs[IN_DISJOINT, SUBSET_DEF] >> metis_tac[]) >>
  simp[] >> eq_tac >> strip_tac
  >- (drule_all halt_empty_outputs >> simp[] >> fs[]) >>
  fs[inst_wf_def]
QED

Theorem create_halt_schedule_swaps:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = ps ++ source /\
  MAP (\i. i.inst_id) bb'.bb_instructions = MAP (\i. i.inst_id) (ps ++ target) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) source ==>
  !i j. id_before source i j /\ id_before target j i ==>
        dft_gas_swap_pair i j /\ inst_wf i /\ inst_wf j
Proof
  rpt strip_tac >>
  `MEM i source /\ MEM j source` by metis_tac[id_before_mem] >>
  `MEM i bb.bb_instructions /\ MEM j bb.bb_instructions /\
   ~is_pseudo i.inst_opcode /\ ~is_pseudo j.inst_opcode` by
    fs[MEM_APPEND, EVERY_MEM] >>
  `id_before (MAP (\i. i.inst_id) source) i.inst_id j.inst_id /\
   id_before (MAP (\i. i.inst_id) target) j.inst_id i.inst_id` by
    metis_tac[dftSsaPreserveTheory.id_before_map] >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) i.inst_id j.inst_id /\
   id_before (MAP (\i. i.inst_id) bb'.bb_instructions) j.inst_id i.inst_id` by
    (asm_rewrite_tac[MAP_APPEND] >> metis_tac[id_before_append_right]) >>
  drule_all inv_lookup_inversion_swap >> simp[]
QED

Theorem create_halt_window_operands:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  dft_remaining_inv fn bb todo s /\ PERM (a ++ i::b) todo /\
  (!x y. MEM x todo /\ MEM y todo /\
         id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
         id_before (a ++ i::b) y x ==> dft_gas_swap_pair x y) ==>
  !v. MEM v (inst_uses i) ==>
      v IN FDOM s.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a
Proof
  rpt strip_tac >>
  `MEM i todo` by metis_tac[PERM_MEM_EQ, MEM_APPEND, MEM] >>
  `MEM i bb.bb_instructions /\ ~is_pseudo i.inst_opcode` by
    fs[dft_remaining_inv_def, EVERY_MEM] >>
  `i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands` by
    (qpat_x_assum `~is_pseudo i.inst_opcode` mp_tac >>
     simp[is_pseudo_def] >> fs[inst_uses_def, MEM_operand_vars_eq_Var] >> Cases_on `i.inst_opcode` >> fs[is_pseudo_def]) >>
  `def_available_at fn bb (SOME i) v` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  qpat_x_assum `def_available_at _ _ _ _` mp_tac >>
  simp[def_available_at_def] >> strip_tac >>
  rename1 `MEM v prod.inst_outputs` >>
  rename1 `MEM prod bdef.bb_instructions` >>
  Cases_on `bdef = bb`
  >- (fs[] >>
      Cases_on `MEM prod todo`
      >- (`id_before (MAP (\i. i.inst_id) bb.bb_instructions) prod.inst_id i.inst_id` by
            metis_tac[dft_local_producer_before] >>
          `prod <> i` by
            (qpat_x_assum `id_before (MAP _ _) _ _` mp_tac >>
             Cases_on `prod = i` >> simp[] >>
             metis_tac[wf_fn_block_inst_ids_distinct, id_before_asym]) >>
          Cases_on `MEM prod a`
          >- (simp[EXISTS_MEM] >> metis_tac[]) >>
          `MEM prod b` by metis_tac[PERM_MEM_EQ, MEM_APPEND, MEM] >>
          `id_before (a ++ i::b) i prod` by
            simp[dftSsaPreserveTheory.id_before_append, dftSsaPreserveTheory.id_before_cons] >>
          `dft_gas_swap_pair prod i` by metis_tac[] >>
          fs[dft_gas_swap_pair_def, IN_DISJOINT, inst_defs_def] >> metis_tac[]) >>
      fs[dft_remaining_inv_def] >> metis_tac[]) >>
  `bdef.bb_label <> bb.bb_label` by metis_tac[same_label_same_block] >>
  fs[dft_remaining_inv_def, strict_dom_vars_defined_def] >> metis_tac[]
QED

Theorem create_halt_flip_fields:
  is_flippable i.inst_opcode ==>
  set (inst_uses (flip_operands i)) = set (inst_uses i) /\
  read_effects i.inst_opcode = empty_effects /\
  read_effects (flip_operands i).inst_opcode = empty_effects /\
  write_effects i.inst_opcode = empty_effects /\
  write_effects (flip_operands i).inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE; INVOKE; NOP; CREATE; CREATE2] /\
  ~MEM (flip_operands i).inst_opcode [ASSERT; ASSERT_UNREACHABLE; INVOKE; NOP; CREATE; CREATE2] /\
  ~is_alloca_op i.inst_opcode /\ ~is_alloca_op (flip_operands i).inst_opcode
Proof
  `set (inst_uses (flip_operands i)) = set (inst_uses i)` by
    simp[EXTENSION, inst_uses_def, MEM_operand_vars_eq_Var, flip_operands_operand_mem] >>
  Cases_on `i.inst_opcode` >>
  simp[is_flippable_def, is_commutative_def, is_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[flip_operands_def, read_effects_def, write_effects_def, is_alloca_op_def] >>
  Cases_on `t` >> simp[flip_operands_def, read_effects_def, write_effects_def, is_alloca_op_def] >>
  Cases_on `t'` >>
  simp[flip_operands_def, is_comparator_def, flip_comparison_opcode_def,
       read_effects_def, write_effects_def, is_alloca_op_def]
QED


Theorem create_halt_window_actual:
  !xs ys.
    LIST_REL (\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) xs ys /\
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\
               Eff_MEMORY NOTIN write_effects i.inst_opcode) xs /\
    EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
               ~DISJOINT (set (inst_uses i)) dirty ==>
               set i.inst_outputs SUBSET dirty /\
               write_effects i.inst_opcode = empty_effects /\
               ~MEM i.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op i.inst_opcode) xs ==>
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\
               Eff_MEMORY NOTIN write_effects i.inst_opcode) ys /\
    EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
               ~DISJOINT (set (inst_uses i)) dirty ==>
               set i.inst_outputs SUBSET dirty /\
               write_effects i.inst_opcode = empty_effects /\
               ~MEM i.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op i.inst_opcode) ys /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ys) =
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) xs)
Proof
  REWRITE_TAC[MEM] >> Induct >> Cases_on `ys` >> simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!ys. LIST_REL _ _ ys /\ _ ==> _` (mp_tac o Q.SPEC `t`) >>
  impl_tac >- simp[] >>
  strip_tac >> gvs[]
  >- (conj_tac >- first_assum ACCEPT_TAC >> COND_CASES_TAC >> simp[]) >>
  drule create_halt_flip_fields >> strip_tac >>
  gvs[flip_operands_inst_outputs, flip_operands_inst_wf, flip_operands_is_pseudo,
      flip_operands_is_terminator, MEM, empty_effects_def] >> metis_tac[]
QED

Theorem create_halt_count_creates:
  PERM (consumed ++ (ws ++ c::back)) (pre ++ c::after) /\
  ALL_DISTINCT (pre ++ c::after) /\ MEM c.inst_opcode [CREATE; CREATE2] /\
  (!x z. id_before (pre ++ c::after) x z /\ id_before (consumed ++ (ws ++ c::back)) z x ==>
         dft_gas_swap_pair x z) ==>
  PERM (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) ws)
       (FILTER (\x. ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2]) pre)
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ (ws ++ c::back))` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT ws /\ ALL_DISTINCT pre /\
   ~MEM c ws /\ ~MEM c pre /\
   (!x. MEM x ws ==> ~MEM x consumed) /\
   (!x. MEM x pre ==> ~MEM x after) /\
   (!x. MEM x ws ==> ~MEM x back)` by
    (fs[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[]) >>
  `!x. MEM x (consumed ++ (ws ++ c::back)) <=> MEM x (pre ++ c::after)` by
    metis_tac[PERM_MEM_EQ] >>
  irule PERM_ALL_DISTINCT >> conj_tac
  >- (qx_gen_tac `x` >> PURE_REWRITE_TAC[MEM_FILTER] >> BETA_TAC >>
      Cases_on `MEM x.inst_opcode [CREATE; CREATE2]` >>
      PURE_ASM_REWRITE_TAC[AND_CLAUSES] >>
      eq_tac >> strip_tac
      >- (`MEM x pre` suffices_by metis_tac[] >>
          CCONTR_TAC >>
          `MEM x after` by metis_tac[MEM, MEM_APPEND] >>
          `id_before (pre ++ c::after) c x /\
           id_before (consumed ++ (ws ++ c::back)) x c` by
            simp[dftSsaPreserveTheory.id_before_append, dftSsaPreserveTheory.id_before_cons] >>
          metis_tac[create_halt_swap_after_create]) >>
      CCONTR_TAC >>
      `MEM x back` by metis_tac[MEM, MEM_APPEND] >>
      `id_before (pre ++ c::after) x c /\
       id_before (consumed ++ (ws ++ c::back)) c x` by
        simp[dftSsaPreserveTheory.id_before_append, dftSsaPreserveTheory.id_before_cons] >>
      metis_tac[create_halt_swap_after_create, dft_gas_swap_pair_sym]) >>
  simp[FILTER_ALL_DISTINCT]
QED
