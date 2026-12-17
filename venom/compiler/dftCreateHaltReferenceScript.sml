Theory dftCreateHaltReference
Ancestors
  dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace dftGasOracleDefs
  dftGasSimBoundary dftGasSimLocalBoundary dftRunRel dftStructural dftScheduleOrder dftSsaPreserve instIdxIndep dftShape dftCorrectness
  venomExecSemantics venomInstProofs1 venomInst venomState
  list rich_list sorting arithmetic

Triviality halt_reference_step_index:
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ev_step orc p d fuel C i s = OK u ==>
  ev_step orc p d fuel C i (s with vs_inst_idx := n) =
    OK (u with vs_inst_idx := n)
Proof
  strip_tac >> Cases_on `i.inst_opcode = GAS`
  >- simp[ev_step_gas_index] >>
  gvs[ev_step_ordinary, step_inst_non_invoke, step_inst_inst_idx_indep, exec_result_map_def]
QED

Triviality halt_reference_filter_asserts:
  !xs s t n.
    EVERY (\i. i.inst_opcode <> INVOKE) xs /\
    inv_ev_ftrace orc p d C xs s t ==>
    inv_ev_ftrace orc p d C
      (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) xs)
      (s with vs_inst_idx := n)
      (t with vs_inst_idx :=
        n + LENGTH (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) xs))
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM h.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (`u = s` by
        (qpat_x_assum `ev_step orc p d fuel C h s = OK u` mp_tac >>
         gvs[MEM, ev_step_ordinary, step_inst_non_invoke] >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      gvs[] >>
      first_x_assum (qspecl_then [`s with vs_inst_idx := SUC s.vs_inst_idx`, `t`, `n`] mp_tac) >>
      simp[venom_state_fupdcanon]) >>
  fs[MEM] >> simp[Once inv_ev_ftrace_def] >>
  `ev_step orc p d fuel C h (s with vs_inst_idx := n) = OK (u with vs_inst_idx := n)` by
    metis_tac[halt_reference_step_index] >>
  goal_assum (drule_at Any) >>
  simp[venom_state_fupdcanon] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`, `SUC n`] mp_tac) >>
  simp[venom_state_fupdcanon, ADD_CLAUSES]
QED

Theorem create_halt_reference_trace:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ source /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (front ++ ws ++ back) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) source /\
  ALL_DISTINCT source /\ PERM (front ++ ws ++ back) source /\
  xs = FILTER selected source /\
  EVERY (\i. ~selected i) front /\
  EVERY (\i. i.inst_opcode <> INVOKE) xs /\
  inv_ev_ftrace orc p d C xs r u ==>
  ?rc. inv_ev_ftrace orc p d C
         (FILTER (\i. selected i /\ ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) ws)
         r rc
Proof
  strip_tac >>
  qabbrev_tac `ordered = FILTER selected (front ++ ws ++ back)` >>
  `PERM xs ordered /\ ALL_DISTINCT ordered` by
    (simp[Abbr `ordered`] >> conj_tac
     >- (irule PERM_FILTER >> simp[Once PERM_SYM]) >>
     irule FILTER_ALL_DISTINCT >> metis_tac[ALL_DISTINCT_PERM]) >>
  `inv_ev_ftrace orc p d C ordered r u` by
    (irule inv_ftrace_source_sort >> simp[] >> qexists_tac `xs` >> simp[] >>
     rpt gen_tac >> strip_tac >>
     `id_before (front ++ ws ++ back) x z /\ id_before source z x` by
       (rpt (qpat_x_assum `id_before _ _ _` mp_tac) >>
        simp[Abbr `ordered`] >> metis_tac[inv_id_before_filter_reflect]) >>
     `MEM x source /\ MEM z source /\
      ~is_pseudo x.inst_opcode /\ ~is_pseudo z.inst_opcode` by
       (fs[EVERY_MEM] >> metis_tac[id_before_mem]) >>
     `id_before (MAP (\i. i.inst_id) bb.bb_instructions) z.inst_id x.inst_id /\
      id_before (MAP (\i. i.inst_id) bb'.bb_instructions) x.inst_id z.inst_id` by
       (`id_before (MAP (\i. i.inst_id) source) z.inst_id x.inst_id /\
         id_before (MAP (\i. i.inst_id) (front ++ ws ++ back)) x.inst_id z.inst_id` by
          metis_tac[dftSsaPreserveTheory.id_before_map] >>
        asm_rewrite_tac[MAP_APPEND] >>
        metis_tac[id_before_append_right, MAP_APPEND]) >>
     `MEM x bb.bb_instructions /\ MEM z bb.bb_instructions` by simp[MEM_APPEND] >>
     drule_all inv_lookup_inversion_swap >> metis_tac[dft_gas_swap_pair_sym]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE) ordered` by
    (fs[EVERY_MEM] >> metis_tac[PERM_MEM_EQ]) >>
  mp_tac (Q.SPECL [`ordered`, `r`, `u`, `r.vs_inst_idx`] halt_reference_filter_asserts) >>
  impl_tac >- simp[] >>
  `FILTER selected front = []` by (fs[EVERY_MEM] >> simp[FILTER_EQ_NIL, EVERY_MEM]) >>
  simp[Abbr `ordered`, FILTER_APPEND_DISTRIB] >>
  simp[FILTER_FILTER, CONJ_COMM, inv_ev_ftrace_append] >>
  metis_tac[]
QED

Theorem create_halt_select_crossed_create:
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  n < LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
               (FILTER (\i. ~MEM i consumed) srcpre)) ==>
  ?wpre c wpost.
    later = wpre ++ c::wpost /\ MEM c srcpre /\
    MEM c.inst_opcode [CREATE; CREATE2] /\
    LENGTH (FILTER (\i. MEM i srcpre /\ MEM i.inst_opcode [CREATE; CREATE2]) wpre) = n
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `!i. MEM i srcpre ==> (MEM i later <=> ~MEM i consumed)` by
    (gen_tac >> strip_tac >>
     qpat_assum `PERM (consumed ++ obs::later) _`
       (mp_tac o Q.SPEC `i` o MATCH_MP PERM_MEM_EQ) >>
     simp[MEM_APPEND] >>
     fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `PERM (FILTER (\i. MEM i srcpre /\ MEM i.inst_opcode [CREATE; CREATE2]) later)
        (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
          (FILTER (\i. ~MEM i consumed) srcpre))` by
    (irule PERM_ALL_DISTINCT >> conj_tac
     >- (simp[MEM_FILTER] >> gen_tac >> Cases_on `MEM x srcpre` >> simp[] >> metis_tac[]) >>
     fs[ALL_DISTINCT_APPEND] >> simp[FILTER_ALL_DISTINCT]) >>
  `n < LENGTH (FILTER (\i. MEM i srcpre /\ MEM i.inst_opcode [CREATE; CREATE2]) later)` by
    metis_tac[PERM_LENGTH] >>
  qmatch_asmsub_abbrev_tac `n < LENGTH cs` >>
  `DROP n cs = EL n cs::DROP (SUC n) cs` by simp[DROP_CONS_EL] >>
  `cs = TAKE n cs ++ EL n cs::DROP (SUC n) cs` by
    (qpat_assum `DROP n cs = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >> simp[]) >>
  `FILTER (\i. MEM i srcpre /\ MEM i.inst_opcode [CREATE; CREATE2]) later =
    TAKE n cs ++ EL n cs::DROP (SUC n) cs` by
    (qpat_assum `Abbrev (cs = _)` (fn th => PURE_ONCE_REWRITE_TAC
       [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> first_assum ACCEPT_TAC) >>
  pop_assum (mp_tac o ONCE_REWRITE_RULE [FILTER_EQ_APPEND]) >>
  strip_tac >>
  rename1 `later = l10 ++ l20` >>
  qpat_x_assum `FILTER _ l20 = EL n cs::DROP (SUC n) cs`
    (mp_tac o ONCE_REWRITE_RULE [FILTER_EQ_CONS]) >>
  strip_tac >>
  rename1 `l20 = skipped ++ [EL n cs] ++ tail` >>
  qexistsl_tac [`l10 ++ skipped`, `EL n cs`, `tail`] >>
  qpat_x_assum `cs = TAKE n cs ++ _` kall_tac >>
  qpat_x_assum `DROP n cs = _` kall_tac >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND, FILTER_APPEND_DISTRIB] >>
  fs[LENGTH_TAKE]
QED

Theorem create_halt_reference_instruction_pairs:
  !actual original.
    ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
    EVERY (from_block bi) actual /\
    EVERY (\i. MEM i bi) original /\
    MAP (\i. i.inst_id) actual = MAP (\i. i.inst_id) original ==>
    LIST_REL (\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode))
             original actual
Proof
  Induct >> Cases_on `original` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >> simp[] >>
  qpat_x_assum `from_block bi h'` (mp_tac o REWRITE_RULE [from_block_def]) >>
  strip_tac >> fs[flip_operands_inst_id] >>
  metis_tac[all_distinct_map_mem_inj]
QED

Theorem create_halt_reference_replay:
  !original actual s t.
    LIST_REL
      (\i a. (a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) /\
              (keep i <=> keep_actual a)) original actual /\
    inv_ev_ftrace orc p d C (FILTER keep original) s t ==>
    inv_ev_ftrace orc p d C (FILTER keep_actual actual) s t
Proof
  Induct >> Cases_on `actual` >> simp[] >> rpt strip_tac >>
  COND_CASES_TAC >> gvs[inv_ev_ftrace_flip] >>
  gvs[Once inv_ev_ftrace_def] >> simp[Once inv_ev_ftrace_def] >>
  metis_tac[]
QED

Theorem create_halt_reference_target_split:
  MAP (\i. i.inst_id) actual = MAP (\i. i.inst_id) (pre ++ obs::(wpre ++ c::post)) ==>
  ?front aobs middle ac back.
    actual = front ++ aobs::(middle ++ ac::back) /\
    LENGTH front = LENGTH pre /\ aobs.inst_id = obs.inst_id /\
    MAP (\i. i.inst_id) middle = MAP (\i. i.inst_id) wpre /\
    ac.inst_id = c.inst_id
Proof
  PURE_REWRITE_TAC[MAP_APPEND, MAP] >>
  ONCE_REWRITE_TAC[MAP_EQ_APPEND] >> strip_tac >>
  pop_assum (mp_tac o ONCE_REWRITE_RULE [MAP_EQ_CONS] o SYM) >> strip_tac >>
  pop_assum (mp_tac o ONCE_REWRITE_RULE [MAP_EQ_APPEND] o SYM) >> strip_tac >>
  pop_assum (mp_tac o ONCE_REWRITE_RULE [MAP_EQ_CONS] o SYM) >> strip_tac >>
  `LENGTH l10 = LENGTH pre` by
    (qpat_assum `MAP _ pre = MAP _ l10`
      (mp_tac o AP_TERM ``LENGTH : num list -> num``) >> simp[]) >>
  fs[] >> metis_tac[]
QED
