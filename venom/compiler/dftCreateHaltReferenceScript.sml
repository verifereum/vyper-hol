Theory dftCreateHaltReference
Ancestors
  dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace dftGasOracleDefs
  dftGasSimBoundary dftGasSimLocalBoundary dftRunRel dftStructural dftScheduleOrder dftSsaPreserve instIdxIndep dftShape dftCorrectness
  venomExecSemantics venomInstProofs1 venomInst venomState
  list rich_list sorting arithmetic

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
