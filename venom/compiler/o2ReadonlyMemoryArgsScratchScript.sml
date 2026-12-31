Theory o2ReadonlyMemoryArgsScratch
Ancestors
  readonlyMemoryArgsSound readonlyMemoryArgsDefs indexedLists rich_list
  pred_set list While finite_map pair

Theorem rma_handle_invoke_table_antitone[local]:
  (!nm j. callee_arg_readonly st nm j ==> callee_arg_readonly st' nm j) ==>
  rma_handle_invoke functions st' root inst SUBSET
  rma_handle_invoke functions st root inst
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[rma_handle_invoke_def] >>
  Cases_on `icf_invoke_layout functions inst` >> simp[] >>
  rename1 `icf_invoke_layout functions inst = SOME layout` >>
  PairCases_on `layout` >>
  simp[SUBSET_DEF, IN_BIGUNION, MEM_MAPi, PULL_EXISTS,
       COND_RAND, COND_RATOR, COND_EXPAND] >>
  rpt strip_tac >>
  qexistsl_tac [`s`, `i`] >>
  gvs[] >> metis_tac[]
QED

Theorem rma_analyze_fn_table_monotone:
  !functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all rma_analyze_fn_readonly >> strip_tac >>
  simp[rma_analyze_fn_def, LIST_TO_SET_MAP, IN_BIGUNION_IMAGE] >>
  IF_CASES_TAC >> gvs[EL_GENLIST, GSYM IMP_DISJ_THM] >> rpt strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  qpat_x_assum `!bb inst. _` drule_all >>
  Cases_on `inst.inst_opcode = INVOKE` >> gvs[] >>
  fs[rma_is_readonly_callee_arg] >>
  drule rma_handle_invoke_table_antitone >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem rma_analyze_fn_length[local]:
  LENGTH (rma_analyze_fn functions st defs info f) =
  LENGTH info.fpi_invoke_params
Proof
  simp[rma_analyze_fn_def] >> IF_CASES_TAC >> fs[]
QED

Theorem rma_readonly_update[local]:
  rma_is_readonly (st |+ (name, bits)) nm k <=>
    if nm = name then k < LENGTH bits /\ EL k bits
    else rma_is_readonly st nm k
Proof
  rw[rma_is_readonly_iff, FLOOKUP_UPDATE]
QED

Theorem rma_init_lookup[local]:
  !fns tab nm info.
    (MEM nm (MAP (\f. f.fn_name) fns) \/
     FLOOKUP tab nm = SOME (GENLIST (\i. T) (LENGTH info.fpi_invoke_params))) /\
    FLOOKUP infos nm = SOME info ==>
    FLOOKUP (FOLDL (\fm f. case FLOOKUP infos f.fn_name of
          SOME i => fm |+ (f.fn_name, GENLIST (\i. T) (LENGTH i.fpi_invoke_params))
        | NONE => fm) tab fns) nm =
      SOME (GENLIST (\i. T) (LENGTH info.fpi_invoke_params))
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `h.fn_name = nm` >>
  Cases_on `FLOOKUP infos h.fn_name` >> gvs[] >>
  strip_tac >> gvs[] >> first_x_assum irule >> simp[FLOOKUP_UPDATE]
QED

Theorem rma_marks_finite[local]:
  FINITE {p | rma_is_readonly st (FST p) (SND p)}
Proof
  irule SUBSET_FINITE_I >>
  qexists_tac `BIGUNION
    (IMAGE (\nm. {nm} CROSS set (rma_get_readonly_idxs st nm)) (FDOM st))` >>
  simp[IN_IMAGE, PULL_EXISTS, FINITE_CROSS, SUBSET_DEF, IN_BIGUNION_IMAGE] >>
  rpt strip_tac >>
  fs[rma_is_readonly_iff, FLOOKUP_DEF, AllCaseEqs()] >>
  fs[GSYM rma_is_readonly_def, rma_is_readonly_iff, FLOOKUP_DEF]
QED

Theorem rma_update_marks[local]:
  FLOOKUP st name = SOME old /\ LENGTH bits = LENGTH old /\
  (!k. k < LENGTH bits /\ EL k bits ==> EL k old) ==>
  {p | rma_is_readonly (st |+ (name,bits)) (FST p) (SND p)} SUBSET
  {p | rma_is_readonly st (FST p) (SND p)} /\
  (bits <> old ==>
   {p | rma_is_readonly (st |+ (name,bits)) (FST p) (SND p)} PSUBSET
   {p | rma_is_readonly st (FST p) (SND p)})
Proof
  strip_tac >>
  `!nm k. rma_is_readonly (st |+ (name,bits)) nm k ==>
          rma_is_readonly st nm k` by
    (rw[rma_readonly_update] >> gvs[rma_is_readonly_iff]) >>
  simp[PSUBSET_DEF, SUBSET_DEF] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `_ = {p | rma_is_readonly st (FST p) (SND p)}`
    (mp_tac o SIMP_RULE (srw_ss()) [EXTENSION, pairTheory.FORALL_PROD]) >>
  simp[rma_readonly_update] >>
  qpat_x_assum `bits <> old` mp_tac >>
  simp[LIST_EQ_REWRITE] >> rpt strip_tac >>
  rename1 `EL k bits <> EL k old` >>
  qexistsl_tac [`name`, `k`] >> simp[rma_is_readonly_iff]
QED

Theorem rma_analyze_fn_monotone_el[local]:
  (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
  k < LENGTH info.fpi_invoke_params /\
  EL k (rma_analyze_fn functions st defs info f) ==>
  EL k (rma_analyze_fn functions st' defs info f)
Proof
  metis_tac[rma_analyze_fn_table_monotone, rma_analyze_fn_length]
QED

Theorem rma_update_upper[local]:
  ALL_DISTINCT (MAP (\g. g.fn_name) functions) /\ MEM f functions /\
  FLOOKUP infos f.fn_name = SOME info /\ FLOOKUP defs_by_fn f.fn_name = SOME defs /\
  (!nm k. rma_is_readonly st' nm k ==> rma_is_readonly st nm k) /\
  st' = st |+ (f.fn_name, rma_analyze_fn functions st defs info f) /\
  (!g gi gd. MEM g functions /\ FLOOKUP infos g.fn_name = SOME gi /\
       FLOOKUP defs_by_fn g.fn_name = SOME gd ==>
       ?old. FLOOKUP st g.fn_name = SOME old /\ LENGTH old = LENGTH gi.fpi_invoke_params /\
         !k. k < LENGTH old /\ EL k (rma_analyze_fn functions st gd gi g) ==> EL k old) ==>
  !g gi gd. MEM g functions /\ FLOOKUP infos g.fn_name = SOME gi /\
       FLOOKUP defs_by_fn g.fn_name = SOME gd ==>
       ?old. FLOOKUP st' g.fn_name = SOME old /\ LENGTH old = LENGTH gi.fpi_invoke_params /\
         !k. k < LENGTH old /\ EL k (rma_analyze_fn functions st' gd gi g) ==> EL k old
Proof
  rpt strip_tac >>
  qpat_x_assum `!g gi gd. _` drule_all >> strip_tac >>
  Cases_on `g.fn_name = f.fn_name`
  >- (`g = f` by metis_tac[MEM_EL, EL_MAP, ALL_DISTINCT_EL_IMP, LENGTH_MAP] >>
      gvs[FLOOKUP_UPDATE, rma_analyze_fn_length] >>
      rpt strip_tac >> irule rma_analyze_fn_monotone_el >> simp[] >>
      qexists_tac `st |+ (f.fn_name,rma_analyze_fn functions st defs gi f)` >> simp[]) >>
  gvs[FLOOKUP_UPDATE] >> rpt strip_tac >>
  metis_tac[rma_analyze_fn_monotone_el]
QED

Theorem rma_fixpoint_round[local]:
  !upper marks st functions infos defs_by_fn.
  ALL_DISTINCT (MAP (\g. g.fn_name) functions) /\
  upper = (\st. !g gi gd. MEM g functions /\ FLOOKUP infos g.fn_name = SOME gi /\
       FLOOKUP defs_by_fn g.fn_name = SOME gd ==>
       ?old. FLOOKUP st g.fn_name = SOME old /\ LENGTH old = LENGTH gi.fpi_invoke_params /\
         !k. k < LENGTH old /\ EL k (rma_analyze_fn functions st gd gi g) ==> EL k old) /\
  marks = (\st. {p | rma_is_readonly st (FST p) (SND p)}) /\ upper st ==>
  upper (SND (rma_fixpoint_step functions infos defs_by_fn st)) /\
  (FST (rma_fixpoint_step functions infos defs_by_fn st) ==>
   CARD (marks (SND (rma_fixpoint_step functions infos defs_by_fn st))) <
   CARD (marks st))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `upper = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `marks = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  simp[rma_fixpoint_step_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL step (F, st) functions` >>
  qabbrev_tac `P = \(changed, table). upper table /\ marks table SUBSET marks st /\
              (changed ==> marks table PSUBSET marks st)` >>
  `!f a. MEM f functions /\ P a ==> P (step a f)` by
    (gen_tac >> Cases >> rename1 `P (changed, table)` >>
     simp[Abbr `P`, Abbr `step`] >> strip_tac >>
     Cases_on `FLOOKUP infos f.fn_name` >>
     Cases_on `FLOOKUP defs_by_fn f.fn_name` >> gvs[] >>
     rename1 `FLOOKUP infos f.fn_name = SOME info` >>
     rename1 `FLOOKUP defs_by_fn f.fn_name = SOME defs` >>
     `?old. FLOOKUP table f.fn_name = SOME old /\
        LENGTH old = LENGTH info.fpi_invoke_params /\
        !k. k < LENGTH old /\ EL k (rma_analyze_fn functions table defs info f) ==>
            EL k old` by (fs[Abbr `upper`] >> metis_tac[]) >>
     simp[] >> IF_CASES_TAC >> simp[] >>
     qabbrev_tac `new = rma_analyze_fn functions table defs info f` >>
     `marks (table |+ (f.fn_name,new)) PSUBSET marks table` by
       (simp[Abbr `marks`] >> drule rma_update_marks >>
        simp[Abbr `new`, rma_analyze_fn_length]) >>
     conj_tac
     >- (simp[Abbr `upper`] >> rpt strip_tac >> irule rma_update_upper >> simp[] >>
         qexistsl_tac [`defs`, `defs_by_fn`, `f`, `info`, `infos`, `table`] >>
         fs[Abbr `new`, Abbr `marks`, PSUBSET_DEF, SUBSET_DEF,
            pairTheory.FORALL_PROD]) >>
     metis_tac[PSUBSET_DEF, PSUBSET_SUBSET_TRANS, SUBSET_TRANS]) >>
  `P (F, st)` by simp[Abbr `P`] >>
  qspecl_then [`P`, `step`, `step`, `functions`, `(F,st)`]
    mp_tac FOLDL_CONG_invariant >>
  simp[] >> Cases_on `FOLDL step (F,st) functions` >> simp[Abbr `P`] >>
  fs[Abbr `marks`] >> metis_tac[CARD_PSUBSET, rma_marks_finite]
QED

Theorem rma_owhile_by_measure[local]:
  ok initial /\
  (!st. ok st ==> ok (SND (step st)) /\
    (FST (step st) ==> remaining (SND (step st)) < (remaining st:num))) ==>
  ?st. OWHILE (\(changed, _). changed) (\(_, state). step state)
    (T, initial) = SOME (F, st)
Proof
  strip_tac >>
  qsuff_tac `!n x. remaining x = n /\ ok x ==>
    ?st. OWHILE (\(changed, _). changed) (\(_, state). step state)
      (T, x) = SOME (F, st)` >- metis_tac[] >>
  ho_match_mp_tac arithmeticTheory.COMPLETE_INDUCTION >>
  rpt strip_tac >> simp[Once OWHILE_THM] >>
  qpat_x_assum `!x. ok x ==> _` drule >>
  Cases_on `step x` >> simp[] >>
  rename1 `step x = (changed,next)` >>
  Cases_on `changed` >> simp[]
  >- simp[Once OWHILE_THM] >>
  strip_tac >> first_x_assum irule >> metis_tac[]
QED
Theorem rma_owhile_terminates:
  !functions infos defs_by_fn.
    ALL_DISTINCT (MAP (\f. f.fn_name) functions) ==>
    ?st. OWHILE (\(changed, _). changed)
      (\(_, state). rma_fixpoint_step functions infos defs_by_fn state)
      (T, rma_init_state functions infos) = SOME (F, st)
Proof
  rpt strip_tac >>
  irule rma_owhile_by_measure >>
  qabbrev_tac `upper = \st. !g gi gd.
    MEM g functions /\ FLOOKUP infos g.fn_name = SOME gi /\
    FLOOKUP defs_by_fn g.fn_name = SOME gd ==>
    ?old. FLOOKUP st g.fn_name = SOME old /\ LENGTH old = LENGTH gi.fpi_invoke_params /\
      !k. k < LENGTH old /\ EL k (rma_analyze_fn functions st gd gi g) ==> EL k old` >>
  qexistsl_tac [`upper`, `\st. CARD {p | rma_is_readonly st (FST p) (SND p)}`] >>
  conj_tac
  >- (simp[Abbr `upper`] >> rpt strip_tac >>
      qexists_tac `GENLIST (\i. T) (LENGTH gi.fpi_invoke_params)` >>
      simp[rma_init_state_def] >> irule rma_init_lookup >>
      simp[MEM_MAP] >> metis_tac[]) >>
  gen_tac >> strip_tac >>
  qspecl_then [`upper`, `\st. {p | rma_is_readonly st (FST p) (SND p)}`,
    `st`, `functions`, `infos`, `defs_by_fn`] mp_tac rma_fixpoint_round >>
  simp[Abbr `upper`]
QED
