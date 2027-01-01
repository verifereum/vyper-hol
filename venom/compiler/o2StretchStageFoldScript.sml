(*
 * Scratch fold of the O2 gas stretch stage (positions 38 to 56) over
 * placeholder leaves.  Every Theorem whose proof is `cheat` below is a
 * placeholder for an open leaf, not a result; the hand-off at 38 and
 * the RemoveUnused instance at 45 are the proved theorems.
 *)
Theory o2StretchStageFold
Ancestors
  o2FmpHandoffProof midRu45Close o2MiddleStretch o2MiddleStretchDefs
  o2FmpLoweringHandoffDefs o1LowerDloadStackFunctions ctxLookupAgree
  ctxLookupAgreeHelpers o1FnScheduleDecomp o1ScheduleDecompHelpers
  o2StretchStageProducers o1ComposeSupport stackPlanGen
  o1PassContract o2PassContract o1MakeSsaParams o1PassLift fcgDefs dftRunRel
  venomFnScheduleRunner venomPassSchedule venomWf venomInst list
  o2FnRowCheck o2LateRow o2LateRowJoinScratch o2StretchLe44Trial paramLayout o2ScfgDjumpSccpRow gasEventPadding gasEventPaddingCompose gasOracleReplay gasEvents gasEventsFuel gasCount
  midAc49Error midAc49Complete midAc49Run midAc49Context midAc49EventPrefix assertCombinerCorrectness acMergeRuntimeDefs
  acRuntimeInvariantDefs venomWfProps venomExecProofs assertCombinerDefs acSupplyProofs acAbortRelProofs
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel loadElimPaddedSimHelpers stateEquiv stateEquivProps
  midRu45Padding o2GasEventsCausal removeUnusedGasProofs frameRawProjection
  o1LowerDloadShared o1LowerDloadRelocationKernel ptrDiscipline fmpPruneSim
  stateFrame venomState passSimulationDefs finite_map rich_list arithmetic
  fmpPruneShape fmpPruneDefs callLayoutDefs fmpStageOpBase fmpWfDefs
  o2FmpInvokeMatch contextActiveInstProps ptrSafeRun o2UnitShapeDefs
  venomPassDispatcher frameContinuationReplay mem2varBlockSimHelpers
  invokeCopyFwdCommonDefs pred_set ptrDisciplineCallCtx o2FmpHandoffDynProof
  fmpLowerDefs fmpStepBridge fmpStepLayout fmpCanonicalUserParam fmpRestoreEraseShape words
  o2DynSepComposeScratch[qualified,ignore_grammar]
  o2StretchStageBridge o2DynSepGuards assignElimDefs assignElimFunction assignElimStructure
  assignElimStep assignElimMap midRu45Scope stateEquivProofs execEquivProofs
  venomInstructionLookup venomExecSemantics venomFnInstsProofs unitShapeDefs passSharedDefs
  tailMergeStep relation contextCodegenRel venomInstProps assignElimReach
  dftGasInvCallerInput instIdxIndep branchOptCorrectness branchOptProofs
  branchOptCheckProofs branchOptBoundary branchOptDefs ssaBoundaryState ssaAvailablePred
  lowerDloadPtrStatic dfgAnalysisProps singleUseExpansionSupplySim blockPrefixEquiv
  affineFoldingCorrectness affineFoldingProofs affineFoldingBoundary affineFoldingDefs
  passSimulationProps passTransform phiElimCorrectness phiTransform phiOrigins phiSsa
  phiPrefixExecution phiOriginValues gasEventsBlockLockstep dftIndexedExec
  simplifyCfgAvailability o2RunStagesScratch algebraicOptDefs algebraicOptEntryScratch
  o2WalkStepWrappers o2WholeContextSimScratch mmBlockSimProofs o2PassLabelRefs
  makeSsaCurrentFnSameContext[qualified,ignore_grammar]
  o1ContractSimplifyCfg[qualified,ignore_grammar]
  o2ScfgDjumpSccpShape[qualified,ignore_grammar]
  o2ScfgDjumpStickyShape[qualified,ignore_grammar]
  o2ScfgGasEventsScratch[qualified,ignore_grammar]
  sccpCorrectnessProofs[qualified,ignore_grammar]

val pass_at = LIST_CONJ (map (fn n => EVAL ``EL ^(numSyntax.term_of_int n) o2_fn_passes``)
  [37, 44, 47, 48, 49, 54, 55]);

(* ===== Composition ===== *)

Triviality stretch_pad_readings:
  !es src. ?pre.
    LENGTH pre = LENGTH (FILTER (\e. ~del e) es) /\
    (!tgt. gas_event_pad del es src tgt <=>
           gas_prefix (LENGTH pre) tgt = pre)
Proof
  Induct >- simp[gas_event_pad_def] >>
  rpt gen_tac >> Cases_on `del h` >> simp[gas_event_pad_def]
  >- (first_x_assum (qspec_then `DROP 1 src` strip_assume_tac) >>
      qexists_tac `HD (gas_prefix 1 src)::pre` >>
      simp[] >> gen_tac >> Cases_on `src` >> Cases_on `tgt` >>
      simp[gas_prefix_suc,SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality stretch_pad_source_cong:
  !es src src' tgt.
    gas_prefix (LENGTH es) src = gas_prefix (LENGTH es) src' ==>
    (gas_event_pad del es src tgt <=> gas_event_pad del es src' tgt)
Proof
  Induct >> simp[gas_event_pad_def] >>
  rpt gen_tac >> Cases_on `src` >> Cases_on `src'` >>
  Cases_on `del h` >>
  simp[gas_prefix_suc,SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)] >>
  metis_tac[]
QED

Triviality stretch_pad_project:
  gas_event_pad del es src mid /\
  gas_event_pad (\e. del e \/ d e) es src tgt ==>
  gas_event_pad d (FILTER (\e. ~del e) es) mid tgt
Proof
  qid_spec_tac `tgt` >> qid_spec_tac `mid` >> qid_spec_tac `src` >>
  Induct_on `es` >> simp[gas_event_pad_def] >> rpt gen_tac >>
  Cases_on `del h` >> Cases_on `d h` >>
  simp[gas_event_pad_def] >> metis_tac[]
QED

Triviality stretch_pad_all_deleted:
  !es src tgt. EVERY del es ==> gas_event_pad del es src tgt
Proof
  Induct >> simp[gas_event_pad_def]
QED

Triviality stretch_prefix_compare:
  (!i j. i <= j ==> isPREFIX (E i) (E j)) /\ isPREFIX es (E f) ==>
  !k. isPREFIX (E k) es \/ isPREFIX es (E k)
Proof
  strip_tac >> gen_tac >>
  `isPREFIX (E k) (E (MAX f k)) /\ isPREFIX es (E (MAX f k))` by
    (conj_tac >- (first_x_assum irule >> simp[]) >>
     irule isPREFIX_TRANS >> qexists_tac `E f` >> simp[] >>
     first_x_assum irule >> simp[]) >>
  metis_tac[prefixes_is_prefix_total]
QED

Triviality stretch_pad_take:
  LENGTH es = LENGTH pre /\ gas_event_pad d es pre tgt ==>
  gas_event_pad d es (pre ++ tail) tgt
Proof
  strip_tac >>
  `gas_prefix (LENGTH es) (pre ++ tail) = gas_prefix (LENGTH es) pre` by
    simp[gas_prefix_def,TAKE_APPEND1] >>
  metis_tac[stretch_pad_source_cong]
QED

(* Extend a fixed event prefix one kept event at a time.  Causality preserves
   all events up to the new reading, and the remaining target tail decreases. *)
Triviality stretch_pad_extend:
  (!rs i j. i <= j ==> isPREFIX (E rs i) (E rs j)) /\
  (!rs1 rs2 k. gas_prefix k rs1 = gas_prefix k rs2 ==>
     !fuel. TAKE (SUC k) (E rs1 fuel) = TAKE (SUC k) (E rs2 fuel)) ==>
  !n pre es f tgt.
    LENGTH (DROP (LENGTH (FILTER (\e. ~d e) es)) tgt) = n /\
    LENGTH es = LENGTH pre /\ isPREFIX es (E pre f) /\
    gas_event_pad d es pre tgt ==>
    ?rs. isPREFIX pre rs /\ !fuel. gas_event_pad d (E rs fuel) rs tgt
Proof
  strip_tac >> completeInduct_on `n` >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `n = 0`
  >- (qexists_tac `pre` >> simp[] >> gen_tac >>
      `isPREFIX (E pre fuel) es \/ isPREFIX es (E pre fuel)` by
        (irule stretch_prefix_compare >> simp[] >> metis_tac[]) >>
      pop_assum strip_assume_tac >- metis_tac[gas_event_pad_prefix] >>
      fs[IS_PREFIX_APPEND] >>
      simp[gas_event_pad_append,gas_event_pad_empty_readings,DROP_LENGTH_TOO_LONG]) >>
  Cases_on `?fuel extra. E pre fuel = es ++ extra /\ ~EVERY d extra`
  >- (fs[NOT_EVERY_EXISTS_FIRST] >>
      qabbrev_tac `ds = TAKE i extra` >>
      qabbrev_tac `e = EL i extra` >>
      qabbrev_tac `es1 = es ++ ds ++ [e]` >>
      `LENGTH ds = i /\ EVERY d ds /\ ~d e` by
        simp[Abbr `ds`,Abbr `e`,LENGTH_TAKE_EQ,EVERY_EL,EL_TAKE] >>
      `isPREFIX es1 (E pre fuel)` by
        (simp[Abbr `es1`,Abbr `ds`,Abbr `e`] >>
         ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[] >>
         `TAKE (i+1) extra = TAKE i extra ++ [EL i extra]` by
           simp[TAKE_EL_SNOC,SNOC_APPEND] >>
         metis_tac[IS_PREFIX_EQ_TAKE']) >>
      qabbrev_tac `rest = DROP (LENGTH (FILTER (\e. ~d e) es)) tgt` >>
      `LENGTH rest = n` by simp[Abbr `rest`] >>
      `rest <> []` by (strip_tac >> fs[]) >>
      qabbrev_tac `pre1 = pre ++ REPLICATE i 0w ++ [HD rest]` >>
      `gas_prefix (LENGTH pre + i) pre = gas_prefix (LENGTH pre + i) pre1` by
        (simp[remove_unused_gas_prefix_eq,Abbr `pre1`,EL_APPEND_EQN] >>
         rpt strip_tac >> rename1 `j < i + LENGTH pre` >>
         `j - LENGTH pre < i \/ j < LENGTH pre` by decide_tac >>
         Cases_on `j < LENGTH pre` >> fs[EL_REPLICATE]) >>
      `isPREFIX es1 (E pre1 fuel)` by
        (first_x_assum (drule_then (qspec_then `fuel` assume_tac)) >>
         `LENGTH es1 = SUC (LENGTH pre + i)` by simp[Abbr `es1`] >>
         qpat_assum `isPREFIX es1 (E pre fuel)`
           (assume_tac o MATCH_MP IS_PREFIX_IMP_TAKE) >>
         simp[IS_PREFIX_EQ_TAKE'] >>
         qexists_tac `SUC (LENGTH pre + i)` >> metis_tac[]) >>
      `FILTER (\e. ~d e) ds = []` by fs[FILTER_EQ_NIL,EVERY_MEM] >>
      `LENGTH es1 = LENGTH pre1 /\
       LENGTH (FILTER (\e. ~d e) es1) = SUC (LENGTH (FILTER (\e. ~d e) es))` by
        simp[Abbr `es1`,Abbr `pre1`,FILTER_APPEND,FILTER_EQ_NIL,EVERY_MEM] >>
      `gas_event_pad d es1 pre1 tgt` by
        (simp[Abbr `es1`,Abbr `pre1`,gas_event_pad_append,
              stretch_pad_all_deleted,DROP_APPEND,gas_event_pad_def,
              FILTER_APPEND,DROP_LENGTH_TOO_LONG] >>
         conj_tac >- (ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
                      irule stretch_pad_take >> simp[]) >>
         qpat_assum `Abbrev (rest = _)` (SUBST1_TAC o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
         Cases_on `rest` >> fs[SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)]) >>
      `LENGTH (DROP (LENGTH (FILTER (\e. ~d e) es1)) tgt) < n` by
        (fs[Abbr `rest`,LENGTH_DROP] >> decide_tac) >>
      first_x_assum (drule_then (qspecl_then [`pre1`,`es1`,`fuel`,`tgt`] mp_tac)) >>
      simp[] >> strip_tac >> qexists_tac `rs` >> simp[] >>
      metis_tac[isPREFIX_TRANS,IS_PREFIX_APPEND3,Abbr `pre1`]) >>
  qexists_tac `pre` >> simp[] >> gen_tac >>
  `isPREFIX (E pre fuel) es \/ isPREFIX es (E pre fuel)` by
    (irule stretch_prefix_compare >> simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >- metis_tac[gas_event_pad_prefix] >>
  fs[IS_PREFIX_APPEND] >> metis_tac[gas_event_pad_append,stretch_pad_all_deleted]
QED

Triviality stretch_bounded_max:
  (!k:num. A k <= n) ==> ?f. !k. A k <= A f
Proof
  Induct_on `n` >> simp[] >> strip_tac >>
  Cases_on `?f. A f = SUC n`
  >- metis_tac[] >>
  first_x_assum irule >> gen_tac >>
  `A k <= SUC n /\ A k <> SUC n` by metis_tac[] >> decide_tac
QED

Triviality stretch_pad_bounded:
  (!i j. i <= j ==> isPREFIX (E i) (E j)) /\
  (!k. LENGTH (FILTER (\e. ~del e) (E k)) <= LENGTH (FILTER (\e. ~del e) (E f))) /\
  LENGTH pre = LENGTH (FILTER (\e. ~del e) (E f)) /\
  gas_event_pad del (E f) src pre ==>
  !tail k. gas_event_pad del (E k) src (pre ++ tail)
Proof
  strip_tac >> rpt gen_tac >>
  `gas_event_pad del (E f) src (pre ++ tail)` by
    (qspecl_then [`E f`,`src`] strip_assume_tac stretch_pad_readings >>
     `gas_prefix (LENGTH pre) pre = pre` by simp[gas_prefix_def,TAKE_APPEND1] >>
     `gas_prefix (LENGTH pre) (pre ++ tail) = pre` by simp[gas_prefix_def,TAKE_APPEND1] >>
     metis_tac[]) >>
  `isPREFIX (E k) (E f) \/ isPREFIX (E f) (E k)` by
    (irule stretch_prefix_compare >> simp[] >> qexists_tac `f` >> simp[])
  >- metis_tac[gas_event_pad_prefix] >>
  fs[IS_PREFIX_APPEND] >>
  `EVERY del l` by
    (qpat_x_assum `!k. LENGTH _ <= LENGTH _` (qspec_then `k` mp_tac) >>
     simp[FILTER_APPEND] >> strip_tac >>
     `LENGTH (FILTER (\e. ~del e) l) = 0` by decide_tac >>
     fs[FILTER_EQ_NIL,EVERY_MEM]) >>
  simp[gas_event_pad_append,stretch_pad_all_deleted]
QED

(* With bounded kept events, only the suffix needs causal extension.
   Otherwise a finite prefix exhausts the source readings and every middle
   event prefix is covered by a later source prefix. *)
Triviality stretch_divergent_readings:
  (!i j. i <= j ==> isPREFIX (E i) (E j)) /\
  (!rs i j. i <= j ==> isPREFIX (M rs i) (M rs j)) /\
  (!rs1 rs2 k. gas_prefix k rs1 = gas_prefix k rs2 ==>
     !fuel. TAKE (SUC k) (M rs1 fuel) = TAKE (SUC k) (M rs2 fuel)) /\
  (!fuel. gas_event_pad (\e. del e \/ d e) (E fuel) src tgt) /\
  (!rs. (!fuel. gas_event_pad del (E fuel) src rs) ==>
        !fuel. ?fuel'. isPREFIX (FILTER (\e. ~del e) (E fuel)) (M rs fuel')) ==>
  ?rs. (!fuel. gas_event_pad del (E fuel) src rs) /\
       (!fuel. gas_event_pad d (M rs fuel) rs tgt)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `?n. !k. LENGTH (FILTER (\e. ~del e) (E k)) <= n`
  >- (pop_assum strip_assume_tac >>
      `?f. !k. LENGTH (FILTER (\e. ~del e) (E k)) <= LENGTH (FILTER (\e. ~del e) (E f))` by
        (mp_tac (Q.INST [`A` |-> `\k. LENGTH (FILTER (\e. ~del e) (E k))`] stretch_bounded_max) >> simp[]) >>
      qspecl_then [`E f`,`src`] strip_assume_tac stretch_pad_readings >>
      `gas_event_pad del (E f) src pre` by simp[gas_prefix_def,TAKE_APPEND1] >>
      `!tail k. gas_event_pad del (E k) src (pre ++ tail)` by
        (irule stretch_pad_bounded >> simp[] >> qexists_tac `f` >> simp[]) >>
      `!k. gas_event_pad del (E k) src pre` by metis_tac[APPEND_NIL] >>
      `?f'. isPREFIX (FILTER (\e. ~del e) (E f)) (M pre f')` by metis_tac[] >>
      `gas_event_pad d (FILTER (\e. ~del e) (E f)) pre tgt` by metis_tac[stretch_pad_project] >>
      mp_tac (Q.INST [`E` |-> `M`] stretch_pad_extend) >>
      simp[] >> disch_then (qspecl_then [`pre`,
        `FILTER (\e. ~del e) (E f)`,`f'`,`tgt`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `rs` >> simp[] >>
      fs[IS_PREFIX_APPEND]) >>
  `?f. LENGTH src <= LENGTH (E f)` by
    (fs[] >> qpat_assum `!n. ?k. _` (qspec_then `LENGTH src` strip_assume_tac) >>
     qexists_tac `k` >>
     `LENGTH (FILTER (\e. ~del e) (E k)) <= LENGTH (E k)` by simp[LENGTH_FILTER_LEQ] >> decide_tac) >>
  qspecl_then [`E f`,`src`] strip_assume_tac stretch_pad_readings >>
  `gas_event_pad del (E f) src pre` by simp[gas_prefix_def,TAKE_APPEND1] >>
  `!k. gas_event_pad del (E k) src pre` by
    (gen_tac >> `isPREFIX (E k) (E f) \/ isPREFIX (E f) (E k)` by
       (irule stretch_prefix_compare >> simp[] >> qexists_tac `f` >> simp[]) >>
     pop_assum strip_assume_tac >- metis_tac[gas_event_pad_prefix] >>
     fs[IS_PREFIX_APPEND] >> simp[gas_event_pad_append,DROP_LENGTH_TOO_LONG,gas_event_pad_empty_readings]) >>
  qexists_tac `pre` >> simp[] >> gen_tac >>
  `?k. LENGTH (M pre fuel) <= LENGTH (FILTER (\e. ~del e) (E k))` by
    (fs[] >> qpat_assum `!n. ?k. _` (qspec_then `LENGTH (M pre fuel)` strip_assume_tac) >>
     qexists_tac `k` >> decide_tac) >>
  `?j. isPREFIX (FILTER (\e. ~del e) (E k)) (M pre j)` by metis_tac[] >>
  `isPREFIX (M pre fuel) (FILTER (\e. ~del e) (E k))` by
    (`isPREFIX (M pre fuel) (FILTER (\e. ~del e) (E k)) \/
       isPREFIX (FILTER (\e. ~del e) (E k)) (M pre fuel)` by
       (irule stretch_prefix_compare >> simp[] >> metis_tac[]) >>
     fs[] >>
     qpat_assum `isPREFIX (FILTER _ _) (M pre fuel)`
       (assume_tac o MATCH_MP IS_PREFIX_LENGTH) >>
     `LENGTH (FILTER (\e. ~del e) (E k)) = LENGTH (M pre fuel)` by decide_tac >>
     pop_assum (fn len =>
       qpat_assum `isPREFIX (FILTER _ _) (M pre fuel)` (fn pref =>
         assume_tac (MATCH_MP (iffLR (SPEC_ALL IS_PREFIX_LENGTH_ANTI)) (CONJ pref len)))) >>
     simp[]) >>
  `gas_event_pad d (FILTER (\e. ~del e) (E k)) pre tgt` by
    metis_tac[stretch_pad_project] >>
  irule gas_event_pad_prefix >>
  qexists_tac `FILTER (\e. ~del e) (E k)` >> simp[]
QED


Triviality stretch_normal_readings:
  gas_event_pad (\e. del e \/ d e) es src tgt /\
  DROP (LENGTH es) src = DROP (LENGTH (FILTER (\e. ~(del e \/ d e)) es)) tgt ==>
  ?rs. gas_event_pad del es src rs /\
       DROP (LENGTH (FILTER (\e. ~del e) es)) rs = DROP (LENGTH es) src /\
       gas_event_pad d (FILTER (\e. ~del e) es) rs tgt
Proof
  strip_tac >>
  qspecl_then [`es`,`src`] strip_assume_tac stretch_pad_readings >>
  qexists_tac `pre ++ DROP (LENGTH es) src` >>
  `gas_event_pad del es src (pre ++ DROP (LENGTH es) src)` by
    simp[gas_prefix_def,TAKE_APPEND1] >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- simp[DROP_APPEND] >>
  irule stretch_pad_project >> metis_tac[]
QED

Triviality stretch_middle_filling:
  (!i j. i <= j ==> isPREFIX (E i) (E j)) /\
  (!rs i j. i <= j ==> isPREFIX (M rs i) (M rs j)) /\
  (!rs1 rs2 k. gas_prefix k rs1 = gas_prefix k rs2 ==>
      !fuel. TAKE (SUC k) (M rs1 fuel) = TAKE (SUC k) (M rs2 fuel)) /\
  (!f k. A f ==> isPREFIX (E k) (E f) /\ (A k ==> E k = E f)) /\
  (!rs f k. B rs f ==> isPREFIX (M rs k) (M rs f) /\
                           (B rs k ==> M rs k = M rs f)) /\
  (!k. gas_event_pad (\e. del e \/ d e) (E k) src tgt) /\
  (!k. A k ==> DROP (LENGTH (E k)) src =
                DROP (LENGTH (FILTER (\e. ~(del e \/ d e)) (E k))) tgt) /\
  (!rs. (!k. gas_event_pad del (E k) src rs) /\
        (!k. A k ==> DROP (LENGTH (E k)) src =
                      DROP (LENGTH (FILTER (\e. ~del e) (E k))) rs) ==>
        (!k. A k ==> B rs k) /\
        (!k. B rs k ==> ?j. A j) /\
        (!k j. A k /\ B rs j ==> M rs j = FILTER (\e. ~del e) (E k)) /\
        (!k. ?j. isPREFIX (FILTER (\e. ~del e) (E k)) (M rs j))) ==>
  ?rs. (!k. gas_event_pad del (E k) src rs) /\
       (!k. A k ==> DROP (LENGTH (E k)) src =
                     DROP (LENGTH (FILTER (\e. ~del e) (E k))) rs) /\
       (!k. gas_event_pad d (M rs k) rs tgt) /\
       (!k. B rs k ==> DROP (LENGTH (M rs k)) rs =
                     DROP (LENGTH (FILTER (\e. ~d e) (M rs k))) tgt)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `?f. A f`
  >- (pop_assum strip_assume_tac >>
      `?rs. gas_event_pad del (E f) src rs /\
       DROP (LENGTH (FILTER (\e. ~del e) (E f))) rs = DROP (LENGTH (E f)) src /\
       gas_event_pad d (FILTER (\e. ~del e) (E f)) rs tgt` by
        (irule stretch_normal_readings >> simp[]) >>
      `!k. gas_event_pad del (E k) src rs` by
        (gen_tac >> irule gas_event_pad_prefix >> qexists_tac `E f` >> simp[]) >>
      `!k. A k ==> DROP (LENGTH (E k)) src =
                    DROP (LENGTH (FILTER (\e. ~del e) (E k))) rs` by metis_tac[] >>
      qpat_x_assum `!rs. _ ==> _` (qspec_then `rs` mp_tac) >>
      simp[] >> strip_tac >>
      `B rs f` by simp[] >>
      `M rs f = FILTER (\e. ~del e) (E f)` by metis_tac[] >>
      qexists_tac `rs` >> simp[] >> conj_tac
      >- (gen_tac >> irule gas_event_pad_prefix >>
          qexists_tac `M rs f` >> metis_tac[]) >>
      rpt strip_tac >>
      `M rs k = FILTER (\e. ~del e) (E f)` by metis_tac[] >>
      qpat_assum `M rs k = _` SUBST1_TAC >>
      ONCE_REWRITE_TAC[FILTER_FILTER] >>
      qpat_x_assum `!k. A k ==> DROP _ src = DROP _ tgt`
        (qspec_then `f` mp_tac) >>
      qpat_x_assum `DROP _ rs = DROP _ src` (mp_tac) >>
      simp_tac bool_ss [DE_MORGAN_THM,CONJ_COMM] >> rpt strip_tac >> gvs[]) >>
  `?rs. (!k. gas_event_pad del (E k) src rs) /\
        (!k. gas_event_pad d (M rs k) rs tgt)` by
    (irule stretch_divergent_readings >> simp[] >> metis_tac[]) >>
  qexists_tac `rs` >> simp[] >>
  qpat_x_assum `!rs. _ ==> _` (qspec_then `rs` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality stretch_events_monotone:
  i <= j ==> isPREFIX (gas_events_blocks i C fn s) (gas_events_blocks j C fn s)
Proof
  simp[IS_PREFIX_APPEND] >> metis_tac[cj 3 gas_events_fuel_extension]
QED

Triviality stretch_events_normal:
  (!err. run_blocks f C fn s <> Error err) ==>
  isPREFIX (gas_events_blocks k C fn s) (gas_events_blocks f C fn s) /\
  ((!err. run_blocks k C fn s <> Error err) ==>
    gas_events_blocks k C fn s = gas_events_blocks f C fn s)
Proof
  strip_tac >>
  `gas_events_blocks (MAX f k) C fn s = gas_events_blocks f C fn s` by
    (mp_tac (Q.SPECL [`f:num`,`C:venom_context`,`fn:ir_function`,`s:venom_state`,`MAX f k`]
        (cj 3 gas_events_fuel_extension)) >> simp[]) >>
  conj_tac >-
    (qpat_assum `gas_events_blocks (MAX f k) _ _ _ = _` (SUBST1_TAC o SYM) >>
     irule stretch_events_monotone >> simp[]) >>
  strip_tac >>
  mp_tac (Q.SPECL [`k:num`,`C:venom_context`,`fn:ir_function`,`s:venom_state`,`MAX f k`]
    (cj 3 gas_events_fuel_extension)) >> simp[]
QED


(* The root at the middle context, for the whole root. *)
Triviality stretch_middle_root:
  fmp_stretch_root D X X2 vs' fmp eom gs /\
  X2.ctx_entry = X1.ctx_entry /\ max_live_eom X2 = max_live_eom X1 ==>
  fmp_stretch_root D X X1 vs' fmp eom gs
Proof
  strip_tac >> gvs[fmp_stretch_root_def,fmp_variant_room_def]
QED

(* The entry at the middle form.  Of the root it reads the shape of X, which
   fmp_stretch_root and the cut root (o2FmpCutFormScratch) both hold. *)
Triviality stretch_middle_entry:
  o1_ctx_shape_at ShapeO2 X /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g2 ei s t /\
  g2.fn_fmp_signature = g1.fn_fmp_signature /\ wf_function g1 ==>
  ?u. (!rs. fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
         sm lo stk PG G tn p fl g g1 ei s (u with vs_gas_readings := rs)) /\
      (!rs. fn_entry_state g1 (u with vs_gas_readings := rs)) /\
      fn_entry_state g2 t /\
      u.vs_labels = vs'.vs_labels /\
      u.vs_params = t.vs_params /\ u.vs_return_pc_token = t.vs_return_pc_token /\
      mid_frame_eq (u with vs_gas_readings := t.vs_gas_readings) t
Proof
  strip_tac >>
  `?lbl. fn_entry_label g1 = SOME lbl` by
    (fs[wf_function_def,fn_has_entry_def,fn_entry_label_def,entry_block_def,NULL_EQ]) >>
  `EVERY wf_function X.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `s.vs_labels = vs'.vs_labels` by
    (qpat_assum `fmp_stretch_entry D X _ vs' fmp eom sm lo stk PG G tn p fl g g2 ei s t`
       (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [fmp_stretch_entry_def,LET_THM]) >>
     qpat_x_assum `!gs. ?stk_gs. _` (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
     `raw_reachable ((fmp_src_root vs' fmp gs) with vs_gas_readings := p ++ s.vs_gas_readings)
       X g ei s` by
       (irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
        qexistsl_tac [`G`,`PG`,`stk_gs`,`tn`] >> fs[]) >>
     drule raw_reachable_labels >> simp[fmp_src_root_def]) >>
  qexists_tac `t with vs_current_bb := lbl` >>
  fs[fmp_stretch_entry_def,fmp_sig_flag_def,fn_entry_state_def,ld_shared_agree_def,
     mid_frame_eq_def,execution_frame_def,fmp_prune_normalize_def] >>
  metis_tac[]
QED

Triviality stretch_result_normal:
  fmp_stretch_res D X vr eom sm fl stk g r r' ==>
  ((?ir u. r = IntRet ir u) \/ (?u. r = Halt u) <=>
   (?ir u. r' = IntRet ir u) \/ (?u. r' = Halt u))
Proof
  Cases_on `r` >> Cases_on `r'` >> simp[fmp_stretch_res_def]
QED

Triviality stretch_result_compose:
  fmp_stretch_res D X vr eom sm fl stk g r m /\ mid_res m t ==>
  fmp_stretch_res D X vr eom sm fl stk g r t
Proof
  Cases_on `r` >> Cases_on `m` >> Cases_on `t` >>
  simp[fmp_stretch_res_def,mid_res_def] >>
  rpt strip_tac >>
  fs[mid_frame_eq_def,execution_frame_def,fmp_prune_normalize_def,
     venom_state_component_equality] >>
  fs[dead_result_rel_def,ld_memory_agree_def,ld_shared_agree_def] >>
  metis_tac[]
QED

Triviality stretch_runs_compose:
  runs_rel (fmp_stretch_res D X vr eom sm fl stk g) A B /\
  runs_rel mid_res B C ==>
  runs_rel (fmp_stretch_res D X vr eom sm fl stk g) A C
Proof
  simp[runs_rel_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> metis_tac[stretch_result_compose]) >>
  rpt strip_tac >> metis_tac[stretch_result_compose]
QED


Triviality stretch_runs_normal:
  runs_rel (fmp_stretch_res D X vr eom sm fl stk g) A B ==>
  (!k. ((?ir u. A k = IntRet ir u) \/ (?u. A k = Halt u)) ==>
       ((?ir u. B k = IntRet ir u) \/ (?u. B k = Halt u))) /\
  (!k. ((?ir u. B k = IntRet ir u) \/ (?u. B k = Halt u)) ==>
       ?j. (?ir u. A j = IntRet ir u) \/ (?u. A j = Halt u))
Proof
  simp[runs_rel_def] >> strip_tac >> conj_tac >> gen_tac >> strip_tac
  >~ [`A k = IntRet _ _`]
  >- (qpat_x_assum `!fuel. terminates (A fuel) ==> _` (qspec_then `k` mp_tac) >>
      simp[terminates_def] >> metis_tac[stretch_result_normal])
  >~ [`A k = Halt _`]
  >- (qpat_x_assum `!fuel. terminates (A fuel) ==> _` (qspec_then `k` mp_tac) >>
      simp[terminates_def] >> metis_tac[stretch_result_normal]) >>
  qpat_x_assum `!fuel'. terminates (B fuel') ==> _` (qspec_then `k` mp_tac) >>
  simp[terminates_def] >> metis_tac[stretch_result_normal]
QED

(* Composition at a common intermediate filling. *)
Theorem fmp_stretch_mid_compose:
  fmp_stretch_fn_rel del X X1 vs' fmp eom g g1 /\
  mid_fn_rel Guard d X1 X2 g1 g2 /\
  X2.ctx_entry = X1.ctx_entry /\
  max_live_eom X2 = max_live_eom X1 /\
  g2.fn_fmp_signature = g1.fn_fmp_signature /\
  wf_function g1 /\
  (!gs sm lo stk PG G tn p fl ei s u D.
     u.vs_labels = vs'.vs_labels /\
     fmp_stretch_root D X X1 vs' fmp eom gs /\
     fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
       sm lo stk PG G tn p fl g g1 ei s u /\
     (!fuel. gas_event_pad del (gas_events_blocks fuel X g s)
               s.vs_gas_readings u.vs_gas_readings) ==>
     Guard X1 g1 u) ==>
  fmp_stretch_fn_rel (\e. del e \/ d e) X X2 vs' fmp eom g g2
Proof
  strip_tac >>
  simp_tac bool_ss [fmp_stretch_fn_rel_def,LET_THM] >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac stretch_middle_root >> impl_tac >- simp[] >> strip_tac >>
  mp_tac stretch_middle_entry >>
  impl_tac >- fs[fmp_stretch_root_def] >> strip_tac >>
  qabbrev_tac `vr = fmp_src_root vs' fmp (p ++ s.vs_gas_readings)` >>
  qabbrev_tac `E = \k. gas_events_blocks k X g s` >>
  qabbrev_tac `M = \rs k. gas_events_blocks k X1 g1 (u with vs_gas_readings := rs)` >>
  qabbrev_tac `A = \k. (?ir v. run_blocks k X g s = IntRet ir v) \/
                          (?v. run_blocks k X g s = Halt v)` >>
  qabbrev_tac `B = \rs k. (?ir v. run_blocks k X1 g1 (u with vs_gas_readings := rs) = IntRet ir v) \/
                             (?v. run_blocks k X1 g1 (u with vs_gas_readings := rs) = Halt v)` >>
  `!rs. (!k. gas_event_pad del (E k) s.vs_gas_readings rs) /\
         (!k. A k ==> DROP (LENGTH (E k)) s.vs_gas_readings =
                       DROP (LENGTH (FILTER (\e. ~del e) (E k))) rs) ==>
       runs_rel (fmp_stretch_res D X vr eom sm fl stk g)
         (\k. run_blocks k X g s) (\k. run_blocks k X1 g1 (u with vs_gas_readings := rs)) /\
       (!k j. A k /\ B rs j ==> M rs j = FILTER (\e. ~del e) (E k)) /\
       (!k. ?j extra. M rs j = FILTER (\e. ~del e) (E k) ++ extra)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `fmp_stretch_fn_rel del X X1 _ _ _ _ _`
       (mp_tac o SIMP_RULE bool_ss [fmp_stretch_fn_rel_def,LET_THM]) >>
     disch_then (qspecl_then [`gs`,`sm`,`lo`,`stk`,`PG`,`G`,`tn`,`p`,`fl`,`ei`,`s`,
                             `u with vs_gas_readings := rs`,`D`] mp_tac) >>
     simp[Abbr `E`,Abbr `M`,Abbr `A`,Abbr `B`,Abbr `vr`,GSYM (cj 3 gas_events_length)] >>
     impl_tac >- (fs[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  `?rs. (!k. gas_event_pad del (E k) s.vs_gas_readings rs) /\
        (!k. A k ==> DROP (LENGTH (E k)) s.vs_gas_readings =
                      DROP (LENGTH (FILTER (\e. ~del e) (E k))) rs) /\
        (!k. gas_event_pad d (M rs k) rs t.vs_gas_readings) /\
        (!k. B rs k ==> DROP (LENGTH (M rs k)) rs =
                      DROP (LENGTH (FILTER (\e. ~d e) (M rs k))) t.vs_gas_readings)` by
    (match_mp_tac stretch_middle_filling >> rpt conj_tac
     >- simp[Abbr `E`,stretch_events_monotone]
     >- simp[Abbr `M`,stretch_events_monotone]
     >- (rw[Abbr `M`] >>
         mp_tac (Q.SPECL [`fuel:num`,`X1:venom_context`,`g1:ir_function`,
                         `u with vs_gas_readings := rs2`,`k:num`,`rs1:bytes32 list`]
           (cj 3 gas_events_prefix_causal)) >> simp[])
     >- (simp[Abbr `A`,Abbr `E`] >> rpt gen_tac >> strip_tac >>
         mp_tac (Q.INST [`C` |-> `X:venom_context`,`fn` |-> `g:ir_function`,
            `s` |-> `s:venom_state`,`f` |-> `f:num`,`k` |-> `k:num`] stretch_events_normal) >>
         Cases_on `run_blocks k X g s` >> fs[])
     >- (simp[Abbr `B`,Abbr `M`] >> rpt gen_tac >> strip_tac >>
         mp_tac (Q.INST [`C` |-> `X1:venom_context`,`fn` |-> `g1:ir_function`,
            `s` |-> `u with vs_gas_readings := rs`,`f` |-> `f:num`,`k` |-> `k:num`] stretch_events_normal) >>
         Cases_on `run_blocks k X1 g1 (u with vs_gas_readings := rs)` >> fs[])
     >- fs[Abbr `E`]
     >- (fs[Abbr `A`,Abbr `E`,GSYM (cj 3 gas_events_length)] >> first_assum ACCEPT_TAC) >>
     rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `rs` mp_tac) >> simp[] >> strip_tac >>
     drule stretch_runs_normal >> simp[Abbr `A`,Abbr `B`] >> strip_tac >>
     metis_tac[IS_PREFIX_APPEND]) >>
  first_x_assum (qspec_then `rs` mp_tac) >> simp[] >> strip_tac >>
  `Guard X1 g1 (u with vs_gas_readings := rs)` by
    (qpat_assum `!gs sm lo stk PG G tn p fl ei s u D. _ ==> Guard X1 g1 u`
       (qspecl_then [`gs`,`sm`,`lo`,`stk`,`PG`,`G`,`tn`,`p`,`fl`,`ei`,`s`,
                     `u with vs_gas_readings := rs`,`D`] mp_tac) >>
     simp[] >> disch_then irule >> fs[]) >>
  qpat_assum `mid_fn_rel Guard d X1 X2 g1 g2`
    (mp_tac o SIMP_RULE bool_ss [mid_fn_rel_def,LET_THM]) >>
  disch_then (qspecl_then [`u with vs_gas_readings := rs`,`t`] mp_tac) >>
  impl_tac >-
    (fs[Abbr `M`,Abbr `B`,GSYM (cj 3 gas_events_length)] >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  conj_tac >-
    (irule stretch_runs_compose >> qexists_tac `\k. run_blocks k X1 g1 (u with vs_gas_readings := rs)` >>
     simp[Abbr `vr`]) >>
  conj_tac
  >- (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
      `(?ir v. run_blocks fuel X1 g1 (u with vs_gas_readings := rs) = IntRet ir v) \/
        (?v. run_blocks fuel X1 g1 (u with vs_gas_readings := rs) = Halt v)` by
        (drule stretch_runs_normal >> BETA_TAC >>
         disch_then (qspec_then `fuel` mp_tac o cj 1) >> simp[] >>
         metis_tac[]) >>
      `M rs fuel = FILTER (\e. ~del e) (E fuel)` by
        (qpat_x_assum `!k j. _ ==> M rs j = _` (qspecl_then [`fuel`,`fuel`] mp_tac) >> simp[Abbr `B`]) >>
      `gas_events_blocks fuel' X2 g2 t = FILTER (\e. ~d e) (M rs fuel)` by
        (qpat_x_assum `!fuel fuel'. _ ==> gas_events_blocks fuel' X2 g2 t = _`
           (qspecl_then [`fuel`,`fuel'`] mp_tac) >> fs[Abbr `M`,Abbr `B`]) >>
      simp[Abbr `E`] >> ONCE_REWRITE_TAC[FILTER_FILTER] >>
      simp[DE_MORGAN_THM,CONJ_COMM]) >>
  gen_tac >>
  `?j extra. M rs j = FILTER (\e. ~del e) (E fuel) ++ extra` by metis_tac[] >>
  `?j' extra'. gas_events_blocks j' X2 g2 t = FILTER (\e. ~d e) (M rs j) ++ extra'` by
    metis_tac[Abbr `M`] >>
  qexistsl_tac [`j'`,`FILTER (\e. ~d e) extra ++ extra'`] >>
  simp[Abbr `E`,FILTER_APPEND] >> ONCE_REWRITE_TAC[FILTER_FILTER] >>
  simp[DE_MORGAN_THM,CONJ_COMM,APPEND_ASSOC]
QED

(* Both sides of a stretch entry keep the root's call context. *)
Triviality stretch_reachable_call_ctx:
  !vs C stk PG G tn fn inst s. frame_reachable F vs C stk PG G tn fn inst s ==>
    s.vs_call_ctx = vs.vs_call_ctx
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >> drule dftGasInvOracleFrameTheory.inv_enters_block_call_ctx >> simp[])
  >- (rpt strip_tac >> drule_all venomInstProofsTheory.step_preserves_call_ctx >> simp[])
  >- (rpt strip_tac >> drule_all ptr_terminator_call_ctx >>
      drule dftGasInvOracleFrameTheory.inv_enters_block_call_ctx >> metis_tac[])
  >- (rpt strip_tac >> drule dftGasInvOracleFrameTheory.inv_enters_block_call_ctx >>
      qpat_x_assum `setup_callee _ _ _ = _` mp_tac >>
      simp[venomExecSemanticsTheory.setup_callee_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >> metis_tac[])
  >> rpt strip_tac >>
  rename1 `bind_outputs frame.cf_inst.inst_outputs ir.iret_values _ = SOME resumed` >>
  `resumed.vs_call_ctx = frame.cf_state.vs_call_ctx` by
    (qspec_then `(\u. u.vs_call_ctx)` mp_tac venomInstProofs1Theory.bind_outputs_preserves >>
     simp[update_var_def] >> disch_then drule >>
     Cases_on `ir.iret_adopt_fmp` >>
     simp[venomExecSemanticsTheory.adopt_return_fmp_def, venomExecSemanticsTheory.merge_callee_state_def]) >>
  drule ptr_reachable_stack_call_ctx >> simp[] >> metis_tac[]
QED

Theorem fmp_stretch_entry_call_ctx:
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  s.vs_call_ctx = vs'.vs_call_ctx /\ t.vs_call_ctx = vs'.vs_call_ctx
Proof
  simp[fmp_stretch_entry_def] >> strip_tac >>
  qpat_x_assum `!gs. ?stk_gs. _` (qspec_then `[]` strip_assume_tac) >>
  drule stretch_reachable_call_ctx >> simp[fmp_src_root_def] >> metis_tac[]
QED

(* PLACEHOLDER: every stretch context has the eom of the all-56 context. *)
Theorem stretch_max_live_eom:
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) /\
  38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
  max_live_eom (stretch_ctx C form p g) = max_live_eom (all_at C form 56)
Proof
  strip_tac >>
  `!k. p + k <= 56 ==> (form (p+k) g).fn_eom = (form p g).fn_eom` by
    (Induct >> simp[] >> strip_tac >>
     `39 <= SUC (p+k) /\ SUC (p+k) <= 56 /\ p+k <= 56` by decide_tac >>
     `?observed sp out. fn_pass_step rpolicy (EL (p+k) o2_fn_passes) observed sp (form (p+k) g) out /\
         out.fpo_function = form (SUC (p+k)) g` by
       (qpat_assum `!p g. 38 <= p /\ _ ==> _` (qspecl_then [`SUC (p+k)`,`g`] mp_tac) >>
        impl_tac >- (simp[] >> decide_tac) >>
        simp_tac std_ss [SUC_SUB1]) >>
     `(form (SUC (p+k)) g).fn_eom = (form (p+k) g).fn_eom` by
       (mp_tac (Q.INST [`p` |-> `SUC (p+k)`,`fn` |-> `form (p+k) (g:string)`] o2_stretch_pass_keeps_eom) >>
        simp_tac std_ss [SUC_SUB1] >> metis_tac[]) >>
     `SUC (p+k) = p + SUC k` by decide_tac >> metis_tac[]) >>
  `(form 56 g).fn_eom = (form p g).fn_eom` by
    (first_x_assum (qspec_then `56 - p` mp_tac) >> `p + (56 - p) = 56` by decide_tac >> simp[]) >>
  `(form p g).fn_name = g` by (first_x_assum (qspecl_then [`p`,`g`] mp_tac) >> simp[]) >>
  `collect_fn_eoms (stretch_ctx C form p g).ctx_functions =
    collect_fn_eoms (all_at C form 56).ctx_functions` by
    (irule collect_fn_eoms_rel >>
     simp[stretch_ctx_def,ctx_with_fn_def,all_at_def,replace_fn_def,MAP_MAP_o,combinTheory.o_DEF,
          LIST_REL_EL_EQN,EL_MAP] >> rpt strip_tac >>
     Cases_on `(form 56 (EL n C.ctx_functions).fn_name).fn_name = g` >> simp[] >>
     `MEM (EL n C.ctx_functions).fn_name (ctx_fn_names C)` by
       (simp[ctx_fn_names_def,MEM_MAP] >> metis_tac[EL_MEM]) >>
     `(form 56 (EL n C.ctx_functions).fn_name).fn_name = (EL n C.ctx_functions).fn_name` by
        (qpat_assum `!p g. 37 <= p /\ _ ==> _` (qspecl_then [`56`,`(EL n C.ctx_functions).fn_name`] mp_tac) >> simp[]) >>
     metis_tac[]) >>
  simp[max_live_eom_def,stretch_ctx_def,ctx_with_fn_def,all_at_def] >>
  fs[stretch_ctx_def,ctx_with_fn_def,all_at_def]
QED

(* Preserve the very same entry state when transporting back to the handoff. *)
Triviality stretch_retarget_root_entry:
  fmp_stretch_root D X Y vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn pr fl g g' ei s u /\
  Y.ctx_entry = Z.ctx_entry /\ max_live_eom Y = max_live_eom Z /\
  g'.fn_fmp_signature = h.fn_fmp_signature /\
  fn_entry_label g' = fn_entry_label h ==>
  fmp_stretch_root D X Z vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn pr fl g h ei s u
Proof
  strip_tac >> conj_tac
  >- fs[fmp_stretch_root_def,fmp_variant_room_def] >>
  fs[fmp_stretch_entry_def,fmp_sig_flag_def,fn_entry_state_def]
QED

Triviality stretch_sites_from_38:
  MEM g (ctx_fn_names C) /\
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!g. MEM g (ctx_fn_names C) ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g))) /\
  (!p. 38 <= p /\ p <= 43 ==>
       lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
       o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
       o2_fn_row_djmp_inv p (form p g) /\ fn_entry_state (form p g) u) /\
  (!p. 39 <= p /\ p <= 43 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp (form (p - 1) g) out /\
       out.fpo_function = form p g /\ (p = 39 ==> ir_supply_inst_ok sp)) /\
  (!p. 37 <= p /\ p <= 56 ==> callee_first names (MAP (form p) (ctx_fn_names C))) /\
  LENGTH u.vs_call_ctx.cc_calldata < dimword (:256) /\
  dyn_sep_guard (stretch_ctx C form 38 g) (form 38 g) u /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 43 g)) ==>
  le_sites_ok (stretch_ctx C form 43 g) (form 43 g) u
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `dyn_sep_guard (stretch_ctx C form 43 g) (form 43 g) u` by
    (mp_tac (Q.INST [`s` |-> `u`]
       o2DynSepComposeScratchTheory.o2_dyn_sep_guard_38_43) >>
     impl_tac
     >- (simp[] >> rpt strip_tac >>
         qpat_x_assum `!p. 39 <= p /\ _ ==> _` (qspec_then `q` mp_tac) >>
         simp[] >> strip_tac >>
         qexistsl_tac [`observed`, `sp`, `out`] >> simp[]) >>
     disch_then irule >> simp[]) >>
  irule le_sites_ok_dyn_sep_guard >> simp[] >>
  qpat_assum `!p. 38 <= p /\ _ ==> _ /\ _` (qspec_then `43` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[o1_fn_shape_at_def,o2_fn_row_djmp_inv_def,o2_fn_row_def,wf_ssa_def]
QED

(* The sites fact at a target entry of the relation up to 43,
   from the handoff's separation at 38 through o2_dyn_sep_guard_38_43. *)
Theorem stretch_entry_le_sites:
  MEM g (ctx_fn_names C) /\
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g /\
       (p = 38 ==>
        fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed) /\
       (p = 39 ==> ir_supply_inst_ok sp)) /\
  (!p g. 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
     o2_fn_row_djmp_inv p (form p g)) /\
  (!g. MEM g (ctx_fn_names C) ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g))) /\
  (!p. 37 <= p /\ p <= 56 ==>
     callee_first names (MAP (form p) (ctx_fn_names C))) /\
  (!p g. 38 <= p /\ p <= 55 /\ MEM g (ctx_fn_names C) ==>
     (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 43 g)) /\
  LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) /\
  fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 g)
    vs' fmp eom (form 37 g) /\
  fmp_stretch_root D (all_at C form 37) (stretch_ctx C form 43 g) vs' fmp eom gs /\
  fmp_stretch_entry D (all_at C form 37) (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn pr fl (form 37 g) (form 43 g) ei s u /\
  (!fuel. gas_event_pad (\e. FST e <> g /\ Del e)
            (gas_events_blocks fuel (all_at C form 37) (form 37 g) s)
            s.vs_gas_readings u.vs_gas_readings) ==>
  le_sites_ok (stretch_ctx C form 43 g) (form 43 g) u
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `!p. 38 <= p /\ p <= 43 ==> fn_entry_label (form p g) = SOME g` by
    (rpt strip_tac >>
     `o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\ (form p g).fn_name = g` by
       (conj_tac >> first_x_assum (qspecl_then [`p`,`g`] mp_tac) >> simp[] >> decide_tac) >>
     fs[o1_fn_shape_at_def,fn_shape_ok_at_def]) >>
  `!p. 38 <= p /\ p <= 43 ==> fn_entry_state (form p g) u` by
    (rpt strip_tac >>
     `fn_entry_state (form 43 g) u` by fs[fmp_stretch_entry_def] >>
     `fn_entry_label (form 43 g) = SOME g` by simp[] >>
     fs[fn_entry_state_def]) >>
  `lookup_function g (all_at C form 37).ctx_functions = SOME (form 37 g) /\
   (!p. 38 <= p /\ p <= 43 ==>
        lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g))` by
    (qpat_x_assum `!p g. 37 <= p /\ _ ==> _` mp_tac >>
     qpat_x_assum `MEM g (ctx_fn_names C)` mp_tac >>
     simp[stretch_ctx_def,ctx_with_fn_def,all_at_def,replace_fn_def,ctx_fn_names_def] >>
     qspec_tac (`C.ctx_functions`,`fns`) >>
     Induct >> rw[lookup_function_def,FIND_thm,MAP_MAP_o,combinTheory.o_DEF] >>
     gvs[lookup_function_def,MAP_MAP_o,combinTheory.o_DEF]) >>
  `!p. 38 <= p /\ p <= 43 ==>
       max_live_eom (stretch_ctx C form p g) = max_live_eom (all_at C form 56)` by
    (rpt strip_tac >> irule stretch_max_live_eom >> simp[] >> metis_tac[]) >>
  `fmp_stretch_root D (all_at C form 37) (stretch_ctx C form 38 g) vs' fmp eom gs /\
   fmp_stretch_entry D (all_at C form 37) (fmp_src_root vs' fmp gs) vs' fmp eom
     sm lo stk PG G tn pr fl (form 37 g) (form 38 g) ei s u` by
    (irule stretch_retarget_root_entry >> conj_tac
     >- (qexists_tac `stretch_ctx C form 43 g` >> simp[] >>
         simp[stretch_ctx_def,ctx_with_fn_def,all_at_def]) >>
     `!p. 38 <= p /\ p <= 43 ==> (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature`
       by (rpt strip_tac >> first_x_assum (qspecl_then [`p`,`g`] mp_tac) >> simp[] >> decide_tac) >>
     qexists_tac `form 43 g` >> simp[]) >>
  `dyn_sep_guard (stretch_ctx C form 38 g) (form 38 g) u` by
    ((qspecl_then [`rpolicy`,`C`,`form`,`Del`,`fmp`,`eom`] mp_tac
       o2FmpHandoffDynProofTheory.fmp_handoff_dyn_sep >>
     pure_rewrite_tac [fmp_handoff_dyn_sep_def,LET_THM] >> BETA_TAC >>
     disch_then (qspec_then `g` mp_tac) >> impl_tac >- simp[] >>
     disch_then irule >> simp[] >> conj_tac
     >- (qpat_assum `!p g. 38 <= p /\ p <= 56 /\ _ ==> _`
           (qspecl_then [`38`,`g`] mp_tac) >> impl_tac >- simp[] >>
         disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [pass_at]) >>
         rpt HINT_EXISTS_TAC >> simp[]) >>
     rpt HINT_EXISTS_TAC >> simp[] >> (metisTools.METIS_TAC []))) >>
  `LENGTH u.vs_call_ctx.cc_calldata < dimword (:256)` by (drule fmp_stretch_entry_call_ctx >> metis_tac[]) >>
  irule stretch_sites_from_38 >> simp[] >> conj_tac
  >- ((qexists_tac `rpolicy` >> rpt strip_tac >>
      qpat_assum `!p g. 38 <= p /\ p <= 56 /\ _ ==> _` (qspecl_then [`p`,`g`] mp_tac) >>
      impl_tac >- (simp[] >> decide_tac) >> disch_then strip_assume_tac >>
      rpt HINT_EXISTS_TAC >> simp[] >> (metisTools.METIS_TAC []))) >>
  qexists_tac `names` >> simp[]
QED

(* PLACEHOLDER: an entry of a pruned target with no floor is an entry of its
   flagged 55 form at the lowered frontier, with the hidden parameter added. *)
Theorem fmp_stretch_entry_prune_floor:
  fmp_stretch_root D X X' vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p NONE g g2 ei s t /\
  fmp_sig_flag (\sig. sig.fms_has_fmp_param) g1 /\
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) g2 /\
  fn_entry_label g1 = fn_entry_label g2 /\
  ~fn_is_context_entry X g ==>
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm (w2n fmp) stk PG G tn p (SOME (w2n fmp)) g g1 ei s
    (t with vs_params :=
       TAKE (LENGTH (fn_user_param_insts g)) t.vs_params ++ [fmp] ++
       DROP (LENGTH (fn_user_param_insts g)) t.vs_params)
Proof
  strip_tac >>
  fs[fmp_stretch_entry_def,fmp_stretch_floor_def] >>
  `eom <= w2n fmp` by
    (fs[fmp_stretch_root_def] >> metis_tac[fmp_variant_room_raw_eom]) >>
  `stk <> []` by
    (strip_tac >> gvs[] >>
     qpat_x_assum `!gs. ?stk_gs. _` (qspec_then `[]` strip_assume_tac) >>
     fs[stack_gas_variant_def] >>
     drule fmpStageOpBaseTheory.frame_reachable_entry_frame >> strip_tac >>
     fs[fmpWfDefsTheory.fn_is_context_entry_def] >> metis_tac[lookup_function_selected_name]) >>
  qabbrev_tac `n = LENGTH (fn_user_param_insts g)` >>
  simp[fmp_stretch_entry_def,fmp_stretch_floor_def,fmpStageRelTheory.fmp_sites_ok_def,
       fmpLowerSequenceExecTheory.fmp_frontier_rel_def,fmpStageRelTheory.fmp_memory_ceiling_def,MIN_DEF,
       fn_entry_state_def,ld_shared_agree_def,LENGTH_TAKE_EQ,LENGTH_DROP,
       EL_APPEND_EQN,EL_TAKE] >>
  fs[fn_entry_state_def,ld_shared_agree_def,fmpLowerSequenceExecTheory.fmp_frontier_rel_def,
     fmpStageRelTheory.fmp_memory_ceiling_def] >>
  Cases_on `eom < w2n fmp` >> gvs[] >>
  `eom = w2n fmp` by decide_tac >> gvs[]
QED

(* PLACEHOLDER: FmpPrune at 56 closes the stretch. *)
Triviality stretch_prune_user_params:
  !xs. param.inst_opcode = FMP_PARAM /\
    EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) removed ==>
    FILTER (\i. i.inst_opcode = PARAM)
      (MAP (fmp_prune_kept_inst T n) (FILTER (fmp_prune_keep T param removed) xs)) =
    FILTER (\i. i.inst_opcode = PARAM) xs
Proof
  Induct >> simp[] >> rpt strip_tac >>
  fs[fmp_prune_keep_def,fmp_prune_kept_inst_def,EVERY_MEM] >>
  rpt CASE_TAC >> gvs[fmpLowerDefsTheory.set_param_index_def] >>
  Cases_on `h.inst_opcode = RETPC_PARAM` >> gvs[] >> res_tac >> gvs[]
QED

Theorem stretch_prune_entry_data:
  fmp_prune_function fn = SOME fn' /\ param_layout_ok fn /\ fn' <> fn ==>
  fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn /\
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn' /\
  fn_user_param_insts fn' = fn_user_param_insts fn /\
  fn_hidden_fmp_param fn' = NONE /\
  ?param. fn_hidden_fmp_param fn = SOME param /\
          MEM param (fn_insts fn) /\ param.inst_opcode = FMP_PARAM
Proof
  strip_tac >> drule fmp_prune_function_cases >> strip_tac >> gvs[] >>
  `fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn` by
    (qpat_x_assum `fmp_prune_function _ = _` mp_tac >>
     simp[fmpPruneDefsTheory.fmp_prune_function_def,fmp_sig_flag_def,AllCaseEqs()] >>
     strip_tac >> simp[]) >>
  drule fmp_prune_dead_outputs >> strip_tac >>
  Cases_on `fn.fn_blocks` >- fs[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >>
  `canonical_entry_params_from 0
     (FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions)`
     by fs[param_layout_ok_def] >>
  drule canonical_entry_params_from_sound >>
  disch_then (qx_choose_then `us` (qx_choose_then `hs` (qx_choose_then `rs`
    (qx_choose_then `tail_insts` (map_every assume_tac o CONJUNCTS))))) >>
  `OPTION_TO_LIST (fn_hidden_fmp_param fn) = hs` by
    (mp_tac (Q.SPECL [`FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions`,
       `us`,`hs`,`rs`,`tail_insts`] canonical_phase_queries) >>
     impl_tac >- simp[] >>
     fs[fn_hidden_fmp_param_def,fn_entry_insts_def,entry_block_def,fmp_prune_find_filter]) >>
  `hs = [param]` by
    (qpat_x_assum `OPTION_TO_LIST (fn_hidden_fmp_param fn) = hs` mp_tac >>
     simp[OPTION_TO_LIST_def,EQ_SYM_EQ]) >>
  `MEM param entry.bb_instructions` by
    (qpat_x_assum `fn_hidden_fmp_param fn = SOME param` mp_tac >>
     simp[fn_hidden_fmp_param_def,fn_entry_insts_def,entry_block_def] >>
     metis_tac[stackPlanGenTheory.FIND_SOME_MEM]) >>
  `!i. MEM i entry.bb_instructions /\ i.inst_opcode = FMP_PARAM ==> i = param` by
    (rpt strip_tac >>
     `MEM i (FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions)` by (simp_tac std_ss [MEM_FILTER,is_param_opcode_iff] >> simp[]) >>
     `MEM i (us ++ hs ++ rs ++ tail_insts)` by metis_tac[] >>
     gvs[MEM_APPEND,EVERY_MEM,no_param_insts_def,is_param_opcode_iff] >>
     res_tac >> gvs[]) >>
  simp[fmp_sig_flag_def,fn_user_param_insts_def,fn_hidden_fmp_param_def,fn_entry_insts_def,
       entry_block_def,fmp_prune_delete_blocks,fmp_prune_kept_block_def] >>
  conj_tac >- metis_tac[stretch_prune_user_params] >>
  conj_tac >-
    (simp[FIND_NONE_EVERY,EVERY_MEM,MEM_MAP,MEM_FILTER,combinTheory.o_DEF] >>
     rpt strip_tac >> gvs[fmp_prune_keep_def] >> res_tac >> gvs[]) >>
  simp[fn_insts_def,fn_insts_blocks_def]
QED

(* PLACEHOLDER: a callee's relation moves between contexts that agree on
   everything it can call. *)
Theorem fmp_stretch_callee_transfer:
  fmp_stretch_fn_rel del X X1 vs' fmp eom h h' /\
  ctx_agree R X1 X2 /\ fn_calls_within R h' /\
  X2.ctx_entry = X1.ctx_entry /\
  max_live_eom X2 = max_live_eom X1 ==>
  fmp_stretch_fn_rel del X X2 vs' fmp eom h h'
Proof
  strip_tac >>
  `!fuel t. run_blocks fuel X1 h' t = run_blocks fuel X2 h' t` by
    metis_tac[run_defs_ctx_agree] >>
  `!fuel t. gas_events_blocks fuel X1 h' t = gas_events_blocks fuel X2 h' t` by
    metis_tac[gas_events_defs_ctx_agree] >>
  `!D gs. fmp_stretch_root D X X1 vs' fmp eom gs =
           fmp_stretch_root D X X2 vs' fmp eom gs` by
    simp[fmp_stretch_root_def,fmp_variant_room_def] >>
  qpat_x_assum `fmp_stretch_fn_rel _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stretch_fn_rel_def,LET_THM]
QED

Triviality stretch_prune_calls:
  fmp_prune_function fn = SOME fn' /\ fn_calls_within R fn ==>
  fn_calls_within R fn' /\ fn_entry_label fn' = fn_entry_label fn
Proof
  strip_tac >> drule fmp_prune_function_cases >> strip_tac >> gvs[] >>
  conj_tac >-
    (simp[fn_calls_within_def,EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM inst (fn_insts _)` >>
     `?i first. MEM i (fn_insts fn) /\
         inst = fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i` by
       (irule fmp_prune_delete_inst_origin >>
        qexistsl_tac [`fmp_prune_delete fn param removed with fn_fmp_signature :=
           SOME <| fms_has_fmp_param := F; fms_publishes := F |>`,`param`,`removed`] >> simp[]) >>
     fs[fn_calls_within_def,EVERY_MEM,inst_calls_within_def] >>
     rpt strip_tac >> gvs[] >>
     `fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i = i` by
       simp[fmp_prune_kept_inst_def] >> metis_tac[]) >>
  Cases_on `fn.fn_blocks` >> simp[fmp_prune_delete_blocks,fn_entry_label_def,
                                  entry_block_def,fmp_prune_kept_block_def]
QED

Triviality stretch_prune_run_result:
  ((?e e'. r = Error e /\ r' = Error e') \/
   frame_result_rel (exec_result_map fmp_prune_normalize r)
                    (exec_result_map fmp_prune_normalize r')) ==>
  (terminates r <=> terminates r') /\ (terminates r ==> mid_res r r') /\
  (((?ir u. r = IntRet ir u) \/ (?u. r = Halt u)) <=>
   ((?ir u. r' = IntRet ir u) \/ (?u. r' = Halt u)))
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[instIdxIndepTheory.exec_result_map_def,frame_result_rel_def,terminates_def,mid_res_def] >>
  rpt strip_tac >>
  fs[mid_frame_eq_def,execution_frame_def,fmp_prune_normalize_def,
     venom_state_component_equality]
QED

Triviality stretch_prune_caller:
  frame_reachable F root X stk PG G tn g ei s /\
  EVERY wf_function X.ctx_functions /\ ~fn_is_context_entry X g ==>
  ?caller. MEM caller X.ctx_functions /\ MEM g.fn_name (fn_invoke_targets caller)
Proof
  strip_tac >> Cases_on `stk` >-
    (gvs[] >> drule fmpStageOpBaseTheory.frame_reachable_entry_frame >>
     strip_tac >> fs[fmpWfDefsTheory.fn_is_context_entry_def] >>
     metis_tac[lookup_function_selected_name]) >>
  drule frame_reachable_functions_member >> strip_tac >>
  drule_all_then strip_assume_tac frame_reachable_prefix_stack >>
  fs[matched_prefix_stack_def] >>
  qexists_tac `h.cf_fn` >> simp[] >>
  `nm = g.fn_name` by metis_tac[lookup_function_selected_name] >>
  metis_tac[fmp_invoke_targets_member,active_inst_mem_fn_insts]
QED

Triviality stretch_prune_ceiling:
  fmp_memory_ceiling eom fl = fmp_memory_ceiling eom fl' ==>
  fmp_stretch_res D X vr eom sm fl stk g = fmp_stretch_res D X vr eom sm fl' stk g
Proof
  strip_tac >> simp[FUN_EQ_THM] >> rpt gen_tac >>
  rename1 `fmp_stretch_res _ _ _ _ _ _ _ _ r r' <=> _` >>
  Cases_on `r` >> Cases_on `r'` >> simp[fmp_stretch_res_def]
QED

Triviality stretch_prune_entry_lift:
  fmp_stretch_root D X X2 vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g2 ei s t /\
  fmp_sig_flag (\sig. sig.fms_has_fmp_param) g1 /\
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) g2 /\
  fn_entry_label g1 = fn_entry_label g2 /\ ~fn_is_context_entry X g /\
  LENGTH (fn_user_param_insts g1) = LENGTH (fn_user_param_insts g) /\
  IS_SOME (fn_hidden_fmp_param g1) /\ fn_hidden_fmp_param g2 = NONE ==>
  ?lo' fl' u.
    fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
      sm lo' stk PG G tn p fl' g g1 ei s u /\
    fmp_memory_ceiling eom fl' = fmp_memory_ceiling eom fl /\
    fmp_prune_params_rel g1 g2 u t /\ fmp_prune_step_rel g1 {} u t /\
    fn_entry_state g1 u /\ fn_entry_state g2 t /\ u.vs_gas_readings = t.vs_gas_readings
Proof
  strip_tac >>
  qabbrev_tac `n = LENGTH (fn_user_param_insts g)` >>
  qabbrev_tac `lo' = if fl = NONE then w2n fmp else lo` >>
  qabbrev_tac `fl' = if fl = NONE then SOME (w2n fmp) else fl` >>
  qabbrev_tac `u = t with vs_params := TAKE n t.vs_params ++ [n2w lo'] ++ DROP n t.vs_params` >>
  `n <= LENGTH t.vs_params /\ fn_entry_state g2 t` by fs[fmp_stretch_entry_def,Abbr `n`] >>
  `fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
      sm lo' stk PG G tn p fl' g g1 ei s u` by
    (Cases_on `fl` >-
       (fs[Abbr `lo'`,Abbr `fl'`,Abbr `u`,Abbr `n`] >>
        metis_tac[fmp_stretch_entry_prune_floor]) >>
     fs[Abbr `lo'`,Abbr `fl'`,Abbr `u`,fmp_stretch_entry_def,Abbr `n`] >>
     simp[fn_entry_state_def,ld_shared_agree_def,LENGTH_TAKE_EQ,LENGTH_DROP,
          EL_APPEND_EQN,EL_TAKE] >> fs[fn_entry_state_def,ld_shared_agree_def]) >>
  qexistsl_tac [`lo'`,`fl'`,`u`] >> simp[] >> rpt conj_tac
  >- (Cases_on `fl` >> simp[Abbr `fl'`,fmpStageRelTheory.fmp_memory_ceiling_def,MIN_DEF] >>
      `eom <= w2n fmp` by (fs[fmp_stretch_root_def] >> metis_tac[fmp_variant_room_raw_eom]) >>
      decide_tac)
  >- (simp[fmp_prune_params_rel_def,LET_THM,Abbr `u`,LENGTH_TAKE_EQ,LENGTH_DROP,
            TAKE_APPEND1] >> decide_tac)
  >- simp[fmp_prune_step_rel_def,fmp_prune_normalize_def,execution_frame_def,
          lookup_var_def,Abbr `u`] >>
  fs[fn_entry_state_def,Abbr `u`]
QED

Theorem fmp_stretch_prune_step:
  fmp_stretch_fn_rel del X X1 vs' fmp eom g g1 /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpPrune) observed sp g1 out /\
  out.fpo_function = g2 /\
  lookup_function g1.fn_name X1.ctx_functions = SOME g1 /\
  lookup_function g1.fn_name X2.ctx_functions = SOME g2 /\
  mid_contexts_agree_off X1 X2 g1.fn_name /\
  X2.ctx_entry = X1.ctx_entry /\
  max_live_eom X2 = max_live_eom X1 /\
  o1_fn_shape_at ShapeO2 X1 g1 /\ wf_ssa g1 /\ param_layout_ok g1 /\
  fn_calls_within R g1 /\ ~R g1.fn_name /\
  (!nm h. R nm /\ lookup_function nm X1.ctx_functions = SOME h ==>
     fn_calls_within R h) /\
  g1.fn_name = g.fn_name /\
  (!caller. MEM caller X.ctx_functions /\ MEM g.fn_name (fn_invoke_targets caller) ==>
     LENGTH (fn_user_param_insts g2) = LENGTH (fn_user_param_insts g)) ==>
  fmp_stretch_fn_rel del X X2 vs' fmp eom g g2
Proof
  strip_tac >>
  `fmp_prune_function g1 = SOME g2` by
    (fs[fn_pass_step_def,execute_configured_fn_pass_def] >>
     Cases_on `fmp_prune_function g1` >> gvs[fn_pass_output_def]) >>
  `ctx_agree R X1 X2` by
    (fs[ctx_agree_def,mid_contexts_agree_off_def] >> metis_tac[]) >>
  `fn_calls_within R g2 /\ fn_entry_label g2 = fn_entry_label g1` by
    metis_tac[stretch_prune_calls] >>
  Cases_on `g2 = g1` >- metis_tac[fmp_stretch_callee_transfer] >>
  drule_all_then strip_assume_tac stretch_prune_entry_data >>
  simp_tac bool_ss [fmp_stretch_fn_rel_def,LET_THM] >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `fmp_stretch_root D X X1 vs' fmp eom gs` by
    fs[fmp_stretch_root_def,fmp_variant_room_def] >>
  `~fn_is_context_entry X g` by
    (fs[fmp_stretch_root_def,fn_is_context_entry_def,o1_fn_shape_at_def,
        entry_fn_no_params_def,EVERY_MEM] >> metis_tac[is_param_opcode_iff]) >>
  `LENGTH (fn_user_param_insts g1) = LENGTH (fn_user_param_insts g)` by
    (qpat_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [fmp_stretch_entry_def,LET_THM]) >>
     qpat_x_assum `!gs. ?stk_gs. _` (qspec_then `[]` strip_assume_tac) >>
     `EVERY wf_function X.ctx_functions` by
       (fs[fmp_stretch_root_def,o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >> metis_tac[]) >>
     drule_all_then strip_assume_tac stretch_prune_caller >> metis_tac[]) >>
  `IS_SOME (fn_hidden_fmp_param g1)` by simp[] >>
  mp_tac (Q.INST [`X2` |-> `X2`,`g1` |-> `g1`,`g2` |-> `g2`,`gs` |-> `gs`] stretch_prune_entry_lift) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `lo'` (qx_choose_then `fl'` (qx_choose_then `u`
    (map_every assume_tac o CONJUNCTS)))) >>
  `!fuel. gas_events_blocks fuel X1 g1 u = gas_events_blocks fuel X2 g2 t` by
    metis_tac[fmp_prune_events,gas_events_defs_ctx_agree] >>
  `!fuel. (terminates (run_blocks fuel X1 g1 u) <=> terminates (run_blocks fuel X2 g2 t)) /\
    (terminates (run_blocks fuel X1 g1 u) ==> mid_res (run_blocks fuel X1 g1 u) (run_blocks fuel X2 g2 t)) /\
    (((?ir v. run_blocks fuel X1 g1 u = IntRet ir v) \/ (?v. run_blocks fuel X1 g1 u = Halt v)) <=>
     ((?ir v. run_blocks fuel X2 g2 t = IntRet ir v) \/ (?v. run_blocks fuel X2 g2 t = Halt v)))` by
    (gen_tac >>
     `run_blocks fuel X2 g2 t = run_blocks fuel X1 g2 t` by
       metis_tac[cj 3 run_defs_ctx_agree] >>
     pop_assum SUBST1_TAC >> match_mp_tac stretch_prune_run_result >>
     match_mp_tac (Q.INST [`shape` |-> `ShapeO2`] fmp_prune_fn_sim_at) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `runs_rel mid_res (\fuel. run_blocks fuel X1 g1 u) (\fuel. run_blocks fuel X2 g2 t)` by
    (simp[runs_rel_def] >> metis_tac[]) >>
  qpat_x_assum `fmp_stretch_fn_rel del X X1 _ _ _ _ _`
    (mp_tac o SIMP_RULE bool_ss [fmp_stretch_fn_rel_def,LET_THM]) >>
  disch_then (qspecl_then [`gs`,`sm`,`lo'`,`stk`,`PG`,`G`,`tn`,`p`,`fl'`,`ei`,`s`,`u`,`D`] mp_tac) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings)) eom sm fl' stk g =
   fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings)) eom sm fl stk g` by
    metis_tac[stretch_prune_ceiling] >>
  conj_tac >- metis_tac[stretch_runs_compose] >>
  conj_tac >-
    (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `!fuel fuel'. _ ==> _` (qspecl_then [`fuel`,`fuel'`] mp_tac) >>
     qpat_assum `!fuel. gas_events_blocks fuel X1 g1 u = _` (fn th => rewrite_tac [th]) >>
     disch_then match_mp_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!fuel. (terminates _ <=> _) /\ _` (fn th => rewrite_tac [cj 3 th]) >>
     first_assum ACCEPT_TAC) >>
  gen_tac >> qpat_x_assum `!fuel. ?fuel' extra. _` (qspec_then `fuel` strip_assume_tac) >>
  qexistsl_tac [`fuel'`,`extra`] >>
  qpat_assum `!fuel. gas_events_blocks fuel X1 g1 u = _` (fn th => rewrite_tac [GSYM th]) >>
  first_assum ACCEPT_TAC
QED

Triviality stretch_ac_safe_data_opcode:
  ~is_volatile opc /\ opc <> PHI ==>
  ~is_pseudo opc /\ opc <> CODECOPY /\ opc <> INVOKE
Proof
  Cases_on `opc` >> simp[is_pseudo_def,is_volatile_def]
QED

Triviality stretch_ac49_result:
  lift_result
    (\u v. v = u with vs_gas_readings := gs)
    (\u v. v = u with vs_gas_readings := gs)
    (\u v. v = u with vs_gas_readings := gs) r r0 /\
  lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {}) r0 r1 /\
  lift_result R (execution_equiv UNIV) ac_abort_equiv r1 r2 /\
  (!u. r <> OK u) /\ gas_count_suffix n s r /\
  (((?ir u. r = IntRet ir u) \/ (?u. r = Halt u)) ==> DROP n s.vs_gas_readings = gs) ==>
  (terminates r <=> terminates r2) /\ (terminates r ==> mid_res r r2)
Proof
  Cases_on `r` >> Cases_on `r0` >> simp[lift_result_def] >>
  Cases_on `r1` >> simp[lift_result_def] >>
  Cases_on `r2` >> simp[lift_result_def,terminates_def,mid_res_def,gas_count_suffix_def] >>
  rpt strip_tac >> imp_res_tac padded_exec_equiv_read_byte >>
  gvs[ac_abort_equiv_def,execution_equiv_def,padded_exec_equiv_def,mid_frame_eq_def,
      fmp_prune_normalize_def,execution_frame_def,venom_state_component_equality] >>
  metis_tac[]
QED

(* PLACEHOLDER: AssertCombiner at 49. *)
Theorem mid_ac49_fixed_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 48 g).ctx_functions = SOME (form 48 g) /\
  lookup_function g (stretch_ctx C form 49 g).ctx_functions = SOME (form 49 g) /\
  fn_pass_step rpolicy (CFP_Simple VP_AssertCombiner) observed sp (form 48 g) out /\
  out.fpo_function = form 49 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 48 g) (form 48 g) /\
  wf_ssa (form 48 g) /\
  fn_calls_within (\h. list_precedes h g names) (form 48 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 48 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 48 g) (form 48 g) s ==>
       ctx_labels_bound (stretch_ctx C form 48 g) s.vs_labels) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form 48 g) (stretch_ctx C form 49 g)
    (form 48 g) (form 49 g)
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 48 g` >>
  qabbrev_tac `Y = stretch_ctx C form 49 g` >>
  qabbrev_tac `f = form 48 g` >> qabbrev_tac `h = form 49 g` >>
  qabbrev_tac `R = \k. list_precedes k g names` >>
  `f.fn_name = g /\ h.fn_name = g /\ MEM f X.ctx_functions` by
    metis_tac[lookup_function_selected_name,lookup_function_MEM] >>
  `ctx_agree R X Y` by (simp[Abbr `R`,Abbr `X`,Abbr `Y`] >> metis_tac[stretch_contexts_agree_on_callees]) >>
  `fn_calls_within R f` by fs[Abbr `R`] >>
  `!k u. run_blocks k Y f u = run_blocks k X f u` by metis_tac[run_defs_ctx_agree] >>
  drule mid_ac49_pass_output >> strip_tac >>
  `h = FST (ac_transform_function sp f)` by metis_tac[] >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)` by (fs[EVERY_MEM] >> metis_tac[]) >>
  simp_tac std_ss [mid_fn_rel_def,LET_THM,BETA_THM] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `fn_entry_label h = fn_entry_label f` by
    (qpat_assum `h = FST _` (fn th => PURE_REWRITE_TAC [th]) >> simp[ac_transform_entry_label]) >>
  `fn_entry_state f t` by fs[fn_entry_state_def] >>
  `le_padded_control {} (s with vs_gas_readings := t.vs_gas_readings) t` by
    metis_tac[mid_frame_same_function_control] >>
  `s.vs_labels = t.vs_labels` by
    fs[le_padded_control_def,padded_exec_equiv_def,execution_frame_def,venom_state_component_equality] >>
  `ctx_labels_bound X t.vs_labels` by metis_tac[] >>
  `ac_merge_safe_labels f t` by
    (fs[ctx_labels_bound_def,ac_merge_safe_labels_def] >>
     rpt strip_tac >> first_x_assum irule >> simp[] >>
     qexistsl_tac [`f`,`inst`] >> simp[] >>
     fs[ac_is_safe_between_def] >> metis_tac[stretch_ac_safe_data_opcode]) >>
  `!fuel. gas_events_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings) =
      gas_events_blocks fuel X f s /\
    lift_result
      (\u v. v = u with vs_gas_readings := DROP (gas_count_blocks fuel X f s) t.vs_gas_readings)
      (\u v. v = u with vs_gas_readings := DROP (gas_count_blocks fuel X f s) t.vs_gas_readings)
      (\u v. v = u with vs_gas_readings := DROP (gas_count_blocks fuel X f s) t.vs_gas_readings)
      (run_blocks fuel X f s) (run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings))` by
    (gen_tac >> mp_tac (Q.INST [`C` |-> `X`, `fn` |-> `f`, `gs` |-> `t.vs_gas_readings`] gas_blocks_prefix_result) >>
     qpat_assum `!fuel. gas_event_pad _ _ _ _`
       (qspec_then `fuel` (assume_tac o SYM o REWRITE_RULE [gas_event_pad_no_deletions,gas_events_length])) >>
     simp[gas_events_length]) >>
  `!fuel. lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
       (run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings)) (run_blocks fuel X f t) /\
    ((!e. run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings) <> Error e) ==>
      gas_events_blocks fuel X f t =
      gas_events_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings))` by
    metis_tac[ru45_padded_run] >>
  `!fuel. lift_result (state_equiv (ac_fresh_vars sp f)) (execution_equiv UNIV) ac_abort_equiv
      (run_blocks fuel X f t) (run_blocks fuel Y h t)` by
    (gen_tac >>
     qpat_assum `!k u. run_blocks k Y f u = _`
       (qspecl_then [`fuel`,`t`] (fn th => PURE_REWRITE_TAC [SYM th])) >>
     mp_tac (Q.SPECL [`fuel`,`Y`,`f`,`sp`,`t`] ac_transform_function_correct) >>
     impl_tac >- (fs[ac_merge_safe_labels_def,fn_entry_state_def] >> first_assum ACCEPT_TAC) >>
     simp_tac std_ss [GSYM ac_abort_equiv_def, ETA_THM] >>
     strip_tac
     >- (`?e'. run_blocks fuel Y h t = Error e'` by
           (fs[fn_entry_state_def] >> metis_tac[ac_transform_function_error]) >>
         simp[lift_result_def]) >>
     qpat_x_assum `lift_result (state_equiv _) _ _ _ _` mp_tac >>
     simp[ETA_THM] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `!fuel. (terminates (run_blocks fuel X f s) <=> terminates (run_blocks fuel Y h t)) /\
     (terminates (run_blocks fuel X f s) ==> mid_res (run_blocks fuel X f s) (run_blocks fuel Y h t))` by
    (gen_tac >> irule stretch_ac49_result >> simp[run_blocks_not_OK] >>
     qexistsl_tac [`state_equiv (ac_fresh_vars sp f)`,`DROP (gas_count_blocks fuel X f s) t.vs_gas_readings`,
       `gas_count_blocks fuel X f s`,`run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings)`,
       `run_blocks fuel X f t`,`s`] >>
     qpat_assum `!fuel. lift_result (state_equiv _) _ _ _ _` (qspec_then `fuel` assume_tac) >>
     fs[cj 3 gas_count_suffix] >>
     qpat_assum `!fuel. _ ==> DROP _ _ = DROP _ _` (qspec_then `fuel` mp_tac) >>
     simp[gas_events_length] >>
     qpat_assum `h = FST _` (fn th => PURE_REWRITE_TAC [SYM th]) >>
     metis_tac[]) >>
  rpt conj_tac
  >- (simp[runs_rel_def] >> metis_tac[])
  >- suspend "normal" >>
  mp_tac mid_ac49_event_prefix >>
  simp[Abbr `X`,Abbr `Y`,Abbr `f`,Abbr `h`] >> metis_tac[]
QED

Resume mid_ac49_fixed_filling[normal]:
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `!e. run_blocks fuel X f s <> Error e` by
    (qpat_assum `(?ir u. run_blocks fuel X f s = IntRet ir u) \/ _` mp_tac >>
     Cases_on `run_blocks fuel X f s` >> fs[]) >>
  `!e. run_blocks fuel' Y h t <> Error e` by
    (qpat_assum `(?ir u. run_blocks fuel' Y h t = IntRet ir u) \/ _` mp_tac >>
     Cases_on `run_blocks fuel' Y h t` >> fs[]) >>
  `gas_events_blocks fuel' Y h t = gas_events_blocks fuel Y h t` by
    (`terminates (run_blocks fuel Y h t)` by
       (qpat_assum `!fuel. (terminates _ <=> terminates _) /\ _` (qspec_then `fuel` mp_tac) >>
        Cases_on `run_blocks fuel X f s` >> fs[terminates_def]) >>
     `!e. run_blocks fuel Y h t <> Error e` by
       (Cases_on `run_blocks fuel Y h t` >> fs[terminates_def]) >>
     metis_tac[stretch_events_normal]) >>
  `gas_events_blocks fuel X f t = gas_events_blocks fuel X f s` by
    (qpat_assum `!fuel. gas_events_blocks _ _ _ _ = _ /\ _` (qspec_then `fuel` strip_assume_tac) >>
     `!e. run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings) <> Error e` by
       (qpat_assum `lift_result _ _ _ (run_blocks fuel X f s) _` mp_tac >>
        qpat_assum `(?ir u. run_blocks fuel X f s = IntRet ir u) \/ _` mp_tac >>
        Cases_on `run_blocks fuel X f s` >> simp_tac (srw_ss()) [] >>
        Cases_on `run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings)` >>
        simp_tac (srw_ss()) [lift_result_def]) >>
     metis_tac[]) >>
  `gas_events_blocks fuel X f t = gas_events_blocks fuel Y f t` by
    metis_tac[gas_events_defs_ctx_agree] >>
  `!bb. lookup_block t.vs_current_bb f.fn_blocks = SOME bb ==> ac_cursor_inv f bb 0 t` by
    (rpt strip_tac >> irule ac_cursor_inv_entry >> fs[fn_entry_state_def] >>
     metis_tac[lookup_block_MEM,lookup_block_label]) >>
  mp_tac (Q.INST [`C` |-> `Y`,`fn` |-> `f`,`fn'` |-> `h`,`su` |-> `sp`] ac_transform_run_event_prefix) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`fuel`,`t`,`t`] mp_tac) >> simp[state_equiv_refl] >>
  `(?ir u. run_blocks fuel Y f t = IntRet ir u) \/ (?u. run_blocks fuel Y f t = Halt u)` by
    (qpat_assum `!fuel. gas_events_blocks _ _ _ _ = _ /\ _` (qspec_then `fuel` strip_assume_tac) >>
     qpat_assum `!fuel. lift_result (le_padded_control {}) _ _ _ _ /\ _` (qspec_then `fuel` strip_assume_tac) >>
     qpat_assum `!k u. run_blocks k Y f u = _`
       (qspecl_then [`fuel`,`t`] (fn th => PURE_REWRITE_TAC [th])) >>
     qpat_assum `lift_result (le_padded_control {}) _ _ _ _` mp_tac >>
     qpat_assum `lift_result _ _ _ (run_blocks fuel X f s) _` mp_tac >>
     qpat_assum `(?ir u. run_blocks fuel X f s = IntRet ir u) \/ _` mp_tac >>
     Cases_on `run_blocks fuel X f s` >> simp_tac (srw_ss()) [] >>
     Cases_on `run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings)` >>
     simp_tac (srw_ss()) [lift_result_def] >>
     Cases_on `run_blocks fuel X f t` >> simp_tac (srw_ss()) [lift_result_def]) >>
  Cases_on `run_blocks fuel Y f t` >> gvs[]
QED
Finalise mid_ac49_fixed_filling

(* PLACEHOLDER: RemoveUnused at 50 and 55, the 50 text over its position. *)
Theorem mid_ru_late_fixed_filling:
  MEM p [50; 55] /\
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form (p - 1) g).ctx_functions =
    SOME (form (p - 1) g) /\
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
  fn_pass_step rpolicy (CFP_Simple VP_RemoveUnusedVariables)
    observed sp (form (p - 1) g) out /\
  out.fpo_function = form p g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form (p - 1) g) (form (p - 1) g) /\
  wf_ssa (form (p - 1) g) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form (p - 1) g)) /\
  fn_calls_within (\h. list_precedes h g names) (form (p - 1) g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form (p - 1) g).ctx_functions /\
  (!s. Guard (stretch_ctx C form (p - 1) g) (form (p - 1) g) s ==>
       ctx_labels_bound (stretch_ctx C form (p - 1) g) s.vs_labels) ==>
  mid_fn_rel Guard
    (\e. FST e = g /\ ~?i. MEM i (fn_insts (form p g)) /\ i.inst_id = SND e)
    (stretch_ctx C form (p - 1) g) (stretch_ctx C form p g)
    (form (p - 1) g) (form p g)
Proof
  strip_tac >>
  mp_tac (Q.INST [`q` |-> `p - 1`, `C0` |-> `C`]
    (SIMP_RULE std_ss [LET_THM] mid_ru45_fixed_filling)) >> simp[]
QED

(* PLACEHOLDER: LoadElimination at 44, non-static and with its sites.
   Supplier of the late pointer row: o2_stretch_stage, from its row at 38 by
   o2_late_ptr_row_step at 38 to 42.  It gives the pointer clauses of
   form 43 g over o2_roots; FINITE_o2_roots and o2_roots_alloc_outputs give
   the other root facts le_load_elim_supplied_run asks. *)
Theorem mid_le44_fixed_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 43 g).ctx_functions = SOME (form 43 g) /\
  lookup_function g (stretch_ctx C form 44 g).ctx_functions = SOME (form 44 g) /\
  fn_pass_step rpolicy (EL 43 o2_fn_passes) observed sp (form 43 g) out /\
  out.fpo_function = form 44 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 43 g) (form 43 g) /\
  wf_ssa (form 43 g) /\ o2_late_ptr_row (all_at C form 43) /\
  fn_calls_within (\h. list_precedes h g names) (form 43 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 43 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 43 g) (form 43 g) s ==>
       ctx_labels_bound (stretch_ctx C form 43 g) s.vs_labels /\
       ~s.vs_call_ctx.cc_static /\
       le_sites_ok (stretch_ctx C form 43 g) (form 43 g) s) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form 43 g) (stretch_ctx C form 44 g)
    (form 43 g) (form 44 g)
Proof
  cheat
QED

(* PLACEHOLDERS: five of the positions that delete nothing, one text each.
   CSE at 53 deletes nothing either, but it needs le_sites_ok at its input,
   so it has its own text, mid_cse53_fixed_filling.  Below each is the landed
   text its run clause can cite; it is stated in one context on both sides,
   which ctx_agree reaches as at 49.  None is in the form of mid_fn_rel. *)
fun mid_keep p pass own =
  let
    val p = numSyntax.term_of_int p
    val q = numSyntax.term_of_int (numSyntax.int_of_term p - 1)
    val (hyps, rel) = dest_imp ``
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form ^q g).ctx_functions = SOME (form ^q g) /\
  lookup_function g (stretch_ctx C form ^p g).ctx_functions = SOME (form ^p g) /\
  fn_pass_step rpolicy (CFP_Simple ^pass) observed sp (form ^q g) out /\
  out.fpo_function = form ^p g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form ^q g) (form ^q g) /\
  o2_fn_row_djmp_inv ^q (form ^q g) /\
  fn_calls_within (\h. list_precedes h g names) (form ^q g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form ^q g).ctx_functions /\
  (!s. Guard (stretch_ctx C form ^q g) (form ^q g) s ==>
       ctx_labels_bound (stretch_ctx C form ^q g) s.vs_labels) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form ^q g) (stretch_ctx C form ^p g)
    (form ^q g) (form ^p g)``
  in mk_imp (list_mk_conj (strip_conj hyps @ own), rel) end;

Triviality lowered_fmp_signature_syntax:
  fmp_lower_function ctx s fn = SOME (fn',s') ==>
  ?sig. fn'.fn_fmp_signature = SOME sig /\ fmp_signature_syntax_wf sig fn'
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[fmp_signature_matches_fn_def] >>
  drule fmp_checked_seal_some >> metis_tac[]
QED

Theorem fmp_lower_function_fmp_param:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  MEM i (fn_insts fn') /\ i.inst_opcode = FMP_PARAM ==>
  i.inst_operands = [Lit (n2w (LENGTH (fn_user_param_insts fn')))] /\
  fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn'
Proof
  strip_tac >> drule lowered_fmp_signature_syntax >> strip_tac >>
  fs[fmp_signature_syntax_wf_def, fmp_sig_flag_def] >>
  drule (iffLR canonical_param_prefix_iff) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `fn_user_param_insts fn' = users /\ OPTION_TO_LIST (fn_hidden_fmp_param fn') = fmp` by
    metis_tac[canonical_param_prefix_queries] >>
  `MEM i fmp` by
    (gvs[fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM, MEM_APPEND, no_param_insts_def,
         is_param_opcode_iff] >> res_tac >> gvs[]) >>
  qpat_x_assum `fmp = [] \/ _` strip_assume_tac >>
  gvs[param_insts_from_append, param_insts_from_def, param_inst_at_def] >>
  Cases_on `fn_hidden_fmp_param fn'` >> fs[OPTION_TO_LIST_def]
QED

(* The guard's addition at 39: at a target entry of the relation
   up to 38 every parameter the function reads is in range.  One case, for the
   context entry too: fmp_stretch_entry bounds the number of user parameters by
   the values, strictly under form 38 g's own flag.  The step, by
   fmp_fn_pass_step_result, gives the indices: PARAM by
   fmp_lower_function_canonical_param_prefix, canonical_user_param_index and
   fmp_lower_function_user_param_count, FMP_PARAM by
   fmp_lower_function_fmp_param. *)
Theorem stretch_entry_params_in_range:
  fn_pass_step rpolicy (EL 37 o2_fn_passes) observed sp (form 37 g) out /\
  out.fpo_function = form 38 g /\
  fmp_stretch_entry D X vs vs' fmp eom
    sm lo stk PG G tn pr fl (form 37 g) (form 38 g) ei s u ==>
  make_ssa_params_in_range (form 38 g) u
Proof
  pure_rewrite_tac[pass_at] >> strip_tac >>
  drule fmp_fn_pass_step_result >> simp[] >> strip_tac >>
  drule fmp_lower_function_user_param_count >> simp[] >> strip_tac >>
  `LENGTH (fn_user_param_insts (form 38 g)) <= LENGTH u.vs_params /\
   (fmp_sig_flag (\sig. sig.fms_has_fmp_param) (form 38 g) ==>
    LENGTH (fn_user_param_insts (form 38 g)) < LENGTH u.vs_params)` by
    fs[fmp_stretch_entry_def, LET_THM] >>
  simp[make_ssa_params_in_range_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `param.inst_opcode = PARAM`
  >- (`canonical_param_prefix (form 38 g)` by
        metis_tac[fmpStepContractTheory.fmp_lower_function_canonical_param_prefix] >>
      drule_all canonical_user_param_index >> strip_tac >>
      `w2n idx <= j` by gvs[w2n_n2w, MOD_LESS_EQ] >> decide_tac) >>
  `param.inst_opcode = FMP_PARAM` by fs[] >>
  drule_all fmp_lower_function_fmp_param >> strip_tac >>
  `w2n idx <= LENGTH (fn_user_param_insts (form 38 g))` by
    gvs[w2n_n2w, MOD_LESS_EQ] >>
  fs[] >> decide_tac
QED

Triviality stretch_bo_pass:
  fn_pass_step rpolicy (CFP_Simple VP_BranchOptimization) observed sp f out ==>
  ?live. branch_opt_function_supply live sp f = (out.fpo_function,out.fpo_supply)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs()] >>
  strip_tac >> gvs[fn_pass_output_def] >> metis_tac[]
QED

Triviality stretch_bo_prefix:
  bo_block_rewrite f vars bb tb /\ get_instruction bb n = SOME i /\
  (n + 1 < LENGTH bb.bb_instructions \/ ~is_terminator i.inst_opcode) ==>
  get_instruction tb n = SOME i
Proof
  simp[bo_block_rewrite_def, get_instruction_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  `n < LENGTH (FRONT bb.bb_instructions)` by
    (Cases_on `n + 1 < LENGTH bb.bb_instructions` >-
       (simp[listTheory.LENGTH_FRONT] >> decide_tac) >>
     `n = LENGTH bb.bb_instructions - 1` by decide_tac >>
     `EL n bb.bb_instructions = LAST bb.bb_instructions` by
       fs[LAST_EL, PRE_SUB1, NULL_EQ] >>
     gvs[is_terminator_def]) >>
  simp[EL_APPEND1, EL_FRONT]
QED

Triviality stretch_bo_jnz:
  inst.inst_opcode = JNZ /\ inst.inst_operands = [op; Label yes; Label no] /\
  eval_operand op u = SOME x /\
  eval_operand inverted v = SOME (bool_to_word (x = 0w)) /\ state_equiv vars u v ==>
  result_equiv vars (step_inst k X inst u)
    (step_inst k X (inst with inst_operands := [inverted; Label no; Label yes]) v)
Proof
  strip_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  Cases_on `x = 0w` >>
  fs[bool_to_word_def, jump_to_def, result_equiv_def, state_equiv_def,
     execution_equiv_def, execution_frame_def, lookup_var_def]
QED

Triviality stretch_bo_jnz_remove:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
  (!i x. MEM i (fn_insts f) /\ MEM (Var x) i.inst_operands ==> x NOTIN vars) /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f (bo_iszero_fact f) u /\ state_equiv vars u v /\
  get_instruction bb u.vs_inst_idx = SOME i /\
  i.inst_opcode = JNZ /\ i.inst_operands = [Var c; Label yes; Label no] /\
  dfg_get_def (dfg_build_function f) c = SOME iz /\ iz.inst_opcode = ISZERO ==>
  result_equiv vars (step_inst k X i u)
    (step_inst k X (i with inst_operands := [HD iz.inst_operands; Label no; Label yes]) v)
Proof
  strip_tac >>
  `MEM i (fn_insts f)` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[MEM_fn_insts, lookup_block_MEM, EL_MEM]) >>
  `MEM iz (fn_insts f)` by metis_tac[dfg_build_function_correct] >>
  `inst_wf iz` by metis_tac[fn_insts_mem_block, fn_inst_wf_def] >>
  `?op. iz.inst_operands = [op]` by
    (qpat_x_assum `inst_wf iz` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `bo_related_boundary f vars u` by
    metis_tac[bo_related_boundary_def, state_equiv_refl] >>
  `c NOTIN vars /\ (!x. op = Var x ==> x NOTIN vars)` by metis_tac[MEM] >>
  `?x. eval_operand op u = SOME x /\ lookup_var c u = SOME (bool_to_word (x = 0w))` by
    (irule bo_related_boundary_jnz >>
     qexistsl_tac [`bb`, `f`, `iz`, `i`] >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  `eval_operand op v = eval_operand op u` by metis_tac[eval_operand_equiv] >>
  `state_equiv vars v u` by metis_tac[state_equiv_sym] >>
  `(i with inst_operands := [Var c; Label yes; Label no]) = i` by
    simp[instruction_component_equality] >>
  `result_equiv vars
    (step_inst k X (i with inst_operands := [op; Label no; Label yes]) v)
    (step_inst k X i u)` by
    (mp_tac (Q.INST [`inst` |-> `i with inst_operands := [op; Label no; Label yes]`,
       `inverted` |-> `Var c`, `u` |-> `v`, `v` |-> `u`,
       `yes` |-> `no`, `no` |-> `yes`] stretch_bo_jnz) >>
     simp[eval_operand_def]) >>
  simp[Once result_equiv_sym]
QED

Triviality stretch_bo_source_operand:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f (bo_iszero_fact f) u /\
  get_instruction bb u.vs_inst_idx = SOME i /\ i.inst_opcode <> PHI /\
  MEM (Var x) i.inst_operands ==>
  ?w. lookup_var x u = SOME w
Proof
  strip_tac >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  fs[boundary_state_def, fn_boundary_def, get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `!b. lookup_block _ _ = SOME b ==> _` (qspec_then `bb` mp_tac) >>
  gvs[] >> strip_tac >> drule_all boundary_pred_operand >>
  Cases_on `lookup_var x u` >> simp[]
QED

Triviality stretch_bo_match_inst:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
  (!i x. MEM i (fn_insts f) /\ MEM (Var x) i.inst_operands ==> x NOTIN vars) /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f (bo_iszero_fact f) u /\ state_equiv vars u v /\
  bo_block_rewrite f vars bb tb /\ get_instruction bb u.vs_inst_idx = SOME i ==>
  ?v' j. RTC (quiet_step X tb) v v' /\ get_instruction tb v'.vs_inst_idx = SOME j /\
        j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id /\
        (i.inst_opcode <> JNZ ==> v' = v /\ j = i) /\
        !k. result_equiv vars (step_inst k X i u) (step_inst k X j v')
Proof
  strip_tac >>
  `v.vs_inst_idx = u.vs_inst_idx` by fs[state_equiv_def] >>
  Cases_on `get_instruction tb v.vs_inst_idx = SOME i`
  >- (qexistsl_tac [`v`, `i`] >> simp[RTC_REFL] >> gen_tac >>
      irule step_inst_result_equiv_full >> simp[] >>
      `MEM i (fn_insts f)` by
        (fs[get_instruction_def, AllCaseEqs()] >>
         metis_tac[MEM_fn_insts, lookup_block_MEM, EL_MEM]) >>
      metis_tac[]) >>
  `~(u.vs_inst_idx + 1 < LENGTH bb.bb_instructions)` by metis_tac[stretch_bo_prefix] >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `bb.bb_instructions <> []` by (strip_tac >> gvs[]) >>
  `u.vs_inst_idx = LENGTH (FRONT bb.bb_instructions)` by
    (simp[listTheory.LENGTH_FRONT] >> decide_tac) >>
  `i = LAST bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs(), listTheory.LENGTH_FRONT, LAST_EL, PRE_SUB1] >>
  qpat_x_assum `bo_block_rewrite _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC[bo_block_rewrite_def] >>
  qpat_x_assum `i = LAST _` (fn th => PURE_ONCE_REWRITE_TAC [SYM th]) >>
  strip_tac >> gvs[]
  >- (qabbrev_tac `j = i with inst_operands := [HD prev.inst_operands; Label no; Label yes]` >>
      qexistsl_tac [`v`, `j`] >>
      simp[RTC_REFL, get_instruction_def, EL_APPEND2, Abbr `j`] >>
      metis_tac[stretch_bo_jnz_remove]) >>
  rename1 `i.inst_operands = [Var cond; Label yes; Label no]` >>
  qabbrev_tac `j = i with inst_operands := [Var tmp; Label no; Label yes]` >>
  `?x. lookup_var cond u = SOME x` by
    (irule stretch_bo_source_operand >> qexistsl_tac [`bb`, `f`, `i`] >> simp[]) >>
  `cond NOTIN vars` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[MEM_fn_insts, lookup_block_MEM, EL_MEM, MEM]) >>
  `get_instruction (bb with bb_instructions := FRONT bb.bb_instructions ++
    [<|inst_id := id; inst_opcode := ISZERO;
       inst_operands := [Var cond]; inst_outputs := [tmp];
       inst_error_msg := NONE; inst_alloc_pin := NONE|>; j]) v.vs_inst_idx =
    SOME <|inst_id := id; inst_opcode := ISZERO;
           inst_operands := [Var cond]; inst_outputs := [tmp];
       inst_error_msg := NONE; inst_alloc_pin := NONE|>` by
    simp[get_instruction_def, EL_APPEND2] >>
  `!inst c yes no u v vars tmp x tb id X.
    inst.inst_opcode = JNZ /\ inst.inst_operands = [Var c; Label yes; Label no] /\
    state_equiv vars u v /\ c NOTIN vars /\ tmp IN vars /\
    lookup_var c u = SOME x /\
    get_instruction tb v.vs_inst_idx =
      SOME <|inst_id := id; inst_opcode := ISZERO;
             inst_operands := [Var c]; inst_outputs := [tmp];
             inst_error_msg := NONE; inst_alloc_pin := NONE|> ==>
    ?v'. quiet_step X tb v v' /\ v'.vs_inst_idx = SUC v.vs_inst_idx /\
         (!k. result_equiv vars (step_inst k X inst u)
           (step_inst k X (inst with inst_operands := [Var tmp; Label no; Label yes]) v'))` by
    (rpt (pop_assum kall_tac) >> rpt gen_tac >>
     strip_tac >>
     `lookup_var c v = SOME x` by metis_tac[state_equiv_def, execution_equiv_def] >>
     qabbrev_tac `w = update_var tmp (bool_to_word (x = 0w)) v` >>
     qexists_tac `w with vs_inst_idx := SUC v.vs_inst_idx` >> simp[] >>
     conj_tac
     >- (simp[quiet_step_def, is_terminator_def] >>
         qexistsl_tac [`0`, `w`] >>
         simp[step_inst_non_invoke, step_inst_base_ISZERO, exec_pure1_def,
              eval_operand_def, Abbr `w`]) >>
     gen_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def,
          Abbr `w`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     Cases_on `x = 0w` >>
     fs[bool_to_word_def, jump_to_def, result_equiv_def, state_equiv_def,
        execution_equiv_def, execution_frame_def, lookup_var_def, FLOOKUP_UPDATE] >>
     metis_tac[]) >>
  pop_assum drule_all >>
  disch_then (qspec_then `X` (qx_choose_then `next` strip_assume_tac)) >>
  qexistsl_tac [`next`, `j`] >>
  simp[RTC_SINGLE, get_instruction_def, EL_APPEND2, Abbr `j`]
QED

Triviality stretch_boundary_exit:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f Q u /\
  get_instruction bb u.vs_inst_idx = SOME i /\ is_terminator i.inst_opcode /\
  step_inst k X i u = OK w /\ ~w.vs_halted /\
  (!s t. s.vs_labels = t.vs_labels /\ (!x. lookup_var x s = lookup_var x t) ==>
    !x. Q x s <=> Q x t) ==>
  boundary_state f Q w
Proof
  strip_tac >>
  `MEM bb f.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions` by
    metis_tac[wf_function_bb_well_formed, fn_inst_wf_def, EVERY_MEM] >>
  `exec_block k X bb u = OK w` by simp[Once exec_block_def] >>
  `w.vs_inst_idx = 0 /\ w.vs_labels = u.vs_labels /\
   (!x. lookup_var x w = lookup_var x u)` by
    metis_tac[exec_block_OK_inst_idx_0, step_inst_preserves_labels_always,
              step_terminator_preserves_vars] >>
  fs[get_instruction_def, AllCaseEqs(), boundary_state_def, fn_boundary_def] >>
  `fn_cfg_edge f u.vs_current_bb w.vs_current_bb` by
    (irule (Q.INST [`st` |-> `u`, `st'` |-> `w`] sue_terminator_cfg_edge) >> simp[] >>
     qexistsl_tac [`bb`, `X`, `k`, `u.vs_inst_idx`] >> simp[]) >>
  conj_tac >- metis_tac[fn_reachable_step] >>
  gen_tac >> strip_tac >>
  simp[boundary_pred_def, prefix_pred_def] >>
  `dom_pred f w.vs_current_bb (\x. IS_SOME (lookup_var x u) /\ Q x u)` by
    (irule boundary_pred_exit >> simp[] >> qexistsl_tac [`bb`, `u.vs_inst_idx`] >>
     simp[] >> metis_tac[]) >>
  `!x. Q x w <=> Q x u` by metis_tac[] >>
  drule lookup_block_label >> simp[dom_pred_def] >> fs[dom_pred_def] >> metis_tac[]
QED

Triviality stretch_boundary_visit:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ fn_local_fact f Q /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f Q u /\
  get_instruction bb u.vs_inst_idx = SOME i /\ ~is_terminator i.inst_opcode /\
  step_inst k X i u = OK w ==>
  lookup_block w.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f Q (w with vs_inst_idx := SUC u.vs_inst_idx)
Proof
  strip_tac >>
  `w.vs_current_bb = u.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  simp[] >> irule boundary_state_step >>
  fs[get_instruction_def, AllCaseEqs()] >>
  metis_tac[step_inst_ok_imp_not_phi]
QED

Triviality stretch_bo_gas_kept:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ f'.fn_name = f.fn_name /\
  (!i x. MEM i (fn_insts f) /\ MEM (Var x) i.inst_operands ==> x NOTIN vars) /\
  LIST_REL (bo_block_rewrite f vars) f.fn_blocks f'.fn_blocks ==>
  ?Rs. gas_kept X f f' (\u v. boundary_state f (bo_iszero_fact f) u /\ state_equiv vars u v) Rs
Proof
  strip_tac >>
  `fn_local_fact f (bo_iszero_fact f)` by simp[bo_iszero_local_fact] >>
  qexists_tac `\bb tb u v. lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
    bo_block_rewrite f vars bb tb /\ boundary_state f (bo_iszero_fact f) u /\
    state_equiv vars u v` >>
  simp[gas_kept_def] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `MEM bb f.fn_blocks /\ v.vs_current_bb = u.vs_current_bb` by
        metis_tac[lookup_block_MEM, state_equiv_def] >>
      `?tb. lookup_block v.vs_current_bb f'.fn_blocks = SOME tb /\
       bo_block_rewrite f vars bb tb` by metis_tac[lookup_block_LIST_REL, bo_block_rewrite_label] >>
      drule bo_rewrite_phi_prefix >> strip_tac >>
      `EVERY (\i. i.inst_opcode = PHI ==>
         !x. MEM (Var x) i.inst_operands ==> x NOTIN vars) bb.bb_instructions` by
        (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
      drule_all eval_phis_state_equiv >> strip_tac >>
      rename1 `eval_phis v bb.bb_instructions = OK phase` >>
      `eval_phis v tb.bb_instructions = eval_phis v bb.bb_instructions` by
        metis_tac[eval_phis_same_phi_prefix] >>
      `p.vs_current_bb = u.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
      qexistsl_tac [`tb`, `phase`] >> simp[state_equiv_inst_idx] >>
      metis_tac[boundary_state_phis, bo_iszero_local_fact]) >>
  rpt gen_tac
  >- (strip_tac >> fs[quiet_step_def] >>
      drule_all stretch_bo_match_inst >>
      disch_then (qspec_then `X` strip_assume_tac) >>
      `i.inst_opcode <> JNZ` by (strip_tac >> gvs[is_terminator_def]) >>
      gvs[] >>
      first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
      Cases_on `step_inst k X i v` >> simp[result_equiv_def] >>
      strip_tac >> rename1 `step_inst k X i v = OK t` >>
      qexists_tac `t with vs_inst_idx := SUC v.vs_inst_idx` >>
      `u.vs_inst_idx = v.vs_inst_idx` by fs[state_equiv_def] >>
      drule_all stretch_boundary_visit >> strip_tac >>
      simp[state_equiv_inst_idx] >> irule RTC_SINGLE >>
      simp[quiet_step_def] >> metis_tac[]) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all stretch_bo_match_inst >>
  disch_then (qspec_then `X` (qx_choosel_then [`t`, `j`] strip_assume_tac)) >>
  qexistsl_tac [`t`, `j`] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      `i.inst_operands = Label nm :: ops` by fs[decode_invoke_def, AllCaseEqs()] >>
      `MEM i (fn_insts f)` by
        (fs[get_instruction_def, AllCaseEqs()] >>
         metis_tac[MEM_fn_insts, lookup_block_MEM, EL_MEM]) >>
      `!x. MEM (Var x) ops ==> x NOTIN vars` by metis_tac[MEM] >>
      metis_tac[eval_operands_state_equiv, setup_callee_state_equiv]) >>
  gen_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  Cases_on `step_inst k X i u` >> Cases_on `step_inst k X j t` >>
  simp[result_equiv_def] >> strip_tac >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (`!u0 u1. u0.vs_labels = u1.vs_labels /\ (!x. lookup_var x u0 = lookup_var x u1) ==>
             !x. bo_iszero_fact f x u0 <=> bo_iszero_fact f x u1` by
        (rpt strip_tac >> simp[bo_iszero_fact_def] >>
         `!op. eval_operand op u0 = eval_operand op u1` by (Cases >> simp[eval_operand_def]) >>
         simp[]) >>
      conj_tac >- metis_tac[state_equiv_halted] >>
      strip_tac >> drule_all_then ACCEPT_TAC stretch_boundary_exit) >>
  `i.inst_opcode <> JNZ` by (strip_tac >> gvs[is_terminator_def]) >>
  gvs[] >> `u.vs_inst_idx = t.vs_inst_idx` by fs[state_equiv_def] >>
  metis_tac[state_equiv_inst_idx, stretch_boundary_visit]
QED

(* PLACEHOLDERS: PhiElimination at 40 and 51 and AssignElimination at 52 and
   54, one text each with the positions free, as mid_ru45_fixed_filling is.
   Of the row they ask only what the landed run text asks beside the shape:
   phi_elim_pass_correct asks wf_ssa (R8) and fn_pseudos_prefix (R10),
   assign_elim_pin_fn_bisim_fuel wf_ssa. *)
fun mid_keep_free pass own =
  let val (hyps, rel) = dest_imp ``
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form q g).ctx_functions = SOME (form q g) /\
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
  fn_pass_step rpolicy (CFP_Simple ^pass) observed sp (form q g) out /\
  out.fpo_function = form p g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form q g) (form q g) /\
  wf_ssa (form q g) /\
  fn_calls_within (\h. list_precedes h g names) (form q g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form q g).ctx_functions /\
  (!s. Guard (stretch_ctx C form q g) (form q g) s ==>
       ctx_labels_bound (stretch_ctx C form q g) s.vs_labels) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form q g) (stretch_ctx C form p g)
    (form q g) (form p g)``
  in mk_imp (list_mk_conj (strip_conj hyps @ own), rel) end;

Triviality mid_ae_run_pair:
  !fuel X f root s t.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f root /\
    EVERY o2_label_positions_ok (fn_insts f) /\
    state_equiv (FDOM (assign_elim_copy f)) s t /\
    (!i z. enters_block f s z /\ active_inst f i z ==> frame_reach X f root i z) ==>
    result_equiv (FDOM (assign_elim_copy f))
      (run_blocks fuel X f s) (run_blocks fuel X (assign_elim_function f) t)
Proof
  Induct >- simp[run_blocks_def,result_equiv_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  ONCE_REWRITE_TAC[run_blocks_unfold] >>
  PURE_REWRITE_TAC[assign_elim_pin_lookup,GSYM (ASSUME ``s.vs_current_bb = t.vs_current_bb``)] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >>
  simp[result_equiv_def] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  qabbrev_tac `tb = bb with bb_instructions :=
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) bb.bb_instructions)` >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `!i. MEM i bb.bb_instructions ==> o2_label_positions_ok i` by
    (fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `eval_phis t tb.bb_instructions = eval_phis t bb.bb_instructions` by
    (simp[Abbr `tb`] >> metis_tac[pin_phi_prefix,
       passTransformProofsTheory.ao_main_block_nonphi_suffix]) >>
  `EVERY (\i. i.inst_opcode = PHI ==>
     !x. MEM (Var x) i.inst_operands ==> x NOTIN FDOM (assign_elim_copy f))
       bb.bb_instructions` by (simp[EVERY_MEM] >> metis_tac[assign_elim_phi_operand_kept]) >>
  simp[GSYM markerTheory.Abbrev_def] >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >| [ALL_TAC,
      `?e. eval_phis t bb.bb_instructions = Error e` by
        (qspecl_then [`t`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
         metis_tac[eval_phis_state_equiv,state_equiv_sym,exec_result_distinct]) >>
      fs[run_block_def,result_equiv_def]] >>
  rename1 `eval_phis s bb.bb_instructions = OK phase` >>
  mp_tac (Q.INST [`C` |-> `X`,`s0` |-> `root`,`u` |-> `phase`,`fuel` |-> `fuel`]
    ae_entered_block_visits) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`tb'`,`phase'`] strip_assume_tac) >>
  `tb' = tb` by
    (qpat_x_assum `lookup_block t.vs_current_bb _ = SOME tb'` mp_tac >>
     PURE_REWRITE_TAC[assign_elim_pin_lookup,GSYM (ASSUME ``s.vs_current_bb = t.vs_current_bb``)] >>
     simp[Abbr `tb`]) >>
  gvs[] >>
  Cases_on `run_block fuel X bb s` >>
  Cases_on `run_block fuel X tb t` >>
  fs[lift_result_def,result_equiv_def] >>
  rename1 `run_block fuel X bb s = OK u` >>
  rename1 `run_block fuel X tb t = OK v` >>
  `u.vs_inst_idx = 0 /\ v.vs_inst_idx = 0 /\ ~u.vs_halted /\ ~v.vs_halted` by
    metis_tac[run_block_OK_inst_idx_0,run_block_OK_not_halted] >>
  `state_equiv (FDOM (assign_elim_copy f)) u v` by fs[state_equiv_def] >>
  simp[] >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Overload ae_block_entry[local] = ``\X f root u v.
  state_equiv (FDOM (assign_elim_copy f)) u v /\
  (!i z. enters_block f u z /\ active_inst f i z ==> frame_reach X f root i z)``

Overload ae_block_tail[local] = ``\X f root bb tb u v.
  MEM bb f.fn_blocks /\ bb.bb_label = u.vs_current_bb /\
  EVERY (\i. i.inst_opcode <> PHI) (DROP u.vs_inst_idx bb.bb_instructions) /\
  DROP v.vs_inst_idx tb.bb_instructions =
     FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
          (DROP u.vs_inst_idx bb.bb_instructions)) /\
  (!i. get_instruction bb u.vs_inst_idx = SOME i ==> frame_reach X f root i u) /\
  state_equiv (FDOM (assign_elim_copy f)) u (v with vs_inst_idx := u.vs_inst_idx)``

Triviality ae_tail_source:
  ae_block_tail X f root bb tb u v /\ get_instruction bb u.vs_inst_idx = SOME i ==>
  DROP u.vs_inst_idx bb.bb_instructions = i :: DROP (SUC u.vs_inst_idx) bb.bb_instructions /\
  i.inst_opcode <> PHI /\ MEM i (fn_insts f) /\ frame_reach X f root i u
Proof
  strip_tac >> fs[] >>
  `DROP u.vs_inst_idx bb.bb_instructions = i :: DROP (SUC u.vs_inst_idx) bb.bb_instructions` by
    fs[get_instruction_def,DROP_CONS_EL] >>
  fs[] >>
  `MEM i bb.bb_instructions` by
    (qpat_x_assum `get_instruction _ _ = _` mp_tac >> simp[get_instruction_def,AllCaseEqs()] >>
     metis_tac[EL_MEM]) >>
  metis_tac[MEM_fn_insts]
QED

Triviality ae_tail_next:
  ae_block_tail X f root bb tb u v /\ get_instruction bb u.vs_inst_idx = SOME i /\
  ~is_terminator i.inst_opcode /\ step_inst k X i u = OK w /\
  DROP v'.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
             (DROP (SUC u.vs_inst_idx) bb.bb_instructions)) /\
  state_equiv (FDOM (assign_elim_copy f)) w (v' with vs_inst_idx := w.vs_inst_idx) ==>
  ae_block_tail X f root bb tb (w with vs_inst_idx := SUC u.vs_inst_idx) v'
Proof
  strip_tac >> drule_all ae_tail_source >> strip_tac >>
  `w.vs_current_bb = u.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  fs[] >> conj_tac
  >- (rpt strip_tac >>
      `active_inst f i' (w with vs_inst_idx := SUC u.vs_inst_idx)` suffices_by
        metis_tac[cj 2 frame_reach_rules] >>
      simp[active_inst_def] >> qexists_tac `bb` >> fs[get_instruction_def]) >>
  fs[state_equiv_def,execution_equiv_def,lookup_var_def]
QED

Triviality ae_tail_enter:
  wf_function f /\ fn_inst_wf f /\ ae_block_entry X f root u v /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  eval_phis u bb.bb_instructions = OK p ==>
  ?tb q. lookup_block v.vs_current_bb (assign_elim_function f).fn_blocks = SOME tb /\
         eval_phis v tb.bb_instructions = OK q /\
         ae_block_tail X f root bb tb
           (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
           (q with vs_inst_idx := phi_prefix_length tb.bb_instructions)
Proof
  strip_tac >> fs[] >>
  `u.vs_current_bb = v.vs_current_bb` by fs[state_equiv_def] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = u.vs_current_bb` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  drule passTransformProofsTheory.ao_main_block_nonphi_suffix >> strip_tac >>
  qabbrev_tac `tb = bb with bb_instructions :=
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) bb.bb_instructions)` >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions /\
   DROP (phi_prefix_length bb.bb_instructions) tb.bb_instructions =
     FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
       (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) /\
   eval_phis v tb.bb_instructions = eval_phis v bb.bb_instructions` by
    (simp[Abbr `tb`] >> metis_tac[pin_phi_prefix]) >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==>
    x NOTIN FDOM (assign_elim_copy f)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[assign_elim_phi_operand_kept]) >>
  drule_all eval_phis_state_equiv >> disch_then (qx_choose_then `q` strip_assume_tac) >>
  `p.vs_current_bb = u.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  qexistsl_tac [`tb`,`q`] >>
  PURE_REWRITE_TAC[assign_elim_pin_lookup,GSYM (ASSUME ``u.vs_current_bb = v.vs_current_bb``)] >>
  simp[state_equiv_inst_idx] >> rpt strip_tac >> first_x_assum irule >>
  simp[enters_block_def,active_inst_def] >>
  qexists_tac `bb` >> fs[get_instruction_def]
QED

Triviality ae_tail_invoke:
  wf_function f /\ wf_ssa f /\ fn_entry_state f root /\ frame_reach X f root i u /\
  state_equiv (FDOM (assign_elim_copy f)) u (v with vs_inst_idx := u.vs_inst_idx) /\
  decode_invoke i = SOME (nm,ops) /\ i.inst_opcode = INVOKE /\
  eval_operands ops u = SOME args ==>
  ?ops'. decode_invoke (subst_operands_map (assign_elim_copies f) i) = SOME (nm,ops') /\
         eval_operands ops' v = SOME args /\
         setup_callee callee args v = setup_callee callee args u
Proof
  strip_tac >>
  `i.inst_operands = Label nm :: ops` by
    (qpat_x_assum `decode_invoke _ = _` mp_tac >> simp[decode_invoke_def,AllCaseEqs()]) >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `!op. MEM op ops ==>
    eval_operand (subst_op_map (assign_elim_copies f) op) u = eval_operand op u /\
    (!w. subst_op_map (assign_elim_copies f) op = Var w ==> w NOTIN FDOM (assign_elim_copy f))` by
    (`i.inst_opcode <> PHI` by simp[] >>
     rpt strip_tac >> metis_tac[assign_elim_frame_subst_operand,MEM]) >>
  qabbrev_tac `ops' = MAP (subst_op_map (assign_elim_copies f)) ops` >>
  `eval_operands ops' u = SOME args` by
    (`eval_operands ops' u = eval_operands ops u` suffices_by simp[] >>
     irule eval_operands_match >> simp[Abbr `ops'`,EL_MAP] >> metis_tac[EL_MEM]) >>
  `!w. MEM (Var w) ops' ==> w NOTIN FDOM (assign_elim_copy f)` by
    (simp[Abbr `ops'`,MEM_MAP] >> metis_tac[]) >>
  `eval_operands ops' (v with vs_inst_idx := u.vs_inst_idx) = SOME args` by
    metis_tac[eval_operands_state_equiv] >>
  `setup_callee callee args u = setup_callee callee args (v with vs_inst_idx := u.vs_inst_idx)` by
    metis_tac[setup_callee_state_equiv] >>
  qexists_tac `ops'` >>
  fs[decode_invoke_def,subst_operands_map_def,subst_op_map_def,
     Abbr `ops'`,eval_ops_inst_idx,inv_setup_callee_index]
QED

Triviality ae_tail_kept:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f root /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  ae_block_tail X f root bb tb u v /\ get_instruction bb u.vs_inst_idx = SOME i /\
  ~is_forwardable_assign (phi_used_vars f) i ==>
  get_instruction tb v.vs_inst_idx = SOME (subst_operands_map (assign_elim_copies f) i) /\
  !k. case step_inst k X i u of
    OK w => ?w'. step_inst k X (subst_operands_map (assign_elim_copies f) i) v = OK w' /\
      if is_terminator i.inst_opcode then
        w'.vs_halted = w.vs_halted /\ (~w.vs_halted ==> ae_block_entry X f root w w')
      else ae_block_tail X f root bb tb (w with vs_inst_idx := SUC u.vs_inst_idx)
                  (w' with vs_inst_idx := SUC v.vs_inst_idx)
  | Halt _ => ?w'. step_inst k X (subst_operands_map (assign_elim_copies f) i) v = Halt w'
  | IntRet _ _ => ?ir w'. step_inst k X (subst_operands_map (assign_elim_copies f) i) v = IntRet ir w'
  | _ => T
Proof
  strip_tac >> drule_all ae_tail_source >> strip_tac >>
  qabbrev_tac `j = subst_operands_map (assign_elim_copies f) i` >>
  `get_instruction tb v.vs_inst_idx = SOME j /\
   DROP (SUC v.vs_inst_idx) tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
             (DROP (SUC u.vs_inst_idx) bb.bb_instructions))` by
    (irule get_instruction_drop >> fs[assign_elim_inst_def,Abbr `j`]) >>
  simp[] >> gen_tac >>
  mp_tac (Q.INST [`C` |-> `X`,`s0` |-> `root`,`s` |-> `u`,`t` |-> `v`,
                  `fuel` |-> `k`] ae_reached_visit_step) >>
  impl_tac >- fs[EVERY_MEM] >>
  simp[GSYM markerTheory.Abbrev_def] >>
  Cases_on `step_inst k X i u` >> Cases_on `step_inst k X j v` >>
  simp[lift_result_def] >> strip_tac >>
  rename1 `step_inst k X i u = OK w` >>
  rename1 `step_inst k X j v = OK w'` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (`w'.vs_halted = w.vs_halted` by fs[state_equiv_def,execution_equiv_def,execution_frame_def] >>
      simp[] >> strip_tac >>
      `is_terminator j.inst_opcode` by simp[Abbr `j`,subst_operands_map_def] >>
      `exec_block k X bb u = OK w /\ exec_block k X tb v = OK w'` by
        (conj_tac >> simp[Once exec_block_def]) >>
      `w.vs_inst_idx = 0 /\ w'.vs_inst_idx = 0` by metis_tac[exec_block_OK_inst_idx_0] >>
      conj_tac >- fs[state_equiv_def] >>
      metis_tac[cj 3 frame_reach_rules]) >>
  mp_tac (Q.INST [`v'` |-> `w' with vs_inst_idx := SUC v.vs_inst_idx`] ae_tail_next) >> simp[]
QED

Theorem ae_gas_kept:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f root /\
  EVERY o2_label_positions_ok (fn_insts f) ==>
  gas_kept X f (assign_elim_function f) (ae_block_entry X f root) (ae_block_tail X f root)
Proof
  strip_tac >>
  `(assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def,passTransformTheory.function_map_transform_def] >>
  simp[gas_kept_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> mp_tac ae_tail_enter >> simp[]) >>
  rpt gen_tac
  >- (strip_tac >> fs[quiet_step_def] >>
      drule_all ae_tail_source >> strip_tac >>
      Cases_on `is_forwardable_assign (phi_used_vars f) i`
      >- (mp_tac (Q.INST [`C` |-> `X`,`s0` |-> `root`,`s` |-> `u`,`t` |-> `v`,
                          `fuel` |-> `k`] ae_reached_visit_step) >>
          impl_tac >- fs[EVERY_MEM] >> simp[] >> strip_tac >> gvs[] >>
          qexists_tac `v` >> simp[RTC_REFL] >>
          mp_tac (Q.INST [`v'` |-> `v`] ae_tail_next) >>
          fs[assign_elim_inst_def]) >>
      drule_all ae_tail_kept >> strip_tac >>
      first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `w'` strip_assume_tac) >>
      qexists_tac `w' with vs_inst_idx := SUC v.vs_inst_idx` >> simp[] >>
      irule RTC_SINGLE >> simp[quiet_step_def] >>
      qexistsl_tac [`k`,`w'`] >>
      simp[subst_operands_map_def]) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `~is_forwardable_assign (phi_used_vars f) i` by
    (strip_tac >> drule assign_elim_forwardable_shape >> strip_tac >> fs[is_terminator_def]) >>
  drule_all ae_tail_kept >> strip_tac >>
  qabbrev_tac `j = subst_operands_map (assign_elim_copies f) i` >>
  `j.inst_opcode = i.inst_opcode /\ j.inst_id = i.inst_id` by
    simp[Abbr `j`,subst_operands_map_def] >>
  qexistsl_tac [`v`,`j`] >> simp[RTC_REFL] >>
  conj_tac
  >- (rpt strip_tac >>
      `frame_reach X f root i u` by metis_tac[] >>
      mp_tac ae_tail_invoke >> simp[GSYM markerTheory.Abbrev_def] >>
      disch_then (qx_choose_then `mapped` strip_assume_tac) >>
      qexistsl_tac [`mapped`,`args`] >> simp[]) >>
  qpat_x_assum `!k. case step_inst k X i u of _ => _` mp_tac >>
  simp[]
QED

Triviality ae_mid_frame:
  execution_equiv vs u v ==> mid_frame_eq u v
Proof
  simp[execution_equiv_def,mid_frame_eq_def,execution_frame_def,
       fmp_prune_normalize_def,venom_state_component_equality]
QED

Triviality result_equiv_abort_fields:
  result_equiv vars r r' ==>
  lift_result (state_equiv vars) (execution_equiv vars)
    (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    r r'
Proof
  rewrite_tac[stateEquivProofsTheory.result_equiv_is_lift_result] >>
  mp_tac (Q.SPECL [`state_equiv vars`, `execution_equiv vars`, `execution_equiv vars`,
                   `state_equiv vars`, `execution_equiv vars`,
                   `\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`]
    passSimulationProofsTheory.lift_result_weaken_proof) >>
  simp[execution_equiv_def,stateFrameTheory.execution_frame_def]
QED

Triviality ae_replay_result:
  lift_result
    (\u v. v = u with vs_gas_readings := readings)
    (\u v. v = u with vs_gas_readings := readings)
    (\u v. v = u with vs_gas_readings := readings) r r0 /\
  lift_result (state_equiv vs) (execution_equiv vs) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests) r0 r' /\ (!u. r <> OK u) /\
  (!u. ((?ir. r = IntRet ir u) \/ r = Halt u) ==> u.vs_gas_readings = readings) ==>
  (terminates r <=> terminates r') /\ (terminates r ==> mid_res r r')
Proof
  Cases_on `r` >> Cases_on `r0` >> Cases_on `r'` >>
  simp[lift_result_def,terminates_def,mid_res_def] >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac ae_mid_frame >> fs[] >>
  fs[execution_equiv_def,execution_frame_def,venom_state_component_equality]
QED

Triviality ae_runs_padded:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ fn_entry_state f s /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s) s.vs_gas_readings rs) /\
  (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
           (?u. run_blocks fuel X f s = Halt u)) ==>
     DROP (gas_count_blocks fuel X f s) s.vs_gas_readings =
     DROP (gas_count_blocks fuel X f s) rs) ==>
  runs_rel mid_res (\fuel. run_blocks fuel X f s)
    (\fuel. run_blocks fuel X (assign_elim_function f) (s with vs_gas_readings := rs))
Proof
  strip_tac >> qabbrev_tac `r = s with vs_gas_readings := rs` >>
  `fn_entry_state f r` by fs[Abbr `r`,fn_entry_state_def] >>
  `!fuel. result_equiv (FDOM (assign_elim_copy f))
     (run_blocks fuel X f r) (run_blocks fuel X (assign_elim_function f) r)` by
    (gen_tac >> irule mid_ae_run_pair >> simp[state_equiv_refl] >>
     qexists_tac `r` >> metis_tac[cj 1 frame_reach_rules]) >>
  `!fuel. (terminates (run_blocks fuel X f s) <=>
           terminates (run_blocks fuel X (assign_elim_function f) r)) /\
    (terminates (run_blocks fuel X f s) ==>
      mid_res (run_blocks fuel X f s) (run_blocks fuel X (assign_elim_function f) r))` by
    (gen_tac >>
     `gas_prefix (LENGTH (gas_events_blocks fuel X f s)) rs =
      gas_prefix (LENGTH (gas_events_blocks fuel X f s)) s.vs_gas_readings` by
        metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`del` |-> `\e. F`]
          gas_event_pad_kept_prefix)] >>
     drule gas_blocks_prefix_result >> simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
     irule ae_replay_result >> simp[run_blocks_not_OK] >>
     qexistsl_tac [`run_blocks fuel X f r`,`DROP (LENGTH (gas_events_blocks fuel X f s)) rs`,
                   `FDOM (assign_elim_copy f)`] >>
     simp[result_equiv_abort_fields] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`fuel`,`X`,`f`,`s`] (cj 3 gas_count_suffix)) >>
     gvs[gas_count_suffix_def,gas_events_length] >> metis_tac[]) >>
  simp_tac bool_ss [runs_rel_def,GSYM markerTheory.Abbrev_def] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  rename1 `terminates (run_blocks fuel X (assign_elim_function f) r)` >>
  qexists_tac `fuel` >> metis_tac[]
QED

Theorem mid_ae_fixed_filling:
  ^(mid_keep_free ``VP_AssignElimination`` [])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form q g` >>
  qabbrev_tac `Y = stretch_ctx C form p g` >>
  qabbrev_tac `f = form q g` >>
  qabbrev_tac `h = form p g` >>
  qabbrev_tac `R = \k. list_precedes k g names` >>
  `h = assign_elim_function f` by
    gvs[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def] >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`,Abbr `X`,Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o1_fn_shape_at_def,fn_shape_ok_at_def,inst_shape_ok_at_def,EVERY_MEM] >>
  `fn_calls_within R h` by
    (fs[fn_calls_within_def,inst_calls_within_def,EVERY_MEM,Abbr `R`] >>
     rpt strip_tac >> rename1 `decode_invoke j = SOME (nm,ops)` >>
     `j.inst_operands = Label nm :: ops` by
       fs[decode_invoke_def,AllCaseEqs()] >>
     drule_all assign_elim_function_invoke_origin >> strip_tac >>
     rename1 `i.inst_operands = Label nm :: original` >>
     `decode_invoke i = SOME (nm,original)` by simp[decode_invoke_def] >>
     metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by
    (`MEM f X.ctx_functions` by metis_tac[lookup_function_MEM] >>
     fs[EVERY_MEM] >> rpt strip_tac >>
     drule assign_elim_output_inst >> strip_tac >>
     gvs[pin_kept_fields] >> metis_tac[]) >>
  irule mid_fn_rel_padded_bridge >> simp[] >>
  reverse conj_tac >- (qexists_tac `R` >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = l` by metis_tac[fn_entry_state_def,pin_entry_label,optionTheory.SOME_11] >>
  `s with <| vs_current_bb := l; vs_gas_readings := rs |> = s with vs_gas_readings := rs` by
    simp[venom_state_component_equality] >>
  `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  `ae_block_entry X f (s with vs_gas_readings := rs)
    (s with vs_gas_readings := rs)
    (s with <| vs_current_bb := l; vs_gas_readings := rs |>)` by
    (simp[state_equiv_refl] >> metis_tac[cj 1 frame_reach_rules]) >>
  `gas_kept X f (assign_elim_function f) (ae_block_entry X f (s with vs_gas_readings := rs))
      (ae_block_tail X f (s with vs_gas_readings := rs))` by metis_tac[ae_gas_kept] >>
  conj_tac >- (simp[] >> match_mp_tac ae_runs_padded >> simp[] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`f'` |-> `assign_elim_function f`,
                  `Rb` |-> `ae_block_entry X f (s with vs_gas_readings := rs)`,
                  `Rs` |-> `ae_block_tail X f (s with vs_gas_readings := rs)`] gas_kept_events) >>
  simp[state_equiv_refl] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality stretch_replay_same_fuel:
  (!fuel. lift_result (state_equiv vars) (execution_equiv vars)
      (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
      (run_blocks fuel X f (s with vs_gas_readings := rs))
                           (run_blocks fuel X h (s with vs_gas_readings := rs))) /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s) s.vs_gas_readings rs) /\
  (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
           (?u. run_blocks fuel X f s = Halt u)) ==>
       DROP (gas_count_blocks fuel X f s) s.vs_gas_readings =
       DROP (gas_count_blocks fuel X f s) rs) ==>
  runs_rel mid_res (\fuel. run_blocks fuel X f s)
                   (\fuel. run_blocks fuel X h (s with vs_gas_readings := rs))
Proof
  strip_tac >>
  `!fuel. (terminates (run_blocks fuel X f s) <=>
           terminates (run_blocks fuel X h (s with vs_gas_readings := rs))) /\
    (terminates (run_blocks fuel X f s) ==>
      mid_res (run_blocks fuel X f s) (run_blocks fuel X h (s with vs_gas_readings := rs)))` by
    (gen_tac >>
     `gas_prefix (LENGTH (gas_events_blocks fuel X f s)) rs =
      gas_prefix (LENGTH (gas_events_blocks fuel X f s)) s.vs_gas_readings` by
        fs[gas_event_pad_no_deletions] >>
     drule gas_blocks_prefix_result >> strip_tac >>
     irule ae_replay_result >> simp[run_blocks_not_OK] >>
     qexistsl_tac [`run_blocks fuel X f (s with vs_gas_readings := rs)`,
                  `DROP (LENGTH (gas_events_blocks fuel X f s)) rs`, `vars`] >>
     simp[] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`fuel`,`X`,`f`,`s`] (cj 3 gas_count_suffix)) >>
     gvs[gas_count_suffix_def, gas_events_length] >> metis_tac[]) >>
  simp[runs_rel_def] >> metis_tac[]
QED

Triviality stretch_replay_bisim_fuel:
  fn_bisim_fuel I f h /\ fn_bisim f h /\ fn_entry_state f s /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
    s.vs_gas_readings rs) /\
  (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
           (?u. run_blocks fuel X f s = Halt u)) ==>
    DROP (gas_count_blocks fuel X f s) s.vs_gas_readings =
    DROP (gas_count_blocks fuel X f s) rs) ==>
  runs_rel mid_res (\fuel. run_blocks fuel X f s)
    (\fuel. run_blocks fuel X h (s with vs_gas_readings := rs))
Proof
  strip_tac >> qabbrev_tac `t = s with vs_gas_readings := rs` >>
  `fn_entry_state f t` by fs[Abbr `t`,fn_entry_state_def] >>
  `!fuel. gas_prefix (LENGTH (gas_events_blocks fuel X f s)) rs =
    gas_prefix (LENGTH (gas_events_blocks fuel X f s)) s.vs_gas_readings` by
    fs[gas_event_pad_no_deletions] >>
  `!fuel fuel'. frame_result_rel (run_blocks fuel X f t) (run_blocks fuel' X h t) ==>
     (terminates (run_blocks fuel X f s) <=> terminates (run_blocks fuel' X h t)) /\
     (terminates (run_blocks fuel X f s) ==>
       mid_res (run_blocks fuel X f s) (run_blocks fuel' X h t))` by
    (rpt gen_tac >> strip_tac >>
     `result_equiv UNIV (run_blocks fuel X f t) (run_blocks fuel' X h t)` by
       metis_tac[makeSsaCurrentFnSameContextTheory.frame_result_rel_or_eq_result_equiv_univ] >>
     qpat_x_assum `!fuel. gas_prefix _ _ = _` (qspec_then `fuel` assume_tac) >>
     drule gas_blocks_prefix_result >> simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
     irule ae_replay_result >> simp[run_blocks_not_OK] >>
     qexistsl_tac [`run_blocks fuel X f t`,`DROP (LENGTH (gas_events_blocks fuel X f s)) rs`,`UNIV`] >>
     simp[result_equiv_abort_fields] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`fuel`,`X`,`f`,`s`] (cj 3 gas_count_suffix)) >>
     gvs[gas_count_suffix_def,gas_events_length] >> metis_tac[]) >>
  `!fuel. terminates (run_blocks fuel X f s) <=> terminates (run_blocks fuel X f t)` by
    (gen_tac >> qpat_x_assum `!fuel. gas_prefix _ _ = _` (qspec_then `fuel` assume_tac) >>
     drule gas_blocks_prefix_result >> simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
     Cases_on `run_blocks fuel X f s` >> Cases_on `run_blocks fuel X f t` >>
     gvs[lift_result_def,terminates_def]) >>
  fs[fn_bisim_fuel_def,fn_bisim_def] >>
  simp_tac bool_ss [runs_rel_def,GSYM markerTheory.Abbrev_def] >>
  conj_tac
  >- (rpt strip_tac >>
      `frame_result_rel (run_blocks fuel X f t) (run_blocks fuel X h t)` by metis_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >>
  rename1 `terminates (run_blocks target_fuel X h t)` >>
  `?fuel. frame_result_rel (run_blocks fuel X f t) (run_blocks target_fuel X h t)` by metis_tac[] >>
  metis_tac[]
QED

(* SimplifyCFG at 42: the O2 DJMP invariant gives forward same-fuel
   and backward variable-fuel simulation. *)
Theorem mid_scfg42_fixed_filling:
  ^(mid_keep 42 ``VP_SimplifyCFG`` [])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 41 g` >>
  qabbrev_tac `Y = stretch_ctx C form 42 g` >>
  qabbrev_tac `f = form 41 g` >>
  qabbrev_tac `h = form 42 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  `h = simplify_cfg_fn f` by metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_pass_step_function] >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    first_block_no_phi f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o1_fn_shape_at_def,fn_shape_ok_at_def,inst_shape_ok_at_def,EVERY_MEM] >>
  `o2_fn_row 41 f` by fs[o2_fn_row_djmp_inv_def] >>
  `ssa_weak f /\ scfg_djmp_inv F f` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
  `simplify_cfg_fn_ok f` by metis_tac[o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa] >>
  `fn_bisim_fuel I f h /\ fn_bisim f h` by metis_tac[o2ScfgDjumpStickyShapeTheory.simplify_cfg_djmp_bisim_o2] >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`,Abbr `X`,Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by
    metis_tac[o2_walk_step_memtop_absent,EVAL ``MEM (CFP_Simple VP_SimplifyCFG) o2_fn_passes``] >>
  `!nm. MEM nm (fn_invoke_targets h) ==> MEM nm (fn_invoke_targets f)` by
    gvs[fn_pass_step_def,introduces_no_invoke_edges_def,fn_invoke_targets_def,EVERY_MEM] >>
  `fn_calls_within R h` by
    (fs[fn_calls_within_def,inst_calls_within_def,EVERY_MEM] >>
     rpt strip_tac >> rename1 `decode_invoke j = SOME (nm,ops)` >>
     `MEM nm (fn_invoke_targets h)` by
       (simp[fn_invoke_targets_def,fcg_scan_function_def] >> metis_tac[ld_invoke_target_member]) >>
     `?i rest. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
        i.inst_operands = Label nm :: rest` by
       metis_tac[fn_invoke_targets_def,fcg_scan_function_def,fcgBridgeTheory.mem_get_invoke_targets] >>
     `decode_invoke i = SOME (nm,rest)` by simp[decode_invoke_def] >> metis_tac[]) >>
  `fn_entry_label h = fn_entry_label f` by metis_tac[fn_bisim_def] >>
  irule mid_fn_rel_padded_bridge >> simp[] >>
  reverse conj_tac >- (qexists_tac `R` >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = l` by metis_tac[fn_entry_state_def,optionTheory.SOME_11] >>
  `s with <|vs_current_bb := l; vs_gas_readings := rs |> = s with vs_gas_readings := rs` by
    simp[venom_state_component_equality] >>
  `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  simp[] >> conj_tac
  >- (irule stretch_replay_bisim_fuel >> rpt conj_tac >> metis_tac[]) >>
  `!fuel. gas_prefix (LENGTH (gas_events_blocks fuel X f s)) rs =
          gas_prefix (LENGTH (gas_events_blocks fuel X f s)) s.vs_gas_readings` by
    fs[gas_event_pad_no_deletions] >>
  `!fuel. ?extra. gas_events_blocks fuel X h (s with vs_gas_readings := rs) =
          gas_events_blocks fuel X f s ++ extra /\
     ((?ir u. run_blocks fuel X f (s with vs_gas_readings := rs) = IntRet ir u) \/
      (?u. run_blocks fuel X f (s with vs_gas_readings := rs) = Halt u) ==> extra = [])` by
    (gen_tac >>
     mp_tac (Q.INST [`ctx` |-> `X`,`n` |-> `fuel`,`local` |-> `F`,
                     `s` |-> `s with vs_gas_readings := rs`] o2ScfgGasEventsScratchTheory.scfg_fn_gas_events_same_fuel) >>
     impl_tac >- metis_tac[] >>
     `gas_events_blocks fuel X f (s with vs_gas_readings := rs) = gas_events_blocks fuel X f s` by
       metis_tac[gas_events_blocks_prefix_equal] >>
     strip_tac >> qexists_tac `extra` >>
     Cases_on `run_blocks fuel X f (s with vs_gas_readings := rs)` >> gvs[]) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      first_x_assum (qspec_then `fuel` strip_assume_tac) >>
      mp_tac (Q.INST [`C` |-> `X`,`fn` |-> `f`,`gs` |-> `rs`] gas_blocks_prefix_result) >>
      impl_tac >- first_assum MATCH_ACCEPT_TAC >> strip_tac >>
      Cases_on `run_blocks fuel X f (s with vs_gas_readings := rs)` >> gvs[lift_result_def]) >>
  metis_tac[]
QED

Triviality stretch_fixed_same_fuel:
  (!s rs. fn_entry_state f s /\ Guard X f s /\
     (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s) s.vs_gas_readings rs) ==>
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
       gas_events_blocks fuel X h (s with vs_gas_readings := rs) = gas_events_blocks fuel X f s) /\
     (!fuel. ?fuel' extra. gas_events_blocks fuel' X h (s with vs_gas_readings := rs) =
                        gas_events_blocks fuel X f s ++ extra)) /\
  (!s rs fuel. fn_entry_state f s /\ Guard X f s ==>
    lift_result (state_equiv vars) (execution_equiv vars)
      (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
      (run_blocks fuel X f (s with vs_gas_readings := rs))
                      (run_blocks fuel X h (s with vs_gas_readings := rs))) /\
  fn_entry_label h = fn_entry_label f /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h) /\
  EVERY (\g. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts g)) X.ctx_functions /\
  ctx_agree R X Y /\ fn_calls_within R h ==>
  mid_fn_rel Guard (\e. F) X Y f h
Proof
  strip_tac >>
  irule mid_fn_rel_padded_bridge >> simp[] >>
  reverse conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = l` by metis_tac[fn_entry_state_def, optionTheory.SOME_11] >>
  `s with <|vs_current_bb := l; vs_gas_readings := rs |> = s with vs_gas_readings := rs` by
    simp[venom_state_component_equality] >>
  `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  simp[] >> conj_tac
  >- (irule stretch_replay_same_fuel >> rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC >>
      qexists_tac `vars` >> simp[]) >>
  last_x_assum (qspecl_then [`s`, `rs`] mp_tac) >> simp[] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

(* MakeSSA at 39: make_ssa_presort_fn_bisim for the renaming, then
   make_ssa_order_run_blocks for the sort; the precondition by
   o2_make_ssa_input_precondition at 38.  Supplier of the supply fact: the
   stage's step clause, as at 48.  The parameter range is asked of the entry
   state, through the guard. *)
Theorem mid_ssa39_fixed_filling:
  ^(mid_keep 39 ``VP_MakeSSA`` [``ir_supply_inst_ok sp``,
     ``!s. Guard (stretch_ctx C form 38 g) (form 38 g) s ==>
           make_ssa_params_in_range (form 38 g) s``])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 38 g` >>
  qabbrev_tac `Y = stretch_ctx C form 39 g` >>
  qabbrev_tac `f = form 38 g` >>
  qabbrev_tac `h = form 39 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  drule o1ContractMakeSsaReplayTheory.make_ssa_pass_step_replay >> strip_tac >>
  `o2_fn_row 38 f` by fs[o2_fn_row_djmp_inv_def] >>
  `make_ssa_precondition f` by
    (irule firstRepeatMakeSsaRetainedTheory.o2_make_ssa_input_precondition >> simp[] >> metis_tac[]) >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`, Abbr `X`, Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by
    metis_tac[o2_walk_step_memtop_absent, EVAL ``MEM (CFP_Simple VP_MakeSSA) o2_fn_passes``] >>
  `!nm. MEM nm (fn_invoke_targets h) ==> MEM nm (fn_invoke_targets f)` by
    gvs[fn_pass_step_def, introduces_no_invoke_edges_def, fn_invoke_targets_def, EVERY_MEM] >>
  `fn_calls_within R h` by
    (fs[fn_calls_within_def, inst_calls_within_def, EVERY_MEM] >>
     rpt strip_tac >> rename1 `decode_invoke j = SOME (nm,ops)` >>
     `MEM nm (fn_invoke_targets h)` by
       (simp[fn_invoke_targets_def, fcg_scan_function_def] >> metis_tac[ld_invoke_target_member]) >>
     `?i rest. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
        i.inst_operands = Label nm :: rest` by
       metis_tac[fn_invoke_targets_def, fcg_scan_function_def, fcgBridgeTheory.mem_get_invoke_targets] >>
     `decode_invoke i = SOME (nm,rest)` by simp[decode_invoke_def] >> metis_tac[]) >>
  `fn_entry_label h = fn_entry_label f` by metis_tac[o1MakeSsaCfgTheory.make_ssa_current_fn_entry_label] >>
  irule stretch_fixed_same_fuel >> simp[] >> rpt conj_tac
  >- (qexists_tac `UNIV` >> rpt strip_tac >>
      `fn_entry_state f (s with vs_gas_readings := rs) /\
       make_ssa_params_in_range f (s with vs_gas_readings := rs)` by
        (fs[fn_entry_state_def, make_ssa_params_in_range_def] >> metis_tac[]) >>
      metis_tac[makeSsaCurrentFnSameContextTheory.make_ssa_current_fn_result_equiv, result_equiv_abort_fields])
  >- (rpt gen_tac >> strip_tac >> irule makeSsaCurrentFnSameContextTheory.make_ssa_current_fn_padded_events >>
      metis_tac[]) >>
  qexists_tac `R` >> simp[]
QED

(* SCCP at 41: both executions and events in the one context. *)
Theorem mid_sccp41_fixed_filling:
  ^(mid_keep 41 ``VP_SCCP`` [])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 40 g` >>
  qabbrev_tac `Y = stretch_ctx C form 41 g` >>
  qabbrev_tac `f = form 40 g` >>
  qabbrev_tac `h = form 41 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  `h = sccp_fn f` by metis_tac[o2RunStagesScratchTheory.sccp_pass_step_function] >>
  `sccpDefs$sccp_function f = SOME h` by
    (fs[fn_pass_step_def,execute_configured_fn_pass_def] >>
     Cases_on `sccpDefs$sccp_function f` >> gvs[fn_pass_output_def]) >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  `o2_fn_row 40 f /\ wf_ssa f` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`,Abbr `X`,Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by
    metis_tac[o2_walk_step_memtop_absent,EVAL ``MEM (CFP_Simple VP_SCCP) o2_fn_passes``] >>
  `!nm. MEM nm (fn_invoke_targets h) ==> MEM nm (fn_invoke_targets f)` by
    gvs[fn_pass_step_def,introduces_no_invoke_edges_def,fn_invoke_targets_def,EVERY_MEM] >>
  `fn_calls_within R h` by
    (fs[fn_calls_within_def,inst_calls_within_def,EVERY_MEM] >>
     rpt strip_tac >> rename1 `decode_invoke j = SOME (nm,ops)` >>
     `MEM nm (fn_invoke_targets h)` by
       (simp[fn_invoke_targets_def,fcg_scan_function_def] >> metis_tac[ld_invoke_target_member]) >>
     `?i rest. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
        i.inst_operands = Label nm :: rest` by
       metis_tac[fn_invoke_targets_def,fcg_scan_function_def,fcgBridgeTheory.mem_get_invoke_targets] >>
     `decode_invoke i = SOME (nm,rest)` by simp[decode_invoke_def] >> metis_tac[]) >>
  `fn_entry_label h = fn_entry_label f` by metis_tac[sccpCorrectnessProofsTheory.sccp_fn_entry_label] >>
  irule stretch_fixed_same_fuel >> simp[] >> rpt conj_tac
  >- (qexists_tac `{}` >> rpt strip_tac >>
      qabbrev_tac `t = s with vs_gas_readings := rs` >>
      `fn_entry_state f t` by fs[Abbr `t`,fn_entry_state_def] >>
      fs[fn_entry_state_def] >>
      `strict_dom_vars_defined f t /\ fn_reachable f t.vs_current_bb` by
        metis_tac[sccpCorrectnessProofsTheory.callee_entry_preconditions,finite_mapTheory.FDOM_FEMPTY] >>
      mp_tac (Q.SPECL [`fuel`,`X`,`f`,`t`,`t`]
        sccpCorrectnessProofsTheory.sccp_run_blocks_equiv_same_context) >>
      simp[relationTheory.RTC_REFL] >> metis_tac[result_equiv_abort_fields])
  >- (rpt gen_tac >> strip_tac >>
      `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
      `!fuel. gas_events_blocks fuel X h (s with vs_gas_readings := rs) =
              gas_events_blocks fuel X f (s with vs_gas_readings := rs)` by
        (gen_tac >> irule sccpCorrectnessProofsTheory.sccp_function_events >> fs[fn_entry_state_def]) >>
      `!fuel. gas_events_blocks fuel X f (s with vs_gas_readings := rs) =
              gas_events_blocks fuel X f s` by
        (fs[gas_event_pad_no_deletions] >> metis_tac[gas_events_blocks_prefix_equal]) >>
      conj_tac >- metis_tac[] >>
      gen_tac >> qexistsl_tac [`fuel`,`[]`] >> simp[] >> metis_tac[]) >>
  qexists_tac `R` >> metis_tac[]
QED

Triviality mm43_run_blocks_events:
  fn_inst_wf f /\ wf_function f /\ wf_ssa f /\ all_reachable f /\
  ir_supply_covers_fn sp f /\
  mmTransformSupply$transform_function_supply sp f = (h,sp') /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts f) /\
  fn_entry_label h = fn_entry_label f /\
  fn_entry_state f t /\
  LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV)
    (\u v. u.vs_returndata = v.vs_returndata /\
           u.vs_requests = v.vs_requests)
    (run_blocks fuel X f t) (run_blocks fuel X h t) /\
  gas_events_blocks fuel X h t = gas_events_blocks fuel X f t
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `fn'` |-> `h`, `supply` |-> `sp`,
    `supply'` |-> `sp'`, `s` |-> `t`, `ctx` |-> `X`]
    mmBlockSimProofsTheory.mm_function_correct) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[] >> strip_tac >>
  `t with <|vs_current_bb := t.vs_current_bb; vs_inst_idx := 0|> = t` by
    fs[fn_entry_state_def, venom_state_component_equality] >>
  fs[fn_entry_state_def] >> gvs[run_function_def]
QED

(* MemMerge at 43: same-context result and events without DLOAD. *)
Theorem mid_mm43_fixed_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 42 g).ctx_functions = SOME (form 42 g) /\
  lookup_function g (stretch_ctx C form 43 g).ctx_functions = SOME (form 43 g) /\
  fn_pass_step rpolicy (CFP_MemMerge F) observed sp (form 42 g) out /\
  out.fpo_function = form 43 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 42 g) (form 42 g) /\
  o2_fn_row_djmp_inv 42 (form 42 g) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts (form 42 g)) /\
  fn_calls_within (\h. list_precedes h g names) (form 42 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 42 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 42 g) (form 42 g) s ==>
       ctx_labels_bound (stretch_ctx C form 42 g) s.vs_labels /\
       LENGTH s.vs_call_ctx.cc_calldata < dimword (:256)) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form 42 g) (stretch_ctx C form 43 g)
    (form 42 g) (form 43 g)
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 42 g` >>
  qabbrev_tac `Y = stretch_ctx C form 43 g` >>
  qabbrev_tac `f = form 42 g` >>
  qabbrev_tac `h = form 43 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  `o2_fn_row 42 f /\ wf_ssa f /\ all_reachable f` by
    fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
  `ir_supply_covers_fn sp f` by metis_tac[fn_pass_step_input_covers_fn] >>
  `mmTransformSupply$transform_function_supply sp f = (h,out.fpo_supply)` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `mmTransformSupply$transform_function_supply sp f` >>
     simp[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def] >>
     strip_tac >> gvs[]) >>
  `fn_entry_label h = fn_entry_label f` by metis_tac[o2PassLabelRefsTheory.mm_supply_entry_label] >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`,Abbr `X`,Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by
    metis_tac[o2_walk_step_memtop_absent,EVAL ``MEM (CFP_MemMerge F) o2_fn_passes``] >>
  `!nm. MEM nm (fn_invoke_targets h) ==> MEM nm (fn_invoke_targets f)` by
    gvs[fn_pass_step_def,introduces_no_invoke_edges_def,fn_invoke_targets_def,EVERY_MEM] >>
  `fn_calls_within R h` by
    (fs[fn_calls_within_def,inst_calls_within_def,EVERY_MEM] >>
     rpt strip_tac >> rename1 `decode_invoke j = SOME (nm,ops)` >>
     `MEM nm (fn_invoke_targets h)` by
       (simp[fn_invoke_targets_def,fcg_scan_function_def] >> metis_tac[ld_invoke_target_member]) >>
     `?i rest. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
        i.inst_operands = Label nm :: rest` by
       metis_tac[fn_invoke_targets_def,fcg_scan_function_def,fcgBridgeTheory.mem_get_invoke_targets] >>
     `decode_invoke i = SOME (nm,rest)` by simp[decode_invoke_def] >> metis_tac[]) >>
  `!s rs fuel. fn_entry_state f s /\ Guard X f s ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV)
        (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
        (run_blocks fuel X f (s with vs_gas_readings := rs))
        (run_blocks fuel X h (s with vs_gas_readings := rs)) /\
      gas_events_blocks fuel X h (s with vs_gas_readings := rs) =
      gas_events_blocks fuel X f (s with vs_gas_readings := rs)` by
    (rpt gen_tac >> strip_tac >>
     qabbrev_tac `t = s with vs_gas_readings := rs` >>
     `fn_entry_state f t` by fs[Abbr `t`,fn_entry_state_def] >>
     `LENGTH t.vs_call_ctx.cc_calldata < dimword (:256)` by
       (simp[Abbr `t`] >> metis_tac[]) >>
     metis_tac[mm43_run_blocks_events]) >>
  irule stretch_fixed_same_fuel >> simp[] >> rpt conj_tac
  >- (qexists_tac `UNIV` >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `!fuel. gas_events_blocks fuel X f (s with vs_gas_readings := rs) =
              gas_events_blocks fuel X f s` by
        (fs[gas_event_pad_no_deletions] >> metis_tac[gas_events_blocks_prefix_equal]) >>
      conj_tac >- metis_tac[] >>
      gen_tac >> qexistsl_tac [`fuel`,`[]`] >> simp[] >> metis_tac[]) >>
  qexists_tac `R` >> metis_tac[]
QED

Triviality stretch_kept_fixed_filling:
  gas_kept X f h Rb Rs /\
  (!s. fn_entry_state f s ==> Rb s s) /\
  (!s fuel. fn_entry_state f s ==>
    result_equiv vars (run_blocks fuel X f s) (run_blocks fuel X h s)) /\
  fn_entry_label h = fn_entry_label f /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h) /\
  EVERY (\g. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts g)) X.ctx_functions /\
  ctx_agree R X Y /\ fn_calls_within R h ==>
  mid_fn_rel Guard (\e. F) X Y f h
Proof
  strip_tac >> irule stretch_fixed_same_fuel >> simp[] >> rpt conj_tac
  >- (qexists_tac `vars` >> simp[] >> rpt strip_tac >>
      irule result_equiv_abort_fields >> first_x_assum irule >> fs[fn_entry_state_def])
  >- (rpt gen_tac >> strip_tac >>
      drule gas_kept_events >>
      disch_then (qspecl_then [`s`, `rs`, `s.vs_current_bb`] mp_tac) >>
      `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
      `s with <|vs_current_bb := s.vs_current_bb; vs_gas_readings := rs |> =
         s with vs_gas_readings := rs` by simp[venom_state_component_equality] >>
      simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qexists_tac `R` >> simp[]
QED

Triviality stretch_bo_entry_scope:
  LIST_REL (bo_block_rewrite f vars) f.fn_blocks h.fn_blocks /\
  fn_calls_within R f /\ EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f) ==>
  fn_entry_label h = fn_entry_label f /\
  fn_calls_within R h /\ EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)
Proof
  strip_tac >> conj_tac
  >- (Cases_on `f.fn_blocks` >> Cases_on `h.fn_blocks` >>
      fs[fn_entry_label_def, entry_block_def] >> metis_tac[bo_block_rewrite_label]) >>
  fs[fn_calls_within_def, EVERY_MEM] >>
  `!j. MEM j (fn_insts h) ==> (?i. MEM i (fn_insts f) /\ i = j) \/
      j.inst_opcode = JNZ \/ j.inst_opcode = ISZERO` by
    (rpt strip_tac >> drule fn_insts_mem_block >> strip_tac >>
     drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
     fs[bo_block_rewrite_def] >> gvs[MEM_APPEND, NULL_EQ] >>
     metis_tac[MEM_fn_insts, MEM_FRONT_NOT_NIL]) >>
  conj_tac >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> gvs[inst_calls_within_def] >> metis_tac[]
QED

(* BranchOptimization at 46: branch_opt_function_supply_correct. *)
Theorem mid_bo46_fixed_filling:
  ^(mid_keep 46 ``VP_BranchOptimization`` [])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 45 g` >>
  qabbrev_tac `Y = stretch_ctx C form 46 g` >>
  qabbrev_tac `f = form 45 g` >>
  qabbrev_tac `h = form 46 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  qabbrev_tac `vars = set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars` >>
  drule stretch_bo_pass >> strip_tac >>
  `h.fn_name = f.fn_name` by fs[fn_pass_step_def] >>
  `LIST_REL (bo_block_rewrite f vars) f.fn_blocks h.fn_blocks` by
    (qpat_x_assum `branch_opt_function_supply _ _ _ = _` mp_tac >>
     simp[branch_opt_function_supply_def, AllCaseEqs(), Abbr `vars`] >>
     strip_tac >>
     `h.fn_blocks = bbs` by
       (qpat_x_assum `(f with fn_blocks := bbs) = h` (fn th => simp[GSYM th])) >>
     simp[] >> metis_tac[bo_supply_blocks_rewrite]) >>
  `wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
   EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)` by
    fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  `ir_supply_covers_fn sp f` by metis_tac[fn_pass_step_input_covers_fn] >>
  `!i x. MEM i (fn_insts f) /\ MEM (Var x) i.inst_operands ==> x NOTIN vars` by
    (simp[Abbr `vars`] >> rpt strip_tac >>
     drule_all fn_ir_vars_operand >> strip_tac >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM]) >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`, Abbr `X`, Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  drule_all stretch_bo_entry_scope >> strip_tac >>
  drule_all stretch_bo_gas_kept >>
  disch_then (qspec_then `X` strip_assume_tac) >>
  irule stretch_kept_fixed_filling >> simp[] >>
  rpt conj_tac
  >- (qexists_tac `vars` >>
      simp[result_equiv_is_lift_result, Abbr `vars`] >>
      metis_tac[branch_opt_function_supply_correct])
  >- (qexists_tac `R` >> simp[]) >>
  qexistsl_tac [`\u v. boundary_state f (bo_iszero_fact f) u /\ state_equiv vars u v`, `Rs`] >>
  simp[boundary_state_entry, state_equiv_refl]
QED

Triviality stretch_af_special_inst:
  (is_terminator i.inst_opcode \/ MEM i.inst_opcode [GAS; INVOKE; MEMTOP] \/
   MEM (af_transform_inst dfg vi i).inst_opcode [GAS; INVOKE; MEMTOP]) ==>
  af_transform_inst dfg vi i = i
Proof
  simp[af_transform_inst_def] >>
  Cases_on `af_rewrite_inst dfg vi i` >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[is_terminator_def]
QED

Theorem stretch_af_step[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
  boundary_state f
    (\x s. !vi. ALOOKUP (af_compute_fn_var_info f) x = SOME vi ==> vi_sound vi x s) u /\
  get_instruction bb u.vs_inst_idx = SOME i /\
  j = af_transform_inst dfg (af_compute_fn_var_info f) i /\
  (!v. i.inst_opcode <> PHI /\ MEM (Var v) j.inst_operands ==> def_available_at f bb (SOME i) v) ==>
    (!k. step_inst k X j u = step_inst k X i u) /\
    (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
    ((is_terminator i.inst_opcode \/ MEM i.inst_opcode [GAS; INVOKE; MEMTOP] \/
      MEM j.inst_opcode [GAS; INVOKE; MEMTOP]) ==> j = i)
Proof
  strip_tac >> Cases_on `j = i` >- simp[] >>
  `af_rewrite_inst dfg (af_compute_fn_var_info f) i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ i` mp_tac >>
     simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
     Cases_on `af_rewrite_inst dfg (af_compute_fn_var_info f) i` >> fs[]) >>
  `i.inst_opcode <> PHI` by (drule af_rewrite_inst_cases >> strip_tac >> simp[]) >>
  rpt conj_tac
  >- (gen_tac >> match_mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `dfg` |-> `dfg`]
         af_rewrite_step_at_boundary) >> asm_rewrite_tac[] >> metis_tac[])
  >- metis_tac[affineFoldingProofsTheory.af_transform_inst_terminator] >>
  metis_tac[stretch_af_special_inst]
QED

Triviality stretch_af_gas_kept:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f ==>
  ?Rs. gas_kept X f (af_transform_function f)
    (\u v. u = v /\ boundary_state f
      (\x s. !vi. ALOOKUP (af_compute_fn_var_info f) x = SOME vi ==> vi_sound vi x s) u) Rs
Proof
  strip_tac >>
  qabbrev_tac `Q = \x s. !vi. ALOOKUP (af_compute_fn_var_info f) x = SOME vi ==>
                             vi_sound vi x s` >>
  `fn_local_fact f Q` by simp[Abbr `Q`, af_local_fact] >>
  `wf_function (af_transform_function f)` by metis_tac[af_preserves_wf_function] >>
  `(af_transform_function f).fn_name = f.fn_name` by
    (qspec_then `f` strip_assume_tac af_transform_position >>
     qpat_assum `_ with fn_blocks := _ = f` (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `!l bb. lookup_block l f.fn_blocks = SOME bb ==>
      ?tb. lookup_block l (af_transform_function f).fn_blocks = SOME tb /\
           LIST_REL (\i j. ?dfg vi. j = af_transform_inst dfg vi i)
                    bb.bb_instructions tb.bb_instructions` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`f.fn_blocks`, `(af_transform_function f).fn_blocks`,
       `\b t. t.bb_label = b.bb_label /\
              LIST_REL (af_inst_image f) b.bb_instructions t.bb_instructions`, `l`]
       lookup_block_LIST_REL) >>
     simp[af_transform_blocks] >> strip_tac >>
     rename1 `lookup_block l (af_transform_function f).fn_blocks = SOME tb` >>
     qexists_tac `tb` >> fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  `!bb tb u i. lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
       lookup_block u.vs_current_bb (af_transform_function f).fn_blocks = SOME tb /\
       get_instruction bb u.vs_inst_idx = SOME i ==>
       ?j dfg. get_instruction tb u.vs_inst_idx = SOME j /\
          j = af_transform_inst dfg (af_compute_fn_var_info f) i /\
          (!v. i.inst_opcode <> PHI /\ MEM (Var v) j.inst_operands ==>
               def_available_at f bb (SOME i) v)` by
    (rpt strip_tac >>
     `?b. b < LENGTH f.fn_blocks /\ EL b f.fn_blocks = bb` by
       metis_tac[lookup_block_MEM, MEM_EL] >>
     qspec_then `f` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) af_transform_blocks >>
     qpat_x_assum `!n. n < LENGTH f.fn_blocks ==> _`
       (drule_then (strip_assume_tac o BETA_RULE)) >>
     `EL b (af_transform_function f).fn_blocks = tb` by
       (match_mp_tac (Q.SPECL [`af_transform_function f`,
          `EL b (af_transform_function f).fn_blocks`, `tb`] same_label_same_block) >>
        simp[EL_MEM] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
     fs[get_instruction_def, AllCaseEqs()] >>
     `u.vs_inst_idx < LENGTH tb.bb_instructions` by metis_tac[] >>
     `af_inst_image f i (EL u.vs_inst_idx tb.bb_instructions)` by metis_tac[] >>
     pop_assum strip_assume_tac >>
     qexists_tac `dfg_build_function cur` >>
     simp[] >> rpt strip_tac >>
     qspecl_then [`f`, `b`, `u.vs_inst_idx`, `v`] mp_tac
       affineFoldingWfSsaTheory.af_transform_operands_available >> simp[]) >>
  qexists_tac `\bb tb u v. u = v /\
    lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block u.vs_current_bb (af_transform_function f).fn_blocks = SOME tb /\
    boundary_state f Q u` >>
  simp[gas_kept_def, GSYM markerTheory.Abbrev_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[] >>
      rename1 `eval_phis u bb.bb_instructions = OK p` >>
      qpat_assum `!l bb. _ ==> ?tb. _` (drule_then strip_assume_tac) >>
      drule_then (qspec_then `u` assume_tac) eval_phis_af_transform_slots >>
      drule_then assume_tac phi_prefix_length_af_transform_slots >>
      qexistsl_tac [`tb`, `p`] >>
      simp[] >>
      `p.vs_current_bb = u.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
      simp[] >> drule_all_then ACCEPT_TAC boundary_state_phis) >>
  rpt gen_tac
  >- (simp[quiet_step_def] >> rpt gen_tac >> disch_then strip_assume_tac >> gvs[] >>
      rename1 `get_instruction bb u.vs_inst_idx = SOME i` >>
      qpat_assum `!bb tb u i. _ ==> ?dfg. _` (drule_all_then strip_assume_tac) >>
      rename1 `get_instruction tb _ = SOME (af_transform_inst dfg _ i)` >>
      qabbrev_tac `j = af_transform_inst dfg (af_compute_fn_var_info f) i` >>
      drule_all stretch_boundary_visit >> strip_tac >>
      `w.vs_current_bb = u.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      mp_tac (Q.INST [`f` |-> `f`, `u` |-> `u`, `bb` |-> `bb`, `i` |-> `i`,
                       `X` |-> `X`, `j` |-> `j`, `dfg` |-> `dfg`] stretch_af_step) >>
      impl_tac >- fs[Abbr `Q`] >>
      strip_tac >> simp[] >> irule RTC_SINGLE >>
      simp[quiet_step_def, Abbr `j`] >>
      qexistsl_tac [`k`, `w`] >> simp[] >> metis_tac[MEM]) >>
  strip_tac >> gvs[] >>
  rename1 `get_instruction bb u.vs_inst_idx = SOME i` >>
  qpat_assum `!bb tb u i. _ ==> ?dfg. _` (drule_all_then strip_assume_tac) >>
  rename1 `get_instruction tb _ = SOME (af_transform_inst dfg _ i)` >>
  `af_transform_inst dfg (af_compute_fn_var_info f) i = i` by
    metis_tac[stretch_af_special_inst, MEM] >>
  qexistsl_tac [`u`, `i`] >>
  simp[RTC_REFL] >>
  gen_tac >> Cases_on `step_inst k X i u` >> simp[] >>
  rename1 `step_inst k X i u = OK w` >>
  `~is_terminator GAS /\ ~is_terminator INVOKE` by simp[is_terminator_def] >>
  Cases_on `is_terminator i.inst_opcode` >> gvs[]
  >- (`!s t. s.vs_labels = t.vs_labels /\ (!x. lookup_var x s = lookup_var x t) ==>
          !x. Q x s <=> Q x t` by
        (rpt strip_tac >> simp[Abbr `Q`] >>
         `!op. eval_operand op s = eval_operand op t` by (Cases >> simp[eval_operand_def]) >>
         Cases_on `ALOOKUP (af_compute_fn_var_info f) x` >> simp[] >>
         rename1 `ALOOKUP _ _ = SOME vi` >>
         Cases_on `vi` >> gvs[vi_sound_def, GSYM lookup_var_def]) >>
      strip_tac >> drule_all_then ACCEPT_TAC stretch_boundary_exit) >>
  `~is_terminator i.inst_opcode` by simp[] >>
  `w.vs_current_bb = u.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  simp[] >> drule_all_then (ACCEPT_TAC o CONJUNCT2) stretch_boundary_visit
QED

Triviality stretch_af_entry_scope:
  fn_calls_within R f /\ EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f) ==>
  fn_entry_label (af_transform_function f) = fn_entry_label f /\
  fn_calls_within R (af_transform_function f) /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts (af_transform_function f))
Proof
  strip_tac >> conj_tac
  >- (qspec_then `f` mp_tac af_transform_function_labels >>
      Cases_on `f.fn_blocks` >> Cases_on `(af_transform_function f).fn_blocks` >>
      simp[fn_entry_label_def, entry_block_def]) >>
  `!j. MEM j (fn_insts (af_transform_function f)) /\ MEM j.inst_opcode [INVOKE; MEMTOP] ==>
       MEM j (fn_insts f)` by
    (rpt strip_tac >> qspec_then `f` assume_tac af_transform_fn_insts >>
     drule_all_then strip_assume_tac (BETA_RULE LIST_REL_MEM_IMP_R) >>
     metis_tac[stretch_af_special_inst, MEM]) >>
  fs[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >> metis_tac[]
QED

(* AffineFolding at 47: af_transform_function_correct, an equality of runs. *)
Theorem mid_af47_fixed_filling:
  ^(mid_keep 47 ``VP_AffineFolding`` [])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 46 g` >>
  qabbrev_tac `Y = stretch_ctx C form 47 g` >>
  qabbrev_tac `f = form 46 g` >>
  qabbrev_tac `h = form 47 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  `h = af_transform_function f` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
   EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)` by
    fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`, Abbr `X`, Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  drule_all stretch_af_entry_scope >> strip_tac >>
  qpat_x_assum `h = af_transform_function f` SUBST_ALL_TAC >>
  drule_all stretch_af_gas_kept >>
  disch_then (qspec_then `X` strip_assume_tac) >>
  irule stretch_kept_fixed_filling >> simp[] >>
  rpt conj_tac
  >- (qexists_tac `{}` >> rpt strip_tac >>
      `run_blocks fuel X (af_transform_function f) s = run_blocks fuel X f s` by
        metis_tac[af_transform_function_correct] >>
      simp[result_equiv_is_lift_result, lift_result_refl, state_equiv_refl, execution_equiv_refl])
  >- (qexists_tac `R` >> simp[]) >>
  qexistsl_tac [`\u v. u = v /\ boundary_state f
    (\x s. !vi. ALOOKUP (af_compute_fn_var_info f) x = SOME vi ==> vi_sound vi x s) u`, `Rs`] >>
  simp[boundary_state_entry]
QED

Theorem mid_phi_fixed_filling:
  ^(mid_keep_free ``VP_PhiElimination``
      [``fn_pseudos_prefix ((form:num -> string -> ir_function) q g)``])
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form q g` >>
  qabbrev_tac `Y = stretch_ctx C form p g` >>
  qabbrev_tac `f = form q g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  `form p g = phiTransform$transform_function f` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`, Abbr `X`, Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f` by
    fs[o1_fn_shape_at_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)` by
    (qpat_assum `lookup_function g X.ctx_functions = SOME f`
       (assume_tac o MATCH_MP lookup_function_MEM) >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!j. MEM j (fn_insts (phiTransform$transform_function f)) /\ MEM j.inst_opcode [INVOKE; MEMTOP] ==>
       MEM j (fn_insts f)` by
    (rpt strip_tac >> drule phi_transform_function_inst_mem >> strip_tac >>
     gvs[phiTransformTheory.transform_inst_def, AllCaseEqs()]) >>
  `fn_calls_within R (phiTransform$transform_function f) /\
   EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts (phiTransform$transform_function f))` by
    (fs[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >> metis_tac[]) >>
  qpat_x_assum `form p g = phiTransform$transform_function f` SUBST_ALL_TAC >>
  irule stretch_fixed_same_fuel >> simp[phi_transform_entry_label] >>
  rpt conj_tac
  >- (qexists_tac `{}` >> rpt strip_tac >> irule result_equiv_abort_fields >>
      simp[stateEquivProofsTheory.result_equiv_is_lift_result] >> irule phi_elim_pass_correct >> fs[fn_entry_state_def])
  >- (rpt gen_tac >> strip_tac >>
      `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
      `!fuel. gas_events_blocks fuel X (phiTransform$transform_function f) (s with vs_gas_readings := rs) =
         gas_events_blocks fuel X f s` by
        (gen_tac >>
         `gas_events_blocks fuel X (phiTransform$transform_function f) (s with vs_gas_readings := rs) =
          gas_events_blocks fuel X f (s with vs_gas_readings := rs)` by
            (irule phi_elim_pass_events >> fs[fn_entry_state_def]) >>
         simp[] >> irule gas_events_blocks_prefix_equal >> fs[gas_event_pad_no_deletions]) >>
      simp[] >> gen_tac >> qexistsl_tac [`fuel`, `[]`] >> simp[]) >>
  qexists_tac `R` >> simp[]
QED

(* AlgebraicOptimization at 48.  Both function facts are admitted texts of
   the pass, ao_entry_result_equiv and ao_entry_gas_events.  Givers of what
   the target asks at form 48:
   - fn_calls_within: the step's introduces_no_invoke_edges, from form 47;
   - no MEMTOP: o2_walk_step_memtop_absent, from the row at 47;
   - ctx_agree: stretch_scope_agree;
   - the entry label: ao_supply_entry.
   wf_ssa is the row's (R8), ir_supply_covers_fn the step's.
   ir_supply_inst_ok sp is the stage's step clause at 48, owed there by
   o2_schedule_stages_supply. *)
Theorem mid_ao48_fixed_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 47 g).ctx_functions = SOME (form 47 g) /\
  lookup_function g (stretch_ctx C form 48 g).ctx_functions = SOME (form 48 g) /\
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization)
    observed sp (form 47 g) out /\
  out.fpo_function = form 48 g /\ ir_supply_inst_ok sp /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 47 g) (form 47 g) /\
  o2_fn_row_djmp_inv 47 (form 47 g) /\
  fn_calls_within (\h. list_precedes h g names) (form 47 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 47 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 47 g) (form 47 g) s ==>
       ctx_labels_bound (stretch_ctx C form 47 g) s.vs_labels) ==>
  mid_fn_rel Guard (\e. F) (stretch_ctx C form 47 g) (stretch_ctx C form 48 g)
    (form 47 g) (form 48 g)
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C form 47 g` >>
  qabbrev_tac `Y = stretch_ctx C form 48 g` >>
  qabbrev_tac `f = form 47 g` >>
  qabbrev_tac `h = form 48 g` >>
  qabbrev_tac `R = \nm. list_precedes nm g names` >>
  drule fn_pass_step_input_covers_fn >> strip_tac >>
  `ao_transform_function_supply sp f = (h,out.fpo_supply)` by
    (fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
     Cases_on `ao_transform_function_supply sp f` >> gvs[fn_pass_output_def]) >>
  `ctx_agree R X Y` by
    (simp[Abbr `R`, Abbr `X`, Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >>
  `o2_fn_row 47 f /\ wf_ssa f /\ all_reachable f` by fs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by
    metis_tac[o2_walk_step_memtop_absent, EVAL ``MEM (CFP_Simple VP_AlgebraicOptimization) o2_fn_passes``] >>
  `!nm. MEM nm (fn_invoke_targets h) ==> MEM nm (fn_invoke_targets f)` by
    gvs[fn_pass_step_def, introduces_no_invoke_edges_def, fn_invoke_targets_def,
        EVERY_MEM] >>
  `fn_calls_within R h` by
    (fs[fn_calls_within_def, inst_calls_within_def, EVERY_MEM] >>
     rpt strip_tac >> rename1 `decode_invoke j = SOME (nm,ops)` >>
     `MEM nm (fn_invoke_targets h)` by
       (simp[fn_invoke_targets_def, fcg_scan_function_def] >>
        metis_tac[ld_invoke_target_member]) >>
     `?i rest. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE /\
        i.inst_operands = Label nm :: rest` by
       metis_tac[fn_invoke_targets_def, fcg_scan_function_def,
                 fcgBridgeTheory.mem_get_invoke_targets] >>
     `decode_invoke i = SOME (nm,rest)` by simp[decode_invoke_def] >>
     metis_tac[]) >>
  `fn_entry_label h = fn_entry_label f` by metis_tac[ao_supply_entry] >>
  irule stretch_fixed_same_fuel >> simp[] >> rpt conj_tac
  >- (qexists_tac `UNIV` >> rpt strip_tac >>
      `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
      metis_tac[ao_entry_result_equiv, result_equiv_abort_fields])
  >- (rpt gen_tac >> strip_tac >>
      `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
      `!fuel. gas_prefix (LENGTH (gas_events_blocks fuel X f s)) rs =
              gas_prefix (LENGTH (gas_events_blocks fuel X f s)) s.vs_gas_readings` by
        fs[gas_event_pad_no_deletions] >>
      `!fuel. gas_events_blocks fuel X f (s with vs_gas_readings := rs) =
              gas_events_blocks fuel X f s` by metis_tac[gas_events_blocks_prefix_equal] >>
      `!fuel. ?extra. gas_events_blocks fuel X h (s with vs_gas_readings := rs) =
              gas_events_blocks fuel X f s ++ extra /\
         ((?ir u. run_blocks fuel X f (s with vs_gas_readings := rs) = IntRet ir u) \/
          (?u. run_blocks fuel X f (s with vs_gas_readings := rs) = Halt u) ==>
          extra = [])` by metis_tac[ao_entry_gas_events] >>
      conj_tac >- (
        gen_tac >> disch_tac >>
        first_x_assum (qspec_then `fuel` strip_assume_tac) >>
        mp_tac (Q.INST [`C` |-> `X`, `fn` |-> `f`, `gs` |-> `rs`] gas_blocks_prefix_result) >>
        impl_tac >- first_assum MATCH_ACCEPT_TAC >> strip_tac >>
        Cases_on `run_blocks fuel X f (s with vs_gas_readings := rs)` >>
        gvs[lift_result_def]) >>
      metis_tac[]) >>
  qexists_tac `R` >> simp[]
QED

(* PLACEHOLDER: CSE at 53, with its sites.  Supplier: cse_late_run_stage, the
   same text over C0.  The sites premise at form 52 is owed by a separation
   carry from 44 to 52. *)
Theorem mid_cse53_fixed_filling:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 52 g).ctx_functions = SOME (form 52 g) /\
  lookup_function g (stretch_ctx C form 53 g).ctx_functions = SOME (form 53 g) /\
  fn_pass_step rpolicy (CFP_CSE 20) observed sp (form 52 g) out /\
  out.fpo_function = form 53 g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 52 g) (form 52 g) /\
  wf_ssa (form 52 g) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 52 g)) /\
  fn_calls_within (\h. list_precedes h g names) (form 52 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 52 g).ctx_functions /\
  (!s. Guard (stretch_ctx C form 52 g) (form 52 g) s ==>
       le_sites_ok (stretch_ctx C form 52 g) (form 52 g) s) ==>
  mid_fn_rel Guard (\e. F)
    (stretch_ctx C form 52 g) (stretch_ctx C form 53 g) (form 52 g) (form 53 g)
Proof
  MATCH_ACCEPT_TAC o2RunStagesScratchTheory.cse_late_run_stage
QED

(* ===== Lookups in the stretch contexts ===== *)

Theorem lookup_all_at[local]:
  (!k. MEM k (ctx_fn_names C) ==> (form j k).fn_name = k) ==>
  lookup_function nm (all_at C form j).ctx_functions =
    if MEM nm (ctx_fn_names C) then SOME (form j nm) else NONE
Proof
  simp[all_at_def, ctx_fn_names_def] >>
  qspec_tac (`C.ctx_functions`, `fns`) >>
  Induct >> rw[lookup_function_def, FIND_thm] >> gvs[lookup_function_def]
QED

Theorem lookup_stretch_self:
  (!k. MEM k (ctx_fn_names C) ==> (form 56 k).fn_name = k) /\
  MEM g (ctx_fn_names C) /\ (form p g).fn_name = g ==>
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g)
Proof
  simp[stretch_ctx_def, ctx_with_fn_def, all_at_def, replace_fn_def,
       ctx_fn_names_def, MAP_MAP_o, combinTheory.o_DEF] >>
  qspec_tac (`C.ctx_functions`, `fns`) >>
  Induct >> rw[lookup_function_def, FIND_thm] >> gvs[lookup_function_def]
QED

Theorem stretch_ctx_entry[local]:
  (stretch_ctx C form p g).ctx_entry = C.ctx_entry
Proof
  simp[stretch_ctx_def, ctx_with_fn_def, all_at_def]
QED

Theorem stretch_callee_agree[local]:
  (!k. MEM k (ctx_fn_names C) ==> (form 56 k).fn_name = k) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  list_precedes nm g names /\
  (form 56 nm).fn_name = nm /\ (form p g).fn_name = g ==>
  ctx_agree (\k. list_precedes k nm names)
    (stretch_ctx C form 56 nm) (stretch_ctx C form p g)
Proof
  simp[ctx_agree_def] >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `list_precedes k g names` by
    (irule ld_list_precedes_trans >> qexists_tac `nm` >> simp[]) >>
  `k <> nm /\ k <> g` by
    (rpt strip_tac >> gvs[ld_list_precedes_irrefl]) >>
  simp[stretch_lookup_other, lookup_all_at] >>
  rw[] >>
  `fn_calls_within (\h. list_precedes h k names) (form 56 k)` by
    (irule stretch_function_callee_scope >> simp[] >> qexists_tac `C` >> simp[]) >>
  fs[fn_calls_within_def, inst_calls_within_def, EVERY_MEM] >>
  metis_tac[ld_list_precedes_trans]
QED

(* ===== Deletion-set algebra ===== *)

Theorem fmp_stretch_fn_rel_del_cong[local]:
  fmp_stretch_fn_rel del X X' vs' fmp eom g g' /\ (!e. del e <=> del' e) ==>
  fmp_stretch_fn_rel del' X X' vs' fmp eom g g'
Proof
  rpt strip_tac >> `del' = del` by simp[FUN_EQ_THM] >> gvs[]
QED

Theorem mid_fn_rel_del_cong[local]:
  mid_fn_rel Guard del X X' g g' /\ (!e. del e <=> del' e) ==>
  mid_fn_rel Guard del' X X' g g'
Proof
  rpt strip_tac >> `del' = del` by simp[FUN_EQ_THM] >> gvs[]
QED

Theorem stage_del_step[local]:
  !(e : string # num) f D (P : num -> bool) p.
    (FST e <> f /\ D e \/ FST e = f /\ ?q. MEM q [45; 50; 55] /\ q <= p /\ P q) \/
    (FST e = f /\ MEM (SUC p) [45; 50; 55] /\ P (SUC p)) <=>
    FST e <> f /\ D e \/ FST e = f /\ ?q. MEM q [45; 50; 55] /\ q <= SUC p /\ P q
Proof
  rpt gen_tac >> eq_tac >> rpt strip_tac >>
  metis_tac[DECIDE ``!q p. q <= p ==> q <= SUC p``,
            DECIDE ``!q p. q <= SUC p ==> q <= p \/ q = SUC p``,
            arithmeticTheory.LESS_EQ_REFL]
QED

(* ===== No ALLOCA along the stretch ===== *)

Theorem stretch_alloca_absence[local]:
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) /\
  MEM g (ctx_fn_names C) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 37 g)) ==>
  !p. 37 <= p /\ p <= 55 ==>
      EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form p g))
Proof
  strip_tac >> Induct >> rpt strip_tac >- fs[] >>
  Cases_on `p = 36` >- gvs[] >>
  `37 <= p /\ p < 55` by decide_tac >> fs[] >>
  first_x_assum (qspecl_then [`SUC p`, `g`] mp_tac) >>
  rewrite_tac [arithmeticTheory.SUC_SUB1] >> impl_tac >- simp[] >> strip_tac >>
  `MEM (EL p o2_fn_passes) (TAKE 18 (DROP 37 o2_fn_passes))` by
    (`55 < LENGTH o2_fn_passes` by EVAL_TAC >>
     simp[MEM_EL] >> qexists_tac `p - 37` >>
     simp[EL_TAKE, EL_DROP]) >>
  `MEM (EL p o2_fn_passes) o2_fn_passes` by
    (irule EL_MEM >> EVAL_TAC >> decide_tac) >>
  drule_at (Pos (el 4)) o2_fn_pass_preserves_opcode_absence >>
  disch_then (qspec_then `ALLOCA` mp_tac) >> simp[]
QED

(* ===== One position of the fold ===== *)

(* ADMITTED: the step below at SUC p = 53, for its case p = 52.  The
   hypotheses are the ones stretch_mid_position has there; its clauses for
   other positions are vacuous and left out.
   Owed route: stretch_entry_le_sites_52 (o2DynSepComposeScratch) with the
   relation at 44, 49 and 52 together. *)
Theorem stretch_mid_position_53[local]:
  MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form 52 g).ctx_functions = SOME (form 52 g) /\
  lookup_function g (stretch_ctx C form 53 g).ctx_functions = SOME (form 53 g) /\
  (?observed sp out.
     fn_pass_step rpolicy (EL 52 o2_fn_passes) observed sp (form 52 g) out /\
     out.fpo_function = form 53 g) /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form 52 g) (form 52 g) /\
  o2_fn_row_djmp_inv 52 (form 52 g) /\
  fn_calls_within (\h. list_precedes h g names) (form 52 g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form 52 g).ctx_functions ==>
  mid_fn_rel (\X fn s. ctx_labels_bound X s.vs_labels) (\e. F)
    (stretch_ctx C form 52 g) (stretch_ctx C form 53 g)
    (form 52 g) (form 53 g)
Proof
  cheat
QED

Theorem stretch_mid_position[local]:
  38 <= p /\ p < 55 /\ MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
  lookup_function g (stretch_ctx C form (SUC p) g).ctx_functions =
    SOME (form (SUC p) g) /\
  (?observed sp out.
     fn_pass_step rpolicy (EL p o2_fn_passes) observed sp (form p g) out /\
     out.fpo_function = form (SUC p) g /\
     (MEM (SUC p) [39; 48] ==> ir_supply_inst_ok sp)) /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
  o2_fn_row_djmp_inv p (form p g) /\
  (p = 42 ==>
   EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
     (fn_insts (form 42 g))) /\
  (MEM p [44; 49; 54] ==>
   EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form p g))) /\
  fn_calls_within (\h. list_precedes h g names) (form p g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C form p g).ctx_functions /\
  (p = 43 ==> o2_late_ptr_row (all_at C form 43)) ==>
  mid_fn_rel
    (\X fn s. ctx_labels_bound X s.vs_labels /\
       (SUC p = 39 ==> make_ssa_params_in_range fn s) /\
       (SUC p = 43 ==> LENGTH s.vs_call_ctx.cc_calldata < dimword (:256)) /\
       (SUC p = 44 ==> ~s.vs_call_ctx.cc_static /\ le_sites_ok X fn s))
    (\e. FST e = g /\ MEM (SUC p) [45; 50; 55] /\
         ~?i. MEM i (fn_insts (form (SUC p) g)) /\ i.inst_id = SND e)
    (stretch_ctx C form p g) (stretch_ctx C form (SUC p) g)
    (form p g) (form (SUC p) g)
Proof
  strip_tac >>
  `p <> 38 /\ p <> 41 ==> wf_ssa (form p g)` by
    fs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  `p = 42 ==> all_reachable (form p g)` by
    fs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  irule mid_fn_rel_del_cong >>
  Cases_on `MEM (SUC p) [45; 50; 55]`
  >- (first_assum (fn th => rewrite_tac [th]) >>
      Cases_on `p = 44`
      >- (qpat_x_assum `p = 44` SUBST_ALL_TAC >> rewrite_tac [EVAL ``SUC 44``] >>
          irule_at Any (SIMP_RULE std_ss [LET_THM] mid_ru45_fixed_filling) >>
          gvs[pass_at] >> metis_tac[]) >>
      `p = 49 \/ p = 54` by gvs[] >>
      `EL p o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables /\
       EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form p g))` by
        gvs[pass_at] >>
      irule_at Any (REWRITE_RULE [arithmeticTheory.SUC_SUB1]
        (Q.INST [`p` |-> `SUC p`] mid_ru_late_fixed_filling)) >>
      gvs[] >> metis_tac[]) >>
  first_assum (fn th => rewrite_tac [th]) >>
  Cases_on `p = 47`
  >- (qpat_x_assum `p = 47` SUBST_ALL_TAC >> rewrite_tac [EVAL ``SUC 47``] >>
      irule_at Any mid_ao48_fixed_filling >> gvs[pass_at] >> metis_tac[]) >>
  Cases_on `p = 48`
  >- (qpat_x_assum `p = 48` SUBST_ALL_TAC >> rewrite_tac [EVAL ``SUC 48``] >>
      irule_at Any mid_ac49_fixed_filling >> gvs[pass_at] >> metis_tac[]) >>
  Cases_on `p = 42`
  >- (qpat_x_assum `p = 42` SUBST_ALL_TAC >> rewrite_tac [EVAL ``SUC 42``] >>
      irule_at Any mid_mm43_fixed_filling >>
      gvs[EVAL ``EL 42 o2_fn_passes``] >> metis_tac[]) >>
  Cases_on `p = 43`
  >- (qpat_x_assum `p = 43` SUBST_ALL_TAC >> rewrite_tac [EVAL ``SUC 43``] >>
      irule_at Any mid_le44_fixed_filling >> gvs[] >> metis_tac[]) >>
  Cases_on `p = 52`
  >- (gvs[] >> irule_at Any stretch_mid_position_53 >> gvs[] >> metis_tac[]) >>
  `p = 38 \/ p = 39 \/ p = 40 \/ p = 41 \/ p = 45 \/
   p = 46 \/ p = 50 \/ p = 51 \/ p = 53` by
    (qpat_x_assum `~MEM _ _` mp_tac >> qpat_x_assum `p <> 47` mp_tac >>
     qpat_x_assum `p <> 48` mp_tac >> qpat_x_assum `p <> 42` mp_tac >>
     qpat_x_assum `p <> 43` mp_tac >> qpat_x_assum `p <> 52` mp_tac >>
     qpat_x_assum `38 <= p` mp_tac >> qpat_x_assum `p < 55` mp_tac >>
     rpt (pop_assum kall_tac) >> rewrite_tac [MEM] >> intLib.ARITH_TAC) >>
  gvs[LIST_CONJ (map (fn n => EVAL ``EL ^(numSyntax.term_of_int n) o2_fn_passes``)
    [38, 39, 40, 41, 45, 46, 50, 51, 53])]
  >| map (fn filling => irule_at Any filling >>
         gvs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >> metis_tac[])
     [mid_ssa39_fixed_filling, mid_phi_fixed_filling, mid_sccp41_fixed_filling,
      mid_scfg42_fixed_filling, mid_bo46_fixed_filling, mid_af47_fixed_filling,
      mid_phi_fixed_filling, mid_ae_fixed_filling, mid_ae_fixed_filling]
QED

(* ===== The stage ===== *)

(* The jump-table fact `scfg_djmp_inv F (form 41 g)` is the row's own conjunct
   at 41: the run contract at 42 and the merge arm of the visit instance both
   take it from there, with fn_inst_wf and the label positions from the shape
   antecedent at 41.  Its supplier at the driver, per function g:
   - no jump table: o2_fn_chain_linear_djmp_inv gives it at EL 40 of g's
     chain from no DJMP at EL 0, and o2_sccp_row carries it to 41 from
     wf_ssa, first_block_no_phi, first_block_no_preds, fn_shape_ok_at
     ShapeO2, wf_function and fn_inst_wf at 40 (the driver's shape and SSA
     rows at stage 40).  No DJMP at EL 0 is owed: a lemma over the linear
     dispatcher's lowering and its carry over the pre-walk stages;
   - a jump table: owed, the sparse-route row through 1 to 40;
   - `form k g = EL k` of g's chain is owed: a driver line.
   No DLOAD at form 42: o2_no_dload_form_42 (o2GasChain). *)

Theorem o2_stretch_stage:
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names C)) /\
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g /\
       (p = 38 ==>
        fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed) /\
       (MEM p [39; 48] ==> ir_supply_inst_ok sp)) /\
  (!p. 37 <= p /\ p <= 56 ==>
     callee_first names (MAP (form p) (ctx_fn_names C))) /\
  (!p g. 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
     o2_fn_row_djmp_inv p (form p g) /\
     EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
       (stretch_ctx C form p g).ctx_functions) /\
  (!g. MEM g (ctx_fn_names C) ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g))) /\
  (!g nm. MEM g (ctx_fn_names C) /\ MEM nm (ctx_fn_names C) /\
          MEM nm (fn_invoke_targets (form 37 g)) ==>
     LENGTH (fn_user_param_insts (form 56 nm)) =
       LENGTH (fn_user_param_insts (form 37 nm)) /\
     ?sig. (form 56 nm).fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
  (!p g. 38 <= p /\ p <= 55 /\ MEM g (ctx_fn_names C) ==>
     (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature) /\
  (!g. MEM g (ctx_fn_names C) ==>
     ?runner.
       DISJOINT (COMPL {runner}) (icf_multi_defined_vars (form 38 g)) /\
       !i. MEM i (fn_insts (form 38 g)) /\ MEM (Var runner) i.inst_operands ==>
           (i.inst_opcode = BUMP /\
            ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
           (i.inst_opcode = INVOKE /\
            ?front. i.inst_operands = front ++ [Var runner] /\
                    ~MEM (Var runner) front)) /\
  (!p g (L:string |-> bytes32). 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) /\
     "code_end" IN FDOM L /\
     (!ds. MEM ds (sections:data_section list) ==> ds.ds_label IN FDOM L) ==>
     ctx_labels_bound (stretch_ctx C form p g) L) /\
  o2_late_ptr_row (all_at C form 38) ==>
  !g vs'. MEM g (ctx_fn_names C) /\
          "code_end" IN FDOM vs'.vs_labels /\
          (!ds. MEM ds sections ==> ds.ds_label IN FDOM vs'.vs_labels) /\
          ~vs'.vs_call_ctx.cc_static /\
          LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) ==>
    fmp_stretch_fn_rel
      (\e. ?p. MEM p [45; 50; 55] /\
               ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
      (all_at C form 37) (stretch_ctx C form 56 g) vs' fmp eom
      (form 37 g) (form 56 g)
Proof
  strip_tac >>
  `!k. 38 <= k /\ k <= 56 ==> ctx_fn_names (all_at C form k) = ctx_fn_names C` by
    (rpt strip_tac >>
     simp[ctx_fn_names_def, all_at_def, MAP_MAP_o, combinTheory.o_DEF] >>
     irule MAP_CONG >> simp[] >> rpt strip_tac >>
     first_x_assum irule >> simp[ctx_fn_names_def, MEM_MAP] >>
     rename1 `MEM fn C.ctx_functions` >> qexists_tac `fn` >> simp[]) >>
  `!j. 38 <= j /\ j <= 43 ==> o2_late_ptr_row (all_at C form j)` by
    (Induct >- simp[] >> strip_tac >>
     Cases_on `j = 37` >- gvs[] >>
     `38 <= j /\ j <= 42 /\ j < 56 /\ MEM j [38; 39; 40; 41; 42]` by simp[] >>
     `o2_late_ptr_row (all_at C form j)` by simp[] >>
     mp_tac (Q.INST [`k` |-> `j`, `rp` |-> `rpolicy`,
                      `C` |-> `all_at C form j`, `C'` |-> `all_at C form (SUC j)`]
              o2_late_ptr_row_step) >>
     `!k. (all_at C form k).ctx_functions = MAP (\fn. form k fn.fn_name) C.ctx_functions` by
       simp[all_at_def] >>
     impl_tac >-
       (simp[LIST_REL_EL_EQN, EL_MAP, EVERY_MAP, EVERY_MEM] >>
        rpt conj_tac
        >- (rpt strip_tac >> rename1 `i < LENGTH C.ctx_functions` >>
            `MEM (EL i C.ctx_functions).fn_name (ctx_fn_names C)` by
              (simp[ctx_fn_names_def, MEM_MAP] >> qexists_tac `EL i C.ctx_functions` >>
               simp[EL_MEM]) >>
            qpat_assum `!p g. 38 <= p /\ p <= 56 /\ MEM g _ ==> ?observed sp out. _`
              (qspecl_then [`SUC j`, `(EL i C.ctx_functions).fn_name`] mp_tac) >>
            rewrite_tac[arithmeticTheory.SUC_SUB1] >>
            impl_tac >- (simp[] >> decide_tac) >> strip_tac >>
            qexistsl_tac [`observed`, `sp`, `out`] >> simp[])
        >- (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
            rename1 `MEM fn C.ctx_functions` >>
            `MEM fn.fn_name (ctx_fn_names C)` by
              (simp[ctx_fn_names_def, MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
            `ctx_fn_names (stretch_ctx C form j fn.fn_name) = ctx_fn_names C` by
              (qpat_assum `!k. _ ==> ctx_fn_names (all_at C form k) = _`
                 (qspec_then `56` mp_tac) >>
               rewrite_tac[stretch_ctx_def, ctx_with_fn_def, ctx_fn_names_def] >>
               simp[replace_fn_names]) >>
            `ctx_fn_names (all_at C form j) = ctx_fn_names C` by simp[] >>
            `o1_fn_shape_at ShapeO2 (stretch_ctx C form j fn.fn_name)
                (form j fn.fn_name)` by simp[] >>
            `(all_at C form j).ctx_entry = C.ctx_entry` by simp[all_at_def] >>
            qpat_x_assum `o1_fn_shape_at ShapeO2 _ _` mp_tac >>
            asm_rewrite_tac[o2PassContractTheory.o1_fn_shape_at_def, stretch_ctx_entry])
        >- (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
            rename1 `MEM fn C.ctx_functions` >>
            `MEM fn.fn_name (ctx_fn_names C)` by
              (simp[ctx_fn_names_def, MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
            `o2_fn_row_djmp_inv j (form j fn.fn_name)` by simp[] >>
            fs[o2_fn_row_djmp_inv_def])) >>
     simp[]) >>
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `?D X' gs. fmp_stretch_root D (all_at C form 37) X' vs' fmp eom gs`)
  >- (rw[fmp_stretch_fn_rel_def] >> metis_tac[]) >>
  `!p h. 37 <= p /\ p <= 55 /\ MEM h (ctx_fn_names C) ==>
     EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form p h))` by
    (rpt strip_tac >> irule stretch_alloca_absence >> simp[] >> conj_tac
     >- (fs[fmp_stretch_root_def, fmp_stage_input_def, EVERY_MEM, all_at_def, MEM_MAP,
            PULL_EXISTS, ctx_fn_names_def] >>
         rpt strip_tac >> gvs[] >> metis_tac[]) >>
     qexists_tac `C` >> qexists_tac `rpolicy` >> simp[] >> metis_tac[]) >>
  qabbrev_tac `Del = \e. ?p. MEM p [45; 50; 55] /\
     ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e` >>
  `!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     max_live_eom (stretch_ctx C form p g) = max_live_eom (all_at C form 56)` by
    (rpt strip_tac >> irule stretch_max_live_eom >> rpt conj_tac
     >- simp[]
     >- (qexists_tac `rpolicy` >> metis_tac[]) >>
     simp[]) >>
  `!n g. list_index g names = SOME n ==>
     fmp_stretch_fn_rel Del (all_at C form 37) (stretch_ctx C form 56 g) vs' fmp eom
       (form 37 g) (form 56 g)` suffices_by
    (disch_then irule >> simp[list_index_def] >>
     Cases_on `INDEX_OF g names` >> gvs[INDEX_OF_eq_NONE]) >>
  completeInduct_on `n` >> rpt strip_tac >>
  rename1 `list_index f names = SOME n` >>
  `MEM f (ctx_fn_names C)` by
    (`MEM f names` by (CCONTR_TAC >> fs[list_index_def, GSYM INDEX_OF_eq_NONE]) >>
     metis_tac[]) >>
  `fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 f)
     vs' fmp eom (form 37 f)` by
    (simp[fmp_stretch_callees_def] >> rpt strip_tac >>
     rename1 `lookup_function nm (all_at C form 37).ctx_functions = SOME h37` >>
     `MEM nm (ctx_fn_names C) /\ h37 = form 37 nm` by
       (qpat_x_assum `lookup_function nm _ = SOME h37` mp_tac >>
        simp[lookup_all_at] >> Cases_on `MEM nm (ctx_fn_names C)` >> simp[]) >>
     qpat_x_assum `h37 = _` SUBST_ALL_TAC >>
     `list_precedes nm f names` by
       (`callee_first names (MAP (form 37) (ctx_fn_names C))` by simp[] >>
        `(form 37 f).fn_name = f` by simp[] >>
        fs[callee_first_def, MEM_MAP] >> metis_tac[]) >>
     `nm <> f` by metis_tac[ld_list_precedes_irrefl] >>
     `?i. list_index nm names = SOME i /\ i < n` by
       gvs[list_precedes_iff] >>
     `fmp_stretch_fn_rel Del (all_at C form 37) (stretch_ctx C form 56 nm) vs' fmp eom
        (form 37 nm) (form 56 nm)` by
       (qpat_x_assum `!m. m < n ==> _` (qspec_then `i` mp_tac) >>
        simp[] >> metis_tac[]) >>
     `ctx_agree (\k. list_precedes k nm names)
        (stretch_ctx C form 56 nm) (stretch_ctx C form 38 f)` by
       (irule stretch_callee_agree >> simp[]) >>
     `fn_calls_within (\k. list_precedes k nm names) (form 56 nm)` by
       (irule stretch_function_callee_scope >> simp[] >> qexists_tac `C` >> simp[]) >>
     `max_live_eom (stretch_ctx C form 38 f) =
        max_live_eom (stretch_ctx C form 56 nm)` by simp[] >>
     qexists_tac `form 56 nm` >> rewrite_tac [fmp_callee_summary_def] >>
     rpt conj_tac
     >- simp[stretch_lookup_other, lookup_all_at]
     >- metis_tac[]
     >- metis_tac[] >>
     irule fmp_stretch_callee_transfer >> simp[stretch_ctx_entry] >>
     qexistsl_tac [`\k. list_precedes k nm names`,
                   `stretch_ctx C form 56 nm`] >>
     simp[stretch_ctx_entry]) >>
  (* the hand-off at 38, with the callees from the induction *)
  `fmp_stretch_fn_rel (\e. FST e <> f /\ Del e) (all_at C form 37)
     (stretch_ctx C form 38 f) vs' fmp eom (form 37 f) (form 38 f)` by
    (mp_tac o2FmpHandoffProofTheory.fmp_handoff >>
     simp[o2FmpLoweringHandoffDefsTheory.fmp_handoff_def] >>
     disch_then (qspec_then `f` mp_tac) >> simp[] >>
     `?observed sp out.
        fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp (form 37 f) out /\
        out.fpo_function = form 38 f /\
        fmp_lowering_view (stretch_ctx C form 38 f) (form 37 f) observed` by
       (qpat_x_assum `!p g. 38 <= p /\ p <= 56 /\ MEM g _ ==> ?observed sp out. _`
          (fn th => assume_tac th >> qspecl_then [`38`, `f`] mp_tac th) >>
        rewrite_tac [pass_at, EVAL ``38 - 1``,
                     DECIDE ``38 <= (38:num) /\ 38 <= (56:num)``] >>
        impl_tac >- simp[] >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     disch_then irule >> rpt conj_tac
     >- simp[lookup_all_at]
     >- simp[lookup_stretch_self]
     >- metis_tac[] >>
     first_assum ACCEPT_TAC) >>
  (* the positions 39 to 56 *)
  `!p. 38 <= p /\ p <= 55 ==>
     fmp_stretch_fn_rel
       (\e. FST e <> f /\ Del e \/
            FST e = f /\ ?q. MEM q [45; 50; 55] /\ q <= p /\
              ~?i. MEM i (fn_insts (form q f)) /\ i.inst_id = SND e)
       (all_at C form 37) (stretch_ctx C form p f) vs' fmp eom
       (form 37 f) (form p f)` by
    (Induct >- simp[] >> strip_tac >>
     irule fmp_stretch_fn_rel_del_cong >>
     Cases_on `p = 37`
     >- (qpat_x_assum `p = 37` SUBST_ALL_TAC >> rewrite_tac [EVAL ``SUC 37``] >>
         qpat_x_assum `fmp_stretch_fn_rel _ _ (stretch_ctx C form 38 f) _ _ _ _ _`
           (irule_at Any) >>
         rw[EQ_IMP_THM] >> gvs[]) >>
     `38 <= p` by decide_tac >>
     qpat_x_assum `38 <= p /\ p <= 55 ==> _` mp_tac >>
     impl_tac >- decide_tac >> strip_tac >>
     `?observed sp out.
        fn_pass_step rpolicy (EL p o2_fn_passes) observed sp (form p f) out /\
        out.fpo_function = form (SUC p) f /\
        (MEM (SUC p) [39; 48] ==> ir_supply_inst_ok sp)` by
       (qpat_x_assum `!p g. 38 <= p /\ p <= 56 /\ MEM g _ ==> ?observed sp out. _`
          (fn th => assume_tac th >> qspecl_then [`SUC p`, `f`] mp_tac th) >>
        rewrite_tac [arithmeticTheory.SUC_SUB1] >>
        impl_tac >- simp[] >> strip_tac >>
        qexistsl_tac [`observed`, `sp`, `out`] >> asm_rewrite_tac[]) >>
     `fn_calls_within (\h. list_precedes h f names) (form p f)` by
       (irule stretch_function_callee_scope >> simp[] >> qexists_tac `C` >> simp[]) >>
     `wf_function (form p f)` by
       (`o1_fn_shape_at ShapeO2 (stretch_ctx C form p f) (form p f)` by simp[] >>
        fs[o2PassContractTheory.o1_fn_shape_at_def]) >>
     `mid_fn_rel
        (\X fn s. ctx_labels_bound X s.vs_labels /\
           (SUC p = 39 ==> make_ssa_params_in_range fn s) /\
           (SUC p = 43 ==> LENGTH s.vs_call_ctx.cc_calldata < dimword (:256)) /\
           (SUC p = 44 ==> ~s.vs_call_ctx.cc_static /\ le_sites_ok X fn s))
        (\e. FST e = f /\ MEM (SUC p) [45; 50; 55] /\
             ~?i. MEM i (fn_insts (form (SUC p) f)) /\ i.inst_id = SND e)
        (stretch_ctx C form p f) (stretch_ctx C form (SUC p) f)
        (form p f) (form (SUC p) f)` by
       (irule stretch_mid_position >> simp[lookup_stretch_self] >>
        conj_tac
        >- (qexistsl_tac [`rpolicy`, `observed`, `sp`, `out`] >>
            qpat_x_assum `MEM (SUC p) [39; 48] ==> _` mp_tac >> simp[]) >>
        qexists_tac `names` >> simp[]) >>
     irule_at Any fmp_stretch_mid_compose >>
     qpat_x_assum `fmp_stretch_fn_rel _ _ (stretch_ctx C form p f) _ _ _ _ _`
       (irule_at Any) >>
     qpat_x_assum `mid_fn_rel _ _ _ _ _ _` (irule_at Any) >>
     `ctx_labels_bound (stretch_ctx C form p f) vs'.vs_labels` by
       (first_assum (qspecl_then [`p`, `f`, `vs'.vs_labels`] mp_tac) >>
        impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
     rpt conj_tac >|
     [simp[stretch_ctx_entry],
      simp[],
      simp[],
      simp[],
      rpt gen_tac >> strip_tac >> BETA_TAC >>
      drule fmp_stretch_entry_call_ctx >> strip_tac >>
      rpt conj_tac >- simp[]
      >- (strip_tac >> `p = 38` by decide_tac >>
          qpat_x_assum `p = 38` SUBST_ALL_TAC >>
          qpat_x_assum `!p g. 38 <= p /\ p <= 56 /\ MEM g _ ==> ?observed sp out. _`
            (qspecl_then [`38`, `f`] mp_tac) >>
          simp[] >> strip_tac >> drule_all stretch_entry_params_in_range >> simp[])
      >- simp[] >> strip_tac >> conj_tac >- simp[] >>
      `p = 43` by decide_tac >> qpat_x_assum `p = 43` SUBST_ALL_TAC >>
      `(\e. FST e <> f /\ Del e \/
            FST e = f /\ ?q. MEM q [45; 50; 55] /\ q <= 43 /\
              ~?i. MEM i (fn_insts (form q f)) /\ i.inst_id = SND e) =
       (\e. FST e <> f /\ Del e)` by
        (simp[FUN_EQ_THM] >> gen_tac >> eq_tac >> rw[] >> gvs[]) >>
      pop_assum (fn th => fs[th]) >>
      irule_at Any stretch_entry_le_sites >>
      qpat_x_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (irule_at Any) >>
      qpat_x_assum `fmp_stretch_root _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_x_assum `fmp_stretch_callees _ _ _ _ _ _ _` (irule_at Any) >>
      qexistsl_tac [`rpolicy`, `names`] >> simp[] >> metis_tac[],
      BETA_TAC >> gen_tac >>
      qspecl_then [`e`, `f`, `Del`,
                   `\q. ~?i. MEM i (fn_insts (form q f)) /\ i.inst_id = SND e`, `p`]
        (ACCEPT_TAC o BETA_RULE) stage_del_step]) >>
  qpat_x_assum `!p. 38 <= p /\ p <= 55 ==> _` (qspec_then `55` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  (* FmpPrune at 56 *)
  `?observed sp out.
     fn_pass_step rpolicy (CFP_Simple VP_FmpPrune) observed sp (form 55 f) out /\
     out.fpo_function = form 56 f` by
    (qpat_x_assum `!p g. 38 <= p /\ p <= 56 /\ MEM g _ ==> ?observed sp out. _`
       (qspecl_then [`56`, `f`] mp_tac) >>
     rewrite_tac [pass_at, EVAL ``56 - 1``] >> impl_tac >- simp[] >> metis_tac[]) >>
  `fn_calls_within (\h. list_precedes h f names) (form 55 f)` by
    (irule stretch_function_callee_scope >> simp[] >> qexists_tac `C` >> simp[]) >>
  `(form 37 f).fn_name = f /\ (form 55 f).fn_name = f /\ (form 56 f).fn_name = f` by simp[] >>
  `!caller. MEM caller (all_at C form 37).ctx_functions /\
     MEM f (fn_invoke_targets caller) ==>
     LENGTH (fn_user_param_insts (form 56 f)) =
       LENGTH (fn_user_param_insts (form 37 f))` by
    (simp[all_at_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM h C.ctx_functions` >>
     qpat_x_assum `!g nm. MEM g (ctx_fn_names C) /\ MEM nm (ctx_fn_names C) /\ _ ==> _`
       (qspecl_then [`h.fn_name`, `f`] mp_tac) >>
     simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `wf_ssa (form 55 f) /\ param_layout_ok (form 55 f)` by
    (`o2_fn_row_djmp_inv 55 (form 55 f)` by simp[] >>
     fs[o2_fn_row_djmp_inv_def, o2_fn_row_def, canonical_param_prefix_param_layout_ok]) >>
  `!nm h. list_precedes nm f names /\
     lookup_function nm (stretch_ctx C form 55 f).ctx_functions = SOME h ==>
     fn_calls_within (\h. list_precedes h f names) h` by
    (`ctx_agree (\h. list_precedes h f names)
        (stretch_ctx C form 55 f) (stretch_ctx C form 56 f)` by
       (irule stretch_contexts_agree_on_callees >> simp[]) >>
     fs[ctx_agree_def] >> metis_tac[]) >>
  irule fmp_stretch_fn_rel_del_cong >>
  irule_at Any fmp_stretch_prune_step >>
  qpat_x_assum `param_layout_ok _` (irule_at Any) >>
  qpat_x_assum `fmp_stretch_fn_rel _ _ (stretch_ctx C form 55 f) _ _ _ _ _`
    (irule_at Any) >>
  qpat_x_assum `fn_pass_step _ _ _ _ (form 55 f) _` (irule_at Any) >>
  qpat_x_assum `fn_calls_within _ (form 55 f)` (irule_at Any) >>
  qpat_x_assum `out.fpo_function = _` (fn th =>
    simp[th, lookup_stretch_self, stretch_ctx_entry, stretch_contexts_agree_off,
         ld_list_precedes_irrefl]) >>
  conj_tac >- (qpat_assum `!nm h. list_precedes nm f names /\ _ ==> _` ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `!caller. _` ACCEPT_TAC) >>
  qunabbrev_tac `Del` >> gen_tac >> Cases_on `FST e = f` >>
  simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM]
QED
