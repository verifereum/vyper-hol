Theory o2FmpHandoffDynBlock
Ancestors
  o2FmpHandoffDynRoots o2FmpHandoffDynTrace o2FmpHandoffDynSep o2FmpHandoffOrdinary o2FmpHandoffFrame
  o2FmpHandoffProof o2FrameRunner dftGasToListReplay
  o2FmpHandoffControl o2FmpHandoffInvoke o2FmpHandoffExit fmpStageTermSimJump
  fmpStageRunnerFacts fmpStageBlockSimCode venomExecProofs[qualified] o2MiddleStretchDefs passSimulationDefs
  o2FmpLoweringHandoffDefs o2PassContract venomPassDispatcher o2FmpBlockExit o2FmpBlockEntry o2FmpBackward dftGasFromListTraceDefs
  frameContinuationReplay o2FmpSourceSites fmpStageOpCode fmpStageFocus fmpStageRel fmpRestoreEraseProps
  fmpRestoreCheck fmpLowerDefs opcodeClass venomInstProps contextActiveInstProps ptrSafeRun decodeStopReach contextCodegenRel
  finite_map irSupply ctxLookupAgreeHelpers ptrDiscipline venomExecSemantics venomExecProps venomWf venomInst venomState gasOracleReplay analysisSimDefs runInstsProps arithmetic rich_list list

Theorem fmp_dyn_visit_kept:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i (fmp_handoff_align s t) t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  get_instruction bb t.vs_inst_idx = SOME i' /\
  (i' = i \/ i'.inst_opcode = INVOKE /\ i.inst_opcode = INVOKE) ==>
  ?pt. fmp_dyn_visit fr D pt (([],d,i'.inst_id),fr.hfr_fn',i',t)
Proof
  strip_tac >>
  qexists_tac `<| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo; fdp_floor := fl;
    fdp_prov := G; fdp_taint := tn; fdp_inst := i;
    fdp_source := s; fdp_target := t; fdp_restored := restored |>` >>
  simp[fmp_dyn_visit_def]
QED

Theorem fmp_dyn_block_restore_layout:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i (fmp_handoff_align s t) t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  fmp_handoff_prefix fr bb t n t1 0 /\
  ((n = 0 /\ t1 = t) \/
   (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx bb.bb_instructions) =
      [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) ==>
  ?pre. LENGTH pre = n /\
    EVERY (fmp_dyn_visit fr D <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo;
      fdp_floor := fl; fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t; fdp_restored := F |>) pre /\
    (pre = [] \/ ?id v. pre = [(([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],t)]) /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t) =
      pre ++ o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t1)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `(n = 0 /\ _) \/ _` strip_assume_tac >- (qexists_tac `[]` >> simp[]) >>
  qpat_x_assum `n = 1` SUBST_ALL_TAC >>
  qabbrev_tac `pt = <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo; fdp_floor := fl;
      fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t; fdp_restored := F |>` >>
  mp_tac (Q.INST [`pt` |-> `pt`, `bb` |-> `bb`, `u` |-> `t1`, `c` |-> `0`,
    `xs` |-> `[mk_inst id ASSIGN [Var v] [fr.hfr_runner]]`] fmp_dyn_trace_expansion_layout) >>
  impl_tac >- (simp[Abbr `pt`, fmp_dyn_expansion_def] >>
    qexistsl_tac [`id`, `v`] >> simp[]) >>
  disch_then (qx_choose_then `pre` strip_assume_tac) >> qexists_tac `pre` >>
  simp[Abbr `pt`] >> conj_tac
  >- (disj2_tac >> qexistsl_tac [`id`, `v`] >>
      gvs[run_insts_def, mk_inst_def, venom_state_component_equality, LENGTH_EQ_NUM_compute]) >>
  fs[]
QED

Theorem fmp_dyn_block_restore_visits:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i (fmp_handoff_align s t) t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  fmp_handoff_prefix fr bb t n t1 0 /\
  ((n = 0 /\ t1 = t) \/
   (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx bb.bb_instructions) =
      [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) ==>
  ?pre. LENGTH pre = n /\ EVERY (\v. ?pt. fmp_dyn_visit fr D pt v) pre /\
    (pre = [] \/ ?id v. pre = [(([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],t)]) /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t) =
      pre ++ o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t1)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_dyn_block_restore_layout >>
  disch_then (qspecl_then [`fuel`,`d`]
    (qx_choose_then `pre` (map_every assume_tac o CONJUNCTS))) >>
  qexists_tac `pre` >> simp[EVERY_MEM] >>
  rpt strip_tac >> qpat_assum `EVERY _ pre` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> metis_tac[]
QED

Theorem fmp_dyn_block_restore:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i (fmp_handoff_align s t) t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  fmp_handoff_prefix fr bb t n t1 0 /\
  ((n = 0 /\ t1 = t) \/
   (n = 1 /\ ?id v. TAKE 1 (DROP t.vs_inst_idx bb.bb_instructions) =
      [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])) ==>
  ?pre. LENGTH pre = n /\ EVERY (\v. ?pt. fmp_dyn_visit fr D pt v) pre /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t) =
      pre ++ o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t1)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_dyn_block_restore_visits >>
  disch_then (qspecl_then [`fuel`, `d`] (qx_choose_then `pre` strip_assume_tac)) >>
  qexists_tac `pre` >> simp[]
QED

Theorem fmp_dyn_block_dalloca_visits:
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = DALLOCA /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?pre v sm1 lo1 j n.
    LENGTH pre = n /\ EVERY (\v. ?pt. fmp_dyn_visit fr D pt v) pre /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
      pre ++ o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' v) /\
    fmp_handoff_prefix fr b' t n v 0 /\
    fmp_handoff_point fr D p sm1 lo1 fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn) j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
    ?restores exp pt cut z ai ni mi bi size_op plus31 mask aligned out.
      pre = restores ++ exp /\
      LENGTH restores <= 1 /\ LENGTH exp = 4 /\
      (restores = [] \/ ?id v. restores =
        [(([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],t)]) /\
      pt.fdp_sites SUBMAP sm /\
      pt.fdp_target.vs_inst_idx = t.vs_inst_idx + LENGTH restores /\
      v.vs_inst_idx = pt.fdp_target.vs_inst_idx + 4 /\
      (!k. k < 4 ==> (SND (SND (SND (EL k exp)))).vs_inst_idx =
           pt.fdp_target.vs_inst_idx + k) /\
      EVERY (fmp_dyn_visit fr D pt) exp /\
      pt.fdp_source = s /\ pt.fdp_inst = i /\ pt.fdp_prov = G /\ pt.fdp_lo = cut /\
      w2n u.vs_fmp = w2n s.vs_fmp + z /\ i.inst_outputs = [out] /\
      sm1 = (if z = 0 then pt.fdp_sites else pt.fdp_sites |+ ((w2n s.vs_fmp,z),(cut,i.inst_id))) /\
      EVERY (\v. ~MEM v (fn_ir_vars fr.hfr_fn)) [plus31;mask;aligned;fr.hfr_runner] /\
      MAP (FST o SND o SND) exp =
        [mk_inst ai ADD [size_op; Lit 31w] [plus31];
         mk_inst ni NOT [Lit 31w] [mask];
         mk_inst mi AND [Var plus31; Var mask] [aligned];
         mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]] /\
      out <> fr.hfr_runner /\
      SND (SND (SND (EL 0 exp))) = pt.fdp_target /\
      o2DynRootsDefs$dyn_alloc_site (FST (SND (SND (EL 3 exp))))
        (SND (SND (SND (EL 3 exp)))) = SOME (cut,z)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >> drule_all fmp_handoff_dalloca_site_transfer >>
  disch_then (qx_choosel_then [`n`, `t1`, `sm0`, `cut`, `v`, `sm1`, `lo1`, `j`, `xs`, `z`]
    (map_every assume_tac o CONJUNCTS)) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ i _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  drule_all fmp_dyn_block_restore_visits >>
  disch_then (qspecl_then [`fuel`, `d`]
    (qx_choose_then `restores` (map_every assume_tac o CONJUNCTS))) >>
  qabbrev_tac `pt = <| fdp_prefix := p; fdp_sites := sm0; fdp_lo := cut; fdp_floor := fl;
      fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t1; fdp_restored := T |>` >>
  qpat_x_assum `?ai ni mi bi size_op sz plus31 mask aligned out. _`
    (qx_choosel_then [`ai`, `ni`, `mi`, `bi`, `size_op`, `sz`, `plus31`, `mask`, `aligned`, `out`]
      (map_every assume_tac o CONJUNCTS)) >>
  `LENGTH xs = 4 /\ fmp_dyn_expansion fr pt xs` by
    (simp[Abbr `pt`, fmp_dyn_expansion_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`pt` |-> `pt`, `bb` |-> `b'`, `u` |-> `v`, `c` |-> `0`]
    fmp_dyn_trace_expansion_layout) >>
  impl_tac >- gvs[Abbr `pt`, fmp_handoff_align_def] >>
  disch_then (qx_choose_then `exp_visits` strip_assume_tac) >>
  qexistsl_tac [`restores ++ exp_visits`, `v`, `sm1`, `lo1`, `j`, `n + 4`] >>
  `EVERY (\v. ?pt. fmp_dyn_visit fr D pt v) exp_visits` by
    (qpat_assum `EVERY (fmp_dyn_visit fr D pt) exp_visits`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[EVERY_MEM] >> rpt strip_tac >> qexists_tac `pt` >> simp[]) >>
  ntac 2 (conj_tac >- simp[EVERY_APPEND]) >>
  conj_tac >-
    (`pt.fdp_target = t1` by simp[Abbr `pt`] >>
     qpat_assum `o2DynRootsDefs$frame_visits [] (trace_block [] d fuel _ _ _ t) = _` SUBST1_TAC >>
     qpat_assum `o2DynRootsDefs$frame_visits [] (trace_block [] d fuel _ _ _ pt.fdp_target) = _`
       (fn th => qpat_assum `pt.fdp_target = t1`
         (fn eq => SUBST1_TAC (REWRITE_RULE [eq] th))) >>
     PURE_REWRITE_TAC [APPEND_ASSOC] >> REFL_TAC) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`restores`, `exp_visits`, `pt`, `cut`, `z`, `ai`, `ni`, `mi`, `bi`,
    `size_op`, `plus31`, `mask`, `aligned`, `out`] >>
  `n <= 1` by metis_tac[DECIDE ``(n = 0 \/ n = 1) ==> n <= 1``] >>
  `pt.fdp_source = s /\ pt.fdp_inst = i /\ pt.fdp_prov = G /\ pt.fdp_lo = cut /\
    sm1 = (if z = 0 then pt.fdp_sites else pt.fdp_sites |+ ((w2n s.vs_fmp,z),(cut,i.inst_id)))` by
    simp[Abbr `pt`] >>
  `out <> fr.hfr_runner` by (qpat_assum `ALL_DISTINCT _` mp_tac >> simp[NoAsms] >> metis_tac[]) >>
  `pt.fdp_target.vs_inst_idx = t.vs_inst_idx + LENGTH restores /\
    v.vs_inst_idx = pt.fdp_target.vs_inst_idx + 4` by
    (simp[Abbr `pt`] >>
     qpat_assum `fmp_handoff_prefix fr b' t n t1 0`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
     qpat_assum `fmp_handoff_prefix fr b' t1 4 v 0`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
     simp[fmp_target_run_def] >> rpt strip_tac >>
     qpat_assum `!k. ?t'. _ /\ _ /\ t1 = _` (qspec_then `0` strip_assume_tac) >>
     qpat_assum `!k. ?t'. _ /\ _ /\ v = _` (qspec_then `0` strip_assume_tac) >>
     gvs[ADD_COMM]) >>
  `!k. k < 4 ==> (SND (SND (SND (EL k exp_visits)))).vs_inst_idx =
       pt.fdp_target.vs_inst_idx + k` by
    (rpt strip_tac >> qpat_assum `!j. j < LENGTH xs ==> ?s0. _` (qspec_then `k` mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qx_choose_then `s0` strip_assume_tac) >> simp[]) >>
  `pt.fdp_sites SUBMAP sm` by simp[Abbr `pt`] >>
  simp[] >> rpt conj_tac
  >- (`MAP (FST o SND o SND) exp_visits = xs` suffices_by simp[] >>
      simp[LIST_EQ_REWRITE, EL_MAP] >> qx_gen_tac `k` >> strip_tac >>
      qpat_assum `!j. j < LENGTH xs ==> ?s0. _` (qspec_then `k` mp_tac) >>
      impl_tac >- decide_tac >> strip_tac >> simp[])
  >- (qpat_assum `!j. j < LENGTH xs ==> ?s0. _` (qspec_then `0` mp_tac) >>
      impl_tac >- simp[] >> strip_tac >> fs[run_insts_def] >>
      fs[Abbr `pt`, venom_state_accfupds, venom_state_fn_updates]) >>
  qpat_assum `!j. j < LENGTH xs ==> ?s0. _` (qspec_then `3` mp_tac) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `w` strip_assume_tac) >>
  mp_tac (Q.INST [`t` |-> `pt.fdp_target`, `u` |-> `w`, `c` |-> `cut`,
    `runner` |-> `fr.hfr_runner`, `idx` |-> `pt.fdp_target.vs_inst_idx + 3`,
    `ai` |-> `ai`, `ni` |-> `ni`, `mi` |-> `mi`, `bi` |-> `bi`,
    `size_op` |-> `size_op`, `sz` |-> `sz`, `plus31` |-> `plus31`,
    `mask` |-> `mask`, `aligned` |-> `aligned`, `out` |-> `out`,
    `fuel` |-> `fuel`, `ctx` |-> `fr.hfr_target`] fmp_dyn_dalloca_bump_site) >>
  qpat_x_assum `xs = TAKE 4 _` kall_tac >>
  qpat_x_assum `xs = [_;_;_;_]` SUBST_ALL_TAC >>
  simp[Abbr `pt`] >> gvs[]
QED

Theorem fmp_dyn_block_decode_layout:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\ decode_stop G tn fr.hfr_fn s ==>
  decode_abort_prefix_at b' t /\ get_instruction b' t.vs_inst_idx = SOME i /\
  !k. ?u. exec_block k fr.hfr_target b' t = Abort Revert_abort u
Proof
  simp[fmp_handoff_point_def] >> strip_tac >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\ decode_stop G tn fr.hfr_fn a` by
    simp[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  drule_all fmp_stretch_decode_abort >> strip_tac >>
  simp[] >> gen_tac >> first_x_assum (qspecl_then [`0`, `k`] strip_assume_tac) >> simp[]
QED

Theorem fmp_dyn_block_decode_stop:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  decode_stop G tn fr.hfr_fn s ==>
  EVERY (\v. ?pt. fmp_dyn_visit fr D pt v)
    (o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t)) /\
  !k. ?u. exec_block k fr.hfr_target b' t = Abort Revert_abort u
Proof
  strip_tac >> drule_all fmp_dyn_block_decode_layout >> strip_tac >> simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qabbrev_tac `pt = <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo; fdp_floor := fl;
      fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t; fdp_restored := F |>` >>
  qexists_tac `pt` >>
  mp_tac (Q.INST [`bb` |-> `b'`, `pt` |-> `pt`] fmp_dyn_trace_decode_stop) >>
  fs[Abbr `pt`, fmp_handoff_point_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_dyn_block_revert_layout:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\ in_revert_forward fr.hfr_fn s ==>
  ?last. revert_forward_pair b s.vs_inst_idx last /\
    revert_forward_pair b' t.vs_inst_idx (t.vs_inst_idx + (last - s.vs_inst_idx)) /\
    (!h. h <= last - s.vs_inst_idx ==>
      get_instruction b (s.vs_inst_idx + h) = get_instruction b' (t.vs_inst_idx + h)) /\
    !k. ?r u. exec_block k fr.hfr_target b' t = Abort r u
Proof
  simp[fmp_handoff_point_def] >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `?last. revert_forward_pair b s.vs_inst_idx last` by
    (`!first last. revert_forward_pair b first last ==> first < last` by
       simp[revert_forward_pair_def] >>
     gvs[in_revert_forward_def, revert_forward_at_def] >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL, arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME b /\
   revert_forward_pair b a.vs_inst_idx last` by simp[Abbr `a`, fmp_handoff_align_def] >>
  drule_all fmp_handoff_exit_fixed >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`k` |-> `0`] fmp_stretch_back_forward) >> strip_tac >>
  drule_all fmp_stretch_revert_forward >> strip_tac >>
  qexists_tac `last` >>
  fs[Abbr `a`, fmp_handoff_align_def] >>
  metis_tac[]
QED

Theorem fmp_dyn_block_revert:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\ in_revert_forward fr.hfr_fn s ==>
  EVERY (\v. ?pt. fmp_dyn_visit fr D pt v)
    (o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t)) /\
  !k. ?r u. exec_block k fr.hfr_target b' t = Abort r u
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >> drule_all fmp_dyn_block_revert_layout >> strip_tac >> simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qabbrev_tac `pt = <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo; fdp_floor := fl;
      fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t; fdp_restored := F |>` >>
  qexists_tac `pt` >>
  mp_tac (Q.INST [`bb` |-> `b'`, `pt` |-> `pt`,
    `last` |-> `t.vs_inst_idx + (last - s.vs_inst_idx)`] fmp_dyn_trace_revert) >>
  fs[Abbr `pt`, fmp_handoff_point_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_dyn_exec_prefix_next:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_prefix fr bb t n u c ==>
  exec_block fuel fr.hfr_target bb t = exec_block fuel fr.hfr_target bb u /\
  (n <> 0 ==> ?i. get_instruction bb u.vs_inst_idx = SOME i) /\
  u.vs_inst_idx = t.vs_inst_idx + n
Proof
  strip_tac >> drule_all fmp_handoff_target_run_slice >> strip_tac >>
  qpat_assum `fmp_handoff_prefix _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
  qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _`
    (qspec_then `fuel` mp_tac) >> simp[] >> strip_tac >>
  Cases_on `n = 0` >- gvs[run_insts_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, EVERY_MEM, lookup_block_MEM] >>
  `t.vs_inst_idx + PRE n < LENGTH bb.bb_instructions` by decide_tac >>
  `~is_terminator (EL (t.vs_inst_idx + PRE n) bb.bb_instructions).inst_opcode` by
    (qpat_x_assum `EVERY _ (TAKE _ _)` (qspec_then `PRE n` mp_tac o SRULE [EVERY_EL]) >>
     `n <= LENGTH (DROP t.vs_inst_idx bb.bb_instructions)` by
       (simp[LENGTH_DROP] >> decide_tac) >>
     simp[LENGTH_TAKE_EQ, EL_TAKE, EL_DROP] >> decide_tac) >>
  `SUC (t.vs_inst_idx + PRE n) < LENGTH bb.bb_instructions` by
    metis_tac[non_terminator_not_last] >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions` by (simp[] >> decide_tac) >>
  `?i. get_instruction bb u.vs_inst_idx = SOME i` by simp[get_instruction_def] >>
  conj_tac
  >- (irule fmp_handoff_exec_prefix >> simp[] >>
      qexistsl_tac [`c`, `n`] >> fs[]) >>
  fs[] >> metis_tac[]
QED

Theorem fmp_dyn_exec_prefix:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_prefix fr bb t n u c ==>
  exec_block fuel fr.hfr_target bb t = exec_block fuel fr.hfr_target bb u
Proof
  strip_tac >> drule_all fmp_dyn_exec_prefix_next >> simp[]
QED

Theorem fmp_dyn_block_kept_prefix:
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i (fmp_handoff_align s t) t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  get_instruction bb t.vs_inst_idx = SOME i /\
  fmp_handoff_prefix fr bb t 1 v c ==>
  ?visit. (?pt. fmp_dyn_visit fr D pt visit) /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb t) =
      visit :: o2DynRootsDefs$frame_visits []
        (trace_block [] d fuel fr.hfr_target fr.hfr_fn' bb v)
Proof
  strip_tac >> drule_all fmp_handoff_target_run_slice >> strip_tac >>
  fs[fmp_handoff_prefix_def] >> first_x_assum (qspec_then `fuel` strip_assume_tac) >>
  `TAKE 1 (DROP t.vs_inst_idx bb.bb_instructions) = [i]` by
    gvs[get_instruction_def, TAKE1_DROP] >>
  gvs[run_insts_singleton] >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`[]`, `fuel`, `fr.hfr_fn'`, `d`, `fr.hfr_target`] SUBST1_TAC) >>
  simp[ADD1] >> metis_tac[fmp_dyn_visit_kept]
QED

Theorem fmp_dyn_block_retpc_layout:
  wf_function fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  i.inst_opcode = RETPC_PARAM /\
  terminates (step_inst 0 fr.hfr_source i (fmp_handoff_align s t)) ==>
  ?pre v u j n.
    LENGTH pre = n /\
    EVERY (fmp_dyn_visit fr D <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo;
      fdp_floor := fl; fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t; fdp_restored := F |>) pre /\
    (pre = [(([],d,i.inst_id),fr.hfr_fn',i,t)] \/
     ?id m s1. pre = [(([],d,id),fr.hfr_fn',mk_inst id FMP_PARAM
       [Lit (n2w m)] [fr.hfr_runner],t);
       (([],d,i.inst_id),fr.hfr_fn',set_param_index (SUC m) i,s1)] /\
       s1.vs_current_bb = t.vs_current_bb /\ s1.vs_inst_idx = SUC t.vs_inst_idx) /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
      pre ++ o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' v) /\
    step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\
    fmp_handoff_prefix fr b' t n v 0 /\
    fmp_handoff_point fr D p sm lo fl (step_prov fr.hfr_params G i u)
      (step_taint i (fmp_handoff_align s t) u tn) j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  `~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a` by
    fs[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings, in_revert_forward_def] >>
  mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_retpc_step_code) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`,
    `a`, `t`, `b'`, `0`, `step_inst 0 fr.hfr_source i a`, `s.vs_gas_readings`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`u`, `n`, `v`] (map_every assume_tac o CONJUNCTS)) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  `fmp_handoff_frame fr F D sm lo fl (step_prov fr.hfr_params G i u)
    (step_taint i (fmp_handoff_align s t) u tn) (u with vs_inst_idx := SUC s.vs_inst_idx) v` by
    fs[Abbr `a`, fmp_handoff_align_def] >>
  mp_tac (Q.INST [`sm1` |-> `sm`, `lo1` |-> `lo`] fmp_handoff_ordinary_post) >>
  impl_tac >- fs[Abbr `a`, fmp_handoff_align_def] >>
  simp[Abbr `a`, gas_prefix_def] >> disch_then (qx_choose_then `j` assume_tac) >>
  qabbrev_tac `xs = TAKE n (DROP t.vs_inst_idx b'.bb_instructions)` >>
  qabbrev_tac `pt = <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo; fdp_floor := fl;
    fdp_prov := G; fdp_taint := tn; fdp_inst := i;
    fdp_source := s; fdp_target := t; fdp_restored := F |>` >>
  `LENGTH xs = n` by
    (drule_all fmp_handoff_target_run_slice >> disch_tac >>
     qpat_assum `fmp_handoff_prefix _ _ _ _ _ _`
       (qspec_then `0` mp_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
     simp[] >> strip_tac >>
     `n <= LENGTH (DROP t.vs_inst_idx b'.bb_instructions)` by (simp[] >> decide_tac) >>
     simp[Abbr `xs`, LENGTH_TAKE_EQ]) >>
  `fmp_dyn_expansion fr pt xs` by
    (qpat_x_assum `xs = [_] \/ _` strip_assume_tac >>
     fs[fmp_dyn_expansion_def, Abbr `pt`, Abbr `xs`, mk_inst_def, set_param_index_def]) >>
  mp_tac (Q.INST [`pt` |-> `pt`, `bb` |-> `b'`, `u` |-> `v`, `c` |-> `0`]
    fmp_dyn_trace_expansion_layout) >>
  impl_tac >- (simp[Abbr `pt`] >> simp[Abbr `xs`]) >>
  disch_then (qx_choose_then `pre` strip_assume_tac) >>
  qexistsl_tac [`pre`, `v`, `j`] >> simp[Abbr `pt`] >>
  `EL 0 pre = (([],d,(EL 0 xs).inst_id),fr.hfr_fn',EL 0 xs,t)` by
    (qpat_x_assum `!j. j < LENGTH xs ==> ?s0. EL j pre = _ /\ _` (qspec_then `0` mp_tac) >>
     `0 < LENGTH xs` by decide_tac >>
     simp[run_insts_def] >> simp[venom_state_component_equality]) >>
  qpat_x_assum `xs = [_] \/ _` strip_assume_tac
  >- (Cases_on `pre` >> gvs[Abbr `xs`, LENGTH_EQ_NUM_compute]) >>
  qpat_x_assum `!j. j < LENGTH xs ==> ?s0. EL j pre = _ /\ _` (qspec_then `1` mp_tac) >>
  fs[Abbr `xs`, run_insts_singleton, ADD1] >>
  disch_then (qx_choose_then `s0` strip_assume_tac) >>
  disj2_tac >> qexistsl_tac [`id`, `m`, `s0 with vs_inst_idx := SUC t.vs_inst_idx`] >>
  `s0.vs_current_bb = t.vs_current_bb` by
    (qpat_assum `step_inst fuel fr.hfr_target _ t = OK s0`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
         (SPEC_ALL step_preserves_control_flow))) >>
     simp[is_terminator_def, mk_inst_def]) >>
  Cases_on `pre` >> gvs[LENGTH_EQ_NUM_compute, mk_inst_def, set_param_index_def, ADD1]
QED

Theorem fmp_dyn_block_invoke_layout:
  wf_function fr.hfr_fn' /\
  fr.hfr_context = observed.cu_context /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
  out.fpo_function = fr.hfr_fn' /\
  o2FmpLoweringHandoffDefs$fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
  o2FmpLoweringHandoffDefs$fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_fn /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
    fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\
  i.inst_opcode = INVOKE ==>
  ?restores tb i' sm0 cut.
    fmp_handoff_prefix fr b' t (LENGTH restores) tb 0 /\
    EVERY (fmp_dyn_visit fr D <| fdp_prefix := p; fdp_sites := sm; fdp_lo := lo;
      fdp_floor := fl; fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := t; fdp_restored := F |>) restores /\
    (restores = [] /\ tb = t \/ ?id v. restores =
      [(([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],t)]) /\
    sm0 SUBMAP sm /\
    t.vs_current_bb = tb.vs_current_bb /\
    i'.inst_opcode = INVOKE /\
    (i'.inst_outputs = i.inst_outputs \/ i'.inst_outputs = i.inst_outputs ++ [fr.hfr_runner]) /\
    get_instruction b' tb.vs_inst_idx = SOME i' /\
    fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s tb) tb /\
    ((o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
      restores ++ [(([],d,i'.inst_id),fr.hfr_fn',i',tb)] /\
      (!w. exec_block fuel fr.hfr_target b' t <> OK w)) \/
     ?pr sm1 lo1 j tn1 u v.
       o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
         restores ++ (([],d,i'.inst_id),fr.hfr_fn',i',tb) :: o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' v) /\
       exec_block fuel fr.hfr_target b' t = exec_block fuel fr.hfr_target b' v /\
       sm1 = sm0 /\ u.vs_current_bb = s.vs_current_bb /\
       v.vs_current_bb = tb.vs_current_bb /\ v.vs_inst_idx = SUC tb.vs_inst_idx /\
       fmp_handoff_point fr D pr sm1 lo1 fl (DRESTRICT G (COMPL (set i.inst_outputs))) tn1
         j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
       frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
         fr.hfr_source fr.hfr_fn fr.hfr_filling pr (u with vs_inst_idx := SUC s.vs_inst_idx) v)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  mp_tac (Q.INST [`fr` |-> `fr`, `rpolicy` |-> `rpolicy`, `sp` |-> `sp`,
    `observed` |-> `observed`, `out` |-> `out`] fmp_handoff_invoke_sites_layout) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`n`, `tb`, `i'`, `sm0`, `cut`] (map_every assume_tac o CONJUNCTS)) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  qpat_assum `fmp_handoff_point fr D _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  drule_all fmp_dyn_block_restore_layout >>
  disch_then (qspecl_then [`fuel`, `d`] (qx_choose_then `restores` (map_every assume_tac o CONJUNCTS))) >>
  `exec_block fuel fr.hfr_target b' t = exec_block fuel fr.hfr_target b' tb` by
    metis_tac[fmp_handoff_exec_prefix] >>
  qpat_x_assum `?D. sm0 SUBMAP sm /\ _` (qx_choose_then `D0` (map_every assume_tac o CONJUNCTS)) >>
  `fmp_handoff_frame_pre fr T D p sm0 cut fl G tn i (fmp_handoff_align s tb) tb` by
    (qpat_assum `fmp_handoff_frame_pre fr F D _ _ _ _ _ _ _ _ _`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
     `LIST_REL (request_agree_except D) (fmp_handoff_align s tb).vs_requests tb.vs_requests` by
       (qpat_assum `fmp_handoff_frame fr F D _ _ _ _ _ _ _`
          (mp_tac o CONJUNCT1 o MATCH_MP fmp_handoff_frame_requests) >>
        simp[fmp_handoff_align_def]) >>
     qpat_x_assum `fmp_handoff_frame_pre fr T D0 _ _ _ _ _ _ _ _ _`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
     PURE_REWRITE_TAC [fmp_handoff_frame_pre_def] >> asm_simp_tac bool_ss [] >>
     metis_tac[fmp_handoff_frame_requests]) >>
  qexistsl_tac [`restores`, `tb`, `i'`, `sm0`, `cut`] >>
  simp[] >> conj_tac
  >- (qpat_x_assum `restores = [] \/ _` strip_assume_tac >> gvs[mk_inst_def, instruction_component_equality] >>
      qpat_assum `fmp_handoff_prefix _ _ _ 0 _ _`
        (mp_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
      disch_then (qspec_then `0` (mp_tac o MATCH_MP fmp_target_run_zero)) >> simp[]) >>
  qpat_x_assum `o2DynRootsDefs$frame_visits [] (trace_block [] d fuel _ _ _ t) = _` SUBST1_TAC >>
  qpat_assum `get_instruction b' tb.vs_inst_idx = SOME i'`
    (SUBST1_TAC o Q.INST [`p` |-> `[]`, `fuel` |-> `fuel`, `fn` |-> `fr.hfr_fn'`,
      `d` |-> `d`, `ctx` |-> `fr.hfr_target`] o MATCH_MP fmp_dyn_trace_block) >>
  qpat_x_assum `exec_block fuel fr.hfr_target b' t = _` SUBST1_TAC >>
  simp[Once exec_block_def, is_terminator_def] >>
  Cases_on `step_inst fuel fr.hfr_target i' tb` >> simp[] >>
  rename1 `step_inst fuel fr.hfr_target i' tb = OK v0` >>
  qpat_x_assum `!D. _ ==> runs_rel _ _ _` (qspec_then `D` mp_tac) >>
  impl_tac >- simp[] >>
  PURE_REWRITE_TAC [runs_rel_def] >> strip_tac >>
  qpat_x_assum `!fuel'. _ ==> _` (qspec_then `fuel` mp_tac) >>
  simp[terminates_def] >> disch_then (qx_choose_then `k` mp_tac) >>
  Cases_on `step_inst k fr.hfr_source i s` >>
  simp[fmp_handoff_stop_rel_def, terminates_def] >>
  strip_tac >>
  rename1 `step_inst k fr.hfr_source i s = OK u` >>
  rename1 `fmp_handoff_point fr D (p ++ pc) sm0 lo1 fl _ tn1 j b b' _ _` >>
  `u.vs_current_bb = s.vs_current_bb /\ v0.vs_current_bb = tb.vs_current_bb` by
    (imp_res_tac step_preserves_control_flow >> fs[is_terminator_def]) >>
  `s.vs_gas_readings = pc ++ u.vs_gas_readings \/
    u.vs_gas_readings = [] /\ ?m. pc = s.vs_gas_readings ++ REPLICATE m 0w` by
    (Cases_on `u.vs_gas_readings = []` >- metis_tac[] >> disj1_tac >>
     `u.vs_gas_readings = DROP (gas_count_step k fr.hfr_source i s) s.vs_gas_readings` by
       (mp_tac (Q.SPECL [`k`,`fr.hfr_source`,`i`,`s`] (CONJUNCT1 gasCountTheory.gas_count_suffix)) >>
        simp[gasCountTheory.gas_count_suffix_def]) >>
     `gas_count_step k fr.hfr_source i s < LENGTH s.vs_gas_readings` by
       (qpat_assum `u.vs_gas_readings = DROP (gas_count_step _ _ _ _) _` (fn th =>
          qpat_assum `u.vs_gas_readings <> []` (mp_tac o REWRITE_RULE [th,DROP_EQ_NIL])) >> decide_tac) >>
     `pc = gas_prefix (gas_count_step k fr.hfr_source i s) s.vs_gas_readings` by metis_tac[] >>
     qpat_assum `u.vs_gas_readings = DROP (gas_count_step _ _ _ _) _` (PURE_REWRITE_TAC o single) >>
     simp[gas_prefix_def,TAKE_APPEND1,TAKE_DROP]) >>
  `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
    fr.hfr_source fr.hfr_fn fr.hfr_filling (p ++ pc)
    (u with vs_inst_idx := SUC s.vs_inst_idx) (v0 with vs_inst_idx := SUC tb.vs_inst_idx)` by
    (simp[NoAsms,o2FrameRunnerStatementTheory.frame_gas_link_def] >> conj_tac
     >- (irule frame_filling_extend >> qexists_tac `s.vs_gas_readings` >>
         conj_tac >- (qpat_assum `fr.hfr_filling = _ \/ _` mp_tac >> simp[NoAsms]) >>
         metis_tac[]) >> first_assum ACCEPT_TAC) >>
  disj2_tac >> qexistsl_tac [`p ++ pc`, `lo1`, `j`, `tn1`, `u`,
    `v0 with vs_inst_idx := SUC tb.vs_inst_idx`] >> simp[] >>
  simp[Once exec_block_def, is_terminator_def]
QED

Theorem fmp_dyn_kept_fetch:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i s t /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
  ~MEM i.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM] /\
  (~restored ==> ~is_terminator i.inst_opcode) ==>
  get_instruction bb t.vs_inst_idx = SOME i
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `pre_fmp_opcode i.inst_opcode` by metis_tac[pre_fmp_syntax_ok_opcode, MEM] >>
  `~MEM i.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by fs[MEM] >>
  fs[fmp_focus_rel_at_def] >>
  mp_tac (Q.INST [`fn` |-> `fr.hfr_fn`, `fn'` |-> `fr.hfr_fn'`, `inst` |-> `i`,
    `infos` |-> `fr.hfr_infos`, `ctx` |-> `fr.hfr_context`, `runner` |-> `fr.hfr_runner`,
    `fmp0` |-> `w2n fr.hfr_root.vs_initial_fmp`, `raw0` |-> `w2n fr.hfr_raw_fmp`,
    `eb` |-> `fmp_frame_base (w2n fr.hfr_raw_fmp) stk`, `elo` |-> `fr.hfr_entry_lo`,
    `PG` |-> `fr.hfr_params`, `tv` |-> `tn.t_var`] fmp_frame_target_fetch_at) >>
  impl_tac >- simp[MEM] >> simp[]
QED

Definition fmp_dyn_block_point_def:
  fmp_dyn_block_point fr D bb pt <=>
    ~pt.fdp_restored /\ ?b. fmp_handoff_point fr D pt.fdp_prefix pt.fdp_sites
      pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst b bb
      pt.fdp_source pt.fdp_target /\
    frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
      fr.hfr_source fr.hfr_fn fr.hfr_filling pt.fdp_prefix pt.fdp_source pt.fdp_target
End

Definition fmp_dyn_block_entry_def:
  fmp_dyn_block_entry fr D t <=>
    !tphi. enters_block fr.hfr_fn' t tphi ==>
      ?bb pt. lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
        fmp_dyn_block_point fr D bb pt /\
        (tphi = pt.fdp_target \/
         ?id bound. get_instruction bb tphi.vs_inst_idx =
           SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
           !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi 1 pt.fdp_target)
End

Theorem fmp_dyn_block_terminator_layout:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
    fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  is_terminator i.inst_opcode ==>
  ?restores jump.
    (restores = [] \/ ?id v. restores =
      [(([],d,id),fr.hfr_fn',mk_inst id ASSIGN [Var v] [fr.hfr_runner],t)]) /\
    EVERY (\visit. ?pt. fmp_dyn_visit fr D pt visit) restores /\
    o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
      restores ++ [(([],d,i.inst_id),fr.hfr_fn',i,jump.fdp_target)] /\
    jump.fdp_sites SUBMAP sm /\ jump.fdp_prov = G /\
    jump.fdp_source = s /\ jump.fdp_inst = i /\ jump.fdp_restored /\
    jump.fdp_target.vs_inst_idx = t.vs_inst_idx + LENGTH restores /\
    jump.fdp_target.vs_current_bb = t.vs_current_bb /\
    fmp_dyn_visit fr D jump (([] : (num # num) list,d,i.inst_id),fr.hfr_fn',i,jump.fdp_target) /\
    !w tphi. exec_block fuel fr.hfr_target b' t = OK w /\ ~w.vs_halted /\
      enters_block fr.hfr_fn' w tphi ==>
      ?lbl bb next.
        MEM i.inst_opcode [JMP; JNZ; DJMP] /\
        step_inst 0 fr.hfr_source i (fmp_handoff_align s jump.fdp_target) =
          OK (jump_to lbl (fmp_handoff_align s jump.fdp_target)) /\
        w = jump_to lbl jump.fdp_target /\
        enters_block fr.hfr_fn (jump_to lbl s) next.fdp_source /\
        next.fdp_prov = entry_prov fr.hfr_fn (jump_to lbl s) G /\
        next.fdp_sites = jump.fdp_sites /\
        lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bb /\
        fmp_dyn_block_point fr D bb next /\
        (tphi = next.fdp_target \/
         ?id bound. get_instruction bb tphi.vs_inst_idx =
           SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
           !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi 1 next.fdp_target)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule_all fmp_handoff_restore_prefix_sites >>
  disch_then (qx_choosel_then [`n`, `tb`, `sm0`, `cut`] (map_every assume_tac o CONJUNCTS)) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  `fmp_handoff_frame_pre fr F D p sm lo fl G tn i (fmp_handoff_align s t) t` by simp[Abbr `a`] >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  drule_all fmp_dyn_block_restore_visits >>
  disch_then (qspecl_then [`fuel`, `d`] (qx_choose_then `restores` (map_every assume_tac o CONJUNCTS))) >>
  `lookup_block tb.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by simp[] >>
  `get_instruction b' tb.vs_inst_idx = SOME i` by
    (`~MEM i.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM]` by metis_tac[is_terminator_def, MEM] >>
     mp_tac (Q.INST [`restored` |-> `T`, `s` |-> `a`, `t` |-> `tb`, `sm` |-> `sm0`,
       `lo` |-> `cut`, `bb` |-> `b'`] fmp_dyn_kept_fetch) >> simp[]) >>
  qabbrev_tac `jump = <| fdp_prefix := p; fdp_sites := sm0; fdp_lo := cut; fdp_floor := fl;
      fdp_prov := G; fdp_taint := tn; fdp_inst := i;
      fdp_source := s; fdp_target := tb; fdp_restored := T |>` >>
  `a = fmp_handoff_align s tb` by simp[Abbr `a`, fmp_handoff_align_def] >>
  `tb.vs_inst_idx = t.vs_inst_idx + n` by
    (qpat_assum `fmp_handoff_prefix fr b' t n tb 0`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
     simp[fmp_target_run_def] >> strip_tac >>
     qpat_assum `!k. ?t'. _ /\ _ /\ tb = _` (qspec_then `0` strip_assume_tac) >>
     qpat_assum `tb = _` (mp_tac o Q.AP_TERM `(\u:venom_state. u.vs_inst_idx)`) >> simp[]) >>
  `o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' tb) =
    [(([],d,i.inst_id),fr.hfr_fn',i,tb)]` by
    (drule fmp_dyn_trace_block >>
     disch_then (qspecl_then [`[]`, `fuel`, `fr.hfr_fn'`, `d`, `fr.hfr_target`] SUBST1_TAC) >>
     Cases_on `step_inst fuel fr.hfr_target i tb` >> simp[]) >>
  qexistsl_tac [`restores`, `jump`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[Abbr `jump`, fmp_dyn_visit_def] >>
  conj_tac >-
    (conj_tac >- metis_tac[] >>
     ONCE_REWRITE_TAC [ADD_COMM] >> metis_tac[]) >>
  qx_genl_tac [`w`, `tphi`] >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `exec_block fuel fr.hfr_target b' tb = OK w` by metis_tac[fmp_handoff_exec_prefix] >>
  `step_inst fuel fr.hfr_target i tb = OK w` by
    (qpat_x_assum `exec_block fuel fr.hfr_target b' tb = OK w` mp_tac >>
     simp[Once exec_block_def] >> Cases_on `step_inst fuel fr.hfr_target i tb` >> simp[AllCaseEqs()]) >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[venomExecProofsTheory.step_inst_ok_terminator_jump, MEM] >>
  `i.inst_opcode <> INVOKE` by metis_tac[is_terminator_def] >>
  `terminates (step_inst 0 fr.hfr_source i a)` by
    (mp_tac (Q.INST [`fr` |-> `fr`] fmp_handoff_backward_proved) >>
     impl_tac >- metis_tac[] >> simp[fmp_handoff_backward_def] >>
     disch_then (qspecl_then [`D`, `p`, `sm`, `lo`, `fl`, `G`, `tn`, `i`, `b`, `b'`, `s`, `t`, `fuel`] mp_tac) >>
     simp[Abbr `a`, terminates_def, MEM]) >>
  qpat_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o MATCH_MP fmp_handoff_pre_reachable) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`, `stk`] strip_assume_tac) >>
  `?lbl. step_inst 0 fr.hfr_source i a = OK (jump_to lbl a)` by
    (mp_tac (Q.INST [`inst` |-> `i`, `k` |-> `0`, `C` |-> `fr.hfr_source`,
      `s` |-> `a`, `t` |-> `a`, `r` |-> `step_inst 0 fr.hfr_source i a`] jump_success_transport) >>
     simp[] >> metis_tac[]) >>
  `fmp_handoff_reach fr p i G tn a` by
    (qpat_assum `fmp_handoff_frame_pre fr F D p sm lo fl G tn i _ t`
       (mp_tac o REWRITE_RULE [fmp_handoff_frame_pre_def]) >> simp[Abbr `a`]) >>
  Q.SUBGOAL_THEN `?ss. stack_gas_variant stk ss /\
    frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling)
      fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i
      (a with vs_gas_readings := s.vs_gas_readings)` ASSUME_TAC
  >- (drule_all fmp_handoff_reach_fixed >> strip_tac >>
     qexists_tac `ss` >> simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
  drule_all fmp_stretch_jump_step >> disch_then (qx_choose_then `jump_bb` strip_assume_tac) >>
  `w = jump_to lbl tb` by metis_tac[optionTheory.SOME_11, exec_result_11] >>
  qpat_x_assum `w = jump_to lbl tb` SUBST_ALL_TAC >>
  qpat_assum `enters_block fr.hfr_fn' (jump_to lbl tb) tphi`
    (mp_tac o MATCH_MP frame_continuation_entry) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?bb. lookup_block tphi.vs_current_bb _ = SOME bb /\ _`
    (qx_choose_then `entered_bb` strip_assume_tac) >>
  `tphi.vs_current_bb = lbl` by fs[jump_to_def] >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `wf_function fr.hfr_fn` by metis_tac[fmp_stretch_source_sites_static] >>
  `fn_labels fr.hfr_fn' = fn_labels fr.hfr_fn` by metis_tac[fmp_stage_lowered_shape] >>
  `MEM lbl (fn_labels fr.hfr_fn')` by
    (PURE_REWRITE_TAC [fn_labels_def, MEM_MAP] >> metis_tac[lookup_block_label, lookup_block_MEM]) >>
  `MEM lbl (MAP (\bb. bb.bb_label) fr.hfr_fn.fn_blocks)` by metis_tac[fn_labels_def] >>
  drule_all fmp_stretch_back_block_entry >>
  disch_then (qx_choosel_then [`s1`, `j`] strip_assume_tac) >>
  `~decode_stop G tn fr.hfr_fn a` by simp[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  `DRESTRICT sm0 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    fr.hfr_entry_sites` by metis_tac[] >>
  drule_all fmp_handoff_jump_landed_layout >>
  disch_then (qx_choosel_then [`b1`, `next_bb`, `u`, `m`, `t1`, `lo1`, `fl1`]
    (map_every assume_tac o CONJUNCTS)) >>
  `u = tphi` by metis_tac[enters_block_def, optionTheory.SOME_11, exec_result_11] >>
  qpat_x_assum `u = tphi` SUBST_ALL_TAC >>
  `entered_bb = next_bb` by metis_tac[optionTheory.SOME_11, jump_to_def] >>
  qpat_x_assum `entered_bb = next_bb` SUBST_ALL_TAC >>
  `enters_block fr.hfr_fn (jump_to lbl s)
      (s1 with vs_gas_readings := s.vs_gas_readings)` by
    (qpat_assum `enters_block fr.hfr_fn (jump_to lbl a) s1`
       (mp_tac o Q.INST [`ws` |-> `s.vs_gas_readings`] o MATCH_MP enters_block_gas_update) >>
     simp[Abbr `a`, fmp_handoff_align_def, jump_to_def, venom_state_component_equality]) >>
  `~s.vs_halted` by
    (mp_tac (ASSUME ``~a.vs_halted``) >>
     PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (a = fmp_handoff_align s t)``),
       fmp_handoff_align_def,venom_state_accfupds,combinTheory.K_THM] >> simp[]) >>
  `step_inst 0 fr.hfr_source i s = OK (jump_to lbl s)` by
    (mp_tac (Q.INST [`inst` |-> `i`, `k` |-> `0`, `C` |-> `fr.hfr_source`,
       `C'` |-> `fr.hfr_source`, `s` |-> `a`, `t` |-> `s`, `r` |-> `OK (jump_to lbl a)`]
       jump_success_transport) >>
     impl_tac >- simp[Abbr `a`,fmp_handoff_align_def,terminates_def] >>
     disch_then (qx_choose_then `lab` strip_assume_tac) >>
     `lab = lbl` by (qpat_assum `OK (jump_to lbl a) = OK (jump_to lab a)`
       (mp_tac o REWRITE_RULE [exec_result_11]) >>
       disch_then (mp_tac o Q.AP_TERM `(\u:venom_state. u.vs_current_bb)`) >> simp[jump_to_def]) >>
     metis_tac[]) >>
  `t1.vs_gas_readings = t.vs_gas_readings` by
    (assume_tac (ASSUME ``fmp_handoff_prefix fr next_bb tphi m t1 0``) >>
     qpat_assum `fmp_handoff_prefix fr next_bb tphi m t1 0`
       (strip_assume_tac o REWRITE_RULE [fmp_handoff_prefix_def]) >>
     mp_tac (Q.INST [`k` |-> `0`, `C` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
       `b` |-> `next_bb`, `s` |-> `tphi`, `t` |-> `t1`, `n` |-> `m`] frame_prefix_readings) >>
     impl_tac >- (simp[] >>
       mp_tac (ASSUME ``EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
          (TAKE m (DROP tphi.vs_inst_idx next_bb.bb_instructions))``) >>
       POP_ASSUM_LIST (K ALL_TAC) >> PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> metis_tac[]) >> simp[jump_to_def]) >>
  `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e) fr.hfr_source fr.hfr_fn
      fr.hfr_filling p (s1 with vs_gas_readings := s.vs_gas_readings) t1` by
    (mp_tac (Q.SPECL [`\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
       `fr.hfr_source`,`fr.hfr_fn`,`fr.hfr_filling`,`p`,`s`,`t`,`b`,`i`,
       `jump_to lbl s`,`s1 with vs_gas_readings := s.vs_gas_readings`,`t1`]
       (cj 2 frame_gas_link_step)) >>
     `i.inst_opcode <> RET` by
       (mp_tac (ASSUME ``MEM i.inst_opcode [JMP; JNZ; DJMP]``) >> POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> strip_tac >> simp[]) >>
     simp[jump_to_def]) >>
  `fmp_handoff_point fr D p sm0 lo1 fl1 (entry_prov fr.hfr_fn (jump_to lbl s) G)
      (entry_taint_vars fr.hfr_fn (jump_to lbl s) tn) j b1 next_bb
      (s1 with vs_gas_readings := s.vs_gas_readings) t1` by
    (qpat_assum `fmp_handoff_point fr D p sm0 lo1 fl1 _ _ j b1 next_bb s1 t1`
       (mp_tac o MATCH_MP fmp_handoff_point_readings) >>
     simp[Abbr `a`, fmp_handoff_align_def, entry_prov_def, entry_taint_vars_def, jump_to_def]) >>
  qexistsl_tac [`lbl`, `next_bb`, `<| fdp_prefix := p; fdp_sites := sm0; fdp_lo := lo1; fdp_floor := fl1;
    fdp_prov := entry_prov fr.hfr_fn (jump_to lbl s) G;
    fdp_taint := entry_taint_vars fr.hfr_fn (jump_to lbl s) tn; fdp_inst := j;
    fdp_source := s1 with vs_gas_readings := s.vs_gas_readings; fdp_target := t1; fdp_restored := F |>`] >>
  qpat_x_assum `a = fmp_handoff_align s tb` SUBST_ALL_TAC >>
  simp[fmp_dyn_block_point_def] >>
  rpt conj_tac
  >~ [`?b. fmp_handoff_point _ _ _ _ _ _ _ _ _ b _ _ _`]
  >- (qexists_tac `b1` >> simp[]) >>
  metis_tac[MEM]
QED

Theorem fmp_dyn_ordinary_kept_sites:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~MEM i.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM] /\ ~is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?v j.
    fmp_handoff_prefix fr b' t 1 v (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings)
      sm lo fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> PHI` by metis_tac[venomExecProofsTheory.step_inst_ok_imp_not_phi] >>
  `i.inst_opcode <> INVOKE` by fs[MEM] >>
  drule_all fmp_handoff_source_ordinary_opcode >>
  disch_then strip_assume_tac
  >- metis_tac[MEM]
  >- metis_tac[MEM]
  >- metis_tac[MEM]
  >- (`i.inst_opcode <> GAS` by fs[MEM] >>
      drule_all fmp_handoff_scalar_ordinary_sites >> simp[gas_prefix_def]) >>
  drule_all fmp_handoff_kept_ordinary_sites >> simp[]
QED

Theorem fmp_dyn_ordinary_kept_layout:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~MEM i.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM] /\ ~is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u ==>
  ?v sm1 lo1 j.
    fmp_handoff_prefix fr b' t 1 v (if i.inst_opcode = GAS then 1 else 0) /\
    fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings)
      sm1 lo1 fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
      j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >> drule_all fmp_dyn_ordinary_kept_sites >> metis_tac[]
QED

Theorem fmp_dyn_ordinary_source_ok:
  wf_function fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~MEM i.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM] /\ ~is_terminator i.inst_opcode /\
  step_inst fuel fr.hfr_target i t = OK v ==>
  ?u. step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  `i.inst_opcode <> PHI` by metis_tac[venomExecProofsTheory.step_inst_ok_imp_not_phi] >>
  `terminates (step_inst 0 fr.hfr_source i a)` by
    (Cases_on `i.inst_opcode = PARAM`
     >- (`fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
           fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
         drule_all fmp_handoff_source_param >> simp[]) >>
     `~MEM i.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; PARAM; SETFMP]` by fs[MEM] >>
     `terminates (step_inst fuel fr.hfr_target i t)` by simp[terminates_def] >>
     drule_all fmp_handoff_exit_fixed >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     drule_all fmp_stretch_back_kept_nonparam >> simp[]) >>
  `i.inst_opcode <> INVOKE` by fs[MEM] >>
  `~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a` by
    fs[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings, in_revert_forward_def] >>
  Cases_on `step_inst 0 fr.hfr_source i a` >> simp[]
  >- metis_tac[step_inst_halt_opcodes, is_terminator_def, MEM]
  >- (rename1 `step_inst 0 fr.hfr_source i a = Abort reason u` >>
      Q.SUBGOAL_THEN `(?st. Abort reason u = Halt st) \/ (?r st. Abort reason u = Abort r st)` assume_tac
      >- simp[] >>
      drule_all (Q.INST [`r` |-> `Abort reason u`] fmp_handoff_step_stop_kind) >>
      disch_then (DISJ_CASES_THEN assume_tac)
      >- metis_tac[is_terminator_def, MEM] >>
      drule_all (Q.INST [`r` |-> `Abort reason u`, `zs0` |-> `s.vs_gas_readings`] fmp_handoff_kept_abort_layout) >>
      disch_then (qx_choose_then `q` (map_every assume_tac o CONJUNCTS)) >>
      qpat_assum `!k. step_inst k fr.hfr_target i t = q` (qspec_then `fuel` assume_tac) >>
      Cases_on `q` >> gvs[fmp_handoff_stop_rel_def])
  >- (rename1 `step_inst 0 fr.hfr_source i a = IntRet ir u` >>
      qpat_x_assum `step_inst 0 fr.hfr_source i a = IntRet ir u` mp_tac >>
      simp[step_inst_non_invoke] >> metis_tac[step_inst_base_intret_opcodes, is_terminator_def, MEM]) >>
  fs[terminates_def]
QED

Theorem fmp_dyn_block_ordinary_sites:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
    fr.hfr_source fr.hfr_fn fr.hfr_filling p s t /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  ~MEM i.inst_opcode [SETFMP; DALLOCA; INVOKE; RETPC_PARAM] /\ ~is_terminator i.inst_opcode ==>
  (?pt. fmp_dyn_visit fr D pt (([] : (num # num) list,d,i.inst_id),fr.hfr_fn',i,t)) /\
    ((o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
        [(([],d,i.inst_id),fr.hfr_fn',i,t)] /\
      (!w. exec_block fuel fr.hfr_target b' t <> OK w)) \/
     ?j u v.
       o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t) =
         (([],d,i.inst_id),fr.hfr_fn',i,t) :: o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' v) /\
       exec_block fuel fr.hfr_target b' t = exec_block fuel fr.hfr_target b' v /\
       v.vs_current_bb = t.vs_current_bb /\ v.vs_inst_idx = SUC t.vs_inst_idx /\
       u.vs_current_bb = s.vs_current_bb /\ i.inst_opcode <> PHI /\
       step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u /\
       fmp_handoff_point fr D (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings)
         sm lo fl (step_prov fr.hfr_params G i u) (step_taint i (fmp_handoff_align s t) u tn)
         j b b' (u with vs_inst_idx := SUC s.vs_inst_idx) v /\
       frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
         fr.hfr_source fr.hfr_fn fr.hfr_filling
         (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings)
         (u with <| vs_inst_idx := SUC s.vs_inst_idx;
                  vs_gas_readings :=
                    DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings |>) v)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  `i.inst_opcode <> INVOKE` by fs[MEM] >>
  `get_instruction b' t.vs_inst_idx = SOME i` by metis_tac[fmp_dyn_kept_fetch] >>
  qpat_assum `frame_gas_link _ _ _ _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [o2FrameRunnerStatementTheory.frame_gas_link_def]) >>
  conj_tac
  >- (irule fmp_dyn_visit_kept >> simp[] >>
      qexistsl_tac [`G`, `fl`, `lo`, `p`, `F`, `s`, `sm`, `tn`] >> simp[]) >>
  qpat_assum `get_instruction b' t.vs_inst_idx = SOME i`
    (SUBST1_TAC o Q.INST [`p` |-> `[]`, `fuel` |-> `fuel`, `fn` |-> `fr.hfr_fn'`,
      `d` |-> `d`, `ctx` |-> `fr.hfr_target`] o MATCH_MP fmp_dyn_trace_block) >>
  Cases_on `?v0. step_inst fuel fr.hfr_target i t = OK v0`
  >- (pop_assum (qx_choose_then `v0` assume_tac) >> simp[] >>
      drule_all fmp_dyn_ordinary_source_ok >> disch_then (qx_choose_then `u` assume_tac) >>
      drule_all fmp_dyn_ordinary_kept_sites >>
      disch_then (qx_choosel_then [`v`, `j`] strip_assume_tac) >>
      `v = v0 with vs_inst_idx := SUC t.vs_inst_idx` by
        (drule_all fmp_handoff_target_run_slice >> strip_tac >>
         `TAKE 1 (DROP t.vs_inst_idx b'.bb_instructions) = [i]` by
           gvs[get_instruction_def, TAKE1_DROP] >>
         qpat_assum `fmp_handoff_prefix _ _ _ _ _ _`
           (qspec_then `fuel` mp_tac o CONJUNCT1 o REWRITE_RULE [fmp_handoff_prefix_def]) >>
         simp[run_insts_singleton, ADD1]) >>
      `v.vs_current_bb = t.vs_current_bb /\ v.vs_inst_idx = SUC t.vs_inst_idx` by
        (qpat_assum `step_inst fuel fr.hfr_target i t = OK v0`
           (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] step_preserves_control_flow)) >> simp[]) >>
      `u.vs_current_bb = s.vs_current_bb` by
        (qpat_assum `step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u`
           (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] step_preserves_control_flow)) >>
         simp[fmp_handoff_align_def]) >>
      `i.inst_opcode <> PHI` by
        metis_tac[venomExecProofsTheory.step_inst_ok_imp_not_phi] >>
      `step_inst 0 fr.hfr_source i s =
        OK (u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings)` by
        (mp_tac (Q.INST [`del` |-> `\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
           `C` |-> `fr.hfr_source`, `fn` |-> `fr.hfr_fn`, `gs` |-> `fr.hfr_filling`] frame_local_replay) >>
         simp[GSYM fmp_handoff_align_def] >>
         Cases_on `step_inst 0 fr.hfr_source i s` >> fs[stateEquivTheory.lift_result_def,fmp_handoff_align_def]) >>
      `v.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
        (qpat_assum `fmp_handoff_prefix _ _ _ _ _ _`
           (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_prefix_def]) >>
         mp_tac (Q.INST [`k` |-> `0`, `C` |-> `fr.hfr_target`, `fn` |-> `fr.hfr_fn'`,
           `b` |-> `b'`, `s` |-> `t`, `t` |-> `v`, `n` |-> `1`] frame_prefix_readings) >>
         impl_tac >- fs[EVERY_MEM] >> simp[]) >>
      `frame_gas_link (\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e)
         fr.hfr_source fr.hfr_fn fr.hfr_filling
         (p ++ gas_prefix (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings)
         (u with <|vs_inst_idx := SUC s.vs_inst_idx;
          vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings|>) v` by
        (mp_tac (Q.SPECL [`\e. FST e <> fr.hfr_fn.fn_name /\ fr.hfr_del e`,
           `fr.hfr_source`, `fr.hfr_fn`, `fr.hfr_filling`, `p`, `s`, `t`, `b`, `i`,
           `u with vs_gas_readings := DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings`, `v`]
           (CONJUNCT1 frame_gas_link_step)) >> simp[]) >>
      disj2_tac >> qexistsl_tac [`j`, `u`, `v`] >>
      simp[] >> metis_tac[fmp_dyn_exec_prefix]) >>
  disj1_tac >> Cases_on `step_inst fuel fr.hfr_target i t` >>
  fs[Once exec_block_def]
QED

Theorem fmp_dyn_fmp_op_source_ok:
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  MEM i.inst_opcode [DALLOCA; RETPC_PARAM; SETFMP] ==>
  ?u. step_inst 0 fr.hfr_source i (fmp_handoff_align s t) = OK u
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  `terminates (step_inst 0 fr.hfr_source i a)` by
    (Cases_on `i.inst_opcode = SETFMP`
     >- (drule_all fmp_stretch_back_setfmp >> simp[]) >>
     `MEM i.inst_opcode [DALLOCA; RETPC_PARAM]` by fs[MEM] >>
     drule_all fmp_stretch_back_fmp_ops >> simp[]) >>
  Cases_on `step_inst 0 fr.hfr_source i a` >> simp[]
  >- (drule step_inst_halt_opcodes >> fs[MEM])
  >- (drule step_inst_abort_opcodes >> fs[MEM])
  >- (`i.inst_opcode <> INVOKE` by fs[MEM] >>
      rename1 `step_inst 0 fr.hfr_source i a = IntRet ir u` >>
      qpat_x_assum `step_inst 0 fr.hfr_source i a = IntRet ir u` mp_tac >>
      simp[step_inst_non_invoke] >>
      disch_then (mp_tac o MATCH_MP (SPEC_ALL step_inst_base_intret_opcodes)) >>
      fs[MEM]) >>
  fs[terminates_def]
QED

Definition fmp_dyn_block_covered_def:
  fmp_dyn_block_covered fr D b' d fuel t <=>
    EVERY (\visit. ?pt. fmp_dyn_visit fr D pt visit)
      (o2DynRootsDefs$frame_visits [] (trace_block [] d fuel fr.hfr_target fr.hfr_fn' b' t)) /\
    !w. exec_block fuel fr.hfr_target b' t = OK w /\ ~w.vs_halted ==>
      fmp_dyn_block_entry fr D w
End
