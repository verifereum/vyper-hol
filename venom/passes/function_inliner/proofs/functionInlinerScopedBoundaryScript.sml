Theory functionInlinerScopedBoundary
Ancestors
  functionInlinerScopedBoundaryReplay functionInlinerScopedBoundaryCfg
  functionInlinerSpliceHistory functionInlinerScopedRoom functionInlinerRestoreLive
  extendRestoreGeometry pointerConfinedDefs functionInlinerRestoreContract
  functionInlinerRestoreDiscipline relation functionInlinerSiteFitEntry
  functionInlinerSiteFitCall functionInlinerSiteFitBlock
  functionInlinerSiteFitHistoryMaps functionInlinerSiteFitOrdinarySupport unitShapeDefs
  fmpRestoreCheck functionInlinerSiteReplayReturnFrames functionInlinerSiteStep
  functionInlinerSiteShape frameRawProjection contextRawReachable
  lowerDloadPtrRawReachable taintAgree contextCodegenRelProps frameFiniteExecution
  frameFiniteControl functionInlinerDefs functionInlinerSiteLayout indexedLists
  rich_list o1LowerDloadOccurrence functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerSiteInv functionInlinerContract functionInlinerOrigin
  frameOriginHistoryPreservation frameJointTransition frameExecutionPrefix
  frameSelectedDecoration frameFiniteJointDecoration loweringCallBudgetHistory
  loweringBudgetDallocaWindows o1PassLift o1LowerDloadJointRelation o1PassContract
  ptrDiscipline contextCodegenRel unitTransformDefs ctxLookupAgreeHelpers
  venomExecSemantics venomInstProps venomInst venomState venomExecProofs venomWf
  finite_map pred_set list words

Overload inl_source_point[local] =
  ``\q. case q of JointConfig stk PG G tn fn i s oms om hs h =>
    <|bp_stack := stk; bp_params := PG; bp_prov := G; bp_taint := tn;
      bp_fn := fn; bp_state := s|>``

Overload inl_boundary_splice_position[local] =
  ``\site sp dst.
    inl_splice_block_index site sp.bp_fn dst.bp_fn
      (sp.bp_state.vs_current_bb,sp.bp_state.vs_inst_idx)
      (dst.bp_state.vs_current_bb,dst.bp_state.vs_inst_idx) /\
    dst.bp_fn =
      (if sp.bp_fn = site.site_caller \/
          (sp.bp_fn = site.site_callee /\
           ?cf rest. sp.bp_stack = cf::rest /\ cf.cf_fn = site.site_caller /\
             cf.cf_state.vs_current_bb = site.site_block.bb_label /\
             cf.cf_state.vs_inst_idx = site.site_index)
       then site.site_target else sp.bp_fn)``

Triviality inl_boundary_entry_state:
  enters_block fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s ==>
  s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>
Proof
  simp_tac (srw_ss()) [enters_block_def] >> strip_tac >>
  drule_at (Pat `eval_phis _ _ = OK _`) eval_phis_no_prev >> simp[]
QED

Overload inl_boundary_unwritten[local] =
  ``\fn lbl k discarded.
    !v. v IN discarded ==> ?closing r roots.
      v IN roots /\ inl_restore_redefined_before_use fn closing r roots /\
      RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k)``

Triviality inl_boundary_value_effects:
  (i.inst_opcode = j.inst_opcode \/ is_param_opcode i.inst_opcode /\ j.inst_opcode = ASSIGN) ==>
  (lower_event_allocates (BudgetStep n p i fuel (OK post) q) <=>
   lower_event_allocates (BudgetStep m t j tfuel (OK tpost) tq)) /\
  (lower_event_consumes (BudgetStep n p i fuel (OK post) q) <=>
   lower_event_consumes (BudgetStep m t j tfuel (OK tpost) tq)) /\
  (lower_event_sets_fmp (BudgetStep n p i fuel (OK post) q) <=>
   lower_event_sets_fmp (BudgetStep m t j tfuel (OK tpost) tq))
Proof
  rw[is_param_opcode_iff, lower_event_allocates_def, lower_event_consumes_def,
     lower_event_sets_fmp_def] >> fs[]
QED

Triviality inl_boundary_record_block:
  lower_budget_path F (D,lo,explicit,C) root h marks p /\
  active_inst p.bp_fn i p.bp_state /\ is_terminator i.inst_opcode /\
  step_inst fuel C i p.bp_state = OK post /\ ~post.vs_halted /\
  enters_block p.bp_fn post entered /\ active_inst p.bp_fn next entered ==>
  ?marks' q.
    lower_budget_path F (D,lo,explicit,C) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks' q /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\ q.bp_state = entered
Proof
  strip_tac >>
  qexistsl_tac [`marks ++ MAP (\key. key IN explicit)
      (gas_events_step fuel C p.bp_fn.fn_name i p.bp_state)`,
    `p with <|bp_state := entered; bp_prov := entry_prov p.bp_fn post p.bp_prov;
       bp_taint := entry_taint_vars p.bp_fn post p.bp_taint|>`] >> simp[] >>
  irule lower_budget_path_block >> simp[] >>
  conj_tac >- (qexists_tac `next` >> simp[]) >>
  qexists_tac `entered` >> simp[]
QED

Triviality inl_first_cut_record_return_tail:
  (!C i s r. finite_step C i s r ==> T) /\
  (!C bb s r. finite_block C bb s r ==>
    !fn post entered next D lo explicit root h marks p.
      r = OK post /\ p.bp_fn = fn /\ p.bp_state = s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      (!k. s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions ==>
        MEM (EL k bb.bb_instructions).inst_opcode [ASSIGN; JMP]) /\
      enters_block fn post entered /\ active_inst fn next entered /\
      lower_budget_path F (D,lo,explicit,C) root h marks p ==>
      ?tail marks' q.
        tail <> [] /\
        (case HD tail of BudgetStep k pre i fuel result dst => pre = p | _ => F) /\
        EVERY (\event. case event of
          BudgetStep k pre i fuel result dst => MEM i.inst_opcode [ASSIGN; JMP]
          | _ => F) tail /\
        lower_budget_path F (D,lo,explicit,C) root (h ++ tail) marks' q /\
        q.bp_fn = fn /\ q.bp_stack = p.bp_stack /\ q.bp_state = entered) /\
  (!C fn s r. finite_run C fn s r ==> T)
Proof
  ho_match_mp_tac finite_step_strongind >> simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `post.vs_halted` >> gvs[] >>
      rpt gen_tac >> strip_tac >> gvs[] >>
      `active_inst p.bp_fn i p.bp_state` by
        metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active] >>
      `MEM i.inst_opcode [ASSIGN; JMP]` by
        (qpat_x_assum `!k. _ /\ _ ==> _` (qspec_then `p.bp_state.vs_inst_idx` mp_tac) >>
         fs[get_instruction_def, AllCaseEqs()]) >>
      drule (cj 1 finite_execution_realizable) >> strip_tac >>
      `step_inst n C i p.bp_state = OK post` by simp[] >>
      drule_all inl_boundary_record_block >>
      disch_then (qx_choosel_then [`tm`,`q`] strip_assume_tac) >>
      qexistsl_tac [`[BudgetStep (LENGTH h) p i n (OK post) q]`,`tm`,`q`] >> fs[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
      rename1 `finite_step C i p.bp_state (OK mid)` >>
      `active_inst p.bp_fn i p.bp_state` by
        metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active] >>
      `MEM i.inst_opcode [ASSIGN; JMP]` by
        (qpat_x_assum `!k. _ /\ _ ==> _` (qspec_then `p.bp_state.vs_inst_idx` mp_tac) >>
         fs[get_instruction_def, AllCaseEqs()]) >>
      `i.inst_opcode <> INVOKE` by fs[] >>
      drule_all finite_block_next_active >> strip_tac >>
      drule_all finite_step_nonterminator_control >> strip_tac >>
      drule (cj 1 finite_execution_realizable) >> strip_tac >>
      `step_inst n C i p.bp_state = OK mid` by simp[] >>
      drule_all inl_room_record_value_step >>
      disch_then (qx_choosel_then [`tm`,`q`] strip_assume_tac) >>
      first_x_assum (qspecl_then [`entered`,`next`,`D`,`lo`,`explicit`,
        `root`,`h ++ [BudgetStep (LENGTH h) p i n (OK mid) q]`,`tm`,`q`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choosel_then [`tail`,`tm'`,`q'`] strip_assume_tac) >>
      qpat_x_assum `lower_budget_path F _ root ((_ ++ [_]) ++ tail) tm' q'`
        (assume_tac o REWRITE_RULE [APPEND] o ONCE_REWRITE_RULE [GSYM APPEND_ASSOC]) >>
      qexistsl_tac [`BudgetStep (LENGTH h) p i n (OK mid) q::tail`,`tm'`,`q'`] >>
      fs[]) >>
  rpt strip_tac >> gvs[]
QED

Triviality inl_boundary_return_suffix_opcodes:
  MEM i.inst_opcode [RET; RETFMP] /\
  MAP inline_inst_fields code = MAP inline_inst_fields
    (FST (rewrite_inline_inst [] outs ret i 0)) ==>
  !j. MEM j code ==> MEM j.inst_opcode [ASSIGN; JMP]
Proof
  `!ops. EVERY (\j. j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP)
    (MAPi (\n rv. <|inst_id := 0; inst_opcode := ASSIGN;
      inst_operands := [rv]; inst_outputs := [EL n outs];
      inst_error_msg := NONE; inst_alloc_pin := NONE|>) ops)` by
    simp[EVERY_EL, EL_MAPi] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (mp_tac o Q.AP_TERM `EVERY (\fields. MEM (FST fields) [ASSIGN; JMP])`)) >>
  fs[EVERY_MAP, inline_inst_fields_def, rewrite_inline_inst_def, is_param_opcode_def,
     LET_THM, EVERY_APPEND] >> simp[EVERY_MEM]
QED

Triviality inl_first_cut_record_flat_return:
  inl_splice_recorded_path C C' site root troot h th p tp links /\
  lower_budget_path F (D,lo,explicit,C) root
    (h ++ [BudgetReturn (LENGTH h) p i fuel ret post bound q]) marks q /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  p.bp_fn = site.site_callee /\ tp.bp_fn = site.site_target /\
  lookup_block tp.bp_state.vs_current_bb tp.bp_fn.fn_blocks = SOME bb /\
  MEM ri.inst_opcode [RET; RETFMP] /\
  MAP inline_inst_fields (DROP tp.bp_state.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst [] outs site.site_return ri 0)) /\
  exec_block tfuel C' bb tp.bp_state = OK tpost /\
  enters_block tp.bp_fn tpost entered /\ active_inst tp.bp_fn next entered /\
  (!sp dst. MEM (sp,dst) [(p,tp);(q,tp with bp_state := entered)] ==>
    inl_boundary_splice_position site sp dst) ==>
  ?tail tq tmarks'.
    tq.bp_fn = tp.bp_fn /\ tq.bp_stack = tp.bp_stack /\ tq.bp_state = entered /\
    lower_budget_path F (D,lo,explicit,C') troot (th ++ tail) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (h ++ [BudgetReturn (LENGTH h) p i fuel ret post bound q])
      (th ++ tail) q tq (links ++ [(LENGTH h,LENGTH th)])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `finite_block C' bb tp.bp_state (OK tpost)` by
    (simp[finite_block_iff] >> qexists_tac `tfuel` >> simp[]) >>
  `!k. tp.bp_state.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions ==>
       MEM (EL k bb.bb_instructions).inst_opcode [ASSIGN; JMP]` by
    (mp_tac (Q.INST [`i` |-> `ri`, `ret` |-> `site.site_return`,
       `code` |-> `DROP tp.bp_state.vs_inst_idx bb.bb_instructions`]
       (SPEC_ALL inl_boundary_return_suffix_opcodes)) >>
     impl_tac >- simp[] >> strip_tac >>
     rpt strip_tac >> first_x_assum irule >>
     `k - tp.bp_state.vs_inst_idx < LENGTH (DROP tp.bp_state.vs_inst_idx bb.bb_instructions)`
       by (simp[LENGTH_DROP] >> decide_tac) >>
     drule EL_MEM >> simp[EL_DROP]) >>
  mp_tac (Q.SPECL [`C'`,`bb`,`tp.bp_state`,`OK tpost`] (cj 2 inl_first_cut_record_return_tail)) >>
  simp[] >>
  disch_then (qspecl_then [`entered`,`next`,`D`,`lo`,
    `explicit`,`troot`,`th`,`tmarks`,`tp`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`tail`,`tm`,`tq`] strip_assume_tac) >>
  qpat_x_assum `!sp dst. MEM _ _ ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPECL th)
      [[`p`,`tp`],[`q`,`tp with bp_state := entered`]]) >>
  Cases_on `tail` >- fs[] >>
  rename1 `lower_budget_path F _ troot (th ++ te::more) tm tq` >>
  namedCases_on `te` ["ord pre j jf res dst", "ord pre j callee cs dst",
    "ord pre j jf tret tend restored dst"]
  >- (RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
      qpat_x_assum `pre = tp` SUBST_ALL_TAC >>
      qexistsl_tac [`BudgetStep ord tp j jf res dst::more`,`tq`,`tm`] >>
      conj_tac >-
        (qpat_assum `tq.bp_fn = tp.bp_fn` (fn eq =>
           qpat_assum `tp.bp_fn = site.site_target` (ACCEPT_TAC o TRANS eq))) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule inl_splice_recorded_path_edge >> simp[] >>
      conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tm`] >> simp[]) >>
      rpt gen_tac >> rpt strip_tac >> gvs[]) >>
  fs[]
QED

Triviality inl_first_cut_record_flat_call:
  inl_splice_recorded_path C C' site root troot h th p tp links /\
  lower_budget_path F (D,lo,explicit,C) root
    (h ++ [BudgetCall (LENGTH h) p i callee cs q]) marks q /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  p.bp_fn = site.site_caller /\ p.bp_state.vs_current_bb = site.site_block.bb_label /\
  p.bp_state.vs_inst_idx = site.site_index /\
  active_inst tp.bp_fn j tp.bp_state /\ j.inst_opcode = JMP /\
  step_inst tfuel C' j tp.bp_state = OK tpost /\ ~tpost.vs_halted /\
  enters_block tp.bp_fn tpost entered /\ active_inst tp.bp_fn next entered /\
  (!sp dst. MEM (sp,dst) [(p,tp);(q,tp with bp_state := entered)] ==>
    inl_boundary_splice_position site sp dst) ==>
  ?tq tmarks'.
    tq.bp_fn = tp.bp_fn /\ tq.bp_stack = tp.bp_stack /\ tq.bp_state = entered /\
    lower_budget_path F (D,lo,explicit,C') troot
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (h ++ [BudgetCall (LENGTH h) p i callee cs q])
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq])
      q tq (links ++ [(LENGTH h,LENGTH th)])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `is_terminator j.inst_opcode` by simp[is_terminator_def] >>
  drule_all inl_boundary_record_block >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  qexistsl_tac [`tq`,`tm`] >> simp[] >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tm`] >> simp[]) >>
  qpat_x_assum `!sp dst. MEM _ _ ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPECL th)
      [[`p`,`tp`],[`q`,`tp with bp_state := entered`]]) >>
  rpt gen_tac >> strip_tac >> gvs[]
QED

Triviality inl_first_cut_record_value:
  inl_splice_recorded_path C C' site root troot h th p tp links /\
  lower_budget_path F (D,lo,explicit,C) root
    (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks q /\
  p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  active_inst tp.bp_fn j tp.bp_state /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst tfuel C' j tp.bp_state = OK tpost /\
  active_inst tp.bp_fn next (tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx) /\
  (i.inst_opcode = j.inst_opcode \/ is_param_opcode i.inst_opcode /\ j.inst_opcode = ASSIGN) /\
  (!sp dst. MEM (sp,dst) [(p,tp);
     (q,tp with bp_state := tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx)] ==>
    inl_boundary_splice_position site sp dst) ==>
  ?tq tmarks'.
    tq.bp_fn = tp.bp_fn /\ tq.bp_stack = tp.bp_stack /\
    tq.bp_state = tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx /\
    lower_budget_path F (D,lo,explicit,C') troot
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q])
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq])
      q tq (links ++ [(LENGTH h,LENGTH th)])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_room_record_value_step >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  qpat_x_assum `!sp dst. MEM _ _ ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPECL th)
      [[`p`,`tp`],
       [`q`,`tp with bp_state := tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx`]]) >>
  qexistsl_tac [`tq`,`tm`] >> simp[] >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac
  >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tm`] >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[]) >>
  irule inl_boundary_value_effects >> simp[]
QED

Triviality inl_boundary_site_distinct:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C ==>
  site.site_caller <> site.site_callee
Proof
  strip_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM call (fn_insts site.site_caller)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists_tac `site.site_block` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     qpat_x_assum `get_instruction _ _ = SOME call` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  drule_all inliner_reachable_call_target_not_self >> simp[] >> metis_tac[]
QED

Triviality inl_boundary_saved_not_selected:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_saved_activations_projected discarded vs C' lo D site sites dyn a
    (cf::stk) U suspended /\ cf.cf_fn = site.site_caller ==>
  cf.cf_state.vs_current_bb <> site.site_block.bb_label \/
  cf.cf_state.vs_inst_idx <> site.site_index
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct >> strip_tac >>
  Cases_on `suspended` >> fs[inl_saved_activations_projected_def] >>
  PairCases_on `h` >>
  gvs[inl_saved_activations_projected_def, inl_saved_frame_projected_def,
      inl_frame_projection_def] >>
  Cases_on `h1` >> fs[inl_site_frame_position_def] >>
  spose_not_then strip_assume_tac >>
  `?i. active_inst site.site_caller i cf.cf_state /\ i.inst_opcode = INVOKE` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
     qexists_tac `call` >> simp[] >>
     irule lookup_instruction_active >> metis_tac[]) >>
  `active_inst site.site_target h2.ia_inst h2.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  drule_all inliner_site_callee_entry_label >> strip_tac >>
  `i.inst_opcode <> PHI` by simp[] >>
  qpat_assum `h0.if_fn = site.site_caller` (fn fn_eq =>
    qpat_assum `h0.if_state = cf.cf_state` (fn state_eq =>
      qpat_x_assum `if _ then _ else _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [fn_eq, state_eq]))) >>
  drule_all inl_site_caller_fetch_at >>
  fs[inl_target_call_def]
QED

Triviality inl_first_cut_splice_position:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  dst.bp_fn = a.ia_fn /\ dst.bp_state = a.ia_state ==>
  inl_boundary_splice_position site
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def, inl_frame_projection_def] >>
      qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >>
      Cases_on `fn = site.site_caller` >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS)
      >- (Cases_on `s.vs_current_bb = site.site_block.bb_label` >>
          Cases_on `site.site_index < s.vs_inst_idx` >>
          fs[inl_splice_block_index_def, inl_caller_pc_def, LET_THM]) >>
      `~(?cf rest. stk = cf::rest /\ cf.cf_fn = site.site_caller /\
            cf.cf_state.vs_current_bb = site.site_block.bb_label /\
            cf.cf_state.vs_inst_idx = site.site_index)` by
        (rpt strip_tac >> gvs[] >>
         drule_all inl_boundary_saved_not_selected >> simp[]) >>
      simp[inl_splice_block_index_def] >>
      Cases_on `site.site_callee = fn` >> simp[] >>
      `site.site_target <> site.site_callee` by
        (qpat_assum `inl_site_layout _ _ _ _ _ _`
           (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
         metis_tac[inline_one_site_name, inliner_reachable_fn_lookup_self,
                   optionTheory.SOME_11]) >>
      metis_tac[]) >>
  gvs[inl_site_frame_position_def, inl_saved_frame_projected_def,
      inl_frame_projection_def, inl_clone_pc_def, inl_splice_block_index_def] >>
  metis_tac[]
QED

Triviality inl_first_cut_record_projected_value:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site q'
    n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' /\
  p = inl_source_point (JointConfig stk PG G tn fn i s oms om hs h) /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  inl_splice_recorded_path C C' site root troot src dst p tp links /\
  lower_budget_path F (D,lo,explicit,C) root src marks p /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tpost /\ a'.ia_fn = a.ia_fn /\
  a'.ia_state = tpost with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
  (i.inst_opcode = a.ia_inst.inst_opcode \/
   is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) ==>
  ?suffix marks' tmarks' tq.
    lower_budget_path F (D,lo,explicit,C) root
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      marks' (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [suffix]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      (dst ++ [suffix]) (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_stack = tp.bp_stack /\ tq.bp_fn = a'.ia_fn /\ tq.bp_state = a'.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `?marks'. lower_budget_path F (D,lo,explicit,C) root
     (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
     marks' (inl_source_point q')` by
    (gvs[] >> irule_at (Pos last) lower_budget_path_next >>
     goal_assum drule >> qexists_tac `inst'` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `(inl_source_point q').bp_fn = p.bp_fn /\ (inl_source_point q').bp_stack = p.bp_stack` by simp[] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  `~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE` by
    (qpat_assum `i.inst_opcode = _ \/ _` strip_assume_tac
     >- metis_tac[] >>
     simp[is_terminator_def]) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     mp_tac (Q.INST [`dst:lower_budget_point` |-> `tp`]
       (SPEC_ALL inl_first_cut_splice_position)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point q')
    (tp with bp_state := a'.ia_state)` by
    (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site _
                  n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn'`
       (mp_tac o Q.INST [`dst:lower_budget_point` |-> `tp with bp_state := a'.ia_state`] o
        REWRITE_RULE [AND_IMP_INTRO] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_first_cut_splice_position)) >>
     impl_tac
     >- (qpat_assum `tp.bp_fn = a.ia_fn` (fn old =>
           qpat_assum `a'.ia_fn = a.ia_fn` (fn new => simp_tac (srw_ss()) [old,new])) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!sp dst'. MEM (sp,dst') [(p,tp);
     (inl_source_point q',tp with bp_state := tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx)] ==>
    inl_boundary_splice_position site sp dst'` by
    (simp_tac (srw_ss()) [MEM] >> rpt gen_tac >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS))
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `tp.bp_state = a.ia_state` SUBST1_TAC >>
     qpat_assum `a'.ia_state = _` (SUBST1_TAC o SYM) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`h` |-> `src`, `th` |-> `dst`, `q` |-> `inl_source_point q'`,
    `j` |-> `a.ia_inst`, `next` |-> `a'.ia_inst`, `marks` |-> `marks'`]
    (SPEC_ALL inl_first_cut_record_value)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  disch_then (qx_choosel_then [`tq`,`ts`] strip_assume_tac) >>
  `tq.bp_fn = a'.ia_fn /\ tq.bp_state = a'.ia_state` by metis_tac[] >>
  qexistsl_tac [`BudgetStep (LENGTH dst) tp a.ia_inst tfuel (OK tpost) tq`,
                `marks'`,`ts`,`tq`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_boundary_entry_projection:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  (ctx_has_dalloca C ==> lo <= dyn_floor C vs) ==>
  ?f a. inl_site_boundary_projected (K {}) vs C C' lo D site
          start 1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
        a.ia_state = (inl_source_point start).bp_state
Proof
  strip_tac >>
  `?f a. inl_site_boundary vs C C' lo D site start
          1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
        (case start of JointConfig stk PG G tn fn i s oms om hs h =>
           a.ia_state = s)` by
    (Cases_on `site` >> rename1 `inl_site caller callee dst bb idx p r aid` >>
     gvs[inl_site_layout_def, LET_THM] >>
     rename1 `inline_one_site caller callee call.inst_id ist = SOME (dst,ist')` >>
     irule inl_site_boundary_initial_state >> simp[inl_site_component_equality] >>
     qexistsl_tac [`ist`,`ist'`,`call.inst_id`] >> simp[]) >>
  Cases_on `start` >> gvs[] >>
  qexistsl_tac [`f`,`a`] >>
  fs[inl_site_boundary_def, inl_site_boundary_projected_def,
     inl_frame_projection_def, inl_saved_activations_def,
     inl_saved_activations_projected_def, DRESTRICT_UNIV]
QED

Triviality inl_first_cut_projected_entry:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ ptr_discipline F lo C vs /\
  inlined_frames_fit vs C' ==>
  ?f a root troot.
    inl_site_boundary_projected (K {}) vs C C' lo D site start
      1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
    (case start of JointConfig stk PG G tn fn i s oms om hs h =>
      occurrence_annotation_ok (dyn_floor C vs) 1 0 [] FEMPTY [] FEMPTY stk PG G s /\
      root.bp_fn = fn /\ root.bp_state = s /\ root.bp_stack = stk) /\
    lower_budget_path F (D,lo,explicit,C) root [] [] root /\
    lower_budget_path F (D,lo,explicit,C') troot [] [] troot /\
    inl_splice_recorded_path C C' site root troot [] [] root troot [] /\
    root = inl_source_point start /\
    root.bp_stack = [] /\ troot.bp_stack = [] /\
    root.bp_state = troot.bp_state /\
    root.bp_state = (vs with
      <|vs_prev_bb := NONE; vs_current_bb := root.bp_state.vs_current_bb;
        vs_inst_idx := 0|>) /\
    troot.bp_fn = a.ia_fn /\ troot.bp_state = a.ia_state
Proof
  strip_tac >>
  `ctx_has_dalloca C ==> lo <= dyn_floor C vs` by
    (strip_tac >>
     `ctx_has_dalloca C'` by metis_tac[inl_site_layout_has_dalloca] >>
     drule_all inl_fit_target_entry >> strip_tac >>
     `vs.vs_alloca_next <= w2n vs.vs_initial_fmp` by
       (fs[inlined_frames_fit_def] >> metis_tac[]) >>
     fs[ptr_discipline_def, dyn_floor_def] >>
     irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `vs.vs_alloca_next` >> simp[]) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_boundary_entry_projection >>
  disch_then (qspec_then `D` strip_assume_tac) >>
  qpat_x_assum `joint_initial _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >> strip_tac >>
  qpat_x_assum `start = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  rename1 `active_inst fn i s` >>
  `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    metis_tac[inl_boundary_entry_state] >>
  qabbrev_tac `root = <|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
    bp_taint := entry_taint; bp_fn := fn; bp_state := s|>` >>
  qabbrev_tac `troot = root with bp_fn := a.ia_fn` >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def, inl_site_boundary_projected_def] >>
     metis_tac[execution_prefix_active]) >>
  `lower_budget_path F (D,lo,explicit,C) root [] [] root` by
    (irule lower_budget_path_entry >> simp[Abbr`root`] >> metis_tac[]) >>
  `lower_budget_path F (D,lo,explicit,C') troot [] [] troot` by
    (irule lower_budget_path_entry >> simp[Abbr`root`, Abbr`troot`] >> metis_tac[]) >>
  `inl_splice_recorded_path C C' site root troot [] [] root troot []` by
    (qhdtm_assum `inl_site_boundary_projected`
       (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     `a.ia_fn = if fn = site.site_caller then site.site_target else fn` by
       (qpat_assum `f.if_fn = fn` (fn th =>
          qpat_assum `inl_site_frame_position site f [] a`
            (mp_tac o REWRITE_RULE [inl_site_frame_position_def, th])) >>
        Cases_on `fn = site.site_caller` >> simp[]) >>
     `(name = site.site_caller.fn_name) <=> (fn = site.site_caller)` by
       metis_tac[lookup_function_selected_name, optionTheory.SOME_11] >>
     `lookup_function name C'.ctx_functions = SOME a.ia_fn` by
       (qpat_assum `!nm. lookup_function nm C'.ctx_functions =
                      if nm = site.site_caller.fn_name then SOME site.site_target
                      else lookup_function nm C.ctx_functions`
         (qspec_then `name` mp_tac) >> simp[] >> Cases_on `fn = site.site_caller` >> simp[]) >>
     `fn_entry_label a.ia_fn = SOME lbl` by
       (Cases_on `fn = site.site_caller` >> fs[] >>
        `~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
          (fn_labels site.site_caller)` by
          (qpat_assum `site.site_prefix = _` (fn prefix =>
             qpat_assum `site.site_return = _` (fn ret =>
               REWRITE_TAC [GSYM (REWRITE_RULE [prefix] ret)])) >>
           first_assum ACCEPT_TAC) >>
        drule inl_site_caller_entry >> simp[] >>
        disch_then (qspecl_then
          [`s`, `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
          mp_tac) >> simp[]) >>
     `fn = site.site_target ==> fn = site.site_caller` by
       (strip_tac >>
        `site.site_target.fn_name = site.site_caller.fn_name` by
          metis_tac[inline_one_site_name] >>
        metis_tac[lookup_function_selected_name, optionTheory.SOME_11]) >>
     irule inl_splice_recorded_path_entry >>
     Cases_on `fn = site.site_caller` >>
     gvs[Abbr`root`, Abbr`troot`, inl_splice_block_index_def, fn_entry_state_def]) >>
  qexistsl_tac [`f`,`a`,`root`,`troot`] >>
  gvs[Abbr`root`, Abbr`troot`] >>
  irule inl_entry_occurrence_annotation >> simp[]
QED

val _ = Parse.hide "K";



Triviality inl_first_cut_record_projected_block:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site q'
    n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel post)) q' /\
  p = inl_source_point (JointConfig stk PG G tn fn i s oms om hs h) /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  inl_splice_recorded_path C C' site root troot src dst p tp links /\
  lower_budget_path F (D,lo,explicit,C) root src marks p /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tpost /\ ~tpost.vs_halted /\
  enters_block a.ia_fn tpost a'.ia_state /\ a'.ia_fn = a.ia_fn ==>
  ?suffix marks' tmarks' tq.
    lower_budget_path F (D,lo,explicit,C) root
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      marks' (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [suffix]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      (dst ++ [suffix]) (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = a'.ia_fn /\ tq.bp_state = a'.ia_state /\ tq.bp_stack = tp.bp_stack
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  `?marks'. lower_budget_path F (D,lo,explicit,C) root
     (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
     marks' (inl_source_point q')` by
    (gvs[] >> irule_at (Pos last) lower_budget_path_block >>
     goal_assum drule >> qexistsl_tac [`inst'`,`s1`] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  mp_tac (Q.INST [`C` |-> `C'`, `root` |-> `troot`, `h` |-> `dst`, `marks` |-> `tmarks`,
     `p` |-> `tp`, `post` |-> `tpost`, `fuel` |-> `tfuel`, `i` |-> `a.ia_inst`,
     `entered` |-> `a'.ia_state`, `next` |-> `a'.ia_inst`] (SPEC_ALL inl_boundary_record_block)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     mp_tac (Q.INST [`dst:lower_budget_point` |-> `tp`]
       (SPEC_ALL inl_first_cut_splice_position)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point q') tq` by
    (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site _
                  n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn'`
       (mp_tac o Q.INST [`dst:lower_budget_point` |-> `tq`] o
        REWRITE_RULE [AND_IMP_INTRO] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_first_cut_splice_position)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `tq.bp_fn = a'.ia_fn` by metis_tac[] >>
  qexistsl_tac [`BudgetStep (LENGTH dst) tp a.ia_inst tfuel (OK tpost) tq`,
                `marks'`,`tm`,`tq`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks'`,`tm`] >> gvs[]) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> gvs[]) >>
  conj_tac >- (gvs[] >> metis_tac[]) >>
  gvs[lower_event_allocates_def, lower_event_consumes_def, lower_event_sets_fmp_def]
QED

Triviality inl_first_cut_recorded_position:
  inl_site_boundary_projected discarded vs C C' lo D site q
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  dst.bp_fn = a.ia_fn /\ dst.bp_state = a.ia_state ==>
  inl_boundary_splice_position site (inl_source_point q) dst
Proof
  Cases_on `q` >> MATCH_ACCEPT_TAC inl_first_cut_splice_position
QED

Triviality inl_first_cut_source_record_call:
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' /\
  p = inl_source_point (JointConfig stk PG G tn fn ci s oms om hs h) /\
  lower_budget_path F (D,lo,explicit,C) root src marks p ==>
  ?callee cs. lower_budget_path F (D,lo,explicit,C) root
    (src ++ [BudgetCall (LENGTH src) p ci callee cs (inl_source_point q')]) marks
    (inl_source_point q')
Proof
  PURE_REWRITE_TAC [joint_transition_call_iff, LET_THM] >>
  BETA_TAC >> rpt strip_tac >>
  rename1 `setup_callee callee args s = SOME cs` >>
  rename1 `active_inst callee j s1` >>
  qexistsl_tac [`callee`,`cs`] >>
  qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  irule_at (Pos last) lower_budget_path_call >>
  qexistsl_tac [`ops`,`nm`,`j`,`s1`,`args`] >> simp[]
QED

Triviality inl_first_cut_record_retained_call:
  inl_at_activation vs C' a /\ inl_at_activation vs C' b /\
  inl_target_call C' a b /\ enters_block b.ia_fn b.ia_entry b.ia_state /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp ==>
  ?tq.
    lower_budget_path F (D,lo,explicit,C') troot
      (dst ++ [BudgetCall (LENGTH dst) tp a.ia_inst b.ia_fn b.ia_entry tq]) tmarks tq /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\
    tq.bp_stack = <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
       cf_params := tp.bp_params; cf_prov := tp.bp_prov;
       cf_tvar := tp.bp_taint.t_var|> ::tp.bp_stack
Proof
  strip_tac >>
  qhdtm_x_assum `inl_target_call`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_target_call_def]) >>
  qexists_tac `<|bp_stack := <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
       cf_params := tp.bp_params; cf_prov := tp.bp_prov; cf_tvar := tp.bp_taint.t_var|> ::tp.bp_stack;
      bp_params := MAP (op_prov tp.bp_prov) ops; bp_prov := FEMPTY;
      bp_taint := tp.bp_taint with t_var := FEMPTY; bp_fn := b.ia_fn; bp_state := b.ia_state|>` >>
  simp_tac (srw_ss()) [] >> irule_at (Pos last) lower_budget_path_call >>
  qexistsl_tac [`ops`,`name`,`b.ia_inst`,`b.ia_state`,`args`] >> simp[] >>
  metis_tac[inl_at_activation_def,execution_prefix_active]
QED

Triviality inl_first_cut_record_projected_call:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site q'
    n' owner' U' B' HP' H' g fs' b suspended' sites' dyn' /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  p = inl_source_point (JointConfig stk PG G tn fn ci s oms om hs h) /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  lower_budget_path F (D,lo,explicit,C) root src marks p /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  inl_splice_recorded_path C C' site root troot src dst p tp links /\
  ((fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label /\
     s.vs_inst_idx = site.site_index /\ b.ia_fn = a.ia_fn /\
     a.ia_inst.inst_opcode = JMP /\ step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state /\
     enters_block a.ia_fn b.ia_state b.ia_state /\ ~b.ia_state.vs_halted /\
     suspended' = suspended) \/
   (inl_target_call C' a b /\ enters_block b.ia_fn b.ia_entry b.ia_state /\
     suspended' = (f,fs,a)::suspended)) ==>
  ?event te tq tmarks'.
    lower_budget_path F (D,lo,explicit,C) root (src ++ [event]) marks (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [te]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [event]) (dst ++ [te])
      (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\
    (suspended' = suspended /\ tq.bp_stack = tp.bp_stack \/
     suspended' = (f,fs,a)::suspended /\
       tq.bp_stack =
       <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
         cf_params := tp.bp_params; cf_prov := tp.bp_prov;
         cf_tvar := tp.bp_taint.t_var|> ::tp.bp_stack)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_source_record_call >> strip_tac >>
  `inl_at_activation vs C' a /\ inl_at_activation vs C' b` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def]) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     drule_all inl_first_cut_recorded_position >> simp[]) >>
  qpat_x_assum `_ \/ (inl_target_call C' a b /\ _)` strip_assume_tac
  >- suspend "splice" >>
  suspend "retain"
QED

Resume inl_first_cut_record_projected_call[splice]:
  qabbrev_tac `tq' = tp with bp_state := b.ia_state` >>
  `tp.bp_fn = b.ia_fn` by metis_tac[] >>
  `tq'.bp_fn = b.ia_fn /\ tq'.bp_state = b.ia_state` by
    simp_tac (srw_ss()) [Abbr `tq'`, ASSUME ``tp.bp_fn = b.ia_fn``] >>
  `inl_boundary_splice_position site (inl_source_point q') tq'` by
    (drule_all inl_first_cut_recorded_position >> simp[]) >>
  `!sp t. MEM (sp,t) [(p,tp);(inl_source_point q',tq')] ==>
    inl_boundary_splice_position site sp t` by
    (simp_tac (srw_ss()) [MEM] >> rpt gen_tac >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `p.bp_fn = site.site_caller /\ p.bp_state.vs_current_bb = site.site_block.bb_label /\
   p.bp_state.vs_inst_idx = site.site_index` by simp[] >>
  `active_inst tp.bp_fn a.ia_inst tp.bp_state /\ active_inst tp.bp_fn b.ia_inst b.ia_state` by
    metis_tac[inl_at_activation_def,execution_prefix_active] >>
  `step_inst 0 C' a.ia_inst tp.bp_state = OK b.ia_state /\
   enters_block tp.bp_fn b.ia_state b.ia_state` by simp[] >>
  qunabbrev_tac `tq'` >>
  drule_all inl_first_cut_record_flat_call >> strip_tac >>
  qexistsl_tac [`BudgetCall (LENGTH src) p ci callee cs (inl_source_point q')`,
    `BudgetStep (LENGTH dst) tp a.ia_inst 0 (OK b.ia_state) tq`,`tq`,`tmarks'`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])
QED

Resume inl_first_cut_record_projected_call[retain]:
  drule_all inl_first_cut_record_retained_call >> strip_tac >>
  `inl_boundary_splice_position site (inl_source_point q') tq` by
    (drule_all inl_first_cut_recorded_position >> simp[]) >>
  `!sp t. MEM (sp,t) [(p,tp);(inl_source_point q',tq)] ==>
    inl_boundary_splice_position site sp t` by
    (simp_tac (srw_ss()) [MEM] >> rpt gen_tac >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`BudgetCall (LENGTH src) p ci callee cs (inl_source_point q')`,
    `BudgetCall (LENGTH dst) tp a.ia_inst b.ia_fn b.ia_entry tq`,`tq`,`tmarks`] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- (irule inl_splice_recorded_path_edge >> simp_tac (srw_ss()) [] >>
      conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tmarks`] >>
                   rpt conj_tac >> first_assum ACCEPT_TAC) >>
      conj_tac >- (qpat_assum `!sp t. MEM (sp,t) _ ==> _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [MEM])) >>
      first_assum ACCEPT_TAC) >>
  (first_assum ACCEPT_TAC ORELSE (disj2_tac >> rpt conj_tac >> first_assum ACCEPT_TAC))
QED

Finalise inl_first_cut_record_projected_call[local]

Triviality inl_first_cut_source_record_return:
  joint_transition C current (SOME (OriginResume fuel fn i s ret send post)) next /\
  lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point current) ==>
  ?marks'. lower_budget_path F (D,lo,explicit,C) root
    (src ++ [BudgetReturn (LENGTH src) (inl_source_point current) i fuel ret send post
      (inl_source_point next)]) marks' (inl_source_point next)
Proof
  PURE_REWRITE_TAC [joint_transition_return, LET_THM] >> rpt strip_tac >>
  qpat_x_assum `current = JointConfig _ _ _ _ _ _ _ _ _ _ _`SUBST_ALL_TAC >>
  qpat_x_assum `next = JointConfig _ _ _ _ _ _ _ _ _ _ _`SUBST_ALL_TAC >>
  irule_at (Pos last) lower_budget_path_ret >>
  qexistsl_tac [`stk`,`marks`,`inst'`,`f`] >> simp[]
QED

Triviality inl_first_cut_target_record_return:
  inl_at_activation vs C' a /\ inl_at_activation vs C' b /\
  p.bp_stack = cf::stk /\ cf.cf_fn = b.ia_fn /\
  p.bp_state = a.ia_state /\ p.bp_fn = a.ia_fn /\
  step_inst fuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state a.ia_state)) = SOME post /\
  b.ia_state = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx /\
  lower_budget_path F (D,lo,explicit,C') root dst marks p ==>
  ?q marks'. q.bp_fn = b.ia_fn /\ q.bp_state = b.ia_state /\ q.bp_stack = stk /\
    lower_budget_path F (D,lo,explicit,C') root
      (dst ++ [BudgetReturn (LENGTH dst) p a.ia_inst fuel ret a.ia_state post q]) marks' q
Proof
  strip_tac >>
  `active_inst p.bp_fn a.ia_inst p.bp_state /\ active_inst cf.cf_fn b.ia_inst b.ia_state`by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  qexists_tac `<|bp_stack := stk; bp_params := cf.cf_params;
    bp_prov := DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs));
    bp_taint := p.bp_taint with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs));
    bp_fn := cf.cf_fn; bp_state := b.ia_state|>`>>
  simp_tac (srw_ss()) [] >> simp[ASSUME ``cf.cf_fn = b.ia_fn``] >>
  irule_at (Pos last) lower_budget_path_ret >>
  qexistsl_tac [`stk`,`marks`,`b.ia_inst`,`cf`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]) >> metis_tac[]
QED

Triviality inl_first_cut_record_retained_return:
  inl_site_boundary_projected discarded vs C C' lo D site current
    n owner U B HP H f [] a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site next
    n' owner' U' B' HP' H' g fs' b suspended' sites' dyn' /\
  joint_transition C current (SOME (OriginResume fuel fn i s ret send post)) next /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\ tp.bp_stack = cf::rest /\
  cf.cf_fn = b.ia_fn /\
  step_inst tfuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state a.ia_state)) = SOME tpost /\
  b.ia_state = tpost with vs_inst_idx := SUC cf.cf_state.vs_inst_idx /\
  lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point current) /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  inl_splice_recorded_path C C' site root troot src dst (inl_source_point current) tp links ==>
  ?e te tq marks' tmarks'.
    lower_budget_path F (D,lo,explicit,C) root (src ++ [e]) marks' (inl_source_point next) /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [te]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [e]) (dst ++ [te])
      (inl_source_point next) tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\ tq.bp_stack = rest
Proof
  strip_tac >>
  drule_all inl_first_cut_source_record_return >> strip_tac >>
  `inl_at_activation vs C' a /\ inl_at_activation vs C' b`by
    (Cases_on `current`>> Cases_on `next`>> fs[inl_site_boundary_projected_def]) >>
  drule_all inl_first_cut_target_record_return >> disch_then (qx_choosel_then [`tq0`,`tms`] strip_assume_tac) >>
  `inl_boundary_splice_position site (inl_source_point current) tp` by
    (irule inl_first_cut_recorded_position >>
     qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ current _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[] >> qexistsl_tac [`ist'`,`ist`,`id`] >> first_assum ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point next) tq0` by
    (irule inl_first_cut_recorded_position >>
     qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ next _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[] >> qexistsl_tac [`ist'`,`ist`,`id`] >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`BudgetReturn (LENGTH src) (inl_source_point current) i fuel ret send post
    (inl_source_point next)`,
    `BudgetReturn (LENGTH dst) tp a.ia_inst tfuel ret a.ia_state tpost tq0`,
    `tq0`,`marks'`,`tms`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
    (irule inl_splice_recorded_path_edge >> simp_tac (srw_ss()) [] >>
     conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks'`,`tms`] >>
                  rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- (rpt gen_tac >> disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC))
QED

Triviality inl_first_cut_record_projected_flat_return:
  inl_site_boundary_projected discarded vs C C' lo D site current
    n owner U B HP H f [g] a saved sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site successor
    n' owner' U' B' HP' H' g' [] b saved sites' dyn' /\
  joint_transition C current (SOME (OriginResume fuel fn i s ret send post)) successor /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  b.ia_fn = a.ia_fn /\ i.inst_opcode = RET /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
  MAP inline_inst_fields (DROP a.ia_state.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst [] outs site.site_return
      (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0)) /\
  exec_block 0 C' bb a.ia_state = OK (jump_to site.site_return tpost) /\
  enters_block a.ia_fn (jump_to site.site_return tpost) b.ia_state /\
  lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point current) /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  inl_splice_recorded_path C C' site root troot src dst (inl_source_point current) tp links ==>
  ?e tail tq marks' tmarks'.
    lower_budget_path F (D,lo,explicit,C) root (src ++ [e]) marks' (inl_source_point successor) /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ tail) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [e]) (dst ++ tail)
      (inl_source_point successor) tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\ tq.bp_stack = tp.bp_stack
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_source_record_return >> strip_tac >>
  `inl_boundary_splice_position site (inl_source_point current) tp` by
    (irule inl_first_cut_recorded_position >>
     qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ current _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[] >> qexistsl_tac [`ist'`,`ist`,`id`] >> first_assum ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point successor) (tp with bp_state := b.ia_state)` by
    (irule (Q.INST [`q` |-> `successor`, `a` |-> `b`]
        (SPEC_ALL inl_first_cut_recorded_position)) >>
     qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ successor _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >>
     simp_tac (srw_ss()) [ASSUME ``tp.bp_fn = a.ia_fn``, ASSUME ``b.ia_fn = a.ia_fn``] >>
     qexistsl_tac [`ist'`,`ist`,`id`] >> simp[]) >>
  `(inl_source_point current).bp_fn = site.site_callee /\ a.ia_fn = site.site_target` by
    (Cases_on `current` >>
     fs[inl_site_boundary_projected_def, inl_site_frame_position_def] >> metis_tac[]) >>
  `active_inst a.ia_fn b.ia_inst b.ia_state` by
    (Cases_on `successor` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  `(clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_opcode = RET` by
    simp[clone_instruction_def, LET_THM] >>
  mp_tac (Q.INST [`h` |-> `src`, `th` |-> `dst`,
    `p` |-> `inl_source_point current`, `q` |-> `inl_source_point successor`,
    `marks` |-> `marks'`, `post` |-> `send`, `bound` |-> `post`,
    `tfuel` |-> `0`, `tpost` |-> `jump_to site.site_return tpost`,
    `entered` |-> `b.ia_state`, `next` |-> `b.ia_inst`,
    `ri` |-> `clone_instruction site.site_prefix (fn_labels f.if_fn) i`]
    (SPEC_ALL inl_first_cut_record_flat_return)) >>
  impl_tac >-
    (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
      simp_tac (srw_ss()) [ASSUME ``tp.bp_fn = a.ia_fn``, ASSUME ``tp.bp_state = a.ia_state``,
        ASSUME ``(clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_opcode = RET``]) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (rpt gen_tac >> disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
        rpt conj_tac >> first_assum ACCEPT_TAC))) >>
  disch_then (qx_choosel_then [`tail`,`tq`,`tm`] strip_assume_tac) >>
  qexistsl_tac [`BudgetReturn (LENGTH src) (inl_source_point current) i fuel ret send post
     (inl_source_point successor)`,`tail`,`tq`,`marks'`,`tm`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
    (qpat_assum `tq.bp_fn = tp.bp_fn` (fn th =>
       qpat_assum `tp.bp_fn = a.ia_fn` (fn eq =>
         qpat_assum `b.ia_fn = a.ia_fn` (ACCEPT_TAC o TRANS (TRANS th eq) o GSYM)))))
QED

Overload inl_boundary_discarded[local] =
  ``\fn lbl k discarded.
    inl_boundary_unwritten fn lbl k discarded /\
    (!v. v IN discarded ==> ~retpc_var fn v) /\
    (!v i. v IN discarded /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
      ~MEM (Var v) i.inst_operands)``

Triviality inl_boundary_discarded_reads:
  inl_boundary_discarded fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i ==>
  !v. v IN discarded ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> gen_tac >> disch_tac >>
  qpat_x_assum `!v. v IN discarded ==> ?closing r roots. _` (drule_then strip_assume_tac) >>
  qpat_x_assum `inl_restore_redefined_before_use _ _ _ _`
    (mp_tac o PURE_REWRITE_RULE [inl_restore_redefined_before_use_def]) >>
  disch_then (qspecl_then [`v`,`lbl`,`k`,`bb`,`i`] mp_tac) >> simp[]
QED

Triviality inl_first_cut_discarded_next:
  inl_boundary_discarded fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  ~is_terminator i.inst_opcode ==>
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_boundary_discarded fn lbl (SUC k) (discarded DIFF set i.inst_outputs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!v. v IN discarded ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (SPEC_ALL inl_boundary_discarded_reads) >> simp[]) >>
  `inl_boundary_unwritten fn lbl (SUC k) (discarded DIFF set i.inst_outputs)` by
    (simp[] >> rpt strip_tac >>
     qpat_x_assum `!v. v IN discarded ==> ?closing r roots. _`
       (drule_then strip_assume_tac) >>
     `inl_restore_unwritten_edge fn v (lbl,k) (lbl,SUC k)` by
       (simp[inl_restore_unwritten_edge_def] >> qexistsl_tac [`bb`,`i`] >> simp[]) >>
     qexistsl_tac [`closing`,`r`,`roots`] >> simp[] >>
     metis_tac[RTC_RULES_RIGHT1]) >>
  simp[] >> metis_tac[]
QED

Triviality inl_boundary_dalloca_not_retpc:
  retpc_shape_ok fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
  MEM v i.inst_outputs ==>
  !w. w IN pointer_derived_vars fn {v} ==> ~retpc_var fn w
Proof
  strip_tac >>
  ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
  simp[] >>
  qpat_x_assum `retpc_shape_ok fn`
    (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [retpc_shape_ok_def]) >>
  conj_tac
  >- (strip_tac >> qpat_assum `!inst x. _` (qspecl_then [`i`,`v`] mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `is_pointer_preserving_op j.inst_opcode` >>
  rename1 `MEM out j.inst_outputs` >>
  qpat_x_assum `!inst x. _` (qspecl_then [`j`,`out`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN strip_assume_tac))
  >- fs[is_pointer_preserving_op_def]
  >- gvs[] >>
  qpat_assum `!y. MEM (Var y) j.inst_operands ==> _` (qspec_then `w` mp_tac) >> simp[]
QED

Triviality inl_first_cut_discarded_restore:
  inl_boundary_discarded fn lbl r discarded /\
  lookup_block lbl fn.fn_blocks = SOME closing /\
  get_instruction closing r = SOME i /\ i.inst_opcode = SETFMP /\ i.inst_outputs = [] /\
  retpc_shape_ok fn /\ extend_restore_ok fn.fn_blocks opening k mids closing r /\
  inl_restore_confined fn opening k mids closing r /\
  (EL k opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) ==>
  (!w. w IN discarded ==> ~MEM (Var w) i.inst_operands) /\
  inl_boundary_discarded fn lbl (SUC r) (discarded UNION pointer_derived_vars fn {v})
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!w. w IN discarded ==> ~MEM (Var w) i.inst_operands` by
    (mp_tac (Q.INST [`bb` |-> `closing`,`k` |-> `r`] (SPEC_ALL inl_boundary_discarded_reads)) >>
     simp[]) >>
  asm_rewrite_tac[] >>
  `inl_boundary_discarded fn lbl (SUC r) discarded` by
    (mp_tac (Q.INST [`bb` |-> `closing`,`k` |-> `r`] (SPEC_ALL inl_first_cut_discarded_next)) >>
     simp[is_terminator_def]) >>
  `lbl = closing.bb_label` by metis_tac[lookup_block_label] >>
  `MEM (EL k opening.bb_instructions) (fn_insts fn) /\
    (EL k opening.bb_instructions).inst_opcode = DALLOCA` by
    (fs[extend_restore_ok_def, LET_THM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!w. w IN pointer_derived_vars fn {v} ==> ~retpc_var fn w` by
    (mp_tac (Q.INST [`i` |-> `EL k opening.bb_instructions`]
      (SPEC_ALL inl_boundary_dalloca_not_retpc)) >> simp[]) >>
  rpt conj_tac
  >- (gen_tac >> simp[] >> strip_tac
      >- metis_tac[] >>
      qexistsl_tac [`closing`,`r`,`pointer_derived_vars fn {v}`] >> simp[]) >>
  rpt strip_tac >> fs[] >>
  metis_tac[inl_restore_window_phi_no_read]
QED

Triviality inl_first_cut_discarded_block:
  inl_boundary_discarded fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  is_terminator i.inst_opcode /\ i.inst_outputs = [] /\
  MEM sp.vs_current_bb (extend_window_targets i) /\
  lookup_block sp.vs_current_bb fn.fn_blocks = SOME dest /\ bb_well_formed dest /\
  phi_prefix_length dest.bb_instructions < LENGTH dest.bb_instructions ==>
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_boundary_discarded fn sp.vs_current_bb (phi_prefix_length dest.bb_instructions)
    (discarded DIFF origin_entry_writes fn sp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!v. v IN discarded ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (SPEC_ALL inl_boundary_discarded_reads) >> simp[]) >>
  simp[origin_entry_writes_def] >> rpt strip_tac >>
  qpat_x_assum `!v. v IN discarded ==> ?closing r roots. _`
    (drule_then strip_assume_tac) >>
  `inl_restore_unwritten_edge fn v (lbl,k) (sp.vs_current_bb,0)` by
    (simp[inl_restore_unwritten_edge_def] >> qexistsl_tac [`bb`,`i`] >> simp[]) >>
  drule_all inl_boundary_unwritten_phi_prefix >> strip_tac >>
  qexistsl_tac [`closing`,`r`,`roots`] >> simp[] >>
  metis_tac[RTC_RULES_RIGHT1, RTC_TRANSITIVE, transitive_def]
QED

Overload inl_boundary_window_cursor[local] =
  ``\fn ob k mids cb r s.
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      if ob = cb then bb = ob /\ k < s.vs_inst_idx /\ s.vs_inst_idx <= r
      else (bb = ob /\ k < s.vs_inst_idx) \/ MEM bb mids \/
           (bb = cb /\ s.vs_inst_idx <= r)``

Overload inl_boundary_window_walk[local] =
  ``\C C' site PG HP ob k mids cb r fs f0 opn i0 saved f a dyn.
    ?op rop sz v sp tp.
      inl_restore_live_cut C C' site fs ob k f0 opn i0 /\
      i0.inst_opcode = DALLOCA /\ i0.inst_operands = [op] /\ i0.inst_outputs = [v] /\
      opn.ia_inst.inst_opcode = DALLOCA /\ opn.ia_inst.inst_operands = [rop] /\
      inl_effect_outputs f0 fs i0 opn.ia_inst /\
      eval_operand op f0.if_state = SOME sz /\ eval_operand rop opn.ia_state = SOME sz /\
      step_inst_base i0 f0.if_state = OK sp /\ step_inst_base opn.ia_inst opn.ia_state = OK tp /\
      (if venomLayout$ceil32 (w2n sz) = 0 then dyn = saved
       else
         FLOOKUP saved (w2n f0.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE /\
         dyn = saved |+ ((w2n f0.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n opn.ia_state.vs_fmp)) /\
      RTC (inl_restore_live_step C C' site PG HP ob k mids cb r fs)
        (f0 with <|if_state := next_inst sp;
          if_occ := occurrence_step f0.if_owner HP f0.if_occ i0 sp;
          if_prov := step_prov PG f0.if_prov i0 sp;
          if_tvar := (step_taint i0 f0.if_state sp
            (entry_taint with t_var := f0.if_tvar)).t_var|>,next_inst tp)
        (f,a.ia_state)``

Triviality inl_boundary_window_walk_step:
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved f a dyn /\
  inl_restore_live_step C C' site PG HP ob k mids cb r fs (f,a.ia_state) (g,na.ia_state) ==>
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved g na dyn
Proof
  strip_tac >>
  qexistsl_tac [`op`,`rop`,`sz`,`v`,`sp`,`tp`] >> simp[] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >>
  qexists_tac `(f,a.ia_state)` >> simp[]
QED

Triviality inl_boundary_window_walk_close:
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved f a dyn /\
  inl_restore_live_cut C C' site fs cb r f a i /\ a.ia_fn = opn.ia_fn ==>
  inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f,a.ia_state,dyn)
Proof
  strip_tac >>
  simp[inl_restore_live_execution_def] >>
  qexistsl_tac [`i0`,`opn`,`op`,`rop`,`sz`,`v`,`sp`,`tp`,`i`,`a`] >>
  Cases_on `venomLayout$ceil32 (w2n sz) = 0` >>
  fs[contractABITheory.ceil32_def, fmpAlignmentTheory.ceil32_div_mul, arithmeticTheory.MULT_COMM]
QED

Triviality inl_boundary_window_open_step:
  inl_restore_live_cut C C' site fs ob k f a i /\
  inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ a.ia_inst.inst_operands = [rop] /\ i.inst_outputs = [v] /\
  eval_operand op f.if_state = SOME sz /\ eval_operand rop a.ia_state = SOME sz /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  (if venomLayout$ceil32 (w2n sz) = 0 then dyn' = dyn
   else FLOOKUP dyn (w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE /\
        dyn' = dyn |+ ((w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
  g with if_tvar := tv = f with <|if_state := next_inst sp;
      if_prov := step_prov PG f.if_prov i sp;
      if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
      if_tvar := tv|> /\
  na.ia_state = next_inst tp ==>
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f a i dyn
    (g with if_tvar := (step_taint i f.if_state sp (entry_taint with t_var := f.if_tvar)).t_var) na dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qexistsl_tac [`op`,`rop`,`sz`,`v`,`sp`,`tp`] >>
  qpat_x_assum `g with if_tvar := tv = _` (fn eq =>
    assume_tac (AP_TERM ``\h:inl_frame. h with if_tvar := (step_taint i f.if_state sp
      (entry_taint with t_var := f.if_tvar)).t_var`` eq |> SIMP_RULE (srw_ss()) [])) >>
  asm_simp_tac (srw_ss()) [RTC_REFL]
QED

Triviality inl_boundary_prefix_induct:
  P [] start /\
  (!prefix src event dst.
    joint_segment C start prefix src /\
    (!k. k < LENGTH prefix ==> guard (EL k (start::MAP SND prefix))) /\
    guard src /\ joint_transition C src event dst /\ P prefix src ==>
    P (prefix ++ [(event,dst)]) dst) ==>
  !pre stop. joint_segment C start pre stop /\
    (!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))) ==>
    P pre stop
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Induct using SNOC_INDUCT >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[SNOC_APPEND, joint_segment_split] >>
  qx_gen_tac `stop` >> strip_tac >>
  qpat_x_assum `joint_segment C _ [_] stop` (strip_assume_tac o PURE_REWRITE_RULE [joint_segment_def]) >>
  qpat_x_assum `stop = _` SUBST_ALL_TAC >>
  rename1 `joint_segment C start pre src` >>
  `guard src` by
    (first_x_assum (qspec_then `LENGTH pre` mp_tac) >> simp[] >>
     qspecl_then [`pre`,`start`,`src`,`[(edge0,edge1)]`] mp_tac
       joint_segment_endpoint_index >> simp[]) >>
  `!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
     Cases_on `k` >> fs[EL, EL_APPEND1]) >>
  qpat_assum `!prefix src event dst. _ ==> P (prefix ++ [(event,dst)]) dst`
    (qspecl_then [`pre`,`src`,`edge0`,`edge1`] mp_tac) >>
  impl_tac >- (simp[] >> first_x_assum irule >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_window_inside:
  inl_boundary_window_cursor fn ob k mids cb r s /\
  ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r) ==>
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    inl_restore_inside ob k mids cb r bb s.vs_inst_idx
Proof
  strip_tac >> qexists_tac `bb` >>
  Cases_on `ob = cb` >> gvs[inl_restore_inside_def] >>
  metis_tac[arithmeticTheory.LESS_OR_EQ]
QED

Triviality inl_boundary_closing_outside:
  extend_restore_ok fn.fn_blocks ob k mids cb r /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\
  i.inst_opcode = SETFMP /\ step_inst fuel C i s = OK sp ==>
  ~inl_boundary_window_cursor fn ob k mids cb r
     (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all (BETA_RULE lower_budget_extend_cursor_opcodes) >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `ctx` |-> `C`, `u` |-> `sp`, `t` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`]
    (SPEC_ALL lower_budget_extend_next_control))) >>
  impl_tac >- simp[] >>
  disch_then (PURE_ONCE_REWRITE_TAC o single o CONJUNCT1) >>
  qpat_x_assum `_ ==> ~MEM v i.inst_outputs /\ _` mp_tac >>
  qpat_x_assum `_ ==> i.inst_opcode = DALLOCA /\ _` mp_tac >>
  simp[]
QED

Triviality inl_boundary_window_open_fields:
  inl_restore_live_cut C C' site fs ob k f a i /\
  inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_outputs = [v] /\ step_inst_base i f.if_state = OK sp /\
  step_inst_base a.ia_inst a.ia_state = OK tp ==>
  lookup_var v (next_inst sp) = SOME f.if_state.vs_fmp /\
  lookup_var (f.if_var v) (next_inst tp) = SOME a.ia_state.vs_fmp /\
  sp.vs_params = f.if_state.vs_params /\ tp.vs_params = a.ia_state.vs_params
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `a.ia_inst.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode` by
    simp[is_terminator_def] >>
  conj_tac >- (simp[next_inst_def, lookup_var_def] >>
    metis_tac[extend_base_dalloca_binding, lookup_var_def]) >>
  conj_tac >- (simp[next_inst_def, lookup_var_def] >>
    metis_tac[extend_base_dalloca_binding, lookup_var_def]) >>
  metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all]
QED

Triviality inl_boundary_window_regular_fields:
  inl_effect_outputs f fs i a.ia_inst /\
  ~is_terminator i.inst_opcode /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP; DRET] /\
  ~MEM v i.inst_outputs /\ step_inst_base i f.if_state = OK sp /\
  step_inst_base a.ia_inst a.ia_state = OK tp ==>
  lookup_var v (next_inst sp) = lookup_var v f.if_state /\
  lookup_var (f.if_var v) (next_inst tp) = lookup_var (f.if_var v) a.ia_state /\
  sp.vs_params = f.if_state.vs_params /\ tp.vs_params = a.ia_state.vs_params /\
  sp.vs_fmp = f.if_state.vs_fmp /\ tp.vs_fmp = a.ia_state.vs_fmp
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `a.ia_inst.inst_opcode <> INVOKE /\ ~is_terminator a.ia_inst.inst_opcode` by fs[MEM] >>
  drule_all inl_restore_target_unwritten >> strip_tac >>
  `!v. ~MEM v i.inst_outputs ==> lookup_var v sp = lookup_var v f.if_state` by
    metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all] >>
  simp[next_inst_def, lookup_var_def] >>
  rpt conj_tac
  >- fs[lookup_var_def]
  >- fs[lookup_var_def]
  >- metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all]
  >- metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all]
  >> fs[MEM] >> metis_tac[step_inst_base_OK_fmp_frame]
QED

Triviality inl_boundary_mask_cong:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  discarded' owner = discarded owner /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn
Proof
  PURE_REWRITE_TAC [inl_site_boundary_projected_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  asm_simp_tac (srw_ss()) [] >>
  Cases_on `fs` >> fs[]
  >- (irule inl_boundary_saved_advance >>
      qexistsl_tac [`a`,`discarded`,`dyn`,`sites`] >> simp[SUBMAP_REFL]) >>
  rename1 `inl_site_frame_position site f (_::rest) a` >>
  `rest = []` by fs[inl_site_frame_position_def] >>
  qpat_x_assum `rest = []` SUBST_ALL_TAC >> fs[] >>
  rename1 `inl_saved_frame_projected discarded coframe cf ofr` >>
  conj_tac >- fs[inl_saved_frame_projected_def] >>
  irule inl_boundary_saved_advance >>
  qexistsl_tac [`a`,`discarded`,`dyn`,`sites`] >> simp[SUBMAP_REFL]
QED

Triviality inl_boundary_source_shape:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\ inliner_shape_ok C ==>
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
  wf_function fn /\ inst_wf i /\ opaque_use_ok fn /\ param_layout_ok fn /\ retpc_shape_ok fn /\
  ALL_DISTINCT (fn_labels fn) /\ MEM fn (reachable_ctx C).ctx_functions
Proof
  simp[inl_site_boundary_projected_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac occ_frame_reachable_projection >>
  `ctx_wf C /\ EVERY wf_function C.ctx_functions` by
    metis_tac[inliner_shape_ctx_wf, inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_then assume_tac raw_reachable_active >> fs[wf_function_def]
QED

Overload inl_boundary_no_window[local] =
  ``\fn s. !ob k mids cb r. extend_restore_ok fn.fn_blocks ob k mids cb r ==>
    ~inl_boundary_window_cursor fn ob k mids cb r s``

Triviality inl_boundary_entry_no_window:
  joint_initial vs C start /\ inliner_shape_ok C ==>
  case start of JointConfig stk PG G tn fn i s oms om hs h => inl_boundary_no_window fn s
Proof
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >>
  rpt strip_tac >> gvs[] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `ALL_DISTINCT (fn_labels fn)` by
    metis_tac[EVERY_MEM, lookup_function_MEM, wf_function_def] >>
  rpt gen_tac >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `s` |-> `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`, `t` |-> `s1`]
    (SPEC_ALL lower_budget_extend_entry_outside))) >>
  simp[]
QED

(* One snapshot per source call. A cloned callee uses a coframe; a retained
   callee uses a target stack entry. Both kinds keep the pre-call maps. *)
Definition inl_boundary_saved_def[local]:
  (inl_boundary_saved discarded vs C C' lo D site [] U fs a suspended sites dyn <=>
    U = [] /\ fs = [] /\ suspended = []) /\
  (inl_boundary_saved discarded vs C C' lo D site (cf::stk) U fs a suspended sites dyn <=>
    ?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h.
      U = u::U' /\
      inl_site_boundary_projected discarded vs C C' lo D site
        (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state oms om hs h)
        n0 u.of_owner U' B0 u.of_params u.of_prov g gs a0 saved sites0 dyn0 /\
      before.t_var = cf.cf_tvar /\
      inl_boundary_discarded cf.cf_fn cf.cf_state.vs_current_bb cf.cf_state.vs_inst_idx
        (discarded u.of_owner) /\
      sites0 = DRESTRICT sites {key | MEM (FST key) (MAP (\w. w.of_owner) U)} /\
      dyn0 SUBMAP dyn /\
      inl_boundary_saved discarded vs C C' lo D site stk U' gs a0 saved sites0 dyn0 /\
      (if fs = [] then
         suspended = (g,gs,a0)::saved /\ inl_target_call C' a0 a /\
         a0.ia_inst.inst_outputs = MAP g.if_var cf.cf_inst.inst_outputs /\
         ~(gs = [] /\ g.if_fn = site.site_caller /\
           g.if_state.vs_current_bb = site.site_block.bb_label /\
           g.if_state.vs_inst_idx = site.site_index)
       else fs = [g] /\ gs = [] /\ suspended = saved /\ a.ia_fn = a0.ia_fn /\
         a.ia_entry = a0.ia_entry /\ a.ia_state.vs_params = a0.ia_state.vs_params /\
         w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp))
End

Triviality inl_boundary_saved_mask_cong:
  !stk U fs a suspended sites dyn.
    inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
    (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
    inl_boundary_saved discarded' vs C C' lo D site stk U fs a suspended sites dyn
Proof
  Induct >- simp[inl_boundary_saved_def] >>
  PURE_REWRITE_TAC [inl_boundary_saved_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h. _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,
      `B0`,`oms`,`om`,`hs`,`hist`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `U = _` SUBST_ALL_TAC >>
  `discarded' u.of_owner = discarded u.of_owner /\
   (!u. MEM u U' ==> discarded' u.of_owner = discarded u.of_owner)` by fs[] >>
  first_x_assum (qspecl_then [`U'`,`gs`,`a0`,`saved`,`sites0`,`dyn0`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all inl_boundary_mask_cong >> strip_tac >>
  qexistsl_tac [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,
    `n0`,`B0`,`oms`,`om`,`hs`,`hist`] >> simp[]
QED

Triviality inl_boundary_saved_advance_maps:
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} /\
  dyn SUBMAP dyn' /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\
  w2n a.ia_state.vs_fmp <= w2n a'.ia_state.vs_fmp ==>
  inl_boundary_saved discarded vs C C' lo D site stk U fs a' suspended sites' dyn'
Proof
  Cases_on `stk` >- simp[inl_boundary_saved_def] >>
  PURE_REWRITE_TAC [inl_boundary_saved_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h. _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,
      `B0`,`oms`,`om`,`hs`,`hist`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,
    `n0`,`B0`,`oms`,`om`,`hs`,`hist`] >>
  simp_tac (srw_ss()) [] >>
  `dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  simp[] >> Cases_on `fs = []` >> fs[inl_target_call_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Overload inl_boundary_pending[local] =
  ``\discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a ob k mids cb r.
    ?discarded0 G0 tn0 i0 s0 oms0 om0 hs0 h0 B0 H0 f0 opn sites0 saved v live_tv.
      inl_site_boundary_projected discarded0 vs C C' lo D site
        (JointConfig stk PG G0 tn0 fn i0 s0 oms0 om0 hs0 h0)
        n owner U B0 HP H0 f0 fs opn suspended sites0 saved /\
      inl_boundary_saved discarded0 vs C C' lo D site stk U fs opn suspended sites0 saved /\
      inl_boundary_window_walk C C' site PG HP ob k mids cb r fs
        f0 opn i0 saved (f with if_tvar := live_tv) a dyn /\
      (EL k ob.bb_instructions).inst_outputs = [v] /\
      lookup_var v f.if_state = SOME s0.vs_fmp /\
      lookup_var (f.if_var v) a.ia_state = SOME opn.ia_state.vs_fmp /\
      w2n s0.vs_fmp <= w2n f.if_state.vs_fmp /\
      a.ia_fn = opn.ia_fn /\ a.ia_entry = opn.ia_entry /\
      f.if_state.vs_params = s0.vs_params /\ a.ia_state.vs_params = opn.ia_state.vs_params /\
      (!u. MEM u U ==> discarded u.of_owner = discarded0 u.of_owner) /\
      sites0 SUBMAP sites /\ saved SUBMAP dyn /\
      DRESTRICT sites0 {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
      DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)}``

Triviality inl_boundary_pending_advance:
  inl_boundary_pending discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a ob k mids cb r /\
  (!live_tv. ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)) /\
  f.if_var = g.if_var /\
  (!v. (EL k ob.bb_instructions).inst_outputs = [v] ==>
    lookup_var v g.if_state = lookup_var v f.if_state /\
    lookup_var (f.if_var v) na.ia_state = lookup_var (f.if_var v) a.ia_state) /\
  g.if_state.vs_fmp = f.if_state.vs_fmp /\
  na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
  g.if_state.vs_params = f.if_state.vs_params /\ na.ia_state.vs_params = a.ia_state.vs_params /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  sites SUBMAP sites' /\
  DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} ==>
  inl_boundary_pending discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites' dyn g na ob k mids cb r
Proof
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `!live_tv. ?tv'. inl_restore_live_step _ _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `live_tv` strip_assume_tac) >>
  `inl_boundary_window_walk C C' site PG HP ob k mids cb r fs
    f0 opn i0 saved (g with if_tvar := tv') na dyn` by
    (mp_tac (Q.INST [`f` |-> `f with if_tvar := live_tv`, `g` |-> `g with if_tvar := tv'`]
       (BETA_RULE (SPEC_ALL inl_boundary_window_walk_step))) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o BETA_RULE)) >>
  qexistsl_tac [`discarded0`,`G0`,`tn0`,`i0`,`s0`,`oms0`,`om0`,`hs0`,`h0`,`B0`,
    `H0`,`f0`,`opn`,`sites0`,`saved`,`v`,`tv'`] >>
  `sites0 SUBMAP sites'` by metis_tac[SUBMAP_TRANS] >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded0 u.of_owner` by metis_tac[] >>
  qpat_assum `!v. (EL k ob.bb_instructions).inst_outputs = [v] ==> _`
    (qspec_then `v` mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> metis_tac[]
QED

Triviality inl_boundary_pending_open:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_restore_live_cut C C' site fs ob k f a i /\ inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ a.ia_inst.inst_operands = [rop] /\ i.inst_outputs = [v] /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  f.if_state = s /\ eval_operand op s = SOME sz /\ eval_operand rop a.ia_state = SOME sz /\
  step_inst_base i s = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  (if venomLayout$ceil32 (w2n sz) = 0 then dyn' = dyn
   else FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE /\
        dyn' = dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
  inl_site_frame_position site g fs na /\ inl_site_frame_position site f fs a /\
  g with if_tvar := tv = f with <|if_state := next_inst sp;
    if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
    if_prov := step_prov PG f.if_prov i sp; if_tvar := tv|> /\
  na.ia_state = next_inst tp /\ na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
  w2n s.vs_fmp <= w2n sp.vs_fmp /\ dyn SUBMAP dyn' /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_boundary_pending discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn' g na ob k mids cb r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`b` |-> `na`] (SPEC_ALL inl_boundary_same_frame_position_maps)) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (SPEC_ALL inl_boundary_window_open_fields) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (SPEC_ALL inl_boundary_window_open_step) >>
  impl_tac >- fs[] >> disch_then assume_tac >>
  BETA_TAC >>
  qexistsl_tac [`discarded`,`G`,`tn`,`i`,`s`,`oms`,`om`,`hs`,`h`,
    `B`,`H`,`f`,`a`,`sites`,`dyn`,`v`,
    `(step_taint i f.if_state sp (entry_taint with t_var := f.if_tvar)).t_var`] >>
  `g.if_state = next_inst sp` by
    (qpat_assum `g with if_tvar := tv = _` (mp_tac o AP_TERM ``inl_frame_if_state``) >> simp[]) >>
  simp[SUBMAP_REFL, next_inst_def, lookup_var_def] >>
  fs[lookup_var_def, next_inst_def] >>
  qpat_assum `f.if_var = g.if_var` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> simp[]
QED

Overload inl_boundary_windows[local] =
  ``\discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a.
    !ob k mids cb r. extend_restore_ok fn.fn_blocks ob k mids cb r /\
      inl_boundary_window_cursor fn ob k mids cb r f.if_state ==>
      inl_boundary_pending discarded vs C C' lo D site stk PG fn n owner U HP fs
        suspended sites dyn f a ob k mids cb r``

Triviality inl_boundary_pending_replay_close:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\ inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  vs.vs_vars = FEMPTY /\ retpc_shape_ok fn /\
  i.inst_opcode = SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na saved tp discarded'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\ a.ia_inst.inst_opcode = i.inst_opcode /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B HP H g fs na suspended sites saved /\
    inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites saved /\
    inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner) /\
    inl_boundary_no_window fn (post with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  `inl_restore_discipline fn` by fs[EVERY_MEM] >>
  `i.inst_outputs = []` by
    (qpat_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `f.if_state = s /\ !u. MEM u U ==> u.of_owner <> owner` by
    (qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     conj_tac >- fs[inl_frame_projection_def] >>
     drule occ_frame_reachable_owner_fresh >> simp[MEM_MAP] >> metis_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `cb` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `s.vs_inst_idx < LENGTH cb.bb_instructions /\ i = EL s.vs_inst_idx cb.bb_instructions /\
    MEM cb fn.fn_blocks` by
    (qpat_x_assum `get_instruction cb s.vs_inst_idx = SOME i` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()] >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME cb`
       (assume_tac o MATCH_MP lookup_block_MEM) >> simp[]) >>
  qpat_assum `inl_restore_discipline fn` (mp_tac o PURE_REWRITE_RULE [inl_restore_discipline_def]) >>
  disch_then (qspecl_then [`cb`,`s.vs_inst_idx`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> gs[]) >>
  disch_then (qx_choosel_then [`ob`,`k`,`mids`,`rootv`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `r = s.vs_inst_idx` >>
  `i.inst_operands = [Var rootv] /\ inl_boundary_window_cursor fn ob k mids cb r f.if_state` by
    (mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`,`a` |-> `k`,`bk` |-> `cb`]
       (SPEC_ALL lower_budget_extend_cursor_opcodes))) >>
     impl_tac >- simp[] >>
     disch_then (qx_choose_then `v` (MAP_EVERY assume_tac o CONJUNCTS)) >> fs[]) >>
  qpat_assum `inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a`
    (mp_tac o BETA_RULE) >>
  disch_then (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] mp_tac) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `bb` >>
    asm_rewrite_tac []) >>
  disch_then (qx_choosel_then [`discarded0`,`G0`,`tn0`,`i0`,`s0`,`oms0`,`om0`,`hs0`,`h0`,
    `B0`,`H0`,`f0`,`opn`,`sites0`,`saved`,`v`,`live_tv`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `rootv = v` by metis_tac[CONS_11] >>
  qpat_x_assum `rootv = v` SUBST_ALL_TAC >>
  `inl_restore_live_cut C C' site fs cb r (f with if_tvar := live_tv) a i` by
    (simp[inl_boundary_live_cut_tvar] >>
     mp_tac (Q.INST [`bb` |-> `cb`,`k` |-> `r`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
  `inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f with if_tvar := live_tv,a.ia_state,dyn)` by
    (mp_tac (Q.INST [`f` |-> `f with if_tvar := live_tv`] (SPEC_ALL inl_boundary_window_walk_close)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `f.if_state = s` (fn eq =>
    qpat_assum `lookup_var v f.if_state = _` (assume_tac o REWRITE_RULE [eq]) >>
    qpat_assum `w2n s0.vs_fmp <= w2n f.if_state.vs_fmp` (assume_tac o REWRITE_RULE [eq]) >>
    qpat_assum `f.if_state.vs_params = s0.vs_params` (assume_tac o REWRITE_RULE [eq])) >>
  mp_tac (Q.INST [`restore` |-> `v`, `removed` |-> `pointer_derived_vars fn {v}`]
    (SPEC_ALL inl_first_cut_replay_restore)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  disch_then (qx_choosel_then [`g`,`na`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `discarded' = \serial. if serial = owner then discarded owner UNION pointer_derived_vars fn {v}
    else discarded serial` >>
  `inl_boundary_saved discarded0 vs C C' lo D site stk U fs na suspended sites saved` by
    (mp_tac (Q.INST [`discarded` |-> `discarded0`, `sites` |-> `sites0`, `sites'` |-> `sites`,
      `dyn` |-> `saved`, `dyn'` |-> `saved`, `a` |-> `opn`, `a'` |-> `na`]
      (SPEC_ALL inl_boundary_saved_advance_maps)) >>
     impl_tac >- fs[SUBMAP_REFL] >> disch_then ACCEPT_TAC) >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded0 u.of_owner` by simp[Abbr `discarded'`] >>
  `inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites saved` by
    (irule inl_boundary_saved_mask_cong >> qexists_tac `discarded0` >> simp[]) >>
  qpat_assum `step_inst fuel C i s = OK post`
    (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
  qexistsl_tac [`g`,`na`,`saved`,`a.ia_state with vs_fmp := opn.ia_state.vs_fmp`,`discarded'`] >>
  asm_simp_tac (srw_ss()) [Abbr `discarded'`] >>
  conj_tac
  >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
          ``(discarded:num -> string set) owner``]
        (Q.INST [`opening` |-> `ob`, `closing` |-> `cb`, `lbl` |-> `s.vs_current_bb`]
          (SPEC_ALL inl_first_cut_discarded_restore))) >>
      simp[] >> strip_tac >> asm_rewrite_tac []) >>
  BETA_TAC >> qx_genl_tac [`opening`,`index`,`middle`,`closing`,`endidx`] >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`ob` |-> `opening`, `k` |-> `index`, `mids` |-> `middle`,
    `cb` |-> `closing`, `r` |-> `endidx`, `sp` |-> `post`] (SPEC_ALL inl_boundary_closing_outside))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[Abbr `r`]
QED

Triviality inl_boundary_saved_reads:
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inliner_shape_ok C ==>
  !cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[inl_boundary_saved_def] >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  drule_all inl_boundary_discarded_reads >> simp[]
QED

Triviality inl_boundary_replay_nonrestore:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  ptr_discipline F lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  frame_reachable_while F (\K tt fn i s. ~cut_safe_decode_stop K tt fn s)
     vs C stk PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  taint_within F D C vs /\
  (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inlined_dallocas_fit vs C' /\ inlined_frames_fit vs C' /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  i.inst_opcode <> SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na tp sites' dyn'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    (i.inst_opcode <> ALLOCA ==> sites' = sites) /\
    (i.inst_opcode <> DALLOCA ==> dyn' = dyn) /\
    (i.inst_opcode = DALLOCA ==> ?sz.
      eval_operands i.inst_operands s = SOME [sz] /\
      eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz] /\
      dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
        dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
      (venomLayout$ceil32 (w2n sz) <> 0 ==>
        FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE) /\
      w2n s.vs_fmp <= w2n post.vs_fmp) /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U (occurrence_sites_step owner B i post) HP
      (occurrence_step owner HP H i post) g fs na suspended sites' dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inl_fit_ordinary_source_syntax >> strip_tac >>
  `i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def, ptr_discipline_def] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (`ctx_has_dalloca C` by
        (qpat_assum `raw_reachable vs C fn i s`
          (strip_assume_tac o MATCH_MP raw_reachable_members) >>
         simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
      `allocas_below_fmp s` by simp[] >>
      mp_tac (SPEC_ALL inl_first_cut_replay_dalloca) >> impl_tac
      >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`g`,`na`,`tp`,`dyn'`,`sz`]
        (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`g`,`na`,`tp`,`sites`,`dyn'`] >>
      simp[occurrence_sites_step_def, SUBMAP_REFL] >> metis_tac[]) >>
  `?g na tp sites'.
      step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
      (a.ia_inst.inst_opcode = i.inst_opcode \/
       is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
      na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
      na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
      sites SUBMAP sites' /\ (i.inst_opcode <> ALLOCA ==> sites' = sites) /\
      inl_site_boundary_projected
        (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
        vs C C' lo D site q' n owner U (occurrence_sites_step owner B i post) HP
        (occurrence_step owner HP H i post) g fs na suspended sites' dyn` by
    (Cases_on `i.inst_opcode = ALLOCA`
     >- (mp_tac (SPEC_ALL inl_first_cut_replay_alloca) >> impl_tac
         >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qx_choosel_then [`g`,`na`,`tp`,`sites'`]
            (MAP_EVERY assume_tac o CONJUNCTS)) >>
         qexistsl_tac [`g`,`na`,`tp`,`sites'`] >> simp[]) >>
     simp[occurrence_sites_step_def, SUBMAP_REFL] >>
     Cases_on `is_param_opcode i.inst_opcode`
     >- (mp_tac (SPEC_ALL inl_boundary_saved_reads) >>
         impl_tac >- simp[] >> disch_then assume_tac >>
         mp_tac (SPEC_ALL inl_first_cut_replay_param) >> impl_tac
         >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qx_choosel_then [`g`,`na`,`tp`]
           (MAP_EVERY assume_tac o CONJUNCTS)) >>
         qexistsl_tac [`g`,`na`,`tp`] >> metis_tac[]) >>
     mp_tac (SPEC_ALL inl_first_cut_replay_mapped_value) >> impl_tac
     >- (rpt conj_tac >> fs[MEM]) >>
     disch_then (qx_choosel_then [`g`,`na`,`tp`]
       (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qexistsl_tac [`g`,`na`,`tp`] >> simp[]) >>
  `~MEM a.ia_inst.inst_opcode [INVOKE;DALLOCA;SETFMP;DRET]` by
    (fs[MEM] >> metis_tac[]) >>
  `step_inst_base a.ia_inst a.ia_state = OK tp` by metis_tac[step_inst_non_invoke,MEM] >>
  `tp.vs_fmp = a.ia_state.vs_fmp` by
    (irule step_inst_base_OK_fmp_frame >> qexists_tac `a.ia_inst` >> fs[MEM]) >>
  qexistsl_tac [`g`,`na`,`tp`,`sites'`,`dyn`] >> simp[SUBMAP_REFL]
QED

Triviality inl_boundary_windows_next:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  i.inst_opcode <> SETFMP /\ i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i s = OK post /\ step_inst_base i s = OK post /\
  step_inst_base a.ia_inst a.ia_state = OK tp /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  g.if_state = next_inst post /\ na.ia_state = next_inst tp /\
  na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
  inl_site_frame_position site g fs na /\
  (!tv. g with if_tvar := tv = f with <|if_state := next_inst post;
      if_prov := step_prov PG f.if_prov i post;
      if_occ := occurrence_step owner HP f.if_occ i post; if_tvar := tv|>) /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} /\
  (i.inst_opcode <> ALLOCA ==> sites' = sites) /\
  (i.inst_opcode <> DALLOCA ==> dyn' = dyn) /\
  (i.inst_opcode = DALLOCA ==> ?sz.
      eval_operands i.inst_operands s = SOME [sz] /\
      eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz] /\
      dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
        dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
      (venomLayout$ceil32 (w2n sz) <> 0 ==>
        FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE) /\
      w2n s.vs_fmp <= w2n post.vs_fmp) ==>
  inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites' dyn' g na
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `f.if_var = g.if_var` by metis_tac[inl_boundary_same_frame_position_maps] >>
  `next_inst post = post with vs_inst_idx := SUC s.vs_inst_idx` by
    (qpat_assum `step_inst fuel C i s = OK post`
      (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
     simp[next_inst_def, arithmeticTheory.ADD1]) >>
  BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (assume_tac o BETA_RULE)) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `ctx` |-> `C`, `u` |-> `post`, `t` |-> `next_inst post`]
    (SPEC_ALL lower_budget_extend_next_control))) >>
  impl_tac >- simp[] >>
  disch_then (assume_tac o CONJUNCT1) >>
  SUBGOAL_THEN ``(lookup_block s.vs_current_bb fn.fn_blocks = SOME ob /\ s.vs_inst_idx = k) \/
   (inl_boundary_window_cursor fn ob k mids cb r s /\
    ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r))`` ASSUME_TAC
  >- (qpat_assum `_ <=> _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `g.if_state = next_inst post` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
    (SPEC_ALL lower_budget_extend_cursor_opcodes))) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `v` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
  qpat_assum `!tv. g with if_tvar := tv = _` (qspec_then `g.if_tvar` assume_tac) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks = SOME ob /\ s.vs_inst_idx = k`
  >- (`i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]` by simp[] >>
      `~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
      drule_all inl_first_cut_mapped_value_inst >> strip_tac >>
      `inl_restore_live_cut C C' site fs ob k f a i` by
        (mp_tac (Q.INST [`bb` |-> `ob`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
      `sites' = sites` by simp[] >>
      qpat_x_assum `sites' = sites` SUBST_ALL_TAC >>
      qpat_assum `i.inst_opcode = DALLOCA ==> _`
        (drule_then (qx_choose_then `sz` (MAP_EVERY assume_tac o CONJUNCTS))) >>
      `?op rop. i.inst_operands = [op] /\ a.ia_inst.inst_operands = [rop] /\
          eval_operand op s = SOME sz /\ eval_operand rop a.ia_state = SOME sz` by
        (qpat_x_assum `eval_operands i.inst_operands s = SOME [sz]` mp_tac >>
         qpat_x_assum `eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz]` mp_tac >>
         Cases_on `i.inst_operands` >> Cases_on `a.ia_inst.inst_operands` >>
         simp[eval_operands_def, AllCaseEqs()] >> rpt strip_tac >>
         imp_res_tac logEmitSimTheory.eval_operands_length >> gvs[]) >>
      mp_tac (Q.INST [`sp` |-> `post`, `tv` |-> `g.if_tvar`]
        (SPEC_ALL inl_boundary_pending_open)) >>
      impl_tac >- (simp[] >> Cases_on `venomLayout$ceil32 (w2n sz) = 0` >> simp[]) >>
      disch_then (ACCEPT_TAC o BETA_RULE)) >>
  `inl_boundary_window_cursor fn ob k mids cb r s /\
    ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r)` by
    metis_tac[] >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_window_inside)) >>
  impl_tac >- (conj_tac >- (qexists_tac `bb` >> asm_rewrite_tac []) >>
    first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `wb` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_restore_live_cut C C' site fs wb s.vs_inst_idx f a i` by
    (mp_tac (Q.INST [`bb` |-> `wb`, `k` |-> `s.vs_inst_idx`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
  `MEM i (inl_restore_interior ob k mids cb r)` by
    (qpat_assum `inl_restore_live_cut _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_restore_live_cut_def]) >>
     qpat_x_assum `get_instruction wb s.vs_inst_idx = SOME i` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
     qpat_assum `EL s.vs_inst_idx wb.bb_instructions = i` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     irule inl_splice_inside_instruction >> simp[]) >>
  `wb = bb` by metis_tac[optionTheory.SOME_11] >>
  `~is_param_opcode i.inst_opcode` by
    (drule_all inl_restore_window_interior_ordinary >> simp[EVERY_MEM] >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `~MEM v i.inst_outputs /\ ~MEM i.inst_opcode [INVOKE;DALLOCA;SETFMP;DRET]` by
    (qpat_assum `_ ==> ~MEM v i.inst_outputs /\ _` mp_tac >>
     impl_tac >- (conj_tac >- (qexists_tac `bb` >> asm_rewrite_tac []) >>
       first_assum ACCEPT_TAC) >>
     simp[MEM]) >>
  `i.inst_opcode <> DALLOCA` by fs[MEM] >>
  `dyn' = dyn` by simp[] >>
  qpat_x_assum `dyn' = dyn` SUBST_ALL_TAC >>
  drule_all inl_first_cut_mapped_value_inst >> strip_tac >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov` by
    (irule inl_boundary_occurrence_env >> qexistsl_tac [`G`,`H`,`discarded owner`,`s`,`tn.t_var`] >>
     simp[] >> fs[occurrence_annotation_ok_def]) >>
  `inl_restore_live_affine f a.ia_state i` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
         ``(discarded:num -> string set) owner``]
      (Q.INST [`t` |-> `a.ia_state`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
        (SPEC_ALL inl_boundary_live_affine))) >>
     simp[]) >>
  SUBGOAL_THEN ``inl_boundary_pending discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a ob k mids cb r`` (assume_tac o BETA_RULE)
  >- (qpat_assum `inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
        suspended sites dyn f a` (mp_tac o BETA_RULE) >>
     disch_then (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] mp_tac) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
       qexists_tac `bb` >> asm_rewrite_tac []) >> disch_then (ACCEPT_TAC o BETA_RULE)) >>
  `lookup_var v (next_inst post) = lookup_var v f.if_state /\
   lookup_var (f.if_var v) (next_inst tp) = lookup_var (f.if_var v) a.ia_state /\
   post.vs_params = f.if_state.vs_params /\ tp.vs_params = a.ia_state.vs_params /\
   post.vs_fmp = f.if_state.vs_fmp` by
    (mp_tac (Q.INST [`sp` |-> `post`] (SPEC_ALL inl_boundary_window_regular_fields)) >>
     simp[]) >>
  `!live_tv. ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)` by
    (qx_gen_tac `live_tv` >>
     mp_tac (Q.INST [`bb` |-> `wb`, `j` |-> `s.vs_inst_idx`, `sp` |-> `post`, `tv` |-> `g.if_tvar`]
       (SPEC_ALL inl_boundary_live_ordinary_edge)) >>
     simp[]) >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_pending_advance)) >>
  impl_tac >- (simp[next_inst_def] >>
    qpat_assum `lookup_var v (next_inst post) = _` (mp_tac o REWRITE_RULE [next_inst_def]) >>
    qpat_assum `lookup_var (f.if_var v) (next_inst tp) = _` (mp_tac o REWRITE_RULE [next_inst_def]) >>
    simp[lookup_var_def]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_ordinary_saved:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  ptr_discipline F lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  frame_reachable_while F (\K tt fn i s. ~cut_safe_decode_stop K tt fn s)
     vs C stk PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  taint_within F D C vs /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inlined_dallocas_fit vs C' /\ inlined_frames_fit vs C' /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  i.inst_opcode <> SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na tp B' H' sites' dyn' discarded'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    na.ia_fn = a.ia_fn /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B' HP H' g fs na suspended sites' dyn' /\
    inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites' dyn' /\
    inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites' dyn' g na /\
    inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inl_fit_ordinary_source_syntax >> strip_tac >>
  `i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (BETA_RULE (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
      (SPEC_ALL inl_first_cut_discarded_next)))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_replay_nonrestore) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`g`,`na`,`tp`,`sites'`,`dyn'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `discarded' = \serial. if serial = owner
    then discarded owner DIFF set i.inst_outputs else discarded serial` >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
    n owner U (occurrence_sites_step owner B i post) HP (occurrence_step owner HP H i post)
    g fs na suspended sites' dyn'` by simp[Abbr `discarded'`] >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `q' = _` (fn eq =>
    qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [eq, inl_site_boundary_projected_def])) >>
  qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `~MEM owner (MAP (\u. u.of_owner) U)` by (drule occ_frame_reachable_owner_fresh >> simp[]) >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner` by
    (simp[Abbr `discarded'`] >> fs[MEM_MAP] >> metis_tac[]) >>
  `DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)}` by
    (mp_tac (SPEC_ALL (INST_TYPE [alpha |-> ``:num``] inl_fit_saved_static_advance)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE` by
    (qpat_assum `a.ia_inst.inst_opcode = i.inst_opcode \/ _` (DISJ_CASES_THEN assume_tac) >>
     fs[is_terminator_def]) >>
  `step_inst_base a.ia_inst a.ia_state = OK tp` by metis_tac[step_inst_non_invoke] >>
  `na.ia_state = next_inst tp` by
    (qpat_assum `step_inst 0 C' a.ia_inst a.ia_state = OK tp`
      (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
     simp[next_inst_def, arithmeticTheory.ADD1]) >>
  `na.ia_state.vs_params = a.ia_state.vs_params` by
    (drule_all venomInstProofs1Theory.step_inst_base_preserves_all >> simp[next_inst_def]) >>
  `inl_boundary_saved discarded vs C C' lo D site stk U fs na suspended sites' dyn'` by
    (irule inl_boundary_saved_advance_maps >> qexistsl_tac [`a`,`dyn`,`sites`] >>
     simp[next_inst_def]) >>
  `inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites' dyn'` by
    (irule inl_boundary_saved_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  qpat_assum `step_inst fuel C i s = OK post`
    (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
  `next_inst post = post with vs_inst_idx := SUC s.vs_inst_idx` by
    simp[next_inst_def, arithmeticTheory.ADD1] >>
  `g.if_state = next_inst post` by fs[inl_frame_projection_def] >>
  `FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs` by
    (drule_all step_inst_base_fdom >> simp[]) >>
  `!tv. g with if_tvar := tv = f with <|if_state := next_inst post;
      if_prov := step_prov PG f.if_prov i post;
      if_occ := occurrence_step owner HP f.if_occ i post; if_tvar := tv|>` by
    (qx_gen_tac `tv` >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) owner``]
       (SPEC_ALL inl_boundary_live_value_frame)) >>
     simp[] >> impl_tac >- fs[Abbr `discarded'`] >> disch_then ACCEPT_TAC) >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_windows_next)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  qexistsl_tac [`g`,`na`,`tp`,`occurrence_sites_step owner B i post`,
    `occurrence_step owner HP H i post`,`sites'`,`dyn'`,`discarded'`] >>
  simp[Abbr `discarded'`] >>
  qpat_assum `na.ia_state = next_inst tp` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
  first_assum ACCEPT_TAC
QED

Triviality inl_boundary_windows_block:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn j sn ros ro rhs rh)
    n owner U B HP (entry_prov fn sp H) g fs na suspended sites dyn /\
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ inliner_shape_ok C /\ is_terminator i.inst_opcode /\ MEM i.inst_opcode [JMP;JNZ] /\
  step_inst fuel C i s = OK sp /\ step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ ~sp.vs_halted /\ ~tp.vs_halted /\
  enters_block fn sp sn /\ enters_block a.ia_fn tp na.ia_state /\
  a.ia_fn = na.ia_fn /\ a.ia_entry = na.ia_entry /\
  sn.vs_fmp = s.vs_fmp /\ sn.vs_params = s.vs_params /\
  na.ia_state.vs_params = a.ia_state.vs_params /\
  discarded' owner = discarded owner DIFF origin_entry_writes fn sp /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn g na
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_source_shape) >> impl_tac
  >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG _ _ fn j sn ros ro rhs rh) n owner U B HP _ g fs na suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ g.if_state = sn` by fs[inl_frame_projection_def] >>
  `f.if_var = g.if_var` by metis_tac[inl_boundary_same_frame_position_maps] >>
  `step_inst_base i s = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp` by
    (qpat_assum `MEM i.inst_opcode [JMP;JNZ]`
       (DISJ_CASES_THEN assume_tac o SIMP_RULE (srw_ss()) []) >> fs[step_inst_non_invoke]) >>
  BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (assume_tac o BETA_RULE)) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `ctx` |-> `C`, `u` |-> `sp`, `t` |-> `sn`]
    (SPEC_ALL lower_budget_extend_block_control))) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  impl_tac >- (qpat_assum `g.if_state = sn` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `dst` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  SUBGOAL_THEN ``inl_boundary_window_cursor fn ob k mids cb r s`` (assume_tac o BETA_RULE)
  >- (BETA_TAC >> qpat_assum `_ <=> _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      qpat_assum `g.if_state = sn` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  `~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r)` by
    (mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
       (SPEC_ALL lower_budget_extend_cursor_opcodes))) >>
     impl_tac >- simp[] >> strip_tac >>
     strip_tac >> `i.inst_opcode = SETFMP` by simp[] >> fs[MEM]) >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_window_inside)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `bb` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_restore_live_cut C C' site fs bb s.vs_inst_idx f a i` by
    (mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
  `inl_effect_outputs f fs i a.ia_inst` by
    (`i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
       ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
       fs[MEM, is_param_opcode_def] >>
     `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
     drule_all inl_fit_branch_fetch_outputs >> strip_tac >>
     drule_all_then ACCEPT_TAC inl_first_cut_projected_outputs) >>
  `phi_prefix_length dst.bb_instructions = 0` by
    (mp_tac (Q.INST [`opening` |-> `ob`, `a` |-> `k`, `closing` |-> `cb`]
       (SPEC_ALL inl_restore_branch_source_phi)) >> fs[]) >>
  `sn.vs_inst_idx = 0` by
    (qpat_x_assum `enters_block fn sp sn` mp_tac >>
     simp[enters_block_def, analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok] >> strip_tac >> simp[]) >>
  `na.ia_state.vs_inst_idx = 0` by
    (qpat_x_assum `inl_site_frame_position site g fs na` mp_tac >>
     Cases_on `fs` >> Cases_on `fn = site.site_caller` >>
     simp[inl_site_frame_position_def, inl_clone_pc_def, inl_caller_pc_def, LET_THM]) >>
  `na.ia_state.vs_vars = tp.vs_vars` by
    (qpat_x_assum `enters_block a.ia_fn tp na.ia_state` mp_tac >>
     PURE_REWRITE_TAC [enters_block_def] >>
     disch_then (qx_choosel_then [`tb`,`tphi`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
     `phi_prefix_length tb.bb_instructions = 0` by
       (qpat_assum `na.ia_state = _` (mp_tac o AP_TERM ``venom_state_vs_inst_idx``) >> simp[]) >>
     qpat_x_assum `eval_phis tp tb.bb_instructions = OK tphi` mp_tac >>
     simp[analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok]) >>
  `!v. lookup_var v g.if_state = lookup_var v f.if_state /\
      lookup_var (f.if_var v) na.ia_state = lookup_var (f.if_var v) a.ia_state` by
    (`!v. lookup_var v tp = lookup_var v a.ia_state` by metis_tac[step_terminator_preserves_vars] >>
     `!v. lookup_var v sp = lookup_var v s` by metis_tac[step_terminator_preserves_vars] >>
     qx_gen_tac `w` >>
     qpat_assum `!v. lookup_var v tp = lookup_var v a.ia_state`
       (assume_tac o REWRITE_RULE [lookup_var_def, ASSUME ``f.if_var = g.if_var``] o Q.SPEC `f.if_var w`) >>
     qpat_assum `!v. lookup_var v sp = lookup_var v s`
       (assume_tac o REWRITE_RULE [lookup_var_def] o Q.SPEC `w`) >>
     simp[lookup_var_def]) >>
  `!live_tv. ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)` by
    (qx_gen_tac `live_tv` >> qexists_tac `live_tv` >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
       ``(discarded:num -> string set) owner``]
      (Q.INST [`j` |-> `s.vs_inst_idx`] (SPEC_ALL inl_boundary_live_block_edge))) >>
     simp[MEM] >>
     qpat_assum `discarded' owner = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[] >>
     impl_tac >- (qpat_assum `MEM i.inst_opcode [JMP;JNZ]`
       (DISJ_CASES_THEN (fn th => simp_tac (srw_ss()) [th]) o SIMP_RULE (srw_ss()) [])) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`sites'` |-> `sites`] (SPEC_ALL inl_boundary_pending_advance))) >>
  impl_tac >- (simp[SUBMAP_REFL] >>
    qpat_assum `inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
       suspended sites dyn f a` (mp_tac o BETA_RULE) >>
    disch_then (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] mp_tac) >>
    impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `f.if_state = s` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
    disch_then (mp_tac o BETA_RULE) >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_block_saved:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q' ==>
  ?g na tp discarded'.
    a.ia_inst.inst_opcode = i.inst_opcode /\
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\ ~tp.vs_halted /\
    enters_block a.ia_fn tp na.ia_state /\ na.ia_fn = a.ia_fn /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B HP (entry_prov fn sp H) g fs na suspended sites dyn /\
    inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites dyn /\
    inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites dyn g na /\
    inl_boundary_discarded fn g.if_state.vs_current_bb g.if_state.vs_inst_idx (discarded' owner)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
      (SPEC_ALL inl_boundary_discarded_reads))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then assume_tac >>
  `!v j. v IN discarded owner /\ MEM j (fn_insts fn) /\ j.inst_opcode = PHI ==>
     ~MEM (Var v) j.inst_operands` by first_assum ACCEPT_TAC >>
  mp_tac (SPEC_ALL inl_first_cut_replay_branch) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`g`,`na`,`tp`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `discarded' = \serial:num. if serial = owner
    then discarded owner DIFF origin_entry_writes fn sp else discarded serial` >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B HP (entry_prov fn sp H) g fs na suspended sites dyn` by
    simp[Abbr `discarded'`] >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  rename1 `enters_block fn sp sn` >>
  `sn.vs_current_bb = sp.vs_current_bb` by metis_tac[ptrDisciplineControlTheory.enters_block_current_bb] >>
  `sp.vs_params = s.vs_params` by metis_tac[inl_replay_term_fields] >>
  `i.inst_outputs = [] /\ step_inst_base i s = OK sp /\
    MEM i.inst_opcode [JMP;JNZ;DJMP] /\
    i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP /\ i.inst_opcode <> DRET` by
    (qpat_assum `MEM i.inst_opcode [JMP;JNZ]`
      (DISJ_CASES_THEN assume_tac o SIMP_RULE (srw_ss()) []) >>
     fs[inst_wf_def, step_inst_non_invoke, LENGTH_NIL]) >>
  `sp.vs_fmp = s.vs_fmp` by metis_tac[step_inst_base_OK_fmp_frame] >>
  `sn.vs_fmp = s.vs_fmp /\ sn.vs_params = s.vs_params` by
    (qpat_assum `enters_block fn sp sn` (mp_tac o MATCH_MP inl_replay_enter_fields) >> simp[]) >>
  `MEM sp.vs_current_bb (extend_window_targets i)` by
    (drule_all_then ACCEPT_TAC extend_step_target) >>
  `?dest. lookup_block sp.vs_current_bb fn.fn_blocks = SOME dest /\
    bb_well_formed dest /\ sn.vs_inst_idx = phi_prefix_length dest.bb_instructions /\
    phi_prefix_length dest.bb_instructions < LENGTH dest.bb_instructions` by
    (qpat_assum `enters_block fn sp sn` (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
     rename1 `lookup_block sp.vs_current_bb fn.fn_blocks = SOME dest` >>
     qexists_tac `dest` >> conj_tac >- first_assum ACCEPT_TAC >>
     `MEM dest fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `bb_well_formed dest` by fs[wf_function_def, EVERY_MEM] >>
     `sn.vs_inst_idx = phi_prefix_length dest.bb_instructions` by simp[] >>
     simp[] >>
     rename1 `active_inst fn j sn` >>
     mp_tac (Q.INST [`s` |-> `sn`, `inst` |-> `j`]
       (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
     simp[get_instruction_def]) >>
  pop_assum strip_assume_tac >>
  `inl_boundary_discarded fn sn.vs_current_bb sn.vs_inst_idx (discarded' owner)` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) owner``]
       (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
        (SPEC_ALL inl_first_cut_discarded_block))) >>
     simp[Abbr `discarded'`]) >>
  qpat_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  `g.if_state = sn /\ !u. MEM u U ==> u.of_owner <> owner` by
    (qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     conj_tac >- fs[inl_frame_projection_def] >>
     drule occ_frame_reachable_owner_fresh >> simp[MEM_MAP] >> metis_tac[]) >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner` by
    simp[Abbr `discarded'`, EQ_SYM_EQ] >>
  `inl_boundary_saved discarded vs C C' lo D site stk U fs na suspended sites dyn` by
    (irule inl_boundary_saved_advance_maps >> qexistsl_tac [`a`,`dyn`,`sites`] >>
     simp[SUBMAP_REFL]) >>
  `inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites dyn` by
    (irule inl_boundary_saved_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  `inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites dyn g na` by
    (mp_tac (BETA_RULE (Q.INST [`j` |-> `inst'`, `ros` |-> `oms`,
       `ro` |-> `origin_entry fn sp om`, `rhs` |-> `hs`,
       `rh` |-> `h ++ [OriginBlock fuel sp; OriginObserve
          (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) inst' sn)]`]
       (SPEC_ALL inl_boundary_windows_block))) >>
     impl_tac >- simp[Abbr `discarded'`] >> disch_then ACCEPT_TAC) >>
  qexistsl_tac [`g`,`na`,`tp`,`discarded'`] >>
  simp[] >>
  qpat_assum `inl_boundary_unwritten fn sn.vs_current_bb sn.vs_inst_idx _`
    (ACCEPT_TAC o PURE_REWRITE_RULE
      [ASSUME ``sn.vs_current_bb = sp.vs_current_bb``,
       ASSUME ``sn.vs_inst_idx = phi_prefix_length dest.bb_instructions``])
QED

Overload inl_boundary_root[local] =
  ``\vs root.
    root.bp_stack = [] /\ root.bp_state.vs_initial_fmp = vs.vs_initial_fmp /\
    root.bp_state.vs_fmp = vs.vs_fmp /\ root.bp_state.vs_call_ctx = vs.vs_call_ctx /\
    root.bp_state.vs_outcomes = vs.vs_outcomes``

Overload inl_boundary_target_stack[local] =
  ``\tq suspended.
      MAP (\cf. (cf.cf_fn,cf.cf_inst,cf.cf_state)) tq.bp_stack =
      MAP (\(g,gs,a). (a.ia_fn,a.ia_inst,a.ia_state)) suspended``

Overload inl_boundary_prefix[local] =
  ``\vs C C' lo D explicit site pre cfg.
    case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
    ?discarded n owner U B HP H f fs a suspended sites dyn
     root troot source target marks tmarks tq links.
      inl_site_boundary_projected discarded vs C C' lo D site cfg
        n owner U B HP H f fs a suspended sites dyn /\
      occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
      inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
      inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
      inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
        suspended sites dyn f a /\
      lower_budget_path F (D,lo,explicit,C) root source marks (inl_source_point cfg) /\
      lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
      inl_splice_recorded_path C C' site root troot source target (inl_source_point cfg) tq links /\
      LENGTH source = LENGTH pre /\ inl_boundary_root vs root /\ inl_boundary_root vs troot /\
      tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\ inl_boundary_target_stack tq suspended``

Triviality inl_boundary_prefix_entry:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ ptr_discipline F lo C vs /\
  inlined_frames_fit vs C' ==>
  inl_boundary_prefix vs C C' lo D explicit site [] start
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_first_cut_projected_entry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`f`,`a`,`root`,`troot`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all (BETA_RULE inl_boundary_entry_no_window) >> disch_then assume_tac >>
  Cases_on `start` >>
  rename1 `joint_initial vs C (JointConfig frames params prov tn code inst st oms om hs h)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [joint_config_case_def]) >>
  simp_tac bool_ss [joint_config_case_def] >>
  `frames = []` by metis_tac[] >>
  `f.if_state = st` by fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
  `inl_boundary_root vs root /\ inl_boundary_root vs troot` by
    (BETA_TAC >>
     qpat_assum `root.bp_state = troot.bp_state` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `root.bp_state = (vs with <|vs_prev_bb := NONE; vs_current_bb := _; vs_inst_idx := 0|>)`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  qexistsl_tac [`combin$K {}`,`1`,`0`,`[]`,`FEMPTY`,`[]`,`FEMPTY`,`f`,`[]`,`a`,`[]`,
    `FEMPTY`,`FEMPTY`,`root`,`troot`,`[]`,`[]`,`[]`,`[]`,`troot`,`[]`] >>
  qpat_x_assum `root = _` SUBST_ALL_TAC >>
  qpat_x_assum `frames = []` SUBST_ALL_TAC >>
  BETA_TAC >> simp[inl_boundary_saved_def] >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qpat_assum `!ob k mids cb r. _ ==> _`
    (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] (fn th =>
      let val outside = Q.SPEC `bb` (MP th (ASSUME (lhand (concl th))))
          val impossible = MP outside (ASSUME (lhand (concl outside)))
      in CONTR_TAC (MP (NOT_ELIM impossible) (ASSUME (rand (concl impossible)))) end))
QED

Triviality inl_boundary_prefix_block:
  inl_boundary_prefix vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q' ==>
  inl_boundary_prefix vs C C' lo D explicit site (pre ++ [(SOME (OriginBlock fuel sp),q')]) q'
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
      `suspended`,`sites`,`dyn`,`root`,`troot`,`src`,`dst`,`marks`,`tmarks`,`tp`,`links`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_block_saved)) >>
  impl_tac >- (asm_rewrite_tac[] >>
    qpat_assum `!ob k mids cb r. _ ==> _` (mp_tac o BETA_RULE) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`f'`,`a'`,`tpost`,`discarded'`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root src marks p` >>
  mp_tac (Q.INST [`post` |-> `sp`, `tfuel` |-> `0`, `n'` |-> `n`, `owner'` |-> `owner`,
    `U'` |-> `U`, `B'` |-> `B`, `HP'` |-> `HP`, `H'` |-> `entry_prov fn sp H`,
    `fs'` |-> `fs`, `suspended'` |-> `suspended`, `sites'` |-> `sites`, `dyn'` |-> `dyn`]
    (SPEC_ALL inl_first_cut_record_projected_block)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `p`]) >>
  disch_then (qx_choosel_then [`suffix`,`marks'`,`tmarks'`,`tq`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  rename1 `enters_block fn sp sn` >>
  `occurrence_annotation_ok (dyn_floor C vs) n owner U B HP (entry_prov fn sp H)
     stk PG (entry_prov fn sp G) sn` by
    (drule_all_then ACCEPT_TAC occurrence_annotation_block) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  `f'.if_state = sn` by
    (qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     fs[inl_frame_projection_def]) >>
  simp_tac bool_ss [joint_config_case_def] >>
  qexistsl_tac [`discarded'`,`n`,`owner`,`U`,`B`,`HP`,`entry_prov fn sp H`,`f'`,`fs`,
    `a'`,`suspended`,`sites`,`dyn`,`root`,`troot`,
    `src ++ [BudgetStep (LENGTH src) p i fuel (OK sp) (inl_source_point
      (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn inst' sn oms
        (origin_entry fn sp om) hs (h ++ [OriginBlock fuel sp; OriginObserve
           (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) inst' sn)])))]`,
    `dst ++ [suffix]`,`marks'`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `f'.if_state = sn` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      first_assum ACCEPT_TAC)
  >- (qpat_assum `inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites dyn f' a'`
       (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) [ASSUME ``f'.if_state = sn``])
  >- (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks' _`
       (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) [])
  >- (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
       (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) [])
  >> simp[LENGTH_APPEND]
QED

Triviality inl_boundary_projection_annotation:
  inl_site_boundary_projected discarded vs C C' lo D site cfg
    n owner U B HP H f fs a suspended sites dyn /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline F lo C vs ==>
  case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s
Proof
  Cases_on `cfg` >> simp[inl_site_boundary_projected_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule occ_frame_reachable_annotation >> disch_then (qspec_then `lo` mp_tac) >> simp[]
QED

Triviality inl_boundary_windows_outside:
  inl_boundary_no_window fn f.if_state ==>
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a
Proof
  BETA_TAC >>
  disch_then (fn outside =>
    qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
    disch_then (fn facts => CONTR_TAC
      (MP (NOT_ELIM (MP (Q.SPECL [`ob`,`k`,`mids`,`cb`,`r`] outside)
        (CONJUNCT1 facts))) (CONJUNCT2 facts))))
QED

Triviality inl_boundary_ordinary_packet:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  ptr_discipline F lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  frame_reachable_while F (\K tt fn i s. ~cut_safe_decode_stop K tt fn s)
     vs C stk PG G tn fn i s /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  taint_within F D C vs /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inlined_dallocas_fit vs C' /\ inlined_frames_fit vs C' /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na tp B' H' sites' dyn' discarded'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    na.ia_fn = a.ia_fn /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B' HP H' g fs na suspended sites' dyn' /\
    inl_boundary_saved discarded' vs C C' lo D site stk U fs na suspended sites' dyn' /\
    inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites' dyn' g na /\
    inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all inl_boundary_source_shape >> strip_tac >>
      `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
      mp_tac (SPEC_ALL inl_boundary_pending_replay_close) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`g`,`na`,`saved`,`tp`,`discarded'`]
        (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qpat_assum `joint_transition _ _ _ _`
        (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
      `g.if_state = post with vs_inst_idx := SUC s.vs_inst_idx` by
        (qpat_assum `q' = _` (fn eq =>
          qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _`
            (strip_assume_tac o PURE_REWRITE_RULE [eq, inl_site_boundary_projected_def])) >>
         fs[inl_frame_projection_def]) >>
      qexistsl_tac [`g`,`na`,`tp`,`B`,`H`,`sites`,`saved`,`discarded'`] >>
      simp_tac bool_ss [] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (DISJ1_TAC >> first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`f` |-> `g`, `a` |-> `na`, `discarded` |-> `discarded'`, `dyn` |-> `saved`]
        (SPEC_ALL inl_boundary_windows_outside)) >>
      impl_tac >- (qpat_assum `g.if_state = _` (fn th => PURE_REWRITE_TAC [th]) >>
        first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) []) >>
  mp_tac (SPEC_ALL inl_boundary_ordinary_saved) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

Triviality inl_boundary_prefix_ordinary:
  inl_boundary_prefix vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  joint_initial vs C start /\
  joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==>
    case EL k (start::MAP SND pre) of JointConfig ks KP K kt kfn ki st kos ko khs kh =>
      ~cut_safe_decode_stop K kt kfn st) /\
  ~cut_safe_decode_stop G tn fn s /\
  ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s) /\
  inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
    allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  ptr_discipline F lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  taint_within F D C vs /\ inlined_dallocas_fit vs C' /\ inlined_frames_fit vs C' /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  inl_boundary_prefix vs C C' lo D explicit site (pre ++ [(SOME (OriginOrdinary fuel post),q')]) q'
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
      `suspended`,`sites`,`dyn`,`root`,`troot`,`src`,`dst`,`marks`,`tmarks`,`tp`,`links`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_then (assume_tac o BETA_RULE) inl_boundary_stopped_initial >>
  drule_all inl_boundary_stopped_segment >> simp_tac (srw_ss()) [] >> strip_tac >>
  `!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st` by
    (rpt gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  `ctx_has_dalloca C ==> allocas_below_fmp s` by
    (qpat_assum `!ks KP K kt kfn ki st. _ ==> _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[]) >>
  mp_tac (SPEC_ALL inl_first_cut_source_access) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
      (SPEC_ALL inl_boundary_discarded_reads))) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (SPEC_ALL inl_first_cut_ordinary_access)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >> strip_tac >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_ordinary_packet)) >>
  impl_tac >- (asm_rewrite_tac[] >>
    qpat_assum `!ob k mids cb r. _ ==> _` (mp_tac o BETA_RULE) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`f'`,`a'`,`tpost`,`B'`,`H'`,`sites'`,`dyn'`,`discarded'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root src marks p` >>
  mp_tac (Q.INST [`tfuel` |-> `0`, `n'` |-> `n`, `owner'` |-> `owner`,
    `U'` |-> `U`, `HP'` |-> `HP`, `fs'` |-> `fs`, `suspended'` |-> `suspended`]
    (SPEC_ALL inl_first_cut_record_projected_value)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `p`] >>
    qpat_assum `a.ia_inst.inst_opcode = i.inst_opcode \/ _`
      (DISJ_CASES_THEN2 (fn th => DISJ1_TAC >> ACCEPT_TAC (SYM th))
         (fn th => DISJ2_TAC >> ACCEPT_TAC th))) >>
  disch_then (qx_choosel_then [`suffix`,`marks'`,`tmarks'`,`tq`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (Q.INST [`cfg` |-> `q'`, `f` |-> `f'`, `a` |-> `a'`, `B` |-> `B'`, `H` |-> `H'`,
    `discarded` |-> `discarded'`, `sites` |-> `sites'`, `dyn` |-> `dyn'`]
    (SPEC_ALL inl_boundary_projection_annotation)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then assume_tac >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (BETA_RULE o REWRITE_RULE [joint_config_case_def]) >>
  simp_tac bool_ss [joint_config_case_def] >>
  qexistsl_tac [`discarded'`,`n`,`owner`,`U`,`B'`,`HP`,`H'`,`f'`,`fs`,
    `a'`,`suspended`,`sites'`,`dyn'`,`root`,`troot`,
    `src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point
      (JointConfig stk PG (step_prov PG G i post) (step_taint i s post tn) fn inst'
        (post with vs_inst_idx := SUC s.vs_inst_idx) oms (origin_step PG om i post) hs
        (h ++ [OriginOrdinary fuel post; OriginObserve
          (OriginSnapshot fn PG (step_prov PG G i post) (origin_step PG om i post) inst'
            (post with vs_inst_idx := SUC s.vs_inst_idx))])))]`,
    `dst ++ [suffix]`,`marks'`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `inl_boundary_windows discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites' dyn' f' a'` (mp_tac o BETA_RULE) >>
    simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks' _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  simp[LENGTH_APPEND]
QED

Triviality inl_boundary_prefix_call:
  inl_boundary_prefix vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn ci s oms om hs h) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  o1_run_state_ok vs /\ taint_ok fn tn ci s /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' ==>
  inl_boundary_prefix vs C C' lo D explicit site (pre ++ [(NONE,q')]) q'
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
      `suspended`,`sites`,`dyn`,`root`,`troot`,`src`,`dst`,`marks`,`tmarks`,`tp`,`links`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all inl_boundary_source_shape >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`, `i` |-> `ci`]
      (SPEC_ALL inl_boundary_discarded_reads))) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  mp_tac (Q.INST [`omitted_frames` |-> `discarded`] (SPEC_ALL inl_first_cut_replay_call)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ops`,`callee`,`i`,`cs`,`g`,`fs'`,`b`,`suspended'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `cf = <|cf_fn := fn; cf_inst := ci; cf_state := s; cf_params := PG;
     cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `u = <|of_owner := owner; of_prov := H; of_params := HP|>` >>
  qabbrev_tac `discarded' = \serial:num. if serial = n then {} else discarded serial` >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
    (SUC n) n (u::U) B (MAP (op_prov H) ops) FEMPTY g fs' b suspended' sites dyn` by
    simp[Abbr `discarded'`, Abbr `u`] >>
  qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  drule occ_frame_reachable_owner_fresh >> strip_tac >>
  `owner <> n /\ !w. MEM w U ==> w.of_owner <> n` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  `discarded' n = {} /\ discarded' owner = discarded owner /\
    (!w. MEM w U ==> discarded' w.of_owner = discarded w.of_owner)` by simp[Abbr `discarded'`] >>
  `inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H f fs a suspended sites dyn` by
    (irule inl_boundary_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  `inl_boundary_saved discarded' vs C C' lo D site stk U fs a suspended sites dyn` by
    (irule inl_boundary_saved_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  `sites = DRESTRICT sites {key | MEM (FST key) (MAP (\w. w.of_owner) (u::U))}` by
    (ONCE_REWRITE_TAC [fmap_eq_flookup] >> qx_gen_tac `key` >>
     simp[FLOOKUP_DRESTRICT,Abbr `u`] >> Cases_on `FLOOKUP sites key` >> simp[] >>
     fs[ld_joint_geometry_def, FLOOKUP_DEF] >> metis_tac[]) >>
  `inl_boundary_saved discarded' vs C C' lo D site (cf::stk) (u::U) fs' b suspended' sites dyn` by
    (PURE_REWRITE_TAC [inl_boundary_saved_def] >>
     qexistsl_tac [`u`,`U`,`f`,`fs`,`a`,`suspended`,`sites`,`dyn`,`tn`,`n`,`B`,`oms`,`om`,`hs`,`h`] >>
     qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     simp[Abbr `cf`, Abbr `u`, SUBMAP_REFL] >>
     qpat_assum `sites = DRESTRICT sites _` (mp_tac o GSYM) >>
     simp_tac (srw_ss()) [] >> fs[] >>
     qpat_assum `fs = [] ==> f.if_fn = _ ==> _` mp_tac >>
     simp_tac (srw_ss()) [ASSUME ``f.if_fn = fn``, ASSUME ``f.if_state = s``]) >>
  `(fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label /\
     s.vs_inst_idx = site.site_index /\ b.ia_fn = a.ia_fn /\ a.ia_inst.inst_opcode = JMP /\
     step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state /\
     enters_block a.ia_fn b.ia_state b.ia_state /\ ~b.ia_state.vs_halted /\ suspended' = suspended) \/
    (inl_target_call C' a b /\ enters_block b.ia_fn b.ia_entry b.ia_state /\
     suspended' = (f,fs,a)::suspended)` by
    (qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac)
     >- (DISJ1_TAC >>
         qpat_assum `q' = _` (fn eq =>
           qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' (SUC n) n _ _ _ _ _ fs' _ _ _ _`
             (strip_assume_tac o REWRITE_RULE [eq,inl_site_boundary_projected_def])) >>
         qpat_assum `fs' = [f]` (fn frames =>
           qpat_assum `inl_site_frame_position site g fs' b` (mp_tac o REWRITE_RULE [frames])) >>
         simp[inl_site_frame_position_def]) >>
     DISJ2_TAC >> simp[]) >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root src marks p` >>
  mp_tac (Q.INST [`n'` |-> `SUC n`, `owner'` |-> `n`, `U'` |-> `u::U`, `B'` |-> `B`,
    `HP'` |-> `MAP (op_prov H) ops`, `H'` |-> `FEMPTY`, `sites'` |-> `sites`, `dyn'` |-> `dyn`]
    (SPEC_ALL inl_first_cut_record_projected_call)) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `p`]) >>
   disch_then (qx_choosel_then [`src_edge`,`dst_edge`,`tq`,`tmarks'`]
     (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `inl_boundary_target_stack tq suspended'` by
    (qpat_assum `suspended' = suspended /\ tq.bp_stack = tp.bp_stack \/ _`
       (DISJ_CASES_THEN strip_assume_tac) >>
     simp[] >> qpat_assum `inl_boundary_target_stack tp suspended` ACCEPT_TAC) >>
  `g.if_state = cs /\ inl_boundary_no_window callee cs` by
    (qpat_assum `q' = _` (fn eq =>
       qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' (SUC n) n _ _ _ _ _ fs' _ _ _ _`
         (assume_tac o PURE_REWRITE_RULE [eq])) >>
     conj_tac >- fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
     qpat_assum `joint_transition _ _ NONE _`
       (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_call_iff]) >>
     drule_all inl_fit_call_entry_fields >> strip_tac >>
     `?args. setup_callee callee args s = SOME cs /\ enters_block callee cs cs /\
       fn_entry_label callee = SOME cs.vs_current_bb` by
       (ntac 2 (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` mp_tac) >>
        simp[] >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `ALL_DISTINCT (fn_labels callee)` by
       (mp_tac (Q.INST [`stk` |-> `cf::stk`, `PG` |-> `MAP (op_prov G) ops`, `G` |-> `FEMPTY`,
         `tn` |-> `tn with t_var := FEMPTY`, `fn` |-> `callee`, `s` |-> `cs`,
         `oms` |-> `om::oms`, `om` |-> `FEMPTY`, `hs` |-> `h::hs`,
         `h` |-> `[OriginCallee cs; OriginObserve
           (OriginSnapshot callee (MAP (op_prov G) ops) FEMPTY FEMPTY i cs)]`,
         `discarded` |-> `discarded'`, `n` |-> `SUC n`, `owner` |-> `n`, `U` |-> `u::U`,
         `HP` |-> `MAP (op_prov H) ops`, `H` |-> `FEMPTY`, `f` |-> `g`, `fs` |-> `fs'`,
         `a` |-> `b`, `suspended` |-> `suspended'`]
        (SPEC_ALL inl_boundary_source_shape)) >> simp[Abbr `cf`] >> metis_tac[]) >>
     BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >> disch_tac >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `callee`, `s` |-> `cs`, `t` |-> `cs`,
       `b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`] (SPEC_ALL lower_budget_extend_entry_outside))) >>
     simp[]) >>
  `inl_boundary_windows discarded' vs C C' lo D site (cf::stk) (MAP (op_prov G) ops)
      callee (SUC n) n (u::U) (MAP (op_prov H) ops) fs' suspended' sites dyn g b` by
    (mp_tac (Q.INST [`discarded` |-> `discarded'`, `stk` |-> `cf::stk`,
       `PG` |-> `MAP (op_prov G) ops`, `fn` |-> `callee`, `n` |-> `SUC n`,
       `owner` |-> `n`, `U` |-> `u::U`, `HP` |-> `MAP (op_prov H) ops`,
       `fs` |-> `fs'`, `suspended` |-> `suspended'`, `f` |-> `g`, `a` |-> `b`]
       (SPEC_ALL inl_boundary_windows_outside)) >>
     impl_tac >- (qpat_assum `g.if_state = cs` (fn th => PURE_REWRITE_TAC [th]) >>
       first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  simp_tac bool_ss [joint_config_case_def] >>
  qexistsl_tac [`discarded'`,`SUC n`,`n`,`u::U`,`B`,`MAP (op_prov H) ops`,`FEMPTY`,`g`,`fs'`,
    `b`,`suspended'`,`sites`,`dyn`,`root`,`troot`,`src ++ [src_edge]`,`dst ++ [dst_edge]`,
    `marks`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `inl_boundary_windows discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  simp[LENGTH_APPEND]
QED

Triviality inl_boundary_prefix_return:
  inl_boundary_prefix vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q' ==>
  inl_boundary_prefix vs C C' lo D explicit site
    (pre ++ [(SOME (OriginResume fuel fn i s ret send post),q')]) q'
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`frames`,`B`,`HP`,`H`,`f`,`fs`,`a`,
      `suspended`,`sites`,`dyn`,`root`,`troot`,`src`,`dst`,`marks`,`tmarks`,`tp`,`links`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `joint_transition _ _ _ _` (mp_tac o PURE_ONCE_REWRITE_RULE [joint_transition_return]) >>
  simp_tac (srw_ss()) [] >>
  disch_then (qx_choosel_then [`cf`,`rest`,`prev_oms`,`caller_om`,`prev_hs`,`caller_h`,`j`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `stk = cf::rest` SUBST_ALL_TAC >>
  qpat_x_assum `inl_boundary_saved discarded vs C C' lo D site (cf::rest) frames fs a suspended sites dyn`
    (mp_tac o PURE_REWRITE_RULE [inl_boundary_saved_def]) >>
  disch_then (qx_choosel_then [`u`,`U`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,`B0`,
    `cos`,`co`,`chs`,`ch`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `frames = u::U` SUBST_ALL_TAC >>
  qabbrev_tac `current = JointConfig (cf::rest) PG G tn fn i s oms om hs h` >>
  qabbrev_tac `outs = cf.cf_inst.inst_outputs` >>
  qabbrev_tac `keep = COMPL (set outs)` >>
  qabbrev_tac `res = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `B' = DRESTRICT B {key | FST key <> owner}` >>
  qabbrev_tac `H' = DRESTRICT u.of_prov keep` >>
  qabbrev_tac `discarded' = \serial:num. if serial = u.of_owner
    then discarded serial DIFF set outs else discarded serial` >>
  `frame_reachable F vs C (cf::rest) PG G tn fn i s /\ ALL_DISTINCT (fn_labels fn)` by
    (mp_tac (Q.INST [`stk` |-> `cf::rest`, `U` |-> `u::U`]
       (SPEC_ALL inl_boundary_source_shape)) >> simp[Abbr `current`]) >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) owner``]
      (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
        (SPEC_ALL inl_boundary_discarded_reads))) >>
     simp[]) >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `sites0 = DRESTRICT sites {key | FST key <> owner} /\
   (!w. MEM w U ==> discarded' w.of_owner = discarded w.of_owner)` by
    (qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE
         [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
          ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``),
          inl_site_boundary_projected_def]) >>
     conj_tac
     >- (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `stk` |-> `cf::rest`,
           `U` |-> `u::U`, `has_dyn` |-> `ctx_has_dalloca C`]
           (SPEC_ALL (INST_TYPE [alpha |-> ``:string``] inl_fit_saved_static_pop))) >>
         impl_tac >- simp[] >> strip_tac >>
         qpat_assum `sites0 = DRESTRICT sites _` (fn th => PURE_REWRITE_TAC [th]) >>
         first_assum ACCEPT_TAC) >>
     drule occ_frame_reachable_owner_fresh >> simp[Abbr `discarded'`, MEM_MAP] >> metis_tac[]) >>
  `active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ ALL_DISTINCT (fn_labels cf.cf_fn) /\
   cf.cf_inst.inst_opcode = INVOKE` by
    (mp_tac (Q.INST [`stk` |-> `rest`, `PG` |-> `cf.cf_params`, `G` |-> `cf.cf_prov`,
      `tn` |-> `prior`, `fn` |-> `cf.cf_fn`, `i` |-> `cf.cf_inst`, `s` |-> `cf.cf_state`,
      `oms` |-> `cos`, `om` |-> `co`, `hs` |-> `chs`, `h` |-> `ch`,
      `n` |-> `n0`, `owner` |-> `u.of_owner`, `B` |-> `B0`, `HP` |-> `u.of_params`,
      `H` |-> `u.of_prov`, `f` |-> `g`, `fs` |-> `gs`, `a` |-> `a0`,
      `suspended` |-> `saved`, `sites` |-> `sites0`, `dyn` |-> `dyn0`]
       (SPEC_ALL inl_boundary_source_shape)) >> simp[] >> strip_tac >> simp[] >>
     `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
     qpat_assum `frame_reachable F _ _ (cf::rest) _ _ _ _ _ _`
       (mp_then Any (drule_all_then mp_tac) frame_reachable_prefix_stack) >>
     simp[matched_prefix_stack_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `res.vs_current_bb = cf.cf_state.vs_current_bb /\
    res.vs_inst_idx = SUC cf.cf_state.vs_inst_idx` by
    (drule_then assume_tac ptrDisciplineControlTheory.bind_return_current_bb >> simp[Abbr `res`]) >>
  `inl_boundary_discarded cf.cf_fn res.vs_current_bb res.vs_inst_idx (discarded' u.of_owner)` by
    (mp_tac (Q.INST [`fn` |-> `cf.cf_fn`, `inst` |-> `cf.cf_inst`, `s` |-> `cf.cf_state`]
       (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
     simp[] >> strip_tac >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
         ``(discarded:num -> string set) u.of_owner``]
       (Q.INST [`fn` |-> `cf.cf_fn`, `i` |-> `cf.cf_inst`, `bb` |-> `bb'`,
         `lbl` |-> `cf.cf_state.vs_current_bb`, `k` |-> `cf.cf_state.vs_inst_idx`]
         (SPEC_ALL inl_first_cut_discarded_next))) >>
     simp[Abbr `discarded'`, Abbr `outs`, is_terminator_def]) >>
  `inl_boundary_no_window cf.cf_fn res` by
    (BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >> disch_tac >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `cf.cf_fn`, `call_inst` |-> `cf.cf_inst`,
       `s` |-> `cf.cf_state`, `t` |-> `res`, `b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
       (SPEC_ALL lower_budget_extend_call_resume_outside))) >> simp[]) >>
  suspend "return_edges"
QED

Resume inl_boundary_prefix_return[return_edges]:
  SUBGOAL_THEN ``?b g' src_edge tail tq marks' tmarks'.
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n u.of_owner U B' u.of_params H' g' gs b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U B' u.of_params H' rest
      cf.cf_params (DRESTRICT cf.cf_prov keep) res /\
    b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
    b.ia_state.vs_params = a0.ia_state.vs_params /\
    w2n a0.ia_state.vs_fmp <= w2n b.ia_state.vs_fmp /\
    lower_budget_path F (D,lo,explicit,C) root (src ++ [src_edge]) marks' (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ tail) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [src_edge]) (dst ++ tail)
      (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\ inl_boundary_target_stack tq saved``
    (qx_choosel_then [`b`,`g'`,`src_edge`,`tail`,`tq`,`marks'`,`tmarks'`]
      (MAP_EVERY assume_tac o CONJUNCTS))
  >- (Cases_on `fs = []`
      >- suspend "retained" >> suspend "flat") >>
  suspend "return_finish"
QED

Resume inl_boundary_prefix_return[retained]:
  qpat_x_assum `fs = []` SUBST_ALL_TAC >>
  qpat_x_assum `if [] = [] then _ else _` (strip_assume_tac o SIMP_RULE bool_ss []) >>
  qpat_x_assum `suspended = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`before` |-> `prior`, `stk` |-> `rest`,
    `ros` |-> `prev_oms`, `ro` |-> `DRESTRICT caller_om keep`, `rhs` |-> `prev_hs`,
    `rh` |-> `caller_h ++ [OriginResume fuel fn i s ret send post; OriginObserve
      (OriginSnapshot cf.cf_fn cf.cf_params (DRESTRICT cf.cf_prov keep) (DRESTRICT caller_om keep) j res)]`]
    (SPEC_ALL inl_first_cut_replay_retained_return)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`, Abbr `res`] >>
    qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o PURE_REWRITE_RULE
        [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
          ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``)]) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`b`,`tpost`,`g'`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
     n u.of_owner U B' u.of_params H' g' gs b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U B' u.of_params H' rest
      cf.cf_params (DRESTRICT cf.cf_prov keep) res` by
    (qpat_assum `q' = _` SUBST1_TAC >>
     simp[Abbr `discarded'`,Abbr `B'`,Abbr `H'`,Abbr `keep`,Abbr `res`,Abbr `outs`] >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  `?tcf tstk. tp.bp_stack = tcf::tstk /\ tcf.cf_fn = a0.ia_fn /\
     tcf.cf_inst = a0.ia_inst /\ tcf.cf_state = a0.ia_state /\
     MAP (\cf. (cf.cf_fn,cf.cf_inst,cf.cf_state)) tstk =
       MAP (\(g,gs,a). (a.ia_fn,a.ia_inst,a.ia_state)) saved` by
    (qpat_assum `MAP _ tp.bp_stack = MAP _ ((g,gs,a0)::saved)` mp_tac >>
     Cases_on `tp.bp_stack` >> simp_tac (srw_ss()) [listTheory.MAP] >> metis_tac[]) >>
  mp_tac (Q.INST [`U` |-> `u::U`, `n'` |-> `n`, `owner'` |-> `u.of_owner`,
    `U'` |-> `U`, `HP'` |-> `u.of_params`, `fs'` |-> `gs`, `suspended` |-> `(g,gs,a0)::saved`,
    `suspended'` |-> `saved`, `sites'` |-> `sites0`, `dyn'` |-> `dyn0`,
    `next` |-> `q'`, `g` |-> `g'`, `cf` |-> `tcf`, `rest` |-> `tstk`, `tfuel` |-> `0`]
    (SPEC_ALL inl_first_cut_record_retained_return)) >>
  impl_tac >- (qpat_assum `!k. step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state`
      (assume_tac o Q.SPEC `0`) >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`] >>
    qpat_assum `a0.ia_inst.inst_outputs = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`src_edge`,`te`,`tq`,`marks'`,`tmarks'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`b`,`g'`,`src_edge`,`[te]`,`tq`,`marks'`,`tmarks'`] >>
  BETA_TAC >> simp[]
QED

Resume inl_boundary_prefix_return[flat]:
  qpat_x_assum `~(fs = [])` (fn neq =>
    qpat_x_assum `if fs = [] then _ else _` (strip_assume_tac o SIMP_RULE bool_ss [neq])) >>
  qpat_x_assum `fs = [g]` SUBST_ALL_TAC >>
  qpat_x_assum `gs = []` SUBST_ALL_TAC >>
  qpat_x_assum `suspended = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`before` |-> `prior`, `stk` |-> `rest`,
    `ros` |-> `prev_oms`, `ro` |-> `DRESTRICT caller_om keep`, `rhs` |-> `prev_hs`,
    `rh` |-> `caller_h ++ [OriginResume fuel fn i s ret send post; OriginObserve
      (OriginSnapshot cf.cf_fn cf.cf_params (DRESTRICT cf.cf_prov keep) (DRESTRICT caller_om keep) j res)]`]
    (SPEC_ALL inl_first_cut_replay_flat_return)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`, Abbr `res`] >>
    qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o PURE_REWRITE_RULE
        [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
          ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``)]) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`b`,`bb'`,`tpost`,`g'`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
     n u.of_owner U B' u.of_params H' g' [] b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U B' u.of_params H' rest
      cf.cf_params (DRESTRICT cf.cf_prov keep) res` by
    (qpat_assum `q' = _` SUBST1_TAC >>
     simp[Abbr `discarded'`,Abbr `B'`,Abbr `H'`,Abbr `keep`,Abbr `res`,Abbr `outs`] >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  mp_tac (Q.INST [`U` |-> `u::U`, `n'` |-> `n`, `owner'` |-> `u.of_owner`,
    `U'` |-> `U`, `HP'` |-> `u.of_params`, `sites'` |-> `sites0`, `dyn'` |-> `dyn0`,
    `successor` |-> `q'`, `bb` |-> `bb'`, `outs` |-> `cf.cf_inst.inst_outputs`]
    (SPEC_ALL inl_first_cut_record_projected_flat_return)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`]) >>
  disch_then (qx_choosel_then [`src_edge`,`tail`,`tq`,`marks'`,`tmarks'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`b`,`g'`,`src_edge`,`tail`,`tq`,`marks'`,`tmarks'`] >>
  BETA_TAC >> simp[]
QED

Resume inl_boundary_prefix_return[return_finish]:
  `inl_boundary_saved discarded vs C C' lo D site rest U gs b saved sites0 dyn0` by
    (irule inl_boundary_saved_advance_maps >> qexistsl_tac [`a0`,`dyn0`,`sites0`] >>
     simp[SUBMAP_REFL]) >>
  `inl_boundary_saved discarded' vs C C' lo D site rest U gs b saved sites0 dyn0` by
    (irule inl_boundary_saved_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  `g'.if_state = res` by
    (qpat_assum `q' = _` (fn eq =>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site q' _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [eq,inl_site_boundary_projected_def])) >>
     fs[inl_frame_projection_def]) >>
  `inl_boundary_windows discarded' vs C C' lo D site rest cf.cf_params cf.cf_fn
    n u.of_owner U u.of_params gs saved sites0 dyn0 g' b` by
    (mp_tac (Q.INST [`discarded` |-> `discarded'`, `stk` |-> `rest`,
       `PG` |-> `cf.cf_params`, `fn` |-> `cf.cf_fn`, `owner` |-> `u.of_owner`,
       `HP` |-> `u.of_params`, `fs` |-> `gs`, `suspended` |-> `saved`,
       `sites` |-> `sites0`, `dyn` |-> `dyn0`, `f` |-> `g'`, `a` |-> `b`]
       (SPEC_ALL inl_boundary_windows_outside)) >>
     impl_tac >- (qpat_assum `g'.if_state = res` (fn th => PURE_REWRITE_TAC [th]) >>
       first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  simp_tac bool_ss [joint_config_case_def] >>
  qexistsl_tac [`discarded'`,`n`,`u.of_owner`,`U`,`B'`,`u.of_params`,`H'`,`g'`,`gs`,
    `b`,`saved`,`sites0`,`dyn0`,`root`,`troot`,`src ++ [src_edge]`,`dst ++ tail`,
    `marks'`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `inl_boundary_windows discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks' _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  simp[LENGTH_APPEND]
QED

Finalise inl_boundary_prefix_return[local]

Overload inl_before_first_cut[local] =
  ``\cfg. case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
    ~cut_safe_decode_stop G tn fn s /\
    ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)``

Triviality inl_boundary_prefix_step:
  joint_initial vs C start /\ joint_segment C start pre q /\
  (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
  inl_before_first_cut q /\ joint_transition C q ev q' /\
  inl_boundary_prefix vs C C' lo D explicit site pre q /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  o1_run_state_ok vs /\ fmp_free_ctx C /\
  ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
    allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  taint_within F D C vs /\ inlined_dallocas_fit vs C' /\ inlined_frames_fit vs C' ==>
  inl_boundary_prefix vs C C' lo D explicit site (pre ++ [(ev,q')]) q'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `q` >>
  rename1 `joint_segment C start pre (JointConfig stk PG G tn code inst s oms om hs h)` >>
  rename1 `joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h)` >>
  qpat_x_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  `!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >>
     Cases_on `EL k (start::MAP SND pre)` >> simp[]) >>
  `!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st` by
    (rpt gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  `taint_ok fn tn i s` by
    (mp_tac (SPEC_ALL inl_first_cut_source_access) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `ev = NONE \/ (?fuel post. ev = SOME (OriginOrdinary fuel post)) \/
    (?fuel post. ev = SOME (OriginBlock fuel post)) \/
    (?fuel ret send post. ev = SOME (OriginResume fuel fn i s ret send post))` by
    (qpat_assum `joint_transition C _ ev q'` (mp_tac o PURE_ONCE_REWRITE_RULE [joint_transition_cases]) >>
     disch_then (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) >> gvs[] >>
     metis_tac[])
  >- (qpat_x_assum `ev = NONE` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`ci` |-> `i`]
        (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event``] inl_boundary_prefix_call))) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC)
  >- (rename1 `ev = SOME (OriginOrdinary fuel post)` >>
      qpat_x_assum `ev = SOME (OriginOrdinary fuel post)` SUBST_ALL_TAC >>
      mp_tac (SPEC_ALL inl_boundary_prefix_ordinary) >>
      impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >> disch_then ACCEPT_TAC)
  >- (rename1 `ev = SOME (OriginBlock fuel post)` >>
      qpat_x_assum `ev = SOME (OriginBlock fuel post)` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`sp` |-> `post`] (SPEC_ALL inl_boundary_prefix_block)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  rename1 `ev = SOME (OriginResume fuel fn i s ret send post)` >>
  qpat_x_assum `ev = SOME (OriginResume fuel fn i s ret send post)` SUBST_ALL_TAC >>
  mp_tac (SPEC_ALL inl_boundary_prefix_return) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexists_tac `P` >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_first_cut_projected_boundary:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  (cut_safe_decode_stop G tn fn s \/
   i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
      frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
        vs C ks KP K kt kfn ki st ==>
      (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
      allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
  mem_inv (\ctx f j t. inst_mem_below_frontiers j t \/ in_revert_forward f t \/
                      cut_safe_decode_read_at f j t) C vs /\
  taint_within F D C vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
  ?discarded n owner U B HP H f fs a suspended sites dyn
   root troot source target marks tmarks q tq links.
    inl_site_boundary_projected discarded vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    (!v. v IN discarded owner ==> ~retpc_var fn v) /\
    lower_budget_path F (D,lo,explicit,C) root source marks q /\
    lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
    inl_splice_recorded_path C C' site root troot source target q tq links /\
    LENGTH source = LENGTH pre /\
    root.bp_stack = [] /\ troot.bp_stack = [] /\
    root.bp_state.vs_initial_fmp = vs.vs_initial_fmp /\
    troot.bp_state.vs_initial_fmp = vs.vs_initial_fmp /\
    root.bp_state.vs_fmp = vs.vs_fmp /\ troot.bp_state.vs_fmp = vs.vs_fmp /\
    root.bp_state.vs_call_ctx = vs.vs_call_ctx /\
    troot.bp_state.vs_call_ctx = vs.vs_call_ctx /\
    root.bp_state.vs_outcomes = vs.vs_outcomes /\
    troot.bp_state.vs_outcomes = vs.vs_outcomes /\
    q.bp_fn = fn /\ q.bp_state = s /\ q.bp_stack = stk /\
    tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  first_x_assum (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `EVERY (fn_ptr_ok pol) C.ctx_functions` by fs[EVERY_MEM] >>
  `LENGTH (fn_entry_insts site.site_callee) < dimword (:256)` by
    (qpat_assum `inl_site_layout C C' id ist ist' site`
       (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
     fs[EVERY_MEM]) >>
  mp_tac (BETA_RULE (Q.INST
    [`P` |-> `inl_boundary_prefix vs C C' lo D explicit site`,
     `guard` |-> `inl_before_first_cut`] inl_boundary_prefix_induct)) >>
  impl_tac >-
    (conj_tac
     >- (mp_tac (BETA_RULE (SPEC_ALL inl_boundary_prefix_entry)) >> simp[]) >>
     qx_genl_tac [`prefix`,`q`,`ev`,`q'`] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     mp_tac (BETA_RULE (Q.INST [`pre` |-> `prefix`, `P` |-> `pol`] (SPEC_ALL inl_boundary_prefix_step))) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`pre`,`JointConfig stk PG G tn fn i s oms om hs h`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> simp_tac (srw_ss()) [joint_config_case_def] >>
  disch_then (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
    `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`target`,`marks`,`tmarks`,`tq`,`links`]
    (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))) >>
  qexistsl_tac [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
    `sites`,`dyn`,`root`,`troot`,`source`,`target`,`marks`,`tmarks`,
    `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,`tq`,`links`] >>
  BETA_TAC >> simp[]
QED
