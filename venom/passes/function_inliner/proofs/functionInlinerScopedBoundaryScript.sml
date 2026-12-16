Theory functionInlinerScopedBoundary
Ancestors
  functionInlinerSpliceHistory functionInlinerScopedFit functionInlinerScopedRoom
  functionInlinerRestoreLive extendRestoreGeometry pointerConfinedDefs
  functionInlinerRestoreContract relation
  functionInlinerSiteFitEntry
  frameFiniteExecution frameFiniteControl
  functionInlinerDefs functionInlinerSiteLayout indexedLists rich_list
  o1LowerDloadOccurrence
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerContract functionInlinerDecodeHeadroom functionInlinerOrigin
  frameJointTransition frameExecutionPrefix frameSelectedDecoration
  frameFiniteJointDecoration loweringCallBudgetHistory o1PassLift
  o1LowerDloadShared
  o1PassContract ptrDiscipline contextCodegenRel unitTransformDefs ctxLookupAgreeHelpers
  venomInst venomState venomExecProofs venomWf finite_map pred_set list words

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

Theorem inl_first_cut_unwritten_next:
  inl_boundary_unwritten fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  ~is_terminator i.inst_opcode ==>
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_boundary_unwritten fn lbl (SUC k) (discarded DIFF set i.inst_outputs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qpat_x_assum `!v. v IN discarded ==> _` (qspec_then `v` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qpat_x_assum `inl_restore_redefined_before_use _ _ _ _`
        (mp_tac o REWRITE_RULE [inl_restore_redefined_before_use_def]) >>
      disch_then (qspecl_then [`v`,`lbl`,`k`,`bb`,`i`] mp_tac) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `!v. v IN discarded ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `inl_restore_unwritten_edge fn v (lbl,k) (lbl,SUC k)` by
    (simp[inl_restore_unwritten_edge_def] >> qexistsl_tac [`bb`,`i`] >> simp[]) >>
  qexistsl_tac [`closing`,`r`,`roots`] >> simp[] >>
  metis_tac[RTC_RULES_RIGHT1]
QED

Theorem inl_first_cut_projected_operands:
  inl_frame_projection discarded f s G H tv /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  !op. MEM op i.inst_operands ==>
    eval_operand op f.if_state = eval_operand op s /\
    op_prov f.if_prov op = op_prov G op /\
    op_prov f.if_occ op = op_prov H op /\
    op_taint (entry_taint with t_var := f.if_tvar) op =
      op_taint (entry_taint with t_var := tv) op
Proof
  strip_tac >> Cases >> fs[inl_frame_projection_def, eval_operand_def,
    op_prov_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> rename1 `MEM (Var v) i.inst_operands` >>
  `v NOTIN discarded` by metis_tac[] >>
  simp[inl_decode_mask_tvar_unmasked]
QED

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

Theorem inl_first_cut_record_return_tail:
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
      inst_operands := [rv]; inst_outputs := [EL n outs]|>) ops)` by
    simp[EVERY_EL, EL_MAPi] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (mp_tac o Q.AP_TERM `EVERY (\fields. MEM (FST fields) [ASSIGN; JMP])`)) >>
  fs[EVERY_MAP, inline_inst_fields_def, rewrite_inline_inst_def, is_param_opcode_def,
     LET_THM, EVERY_APPEND] >> simp[EVERY_MEM]
QED

Theorem inl_first_cut_record_flat_return:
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

Theorem inl_first_cut_record_flat_call:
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

Theorem inl_first_cut_record_value:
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

Triviality inl_boundary_complete_vars:
  inl_live_frame_projection omitted f s G H tv /\
  inl_available f.if_var s t /\ inl_vars_agree sites dyn f t ==>
  inl_vars_agree sites dyn
    (f with <|if_state := s; if_tvar := inl_decode_mask_tvar omitted s tv|>) t
Proof
  strip_tac >> simp[inl_vars_agree_def] >> rpt strip_tac >>
  Cases_on `v IN omitted`
  >- (`v IN FDOM s.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
      drule_all inl_available_lookup >> strip_tac >>
      qexists_tac `y` >>
      fs[inl_live_frame_projection_def, inl_decode_mask_tvar_def,
         FLOOKUP_DRESTRICT, FLOOKUP_FUNION, FLOOKUP_FUN_FMAP, op_taint_def,
         inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def]) >>
  qpat_x_assum `inl_vars_agree _ _ _ _` (mp_tac o REWRITE_RULE [inl_vars_agree_def]) >>
  disch_then (qspecl_then [`v`,`x`] mp_tac) >>
  fs[inl_live_frame_projection_def, inl_decode_mask_tvar_unmasked,
     lookup_var_def, FLOOKUP_DRESTRICT, op_taint_def]
QED

Triviality inl_boundary_complete_frame:
  inl_live_frame_projection omitted f s G H tv /\
  inl_available f.if_var s t /\ inl_R lo D tn sites dyn ids (f::fs) t ==>
  ?g. inl_frame_projection omitted g s G H tv /\
      g.if_fn = f.if_fn /\ g.if_owner = f.if_owner /\
      g.if_var = f.if_var /\ g.if_alloca_id = f.if_alloca_id /\
      inl_R lo D tn sites dyn ids (g::fs) t
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t` by metis_tac[inl_R_vars_labels] >>
  drule_all inl_boundary_complete_vars >> strip_tac >>
  qexists_tac `f with <|if_state := s; if_tvar := inl_decode_mask_tvar omitted s tv|>` >>
  fs[inl_live_frame_projection_def, inl_frame_projection_def, inl_R_def, LET_THM,
     inl_frontier_def, inl_paid_allocas_cons] >>
  qpat_assum `f.if_state = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  fs[ld_shared_agree_def]
QED

Triviality inl_boundary_saved_advance:
  !suspended child next stk U.
    inl_saved_activations_projected discarded vs C lo D site sites dyn child stk U suspended /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
    next.ia_fn = child.ia_fn /\ next.ia_entry = child.ia_entry ==>
    inl_saved_activations_projected discarded' vs C lo D site sites' dyn' next stk U suspended
Proof
  Induct >> simp[inl_saved_activations_projected_def] >>
  gen_tac >> PairCases_on `h` >> simp[inl_saved_activations_projected_def] >>
  rpt gen_tac >> strip_tac >>
  `inl_target_call C h2 next` by fs[inl_target_call_def] >>
  `sites0 SUBMAP sites' /\ dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  `inl_saved_frame_projected discarded' h0 cf ofr` by
    fs[inl_saved_frame_projected_def] >>
  qexistsl_tac [`cf`,`stk'`,`ofr`,`U'`,`tn`,`sites0`,`dyn0`] >> simp[] >>
  Cases_on `h1` >> fs[]
  >- (first_x_assum (qspecl_then [`h2`,`h2`,`stk'`,`U'`] mp_tac) >> fs[]) >>
  `t = []` by fs[inl_site_frame_position_def] >>
  fs[] >>
  conj_tac >- fs[inl_saved_frame_projected_def] >>
  first_x_assum (qspecl_then [`h2`,`h2`,`stk''`,`U''`] mp_tac) >> fs[]
QED

Theorem inl_first_cut_reassemble_value:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn j s' n owner U B HP H' /\
  inl_frame_projection (discarded' owner) f' s' G' H' tn'.t_var /\
  f'.if_fn = fn /\ f'.if_owner = owner /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\p. inl_available p.if_var p.if_state a'.ia_state) (f'::fs) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp ==>
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G' tn' fn j s' oms' om' hs' h')
    n owner U B HP H' f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn s' a'.ia_state` by
    (qpat_assum `inl_dynamic_geometry _ _ s a.ia_state` mp_tac >>
     qpat_assum `s'.vs_fmp = s.vs_fmp` (fn src =>
       qpat_assum `a'.ia_state.vs_fmp = a.ia_state.vs_fmp`
         (fn dst => PURE_REWRITE_TAC [inl_dynamic_geometry_def, src, dst])) >> simp[]) >>
  simp[inl_site_boundary_projected_def] >>
  `!xs V. inl_saved_activations_projected discarded vs C' lo D site sites dyn a xs V suspended /\
            set V SUBSET set U ==>
            inl_saved_activations_projected discarded' vs C' lo D site sites dyn a' xs V suspended` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.SPECL [`suspended`,`a`,`a'`,`xs`,`V`]
       (Q.INST [`C` |-> `C'`, `sites'` |-> `sites`, `dyn'` |-> `dyn`]
         inl_boundary_saved_advance)) >> simp[SUBMAP_REFL] >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  Cases_on `fs` >- (fs[] >> first_x_assum irule >> simp[]) >>
  Cases_on `t` >> fs[] >>
  conj_tac >- fs[inl_saved_frame_projected_def] >>
  first_x_assum irule >> fs[SUBSET_DEF]
QED

Theorem inl_first_cut_close_restore:
  inl_scoped_fit omitted vs C C' lo D site stk tn fn entry i s G H
    f fs a suspended U sites dyn /\
  inl_available f.if_var s a.ia_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ wf_function fn /\ canonical_param_prefix fn /\
  extend_restore_ok fn.fn_blocks ob k mids cb r /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_R lo D tn0 sites saved (inl_site_clone_ids site) (f0::fs) opn.ia_state /\
  f0.if_fn = fn /\
  inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f,a.ia_state,dyn) /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var restore] /\ i.inst_outputs = [] /\
  a.ia_inst.inst_opcode = SETFMP /\
  a.ia_inst.inst_operands = [Var (f.if_var restore)] /\ a.ia_inst.inst_outputs = [] /\
  (fs = [] ==> a.ia_inst = i) /\
  lookup_var restore f.if_state = SOME b /\
  lookup_var (f.if_var restore) a.ia_state = SOME c /\
  w2n b <= w2n c /\ saved SUBMAP dyn /\
  inl_fit_history vs C C' lo D site opn fs suspended stk U sites saved /\
  opn.ia_fn = a.ia_fn /\ opn.ia_entry = a.ia_entry /\
  opn.ia_state.vs_params = a.ia_state.vs_params /\ opn.ia_state.vs_fmp = c /\
  active_inst fn ni (next_inst (s with vs_fmp := b)) ==>
  step_inst fuel C i s = OK (s with vs_fmp := b) /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK (a.ia_state with vs_fmp := c) /\
  ?g na.
    na.ia_state = next_inst (a.ia_state with vs_fmp := c) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\ inl_at_activation vs C' na /\
    inl_site_frame_position site g fs na /\
    inl_frame_projection (omitted UNION removed) g (next_inst (s with vs_fmp := b))
      G H tn.t_var /\
    g.if_fn = f.if_fn /\ g.if_owner = f.if_owner /\
    g.if_var = f.if_var /\ g.if_alloca_id = f.if_alloca_id /\
    inl_available g.if_var g.if_state na.ia_state /\
    inl_R lo D tn sites saved (inl_site_clone_ids site) (g::fs) na.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_restore_window_closing_live_values >>
  qpat_assum `opn.ia_state.vs_fmp = c` (fn eq =>
    disch_then (strip_assume_tac o REWRITE_RULE [eq])) >>
  mp_tac (Q.INST [`opening` |-> `opn`, `v` |-> `restore`]
    (SPEC_ALL inl_scoped_fit_restore_next)) >>
  impl_tac >- (fs[next_inst_def, active_inst_def] >> qexists_tac `bb` >> simp[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `na` strip_assume_tac))) >>
  qpat_x_assum `removed = pointer_derived_vars _ _` SUBST_ALL_TAC >> simp[] >>
  qpat_x_assum `inl_scoped_fit omitted vs C C' lo D site stk tn fn entry i s G H
    f fs a suspended U sites dyn` (strip_assume_tac o REWRITE_RULE [inl_scoped_fit_def]) >>
  qpat_x_assum `inl_live_frame_projection omitted f _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_live_frame_projection_def]) >>
  qhdtm_x_assum `inl_scoped_fit` (strip_assume_tac o REWRITE_RULE [inl_scoped_fit_def]) >>
  qabbrev_tac `live = (inl_scratch_pop_frame (pointer_derived_vars fn {v}) b f) with
    if_state := next_inst (inl_scratch_pop_frame (pointer_derived_vars fn {v}) b f).if_state` >>
  `inl_available live.if_var (next_inst (s with vs_fmp := b)) na.ia_state` by
    fs[Abbr `live`, inl_scratch_pop_frame_def, inl_available_def, next_inst_def,
       lookup_var_def] >>
  drule_all inl_boundary_complete_frame >> strip_tac >>
  qexistsl_tac [`g`,`na`] >> simp[] >>
  qpat_assum `inl_frame_projection _ g _ _ _ _` (strip_assume_tac o
    REWRITE_RULE [inl_frame_projection_def]) >>
  fs[Abbr `live`, inl_scratch_pop_frame_def] >>
  Cases_on `fs` >>
  gvs[inl_site_frame_position_def, inl_caller_pc_def, inl_clone_pc_def, next_inst_def]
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

Theorem inl_first_cut_projected_entry:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ ptr_discipline lo C vs /\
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

Triviality inl_boundary_stopped_segment:
  !pre q qe. joint_segment C q pre qe /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s) /\
    (!k. k < LENGTH pre ==>
      case EL k (q::MAP SND pre) of JointConfig stk PG G tn fn i s oms om hs h =>
        ~cut_safe_decode_stop G tn fn s) ==>
    case qe of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s
Proof
  Induct >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[joint_segment_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> qexists_tac `edge1` >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `SUC k` mp_tac) >>
      simp[EL]) >>
  irule (BETA_RULE (Q.INST [`Q` |-> `\G tn fn i s. ~cut_safe_decode_stop G tn fn s`]
    joint_transition_frame_reachable_while)) >>
  qexistsl_tac [`edge0`, `q`] >> simp[] >>
  qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[EL] >>
  Cases_on `q` >> fs[]
QED

val _ = Parse.hide "K";

Theorem inl_first_cut_source_access:
  joint_initial vs C start /\
  joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==>
    case EL k (start::MAP SND pre) of JointConfig ks KP K kt kfn ki st kos ko khs kh =>
      ~cut_safe_decode_stop K kt kfn st) /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
  inliner_uncut_rfp_checked lo C vs /\ ~cut_safe_decode_stop G tn fn s ==>
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s)
Proof
  strip_tac >>
  `case start of JointConfig stk PG G tn fn i s oms om hs h =>
    frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s` by
    (qpat_x_assum `joint_initial _ _ _` mp_tac >>
     simp[Once joint_initial_cases] >> rpt strip_tac >>
     gvs[] >> irule frame_reachable_while_entry >> metis_tac[]) >>
  drule_all inl_boundary_stopped_segment >> simp[] >>
  strip_tac >>
  fs[ptr_state_ok_def, inliner_uncut_rfp_checked_def] >> metis_tac[]
QED

Theorem inl_first_cut_source_record_edge:
  joint_transition C src ev dst /\
  lower_budget_path F (D,lo,explicit,C) root h marks (inl_source_point src) ==>
  ?event marks'.
    lower_budget_path F (D,lo,explicit,C) root (h ++ [event]) marks' (inl_source_point dst)
Proof
  PURE_ONCE_REWRITE_TAC [joint_transition_cases] >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC))
    assume_tac) >> gvs[] >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root h marks p`
  >- (rename1 `step_inst fuel C i s = OK post` >>
      rename1 `active_inst fn j (post with vs_inst_idx := SUC s.vs_inst_idx)` >>
      irule_at (Pos last) lower_budget_path_next >>
      qexistsl_tac [`post`,`p`,`marks`,`j`,`i`,`fuel`] >> simp[Abbr`p`])
  >- (rename1 `step_inst fuel C i s = OK post` >>
      rename1 `enters_block fn post entered` >>
      rename1 `active_inst fn j entered` >>
      irule_at (Pos last) lower_budget_path_block >>
      qexistsl_tac [`post`,`p`,`marks`,`j`,`i`,`fuel`,`entered`] >>
      simp[Abbr`p`])
  >- (rename1 `setup_callee callee args s = SOME cs` >>
      rename1 `active_inst callee j s1` >>
      irule_at (Pos last) lower_budget_path_call >> simp[] >>
      qexistsl_tac [`p`,`marks`,`j`,`cs`,`args`] >> simp[Abbr`p`]) >>
  rename1 `step_inst fuel C rinst s = IntRet ret s_end` >>
  rename1 `bind_outputs _ ret.iret_values _ = SOME s'` >>
  rename1 `active_inst f.cf_fn j (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` >>
  irule_at (Pos last) lower_budget_path_ret >> simp[] >>
  qexistsl_tac [`s_end`,`s'`,`ret`,`p`,`marks`,`j`,`rinst`,`fuel`,`f`] >>
  simp[Abbr`p`]
QED

Triviality inl_boundary_occurrence_edge:
  joint_transition C q ev next /\
  (case q of JointConfig stk PG G tn fn i s oms om hs h =>
    ?n owner U B HP H. occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H) ==>
  case next of JointConfig stk PG G tn fn i s oms om hs h =>
    ?n owner U B HP H. occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H
Proof
  PURE_ONCE_REWRITE_TAC [joint_transition_cases] >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC))
    assume_tac) >> gvs[]
  >- (irule_at (Pos last) occ_frame_reachable_next >> simp[] >>
      goal_assum drule >> simp[] >> qexists_tac `fuel` >> simp[])
  >- (irule_at (Pos last) occ_frame_reachable_block >>
      goal_assum drule >> simp[] >> metis_tac[])
  >- (irule_at (Pos last) occ_frame_reachable_call >>
      goal_assum drule >> simp[] >> metis_tac[]) >>
  `LENGTH U = LENGTH (f::stk)` by metis_tac[occ_frame_reachable_stack_length] >>
  Cases_on `U` >> fs[] >>
  irule_at (Pos last) occ_frame_reachable_ret >> simp[] >> goal_assum drule >> simp[] >>
  qexistsl_tac [`s_end`,`ret`,`fuel`] >> simp[]
QED

Theorem inl_first_cut_source_segment:
  !pre start stop src marks.
    joint_segment C start pre stop /\
    lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point start) /\
    (case start of JointConfig stk PG G tn fn i s oms om hs h =>
      ?n owner U B HP H. occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H) /\
    vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs ==>
    ?suffix marks'.
      LENGTH suffix = LENGTH pre /\
      lower_budget_path F (D,lo,explicit,C) root (src ++ suffix) marks' (inl_source_point stop) /\
      case stop of JointConfig stk PG G tn fn i s oms om hs h =>
        ?n owner U B HP H.
          occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
          occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s
Proof
  Induct
  >- (simp[joint_segment_def] >> rpt gen_tac >> Cases_on `start` >> simp[] >>
      strip_tac >> qexists_tac `marks` >> simp[] >>
      drule occ_frame_reachable_annotation >> simp[] >> metis_tac[]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[joint_segment_def] >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_source_record_edge >> strip_tac >>
  rename1 `lower_budget_path F _ root (src ++ [e]) em (inl_source_point edge1)` >>
  drule_all inl_boundary_occurrence_edge >> strip_tac >>
  first_x_assum (qspecl_then [`edge1`,`stop`,`src ++ [e]`,`em`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`suffix`,`done`] strip_assume_tac) >>
  qexistsl_tac [`e::suffix`,`done`] >> simp[] >>
  qpat_x_assum `lower_budget_path F _ root ((src ++ [_]) ++ suffix) done _`
    (ACCEPT_TAC o REWRITE_RULE [APPEND] o ONCE_REWRITE_RULE [GSYM APPEND_ASSOC])
QED
