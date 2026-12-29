(*
 * Scratch statements: the SimplifyCFG run legs at rows 0, 6, 12 and 22, the
 * visit pair at 6, 12 and 22, and the bridges between visits and frames.
 * Every Theorem here is a statement only, its proof is `cheat`.
 *)
Theory o2ScfgVisitLegsScratch
Ancestors
  o2ScfgVisitRunScratch o2DynSepTransport
  frameExecutionHistory o1ContractSimplifyCfgSrcFrame
  o2PtrRunDriver o2PtrRow o1PassContract
  o2PassContract ptrDiscipline o1PassLift venomInst venomState
  contextCodegenRel contextCodegenRelProps venomExecProps venomExecProofs
  venomInstProofs venomWf o2HistoryTraceBridge loadElimFrameVisits
  dftGasFromListTraceDefs o2DynRootsDefs dftGasFromListTraceNames
  o1LowerDloadSourceEntry o1LowerDloadEntryFetch arithmetic
  venomExecSemantics list rich_list finite_map
  decodeStopReach venomInstProps o2UnitShapeDefs unitTransformDefs
  ctxLookupAgreeHelpers
  o2FnRowCheck o2RunGasPrefixScratch[qualified]
  o2ScfgGasEventsScratch[qualified] o2WalkSimplifyCfg[qualified]
  irSupply venomFnInstsProofs o2CfgNormFrameObservations[qualified]
Libs o2RunStageTermsLib

val scfg_root_in = fst (dest_imp o2RunStageTermsLib.scfg_run_stage_term);

val scfg_in = mk_conj (``MEM j [0; 6; 12; 22:num]``, scfg_root_in);

fun visits fuel X f s = ``frame_visits [] (trace_function ^fuel ^X ^f ^s)``;

(* ===== F3: source visits are frames ===== *)

Overload history_block_reach[local] =
  ``\vs C stk PG G tn fn s hs prefix.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      frame_history vs C stk PG G tn fn inst s1 hs (prefix ++ [(inst,s1)])``

(* tn2 is the taint record at a returning instruction of the callee whose
   caller waits at INVOKE i, in a state that agrees with s. *)
Definition scfg_ret_taint_def:
  scfg_ret_taint vs X i s PG G tn tn2 <=>
    ?s0 stk caller hs h fr PGc Gc callee rinst sr hr n ret s_end.
      scfg_data_agree s0 s /\
      frame_history vs X stk PG G tn caller i s0 hs h /\
      frame_history vs X (fr::stk) PGc Gc tn2 callee rinst sr (h::hs) hr /\
      fr.cf_fn = caller /\ fr.cf_inst = i /\ fr.cf_state = s0 /\
      fr.cf_params = PG /\ fr.cf_prov = G /\ fr.cf_tvar = tn.t_var /\
      step_inst n X rinst sr = IntRet ret s_end
End

(* The successful run induction retains each suspended history and appends
   the caller's next point after a completed invocation.  A step's ghosts are
   named: at an INVOKE the taints are the callee's at its return. *)
Theorem history_walk_mutual[local]:
  (!fuel C inst s vs stk PG G tn fn hs h s'.
     frame_history vs C stk PG G tn fn inst s hs h /\
     active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
     step_inst fuel C inst s = OK s' ==>
     ?G' tn'.
       (if inst.inst_opcode = INVOKE then
          G' = DRESTRICT G (COMPL (set inst.inst_outputs)) /\
          ?tn2. scfg_ret_taint vs C inst s PG G tn tn2 /\
                tn' = tn2 with t_var :=
                        DRESTRICT tn.t_var (COMPL (set inst.inst_outputs))
        else G' = step_prov PG G inst s' /\ tn' = step_taint inst s s' tn) /\
       !inst'.
       active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
       frame_history vs C stk PG G' tn' fn inst'
         (s' with vs_inst_idx := SUC s.vs_inst_idx) hs
         (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)])) /\
  (!fuel C bb s vs stk PG G tn fn hs h r.
     frame_history vs C stk PG G tn fn
       (EL s.vs_inst_idx bb.bb_instructions) s hs h /\
     MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\ exec_block fuel C bb s = r ==>
     (!s'. r = OK s' ==> ?G' tn' prefix.
       history_block_reach vs C stk PG G' tn' fn s' hs prefix) /\
     (!v se. r = IntRet v se ==>
       ?G' tn' rinst sr hr fuel'.
         frame_history vs C stk PG G' tn' fn rinst sr hs hr /\
         active_inst fn rinst sr /\ step_inst fuel' C rinst sr = IntRet v se)) /\
  (!fuel C fn s vs stk PG G tn hs prefix v se.
     history_block_reach vs C stk PG G tn fn s hs prefix /\
     run_blocks fuel C fn s = IntRet v se ==>
     ?G' tn' rinst sr hr fuel'.
       frame_history vs C stk PG G' tn' fn rinst sr hs hr /\
       active_inst fn rinst sr /\ step_inst fuel' C rinst sr = IntRet v se)
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume history_walk_mutual[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
      simp[Once step_inst_def] >> strip_tac >>
      gvs[AllCaseEqs()] >>
      qabbrev_tac `saved = <|cf_fn := fn; cf_inst := inst; cf_state := s;
                            cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
      `history_block_reach vs C (saved::stk) (MAP (op_prov G) arg_ops)
        FEMPTY (tn with t_var := FEMPTY) callee_fn callee_s (h::hs) []` by
        (rpt strip_tac >> fs[Abbr `saved`] >>
         irule (cj 4 frame_history_rules) >> goal_assum (drule_at Any) >>
         simp[] >> metis_tac[]) >>
      first_x_assum drule >> strip_tac >>
      rename1 `step_inst fuel' C rinst sr = IntRet ret callee_final` >>
      qexists_tac `tn' with t_var := DRESTRICT tn.t_var (COMPL (set inst.inst_outputs))` >>
      conj_tac
      >- (qexists_tac `tn'` >> simp[] >> PURE_ONCE_REWRITE_TAC [scfg_ret_taint_def] >>
          qexistsl [`s`, `stk`, `fn`, `hs`, `h`, `saved`,
            `MAP (op_prov G) arg_ops`, `G'`, `callee_fn`,
            `rinst`, `sr`, `hr`, `fuel'`, `ret`, `callee_final`] >>
          simp[Abbr `saved`]) >>
      rpt strip_tac >>
      drule (cj 5 frame_history_rules) >> simp[Abbr `saved`] >>
      disch_then irule >> goal_assum (drule_at Any) >> simp[] >>
      metis_tac[])
  >> simp[] >> rpt strip_tac >> irule (cj 2 frame_history_rules) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Resume history_walk_mutual[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `active_inst fn (EL s.vs_inst_idx bb.bb_instructions) s` by
    (simp[active_inst_def] >> metis_tac[]) >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, get_instruction_def] >>
  Cases_on `step_inst fuel C (EL s.vs_inst_idx bb.bb_instructions) s` >>
  simp[] >> strip_tac >> gvs[]
  >- (Cases_on `is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode`
      >- (gvs[AllCaseEqs()] >> rpt strip_tac >>
          qexistsl [`entry_prov fn v G`, `entry_taint_vars fn v tn`, `h`] >>
          rpt strip_tac >> irule (cj 3 frame_history_rules) >>
          goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
      drule_all step_preserves_control_flow >> strip_tac >>
      Cases_on `SUC s.vs_inst_idx < LENGTH bb.bb_instructions`
      >- (gvs[get_instruction_def] >>
          qpat_x_assum `!vs stk PG G tn fn hs h. _ ==> ?G' tn'. _`
            drule_all >> strip_tac >>
          `active_inst fn (EL (SUC s.vs_inst_idx) bb.bb_instructions)
             (v with vs_inst_idx := SUC s.vs_inst_idx)` by
            (simp[active_inst_def] >> metis_tac[]) >>
          first_x_assum drule >> strip_tac >>
          first_x_assum drule_all >> simp[]) >>
      conj_tac >> simp[Once exec_block_def, get_instruction_def]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Resume history_walk_mutual[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_blocks _ _ _ _ = _` mp_tac >>
  simp[Once run_blocks_def] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    eval_phis_ok_or_error_defs >> simp[] >> strip_tac >>
  gvs[AllCaseEqs()] >>
  rename1 `eval_phis s bb.bb_instructions = OK sphi` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = sphi.vs_current_bb` by
    (drule eval_phis_preserves_current_bb >>
     metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >> gvs[Once exec_block_def, get_instruction_def]) >>
  (`active_inst fn (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
          (sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
        (simp[active_inst_def] >> metis_tac[]) >>
      `frame_history vs C stk PG G tn fn
         (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
         (sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions) hs
         (prefix ++ [(EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions,
                       sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions)])` by
        (first_x_assum irule >> simp[enters_block_def] >> metis_tac[]) >>
      first_x_assum drule_all >> strip_tac >> metis_tac[])
QED

Finalise history_walk_mutual

Theorem trace_no_phi_first_visit[local]:
  wf_function fn /\ first_block_no_phi fn /\
  frame_visits [] (trace_function fuel C fn s) <> [] ==>
  ?lbl i. fn_entry_label fn = SOME lbl /\
    EL 0 (frame_visits [] (trace_function fuel C fn s)) =
      (([],1,i.inst_id),fn,i,s with <|vs_current_bb := lbl; vs_inst_idx := 0|>) /\
    enters_block fn (s with <|vs_current_bb := lbl; vs_inst_idx := 0|>)
      (s with <|vs_current_bb := lbl; vs_inst_idx := 0|>) /\
    active_inst fn i (s with <|vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  strip_tac >>
  Cases_on `fn.fn_blocks`
  >- gvs[trace_function_def, fn_entry_label_def, entry_block_def, frame_visits_def] >>
  rename1 `fn.fn_blocks = bb::rest` >>
  `fn_entry_label fn = SOME bb.bb_label` by
    gvs[fn_entry_label_def, entry_block_def] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    gvs[lookup_block_def, FIND_thm] >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    gvs[first_block_no_phi_def] >>
  `bb.bb_instructions <> []` by
    gvs[wf_function_def, bb_well_formed_def] >>
  qabbrev_tac `entry = s with <|vs_current_bb := bb.bb_label; vs_inst_idx := 0|>` >>
  `lookup_block entry.vs_current_bb fn.fn_blocks = SOME bb /\
   get_instruction bb entry.vs_inst_idx = SOME (HD bb.bb_instructions)` by
    (simp[Abbr `entry`, get_instruction_def] >> Cases_on `bb.bb_instructions` >> gvs[]) >>
  `eval_phis entry bb.bb_instructions = OK entry /\
   phi_prefix_length bb.bb_instructions = 0` by
    simp[eval_phis_no_phis, no_phis_phi_prefix_length_zero] >>
  `entry with vs_inst_idx := 0 = entry` by simp[Abbr `entry`] >>
  `trace_function fuel C fn s = trace_blocks [] 0 fuel C fn entry` by
    simp[trace_function_def, Abbr `entry`] >>
  Cases_on `fuel` >- gvs[frame_visits_def] >>
  rename1 `trace_function (SUC n) C fn s = _` >>
  qexistsl [`bb.bb_label`, `HD bb.bb_instructions`] >>
  simp[] >>
  `entry = s with <|vs_current_bb := bb.bb_label; vs_inst_idx := 0|>` by
    simp[Abbr `entry`] >>
  qpat_x_assum `entry = _` (SUBST1_TAC o SYM) >>
  conj_tac
  >- (mp_tac (Q.INST [`p` |-> `[]`, `d` |-> `0`, `fuel` |-> `n`,
         `ctx` |-> `C`, `fn` |-> `fn`, `s` |-> `entry`,
         `sp` |-> `entry`, `bb` |-> `bb`] trace_blocks_enter) >>
      simp[] >> disch_then (ONCE_REWRITE_TAC o single) >>
      mp_tac (Q.INST [`p` |-> `[]`, `d` |-> `1`, `fuel` |-> `n`,
         `ctx` |-> `C`, `fn` |-> `fn`, `bb` |-> `bb`, `s` |-> `entry`,
         `inst` |-> `HD bb.bb_instructions`] trace_block_visit) >>
      simp[] >> disch_then (ONCE_REWRITE_TAC o single) >>
      simp[frame_visits_def, FILTER_APPEND_DISTRIB]) >>
  conj_tac >- (simp[enters_block_def] >> metis_tac[]) >>
  metis_tac[lookup_instruction_active]
QED

Theorem visit_frame_at_index[local]:
  visit_frame vs C stk PG G tn fn i s k L ==>
  ?e. EL k L = (e,fn,i,s)
Proof
  simp[visit_frame_def] >> strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  `LENGTH h = SUC k` by metis_tac[LIST_REL_LENGTH, LENGTH_TAKE, arithmeticTheory.LESS_EQ] >>
  `EL k h = (i,s)` by
    (drule LAST_EL >> simp[]) >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[LIST_REL_EL_EQN, LENGTH_TAKE, EL_TAKE] >> strip_tac >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[EL_TAKE] >>
  qabbrev_tac `v = EL k L` >> PairCases_on `v` >> simp[]
QED

Theorem visit_frame_next[local]:
  frame_history vs C stk PG G tn fn i s hs h /\
  LIST_REL (\(i,u) (e,g,j,t). g = fn /\ j = i /\ t = u) h (TAKE (SUC k) L) /\
  own_visit_ghosts (scfg_ret_taint vs C) PG G0 tn0 L k G tn /\
  SUC k < LENGTH L /\ EL (SUC k) L = (e,fn,i',s') /\
  active_inst fn i s /\ active_inst fn i' s' /\
  step_inst n C i s = OK t /\
  ((~is_terminator i.inst_opcode /\ s' = t with vs_inst_idx := SUC s.vs_inst_idx) \/
   (is_terminator i.inst_opcode /\ ~t.vs_halted /\ enters_block fn t s')) ==>
  ?G' tn' h'.
    frame_history vs C stk PG G' tn' fn i' s' hs h' /\
    LIST_REL (\(i,u) (e,g,j,t). g = fn /\ j = i /\ t = u) h' (TAKE (SUC (SUC k)) L) /\
    own_visit_ghosts (scfg_ret_taint vs C) PG G0 tn0 L (SUC k) G' tn'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `visit_frame vs C stk PG G tn fn i s k L` by
    (`k < LENGTH L` by decide_tac >> simp[visit_frame_def] >> metis_tac[]) >>
  drule_then strip_assume_tac visit_frame_at_index >>
  `TAKE (SUC (SUC k)) L = TAKE (SUC k) L ++ [(e,fn,i',s')]` by
    simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >>
  `LIST_REL (\(i,u) (e,g,j,t). g = fn /\ j = i /\ t = u)
     (h ++ [(i',s')]) (TAKE (SUC (SUC k)) L)` by
    (asm_rewrite_tac[] >> irule LIST_REL_APPEND_suff >> simp[]) >>
  `!G' tn'. frame_history vs C stk PG G' tn' fn i' s' hs (h ++ [(i',s')]) /\
     own_visit_ghosts (scfg_ret_taint vs C) PG G0 tn0 L (SUC k) G' tn' ==>
     ?G' tn' h'. frame_history vs C stk PG G' tn' fn i' s' hs h' /\
        LIST_REL (\(i,u) (e,g,j,t). g = fn /\ j = i /\ t = u)
          h' (TAKE (SUC (SUC k)) L) /\
        own_visit_ghosts (scfg_ret_taint vs C) PG G0 tn0 L (SUC k) G' tn'` by metis_tac[] >>
  qpat_x_assum `(_ /\ s' = _) \/ (_ /\ _ /\ enters_block fn t s')` strip_assume_tac
  >- (drule_all_then (qx_choose_then `G1` (qx_choose_then `tn1` strip_assume_tac))
        (cj 1 history_walk_mutual) >>
      qpat_assum `!G' tn'. frame_history _ _ _ _ G' tn' _ _ _ _ _ /\ _ ==> _`
        (qspecl_then [`G1`, `tn1`] mp_tac) >>
      impl_tac >-
        (conj_tac >- metis_tac[] >>
         Cases_on `i.inst_opcode = INVOKE` >> fs[]
         >- (irule (cj 4 own_visit_ghosts_rules) >> metis_tac[]) >>
         `step_inst_base i s = OK t` by fs[step_inst_non_invoke] >>
         irule (cj 2 own_visit_ghosts_rules) >> metis_tac[]) >>
      disch_then ACCEPT_TAC) >>
  qpat_assum `!G' tn'. frame_history _ _ _ _ G' tn' _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`entry_prov fn t G`, `entry_taint_vars fn t tn`] mp_tac) >>
  impl_tac >-
    (conj_tac
     >- (irule (cj 3 frame_history_rules) >> goal_assum (drule_at Any) >>
         simp[] >> metis_tac[]) >>
     `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
     `step_inst_base i s = OK t` by fs[step_inst_non_invoke] >>
     irule (cj 3 own_visit_ghosts_rules) >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

(* Along one activation: once its first visit is a frame under stk, every
   later one is, over the same suspended histories.  Its ghosts are the chain
   of the visits, with each callee's taints at its return. *)
Theorem visit_frame_along:
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_history vs C stk PG G0 tn0 fn i0 u0 hs [(i0,u0)] /\
  (?e. EL 0 ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``) =
       (e,fn,i0,u0)) /\
  k < LENGTH ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``) ==>
  ?G tn i s h.
    frame_history vs C stk PG G tn fn i s hs h /\
    LIST_REL (\(i,u) (e,g,j,t). g = fn /\ j = i /\ t = u) h
      (TAKE (SUC k) ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``)) /\
    own_visit_ghosts (scfg_ret_taint vs C) PG G0 tn0
      ^(visits ``fuel:num`` ``C:venom_context`` ``fn:ir_function`` ``s0:venom_state``) k G tn
Proof
  qabbrev_tac `L = frame_visits [] (trace_function fuel C fn s0)` >>
  strip_tac >>
  `L <> []` by (strip_tac >> fs[]) >>
  `MEM fn C.ctx_functions` by
    metis_tac[frame_history_erasure, ptrSafeRunTheory.frame_reachable_functions_member] >>
  `wf_function fn /\ first_block_no_phi fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule frame_history_trace_prefix >> simp[] >> strip_tac >>
  rename1 `fn_entry_state fn entry` >>
  rename1 `frame_visits [] (trace_function m C fn entry) = pre ++ suf` >>
  `?tag. pre = [(tag,fn,i0,u0)]` by
    (Cases_on `pre` >> fs[] >> rename1 `frame_visits [] (trace_function m C fn entry) = v::suf` >>
     PairCases_on `v` >> fs[]) >>
  `?tag. EL 0 (frame_visits [] (trace_function m C fn entry)) = (tag,fn,i0,u0)` by
    gvs[] >>
  `frame_visits [] (trace_function m C fn entry) <> []` by fs[] >>
  `u0 = entry` by
    (mp_tac (Q.INST [`fuel` |-> `m`, `s` |-> `entry`] trace_no_phi_first_visit) >>
     simp[] >> strip_tac >>
     gvs[fn_entry_state_def, venom_state_component_equality]) >>
  `L = frame_visits [] (trace_function fuel C fn u0)` by
    (qpat_x_assum `Abbrev (L = _)` mp_tac >> simp[markerTheory.Abbrev_def] >> strip_tac >>
     `?lbl i. fn_entry_label fn = SOME lbl /\
       EL 0 L = (([],1,i.inst_id),fn,i,s0 with <|vs_current_bb := lbl; vs_inst_idx := 0|>)` by
       metis_tac[trace_no_phi_first_visit] >>
     `u0 = s0 with <|vs_current_bb := lbl; vs_inst_idx := 0|>` by gvs[] >>
     `entry = s0 with <|vs_current_bb := lbl; vs_inst_idx := 0|>` by gvs[] >>
     asm_rewrite_tac[] >> simp[trace_function_def, venom_state_component_equality]) >>
  `fn_entry_state fn u0` by simp[] >>
  drule_all le_frame_visits_execution >> strip_tac >>
  qpat_x_assum `L = frame_visits [] (trace_function fuel C fn u0)` kall_tac >>
  qpat_x_assum `k < LENGTH L` mp_tac >>
  Induct_on `k`
  >- (strip_tac >> qexistsl [`G0`, `tn0`, `i0`, `u0`, `[(i0,u0)]`] >>
      simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >> irule (cj 1 own_visit_ghosts_rules) >> simp[]) >>
  strip_tac >>
  `k < LENGTH L` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  qpat_assum `!j. j < LENGTH L ==> _`
    (strip_assume_tac o UNDISCH o Q.SPEC `k`) >>
  rename1 `EL k L = (current_tag,fn,inst,u)` >>
  `active_inst fn inst u` by
    (irule lookup_instruction_active >> simp[get_instruction_def] >> metis_tac[]) >>
  qpat_x_assum `SUC k < LENGTH L ==> _` (strip_assume_tac o UNDISCH) >>
  qpat_assum `!j. j < LENGTH L ==> _`
    (strip_assume_tac o UNDISCH o Q.SPEC `SUC k`) >>
  rename1 `EL (SUC k) L = (next_tag,fn,j,v)` >>
  `active_inst fn j v` by
    (irule lookup_instruction_active >> simp[get_instruction_def] >> metis_tac[]) >>
  `visit_frame vs C stk PG G tn fn i s k L` by
    (simp[visit_frame_def] >> metis_tac[]) >>
  drule_then strip_assume_tac visit_frame_at_index >> fs[] >>
  metis_tac[visit_frame_next]
QED

(* Into a callee: the first visit of the callee is a frame whose stack is the
   caller's visit pushed on the caller's stack. *)
Theorem visit_frame_call:
  o1_ctx_shape_at ShapeO2 C /\
  visit_frame vs C stk PG G tn caller call s k L /\
  call.inst_opcode = INVOKE /\ decode_invoke call = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  ^(visits ``fuel:num`` ``C:venom_context`` ``callee:ir_function`` ``cs:venom_state``) <> [] ==>
  ?i u. visit_frame vs C
    (<|cf_fn := caller; cf_inst := call; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee i u 0
    ^(visits ``fuel:num`` ``C:venom_context`` ``callee:ir_function`` ``cs:venom_state``)
Proof
  strip_tac >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function callee /\ first_block_no_phi callee` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `fn_entry_state callee cs` by metis_tac[setup_callee_fn_entry_state] >>
  drule_all trace_no_phi_first_visit >> strip_tac >>
  `cs with <|vs_current_bb := lbl; vs_inst_idx := 0|> = cs` by
    gvs[fn_entry_state_def, venom_state_component_equality] >>
  qpat_x_assum `visit_frame _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [visit_frame_def]) >>
  `active_inst caller call s` by
    metis_tac[frame_history_erasure, scfg_frame_reachable_active] >>
  qexistsl [`i`, `cs`] >> simp[visit_frame_def] >>
  conj_tac >- (Cases_on `frame_visits [] (trace_function fuel C callee cs)` >> fs[]) >>
  qexistsl [`h::hs`, `[(i,cs)]`] >>
  conj_tac
  >- (irule (cj 4 frame_history_rules) >> gvs[]) >>
  Cases_on `frame_visits [] (trace_function fuel C callee cs)` >> gvs[]
QED

(* One transition of frame_history with the recursive premise removed.
   Each counter records the number of exposed instruction points in a frame.
   From the outermost frame, a call extends the counter list and a return
   increments the saved caller counter, so both advance lexicographically. *)
Overload scfg_history_edge[local] =
  ``\C x y.
    ?stk PG G tn fn i s k ks.
      x = (stk,PG,G,tn,fn,i,s,k::ks) /\
      ((?j t n.
          ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
          step_inst n C i s = OK t /\
          active_inst fn j (t with vs_inst_idx := SUC s.vs_inst_idx) /\
          y = (stk,PG,step_prov PG G i t,step_taint i s t tn,fn,j,
               (t with vs_inst_idx := SUC s.vs_inst_idx),SUC k::ks)) \/
       (?j t u n.
          is_terminator i.inst_opcode /\ step_inst n C i s = OK t /\
          ~t.vs_halted /\ enters_block fn t u /\ active_inst fn j u /\
          y = (stk,PG,entry_prov fn t G,entry_taint_vars fn t tn,fn,j,u,SUC k::ks)) \/
       (?name ops callee args cs u j.
          i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
          lookup_function name C.ctx_functions = SOME callee /\
          eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
          enters_block callee cs u /\ active_inst callee j u /\
          y = (<|cf_fn := fn; cf_inst := i; cf_state := s;
                cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk,
               MAP (op_prov G) ops,FEMPTY,(tn with t_var := FEMPTY),callee,j,u,
               1::k::ks)) \/
       (?fr tail prev saved j ret se t n.
          stk = fr::tail /\ ks = prev::saved /\ step_inst n C i s = IntRet ret se /\
          bind_outputs fr.cf_inst.inst_outputs ret.iret_values
            (adopt_return_fmp ret (merge_callee_state fr.cf_state se)) = SOME t /\
          active_inst fr.cf_fn j (t with vs_inst_idx := SUC fr.cf_state.vs_inst_idx) /\
          y = (tail,fr.cf_params,DRESTRICT fr.cf_prov (COMPL (set fr.cf_inst.inst_outputs)),
               (tn with t_var := DRESTRICT fr.cf_tvar (COMPL (set fr.cf_inst.inst_outputs))),
               fr.cf_fn,j,(t with vs_inst_idx := SUC fr.cf_state.vs_inst_idx),SUC prev::saved))) /\
      (case y of (_,_,_,_,f,_,_,_) => MEM f C.ctx_functions)``;

Theorem scfg_history_active_unique[local]:
  EVERY wf_function C.ctx_functions /\ MEM fn C.ctx_functions /\
  active_inst fn i s /\ active_inst fn j s ==>
  i = j
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[wf_function_def] >>
  fs[active_inst_def] >>
  `bb = bb'` by metis_tac[same_label_same_block] >> gvs[]
QED

Theorem scfg_history_edge_unique[local]:
  EVERY wf_function C.ctx_functions /\
  scfg_history_edge C x y /\ scfg_history_edge C x z ==>
  y = z
Proof
  rpt strip_tac >> gvs[] >>
  imp_res_tac venomExecProofsTheory.is_terminator_not_invoke >>
  imp_res_tac ptrSafeRunTheory.step_inst_intret_not_invoke >> gvs[] >>
  `!m n r q. step_inst m C i s = r /\ step_inst n C i s = q /\
      terminates r /\ terminates q ==> r = q` by
    metis_tac[frameContinuationReplayTheory.step_inst_terminates_unique] >>
  qpat_x_assum `!m n r q. step_inst m C i s = r /\ _ ==> r = q` (fn agree =>
    ASSUM_LIST (fn facts =>
      let
        fun step fact =
          case total dest_eq (concl fact) of
            SOME (lhs, rhs) =>
              (case strip_comb lhs of
                 (head, fuel :: _) =>
                   if same_const head ``step_inst`` then SOME (fuel, rhs, fact) else NONE
               | _ => NONE)
          | NONE => NONE
      in
        case List.mapPartial step facts of
          [(m,r,left),(n,q,right)] =>
            assume_tac (SIMP_RULE (srw_ss()) [left,right,terminates_not_error]
              (SPECL [m,n,r,q] agree))
        | [] => ALL_TAC
        | _ => NO_TAC
      end)) >>
  gvs[enters_block_def] >>
  metis_tac[scfg_history_active_unique]
QED

Overload scfg_history_position[local] =
  ``\(_,_,_,_,_,_,_,ks:num list). REVERSE ks``;

Theorem scfg_history_position_prefix[local]:
  !pre xs ys:num list. LLEX $< xs ys ==> LLEX $< (pre ++ xs) (pre ++ ys)
Proof
  Induct >> simp[]
QED

Theorem scfg_history_edge_progress[local]:
  scfg_history_edge C x y ==>
  LLEX $< (scfg_history_position x) (scfg_history_position y)
Proof
  simp[] >> rpt strip_tac >> gvs[] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  irule scfg_history_position_prefix >> simp[]
QED

Theorem scfg_deterministic_paths_compare[local]:
  !R:'a -> 'a -> bool.
    (!x y z. R x y /\ R x z ==> y = z) ==>
    !x y. RTC R x y ==> !z. RTC R x z ==> RTC R y z \/ RTC R z y
Proof
  gen_tac >> strip_tac >> ho_match_mp_tac relationTheory.RTC_STRONG_INDUCT >>
  conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  disch_then (strip_assume_tac o PURE_ONCE_REWRITE_RULE [relationTheory.RTC_CASES1]) >>
  metis_tac[relationTheory.RTC_RULES]
QED

Theorem scfg_history_path_compare[local]:
  EVERY wf_function C.ctx_functions ==>
  !x y. RTC (scfg_history_edge C) x y ==>
    !z. RTC (scfg_history_edge C) x z ==>
      RTC (scfg_history_edge C) y z \/ RTC (scfg_history_edge C) z y
Proof
  strip_tac >>
  mp_tac (Q.ISPEC `scfg_history_edge C` scfg_deterministic_paths_compare) >>
  impl_tac >-
    (map_every Q.X_GEN_TAC [`x`, `y`, `z`] >>
     CONV_TAC (DEPTH_CONV BETA_CONV) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     MATCH_MP_TAC (Q.INST [`C` |-> `C`, `x` |-> `x`] scfg_history_edge_unique) >>
     PURE_ASM_REWRITE_TAC [] >> simp[]) >>
  simp[]
QED

Theorem scfg_history_path_progress[local]:
  !x y. RTC (scfg_history_edge C) x y ==>
    x = y \/ LLEX $< (scfg_history_position x) (scfg_history_position y)
Proof
  ho_match_mp_tac relationTheory.RTC_INDUCT >> conj_tac >- simp[] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2
    (assume_tac o MATCH_MP scfg_history_edge_progress) strip_assume_tac) >>
  metis_tac[LLEX_transitive, arithmeticTheory.LESS_TRANS, relationTheory.transitive_def]
QED

Theorem scfg_history_position_irrefl[local]:
  irreflexive (LLEX ($< : num -> num -> bool))
Proof
  rw[relationTheory.irreflexive_def] >> Induct_on `x` >> simp[]
QED

Theorem scfg_history_path_position_unique[local]:
  EVERY wf_function C.ctx_functions /\
  RTC (scfg_history_edge C) x y /\ RTC (scfg_history_edge C) x z /\
  scfg_history_position y = scfg_history_position z ==>
  y = z
Proof
  strip_tac >>
  qpat_assum `EVERY wf_function C.ctx_functions`
    (mp_tac o Q.SPECL [`x`, `y`] o MATCH_MP scfg_history_path_compare) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `z` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac
  >- (qpat_x_assum `RTC _ y z` (mp_tac o MATCH_MP scfg_history_path_progress) >>
      simp[REWRITE_RULE [relationTheory.irreflexive_def] scfg_history_position_irrefl]) >>
  qpat_x_assum `RTC _ z y` (mp_tac o MATCH_MP scfg_history_path_progress) >>
  simp[REWRITE_RULE [relationTheory.irreflexive_def] scfg_history_position_irrefl]
QED

Overload scfg_history_callee_start[local] =
  ``\C i s G tn x.
    ?name ops callee args cs u j.
      i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
      lookup_function name C.ctx_functions = SOME callee /\
      eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
      enters_block callee cs u /\ active_inst callee j u /\
      x = ([]:call_frame list,MAP (op_prov G) ops,FEMPTY,
           (tn with t_var := FEMPTY),callee,j,u,[1:num])``;

Overload scfg_history_seed[local] =
  ``\vs C stk hs x.
    case (stk,hs) of
      ([],[]) =>
        (?name fn lbl i u.
          C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
          fn_entry_label fn = SOME lbl /\
          enters_block fn
            (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) u /\
          active_inst fn i u /\ x = ([],[],FEMPTY,entry_taint,fn,i,u,[1]))
    | (fr::tail,h::logs) =>
        (?tn. frame_history vs C tail fr.cf_params fr.cf_prov tn
                fr.cf_fn fr.cf_inst fr.cf_state logs h /\
              fr.cf_tvar = tn.t_var /\
              scfg_history_callee_start C fr.cf_inst fr.cf_state fr.cf_prov tn x)
    | _ => F``;

(* Cutting at an activation removes the suspended callers below it.
   The path still retains its nested calls and their returns. *)
Theorem scfg_history_cut_path:
  !vs C stk PG G tn fn i s hs h.
    frame_history vs C stk PG G tn fn i s hs h ==>
    !cut. cut <= LENGTH stk ==>
      ?x. scfg_history_seed vs C (DROP cut stk) (DROP cut hs) x /\
          RTC (scfg_history_edge C) x
            (TAKE cut stk,PG,G,tn,fn,i,s,LENGTH h::MAP LENGTH (TAKE cut hs))
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- (simp[] >> metis_tac[relationTheory.RTC_REFL])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume scfg_history_cut_path[next]:
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `x` >> simp[] >>
  irule relationTheory.RTC_TRANS >>
  goal_assum (drule_at (Pat `RTC _ _ _`)) >>
  irule relationTheory.RTC_SINGLE >> simp[] >>
  imp_res_tac frame_history_erasure >>
  imp_res_tac ptrSafeRunTheory.frame_reachable_functions_member >>
  metis_tac[]
QED

Resume scfg_history_cut_path[block]:
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `x` >> simp[] >>
  irule relationTheory.RTC_TRANS >>
  goal_assum (drule_at (Pat `RTC _ _ _`)) >>
  irule relationTheory.RTC_SINGLE >> simp[] >>
  imp_res_tac frame_history_erasure >>
  imp_res_tac ptrSafeRunTheory.frame_reachable_functions_member >>
  metis_tac[]
QED

Resume scfg_history_cut_path[call]:
  Q.X_GEN_TAC `cut` >> Cases_on `cut` >> simp[] >> rpt strip_tac
  >- (rename1 `setup_callee callee args s = SOME cs` >>
      rename1 `enters_block callee cs entry` >>
      rename1 `active_inst callee first entry` >>
      qexists_tac `([],MAP (op_prov G) ops,FEMPTY,
         (tn with t_var := FEMPTY),callee,first,entry,[1])` >>
      simp[] >> metis_tac[]) >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `x` >> conj_tac
  >- (qpat_assum `scfg_history_seed vs C _ _ x`
        (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >> simp[] >>
  irule relationTheory.RTC_TRANS >>
  goal_assum (drule_at (Pat `RTC _ _ _`)) >>
  irule relationTheory.RTC_SINGLE >> simp[] >>
  metis_tac[lookup_function_MEM]
QED

Resume scfg_history_cut_path[ret]:
  rpt strip_tac >>
  first_x_assum (qspec_then `SUC cut` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `x` >> simp[] >>
  irule relationTheory.RTC_TRANS >>
  goal_assum (drule_at (Pat `RTC _ _ _`)) >>
  irule relationTheory.RTC_SINGLE >> simp[] >>
  imp_res_tac frame_history_erasure >>
  imp_res_tac ptrSafeRunTheory.frame_reachable_functions_member >>
  gvs[] >> metis_tac[]
QED
Finalise scfg_history_cut_path[local]

Theorem scfg_history_root_path[local]:
  frame_history vs C stk PG G tn fn i s hs h ==>
  ?x. scfg_history_seed vs C [] [] x /\
      RTC (scfg_history_edge C) x (stk,PG,G,tn,fn,i,s,LENGTH h::MAP LENGTH hs)
Proof
  strip_tac >>
  `LENGTH stk = LENGTH hs` by metis_tac[frame_history_stack_length] >>
  drule scfg_history_cut_path >>
  disch_then (qspec_then `LENGTH stk` mp_tac) >>
  simp[TAKE_LENGTH_ID, DROP_LENGTH_NIL] >>
  `DROP (LENGTH stk) stk = [] /\ TAKE (LENGTH stk) stk = stk` by simp[] >>
  gvs[TAKE_LENGTH_ID, DROP_LENGTH_NIL]
QED

Theorem scfg_history_exact_taint[local]:
  EVERY wf_function C.ctx_functions /\
  frame_history vs C stk PG G tn fn i s hs h /\
  frame_history vs C stk PG' G' tn' fn' i' s' hs h ==>
  tn = tn' /\ fn = fn' /\ i = i' /\ s = s'
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn i s hs h`
    (strip_assume_tac o MATCH_MP scfg_history_root_path) >>
  qpat_assum `frame_history vs C stk PG' G' tn' fn' i' s' hs h`
    (strip_assume_tac o MATCH_MP scfg_history_root_path) >>
  `x = x'` by
    (qpat_x_assum `scfg_history_seed vs C [] [] x` mp_tac >>
     qpat_x_assum `scfg_history_seed vs C [] [] x'` mp_tac >>
     simp[enters_block_def] >> rpt strip_tac >> gvs[] >>
     metis_tac[scfg_history_active_unique, lookup_function_MEM]) >>
  gvs[] >>
  `(stk,PG,G,tn,fn,i,s,LENGTH h::MAP LENGTH hs) =
    (stk,PG',G',tn',fn',i',s',LENGTH h::MAP LENGTH hs)` by
    (irule scfg_history_path_position_unique >> simp[] >>
     goal_assum (drule_at (Pat `RTC _ _ (stk,PG,G,tn,fn,i,s,_)`)) >>
     ASM_REWRITE_TAC [] >> simp[]) >>
  gvs[]
QED

Theorem scfg_history_callee_start_unique[local]:
  EVERY wf_function C.ctx_functions /\ scfg_data_agree s t /\
  scfg_history_callee_start C i s G tn x /\
  scfg_history_callee_start C i t G tn y ==>
  x = y
Proof
  simp[enters_block_def] >> rpt strip_tac >> gvs[] >>
  imp_res_tac scfg_data_agree_eval_operands >> gvs[] >>
  imp_res_tac scfg_setup_callee_agree >>
  `cs = cs'` by
    (qpat_assum `!g f. fn_entry_label f = fn_entry_label g ==> _`
       (mp_tac o Q.SPEC `args` o SIMP_RULE bool_ss [] o
        Q.SPECL [`callee`,`callee`]) >> PURE_ASM_REWRITE_TAC [] >> simp[]) >>
  gvs[] >>
  metis_tac[scfg_history_active_unique, lookup_function_MEM]
QED

Theorem scfg_history_return_path[local]:
  EVERY wf_function C.ctx_functions /\
  frame_history vs C stk PG G tn fn i s hs h /\
  frame_history vs C (fr::stk) PGc Gc tc fc ri rs (h::hs) rh /\
  fr.cf_prov = G ==>
  ?x. scfg_history_callee_start C i s G tn x /\
      RTC (scfg_history_edge C) x ([],PGc,Gc,tc,fc,ri,rs,[LENGTH rh])
Proof
  strip_tac >>
  qpat_assum `frame_history vs C (fr::stk) _ _ _ _ _ _ _ _`
    (mp_tac o Q.SPEC `0` o MATCH_MP scfg_history_cut_path) >>
  simp[] >> strip_tac >>
  `tn = tn' /\ fr.cf_inst = i /\ fr.cf_state = s` by
    metis_tac[scfg_history_exact_taint] >> gvs[] >>
  metis_tac[]
QED

Theorem scfg_history_return_terminal[local]:
  step_inst n C i s = IntRet ret se /\
  RTC (scfg_history_edge C) ([],PG,G,tn,fn,i,s,[k]) z ==>
  z = ([],PG,G,tn,fn,i,s,[k])
Proof
  simp[Once relationTheory.RTC_CASES1] >> rpt strip_tac >> gvs[] >>
  imp_res_tac ptrSafeRunTheory.step_inst_intret_not_invoke >>
  metis_tac[frameContinuationReplayTheory.step_inst_terminates_unique,
            terminates_not_error, exec_result_distinct]
QED

Theorem scfg_ret_taint_unique:
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  scfg_ret_taint vs C i s PG G tn a /\ scfg_ret_taint vs C i s PG G tn b ==> a = b
Proof
  simp[scfg_ret_taint_def] >> rpt strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  rename1 `frame_history vs C (fa::sa) pga ga a ca ia ua (ha::hsa) hra` >>
  rename1 `frame_history vs C (fb::sb) pgb gb b cb ib ub (hb::hsb) hrb` >>
  rename1 `frame_history vs C sa PG G tn cpa i spa hsa ha` >>
  rename1 `frame_history vs C sb PG G tn cpb i spb hsb hb` >>
  Q.SUBGOAL_THEN
    `?x. scfg_history_callee_start C i spa G tn x /\
          RTC (scfg_history_edge C) x ([],pga,ga,a,ca,ia,ua,[LENGTH hra])`
    (Q.X_CHOOSE_THEN `x` (CONJUNCTS_THEN ASSUME_TAC))
  >- (irule scfg_history_return_path >> conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl [`PG`, `cpa`, `fa`, `ha`, `hsa`, `sa`, `vs`] >> simp[]) >>
  Q.SUBGOAL_THEN
    `?y. scfg_history_callee_start C i spb G tn y /\
          RTC (scfg_history_edge C) y ([],pgb,gb,b,cb,ib,ub,[LENGTH hrb])`
    (Q.X_CHOOSE_THEN `y` (CONJUNCTS_THEN ASSUME_TAC))
  >- (irule scfg_history_return_path >> conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl [`PG`, `cpb`, `fb`, `hb`, `hsb`, `sb`, `vs`] >> simp[]) >>
  `scfg_data_agree spa spb` by metis_tac[scfg_data_agree_sym, scfg_data_agree_trans] >>
  `x = y` by
    (irule scfg_history_callee_start_unique >> qexistsl [`C`,`G`,`i`,`spa`,`spb`,`tn`] >>
     PURE_ASM_REWRITE_TAC [] >> simp[]) >>
  qpat_x_assum `x = y` SUBST_ALL_TAC >>
  qpat_assum `EVERY wf_function C.ctx_functions`
    (mp_tac o Q.SPECL
       [`y`, `([],pga,ga,a,ca,ia,ua,[LENGTH (hra:(instruction # venom_state) list)])`] o
     MATCH_MP scfg_history_path_compare) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then
    `([],pgb,gb,b,cb,ib,ub,[LENGTH (hrb:(instruction # venom_state) list)])` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> imp_res_tac scfg_history_return_terminal
  >- (qpat_x_assum `([],_,_,b,_,_,_,_) = ([],_,_,a,_,_,_,_)` mp_tac >> simp[])
  >> qpat_x_assum `([],_,_,a,_,_,_,_) = ([],_,_,b,_,_,_,_)` mp_tac >> simp[]
QED

(* ===== The target history read back: source frames and ghosts ===== *)

(* One activation of the target history, h' its own part under stk' and hs',
   against the source: both start at one entry state s0 under related saved
   frames with the same parameters and taints, and the target's ghosts are the
   chain over any visit list that h' matches, callee returns read in C. *)
Definition scfg_stage_activation_def:
  scfg_stage_activation vs C C' stk hs stk' hs' PG G' tn' f' h' <=>
    ?f tn0 i0 s0 i0'.
      f' = simplify_cfg_fn f /\
      scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk' /\
      frame_history vs C' stk' PG FEMPTY tn0 f' i0' s0 hs' [(i0',s0)] /\
      HD h' = (i0',s0) /\
      frame_history vs C stk PG FEMPTY tn0 f i0 s0 hs [(i0,s0)] /\
      !L. LENGTH h' <= LENGTH L /\
          LIST_REL (\(i,u) (e,g,j,t). g = f' /\ j = i /\ t = u) h'
            (TAKE (LENGTH h') L) ==>
          own_visit_ghosts (scfg_ret_taint vs C) PG FEMPTY tn0 L
            (PRE (LENGTH h')) G' tn'
End

Triviality scfg_flat_ids_lift:
  !fs. ALL_DISTINCT (FLAT (MAP A fs)) /\
    EVERY (\f. ALL_DISTINCT (B f) /\
      (!x. MEM x (B f) ==> MEM x (A f))) fs ==>
    ALL_DISTINCT (FLAT (MAP B fs))
Proof
  Induct >> simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> spose_not_then strip_assume_tac >>
  qpat_x_assum `EVERY _ fs` (qspec_then `y` assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  fs[] >> metis_tac[]
QED

(* The O2 shape at SimplifyCFG's output, from the stage's own hypotheses. *)
Theorem scfg_stage_ctx_shape:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape_at ShapeO2 C ==>
  o1_ctx_shape_at ShapeO2 C'
Proof
  strip_tac >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `ctx_fn_names C' = ctx_fn_names C` by
    (simp[ctx_fn_names_def, MAP_COMPOSE, combinTheory.o_DEF, MAP_EQ_f] >>
     metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata,
               fn_identity_metadata_eq_def]) >>
  `EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions` by
    fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  `EVERY (o1_fn_shape_at ShapeO2 C) C'.ctx_functions` by
    (simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     irule (REWRITE_RULE [simplifyCfgDefsTheory.simplify_cfg_fn_with_labels_fst]
       o2WalkSimplifyCfgTheory.simplify_cfg_o2_fn_shape) >> fs[EVERY_MEM]) >>
  `!f. fn_ir_inst_ids f = MAP (\i. i.inst_id) (fn_insts f)` by
    (PURE_REWRITE_TAC [fn_ir_inst_ids_def, fn_insts_def, fn_insts_blocks_map_id] >>
     simp_tac bool_ss [GSYM block_ir_inst_ids_def, ETA_AX]) >>
  `!f id. MEM id (fn_ir_inst_ids (simplify_cfg_fn f)) ==>
    MEM id (fn_ir_inst_ids f)` by
    metis_tac[simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_ids,
              simplifyCfgDefsTheory.simplify_cfg_fn_with_labels_fst] >>
  qpat_x_assum `!f. fn_ir_inst_ids f = _` kall_tac >>
  `ctx_inst_ids_distinct C'` by
    (simp[o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids,
          MAP_COMPOSE] >>
     irule scfg_flat_ids_lift >> qexists_tac `fn_ir_inst_ids` >>
     conj_tac
     >- fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components,
           o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids] >>
     fs[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >>
     `MEM (simplify_cfg_fn f) C'.ctx_functions` by
       (simp[MEM_MAP] >> qexists_tac `f` >> simp[]) >>
     `o1_fn_shape_at ShapeO2 C (simplify_cfg_fn f)` by metis_tac[] >>
     metis_tac[fnScheduleContextShapeTheory.o1_fn_shape_at_inst_ids]) >>
  metis_tac[o1ScheduleDecompHelpersTheory.o1_ctx_shape_transport_at]
QED

Triviality scfg_stage_lookup_source:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  lookup_function nm C'.ctx_functions = SOME f' ==>
  ?f. lookup_function nm C.ctx_functions = SOME f /\ f' = simplify_cfg_fn f
Proof
  strip_tac >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
  `!f. (simplify_cfg_fn f).fn_name = f.fn_name` by
    metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata,
              fn_identity_metadata_eq_def] >>
  gvs[lookup_function_map, optionTheory.OPTION_MAP_EQ_SOME]
QED

Triviality scfg_history_entry_point:
  wf_function f /\ first_block_no_phi f /\ fn_entry_state f s ==>
  enters_block f s s /\ (?i. active_inst f i s) /\
  (!u. enters_block f s u ==> u = s)
Proof
  strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  Cases_on `f.fn_blocks` >> fs[] >> rename1 `f.fn_blocks = bb::rest` >>
  gvs[fn_entry_state_def, fn_entry_label_def, entry_block_def,
      first_block_no_phi_def] >>
  `lookup_block s.vs_current_bb (bb::rest) = SOME bb` by
    simp[lookup_block_def, FIND_thm] >>
  `bb.bb_instructions <> []` by fs[wf_function_def, bb_well_formed_def] >>
  fs[enters_block_def, eval_phis_no_phis, no_phis_phi_prefix_length_zero] >>
  `s with vs_inst_idx := 0 = s` by simp[venom_state_component_equality] >>
  simp[] >>
  qexists_tac `HD bb.bb_instructions` >>
  irule lookup_instruction_active >>
  simp[get_instruction_def] >> Cases_on `bb.bb_instructions` >> fs[]
QED

Triviality scfg_stage_visit_map:
  ^scfg_in /\ lookup_function nm C.ctx_functions = SOME f /\
  f' = simplify_cfg_fn f /\ fn_entry_state f s ==>
  !fuel'. ?fuel St m.
    dyn_visit_sim $= St m
      (frame_visits [] (trace_function fuel C f s))
      (frame_visits [] (trace_function fuel' C f' s)) /\
    scfg_own_sim f St m
      (frame_visits [] (trace_function fuel C f s))
      (frame_visits [] (trace_function fuel' C f' s))
Proof
  strip_tac >>
  `MEM f C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o1_fn_shape_at ShapeO2 C f /\ o2_fn_row_djmp_inv j f` by
    fs[o1_ctx_shape_at_def, EVERY_MEM] >>
  `wf_function f /\ first_block_no_phi f` by fs[o1_fn_shape_at_def] >>
  `scfg_djmp_inv F f` by
    (Cases_on `j = 22` >- fs[o2_fn_row_djmp_inv_def] >>
     irule o2ScfgDjumpAbsenceTheory.scfg_djmp_inv_of_no_djmp >>
     `MEM j [0; 6; 12:num]` by fs[] >> metis_tac[]) >>
  `simplify_cfg_fn_ok f /\ fn_phis_cover_preds f /\
   (!bb i. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
           i.inst_opcode = PHI ==> ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands)))` by
    (Cases_on `j = 0`
     >- (`fn_defs_reach_uses f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` by
           fs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
         conj_tac >- metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi] >>
         fs[fn_phis_cover_preds_def, EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >>
         metis_tac[]) >>
     `MEM j [6; 12; 20; 21; 22; 41:num]` by fs[] >>
     `ssa_weak f` by fs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
     metis_tac[o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa,
               venomWeakSsaDefsTheory.ssa_weak_def]) >>
  drule_all concretizeStageLookupTheory.ctx_pass_stage_lookup >> strip_tac >>
  `fn' = f'` by metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_pass_step_function] >>
  rename1 `fn_pass_step rpolicy _ observed supply f out` >>
  mp_tac (Q.INST [`sp` |-> `supply`, `X` |-> `C`, `X'` |-> `C`, `R` |-> `\_:string. T`]
    scfg_dyn_visit_sim_pair) >>
  simp[ctxLookupAgreeTheory.ctx_agree_def, ctxLookupAgreeTheory.fn_calls_within_def,
       ctxLookupAgreeTheory.inst_calls_within_def, EVERY_MEM] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Triviality scfg_matched_history_prefix:
  (h:(instruction # venom_state) list) <> [] /\ LAST h = (i,s) /\
  LIST_REL (\(i,u) (e,g,j,t). g = f /\ j = i /\ t = u) h
    (TAKE (LENGTH h) L) /\ LENGTH h <= LENGTH L ==>
  ?e. EL (PRE (LENGTH h)) L = (e,f,i,s)
Proof
  strip_tac >>
  `PRE (LENGTH h) < LENGTH h` by (Cases_on `h` >> fs[]) >>
  qpat_x_assum `LIST_REL _ _ _`
    (mp_tac o Q.SPEC `PRE (LENGTH (h:(instruction # venom_state) list))` o CONJUNCT2 o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  simp[GSYM LAST_EL, EL_TAKE] >> Cases_on `EL (PRE (LENGTH h)) L` >>
  rename1 `EL _ L = (tag,p)` >> PairCases_on `p` >> simp[]
QED

Triviality scfg_matched_history_entry:
  frame_history vs C stk PG G tn f i s hs h /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  HD h = (i0,u0) ==>
  ?fuel. fn_entry_state f u0 /\
    LENGTH h <= LENGTH (frame_visits [] (trace_function fuel C f u0)) /\
    LIST_REL (\(i,u) (e,g,j,t). g = f /\ j = i /\ t = u) h
      (TAKE (LENGTH h) (frame_visits [] (trace_function fuel C f u0)))
Proof
  strip_tac >> drule frame_history_current_endpoint >> strip_tac >>
  drule_all frame_history_trace_prefix >> strip_tac >>
  rename1 `fn_entry_state f u` >>
  rename1 `frame_visits [] (trace_function fuel C f u) = prefix ++ suffix` >>
  `MEM f C.ctx_functions` by
    metis_tac[frame_history_erasure, ptrSafeRunTheory.frame_reachable_functions_member] >>
  `wf_function f /\ first_block_no_phi f` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `?tag. EL 0 (frame_visits [] (trace_function fuel C f u)) = (tag,f,i0,u0)` by
    (Cases_on `h` >> Cases_on `prefix` >> fs[] >> rename1 `prefix = v::rest` >> PairCases_on `v` >> gvs[]) >>
  `frame_visits [] (trace_function fuel C f u) <> []` by
    (strip_tac >> gvs[] >> Cases_on `h` >> fs[]) >>
  `u = u0` by
    (drule_all trace_no_phi_first_visit >> strip_tac >>
     gvs[fn_entry_state_def, venom_state_component_equality]) >>
  `LENGTH h = LENGTH prefix` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `u = u0` SUBST_ALL_TAC >>
  qexists_tac `fuel` >> simp[TAKE_LENGTH_APPEND] >>
  qpat_x_assum `LIST_REL _ h prefix` mp_tac >> simp[EQ_SYM_EQ]
QED

Triviality scfg_stage_matched_history:
  ^scfg_in /\ scfg_stage_activation vs C C' stk hs stk' hs' PG G' tn' f' h' /\
  frame_history vs C' stk' PG G' tn' f' i' s' hs' h' /\
  MEM i'.inst_opcode [INVOKE; RET; RETFMP; DRET] ==>
  ?f s h. f' = simplify_cfg_fn f /\ scfg_data_agree s s' /\
    frame_history vs C stk PG G' tn' f i' s hs h
Proof
  strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `o1_ctx_shape_at ShapeO2 C'` by metis_tac[scfg_stage_ctx_shape] >>
  qpat_x_assum `scfg_stage_activation _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [scfg_stage_activation_def]) >>
  qpat_x_assum `f' = simplify_cfg_fn f` SUBST_ALL_TAC >>
  drule_all scfg_matched_history_entry >> strip_tac >>
  `MEM f C.ctx_functions /\ MEM (simplify_cfg_fn f) C'.ctx_functions` by
    metis_tac[frame_history_erasure, ptrSafeRunTheory.frame_reachable_functions_member] >>
  `o1_fn_shape_at ShapeO2 C f /\ o1_fn_shape_at ShapeO2 C' (simplify_cfg_fn f)` by
    fs[o1_ctx_shape_at_def, EVERY_MEM] >>
  `(simplify_cfg_fn f).fn_name = f.fn_name` by
    metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata,
              fn_identity_metadata_eq_def] >>
  `fn_entry_state f s0` by
    fs[fn_entry_state_def, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `lookup_function f.fn_name C.ctx_functions = SOME f` by
    (irule lookup_function_self >>
     fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  drule_all scfg_callee_change_visits >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  rename1 `frame_visits [] (trace_function fuel C' _ s0) <<=
           frame_visits [] (trace_function fuel1 C _ s0)` >>
  mp_tac (Q.INST [`f'` |-> `simplify_cfg_fn f`, `s` |-> `s0`, `nm` |-> `f.fn_name`]
    scfg_stage_visit_map) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `fuel1` strip_assume_tac) >>
  qabbrev_tac `us = frame_visits [] (trace_function fuel' C f s0)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel1 C (simplify_cfg_fn f) s0)` >>
  `LENGTH h' <= LENGTH ws /\
   LIST_REL (\(i,u) (e,g,j,t). g = simplify_cfg_fn f /\ j = i /\ t = u) h'
     (TAKE (LENGTH h') ws)` by
    (qpat_x_assum `_ <<= ws` (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
     gvs[TAKE_APPEND1]) >>
  qpat_assum `frame_history vs C' _ _ G' tn' _ i' s' _ h'`
    (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
  drule_all scfg_matched_history_prefix >> strip_tac >>
  qabbrev_tac `k = PRE (LENGTH (h':(instruction # venom_state) list))` >>
  `k < LENGTH ws` by
    (Cases_on `h'` >> fs[Abbr `k`]) >>
  `m k < LENGTH us` by fs[dyn_visit_sim_def] >>
  `?tag. EL 0 us = (tag,f,i0,s0)` by
    (`us <> []` by (strip_tac >> fs[]) >>
     fs[Abbr `us`, o1_fn_shape_at_def] >>
     drule_all trace_no_phi_first_visit >> strip_tac >>
     `s0 with <|vs_current_bb := lbl; vs_inst_idx := 0|> = s0` by
       fs[fn_entry_state_def, venom_state_component_equality] >>
     `i = i0` by
       metis_tac[scfg_history_active_unique, frameHistoryDefinitionsTheory.frame_history_active,
                 dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
     qexists_tac `([],1,i.inst_id)` >> gvs[]) >>
  `?G tn i s h. frame_history vs C stk PG G tn f i s hs h /\
      LIST_REL (\(i,u) (e,g,j,t). g = f /\ j = i /\ t = u) h
        (TAKE (SUC (m k)) us) /\
      own_visit_ghosts (scfg_ret_taint vs C) PG FEMPTY tn0 us (m k) G tn` by
    (qpat_x_assum `Abbrev (us = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     irule visit_frame_along >> simp[] >>
     qexistsl [`i0`, `s0`] >> simp[] >> metis_tac[]) >>
  `SUC (m k) <= LENGTH us` by decide_tac >>
  `LENGTH h = SUC (m k)` by fs[LIST_REL_EL_EQN] >>
  `?tag. EL (m k) us = (tag,f,i,s)` by
    metis_tac[scfg_matched_history_prefix, prim_recTheory.PRE, frame_history_current_endpoint] >>
  rename1 `EL (m k) us = (source_tag,f,i,s)` >>
  qpat_assum `scfg_own_sim _ _ _ _ _`
    (qspecl_then [`k`,`e`,`simplify_cfg_fn f`,`i'`,`s'`,`source_tag`,`f`,`i`,`s`] mp_tac o
     CONJUNCT1 o BETA_RULE o PURE_REWRITE_RULE [scfg_own_sim_def, LET_THM]) >>
  impl_tac >- simp[] >>
  Cases_on `St k`
  >- (qpat_assum `St k` (fn st =>
        disch_then (assume_tac o cj 1 o SIMP_RULE bool_ss [st])) >> fs[]) >>
  qpat_assum `~St k` (fn st => disch_then (fn th =>
    let val pair = SIMP_RULE bool_ss [st] th
    in assume_tac (cj 1 pair) >> assume_tac (cj 2 pair) end)) >>
  `i = i'` by (fs[scfg_inst_agree_def] >> gvs[]) >>
  `!i s t. scfg_data_agree s t ==> scfg_ret_taint vs C i s = scfg_ret_taint vs C i t` by
    (rpt strip_tac >> fs[scfg_data_agree_def, FUN_EQ_THM, scfg_ret_taint_def]) >>
  qpat_assum `scfg_own_sim _ _ _ _ _`
    (qspecl_then [`scfg_ret_taint vs C`,`PG`,`FEMPTY`,`tn0`,`k`,`G'`,`tn'`] mp_tac o
      CONJUNCT2 o BETA_RULE o PURE_REWRITE_RULE [scfg_own_sim_def, LET_THM]) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> metis_tac[]) >>
  asm_rewrite_tac[] >> strip_tac >>
  `G = G' /\ tn = tn'` by metis_tac[scfg_own_ghost_unique, scfg_ret_taint_unique] >>
  metis_tac[]
QED

Triviality scfg_stage_activation_start:
  g = simplify_cfg_fn f /\
  scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk' /\
  frame_history vs C' stk' PG FEMPTY tn g j u hs' [(j,u)] /\
  frame_history vs C stk PG FEMPTY tn f i u hs [(i,u)] ==>
  scfg_stage_activation vs C C' stk hs stk' hs' PG FEMPTY tn g [(j,u)]
Proof
  strip_tac >> simp[scfg_stage_activation_def] >>
  qexistsl [`f`,`tn`,`i`] >> gvs[] >>
  rpt strip_tac >> irule (cj 1 own_visit_ghosts_rules) >>
  Cases_on `L` >> fs[]
QED

Triviality scfg_stage_activation_extend:
  scfg_stage_activation vs C C' stk hs stk' hs' PG G tn f h /\
  h <> [] /\ LAST h = (i,s) /\
  (!L e tn0. SUC (PRE (LENGTH h)) < LENGTH L /\
     EL (PRE (LENGTH h)) L = (e,f,i,s) /\
     own_visit_ghosts (scfg_ret_taint vs C) PG FEMPTY tn0 L
       (PRE (LENGTH h)) G tn ==>
     own_visit_ghosts (scfg_ret_taint vs C) PG FEMPTY tn0 L
       (SUC (PRE (LENGTH h))) G1 tn1) ==>
  scfg_stage_activation vs C C' stk hs stk' hs' PG G1 tn1 f (h ++ [point])
Proof
  PURE_REWRITE_TAC [scfg_stage_activation_def] >> strip_tac >>
  qexistsl [`f'`,`tn0`,`i0`,`s0`,`i0'`] >> gvs[HD_APPEND] >>
  conj_tac >- (Cases_on `h` >> fs[]) >>
  rpt strip_tac >>
  `SUC (PRE (LENGTH (h:(instruction # venom_state) list))) = LENGTH h` by
    (Cases_on `h` >> fs[]) >>
  `LENGTH h < LENGTH L /\ LENGTH h <= LENGTH L` by decide_tac >>
  `LIST_REL (\(i,u) (e,g,j,t). g = simplify_cfg_fn f' /\ j = i /\ t = u)
      h (TAKE (LENGTH h) L)` by
    (qpat_x_assum `LIST_REL _ _ _` (mp_tac o Q.SPEC `LENGTH (h:(instruction # venom_state) list)` o
        MATCH_MP LIST_REL_TAKE) >>
     simp[TAKE_TAKE, TAKE_LENGTH_APPEND]) >>
  drule_all scfg_matched_history_prefix >> strip_tac >>
  `own_visit_ghosts (scfg_ret_taint vs C) PG FEMPTY tn0 L (PRE (LENGTH h)) G tn` by
    (qpat_x_assum `!L. LENGTH h <= LENGTH L /\ _ ==> _` (qspec_then `L` mp_tac) >> simp[]) >>
  `PRE (LENGTH h + 1) = LENGTH h` by decide_tac >>
  metis_tac[]
QED

(* By rule induction on the target history: the running activation and every
   suspended one, whose source frame waits at its own INVOKE. *)
Theorem scfg_stage_hist:
  ^scfg_in ==>
  !vs0 X stk' PG' G' tn' f' i' s' hs' h'.
    frame_history vs0 X stk' PG' G' tn' f' i' s' hs' h' ==>
    vs0 = vs /\ X = C' ==>
    ?stk hs. LENGTH hs = LENGTH stk /\
      scfg_stage_activation vs C C' stk hs stk' hs' PG' G' tn' f' h' /\
      !n. n < LENGTH stk' ==>
        ?tnn. tnn.t_var = (EL n stk').cf_tvar /\
          (EL n stk').cf_inst.inst_opcode = INVOKE /\
          scfg_stage_activation vs C C'
            (DROP (SUC n) stk) (DROP (SUC n) hs)
            (DROP (SUC n) stk') (DROP (SUC n) hs')
            (EL n stk').cf_params (EL n stk').cf_prov tnn
            (EL n stk').cf_fn (EL n hs') /\
          frame_history vs C (DROP (SUC n) stk) (EL n stk).cf_params
            (EL n stk).cf_prov tnn (EL n stk).cf_fn (EL n stk).cf_inst
            (EL n stk).cf_state (DROP (SUC n) hs) (EL n hs)
Proof
  strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `o1_ctx_shape_at ShapeO2 C'` by metis_tac[scfg_stage_ctx_shape] >>
  `C.ctx_entry = C'.ctx_entry` by fs[ctx_pass_stage_def] >>
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt (disch_then strip_assume_tac) >>
  qpat_x_assum `vs0 = vs` SUBST_ALL_TAC >>
  qpat_x_assum `X = C'` SUBST_ALL_TAC
  >- (drule_all scfg_stage_lookup_source >> strip_tac >>
      qpat_x_assum `f' = simplify_cfg_fn f` SUBST_ALL_TAC >>
      `o1_fn_shape_at ShapeO2 C f /\ o1_fn_shape_at ShapeO2 C' (simplify_cfg_fn f)` by
        (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
      `(simplify_cfg_fn f).fn_name = f.fn_name` by
        metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
      qabbrev_tac `u = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      `fn_entry_state f u /\ fn_entry_state (simplify_cfg_fn f) u` by
        fs[Abbr `u`, fn_entry_state_def, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
      `fn_entry_label f = SOME lbl` by fs[fn_entry_state_def, Abbr `u`] >>
      `enters_block f u u /\ s' = u` by
        (fs[o1_fn_shape_at_def] >> metis_tac[scfg_history_entry_point]) >>
      `?i. active_inst f i u` by (fs[o1_fn_shape_at_def] >> metis_tac[scfg_history_entry_point]) >>
      qexistsl [`[]`, `[]`] >> simp[] >>
      irule scfg_stage_activation_start >> simp[scfg_saved_stack_def] >>
      qpat_x_assum `s' = u` SUBST_ALL_TAC >>
      qpat_x_assum `Abbrev (u = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      conj_tac
      >- (qexistsl [`f`,`i`] >> simp[] >> metis_tac[cj 1 frame_history_rules]) >>
      metis_tac[cj 1 frame_history_rules]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  qpat_x_assum `?src srchs. LENGTH srchs = LENGTH src /\ _` strip_assume_tac
  >- (rename1 `scfg_stage_activation vs C C' src srchs dst dsths PG G tn f h` >>
      qexistsl [`src`,`srchs`] >> simp[] >>
      drule frame_history_current_endpoint >> strip_tac >>
      irule scfg_stage_activation_extend >> simp[] >>
      qexistsl [`G`,`tn`] >> simp[] >>
      rename1 `step_inst fuel C' i s = OK t` >>
      `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
      metis_tac[cj 2 own_visit_ghosts_rules])
  >- (rename1 `scfg_stage_activation vs C C' src srchs dst dsths PG G tn f h` >>
      qexistsl [`src`,`srchs`] >> simp[] >>
      drule frame_history_current_endpoint >> strip_tac >>
      irule scfg_stage_activation_extend >> simp[] >>
      qexistsl [`G`,`tn`] >> simp[] >>
      rename1 `step_inst fuel C' i s = OK t` >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
      metis_tac[cj 3 own_visit_ghosts_rules])
  >- (rename1 `frame_history vs C' dst PG G tn caller call_inst s dsths h` >>
      rename1 `scfg_stage_activation vs C C' src srchs dst dsths PG G tn caller h` >>
      rename1 `setup_callee callee args s = SOME cs` >>
      `?f u path. caller = simplify_cfg_fn f /\ scfg_data_agree u s /\
         frame_history vs C src PG G tn f call_inst u srchs path` by
        (mp_tac (Q.INST [`stk` |-> `src`, `hs` |-> `srchs`, `stk'` |-> `dst`,
           `hs'` |-> `dsths`, `G'` |-> `G`, `tn'` |-> `tn`, `f'` |-> `caller`,
           `h'` |-> `h`, `i'` |-> `call_inst`, `s'` |-> `s`] scfg_stage_matched_history) >>
         asm_rewrite_tac[] >> simp[]) >>
      drule_all scfg_stage_lookup_source >> strip_tac >>
      rename1 `lookup_function nm C.ctx_functions = SOME g` >>
      `o1_fn_shape_at ShapeO2 C g /\ o1_fn_shape_at ShapeO2 C' callee` by
        (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
      `callee.fn_name = g.fn_name` by
        metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
      `fn_entry_label g = fn_entry_label callee` by
        fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
      `eval_operands ops u = SOME args /\ setup_callee g args u = SOME cs` by
        metis_tac[scfg_data_agree_eval_operands, scfg_setup_callee_agree] >>
      `fn_entry_state g cs /\ fn_entry_state callee cs` by metis_tac[setup_callee_fn_entry_state] >>
      rename1 `enters_block callee cs s1` >>
      `s1 = cs /\ enters_block g cs cs` by
        (fs[o1_fn_shape_at_def] >> metis_tac[scfg_history_entry_point]) >>
      `?i. active_inst g i cs` by
        (fs[o1_fn_shape_at_def] >> metis_tac[scfg_history_entry_point]) >>
      qabbrev_tac `sf = <|cf_fn := f; cf_inst := call_inst; cf_state := u;
                            cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
      qabbrev_tac `tf = <|cf_fn := caller; cf_inst := call_inst; cf_state := s;
                            cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
      `scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) (sf::src) (tf::dst)` by
        (fs[scfg_stage_activation_def, scfg_saved_stack_def] >>
         simp[Abbr `sf`, Abbr `tf`, scfg_saved_call_def, scfg_saved_frame_def]) >>
      qexistsl [`sf::src`,`path::srchs`] >> simp[] >>
      conj_tac
      >- (irule scfg_stage_activation_start >> simp[] >>
          qpat_x_assum `callee = simplify_cfg_fn g` SUBST_ALL_TAC >>
          qpat_x_assum `s1 = cs` SUBST_ALL_TAC >>
          conj_tac >- (qexistsl [`g`,`i`] >> simp[] >>
              fs[Abbr `sf`] >> metis_tac[cj 4 frame_history_rules,
                frameHistoryDefinitionsTheory.frame_history_active]) >>
          fs[Abbr `tf`] >> metis_tac[cj 4 frame_history_rules]) >>
      Cases >> simp[]
      >- (qexists_tac `tn` >> simp[Abbr `sf`, Abbr `tf`] >> metis_tac[]) >>
      rpt strip_tac >> first_x_assum drule >> simp[])
  >> rename1 `frame_history vs C' (tf::dst) PG G tn callee rinst sr (caller_h::dsths) h` >>
  rename1 `scfg_stage_activation vs C C' saved savedhs (tf::dst) (caller_h::dsths)
      PG G tn callee h` >>
  `scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) saved (tf::dst)` by
    fs[scfg_stage_activation_def] >>
  Cases_on `saved` >- fs[scfg_saved_stack_def] >>
  qpat_x_assum `scfg_saved_stack _ (_::_) (tf::dst)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [scfg_saved_stack_def]) >>
  rename1 `scfg_saved_call _ sf tf` >>
  Cases_on `savedhs` >- fs[] >>
  qpat_x_assum `LENGTH (_::_) = LENGTH (_::_)`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `!n. n < LENGTH (tf::dst) ==> _`
    (qspec_then `0` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  rename1 `LENGTH srchs = LENGTH src` >>
  rename1 `frame_history vs C src sf.cf_params sf.cf_prov _ sf.cf_fn sf.cf_inst sf.cf_state srchs sh` >>
  rename1 `scfg_stage_activation vs C C' src srchs dst dsths tf.cf_params tf.cf_prov tnn
             tf.cf_fn caller_h` >>
  `MEM rinst.inst_opcode [INVOKE; RET; RETFMP; DRET]` by
    (imp_res_tac step_inst_intret_opcodes >> simp[]) >>
  `?f u path. callee = simplify_cfg_fn f /\ scfg_data_agree u sr /\
     frame_history vs C (sf::src) PG G tn f rinst u (sh::srchs) path` by
    (mp_tac (Q.INST [`stk` |-> `sf::src`, `hs` |-> `sh::srchs`, `stk'` |-> `tf::dst`,
       `hs'` |-> `caller_h::dsths`, `G'` |-> `G`, `tn'` |-> `tn`, `f'` |-> `callee`,
       `h'` |-> `h`, `i'` |-> `rinst`, `s'` |-> `sr`] scfg_stage_matched_history) >>
     asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`s` |-> `u`, `t` |-> `sr`, `i` |-> `rinst`,
    `k` |-> `fuel`, `v` |-> `s_end`] scfg_data_agree_intret) >>
  asm_rewrite_tac[] >> strip_tac >>
  `scfg_ret_taint vs C tf.cf_inst tf.cf_state tf.cf_params tf.cf_prov tnn tn` by
    (fs[scfg_saved_call_def, scfg_saved_frame_def, scfg_ret_taint_def] >>
     metis_tac[]) >>
  `caller_h <> [] /\ LAST caller_h = (tf.cf_inst,tf.cf_state)` by
    (qpat_assum `frame_history vs C' (tf::dst) PG G tn callee rinst sr (caller_h::dsths) h`
       (mp_tac o MATCH_MP (SPEC_ALL frame_history_endpoints)) >> simp[]) >>
  qexistsl [`src`,`srchs`] >> simp[] >>
  conj_tac
  >- (irule scfg_stage_activation_extend >> simp[] >>
      qexistsl [`tf.cf_prov`,`tnn`] >> simp[] >>
      rpt strip_tac >>
      qpat_assum `tnn.t_var = tf.cf_tvar` (SUBST1_TAC o SYM) >>
      metis_tac[cj 4 own_visit_ghosts_rules]) >>
  rpt strip_tac >>
  qpat_x_assum `!n. n < LENGTH (tf::dst) ==> _` (qspec_then `SUC n` mp_tac) >>
  simp[]
QED

Triviality scfg_dyn_visit_sim_target_prefix:
  dyn_visit_sim V St m us ws /\ xs <<= ws ==>
  dyn_visit_sim V St m us xs
Proof
  simp[IS_PREFIX_APPEND] >> strip_tac >>
  qpat_x_assum `ws = xs ++ _` SUBST_ALL_TAC >>
  fs[dyn_visit_sim_def] >> rpt conj_tac >> rpt strip_tac >>
  rename1 `j < LENGTH xs` >>
  `j < LENGTH l + LENGTH xs` by decide_tac >> all_tac
  >- (qpat_x_assum `!n. _ ==> visit_pair_ok _ _ _` (qspec_then `j` mp_tac) >>
      simp[EL_APPEND_EQN])
  >- (qpat_x_assum `!n. _ ==> visit_stutter_ok _` (qspec_then `j` mp_tac) >>
      simp[EL_APPEND_EQN])
  >- (qpat_x_assum `!n. _ ==> visit_gap_ok _ _ _ _ _` (qspec_then `j` mp_tac) >>
      `j <= LENGTH xs` by decide_tac >> simp[EL_APPEND_EQN, TAKE_APPEND1]) >>
  `SUC i <= LENGTH xs /\ j - SUC i <= LENGTH xs - SUC i` by decide_tac >>
  qpat_x_assum `!i j. _ ==> visit_gap_ok _ _ _ _ _` (qspecl_then [`i`,`j`] mp_tac) >>
  simp[EL_APPEND_EQN, DROP_APPEND1, TAKE_APPEND1, LENGTH_DROP]
QED

Triviality scfg_visit_frame_zero_history:
  visit_frame vs C stk PG G tn f i u 0 L ==>
  ?hs. frame_history vs C stk PG G tn f i u hs [(i,u)]
Proof
  simp[visit_frame_def] >> strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  `LENGTH h = 1` by fs[LIST_REL_EL_EQN, LENGTH_TAKE] >>
  Cases_on `h` >> gvs[] >> metis_tac[]
QED

(* The own-frame relation of f's run to its output's, both in C, read as the
   two frame-history relations between C and C': the stutter visits partnered,
   the others paired.  The target run in C' is a prefix of the one in C.  The
   last two hypotheses are read off scfg_stage_hist: a target activation's
   first visit has a source one under related saved frames, and its ghosts are
   the chain of its own visits with the callees' return taints under C. *)
Theorem scfg_own_sim_frame_lift:
  ^scfg_in /\
  lookup_function nm C.ctx_functions = SOME f /\
  lookup_function nm C'.ctx_functions = SOME f' /\ fn_entry_state f s /\
  dyn_visit_sim $= St m
    (frame_visits [] (trace_function fuel C f s))
    (frame_visits [] (trace_function fuel1 C f' s)) /\
  scfg_own_sim f St m
    (frame_visits [] (trace_function fuel C f s))
    (frame_visits [] (trace_function fuel1 C f' s)) /\
  frame_visits [] (trace_function fuel' C' f' s) <<=
  frame_visits [] (trace_function fuel1 C f' s) /\
  (!stk' PG' tn0 i0' s0'.
     visit_frame vs C' stk' PG' FEMPTY tn0 f' i0' s0' 0
       (frame_visits [] (trace_function fuel' C' f' s)) ==>
     ?stk i0 s0.
       visit_frame vs C stk PG' FEMPTY tn0 f i0 s0 0
         (frame_visits [] (trace_function fuel C f s)) /\
       scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk') /\
  (!k stk' PG' G' tn' i' s'.
     visit_frame vs C' stk' PG' G' tn' f' i' s' k
       (frame_visits [] (trace_function fuel' C' f' s)) ==>
     ?tn0 i0' s0'.
       visit_frame vs C' stk' PG' FEMPTY tn0 f' i0' s0' 0
         (frame_visits [] (trace_function fuel' C' f' s)) /\
       own_visit_ghosts (scfg_ret_taint vs C) PG' FEMPTY tn0
         (frame_visits [] (trace_function fuel' C' f' s)) k G' tn') ==>
  scfg_run_visit_sim vs C C' St m
    (frame_visits [] (trace_function fuel C f s))
    (frame_visits [] (trace_function fuel' C' f' s))
Proof
  qabbrev_tac `us = frame_visits [] (trace_function fuel C f s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel1 C f' s)` >>
  qabbrev_tac `xs = frame_visits [] (trace_function fuel' C' f' s)` >>
  strip_tac >> PURE_REWRITE_TAC [scfg_run_visit_sim_def] >>
  `dyn_visit_sim $= St m us xs` by metis_tac[scfg_dyn_visit_sim_target_prefix] >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `f' = simplify_cfg_fn f` by metis_tac[scfg_stage_lookup_source, optionTheory.SOME_11] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `k < LENGTH xs` by fs[visit_frame_def] >>
  `m k < LENGTH us` by metis_tac[dyn_visit_sim_def] >>
  drule visit_frame_at_index >> strip_tac >>
  rename1 `EL k xs = (target_tag,f'',i',s')` >>
  `f'' = f'` by
    (`MEM (target_tag,f'',i',s') xs` by metis_tac[EL_MEM] >>
     fs[Abbr `xs`] >> metis_tac[le_frame_visits_insts]) >>
  qpat_x_assum `f'' = f'` SUBST_ALL_TAC >>
  `?tail. ws = xs ++ tail` by fs[IS_PREFIX_APPEND] >>
  `k < LENGTH ws /\ EL k ws = (target_tag,f',i',s')` by
    (qpat_assum `ws = xs ++ _` SUBST1_TAC >> simp[EL_APPEND_EQN]) >>
  first_x_assum drule >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  rename1 `visit_frame vs C stk PG' FEMPTY tn0 f i0 s0 0 us` >>
  `?hs. frame_history vs C stk PG' FEMPTY tn0 f i0 s0 hs [(i0,s0)]` by
    metis_tac[scfg_visit_frame_zero_history] >>
  `?e0. EL 0 us = (e0,f,i0,s0)` by metis_tac[visit_frame_at_index] >>
  `?G tn i u h.
    frame_history vs C stk PG' G tn f i u hs h /\
    LIST_REL (\(i,u) (e,g,j,t). g = f /\ j = i /\ t = u) h (TAKE (SUC (m k)) us) /\
    own_visit_ghosts (scfg_ret_taint vs C) PG' FEMPTY tn0 us (m k) G tn` by
    (qpat_x_assum `Abbrev (us = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     irule visit_frame_along >> simp[] >> qexistsl [`i0`, `s0`] >> simp[]) >>
  `visit_frame vs C stk PG' G tn f i u (m k) us` by
    (simp[visit_frame_def] >> metis_tac[]) >>
  `?e. EL (m k) us = (e,f,i,u)` by metis_tac[visit_frame_at_index] >>
  `own_visit_ghosts (scfg_ret_taint vs C) PG' FEMPTY tn0 ws k G' tn'` by
    metis_tac[scfg_own_ghost_append_prefix] >>
  `!i u t. scfg_data_agree u t ==> scfg_ret_taint vs C i u = scfg_ret_taint vs C i t` by
    (rpt strip_tac >> fs[scfg_data_agree_def, FUN_EQ_THM, scfg_ret_taint_def]) >>
  qpat_assum `scfg_own_sim _ _ _ _ _`
    (qspecl_then [`scfg_ret_taint vs C`,`PG'`,`FEMPTY`,`tn0`,`k`,`G'`,`tn'`] mp_tac o
     CONJUNCT2 o BETA_RULE o PURE_REWRITE_RULE [scfg_own_sim_def, LET_THM]) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `Ga` (qx_choose_then `tna` strip_assume_tac)) >>
  `Ga = G /\ tna = tn` by metis_tac[scfg_own_ghost_unique, scfg_ret_taint_unique] >>
  qpat_x_assum `Ga = G` SUBST_ALL_TAC >> qpat_x_assum `tna = tn` SUBST_ALL_TAC >>
  qpat_assum `scfg_own_sim _ _ _ _ _`
    (qspecl_then [`k`,`target_tag`,`f'`,`i'`,`s'`,`e`,`f`,`i`,`u`] mp_tac o
     CONJUNCT1 o BETA_RULE o PURE_REWRITE_RULE [scfg_own_sim_def, LET_THM]) >>
  impl_tac >- simp[] >>
  Cases_on `St k` >> simp[]
  >- (disch_then strip_assume_tac >>
      qexistsl [`stk`,`PG'`,`G`,`tn`,`f`,`i`,`u`] >> simp[] >>
      `visit_stutter_ok (target_tag,f',i',s')` by metis_tac[dyn_visit_sim_def] >>
      `!tag. visit_stutter_ok (tag,f',i',s')` by fs[visit_stutter_ok_def] >>
      simp[scfg_run_partner_def] >> metis_tac[]) >>
  disch_then strip_assume_tac >>
  `visit_pair_ok $= (target_tag,f',i',s') (e,f,i,u)` by metis_tac[dyn_visit_sim_def] >>
  `!tag tag'. visit_pair_ok $= (tag',f',i',s') (tag,f,i,u)` by
    (qpat_assum `visit_pair_ok $= _ _` mp_tac >>
     PURE_REWRITE_TAC [visit_pair_ok_def] >>
     disch_then (fn th => rpt gen_tac >> ACCEPT_TAC th)) >>
  qexistsl [`stk`,`PG'`,`G`,`tn`,`f`,`i`,`u`] >>
  PURE_REWRITE_TAC [scfg_run_pair_def] >>
  qpat_x_assum `f' = simplify_cfg_fn f` SUBST_ALL_TAC >>
  asm_rewrite_tac[] >> fs[]
QED

(* F1 at the stage, for each function and entry state. *)
Theorem scfg_run_visit_sim_stage:
  ^scfg_in /\
  lookup_function nm C.ctx_functions = SOME f /\
  lookup_function nm C'.ctx_functions = SOME f' /\ fn_entry_state f s ==>
  !fuel'. ?fuel St m.
    scfg_run_visit_sim vs C C' St m
      (frame_visits [] (trace_function fuel C f s))
      (frame_visits [] (trace_function fuel' C' f' s))
Proof
  strip_tac >> gen_tac >>
  `f' = simplify_cfg_fn f` by metis_tac[scfg_stage_lookup_source, optionTheory.SOME_11] >>
  qpat_x_assum `f' = simplify_cfg_fn f` SUBST_ALL_TAC >>
  `MEM f C.ctx_functions /\ MEM (simplify_cfg_fn f) C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o1_ctx_shape_at ShapeO2 C'` by metis_tac[scfg_stage_ctx_shape] >>
  `o1_fn_shape_at ShapeO2 C f /\ o1_fn_shape_at ShapeO2 C' (simplify_cfg_fn f)` by
    fs[o1_ctx_shape_at_def, EVERY_MEM] >>
  `(simplify_cfg_fn f).fn_name = f.fn_name` by
    metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
  `fn_entry_state (simplify_cfg_fn f) s` by fs[fn_entry_state_def, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  mp_tac (Q.INST [`g` |-> `(simplify_cfg_fn f)`] scfg_callee_change_visits) >>
  asm_rewrite_tac[] >> disch_then (qspec_then `fuel'` (qx_choose_then `fuel1` assume_tac)) >>
  mp_tac (Q.INST [`f'` |-> `simplify_cfg_fn f`] scfg_stage_visit_map) >>
  asm_rewrite_tac[] >> disch_then (qspec_then `fuel1` strip_assume_tac) >>
  qexistsl [`fuel`,`St`,`m`] >>
  mp_tac (Q.INST [`f'` |-> `simplify_cfg_fn f`] scfg_own_sim_frame_lift) >>
  asm_rewrite_tac[] >> impl_tac
  >- (qabbrev_tac `us = frame_visits [] (trace_function fuel C f s)` >>
      qabbrev_tac `xs = frame_visits [] (trace_function fuel' C' (simplify_cfg_fn f) s)` >>
      conj_tac
      >- (rpt strip_tac >>
          `0 < LENGTH xs` by fs[visit_frame_def] >>
          `m 0 < LENGTH us` by metis_tac[scfg_dyn_visit_sim_target_prefix, dyn_visit_sim_def] >>
          `0 < LENGTH us` by decide_tac >>
          `?e. EL 0 xs = (e,(simplify_cfg_fn f),i0',s0')` by metis_tac[visit_frame_at_index] >>
          `s0' = s` by
            (`xs <> []` by (strip_tac >> fs[]) >>
             fs[Abbr `xs`, o1_fn_shape_at_def] >>
             drule_all trace_no_phi_first_visit >> strip_tac >>
             gvs[fn_entry_state_def, venom_state_component_equality]) >>
          drule scfg_visit_frame_zero_history >> strip_tac >>
          mp_tac scfg_stage_hist >> asm_rewrite_tac[] >>
          disch_then (drule_then (mp_tac o SIMP_RULE bool_ss [])) >> strip_tac >>
          qpat_x_assum `scfg_stage_activation _ _ _ _ _ _ _ _ _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [scfg_stage_activation_def]) >>
          `f' = f` by
            (`f'.fn_name = f.fn_name` by
               metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
             `MEM f' C.ctx_functions` by
               metis_tac[frame_history_erasure, ptrSafeRunTheory.frame_reachable_functions_member] >>
             `ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
               fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
             metis_tac[lookup_function_self, optionTheory.SOME_11]) >>
          qpat_x_assum `f' = f` SUBST_ALL_TAC >>
          `i0'' = i0' /\ s0 = s` by fs[] >>
          `tn0' = tn0` by
            (qpat_x_assum `!L. _ ==> own_visit_ghosts _ _ _ _ L _ _ _` (qspec_then `xs` mp_tac) >>
             Cases_on `xs` >> fs[] >> once_rewrite_tac[own_visit_ghosts_cases] >>
             simp_tac (srw_ss()) [] >> disch_then (ACCEPT_TAC o SYM)) >>
          `EL 0 us = (([],1,i0.inst_id),f,i0,s)` by
            (`us <> []` by (strip_tac >> fs[]) >>
             fs[Abbr `us`, o1_fn_shape_at_def] >>
             drule_all trace_no_phi_first_visit >> strip_tac >>
             `s with <|vs_current_bb := lbl; vs_inst_idx := 0|> = s` by
               fs[fn_entry_state_def, venom_state_component_equality] >>
             `i = i0` by metis_tac[scfg_history_active_unique,
                frameHistoryDefinitionsTheory.frame_history_active,
                dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
             gvs[fn_entry_state_def, venom_state_component_equality]) >>
          qexistsl [`stk`,`i0`,`s`] >> simp[visit_frame_def] >>
          qexistsl [`hs'`,`[(i0,s)]`] >> Cases_on `us` >> fs[]) >>
      rpt strip_tac >>
      qpat_x_assum `visit_frame vs C' stk' PG' G' tn' (simplify_cfg_fn f) i' s' k xs`
        (strip_assume_tac o REWRITE_RULE [visit_frame_def]) >>
      mp_tac scfg_stage_hist >> asm_rewrite_tac[] >>
      disch_then (drule_then (mp_tac o SIMP_RULE bool_ss [])) >> strip_tac >>
      qpat_x_assum `scfg_stage_activation _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [scfg_stage_activation_def]) >>
      qpat_x_assum `simplify_cfg_fn f = simplify_cfg_fn f'` kall_tac >>
      `LENGTH h = SUC k` by fs[LIST_REL_EL_EQN, LENGTH_TAKE] >>
      rename1 `frame_history vs C' stk' PG' FEMPTY tn0 (simplify_cfg_fn f) i0' u0 hs [(i0',u0)]` >>
      qexistsl [`tn0`,`i0'`,`u0`] >> simp[visit_frame_def] >> conj_tac
      >- (qexistsl [`hs`,`[(i0',u0)]`] >> simp[] >>
          `?e. EL 0 xs = (e,simplify_cfg_fn f,i0',u0)` by
            (qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
             simp[EL_TAKE] >> strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[] >>
             Cases_on `h` >> Cases_on `EL 0 xs` >> rename1 `EL 0 xs = (tag,p)` >> PairCases_on `p` >> gvs[]) >>
          Cases_on `xs` >> fs[]) >>
      qpat_x_assum `!L. _ ==> own_visit_ghosts _ _ _ _ L _ _ _` (qspec_then `xs` mp_tac) >>
      simp[]) >> simp[]
QED

(* A target frame's source frame: matched, or the partner of a repaired
   PHI. *)
Definition scfg_run_frame_def:
  scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' i' s' <=>
    scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' \/
    scfg_run_partner stk PG G tn f i s stk' PG' G' tn' f' i' s'
End

val frames_back = ``
  !stk' PG' G' tn' f' i' s'.
    frame_reachable F vs C' stk' PG' G' tn' f' i' s' ==>
    ?stk PG G tn f i s.
      frame_reachable F vs C stk PG G tn f i s /\
      scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' i' s'``;

(* Admitted, by statement only; the supplier's proof is the glue from the visit
   simulation to a plainly reachable source frame in scfg_run_frame, then one
   citation of this text. *)
Theorem scfg_run_frame_pullback_or_stopped:
  ^scfg_in /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C'
    stk' PG' G' tn' f' i' s' /\
  frame_reachable F vs C stk PG G tn f i s /\
  scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' i' s' ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    scfg_run_frame stk' PG' G' tn' f' i' s'
Proof
  cheat
QED

(* The same simulation read at the frames before a stop: the two legs'
   pulls_back, as ru_keep_pulls_back gives RemoveUnused's.  The simulation is
   scfg_run_visit_sim_stage's conclusion.

   o1_ctx_shape_at ShapeO2 C' is the input shape of the following position.
   At each of the three it is the shape conjunct of the landed
   o2_schedule_stages, at the stage after the pass:
   - after 6: stage 7, which ae_run_stage_same asks at 7;
   - after 12: stage 13, which ae_run_stage_same asks at 13;
   - after 22: stage 23, the input of InternalReturnCopyForwarding, which has
     no run stage in o2_run_stage_family. *)
Theorem reachable_frame_visit[local]:
  frame_reachable F vs C stk PG G tn fn i s /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
  ?fuel entry k. fn_entry_state fn entry /\
    visit_frame vs C stk PG G tn fn i s k
      (frame_visits [] (trace_function fuel C fn entry))
Proof
  strip_tac >>
  drule_then strip_assume_tac frame_reachable_has_history >>
  drule_all_then strip_assume_tac frame_history_trace_prefix >>
  drule_then strip_assume_tac frame_history_current_endpoint >>
  `LENGTH prefix = LENGTH h` by metis_tac[LIST_REL_LENGTH] >>
  `0 < LENGTH h` by (Cases_on `h` >> fs[]) >>
  qexistsl [`fuel`, `s0`, `PRE (LENGTH h)`] >>
  simp[visit_frame_def] >>
  `SUC (PRE (LENGTH h)) = LENGTH prefix` by decide_tac >>
  qexistsl [`hs`, `h`] >> simp[] >>
  qpat_x_assum `LENGTH prefix = LENGTH h` (SUBST1_TAC o SYM) >>
  simp[TAKE_LENGTH_APPEND] >>
  qpat_x_assum `LIST_REL _ h prefix` mp_tac >>
  simp[EQ_SYM_EQ]
QED

Theorem stage_entry_lookup_back[local]:
  ctx_pass_stage rpolicy pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  MEM fn' C'.ctx_functions ==>
  ?fn. lookup_function fn'.fn_name C.ctx_functions = SOME fn /\
    lookup_function fn'.fn_name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn = fn_entry_label fn'
Proof
  strip_tac >>
  `lookup_function fn'.fn_name C'.ctx_functions = SOME fn'` by
    (irule lookup_function_self >>
     fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `lookup_function fn'.fn_name C.ctx_functions <> NONE` by
    (fs[ctx_pass_stage_def] >>
     drule list_rel_lookup_failure >>
     impl_tac >- (rpt strip_tac >> gvs[fn_pass_step_def]) >>
     disch_then (qspec_then `fn'.fn_name` mp_tac) >> simp[]) >>
  Cases_on `lookup_function fn'.fn_name C.ctx_functions` >> fs[] >>
  rename1 `lookup_function fn'.fn_name C.ctx_functions = SOME fn` >>
  `fn.fn_name = fn'.fn_name /\ MEM fn C.ctx_functions` by
    metis_tac[lookup_function_selected_name, lookup_function_MEM] >>
  fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  metis_tac[]
QED

(* scfg_run_visit_sim_stage read at frames. *)
Theorem scfg_run_frames_back:
  ^scfg_in ==> ^frames_back
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 C'` by metis_tac[scfg_stage_ctx_shape] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then strip_assume_tac reachable_frame_visit >>
  rename1 `visit_frame vs C' stk PG G tn fn i s k
     (frame_visits [] (trace_function fuel' C' fn entry))` >>
  `MEM fn C'.ctx_functions` by
    metis_tac[ptrSafeRunTheory.frame_reachable_functions_member] >>
  drule_all_then strip_assume_tac stage_entry_lookup_back >>
  rename1 `lookup_function fn.fn_name C.ctx_functions = SOME f` >>
  `fn_entry_state f entry` by fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`nm` |-> `fn.fn_name`, `f'` |-> `fn`,
    `s` |-> `entry`] scfg_run_visit_sim_stage) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `fuel'` strip_assume_tac) >>
  qpat_x_assum `scfg_run_visit_sim _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [scfg_run_visit_sim_def]) >>
  first_x_assum drule >> strip_tac >>
  rename1 `visit_frame vs C stk0 PG0 G0 tn0 f0 i0 s0 (m k) _` >>
  qexistsl [`stk0`,`PG0`,`G0`,`tn0`,`f0`,`i0`,`s0`] >>
  conj_tac
  >- (qpat_x_assum `visit_frame vs C stk0 PG0 G0 tn0 f0 i0 s0 _ _`
        (strip_assume_tac o REWRITE_RULE [visit_frame_def]) >>
      metis_tac[frame_history_erasure]) >>
  Cases_on `St k` >> fs[scfg_run_frame_def]
QED

Theorem scfg_run_pulls_back:
  o1_ctx_shape_at ShapeO2 C' /\ ^scfg_in /\
  (!nm f f' s.
     lookup_function nm C.ctx_functions = SOME f /\
     lookup_function nm C'.ctx_functions = SOME f' /\ fn_entry_state f s ==>
     !fuel'. ?fuel St m.
       scfg_run_visit_sim vs C C' St m
         ^(visits ``fuel:num`` ``C:venom_context`` ``f:ir_function`` ``s:venom_state``)
         ^(visits ``fuel':num`` ``C':venom_context`` ``f':ir_function`` ``s:venom_state``)) ==>
  pulls_back F vs vs C C' scfg_run_frame
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  simp[pulls_back_def] >> rpt gen_tac >> disch_then assume_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then strip_assume_tac reachable_frame_visit >>
  rename1 `visit_frame vs C' stk PG G tn fn i s k
     (frame_visits [] (trace_function fuel' C' fn entry))` >>
  `MEM fn C'.ctx_functions` by
    metis_tac[ptrSafeRunTheory.frame_reachable_functions_member] >>
  drule_all_then strip_assume_tac stage_entry_lookup_back >>
  rename1 `lookup_function fn.fn_name C.ctx_functions = SOME f` >>
  `fn_entry_state f entry` by fs[fn_entry_state_def] >>
  qpat_x_assum `!nm f f' s. _`
    (qspecl_then [`fn.fn_name`,`f`,`fn`,`entry`] mp_tac) >>
  simp[] >> disch_then (qspec_then `fuel'` strip_assume_tac) >>
  qpat_x_assum `scfg_run_visit_sim _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [scfg_run_visit_sim_def]) >>
  first_x_assum drule >> strip_tac >>
  rename1 `visit_frame vs C stk0 PG0 G0 tn0 f0 i0 s0 (m k) _` >>
  qpat_x_assum `visit_frame vs C stk0 PG0 G0 tn0 f0 i0 s0 _ _`
    (strip_assume_tac o REWRITE_RULE [visit_frame_def]) >>
  `frame_reachable F vs C stk0 PG0 G0 tn0 f0 i0 s0` by
    metis_tac[frame_history_erasure] >>
  `scfg_run_frame stk0 PG0 G0 tn0 f0 i0 s0 stk PG G tn fn i s` by
    (Cases_on `St k` >> fs[scfg_run_frame_def]) >>
  irule scfg_run_frame_pullback_or_stopped >>
  goal_assum (drule_at Any) >> simp[] >>
  conj_tac >- (qexists_tac `j` >> gvs[] >> metis_tac[]) >>
  conj_tac >- (qexists_tac `D` >> simp[]) >>
  conj_tac >- (qexistsl [`C'`,`rpolicy`,`view`] >> simp[]) >>
  qexistsl [`G0`,`PG0`,`f0`,`i0`,`s0`,`stk0`,`tn0`] >> simp[]
QED

(* ===== F2: the run legs ===== *)

(* The static part of src_inv_of at C', in the form of O1's
   simplify_cfg_stage_src_static. *)
Theorem scfg_stage_src_static_o2:
  ^scfg_root_in ==>
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
  fmp_free_ctx C' /\
  (!lo. fixed_region_reserved lo C ==> fixed_region_reserved lo C') /\
  (!P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
         C.ctx_functions ==>
       EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
         C'.ctx_functions)
Proof
  cheat
QED

(* src_inv_of F's pointer conjunct at C'.  pulls_back is
   driver_ptr_run_carry's, over the frames before a stop: scfg_run_pulls_back.
   frames_back speaks of all frames and does not give it. *)
Triviality scfg_ptr_static_fn:
  MEM j [0;6;12;22] /\ o1_fn_shape_at ShapeO2 C fn /\ o2_fn_row j fn /\
  o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) ==>
  o2_ptr_ok P (simplify_cfg_fn fn) /\
  o2_ptr_ok P (reachable_fn (simplify_cfg_fn fn))
Proof
  strip_tac >> Cases_on `j = 0`
  >- (irule (Q.SPEC `C` o2SimplifyCfgPtrTheory.simplify_cfg_ptr_ok_o2) >>
      simp[] >>
      `wf_function fn` by fs[o1_fn_shape_at_def] >>
      `fn_defs_reach_uses fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)` by
        fs[o2_fn_row_def] >>
      conj_tac >- metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi] >>
      fs[cfgTransformTheory.no_phis_def, EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >>
      metis_tac[]) >>
  `ssa_weak fn` by fs[o2_fn_row_def] >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ fn_shape_ok_at ShapeO2 fn` by
    fs[o1_fn_shape_at_def] >>
  `simplify_cfg_fn_ok fn` by metis_tac[o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa] >>
  `scfg_phi_safe fn` by fs[simplifyCfgPhiRepairTheory.simplify_cfg_fn_ok_phi_safe] >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    fs[fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >>
  `scfg_jnz_condition_ok fn` by metis_tac[simplifyCfgWfssaTheory.o2_label_positions_ok_jnz_condition_ok] >>
  drule_all o2SimplifyCfgPtrTheory.simplify_cfg_ptr_carry >> simp[]
QED

Triviality scfg_ptr_boundary:
  o1_ctx_shape_at ShapeO2 C ==> boundary_run_ok F lo vs C scfg_run_frame
Proof
  simp[boundary_run_ok_def, scfg_run_frame_def] >> rpt strip_tac
  >- metis_tac[scfg_run_pair_ptr_state_ok]
  >- (drule frame_reachable_while_unrestricted >> strip_tac >>
      drule scfg_frame_reachable_functions >> strip_tac >>
      drule scfg_frame_reachable_active >> strip_tac >>
      rename1 `active_inst g ins u` >>
      `fn_inst_wf g` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
      `inst_wf ins` by metis_tac[simplifyCfgSimToolsTheory.active_inst_wf] >>
      drule_all scfg_run_pair_fields >> simp[])
  >> metis_tac[scfg_run_partner_ptr_state_alloc_bound]
QED

Theorem scfg_run_ptr_leg:
  ^scfg_root_in /\ pulls_back F vs vs C C' scfg_run_frame ==>
  ?lo. fixed_region_reserved lo C' /\ ptr_discipline_of F o2_ptr_ok lo C' vs
Proof
  strip_tac >>
  qpat_x_assum `src_inv_of _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  qpat_x_assum `ptr_discipline_of _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
  qexists_tac `lo` >> simp[ptr_discipline_of_run_ok] >>
  conj_tac
  >- (fs[ctx_pass_stage_def, fixed_region_reserved_def]) >>
  conj_tac
  >- (irule driver_ptr_run_carry >> conj_tac
      >- fs[ptr_run_ok_def] >>
      qexistsl [`scfg_run_frame`,`C`,`vs`] >> simp[] >> conj_tac
      >- (drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
          Cases_on `ctx_has_dalloca C` >> simp[] >>
          drule scfg_simplify_cfg_no_dalloca >> simp[ctx_has_dalloca_def])
      >> irule scfg_ptr_boundary >> simp[]) >>
  qexists_tac `P` >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
  simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM f C.ctx_functions` >>
  `o1_fn_shape_at ShapeO2 C f /\ o2_fn_row j f /\
    o2_ptr_ok P f /\ o2_ptr_ok P (reachable_fn f)` by
    fs[o1_ctx_shape_at_def, EVERY_MEM, o2_fn_row_djmp_inv_def] >>
  drule_all scfg_ptr_static_fn >> gvs[]
QED

val (taint_frames, _) =
  dest_conj (rhs (concl (Q.SPECL [`F`,`D`,`C'`,`vs`] taint_within_def)));

(* taint_within F D C' vs, its frame conjunct. *)
Theorem scfg_run_taint_leg:
  ^scfg_root_in /\ ^frames_back ==> ^taint_frames
Proof
  cheat
QED

(* What gives its final_taint conjunct: the source halts too, with the same
   taints, in an agreeing state.  O1's is scfg_context_trace_final_taint_back. *)
Theorem scfg_run_final_taint_back:
  ^scfg_root_in /\ ^frames_back /\ final_taint F vs C' t_h tn R ==>
  ?s_h. final_taint F vs C s_h tn R /\ scfg_data_agree s_h t_h
Proof
  cheat
QED

Triviality scfg_mem_frame_bound:
  scfg_run_frame stk (PG : (num # num) option list) (G : (string, num # num) fmap)
    tn f i s stk' PG' G' tn' f' i' t ==>
  alloc_bound_ok s t
Proof
  simp[scfg_run_frame_def] >> strip_tac
  >- (
    fs[scfg_run_pair_def] >>
    `execution_frame t = execution_frame s` by fs[scfg_data_agree_def] >>
    drule o1FrameLockstepTheory.execution_frame_fields >> strip_tac >>
    simp[alloc_bound_ok_def] >> metis_tac[scfg_data_agree_allocas]) >>
  metis_tac[scfg_run_partner_ptr_state_alloc_bound]
QED

Triviality scfg_mem_changed:
  MEM j.inst_opcode [JMP; JNZ; DJMP; ASSIGN] /\ alloc_bound_ok s t ==>
  (raw_mem_ok C f i s ==> raw_mem_ok C' f' j t) /\
  (dload_offset_ok C f i s ==> dload_offset_ok C' f' j t)
Proof
  strip_tac >>
  `inst_mem_ranges j t = []` by
    (irule o2CfgNormFrameObservationsTheory.o2_frame_no_ranges >> fs[]) >>
  `inst_mem_below_frontiers j t` by
    fs[unitMemInvTheory.inst_mem_ranges_def, inst_mem_below_frontiers_def] >>
  `j.inst_opcode <> DALLOCA /\ j.inst_opcode <> DLOAD /\
    j.inst_opcode <> DLOADBYTES` by fs[] >>
  fs[alloc_bound_ok_def] >>
  simp[unitMemInvTheory.raw_mem_ok_def, inst_mem_ok_in_fn_def, dalloca_no_wrap_def,
       lowerDloadDefsTheory.dload_offset_ok_def] >>
  decide_tac
QED

Triviality scfg_mem_frame_transfer:
  o1_ctx_shape_at ShapeO2 C /\ frame_reachable F vs C stk PG G tn f i s /\
  scfg_run_frame stk PG G tn f i s stk' PG' G' tn' f' j t ==>
  (raw_mem_ok C f i s ==> raw_mem_ok C' f' j t) /\
  (dload_offset_ok C f i s ==> dload_offset_ok C' f' j t)
Proof
  strip_tac >>
  drule scfg_mem_frame_bound >> strip_tac >>
  qpat_x_assum `scfg_run_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [scfg_run_frame_def])
  >- (
    fs[scfg_run_pair_def] >>
    qpat_x_assum `scfg_inst_agree _ _`
      (strip_assume_tac o REWRITE_RULE [scfg_inst_agree_def])
    >- (
      `MEM f C.ctx_functions` by metis_tac[scfg_frame_reachable_functions] >>
      `active_inst f i s` by metis_tac[scfg_frame_reachable_active] >>
      `fn_inst_wf f /\ no_dret f` by
        fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
      `inst_wf i` by metis_tac[simplifyCfgSimToolsTheory.active_inst_wf] >>
      `i.inst_opcode <> DRET` by
        metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts,
                  dretDesugarDefsTheory.no_dret_def] >>
      `execution_frame (s with vs_gas_readings := []) =
       execution_frame (t with vs_gas_readings := [])` by
        fs[scfg_data_agree_def, stateFrameTheory.execution_frame_def,
           venom_state_component_equality] >>
      gvs[] >>
      irule (SIMP_RULE (srw_ss()) [combinTheory.I_THM]
        (Q.INST [`f` |-> `I`] o2RunAssignElimCarryTheory.keep2_mem_map)) >>
      simp[] >> metis_tac[scfg_data_agree_eval_operand]) >>
    irule scfg_mem_changed >> fs[]) >>
  fs[scfg_run_partner_def] >>
  irule scfg_mem_changed >> simp[]
QED

(* src_inv_of F's three memory rows at C'. *)
Theorem scfg_run_mem_leg:
  ^scfg_root_in /\ pulls_back F vs vs C C' scfg_run_frame ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >> rename1 `MEM row [0;6;12;22:num]` >>
  `mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
   mem_inv dload_headroom_ok C vs /\ EVERY wf_function C.ctx_functions` by
    fs[src_inv_of_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `o1_ctx_shape_at ShapeO2 C'` by metis_tac[scfg_stage_ctx_shape] >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by (
    qpat_assum `mem_inv raw_mem_ok C vs`
      (strip_assume_tac o REWRITE_RULE [unitMemInvTheory.mem_inv_raw_reachable]) >>
    drule_all concretizeStageLookupTheory.ctx_pass_stage_lookup >> strip_tac >>
    `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
    `fn_entry_label fn' = SOME fn'.fn_name` by
      fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, fn_shape_ok_at_def] >>
    qexistsl [`name`,`fn'`,`fn'.fn_name`] >> fs[ctx_pass_stage_def]) >>
  `!fn' j t. raw_reachable vs C' fn' j t ==>
    ?fn i s. raw_reachable vs C fn i s /\
      pullback_mem_pair vs C scfg_run_frame fn i s fn' j t` by (
    rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`B` |-> `scfg_run_frame`, `vs'` |-> `vs`]
      o2RunAssignElimCarryTheory.pullback_mem_coverage) >>
    impl_tac >- (simp[] >> metis_tac[scfg_mem_frame_bound]) >>
    disch_then ACCEPT_TAC) >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
  `ctx_dload_count C' <= ctx_dload_count C` by
    metis_tac[o1ContractSimplifyCfgSrcHeadroomTheory.simplify_cfg_ctx_dload_count_le] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by (
    Cases_on `ctx_has_dalloca C` >> simp[] >>
    drule scfg_simplify_cfg_no_dalloca >> simp[ctx_has_dalloca_def]) >>
  `!src i s tgt j t. pullback_mem_pair vs C scfg_run_frame src i s tgt j t ==>
    (raw_mem_ok C src i s ==> raw_mem_ok C' tgt j t) /\
    (dload_offset_ok C src i s ==> dload_offset_ok C' tgt j t) /\
    (dload_headroom_ok C src i s ==> dload_headroom_ok C' tgt j t)` by (
    rpt gen_tac >> simp[o2RunAssignElimTheory.pullback_mem_pair_def] >> strip_tac
    >- (
      `alloc_bound_ok s t` by metis_tac[scfg_mem_frame_bound] >>
      `(raw_mem_ok C src i s ==> raw_mem_ok C' tgt j t) /\
       (dload_offset_ok C src i s ==> dload_offset_ok C' tgt j t)` by
         metis_tac[scfg_mem_frame_transfer] >>
      simp[] >> strip_tac >> fs[alloc_bound_ok_def] >>
      metis_tac[o2RunAssignElimCarryTheory.dload_headroom_transport]) >>
    metis_tac[o2RunAssignElimCarryTheory.decode_prefix_mem_carry]) >>
  rpt conj_tac
  >- (irule (Q.INST [`M` |-> `raw_mem_ok`, `R` |-> `pullback_mem_pair vs C scfg_run_frame`,
       `ctx` |-> `C`, `vs` |-> `vs`] unitMemInvTheory.mem_inv_transport) >> simp[] >> metis_tac[])
  >- (irule (Q.INST [`M` |-> `dload_offset_ok`, `R` |-> `pullback_mem_pair vs C scfg_run_frame`,
       `ctx` |-> `C`, `vs` |-> `vs`] unitMemInvTheory.mem_inv_transport) >> simp[] >> metis_tac[]) >>
  irule (Q.INST [`M` |-> `dload_headroom_ok`, `R` |-> `pullback_mem_pair vs C scfg_run_frame`,
       `ctx` |-> `C`, `vs` |-> `vs`] unitMemInvTheory.mem_inv_transport) >> simp[] >> metis_tac[]
QED

(* The run stage's invariant at C', assembled from the legs. *)
Theorem scfg_stage_src_inv_o2:
  ^scfg_root_in /\ ^frames_back /\ pulls_back F vs vs C C' scfg_run_frame ==>
  src_inv_of F o2_ptr_ok D C' vs
Proof
  disch_then (fn hyps =>
    let
      val root = CONJUNCT1 hyps
      val (frames, pullback) = CONJ_PAIR (CONJUNCT2 hyps)
      val rooted_frames = CONJ root frames
      val rooted_pullback = CONJ root pullback
    in
      strip_assume_tac root >>
      assume_tac rooted_frames >>
      strip_assume_tac (MATCH_MP scfg_stage_src_static_o2 root) >>
      assume_tac (MATCH_MP scfg_run_ptr_leg rooted_pullback) >>
      assume_tac (MATCH_MP scfg_run_taint_leg rooted_frames) >>
      strip_assume_tac (MATCH_MP scfg_run_mem_leg rooted_pullback)
    end) >>
  `C'.ctx_global_reserved = C.ctx_global_reserved` by fs[ctx_pass_stage_def] >>
  `reserved_intervals_wf C'.ctx_global_reserved` by fs[src_inv_of_def] >>
  `taint_within F D C vs` by fs[src_inv_of_def] >>
  simp[src_inv_of_def, taint_within_def] >>
  conj_tac >- qpat_x_assum `^taint_frames` ACCEPT_TAC >>
  rpt gen_tac >> disch_then assume_tac >>
  qpat_x_assum `^scfg_root_in /\ ^frames_back`
    (fn hyps => qpat_x_assum `final_taint F vs C' _ _ _`
      (strip_assume_tac o MATCH_MP scfg_run_final_taint_back o
       CONJ (CONJUNCT1 hyps) o CONJ (CONJUNCT2 hyps))) >>
  qpat_x_assum `taint_within F D C vs`
    (assume_tac o CONJUNCT2 o REWRITE_RULE [taint_within_def]) >>
  qpat_x_assum `!s_h tn R. final_taint F vs C s_h tn R ==> _` drule >>
  qpat_x_assum `scfg_data_agree _ _`
    (strip_assume_tac o MATCH_MP o1FrameLockstepTheory.execution_frame_fields o
     CONJUNCT1 o REWRITE_RULE [scfg_data_agree_def]) >>
  simp[]
QED

(* The function-pair premise of prefix_in_of_fn_events, in the form of
   ae_fn_events. *)
Theorem scfg_fn_events:
  MEM j [0; 6; 12; 22] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions ==>
  ^(o2RunGasPrefixScratchTheory.prefix_in_of_fn_events |> concl |> dest_imp
      |> fst |> strip_conj |> hd)
Proof
  strip_tac >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
  simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >>
  gen_tac >> strip_tac >> rename1 `i < LENGTH C.ctx_functions` >>
  qabbrev_tac `f = EL i C.ctx_functions` >>
  `MEM f C.ctx_functions` by simp[Abbr `f`, EL_MEM] >>
  `o1_fn_shape_at ShapeO2 C f /\ o2_fn_row_djmp_inv j f` by
    fs[o1_ctx_shape_at_def, EVERY_MEM] >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
   first_block_no_phi f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def,
       o2UnitShapeDefsTheory.inst_shape_ok_at_def, EVERY_MEM] >>
  `o2_fn_row j f /\ scfg_djmp_inv (j <= 16) f` by
    fs[o2_fn_row_djmp_inv_def] >>
  `simplify_cfg_fn_ok f` by
    (Cases_on `j = 0`
     >- (irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi >>
         fs[o2_fn_row_def]) >>
     irule o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa >>
     fs[o2_fn_row_def]) >>
  mp_tac (Q.INST [`f` |-> `f`, `local` |-> `j <= 16`]
    o2ScfgDjumpStickyShapeTheory.simplify_cfg_djmp_bisim_o2) >>
  simp[fn_bisim_fuel_def] >> strip_tac >>
  map_every qx_gen_tac [`ctx`, `fuel`, `s`] >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `f`, `local` |-> `j <= 16`,
     `ctx` |-> `ctx`, `n` |-> `fuel`, `s` |-> `s`]
    o2ScfgGasEventsScratchTheory.scfg_fn_gas_events_same_fuel) >>
  simp[]
QED
