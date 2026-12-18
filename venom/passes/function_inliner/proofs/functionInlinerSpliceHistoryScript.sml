Theory functionInlinerSpliceHistory
Ancestors
  functionInlinerScopedRoom functionInlinerSiteRun loweringCallBudgetHistory
  contextCodegenRel o1PassLift ptrDiscipline venomInst venomState list pair arithmetic
  venomWf venomExecProofs rich_list extendRestoreGeometry functionInlinerRestoreDiscipline
  functionInlinerContract o2FunctionInlinerContract o2UnitShapeDefs functionInlinerDefs functionInlinerSiteLayout
  loweringBudgetDallocaWindows loweringBudgetPathDeterminism
  functionInlinerSiteShape functionInlinerSiteGuard unitShapeDefs loadElimOccurrence
  fmpRestoreCheck functionInlinerOrigin functionInlinerRestoreContract unitLabelMapIdentity

Definition inl_splice_block_index_def:
  inl_splice_block_index site src dst (label,k) (tlabel,tk) <=>
    if src = site.site_caller then
      dst = site.site_target /\
      (if label = site.site_block.bb_label /\ site.site_index < k then
         tlabel = site.site_return /\ tk = k - SUC site.site_index
       else tlabel = label /\ tk = k)
    else if src = site.site_callee /\ dst = site.site_target then
      tlabel = STRCAT site.site_prefix label /\ tk = k
    else dst = src /\ tlabel = label /\ tk = k
End

(* A flattened return can execute several target instructions for one
   source return. Only the first target record shares the source PC. *)
Inductive inl_splice_recorded_path:
[~entry:]
  (!C C' site root troot name.
    C.ctx_entry = SOME name /\ C'.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions = SOME root.bp_fn /\
    lookup_function name C'.ctx_functions = SOME troot.bp_fn /\
    root.bp_stack = [] /\ troot.bp_stack = [] /\
    fn_entry_state root.bp_fn root.bp_state /\
    fn_entry_state troot.bp_fn troot.bp_state /\
    troot.bp_fn = (if root.bp_fn = site.site_caller then site.site_target else root.bp_fn) /\
    inl_splice_block_index site root.bp_fn troot.bp_fn
      (root.bp_state.vs_current_bb,root.bp_state.vs_inst_idx)
      (troot.bp_state.vs_current_bb,troot.bp_state.vs_inst_idx) ==>
    inl_splice_recorded_path C C' site root troot [] [] root troot [])
[~edge:]
  (!C C' site root troot h th p tp links e te extra q tq.
    inl_splice_recorded_path C C' site root troot h th p tp links /\
    (?D lo explicit marks tmarks.
      lower_budget_path F (D,lo,explicit,C) root (h ++ [e]) marks q /\
      lower_budget_path F (D,lo,explicit,C') troot (th ++ te::extra) tmarks tq) /\
    (!sp dst. MEM (sp,dst) [(p,tp);(q,tq)] ==>
      inl_splice_block_index site sp.bp_fn dst.bp_fn
        (sp.bp_state.vs_current_bb,sp.bp_state.vs_inst_idx)
        (dst.bp_state.vs_current_bb,dst.bp_state.vs_inst_idx) /\
      dst.bp_fn =
        (if sp.bp_fn = site.site_caller \/
            (sp.bp_fn = site.site_callee /\
             ?cf rest. sp.bp_stack = cf::rest /\ cf.cf_fn = site.site_caller /\
               cf.cf_state.vs_current_bb = site.site_block.bb_label /\
               cf.cf_state.vs_inst_idx = site.site_index)
         then site.site_target else sp.bp_fn)) /\
    (case (e,te) of
       (BudgetStep n ep i fuel res eq,BudgetStep tn etp ti tfuel tres etq) =>
         ep = p /\ eq = q /\ etp = tp /\ etq = tq /\ extra = [] /\
         p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
         tp.bp_fn = tq.bp_fn /\ tp.bp_stack = tq.bp_stack /\
         (lower_event_allocates e <=> lower_event_allocates te) /\
         (lower_event_consumes e <=> lower_event_consumes te) /\
         (lower_event_sets_fmp e <=> lower_event_sets_fmp te)
     | (BudgetCall n ep i f cs eq,BudgetCall tn etp ti tf tcs etq) =>
         ep = p /\ eq = q /\ etp = tp /\ etq = tq /\ extra = []
     | (BudgetReturn n ep i f r s b eq,BudgetReturn tn etp ti tf tr ts tb etq) =>
         ep = p /\ eq = q /\ etp = tp /\ etq = tq /\ extra = []
     | (BudgetCall n ep i f cs eq,BudgetStep tn etp ti tf tres etq) =>
         ep = p /\ eq = q /\ etp = tp /\ etq = tq /\ extra = [] /\
         p.bp_fn = site.site_caller /\ p.bp_state.vs_current_bb = site.site_block.bb_label /\
         p.bp_state.vs_inst_idx = site.site_index /\ ti.inst_opcode = JMP
     | (BudgetReturn n ep i f r s b eq,BudgetStep tn etp ti tf tres etq) =>
         ep = p /\ eq = q /\ etp = tp /\
         p.bp_fn = site.site_callee /\ tp.bp_fn = site.site_target /\
         tp.bp_fn = tq.bp_fn /\ tp.bp_stack = tq.bp_stack /\
         EVERY (\event. case event of
           BudgetStep k pre j fuel res post => MEM j.inst_opcode [ASSIGN; JMP]
         | _ => F) (te::extra)
     | _ => F) ==>
    inl_splice_recorded_path C C' site root troot (h ++ [e]) (th ++ te::extra)
      q tq (links ++ [(LENGTH h,LENGTH th)]))
End

Theorem inl_splice_recorded_length:
  !C C' site root troot h th q tq links.
    inl_splice_recorded_path C C' site root troot h th q tq links ==>
    LENGTH h <= LENGTH th
Proof
  ho_match_mp_tac inl_splice_recorded_path_ind >> simp[LENGTH_APPEND] >>
  rpt strip_tac >> decide_tac
QED

Theorem inl_splice_recorded_last_suffix:
  inl_splice_recorded_path C C' site root troot (h ++ [e]) (th ++ tail)
    q tq (links ++ [(LENGTH h,LENGTH th)]) ==>
  tail <> [] /\
  EVERY (\event. case event of
    BudgetStep k pre j fuel res post => MEM j.inst_opcode [ASSIGN; JMP]
  | _ => F) (TL tail)
Proof
  PURE_ONCE_REWRITE_TAC [inl_splice_recorded_path_cases] >>
  simp[GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
  rpt (disch_then (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [SNOC_APPEND, GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `th ++ tail = target ++ first::extra` >>
  `tail = first::extra` by metis_tac[APPEND_11_LENGTH] >>
  Cases_on `e` >> Cases_on `first` >> gvs[]
QED

Theorem inl_splice_recorded_cut:
  !C C' site root troot h th q tq links.
    inl_splice_recorded_path C C' site root troot h th q tq links ==>
    !k. k <= LENGTH th ==>
    (?h0 th0 p tp ls.
       inl_splice_recorded_path C C' site root troot h0 th0 p tp ls /\
       IS_PREFIX h h0 /\ IS_PREFIX th th0 /\ LENGTH th0 = k) \/
    (k < LENGTH th /\
     ?m p i fuel r tp.
       EL k th = BudgetStep m p i fuel r tp /\ MEM i.inst_opcode [ASSIGN; JMP])
Proof
  ho_match_mp_tac inl_splice_recorded_path_strongind >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> simp[] >> strip_tac >>
      metis_tac[inl_splice_recorded_path_entry]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `?D lo explicit marks tmarks.
    lower_budget_path F (D,lo,explicit,C) root (h ++ [e]) marks qnext /\
    lower_budget_path F (D,lo,explicit,C') troot (th ++ te::extra) tmarks tnext` >>
  qx_gen_tac `k` >> disch_tac >>
  Cases_on `k <= LENGTH th`
  >- (qpat_assum `!k. k <= LENGTH th ==> _`
       (qspec_then `k` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then strip_assume_tac
      >- (disj1_tac >> rpt (goal_assum (drule_at Any)) >>
          fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
      disj2_tac >> fs[EL_APPEND_EQN, LENGTH_APPEND]) >>
  Cases_on `k = LENGTH (th ++ te::extra)`
  >- (disj1_tac >> qexistsl_tac [`h ++ [e]`, `th ++ te::extra`, `qnext`, `tnext`,
        `links ++ [(LENGTH h,LENGTH th)]`] >>
      asm_rewrite_tac[IS_PREFIX_REFL] >>
      irule inl_splice_recorded_path_edge >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`q`,`tq`] >> asm_rewrite_tac[]) >>
  `LENGTH th < k /\ k < LENGTH (th ++ te::extra)` by decide_tac >>
  `0 < k - LENGTH th /\ k - LENGTH th < LENGTH (te::extra)` by
    (fs[LENGTH_APPEND] >> decide_tac) >>
  disj2_tac >> asm_rewrite_tac[] >>
  Cases_on `e` >> Cases_on `te` >> gvs[] >>
  `extra <> []` by (strip_tac >> fs[]) >>
  gvs[] >>
  qmatch_asmsub_abbrev_tac `EVERY _ tail_events` >>
  `PRE (k - LENGTH th) < LENGTH tail_events /\ k - LENGTH th <> 0` by decide_tac >>
  simp[EL_APPEND_EQN, EL_CONS] >>
  qpat_assum `EVERY _ tail_events`
    (qspec_then `PRE (k - LENGTH th)` mp_tac o REWRITE_RULE [EVERY_EL]) >>
  asm_rewrite_tac[] >>
  Cases_on `EL (PRE (k - LENGTH th)) tail_events` >> simp[]
QED

Overload inl_splice_quiet[local] =
  ``\e. case e of
          BudgetStep n p i fuel res q =>
            ~lower_event_allocates e /\ ~lower_event_consumes e /\
            ~lower_event_sets_fmp e
        | _ => F``

Triviality inl_splice_path_position:
  inl_splice_recorded_path C C' site root troot h th p tp links ==>
  inl_splice_block_index site p.bp_fn tp.bp_fn
    (p.bp_state.vs_current_bb,p.bp_state.vs_inst_idx)
    (tp.bp_state.vs_current_bb,tp.bp_state.vs_inst_idx)
Proof
  simp[Once inl_splice_recorded_path_cases, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum (qspecl_then [`p`, `tp`] mp_tac) >> simp[]
QED

Triviality inl_splice_pending_records:
  !C C' site root troot h th q tq links.
  inl_splice_recorded_path C C' site root troot h th q tq links ==>
  !n. n < LENGTH h /\ lower_event_allocates (EL n h) /\
      (!j. n < j /\ j < LENGTH h ==> inl_splice_quiet (EL j h)) ==>
    ?tn. tn < LENGTH th /\ lower_event_allocates (EL tn th) /\
      MEM (n,tn) links /\
      (!j. tn < j /\ j < LENGTH th ==> inl_splice_quiet (EL j th)) /\
      case (EL n h,EL tn th) of
        (BudgetStep a p i fuel post next,BudgetStep ta tp ti tfuel tpost tnext) =>
          tp.bp_fn = tq.bp_fn /\ tp.bp_stack = tq.bp_stack /\
          inl_splice_block_index site p.bp_fn tp.bp_fn
            (p.bp_state.vs_current_bb,p.bp_state.vs_inst_idx)
            (tp.bp_state.vs_current_bb,tp.bp_state.vs_inst_idx)
      | _ => F
Proof
  ho_match_mp_tac inl_splice_recorded_path_ind >>
  conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  rename1 `n < LENGTH (h ++ [e])` >>
  Cases_on `n < LENGTH h`
  >- (`inl_splice_quiet e` by
        (first_x_assum (qspec_then `LENGTH h` mp_tac) >> simp[EL_APPEND_EQN]) >>
      `!j. n < j /\ j < LENGTH h ==> inl_splice_quiet (EL j h)` by
        (rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >>
         simp[EL_APPEND_EQN]) >>
      `lower_event_allocates (EL n h)` by fs[EL_APPEND_EQN] >>
      qpat_x_assum `!n. n < LENGTH h /\ _ ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `tn` strip_assume_tac) >>
      Cases_on `e` >> gvs[] >>
      Cases_on `te` >> gvs[] >>
      qexists_tac `tn` >>
      simp[EL_APPEND_EQN, MEM_APPEND] >>
      rpt strip_tac >> Cases_on `j < LENGTH th` >> simp[] >>
      `j = LENGTH th` by decide_tac >> simp[]) >>
  `n = LENGTH h` by fs[] >>
  `lower_event_allocates e` by fs[EL_APPEND_EQN] >>
  Cases_on `e` >> fs[lower_event_allocates_def] >>
  Cases_on `te` >> gvs[] >>
  qexists_tac `LENGTH th` >>
  simp[EL_APPEND_EQN, MEM_APPEND] >>
  metis_tac[]
QED

Triviality inl_splice_unrestored_allocation_origin:
  !C C' site root troot h th q tq links.
    inl_splice_recorded_path C C' site root troot h th q tq links ==>
    !tn. tn < LENGTH th /\ lower_event_allocates (EL tn th) /\
         (!j. tn < j /\ j < LENGTH th ==> ~lower_event_sets_fmp (EL j th)) ==>
      ?n. n < LENGTH h /\ lower_event_allocates (EL n h) /\ MEM (n,tn) links /\
        (!j. n < j /\ j < LENGTH h ==> ~lower_event_sets_fmp (EL j h)) /\
        case (EL n h,EL tn th) of
          (BudgetStep a p i fuel post next,BudgetStep ta tp ti tfuel tpost tnext) =>
            inl_splice_block_index site p.bp_fn tp.bp_fn
              (p.bp_state.vs_current_bb,p.bp_state.vs_inst_idx)
              (tp.bp_state.vs_current_bb,tp.bp_state.vs_inst_idx) /\
            tp.bp_fn =
              (if p.bp_fn = site.site_caller \/
                  (p.bp_fn = site.site_callee /\
                   ?cf rest. p.bp_stack = cf::rest /\ cf.cf_fn = site.site_caller /\
                     cf.cf_state.vs_current_bb = site.site_block.bb_label /\
                     cf.cf_state.vs_inst_idx = site.site_index)
               then site.site_target else p.bp_fn)
        | _ => F
Proof
  ho_match_mp_tac inl_splice_recorded_path_ind >>
  conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  rename1 `tn < LENGTH (th ++ te::extra)` >>
  Cases_on `tn < LENGTH th`
  >- (`~lower_event_sets_fmp te` by
        (`LENGTH th < LENGTH (th ++ te::extra)` by simp[] >>
         `~lower_event_sets_fmp (EL (LENGTH th) (th ++ te::extra))` by res_tac >>
         fs[EL_APPEND_EQN]) >>
      `~lower_event_sets_fmp e` by
        (Cases_on `e` >> Cases_on `te` >> fs[lower_event_sets_fmp_def]) >>
      `!j. tn < j /\ j < LENGTH th ==> ~lower_event_sets_fmp (EL j th)` by
        (gen_tac >> strip_tac >>
         `j < LENGTH (th ++ te::extra)` by (simp[] >> decide_tac) >>
         `~lower_event_sets_fmp (EL j (th ++ te::extra))` by res_tac >>
         gvs[EL_APPEND_EQN]) >>
      qpat_x_assum `!tn. tn < LENGTH th /\ _ ==> _` (qspec_then `tn` mp_tac) >>
      impl_tac >- fs[EL_APPEND_EQN] >> strip_tac >>
      qexists_tac `n` >> simp[EL_APPEND_EQN, MEM_APPEND] >>
      conj_tac
      >- (gen_tac >> strip_tac >> Cases_on `j < LENGTH h`
          >- (simp[] >> res_tac) >>
          `j = LENGTH h` by decide_tac >> gvs[]) >>
      fs[]) >>
  `?j. tn = LENGTH th + j /\ j < LENGTH (te::extra) /\
      lower_event_allocates (EL j (te::extra))` by
    (qexists_tac `tn - LENGTH th` >> fs[EL_APPEND_EQN] >> decide_tac) >>
  `j = 0 /\ lower_event_allocates te` by
    (Cases_on `e` >> Cases_on `te` >> gvs[lower_event_allocates_def] >>
     Cases_on `j` >> gvs[lower_event_allocates_def] >>
     rename1 `lower_event_allocates (EL offset extra)` >>
     fs[EVERY_EL] >>
     qpat_x_assum `!m. m < LENGTH extra ==> _` (qspec_then `offset` mp_tac) >>
     Cases_on `EL offset extra` >> gvs[lower_event_allocates_def]) >>
  `tn = LENGTH th` by simp[] >>
  qpat_assum `!sp dst. MEM (sp,dst) _ ==> _`
    (qspecl_then [`q`,`tq`] (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  Cases_on `te` >> Cases_on `e` >> gvs[lower_event_allocates_def] >>
  qexists_tac `LENGTH h` >> simp[EL_APPEND_EQN, MEM_APPEND, lower_event_allocates_def]
QED

Triviality inl_splice_interior_positions:
  MEM inst (inl_restore_interior opening a mids closing r) /\
  (opening <> closing ==> r <= LENGTH closing.bb_instructions) ==>
  ?bb k. k < LENGTH bb.bb_instructions /\
    inl_restore_inside opening a mids closing r bb k /\
    EL k bb.bb_instructions = inst
Proof
  Cases_on `opening = closing` >>
  simp[inl_restore_interior_def, inl_restore_inside_def, MEM_APPEND,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  simp[MEM_EL, LENGTH_TAKE, LENGTH_DROP, EL_TAKE, EL_DROP, arithmeticTheory.MIN_DEF] >>
  rpt strip_tac >> gvs[]
  >- (qexists_tac `SUC a + n` >> fs[LENGTH_TAKE_EQ, LENGTH_DROP,
       arithmeticTheory.MIN_DEF, EL_TAKE, EL_DROP] >> gvs[] >> decide_tac)
  >- (qexistsl_tac [`opening`, `SUC a + n`] >> fs[EL_DROP] >> decide_tac)
  >- (rename1 `k < LENGTH (EL m mids).bb_instructions` >>
      qexistsl_tac [`EL m mids`, `k`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`closing`, `n`] >> fs[EL_TAKE] >> decide_tac)
QED

Theorem inl_splice_inside_instruction:
  inl_restore_inside opening a mids closing r bb k /\
  k < LENGTH bb.bb_instructions ==>
  MEM (EL k bb.bb_instructions) (inl_restore_interior opening a mids closing r)
Proof
  Cases_on `opening = closing` >>
  simp[inl_restore_inside_def, inl_restore_interior_def, MEM_APPEND, MEM_FLAT,
       MEM_MAP, PULL_EXISTS, DISJ_ASSOC] >>
  rpt strip_tac >> gvs[]
  >- (simp[MEM_EL, LENGTH_TAKE, LENGTH_DROP, arithmeticTheory.MIN_DEF] >>
      qexists_tac `k - SUC a` >>
      simp[EL_TAKE, EL_DROP, LENGTH_TAKE_EQ, LENGTH_DROP, arithmeticTheory.MIN_DEF] >> decide_tac)
  >- (disj1_tac >> disj1_tac >> simp[MEM_EL, LENGTH_DROP] >>
      qexists_tac `k - SUC a` >> simp[EL_DROP] >> decide_tac)
  >- (disj1_tac >> disj2_tac >> metis_tac[EL_MEM, MEM_EL])
  >- (disj2_tac >> simp[MEM_EL, LENGTH_TAKE, arithmeticTheory.MIN_DEF] >>
      qexists_tac `k` >> simp[EL_TAKE, LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF])
QED

Triviality inl_splice_window_member:
  extend_restore_ok bbs opening a mids closing r /\
  inl_restore_inside opening a mids closing r bb k ==> MEM bb bbs
Proof
  Cases_on `opening = closing` >>
  simp[extend_restore_ok_def, LET_THM, inl_restore_inside_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality inl_splice_inside_opcodes:
  extend_restore_ok bbs opening a mids closing r /\
  inl_restore_inside opening a mids closing r bb k /\
  k < LENGTH bb.bb_instructions ==>
  ~MEM (EL k bb.bb_instructions).inst_opcode [DALLOCA; INVOKE; PHI]
Proof
  strip_tac >> drule_all inl_splice_inside_instruction >> strip_tac >>
  fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM, EVERY_MEM] >>
  metis_tac[]
QED

Triviality inl_splice_unique_position:
  wf_function func /\ lookup_block l func.fn_blocks = SOME tb /\
  get_instruction tb k = SOME inst /\ MEM bb func.fn_blocks /\
  j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = inst ==>
  tb = bb /\ l = bb.bb_label /\ k = j
Proof
  strip_tac >>
  `lookup_block bb.bb_label func.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  `get_instruction bb j = SOME inst` by simp[get_instruction_def] >>
  `l = bb.bb_label /\ k = j` by
    (irule inl_distinct_instruction_location >>
     fs[wf_function_def, fn_inst_ids_distinct_def] >> metis_tac[]) >>
  fs[]
QED

Triviality inl_splice_caller_fetch:
  inl_site_layout C C' id ist ist' site /\
  MEM bb site.site_caller.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  ~MEM (EL k bb.bb_instructions).inst_opcode [PHI; INVOKE] /\
  inl_splice_block_index site site.site_caller site.site_target
    (bb.bb_label,k) (l,idx) ==>
  ?tb. lookup_block l site.site_target.fn_blocks = SOME tb /\
    get_instruction tb idx = SOME (EL k bb.bb_instructions)
Proof
  strip_tac >>
  `wf_function site.site_caller` by fs[inl_site_layout_def, LET_THM] >>
  `lookup_block bb.bb_label site.site_caller.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block] >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by
    simp[get_instruction_def] >>
  `bb.bb_label = site.site_block.bb_label ==> k <> site.site_index` by
    (strip_tac >> CCONTR_TAC >> gvs[] >>
     fs[inl_site_layout_def, LET_THM] >> gvs[]) >>
  mp_tac (Q.INST [`l` |-> `bb.bb_label`,
                  `inst` |-> `EL k bb.bb_instructions`]
    (SPEC_ALL inl_site_layout_caller_inst)) >>
  impl_tac >- fs[] >>
  fs[inl_splice_block_index_def] >> rw[] >> gvs[] >> metis_tac[]
QED

Triviality inl_splice_caller_anchor:
  inl_site_layout C C' id ist ist' site /\
  MEM bb site.site_caller.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  ~MEM (EL k bb.bb_instructions).inst_opcode [PHI; INVOKE] /\
  MEM tb site.site_target.fn_blocks /\ tk < LENGTH tb.bb_instructions /\
  EL tk tb.bb_instructions = EL k bb.bb_instructions ==>
  inl_splice_block_index site site.site_caller site.site_target
    (bb.bb_label,k) (tb.bb_label,tk)
Proof
  strip_tac >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  qabbrev_tac `post_split = (bb.bb_label = site.site_block.bb_label /\ site.site_index < k)` >>
  qabbrev_tac `l = if post_split then site.site_return else bb.bb_label` >>
  qabbrev_tac `idx = if post_split then k - SUC site.site_index else k` >>
  `inl_splice_block_index site site.site_caller site.site_target (bb.bb_label,k) (l,idx)` by
    (Cases_on `bb.bb_label = site.site_block.bb_label /\ site.site_index < k` >>
     simp[inl_splice_block_index_def, Abbr `post_split`, Abbr `l`, Abbr `idx`]) >>
  drule_all inl_splice_caller_fetch >> strip_tac >>
  drule_all inl_splice_unique_position >> strip_tac >> gvs[]
QED

Triviality inl_splice_caller_window:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\
  extend_restore_ok site.site_caller.fn_blocks opening a mids closing r /\
  inl_restore_inside opening a mids closing r bb k /\ k < LENGTH bb.bb_instructions /\
  inl_splice_block_index site site.site_caller site.site_target
    (bb.bb_label,k) (cl,ck) ==>
  ?topening ta tmids tclosing tr tb.
    extend_restore_ok site.site_target.fn_blocks topening ta tmids tclosing tr /\
    inl_splice_block_index site site.site_caller site.site_target
      (opening.bb_label,a) (topening.bb_label,ta) /\
    inl_splice_block_index site site.site_caller site.site_target
      (closing.bb_label,r) (tclosing.bb_label,tr) /\
    lookup_block cl site.site_target.fn_blocks = SOME tb /\
    ck < LENGTH tb.bb_instructions /\ inl_restore_inside topening ta tmids tclosing tr tb ck
Proof
  strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  drule_all inl_restore_splice_caller_window >> strip_tac >>
  `MEM opening site.site_caller.fn_blocks /\ MEM closing site.site_caller.fn_blocks /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  `MEM topening site.site_target.fn_blocks /\ MEM tclosing site.site_target.fn_blocks /\
   ta < LENGTH topening.bb_instructions /\ tr < LENGTH tclosing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `inl_splice_block_index site site.site_caller site.site_target
      (opening.bb_label,a) (topening.bb_label,ta) /\
   inl_splice_block_index site site.site_caller site.site_target
      (closing.bb_label,r) (tclosing.bb_label,tr)` by
    (conj_tac >> irule inl_splice_caller_anchor >> simp[] >> metis_tac[]) >>
  drule_all inl_splice_inside_instruction >> strip_tac >>
  drule_all inl_splice_inside_opcodes >> strip_tac >>
  `MEM bb site.site_caller.fn_blocks` by metis_tac[inl_splice_window_member] >>
  `~MEM (EL k bb.bb_instructions).inst_opcode [PHI; INVOKE]` by fs[] >>
  drule_all inl_splice_caller_fetch >> strip_tac >>
  `r < LENGTH closing.bb_instructions /\ tr < LENGTH tclosing.bb_instructions` by simp[] >>
  `?cb j. j < LENGTH cb.bb_instructions /\
    inl_restore_inside topening ta tmids tclosing tr cb j /\
    EL j cb.bb_instructions = EL k bb.bb_instructions` by
    (irule inl_splice_interior_positions >> simp[] >> decide_tac) >>
  `MEM cb site.site_target.fn_blocks` by metis_tac[inl_splice_window_member] >>
  drule_all inl_splice_unique_position >> strip_tac >>
  qexistsl_tac [`topening`, `ta`, `tmids`, `tclosing`, `tr`, `tb`] >> fs[]
QED

Overload inl_splice_ordinary[local] =
  ``\i. ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP``

Overload inl_splice_fields[local] =
  ``\site i. inline_inst_fields
    (clone_instruction site.site_prefix (fn_labels site.site_callee) i)``

Triviality inl_splice_clone_suffix:
  inl_site_layout C C' id ist ist' site /\
  MEM bb site.site_callee.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  EVERY inl_splice_ordinary (DROP k bb.bb_instructions) ==>
  ?tb. lookup_block (STRCAT site.site_prefix bb.bb_label) site.site_target.fn_blocks = SOME tb /\
    MAP inline_inst_fields (DROP k tb.bb_instructions) =
    MAP (inl_splice_fields site) (DROP k bb.bb_instructions)
Proof
  strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  `lookup_block bb.bb_label site.site_callee.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block] >>
  `get_instruction bb k = SOME (EL k bb.bb_instructions)` by simp[get_instruction_def] >>
  `bb_well_formed bb /\ MEM bb.bb_label (fn_labels site.site_callee)` by
    (fs[wf_function_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions /\
    (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `DROP k bb.bb_instructions = EL k bb.bb_instructions :: DROP (SUC k) bb.bb_instructions` by
    metis_tac[DROP_BY_DROP_SUC] >>
  `inl_splice_ordinary (EL k bb.bb_instructions) /\
    EVERY inl_splice_ordinary (DROP (SUC k) bb.bb_instructions)` by
    fs[] >>
  `!args outs label n.
    rewrite_inline_insts args outs label
      (MAP (clone_instruction site.site_prefix (fn_labels site.site_callee))
        (DROP (SUC k) bb.bb_instructions)) n =
    (MAP (clone_instruction site.site_prefix (fn_labels site.site_callee))
       (DROP (SUC k) bb.bb_instructions),n)` by
    (rpt gen_tac >> irule inl_restore_interior_rewrite >>
     fs[EVERY_MAP, clone_instruction_def]) >>
  mp_tac (Q.INST [`caller` |-> `site.site_caller`, `callee` |-> `site.site_callee`,
                  `source` |-> `site.site_block`, `fn'` |-> `site.site_target`,
                  `site_id` |-> `id`, `i` |-> `site.site_index`, `lbl` |-> `bb.bb_label`,
                  `cb` |-> `bb`, `p` |-> `site.site_prefix`, `r` |-> `site.site_return`,
                  `inst` |-> `EL k bb.bb_instructions`]
    (SPEC_ALL inl_site_clone_rewrite)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[rewrite_inline_inst_def, clone_instruction_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Triviality inl_splice_clone_interval:
  inl_site_layout C C' id ist ist' site /\
  MEM bb site.site_callee.fn_blocks /\ lo < hi /\ hi <= LENGTH bb.bb_instructions /\
  (!k. lo <= k /\ k < hi ==> inl_splice_ordinary (EL k bb.bb_instructions)) ==>
  ?tb. lookup_block (STRCAT site.site_prefix bb.bb_label) site.site_target.fn_blocks = SOME tb /\
    hi <= LENGTH tb.bb_instructions /\
    !k. lo <= k /\ k < hi ==>
      inline_inst_fields (EL k tb.bb_instructions) =
      inl_splice_fields site (EL k bb.bb_instructions)
Proof
  strip_tac >>
  `lookup_block bb.bb_label site.site_callee.fn_blocks = SOME bb` by
    (irule wf_lookup_block >> fs[inl_site_layout_def, LET_THM]) >>
  `!k. lo <= k /\ k < hi ==>
    ?tb j. lookup_block (STRCAT site.site_prefix bb.bb_label) site.site_target.fn_blocks = SOME tb /\
      get_instruction tb k = SOME j /\
      inline_inst_fields j = inl_splice_fields site (EL k bb.bb_instructions)` by
    (rpt strip_tac >>
     `k < LENGTH bb.bb_instructions` by decide_tac >>
     `get_instruction bb k = SOME (EL k bb.bb_instructions)` by simp[get_instruction_def] >>
     `inl_splice_ordinary (EL k bb.bb_instructions)` by
       (first_x_assum irule >> simp[]) >> fs[] >>
     drule_all inl_site_layout_clone_inst >> metis_tac[]) >>
  qpat_assum `!k. _ ==> ?tb j. _` (qspec_then `PRE hi` mp_tac) >>
  impl_tac >- decide_tac >>
  strip_tac >> qexists_tac `tb` >>
  fs[get_instruction_def, AllCaseEqs()]
QED

Triviality inl_splice_recorded_steps:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    !n m p i fuel res next. n < LENGTH h /\ EL n h = BudgetStep m p i fuel res next ==>
      m = n /\ ?post. res = OK post
Proof
  ho_match_mp_tac lower_budget_path_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[EL_APPEND_EQN] >>
  rename1 `n < LENGTH h + 1` >>
  `n < LENGTH h \/ n = LENGTH h` by decide_tac >>
  pop_assum strip_assume_tac >> gvs[] >> metis_tac[]
QED

Triviality inl_splice_target_pending:
  lower_budget_path F (D,lo,explicit,C) root h marks q /\
  lower_history_pairs h pair /\ n < LENGTH h /\ lower_event_allocates (EL n h) /\
  (!j. n < j /\ j < LENGTH h ==> inl_splice_quiet (EL j h)) /\
  (!i. active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA) ==>
  lower_history_restore_pending h q n /\ pair n = LENGTH h
Proof
  strip_tac >> conj_tac
  >- (simp[lower_history_restore_pending_def] >>
      rpt strip_tac >>
      qpat_x_assum `!j. _ ==> inl_splice_quiet _` (qspec_then `j` mp_tac) >> simp[] >>
      Cases_on `EL j h` >> simp[] >> strip_tac >>
      drule inl_splice_recorded_steps >>
      disch_then drule_all >> metis_tac[]) >>
  qpat_assum `lower_history_pairs h pair`
    (mp_tac o hd o CONJUNCTS o REWRITE_RULE [lower_history_pairs_def]) >>
  disch_then (qspec_then `n` mp_tac) >> simp[] >> strip_tac
  >- (qpat_x_assum `!j. _ ==> inl_splice_quiet _` (qspec_then `pair n` mp_tac) >>
      simp[] >> Cases_on `EL (pair n) h` >> simp[]) >>
  fs[lower_history_restored_def] >>
  qpat_x_assum `!j. _ ==> inl_splice_quiet _` (qspec_then `pair n` mp_tac) >>
  simp[lower_event_sets_fmp_def]
QED

Triviality inl_splice_clone_slice:
  lo <= hi /\ hi <= LENGTH xs /\ hi <= LENGTH ys /\
  (!k. lo <= k /\ k < hi ==> left (EL k xs) = right (EL k ys)) ==>
  MAP left (TAKE (hi - lo) (DROP lo xs)) =
  MAP right (TAKE (hi - lo) (DROP lo ys))
Proof
  strip_tac >> simp[LIST_EQ_REWRITE, LENGTH_TAKE_EQ, LENGTH_DROP, arithmeticTheory.MIN_DEF] >>
  rpt strip_tac >>
  rename1 `n < hi - lo` >>
  `n < hi - lo /\ lo + n < hi /\ lo <= lo + n` by decide_tac >>
  simp[EL_MAP, EL_TAKE, EL_DROP, LENGTH_TAKE_EQ, LENGTH_DROP, ADD_COMM] >>
  first_x_assum (qspec_then `lo + n` mp_tac) >> simp[ADD_COMM]
QED

Triviality inl_splice_clone_middle_blocks:
  !mids tmids.
    inl_site_layout C C' id ist ist' site /\
    EVERY (\bb. MEM bb site.site_callee.fn_blocks /\
      EVERY inl_splice_ordinary bb.bb_instructions) mids /\
    EVERY (\tb. MEM tb site.site_target.fn_blocks) tmids /\
    MAP (\tb. tb.bb_label) tmids = MAP (\bb. STRCAT site.site_prefix bb.bb_label) mids ==>
    MAP inline_inst_fields (FLAT (MAP (\tb. tb.bb_instructions) tmids)) =
    MAP (inl_splice_fields site) (FLAT (MAP (\bb. bb.bb_instructions) mids))
Proof
  Induct_on `mids` >> Cases_on `tmids` >> simp[] >> rpt strip_tac >> fs[] >>
  rename1 `MEM bb site.site_callee.fn_blocks` >>
  rename1 `MEM tb site.site_target.fn_blocks` >>
  `wf_function site.site_callee /\ wf_function site.site_target` by
    fs[inl_site_layout_def, LET_THM] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `0 < LENGTH bb.bb_instructions` by (Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def]) >>
  mp_tac (Q.INST [`k` |-> `0`] (SPEC_ALL inl_splice_clone_suffix)) >>
  impl_tac >- simp[] >> simp[] >> strip_tac >>
  `lookup_block tb.bb_label site.site_target.fn_blocks = SOME tb` by
    metis_tac[wf_lookup_block] >>
  gvs[]
QED

Triviality inl_splice_window_code:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  MEM topening dst.fn_blocks /\ MEM tclosing dst.fn_blocks /\
  EVERY (\bb. MEM bb dst.fn_blocks) tmids /\
  a < LENGTH topening.bb_instructions /\ r < LENGTH tclosing.bb_instructions /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) dst.fn_blocks /\
  (if topening = tclosing then tmids = [] /\ a < r
   else inl_restore_cfg_region dst.fn_blocks topening tmids tclosing) /\
  inline_inst_fields (EL a topening.bb_instructions) = inl_splice_fields site (EL a opening.bb_instructions) /\
  inline_inst_fields (EL r tclosing.bb_instructions) = inl_splice_fields site (EL r closing.bb_instructions) /\
  MAP inline_inst_fields (inl_restore_interior topening a tmids tclosing r) =
  MAP (inl_splice_fields site) (inl_restore_interior opening a mids closing r) ==>
  extend_restore_ok dst.fn_blocks topening a tmids tclosing r
Proof
  strip_tac >>
  mp_tac (Q.INST [`bbs` |-> `dst.fn_blocks`, `opening` |-> `topening`,
    `closing` |-> `tclosing`, `mids` |-> `tmids`] (SPEC_ALL inl_restore_window_cfg)) >>
  impl_tac >- simp[] >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  `?v. (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL a opening.bb_instructions).inst_outputs = [v] /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP /\
    (EL r closing.bb_instructions).inst_operands = [Var v] /\
    EVERY (\i. ~MEM v i.inst_outputs /\ ~MEM i.inst_opcode
      [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
       INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI])
      (inl_restore_interior opening a mids closing r)` by
    fs[extend_restore_ok_def, inl_restore_interior_def, LET_THM] >>
  `(EL a topening.bb_instructions).inst_opcode = DALLOCA /\
   (EL a topening.bb_instructions).inst_outputs = [STRCAT site.site_prefix v] /\
   (EL r tclosing.bb_instructions).inst_opcode = SETFMP /\
   (EL r tclosing.bb_instructions).inst_operands = [Var (STRCAT site.site_prefix v)]` by
    fs[inline_inst_fields_def, clone_instruction_def, clone_operand_def] >>
  qexists_tac `STRCAT site.site_prefix v` >> asm_rewrite_tac[] >>
  simp_tac bool_ss [EVERY_MEM] >> rpt gen_tac >> disch_tac >>
  `MEM (inline_inst_fields i)
      (MAP inline_inst_fields (inl_restore_interior topening a tmids tclosing r))` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  `MEM (inline_inst_fields i)
      (MAP (inl_splice_fields site) (inl_restore_interior opening a mids closing r))` by
    metis_tac[] >>
  pop_assum (mp_tac o REWRITE_RULE [MEM_MAP]) >>
  disch_then (qx_choose_then `src_inst` strip_assume_tac) >>
  qpat_x_assum `inline_inst_fields i = _`
    (REWRITE_TAC o CONJUNCTS o SIMP_RULE (srw_ss()) [inline_inst_fields_def, clone_instruction_def]) >>
  qpat_assum `EVERY _ (inl_restore_interior opening a mids closing r)`
    ((qspec_then `src_inst` mp_tac) o REWRITE_RULE [EVERY_MEM]) >>
  simp[MEM_MAP, stringTheory.STRCAT_11]
QED

Triviality inl_splice_target_block_shape:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist ==>
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) site.site_target.fn_blocks
Proof
  strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  fs[EVERY_MEM, wf_function_def, fn_inst_wf_def] >> rpt strip_tac >>
  `bb_well_formed bb` by metis_tac[] >> simp[] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by
    (qpat_assum `bb_well_formed bb` (mp_tac o REWRITE_RULE [bb_well_formed_def]) >>
     metis_tac[LAST_MEM]) >>
  `MEM (LAST bb.bb_instructions) (fn_insts site.site_target)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  irule inl_restore_targets_label_positions >> conj_tac >- metis_tac[] >>
  irule simplifyCfgShapeCoreTheory.label_positions_ok_scfg_label_positions >>
  fs[inst_shape_ok_def]
QED

Triviality inl_splice_clone_same_block:
  inl_site_layout C C' id ist ist' site /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) site.site_target.fn_blocks /\
  canonical_param_prefix site.site_callee /\
  extend_restore_ok site.site_callee.fn_blocks bb a [] bb r ==>
  ?tb. lookup_block (STRCAT site.site_prefix bb.bb_label) site.site_target.fn_blocks = SOME tb /\
    extend_restore_ok site.site_target.fn_blocks tb a [] tb r
Proof
  strip_tac >>
  drule_all inl_restore_window_interior_ordinary >>
  simp[inl_restore_interior_def, EVERY_EL, LENGTH_TAKE_EQ, LENGTH_DROP,
       arithmeticTheory.MIN_DEF] >> strip_tac >>
  `a < r /\ r < LENGTH bb.bb_instructions /\ MEM bb site.site_callee.fn_blocks /\
    (EL a bb.bb_instructions).inst_opcode = DALLOCA /\
    (EL r bb.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  `!k. a <= k /\ k < SUC r ==> inl_splice_ordinary (EL k bb.bb_instructions)` by
    (rpt strip_tac >>
     Cases_on `k = a \/ k = r` >> gvs[is_param_opcode_def] >>
     first_x_assum (qspec_then `k - SUC a` mp_tac) >>
     `k - SUC a < r - SUC a /\ k - SUC a < LENGTH bb.bb_instructions - SUC a /\
       k - SUC a + SUC a = k` by decide_tac >>
     simp[EL_TAKE, EL_DROP, LENGTH_TAKE_EQ, LENGTH_DROP, arithmeticTheory.MIN_DEF]) >>
  mp_tac (Q.INST [`lo` |-> `a`, `hi` |-> `SUC r`] (SPEC_ALL inl_splice_clone_interval)) >>
  impl_tac >- simp[] >> strip_tac >>
  qexists_tac `tb` >> simp[] >>
  `MEM tb site.site_target.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `a < LENGTH tb.bb_instructions /\ r < LENGTH tb.bb_instructions` by decide_tac >>
  `inline_inst_fields (EL a tb.bb_instructions) = inl_splice_fields site (EL a bb.bb_instructions) /\
   inline_inst_fields (EL r tb.bb_instructions) = inl_splice_fields site (EL r bb.bb_instructions)` by
    (conj_tac >> first_x_assum irule >> simp[]) >>
  `MAP inline_inst_fields (TAKE (r - SUC a) (DROP (SUC a) tb.bb_instructions)) =
    MAP (inl_splice_fields site) (TAKE (r - SUC a) (DROP (SUC a) bb.bb_instructions))` by
    (irule inl_splice_clone_slice >> simp[] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac) >>
  mp_tac (Q.INST [`fn` |-> `site.site_callee`, `dst` |-> `site.site_target`,
    `opening` |-> `bb`, `closing` |-> `bb`, `mids` |-> `[]:basic_block list`,
    `topening` |-> `tb`, `tclosing` |-> `tb`, `tmids` |-> `[]:basic_block list`]
    (SPEC_ALL inl_splice_window_code)) >>
  simp[inl_restore_interior_def]
QED

Triviality inl_splice_clone_open_tail:
  inl_site_layout C C' id ist ist' site /\
  lookup_block (STRCAT site.site_prefix bb.bb_label) site.site_target.fn_blocks = SOME tb /\
  MEM bb site.site_callee.fn_blocks /\ a < LENGTH bb.bb_instructions /\
  inl_splice_ordinary (EL a bb.bb_instructions) /\
  EVERY inl_splice_ordinary (DROP (SUC a) bb.bb_instructions) ==>
  a < LENGTH tb.bb_instructions /\
  inline_inst_fields (EL a tb.bb_instructions) = inl_splice_fields site (EL a bb.bb_instructions) /\
  MAP inline_inst_fields (DROP (SUC a) tb.bb_instructions) =
  MAP (inl_splice_fields site) (DROP (SUC a) bb.bb_instructions)
Proof
  strip_tac >>
  `DROP a bb.bb_instructions = EL a bb.bb_instructions :: DROP (SUC a) bb.bb_instructions` by
    metis_tac[DROP_BY_DROP_SUC] >>
  `EVERY inl_splice_ordinary (DROP a bb.bb_instructions)` by simp[] >>
  drule_all inl_splice_clone_suffix >> strip_tac >> gvs[] >>
  `a < LENGTH tb.bb_instructions` by
    (qpat_assum `MAP inline_inst_fields (DROP a tb.bb_instructions) = _`
       (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  `DROP a tb.bb_instructions = EL a tb.bb_instructions :: DROP (SUC a) tb.bb_instructions` by
    metis_tac[DROP_BY_DROP_SUC] >>
  fs[]
QED

Triviality inl_splice_clone_multiblock:
  inl_site_layout C C' id ist ist' site /\
  canonical_param_prefix site.site_callee /\
  EVERY (\bb. bb_well_formed bb /\ extend_window_targets (LAST bb.bb_instructions) =
    get_successors (LAST bb.bb_instructions)) site.site_target.fn_blocks /\
  extend_restore_ok site.site_callee.fn_blocks opening a mids closing r /\
  opening <> closing /\ topening <> tclosing /\
  extend_restore_ok site.site_target.fn_blocks topening ta tmids tclosing tr /\
  topening.bb_label = STRCAT site.site_prefix opening.bb_label /\
  tclosing.bb_label = STRCAT site.site_prefix closing.bb_label /\
  MAP (\bb. bb.bb_label) tmids = MAP (\bb. STRCAT site.site_prefix bb.bb_label) mids ==>
  extend_restore_ok site.site_target.fn_blocks topening a tmids tclosing r
Proof
  strip_tac >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  `MEM topening site.site_target.fn_blocks /\ MEM tclosing site.site_target.fn_blocks /\
   EVERY (\bb. MEM bb site.site_target.fn_blocks) tmids /\
   ta < LENGTH topening.bb_instructions /\ tr < LENGTH tclosing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `inl_restore_cfg_region site.site_target.fn_blocks topening tmids tclosing` by
    (mp_tac (Q.INST [`bbs` |-> `site.site_target.fn_blocks`, `opening` |-> `topening`,
       `closing` |-> `tclosing`, `mids` |-> `tmids`, `a` |-> `ta`, `r` |-> `tr`]
       (SPEC_ALL inl_restore_window_cfg)) >> simp[] >> strip_tac >> simp[]) >>
  `lookup_block (STRCAT site.site_prefix opening.bb_label) site.site_target.fn_blocks = SOME topening /\
   lookup_block (STRCAT site.site_prefix closing.bb_label) site.site_target.fn_blocks = SOME tclosing` by
    metis_tac[wf_lookup_block] >>
  `MEM opening site.site_callee.fn_blocks /\ MEM closing site.site_callee.fn_blocks /\
   EVERY (\bb. MEM bb site.site_callee.fn_blocks) mids /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  drule_all inl_restore_window_interior_ordinary >>
  simp[inl_restore_interior_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP] >> strip_tac >>
  `inl_splice_ordinary (EL a opening.bb_instructions)` by simp[is_param_opcode_def] >>
  drule_all inl_splice_clone_open_tail >> strip_tac >>
  `!k. 0 <= k /\ k < SUC r ==> inl_splice_ordinary (EL k closing.bb_instructions)` by
    (gen_tac >> strip_tac >> Cases_on `k = r` >> gvs[is_param_opcode_def] >>
     `k < r` by decide_tac >>
     qpat_assum `EVERY inl_splice_ordinary (TAKE r closing.bb_instructions)`
       (mp_tac o Q.SPEC `k` o REWRITE_RULE [EVERY_EL]) >>
     simp[LENGTH_TAKE_EQ, EL_TAKE, arithmeticTheory.MIN_DEF]) >>
  mp_tac (Q.INST [`bb` |-> `closing`, `lo` |-> `0`, `hi` |-> `SUC r`]
    (SPEC_ALL inl_splice_clone_interval)) >>
  impl_tac >- simp[] >> simp[] >> strip_tac >> gvs[] >>
  `MAP inline_inst_fields (TAKE r tclosing.bb_instructions) =
    MAP (inl_splice_fields site) (TAKE r closing.bb_instructions)` by
    (`MAP inline_inst_fields (TAKE (r - 0) (DROP 0 tclosing.bb_instructions)) =
       MAP (inl_splice_fields site) (TAKE (r - 0) (DROP 0 closing.bb_instructions))`
       suffices_by simp[] >>
     irule inl_splice_clone_slice >> simp[] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `EVERY (\bb. MEM bb site.site_callee.fn_blocks /\ EVERY inl_splice_ordinary bb.bb_instructions) mids` by
    simp[EVERY_CONJ] >>
  drule_all inl_splice_clone_middle_blocks >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `site.site_callee`, `dst` |-> `site.site_target`]
    (SPEC_ALL inl_splice_window_code)) >>
  simp[inl_restore_interior_def, MAP_APPEND]
QED

Triviality inl_splice_clone_window:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ extend_restore_ok site.site_callee.fn_blocks opening a mids closing r ==>
  ?topening tmids tclosing.
    extend_restore_ok site.site_target.fn_blocks topening a tmids tclosing r /\
    topening.bb_label = STRCAT site.site_prefix opening.bb_label /\
    tclosing.bb_label = STRCAT site.site_prefix closing.bb_label /\
    MAP (\bb. bb.bb_label) tmids = MAP (\bb. STRCAT site.site_prefix bb.bb_label) mids
Proof
  strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  `canonical_param_prefix site.site_callee` by
    (qpat_x_assum `inliner_shape_ok C`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inliner_shape_ok_def, LET_THM, EVERY_MEM]) >>
     res_tac) >>
  drule_all inl_splice_target_block_shape >> strip_tac >>
  Cases_on `opening = closing`
  >- (`mids = []` by fs[extend_restore_ok_def, LET_THM] >> gvs[] >>
      drule_all inl_splice_clone_same_block >> strip_tac >>
      qexistsl_tac [`tb`, `tb`] >> simp[] >> metis_tac[lookup_block_label]) >>
  drule_all inl_restore_splice_callee_window >> strip_tac >>
  `topening <> tclosing` by
    (`MEM opening site.site_callee.fn_blocks /\ MEM closing site.site_callee.fn_blocks` by
       fs[extend_restore_ok_def, LET_THM] >>
     fs[wf_function_def] >>
     metis_tac[stringTheory.STRCAT_11, makeSsaCurrentCfgTheory.distinct_labels_same_block]) >>
  qexistsl_tac [`topening`, `tmids`, `tclosing`] >> simp[] >>
  mp_tac (Q.INST [`ta` |-> `ta`, `tr` |-> `tr`]
    (SPEC_ALL inl_splice_clone_multiblock)) >> simp[]
QED

Triviality inl_splice_block_lookup:
  wf_function func /\ MEM bb func.fn_blocks /\ MEM tb func.fn_blocks ==>
  (bb.bb_label = tb.bb_label <=> bb = tb)
Proof
  metis_tac[wf_lookup_block, optionTheory.SOME_11]
QED

Triviality inl_splice_clone_inside:
  wf_function src /\ wf_function dst /\
  extend_restore_ok src.fn_blocks opening a mids closing r /\
  extend_restore_ok dst.fn_blocks topening a tmids tclosing r /\
  topening.bb_label = STRCAT prefix opening.bb_label /\
  tclosing.bb_label = STRCAT prefix closing.bb_label /\
  MAP (\bb. bb.bb_label) tmids = MAP (\bb. STRCAT prefix bb.bb_label) mids /\
  inl_restore_inside opening a mids closing r bb k /\ MEM tb dst.fn_blocks /\
  tb.bb_label = STRCAT prefix bb.bb_label ==>
  inl_restore_inside topening a tmids tclosing r tb k
Proof
  strip_tac >>
  `MEM bb src.fn_blocks` by metis_tac[inl_splice_window_member] >>
  `MEM opening src.fn_blocks /\ MEM closing src.fn_blocks /\
   MEM topening dst.fn_blocks /\ MEM tclosing dst.fn_blocks /\
   EVERY (\bb. MEM bb dst.fn_blocks) tmids` by fs[extend_restore_ok_def, LET_THM] >>
  `(topening = tclosing <=> opening = closing) /\
    (tb = topening <=> bb = opening) /\ (tb = tclosing <=> bb = closing)` by
    metis_tac[inl_splice_block_lookup, stringTheory.STRCAT_11] >>
  `MEM bb mids ==> MEM tb tmids` by
    (strip_tac >>
     `MEM (STRCAT prefix bb.bb_label) (MAP (\bb. STRCAT prefix bb.bb_label) mids)` by
       (simp[MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
     `MEM tb.bb_label (MAP (\bb. bb.bb_label) tmids)` by simp[] >>
     qpat_x_assum `MEM _ (MAP (\bb. bb.bb_label) tmids)`
       (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
     fs[EVERY_MEM] >> metis_tac[inl_splice_block_lookup]) >>
  Cases_on `opening = closing` >> fs[inl_restore_inside_def] >> metis_tac[]
QED

Triviality inl_splice_aligned_window:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ wf_function src /\ wf_function dst /\
  extend_restore_ok src.fn_blocks opening a mids closing r /\
  inl_restore_inside opening a mids closing r bb k /\ k < LENGTH bb.bb_instructions /\
  inl_splice_block_index site src dst (bb.bb_label,k) (cl,ck) /\
  lookup_block cl dst.fn_blocks = SOME tb /\ ck < LENGTH tb.bb_instructions ==>
  ?topening ta tmids tclosing tr.
    extend_restore_ok dst.fn_blocks topening ta tmids tclosing tr /\
    inl_splice_block_index site src dst (opening.bb_label,a) (topening.bb_label,ta) /\
    inl_splice_block_index site src dst (closing.bb_label,r) (tclosing.bb_label,tr) /\
    inl_restore_inside topening ta tmids tclosing tr tb ck
Proof
  strip_tac >> Cases_on `src = site.site_caller`
  >- (`dst = site.site_target` by fs[inl_splice_block_index_def] >>
      gvs[] >> drule_all inl_splice_caller_window >>
      strip_tac >> gvs[] >> metis_tac[]) >>
  Cases_on `src = site.site_callee /\ dst = site.site_target`
  >- (gvs[] >>
      drule_all inl_splice_clone_window >> strip_tac >>
      qexistsl_tac [`topening`, `a`, `tmids`, `tclosing`, `r`] >>
      fs[inl_splice_block_index_def] >>
      `MEM tb site.site_target.fn_blocks /\
        tb.bb_label = STRCAT site.site_prefix bb.bb_label` by
        metis_tac[lookup_block_MEM, lookup_block_label] >>
      mp_tac (Q.INST [`src` |-> `site.site_callee`, `dst` |-> `site.site_target`,
        `bb` |-> `bb`, `opening` |-> `opening`, `mids` |-> `mids`, `closing` |-> `closing`,
        `prefix` |-> `site.site_prefix`] (SPEC_ALL inl_splice_clone_inside)) >>
      simp[]) >>
  gvs[inl_splice_block_index_def] >>
  `MEM bb dst.fn_blocks` by metis_tac[inl_splice_window_member] >>
  `tb = bb` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
  qexistsl_tac [`opening`, `a`, `mids`, `closing`, `r`] >> simp[] >> metis_tac[]
QED

Triviality inl_splice_root_member:
  !C C' site root troot h th q tq links.
    inl_splice_recorded_path C C' site root troot h th q tq links ==>
    MEM root.bp_fn C.ctx_functions
Proof
  ho_match_mp_tac inl_splice_recorded_path_ind >>
  simp[PULL_EXISTS] >> metis_tac[venomInstTheory.lookup_function_MEM]
QED

Theorem inl_splice_recorded_copy_cut:
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  lower_budget_path F (D',lo',explicit',C') troot actual amarks u /\
  troot.bp_stack = [] /\ MEM troot.bp_fn C'.ctx_functions /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  LENGTH actual < LENGTH th /\ active_inst u.bp_fn i u.bp_state /\
  EL (LENGTH actual) th = BudgetStep m v j fuel res w /\
  MEM j.inst_opcode [ASSIGN; JMP] ==>
  MEM i.inst_opcode [ASSIGN; JMP]
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `EL (LENGTH actual) th = BudgetStep m v j fuel res w` >>
  qpat_assum `lower_budget_path F _ troot th _ _`
    (mp_tac o MATCH_MP (SPEC_ALL inl_splice_recorded_steps)) >>
  disch_then (qspecl_then [`LENGTH (actual:lower_budget_event list)`,`m`,`v`,`j`,
    `fuel`,`res`,`w`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then strip_assume_tac >>
  rename1 `res = OK post` >>
  `EL (LENGTH actual) th = BudgetStep (LENGTH actual) v j fuel (OK post) w` by metis_tac[] >>
  drule_all lower_budget_path_at_base_step >> strip_tac >>
  `LENGTH (TAKE (LENGTH (actual:lower_budget_event list)) th) = LENGTH actual` by
    simp[LENGTH_TAKE] >>
  `v = u` by
    (rename1 `lower_budget_path F (D,lo,explicit,C') troot (TAKE _ th) mk v` >>
     mp_tac (Q.SPECL [`F`,`F`,`D`,`lo`,`explicit`,`D'`,`lo'`,`explicit'`,
       `C'`,`troot`,`TAKE (LENGTH (actual:lower_budget_event list)) th`,
       `mk`,`v`,`actual`,`amarks`,`u`]
       lower_budget_path_cursor_sync) >>
     asm_rewrite_tac[] >> simp[]) >>
  `MEM u.bp_fn C'.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
  `i = j` by
    (fs[] >> metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup,
                       optionTheory.SOME_11]) >>
  fs[]
QED

Theorem inl_splice_align_recorded_cut:
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  lower_budget_path F (D',lo',explicit',C') troot actual amarks u /\
  troot.bp_stack = [] /\ MEM troot.bp_fn C'.ctx_functions /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  LENGTH actual <= LENGTH th /\ active_inst u.bp_fn i u.bp_state ==>
  (?h0 th0 p ls.
     inl_splice_recorded_path C C' site root troot h0 th0 p u ls /\
     IS_PREFIX h h0 /\ IS_PREFIX th th0 /\ LENGTH th0 = LENGTH actual) \/
  MEM i.inst_opcode [ASSIGN; JMP]
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inl_splice_recorded_cut >>
  disch_then (qspec_then `LENGTH (actual:lower_budget_event list)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then strip_assume_tac
  >- (disj1_tac >>
      rename1 `inl_splice_recorded_path C C' site root troot h0 th0 p v ls` >>
      `v = u` by
        (qpat_assum `inl_splice_recorded_path C C' site root troot h0 th0 p v ls`
           (strip_assume_tac o ONCE_REWRITE_RULE [inl_splice_recorded_path_cases])
         >- (gvs[] >>
             qpat_assum `lower_budget_path F _ _ [] _ _`
               (mp_tac o ONCE_REWRITE_RULE [lower_budget_path_cases]) >>
             simp[GSYM SNOC_APPEND, NOT_SNOC_NIL] >> strip_tac >> simp[]) >>
         qpat_assum `th0 = _` (fn th =>
           qpat_assum `lower_budget_path F (_,_,_,C') troot _ _ v`
             (mp_tac o PURE_REWRITE_RULE [GSYM th])) >>
         rename1 `lower_budget_path F (D0,lo0,explicit0,C') troot _ mk v` >>
         disch_tac >>
         mp_tac (Q.SPECL [`F`,`F`,`D0`,`lo0`,`explicit0`,`D'`,`lo'`,`explicit'`,
           `C'`,`troot`,`th0`,`mk`,`v`,`actual`,`amarks`,`u`]
           lower_budget_path_cursor_sync) >>
         asm_rewrite_tac[] >> simp[]) >>
      qexistsl_tac [`h0`,`th0`,`p`,`ls`] >> fs[]) >>
  disj2_tac >>
  drule_all_then ACCEPT_TAC inl_splice_recorded_copy_cut
QED

Triviality inl_splice_cursor_wf:
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  inl_site_layout C C' id ist ist' site /\ EVERY wf_function C.ctx_functions /\
  lower_budget_path F (D,lo,explicit,C) root h marks q /\ root.bp_stack = [] ==>
  wf_function q.bp_fn /\ wf_function tq.bp_fn
Proof
  strip_tac >> drule inl_splice_root_member >> strip_tac >>
  drule_all lower_budget_path_current_fn_mem >> strip_tac >>
  `wf_function q.bp_fn` by fs[EVERY_MEM] >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  drule inl_splice_path_position >> simp[inl_splice_block_index_def] >>
  rpt IF_CASES_TAC >> simp[]
QED

Triviality inl_splice_allocation_link:
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  lower_history_restore_pending h q n /\
  EL n h = BudgetStep n p i fuel (OK post) next ==>
  ?tn tp ti tfuel tpost tnext.
    tn < LENGTH th /\ lower_event_allocates (EL tn th) /\
    MEM (n,tn) links /\
    (!j. tn < j /\ j < LENGTH th ==> inl_splice_quiet (EL j th)) /\
    EL tn th = BudgetStep tn tp ti tfuel (OK tpost) tnext /\
    tp.bp_fn = tq.bp_fn /\ tp.bp_stack = tq.bp_stack /\
    inl_splice_block_index site p.bp_fn tp.bp_fn
      (p.bp_state.vs_current_bb,p.bp_state.vs_inst_idx)
      (tp.bp_state.vs_current_bb,tp.bp_state.vs_inst_idx)
Proof
  strip_tac >>
  qpat_assum `lower_history_restore_pending h q n`
    (strip_assume_tac o REWRITE_RULE [lower_history_restore_pending_def]) >>
  `!j. n < j /\ j < LENGTH h ==> inl_splice_quiet (EL j h)` by
    (rpt strip_tac >> res_tac >> simp[]) >>
  drule_all inl_splice_pending_records >> strip_tac >>
  Cases_on `EL tn th` >> fs[lower_event_allocates_def] >> gvs[] >>
  `lower_event_ordinal (EL tn th) = tn` by metis_tac[lower_budget_path_ordinals] >>
  gvs[lower_event_ordinal_def] >>
  rename1 `EL tn th = BudgetStep tn tp ti tfuel (OK tpost) tnext` >>
  qexistsl_tac [`tn`, `tp`, `ti`, `tfuel`, `tpost`, `tnext`] >>
  simp[lower_event_allocates_def]
QED

Triviality inl_splice_opening_fetch:
  lower_budget_path F (D,lo,explicit,C) root h marks q /\
  n < LENGTH h /\ EL n h = BudgetStep n p i fuel (OK post) next /\
  wf_function p.bp_fn /\ MEM b p.bp_fn.fn_blocks /\
  p.bp_state.vs_current_bb = b.bb_label /\ p.bp_state.vs_inst_idx = k ==>
  lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME b /\
  get_instruction b k = SOME i
Proof
  strip_tac >> drule_all lower_budget_path_at_base_step >> strip_tac >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `lookup_block b.bb_label p.bp_fn.fn_blocks = SOME b` by metis_tac[wf_lookup_block] >>
  gvs[get_instruction_def]
QED

Triviality inl_splice_position_unique:
  inl_splice_block_index site src dst (l,k) (l1,k1) /\
  inl_splice_block_index site src dst (l,k) (l2,k2) ==>
  l1 = l2 /\ k1 = k2
Proof
  simp[inl_splice_block_index_def] >> rpt IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Triviality inl_splice_position_source_unique:
  inl_site_layout C C' id ist ist' site /\
  MEM sl (fn_labels src) /\ MEM ol (fn_labels other) /\
  inl_splice_block_index site src dst (sl,sk) (l,k) /\
  inl_splice_block_index site other dst (ol,ok) (l,k) /\
  (dst = site.site_target ==> src = site.site_caller \/ src = site.site_callee) /\
  (dst = site.site_target ==> other = site.site_caller \/ other = site.site_callee) ==>
  src = other /\ sl = ol /\ sk = ok
Proof
  strip_tac >>
  `~MEM site.site_return (fn_labels site.site_caller) /\
   (!x. MEM x (fn_labels site.site_callee) ==>
      ~MEM (STRCAT site.site_prefix x) (fn_labels site.site_caller) /\
      STRCAT site.site_prefix x <> site.site_return)` by
    fs[inl_site_layout_def, LET_THM] >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _` kall_tac >>
  Cases_on `dst = site.site_target`
  >- (`!f x y. inl_splice_block_index site f site.site_target (x,y) (l,k) /\
                (f = site.site_caller \/ f = site.site_callee) ==>
          ((f = site.site_caller /\
            ((x = site.site_block.bb_label /\ site.site_index < y /\
              l = site.site_return /\ k = y - SUC site.site_index) \/
             (l = x /\ k = y /\ ~(x = site.site_block.bb_label /\ site.site_index < y)))) \/
           (f <> site.site_caller /\ f = site.site_callee /\
            l = STRCAT site.site_prefix x /\ k = y))` by
        (rpt gen_tac >> Cases_on `f = site.site_caller` >>
         Cases_on `x = site.site_block.bb_label /\ site.site_index < y` >>
         simp[inl_splice_block_index_def] >> metis_tac[]) >>
      qpat_x_assum `dst = site.site_target` SUBST_ALL_TAC >>
      qpat_x_assum `!f x y. _` (fn th =>
        mp_tac (Q.SPECL [`src`,`sl`,`sk`] th) >>
        mp_tac (Q.SPECL [`other`,`ol`,`ok`] th)) >> simp[] >>
      rpt strip_tac >> gvs[stringTheory.STRCAT_11] >>
      res_tac >> gvs[] >> decide_tac) >>
  `!f x y. inl_splice_block_index site f dst (x,y) (l,k) ==>
            dst = f /\ l = x /\ k = y` by
    (rpt gen_tac >> Cases_on `f = site.site_caller` >>
     simp[inl_splice_block_index_def] >> metis_tac[]) >>
  res_tac >> gvs[]
QED

Triviality inl_splice_same_restore_allocation:
  pre_fmp_syntax_ok fn /\ MEM close (fn_insts fn) /\
  close.inst_opcode = SETFMP /\ close.inst_operands = [Var v] /\
  MEM a (fn_insts fn) /\ MEM b (fn_insts fn) /\
  a.inst_outputs = [v] /\ b.inst_outputs = [v] ==> a = b
Proof
  strip_tac >> fs[pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM] >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` (qspec_then `close` mp_tac) >>
  simp[pre_fmp_opcode_def, AllCaseEqs()] >> strip_tac >>
  `MEM a (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) /\
   MEM b (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` >> gvs[] >>
  rename1 `FILTER _ _ = _::rest` >> Cases_on `rest` >> gvs[]
QED

Triviality inl_splice_certified_close:
  inl_restore_discipline fn /\ MEM closer (fn_insts fn) /\
  closer.inst_opcode = SETFMP ==>
  ?ob a mids cb r.
    extend_restore_ok fn.fn_blocks ob a mids cb r /\
    extend_decode_window_ok fn ob a mids cb r /\
    EL r cb.bb_instructions = closer
Proof
  simp[unitLabelMapIdentityTheory.fn_insts_MEM, MEM_EL, PULL_EXISTS] >>
  rw[inl_restore_discipline_def] >> res_tac >> metis_tac[EL_MEM]
QED

Triviality inl_splice_window_endpoints:
  extend_restore_ok fn.fn_blocks ob a mids cb r ==>
  MEM ob fn.fn_blocks /\ MEM cb fn.fn_blocks /\
  a < LENGTH ob.bb_instructions /\ r < LENGTH cb.bb_instructions /\
  (EL a ob.bb_instructions).inst_opcode = DALLOCA /\
  (EL r cb.bb_instructions).inst_opcode = SETFMP /\
  ?v. (EL a ob.bb_instructions).inst_outputs = [v] /\
      (EL r cb.bb_instructions).inst_operands = [Var v]
Proof
  simp[extend_restore_ok_def, LET_THM] >> metis_tac[]
QED

Triviality inl_splice_window_opening_pc:
  wf_function fn /\ pre_fmp_syntax_ok fn /\
  extend_restore_ok fn.fn_blocks ob a mids cb r /\
  lookup_block l fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  (EL r cb.bb_instructions).inst_operands = MAP Var i.inst_outputs ==>
  l = ob.bb_label /\ k = a
Proof
  strip_tac >> drule_then strip_assume_tac inl_splice_window_endpoints >>
  `i.inst_outputs = [v]` by (Cases_on `i.inst_outputs` >> gvs[]) >>
  `MEM i (fn_insts fn)` by
    (fs[unitLabelMapIdentityTheory.fn_insts_MEM, get_instruction_def, AllCaseEqs()] >>
     metis_tac[lookup_block_MEM, EL_MEM]) >>
  `MEM (EL a ob.bb_instructions) (fn_insts fn) /\
   MEM (EL r cb.bb_instructions) (fn_insts fn)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[EL_MEM]) >>
  `i = EL a ob.bb_instructions` by (irule inl_splice_same_restore_allocation >> metis_tac[]) >>
  metis_tac[inl_splice_unique_position]
QED

Triviality inl_splice_copied_opening_pc:
  inl_site_layout C C' id ist ist' site /\ pre_fmp_syntax_ok site.site_target /\
  extend_restore_ok site.site_target.fn_blocks tob ta tmids tcb tr /\
  extend_restore_ok site.site_caller.fn_blocks ob a mids cb r /\
  EL r cb.bb_instructions = EL tr tcb.bb_instructions ==>
  inl_splice_block_index site site.site_caller site.site_target
    (ob.bb_label,a) (tob.bb_label,ta)
Proof
  strip_tac >>
  `MEM ob site.site_caller.fn_blocks /\ a < LENGTH ob.bb_instructions /\
   (EL a ob.bb_instructions).inst_opcode = DALLOCA /\
   (EL tr tcb.bb_instructions).inst_operands = MAP Var (EL a ob.bb_instructions).inst_outputs` by
    (qpat_assum `extend_restore_ok site.site_caller.fn_blocks _ _ _ _ _`
       (strip_assume_tac o MATCH_MP inl_splice_window_endpoints) >> simp[] >> metis_tac[]) >>
  qabbrev_tac `after_site = (ob.bb_label = site.site_block.bb_label /\ site.site_index < a)` >>
  qabbrev_tac `albl = if after_site then site.site_return else ob.bb_label` >>
  qabbrev_tac `ak = if after_site then a - SUC site.site_index else a` >>
  `inl_splice_block_index site site.site_caller site.site_target (ob.bb_label,a) (albl,ak)` by
    (fs[inl_splice_block_index_def, Abbr `ak`, Abbr `albl`, Abbr `after_site`] >>
     Cases_on `ob.bb_label = site.site_block.bb_label /\ site.site_index < a` >> simp[]) >>
  `~MEM (EL a ob.bb_instructions).inst_opcode [PHI; INVOKE]` by simp[] >>
  drule_all inl_splice_caller_fetch >> strip_tac >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  drule_all inl_splice_window_opening_pc >> strip_tac >> gvs[]
QED

Triviality inl_splice_cloned_opening_pc:
  inl_site_layout C C' id ist ist' site /\ pre_fmp_syntax_ok site.site_target /\
  site.site_callee <> site.site_caller /\
  extend_restore_ok site.site_target.fn_blocks tob ta tmids tcb tr /\
  extend_restore_ok site.site_callee.fn_blocks ob a mids cb r /\
  inline_inst_fields (EL tr tcb.bb_instructions) =
    inl_splice_fields site (EL r cb.bb_instructions) ==>
  inl_splice_block_index site site.site_callee site.site_target
    (ob.bb_label,a) (tob.bb_label,ta)
Proof
  strip_tac >>
  `wf_function site.site_callee /\ wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  `MEM ob site.site_callee.fn_blocks /\ a < LENGTH ob.bb_instructions /\
   (EL a ob.bb_instructions).inst_opcode = DALLOCA /\
   ?v. (EL a ob.bb_instructions).inst_outputs = [v] /\
       (EL tr tcb.bb_instructions).inst_operands = [Var (STRCAT site.site_prefix v)]` by
    (qpat_assum `extend_restore_ok site.site_callee.fn_blocks _ _ _ _ _`
       (strip_assume_tac o MATCH_MP inl_splice_window_endpoints) >>
     fs[inline_inst_fields_def, clone_instruction_def, clone_operand_def] >> metis_tac[]) >>
  `lookup_block ob.bb_label site.site_callee.fn_blocks = SOME ob /\
   get_instruction ob a = SOME (EL a ob.bb_instructions)` by
    simp[wf_lookup_block, get_instruction_def] >>
  mp_tac (Q.INST [`l` |-> `ob.bb_label`, `k` |-> `a`,
    `inst` |-> `EL a ob.bb_instructions`, `bb` |-> `ob`] (SPEC_ALL inl_site_layout_clone_inst)) >>
  simp[is_param_opcode_def] >> strip_tac >>
  `(EL tr tcb.bb_instructions).inst_operands = MAP Var j.inst_outputs` by
    fs[inline_inst_fields_def, clone_instruction_def] >>
  drule_all inl_splice_window_opening_pc >>
  simp[inl_splice_block_index_def] >> metis_tac[]
QED

Triviality inl_splice_certified_source_opening:
  inl_site_layout C C' id ist ist' site /\ site.site_callee <> site.site_caller /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  MEM cur (reachable_ctx C).ctx_functions /\ wf_function dst /\ pre_fmp_syntax_ok dst /\
  inl_splice_block_index site cur dst (lbl,k) (tlbl,tk) /\
  extend_restore_ok dst.fn_blocks tob ta tmids tcb tr ==>
  ?src ob a mids cb r.
    extend_restore_ok src.fn_blocks ob a mids cb r /\
    extend_decode_window_ok src ob a mids cb r /\
    inl_splice_block_index site src dst (ob.bb_label,a) (tob.bb_label,ta) /\
    (dst = site.site_target ==> src = site.site_caller \/ src = site.site_callee)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM tob dst.fn_blocks /\ MEM tcb dst.fn_blocks /\
   tr < LENGTH tcb.bb_instructions /\ (EL tr tcb.bb_instructions).inst_opcode = SETFMP` by
    (drule_then strip_assume_tac inl_splice_window_endpoints >> simp[]) >>
  `MEM (EL tr tcb.bb_instructions) (fn_insts dst)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[EL_MEM]) >>
  Cases_on `dst = site.site_target`
  >- (qpat_x_assum `dst = site.site_target` SUBST_ALL_TAC >>
      qpat_assum `inl_site_layout _ _ _ _ _ _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
      `inl_restore_discipline site.site_caller /\ inl_restore_discipline site.site_callee` by
        fs[EVERY_MEM] >>
      drule_all inl_restore_splice_setfmp_origin >> strip_tac
      >- (mp_tac (Q.INST [`fn` |-> `site.site_caller`, `closer` |-> `EL tr tcb.bb_instructions`]
                   (SPEC_ALL inl_splice_certified_close)) >> simp[] >> strip_tac >>
          qexistsl_tac [`site.site_caller`,`ob`,`a`,`mids`,`cb`,`r`] >> simp[] >>
          irule inl_splice_copied_opening_pc >> metis_tac[]) >>
      mp_tac (Q.INST [`fn` |-> `site.site_callee`, `closer` |-> `src`]
                (SPEC_ALL inl_splice_certified_close)) >> simp[] >> strip_tac >>
      qexistsl_tac [`site.site_callee`,`ob`,`a`,`mids`,`cb`,`r`] >> simp[] >>
      irule inl_splice_cloned_opening_pc >> metis_tac[]) >>
  `dst = cur /\ cur <> site.site_caller` by
    (Cases_on `cur = site.site_caller` >> fs[inl_splice_block_index_def] >> metis_tac[]) >>
  `inl_restore_discipline dst` by fs[EVERY_MEM] >>
  mp_tac (Q.INST [`fn` |-> `dst`, `closer` |-> `EL tr tcb.bb_instructions`]
    (SPEC_ALL inl_splice_certified_close)) >> simp[] >> strip_tac >>
  `MEM ob dst.fn_blocks /\ a < LENGTH ob.bb_instructions /\
   (EL tr tcb.bb_instructions).inst_operands = MAP Var (EL a ob.bb_instructions).inst_outputs` by
    (qpat_assum `extend_restore_ok cur.fn_blocks ob a mids cb r`
       (strip_assume_tac o MATCH_MP inl_splice_window_endpoints) >> simp[] >> metis_tac[]) >>
  `lookup_block ob.bb_label dst.fn_blocks = SOME ob /\
   get_instruction ob a = SOME (EL a ob.bb_instructions)` by
    simp[wf_lookup_block, get_instruction_def] >>
  `ob.bb_label = tob.bb_label /\ a = ta` by (irule inl_splice_window_opening_pc >> metis_tac[]) >>
  qexistsl_tac [`dst`,`ob`,`a`,`mids`,`cb`,`r`] >> fs[inl_splice_block_index_def] >> metis_tac[]
QED

Triviality inl_splice_target_entry:
  !C C' site root troot h th q tq links.
    inl_splice_recorded_path C C' site root troot h th q tq links ==>
    troot.bp_stack = [] /\ fn_entry_state troot.bp_fn troot.bp_state
Proof
  ho_match_mp_tac inl_splice_recorded_path_ind >> simp[]
QED

Theorem inl_splice_target_interior_has_certified_source_at:
  inl_site_layout C C' id ist ist' site /\ site.site_callee <> site.site_caller /\
  inliner_shape_ok_at shape C /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  MEM q.bp_fn (reachable_ctx C).ctx_functions /\ pre_fmp_syntax_ok tq.bp_fn /\
  lower_budget_path F (D,lo,explicit,C) root h marks q /\ root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  active_inst q.bp_fn i q.bp_state /\ i.inst_opcode <> SETFMP /\
  inl_restore_interior_at tq.bp_fn tq.bp_state ==>
  ?ob a mids cb r bb.
    extend_restore_ok q.bp_fn.fn_blocks ob a mids cb r /\
    extend_decode_window_ok q.bp_fn ob a mids cb r /\
    lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
    q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
    inl_restore_inside ob a mids cb r bb q.bp_state.vs_inst_idx
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all inl_splice_cursor_wf >> strip_tac >>
  drule_then strip_assume_tac inl_splice_path_position >>
  drule_then strip_assume_tac inl_splice_target_entry >>
  fs[fn_entry_state_def] >>
  qpat_x_assum `inl_restore_interior_at _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_interior_at_def]) >>
  rename1 `extend_restore_ok tq.bp_fn.fn_blocks tob ta tmids tcb tr` >>
  rename1 `lookup_block tq.bp_state.vs_current_bb tq.bp_fn.fn_blocks = SOME tb` >>
  `ALL_DISTINCT (fn_labels tq.bp_fn)` by fs[wf_function_def] >>
  `!j. active_inst tq.bp_fn j tq.bp_state ==> j.inst_opcode <> DALLOCA` by
    (gen_tac >> strip_tac >> drule_all le_active_inst_lookup >> strip_tac >> gvs[] >>
     drule_all inl_splice_inside_opcodes >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `tob`, `a` |-> `ta`, `mids` |-> `tmids`,
          `bk` |-> `tcb`, `r` |-> `tr`, `q` |-> `tq`, `root` |-> `troot`,
          `h` |-> `th`, `marks` |-> `tmarks`, `ctx` |-> `C'`]
           (SPEC_ALL lower_budget_extend_pending_opening))) >>
  impl_tac >-
    (simp[] >> Cases_on `tob = tcb` >>
     fs[inl_restore_inside_def] >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  disch_then (qx_choosel_then [`tn`,`tp`,`ti`,`tfuel`,`tpost`,`tp'`] strip_assume_tac) >>
  `tn < LENGTH th /\ lower_event_allocates (EL tn th) /\
   (!j. tn < j /\ j < LENGTH th ==> ~lower_event_sets_fmp (EL j th))` by
    (fs[lower_history_restore_pending_def] >> metis_tac[]) >>
  drule inl_splice_unrestored_allocation_origin >>
  disch_then (qspec_then `tn` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  Cases_on `EL n h` >> gvs[lower_event_allocates_def] >>
  `lower_event_ordinal (EL n h) = n` by metis_tac[lower_budget_path_ordinals] >>
  gvs[lower_event_ordinal_def] >>
  rename1 `EL n h = BudgetStep n p opn fuel (OK post) next` >>
  mp_tac (Q.INST [`h` |-> `h`, `n` |-> `n`, `p` |-> `p`, `i` |-> `opn`,
    `t` |-> `post`, `p'` |-> `next`, `ctx` |-> `C`]
    (SPEC_ALL lower_budget_path_at_base_step)) >>
  impl_tac >- simp[] >> strip_tac >>
  drule_then assume_tac inl_splice_root_member >>
  `MEM p.bp_fn C.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
  `wf_function p.bp_fn` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels p.bp_fn)` by fs[wf_function_def] >>
  mp_tac (Q.INST [`fn` |-> `p.bp_fn`, `s` |-> `p.bp_state`, `i` |-> `opn`]
    (SPEC_ALL le_active_inst_lookup)) >> impl_tac >- simp[] >> strip_tac >>
  rename1 `lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME pb` >>
  `MEM p.bp_state.vs_current_bb (fn_labels p.bp_fn)` by
    metis_tac[fn_labels_def, MEM_MAP, lookup_block_MEM, lookup_block_label] >>
  `tq.bp_fn = site.site_target ==> p.bp_fn = site.site_caller \/ p.bp_fn = site.site_callee` by
    (strip_tac >>
     `site.site_target.fn_name = site.site_caller.fn_name /\
      lookup_function site.site_caller.fn_name C.ctx_functions = SOME site.site_caller` by
       (fs[inl_site_layout_def, LET_THM] >> metis_tac[inline_one_site_name]) >>
     `lookup_function p.bp_fn.fn_name C.ctx_functions = SOME p.bp_fn` by
       metis_tac[inliner_shape_ctx_wf_at, ctx_wf_lookup_function_self] >>
     Cases_on `p.bp_fn = site.site_caller` >> Cases_on `p.bp_fn = site.site_callee` >>
     gvs[] >> metis_tac[optionTheory.SOME_11]) >>
  drule_all inl_splice_certified_source_opening >>
  disch_then (qx_choosel_then [`src`,`ob`,`a`,`mids`,`cb`,`r`] strip_assume_tac) >>
  qpat_assum `lookup_block tp.bp_state.vs_current_bb _ = SOME tob`
    (assume_tac o GSYM o MATCH_MP lookup_block_label) >>
  `MEM ob.bb_label (fn_labels src)` by
    metis_tac[inl_splice_window_endpoints, fn_labels_def, MEM_MAP] >>
  `p.bp_fn = src /\ p.bp_state.vs_current_bb = ob.bb_label /\ p.bp_state.vs_inst_idx = a` by
    (irule inl_splice_position_source_unique >> simp[] >>
     qexistsl_tac [`C`,`C'`,`tq.bp_fn`,`id`,`ist`,`ist'`,`tp.bp_state.vs_inst_idx`,`tob.bb_label`,`site`] >>
     gvs[]) >>
  `lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME ob` by
    metis_tac[wf_lookup_block, inl_splice_window_endpoints] >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `bk` |-> `cb`, `i` |-> `opn`,
     `p'` |-> `next`, `t` |-> `post`, `ctx` |-> `C`]
    (SPEC_ALL lower_budget_extend_pending_cursor))) >>
  impl_tac >- gvs[] >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `q.bp_fn`, `s` |-> `q.bp_state`, `i` |-> `i`]
    (SPEC_ALL le_active_inst_lookup)) >> impl_tac >- simp[] >>
  disch_then (qx_choose_then `bb` strip_assume_tac) >>
  qexistsl_tac [`ob`,`a`,`mids`,`cb`,`r`,`bb`] >> fs[] >>
  `~(bb = cb /\ q.bp_state.vs_inst_idx = r)` by
    (strip_tac >> gvs[] >> metis_tac[inl_splice_window_endpoints]) >>
  Cases_on `ob = cb` >> gvs[inl_restore_inside_def] >> decide_tac
QED

Theorem inl_splice_target_interior_has_certified_source:
  inl_site_layout C C' id ist ist' site /\ site.site_callee <> site.site_caller /\
  inliner_shape_ok C /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  MEM q.bp_fn (reachable_ctx C).ctx_functions /\ pre_fmp_syntax_ok tq.bp_fn /\
  lower_budget_path F (D,lo,explicit,C) root h marks q /\ root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  active_inst q.bp_fn i q.bp_state /\ i.inst_opcode <> SETFMP /\
  inl_restore_interior_at tq.bp_fn tq.bp_state ==>
  ?ob a mids cb r bb.
    extend_restore_ok q.bp_fn.fn_blocks ob a mids cb r /\
    extend_decode_window_ok q.bp_fn ob a mids cb r /\
    lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
    q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
    inl_restore_inside ob a mids cb r bb q.bp_state.vs_inst_idx
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_splice_target_interior_has_certified_source_at))
QED

Theorem inl_rooted_splice_restore_history:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  lower_budget_path F (D,lo,explicit,C) root h marks q /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tq /\
  root.bp_stack = [] /\ troot.bp_stack = [] /\
  inl_splice_recorded_path C C' site root troot h th q tq links /\
  lower_history_pairs h pair /\ lower_history_pairs th tpair /\
  inl_room_history_restore h pair q n opening a mids closing r ==>
  ?topening ta tmids tclosing tr tn.
    inl_room_history_restore th tpair tq tn topening ta tmids tclosing tr /\
    MEM (n,tn) links /\
    inl_splice_block_index site q.bp_fn tq.bp_fn
      (opening.bb_label,a) (topening.bb_label,ta) /\
    inl_splice_block_index site q.bp_fn tq.bp_fn
      (closing.bb_label,r) (tclosing.bb_label,tr)
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  drule_all inl_splice_cursor_wf >> strip_tac >>
  drule inl_splice_path_position >> strip_tac >>
  qpat_x_assum `inl_room_history_restore h pair q n opening a mids closing r`
    (strip_assume_tac o REWRITE_RULE [inl_room_history_restore_def]) >>
  drule_all inl_splice_allocation_link >> strip_tac >>
  `?ti. active_inst tq.bp_fn ti tq.bp_state` by
    (qpat_assum `lower_budget_path F (D,lo,explicit,C') troot th tmarks tq`
       (mp_tac o ONCE_REWRITE_RULE [lower_budget_path_cases]) >>
     simp[PULL_EXISTS] >> metis_tac[]) >>
  drule_all le_active_inst_lookup >> strip_tac >>
  rename1 `lookup_block tq.bp_state.vs_current_bb tq.bp_fn.fn_blocks = SOME tb` >>
  `q.bp_state.vs_current_bb = bb.bb_label` by metis_tac[lookup_block_label] >>
  `inl_splice_block_index site q.bp_fn tq.bp_fn
    (bb.bb_label,q.bp_state.vs_inst_idx)
    (tq.bp_state.vs_current_bb,tq.bp_state.vs_inst_idx)` by metis_tac[] >>
  drule_all inl_splice_aligned_window >> strip_tac >>
  `!j. active_inst tq.bp_fn j tq.bp_state ==> j.inst_opcode <> DALLOCA` by
    (rpt strip_tac >>
     drule_all le_active_inst_lookup >> strip_tac >> gvs[] >>
     drule_all inl_splice_inside_opcodes >> simp[]) >>
  drule_all inl_splice_target_pending >> strip_tac >>
  `p.bp_state.vs_current_bb = opening.bb_label` by metis_tac[lookup_block_label] >>
  `inl_splice_block_index site q.bp_fn tq.bp_fn (opening.bb_label,a)
     (tp.bp_state.vs_current_bb,tp.bp_state.vs_inst_idx)` by metis_tac[] >>
  `tp.bp_state.vs_current_bb = topening.bb_label /\ tp.bp_state.vs_inst_idx = ta` by
    metis_tac[inl_splice_position_unique] >>
  `MEM topening tp.bp_fn.fn_blocks` by fs[extend_restore_ok_def, LET_THM] >>
  `wf_function tp.bp_fn` by metis_tac[] >>
  drule_all inl_splice_opening_fetch >> strip_tac >>
  qexistsl_tac [`topening`, `ta`, `tmids`, `tclosing`, `tr`, `tn`] >>
  simp[inl_room_history_restore_def] >>
  metis_tac[]
QED
