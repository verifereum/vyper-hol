Theory o2DynSepSharedScratch
Ancestors
  o2DynSepTransport o2DynRootsDefs o2LateRow o2PtrRow decodeAbortDefs
  loadElimDefs pointerConfinedDefs codegenRel contextCodegenRel venomExecSemantics
  loadElimFrameVisits loadElimTableRootFresh loadElimDynRooted
  simplifyCfgFixupStatic o2RootOccurrence assignElimDefs assignElimMap venomWfProps
  venomWf venomExecProofs venomInstructionPositionProps
  venomInst venomState finite_map list rich_list arithmetic o1FrameLockstep memLocDefs
  o1PassLift assignElimExec assignElimReach assignElimStep assignElimStructure
  o2AssignElimAnchor o2AssignElimWindow o2AssignElimCopyRun o2AssignElimStop o2AssignElimRevert
  venomInstructionLookup venomFnInstsProofs irSupply passSharedDefs stateEquiv stateEquivProps
  o2Keep2Access o2PtrRowBase o2UnitShapeDefs o1ContractSue
  affineFoldingDefs affineFoldingBoundary affineFoldingCorrectness affineFoldingProofs
  dfgAnalysisProps relation ssaBoundaryState readWindowTransport

(* Scratch, statements only: the shared pieces S1-S4 of rows 39-52 and the
   supplier of row 43. *)

(* ===== S1: SimplifyCFG's local visit map, exported for every row ===== *)

Overload dyn_visit_map = ``\us ws St m.
  dyn_visit_sim $= St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)``

Theorem dyn_visit_map_append:
  dyn_visit_map us xs St1 m /\ dyn_visit_map vs ys St2 n /\
  xs <> [] /\ ~St1 (LENGTH xs - 1) /\
  EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
    (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
    (DROP (SUC (m (LENGTH xs - 1))) us) ==>
  dyn_visit_map (us ++ vs) (xs ++ ys)
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
Proof
  cheat
QED

Theorem dyn_visit_map_source_append:
  dyn_visit_map us xs St m ==> dyn_visit_map (us ++ vs) xs St m
Proof
  cheat
QED

Theorem dyn_visit_map_single_skip:
  (!j. j < LENGTH xs ==>
    (if j < cut then j else SUC j) < LENGTH us /\
    visit_pair_ok $= (EL j xs) (EL (if j < cut then j else SUC j) us) /\
    (visit_stutter_ok (EL (if j < cut then j else SUC j) us) ==>
     visit_stutter_ok (EL j xs)) /\
    visit_gap_ok $= [] (EL j xs) (if j = cut then [EL cut us] else [])
      (EL (if j < cut then j else SUC j) us)) /\
  (cut < LENGTH xs ==> case EL cut us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
  dyn_visit_map us xs (K F) (\j. if j < cut then j else SUC j)
Proof
  cheat
QED

Theorem dyn_visit_run_fold:
  (!n k d d' s t. 2 * SUC n <= k /\ A s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      dyn_visit_map us xs St m /\
      (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
       ?k' ds u v.
         2 * n <= k' /\ A u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))) ==>
  !n k d d' s t. 2 * n <= k /\ A s t ==>
    ?St m. dyn_visit_map (frame_visits p (trace_blocks p d k C f s))
      (frame_visits p (trace_blocks p d' n C g t)) St m
Proof
  cheat
QED

(* ===== S2: a one-for-one rewrite of related instructions ===== *)

(* What a rewritten instruction keeps of its source instruction, at the
   two states of one visit pair. *)
Overload dyn_rewrite_visit_ok = ``\((e',f',i',t):list_visit) ((e,f,i,s):list_visit).
  dyn_alloc_site i' t = dyn_alloc_site i s /\
  (IS_SOME (dyn_alloc_site i s) ==>
     i'.inst_id = i.inst_id /\ i'.inst_outputs = i.inst_outputs) /\
  (dyn_alloc_site i s = NONE ==>
     i'.inst_outputs = i.inst_outputs /\
     !E : string |-> num # num. gen_derived_root E i' = gen_derived_root E i) /\
  mem_write_ops i' = mem_write_ops i /\ mem_read_ops i' = mem_read_ops i /\
  source_memory_write_ranges i' t = source_memory_write_ranges i s /\
  source_memory_read_ranges i' t = source_memory_read_ranges i s /\
  (decode_read_at f i s ==> decode_read_at f' i' t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  t.vs_inst_idx = s.vs_inst_idx /\
  ?bb tb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
    phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions /\
    TAKE (phi_prefix_length bb.bb_instructions) tb.bb_instructions =
      TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions``

Theorem dyn_rewrite_visit_pair:
  dyn_rewrite_visit_ok w v ==> visit_pair_ok $= w v
Proof
  cheat
QED

Theorem dyn_rewrite_visit_gap:
  dyn_rewrite_visit_ok w v ==> visit_gap_ok $= [] w [] v
Proof
  cheat
QED

Theorem dyn_rewrite_visit_sim:
  LIST_REL dyn_rewrite_visit_ok ws vs ==> dyn_visit_sim $= (K F) I vs ws
Proof
  cheat
QED

(* ===== S3: relations other than $= ===== *)

Overload dyn_op_rel = ``\V op' op.
  (op' = op /\ !x. op <> Var x) \/ ?v u. op' = Var v /\ op = Var u /\ V v u``

Triviality dyn_root_operands_corr:
  i'.inst_opcode = i.inst_opcode /\
  LIST_REL (\op' op. op_root E op = OPTION_MAP G (op_root E' op'))
    i'.inst_operands i.inst_operands ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i')
Proof
  strip_tac >> Cases_on `i.inst_opcode` >> gvs[gen_derived_root_def] >>
  rpt (CASE_TAC >> fs[]) >> gvs[]
QED

Theorem dyn_derived_root_corr:
  env_corr V G E' E /\ i'.inst_opcode = i.inst_opcode /\
  LIST_REL (dyn_op_rel V) i'.inst_operands i.inst_operands ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i')
Proof
  strip_tac >> irule dyn_root_operands_corr >> simp[] >>
  irule LIST_REL_mono >> first_assum (irule_at (Pos last)) >> simp[] >>
  fs[env_corr_def] >> rpt strip_tac >> gvs[op_root_def, AllCaseEqs()] >>
  rename1 `!v. operand <> Var v` >> Cases_on `operand` >> gvs[]
QED

Theorem dyn_set_prov_corr:
  env_corr V G E' E /\ LENGTH outs' = LENGTH outs /\
  (!v u. V v u ==> (MEM v outs' <=> MEM u outs)) /\ r = OPTION_MAP G r' ==>
  env_corr V G (set_prov E' outs' r') (set_prov E outs r)
Proof
  simp[env_corr_def, FLOOKUP_set_prov] >>
  rpt strip_tac >>
  `MEM v outs' <=> MEM u outs` by metis_tac[] >>
  Cases_on `MEM u outs` >> gvs[] >>
  Cases_on `outs` >> Cases_on `outs'` >> gvs[] >>
  Cases_on `t` >> Cases_on `t'` >> gvs[] >>
  rpt (IF_CASES_TAC >> fs[]) >> metis_tac[]
QED

(* A source-only visit whose outputs have no partner keeps the relation. *)
Theorem dyn_source_only_corr:
  env_corr V G E' E /\ (!v u. V v u ==> ~MEM u outs) ==>
  env_corr V G E' (set_prov E outs r)
Proof
  simp[env_corr_def, FLOOKUP_set_prov] >> metis_tac[]
QED

(* The kept-variable relation (RemoveUnused): removed outputs are free. *)
Overload dyn_kept = ``\kept v u. v = u /\ u IN kept``

Triviality dyn_mem_offset_operand:
  mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops ==>
  MEM ops.iao_ofst i.inst_operands
Proof
  Cases_on `i.inst_opcode` >> simp[mem_read_ops_def, mem_write_ops_def] >>
  rpt (CASE_TAC >> fs[MEM_REVERSE]) >> strip_tac >> gvs[MEM_REVERSE] >>
  metis_tac[MEM, MEM_REVERSE]
QED

Theorem dyn_kept_visit_pair:
  dyn_alloc_site i t = dyn_alloc_site i s /\
  set i.inst_outputs SUBSET kept /\
  (!x. MEM (Var x) i.inst_operands ==> x IN kept) /\
  source_memory_write_ranges i t = source_memory_write_ranges i s /\
  source_memory_read_ranges i t = source_memory_read_ranges i s /\
  (decode_read_at f i s ==> decode_read_at f' i t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) ==>
  visit_pair_ok (dyn_kept kept) (e',f',i,t) (e,f,i,s)
Proof
  simp[visit_pair_ok_def] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `dyn_alloc_site i s` >>
      fs[gen_step_def, env_corr_def] >> rpt strip_tac >> gvs[] >>
      Cases_on `i.inst_outputs` >> gvs[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
      rw[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >> gvs[] >> rpt (IF_CASES_TAC >> simp[]))
  >- (rpt strip_tac >>
      `gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i)` by
        (irule dyn_root_operands_corr >> simp[] >> irule LIST_REL_refl >>
         Cases >> fs[op_root_def, env_corr_def]) >>
      fs[env_corr_def, FLOOKUP_set_prov] >> rpt strip_tac >>
      gvs[] >> rw[] >> fs[]) >>
  rpt strip_tac >> rename1 `ops.iao_ofst = Var v` >>
  `MEM (Var v) i.inst_operands` by metis_tac[dyn_mem_offset_operand] >>
  qexists_tac `ops` >> metis_tac[]
QED

Theorem dyn_path_use_available[local]:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  MEM b f.fn_blocks /\ fn_reachable f b.bb_label /\
  MEM i b.bb_instructions /\ i.inst_opcode <> PHI /\ MEM (Var x) i.inst_operands ==>
  def_available_at f b (SOME i) x
Proof
  strip_tac >> irule def_on_all_paths_available >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses f` (mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  disch_then (qspecl_then [`b`,`i`] mp_tac) >> simp[]
QED

Theorem dyn_path_known_writer[local]:
  wf_function f /\ ssa_form f /\ MEM b f.fn_blocks /\ MEM u f.fn_blocks /\
  j < LENGTH b.bb_instructions /\ k < LENGTH u.bb_instructions /\
  MEM x (EL j b.bb_instructions).inst_outputs /\
  def_available_at f u (SOME (EL k u.bb_instructions)) x ==>
  fn_dominates f b.bb_label u.bb_label /\ (b = u ==> j < k)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `db` |-> `b`, `di` |-> `EL j b.bb_instructions`,
    `bb` |-> `u`, `v` |-> `x`, `point` |-> `SOME (EL k u.bb_instructions)`]
    assign_elim_available_writer) >> simp[EL_MEM] >> strip_tac >>
  simp[] >> strip_tac >> gvs[] >>
  rename1 `EL ix u.bb_instructions = EL j u.bb_instructions` >>
  rename1 `EL ux u.bb_instructions = EL k u.bb_instructions` >>
  `fn_inst_ids_distinct f /\ ix < LENGTH u.bb_instructions` by
    (fs[wf_function_def] >> decide_tac) >>
  `ix = j /\ ux = k` by metis_tac[fn_inst_ids_distinct_position_unique] >>
  decide_tac
QED

Theorem dyn_path_dominating_interval[local]:
  is_fn_path f labels /\ r <= q /\ q < LENGTH labels /\
  fn_dominates f (EL r labels) c /\ fn_dominates f c (EL q labels) ==>
  ?h. r <= h /\ h <= q /\ EL h labels = c
Proof
  strip_tac >>
  Cases_on `EL r labels = c` >- (qexists_tac `r` >> simp[]) >>
  `SUC q <= LENGTH labels` by decide_tac >>
  `r < LENGTH (TAKE (SUC q) labels)` by simp[LENGTH_TAKE] >>
  qabbrev_tac `tail = DROP r (TAKE (SUC q) labels)` >>
  `tail = EL r labels :: DROP (SUC r) (TAKE (SUC q) labels)` by
    (simp[Abbr`tail`] >> drule DROP_EL_CONS >> simp[EL_TAKE, ADD1]) >>
  `is_fn_path f tail /\ LAST tail = EL q labels` by
    (qpat_x_assum `tail = _::_` kall_tac >>
     simp[Abbr`tail`, le_path_drop, is_fn_path_take] >>
     `LENGTH (DROP r (TAKE (SUC q) labels)) = SUC (q - r)` by
       (simp[LENGTH_TAKE] >> decide_tac) >>
     `DROP r (TAKE (SUC q) labels) <> []` by
       (strip_tac >> gvs[]) >>
     `q - r + r = q` by decide_tac >>
     simp[LAST_EL, EL_DROP, EL_TAKE]) >>
  `MEM c tail` by
    (qpat_x_assum `tail = _::_` SUBST_ALL_TAC >>
     irule le_dominating_separator >> metis_tac[]) >>
  qpat_x_assum `tail = _::_` kall_tac >>
  `LENGTH (TAKE (SUC q) labels) = SUC q` by simp[LENGTH_TAKE] >>
  fs[Abbr`tail`, MEM_EL] >>
  `n + r <= q /\ n + r < SUC q /\ n + r < LENGTH labels` by decide_tac >>
  qexists_tac `n + r` >> fs[EL_DROP, EL_TAKE]
QED

Theorem dyn_copy_between_writes[local]:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  EVERY (\b. MEM b f.fn_blocks) bs /\
  labels = MAP (\b. b.bb_label) bs /\ is_fn_path f labels /\
  fn_entry_label f = SOME (HD labels) /\
  r <= q /\ q < LENGTH bs /\ yb = EL r bs /\ ub = EL q bs /\
  a < LENGTH yb.bb_instructions /\ k < LENGTH ub.bb_instructions /\
  MEM y (EL a yb.bb_instructions).inst_outputs /\
  MEM cb f.fn_blocks /\ j < LENGTH cb.bb_instructions /\
  c = EL j cb.bb_instructions /\ c.inst_opcode <> PHI /\
  MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  (EL k ub.bb_instructions).inst_opcode <> PHI /\
  (MEM (Var x) (EL k ub.bb_instructions).inst_operands \/
   def_available_at f ub (SOME (EL k ub.bb_instructions)) x) ==>
  ?h. r <= h /\ h <= q /\ EL h bs = cb /\
      (h = r ==> a < j) /\ (h = q ==> j < k)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `r < LENGTH bs /\ q < LENGTH labels` by (simp[] >> decide_tac) >>
  `MEM yb f.fn_blocks /\ MEM ub f.fn_blocks` by fs[EVERY_EL] >>
  `fn_reachable f ub.bb_label` by
    (drule_all is_fn_path_prefix_at >> strip_tac >>
     mp_tac (Q.SPECL [`f`,`TAKE (SUC q) labels`] is_fn_path_rtc) >>
     fs[fn_reachable_def, EL_MAP]) >>
  `def_available_at f ub (SOME (EL k ub.bb_instructions)) x` by
    (metis_tac[dyn_path_use_available, EL_MEM]) >>
  `fn_dominates f cb.bb_label ub.bb_label /\ (cb = ub ==> j < k)` by
    (irule dyn_path_known_writer >> simp[] >> qexists_tac `x` >>
     metis_tac[MEM]) >>
  `def_available_at f cb (SOME c) y` by
    (irule dyn_path_use_available >> simp[EL_MEM] >>
     metis_tac[fn_dominates_dom_reachable]) >>
  `fn_dominates f yb.bb_label cb.bb_label /\ (yb = cb ==> a < j)` by
    (irule dyn_path_known_writer >> simp[] >> qexists_tac `y` >> metis_tac[]) >>
  `EL r labels = yb.bb_label /\ EL q labels = ub.bb_label` by fs[EL_MAP] >>
  `?h. r <= h /\ h <= q /\ EL h labels = cb.bb_label` by
    (irule dyn_path_dominating_interval >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `h < LENGTH bs` by decide_tac >>
  `EL h bs = cb` by
    (irule same_label_same_block >> conj_tac
     >- (qpat_x_assum `EL h labels = _` mp_tac >> simp[EL_MAP]) >>
     qexists_tac `f` >> fs[EVERY_EL]) >>
  qexists_tac `h` >> simp[] >> metis_tac[]
QED

Triviality dyn_copy_frame_row:
  le_frame_block p f row /\ j < LENGTH (SND row) /\ wf_function f ==>
  MEM (FST row) f.fn_blocks /\
  phi_prefix_length (FST row).bb_instructions + j < LENGTH (FST row).bb_instructions /\
  ?e s. EL j (SND row) =
        (e,f,EL (phi_prefix_length (FST row).bb_instructions + j) (FST row).bb_instructions,s) /\
        lookup_block s.vs_current_bb f.fn_blocks = SOME (FST row) /\
        (block_entry_visit f s <=> j = 0)
Proof
  Cases_on `row` >> simp[le_frame_block_def] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `lookup_block q.bb_label f.fn_blocks = SOME q` by simp[wf_lookup_block] >>
  simp[block_entry_visit_def] >> metis_tac[]
QED

Triviality dyn_copy_body_nonphi:
  bb_well_formed b /\ phi_prefix_length b.bb_instructions <= m /\
  m < LENGTH b.bb_instructions ==> (EL m b.bb_instructions).inst_opcode <> PHI
Proof
  strip_tac >>
  qabbrev_tac `n = phi_prefix_length b.bb_instructions` >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP n b.bb_instructions)` by
    (simp[Abbr`n`] >> irule scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  `m - n + n = m /\ m - n < LENGTH b.bb_instructions - n` by decide_tac >>
  qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `m - n` mp_tac) >> simp[EL_DROP]
QED

Triviality dyn_copy_phi_keeps:
  !is. (!a. a < phi_prefix_length is ==> ~MEM v (EL a is).inst_outputs) ==>
    FLOOKUP (phis_roots prev G is) v = FLOOKUP G v
Proof
  Induct >- simp[phis_roots_def] >>
  qx_gen_tac `h` >> Cases_on `h.inst_opcode = PHI` >>
  simp[phis_roots_def, phi_prefix_length_def] >>
  strip_tac >>
  `~MEM v h.inst_outputs` by
    (qpat_assum `!a. a < SUC _ ==> _` (qspec_then `0` mp_tac) >>
     pure_rewrite_tac[EL, HD] >> simp[]) >>
  simp[FLOOKUP_set_prov] >> first_x_assum irule >>
  rpt strip_tac >> qpat_assum `!a. a < SUC _ ==> _` (qspec_then `SUC a` mp_tac) >>
  pure_rewrite_tac[EL, TL] >> simp[]
QED

(* A PHI write is before the ordinary instruction of its entry visit. *)
Triviality dyn_copy_splice_visits:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  EVERY (le_frame_block p f) rows /\ bs = MAP FST rows /\
  labels = MAP (\b. b.bb_label) bs /\ is_fn_path f labels /\
  fn_entry_label f = SOME (HD labels) /\
  (!h. SUC h < LENGTH rows ==>
    phi_prefix_length (EL h bs).bb_instructions + LENGTH (SND (EL h rows)) =
      LENGTH (EL h bs).bb_instructions) /\
  off = (\r. LENGTH (FLAT (MAP SND (TAKE r rows)))) /\
  r < LENGTH rows /\ q < LENGTH rows /\
  j < LENGTH (SND (EL r rows)) /\ u < LENGTH (SND (EL q rows)) /\
  off r + j <= off q + u /\ yb = EL r bs /\ ub = EL q bs /\
  a < LENGTH yb.bb_instructions /\ MEM y (EL a yb.bb_instructions).inst_outputs /\
  (if ph then j = 0 /\ a < phi_prefix_length yb.bb_instructions
   else a = phi_prefix_length yb.bb_instructions + j) /\
  MEM cb f.fn_blocks /\ b < LENGTH cb.bb_instructions /\ c = EL b cb.bb_instructions /\
  c.inst_opcode <> PHI /\ MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  cut = phi_prefix_length ub.bb_instructions + u /\
  (MEM (Var x) (EL cut ub.bb_instructions).inst_operands \/
   def_available_at f ub (SOME (EL cut ub.bb_instructions)) x) ==>
  ?l. (if ph then off r + j <= l else off r + j < l) /\ l < off q + u /\
      ?e t. EL l (FLAT (MAP SND rows)) = (e,f,c,t)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `r <= q` by
    (CCONTR_TAC >> `q < r` by decide_tac >>
     qspecl_then [`rows`,`q`,`r`,`u`] mp_tac le_visit_row_order >> gvs[] >> decide_tac) >>
  `EVERY (\b. MEM b f.fn_blocks) bs` by
    (simp[EVERY_MAP] >> simp[EVERY_MEM] >> qx_gen_tac `row` >> strip_tac >>
     `le_frame_block p f row` by fs[EVERY_MEM] >> Cases_on `row` >> fs[le_frame_block_def]) >>
  `!h. h < LENGTH rows ==> EL h bs = FST (EL h rows)` by simp[EL_MAP] >>
  `le_frame_block p f (EL q rows)` by fs[EVERY_EL] >>
  `cut < LENGTH ub.bb_instructions /\ MEM ub f.fn_blocks` by
    (drule_all dyn_copy_frame_row >> simp[]) >>
  `(EL cut ub.bb_instructions).inst_opcode <> PHI` by
    (irule dyn_copy_body_nonphi >> simp[] >> metis_tac[wf_function_bb_well_formed]) >>
  `?h. r <= h /\ h <= q /\ EL h bs = cb /\ (h = r ==> a < b) /\ (h = q ==> b < cut)` by
    (mp_tac (Q.INST [`j` |-> `b`, `k` |-> `cut`] dyn_copy_between_writes) >>
     impl_tac >- gvs[] >> simp[]) >>
  pop_assum strip_assume_tac >> `h < LENGTH rows` by decide_tac >>
  qabbrev_tac `pref = phi_prefix_length cb.bb_instructions` >>
  `pref <= b` by
    (CCONTR_TAC >> `b < phi_prefix_length cb.bb_instructions` by
       (fs[Abbr`pref`] >> decide_tac) >>
     `(EL b cb.bb_instructions).inst_opcode = PHI` by (irule phi_prefix_length_el_phi >> simp[]) >> gvs[]) >>
  qabbrev_tac `z = b - pref` >>
  `pref + z = b` by (fs[Abbr`z`] >> decide_tac) >>
  `z < LENGTH (SND (EL h rows))` by
    (Cases_on `h = q` >- (rpt (first_x_assum drule) >> gvs[] >> decide_tac) >>
     `SUC h < LENGTH rows` by decide_tac >>
     qpat_assum `!h. SUC h < LENGTH rows ==> _` drule >> fs[Abbr`pref`] >> decide_tac) >>
  qexists_tac `off h + z` >>
  conj_tac
  >- (Cases_on `h = r` >-
        (`a < b /\ yb = cb` by metis_tac[] >> Cases_on `ph` >> gvs[] >> decide_tac) >>
      `r < h` by decide_tac >>
      qspecl_then [`rows`,`r`,`h`,`j`] mp_tac le_visit_row_order >> simp[] >> decide_tac) >>
  conj_tac
  >- (Cases_on `h = q` >-
        (`b < cut /\ ub = cb` by metis_tac[] >> gvs[] >> decide_tac) >>
      `h < q` by decide_tac >>
      qspecl_then [`rows`,`h`,`q`,`z`] mp_tac le_visit_row_order >> simp[] >> decide_tac) >>
  `le_frame_block p f (EL h rows)` by fs[EVERY_EL] >>
  `off h + z = LENGTH (FLAT (MAP SND (TAKE h rows))) + z` by simp[] >>
  `EL (off h + z) (FLAT (MAP SND rows)) = EL z (SND (EL h rows))` by
    (qspecl_then [`rows`,`h`,`z`] mp_tac le_visit_row_lookup >> simp[]) >>
  `FST (EL h rows) = cb` by metis_tac[] >>
  mp_tac (Q.INST [`row` |-> `EL h rows`, `j` |-> `z`, `p` |-> `p`]
    dyn_copy_frame_row) >>
  gvs[Abbr`pref`] >> metis_tac[]
QED

Triviality dyn_copy_agreement_ind:
  !agree_pre agree_mid pwr swr is_copy (k:num).
  agree_pre 0 /\
  (!j. j <= k /\ ~pwr j /\ agree_pre j ==> agree_mid j) /\
  (!j. j < k ==> (is_copy j ==> agree_pre (SUC j)) /\ (~swr j /\ agree_mid j ==> agree_pre (SUC j))) /\
  (!j. j <= k /\ pwr j ==> ?h. j <= h /\ h < k /\ is_copy h) /\
  (!j. j < k /\ swr j ==> ?h. j < h /\ h < k /\ is_copy h) ==> agree_mid k
Proof
  rpt gen_tac >> strip_tac >>
  `!j. j <= k ==> agree_pre j \/ ?h. j <= h /\ h < k /\ is_copy h` by
    (Induct >- simp[] >> strip_tac >>
     `j < k /\ j <= k` by decide_tac >>
     Cases_on `is_copy j` >- metis_tac[] >>
     Cases_on `?h. SUC j <= h /\ h < k /\ is_copy h` >- simp[] >>
     `agree_pre j /\ ~pwr j /\ ~swr j` suffices_by metis_tac[] >>
     `!h. j <= h /\ h < k /\ is_copy h ==> F` by
       (rpt strip_tac >> `SUC j <= h` by (Cases_on `j = h` >> fs[] >> decide_tac) >> metis_tac[]) >>
     metis_tac[LESS_EQ]) >>
  `agree_pre k /\ ~pwr k` suffices_by metis_tac[LESS_EQ_REFL] >>
  `!h. ~(k <= h /\ h < k)` by decide_tac >> metis_tac[LESS_EQ_REFL]
QED

Triviality dyn_copy_row_at:
  wf_function f /\ EVERY (le_frame_block p f) rows /\
  vs = FLAT (MAP SND rows) /\
  off = (\r. LENGTH (FLAT (MAP SND (TAKE r rows)))) /\ m < LENGTH vs ==>
  ?r j bb a e t. r < LENGTH rows /\ j < LENGTH (SND (EL r rows)) /\ m = off r + j /\
    bb = FST (EL r rows) /\ a = phi_prefix_length bb.bb_instructions + j /\
    MEM bb f.fn_blocks /\ a < LENGTH bb.bb_instructions /\
    EL m vs = (e,f,EL a bb.bb_instructions,t) /\
    lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\ (block_entry_visit f t <=> j = 0)
Proof
  strip_tac >> `?r j. r < LENGTH rows /\ j < LENGTH (SND (EL r rows)) /\ m = off r + j` by
    (qspecl_then [`rows`,`m`] mp_tac le_visit_row_index >> gvs[]) >>
  pop_assum strip_assume_tac >>
  `EL m vs = EL j (SND (EL r rows))` by
    (qspecl_then [`rows`,`r`,`j`] mp_tac le_visit_row_lookup >> gvs[]) >>
  `le_frame_block p f (EL r rows)` by fs[EVERY_EL] >>
  drule_all dyn_copy_frame_row >> strip_tac >>
  qexistsl_tac [`r`,`j`] >> simp[] >> metis_tac[]
QED

Triviality dyn_copy_writer_followed:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  EVERY (le_frame_block p f) rows /\ is_fn_path f labels /\
  labels = MAP (\r. (FST r).bb_label) rows /\ fn_entry_label f = SOME (HD labels) /\
  (!h. SUC h < LENGTH rows ==>
    phi_prefix_length (FST (EL h rows)).bb_instructions + LENGTH (SND (EL h rows)) =
      LENGTH (FST (EL h rows)).bb_instructions) /\
  vs = FLAT (MAP SND rows) /\
  MEM c (fn_insts f) /\ c.inst_opcode <> PHI /\
  MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ def_available_at f bb (SOME i) x) /\
  m <= k /\ EL m vs = (ve,f,vi,t) /\
  (if ph then block_entry_visit f t /\
     (?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
       a < phi_prefix_length bb.bb_instructions /\ MEM y (EL a bb.bb_instructions).inst_outputs)
   else MEM y vi.inst_outputs) ==>
  ?h. (if ph then m <= h else m < h) /\ h < k /\ ?ev u. EL h vs = (ev,f,c,u)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> qabbrev_tac `off = \r. LENGTH (FLAT (MAP SND (TAKE r rows)))` >>
  `m < LENGTH vs` by decide_tac >>
  `off = (\r. LENGTH (FLAT (MAP SND (TAKE r rows))))` by simp[Abbr`off`] >>
  mp_tac (Q.INST [`m` |-> `m`, `off` |-> `off`, `f` |-> `f`, `p` |-> `p`,
    `rows` |-> `rows`, `vs` |-> `vs`] dyn_copy_row_at) >> impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`r`,`j`,`yb`,`a0`,`ee`,`tt`] strip_assume_tac) >>
  mp_tac (Q.INST [`m` |-> `k`, `off` |-> `off`, `f` |-> `f`, `p` |-> `p`,
    `rows` |-> `rows`, `vs` |-> `vs`] dyn_copy_row_at) >> impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`q`,`u`,`ub`,`cut`,`ue`,`ut`] strip_assume_tac) >>
  `?a. a < LENGTH yb.bb_instructions /\ MEM y (EL a yb.bb_instructions).inst_outputs /\
       (if ph then j = 0 /\ a < phi_prefix_length yb.bb_instructions else a = a0)` by
    (Cases_on `ph` >>
     qpat_x_assum `if _ then _ else _` (strip_assume_tac o REWRITE_RULE[COND_CLAUSES]) >>
     simp[] >-
      (`t = tt /\ j = 0` by metis_tac[pairTheory.PAIR_EQ] >>
       `bb = yb` by metis_tac[optionTheory.SOME_11] >> pop_assum SUBST_ALL_TAC >>
       `phi_prefix_length yb.bb_instructions <= LENGTH yb.bb_instructions` by simp[phi_prefix_length_le] >>
       `a < LENGTH yb.bb_instructions` by decide_tac >>
       qpat_x_assum `yb = FST _` SUBST_ALL_TAC >> qexists_tac `a` >> simp[]) >>
     metis_tac[pairTheory.PAIR_EQ, ADD_COMM]) >>
  pop_assum strip_assume_tac >>
  `?cb b. MEM cb f.fn_blocks /\ b < LENGTH cb.bb_instructions /\ c = EL b cb.bb_instructions` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, MEM_EL] >>
  pop_assum strip_assume_tac >>
  `i = EL cut ub.bb_instructions /\ s = ut` by
    (qpat_x_assum `EL k vs = (e,f,i,s)` mp_tac >> simp[]) >>
  `MEM (Var x) (EL cut ub.bb_instructions).inst_operands \/
   def_available_at f ub (SOME (EL cut ub.bb_instructions)) x` by
    (qpat_assum `MEM (Var x) i.inst_operands \/ _` strip_assume_tac
     >- (disj1_tac >> metis_tac[]) >>
     disj2_tac >> metis_tac[optionTheory.SOME_11]) >>
  `off r + j <= off q + u` by decide_tac >>
  qpat_x_assum `EL k vs = (e,f,i,s)` kall_tac >> qpat_x_assum `EL m vs = (ve,f,vi,t)` kall_tac >>
  qpat_x_assum `yb = FST _` SUBST_ALL_TAC >> qpat_x_assum `ub = FST _` SUBST_ALL_TAC >>
  qpat_x_assum `a0 = _` SUBST_ALL_TAC >> qpat_x_assum `cut = _` SUBST_ALL_TAC >>
  qpat_assum `m = off r + j` SUBST1_TAC >> qpat_assum `k = off q + u` SUBST1_TAC >>
  qpat_assum `vs = FLAT _` SUBST1_TAC >>
  match_mp_tac (Q.INST [`f` |-> `f`, `p` |-> `p`, `ph` |-> `ph`, `c` |-> `c`,
    `bs` |-> `MAP FST rows`, `yb` |-> `FST (EL r rows)`, `ub` |-> `FST (EL q rows)`,
    `cut` |-> `phi_prefix_length (FST (EL q rows)).bb_instructions + u`] dyn_copy_splice_visits) >>
  simp[Abbr`off`, EL_MAP, MAP_MAP_o, combinTheory.o_DEF, ADD_COMM] >>
  metis_tac[ADD_COMM]
QED

Triviality dyn_copy_visit_keeps:
  ~(block_entry_visit f t /\
     ?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
       a < phi_prefix_length bb.bb_instructions /\ MEM v (EL a bb.bb_instructions).inst_outputs) ==>
  FLOOKUP (visit_roots R (e,f,i,t)).re_vars v = FLOOKUP R.re_vars v
Proof
  Cases_on `block_entry_visit f t` >> simp[visit_roots_def] >>
  Cases_on `lookup_block t.vs_current_bb f.fn_blocks` >>
  simp[entry_roots_def] >> strip_tac >> irule dyn_copy_phi_keeps >> metis_tac[]
QED

Triviality dyn_copy_phi_keeps_x:
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = c) /\ c.inst_opcode <> PHI ==>
  FLOOKUP (visit_roots R (e,f,i,t)).re_vars x = FLOOKUP R.re_vars x
Proof
  strip_tac >> irule dyn_copy_visit_keeps >> strip_tac >>
  `a < LENGTH bb.bb_instructions` by
    (mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_length_le) >> decide_tac) >>
  `MEM (EL a bb.bb_instructions) (fn_insts f)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> qexists_tac `bb` >>
     metis_tac[lookup_block_MEM, EL_MEM]) >>
  `EL a bb.bb_instructions = c` by metis_tac[] >>
  `(EL a bb.bb_instructions).inst_opcode = PHI` by (irule phi_prefix_length_el_phi >> simp[]) >>
  qpat_x_assum `EL a _ = c` SUBST_ALL_TAC >> fs[]
QED

Triviality dyn_unrooted_writer:
  k < LENGTH vs /\ c.inst_opcode <> PHI /\ c.inst_outputs = [x] /\
  (!E:(string,num # num) fmap. gen_derived_root E c = NONE) /\ (!u. dyn_alloc_site c u = NONE) /\
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = c) /\
  (!j. j <= k ==> ?e i t. EL j vs = (e,f,i,t) /\ MEM i (fn_insts f)) ==>
  FLOOKUP (roots_at vs k).re_vars x = NONE
Proof
  strip_tac >>
  `!j. j <= k ==> FLOOKUP (roots_at vs j).re_vars x = NONE` suffices_by simp[] >>
  Induct
  >- (strip_tac >> qpat_assum `!j. j <= k ==> _` drule >> strip_tac >>
      simp[roots_at_def, empty_roots_def] >>
      metis_tac[dyn_copy_phi_keeps_x, empty_roots_def, FLOOKUP_EMPTY]) >>
  strip_tac >> `j <= k /\ j < LENGTH vs` by decide_tac >>
  qpat_assum `!j. j <= k ==> ?e i t. _` (fn th =>
    qpat_assum `j <= k` (strip_assume_tac o MATCH_MP th)) >>
  qpat_assum `!j. j <= k ==> ?e i t. _` (fn th =>
    qpat_assum `SUC j <= k` (strip_assume_tac o MATCH_MP th)) >>
  rename1 `EL (SUC j) vs = (en,f,next,u)` >>
  simp[Once roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def] >>
  `!R. FLOOKUP (visit_roots R (en,f,next,u)).re_vars x = FLOOKUP R.re_vars x` by
    metis_tac[dyn_copy_phi_keeps_x] >>
  simp[] >> Cases_on `i = c`
  >- (qpat_assum `!E. gen_derived_root E _ = NONE` (fn th =>
        gvs[Once roots_at_def,gen_step_def,th,FLOOKUP_set_prov])) >>
  `~MEM x i.inst_outputs` by metis_tac[] >>
  simp[le_dyn_step_vars_unchanged] >> fs[roots_at_def]
QED

Triviality dyn_copy_eval_agree:
  k < LENGTH vs /\ x <> y /\
  c.inst_opcode <> PHI /\ c.inst_outputs = [x] /\
  (!E:(string,num # num) fmap. gen_derived_root E c = op_root E (Var y)) /\ (!u. dyn_alloc_site c u = NONE) /\
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = c) /\
  (!j. j <= k ==> ?e i t. EL j vs = (e,f,i,t) /\ MEM i (fn_insts f)) /\
  (!m e i t ph. m <= k /\ EL m vs = (e,f,i,t) /\
    (if ph then block_entry_visit f t /\
       (?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
         a < phi_prefix_length bb.bb_instructions /\ MEM y (EL a bb.bb_instructions).inst_outputs)
     else MEM y i.inst_outputs) ==>
    ?h. (if ph then m <= h else m < h) /\ h < k /\ ?ev u. EL h vs = (ev,f,c,u)) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  strip_tac >>
  qabbrev_tac `same_root = \R:root_env. FLOOKUP R.re_vars x = FLOOKUP R.re_vars y` >>
  qabbrev_tac `prior_roots = \j. FOLDL visit_step empty_roots (TAKE j vs)` >>
  qabbrev_tac `is_copy = \j. ?e t. EL j vs = (e,f,c,t)` >>
  qabbrev_tac `pwr = \j. ?e i t. EL j vs = (e,f,i,t) /\ block_entry_visit f t /\
     ?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
       a < phi_prefix_length bb.bb_instructions /\ MEM y (EL a bb.bb_instructions).inst_outputs` >>
  qabbrev_tac `swr = \j. ?e i t. EL j vs = (e,f,i,t) /\ MEM y i.inst_outputs` >>
  `same_root (roots_at vs k)` suffices_by simp[Abbr`same_root`] >>
  qspecl_then [`\j. same_root ((prior_roots:num -> root_env) j)`,
    `\j. same_root (roots_at vs j)`, `pwr`,`swr`,`is_copy`,`k`]
    (match_mp_tac o BETA_RULE) dyn_copy_agreement_ind >>
  conj_tac >- simp[Abbr`same_root`, Abbr`prior_roots`, empty_roots_def] >>
  conj_tac >-
    (rpt strip_tac >> qpat_assum `!j. j <= k ==> _` drule >> strip_tac >>
     `roots_at vs j = visit_roots (prior_roots j) (e,f,i,t)` by
       simp[roots_at_def, Abbr`prior_roots`] >>
     `FLOOKUP (roots_at vs j).re_vars x = FLOOKUP (prior_roots j).re_vars x` by
       (asm_rewrite_tac[] >> irule dyn_copy_phi_keeps_x >> qexists_tac `c` >> simp[]) >>
     `FLOOKUP (roots_at vs j).re_vars y = FLOOKUP (prior_roots j).re_vars y` by
       (asm_rewrite_tac[] >> irule dyn_copy_visit_keeps >> fs[Abbr`pwr`] >> metis_tac[]) >>
     fs[Abbr`same_root`]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> `j <= k /\ j < LENGTH vs` by decide_tac >>
     qpat_assum `!j. j <= k ==> _` drule >> strip_tac >>
     `prior_roots (SUC j) = gen_step i t (roots_at vs j)` by
       simp[Abbr`prior_roots`, Once roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def] >>
     simp[Abbr`same_root`] >> conj_tac
     >- (simp[Abbr`is_copy`] >> rpt strip_tac >> `i = c` by metis_tac[pairTheory.PAIR_EQ] >>
         gvs[] >> qpat_assum `!E. gen_derived_root E _ = _` (fn th =>
           simp[gen_step_def,th,op_root_def,FLOOKUP_set_prov])) >>
     strip_tac >> Cases_on `i = c` >- (gvs[] >> qpat_assum `!E. gen_derived_root E _ = _` (fn th =>
           simp[gen_step_def,th,op_root_def,FLOOKUP_set_prov])) >>
     `~MEM x i.inst_outputs /\ ~MEM y i.inst_outputs` by (fs[Abbr`swr`] >> metis_tac[]) >>
     simp[le_dyn_step_vars_unchanged] >> fs[Abbr`same_root`]) >>
  simp[Abbr`is_copy`, Abbr`swr`, Abbr`pwr`] >> conj_tac
  >- (rpt strip_tac >> qpat_assum `!m e i t ph. _` (mp_tac o Q.SPECL [`j`,`e`,`i`,`t`,`T`]) >>
      pure_rewrite_tac[COND_CLAUSES] >> disch_then irule >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> `j <= k` by decide_tac >>
  qpat_assum `!m e i t ph. _` (mp_tac o Q.SPECL [`j`,`e`,`i`,`t`,`F`]) >>
  pure_rewrite_tac[COND_CLAUSES] >> disch_then irule >> simp[]
QED

(* Copy elimination (AssignElim) under dyn_kept: a fixed substitution
   relation fails env_corr where the target variable is defined before the
   eliminated source copy, so the eliminated variable is free and the
   source run supplies that it carries the root of what it copied.  The
   frame's run starts at the function's entry (fn_entry_state, as
   trace_function and setup_callee start it), where ssa_weak's paths start.
   wf_function makes the run's block the one whose definitions ssa_weak
   counts (distinct labels), its exit the last instruction's successors
   that ssa_weak's paths follow (well-formed blocks), and each use a
   single position in its block (distinct instruction ids). *)
Theorem dyn_root_writer_link:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode <> PHI /\
  MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  (!E:(string,num # num) fmap. gen_derived_root E c = op_root E (Var y)) /\ (!u. dyn_alloc_site c u = NONE) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ def_available_at f bb (SOME i) x) /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> Cases_on `x = y` >- simp[] >>
  qspecl_then [`n`,`d`,`s0`] mp_tac
    (Q.INST [`fn` |-> `f`, `p` |-> `p`, `ctx` |-> `C`] le_trace_blocks_frame_path) >>
  impl_tac >- simp[] >> strip_tac >>
  `vs = FLAT (MAP SND rows)` by metis_tac[] >>
  qpat_x_assum `vs = frame_visits _ _` kall_tac >>
  `rows <> []` by (strip_tac >> gvs[]) >>
  qabbrev_tac `labels = MAP (\r. (FST r).bb_label) rows` >>
  `fn_entry_label f = SOME (HD labels)` by (Cases_on `rows` >> gvs[Abbr`labels`, o1PassLiftTheory.fn_entry_state_def]) >>
  `ssa_form f /\ fn_defs_reach_uses f` by fs[venomWeakSsaDefsTheory.ssa_weak_def] >>
  match_mp_tac (Q.INST [`c` |-> `c`,`f` |-> `f`] dyn_copy_eval_agree) >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule ssa_form_output_unique >>
      metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, MEM]) >>
  conj_tac
  >- (rpt strip_tac >> `j < LENGTH vs` by decide_tac >>
      mp_tac (Q.INST [`m` |-> `j`, `off` |-> `\r. LENGTH (FLAT (MAP SND (TAKE r rows)))`,
        `f` |-> `f`, `p` |-> `p`, `rows` |-> `rows`, `vs` |-> `vs`] dyn_copy_row_at) >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl_tac [`e'`,`EL a bb.bb_instructions`,`t`] >>
      conj_tac >- metis_tac[] >>
      metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, EL_MEM]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`rows` |-> `rows`, `p` |-> `p`, `labels` |-> `labels`,
    `e` |-> `e`, `i` |-> `i`, `s` |-> `s`, `ve` |-> `e'`, `vi` |-> `i'`, `t` |-> `t`]
    dyn_copy_writer_followed) >> simp[Abbr`labels`] >> metis_tac[]
QED

Triviality dyn_copy_root_link:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ def_available_at f bb (SOME i) x) /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`C` |-> `C`, `c` |-> `c`, `d` |-> `d`, `n` |-> `n`,
    `p` |-> `p`, `s0` |-> `s0`, `e` |-> `e`, `i` |-> `i`, `s` |-> `s`] dyn_root_writer_link) >>
  simp[gen_derived_root_def,dyn_alloc_site_def]
QED

Theorem dyn_copy_root_agree:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ MEM (Var x) i.inst_operands /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  metis_tac[dyn_copy_root_link]
QED

Theorem dyn_copy_chain_root_agree:
  !f s0 x k vs e i s p d n C.
    wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
    k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ MEM (Var x) i.inst_operands /\
    vs = frame_visits p (trace_blocks p d n C f s0) ==>
    FLOOKUP (roots_at vs k).re_vars x =
      op_root (roots_at vs k).re_vars
        (assign_elim_resolve (assign_elim_copy f) (SUC (LENGTH (fn_insts f))) (Var x))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`n`,`d`,`s0`] mp_tac (Q.INST [`fn` |-> `f`, `p` |-> `p`, `ctx` |-> `C`]
    le_trace_blocks_frame_path) >> impl_tac >- simp[] >> strip_tac >>
  `vs = FLAT (MAP SND rows)` by metis_tac[] >>
  qabbrev_tac `labels = MAP (\r. (FST r).bb_label) rows` >>
  qabbrev_tac `off = \r. LENGTH (FLAT (MAP SND (TAKE r rows)))` >>
  `ssa_form f /\ fn_defs_reach_uses f` by fs[venomWeakSsaDefsTheory.ssa_weak_def] >>
  mp_tac (Q.INST [`m` |-> `k`, `vs` |-> `vs`, `f` |-> `f`, `p` |-> `p`, `rows` |-> `rows`,
    `off` |-> `off`] dyn_copy_row_at) >> impl_tac >- simp[Abbr`off`] >>
  disch_then (qx_choosel_then [`q`,`j`,`bb`,`a`,`ve`,`t`] strip_assume_tac) >>
  `i = EL a bb.bb_instructions /\ s = t` by metis_tac[pairTheory.PAIR_EQ] >>
  `q < LENGTH labels /\ fn_entry_label f = SOME (HD labels)` by
    (Cases_on `rows` >> gvs[Abbr`labels`, o1PassLiftTheory.fn_entry_state_def]) >>
  `fn_reachable f bb.bb_label` by
    (drule_all is_fn_path_prefix_at >> strip_tac >>
     mp_tac (Q.SPECL [`f`,`TAKE (SUC q) labels`] is_fn_path_rtc) >>
     fs[Abbr`labels`, EL_MAP, fn_reachable_def]) >>
  `def_available_at f bb (SOME i) x` by
    (`bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
     `phi_prefix_length bb.bb_instructions <= a` by decide_tac >>
     `i.inst_opcode <> PHI` by metis_tac[dyn_copy_body_nonphi] >>
     metis_tac[dyn_path_use_available, EL_MEM]) >>
  `!m. m <= k ==> ?ev u z. EL m vs = (ev,f,u,z) /\ MEM u (fn_insts f)` by
    (rpt strip_tac >> `m < LENGTH vs` by decide_tac >>
     mp_tac (Q.INST [`m` |-> `m`, `vs` |-> `vs`, `f` |-> `f`, `p` |-> `p`, `rows` |-> `rows`,
       `off` |-> `off`] dyn_copy_row_at) >> simp[Abbr`off`] >>
     metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, EL_MEM]) >>
  qabbrev_tac `R = (roots_at vs k).re_vars` >>
  `!v src. def_available_at f bb (SOME i) v /\ FLOOKUP (assign_elim_copy f) v = SOME src ==>
           FLOOKUP R v = op_root R src` by
    (rpt strip_tac >> drule assign_elim_copy_lookup >>
     disch_then (qx_choosel_then [`cb`,`copy`] strip_assume_tac) >>
     `MEM copy (fn_insts f) /\ copy.inst_opcode = ASSIGN` by
       (fs[passSharedDefsTheory.is_forwardable_assign_def, unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
     Cases_on `?y. src = Var y` >- (fs[op_root_def, Abbr`R`] >> metis_tac[dyn_copy_root_link]) >>
     `op_root R src = NONE` by (Cases_on `src` >> gvs[op_root_def]) >>
     simp[Abbr`R`] >>
     match_mp_tac (Q.INST [`c` |-> `copy`, `f` |-> `f`, `x` |-> `v`] dyn_unrooted_writer) >>
     fs[gen_derived_root_def,dyn_alloc_site_def] >>
     `!E:(string,num # num) fmap. op_root E src = NONE` by (Cases_on `src` >> gvs[op_root_def]) >>
     metis_tac[ssa_form_output_unique, unitLabelMapIdentityTheory.fn_insts_MEM, MEM]) >>
  `!N v. def_available_at f bb (SOME i) v ==>
         FLOOKUP R v = op_root R (assign_elim_resolve (assign_elim_copy f) N (Var v))`
    suffices_by metis_tac[] >>
  Induct >- simp[assign_elim_resolve_def, op_root_def] >>
  rpt strip_tac >> PURE_ONCE_REWRITE_TAC [assign_elim_resolve_def] >>
  Cases_on `FLOOKUP (assign_elim_copy f) v` >- simp[op_root_def] >>
  rename1 `FLOOKUP (assign_elim_copy f) v = SOME src` >>
  `FLOOKUP R v = op_root R src` by metis_tac[] >>
  Cases_on `src` >> simp[Once assign_elim_resolve_def] >>
  rename1 `FLOOKUP (assign_elim_copy f) v = SOME (Var w)` >>
  `def_available_at f bb (SOME i) w` by (drule_all assign_elim_copy_available >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[op_root_def]
QED

(* ===== Row 51: AssignElimination's consumer ===== *)

(* Row 51's visit pairs.  The landed AssignElimination proof already has
   the state relation (state_equiv off the copied variables) and the
   position map (the target cursor counts retained instructions), in
   assign_elim_exec_suffix; value agreement is
   assign_elim_frame_subst_operand with eval_operand_equiv.  What it does
   not have, stated here: decode windows and revert forwardings at the
   shifted positions, and the pair at those positions. *)

Triviality ae_target_vars_outside_copy:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM v (fn_ir_vars (assign_elim_function fn)) ==>
  v NOTIN FDOM (assign_elim_copy fn)
Proof
  strip_tac >>
  qpat_x_assum `MEM v (fn_ir_vars _)` (strip_assume_tac o REWRITE_RULE [fn_ir_vars_member]) >>
  rename1 `MEM j tb.bb_instructions` >>
  qpat_x_assum `MEM tb _` (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
  gvs[pin_list_mem, inst_uses_def, MEM_operand_vars_eq_Var] >>
  rename1 `MEM i bb.bb_instructions` >>
  Cases_on `v IN FDOM (assign_elim_copy fn)` >> simp[]
  >- (qpat_x_assum `v IN FDOM _` (strip_assume_tac o REWRITE_RULE [assign_elim_copy_domain]) >>
      `MEM i (fn_insts fn) /\ MEM v i.inst_outputs` by
        (conj_tac >- metis_tac[MEM_fn_insts] >>
         Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def]) >>
      fs[wf_ssa_def] >> metis_tac[allocaRemapSSATheory.ssa_unique_output,MEM]) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def,MEM_MAP]
  >- metis_tac[assign_elim_phi_operand_kept] >>
  rename1 `Var v = subst_op_map (assign_elim_copies fn) op` >>
  Cases_on `op` >> gvs[subst_op_map_def] >>
  rename1 `MEM (Var u) i.inst_operands` >>
  `ssa_form fn /\ fn_defs_reach_uses fn` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `def_available_at fn bb (SOME i) u` by
    (fs[wf_ssa_def,def_dominates_uses_def] >>
     qpat_x_assum `!bb inst. _` (qspecl_then [`bb`,`i`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `point` |-> `SOME i`,
    `v` |-> `u`, `w` |-> `v`] assign_elim_subst_available) >>
  simp[subst_op_map_def]
QED

Theorem decode_read_at_transport_window:
  !f g b c s t i j.
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME c /\
  get_instruction b s.vs_inst_idx = SOME i /\
  get_instruction c t.vs_inst_idx = SOME j /\
  MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ j.inst_outputs = i.inst_outputs /\
  (!m u out. read_window_anchored b.bb_instructions s.vs_inst_idx m /\
    step_inst_base i s = OK u /\ i.inst_outputs = [out] ==>
    ?n v. read_window_anchored c.bb_instructions t.vs_inst_idx n /\
      step_inst_base j t = OK v /\
      !w. pure_decode_run
        (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) b.bb_instructions))
        (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx) ==>
      pure_decode_run
        (TAKE (n - t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) c.bb_instructions))
        (update_var out w v with vs_inst_idx := SUC t.vs_inst_idx)) /\
  decode_read_at f i s ==> decode_read_at g j t
Proof
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `decode_read_at f i s` mp_tac >>
  mp_tac (Q.INST [`fn` |-> `g`, `bb` |-> `c`, `s` |-> `t`, `inst` |-> `j`] decode_read_at_window) >>
  impl_tac >- simp[] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `b`, `s` |-> `s`, `inst` |-> `i`] decode_read_at_window) >>
  impl_tac >- simp[] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  strip_tac >> simp[] >>
  qpat_x_assum `!m u out. _` (qspecl_then [`m`,`u`,`out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> qexistsl_tac [`n`,`v`] >> fs[]
QED

Theorem ae_decode_read_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C f s0 i s /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) /\
  decode_read_at f i s ==>
  decode_read_at f' i' t
Proof
  strip_tac >> qpat_x_assum `f' = _` SUBST_ALL_TAC >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `fn_reachable f bb.bb_label` by
    metis_tac[assign_elim_frame_direct_copy] >>
  `tb.bb_instructions = FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
       bb.bb_instructions)` by
    (`MEM tb (assign_elim_function f).fn_blocks /\ tb.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM,lookup_block_label] >>
     qpat_x_assum `MEM tb _` (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
     gvs[] >> metis_tac[same_label_same_block]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `inst` |-> `i`, `s` |-> `s`, `bb` |-> `bb`]
    decode_read_at_window) >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_assum `decode_read_at f i s`
    (strip_assume_tac o REWRITE_RULE [th])) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
   t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = i'` by
    gvs[get_instruction_def] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    metis_tac[DROP_CONS_EL] >>
  `~is_forwardable_assign (phi_used_vars f) i /\ i.inst_opcode <> PHI` by
    (conj_tac >- (strip_tac >> drule assign_elim_forwardable_shape >> fs[]) >> fs[]) >>
  `i' = subst_operands_map (assign_elim_copies f) i` by
    (qpat_x_assum `DROP t.vs_inst_idx tb.bb_instructions = _` mp_tac >>
     simp[assign_elim_inst_def] >> strip_tac >> metis_tac[get_instruction_drop,optionTheory.SOME_11]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`,
    `k` |-> `s.vs_inst_idx`, `n` |-> `t.vs_inst_idx`] ae_stop_position) >>
  impl_tac >- (fs[subst_operands_map_def] >> metis_tac[]) >> strip_tac >>
  rename1 `read_window_anchored _ _ m` >>
  rename1 `step_inst_base i s = OK source_post` >>
  rename1 `i.inst_outputs = [out]` >>
  qabbrev_tac `m' = LENGTH (FILTER (\i. ~ae_deleted f i) (TAKE m bb.bb_instructions))` >>
  `read_window_anchored tb.bb_instructions t.vs_inst_idx m'` by
    (mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `k` |-> `s.vs_inst_idx`,
      `m` |-> `m`, `k'` |-> `t.vs_inst_idx`, `m'` |-> `m'`, `ys` |-> `tb.bb_instructions`]
      ae_block_anchored) >> simp[Abbr `m'`]) >>
  qabbrev_tac `xs = TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` >>
  `TAKE (m' - t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) tb.bb_instructions) =
     MAP (subst_operands_map (assign_elim_copies f)) (FILTER (\i. ~ae_deleted f i) xs)` by
    (mp_tac (Q.INST [`fn` |-> `f`, `xs` |-> `bb.bb_instructions`, `ys` |-> `tb.bb_instructions`,
      `k` |-> `s.vs_inst_idx`, `m` |-> `m`, `k'` |-> `t.vs_inst_idx`, `m'` |-> `m'`]
      ae_block_window_slice) >> simp[Abbr `m'`,Abbr `xs`]) >>
  `i::xs = TAKE (SUC (m - s.vs_inst_idx)) (DROP s.vs_inst_idx bb.bb_instructions)` by
    simp[Abbr `xs`] >>
  `?b pre post. MEM b f.fn_blocks /\ fn_reachable f b.bb_label /\
     b.bb_instructions = pre ++ (i::xs) ++ post` by
    (mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `k` |-> `s.vs_inst_idx`,
      `n` |-> `SUC (m - s.vs_inst_idx)`] ae_window_slice) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `i::xs = TAKE _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     disch_then ACCEPT_TAC) >>
  `(!v. v NOTIN FDOM (assign_elim_copy f) ==> lookup_var v t = lookup_var v s) /\
     execution_frame t = execution_frame s` by
    (qpat_x_assum `state_equiv _ _ _` mp_tac >>
     simp[state_equiv_def,execution_equiv_def,lookup_var_def,stateFrameTheory.execution_frame_def] >>
     metis_tac[]) >>
  `t.vs_labels = s.vs_labels` by metis_tac[execution_frame_fields] >>
  `!v. MEM v (fn_ir_vars (assign_elim_function f)) ==> lookup_var v t = lookup_var v s` by
    metis_tac[ae_target_vars_outside_copy] >>
  `!x r. FLOOKUP (assign_elim_copies f) x = SOME r /\
    def_available_at f bb (SOME i) x ==> lookup_var x s = eval_operand r t` by
    (rpt strip_tac >>
     `eval_operand r s = lookup_var x s` by
       (irule ae_available_copy_value >> qexistsl_tac [`C`,`bb`,`f`,`i`,`s0`] >> simp[]) >>
     `subst_op_map (assign_elim_copies f) (Var x) = r` by simp[subst_op_map_def] >>
     Cases_on `r` >> fs[eval_operand_def] >> metis_tac[assign_elim_subst_available]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `p` |-> `s.vs_inst_idx`,
    `u` |-> `s`, `v` |-> `t`, `xs` |-> `i::xs`, `len` |-> `SUC (m - s.vs_inst_idx)`]
    ae_stop_window_inputs) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `i` |-> `i`, `xs` |-> `xs`, `s` |-> `s`,
    `t` |-> `t`, `u` |-> `source_post`, `out` |-> `out`] ae_window_read_stutter) >>
  impl_tac >-
    (rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- (qexistsl_tac [`b`,`pre`,`post`] >> asm_rewrite_tac[])
     >> first_assum ACCEPT_TAC) >>
  disch_then (CHOOSE_THEN (map_every ASSUME_TAC o CONJUNCTS)) >>
  match_mp_tac (Q.SPECL [`f`,`assign_elim_function f`,`bb`,`tb`,`s`,`t`,`i`,`i'`]
    decode_read_at_transport_window) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- fs[subst_operands_map_def]) >>
  conj_tac >- (rpt strip_tac >> qexists_tac `m'` >>
    qpat_assum `step_inst_base (subst_operands_map _ _) _ = OK _` (EXISTS_TAC o rand o rhs o concl) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `TAKE (m' - _) _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_x_assum `!w. pure_decode_run (MAP _ _) _` mp_tac >> gvs[]) >>
  first_assum ACCEPT_TAC
QED

(* Statement only: nothing reads toward a run at a revert-forward visit. *)
Theorem ae_revert_forward_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C f s0 i s /\
  ~is_forwardable_assign (phi_used_vars f) i /\
  in_revert_forward f s ==>
  in_revert_forward f' t
Proof
  strip_tac >> qpat_x_assum `f' = _` SUBST_ALL_TAC >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `fn_reachable f bb.bb_label` by metis_tac[assign_elim_frame_direct_copy] >>
  `tb.bb_instructions = MAP (subst_operands_map (assign_elim_copies f))
      (FILTER (\i. ~ae_deleted f i) bb.bb_instructions)` by
    (`MEM tb (assign_elim_function f).fn_blocks /\ tb.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM,lookup_block_label] >>
     qpat_x_assum `MEM tb _` (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
     `bb' = bb` by (gvs[] >> metis_tac[same_label_same_block]) >>
     gvs[] >> metis_tac[ae_block_filter]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    fs[get_instruction_def] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    metis_tac[DROP_CONS_EL] >>
  `?j. get_instruction tb t.vs_inst_idx = SOME j /\ j.inst_id = i.inst_id` by
    (`DROP t.vs_inst_idx tb.bb_instructions =
        (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies f) i) ::
        FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
          (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
       (qpat_x_assum `DROP t.vs_inst_idx tb.bb_instructions = _` mp_tac >>
        Cases_on `i.inst_opcode = PHI` >> simp[assign_elim_inst_def]) >>
     drule get_instruction_drop >> metis_tac[pin_kept_fields]) >>
  `t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = j` by
    fs[get_instruction_def] >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`,
    `k` |-> `s.vs_inst_idx`, `n` |-> `t.vs_inst_idx`] ae_stop_position) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `revert_forward_at bb s.vs_inst_idx` by
    (qpat_x_assum `in_revert_forward f s` mp_tac >> simp[in_revert_forward_def]) >>
  simp[in_revert_forward_def] >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`, `k` |-> `s.vs_inst_idx`]
    ae_revert_forward_at) >> simp[]
QED

(* The pair at shifted positions, S2's analogue, at V = dyn_kept of the
   target's variables; the copy-root facts at the source visit's roots R
   are hypotheses (variable chain ends, and literal or label ends). *)
Theorem ae_visit_pair_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  ~is_forwardable_assign (phi_used_vars f) i /\ frame_reach C f s0 i s /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) /\
  (!x y. MEM (Var x) i.inst_operands /\
         FLOOKUP (assign_elim_copies f) x = SOME (Var y) ==>
         FLOOKUP R.re_vars x = FLOOKUP R.re_vars y) /\
  (!x c. MEM (Var x) i.inst_operands /\
         FLOOKUP (assign_elim_copies f) x = SOME c /\ (!y. c <> Var y) ==>
         FLOOKUP R.re_vars x = NONE) ==>
  visit_pair_roots_ok (dyn_kept (set (fn_ir_vars f'))) R' R
    (e',f',i',t) (e,f,i,s)
Proof
  strip_tac >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
   MEM tb f'.fn_blocks` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
   t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = i'` by
    fs[get_instruction_def] >>
  `MEM i bb.bb_instructions /\ MEM i' tb.bb_instructions` by metis_tac[EL_MEM] >>
  `inst_wf i` by (fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[]) >>
  `i' = subst_operands_map (assign_elim_copies f) i` by
    (`DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[DROP_CONS_EL] >>
     `DROP t.vs_inst_idx tb.bb_instructions =
       (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies f) i) ::
       FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
         (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
       (qpat_x_assum `DROP t.vs_inst_idx tb.bb_instructions = _` mp_tac >>
        Cases_on `i.inst_opcode = PHI` >> simp[assign_elim_inst_def]) >>
     `(EL t.vs_inst_idx tb.bb_instructions).inst_id = i.inst_id` by
       (drule get_instruction_drop >> simp[] >> metis_tac[pin_kept_fields]) >>
     mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`,
       `k` |-> `s.vs_inst_idx`, `n` |-> `t.vs_inst_idx`] ae_stop_position) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  qabbrev_tac `opmap = subst_op_map (assign_elim_copies f)` >>
  `i'.inst_opcode = i.inst_opcode /\ i'.inst_id = i.inst_id /\
   i'.inst_outputs = i.inst_outputs /\ i'.inst_operands = MAP opmap i.inst_operands` by
    simp[subst_operands_map_def,Abbr `opmap`] >>
  `!op v. MEM op i.inst_operands /\ opmap op = Var v ==> MEM v (fn_ir_vars f')` by
    (rpt strip_tac >> irule (iffRL fn_ir_vars_member) >>
     qexistsl_tac [`tb`,`i'`] >> simp[inst_uses_def,MEM_operand_vars_eq_Var,MEM_MAP] >>
     metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> op_root R.re_vars (opmap op) = op_root R.re_vars op` by
    (Cases >> simp[Abbr `opmap`,subst_op_map_def,op_root_def] >> rpt strip_tac >>
     rename1 `MEM (Var v) i.inst_operands` >>
     Cases_on `FLOOKUP (assign_elim_copies f) v` >> simp[] >>
     rename1 `FLOOKUP (assign_elim_copies f) v = SOME r` >>
     Cases_on `r` >> fs[] >> metis_tac[]) >>
  `!op. i.inst_opcode <> PHI /\ MEM op i.inst_operands ==>
     eval_operand (opmap op) t = eval_operand op s` by
    (rpt strip_tac >>
     `eval_operand (opmap op) s = eval_operand op s` by
       metis_tac[assign_elim_frame_subst_operand,Abbr `opmap`] >>
     `eval_operand (opmap op) s = eval_operand (opmap op) (t with vs_inst_idx := s.vs_inst_idx)` by
       (irule eval_operand_equiv >> qexists_tac `FDOM (assign_elim_copy f)` >>
        simp[] >> metis_tac[assign_elim_frame_subst_operand,Abbr `opmap`]) >>
     pop_assum mp_tac >> Cases_on `opmap op` >> simp[eval_operand_def,lookup_var_def]) >>
  `t.vs_fmp = s.vs_fmp` by
    fs[state_equiv_def,execution_equiv_def,stateFrameTheory.execution_frame_def,venom_state_component_equality] >>
  `dyn_alloc_site i' t = dyn_alloc_site i s` by
    (Cases_on `i.inst_opcode = BUMP` >> Cases_on `i.inst_opcode = DALLOCA` >>
     fs[dyn_alloc_site_def] >>
     namedCases_on `i.inst_operands` ["","a rest"] >> fs[] >>
     namedCases_on `rest` ["","b tail"] >> fs[] >> Cases_on `tail` >> fs[]) >>
  `decode_read_at f i s ==> decode_read_at f' i' t` by metis_tac[ae_decode_read_shift] >>
  `in_revert_forward f s ==> in_revert_forward f' t` by metis_tac[ae_revert_forward_shift] >>
  simp[visit_pair_roots_ok_def] >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `dyn_alloc_site i s` >>
      fs[gen_step_def,env_corr_def] >>
      Cases_on `i.inst_outputs` >> gvs[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
      rw[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >> gvs[] >> rpt (IF_CASES_TAC >> simp[]))
  >- (rpt strip_tac >> match_mp_tac dyn_set_prov_corr >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- simp[] >>
      conj_tac >- simp[] >>
      match_mp_tac dyn_root_operands_corr >>
      conj_tac >- simp[subst_operands_map_def] >>
      `(subst_operands_map (assign_elim_copies f) i).inst_operands = MAP opmap i.inst_operands` by
        simp[subst_operands_map_def,Abbr `opmap`] >>
      pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
      simp[LIST_REL_EL_EQN,EL_MAP] >>
      qx_gen_tac `idx` >> strip_tac >>
      qabbrev_tac `op = EL idx i.inst_operands` >>
      `MEM op i.inst_operands` by simp[Abbr `op`,EL_MEM] >>
      `op_root R.re_vars (opmap op) = op_root R.re_vars op` by metis_tac[] >>
      pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      Cases_on `opmap op` >> fs[op_root_def,env_corr_def,MEM_EL] >> metis_tac[]) >>
  qx_genl_tac [`ops'`,`target_var`,`r`] >> strip_tac >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> DRET` by
    (conj_tac >> strip_tac >> fs[subst_operands_map_def,mem_read_ops_def,mem_write_ops_def]) >>
  `subst_operands_map (assign_elim_copies f) i = i with inst_operands := MAP opmap i.inst_operands` by
    simp[subst_operands_map_def,Abbr `opmap`] >>
  pop_assum (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `source_memory_read_ranges (i with inst_operands := MAP opmap i.inst_operands) t =
      source_memory_read_ranges i s /\
    source_memory_write_ranges (i with inst_operands := MAP opmap i.inst_operands) t =
      source_memory_write_ranges i s` by
    (match_mp_tac keep2_ranges_map >> simp[Abbr `opmap`,subst_op_map_def]) >>
  `~decode_read_at f i s` by metis_tac[] >>
  `?ops. opmap ops.iao_ofst = Var target_var /\
    ((mem_write_ops i = SOME ops /\ MEM r (source_memory_write_ranges i s)) \/
     (mem_read_ops i = SOME ops /\ MEM r (source_memory_read_ranges i s)))` by
    (drule_then (qspec_then `opmap` assume_tac) mem_write_address_map >>
     drule_then (qspec_then `opmap` assume_tac) mem_read_address_map >>
     Cases_on `mem_write_ops i` >> Cases_on `mem_read_ops i` >> fs[] >> metis_tac[optionTheory.SOME_11]) >>
  `MEM ops.iao_ofst i.inst_operands` by metis_tac[dyn_mem_offset_operand] >>
  `?v. ops.iao_ofst = Var v` by
    (Cases_on `ops.iao_ofst` >> fs[Abbr `opmap`,subst_op_map_def]) >>
  `MEM (Var v) i.inst_operands /\ opmap (Var v) = Var target_var` by metis_tac[] >>
  `MEM target_var (fn_ir_vars f')` by metis_tac[] >>
  `FLOOKUP R.re_vars v = FLOOKUP R.re_vars target_var` by
    (qpat_x_assum `!op. MEM op _ ==> op_root _ _ = _` (qspec_then `Var v` mp_tac) >>
     simp[op_root_def]) >>
  qexistsl_tac [`ops`,`v`] >> simp[] >> metis_tac[]
QED

Triviality ae_reached_visit_step:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  frame_reach C f s0 i s /\ i.inst_opcode <> PHI /\ o2_label_positions_ok i /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
  if is_forwardable_assign (phi_used_vars f) i then
    ?u. step_inst fuel C i s = OK u /\
        state_equiv (FDOM (assign_elim_copy f)) u (t with vs_inst_idx := u.vs_inst_idx)
  else
    lift_result (\u v. state_equiv (FDOM (assign_elim_copy f)) u
                         (v with vs_inst_idx := u.vs_inst_idx))
      (execution_equiv (FDOM (assign_elim_copy f))) (execution_equiv (FDOM (assign_elim_copy f)))
      (step_inst fuel C i s) (step_inst fuel C (subst_operands_map (assign_elim_copies f) i) t)
Proof
  strip_tac >> Cases_on `is_forwardable_assign (phi_used_vars f) i` >> simp[]
  >- (drule assign_elim_forwardable_shape >> strip_tac >>
      `MEM i (fn_insts f)` by
        (drule frame_reach_active >> simp[active_inst_def] >>
         metis_tac[MEM_fn_insts,EL_MEM]) >>
      `?w. eval_operand op s = SOME w` by
        (namedCases_on `op` ["word","name","label"] >- simp[eval_operand_def]
         >- (`name IN FDOM s.vs_vars` by metis_tac[sue_frame_reach_operand_defined,MEM] >>
             simp[eval_operand_def,lookup_var_def,FLOOKUP_DEF]) >>
         qpat_x_assum `o2_label_positions_ok i` mp_tac >>
         PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >> simp[] >>
         PURE_ONCE_REWRITE_TAC [unitShapeDefsTheory.label_positions_ok_def] >>
         simp[stackPlanTypesTheory.is_label_operand_def]) >>
      `?u. step_inst fuel C i s = OK u` by
        simp[step_inst_non_invoke,step_inst_base_opcode_eqs] >>
      `state_equiv (FDOM (assign_elim_copy f)) s u` by
        metis_tac[assign_elim_forwardable_step,exec_result_distinct,exec_result_11] >>
      qexists_tac `u` >> simp[] >>
      `u.vs_inst_idx = s.vs_inst_idx` by fs[state_equiv_def] >>
      metis_tac[state_equiv_sym,state_equiv_trans]) >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `inst_wf i` by
    (drule frame_reach_active >> simp[active_inst_def] >>
     fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `step_inst fuel C (subst_operands_map (assign_elim_copies f) i) s = step_inst fuel C i s /\
   (!w. MEM (Var w) (subst_operands_map (assign_elim_copies f) i).inst_operands ==>
        w NOTIN FDOM (assign_elim_copy f))` by metis_tac[assign_elim_reached_subst_step] >>
  rewrite_tac[GSYM assign_elim_result_idx_equiv] >>
  qpat_x_assum `step_inst fuel C (subst_operands_map _ i) s = _` (REWRITE_TAC o single o SYM) >>
  irule assign_elim_step_idx_equiv >> simp[]
QED

Triviality ae_trace_block_visits:
  !xs s t.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
    MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    DROP s.vs_inst_idx bb.bb_instructions = xs /\
    EVERY (\i. i.inst_opcode <> PHI /\ o2_label_positions_ok i) xs /\
    (!i rest. xs = i::rest ==> frame_reach C f s0 i s) /\
    DROP t.vs_inst_idx tb.bb_instructions =
      FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) xs) /\
    state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
    lift_result (\u v. state_equiv (FDOM (assign_elim_copy f)) u
                         (v with vs_inst_idx := u.vs_inst_idx))
      (execution_equiv (FDOM (assign_elim_copy f))) (execution_equiv (FDOM (assign_elim_copy f)))
      (exec_block fuel C bb s) (exec_block fuel C tb t) /\
    LIST_REL (\(e',g,j,t) (e,h,i,s).
        h = f /\ g = assign_elim_function f /\
        frame_reach C f s0 i s /\ s.vs_current_bb = bb.bb_label /\
        get_instruction bb s.vs_inst_idx = SOME i /\
        get_instruction tb t.vs_inst_idx = SOME j /\
        DROP t.vs_inst_idx tb.bb_instructions =
          FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
            (DROP s.vs_inst_idx bb.bb_instructions)) /\
        state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx))
      (frame_visits p (trace_block p d' fuel C (assign_elim_function f) tb t))
      (FILTER (\(e,h,i,s). ~ae_deleted f i) (frame_visits p (trace_block p d fuel C f bb s))) /\
    (!w. exec_block fuel C bb s = OK w ==> !i z.
      enters_block f w z /\ active_inst f i z ==> frame_reach C f s0 i z)
Proof
  Induct >-
    (simp[DROP_EQ_NIL] >> rpt gen_tac >> strip_tac >>
     PURE_ONCE_REWRITE_TAC [exec_block_def,cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
     simp[get_instruction_def,frame_visits_def,lift_result_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `DROP s.vs_inst_idx bb.bb_instructions = i::xs` >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
   DROP (SUC s.vs_inst_idx) bb.bb_instructions = xs` by metis_tac[get_instruction_drop] >>
  `frame_reach C f s0 i s /\ i.inst_opcode <> PHI /\ o2_label_positions_ok i` by fs[] >>
  `!u j rest. step_inst fuel C i s = OK u /\ ~is_terminator i.inst_opcode /\ xs = j::rest ==>
     frame_reach C f s0 j (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (rpt strip_tac >> irule (cj 2 frame_reach_rules) >>
     reverse conj_tac >- metis_tac[] >>
     simp[active_inst_def] >> qexists_tac `bb` >>
     `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
     `get_instruction bb (SUC s.vs_inst_idx) = SOME j` by metis_tac[get_instruction_drop] >>
     fs[get_instruction_def] >> metis_tac[]) >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i`
    (fn th => PURE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  mp_tac (Q.INST [`f` |-> `f`, `C` |-> `C`, `s0` |-> `s0`, `i` |-> `i`,
    `s` |-> `s`, `t` |-> `t`, `fuel` |-> `fuel`] ae_reached_visit_step) >>
  impl_tac >- simp[] >>
  Cases_on `is_forwardable_assign (phi_used_vars f) i` >>
  pop_assum (fn th => assume_tac th >> simp_tac (srw_ss()) [ae_deleted_def,th])
  >- (strip_tac >>
      `~is_terminator i.inst_opcode` by
        (drule assign_elim_forwardable_shape >> simp[is_terminator_def]) >>
      `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
      `exec_block fuel C bb s = exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by
        simp[Once exec_block_def] >>
      pop_assum SUBST1_TAC >>
      qpat_x_assum `!s t. _ ==> lift_result _ _ _ _ _ /\ LIST_REL _ _ _ /\ _`
        (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,`t`] mp_tac) >>
      impl_tac >- fs[assign_elim_inst_def,state_equiv_def,execution_equiv_def,lookup_var_def] >>
      simp[ae_deleted_def]) >>
  strip_tac >> qabbrev_tac `j = subst_operands_map (assign_elim_copies f) i` >>
  `get_instruction tb t.vs_inst_idx = SOME j /\
   DROP (SUC t.vs_inst_idx) tb.bb_instructions =
     FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) xs)` by
    (irule get_instruction_drop >> fs[assign_elim_inst_def,Abbr `j`]) >>
  qpat_assum `get_instruction tb t.vs_inst_idx = SOME j`
    (fn th => PURE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  `j.inst_opcode = i.inst_opcode` by simp[Abbr `j`,subst_operands_map_def] >>
  PURE_ONCE_REWRITE_TAC [exec_block_def] >>
  simp_tac (srw_ss()) [ASSUME ``get_instruction bb s.vs_inst_idx = SOME i``,
    ASSUME ``get_instruction tb t.vs_inst_idx = SOME j``, ASSUME ``j.inst_opcode = i.inst_opcode``] >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel C j t` >>
  fs[lift_result_def] >>
  rename1 `step_inst fuel C i s = OK u` >>
  rename1 `step_inst fuel C j t = OK v` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (Cases_on `u.vs_halted` >> fs[lift_result_def,state_equiv_def,execution_equiv_def,lookup_var_def] >>
      metis_tac[frame_reach_rules]) >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  qpat_x_assum `!s t. _ ==> lift_result _ _ _ _ _ /\ LIST_REL _ _ _ /\ _`
    (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
      `v with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
  impl_tac >- fs[state_equiv_def,execution_equiv_def,lookup_var_def] >>
  simp[ae_deleted_def]
QED

Triviality ae_entered_block_visits:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK u /\
  state_equiv (FDOM (assign_elim_copy f)) s t /\
  (!i. MEM i bb.bb_instructions ==> o2_label_positions_ok i) /\
  (!i z. enters_block f s z /\ active_inst f i z ==> frame_reach C f s0 i z) ==>
  ?tb v.
    lookup_block t.vs_current_bb (assign_elim_function f).fn_blocks = SOME tb /\
    eval_phis t tb.bb_instructions = OK v /\
    lift_result (\u v. state_equiv (FDOM (assign_elim_copy f)) u
                         (v with vs_inst_idx := u.vs_inst_idx))
      (execution_equiv (FDOM (assign_elim_copy f))) (execution_equiv (FDOM (assign_elim_copy f)))
      (run_block fuel C bb s) (run_block fuel C tb t) /\
    LIST_REL (\(e',g,j,t) (e,h,i,s).
        h = f /\ g = assign_elim_function f /\
        frame_reach C f s0 i s /\ s.vs_current_bb = bb.bb_label /\
        get_instruction bb s.vs_inst_idx = SOME i /\
        get_instruction tb t.vs_inst_idx = SOME j /\
        DROP t.vs_inst_idx tb.bb_instructions =
          FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
            (DROP s.vs_inst_idx bb.bb_instructions)) /\
        state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx))
      (frame_visits p (trace_block p d' fuel C (assign_elim_function f) tb
        (v with vs_inst_idx := phi_prefix_length tb.bb_instructions)))
      (FILTER (\(e,h,i,s). ~ae_deleted f i) (frame_visits p (trace_block p d fuel C f bb
        (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))) /\
    (!w. run_block fuel C bb s = OK w ==> !i z.
      enters_block f w z /\ active_inst f i z ==> frame_reach C f s0 i z)
Proof
  strip_tac >> simp[assignElimFunctionTheory.assign_elim_pin_lookup] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  drule algebraicOptMainBlockProofsTheory.ao_main_block_nonphi_suffix >> strip_tac >>
  qabbrev_tac `tb = bb with bb_instructions := FLAT (MAP
    (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) bb.bb_instructions)` >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions /\
   DROP (phi_prefix_length bb.bb_instructions) tb.bb_instructions =
     FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
       (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) /\
   eval_phis t tb.bb_instructions = eval_phis t bb.bb_instructions` by
    (simp[Abbr`tb`] >> metis_tac[assignElimFunctionTheory.pin_phi_prefix]) >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==>
     x NOTIN FDOM (assign_elim_copy f)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[assign_elim_phi_operand_kept]) >>
  drule_all eval_phis_state_equiv >> disch_then (qx_choose_then `v` strip_assume_tac) >>
  qexistsl_tac [`tb`,`v`] >> simp[run_block_def] >>
  conj_tac >- (qexists_tac `bb` >> fs[Abbr`tb`]) >>
  qabbrev_tac `a = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `b = v with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  mp_tac (Q.SPEC `DROP a.vs_inst_idx bb.bb_instructions` (Q.INST
    [`f` |-> `f`,`s0` |-> `s0`,`bb` |-> `bb`,`tb` |-> `tb`,`p` |-> `p`,`C` |-> `C`,
     `fuel` |-> `fuel`,`d` |-> `d`,`d'` |-> `d'`] ae_trace_block_visits)) >>
  disch_then (qspecl_then [`a`,`b`] mp_tac) >> impl_tac
  >- (simp[Abbr`a`,Abbr`b`,execEquivProofsTheory.state_equiv_inst_idx,EVERY_MEM] >>
      rpt conj_tac >- metis_tac[eval_phis_preserves_current_bb]
      >- (rpt strip_tac
          >- (qpat_x_assum `EVERY _ (DROP _ _)` (mp_tac o REWRITE_RULE[EVERY_MEM]) >> simp[] >> qexists_tac `i` >> simp[])
          >> qpat_x_assum `!i. MEM i bb.bb_instructions ==> o2_label_positions_ok i` irule >>
          qpat_x_assum `MEM i (DROP _ _)` (strip_assume_tac o REWRITE_RULE[MEM_DROP]) >>
          simp[MEM_EL] >> qexists_tac `m + phi_prefix_length bb.bb_instructions` >> simp[]) >>
      rpt strip_tac >> first_x_assum irule >> simp[enters_block_def] >>
      simp[active_inst_def] >> qexists_tac `bb` >>
      `u.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
      simp[] >> imp_res_tac get_instruction_drop >> fs[get_instruction_def]) >>
  simp_tac bool_ss [ASSUME ``bb.bb_label = s.vs_current_bb``, ASSUME ``s.vs_current_bb = t.vs_current_bb``] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

(* ===== S1 generic in the variable relation, over the weak simulation ===== *)

Overload dyn_visit_map_V = ``\V R0' R0 us ws St m.
  dyn_visit_sim_roots V R0' R0 St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)``

Triviality dyn_stutter_weak_append_left:
  j < LENGTH xs /\ dyn_stutter_weak R St1 xs j ==>
  dyn_stutter_weak R (\k. if k < LENGTH xs then St1 k else St2 (k - LENGTH xs))
    (xs ++ ys) j
Proof
  strip_tac >> qabbrev_tac `w = EL j xs` >> PairCases_on `w` >>
  `EL j xs = ((w0,w1,w2),w3,w4,w5)` by fs[markerTheory.Abbrev_def,EQ_SYM_EQ] >>
  fs[dyn_stutter_weak_def,EL_APPEND_EQN] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `h < LENGTH xs /\ h <= LENGTH xs /\ j <= LENGTH xs` by decide_tac >>
  `!k. h < k /\ k < j ==> if k < LENGTH xs then St1 k else St2 (k - LENGTH xs)` by
    (qx_gen_tac `k` >> strip_tac >> `k < LENGTH xs` by decide_tac >> simp[]) >>
  qexistsl_tac [`h`,`e`,`f`,`inst`,`s`,`ops`,`v`] >>
  qpat_assum `EL h xs = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> simp[EL_APPEND_EQN,TAKE_APPEND1,th])
QED

Triviality dyn_stutter_weak_append_right:
  j < LENGTH ys /\ dyn_stutter_weak (FOLDL visit_step R xs) St2 ys j ==>
  dyn_stutter_weak R (\k. if k < LENGTH xs then St1 k else St2 (k - LENGTH xs))
    (xs ++ ys) (LENGTH xs + j)
Proof
  strip_tac >> qabbrev_tac `w = EL j ys` >> PairCases_on `w` >>
  `EL j ys = ((w0,w1,w2),w3,w4,w5)` by fs[markerTheory.Abbrev_def,EQ_SYM_EQ] >>
  fs[dyn_stutter_weak_def,EL_APPEND_EQN] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `!k. LENGTH xs + h < k /\ k < LENGTH xs + j ==>
       if k < LENGTH xs then St1 k else St2 (k - LENGTH xs)` by
    (qx_gen_tac `k` >> strip_tac >>
     `~(k < LENGTH xs) /\ h < k - LENGTH xs /\ k - LENGTH xs < j` by decide_tac >>
     simp[]) >>
  qexistsl_tac [`LENGTH xs + h`,`e`,`f`,`inst`,`s`,`ops`,`v`] >>
  qpat_assum `EL h ys = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> simp[EL_APPEND_EQN,TAKE_APPEND2,FOLDL_APPEND,th])
QED

Triviality dyn_visit_sim_roots_append:
  dyn_visit_sim_roots V R0' R0 St1 m us xs /\ dyn_visit_sim_roots V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) St2 n vs ys /\
  (!j. j < LENGTH ys /\ ~St2 j /\ (!h. h < j ==> St2 h) /\
    (!h. h < LENGTH xs ==> St1 h) ==>
    visit_gap_ok V (xs ++ TAKE j ys) (EL j ys)
      (us ++ TAKE (n j) vs) (EL (n j) vs)) /\
  (!i j. i < LENGTH xs /\ j < LENGTH ys /\ ~St1 i /\ ~St2 j /\
    (!h. i < h /\ h < LENGTH xs ==> St1 h) /\ (!h. h < j ==> St2 h) ==>
    visit_gap_ok V (DROP (SUC i) xs ++ TAKE j ys) (EL j ys)
      (DROP (SUC (m i)) us ++ TAKE (n j) vs) (EL (n j) vs)) ==>
  dyn_visit_sim_roots V R0' R0
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
    (us ++ vs) (xs ++ ys)
Proof
  strip_tac >>
  qpat_x_assum `dyn_visit_sim_roots V R0' R0 St1 m us xs`
    (strip_assume_tac o REWRITE_RULE [dyn_visit_sim_roots_def]) >>
  qpat_x_assum `dyn_visit_sim_roots V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) St2 n vs ys`
    (strip_assume_tac o REWRITE_RULE [dyn_visit_sim_roots_def]) >>
  simp[dyn_visit_sim_roots_def,LENGTH_APPEND] >> rpt conj_tac
  >- (rpt strip_tac >> IF_CASES_TAC >> simp[]
      >- (`m j < LENGTH us` by metis_tac[] >> decide_tac) >>
      `j - LENGTH xs < LENGTH ys` by decide_tac >> metis_tac[])
  >- (qx_genl_tac [`i`,`j`] >> strip_tac >>
      Cases_on `j < LENGTH xs`
      >- (`i < LENGTH xs` by decide_tac >> simp[] >> metis_tac[]) >>
      Cases_on `i < LENGTH xs` >> simp[]
      >- (`m i < LENGTH us` by metis_tac[] >> decide_tac) >>
      `i - LENGTH xs <= j - LENGTH xs /\ j - LENGTH xs < LENGTH ys` by decide_tac >>
      metis_tac[])
  >- (qx_genl_tac [`i`,`j`] >> strip_tac >>
      Cases_on `j < LENGTH xs`
      >- (`i < LENGTH xs` by decide_tac >> fs[] >> metis_tac[]) >>
      Cases_on `i < LENGTH xs` >> fs[]
      >- (`m i < LENGTH us` by metis_tac[] >> decide_tac) >>
      `i - LENGTH xs < j - LENGTH xs /\ j - LENGTH xs < LENGTH ys` by decide_tac >>
      metis_tac[])
  >- (qx_gen_tac `j` >> strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
      >- (`m j < LENGTH us` by metis_tac[] >>
          simp[TAKE_APPEND1,EL_APPEND_EQN] >> metis_tac[]) >>
      qabbrev_tac `k = j - LENGTH xs` >>
      `j = LENGTH xs + k /\ k < LENGTH ys` by (simp[Abbr `k`] >> decide_tac) >>
      `n k < LENGTH vs` by metis_tac[] >>
      qpat_x_assum `j = _` SUBST1_TAC >>
      simp[TAKE_APPEND2,EL_APPEND_EQN,FOLDL_APPEND] >> metis_tac[])
  >- (qx_gen_tac `j` >> strip_tac >> Cases_on `j < LENGTH xs` >> fs[EL_APPEND_EQN]
      >- (qpat_x_assum `!j. j < LENGTH xs /\ St1 j ==> _` drule_all >> strip_tac >> simp[] >>
          disj2_tac >> irule dyn_stutter_weak_append_left >> simp[]) >>
      `j - LENGTH xs < LENGTH ys` by decide_tac >>
      qpat_x_assum `!j. j < LENGTH ys /\ St2 j ==> _` drule_all >> strip_tac >> simp[] >>
      disj2_tac >> `j = LENGTH xs + (j - LENGTH xs)` by decide_tac >>
      pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      irule dyn_stutter_weak_append_right >> simp[])
  >- (rpt strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
      >- (`m j < LENGTH us` by metis_tac[] >>
          `!k. k < j ==> St1 k` by
            (rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
          simp[TAKE_APPEND1,EL_APPEND_EQN] >> metis_tac[]) >>
      qabbrev_tac `k = j - LENGTH xs` >>
      `j = LENGTH xs + k /\ k < LENGTH ys` by (simp[Abbr `k`] >> decide_tac) >>
      `!h. h < LENGTH xs ==> St1 h` by
        (rpt strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
      `!h. h < k ==> St2 h` by
        (rpt strip_tac >> qpat_x_assum `!l. l < j ==> if _ then _ else _`
           (qspec_then `LENGTH xs + h` mp_tac) >> simp[]) >>
      `n k < LENGTH vs` by metis_tac[] >>
      simp[TAKE_APPEND2,EL_APPEND_EQN] >> metis_tac[]) >>
  qx_genl_tac [`i`,`j`] >> strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
  >- (`i < LENGTH xs` by decide_tac >> fs[] >>
      `m j < LENGTH us /\ m i < m j` by metis_tac[] >>
      `!h. i < h /\ h < j ==> St1 h` by
        (rpt strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
      simp[EL_APPEND_EQN,DROP_APPEND,TAKE_APPEND1] >>
      metis_tac[]) >>
  qabbrev_tac `k = j - LENGTH xs` >>
  `j = LENGTH xs + k /\ k < LENGTH ys` by (simp[Abbr `k`] >> decide_tac) >>
  `n k < LENGTH vs` by metis_tac[] >>
  Cases_on `i < LENGTH xs` >> fs[]
  >- (`m i < LENGTH us` by metis_tac[] >>
      `!h. i < h /\ h < LENGTH xs ==> St1 h` by
        (rpt strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
      `!h. h < k ==> St2 h` by
        (rpt strip_tac >> qpat_x_assum `!l. i < l /\ l < _ ==> if _ then _ else _`
           (qspec_then `LENGTH xs + h` mp_tac) >> simp[]) >>
      `SUC i <= LENGTH xs /\ SUC (m i) <= LENGTH us` by decide_tac >>
      `LENGTH (DROP (SUC i) xs) <= j - SUC i /\
        LENGTH (DROP (SUC (m i)) us) <= n k + LENGTH us - SUC (m i)` by
        (simp[] >> decide_tac) >>
      `j - SUC i - LENGTH (DROP (SUC i) xs) = k /\
        n k + LENGTH us - SUC (m i) - LENGTH (DROP (SUC (m i)) us) = n k` by
        (simp[] >> decide_tac) >>
      simp[EL_APPEND_EQN,DROP_APPEND1,TAKE_APPEND2] >> metis_tac[]) >>
  qabbrev_tac `h = i - LENGTH xs` >>
  `i = LENGTH xs + h /\ h < k` by (simp[Abbr `h`] >> decide_tac) >>
  `~St2 h` by fs[Abbr `h`] >>
  `n h < n k` by metis_tac[] >>
  `!l. h < l /\ l < k ==> St2 l` by
    (rpt strip_tac >> qpat_x_assum `!l. i < l /\ l < _ ==> St2 _`
       (qspec_then `LENGTH xs + l` mp_tac) >> simp[]) >>
  `k + LENGTH xs - SUC (h + LENGTH xs) = k - SUC h /\
    SUC (h + LENGTH xs) - LENGTH xs = SUC h /\
    n k + LENGTH us - SUC (n h + LENGTH us) = n k - SUC (n h) /\
    SUC (n h + LENGTH us) - LENGTH us = SUC (n h)` by decide_tac >>
  simp[EL_APPEND_EQN,DROP_APPEND2] >> metis_tac[]
QED

Theorem dyn_visit_map_V_append:
  dyn_visit_map_V V R0' R0 us xs St1 m /\
  dyn_visit_map_V V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) vs ys St2 n /\
  xs <> [] /\ ~St1 (LENGTH xs - 1) /\
  EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
    (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
    (DROP (SUC (m (LENGTH xs - 1))) us) ==>
  dyn_visit_map_V V R0' R0 (us ++ vs) (xs ++ ys)
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
Proof
  BETA_TAC >> strip_tac >>
  `LENGTH xs - 1 < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
  `!ws. EVERY (\w. !R. (visit_step R w).re_vars = R.re_vars) ws ==>
    !R. (FOLDL visit_step R ws).re_vars = R.re_vars` by
    (Induct >> simp[] >> metis_tac[]) >>
  `!R. (FOLDL visit_step R (DROP (SUC (m (LENGTH xs - 1))) us)).re_vars = R.re_vars` by
    (first_x_assum irule >> fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac dyn_visit_sim_roots_append >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- metis_tac[] >>
      rpt strip_tac >>
      `i = LENGTH xs - 1` by
        (Cases_on `i = LENGTH xs - 1` >> simp[] >>
         qpat_x_assum `!h. i < h /\ h < LENGTH xs ==> St1 h`
           (qspec_then `LENGTH xs - 1` mp_tac) >> simp[] >> decide_tac) >>
      qpat_x_assum `i = _` SUBST_ALL_TAC >>
      fs[dyn_visit_sim_roots_def] >>
      qpat_x_assum `!j. j < LENGTH ys /\ ~St2 j /\ _ ==> visit_gap_ok _ _ _ _ _`
        (qspec_then `j` mp_tac) >> simp[] >>
      simp[visit_gap_ok_def,FOLDL_APPEND] >> strip_tac >> rpt strip_tac >>
      qpat_x_assum `!G R' R. _ ==> env_corr _ _ (visit_roots _ _).re_vars _`
        (qspecl_then [`G`,`FOLDL visit_step R' (DROP (SUC (LENGTH xs - 1)) xs)`,
          `FOLDL visit_step R (DROP (SUC (m (LENGTH xs - 1))) us)`] mp_tac) >>
      impl_tac >-
        (`SUC (LENGTH xs - 1) = LENGTH xs` by decide_tac >> simp[]) >> simp[]) >>
  fs[dyn_visit_sim_roots_def] >> simp[EL_APPEND_EQN] >> rpt conj_tac
  >- (rpt strip_tac >> IF_CASES_TAC >> fs[] >> metis_tac[]) >>
  rpt strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
  >- (`m j < LENGTH us` by metis_tac[] >> fs[] >>
      `k < LENGTH us` by decide_tac >>
      `?h. h < LENGTH xs /\ ~St1 h /\ m h = k` by metis_tac[] >>
      qexists_tac `h` >> simp[]) >>
  Cases_on `k < LENGTH us` >> fs[]
  >- (Cases_on `k = m (LENGTH xs - 1)`
      >- (qexists_tac `LENGTH xs - 1` >> simp[]) >>
      Cases_on `k < m (LENGTH xs - 1)`
      >- (qpat_assum `!k j. j < LENGTH xs /\ _ ==> ?h. _`
             (qspecl_then [`k`,`LENGTH xs - 1`] mp_tac) >> simp[] >>
          strip_tac >> qexists_tac `h` >> simp[]) >>
      `SUC (m (LENGTH xs - 1)) <= k` by decide_tac >>
      `k - SUC (m (LENGTH xs - 1)) < LENGTH (DROP (SUC (m (LENGTH xs - 1))) us)` by
        (simp[LENGTH_DROP] >> decide_tac) >>
      qpat_assum `EVERY _ (DROP _ us)` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
      disch_then (qspec_then `k - SUC (m (LENGTH xs - 1))` mp_tac) >>
      simp[EL_DROP]) >>
  `k - LENGTH us < n (j - LENGTH xs) /\ k - LENGTH us < LENGTH vs /\
    j - LENGTH xs < LENGTH ys` by decide_tac >>
  `?h. h < LENGTH ys /\ ~St2 h /\ n h = k - LENGTH us` by metis_tac[] >>
  qexists_tac `LENGTH xs + h` >> simp[]
QED

Theorem dyn_visit_map_V_source_append:
  dyn_visit_map_V V R0' R0 us xs St m ==> dyn_visit_map_V V R0' R0 (us ++ vs) xs St m
Proof
  BETA_TAC >> simp[dyn_visit_sim_roots_def] >> strip_tac >> simp[EL_APPEND_EQN] >>
  rpt conj_tac >> rpt strip_tac >> `m j < LENGTH us` by metis_tac[] >> simp[]
  >- (`m j <= LENGTH us` by decide_tac >> simp[TAKE_APPEND1] >> metis_tac[])
  >- (`m j <= LENGTH us` by decide_tac >> simp[TAKE_APPEND1] >> metis_tac[])
  >- (`m i < m j` by metis_tac[] >>
      `SUC (m i) <= LENGTH us /\ m j - SUC (m i) <= LENGTH us - SUC (m i)` by decide_tac >>
      simp[DROP_APPEND1,TAKE_APPEND1,LENGTH_DROP] >> metis_tac[])
  >- metis_tac[] >>
  `k < LENGTH us` by decide_tac >> fs[] >> metis_tac[]
QED

Theorem dyn_visit_map_V_single_skip:
  (!j. j < LENGTH xs ==>
    (if j < cut then j else SUC j) < LENGTH us /\
    visit_pair_roots_ok V
      (visit_roots (FOLDL visit_step R0' (TAKE j xs)) (EL j xs))
      (visit_roots (FOLDL visit_step R0 (TAKE (if j < cut then j else SUC j) us))
         (EL (if j < cut then j else SUC j) us))
      (EL j xs) (EL (if j < cut then j else SUC j) us) /\
    (visit_stutter_ok (EL (if j < cut then j else SUC j) us) ==>
     visit_stutter_ok (EL j xs)) /\
    visit_gap_ok V [] (EL j xs) (if j = cut then [EL cut us] else [])
      (EL (if j < cut then j else SUC j) us)) /\
  (cut < LENGTH xs ==> case EL cut us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
  dyn_visit_map_V V R0' R0 us xs (K F) (\j. if j < cut then j else SUC j)
Proof
  BETA_TAC >> strip_tac >> simp[dyn_visit_sim_roots_def] >> rpt conj_tac
  >- (rpt strip_tac >> `j = 0` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
      qpat_x_assum `!j. j < LENGTH xs ==> _` (qspec_then `j` mp_tac) >> simp[] >>
      Cases_on `cut` >> gvs[] >> Cases_on `us` >> fs[])
  >- (qx_genl_tac [`i`,`j`] >> strip_tac >> `j = SUC i` by
        (first_x_assum (qspec_then `SUC i` mp_tac) >> simp[]) >>
      qpat_x_assum `!j. j < LENGTH xs ==> _` (qspec_then `j` mp_tac) >> simp[] >>
      Cases_on `SUC i = cut` >> fs[] >>
      Cases_on `i < cut` >> fs[] >> Cases_on `SUC i < cut` >> fs[]) >>
  rpt strip_tac >> Cases_on `k = cut` >> fs[] >>
  Cases_on `k < cut`
  >- (qexists_tac `k` >> fs[] >> decide_tac) >>
  qexists_tac `k-1` >> fs[] >> decide_tac
QED

Theorem dyn_visit_run_fold_V:
  (!n k d d' s t R0' R0. 2 * SUC n <= k /\ A R0' R0 s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      dyn_visit_map_V V R0' R0 us xs St m /\
      (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
       ?k' ds u v.
         2 * n <= k' /\
         A (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))) ==>
  !n k d d' s t R0' R0. 2 * n <= k /\ A R0' R0 s t ==>
    ?St m. dyn_visit_map_V V R0' R0 (frame_visits p (trace_blocks p d k C f s))
      (frame_visits p (trace_blocks p d' n C g t)) St m
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> qexistsl_tac [`K F`,`I`] >>
      simp[dftGasFromListTraceDefsTheory.trace_blocks_zero,frame_visits_def,dyn_visit_sim_roots_def]) >>
  rpt strip_tac >>
  qpat_assum `!n k d d' s t R0' R0. _ ==> _`
    (qspecl_then [`n`,`k`,`d`,`d'`,`s`,`t`,`R0'`,`R0`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `frame_visits p (trace_blocks p d k C f s) = _` SUBST1_TAC
  >- (qexistsl_tac [`St`,`m`] >> asm_rewrite_tac[] >>
      irule dyn_visit_map_V_source_append >> BETA_TAC >> rpt conj_tac >>
      first_assum ACCEPT_TAC) >>
  qpat_x_assum `!k d d' s t R0' R0. _ ==> _`
    (qspecl_then [`k'`,`ds`,`SUC d'`,`u`,`v`,
      `FOLDL visit_step R0' xs`,`FOLDL visit_step R0 us`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `vs = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` SUBST1_TAC >>
  rename1 `dyn_visit_sim_roots V _ _ St2 m2 vs _` >>
  qexistsl_tac [`\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs)`,
    `\j. if j < LENGTH xs then m j else LENGTH us + m2 (j - LENGTH xs)`] >>
  irule dyn_visit_map_V_append >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* ===== S4: decode windows under an instruction-wise relation ===== *)

Theorem dyn_decode_read_rewrite:
  (!i' i. Ri i' i ==>
     (MEM i'.inst_opcode [MLOAD; ILOAD; SHA3] <=> MEM i.inst_opcode [MLOAD; ILOAD; SHA3]) /\
     i'.inst_outputs = i.inst_outputs) /\
  (!xs' xs k m. LIST_REL Ri xs' xs /\ read_window_anchored xs k m ==>
     read_window_anchored xs' k m) /\
  (!i' i u t u'. Ri i' i /\ Rs t u /\ step_inst_base i u = OK u' ==>
     ?t'. step_inst_base i' t = OK t' /\
       !out w n. Rs (update_var out w t' with vs_inst_idx := n)
                    (update_var out w u' with vs_inst_idx := n)) /\
  (!xs' xs t u. LIST_REL Ri xs' xs /\ Rs t u /\ pure_decode_run xs u ==>
     pure_decode_run xs' t) /\
  Rs t s /\ t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  LIST_REL Ri tb.bb_instructions bb.bb_instructions /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  decode_read_at f i s ==>
  decode_read_at f' i' t
Proof
  cheat
QED

(* ===== Row 43's supplier: LoadElim forwards no pointer-derived value ===== *)

(* The late row's entry at 37: the pointer row's tracked set is the late
   row's derived set.  o2_ptr_ok admits no BUMP, so bump_roots is empty
   and o2_roots is ptr_roots. *)
Theorem o2_ptr_ok_tracked_eq_late:
  o2_ptr_ok P fn ==> pointer_derived_vars fn (o2_roots P fn) = fn_pv P fn
Proof
  cheat
QED

(* Memory round: the stored value of an MSTORE (non_ptr_store_ok) or an
   earlier load's output.  Storage and transient rounds: an SSTORE or
   TSTORE value, which o2_ptr_ok keeps off pointer-derived variables. *)
Theorem le_forwarded_not_derived:
  load_elim_function_supplied su fn = (fn',su') /\
  non_ptr_store_ok fn (o2_roots P fn) /\ o2_ptr_ok P fn /\
  MEM i (fn_insts fn) /\ MEM i' (fn_insts fn') /\ i'.inst_id = i.inst_id /\
  MEM i.inst_opcode [MLOAD; TLOAD; SLOAD; DLOAD; CALLDATALOAD] /\
  i'.inst_opcode = ASSIGN /\ i'.inst_operands = [Var v] ==>
  v NOTIN pointer_derived_vars fn' (o2_roots P fn')
Proof
  cheat
QED

Triviality ae_deleted_gen_corr:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM i (fn_insts f) /\ ae_deleted f i /\
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E R.re_vars ==>
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E (gen_step i s R).re_vars
Proof
  simp[ae_deleted_def] >> strip_tac >> drule assign_elim_forwardable_shape >> strip_tac >>
  simp[gen_step_def,dyn_alloc_site_def] >> irule dyn_source_only_corr >> simp[] >>
  rpt strip_tac >> drule_all ae_target_vars_outside_copy >> simp[assign_elim_copy_domain] >>
  qexists_tac `i` >> simp[]
QED

Triviality ae_phi_root_corr:
  !xs.
    EVERY (\i. i.inst_opcode = PHI ==> !v. MEM (Var v) i.inst_operands ==> v IN kept) xs /\
    EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length xs) xs) /\
    env_corr (dyn_kept kept) G E' E ==>
    env_corr (dyn_kept kept) G (phis_roots prev E' (FLAT (MAP (assign_elim_inst pv m) xs)))
      (phis_roots prev E xs)
Proof
  Induct >- simp[phis_roots_def] >> qx_gen_tac `h` >> Cases_on `h.inst_opcode = PHI`
  >- (fs[phi_prefix_length_def,assign_elim_inst_def,is_forwardable_assign_def,phis_roots_def] >>
      strip_tac >> irule dyn_set_prov_corr >> simp[] >> Cases_on `prev` >> simp[phi_root_def] >>
      Cases_on `resolve_phi x h.inst_operands` >> simp[] >>
      rename1 `resolve_phi _ _ = SOME op` >> Cases_on `op` >> fs[op_root_def,env_corr_def] >>
      metis_tac[resolve_phi_MEM_el]) >>
  simp[phi_prefix_length_def,phis_roots_def] >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP (assign_elim_inst pv m) (h::xs)))` by
    (fs[EVERY_MEM,pin_list_mem] >> metis_tac[pin_kept_fields]) >>
  pop_assum mp_tac >> Cases_on `FLAT (MAP (assign_elim_inst pv m) (h::xs))` >>
  qpat_assum `FLAT _ = _` (fn th => simp[phis_roots_def,SIMP_RULE (srw_ss()) [] th])
QED

Triviality ae_entry_root_corr:
  wf_function f /\ s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G R'.re_vars R.re_vars ==>
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G
    (entry_roots (assign_elim_function f) t R').re_vars (entry_roots f s R).re_vars
Proof
  strip_tac >> simp[entry_roots_def,assignElimFunctionTheory.assign_elim_pin_lookup] >>
  Cases_on `lookup_block t.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `MEM bb f.fn_blocks /\ bb_well_formed bb` by metis_tac[lookup_block_MEM,wf_function_bb_well_formed] >>
  irule ae_phi_root_corr >> simp[algebraicOptMainBlockProofsTheory.ao_main_block_nonphi_suffix] >>
  simp[EVERY_MEM,fn_ir_vars_member] >> rpt strip_tac >>
  qexistsl_tac [`bb with bb_instructions := FLAT (MAP
    (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) bb.bb_instructions)`,`i`] >>
  simp[pin_block_mem,pin_list_mem,inst_uses_def,MEM_operand_vars_eq_Var] >>
  conj_tac >- metis_tac[] >>
  qexists_tac `i` >> simp[is_forwardable_assign_def]
QED

Triviality ae_gap_next:
  wf_function f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\ SUC k < LENGTH vs /\
  EL k vs = (e,f,i,s) /\ EL (SUC k) vs = (e',f,j,t) ==>
  (block_entry_visit f t <=> is_terminator i.inst_opcode) /\
  (~is_terminator i.inst_opcode ==> s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb)
Proof
  strip_tac >> drule_all le_frame_visits_execution >> strip_tac >>
  qpat_x_assum `!j. j < LENGTH vs ==> _` (qspec_then `k` mp_tac) >>
  `k < LENGTH vs` by decide_tac >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[venomInstPropsTheory.step_preserves_control_flow]
QED

Triviality ae_gap_fold:
  !n e i s.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
    vs = frame_visits [] (trace_function fuel X f s0) /\
    EL a vs = (ea,f,ia,sa) /\ a + n < LENGTH vs /\ EL (a + n) vs = (e,f,i,s) /\
    (!k. a <= k /\ k < a + n ==> case EL k vs of (ev,g,j,t) => ae_deleted f j) ==>
    s.vs_current_bb = sa.vs_current_bb /\ s.vs_prev_bb = sa.vs_prev_bb /\
    !G E R. env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E
               (visit_roots R (EL a vs)).re_vars ==>
      env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E
        (visit_roots (FOLDL visit_step R (TAKE n (DROP a vs))) (EL (a + n) vs)).re_vars
Proof
  Induct >- (simp[] >> rpt strip_tac >> gvs[]) >> rpt gen_tac >> strip_tac >>
  `a + n < LENGTH vs /\ SUC (a + n) = a + SUC n` by decide_tac >>
  `?ek ik sk. EL (a + n) vs = (ek,f,ik,sk) /\ MEM ik (fn_insts f)` by
    (qabbrev_tac `w = EL (a+n) vs` >> PairCases_on `w` >>
     fs[markerTheory.Abbrev_def] >> metis_tac[le_frame_visits_insts,EL_MEM]) >>
  qpat_x_assum `!e i s. _ ==> _` (qspecl_then [`ek`,`ik`,`sk`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >> strip_tac >>
  `ae_deleted f ik` by (qpat_x_assum `!k. _ ==> (case EL k vs of (ev,g,j,t) => ae_deleted f j)`
     (qspec_then `a + n` mp_tac) >> simp[]) >>
  `~is_terminator ik.inst_opcode` by
    (fs[ae_deleted_def] >> drule assign_elim_forwardable_shape >> simp[is_terminator_def]) >>
  mp_tac (Q.INST [`k` |-> `a+n`,`s` |-> `sk`,`t` |-> `s`,`i` |-> `ik`,`j` |-> `i`,
    `e` |-> `ek`,`e'` |-> `e`] ae_gap_next) >> impl_tac >- fs[ADD_CLAUSES] >> strip_tac >>
  `n < LENGTH (DROP a vs)` by (pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
  `TAKE (SUC n) (DROP a vs) = TAKE n (DROP a vs) ++ [EL (a+n) vs]` by
    (qpat_assum `n < LENGTH (DROP a vs)` (mp_tac o MATCH_MP (SPEC_ALL TAKE_SUC_BY_TAKE)) >>
     `n+a < LENGTH vs` by decide_tac >>
     qpat_assum `n+a < LENGTH vs` (fn th => PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL EL_DROP) th]) >>
     `n + a = a + n` by decide_tac >>
     qpat_assum `n + a = a + n` (fn th => PURE_REWRITE_TAC [SNOC_APPEND,th]) >> simp_tac bool_ss []) >>
  `~block_entry_visit f s /\ s.vs_current_bb = sa.vs_current_bb /\ s.vs_prev_bb = sa.vs_prev_bb` by metis_tac[] >>
  rpt conj_tac >> simp[] >> rpt strip_tac >>
  qpat_assum `TAKE (SUC n) (DROP a vs) = _` (fn th => PURE_REWRITE_TAC [th,FOLDL_APPEND,FOLDL]) >>
  simp[visit_roots_def,visit_step_def] >> irule ae_deleted_gen_corr >> simp[] >>
  qpat_x_assum `!G E R. _ ==> _` (qspecl_then [`G`,`E`,`R`] mp_tac) >> fs[visit_roots_def]
QED

Triviality ae_gap_roots:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\
  EL a vs = (ea,f,ia,sa) /\ a <= b /\ b < LENGTH vs /\ EL b vs = (e,f,i,s) /\
  (!k. a <= k /\ k < b ==> case EL k vs of (ev,g,j,u) => ae_deleted f j) /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  (block_entry_visit (assign_elim_function f) t <=> block_entry_visit f sa) ==>
  visit_gap_ok (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) [] (et,assign_elim_function f,j,t)
    (TAKE (b-a) (DROP a vs)) (e,f,i,s)
Proof
  strip_tac >> mp_tac (Q.SPECL [`b-a`,`e`,`i`,`s`] ae_gap_fold) >>
  `a + (b-a) = b` by decide_tac >>
  impl_tac >- (PURE_REWRITE_TAC [ASSUME ``a + (b-a) = b``] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  simp[visit_gap_ok_def] >> rpt strip_tac >>
  qpat_x_assum `!G E R. _ ==> _` (qspecl_then [`G`,`(visit_roots R' (et,assign_elim_function f,j,t)).re_vars`,`R`] mp_tac) >>
  impl_tac >- (simp[visit_roots_def] >> Cases_on `block_entry_visit f sa` >> simp[] >>
    irule ae_entry_root_corr >> simp[]) >> gvs[]
QED


Triviality ae_fold_target_wf:
  wf_function f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
  wf_function (assign_elim_function f)
Proof
  strip_tac >> irule assignElimPreserveTheory.pin_wf_function >> simp[] >>
  `!v l. FLOOKUP (assign_elim_copy f) v <> SOME (Label l)` by
    (rpt strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
     `MEM i (fn_insts f) /\ i.inst_opcode = ASSIGN` by
       metis_tac[MEM_fn_insts,assign_elim_forwardable_shape] >>
     `o2_label_positions_ok i` by fs[EVERY_MEM] >>
     pop_assum mp_tac >> PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >> simp[] >>
     PURE_ONCE_REWRITE_TAC [unitShapeDefsTheory.label_positions_ok_def] >>
     simp[stackPlanTypesTheory.is_label_operand_def]) >>
  simp[assign_elim_copies_def,FLOOKUP_o_f] >> rpt strip_tac >>
  Cases_on `FLOOKUP (assign_elim_copy f) v` >> gvs[] >>
  metis_tac[assignElimResolvePropsTheory.assign_elim_resolve_label_origin]
QED

Triviality ae_fold_filter:
  !vs (P:'a -> bool). ?m. (!j. j < LENGTH (FILTER P vs) ==> m j < LENGTH vs /\
           EL j (FILTER P vs) = EL (m j) vs /\ P (EL (m j) vs)) /\
      (!i j. i < j /\ j < LENGTH (FILTER P vs) ==> m i < m j) /\
      !j k. j < LENGTH (FILTER P vs) /\ (if j = 0 then 0 else SUC (m (j-1))) <= k /\
            k < m j ==> ~P (EL k vs)
Proof
  rpt gen_tac >> `!j. ?k. j < LENGTH (FILTER P vs) ==> k < LENGTH vs /\ P (EL k vs) /\
             LENGTH (FILTER P (TAKE k vs)) = j` by metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_index_back] >>
  fs[SKOLEM_THM] >> qexists_tac `f` >>
  rpt conj_tac
  >- metis_tac[passSharedPropsTheory.filter_take_el]
  >- (rpt strip_tac >> SPOSE_NOT_THEN ASSUME_TAC >> `j <> i /\ i < LENGTH (FILTER P vs) /\ f j <= f i` by decide_tac >>
      metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_mono,LESS_EQ_ANTISYM,LESS_IMP_LESS_OR_EQ]) >>
  rpt strip_tac >>
  `f j < LENGTH vs /\ LENGTH (FILTER P (TAKE (f j) vs)) = j` by metis_tac[] >>
  `LENGTH (FILTER P (TAKE k vs)) < j` by
    metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_strict,LESS_TRANS] >>
  `j-1 < LENGTH (FILTER P vs) /\ f (j-1) < k` by (Cases_on `j` >> fs[] >> decide_tac) >>
  `j-1 < LENGTH (FILTER P (TAKE k vs))` by
    metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_strict] >> decide_tac
QED

Triviality ae_visit_opcode:
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME j /\ ~ae_deleted f i /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  j.inst_opcode = i.inst_opcode
Proof
  simp[ae_deleted_def] >> strip_tac >>
  `?xs. DROP s.vs_inst_idx bb.bb_instructions = i::xs` by
    (qexists_tac `DROP (SUC s.vs_inst_idx) bb.bb_instructions` >> fs[get_instruction_def] >> metis_tac[DROP_CONS_EL]) >>
  `?ys. DROP t.vs_inst_idx tb.bb_instructions = j::ys` by
    (qexists_tac `DROP (SUC t.vs_inst_idx) tb.bb_instructions` >> fs[get_instruction_def] >> metis_tac[DROP_CONS_EL]) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[assign_elim_inst_def,subst_operands_map_def]
QED

Triviality ae_visit_first:
  wf_function f /\ fn_entry_state f s /\
  vs = frame_visits [] (trace_function fuel X f s) /\ 0 < LENGTH vs /\
  EL 0 vs = (e,f,i,u) ==> block_entry_visit f u
Proof
  strip_tac >> drule_all le_frame_visits_execution >> disch_then (mp_tac o CONJUNCT1) >>
  `vs <> []` by (strip_tac >> fs[]) >> simp_tac bool_ss [] >>
  simp[enters_block_def,block_entry_visit_def] >> rpt strip_tac >> gvs[] >>
  drule eval_phis_preserves_current_bb >> simp[]
QED

(* Row 51 remainder. Closed Boolean statements only.

   Item                         Proof lines   Depends on
   ae_frame_trace_align           70-115      Proved scratch: ae_entered_block_visits
                                              and its block/step suppliers.
                                              Proved repo: assign_elim_pin_lookup,
                                              pin_phi_prefix, eval_phis_state_equiv,
                                              assign_elim_exec_suffix (OK witness),
                                              fmp_dyn_trace_blocks_entered,
                                              frame_reach_rules and LIST_REL_APPEND_IMP.
   ae_fold_root_sim              170-260      Open: ae_frame_trace_align, filter index
                                              and gap selection, PHI/root gap carry.
                                              Proved scratch: le_trace_blocks_frame_path,
                                              ae_target_vars_outside_copy,
                                              dyn_source_only_corr,
                                              dyn_copy_chain_root_agree, ae_visit_pair_shift.
                                              Proved repo: filter_take_el, filter_take_lt,
                                              pin_entry_label, pin_phi_prefix,
                                              pin_subst_resolve, assign_elim_copy_domain,
                                              assign_elim_forwardable_shape, wf_ssa_ssa_weak.
   ae_dyn_sep_guard                15-30      Open: ae_fold_root_sim.
                                              Proved repo: scfg_frame_trace_ctx_agree,
                                              dyn_sep_guard_transport and pass/shape equations.
   Total                         255-405

   The fold is hardest. Non-allocation pairs read the actual fold roots.
   Gaps must preserve env_corr for arbitrary input maps and apply the next
   block's PHIs exactly once, including when its first visits were erased.
   The source entry PHIs occur at its first deleted visit in that case.
   The target entry PHIs occur at the first retained visit.

   No new guard or shared premise is needed for deleted outputs. The
   singleton output of a deleted ASSIGN lies in FDOM (assign_elim_copy f)
   by assign_elim_forwardable_shape and assign_elim_copy_domain. The
   checked ae_target_vars_outside_copy puts all target variables outside
   that domain. Then dyn_source_only_corr gives arbitrary-map agreement
   under set_prov at each deleted ASSIGN, after accounting for any PHIs.
*)
val ae_frame_trace_align_term = ``
  !fuel p d C f s0 s t.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
    EVERY o2_label_positions_ok (fn_insts f) /\
    state_equiv (FDOM (assign_elim_copy f)) s t /\
    (!i z. enters_block f s z /\ active_inst f i z ==> frame_reach C f s0 i z) ==>
    LIST_REL (\(e',g,j,tv) (e,h,i,sv).
      h = f /\ g = assign_elim_function f /\
      frame_reach C f s0 i sv /\
      state_equiv (FDOM (assign_elim_copy f)) sv (tv with vs_inst_idx := sv.vs_inst_idx) /\
      ?bb tb.
        lookup_block sv.vs_current_bb f.fn_blocks = SOME bb /\
        lookup_block tv.vs_current_bb g.fn_blocks = SOME tb /\
        get_instruction bb sv.vs_inst_idx = SOME i /\
        get_instruction tb tv.vs_inst_idx = SOME j /\
        DROP tv.vs_inst_idx tb.bb_instructions =
          FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
            (DROP sv.vs_inst_idx bb.bb_instructions)))
      (frame_visits p (trace_blocks p d fuel C (assign_elim_function f) t))
      (FILTER (\(e,h,i,sv). ~ae_deleted f i) (frame_visits p (trace_blocks p d fuel C f s)))
``

val ae_fold_root_sim_term = ``
  !fuel X f s f'.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s /\
    EVERY o2_label_positions_ok (fn_insts f) /\ f' = assign_elim_function f ==>
    ?m. dyn_visit_sim_roots (dyn_kept (set (fn_ir_vars f'))) empty_roots empty_roots (K F) m
      (frame_visits [] (trace_function fuel X f s))
      (frame_visits [] (trace_function fuel X f' s))
``

Theorem ae_fold_root_sim_from_alignment:
  ^ae_frame_trace_align_term ==> ^ae_fold_root_sim_term
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  `fn_entry_state (assign_elim_function f) s` by fs[fn_entry_state_def,pin_entry_label] >>
  `wf_function (assign_elim_function f)` by metis_tac[ae_fold_target_wf] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X f s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel X (assign_elim_function f) s)` >>
  `vs = frame_visits [] (trace_blocks [] 0 fuel X f s) /\
   ws = frame_visits [] (trace_blocks [] 0 fuel X (assign_elim_function f) s)` by
    fs[Abbr `vs`,Abbr `ws`,dftGasFromListTraceDefsTheory.trace_function_def,fn_entry_state_def,pin_entry_label] >>
  first_x_assum (qspecl_then [`fuel`,`[]`,`0`,`X`,`f`,`s`,`s`,`s`] mp_tac) >>
  impl_tac >- simp[frame_reach_rules,state_equiv_refl] >>
  qabbrev_tac `P = \(e,h,i,u):list_visit. ~ae_deleted f i` >>
  `(\(e,h,i,u):list_visit. ~ae_deleted f i) = P` by simp[Abbr `P`] >>
  qpat_assum `ws = frame_visits [] (trace_blocks _ _ _ _ _ _)`
    (fn w => qpat_assum `vs = frame_visits [] (trace_blocks _ _ _ _ _ _)`
      (fn v => pop_assum (fn th => PURE_REWRITE_TAC [GSYM w,GSYM v,th,LIST_REL_EL_EQN]))) >> strip_tac >>
  mp_tac (Q.ISPECL [`vs:list_visit list`,`P:list_visit -> bool`] ae_fold_filter) >> strip_tac >>
  qexists_tac `m` >>
  `!j. j < LENGTH ws ==>
   ?et e i tj u t bb tb.
     EL j ws = (et,assign_elim_function f,tj,t) /\ EL (m j) vs = (e,f,i,u) /\
     ~ae_deleted f i /\ t.vs_current_bb = u.vs_current_bb /\ t.vs_prev_bb = u.vs_prev_bb /\
     tj.inst_opcode = i.inst_opcode /\ frame_reach X f s i u /\
     state_equiv (FDOM (assign_elim_copy f)) u (t with vs_inst_idx := u.vs_inst_idx) /\
     lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
     lookup_block u.vs_current_bb (assign_elim_function f).fn_blocks = SOME tb /\
     get_instruction bb u.vs_inst_idx = SOME i /\ get_instruction tb t.vs_inst_idx = SOME tj /\
     DROP t.vs_inst_idx tb.bb_instructions =
       FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) (DROP u.vs_inst_idx bb.bb_instructions))` by
    (rpt strip_tac >> qpat_x_assum `!n. n < LENGTH ws ==> _` (qspec_then `j` mp_tac) >>
     qpat_x_assum `!j. _ ==> m j < _ /\ _` (qspec_then `j` mp_tac) >>
     `j < LENGTH (FILTER P vs)` by decide_tac >>
     qabbrev_tac `v = EL (m j) vs` >> qabbrev_tac `w = EL j ws` >>
     PairCases_on `v` >> PairCases_on `w` >>
     simp_tac (srw_ss()) [Abbr `P`,state_equiv_def] >> rpt strip_tac >>
     gvs[] >> metis_tac[ae_visit_opcode]) >>
  simp_tac (srw_ss()) [dyn_visit_sim_roots_def] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[LESS_OR_EQ]
  >- metis_tac[]
  >- (rpt strip_tac >>
      qpat_x_assum `!j. _ ==> ?et e i tj u t bb tb. _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      `ssa_weak f /\ m j < LENGTH vs` by metis_tac[venomWeakSsaDefsTheory.wf_ssa_ssa_weak] >>
      qpat_assum `EL j ws = _` (fn w => qpat_assum `EL (m j) vs = _` (fn v => PURE_REWRITE_TAC [w,v])) >>
      `~is_forwardable_assign (phi_used_vars f) i` by fs[ae_deleted_def] >>
      irule ae_visit_pair_shift >> asm_simp_tac bool_ss [optionTheory.SOME_11] >> rpt conj_tac
      >| [ALL_TAC, ALL_TAC, qexistsl_tac [`X`,`s`] >> simp[]] >>
      rpt strip_tac >>
      qspecl_then [`f`,`s`,`x`,`m j`,`vs`,`e`,`i`,`u`,`[]`,`0`,`fuel`,`X`] mp_tac dyn_copy_chain_root_agree >>
      simp_tac bool_ss [] >> gvs[GSYM o2AssignElimPtrTheory.pin_subst_resolve,subst_op_map_def,op_root_def,roots_at_def] >>
      (ALL_TAC >- (Cases_on `c` >> gvs[]))) >>
  `!j. j < LENGTH ws ==> visit_gap_ok (dyn_kept (set (fn_ir_vars (assign_elim_function f))))
      [] (EL j ws) (TAKE (m j - (if j=0 then 0 else SUC (m (j-1))))
        (DROP (if j=0 then 0 else SUC (m (j-1))) vs)) (EL (m j) vs)` by
    (rpt strip_tac >> qabbrev_tac `a = if j=0 then 0 else SUC (m (j-1))` >>
     `j < LENGTH (FILTER P vs)` by decide_tac >>
     `m j < LENGTH vs` by
       (qpat_assum `!j. _ ==> m j < _ /\ _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> first_assum ACCEPT_TAC) >>
     `a <= m j` by
       (Cases_on `j = 0` >- simp[Abbr `a`] >>
        `j-1 < j` by decide_tac >>
        qpat_assum `!i j. i < j /\ _ ==> m i < m j` (qspecl_then [`j-1`,`j`] mp_tac) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >> fs[Abbr `a`] >> decide_tac) >>
     `?ea ia sa. EL a vs = (ea,f,ia,sa)` by metis_tac[le_frame_visits_insts,EL_MEM,LESS_EQ_LESS_TRANS,pairTheory.PAIR] >>
     `vs = frame_visits [] (trace_function fuel X f s) /\
      ws = frame_visits [] (trace_function fuel X (assign_elim_function f) s)` by
       simp[Abbr `vs`,Abbr `ws`] >>
     qpat_assum `!j. _ ==> ?et e i tj u t bb tb. _` (qspec_then `j` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `block_entry_visit (assign_elim_function f) t <=> block_entry_visit f sa` by
       (Cases_on `j = 0`
        >- (`a = 0` by simp[Abbr `a`] >> `0 < LENGTH vs /\ 0 < LENGTH ws` by decide_tac >>
            metis_tac[ae_visit_first]) >>
        `j-1 < LENGTH ws /\ SUC (j-1) = j` by decide_tac >>
        `a = SUC (m (j-1)) /\ a < LENGTH vs` by (conj_tac >- simp[Abbr `a`] >> decide_tac) >>
        qpat_assum `!j. _ ==> ?et e i tj u t bb tb. _` (qspec_then `j-1` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qx_choosel_then [`ep`,`es`,`ip`,`jp`,`up`,`tp`,`bp`,`bt`] strip_assume_tac) >>
        `SUC (m (j-1)) < LENGTH vs /\ EL (SUC (m (j-1))) vs = (ea,f,ia,sa)` by
          metis_tac[] >>
        `SUC (j-1) < LENGTH ws /\ EL (SUC (j-1)) ws = (et,assign_elim_function f,tj,t)` by
          metis_tac[] >>
        metis_tac[ae_gap_next]) >>
     qpat_assum `EL j ws = _` (fn w => qpat_assum `EL (m j) vs = _` (fn v => PURE_REWRITE_TAC [w,v])) >>
     irule ae_gap_roots >> rpt (FIRST [CONJ_TAC, first_assum ACCEPT_TAC])
     >- (rpt strip_tac >> qpat_assum `!j k. _ ==> ~P (EL k vs)`
           (qspecl_then [`j`,`k`] mp_tac) >>
         impl_tac >- (qpat_assum `Abbrev (a = _)` (fn th => PURE_REWRITE_TAC
           [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         qabbrev_tac `w = EL k vs` >> PairCases_on `w` >>
         simp_tac (srw_ss()) [Abbr `P`]) >>
     metis_tac[])
  >- (rpt strip_tac >> `j = 0` by
        (qpat_assum `!k. ~(k < j)` (qspec_then `0` mp_tac) >> decide_tac) >>
      qpat_assum `!j. _ ==> visit_gap_ok _ _ _ _ _` (qspec_then `j` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> fs[]) >>
  rpt strip_tac >> `j = SUC i` by
    (qpat_assum `!k. ~(i < k) \/ ~(k < j)` (qspec_then `SUC i` mp_tac) >> decide_tac) >>
  qpat_assum `!j. _ ==> visit_gap_ok _ _ _ _ _` (qspec_then `j` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> fs[]
QED

Theorem ae_frame_trace_align:
  ^ae_frame_trace_align_term
Proof
  Induct >- simp[dftGasFromListTraceDefsTheory.trace_blocks_zero,frame_visits_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  `lookup_block t.vs_current_bb f.fn_blocks = lookup_block s.vs_current_bb f.fn_blocks` by simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[frame_visits_def,assignElimFunctionTheory.assign_elim_pin_lookup]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >| [ALL_TAC,
      `bb_well_formed bb` by metis_tac[lookup_block_MEM,wf_function_bb_well_formed] >>
      drule algebraicOptMainBlockProofsTheory.ao_main_block_nonphi_suffix >> strip_tac >>
      `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==>
         x NOTIN FDOM (assign_elim_copy f)) bb.bb_instructions` by
        (simp[EVERY_MEM] >> metis_tac[lookup_block_MEM,assign_elim_phi_operand_kept]) >>
      qspecl_then [`t`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
      >- metis_tac[eval_phis_state_equiv,state_equiv_sym,exec_result_distinct] >>
      PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[assignElimFunctionTheory.assign_elim_pin_lookup,assignElimFunctionTheory.pin_phi_prefix,
        frame_visits_def]] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  mp_tac (Q.INST [`d` |-> `SUC d`, `d'` |-> `SUC d`] ae_entered_block_visits) >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[lookup_block_MEM,unitLabelMapIdentityTheory.fn_insts_MEM]) >>
  disch_then (qx_choosel_then [`tb`,`v`] strip_assume_tac) >>
  PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[o2FmpHandoffDynTraceTheory.fmp_dyn_frame_visits_append,FILTER_APPEND_DISTRIB] >>
  `run_block_non_phis fuel C bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
      run_block fuel C bb s /\
   run_block_non_phis fuel C tb (v with vs_inst_idx := phi_prefix_length tb.bb_instructions) =
      run_block fuel C tb t` by simp[run_block_def] >>
  simp[] >> irule LIST_REL_APPEND_suff >> conj_tac
  >- (irule LIST_REL_mono >> qpat_assum `LIST_REL _ _ _` (EXISTS_TAC o rand o rator o rator o concl) >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      rpt gen_tac >> PairCases_on `x` >> PairCases_on `y` >>
      simp[state_equiv_def] >> strip_tac >> conj_tac >- metis_tac[] >>
      `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
      qexistsl_tac [`bb`,`tb`] >> fs[]) >>
  Cases_on `run_block fuel C bb s` >> Cases_on `run_block fuel C tb t` >>
  fs[lift_result_def,frame_visits_def] >>
  rename1 `run_block fuel C bb s = OK w` >>
  rename1 `run_block fuel C tb t = OK z` >>
  `w.vs_inst_idx = 0 /\ z.vs_inst_idx = 0 /\ ~w.vs_halted /\ ~z.vs_halted` by
    metis_tac[run_block_OK_inst_idx_0,run_block_OK_not_halted] >>
  `state_equiv (FDOM (assign_elim_copy f)) w z` by fs[state_equiv_def] >>
  simp[] >> PURE_REWRITE_TAC [GSYM frame_visits_def] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem ae_fold_root_sim:
  ^ae_fold_root_sim_term
Proof
  ACCEPT_TAC (MATCH_MP ae_fold_root_sim_from_alignment ae_frame_trace_align)
QED

(* What the walk takes from position 51: AssignElimination keeps the
   dynamic separation guard of the frame run, in the form
   dyn_sep_guard_transport concludes.  The input row at 51 has wf_ssa;
   ssa_weak follows from it by wf_ssa_ssa_weak. *)
Theorem ae_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AssignElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >>
  `f' = assign_elim_function f` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
       venomPassDispatcherTheory.fn_pass_output_def] >>
  `wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o2PassContractTheory.o1_fn_shape_at_def,fn_shape_ok_at_def,inst_shape_ok_at_def,EVERY_MEM] >>
  match_mp_tac (Q.INST [`V` |-> `dyn_kept (set (fn_ir_vars f'))`,`X` |-> `X`,
    `f` |-> `f`,`s` |-> `s`] dyn_sep_guard_transport) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >> gen_tac >>
  `frame_visits [] (trace_function fuel' X f' s) =
    frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qspecl_then [`fuel'`,`X`,`f`,`s`,`f'`] mp_tac ae_fold_root_sim >>
  impl_tac >- simp[] >> strip_tac >> qexistsl_tac [`fuel'`,`K F`,`m`] >> simp[]
QED


Overload af_operand_link = ``\dfg a b.
  ?v i. a = Var v /\ LENGTH (dfg_get_uses dfg v) <= 1 /\
    dfg_get_def dfg v = SOME i /\
    ((i.inst_opcode = ASSIGN /\ i.inst_operands = [b]) \/
     (i.inst_opcode = ADD /\ ?lit. af_extract_val_lit i = SOME (b,lit)))``

Triviality af_root_writer:
  fn_inst_wf f /\ af_operand_link (dfg_build_function f) (Var x) b ==>
  ?c. dfg_get_def (dfg_build_function f) x = SOME c /\ MEM c (fn_insts f) /\
      c.inst_outputs = [x] /\ MEM b c.inst_operands /\ c.inst_opcode <> PHI /\
      (!E:(string,num # num) fmap. gen_derived_root E c = op_root E b) /\
      (!u. dyn_alloc_site c u = NONE)
Proof
  strip_tac >> gvs[] >> rename1 `dfg_get_def (dfg_build_function f) x = SOME i` >>
  `MEM x i.inst_outputs /\ MEM i (fn_insts f)` by metis_tac[dfg_build_function_correct] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `i.inst_outputs = [x]` by (Cases_on `i.inst_outputs` >> gvs[inst_wf_def,LENGTH_NIL]) >>
  simp[dyn_alloc_site_def,gen_derived_root_def] >>
  gvs[af_extract_val_lit_def,AllCaseEqs(),is_lit_op_def] >>
  Cases_on `lit` >> gvs[is_lit_op_def,op_root_def] >>
  gen_tac >> Cases_on `op_root E b` >> fs[op_root_def]
QED

Triviality af_root_hop:
  wf_function f /\ ssa_weak f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  af_operand_link (dfg_build_function f) (Var x) (Var y) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\
  (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
         def_available_at f bb (SOME i) x) /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> drule_all af_root_writer >> strip_tac >>
  match_mp_tac (Q.INST [`C` |-> `C`, `c` |-> `c`, `d` |-> `d`, `n` |-> `n`,
    `p` |-> `p`, `s0` |-> `s0`, `e` |-> `e`, `i` |-> `i`, `s` |-> `s`]
    dyn_root_writer_link) >> simp[] >> metis_tac[]
QED

Triviality af_effective_base_path:
  !dfg seen curr target. RTC (af_operand_link dfg) curr (af_effective_base dfg seen curr target)
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [af_effective_base_def] >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> Cases_on `curr` >> gvs[] >>
  rename1 `Var v <> target` >>
  Cases_on `1 < LENGTH (dfg_get_uses dfg v)` >> gvs[] >>
  Cases_on `dfg_get_def dfg v` >> gvs[] >>
  rename1 `dfg_get_def dfg v = SOME i` >>
  Cases_on `i.inst_id IN seen` >> gvs[] >>
  Cases_on `i.inst_opcode = ASSIGN` >> gvs[]
  >- (Cases_on `i.inst_operands` >> gvs[] >>
      rename1 `i.inst_operands = op::tail` >> Cases_on `tail` >> gvs[] >>
      irule (cj 2 RTC_RULES) >> metis_tac[NOT_LESS]) >>
  Cases_on `i.inst_opcode = ADD` >> gvs[] >>
  Cases_on `af_extract_val_lit i` >> gvs[] >>
  rename1 `af_extract_val_lit i = SOME pair` >> PairCases_on `pair` >> gvs[] >>
  irule (cj 2 RTC_RULES) >> metis_tac[NOT_LESS]
QED


Triviality af_effective_base_var:
  af_effective_base dfg seen curr target = Var y ==>
  ?x. curr = Var x /\ RTC (af_operand_link dfg) (Var x) (Var y)
Proof
  strip_tac >> mp_tac (Q.SPECL [`dfg`,`seen`,`curr`,`target`] af_effective_base_path) >>
  rw[Once RTC_CASES1] >> irule (cj 2 RTC_RULES) >> metis_tac[]
QED

Triviality af_rewrite_operand_path:
  af_rewrite_inst dfg info i = SOME j /\ MEM (Var y) j.inst_operands ==>
  ?x. MEM (Var x) i.inst_operands /\ RTC (af_operand_link dfg) (Var x) (Var y)
Proof
  simp[af_rewrite_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `i.inst_outputs` >> simp[] >> rename1 `i.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[] >> Cases_on `ALOOKUP info out` >> simp[] >>
  rename1 `ALOOKUP info out = SOME vi` >> Cases_on `vi` >> simp[vi_base_def,vi_offset_def] >>
  rename1 `ALOOKUP info out = SOME (VarInfo bopt off)` >> Cases_on `bopt` >> simp[] >>
  rename1 `ALOOKUP info out = SOME (VarInfo (SOME bop) off)` >>
  Cases_on `bop` >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule af_effective_base_var >> strip_tac >>
  rename1 `imm_base = Var x` >> (qexists_tac `x` >> conj_tac
  >- (gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs()]) >> gs[])
QED

Triviality af_extracted_var:
  (af_extract_val_lit i = SOME (opnd,literal) \/
   af_extract_sub_val_lit i = SOME (opnd,literal)) /\
  MEM (Var x) i.inst_operands ==> opnd = Var x
Proof
  strip_tac >> gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs(),is_lit_op_def] >>
  Cases_on `literal` >> gvs[is_lit_op_def]
QED

Triviality af_rewrite_operand_image:
  af_rewrite_inst dfg info i = SOME j /\ MEM (Var x) i.inst_operands ==>
  ?opnd. MEM opnd j.inst_operands /\ RTC (af_operand_link dfg) (Var x) opnd
Proof
  simp[af_rewrite_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `i.inst_outputs` >> simp[] >> rename1 `i.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[] >> Cases_on `ALOOKUP info out` >> simp[] >>
  rename1 `ALOOKUP info out = SOME vi` >> Cases_on `vi` >> simp[vi_base_def,vi_offset_def] >>
  rename1 `ALOOKUP info out = SOME (VarInfo bopt off)` >> Cases_on `bopt` >> simp[] >>
  rename1 `ALOOKUP info out = SOME (VarInfo (SOME bop) off)` >>
  Cases_on `bop` >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  `imm_base = Var x` by metis_tac[af_extracted_var] >>
  metis_tac[af_effective_base_path]
QED

Theorem af_transform_operand_image:
  MEM (Var x) i.inst_operands ==>
  ?opnd. MEM opnd (af_transform_inst dfg info i).inst_operands /\
         RTC (af_operand_link dfg) (Var x) opnd
Proof
  `MEM (Var x) i.inst_operands ==>
    ?opnd. MEM opnd i.inst_operands /\ RTC (af_operand_link dfg) (Var x) opnd`
    by (strip_tac >> qexists_tac `Var x` >> simp[]) >>
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg info i` >> simp[] >> metis_tac[af_rewrite_operand_image]
QED

Theorem af_transform_keeps_shared_operand:
  1 < LENGTH (dfg_get_uses dfg x) /\ MEM (Var x) i.inst_operands ==>
  MEM (Var x) (af_transform_inst dfg info i).inst_operands
Proof
  strip_tac >> drule af_transform_operand_image >>
  disch_then (qspecl_then [`info`,`dfg`] strip_assume_tac) >>
  qpat_x_assum `RTC _ (Var x) _` mp_tac >> fs[Once RTC_CASES1]
QED

Triviality af_effective_link_var:
  fn_inst_wf fn /\ af_operand_link (dfg_build_function fn) (Var x) (Var y) ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\
    pure_decode_opcode i.inst_opcode /\
    (!v. MEM (Var v) i.inst_operands <=> v = y) /\
    (!j1 j2. MEM j1 (fn_insts fn) /\ MEM j2 (fn_insts fn) /\
      MEM (Var x) j1.inst_operands /\ MEM (Var x) j2.inst_operands ==> j1 = j2)
Proof
  strip_tac >> gvs[] >> rename1 `LENGTH (dfg_get_uses (dfg_build_function fn) x) <= 1` >>
  `(!j1 j2. MEM j1 (fn_insts fn) /\ MEM j2 (fn_insts fn) /\
    MEM (Var x) j1.inst_operands /\ MEM (Var x) j2.inst_operands ==> j1 = j2)`
    by (rpt strip_tac >>
        `MEM j1 (dfg_get_uses (dfg_build_function fn) x) /\
         MEM j2 (dfg_get_uses (dfg_build_function fn) x)` by
          (conj_tac >> irule dfg_build_function_uses_complete >> simp[MEM_operand_vars_eq_Var]) >>
        Cases_on `dfg_get_uses (dfg_build_function fn) x` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `i.inst_outputs = [x]`
    by (Cases_on `i.inst_outputs` >> gvs[inst_wf_def,LENGTH_NIL]) >>
  qexists_tac `i` >>
  gvs[pure_decode_opcode_def,operand_only_opcode_def,af_extract_val_lit_def,AllCaseEqs(),is_lit_op_def] >> Cases_on `lit` >> gvs[is_lit_op_def]
QED


Triviality af_transform_operand_path:
  MEM (Var y) (af_transform_inst dfg info i).inst_operands ==>
  ?x. MEM (Var x) i.inst_operands /\ RTC (af_operand_link dfg) (Var x) (Var y)
Proof
  `MEM (Var y) i.inst_operands ==>
    ?x. MEM (Var x) i.inst_operands /\ RTC (af_operand_link dfg) (Var x) (Var y)`
    by (strip_tac >> qexists_tac `y` >> simp[]) >>
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg info i` >> simp[] >>
  metis_tac[af_rewrite_operand_path]
QED

Overload af_read_cone = ``\xs k p.
  ?j. j <= k /\ (j = k \/ (EL j xs).inst_opcode = ASSERT) /\
    RTC (pure_dda_step xs) j p``

Triviality af_window_hop_source:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m /\
  ((k < p /\ p <= m) \/ (p < k /\ anchored_before b.bb_instructions k p x)) /\
  ~af_read_cone b.bb_instructions k p /\
  MEM (Var x) (EL p b.bb_instructions).inst_operands /\
  af_operand_link (dfg_build_function f) (Var x) (Var y) ==>
  ?d. d < p /\ ~af_read_cone b.bb_instructions k d /\
      MEM (Var y) (EL d b.bb_instructions).inst_operands /\
      ((k < d /\ d <= m) \/ (d < k /\ anchored_before b.bb_instructions k d y))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac af_effective_link_var >>
  qpat_assum `read_window_anchored _ _ _` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `p < LENGTH b.bb_instructions` by (qpat_x_assum `(_ /\ _) \/ (_ /\ _)` mp_tac >> rpt strip_tac >> decide_tac) >>
  `!u. u < LENGTH b.bb_instructions /\ MEM (Var x) (EL u b.bb_instructions).inst_operands ==> p = u`
    by (rpt strip_tac >>
        `EL p b.bb_instructions = EL u b.bb_instructions` by metis_tac[MEM_fn_insts,EL_MEM] >>
        metis_tac[inst_ids_el_eq,wf_function_def]) >>
  `!j u. u <= j /\ j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
       RTC (pure_dda_step b.bb_instructions) j u ==>
       ~MEM (Var x) (EL u b.bb_instructions).inst_operands`
    by (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
        `u < LENGTH b.bb_instructions` by decide_tac >>
        `p = u` by metis_tac[] >>
        qpat_x_assum `~af_read_cone _ _ p` mp_tac >>
        simp[] >> qexists_tac `j` >> simp[]) >>
  `?d. d < p /\ MEM x (EL d b.bb_instructions).inst_outputs /\
       (k <= d \/ (d < k /\ !v. MEM (Var v) (EL d b.bb_instructions).inst_operands ==>
                               anchored_before b.bb_instructions k d v))`
    by (`(?d. k <= d /\ d < p /\ MEM x (EL d b.bb_instructions).inst_outputs) \/
         anchored_before b.bb_instructions k p x` by metis_tac[]
        >- (qexists_tac `d` >> simp[]) >>
        qpat_x_assum `anchored_before _ _ _ _`
          (strip_assume_tac o ONCE_REWRITE_RULE [anchored_before_cases])
        >| [qsuff_tac `F` >- simp[] >> metis_tac[],
            qsuff_tac `F` >- simp[] >> metis_tac[],
            qexists_tac `d` >> fs[MIN_DEF,AllCaseEqs()] >> decide_tac]) >>
  `d < LENGTH b.bb_instructions` by decide_tac >>
  `EL d b.bb_instructions = i`
    by (fs[wf_ssa_def] >>
        metis_tac[fn_insts_mem_block,ssa_unique_output_block,EL_MEM,MEM]) >>
  `i.inst_opcode <> ASSERT`
    by (strip_tac >> qpat_x_assum `pure_decode_opcode i.inst_opcode` mp_tac >>
        simp[pure_decode_opcode_def,operand_only_opcode_def]) >>
  `d <> k`
    by (strip_tac >> `MEM i.inst_opcode [MLOAD;ILOAD;SHA3]` by metis_tac[] >>
        pop_assum mp_tac >> qpat_x_assum `pure_decode_opcode i.inst_opcode` mp_tac >>
        simp[pure_decode_opcode_def,operand_only_opcode_def] >> rpt strip_tac >> fs[]) >>
  `(EL d b.bb_instructions).inst_outputs = [x]` by metis_tac[] >>
  `~af_read_cone b.bb_instructions k d`
    by (disch_then (qx_choose_then `j` (map_every assume_tac o CONJUNCTS)) >>
        qpat_x_assum `RTC (pure_dda_step _) j d`
          (strip_assume_tac o ONCE_REWRITE_RULE [RTC_CASES2])
        >- gvs[] >>
        qpat_x_assum `pure_dda_step _ _ _`
          (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
        `v = x` by (qpat_x_assum `MEM v (EL d b.bb_instructions).inst_outputs` mp_tac >>
                     qpat_assum `(EL d b.bb_instructions).inst_outputs = [x]`
                       (fn th => simp_tac bool_ss [th,MEM])) >>
        `p = u` by metis_tac[] >>
        qpat_x_assum `~af_read_cone _ _ p` (mp_tac o BETA_RULE) >>
        simp[] >> qexists_tac `j` >> fs[]) >>
  `p <= m` by (qpat_x_assum `(_ /\ _) \/ (_ /\ _)` strip_assume_tac >> decide_tac) >>
  qexists_tac `d` >> fs[LESS_OR_EQ] >>
  (disj1_tac >> decide_tac)
QED

Overload af_source_window_operand = ``\xs k m p v.
  MEM (Var v) (EL p xs).inst_operands /\
  ((k < p /\ p <= m) \/ (p < k /\ anchored_before xs k p v)) /\
  ~af_read_cone xs k p``

Triviality af_window_chain_source:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m ==>
  !a c. RTC (af_operand_link (dfg_build_function f)) a c ==>
    !p x y. a = Var x /\ c = Var y /\ af_source_window_operand b.bb_instructions k m p x ==>
      ?q. q <= p /\ af_source_window_operand b.bb_instructions k m q y
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (rpt strip_tac >> qexists_tac `p` >> gvs[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `_ = Var y` SUBST_ALL_TAC >>
  `?v. a' = Var v` by (qpat_assum `af_operand_link _ _ (Var y)` (mp_tac o BETA_RULE) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `a' = Var v` SUBST_ALL_TAC >>
  first_x_assum (qspecl_then [`p`,`x`,`v`] mp_tac) >> impl_tac >- fs[] >>
  disch_then (qx_choose_then `q` (map_every assume_tac o CONJUNCTS o BETA_RULE)) >>
  drule_all af_window_hop_source >>
  disch_then (qx_choose_then `d` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> fs[] >> decide_tac
QED

Theorem af_window_operand_source:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m /\ k < p /\ p <= m /\
  MEM (Var y) (af_transform_inst (dfg_build_function f)
      (af_compute_fn_var_info f) (EL p b.bb_instructions)).inst_operands ==>
  ?q. q <= p /\ af_source_window_operand b.bb_instructions k m q y
Proof
  strip_tac >> drule_then strip_assume_tac af_transform_operand_path >>
  `~af_read_cone b.bb_instructions k p`
    by (rpt strip_tac >> drule dftReadWindowProducerTheory.pure_dda_reaches_producer >>
        disch_then (qspec_then `$<` mp_tac) >>
        simp[transitive_def,pure_dda_step_def] >> decide_tac) >>
  mp_tac af_window_chain_source >> simp[] >>
  disch_then (qspecl_then [`Var x`,`Var y`] mp_tac) >> simp[] >>
  disch_then (qspec_then `p` mp_tac) >> fs[]
QED

Overload af_boundary = ``\f. boundary_state f
  (\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s)``

Overload af_inst = ``\f. af_transform_inst (dfg_build_function f) (af_compute_fn_var_info f)``

Theorem af_window_operand_order:
  wf_function f /\ wf_ssa f /\ MEM b f.fn_blocks /\
  p < LENGTH b.bb_instructions /\ d < LENGTH b.bb_instructions /\
  (EL p b.bb_instructions).inst_opcode <> PHI /\
  MEM v (EL d b.bb_instructions).inst_outputs /\
  MEM (Var v) (af_inst f (EL p b.bb_instructions)).inst_operands ==>
  d < p
Proof
  strip_tac >> qabbrev_tac `i = EL p b.bb_instructions` >>
  `MEM i b.bb_instructions` by simp[Abbr `i`,EL_MEM] >>
  `def_available_at f b (SOME i) v`
    by (qpat_x_assum `MEM (Var v) (af_inst f i).inst_operands` mp_tac >>
        simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
        Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >>
        simp[] >> strip_tac >> metis_tac[af_rewrite_operands_available,wf_ssa_def,def_dominates_uses_def]) >>
  qpat_x_assum `def_available_at _ _ _ _` (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
  `def_bb = b /\ def_inst = EL d b.bb_instructions`
    by metis_tac[ssa_unique_output_block,wf_ssa_def,EL_MEM] >>
  gvs[Abbr `i`] >>
  rename1 `EL prior b.bb_instructions = EL d b.bb_instructions` >>
  `prior < LENGTH b.bb_instructions` by decide_tac >>
  `d = prior /\ p = j` by metis_tac[inst_ids_el_eq,wf_function_def] >> simp[]
QED

Triviality af_decode_seed:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  i.inst_outputs = [out] /\ step_inst_base i s = OK u ==>
  af_boundary f (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all decode_read_step_result >> strip_tac >>
  fs[get_instruction_def,AllCaseEqs()] >>
  `MEM i (fn_insts f)` by metis_tac[lookup_block_MEM,MEM_fn_insts,EL_MEM] >>
  `?pre tail. fn_insts f = pre ++ i::tail` by metis_tac[MEM_SPLIT] >>
  `ALOOKUP (af_compute_fn_var_info f) out = SOME (VarInfo (SOME (Var out)) 0w)` by
    (mp_tac (Q.INST [`fn` |-> `f`,`inst` |-> `i`,`v` |-> `out`] af_info_at_definition) >>
     simp[af_compute_info_step_def]) >>
  rename1 `u = update_var out actual s` >>
  qpat_x_assum `u = update_var _ _ _` SUBST_ALL_TAC >>
  `update_var out w (update_var out actual s) = update_var out w s` by simp[update_var_def,FUPDATE_EQ] >>
  pop_assum SUBST1_TAC >>
  irule (BETA_RULE (Q.INST [`Q` |->
    `\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s`]
    boundary_state_single_output)) >>
  asm_simp_tac bool_ss [] >> simp[af_local_fact,vi_sound_def,eval_operand_def,lookup_var_def,FLOOKUP_UPDATE,wordsTheory.WORD_ADD_0]
QED

Triviality af_decode_inst:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode <> INVOKE ==>
  step_inst_base (af_inst f i) s = step_inst_base i s
Proof
  strip_tac >> simp[af_transform_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >> simp[] >>
  drule_all af_rewrite_step_at_boundary >> disch_then (qspecl_then [`0`,`X`] mp_tac) >>
  drule af_rewrite_inst_cases >> strip_tac >> fs[step_inst_non_invoke]
QED

Triviality af_decode_inst_shape:
  (pure_decode_opcode i.inst_opcode ==> pure_decode_opcode (af_inst f i).inst_opcode) /\
  (~MEM i.inst_opcode [ADD;SUB] ==> af_inst f i = i)
Proof
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> fs[pure_decode_opcode_def,operand_only_opcode_def]
QED

Triviality af_decode_slice:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  pure_decode_run (TAKE n (DROP s.vs_inst_idx b.bb_instructions)) s ==>
  pure_decode_run (TAKE n (DROP s.vs_inst_idx (MAP (af_inst f) b.bb_instructions))) s
Proof
  strip_tac >>
  match_mp_tac (Q.SPECL [`n`,`s.vs_inst_idx`,`s.vs_inst_idx`,`s`,`s`]
    (MP_CANON (Q.INST [`xs` |-> `b.bb_instructions`,
      `ys` |-> `MAP (af_inst f) b.bb_instructions`,
      `R` |-> `\n k l u v. k = l /\ u = v /\ k = u.vs_inst_idx /\
        af_boundary f u /\ lookup_block u.vs_current_bb f.fn_blocks = SOME b`]
      pure_decode_slice_rel_transport))) >>
  BETA_TAC >> simp[] >> conj_tac
  >- (rpt strip_tac >> fs[EL_MAP,decode_fault_at_def,af_decode_inst_shape]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> gvs[EL_MAP] >>
  rename1 `step_inst_base (EL st.vs_inst_idx b.bb_instructions) st = OK z` >>
  qabbrev_tac `i = EL st.vs_inst_idx b.bb_instructions` >>
  `i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI`
    by metis_tac[read_window_opcode_facts,MEM] >>
  `get_instruction b st.vs_inst_idx = SOME i` by simp[Abbr `i`,get_instruction_def] >>
  `step_inst_base (af_inst f i) st = OK z` by metis_tac[af_decode_inst] >>
  `step_inst 0 X i st = OK z` by simp[step_inst_non_invoke] >>
  (conj_tac >- (Cases_on `pure_decode_opcode i.inst_opcode` >> simp[af_decode_inst_shape] >>
      `~MEM i.inst_opcode [ADD;SUB]` by fs[pure_decode_opcode_def,operand_only_opcode_def] >>
      fs[af_decode_inst_shape])) >>
  qexists_tac `z` >> simp[] >>
  (conj_tac >| [ALL_TAC, metis_tac[venomInstPropsTheory.step_preserves_control_flow]]) >>
  irule (BETA_RULE (Q.INST [`Q` |->
    `\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s`,
    `bb` |-> `b`, `fuel` |-> `0`, `ctx` |-> `X`] boundary_state_step)) >>
  fs[Abbr `i`,af_local_fact] >> qexists_tac `X` >> simp[]
QED

Theorem af_decode_slice_after_read:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  i.inst_outputs = [out] /\ step_inst_base i s = OK u ==>
  !w n. pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) b.bb_instructions))
          (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx) ==>
        pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) (MAP (af_inst f) b.bb_instructions)))
          (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all af_decode_seed >> rpt strip_tac >>
  rename1 `pure_decode_run _ (update_var out w u with vs_inst_idx := _)` >>
  first_x_assum (qspec_then `w` assume_tac) >>
  drule_all decode_read_step_result >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `update_var out w u with vs_inst_idx := SUC s.vs_inst_idx`]
    af_decode_slice) >>
  fs[update_var_def]
QED

val _ = List.app
  (fn (name, tm) =>
     if null (free_vars tm) andalso type_of tm = Type.bool then
       print (name ^ ": typechecked, 0 free variables\n")
     else raise Fail (name ^ ": expected a closed Boolean statement"))
  [
    ("ae_frame_trace_align", ae_frame_trace_align_term),
    ("ae_fold_root_sim", ae_fold_root_sim_term),
    ("ae_dyn_sep_guard", ``
!rpolicy observed sp f out f' X X' s R.
  fn_pass_step rpolicy (CFP_Simple VP_AssignElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
``)
  ]


Overload af_block = ``\f. af_transform_block (dfg_build_function f) (af_compute_fn_var_info f)``

Overload af_aligned_visit = ``\f (e,g,i,u) (e',g',j,v).
  e = e' /\ g = f /\ g' = af_transform_function f /\
  j = af_inst f i /\ u = v /\ af_boundary f u /\
  ?bb. lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb u.vs_inst_idx = SOME i``

Triviality af_lookup_block:
  lookup_block l (af_transform_function f).fn_blocks =
  OPTION_MAP (af_block f) (lookup_block l f.fn_blocks)
Proof
  simp[af_transform_function_def,passSimulationPropsTheory.lookup_block_map,af_transform_block_label]
QED

Triviality af_trace_block_align:
  !n s. n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME b /\ af_boundary f s ==>
    LIST_REL (af_aligned_visit f)
      (frame_visits p (trace_block p d fuel C f b s))
      (frame_visits p (trace_block p d fuel C (af_transform_function f) (af_block f b) s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  `!q. frame_visits q [] = []` by simp[frame_visits_def] >>
  `get_instruction (af_block f b) s.vs_inst_idx =
     OPTION_MAP (af_inst f) (get_instruction b s.vs_inst_idx)` by
    simp[af_transform_block_def,affineFoldingProofsTheory.get_instruction_map] >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (PURE_ONCE_REWRITE_TAC [cj 2 dftGasFromListTraceDefsTheory.trace_defs] >> simp[]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  `get_instruction (af_block f b) s.vs_inst_idx = SOME (af_inst f i)` by simp[] >>
  `step_inst fuel C (af_inst f i) s = step_inst fuel C i s` by
    (simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
     Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >>
     simp[] >> metis_tac[af_rewrite_step_at_boundary]) >>
  qpat_assum `get_instruction b _ = SOME i` (fn src =>
    qpat_assum `get_instruction (af_block f b) _ = SOME _` (fn dst =>
      PURE_ONCE_REWRITE_TAC
        (map (MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) [src,dst]))) >>
  simp[af_transform_inst_id,affineFoldingProofsTheory.af_transform_inst_terminator] >>
  Cases_on `step_inst fuel C i s` >> simp[] >>
  rename1 `step_inst fuel C i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  `s.vs_inst_idx < LENGTH b.bb_instructions /\ EL s.vs_inst_idx b.bb_instructions = i` by
    fs[get_instruction_def,AllCaseEqs()] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH b.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` irule) >>
  simp[] >> metis_tac[boundary_state_step,af_local_fact]
QED

Theorem af_frame_trace_align:
  !fuel p d C f s.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s ==>
    LIST_REL (af_aligned_visit f)
      (frame_visits p (trace_blocks p d fuel C f s))
      (frame_visits p (trace_blocks p d fuel C (af_transform_function f) s))
Proof
  Induct >- simp[dftGasFromListTraceDefsTheory.trace_blocks_zero,frame_visits_def] >>
  rpt gen_tac >> strip_tac >>
  `!q. frame_visits q [] = []` by simp[frame_visits_def] >>
  PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[af_lookup_block] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  `eval_phis s (af_block f b).bb_instructions = eval_phis s b.bb_instructions /\
   phi_prefix_length (af_block f b).bb_instructions = phi_prefix_length b.bb_instructions` by
    simp[af_transform_block_def,eval_phis_af_transform_inst,phi_prefix_length_af_transform_inst] >>
  simp[] >> Cases_on `eval_phis s b.bb_instructions` >> simp[] >>
  rename1 `eval_phis s b.bb_instructions = OK u` >>
  qabbrev_tac `v = u with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `af_boundary f v /\ lookup_block v.vs_current_bb f.fn_blocks = SOME b` by
    (simp[Abbr`v`] >> metis_tac[boundary_state_phis,eval_phis_preserves_current_bb,af_local_fact]) >>
  `run_block fuel C b s = run_block_non_phis fuel C b v /\
   run_block fuel C (af_block f b) s = run_block_non_phis fuel C (af_block f b) v` by
    simp[run_block_def,Abbr`v`] >>
  `run_block_non_phis fuel C (af_block f b) v = run_block_non_phis fuel C b v` by
    metis_tac[af_block_eq_from_boundary] >>
  simp[] >> irule LIST_REL_APPEND_suff >> conj_tac
  >- (irule af_trace_block_align >> simp[] >> metis_tac[]) >>
  Cases_on `run_block_non_phis fuel C b v` >> simp[] >>
  rename1 `run_block_non_phis fuel C b v = OK w` >>
  Cases_on `w.vs_halted` >> simp[] >>
  first_x_assum irule >> simp[] >> metis_tac[boundary_state_block,af_local_fact]
QED


Triviality af_add_literal_root:
  i.inst_opcode = ADD /\ (i.inst_operands = [a; Lit w] \/ i.inst_operands = [Lit w; a]) ==>
  gen_derived_root E i = op_root E a
Proof
  strip_tac >> simp[gen_derived_root_def,op_root_def] >>
  Cases_on `a` >> simp[] >> BasicProvers.CASE_TAC >> simp[]
QED

Triviality af_extracted_root:
  (i.inst_opcode = ADD /\ af_extract_val_lit i = SOME (a,l)) \/
  (i.inst_opcode = SUB /\ af_extract_sub_val_lit i = SOME (a,l)) ==>
  MEM a i.inst_operands /\ !E:(string,num # num) fmap. gen_derived_root E i = op_root E a
Proof
  strip_tac >> gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs(),is_lit_op_def] >>
  Cases_on `l` >> gvs[is_lit_op_def] >> simp[af_add_literal_root,gen_derived_root_def,op_root_def] >>
  metis_tac[af_add_literal_root]
QED

Triviality af_rewrite_root_image:
  af_rewrite_inst dfg info i = SOME j ==>
  ?a b. MEM a i.inst_operands /\ i.inst_opcode <> PHI /\
    RTC (af_operand_link dfg) a b /\
    (!E:(string,num # num) fmap.
      gen_derived_root E i = op_root E a /\ gen_derived_root E j = op_root E b)
Proof
  simp[af_rewrite_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `i.inst_outputs` >> simp[] >> rename1 `i.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[] >> Cases_on `ALOOKUP info out` >> simp[] >>
  rename1 `ALOOKUP info out = SOME vi` >> Cases_on `vi` >> simp[vi_base_def,vi_offset_def] >>
  rename1 `ALOOKUP info out = SOME (VarInfo bopt off)` >> Cases_on `bopt` >> simp[] >>
  rename1 `ALOOKUP info out = SOME (VarInfo (SOME bop) off)` >>
  Cases_on `bop` >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  `MEM imm_base i.inst_operands /\
   !E:(string,num # num) fmap. gen_derived_root E i = op_root E imm_base` by
    metis_tac[af_extracted_root] >>
  qexists_tac `imm_base` >> simp[] >>
  qpat_assum `af_effective_base dfg {} imm_base _ = _` (fn eq =>
    EXISTS_TAC (rhs (concl eq)) >>
    conj_tac >- (PURE_ONCE_REWRITE_TAC [GSYM eq] >> MATCH_ACCEPT_TAC af_effective_base_path)) >>
  simp[gen_derived_root_def,op_root_def] >>
  gen_tac >> BasicProvers.CASE_TAC >> simp[]
QED


Triviality af_root_path_at_visit:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ i.inst_opcode <> PHI /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ MEM a i.inst_operands /\
  RTC (af_operand_link (dfg_build_function f)) a b ==>
  op_root (roots_at vs k).re_vars a = op_root (roots_at vs k).re_vars b
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `ssa_weak f /\ ssa_form f /\ def_dominates_uses f` by
    metis_tac[wf_ssa_def,venomWeakSsaDefsTheory.wf_ssa_ssa_weak] >>
  `vs = frame_visits [] (trace_blocks [] 0 fuel X f s0)` by
    fs[dftGasFromListTraceDefsTheory.trace_function_def,fn_entry_state_def,venom_state_component_equality] >>
  qabbrev_tac `E = (roots_at vs k).re_vars` >>
  qspecl_then [`af_operand_link (dfg_build_function f)`,
    `\w. op_root E a = op_root E w /\ !v. w = Var v ==> def_available_at f bb (SOME i) v`,
    `a`] (mp_tac o BETA_RULE) RTC_ALT_RIGHT_INDUCT >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >>
          `MEM bb f.fn_blocks /\ MEM i bb.bb_instructions` by
            (gvs[get_instruction_def,AllCaseEqs()] >> metis_tac[lookup_block_MEM,EL_MEM]) >>
          fs[def_dominates_uses_def] >> metis_tac[]) >>
      rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `?x. y = Var x` by fs[] >> pop_assum strip_assume_tac >>
      qpat_x_assum `y = Var x` SUBST_ALL_TAC >>
      drule_all af_root_writer >> strip_tac >>
      `def_available_at f bb (SOME i) x` by metis_tac[] >>
      Cases_on `?u. z = Var u`
      >- (pop_assum (qx_choose_then `u` SUBST_ALL_TAC) >> simp[] >> conj_tac
          >- (qpat_assum `op_root E a = _` (fn th => REWRITE_TAC [th]) >>
              simp_tac (srw_ss()) [Abbr`E`,op_root_def] >>
              match_mp_tac (Q.INST [`C` |-> `X`,`d` |-> `0`,`p` |-> `[]`,`n` |-> `fuel`,
                `e` |-> `e`,`i` |-> `i`,`s` |-> `s`,`s0` |-> `s0`] af_root_hop) >>
              asm_rewrite_tac[] >> metis_tac[]) >>
          `?db. MEM db f.fn_blocks /\ MEM c db.bb_instructions` by metis_tac[fn_insts_mem_block] >>
          `def_available_at f db (SOME c) u` by (fs[def_dominates_uses_def] >> metis_tac[]) >>
          metis_tac[loadElimNormalizeAvailabilityTheory.le_available_via_definition,MEM]) >>
      `!j. j <= k ==> ?ev inst t. EL j vs = (ev,f,inst,t) /\ MEM inst (fn_insts f)` by
        (rpt strip_tac >> `j < LENGTH vs` by decide_tac >>
         qabbrev_tac `w = EL j vs` >> PairCases_on `w` >>
         fs[markerTheory.Abbrev_def] >> metis_tac[le_frame_visits_insts,EL_MEM]) >>
      `op_root E z = NONE` by (Cases_on `z` >> gvs[op_root_def]) >>
      simp[] >> gvs[op_root_def,Abbr`E`] >>
      `MEM x c.inst_outputs` by simp[] >>
      `!M:(string,num # num) fmap. gen_derived_root M c = NONE` by
        (Cases_on `z` >> gvs[]) >>
      match_mp_tac (Q.INST [`c` |-> `c`,`f` |-> `f`] dyn_unrooted_writer) >> simp[] >>
      qx_gen_tac `other_inst` >> strip_tac >>
      `?cb. MEM cb f.fn_blocks /\ MEM c cb.bb_instructions` by metis_tac[fn_insts_mem_block] >>
      `?ob. MEM ob f.fn_blocks /\ MEM other_inst ob.bb_instructions` by
        metis_tac[fn_insts_mem_block] >>
      mp_tac (Q.INST [`fn` |-> `f`,`v` |-> `x`,`inst` |-> `c`,`inst'` |-> `other_inst`,
        `bb` |-> `cb`,`bb'` |-> `ob`] venomWfPropsTheory.ssa_form_output_unique) >>
      simp[]) >>
  disch_then (qspec_then `b` mp_tac) >> simp[]
QED


Triviality af_phis_roots:
  !xs. phis_roots p E (MAP (af_inst f) xs) = phis_roots p E xs
Proof
  Induct >> simp[phis_roots_def] >> gen_tac >> Cases_on `h.inst_opcode = PHI`
  >- simp[af_transform_inst_def] >> simp[af_transform_inst_not_phi]
QED

Triviality af_visit_roots:
  visit_roots G (e,af_transform_function f,af_inst f i,s) =
  visit_roots G (e,f,i,s)
Proof
  simp[visit_roots_def,block_entry_visit_def,entry_roots_def,af_lookup_block] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >>
  simp[af_transform_block_def,phi_prefix_length_af_transform_inst,af_phis_roots]
QED

Triviality af_gen_step_at_visit:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i ==>
  gen_step (af_inst f i) s (roots_at vs k) = gen_step i s (roots_at vs k)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >> simp[] >>
  rename1 `af_rewrite_inst _ _ i = SOME j` >>
  drule af_rewrite_root_image >> strip_tac >>
  `op_root (roots_at vs k).re_vars a = op_root (roots_at vs k).re_vars b` by
    (match_mp_tac (Q.INST [`X` |-> `X`,`fuel` |-> `fuel`,`e` |-> `e`,`i` |-> `i`,
       `s` |-> `s`,`s0` |-> `s0`,`bb` |-> `bb`] af_root_path_at_visit) >> asm_rewrite_tac[]) >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[gen_step_def,dyn_alloc_site_def] >>
  metis_tac[]
QED

Triviality af_function_visits_align:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s ==>
  LIST_REL (af_aligned_visit f) (frame_visits [] (trace_function fuel X f s))
    (frame_visits [] (trace_function fuel X (af_transform_function f) s))
Proof
  strip_tac >>
  `fn_entry_label (af_transform_function f) = fn_entry_label f` by
    simp[af_transform_function_def,GSYM passTransformTheory.function_map_transform_def,
         passSimulationPropsTheory.fmt_preserves_entry_label,af_transform_block_label] >>
  `fn_entry_label f = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  `s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def] >>
  irule af_frame_trace_align >> metis_tac[boundary_state_entry]
QED

Theorem af_fold_root_sim:
  !fuel X f s vs ws.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s /\
    vs = frame_visits [] (trace_function fuel X f s) /\
    ws = frame_visits [] (trace_function fuel X (af_transform_function f) s) ==>
    LENGTH ws = LENGTH vs /\ !k. k < LENGTH vs ==> roots_at ws k = roots_at vs k
Proof
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `LIST_REL (af_aligned_visit f) vs ws` by metis_tac[af_function_visits_align] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  conj_tac >- simp[] >>
  `!k. k < LENGTH vs ==> ?e i u bb.
      EL k vs = (e,f,i,u) /\ EL k ws = (e,af_transform_function f,af_inst f i,u) /\
      lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
      get_instruction bb u.vs_inst_idx = SOME i` by
    (rpt strip_tac >> first_x_assum drule >>
     qabbrev_tac `v = EL k vs` >> qabbrev_tac `w = EL k ws` >>
     PairCases_on `v` >> PairCases_on `w` >> simp[markerTheory.Abbrev_def] >> metis_tac[]) >>
  `!k. k <= LENGTH vs ==> FOLDL visit_step empty_roots (TAKE k ws) =
                           FOLDL visit_step empty_roots (TAKE k vs)` by
    (Induct >- simp[] >> strip_tac >>
     `k < LENGTH vs /\ k < LENGTH ws` by decide_tac >>
     qpat_assum `!k. k < LENGTH vs ==> ?e i u bb. _` (qspec_then `k` mp_tac) >> simp_tac bool_ss [] >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `TAKE (SUC k) vs = TAKE k vs ++ [EL k vs] /\
      TAKE (SUC k) ws = TAKE k ws ++ [EL k ws]` by metis_tac[TAKE_SUC,TAKE1_DROP] >>
     qpat_x_assum `vs = frame_visits _ _` (fn src =>
       qpat_x_assum `ws = frame_visits _ _` kall_tac >>
       simp[FOLDL_APPEND,visit_step_def,af_visit_roots,GSYM roots_at_def] >>
       assume_tac src) >>
     qpat_assum `EL k vs = _` (fn th => PURE_REWRITE_TAC [GSYM th,GSYM roots_at_def]) >>
     match_mp_tac (Q.INST [`X` |-> `X`,`fuel` |-> `fuel`,`s0` |-> `s`,`s` |-> `u`] af_gen_step_at_visit) >>
     metis_tac[]) >>
  rpt strip_tac >> qpat_assum `!k. k < LENGTH vs ==> _` drule >> strip_tac >>
  qpat_x_assum `vs = frame_visits _ _` kall_tac >> qpat_x_assum `ws = frame_visits _ _` kall_tac >>
  simp[roots_at_def,af_visit_roots]
QED


Triviality af_step_back:
  step_back_assign i a = SOME b ==> step_back_assign (af_inst f i) a = SOME b
Proof
  Cases_on `af_inst f i = i` >> simp[] >>
  `i.inst_opcode <> ASSIGN` by (CCONTR_TAC >> gvs[af_transform_inst_def]) >>
  Cases_on `a` >> simp[step_back_assign_def,af_transform_inst_outputs] >> rw[]
QED

Triviality af_same_after_assigns:
  !xs a b. same_after_assigns xs a b ==> same_after_assigns (MAP (af_inst f) xs) a b
Proof
  Induct >> simp[same_after_assigns_def] >> rpt gen_tac >> Cases_on `a = b` >>
  Cases_on `step_back_assign h a` >> Cases_on `step_back_assign h b` >>
  simp[] >> strip_tac >> imp_res_tac af_step_back >> simp[]
QED

Triviality af_revert_forward_pair:
  revert_forward_pair bb i j ==> revert_forward_pair (af_block f bb) i j
Proof
  strip_tac >> drule lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >> strip_tac >>
  `MAP (af_inst f) mid = mid` by
    (simp[LIST_EQ_REWRITE,EL_MAP] >> fs[EVERY_EL] >> rpt strip_tac >> simp[af_transform_inst_def]) >>
  `af_inst f a = a /\ af_inst f b = b` by simp[af_decode_inst_shape] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`pre` |-> `MAP (af_inst f) pre`,`post` |-> `MAP (af_inst f) post`,
     `bb` |-> `af_block f bb`] lowerDloadConfiguredOriginsTheory.revert_forward_pair_segment) >>
  simp[af_transform_block_def,GSYM MAP_REVERSE,af_same_after_assigns] >> metis_tac[af_same_after_assigns]
QED

Theorem af_revert_forward:
  in_revert_forward f s ==> in_revert_forward (af_transform_function f) s
Proof
  simp[in_revert_forward_def,revert_forward_at_def,af_lookup_block] >>
  metis_tac[af_revert_forward_pair]
QED


Triviality af_block_output_index:
  wf_function f /\ wf_ssa f /\ MEM b f.fn_blocks /\
  d < LENGTH b.bb_instructions /\ q < LENGTH b.bb_instructions /\
  MEM x (EL d b.bb_instructions).inst_outputs /\ MEM x (EL q b.bb_instructions).inst_outputs ==>
  d = q
Proof
  metis_tac[wf_ssa_def,wf_function_def,EL_MEM,ssa_unique_output_block,inst_ids_el_eq]
QED

Triviality af_dda_target_edge:
  wf_function f /\ wf_ssa f /\ MEM b f.fn_blocks /\
  d < LENGTH b.bb_instructions /\ q < LENGTH b.bb_instructions /\
  (EL q b.bb_instructions).inst_opcode <> PHI /\ pure_decode_opcode (EL d b.bb_instructions).inst_opcode /\
  MEM x (EL d b.bb_instructions).inst_outputs /\
  MEM (Var x) (af_inst f (EL q b.bb_instructions)).inst_operands ==>
  pure_dda_step (MAP (af_inst f) b.bb_instructions) q d
Proof
  strip_tac >> `d < q` by (irule af_window_operand_order >> metis_tac[]) >>
  `~writes_between (MAP (af_inst f) b.bb_instructions) x (SUC d) q` by
    (strip_tac >> fs[writes_between_def] >>
     `EL i (MAP (af_inst f) b.bb_instructions) = af_inst f (EL i b.bb_instructions)`
       by (irule EL_MAP >> simp[]) >>
     `MEM x (EL i b.bb_instructions).inst_outputs` by fs[af_transform_inst_outputs] >>
     `d = i` by (irule af_block_output_index >> qexistsl_tac [`b`,`f`,`x`] >> simp[] >> decide_tac) >>
     decide_tac) >>
  simp[pure_dda_step_def,EL_MAP,af_decode_inst_shape,af_transform_inst_outputs] >>
  qexists_tac `x` >> simp[]
QED

Triviality af_skipped_writer_input:
  wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\ d < LENGTH b.bb_instructions /\
  MEM z (EL d b.bb_instructions).inst_outputs /\ MEM (Var x) (EL d b.bb_instructions).inst_operands /\
  af_operand_link (dfg_build_function f) (Var z) a ==> a = Var x
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> drule_all af_root_writer >> strip_tac >>
  `c = EL d b.bb_instructions` by
    metis_tac[wf_ssa_def,fn_insts_mem_block,EL_MEM,ssa_unique_output_block,listTheory.MEM] >>
  qpat_x_assum `af_operand_link _ _ _` mp_tac >> strip_tac >> gvs[] >>
  metis_tac[af_extracted_var,listTheory.MEM]
QED

Triviality af_skipped_producer_operand:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks ==>
  !j u. RTC (pure_dda_step b.bb_instructions) j u ==>
    j < LENGTH b.bb_instructions /\ (EL j b.bb_instructions).inst_opcode <> PHI ==>
    u < LENGTH b.bb_instructions /\ (EL u b.bb_instructions).inst_opcode <> PHI /\
    !x. MEM (Var x) (EL u b.bb_instructions).inst_operands ==>
      ?q a. q < LENGTH b.bb_instructions /\ (EL q b.bb_instructions).inst_opcode <> PHI /\
        RTC (pure_dda_step (MAP (af_inst f) b.bb_instructions)) j q /\
        MEM a (af_inst f (EL q b.bb_instructions)).inst_operands /\
        RTC (af_operand_link (dfg_build_function f)) (Var x) a
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (rpt strip_tac >> simp[] >> drule af_transform_operand_image >>
      disch_then (qspecl_then [`af_compute_fn_var_info f`,`dfg_build_function f`] strip_assume_tac) >>
      qexistsl_tac [`j`,`opnd`] >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `pure_dda_step _ _ _` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  rename1 `pure_decode_opcode (EL d b.bb_instructions).inst_opcode` >>
  rename1 `MEM z (EL d b.bb_instructions).inst_outputs` >>
  `d < LENGTH b.bb_instructions /\ (EL d b.bb_instructions).inst_opcode <> PHI`
    by metis_tac[LESS_TRANS,decode_window_opcode_facts] >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `j < _ /\ _ ==> u < _ /\ _` mp_tac >> simp[] >>
  disch_then (qspec_then `z` mp_tac o CONJUNCT2) >> simp[] >>
  disch_then (qx_choosel_then [`q`,`a`] (map_every ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `RTC (af_operand_link _) (Var z) a`
    (DISJ_CASES_THEN2 ASSUME_TAC (qx_choose_then `mid` (map_every ASSUME_TAC o CONJUNCTS)) o
     BETA_RULE o ONCE_REWRITE_RULE [RTC_CASES1])
  >- (gvs[] >> `pure_dda_step (MAP (af_inst f) b.bb_instructions) q d`
        by (irule af_dda_target_edge >> simp[] >> metis_tac[LESS_TRANS]) >>
      qpat_assum `MEM (Var x) (EL d b.bb_instructions).inst_operands`
        (qx_choose_then `opnd` strip_assume_tac o
         Q.INST [`info` |-> `af_compute_fn_var_info f`, `dfg` |-> `dfg_build_function f`] o
         MATCH_MP af_transform_operand_image) >>
      qexistsl_tac [`d`,`opnd`] >> simp[] >>
      irule (cj 2 RTC_RULES_RIGHT1) >> qexists_tac `q` >> simp[]) >>
  `mid = Var x` by (match_mp_tac (Q.INST [`f` |-> `f`, `b` |-> `b`,
    `d` |-> `d`, `z` |-> `z`] af_skipped_writer_input) >> simp[]) >>
  qexistsl_tac [`q`,`a`] >> gvs[]
QED

Triviality af_read_prefix_shared_nonphi:
!f b k j u x.
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  k < LENGTH b.bb_instructions /\
  MEM (EL k b.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3] /\
  j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
  RTC (pure_dda_step b.bb_instructions) j u /\
  MEM (Var x) (EL u b.bb_instructions).inst_operands /\
  1 < LENGTH (dfg_get_uses (dfg_build_function f) x) ==>
  ?q. q < LENGTH b.bb_instructions /\ (EL q b.bb_instructions).inst_opcode <> PHI /\
      RTC (pure_dda_step (MAP (af_inst f) b.bb_instructions)) j q /\
      MEM (Var x) (af_inst f (EL q b.bb_instructions)).inst_operands
Proof
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `j < LENGTH b.bb_instructions /\ (EL j b.bb_instructions).inst_opcode <> PHI` by
    (conj_tac >- decide_tac >> metis_tac[decode_window_opcode_facts,MEM]) >>
  mp_tac (Q.INST [`f` |-> `f`, `b` |-> `b`] af_skipped_producer_operand) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`j`,`u`] mp_tac) >> simp[] >>
  disch_then (qspec_then `x` mp_tac o cj 3) >> simp[] >>
  disch_then (qx_choosel_then [`q`,`a`] (map_every ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `RTC (af_operand_link _) (Var x) a` mp_tac >>
  simp[Once RTC_CASES1] >> strip_tac >> qexists_tac `q` >> simp[]
QED

Theorem af_read_prefix_shared_use:
!f b k j u x.
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  k < LENGTH b.bb_instructions /\
  MEM (EL k b.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3] /\
  j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
  RTC (pure_dda_step b.bb_instructions) j u /\
  MEM (Var x) (EL u b.bb_instructions).inst_operands /\
  1 < LENGTH (dfg_get_uses (dfg_build_function f) x) ==>
  ?q. q < LENGTH b.bb_instructions /\
      RTC (pure_dda_step (MAP (af_inst f) b.bb_instructions)) j q /\
      MEM (Var x) (af_inst f (EL q b.bb_instructions)).inst_operands
Proof
  metis_tac[af_read_prefix_shared_nonphi]
QED

Triviality af_anchor_from_cone_use:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  k < LENGTH b.bb_instructions /\ MEM (EL k b.bb_instructions).inst_opcode [MLOAD;ILOAD;SHA3] /\
  p < LENGTH b.bb_instructions /\ ~af_read_cone b.bb_instructions k p /\
  MEM (Var x) (EL p b.bb_instructions).inst_operands /\
  q < LENGTH b.bb_instructions /\ (EL q b.bb_instructions).inst_opcode <> PHI /\
  MEM (Var x) (af_inst f (EL q b.bb_instructions)).inst_operands /\
  j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
  RTC (pure_dda_step b.bb_instructions) j u /\ MEM (Var x) (EL u b.bb_instructions).inst_operands ==>
  anchored_before (MAP (af_inst f) b.bb_instructions) k q x
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `u <= j` by
    (drule dftReadWindowProducerTheory.pure_dda_reaches_producer >>
     disch_then (qspec_then `$<` mp_tac) >> simp[transitive_def,pure_dda_step_def] >> decide_tac) >>
  `u < LENGTH b.bb_instructions /\ p <> u` by
    (conj_tac >- decide_tac >> strip_tac >> qpat_x_assum `p = u` SUBST_ALL_TAC >>
     qpat_x_assum `~af_read_cone _ _ _` mp_tac >> simp_tac bool_ss [] >>
     qexists_tac `j` >> asm_rewrite_tac[]) >>
  `1 < LENGTH (dfg_get_uses (dfg_build_function f) x)` by
    (`MEM (EL p b.bb_instructions) (dfg_get_uses (dfg_build_function f) x) /\
      MEM (EL u b.bb_instructions) (dfg_get_uses (dfg_build_function f) x)` by
       (conj_tac >> irule dfg_build_function_uses_complete >> simp[MEM_operand_vars_eq_Var] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
     `EL p b.bb_instructions <> EL u b.bb_instructions` by metis_tac[wf_function_def,inst_ids_el_eq] >>
     Cases_on `dfg_get_uses (dfg_build_function f) x` >> gvs[] >> rename1 `_ = h::rest` >> Cases_on `rest` >> gvs[]) >>
  drule_all af_read_prefix_shared_nonphi >> disch_then (qx_choose_then `r` strip_assume_tac) >>
  `j < LENGTH b.bb_instructions /\ (EL j b.bb_instructions).inst_opcode <> PHI` by
    (conj_tac >- decide_tac >> metis_tac[decode_window_opcode_facts,MEM]) >>
  `r <= j` by
    (qpat_assum `RTC (pure_dda_step (MAP _ _)) j r`
       (qspec_then `$<` mp_tac o MATCH_MP dftReadWindowProducerTheory.pure_dda_reaches_producer) >>
     simp[transitive_def,pure_dda_step_def] >> decide_tac) >>
  `af_inst f (EL j b.bb_instructions) = EL j b.bb_instructions` by
    (irule (cj 2 af_decode_inst_shape) >> Cases_on `j = k` >> gvs[]) >>
  irule anchored_before_use >> qexistsl_tac [`j`,`r`] >> simp[EL_MAP] >>
  strip_tac >> fs[writes_between_def] >>
  `EL i (MAP (af_inst f) b.bb_instructions) = af_inst f (EL i b.bb_instructions)` by simp[EL_MAP] >>
  `i < r /\ i < q` by (conj_tac >> irule af_window_operand_order >>
    qexistsl_tac [`b`,`f`,`x`] >> fs[af_transform_inst_outputs] >> decide_tac) >> decide_tac
QED

Triviality af_cone_writer_use:
  fn_inst_wf f /\ MEM b f.fn_blocks /\ d < k /\ k < LENGTH b.bb_instructions /\
  pure_decode_opcode (EL d b.bb_instructions).inst_opcode /\ MEM x (EL d b.bb_instructions).inst_outputs /\
  af_read_cone b.bb_instructions k d ==>
  ?j u. j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
    RTC (pure_dda_step b.bb_instructions) j u /\ MEM (Var x) (EL u b.bb_instructions).inst_operands
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `af_read_cone _ _ _` (qx_choose_then `j` (map_every ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `RTC _ _ d` (strip_assume_tac o ONCE_REWRITE_RULE [RTC_CASES2])
  >- gvs[pure_decode_opcode_def,operand_only_opcode_def] >>
  fs[pure_dda_step_def] >> `inst_wf (EL d b.bb_instructions)` by
    metis_tac[fn_inst_wf_def,EL_MEM,LESS_TRANS] >>
  `LENGTH (EL d b.bb_instructions).inst_outputs = 1` by
    (Cases_on `(EL d b.bb_instructions).inst_opcode` >> gvs[pure_decode_opcode_def,operand_only_opcode_def,inst_wf_def]) >>
  Cases_on `(EL d b.bb_instructions).inst_outputs` >> gvs[LENGTH_NIL] >> qexistsl_tac [`j`,`u`] >> simp[]
QED

Theorem af_block_window_anchor:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m ==>
  read_window_anchored (MAP (af_inst f) b.bb_instructions) k m
Proof
  strip_tac >> qabbrev_tac `xs = b.bb_instructions` >>
  qpat_assum `read_window_anchored xs k m` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `k < LENGTH xs` by decide_tac >>
  `!p q x. af_source_window_operand xs k m p x /\ q < LENGTH xs /\ (EL q xs).inst_opcode <> PHI /\
     MEM (Var x) (af_inst f (EL q xs)).inst_operands ==>
     (?d. k <= d /\ d < q /\ MEM x (EL d (MAP (af_inst f) xs)).inst_outputs) \/
     anchored_before (MAP (af_inst f) xs) k q x` by
    (completeInduct_on `p` >> rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
     `p <= m /\ p < LENGTH xs` by
       (qpat_x_assum `(k < p /\ _) \/ (_ /\ _)` strip_assume_tac >> decide_tac) >>
     `(?d. k <= d /\ d < p /\ MEM x (EL d xs).inst_outputs) \/ anchored_before xs k p x` by metis_tac[] >>
     pop_assum strip_assume_tac
     >- (disj1_tac >> `d < LENGTH xs` by decide_tac >> qexists_tac `d` >>
         `d < q` by (unabbrev_all_tac >> irule af_window_operand_order >> metis_tac[]) >>
         simp[EL_MAP,af_transform_inst_outputs]) >>
     disj2_tac >> qpat_x_assum `anchored_before xs k p x`
       (DISJ_CASES_THEN2 (qx_choosel_then [`u`,`j`] (map_every ASSUME_TAC o CONJUNCTS))
         (qx_choose_then `d` (map_every ASSUME_TAC o CONJUNCTS)) o ONCE_REWRITE_RULE [anchored_before_cases])
     >- (unabbrev_all_tac >> irule af_anchor_from_cone_use >> metis_tac[]) >>
     `d < p /\ d < k /\ d < LENGTH xs` by (fs[MIN_LT] >> decide_tac) >>
     Cases_on `af_read_cone xs k d`
     >- (unabbrev_all_tac >> drule_all af_cone_writer_use >> strip_tac >>
         irule af_anchor_from_cone_use >> metis_tac[]) >>
     `d < q` by (unabbrev_all_tac >> irule af_window_operand_order >> metis_tac[]) >>
     irule anchored_before_pure >> qexists_tac `d` >>
     simp[MIN_LT,EL_MAP,af_decode_inst_shape,af_transform_inst_outputs] >> reverse conj_tac
     >- (strip_tac >> fs[writes_between_def] >>
         `i = d` by (unabbrev_all_tac >> metis_tac[af_block_output_index,EL_MAP,af_transform_inst_outputs]) >>
         decide_tac) >>
     rpt strip_tac >> rename1 `MEM (Var y) (af_inst f (EL d xs)).inst_operands` >>
     qpat_assum `MEM (Var y) (af_inst f (EL d xs)).inst_operands` (strip_assume_tac o MATCH_MP af_transform_operand_path) >>
     `?r. r <= d /\ af_source_window_operand xs k m r y` by
       (unabbrev_all_tac >> irule af_window_chain_source >> metis_tac[]) >>
     (qpat_x_assum `!r. r < p ==> _` (qspec_then `r` mp_tac) >> impl_tac >- decide_tac) >>
     disch_then (qspecl_then [`d`,`y`] mp_tac) >>
     (impl_tac >- (fs[] >> metis_tac[decode_window_opcode_facts,LESS_TRANS])) >>
     strip_tac >> fs[] >> decide_tac) >>
  simp[read_window_anchored_def,EL_MAP,af_decode_inst_shape] >> conj_tac >- fs[af_decode_inst_shape] >>
  rpt gen_tac >> strip_tac >> `p < LENGTH xs` by decide_tac >>
  qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `p` mp_tac) >>
  impl_tac >- simp[] >> disch_then (ASSUME_TAC o CONJUNCT1) >> conj_tac
  >- (pop_assum strip_assume_tac >> simp[af_decode_inst_shape]) >>
  rpt strip_tac >> `(EL p xs).inst_opcode <> PHI` by metis_tac[read_window_opcode_facts,MEM] >>
  `?q. q <= p /\ af_source_window_operand xs k m q v` by
    (unabbrev_all_tac >> drule_all af_window_operand_source >> simp[]) >>
  first_x_assum (qspecl_then [`q`,`p`,`v`] mp_tac) >> simp[] >> metis_tac[]
QED

Triviality af_gen_access:
  gen_access E (e,af_transform_function f,af_inst f i,u) g r ==> gen_access E (e,f,i,u) g r
Proof
  Cases_on `r` >> simp[o2FmpLoweringHandoffDefsTheory.gen_access_def,af_transform_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst (dfg_build_function f) (af_compute_fn_var_info f) i` >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[mem_read_ops_def,mem_write_ops_def]
QED

Triviality af_visit_exempt:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f u /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME b /\ get_instruction b u.vs_inst_idx = SOME i /\
  visit_exempt (e,f,i,u) ==> visit_exempt (e,af_transform_function f,af_inst f i,u)
Proof
  simp[o2FmpLoweringHandoffDefsTheory.visit_exempt_def,mem_check_exempt_def] >> strip_tac >- metis_tac[af_revert_forward] >>
  disj2_tac >> `MEM i.inst_opcode [MLOAD;ILOAD;SHA3]` by fs[decode_read_at_def] >>
  `af_inst f i = i` by fs[af_decode_inst_shape] >> asm_rewrite_tac[] >>
  match_mp_tac (Q.SPECL [`f`,`af_transform_function f`,`b`,`af_block f b`,`u`,`u`,`i`,`i`]
    decode_read_at_transport_window) >>
  simp[af_lookup_block,af_transform_block_def,get_instruction_map] >> rpt strip_tac >>
  qexists_tac `m` >> conj_tac
  >- (irule af_block_window_anchor >> metis_tac[lookup_block_MEM]) >>
  mp_tac (Q.INST [`s` |-> `u`, `u` |-> `u'`] af_decode_slice_after_read) >> simp[]
QED

Theorem af_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AffineFolding) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >> `f' = af_transform_function f` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def] >>
  fs[o2PassContractTheory.o1_fn_shape_at_def,o2FmpLoweringHandoffDefsTheory.dyn_sep_guard_def] >> gen_tac >>
  `frame_visits [] (trace_function fuel X (af_transform_function f) s) = frame_visits [] (trace_function fuel X' (af_transform_function f) s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >> qabbrev_tac `vs = frame_visits [] (trace_function fuel X f s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel X (af_transform_function f) s)` >>
  `dyn_sep vs /\ LIST_REL (af_aligned_visit f) vs ws` by
    simp[Abbr `vs`,Abbr `ws`,af_function_visits_align] >>
  `LENGTH ws = LENGTH vs /\ !k. k < LENGTH vs ==> roots_at ws k = roots_at vs k` by
    (irule af_fold_root_sim >> qexistsl_tac [`X`,`f`,`fuel`,`s`] >> simp[Abbr `vs`,Abbr `ws`]) >>
  `!k g r. k < LENGTH ws /\ gen_access (roots_at ws k) (EL k ws) g r /\ ~visit_exempt (EL k ws) ==>
    gen_access (roots_at vs k) (EL k vs) g r /\ ~visit_exempt (EL k vs)` by
    (rpt gen_tac >> strip_tac >> `k < LENGTH vs` by decide_tac >>
     qpat_assum `LIST_REL _ vs ws` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     disch_then (qspec_then `k` mp_tac o CONJUNCT2) >> impl_tac >- first_assum ACCEPT_TAC >>
     qabbrev_tac `a = EL k vs` >> qabbrev_tac `b = EL k ws` >>
     PairCases_on `a` >> PairCases_on `b` >> fs[] >> metis_tac[af_gen_access,af_visit_exempt]) >>
  `!k g. gen_demanded ws k g ==> gen_demanded vs k g` by
    (simp[o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >> metis_tac[]) >>
  qpat_x_assum `dyn_sep vs` mp_tac >> simp[o2FmpLoweringHandoffDefsTheory.dyn_sep_def] >> metis_tac[]
QED
