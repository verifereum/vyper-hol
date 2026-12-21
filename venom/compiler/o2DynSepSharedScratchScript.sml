Theory o2DynSepSharedScratch
Ancestors
  o2DynSepTransport o2DynRootsDefs o2LateRow o2PtrRow decodeAbortDefs
  loadElimDefs pointerConfinedDefs codegenRel contextCodegenRel venomExecSemantics
  loadElimFrameVisits o2RootOccurrence assignElimMap venomWfProps
  venomWf venomExecProofs venomInstructionPositionProps
  venomInst venomState finite_map list rich_list arithmetic o1FrameLockstep memLocDefs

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
     !E. gen_derived_root E i' = gen_derived_root E i) /\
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
  c = EL j cb.bb_instructions /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  (EL k ub.bb_instructions).inst_opcode <> PHI /\
  MEM (Var x) (EL k ub.bb_instructions).inst_operands ==>
  ?h. r <= h /\ h <= q /\ EL h bs = cb /\
      (h = r ==> a < j) /\ (h = q ==> j < k)
Proof
  strip_tac >>
  `r < LENGTH bs /\ q < LENGTH labels` by (simp[] >> decide_tac) >>
  `MEM yb f.fn_blocks /\ MEM ub f.fn_blocks` by fs[EVERY_EL] >>
  `fn_reachable f ub.bb_label` by
    (drule_all is_fn_path_prefix_at >> strip_tac >>
     mp_tac (Q.SPECL [`f`,`TAKE (SUC q) labels`] is_fn_path_rtc) >>
     fs[fn_reachable_def, EL_MAP]) >>
  `def_available_at f ub (SOME (EL k ub.bb_instructions)) x` by
    (irule dyn_path_use_available >> simp[EL_MEM]) >>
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
Theorem dyn_copy_root_agree:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ MEM (Var x) i.inst_operands /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  cheat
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
