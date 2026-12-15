Theory concretizePtrPairedFields
Ancestors
  concretizePtrStructuralTranscript concretizePtrValueSelection concretizePtrEventEmbedding
  concretizePtrPrefixLedger concretizePtrStagePlacements concretizePtrBytes
  concretizeStepStructure concretizeStepShape
  concretizeStepRetpc concretizeStageShape concretizeStepContract
  concretizePtrOpaqueRetpc
  ptrDiscipline list rich_list arithmetic pair pred_set

(* The global map is for relocation only; production rewrites have their
   own per-function maps. Metadata is deliberately not equated. *)
Definition ptr_paired_code_def:
  ptr_paired_code R local_positions positions f g <=>
    R f g /\ fn_entry_label f = fn_entry_label g /\
    g.fn_blocks = (concretize_function_with_positions (local_positions f) f).fn_blocks /\
    (!bb inst. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = ALLOCA ==>
      FLOOKUP (local_positions f) (Allocation inst.inst_id) =
        OPTION_MAP FST (FLOOKUP positions (Allocation inst.inst_id)))
End

Definition ptr_paired_cursor_def:
  ptr_paired_cursor local_positions a at <=>
    a.po_state.vs_current_bb = at.po_state.vs_current_bb /\
    a.po_state.vs_prev_bb = at.po_state.vs_prev_bb /\
    ?bb bbt indices.
      lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
      lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
      MEM bb a.po_fn.fn_blocks /\ MEM bbt at.po_fn.fn_blocks /\
      ptr_ledger_block_alignment (local_positions a.po_fn)
        bb.bb_instructions bbt.bb_instructions indices /\
      at.po_state.vs_inst_idx < LENGTH indices /\
      a.po_state.vs_inst_idx <= EL at.po_state.vs_inst_idx indices /\
      (!k. a.po_state.vs_inst_idx <= k /\
        k < EL at.po_state.vs_inst_idx indices ==>
        (EL k bb.bb_instructions).inst_opcode = NOP) /\
      a.po_inst = EL a.po_state.vs_inst_idx bb.bb_instructions /\
      at.po_inst = EL at.po_state.vs_inst_idx bbt.bb_instructions
End

Definition ptr_paired_params_def:
  ptr_paired_params positions a at
      (tokens,registry,births,PT,TG,saved,entries) <=>
    (PT = [] /\ a.po_state.vs_params = at.po_state.vs_params) \/
    ptr_args_transport births positions PT
      (REPLICATE (LENGTH a.po_state.vs_params) {})
      a.po_state.vs_params at.po_state.vs_params
End

Definition ptr_paired_frame_def:
  ptr_paired_frame frame obs <=>
    frame.cf_fn = obs.po_fn /\ frame.cf_inst = obs.po_inst /\
    frame.cf_state = obs.po_state /\ frame.cf_params = obs.po_params /\
    frame.cf_prov = obs.po_prov /\ frame.cf_tvar = obs.po_taint.t_var
End

Definition ptr_paired_saved_tags_def:
  ptr_paired_saved_tags tags (tokens,registry,births,PT,TG,saved,entries) <=>
    tags = (PT,TG)
End

Definition ptr_paired_call_def:
  ptr_paired_call h ht done H frame framet tags (n,j) <=>
    j < LENGTH done /\ n = EL j done /\
    ptr_paired_frame frame (EL n h) /\
    ptr_paired_frame framet (EL j ht) /\
    (EL n h).po_inst.inst_opcode = INVOKE /\
    (EL j ht).po_inst.inst_opcode = INVOKE /\
    ptr_paired_saved_tags tags (EL n H)
End

Definition ptr_paired_callers_def:
  ptr_paired_callers h ht done H a at saved calls <=>
    LENGTH calls = LENGTH a.po_stack /\
    LENGTH calls = LENGTH at.po_stack /\ LENGTH calls = LENGTH saved /\
    (!k. k < LENGTH calls ==>
      ptr_paired_call h ht done H (EL k a.po_stack) (EL k at.po_stack)
        (EL k saved) (EL k calls))
End

Definition ptr_paired_write_owner_def:
  ptr_paired_write_owner (dyn:num) (lo:num) positions (rho:num -> num) xs
      (tokens,registry,births,PT,TG,saved,entries) <=>
    !x. x IN xs ==>
      (x < lo /\ rho x = x) \/
      (?token aid base sz pos k. MEM token tokens /\ k < sz /\ x = base + k /\ rho x = pos + k /\
        FLOOKUP births (token,aid) = SOME (base,sz) /\
        FLOOKUP positions (Allocation aid) = SOME (pos,sz)) \/
      (dyn <= x /\ rho x = x)
End

Definition ptr_paired_write_def:
  ptr_paired_write lo positions C Ct h ht done H (n,j,rho) <=>
    j < LENGTH done /\ n = EL j done /\ SUC n < LENGTH h /\
    SUC j < LENGTH ht /\
    range_bytes (step_writes (EL n h).po_inst (EL n h).po_state
      (EL (SUC n) h).po_state) <> {} /\
    ptr_ledger_write_pair C Ct rho (EL n h) (EL (SUC n) h)
      (EL j ht) (EL (SUC j) ht) /\
    ptr_paired_write_owner (dyn_floor C (EL n h).po_state) lo positions rho
      (range_bytes (step_writes (EL n h).po_inst (EL n h).po_state
        (EL (SUC n) h).po_state)) (EL (SUC n) H)
End

Definition ptr_paired_writes_def:
  ptr_paired_writes lo positions C Ct h ht done H W <=>
    EVERY (ptr_paired_write lo positions C Ct h ht done H) W /\
    ALL_DISTINCT (MAP (\(n,j,rho). j) W) /\
    (!j. j < LENGTH done /\
      ~is_terminator (EL (EL j done) h).po_inst.inst_opcode /\
      (EL (EL j done) h).po_inst.inst_opcode <> INVOKE /\
      range_bytes (step_writes (EL (EL j done) h).po_inst
        (EL (EL j done) h).po_state (EL (SUC (EL j done)) h).po_state) <> {} ==>
      ?rho. MEM (EL j done,j,rho) W)
End

(* This is an origin, not agreement of any later endpoint memories. *)
Definition ptr_paired_initial_origin_def:
  ptr_paired_initial_origin lo (vs0:venom_state) x y value <=>
    x < lo /\ y = x /\ value = read_byte x vs0.vs_memory
End

Theorem ptr_paired_initial_sentinel:
  ptr_bytes_agree {x | x < lo} I vs0.vs_memory vs0.vs_memory
Proof
  simp[ptr_bytes_agree_def]
QED

Theorem ptr_paired_write_owner_byte:
  !dyn lo positions (rho:num -> num) xs tokens registry births PT TG saved entries x.
  ptr_paired_write_owner dyn lo positions rho xs
    (tokens,registry,births,PT,TG,saved,entries) /\ x IN xs ==>
  (x < lo /\ rho x = x) \/
  (?token aid base sz pos k. MEM token tokens /\ k < sz /\ x = base + k /\ rho x = pos + k /\
    FLOOKUP births (token,aid) = SOME (base,sz) /\
    FLOOKUP positions (Allocation aid) = SOME (pos,sz)) \/
  (dyn <= x /\ rho x = x)
Proof
  simp[ptr_paired_write_owner_def]
QED

(* Only prefix geometry is used here; there is no operational extension
   or current-memory agreement premise. *)
Theorem ptr_paired_write_retained:
  !rho. LENGTH H = LENGTH h /\
  ptr_paired_write lo positions C Ct h ht done H (n,j,rho) ==>
  ptr_paired_write lo positions C Ct (h ++ hs) (ht ++ ts)
    (done ++ ds) (H ++ snapshots) (n,j,rho)
Proof
  rpt gen_tac >> simp[ptr_paired_write_def] >> strip_tac >>
  `n < LENGTH h /\ j < LENGTH ht /\ SUC n < LENGTH H` by decide_tac >>
  gvs[EL_APPEND_EQN]
QED

Theorem ptr_paired_call_retained:
  n < LENGTH h /\ j < LENGTH ht /\ LENGTH H = LENGTH h /\
  ptr_paired_call h ht done H frame framet tags (n,j) ==>
  ptr_paired_call (h ++ hs) (ht ++ ts) (done ++ ds) (H ++ snapshots)
    frame framet tags (n,j)
Proof
  simp[ptr_paired_call_def] >> strip_tac >> gvs[EL_APPEND_EQN]
QED

Theorem ptr_paired_write_event:
  !W rho. ptr_paired_writes lo positions C Ct h ht done H W /\
  MEM (n,j,rho) W ==>
  ptr_paired_write lo positions C Ct h ht done H (n,j,rho)
Proof
  simp[ptr_paired_writes_def, EVERY_MEM]
QED

Theorem ptr_paired_writes_retained:
  !W. ptr_paired_writes lo positions C Ct h ht done H W /\
  LENGTH H = LENGTH h ==>
  EVERY (ptr_paired_write lo positions C Ct (h ++ hs) (ht ++ ts)
    (done ++ ds) (H ++ snapshots)) W
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  PairCases_on `e` >> irule ptr_paired_write_retained >>
  goal_assum (drule_at Any) >>
  irule ptr_paired_write_event >> goal_assum (drule_at Any) >> simp[]
QED

Theorem ptr_paired_callers_retained:
  ptr_paired_callers h ht done H a at saved calls /\
  EVERY (\n. n < LENGTH h) done /\ LENGTH done < LENGTH ht /\
  LENGTH H = LENGTH h /\ b.po_stack = a.po_stack /\ bt.po_stack = at.po_stack ==>
  ptr_paired_callers (h ++ hs) (ht ++ ts) (done ++ ds) (H ++ snapshots)
    b bt saved calls
Proof
  rewrite_tac[ptr_paired_callers_def] >> strip_tac >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!k. _` (qspec_then `k` mp_tac) >> simp[] >>
  Cases_on `EL k calls` >> strip_tac >>
  irule ptr_paired_call_retained >>
  goal_assum (drule_at Any) >> gvs[ptr_paired_call_def, EVERY_EL]
QED

Theorem ptr_paired_callers_push:
  ptr_paired_callers h ht done H a at saved calls /\
  LENGTH H = LENGTH h /\ h <> [] /\ LENGTH ht = SUC (LENGTH done) /\
  LAST H = (tokens,registry,births,PT,TG,saved,entries) /\
  LAST h = a /\ LAST ht = at /\
  EVERY (\n. n < LENGTH h) done /\
  b.po_stack = fr::a.po_stack /\ bt.po_stack = frt::at.po_stack /\
  ptr_paired_frame fr a /\ ptr_paired_frame frt at /\
  a.po_inst.inst_opcode = INVOKE /\ at.po_inst.inst_opcode = INVOKE ==>
  ptr_paired_callers (h ++ [b]) (ht ++ [bt]) (done ++ [LENGTH h - 1])
    (H ++ [snap]) b bt ((PT,TG)::saved) ((LENGTH h - 1,LENGTH done)::calls)
Proof
  strip_tac >>
  `ptr_paired_callers (h ++ [b]) (ht ++ [bt]) (done ++ [LENGTH h - 1])
     (H ++ [snap]) a at saved calls` by
    (irule ptr_paired_callers_retained >> simp[] >> qexistsl_tac [`a`,`at`] >> simp[]) >>
  fs[ptr_paired_callers_def] >>
  qx_gen_tac `k` >> Cases_on `k` >> simp[] >- (
    `LENGTH ht - 1 = LENGTH done /\ H <> [] /\ ht <> []` by
      (Cases_on `H` >> Cases_on `ht` >> gvs[]) >>
    `EL (LENGTH h - 1) h = a /\ EL (LENGTH done) ht = at /\
     EL (LENGTH h - 1) H = (tokens,registry,births,PT,TG,saved,entries)` by
      (qpat_x_assum `LAST h = a` mp_tac >>
       qpat_x_assum `LAST ht = at` mp_tac >>
       qpat_x_assum `LAST H = _` mp_tac >> simp[LAST_EL, PRE_SUB1]) >>
    `LENGTH h - 1 < LENGTH h /\ LENGTH h - 1 < LENGTH H /\
     LENGTH done < LENGTH ht` by (Cases_on `h` >> gvs[] >> decide_tac) >>
    simp[ptr_paired_call_def, ptr_paired_saved_tags_def, EL_APPEND_EQN]) >>
  simp[]
QED

Theorem ptr_paired_callers_pop:
  ptr_paired_callers h ht done H a at saved calls /\ a.po_stack <> [] /\
  LENGTH H = LENGTH h /\ LENGTH done < LENGTH ht /\
  EVERY (\n. n < LENGTH h) done /\
  b.po_stack = TL a.po_stack /\ bt.po_stack = TL at.po_stack ==>
  ptr_paired_callers (h ++ hs) (ht ++ ts) (done ++ ds)
    (H ++ snapshots) b bt (TL saved) (TL calls)
Proof
  strip_tac >>
  `ptr_paired_callers (h ++ hs) (ht ++ ts) (done ++ ds)
     (H ++ snapshots) a at saved calls` by
    (irule ptr_paired_callers_retained >> simp[] >> metis_tac[]) >>
  fs[ptr_paired_callers_def] >>
  Cases_on `calls` >> Cases_on `saved` >>
  Cases_on `a.po_stack` >> Cases_on `at.po_stack` >> gvs[] >>
  gen_tac >> strip_tac >>
  first_x_assum (qspec_then `SUC k` mp_tac) >> simp[]
QED

Theorem ptr_paired_writes_gap:
  !ws. ptr_paired_writes lo positions C Ct h ht done H ws /\
  LENGTH H = LENGTH h /\ EVERY (\n. SUC n < LENGTH h) done ==>
  ptr_paired_writes lo positions C Ct (h ++ hs) ht done (H ++ snapshots) ws
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (ptr_paired_write lo positions C Ct (h ++ hs) ht done
    (H ++ snapshots)) ws` by
    (drule_all ptr_paired_writes_retained >>
     disch_then (qspecl_then [`[]`,`snapshots`,`hs`,`[]`] mp_tac) >> simp[]) >>
  rewrite_tac[ptr_paired_writes_def] >> conj_tac >- simp[] >>
  conj_tac >- gvs[ptr_paired_writes_def] >>
  rpt strip_tac >>
  `SUC (EL j done) < LENGTH h` by gvs[EVERY_EL] >>
  `EL j done < LENGTH h` by decide_tac >>
  gvs[EL_APPEND_EQN, ptr_paired_writes_def] >>
  first_x_assum irule >> simp[]
QED

(* The optional new ledger entry is local to the departing endpoint. *)
Theorem ptr_paired_writes_pair:
  !ws extra. ptr_paired_writes lo positions C Ct h ht done H ws /\
  LENGTH H = LENGTH h /\ 0 < LENGTH h /\
  LENGTH ht = SUC (LENGTH done) /\ EVERY (\n. SUC n < LENGTH h) done /\
  (extra = [] \/ ?rho. extra = [(LENGTH h - 1,LENGTH done,rho)]) /\
  EVERY (ptr_paired_write lo positions C Ct (h ++ [b]) (ht ++ [bt])
    (done ++ [LENGTH h - 1]) (H ++ [snapshot])) extra /\
  (~is_terminator (LAST h).po_inst.inst_opcode /\
    (LAST h).po_inst.inst_opcode <> INVOKE /\
    range_bytes (step_writes (LAST h).po_inst (LAST h).po_state b.po_state) <> {} ==>
    ?rho. MEM (LENGTH h - 1,LENGTH done,rho) extra) ==>
  ptr_paired_writes lo positions C Ct (h ++ [b]) (ht ++ [bt])
    (done ++ [LENGTH h - 1]) (H ++ [snapshot]) (ws ++ extra)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (ptr_paired_write lo positions C Ct (h ++ [b]) (ht ++ [bt])
    (done ++ [LENGTH h - 1]) (H ++ [snapshot])) ws` by
    (drule_all ptr_paired_writes_retained >> simp[]) >>
  rewrite_tac[ptr_paired_writes_def] >> conj_tac >- simp[EVERY_APPEND] >>
  conj_tac
  >- (qpat_x_assum `_ ==> ?rho. MEM _ extra` kall_tac >>
      qpat_x_assum `extra = [] \/ _` strip_assume_tac >> gvs[]
      >- gvs[ptr_paired_writes_def] >>
      simp[ALL_DISTINCT_APPEND] >> conj_tac
      >- gvs[ptr_paired_writes_def] >>
      simp[MEM_MAP, FORALL_PROD] >> rpt strip_tac >>
      drule_all ptr_paired_write_event >>
      simp[ptr_paired_write_def]) >>
  rpt strip_tac >> Cases_on `j < LENGTH done`
  >- (`SUC (EL j done) < LENGTH h` by gvs[EVERY_EL] >>
      `EL j done < LENGTH h` by decide_tac >>
      gvs[EL_APPEND_EQN, ptr_paired_writes_def] >>
      first_x_assum drule >> simp[] >> metis_tac[]) >>
  `j = LENGTH done` by gvs[] >>
  `LAST h = EL (LENGTH h - 1) h` by
    (`h <> []` by (Cases_on `h` >> fs[]) >>
     `PRE (LENGTH h) = LENGTH h - 1` by decide_tac >> simp[LAST_EL]) >>
  `SUC (LENGTH h - 1) = LENGTH h` by decide_tac >>
  gvs[EL_APPEND_EQN] >> metis_tac[]
QED

Theorem ptr_paired_write_owned_byte:
  !ws rho. ptr_paired_writes lo positions C Ct h ht done H ws /\
  MEM (n,j,rho) ws /\
  EL (SUC n) H = (tokens,registry,births,PT,TG,saved,entries) /\
  x IN range_bytes (step_writes (EL n h).po_inst (EL n h).po_state
    (EL (SUC n) h).po_state) ==>
  (x < lo /\ rho x = x) \/
  (?token aid base sz pos k. MEM token tokens /\ k < sz /\ x = base + k /\ rho x = pos + k /\
    FLOOKUP births (token,aid) = SOME (base,sz) /\
    FLOOKUP positions (Allocation aid) = SOME (pos,sz)) \/
  (dyn_floor C (EL n h).po_state <= x /\ rho x = x)
Proof
  rpt gen_tac >> strip_tac >> drule_all ptr_paired_write_event >>
  simp[ptr_paired_write_def] >> strip_tac >>
  drule_all ptr_paired_write_owner_byte >> simp[]
QED

Theorem ptr_paired_code_retpc:
  ptr_paired_code R lp positions f g ==>
  (retpc_var f x <=> retpc_var g x)
Proof
  simp[ptr_paired_code_def, unitShapeDefsTheory.retpc_var_def] >> strip_tac >>
  drule concretize_blocks_copy_phi >>
  disch_then (qspecl_then [`x`,`RETPC_PARAM`] mp_tac) >>
  simp[concretize_positions_copy_phi]
QED

(* The historical mixed fact is an input here. C1.10.8 installs it in the
   sample certificate; restoration never reinterprets caller variables
   using a callee token. *)
Theorem ptr_paired_call_mixed:
  ptr_paired_call h ht done H frame framet tags (n,j) /\
  ptr_mixed_vars births positions TG (EL n h).po_taint
    (EL n h).po_fn (EL j ht).po_fn (EL n h).po_state (EL j ht).po_state ==>
  ptr_mixed_vars births positions TG (EL n h).po_taint
    frame.cf_fn framet.cf_fn frame.cf_state framet.cf_state
Proof
  simp[ptr_paired_call_def, ptr_paired_frame_def] >> metis_tac[]
QED

Theorem ptr_paired_callers_mixed:
  ptr_paired_callers h ht done H a at saved calls /\ k < LENGTH calls /\
  EL k calls = (n,j) /\
  ptr_mixed_vars births positions TG (EL n h).po_taint
    (EL n h).po_fn (EL j ht).po_fn (EL n h).po_state (EL j ht).po_state ==>
  ptr_mixed_vars births positions TG (EL n h).po_taint
    (EL k a.po_stack).cf_fn (EL k at.po_stack).cf_fn
    (EL k a.po_stack).cf_state (EL k at.po_stack).cf_state
Proof
  strip_tac >> fs[ptr_paired_callers_def] >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
  drule_all ptr_paired_call_mixed >> simp[]
QED

(* Only completed events before q survive. Their source and target
   immediate successors both remain inside the two departure cuts. *)
Theorem ptr_paired_write_departure_cut:
  !rho.
  ptr_paired_write lo positions C Ct h ht done H (n,j,rho) /\
  ptr_event_embedding h ht (done ++ [LENGTH h - 1]) /\
  LENGTH H = LENGTH h /\ j < q /\ q < LENGTH done ==>
  ptr_paired_write lo positions C Ct
    (TAKE (SUC (EL q done)) h) (TAKE (SUC q) ht) (TAKE q done)
    (TAKE (SUC (EL q done)) H) (n,j,rho)
Proof
  gen_tac >> rewrite_tac[ptr_paired_write_def] >> strip_tac >>
  `EL q done < LENGTH h /\ q < LENGTH ht` by
    (fs[ptr_event_embedding_def, EVERY_EL] >>
     qpat_x_assum `!n. n < LENGTH _ ==> _` (qspec_then `q` mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  `n < EL q done` by
    (fs[ptr_event_embedding_def] >>
     qpat_x_assum `!i j. _` (qspecl_then [`j`,`q`] mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  gvs[LENGTH_TAKE, EL_TAKE]
QED

Theorem ptr_paired_writes_departure_cut:
  !ws.
  ptr_paired_writes lo positions C Ct h ht done H ws /\
  ptr_event_embedding h ht (done ++ [LENGTH h - 1]) /\
  LENGTH H = LENGTH h /\ q < LENGTH done ==>
  ptr_paired_writes lo positions C Ct
    (TAKE (SUC (EL q done)) h) (TAKE (SUC q) ht) (TAKE q done)
    (TAKE (SUC (EL q done)) H) (FILTER (\(n,j,rho). j < q) ws)
Proof
  gen_tac >> strip_tac >>
  `EL q done < LENGTH h /\ q < LENGTH ht` by
    (fs[ptr_event_embedding_def, EVERY_EL] >>
     qpat_x_assum `!n. n < LENGTH _ ==> _` (qspec_then `q` mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  qpat_x_assum `ptr_paired_writes _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[ptr_paired_writes_def] >> strip_tac >> rpt conj_tac
  >- (simp[EVERY_MEM, MEM_FILTER, FORALL_PROD] >> rpt strip_tac >>
      irule ptr_paired_write_departure_cut >>
      rpt (goal_assum (drule_at Any)) >> fs[EVERY_MEM])
  >- (`MAP (\(n,j,rho). j) (FILTER (\(n,j,rho). j < q) ws) =
       FILTER (\j. j < q) (MAP (\(n,j,rho). j) ws)` by
        (rewrite_tac[FILTER_MAP] >> AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
         simp[FUN_EQ_THM, FORALL_PROD]) >>
      simp[FILTER_ALL_DISTINCT]) >>
  simp[LENGTH_TAKE, EL_TAKE] >> rpt strip_tac >>
  `EL j done < EL q done` by
    (fs[ptr_event_embedding_def] >>
     qpat_x_assum `!i j. _` (qspecl_then [`j`,`q`] mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  `EL j done < LENGTH h /\ SUC (EL j done) < LENGTH h` by decide_tac >>
  qpat_x_assum `!j. j < LENGTH done /\ _ ==> _` (qspec_then `j` mp_tac) >>
  gvs[MEM_FILTER, EL_TAKE] >> metis_tac[]
QED
