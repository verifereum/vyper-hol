Theory o2PtrProvenance
Ancestors
  o2PtrRow ptrDiscipline basePtrProofs frameExecutionHistory
  basePtrDefs cfgDefs unitMemInv venomWf venomState venomInst venomLayout
  finite_map words list pred_set relation
  frameHistoryCfg frameHistoryInstructions frameHistoryCompleted
  frameHistoryDefinitions frameCfgBoundary contextCodegenRel venomExecProofs
  venomWfProps venomInstProps rich_list o2PassContract dfgDefs
  ptrSafeRun contextActiveInstProps frameRawEndpoints unitTransformDefs
  lowerDloadPtrDalloca venomExecSemantics
  bpJoinSSAOrbit basePtrConvergence basePtrConvergenceOrder basePtrConvergenceOrbit
  concretizeAnalysisScan frameOriginHistory o1LowerDloadGhost pointerConfinedDefs
  o2RootOccurrence passSimulationProps frameOriginHistoryPreservation
  frameOriginHistoryOccurrences
  concretizeAnalysisSupport concretizeAnalysisRoots pointerClosure basePtrConvergenceTransfer
  dfgAnalysisProps venomInstIdsProps loadElimNormalizeAvailability
  fnPlanLineageEntryWitness o1PassContract arithmetic pair dfgCorrectnessProof
  frameOriginHistoryCompletedWrites o1FrameLockstep tailMergeStep
  makeSsaCurrentAvailability mmDfgProofs[qualified]

(* The event and provenance witnesses belong to one pointer. *)
val bp_dynamic_root_provenance_at_frame_history = ``
  frame_history vs C stk PG G tn fn inst s hs h /\
  mem_inv raw_mem_ok C vs /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  wf_ssa fn /\ bp = bp_analyze (cfg_analyze fn) fn ==>
  !v a. lookup_var v s = SOME a /\
        (?root off. MEM root (fn_insts fn) /\ root.inst_opcode = DALLOCA /\
          MEM (Ptr (Allocation root.inst_id) off) (bp_get_ptrs bp v)) ==>
        ?i root pre b size_op size_word off.
          MEM (Ptr (Allocation root.inst_id) off) (bp_get_ptrs bp v) /\
          SUC i < LENGTH h /\ EL i h = (root,pre) /\
          bp_dynamic_root_event h i root.inst_id b /\ b < dimword (:256) /\
          root.inst_opcode = DALLOCA /\ root.inst_operands = [size_op] /\
          eval_operand size_op pre = SOME size_word /\
          (!k. off = SOME k ==> a = n2w (b + k)) /\
          FLOOKUP G v = SOME (b,ceil32 (w2n size_word))``;

(* The last history element is the unexecuted instruction at the cut. *)
Definition bp_latest_dynamic_root_event_def:
  bp_latest_dynamic_root_event h aid =
    let events = {i | SUC i < LENGTH h /\ ?b. bp_dynamic_root_event h i aid b} in
      if events = {} then NONE else SOME (MAX_SET events)
End

val bp_latest_dalloca_provenance_at_use = ``
  frame_history vs C stk PG G tn fn inst s hs h /\
  mem_inv raw_mem_ok C vs /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  wf_function fn /\ wf_ssa fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands /\
  lookup_var v s = SOME a /\
  MEM (Ptr (Allocation aid) (SOME k)) (bp_get_ptrs bp v) /\
  MEM root (fn_insts fn) /\ root.inst_opcode = DALLOCA /\
  root.inst_id = aid /\ bp_inst_output root = SOME out /\
  RTC (\u w. ?step. MEM step (fn_insts fn) /\
    is_pointer_preserving_op step.inst_opcode /\ step.inst_opcode <> PHI /\
    MEM (Var u) step.inst_operands /\ bp_inst_output step = SOME w) out v ==>
  ?i pre b size_op size_word.
    bp_latest_dynamic_root_event h aid = SOME i /\ EL i h = (root,pre) /\
    bp_dynamic_root_event h i aid b /\ b < dimword (:256) /\
    root.inst_operands = [size_op] /\ eval_operand size_op pre = SOME size_word /\
    a = n2w (b + k) /\ FLOOKUP G v = SOME (b,ceil32 (w2n size_word))``;

(* Include the allocation's own output and PHIs executed at block entry. *)
Definition bp_definition_since_event_def:
  bp_definition_since_event fn h i v <=>
    (?j. i <= j /\ SUC j < LENGTH h /\
      ~is_terminator (FST (EL j h)).inst_opcode /\
      MEM v (FST (EL j h)).inst_outputs) \/
    (?j bb phi. i <= j /\ SUC j < LENGTH h /\
      is_terminator (FST (EL j h)).inst_opcode /\
      lookup_block (SND (EL (SUC j) h)).vs_current_bb fn.fn_blocks = SOME bb /\
      MEM phi (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
      MEM v phi.inst_outputs)
End

val bp_latest_dalloca_provenance_at_tracked_use = ``
  frame_history vs C stk PG G tn fn inst s hs h /\
  mem_inv raw_mem_ok C vs /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ wf_ssa fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  inst.inst_opcode <> PHI ==>
  !v a aid off. MEM (Var v) inst.inst_operands /\ lookup_var v s = SOME a /\
    bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
    allocation_is_dynamic dfg (Allocation aid) /\
    ~bp_may_include_untracked_root dfg bp [] v ==>
    ?i root pre b size_op size_word.
      bp_latest_dynamic_root_event h aid = SOME i /\
      EL i h = (root,pre) /\ bp_dynamic_root_event h i aid b /\
      b < dimword (:256) /\ root.inst_opcode = DALLOCA /\
      root.inst_operands = [size_op] /\ eval_operand size_op pre = SOME size_word /\
      FLOOKUP G v = SOME (b,venomLayout$ceil32 (w2n size_word)) /\
      (!k. off = SOME k ==> a = n2w (b + k))``;

Theorem frame_history_local_structure_stack:
  !vs C stk PG G tn fn inst s hs h.
  frame_history vs C stk PG G tn fn inst s hs h ==>
  (wf_function fn ==> frame_history_cfg fn h /\
    history_instruction_prefix fn h /\ history_completed_blocks fn h) /\
  LIST_REL (\f h0. f.cf_inst.inst_opcode = INVOKE /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\
    (wf_function f.cf_fn ==> frame_history_cfg f.cf_fn h0 /\
      history_instruction_prefix f.cf_fn h0 /\ history_completed_blocks f.cf_fn h0))
    stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- (drule enters_block_control_labels >> strip_tac >>
      gvs[history_completed_blocks_singleton] >> strip_tac >>
      simp[frame_history_cfg_singleton] >>
      irule history_instruction_prefix_entry >> simp[] >> metis_tac[])
  >- (drule frame_history_current_endpoint >> strip_tac >>
      drule_all step_preserves_control_flow >> strip_tac >>
      simp[] >> strip_tac >> rpt conj_tac
      >- (irule frame_history_cfg_snoc >> simp[] >> metis_tac[])
      >- (irule history_instruction_prefix_snoc >> simp[] >> metis_tac[])
      >> irule history_completed_blocks_same_visits >>
      drule history_visits_snoc >> simp[])
  >- (simp[] >> strip_tac >>
      drule frame_history_current_endpoint >> strip_tac >>
      drule_all active_terminator_cfg_transition >> strip_tac >>
      rpt conj_tac
      >- (irule frame_history_cfg_snoc >> simp[] >> metis_tac[])
      >- (irule history_instruction_prefix_entry >> simp[LAST_APPEND] >> metis_tac[])
      >> irule history_completed_blocks_terminator >> metis_tac[])
  >- (drule_all setup_enters_block_entry >> strip_tac >>
      gvs[history_completed_blocks_singleton] >> strip_tac >>
      simp[frame_history_cfg_singleton] >>
      irule history_instruction_prefix_entry >> simp[] >> metis_tac[])
  >> drule frame_history_suspended_endpoints >> simp[] >> strip_tac >>
  drule return_binding_current_bb >> strip_tac >> gvs[] >> strip_tac >>
  rpt conj_tac
  >- (irule frame_history_cfg_snoc >> simp[is_terminator_def] >> metis_tac[])
  >- (irule history_instruction_prefix_snoc >> simp[] >> metis_tac[])
  >> irule history_completed_blocks_same_visits >>
  drule history_visits_snoc >> simp[is_terminator_def]
QED

Theorem frame_history_local_structure[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn ==>
  frame_history_cfg fn h /\ history_instruction_prefix fn h /\ history_completed_blocks fn h
Proof
  metis_tac[frame_history_local_structure_stack]
QED

Theorem frame_history_local_available_definition[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  def_available_at fn bb (SOME inst) v ==>
  (?di ds. MEM (di,ds) (FRONT h) /\ active_inst fn di ds /\
    MEM v di.inst_outputs) \/
  (?db k. MEM db fn.fn_blocks /\ MEM db.bb_label (history_visits h) /\
    k < phi_prefix_length db.bb_instructions /\ k < LENGTH db.bb_instructions /\
    MEM v (EL k db.bb_instructions).inst_outputs)
Proof
  strip_tac >> drule_all def_available_on_all_paths >> strip_tac >>
  drule_all frame_history_local_structure >> strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  drule frame_history_active >> strip_tac >>
  irule history_available_definition >> simp[] >> qexists_tac `bb` >> simp[] >>
  metis_tac[active_instruction_unique_index]
QED

Theorem bp_latest_dynamic_root_event_spec:
  bp_latest_dynamic_root_event h aid = SOME i ==>
  SUC i < LENGTH h /\ (?b. bp_dynamic_root_event h i aid b) /\
  (!j b. SUC j < LENGTH h /\ bp_dynamic_root_event h j aid b ==> j <= i)
Proof
  simp[bp_latest_dynamic_root_event_def] >>
  qabbrev_tac `events = {j | SUC j < LENGTH h /\ ?b. bp_dynamic_root_event h j aid b}` >>
  `FINITE events` by
    (irule SUBSET_FINITE >> qexists_tac `count (LENGTH h)` >>
     simp[SUBSET_DEF, Abbr `events`] >> decide_tac) >>
  strip_tac >>
  `MAX_SET events IN events` by simp[MAX_SET_IN_SET] >>
  `!j. j IN events ==> j <= MAX_SET events` by simp[MAX_SET_PROPERTY] >>
  fs[Abbr `events`] >> metis_tac[]
QED

Theorem frame_history_observations_reachable_stack[local]:
  !vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
      EVERY (\(j,t). ?stk PG G tn. frame_reachable vs C stk PG G tn fn j t) h /\
      LIST_REL (\f. EVERY (\(j,t).
        ?stk PG G tn. frame_reachable vs C stk PG G tn f.cf_fn j t)) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> gvs[EVERY_APPEND]
  >- metis_tac[frame_reachable_rules]
  >- metis_tac[frame_reachable_rules, frame_history_erasure]
  >- metis_tac[frame_reachable_rules, frame_history_erasure]
  >- metis_tac[frame_reachable_rules, frame_history_erasure]
  >> metis_tac[frame_reachable_rules, frame_history_erasure]
QED

Theorem frame_history_observation_reachable:
  frame_history vs C stk PG G tn fn inst s hs h /\ i < LENGTH h /\
  EL i h = (j,t) ==>
  ?stk PG G tn. frame_reachable vs C stk PG G tn fn j t
Proof
  strip_tac >> drule frame_history_observations_reachable_stack >>
  simp[EVERY_EL] >> strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[]
QED

Theorem bp_dalloca_event_provenance_seed:
  frame_history vs C stk PG G tn fn inst s hs h /\
  o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ bp_dynamic_root_event h i aid b ==>
  ?root pre post out size_op size_word.
    EL i h = (root,pre) /\ root.inst_id = aid /\
    root.inst_opcode = DALLOCA /\ root.inst_outputs = [out] /\
    root.inst_operands = [size_op] /\ eval_operand size_op pre = SOME size_word /\
    step_inst_base root pre = OK post /\
    lookup_var out post = SOME pre.vs_fmp /\
    (!PGo Go. out_prov PGo Go root post =
      SOME (w2n pre.vs_fmp,venomLayout$ceil32 (w2n size_word)))
Proof
  strip_tac >>
  qpat_x_assum `bp_dynamic_root_event _ _ _ _` mp_tac >>
  simp[bp_dynamic_root_event_def] >> strip_tac >>
  rename1 `EL i h = (root,pre)` >>
  drule_all frame_history_observation_reachable >> strip_tac >>
  rename1 `frame_reachable vs C pstk PPG PGP ptn fn root pre` >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_mem_ok C fn root pre` by metis_tac[frame_reachable_mem_inv] >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `active_inst fn root pre` by
    (qpat_x_assum `frame_reachable vs C pstk PPG PGP ptn fn root pre` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM root (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `root.inst_opcode <> BUMP` by (fs[o2_ptr_ok_def] >> metis_tac[]) >>
  `root.inst_opcode = DALLOCA` by fs[MEM] >>
  `step_inst 0 C root pre = OK t` by fs[step_inst_non_invoke] >>
  drule dalloca_step_success >>
  disch_then (qspecl_then [`t`, `pre`, `0`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `eval_operand size_op pre = SOME size_word` >>
  `w2n pre.vs_fmp + venomLayout$ceil32 (w2n size_word) < dimword (:256)` by
    (qpat_x_assum `raw_mem_ok C fn root pre` mp_tac >>
     simp[raw_mem_ok_def, dalloca_no_wrap_def] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `venomLayout$ceil32 (w2n size_word) < dimword (:256)` by decide_tac >>
  rename1 `root.inst_outputs = [written]` >>
  qexistsl_tac [`written`, `size_op`, `size_word`] >>
  gvs[out_prov_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
      word_add_def, arithmeticTheory.LESS_MOD]
QED

Theorem bp_analyze_scanned_transfer_stable[local]:
  ssa_form fn /\ MEM inst (bp_scan_insts fn cfg.cfg_dfs_pre) ==>
  bp_handle_inst (bp_analyze cfg fn) inst = (F,bp_analyze cfg fn)
Proof
  strip_tac >> qabbrev_tac `bp = bp_analyze cfg fn` >>
  `bp_inv (fn_insts fn) bp` by metis_tac[bp_inv_analyze_ssa,markerTheory.Abbrev_def] >>
  `EVERY (λi. MEM i (fn_insts fn)) (bp_scan_insts fn cfg.cfg_dfs_pre)` by
    (simp[EVERY_MEM] >> metis_tac[bp_scan_insts_member]) >>
  `SND (bp_process_block bp (bp_scan_insts fn cfg.cfg_dfs_pre)) = bp` by
    metis_tac[bp_one_pass_scan,bp_analyze_fixpoint,markerTheory.Abbrev_def] >>
  metis_tac[bp_process_block_fixpoint_transfer,bp_inv_def]
QED

Theorem bp_tracked_phi_source:
  dfg_get_def dfg v = SOME phi /\ phi.inst_opcode = PHI /\
  inst_output phi = SOME v /\ MEM phi (bp_scan_insts fn cfg.cfg_dfs_pre) /\
  ssa_form fn /\ bp = bp_analyze cfg fn /\
  bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root dfg bp visited v /\
  MEM src (MAP SND (phi_pairs phi.inst_operands)) ==>
  ?src_off.
    ~bp_may_include_untracked_root dfg bp (v::visited) src /\
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
    (!k. off = SOME k ==> src_off = SOME k)
Proof
  strip_tac >>
  `FST (bp_handle_inst bp phi) = F` by
    (gvs[] >> drule_all bp_analyze_scanned_transfer_stable >> simp[]) >>
  `~bp_may_include_untracked_root dfg bp (v::visited) src` by
    (qpat_x_assum `~bp_may_include_untracked_root dfg bp visited v` mp_tac >>
     simp[Once bp_may_include_untracked_root_def, EXISTS_MEM] >>
     metis_tac[]) >>
  `bp_get_ptrs bp src <> []` by
    (strip_tac >>
     qpat_x_assum `~bp_may_include_untracked_root dfg bp (v::visited) src` mp_tac >>
     asm_rewrite_tac[Once bp_may_include_untracked_root_def] >> simp[]) >>
  `ALL_DISTINCT (MAP ptr_base (bp_get_ptrs bp src))` by
    (`bp_inv (fn_insts fn) bp` by
       metis_tac[bp_inv_analyze_ssa] >>
     fs[bp_inv_def, bp_map_wf_def]) >>
  `!p. MEM p (bp_get_ptrs bp src) ==>
       Ptr (Allocation aid) off = p \/
       Ptr (Allocation aid) off = Ptr (ptr_base p) NONE` by
    (rpt strip_tac >> drule_all bp_handle_inst_phi_stable >> simp[]) >>
  Cases_on `bp_get_ptrs bp src` >> gvs[] >>
  rename1 `bp_get_ptrs (bp_analyze cfg fn) src = headp::tailp` >>
  Cases_on `headp` >> Cases_on `tailp` >>
  gvs[ptr_base_def] >> metis_tac[ptr_base_def]
QED

Theorem bp_scan_reachable_instruction:
  wf_function fn /\ MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions ==>
  MEM inst (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre)
Proof
  strip_tac >> drule_all fn_reachable_in_cfg_dfs_pre >> strip_tac >>
  drule_all wf_lookup_block >> simp[lookup_block_def] >> strip_tac >>
  qpat_x_assum `MEM bb.bb_label _` mp_tac >>
  qspec_tac (`(cfg_analyze fn).cfg_dfs_pre`, `order`) >> Induct >>
  simp[bp_scan_insts_def] >> rpt strip_tac >> gvs[] >>
  Cases_on `FIND (\b. b.bb_label = h) fn.fn_blocks` >> gvs[]
QED

Theorem frame_history_prefix_snoc[local]:
  (!i. i < LENGTH h ==>
    ?ps pp pg pt j t ph.
      frame_history vs C ps pp pg pt fn j t ph (TAKE (SUC i) h)) /\
  (?ps pp pg pt j t ph. frame_history vs C ps pp pg pt fn j t ph (h ++ [x])) /\
  i < LENGTH (h ++ [x]) ==>
    ?ps pp pg pt j t ph.
      frame_history vs C ps pp pg pt fn j t ph (TAKE (SUC i) (h ++ [x]))
Proof
  simp[] >> strip_tac >> rpt strip_tac >>
  Cases_on `i < LENGTH h`
  >- (`TAKE (SUC i) (h ++ [x]) = TAKE (SUC i) h` by
        (irule TAKE_APPEND1 >> decide_tac) >> metis_tac[]) >>
  `SUC i = LENGTH (h ++ [x])` by (simp[] >> decide_tac) >>
  asm_rewrite_tac[TAKE_LENGTH_ID] >> metis_tac[]
QED

Theorem frame_history_prefixes_stack[local]:
  !vs C stk PG G tn fn inst s hs h.
  frame_history vs C stk PG G tn fn inst s hs h ==>
  (!i. i < LENGTH h ==>
    ?ps pp pg pt j t ph.
      frame_history vs C ps pp pg pt fn j t ph (TAKE (SUC i) h)) /\
  LIST_REL (\f h0. !i. i < LENGTH h0 ==>
    ?ps pp pg pt j t ph.
      frame_history vs C ps pp pg pt f.cf_fn j t ph (TAKE (SUC i) h0)) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- (simp[] >> metis_tac[frame_history_rules])
  >- (simp[] >> rpt strip_tac >>
      irule (SIMP_RULE (srw_ss()) [] frame_history_prefix_snoc) >>
      metis_tac[frame_history_rules])
  >- (simp[] >> rpt strip_tac >>
      irule (SIMP_RULE (srw_ss()) [] frame_history_prefix_snoc) >>
      metis_tac[frame_history_rules])
  >- (simp[] >> metis_tac[frame_history_rules])
  >> gvs[] >> rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] frame_history_prefix_snoc) >>
  metis_tac[frame_history_rules]
QED

Theorem frame_history_prefix:
  frame_history vs C stk PG G tn fn inst s hs h /\ i < LENGTH h /\
  EL i h = (j,t) ==>
  ?ps pp pg pt ph. frame_history vs C ps pp pg pt fn j t ph (TAKE (SUC i) h)
Proof
  strip_tac >>
  `LAST (TAKE (SUC i) h) = EL i h` by
    (`LENGTH (TAKE (SUC i) h) = SUC i` by
       (simp[LENGTH_TAKE] >> decide_tac) >>
     `TAKE (SUC i) h <> []` by (strip_tac >> gvs[]) >>
     qpat_assum `TAKE (SUC i) h <> []` (mp_tac o MATCH_MP (SPEC_ALL LAST_EL)) >>
     simp[EL_TAKE]) >>
  drule frame_history_prefixes_stack >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
  drule frame_history_current_endpoint >> simp[] >>
  gvs[] >> metis_tac[]
QED

Definition frame_prov_observe_def:
  frame_prov_observe fn PG (prev,G) (inst,s) =
    (SOME inst,
      case prev of
        NONE => G
      | SOME prev_inst =>
          if is_terminator prev_inst.inst_opcode then entry_prov fn s G
          else if prev_inst.inst_opcode = INVOKE then
            DRESTRICT G (COMPL (set prev_inst.inst_outputs))
          else step_prov PG G prev_inst s)
End

Theorem frame_history_provenance_replay:
  !vs C stk PG G tn fn inst s hs h.
  frame_history vs C stk PG G tn fn inst s hs h ==>
  FOLDL (frame_prov_observe fn PG) (NONE,FEMPTY) h = (SOME inst,G) /\
  LIST_REL (\f h0.
    FOLDL (frame_prov_observe f.cf_fn f.cf_params) (NONE,FEMPTY) h0 =
      (SOME f.cf_inst,f.cf_prov)) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  gvs[FOLDL_APPEND, frame_prov_observe_def]
  >- simp[step_prov_def, out_prov_def, lookup_var_def]
  >- (drule enters_block_control_labels >> strip_tac >> simp[entry_prov_def])
  >> drule frame_history_local_structure_stack >> simp[is_terminator_def]
QED

Theorem frame_history_has_joint_origin_history[local]:
  !vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    ?oms om logs log.
      joint_origin_history vs C stk PG G tn fn inst s oms om logs log /\
      MAP origin_observations logs = hs /\ origin_observations log = h
Proof
  ho_match_mp_tac frame_history_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> gvs[origin_observations_def] >>
  TRY (strip_tac)
  >- (drule_all (cj 1 joint_origin_history_rules) >> strip_tac >>
      goal_assum (drule_at Any) >> simp[origin_observations_def])
  >- (drule_all (cj 2 joint_origin_history_rules) >> strip_tac >>
      goal_assum (drule_at Any) >> simp[origin_observations_def])
  >- (drule_all (cj 3 joint_origin_history_rules) >> strip_tac >>
      goal_assum (drule_at Any) >> simp[origin_observations_def])
  >- (drule_all (cj 4 joint_origin_history_rules) >> strip_tac >>
      goal_assum (drule_at Any) >> simp[origin_observations_def])
  >> `LENGTH oms = LENGTH (f::stk) /\ LENGTH logs = LENGTH (f::stk)` by
       metis_tac[joint_origin_history_endpoints] >>
  Cases_on `oms` >> Cases_on `logs` >> gvs[] >>
  drule_all (cj 5 joint_origin_history_rules) >> strip_tac >>
  goal_assum (drule_at Any) >> simp[origin_observations_def]
QED

Theorem o2_invoke_prov_positions[local]:
  o2_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\ FDOM G SUBSET fn_pv P fn /\
  k < LENGTH ops /\ op_prov G (EL k ops) = SOME site ==>
  k IN P nm
Proof
  strip_tac >>
  `ptr_use_o2_ok P (fn_pv P fn) inst` by
    (qpat_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
     simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `ptr_use_o2_ok _ _ _` mp_tac >>
  simp[ptr_use_o2_ok_def] >> strip_tac >>
  Cases_on `EL k ops` >> gvs[op_prov_def] >>
  fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem o2_frame_reachable_prov_support[local]:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  !P. EVERY (o2_ptr_ok P) C.ctx_functions ==>
  MEM fn C.ctx_functions /\ FDOM G SUBSET fn_pv P fn /\
  (!k site. k < LENGTH PG /\ EL k PG = SOME site ==> k IN P fn.fn_name) /\
  EVERY (\f. MEM f.cf_fn C.ctx_functions /\
    FDOM f.cf_prov SUBSET fn_pv P f.cf_fn /\
    (!k site. k < LENGTH f.cf_params /\ EL k f.cf_params = SOME site ==>
      k IN P f.cf_fn.fn_name)) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> gvs[] >> metis_tac[venomInstTheory.lookup_function_MEM])
  >- (rpt strip_tac >>
      first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
      irule step_prov_support >> simp[] >> metis_tac[active_inst_mem_fn_insts])
  >- (rpt strip_tac >>
      first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
      metis_tac[entry_prov_support])
  >- (rpt strip_tac >>
      first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
      imp_res_tac venomInstTheory.lookup_function_MEM >> gvs[] >>
      `fn'.fn_name = nm` by
        (fs[lookup_function_def] >> drule venomExecProofsTheory.FIND_P >> simp[]) >>
      irule o2_invoke_prov_positions >>
      qexistsl_tac [`G`, `fn`, `inst`, `ops`, `site`] >>
      fs[EVERY_MEM, EL_MAP] >>
      conj_tac
      >- (qpat_x_assum `EL k (MAP (op_prov G) ops) = SOME site` mp_tac >>
          simp[EL_MAP]) >>
      metis_tac[active_inst_mem_fn_insts]) >>
  rpt strip_tac >>
  first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  gvs[FDOM_DRESTRICT, SUBSET_DEF]
QED

Theorem o2_frame_affine_provenance_exclusions:
  frame_reachable vs C stk PG G tn fn inst s /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  inst.inst_operands = [a;b] ==>
  (op_prov G a = NONE \/ op_prov G b = NONE) /\
  (inst.inst_opcode = SUB ==> op_prov G b = NONE)
Proof
  strip_tac >>
  drule o2_frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `affine_pointer_ops fn (ptr_roots P fn)` by fs[o2_ptr_ok_def] >>
  pop_assum mp_tac >>
  simp[affine_pointer_ops_def, GSYM fn_pv_def] >> strip_tac >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    (fs[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `!bb i op1 op2. MEM bb fn.fn_blocks /\ _ ==> _`
    (qspecl_then [`bb`, `inst`, `a`, `b`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `a` >> Cases_on `b` >>
  gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]
QED

Theorem origin_edge_cfg_transfer[local]:
  wf_function fn /\
  origin_edge C (OriginSnapshot fn PG G om inst s) ev
    (OriginSnapshot gn PG' G' om' j t) ==>
  gn = fn /\
  (case ev of
     OriginBlock _ _ => fn_cfg_edge fn s.vs_current_bb t.vs_current_bb
   | _ => t.vs_current_bb = s.vs_current_bb)
Proof
  Cases_on `ev` >> simp[origin_edge_def] >> rpt strip_tac >> gvs[]
  >- (drule_all step_preserves_control_flow >> simp[])
  >- (drule_all active_terminator_cfg_transition >> simp[]) >>
  drule return_binding_current_bb >> simp[]
QED

Definition origin_snapshot_label_def:
  origin_snapshot_label (OriginSnapshot fn PG G om inst s) = s.vs_current_bb
End

Definition origin_cfg_route_def:
  origin_cfg_route a [] = [origin_snapshot_label a] /\
  origin_cfg_route a [e] = [] /\
  origin_cfg_route a (e::obs::rest) =
    case obs of
      OriginObserve b =>
        (case e of
           OriginBlock _ _ => origin_snapshot_label a :: origin_cfg_route b rest
         | _ => origin_cfg_route b rest)
    | _ => []
End

Theorem origin_chain_cfg_path[local]:
  !C src rest. origin_chain C src rest ==>
    !fn PG G om j s. src = OriginSnapshot fn PG G om j s /\ wf_function fn ==>
    origin_cfg_route src rest <> [] /\
    HD (origin_cfg_route src rest) = s.vs_current_bb /\
    is_fn_path fn (origin_cfg_route src rest) /\
    ?gn pg g other_om k t.
      LAST (OriginObserve src::rest) = OriginObserve (OriginSnapshot gn pg g other_om k t) /\
      gn = fn /\ LAST (origin_cfg_route src rest) = t.vs_current_bb
Proof
  ho_match_mp_tac origin_chain_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rpt strip_tac >>
      gvs[origin_cfg_route_def, origin_snapshot_label_def, is_fn_path_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `origin_edge C _ ev dst` >> Cases_on `dst` >> gvs[] >>
  drule_all origin_edge_cfg_transfer >> strip_tac >>
  gvs[] >>
  Cases_on `ev` >> simp[origin_cfg_route_def, origin_snapshot_label_def] >>
  gvs[origin_snapshot_label_def] >>
  rename1 `origin_cfg_route next rest <> []` >>
  Cases_on `origin_cfg_route next rest` >>
  gvs[is_fn_path_def] >> metis_tac[]
QED

Theorem origin_chain_route_entry[local]:
  !C src rest. origin_chain C src rest ==>
    !fn PG G om inst s lbl.
      src = OriginSnapshot fn PG G om inst s /\ wf_function fn /\
      MEM lbl (origin_cfg_route src rest) /\ lbl <> s.vs_current_bb ==>
      ?pre fuel post pg g mid_om j t suffix.
        rest = pre ++ OriginBlock fuel post ::
          OriginObserve (OriginSnapshot fn pg g mid_om j t)::suffix /\
        enters_block fn post t /\ t.vs_current_bb = lbl
Proof
  ho_match_mp_tac origin_chain_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rpt strip_tac >> gvs[origin_cfg_route_def, origin_snapshot_label_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `origin_edge C _ ev dst` >> Cases_on `dst` >> gvs[] >>
  drule_all origin_edge_cfg_transfer >> strip_tac >> gvs[] >>
  Cases_on `ev` >> gvs[origin_cfg_route_def, origin_snapshot_label_def]
  >~ [`origin_edge C _ (OriginBlock _ _) _`]
  >- (drule origin_edge_block >> strip_tac >>
      rename1 `origin_edge C _ (OriginBlock fuel post)
        (OriginSnapshot fn pg g mid_om j t)` >>
      Cases_on `lbl = t.vs_current_bb`
      >- (qexistsl_tac [`[]`, `fuel`, `post`, `pg`, `g`, `mid_om`,
            `j`, `t`, `rest`] >> simp[]) >>
      first_x_assum (qspec_then `lbl` mp_tac) >> simp[] >> strip_tac >>
      qexists_tac `OriginBlock fuel post ::
        OriginObserve (OriginSnapshot fn pg g mid_om j t)::pre` >>
      simp[] >> metis_tac[]) >>
  gvs[origin_edge_def] >>
  first_x_assum (qspec_then `lbl` mp_tac) >> simp[] >> strip_tac >>
  qmatch_goalsub_rename_tac `e::OriginObserve next::rest` >>
  qexists_tac `e::OriginObserve next::pre` >>
  simp[] >> metis_tac[]
QED

Theorem origin_chain_crosses_dominator_entry[local]:
  origin_chain C (OriginSnapshot fn PG G om inst s) rest /\ wf_function fn /\
  LAST (OriginObserve (OriginSnapshot fn PG G om inst s)::rest) =
    OriginObserve (OriginSnapshot fn PG' G' om' j t) /\
  fn_dominates fn s.vs_current_bb lbl /\ fn_dominates fn lbl t.vs_current_bb /\
  s.vs_current_bb <> lbl ==>
  ?pre fuel post pg g mid_om k u suffix.
    rest = pre ++ OriginBlock fuel post ::
      OriginObserve (OriginSnapshot fn pg g mid_om k u)::suffix /\
    enters_block fn post u /\ u.vs_current_bb = lbl
Proof
  strip_tac >> drule origin_chain_cfg_path >> simp[] >> strip_tac >>
  Cases_on `origin_cfg_route (OriginSnapshot fn PG G om inst s) rest` >> gvs[] >>
  drule_all le_dominating_separator >> disch_then assume_tac >>
  drule origin_chain_route_entry >> simp[] >>
  disch_then (qspec_then `lbl` mp_tac) >> gvs[] >> metis_tac[]
QED

Theorem bp_dynamic_root_event_append:
  i < LENGTH h ==>
  (bp_dynamic_root_event (h ++ suffix) i aid b <=>
   bp_dynamic_root_event h i aid b)
Proof
  strip_tac >>
  `i < LENGTH h + LENGTH suffix` by decide_tac >>
  simp[bp_dynamic_root_event_def, rich_listTheory.EL_APPEND1]
QED

Theorem bp_latest_dynamic_root_event_append:
  (!j b. LENGTH h <= SUC j /\ SUC j < LENGTH (h ++ suffix) ==>
    ~bp_dynamic_root_event (h ++ suffix) j aid b) ==>
  bp_latest_dynamic_root_event (h ++ suffix) aid =
  bp_latest_dynamic_root_event h aid
Proof
  strip_tac >>
  `{j | SUC j < LENGTH (h ++ suffix) /\
          ?b. bp_dynamic_root_event (h ++ suffix) j aid b} =
    {j | SUC j < LENGTH h /\ ?b. bp_dynamic_root_event h j aid b}` by
    (simp[EXTENSION] >> gen_tac >>
     Cases_on `SUC x < LENGTH h`
     >- (`x < LENGTH h /\ SUC x < LENGTH h + LENGTH suffix` by decide_tac >>
         simp[bp_dynamic_root_event_append]) >>
     `LENGTH h <= SUC x` by decide_tac >>
     simp[] >> metis_tac[LENGTH_APPEND]) >>
  simp[bp_latest_dynamic_root_event_def]
QED

Theorem bp_dynamic_root_event_canonical_base:
  bp_dynamic_root_event h i aid b /\
  bp_dynamic_root_event h i aid b' /\
  b < dimword (:256) /\ b' < dimword (:256) ==> b = b'
Proof
  simp[bp_dynamic_root_event_def] >> rpt strip_tac >> gvs[n2w_11, arithmeticTheory.LESS_MOD]
QED

Theorem origin_chain_completes_index[local]:
  !C src rest. origin_chain C src rest ==>
  !fn PG G om inst s j bb PG' G' om' target t.
    src = OriginSnapshot fn PG G om inst s /\ wf_function fn /\
    LAST (OriginObserve src::rest) =
      OriginObserve (OriginSnapshot fn PG' G' om' target t) /\
    MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    s.vs_inst_idx <= j /\ j < LENGTH bb.bb_instructions /\
    (t.vs_current_bb <> bb.bb_label \/ j < t.vs_inst_idx) ==>
    ?pre pg g mid_om u e next suffix.
      OriginObserve src::rest = pre ++
        [OriginObserve (OriginSnapshot fn pg g mid_om (EL j bb.bb_instructions) u);
         e; OriginObserve next] ++ suffix /\
      origin_edge C (OriginSnapshot fn pg g mid_om (EL j bb.bb_instructions) u)
        e next /\ u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j
Proof
  ho_match_mp_tac origin_chain_ind >> conj_tac
  >- (rpt strip_tac >> gvs[] >> decide_tac) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN assume_tac) >>
  rename1 `origin_edge C _ e dst` >> Cases_on `dst` >> gvs[] >>
  drule_all origin_edge_cfg_transfer >> strip_tac >> gvs[] >>
  rename1 `origin_edge C (OriginSnapshot fn PG G om inst s) e
      (OriginSnapshot fn pg g mid_om next u)` >>
  `active_inst fn inst s` by (Cases_on `e` >> gvs[origin_edge_def]) >>
  `inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  Cases_on `s.vs_inst_idx = j`
  >- (qexistsl_tac [`[]`, `PG`, `G`, `om`, `s`, `e`,
       `OriginSnapshot fn pg g mid_om next u`, `rest`] >> gvs[]) >>
  `s.vs_inst_idx < j` by decide_tac >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = SUC s.vs_inst_idx` by
    (Cases_on `e` >> gvs[origin_edge_def] >>
     `s.vs_inst_idx < LENGTH bb.bb_instructions - 1` by decide_tac >>
     metis_tac[wf_non_terminator_prefix]) >>
  first_x_assum (qspecl_then [`j`, `bb`] mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `OriginObserve (OriginSnapshot fn PG G om inst s)::e::pre` >>
  simp[] >> metis_tac[]
QED

Theorem origin_chain_completes_dominated_index[local]:
  origin_chain C (OriginSnapshot fn PG G om inst s) rest /\ wf_function fn /\
  LAST (OriginObserve (OriginSnapshot fn PG G om inst s)::rest) =
    OriginObserve (OriginSnapshot fn PG' G' om' target t) /\
  MEM bb fn.fn_blocks /\ phi_prefix_length bb.bb_instructions <= j /\
  j < LENGTH bb.bb_instructions /\
  (t.vs_current_bb = bb.bb_label ==> j < t.vs_inst_idx) /\
  (if s.vs_current_bb = bb.bb_label then s.vs_inst_idx <= j
   else fn_dominates fn s.vs_current_bb bb.bb_label /\
        fn_dominates fn bb.bb_label t.vs_current_bb) ==>
  ?pre pg g mid_om u e next suffix.
    OriginObserve (OriginSnapshot fn PG G om inst s)::rest = pre ++
      [OriginObserve (OriginSnapshot fn pg g mid_om (EL j bb.bb_instructions) u);
       e; OriginObserve next] ++ suffix /\
    origin_edge C (OriginSnapshot fn pg g mid_om (EL j bb.bb_instructions) u)
      e next /\ u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j
Proof
  strip_tac >> Cases_on `s.vs_current_bb = bb.bb_label` >> fs[]
  >- (drule origin_chain_completes_index >> simp[] >>
      disch_then irule >> simp[] >> metis_tac[]) >>
  drule_all origin_chain_crosses_dominator_entry >> strip_tac >>
  rename1 `rest = pre ++ OriginBlock fuel post ::
    OriginObserve (OriginSnapshot fn pg g mid_om k u)::suffix` >>
  drule origin_chain_suffix >>
  disch_then (qspecl_then
    [`OriginObserve (OriginSnapshot fn PG G om inst s)::pre ++ [OriginBlock fuel post]`,
     `OriginSnapshot fn pg g mid_om k u`, `suffix`] mp_tac) >>
  simp[] >> strip_tac >>
  drule enters_block_entry_index >> strip_tac >>
  `u.vs_inst_idx = phi_prefix_length bb.bb_instructions` by
    metis_tac[same_label_same_block] >>
  `OriginObserve (OriginSnapshot fn PG G om inst s)::rest =
    (OriginObserve (OriginSnapshot fn PG G om inst s)::pre ++ [OriginBlock fuel post]) ++
    OriginObserve (OriginSnapshot fn pg g mid_om k u)::suffix` by simp[] >>
  `LAST (OriginObserve (OriginSnapshot fn pg g mid_om k u)::suffix) =
    OriginObserve (OriginSnapshot fn PG' G' om' target t)` by
    metis_tac[LAST_APPEND, NOT_CONS_NIL] >>
  qpat_assum `origin_chain C (OriginSnapshot fn pg g mid_om k u) suffix`
    (mp_tac o MATCH_MP origin_chain_completes_index) >>
  disch_then (qspecl_then [`fn`, `pg`, `g`, `mid_om`, `k`, `u`, `j`,
    `bb`, `PG'`, `G'`, `om'`, `target`, `t`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `OriginObserve (OriginSnapshot fn pg g mid_om k u)::suffix =
    mid ++ [OriginObserve (OriginSnapshot fn pg2 g2 om2 (EL j bb.bb_instructions) u2);
      e2; OriginObserve next2] ++ tail2` >>
  qexistsl_tac [`OriginObserve (OriginSnapshot fn PG G om inst s)::pre ++
    OriginBlock fuel post::mid`, `pg2`, `g2`, `om2`, `u2`, `e2`, `next2`, `tail2`] >>
  fs[]
QED

Theorem o2_bp_analyze_supported[local]:
  o2_ptr_ok P fn /\ ssa_form fn ==>
  bp_supported (fn_pv P fn) (bp_analyze cfg fn)
Proof
  strip_tac >> irule bp_analyze_invariant >> simp[] >> conj_tac
  >- simp[bp_supported_def, bp_get_ptrs_def] >>
  rpt strip_tac >>
  simp[bp_one_pass_def] >> irule bp_supported_pass_aux >> simp[] >>
  rpt strip_tac >> irule bp_supported_inst >>
  `i.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
  simp[fn_pv_def] >> reverse conj_tac
  >- (qexists_tac `fn` >> simp[] >>
      metis_tac[ptr_roots_finite, pointer_derived_vars_closed]) >>
  rpt strip_tac >>
  irule (REWRITE_RULE [SUBSET_DEF] pointer_derived_vars_roots) >>
  simp[ptr_roots_finite, ptr_roots_def, alloca_roots_def] >>
  gvs[] >> metis_tac[]
QED

Theorem o2_bp_affine_operand_exclusions[local]:
  o2_ptr_ok P fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  inst.inst_operands = [Var x;Var y] /\ bp = bp_analyze cfg fn ==>
  (bp_get_ptrs bp x = [] \/ bp_get_ptrs bp y = []) /\
  (inst.inst_opcode = SUB ==> bp_get_ptrs bp y = [])
Proof
  strip_tac >>
  `bp_supported (fn_pv P fn) bp` by metis_tac[o2_bp_analyze_supported] >>
  `affine_pointer_ops fn (ptr_roots P fn)` by fs[o2_ptr_ok_def] >>
  pop_assum mp_tac >>
  simp[affine_pointer_ops_def, GSYM fn_pv_def] >> strip_tac >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    (fs[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `!bb i op1 op2. MEM bb fn.fn_blocks /\ _ ==> _`
    (qspecl_then [`bb`, `inst`, `Var x`, `Var y`] mp_tac) >>
  simp[] >> metis_tac[bp_supported_outside]
QED

Theorem bp_tracked_affine_write:
  o2_ptr_ok P fn /\ ssa_form fn /\
  MEM inst (bp_scan_insts fn cfg.cfg_dfs_pre) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  bp_inst_output inst = SOME v /\ bp = bp_analyze cfg fn /\
  bp_get_ptrs bp v <> [] ==>
  bp_write inst bp (bp_get_ptrs bp v)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM inst (fn_insts fn)` by metis_tac[bp_scan_insts_member] >>
  `inst.inst_opcode <> PHI` by (qpat_assum `inst.inst_opcode = ADD \/ _` strip_assume_tac >> simp[]) >>
  `bp_inv (fn_insts fn) bp` by
    metis_tac[bp_inv_analyze_ssa] >>
  `?r. bp_map_le r bp /\ bp_write inst r (bp_get_ptrs bp v)` by
    (qpat_x_assum `bp_inv _ _` mp_tac >> simp[bp_inv_def, bp_history_def] >>
     disch_then (mp_tac o CONJUNCT2) >>
     disch_then (qspecl_then [`inst`, `v`] mp_tac) >> gvs[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `?ps. bp_write inst bp ps` by
    (qpat_x_assum `bp_write inst r _` mp_tac >>
     simp[Once bp_write_cases] >> strip_tac >> gvs[] >>
     simp[Once bp_write_cases] >>
     metis_tac[bp_map_le_nonempty, o2_bp_affine_operand_exclusions]) >>
  pop_assum strip_assume_tac >>
  `SND (bp_handle_inst bp inst) = bp` by
    metis_tac[bp_analyze_scanned_transfer_stable, pairTheory.SND] >>
  `bp_get_ptrs bp v = ps` by metis_tac[bp_write_analyze_lookup_ssa] >>
  gvs[]
QED

Theorem bp_affine_word_add[local]:
  n2w b + w = (n2w (b + w2n w) : 256 word)
Proof
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM word_add_n2w))) >>
  REWRITE_TAC[n2w_w2n]
QED

Theorem bp_affine_word_sub[local]:
  w2n w <= b ==> n2w b - w = (n2w (b - w2n w) : 256 word)
Proof
  strip_tac >>
  drule (INST_TYPE [alpha |-> ``:256``] n2w_sub) >>
  REWRITE_TAC[n2w_w2n] >> metis_tac[]
QED

Theorem bp_affine_write_preserves_region:
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  bp_write inst bp [Ptr (Allocation aid) off] /\ inst.inst_outputs = [v] /\
  inst.inst_operands = [lhs;rhs] /\ step_inst_base inst s = OK t /\
  (op_prov G lhs = NONE \/ op_prov G rhs = NONE) /\
  (!src src_off. MEM (Var src) inst.inst_operands /\
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] ==>
    FLOOKUP G src = SOME (b,sz) /\
    (!k. src_off = SOME k ==> lookup_var src s = SOME (n2w (b + k)))) ==>
  FLOOKUP (step_prov PG G inst t) v = SOME (b,sz) /\
  (!k. off = SOME k ==> lookup_var v t = SOME (n2w (b + k)))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> rpt strip_tac >> gvs[] >>
  rename1 `bp_get_ptrs bp src = [p]` >> Cases_on `p` >>
  rename1 `bp_get_ptrs bp src = [Ptr alloc src_off]` >>
  Cases_on `src_off` >> gvs[offset_by_dimword, sub_offset_by_def, AllCaseEqs()] >>
  gvs[op_prov_def, step_prov_def, out_prov_def, set_prov_def,
      first_prov_def, FLOOKUP_UPDATE] >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_pure2_def, eval_operand_def,
       lookup_var_def, update_var_def, FLOOKUP_UPDATE, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  simp_tac std_ss [FLOOKUP_UPDATE, optionTheory.SOME_11] >>
  gvs[bp_affine_word_add, Once WORD_ADD_COMM, Excl "n2w_11"] >>
  qmatch_goalsub_rename_tac `(n2w (b + x) - n):256 word` >>
  `w2n n <= b + x` by decide_tac >>
  simp[bp_affine_word_sub]
QED

Theorem bp_tracked_affine_source:
  dfg_get_def dfg v = SOME inst /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
  bp_write inst bp (bp_get_ptrs bp v) /\
  ~bp_may_include_untracked_root dfg bp visited v ==>
  ?src src_off. MEM (Var src) inst.inst_operands /\
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
    ~bp_may_include_untracked_root dfg bp (v::visited) src /\
    (!other other_off.
      MEM (Var other) inst.inst_operands /\
      bp_get_ptrs bp other = [Ptr (Allocation aid) other_off] ==> other = src)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
  simp[Once bp_may_include_untracked_root_def, EXISTS_MEM] >>
  strip_tac >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> rpt strip_tac >> gvs[] >>
  rename1 `bp_get_ptrs bp src = [p]` >> Cases_on `p` >>
  rename1 `bp_get_ptrs bp src = [Ptr alloc src_off]` >>
  Cases_on `src_off` >> gvs[offset_by_dimword, sub_offset_by_def, AllCaseEqs()] >>
  fs[inst_uses_def, operand_vars_def, operand_var_def] >> metis_tac[NOT_CONS_NIL]
QED

Theorem origin_chain_cfg_index_monotone[local]:
  !C src rest. origin_chain C src rest ==>
  !fn PG G om inst s PG' G' om' target t.
    src = OriginSnapshot fn PG G om inst s /\
    LAST (OriginObserve src::rest) = OriginObserve (OriginSnapshot fn PG' G' om' target t) /\
    wf_function fn /\ LENGTH (origin_cfg_route src rest) = 1 ==>
    s.vs_inst_idx <= t.vs_inst_idx
Proof
  ho_match_mp_tac origin_chain_strongind >> conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `origin_edge C _ e dst` >> Cases_on `dst` >> gvs[] >>
  drule_all origin_edge_cfg_transfer >> strip_tac >> gvs[] >>
  Cases_on `e` >> gvs[origin_edge_def, origin_cfg_route_def]
  >- (drule origin_chain_cfg_path >> simp[] >> strip_tac >>
      gvs[LENGTH_NIL]) >>
  first_x_assum drule_all >> simp[] >> decide_tac
QED

Theorem frame_history_cfg_suffix:
  frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
  MEM (prior,pre) h ==>
  ?path. is_fn_path fn (pre.vs_current_bb::path) /\
    LAST (pre.vs_current_bb::path) = s.vs_current_bb /\
    (path = [] ==> pre.vs_inst_idx <= s.vs_inst_idx)
Proof
  strip_tac >> drule frame_history_has_joint_origin_history >> strip_tac >>
  drule (iffLR MEM_SPLIT) >> strip_tac >> gvs[] >>
  drule origin_observations_split >> strip_tac >>
  `origin_log C log` by metis_tac[joint_origin_history_current_log] >>
  `LAST log = OriginObserve (OriginSnapshot fn PG G om inst s)` by
    metis_tac[joint_origin_history_endpoints] >>
  rename1 `log = before ++ OriginObserve (OriginSnapshot gn pg g old_om prior pre)::rest` >>
  `MEM (OriginObserve (OriginSnapshot gn pg g old_om prior pre)) log` by
    simp[MEM_APPEND] >>
  `gn = fn` by metis_tac[frameOriginHistoryEntriesTheory.origin_log_function] >>
  gvs[] >>
  `origin_chain C (OriginSnapshot fn pg g old_om prior pre) rest` by
    (irule origin_log_suffix >>
     qexistsl_tac [`before ++ OriginObserve (OriginSnapshot fn pg g old_om prior pre)::rest`,
                   `before`] >> simp[] >> metis_tac[joint_origin_history_current_log]) >>
  `LAST (OriginObserve (OriginSnapshot fn pg g old_om prior pre)::rest) =
    OriginObserve (OriginSnapshot fn PG G om inst s)` by
    (qpat_x_assum `LAST _ = OriginObserve (OriginSnapshot fn PG G om inst s)` mp_tac >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  drule origin_chain_cfg_path >> simp[] >> strip_tac >>
  Cases_on `origin_cfg_route (OriginSnapshot fn pg g old_om prior pre) rest` >>
  gvs[] >> goal_assum (drule_at Any) >> simp[] >>
  strip_tac >> gvs[] >>
  drule origin_chain_cfg_index_monotone >> simp[] >> metis_tac[]
QED

Theorem bp_tracked_unfold[local]:
  ~bp_may_include_untracked_root dfg bp visited v ==>
  ~MEM v visited /\ bp_get_ptrs bp v <> [] /\
  ?def. dfg_get_def dfg v = SOME def /\
    (def.inst_opcode = PHI \/ def.inst_opcode = ASSIGN \/
     def.inst_opcode = ALLOCA \/ def.inst_opcode = DALLOCA \/
     def.inst_opcode = BUMP \/ def.inst_opcode = ADD \/ def.inst_opcode = SUB)
Proof
  simp[Once bp_may_include_untracked_root_def] >>
  Cases_on `dfg_get_def dfg v` >> simp[] >>
  Cases_on `x.inst_opcode` >> simp[]
QED

Theorem bp_tracked_walk_decreases[local]:
  ~MEM v visited /\ dfg_get_def dfg v = SOME def ==>
  CARD (FDOM dfg.dfg_defs DIFF set (v::visited)) <
  CARD (FDOM dfg.dfg_defs DIFF set visited)
Proof
  rw[dfg_get_def_def, Excl "CARD_DIFF"] >>
  irule CARD_PSUBSET >> simp[FINITE_DIFF] >>
  simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
  qexists_tac `v` >> fs[FLOOKUP_DEF]
QED

Theorem bp_ssa_def_available[local]:
  wf_function fn /\ ssa_form fn /\
  MEM src_bb fn.fn_blocks /\ i < LENGTH src_bb.bb_instructions /\
  dfg_get_def (dfg_build_function fn) v = SOME (EL i src_bb.bb_instructions) /\
  MEM use_bb fn.fn_blocks /\ def_available_at fn use_bb point v ==>
  fn_dominates fn src_bb.bb_label use_bb.bb_label /\
  (src_bb = use_bb ==>
    case point of NONE => T
    | SOME use => ?j. i < j /\ j < LENGTH use_bb.bb_instructions /\
                      EL j use_bb.bb_instructions = use)
Proof
  rpt strip_tac >>
  qpat_x_assum `def_available_at _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
  imp_res_tac dfg_build_function_correct >>
  `EL i src_bb.bb_instructions = def_inst` by
    metis_tac[EL_MEM, ssa_form_output_unique] >>
  `src_bb = def_bb` by metis_tac[EL_MEM, wf_function_instruction_block] >>
  gvs[] >> Cases_on `point` >> gvs[] >>
  `i = i'` by (irule current_block_index_unique >> metis_tac[LESS_TRANS]) >>
  metis_tac[]
QED

Theorem bp_dominator_of_phi_predecessors[local]:
  first_block_no_phi fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM phi bb.bb_instructions /\ phi.inst_opcode = PHI /\
  fn_reachable fn bb.bb_label /\
  (!lbl. fn_cfg_edge fn lbl bb.bb_label ==> fn_dominates fn root_lbl lbl) ==>
  fn_dominates fn root_lbl bb.bb_label /\ root_lbl <> bb.bb_label
Proof
  strip_tac >>
  `!entry. fn_entry_label fn = SOME entry ==> entry <> bb.bb_label` by
    (simp[fn_entry_label_def, entry_block_def] >>
     Cases_on `fn.fn_blocks` >> gvs[] >> rpt strip_tac >>
     rename1 `fn.fn_blocks = hd::tl` >>
     gvs[first_block_no_phi_def, EVERY_MEM] >> metis_tac[same_label_same_block, MEM]) >>
  conj_tac
  >- (simp[fn_dominates_def] >> rpt strip_tac >>
      `?pre. path = SNOC bb.bb_label pre` by
        (qspec_then `path` mp_tac SNOC_CASES >> metis_tac[LAST_SNOC]) >>
      pop_assum strip_assume_tac >>
      `pre <> []` by (Cases_on `pre` >> gvs[]) >>
      `fn_dominates fn root_lbl (LAST pre)` by
        metis_tac[is_fn_path_last_edge] >>
      `fn_entry_label fn = SOME (HD pre)` by (Cases_on `pre` >> fs[SNOC]) >>
      `MEM root_lbl pre` by
        metis_tac[fn_dominates_def, is_fn_path_init] >>
      gvs[SNOC_APPEND, MEM_APPEND]) >>
  fs[fn_reachable_def] >> drule rtc_to_fn_path >> strip_tac >>
  `MEM bb.bb_label path` by metis_tac[rich_listTheory.MEM_LAST_NOT_NIL] >>
  `HD path <> bb.bb_label` by metis_tac[] >>
  drule_all is_fn_path_first_entry >> strip_tac >>
  `fn_dominates fn root_lbl (LAST pre)` by metis_tac[] >>
  fs[fn_dominates_def] >> metis_tac[]
QED

Theorem bp_tracked_definition_sources[local]:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ ssa_form fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  fn_reachable fn bb.bb_label /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  dfg_get_def dfg v = SOME inst /\
  bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root dfg bp visited v ==>
  (inst.inst_opcode = PHI /\
   !lbl src. MEM (lbl,src) (phi_pairs inst.inst_operands) ==>
      ?off'. bp_get_ptrs bp src = [Ptr (Allocation aid) off'] /\
             ~bp_may_include_untracked_root dfg bp (v::visited) src) \/
  (MEM inst.inst_opcode [ALLOCA;DALLOCA] /\ inst.inst_id = aid) \/
  (inst.inst_opcode <> PHI /\ ?src off'. MEM (Var src) inst.inst_operands /\
      bp_get_ptrs bp src = [Ptr (Allocation aid) off'] /\
      ~bp_may_include_untracked_root dfg bp (v::visited) src)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM v inst.inst_outputs /\ MEM inst (fn_insts fn)` by
    metis_tac[dfg_build_function_correct] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def] >>
  `inst.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
  drule bp_tracked_unfold >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `def` (CONJUNCTS_THEN assume_tac)))) >>
  `def = inst` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `LENGTH inst.inst_outputs = 1` by
    (qpat_assum `inst_wf inst` mp_tac >>
     qpat_assum `inst.inst_opcode = PHI \/ _` mp_tac >>
     strip_tac >> fs[inst_wf_def]) >>
  `inst_output inst = SOME v` by
    (Cases_on `inst.inst_outputs` >> gvs[inst_output_def] >>
     Cases_on `t` >> gvs[]) >>
  `bp_inst_output inst = SOME v` by simp[] >>
  `MEM inst (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre)` by
    metis_tac[bp_scan_reachable_instruction] >>
  Cases_on `inst.inst_opcode = PHI`
  >- (simp[] >> rpt strip_tac >>
      `MEM src (MAP SND (phi_pairs inst.inst_operands))` by
        (simp[MEM_MAP] >> metis_tac[SND]) >>
      drule_all bp_tracked_phi_source >> metis_tac[]) >>
  simp[] >>
  `SND (bp_handle_inst bp inst) = bp` by
    metis_tac[bp_analyze_scanned_transfer_stable, SND] >>
  Cases_on `MEM inst.inst_opcode [ALLOCA;DALLOCA]`
  >- (qpat_x_assum `inst.inst_opcode = PHI \/ _` kall_tac >>
      qpat_x_assum `MEM inst.inst_opcode [ALLOCA;DALLOCA]` mp_tac >>
      simp[] >> strip_tac >>
      `bp_write inst bp [ptr_from_alloca inst]` by simp[bp_write_rules] >>
      `bp_get_ptrs bp v = [ptr_from_alloca inst]` by
        metis_tac[bp_write_analyze_lookup_ssa] >>
      fs[ptr_from_alloca_def]) >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
      simp[Once bp_may_include_untracked_root_def] >>
      Cases_on `inst.inst_operands` >> simp[] >>
      rename1 `inst.inst_operands = arg::args` >>
      Cases_on `arg` >> simp[] >> Cases_on `args` >> simp[] >>
      strip_tac >>
      rename1 `inst.inst_operands = [Var src]` >>
      `bp_write inst bp (bp_get_ptrs bp src)` by simp[bp_write_rules] >>
      `bp_get_ptrs bp src = [Ptr (Allocation aid) off]` by
        metis_tac[bp_write_analyze_lookup_ssa] >>
      gvs[]) >>
  `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB` by (fs[] >> metis_tac[]) >>
  `bp_write inst bp (bp_get_ptrs bp v)` by
    metis_tac[bp_tracked_affine_write, NOT_CONS_NIL] >>
  disj2_tac >> metis_tac[bp_tracked_affine_source]
QED

Theorem bp_def_to_ordinary_use[local]:
  wf_function fn /\ ssa_form fn /\
  MEM src_bb fn.fn_blocks /\ i < LENGTH src_bb.bb_instructions /\
  dfg_get_def (dfg_build_function fn) src = SOME (EL i src_bb.bb_instructions) /\
  MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
  def_available_at fn bb (SOME (EL j bb.bb_instructions)) src /\
  fn_dominates fn root_bb.bb_label src_bb.bb_label /\
  MEM root_bb fn.fn_blocks /\ (root_bb = src_bb ==> r <= i) ==>
  fn_dominates fn root_bb.bb_label bb.bb_label /\
  (root_bb = bb ==> r < j)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all bp_ssa_def_available >> simp[] >> strip_tac >>
  conj_tac >- metis_tac[le_fn_dominates_trans] >>
  strip_tac >>
  `src_bb = bb` by metis_tac[le_fn_dominates_antisym, same_label_same_block] >>
  gvs[] >>
  `j' = j` by metis_tac[current_block_index_unique] >>
  decide_tac
QED

Theorem bp_tracked_root_dominates_definition[local]:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  wf_ssa fn /\ o2_ptr_ok P fn /\
  MEM root_bb fn.fn_blocks /\ r < LENGTH root_bb.bb_instructions /\
  (EL r root_bb.bb_instructions).inst_id = aid ==>
  !visited v off bb j.
    MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    fn_reachable fn bb.bb_label /\
    dfg_get_def (dfg_build_function fn) v = SOME (EL j bb.bb_instructions) /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) visited v ==>
    fn_dominates fn root_bb.bb_label bb.bb_label /\
    (root_bb = bb ==> r <= j) /\
    ((EL j bb.bb_instructions).inst_opcode = PHI ==> root_bb <> bb)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  `ssa_form fn /\ def_dominates_uses fn` by fs[wf_ssa_def] >>
  `!n visited.
    CARD (FDOM dfg.dfg_defs DIFF set visited) = n ==>
    !v off bb j.
      MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
      fn_reachable fn bb.bb_label /\
      dfg_get_def dfg v = SOME (EL j bb.bb_instructions) /\
      bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
      ~bp_may_include_untracked_root dfg bp visited v ==>
      fn_dominates fn root_bb.bb_label bb.bb_label /\
      (root_bb = bb ==> r <= j) /\
      ((EL j bb.bb_instructions).inst_opcode = PHI ==> root_bb <> bb)`
  suffices_by
    (disch_then (fn th => rpt gen_tac >> disch_tac >>
       mp_tac (Q.SPECL [`CARD (FDOM dfg.dfg_defs DIFF set visited)`, `visited`] th)) >>
     simp[] >> disch_then (qspecl_then [`v`, `off`, `bb`, `j`] mp_tac) >>
     simp[Abbr `dfg`, Abbr `bp`]) >>
  completeInduct_on `n` >> rpt gen_tac >>
  disch_tac >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `inst = EL j bb.bb_instructions` >>
  `MEM inst bb.bb_instructions` by simp[Abbr `inst`, EL_MEM] >>
  `~MEM v visited` by metis_tac[bp_tracked_unfold] >>
  `CARD (FDOM dfg.dfg_defs DIFF set (v::visited)) < n` by
    metis_tac[bp_tracked_walk_decreases] >>
  `!src src_off targ point.
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
    ~bp_may_include_untracked_root dfg bp (v::visited) src /\
    MEM targ fn.fn_blocks /\ def_available_at fn targ point src ==>
    ?sb i. MEM sb fn.fn_blocks /\ i < LENGTH sb.bb_instructions /\
      dfg_get_def dfg src = SOME (EL i sb.bb_instructions) /\
      fn_dominates fn root_bb.bb_label sb.bb_label /\
      (root_bb = sb ==> r <= i) /\
      fn_dominates fn sb.bb_label targ.bb_label` by
    (rpt strip_tac >>
     qpat_x_assum `def_available_at _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
     `MEM def_inst (fn_insts fn)` by
       metis_tac[fn_insts_def, fn_insts_blocks_MEM] >>
     `dfg_get_def dfg src = SOME def_inst` by
       metis_tac[dfg_build_function_defs_complete, dfg_build_function_correct,
                 allocaRemapSSATheory.ssa_unique_output] >>
     qpat_x_assum `MEM def_inst def_bb.bb_instructions`
       (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `fn_reachable fn def_bb.bb_label` by
       metis_tac[fn_dominates_dom_reachable] >>
     qpat_x_assum `!m. m < n ==> _` drule >>
     disch_then (qspec_then `v::visited` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`src`, `src_off`, `def_bb`, `n'`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn` by
    simp[Abbr `dfg`, Abbr `bp`] >>
  drule_all bp_tracked_definition_sources >>
  qpat_x_assum `bp = bp_analyze _ _` kall_tac >>
  qpat_x_assum `dfg = dfg_build_function fn` kall_tac >> strip_tac
  >- (`phi_edge_uses_wf fn bb inst` by metis_tac[def_dominates_uses_def] >>
      `!lbl. fn_cfg_edge fn lbl bb.bb_label ==>
        fn_dominates fn root_bb.bb_label lbl` by
        (rpt strip_tac >>
         qpat_x_assum `phi_edge_uses_wf _ _ _` mp_tac >>
         simp[phi_edge_uses_wf_def] >> strip_tac >>
         `?src. MEM (lbl,src) (phi_pairs inst.inst_operands)` by
           (qpat_assum `!pred. fn_cfg_edge _ _ _ <=> _` (qspec_then `lbl` mp_tac) >>
            simp[] >> disch_then (qx_choose_then `p` strip_assume_tac) >>
            PairCases_on `p` >> fs[SND, FST] >> metis_tac[]) >>
         qpat_x_assum `!lbl src. MEM (lbl,src) _ ==> _`
           (drule o Q.SPECL [`lbl`, `src`]) >> strip_tac >>
         qpat_x_assum `!pred v. MEM (pred,v) _ ==> _`
           (drule o Q.SPECL [`lbl`, `src`]) >> strip_tac >>
         qpat_x_assum `!src src_off targ point. _`
           (qspecl_then [`src`, `off'`, `pred_bb`, `NONE:instruction option`] mp_tac) >>
         impl_tac >- metis_tac[] >>
         disch_then (qx_choose_then `sb` (qx_choose_then `idx`
            (REPEAT_TCL CONJUNCTS_THEN assume_tac))) >>
         irule le_fn_dominates_trans >> qexists_tac `sb.bb_label` >>
         metis_tac[]) >>
      drule_all bp_dominator_of_phi_predecessors >>
      metis_tac[])
  >- (`inst = EL r root_bb.bb_instructions` by
         metis_tac[fn_inst_ids_distinct_inj, wf_function_def, EL_MEM,
                   fn_insts_def, fn_insts_blocks_MEM] >>
       `root_bb = bb` by metis_tac[wf_function_instruction_block, EL_MEM] >>
       `r = j` by metis_tac[current_block_index_unique, markerTheory.Abbrev_def] >>
       `inst.inst_opcode <> PHI` by
          (qpat_x_assum `MEM inst.inst_opcode [ALLOCA; DALLOCA]` mp_tac >> simp_tac (srw_ss()) [] >>
           disch_then (DISJ_CASES_THEN SUBST1_TAC) >> simp_tac (srw_ss()) []) >>
       `fn_dominates fn bb.bb_label bb.bb_label` by
         metis_tac[fn_dominates_def, rich_listTheory.MEM_LAST_NOT_NIL] >>
       metis_tac[LESS_EQ_REFL]) >>
  `def_available_at fn bb (SOME inst) src` by metis_tac[def_dominates_uses_def] >>
  qpat_x_assum `!src src_off targ point. _`
    (qspecl_then [`src`, `off'`, `bb`, `SOME inst`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choose_then `sb` (qx_choose_then `idx`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac))) >>
  `def_available_at fn bb (SOME (EL j bb.bb_instructions)) src /\
    dfg_get_def (dfg_build_function fn) src = SOME (EL idx sb.bb_instructions)` by
    metis_tac[markerTheory.Abbrev_def] >>
  drule_all bp_def_to_ordinary_use >> strip_tac >>
  metis_tac[LESS_IMP_LESS_OR_EQ, LESS_OR_EQ]
QED

Theorem bp_tracked_selected_phi_source:
  wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ wf_ssa fn /\
  MEM bb fn.fn_blocks /\ MEM phi bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  dfg_get_def dfg v = SOME phi /\ phi.inst_opcode = PHI /\
  bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root dfg bp visited v /\
  resolve_phi lbl phi.inst_operands = SOME (Var src) ==>
  ?pred src_off.
    MEM pred fn.fn_blocks /\ pred.bb_label = lbl /\
    def_available_at fn pred NONE src /\
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
    ~bp_may_include_untracked_root dfg bp (v::visited) src
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `ssa_form fn /\ phi_edge_uses_wf fn bb phi` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  drule_all bp_tracked_definition_sources >> simp[] >>
  disch_then (qspecl_then [`lbl`, `src`] mp_tac) >>
  drule resolve_phi_var_pair >> disch_then assume_tac >> simp[] >>
  strip_tac >> fs[phi_edge_uses_wf_def] >>
  metis_tac[]
QED

(* Use the index in the frame history to distinguish repeated snapshots. *)
Theorem frame_history_origin_suffix:
  frame_history vs C stk PG G tn fn inst s hs h /\ i < LENGTH h /\
  EL i h = (prior,pre) ==>
  ?older rest pg g old_om om.
    LENGTH (origin_observations older) = i /\
    h = origin_observations
      (older ++ OriginObserve (OriginSnapshot fn pg g old_om prior pre)::rest) /\
    origin_log C
      (older ++ OriginObserve (OriginSnapshot fn pg g old_om prior pre)::rest) /\
    origin_chain C (OriginSnapshot fn pg g old_om prior pre) rest /\
    LAST (OriginObserve (OriginSnapshot fn pg g old_om prior pre)::rest) =
      OriginObserve (OriginSnapshot fn PG G om inst s)
Proof
  strip_tac >>
  `h = TAKE i h ++ [(prior,pre)] ++ DROP (SUC i) h` by metis_tac[TAKE_DROP_SUC] >>
  drule frame_history_has_joint_origin_history >> strip_tac >>
  `origin_observations log = TAKE i h ++ [(prior,pre)] ++ DROP (SUC i) h` by
    metis_tac[] >>
  qpat_x_assum `h = (TAKE i h ++ [_]) ++ _` kall_tac >>
  drule origin_observations_split >> strip_tac >>
  qpat_x_assum `origin_observations log = (TAKE i h ++ [_]) ++ _` kall_tac >>
  `origin_log C log` by metis_tac[joint_origin_history_current_log] >>
  `LAST log = OriginObserve (OriginSnapshot fn PG G om inst s)` by
    metis_tac[joint_origin_history_endpoints] >>
  rename1 `log = older ++ OriginObserve (OriginSnapshot gn pg g old_om prior pre)::rest` >>
  `MEM (OriginObserve (OriginSnapshot gn pg g old_om prior pre)) log` by
    simp[MEM_APPEND] >>
  `gn = fn` by metis_tac[frameOriginHistoryEntriesTheory.origin_log_function] >>
  pop_assum SUBST_ALL_TAC >>
  qexistsl_tac [`older`, `rest`, `pg`, `g`, `old_om`, `om`] >>
  `LENGTH (origin_observations older) = i` by simp[LENGTH_TAKE] >>
  `origin_chain C (OriginSnapshot fn pg g old_om prior pre) rest` by
    (irule origin_log_suffix >>
     qexistsl_tac [`log`, `older`] >> metis_tac[]) >>
  `LAST log = LAST (OriginObserve (OriginSnapshot fn pg g old_om prior pre)::rest)` by
    (qpat_x_assum `log = older ++ _` (fn th => simp_tac (srw_ss()) [th, LAST_APPEND])) >>
  metis_tac[]
QED

Theorem origin_chain_block_edge_at[local]:
  !C src rest. origin_chain C src rest ==>
  !pre fuel post next tail.
    rest = pre ++ OriginBlock fuel post::OriginObserve next::tail ==>
    ?older old.
      OriginObserve src::rest = older ++
        [OriginObserve old; OriginBlock fuel post; OriginObserve next] ++ tail /\
      origin_edge C old (OriginBlock fuel post) next
Proof
  ho_match_mp_tac origin_chain_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rpt strip_tac >> gvs[]) >>
  rpt gen_tac >> Cases_on `pre` >> simp[]
  >- (rpt strip_tac >> gvs[]) >>
  Cases_on `t` >> simp[] >> strip_tac >> gvs[] >>
  rename1 `OriginObserve src'::prefix` >>
  first_x_assum (qspecl_then [`prefix`, `fuel`, `post`, `next`, `tail`] mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `OriginObserve src::e::older` >> simp[] >> metis_tac[]
QED

Theorem origin_chain_completes_dominated_phi[local]:
  origin_chain C (OriginSnapshot fn PG G om inst s) rest /\ wf_function fn /\
  LAST (OriginObserve (OriginSnapshot fn PG G om inst s)::rest) =
    OriginObserve (OriginSnapshot fn PG' G' om' target t) /\
  fn_dominates fn s.vs_current_bb lbl /\ fn_dominates fn lbl t.vs_current_bb /\
  s.vs_current_bb <> lbl ==>
  ?pre pg g mid_om term u e pn gn new_om next w suffix.
    OriginObserve (OriginSnapshot fn PG G om inst s)::rest = pre ++
      [OriginObserve (OriginSnapshot fn pg g mid_om term u);
       e; OriginObserve (OriginSnapshot fn pn gn new_om next w)] ++ suffix /\
    origin_edge C (OriginSnapshot fn pg g mid_om term u) e
      (OriginSnapshot fn pn gn new_om next w) /\
    is_terminator term.inst_opcode /\ w.vs_current_bb = lbl /\
    w.vs_prev_bb = SOME u.vs_current_bb
Proof
  strip_tac >> drule_all origin_chain_crosses_dominator_entry >> strip_tac >>
  rename1 `rest = pre ++ OriginBlock fuel post ::
    OriginObserve (OriginSnapshot fn pn gn new_om next w)::suffix` >>
  `?prior old.
      OriginObserve (OriginSnapshot fn PG G om inst s)::rest =
        prior ++ [OriginObserve old; OriginBlock fuel post;
          OriginObserve (OriginSnapshot fn pn gn new_om next w)] ++ suffix /\
      origin_edge C old (OriginBlock fuel post) (OriginSnapshot fn pn gn new_om next w)` by
    metis_tac[origin_chain_block_edge_at] >>
  pop_assum strip_assume_tac >>
  Cases_on `old` >>
  rename1 `origin_edge C (OriginSnapshot gn' pg g mid_om term u) (OriginBlock fuel post) _` >>
  drule origin_edge_block >> strip_tac >>
  `fn = gn' /\ active_inst fn term u` by fs[origin_edge_def] >>
  `w.vs_prev_bb = SOME u.vs_current_bb` by
    metis_tac[active_terminator_cfg_transition] >>
  qexistsl_tac [`prior`, `pg`, `g`, `mid_om`, `term`, `u`,
                `OriginBlock fuel post`, `pn`, `gn`, `new_om`, `next`, `w`, `suffix`] >>
  metis_tac[]
QED

Theorem origin_edge_history_indices[local]:
  origin_edge C (OriginSnapshot fn PG G om inst s) e
    (OriginSnapshot fn PN GN mn next t) /\
  h = origin_observations (older ++ [OriginObserve (OriginSnapshot fn PG G om inst s);
    e; OriginObserve (OriginSnapshot fn PN GN mn next t)] ++ tail) /\
  j = LENGTH (origin_observations older) ==>
  SUC j < LENGTH h /\ EL j h = (inst,s) /\ EL (SUC j) h = (next,t)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `h = origin_observations older ++ [(inst,s);(next,t)] ++ origin_observations tail` by
    (Cases_on `e` >> fs[origin_edge_def, origin_observations_def]) >>
  qpat_x_assum `h = origin_observations _` kall_tac >>
  pop_assum SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  simp[EL_APPEND2, arithmeticTheory.SUC_SUB] >> decide_tac
QED

Theorem bp_in_phi_prefix[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
  (EL j bb.bb_instructions).inst_opcode = PHI ==>
  MEM (EL j bb.bb_instructions) (TAKE (phi_prefix_length bb.bb_instructions)
    bb.bb_instructions)
Proof
  `!is j. j < LENGTH is /\ (!k. k <= j ==> (EL k is).inst_opcode = PHI) ==>
          j < phi_prefix_length is` by
    (Induct >- simp[] >> qx_gen_tac `h` >> qx_gen_tac `j` >>
     disch_then (CONJUNCTS_THEN assume_tac) >>
     `h.inst_opcode = PHI` by
       (qpat_assum `!k. k <= j ==> _` (qspec_then `0` mp_tac) >> simp_tac std_ss [EL, ZERO_LESS_EQ, HD]) >>
     Cases_on `j` >> simp[phi_prefix_length_def] >>
     first_x_assum irule >> fs[] >>
     rpt strip_tac >>
     `SUC k <= SUC n` by decide_tac >>
     `(EL (SUC k) (h::is)).inst_opcode = PHI` by metis_tac[] >>
     fs[EL]) >>
  rpt strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `j < phi_prefix_length bb.bb_instructions` by
    (first_x_assum irule >> simp[] >> fs[bb_well_formed_def] >>
     metis_tac[LESS_OR_EQ]) >>
  simp[MEM_EL] >> qexists_tac `j` >>
  simp[LENGTH_TAKE, phi_prefix_length_le, EL_TAKE]
QED

Theorem frame_history_ordered_definition[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
  i < LENGTH h /\ EL i h = (root,pre) /\
  MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
  fn_dominates fn pre.vs_current_bb bb.bb_label /\
  fn_dominates fn bb.bb_label s.vs_current_bb /\
  (s.vs_current_bb = bb.bb_label ==> j < s.vs_inst_idx) /\
  (pre.vs_current_bb = bb.bb_label ==> pre.vs_inst_idx <= j) /\
  (~is_terminator (EL j bb.bb_instructions).inst_opcode) /\
  ((EL j bb.bb_instructions).inst_opcode = PHI ==> pre.vs_current_bb <> bb.bb_label) ==>
  ?idx u. i <= idx /\ SUC idx < LENGTH h /\
    (if (EL j bb.bb_instructions).inst_opcode = PHI then
       is_terminator (FST (EL idx h)).inst_opcode /\
       MEM (EL j bb.bb_instructions)
         (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
       lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
       SND (EL (SUC idx) h) = u /\
       u.vs_prev_bb = SOME (SND (EL idx h)).vs_current_bb
     else EL idx h = (EL j bb.bb_instructions,u))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all frame_history_origin_suffix >> strip_tac >>
  Cases_on `(EL j bb.bb_instructions).inst_opcode = PHI`
  >- (`pre.vs_current_bb <> bb.bb_label` by metis_tac[] >>
      drule_all origin_chain_completes_dominated_phi >> strip_tac >>
      rename1 `origin_edge C (OriginSnapshot fn pp gg mm term t) e
        (OriginSnapshot fn p1 g1 m1 next w)` >>
      rename1 `OriginObserve (OriginSnapshot fn pg g old_om root pre)::rest =
        (mid ++ [_;e;_]) ++ suffix` >>
      qexistsl_tac [`LENGTH (origin_observations (older ++ mid))`, `w`] >>
      `h = origin_observations ((older ++ mid) ++
        [OriginObserve (OriginSnapshot fn pp gg mm term t); e;
         OriginObserve (OriginSnapshot fn p1 g1 m1 next w)] ++ suffix)` by
        (qpat_x_assum `h = origin_observations _` SUBST1_TAC >>
         qpat_x_assum `OriginObserve _::rest = _` SUBST1_TAC >>
         REWRITE_TAC[APPEND_ASSOC]) >>
      `SUC (LENGTH (origin_observations (older ++ mid))) < LENGTH h /\
        EL (LENGTH (origin_observations (older ++ mid))) h = (term,t) /\
        EL (SUC (LENGTH (origin_observations (older ++ mid)))) h = (next,w)` by
        metis_tac[origin_edge_history_indices] >>
      `lookup_block w.vs_current_bb fn.fn_blocks = SOME bb` by
        metis_tac[wf_lookup_block] >>
      `MEM (EL j bb.bb_instructions) (TAKE (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions)` by metis_tac[bp_in_phi_prefix] >>
      simp[]) >>
  `phi_prefix_length bb.bb_instructions <= j` by
    (CCONTR_TAC >>
     `j < phi_prefix_length bb.bb_instructions` by decide_tac >>
     metis_tac[phi_prefix_length_el_phi]) >>
  `if pre.vs_current_bb = bb.bb_label then pre.vs_inst_idx <= j
   else fn_dominates fn pre.vs_current_bb bb.bb_label /\
        fn_dominates fn bb.bb_label s.vs_current_bb` by
    (Cases_on `pre.vs_current_bb = bb.bb_label` >> simp[]) >>
  drule_all origin_chain_completes_dominated_index >> strip_tac >>
  Cases_on `next` >>
  rename1 `origin_edge C (OriginSnapshot fn pp gg mm (EL j bb.bb_instructions) u) e
      (OriginSnapshot gn pn g1 m1 ni w)` >>
  `gn = fn` by (Cases_on `e` >> fs[origin_edge_def]) >>
  pop_assum SUBST_ALL_TAC >>
  rename1 `OriginObserve (OriginSnapshot fn pg g old_om root pre)::rest = (mid ++ [_;e;_]) ++ suffix` >>
  qexistsl_tac [`LENGTH (origin_observations (older ++ mid))`, `u`] >>
  `h = origin_observations ((older ++ mid) ++
    [OriginObserve (OriginSnapshot fn pp gg mm (EL j bb.bb_instructions) u); e;
     OriginObserve (OriginSnapshot fn pn g1 m1 ni w)] ++ suffix)` by
    (qpat_x_assum `h = origin_observations _` SUBST1_TAC >>
     qpat_x_assum `OriginObserve _::rest = _` SUBST1_TAC >>
     REWRITE_TAC[APPEND_ASSOC]) >>
  `SUC (LENGTH (origin_observations (older ++ mid))) < LENGTH h /\
    EL (LENGTH (origin_observations (older ++ mid))) h = (EL j bb.bb_instructions,u)` by
    metis_tac[origin_edge_history_indices] >>
  simp[]
QED

Theorem bp_dynamic_root_instruction:
  allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
  ?root. MEM root (fn_insts fn) /\ root.inst_id = aid /\
    MEM root.inst_opcode [DALLOCA;BUMP]
Proof
  Cases_on `dfg_get_inst_by_id (dfg_build_function fn) aid` >>
  simp[allocation_is_dynamic_def] >> disch_tac >> qexists_tac `x` >> simp[] >>
  metis_tac[dfg_build_function_ids_sound, mmDfgProofsTheory.function_ids_key]
QED

Theorem frame_history_completed_dalloca_event:
  frame_history vs C stk PG G tn fn inst s hs h /\
  SUC i < LENGTH h /\ EL i h = (root,pre) /\ root.inst_opcode = DALLOCA ==>
  ?b. bp_dynamic_root_event h i root.inst_id b
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  Cases_on `EL (SUC i) h` >>
  drule_all frame_history_prefix >> strip_tac >>
  `LENGTH (TAKE (SUC (SUC i)) h) = SUC (SUC i)` by
     (simp[LENGTH_TAKE] >> decide_tac) >>
  `EL i (TAKE (SUC (SUC i)) h) = (root,pre)` by simp[EL_TAKE] >>
  `!xs x. TAKE (SUC (SUC i)) h = xs ++ [x] ==>
             xs <> [] /\ LAST xs = (root,pre)` by
    (rpt strip_tac >>
     `LENGTH xs = SUC i` by (fs[] >> decide_tac) >>
     `xs <> []` by (strip_tac >> gvs[]) >>
     simp[LAST_EL] >>
     `i < LENGTH xs` by decide_tac >>
     `EL i (xs ++ [x]) = (root,pre)` by metis_tac[] >>
     metis_tac[EL_APPEND1]) >>
  qpat_x_assum `frame_history _ _ _ _ _ _ _ _ _ _ (TAKE _ _)` mp_tac >>
  rewrite_tac[Once frame_history_cases] >>
  disch_then (REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL (CHOOSE_THEN ORELSE_TCL CONJUNCTS_THEN) assume_tac))
  >- fs[]
  >- (first_x_assum drule >> strip_tac >>
      `LAST h' = (inst',s')` by metis_tac[frame_history_current_endpoint] >>
      `inst' = root /\ s' = pre` by metis_tac[PAIR_EQ] >>
      gvs[] >>
      rename1 `step_inst fuel C root pre = OK post` >>
      drule dalloca_step_success >>
      disch_then (qspecl_then [`post`, `pre`, `fuel`, `C`] mp_tac) >>
      simp[] >> strip_tac >>
      qexists_tac `w2n pre.vs_fmp` >>
      simp[bp_dynamic_root_event_def, bp_inst_output_def, inst_output_def] >>
      qexists_tac `post` >> conj_tac
      >- (`root.inst_opcode <> INVOKE` by simp[] >>
          metis_tac[step_inst_non_invoke]) >>
      simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE])
  >- (first_x_assum drule >> strip_tac >>
      `?old u. LAST h' = (old,u) /\ is_terminator old.inst_opcode` by
        metis_tac[frame_history_current_endpoint] >>
      gvs[is_terminator_def])
  >- fs[]
  >> first_x_assum drule >> strip_tac >>
  `f.cf_inst.inst_opcode = INVOKE /\ LAST caller_h = (f.cf_inst,f.cf_state)` by
    (conj_tac
     >- (drule frame_history_suspended_endpoints >>
         drule frame_history_local_structure_stack >> simp[]) >>
     drule frame_history_suspended_endpoints >> simp[]) >>
  gvs[]
QED

Theorem bp_latest_dynamic_root_event_exists:
  SUC j < LENGTH h /\ bp_dynamic_root_event h j aid b ==>
  ?i. bp_latest_dynamic_root_event h aid = SOME i
Proof
  strip_tac >>
  `j IN {k | SUC k < LENGTH h /\ ?base. bp_dynamic_root_event h k aid base}` by
    (simp[] >> metis_tac[]) >>
  simp[bp_latest_dynamic_root_event_def] >> metis_tac[NOT_IN_EMPTY]
QED

Theorem bp_tracked_definition_since_latest_dalloca:
  frame_history vs C stk PG G tn fn inst s hs h /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands /\
  bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
  allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
  ~bp_may_include_untracked_root (dfg_build_function fn)
    (bp_analyze (cfg_analyze fn) fn) visited v ==>
  ?i. bp_latest_dynamic_root_event h aid = SOME i /\
    bp_definition_since_event fn h i v
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM fn C.ctx_functions` by metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ o2_ptr_ok P fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `ssa_form fn /\ def_dominates_uses fn` by fs[wf_ssa_def] >>
  drule frame_history_active >> strip_tac >>
  `?use_bb. MEM use_bb fn.fn_blocks /\ use_bb.bb_label = s.vs_current_bb /\
     s.vs_inst_idx < LENGTH use_bb.bb_instructions /\
     EL s.vs_inst_idx use_bb.bb_instructions = inst` by (fs[active_inst_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `def_available_at fn use_bb (SOME inst) v` by
    metis_tac[def_dominates_uses_def, EL_MEM] >>
  `?bb j. MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
       dfg_get_def (dfg_build_function fn) v = SOME (EL j bb.bb_instructions) /\
       MEM v (EL j bb.bb_instructions).inst_outputs` by
    (drule bp_tracked_unfold >> strip_tac >>
     drule dfg_build_function_correct >> strip_tac >>
     fs[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  pop_assum strip_assume_tac >>
  drule_all bp_ssa_def_available >> simp[] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `fn_reachable fn bb.bb_label` by metis_tac[fn_dominates_dom_reachable] >>
  `s.vs_current_bb = bb.bb_label ==> j < s.vs_inst_idx` by
    metis_tac[same_label_same_block, current_block_index_unique] >>
  drule bp_dynamic_root_instruction >>
  disch_then (qx_choose_then `root` (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  `root.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
  `root.inst_opcode = DALLOCA` by fs[] >>
  `?root_bb r. MEM root_bb fn.fn_blocks /\ r < LENGTH root_bb.bb_instructions /\
                EL r root_bb.bb_instructions = root` by
    (fs[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  pop_assum strip_assume_tac >>
  `?out. inst_output root = SOME out /\ MEM out root.inst_outputs` by
    (`inst_wf root` by metis_tac[fn_inst_wf_def, EL_MEM] >>
     qpat_x_assum `inst_wf root` mp_tac >>
     simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> strip_tac >>
     simp[inst_output_def]) >>
  pop_assum strip_assume_tac >>
  `fn_dominates fn root_bb.bb_label bb.bb_label /\
     (root_bb = bb ==> r <= j) /\
     ((EL j bb.bb_instructions).inst_opcode = PHI ==> root_bb <> bb)` by
    (mp_tac (Q.INST [`root_bb` |-> `root_bb`, `r` |-> `r`, `P` |-> `P`,
                    `fn` |-> `fn`, `aid` |-> `aid`] bp_tracked_root_dominates_definition) >>
     simp[] >> disch_then (qspecl_then [`visited`, `v`, `off`, `bb`, `j`] mp_tac) >>
     simp[]) >>
  `fn_dominates fn root_bb.bb_label use_bb.bb_label` by
    metis_tac[le_fn_dominates_trans] >>
  `def_available_at fn use_bb (SOME inst) out` by
    (`MEM root root_bb.bb_instructions` by metis_tac[EL_MEM] >>
     simp[def_available_at_def] >> qexistsl_tac [`root_bb`, `root`] >>
     asm_rewrite_tac [optionTheory.option_case_def] >> conj_tac >- metis_tac[] >> disch_tac >>
     `root_bb = bb` by metis_tac[le_fn_dominates_antisym, same_label_same_block] >>
     qexistsl_tac [`r`, `s.vs_inst_idx`] >> metis_tac[LESS_EQ_LESS_TRANS]) >>
  drule_all (Q.INST [`v` |-> `out`, `bb` |-> `use_bb`]
    frame_history_local_available_definition) >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (`di = root` by
        (imp_res_tac active_inst_mem_fn_insts >>
         metis_tac[allocaRemapSSATheory.ssa_unique_output]) >>
      `?idx. SUC idx < LENGTH h /\ EL idx h = (root,ds)` by
        (qpat_x_assum `MEM (di,ds) (FRONT h)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
         qexists_tac `n` >> fs[LENGTH_FRONT] >>
         `h <> []` by (strip_tac >> gvs[]) >>
         conj_tac >- (fs[LENGTH_FRONT, NULL_EQ] >> decide_tac) >>
         metis_tac[EL_FRONT, NULL_EQ]) >>
      pop_assum strip_assume_tac >>
      `?base. bp_dynamic_root_event h idx aid base` by
        metis_tac[frame_history_completed_dalloca_event] >>
      `?i. bp_latest_dynamic_root_event h aid = SOME i` by
        metis_tac[bp_latest_dynamic_root_event_exists] >>
      pop_assum strip_assume_tac >> qexists_tac `i` >> simp[] >>
      drule bp_latest_dynamic_root_event_spec >> strip_tac >>
      qpat_x_assum `bp_dynamic_root_event h i aid _` mp_tac >>
      simp[bp_dynamic_root_event_def] >> strip_tac >>
      rename1 `EL i h = (at_root,at_pre)` >>
      `i < LENGTH h` by decide_tac >>
      drule_all (Q.INST [`i` |-> `i`, `j` |-> `at_root`, `t` |-> `at_pre`]
        frame_history_observation_reachable) >>
      strip_tac >>
      `active_inst fn at_root at_pre` by
        (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ at_root at_pre` mp_tac >>
         simp[Once frame_reachable_cases] >> metis_tac[]) >>
      `at_root = root` by
        metis_tac[active_inst_mem_fn_insts, fn_inst_ids_distinct_inj, wf_function_def] >>
      `at_pre.vs_current_bb = root_bb.bb_label /\ at_pre.vs_inst_idx = r` by
        (fs[active_inst_def] >>
         metis_tac[EL_MEM, wf_function_instruction_block, current_block_index_unique]) >>
      `~is_terminator (EL j bb.bb_instructions).inst_opcode` by
        (drule bp_tracked_unfold >>
         disch_then (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2 (K ALL_TAC)
             (qx_choose_then `def` (CONJUNCTS_THEN2 assume_tac mp_tac)))) >>
         `def = EL j bb.bb_instructions` by metis_tac[optionTheory.SOME_11] >>
         pop_assum SUBST_ALL_TAC >>
         disch_then (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
         simp_tac (srw_ss()) [is_terminator_def]) >>
      `?idx u. i <= idx /\ SUC idx < LENGTH h /\
        (if (EL j bb.bb_instructions).inst_opcode = PHI then
           is_terminator (FST (EL idx h)).inst_opcode /\
           MEM (EL j bb.bb_instructions)
             (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
           lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
           SND (EL (SUC idx) h) = u /\
           u.vs_prev_bb = SOME (SND (EL idx h)).vs_current_bb
         else EL idx h = (EL j bb.bb_instructions,u))` by
        (irule frame_history_ordered_definition >> simp[] >> conj_tac
         >- metis_tac[same_label_same_block] >>
         qexistsl_tac [`C`, `G`, `PG`, `hs`, `inst`, `s`, `stk`, `tn`, `vs`] >>
         simp[]) >>
      pop_assum strip_assume_tac >>
      Cases_on `(EL j bb.bb_instructions).inst_opcode = PHI` >>
      fs[bp_definition_since_event_def] >> metis_tac[FST])
  >> `EL k db.bb_instructions = root` by
       (metis_tac[EL_MEM, fn_insts_def, fn_insts_blocks_MEM,
                  allocaRemapSSATheory.ssa_unique_output]) >>
  `root.inst_opcode <> PHI` by simp[] >> metis_tac[phi_prefix_length_el_phi]
QED

Theorem frame_history_tracked_definition_at_terminator[local]:
  frame_history vs C stk PG G tn fn term s hs h /\
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  wf_ssa fn /\ o2_ptr_ok P fn /\ is_terminator term.inst_opcode /\
  i < LENGTH h /\ EL i h = (root,pre) /\ root.inst_id = aid /\
  MEM pred fn.fn_blocks /\ pred.bb_label = s.vs_current_bb /\
  def_available_at fn pred NONE v /\
  bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root (dfg_build_function fn)
     (bp_analyze (cfg_analyze fn) fn) visited v ==>
  bp_definition_since_event fn h i v
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule frame_history_active >> strip_tac >>
  `s.vs_inst_idx < LENGTH pred.bb_instructions /\
    EL s.vs_inst_idx pred.bb_instructions = term` by
    (fs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  `bb_well_formed pred` by metis_tac[wf_function_def] >>
  `s.vs_inst_idx = PRE (LENGTH pred.bb_instructions)` by
    metis_tac[bb_well_formed_def] >>
  drule_all frame_history_observation_reachable >> strip_tac >>
  `active_inst fn root pre` by
    (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ root pre` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `?rb. MEM rb fn.fn_blocks /\ rb.bb_label = pre.vs_current_bb /\
    pre.vs_inst_idx < LENGTH rb.bb_instructions /\ EL pre.vs_inst_idx rb.bb_instructions = root` by
    (fs[active_inst_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `?db j def. MEM db fn.fn_blocks /\ j < LENGTH db.bb_instructions /\
    EL j db.bb_instructions = def /\ MEM v def.inst_outputs /\
    dfg_get_def (dfg_build_function fn) v = SOME def /\ ~is_terminator def.inst_opcode` by
    (drule bp_tracked_unfold >> strip_tac >>
     drule dfg_build_function_correct >> strip_tac >>
     fs[fn_insts_def, fn_insts_blocks_MEM] >>
     rename1 `MEM def db.bb_instructions` >>
     qpat_x_assum `MEM def db.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qexistsl_tac [`db`, `n`] >>
     qpat_x_assum `def = EL n db.bb_instructions` (SUBST_ALL_TAC o GSYM) >>
     simp[is_terminator_def]) >>
  pop_assum strip_assume_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `fn_dominates fn db.bb_label pred.bb_label` by
    metis_tac[bp_ssa_def_available] >>
  `fn_reachable fn db.bb_label` by metis_tac[fn_dominates_dom_reachable] >>
  `fn_dominates fn rb.bb_label db.bb_label /\
    (rb = db ==> pre.vs_inst_idx <= j) /\
    (def.inst_opcode = PHI ==> rb <> db)` by
    (mp_tac (Q.INST [`root_bb` |-> `rb`, `r` |-> `pre.vs_inst_idx`,
      `P` |-> `P`, `fn` |-> `fn`, `aid` |-> `aid`] bp_tracked_root_dominates_definition) >>
     simp[] >> disch_then (qspecl_then [`visited`, `v`, `off`, `db`, `j`] mp_tac) >>
     simp[]) >>
  `db = pred ==> j < s.vs_inst_idx` by
    (strip_tac >> gvs[] >> `j <> s.vs_inst_idx` by metis_tac[] >> decide_tac) >>
  `s.vs_current_bb = db.bb_label ==> j < s.vs_inst_idx` by
    metis_tac[same_label_same_block] >>
  `pre.vs_current_bb = db.bb_label ==> pre.vs_inst_idx <= j` by
    metis_tac[same_label_same_block] >>
  `(EL j db.bb_instructions).inst_opcode = PHI ==> pre.vs_current_bb <> db.bb_label` by
    metis_tac[same_label_same_block] >>
  `~is_terminator (EL j db.bb_instructions).inst_opcode` by metis_tac[] >>
  `fn_dominates fn pre.vs_current_bb db.bb_label /\
    fn_dominates fn db.bb_label s.vs_current_bb` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  drule_all (Q.INST [`bb` |-> `db`, `j` |-> `j`, `i` |-> `i`]
    frame_history_ordered_definition) >>
  strip_tac >> Cases_on `def.inst_opcode = PHI` >>
  fs[bp_definition_since_event_def] >> metis_tac[FST]
QED

Theorem frame_history_tracked_phi_source_ordered[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  wf_ssa fn /\ o2_ptr_ok P fn /\
  i <= p /\ SUC p < LENGTH h /\ EL i h = (root,pre) /\ root.inst_id = aid /\
  EL p h = (term,u) /\ EL (SUC p) h = (next,w) /\
  is_terminator term.inst_opcode /\ w.vs_prev_bb = SOME u.vs_current_bb /\
  lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\ fn_reachable fn bb.bb_label /\
  MEM phi bb.bb_instructions /\ phi.inst_opcode = PHI /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  dfg_get_def dfg v = SOME phi /\ bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root dfg bp visited v /\
  resolve_phi u.vs_current_bb phi.inst_operands = SOME (Var src) ==>
  ?src_off.
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
    ~bp_may_include_untracked_root dfg bp (v::visited) src /\
    bp_definition_since_event fn (TAKE (SUC p) h) i src
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `p < LENGTH h` by decide_tac >>
  drule_all (Q.INST [`i` |-> `p`, `j` |-> `term`, `t` |-> `u`] frame_history_prefix) >>
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  drule_all bp_tracked_selected_phi_source >> strip_tac >>
  qexists_tac `src_off` >> simp[] >>
  `i < LENGTH (TAKE (SUC p) h) /\ EL i (TAKE (SUC p) h) = (root,pre)` by
    (simp[LENGTH_TAKE, EL_TAKE] >> decide_tac) >>
  metis_tac[frame_history_tracked_definition_at_terminator]
QED

Theorem bp_latest_event_before_snoc[local]:
  bp_latest_dynamic_root_event (h ++ [obs]) aid = SOME i /\ SUC i < LENGTH h ==>
  bp_latest_dynamic_root_event h aid = SOME i
Proof
  rpt strip_tac >>
  `!j b. LENGTH h <= SUC j /\ SUC j < LENGTH (h ++ [obs]) ==>
         ~bp_dynamic_root_event (h ++ [obs]) j aid b` by
    (rpt strip_tac >> drule bp_latest_dynamic_root_event_spec >> strip_tac >>
     `j <= i` by metis_tac[] >> fs[] >> decide_tac) >>
  drule bp_latest_dynamic_root_event_append >> simp[]
QED

Theorem bp_definition_since_snoc[local]:
  h <> [] /\ LAST h = (inst,s) ==>
  (bp_definition_since_event fn (h ++ [(next,t)]) i v <=>
   bp_definition_since_event fn h i v \/
   i < LENGTH h /\
     (if is_terminator inst.inst_opcode then
        ?bb phi. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
          MEM phi (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
          MEM v phi.inst_outputs
      else MEM v inst.inst_outputs))
Proof
  strip_tac >>
  qabbrev_tac `p = PRE (LENGTH h)` >>
  qabbrev_tac `new = h ++ [(next,t)]` >>
  `SUC p = LENGTH h` by (Cases_on `h` >> fs[Abbr`p`]) >>
  `EL p new = (inst,s) /\ EL (SUC p) new = (next,t) /\ SUC p < LENGTH new` by
    (simp[Abbr`new`, rich_listTheory.EL_APPEND1, rich_listTheory.EL_APPEND2] >>
     `p < LENGTH h` by decide_tac >>
     simp[rich_listTheory.EL_APPEND1] >> metis_tac[LAST_EL, markerTheory.Abbrev_def]) >>
  pop_assum strip_assume_tac >>
  `!j. SUC j < LENGTH h ==>
    SUC j < LENGTH new /\ EL j new = EL j h /\ EL (SUC j) new = EL (SUC j) h` by
    (rpt strip_tac >> simp[Abbr`new`, rich_listTheory.EL_APPEND1] >> decide_tac) >>
  `!j. SUC j < LENGTH new ==> j = p \/ SUC j < LENGTH h` by
    (fs[Abbr`new`] >> decide_tac) >>
  `!j. j < LENGTH h <=> j <= p` by decide_tac >>
  Cases_on `is_terminator inst.inst_opcode` >>
  simp[bp_definition_since_event_def] >> metis_tac[FST, SND]
QED

Theorem resolve_tracked_phi_var:
  !ops lbl op. 2 * LENGTH (phi_pairs ops) = LENGTH ops /\
    resolve_phi lbl ops = SOME op ==>
    ?v. op = Var v
Proof
  `!ops. 2 * LENGTH (phi_pairs ops) <= LENGTH ops` by
    (recInduct phi_pairs_ind >> simp[phi_pairs_def] >> decide_tac) >>
  recInduct phi_pairs_ind >> rpt strip_tac >>
  gvs[phi_pairs_def, resolve_phi_def, AllCaseEqs()] >>
  `2 * LENGTH (phi_pairs rest) <= LENGTH rest` by simp[] >>
  `2 * LENGTH (phi_pairs rest) = LENGTH rest` by decide_tac >>
  gvs[] >>
  qpat_x_assum `!lbl' op'. resolve_phi lbl' rest = SOME op' ==> _`
    (qspecl_then [`lbl`, `op`] mp_tac) >> simp[]
QED

Theorem bp_phis_prov_lookup_frame[local]:
  !is. (!phi. MEM phi (TAKE (phi_prefix_length is) is) ==>
               ~MEM v phi.inst_outputs) ==>
    FLOOKUP (phis_prov prev G is) v = FLOOKUP G v
Proof
  Induct >> simp[phis_prov_def, phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >>
  simp[phis_prov_def, phi_prefix_length_def, FLOOKUP_set_prov] >>
  metis_tac[]
QED

Theorem bp_phis_prov_lookup_selected[local]:
  !is. ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) is)) /\
    MEM phi (TAKE (phi_prefix_length is) is) /\ phi.inst_outputs = [v] ==>
    FLOOKUP (phis_prov prev G is) v = phi_prov prev G phi
Proof
  Induct >> simp[phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >>
  simp[phi_prefix_length_def, phis_prov_def, FLOOKUP_set_prov, ALL_DISTINCT_APPEND] >>
  rpt strip_tac >> gvs[] >>
  `MEM phi is` by metis_tac[MEM_TAKE] >>
  `v NOTIN set h.inst_outputs` by
    (simp[] >> strip_tac >> qpat_x_assum `!e. MEM e _ ==> _` drule >>
     simp[MEM_FLAT, MEM_MAP] >> metis_tac[MEM]) >>
  simp[]
QED

Theorem bp_entered_phi_lookup_selected:
  enters_block fn post t /\ lookup_block post.vs_current_bb fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) bb.bb_instructions)) /\
  MEM phi (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
  phi.inst_outputs = [v] /\ post.vs_prev_bb = SOME lbl /\
  resolve_phi lbl phi.inst_operands = SOME (Var src) ==>
  FLOOKUP (entry_prov fn post G) v = FLOOKUP G src /\
  lookup_var v t = lookup_var src post
Proof
  strip_tac >>
  conj_tac
  >- (simp[entry_prov_def] >>
      drule bp_phis_prov_lookup_selected >>
      disch_then (qspecl_then [`v`, `SOME lbl`, `phi`, `G`] mp_tac) >>
      simp[phi_prov_def, op_prov_def]) >>
  fs[enters_block_def, AllCaseEqs()] >>
  `MEM v phi.inst_outputs` by simp[] >>
  drule_all venomExecPropsTheory.eval_phis_lookup_output >>
  Cases_on `FLOOKUP post.vs_vars src` >>
  simp[eval_one_phi_def, eval_operand_def, lookup_var_def]
QED

Theorem bp_entered_phi_lookup_frame:
  enters_block fn post t /\
  (!bb phi. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM phi (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
    ~MEM v phi.inst_outputs) ==>
  FLOOKUP (entry_prov fn post G) v = FLOOKUP G v /\ lookup_var v t = lookup_var v post
Proof
  strip_tac >> drule enters_block_control_labels >> strip_tac >>
  gvs[enters_block_def, AllCaseEqs(), entry_prov_def] >>
  simp[lookup_var_def] >>
  conj_tac >- metis_tac[bp_phis_prov_lookup_frame] >>
  metis_tac[venomExecPropsTheory.eval_phis_lookup_frame, lookup_var_def]
QED

Theorem bp_dfg_writer:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\
  ~bp_may_include_untracked_root (dfg_build_function fn) bp visited v ==>
  dfg_get_def (dfg_build_function fn) v = SOME inst /\
  MEM inst.inst_opcode [PHI; ASSIGN; ALLOCA; DALLOCA; BUMP; ADD; SUB]
Proof
  strip_tac >> drule bp_tracked_unfold >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (qx_choose_then `def` (CONJUNCTS_THEN2 assume_tac mp_tac)))) >>
  `def = inst` by metis_tac[dfg_build_function_correct, allocaRemapSSATheory.ssa_unique_output] >>
  pop_assum SUBST_ALL_TAC >> simp[]
QED

Theorem bp_tracked_dalloca_and_assign:
  ssa_form fn /\ fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
  MEM inst (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  dfg_get_def (dfg_build_function fn) v = SOME inst /\
  bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root (dfg_build_function fn) bp visited v ==>
  (MEM inst.inst_opcode [ALLOCA; DALLOCA] ==> inst.inst_id = aid /\ off = SOME 0) /\
  (inst.inst_opcode = ASSIGN ==>
    ?src. inst.inst_operands = [Var src] /\
      bp_get_ptrs bp src = [Ptr (Allocation aid) off] /\
      ~bp_may_include_untracked_root (dfg_build_function fn) bp (v::visited) src)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM v inst.inst_outputs` by metis_tac[dfg_build_function_correct] >>
  `inst_wf inst` by
    (fs[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[fn_inst_wf_def]) >>
  `SND (bp_handle_inst bp inst) = bp` by
    metis_tac[bp_analyze_scanned_transfer_stable, SND] >>
  conj_tac
  >- (simp[] >> strip_tac >>
      `inst.inst_outputs = [v]` by
        gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      `bp_inst_output inst = SOME v` by simp[inst_output_def] >>
      `bp_write inst bp [ptr_from_alloca inst]` by simp[bp_write_rules] >>
      `bp_get_ptrs bp v = [ptr_from_alloca inst]` by metis_tac[bp_write_analyze_lookup_ssa] >>
      fs[ptr_from_alloca_def]) >>
  strip_tac >>
  `inst.inst_outputs = [v]` by gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
  simp[Once bp_may_include_untracked_root_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  rename1 `inst.inst_operands = arg::args` >>
  Cases_on `arg` >> simp[] >> Cases_on `args` >> simp[] >> strip_tac >>
  rename1 `inst.inst_operands = [Var src]` >>
  `bp_inst_output inst = SOME v` by simp[inst_output_def] >>
  `bp_write inst bp (bp_get_ptrs bp src)` by simp[bp_write_rules] >>
  metis_tac[bp_write_analyze_lookup_ssa]
QED

Definition bp_tracked_replay_at_def:
  bp_tracked_replay_at fn G s h <=>
    wf_ssa fn ==>
    !i aid b sz root pre size_op size_word v off visited.
      bp_latest_dynamic_root_event h aid = SOME i /\
      bp_dynamic_root_event h i aid b /\ EL i h = (root,pre) /\
      b < dimword (:256) /\ allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
      root.inst_opcode = DALLOCA /\ root.inst_operands = [size_op] /\
      eval_operand size_op pre = SOME size_word /\ sz = venomLayout$ceil32 (w2n size_word) /\
      bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
      ~bp_may_include_untracked_root (dfg_build_function fn)
        (bp_analyze (cfg_analyze fn) fn) visited v /\
      bp_definition_since_event fn h i v ==>
      FLOOKUP G v = SOME (b,sz) /\
      (!k. off = SOME k ==> lookup_var v s = SOME (n2w (b + k)))
End

Theorem bp_tracked_replay_at_singleton[local]:
  bp_tracked_replay_at fn G s [obs]
Proof
  simp[bp_tracked_replay_at_def, bp_definition_since_event_def]
QED

Theorem bp_frame_history_no_active_phi[local]:
  !vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    (!bb. wf_function fn /\ MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
           phi_prefix_length bb.bb_instructions <= s.vs_inst_idx) /\
    EVERY (\f. !bb. wf_function f.cf_fn /\ MEM bb f.cf_fn.fn_blocks /\ bb.bb_label = f.cf_state.vs_current_bb ==>
      phi_prefix_length bb.bb_instructions <= f.cf_state.vs_inst_idx) stk
Proof
  ho_match_mp_tac frame_history_ind >> rpt conj_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  gvs[]
  >- (drule enters_block_entry_index >>
      metis_tac[same_label_same_block, LESS_EQ_REFL])
  >- (drule_all step_preserves_control_flow >> simp[] >> strip_tac >>
      metis_tac[LESS_EQ_SUC_REFL, LESS_EQ_TRANS])
  >- (drule enters_block_entry_index >>
      metis_tac[same_label_same_block, LESS_EQ_REFL])
  >- (drule enters_block_entry_index >>
      metis_tac[same_label_same_block, LESS_EQ_REFL])
  >> drule return_binding_current_bb >> simp[] >> strip_tac >>
  metis_tac[LESS_EQ_SUC_REFL, LESS_EQ_TRANS]
QED

Theorem bp_frame_history_cfg_label:
  frame_history vs C stk PG G tn fn inst s hs h /\ EVERY wf_function C.ctx_functions ==>
  fn_reachable fn s.vs_current_bb
Proof
  strip_tac >> drule_all frame_history_cfg_invariant >>
  simp[frame_history_cfg_def, fn_reachable_def] >>
  metis_tac[is_fn_path_rtc, SND]
QED

Theorem bp_replay_at_older_definition[local]:
  bp_tracked_replay_at fn G s h /\ wf_ssa fn /\
  bp_latest_dynamic_root_event (h ++ [obs]) aid = SOME i /\
  bp_dynamic_root_event (h ++ [obs]) i aid b /\ EL i (h ++ [obs]) = (root,pre) /\
  b < dimword (:256) /\ allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
  root.inst_opcode = DALLOCA /\ root.inst_operands = [size_op] /\
  eval_operand size_op pre = SOME size_word /\ sz = venomLayout$ceil32 (w2n size_word) /\
  bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root (dfg_build_function fn)
    (bp_analyze (cfg_analyze fn) fn) visited v /\
  bp_definition_since_event fn h i v ==>
  FLOOKUP G v = SOME (b,sz) /\
  (!k. off = SOME k ==> lookup_var v s = SOME (n2w (b + k)))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `SUC i < LENGTH h` by
    (fs[bp_definition_since_event_def] >> decide_tac) >>
  `i < LENGTH h` by decide_tac >>
  `bp_latest_dynamic_root_event h aid = SOME i` by
    metis_tac[bp_latest_event_before_snoc] >>
  `bp_dynamic_root_event h i aid b /\ EL i h = (root,pre)` by
    fs[bp_dynamic_root_event_append, rich_listTheory.EL_APPEND1] >>
  qpat_x_assum `bp_tracked_replay_at _ _ _ _` mp_tac >>
  simp[bp_tracked_replay_at_def] >>
  disch_then (qspecl_then
    [`i`, `aid`, `b`, `root`, `pre`, `size_op`, `size_word`, `v`, `off`, `visited`] mp_tac) >>
  simp[]
QED

Theorem bp_replay_at_ordinary_source[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\ inst.inst_opcode <> PHI /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  bp_tracked_replay_at fn G s h /\ wf_ssa fn /\
  bp_latest_dynamic_root_event (h ++ [obs]) aid = SOME i /\
  bp_dynamic_root_event (h ++ [obs]) i aid b /\ EL i (h ++ [obs]) = (root,pre) /\
  b < dimword (:256) /\
  root.inst_opcode = DALLOCA /\ root.inst_operands = [size_op] /\
  eval_operand size_op pre = SOME size_word /\ sz = venomLayout$ceil32 (w2n size_word) /\
  SUC i < LENGTH h /\ allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
  MEM (Var v) inst.inst_operands /\
  bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
  ~bp_may_include_untracked_root (dfg_build_function fn)
    (bp_analyze (cfg_analyze fn) fn) visited v ==>
  FLOOKUP G v = SOME (b,sz) /\
  (!k. off = SOME k ==> lookup_var v s = SOME (n2w (b + k)))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all bp_tracked_definition_since_latest_dalloca >> strip_tac >>
  `bp_latest_dynamic_root_event h aid = SOME i` by
    metis_tac[bp_latest_event_before_snoc] >>
  `bp_definition_since_event fn h i v` by metis_tac[optionTheory.SOME_11] >>
  drule_all bp_replay_at_older_definition >> simp[]
QED

Theorem bp_frame_history_replay:
  !vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok P) C.ctx_functions ==>
    bp_tracked_replay_at fn G s h /\
    LIST_REL (\f fh. bp_tracked_replay_at f.cf_fn f.cf_prov f.cf_state fh) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  gvs[bp_tracked_replay_at_singleton]
  >- suspend "ordinary"
  >- suspend "block"
  >> suspend "return"
QED

Resume bp_frame_history_replay[ordinary]:
  drule frame_history_current_endpoint >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ o2_ptr_ok P fn /\ EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  pop_assum strip_assume_tac >>
  `fn_reachable fn s.vs_current_bb` by metis_tac[bp_frame_history_cfg_label] >>
  `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM inst (fn_insts fn) /\ inst_wf inst` by
    metis_tac[fn_insts_def, fn_insts_blocks_MEM, fn_inst_wf_def] >>
  pop_assum strip_assume_tac >>
  `MEM inst (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre)` by
    metis_tac[bp_scan_reachable_instruction] >>
  `inst.inst_opcode <> PHI` by
    (strip_tac >> drule bp_frame_history_no_active_phi >> strip_tac >>
     `phi_prefix_length bb.bb_instructions <= s.vs_inst_idx` by metis_tac[] >>
     `MEM inst (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
       metis_tac[bp_in_phi_prefix] >>
     `?j. j < phi_prefix_length bb.bb_instructions /\ EL j bb.bb_instructions = inst` by
       (fs[MEM_EL, LENGTH_TAKE, EL_TAKE, phi_prefix_length_le] >> metis_tac[]) >>
     `j = s.vs_inst_idx` by metis_tac[current_block_index_unique, phi_prefix_length_le, LESS_LESS_EQ_TRANS] >>
     decide_tac) >>
  qabbrev_tac `obs = (inst',s' with vs_inst_idx := SUC s.vs_inst_idx)` >>
  simp[bp_tracked_replay_at_def, lookup_var_def] >>
  disch_then assume_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  Cases_on `MEM v inst.inst_outputs`
  >- suspend "write"
  >> `bp_definition_since_event fn h i v` by metis_tac[bp_definition_since_snoc] >>
  drule_all (SRULE [] (Q.INST [`sz` |-> `venomLayout$ceil32 (w2n size_word)`]
    bp_replay_at_older_definition)) >> strip_tac >>
  simp[step_prov_def, FLOOKUP_set_prov] >>
  drule_all step_inst_preserves_lookup >> fs[lookup_var_def]
QED

Resume bp_frame_history_replay[write]:
  drule_all bp_dfg_writer >> disch_then (CONJUNCTS_THEN assume_tac) >>
  `inst.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
  `step_inst_base inst s = OK s'` by metis_tac[step_inst_non_invoke] >>
  `inst.inst_outputs = [v]` by
    (qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp_tac std_ss [MEM] >>
     strip_tac >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  Cases_on `MEM inst.inst_opcode [ALLOCA; DALLOCA]`
  >- suspend "root"
  >> `SUC i < LENGTH h` by
       (drule bp_latest_dynamic_root_event_spec >> strip_tac >>
        CCONTR_TAC >>
        `i = PRE (LENGTH h)` by (fs[] >> decide_tac) >>
        `i < LENGTH h` by (fs[] >> decide_tac) >>
        `EL i h = (inst,s)` by metis_tac[LAST_EL] >>
        `root = inst /\ pre = s` by metis_tac[rich_listTheory.EL_APPEND1, PAIR_EQ] >>
        gvs[]) >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (drule_all (SRULE [] (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`]
        bp_tracked_dalloca_and_assign)) >> simp[] >> strip_tac >>
      rename1 `inst.inst_operands = [Var src]` >>
      `MEM (Var src) inst.inst_operands` by simp[] >>
      drule_all (SRULE [] (Q.INST [`sz` |-> `venomLayout$ceil32 (w2n size_word)`]
        bp_replay_at_ordinary_source)) >> strip_tac >>
      simp[step_prov_def, FLOOKUP_set_prov, out_prov_def, first_prov_def, op_prov_def] >>
      qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
      simp[step_inst_base_opcode_eqs, eval_operand_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  SUBGOAL_THEN ``inst.inst_opcode = ADD \/ inst.inst_opcode = SUB`` assume_tac
  >- (fs[] >> metis_tac[]) >>
  `bp_inst_output inst = SOME v` by fs[bp_inst_output_def, inst_output_def] >>
  `bp_write inst (bp_analyze (cfg_analyze fn) fn)
    [Ptr (Allocation aid) off]` by metis_tac[bp_tracked_affine_write, NOT_CONS_NIL] >>
  `bp_write inst (bp_analyze (cfg_analyze fn) fn)
     (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by simp[] >>
  drule_all bp_tracked_affine_source >> strip_tac >>
  `?lhs rhs. inst.inst_operands = [lhs;rhs]` by
    (qpat_assum `inst.inst_opcode = ADD \/ _` strip_assume_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  pop_assum strip_assume_tac >>
  SUBGOAL_THEN ``op_prov G lhs = NONE \/ op_prov G rhs = NONE`` assume_tac
  >- metis_tac[o2_frame_affine_provenance_exclusions, frame_history_erasure] >>
  `FLOOKUP G src = SOME (b,venomLayout$ceil32 (w2n size_word)) /\
    (!k. src_off = SOME k ==> lookup_var src s = SOME (n2w (b + k)))` by
    (drule_all (SRULE [] (Q.INST [`sz` |-> `venomLayout$ceil32 (w2n size_word)`]
      bp_replay_at_ordinary_source)) >> simp[]) >>
  `!src' src_off'. MEM (Var src') inst.inst_operands /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) src' = [Ptr (Allocation aid) src_off'] ==>
    FLOOKUP G src' = SOME (b,venomLayout$ceil32 (w2n size_word)) /\
    (!k. src_off' = SOME k ==> lookup_var src' s = SOME (n2w (b + k)))` by
    (rpt strip_tac >> `src' = src` by metis_tac[] >> gvs[]) >>
  drule_all bp_affine_write_preserves_region >> simp[lookup_var_def]
QED

Resume bp_frame_history_replay[root]:
  drule_all (SRULE [] (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`]
    bp_tracked_dalloca_and_assign)) >> simp[] >> strip_tac >>
  `inst.inst_id = aid /\ off = SOME 0` by fs[] >>
  `inst.inst_opcode = DALLOCA` by
    (drule bp_dynamic_root_instruction >> strip_tac >>
     `root' = inst` by metis_tac[fn_inst_ids_distinct_inj, wf_function_def] >>
     gvs[]) >>
  `frame_history vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn)
     fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) hs (h ++ [obs])` by
    (simp[Abbr`obs`] >> metis_tac[frame_history_rules]) >>
  qabbrev_tac `p = PRE (LENGTH h)` >>
  `SUC p = LENGTH h` by (Cases_on `h` >> fs[Abbr`p`]) >>
  `p < LENGTH h /\ SUC p < LENGTH (h ++ [obs])` by (simp[] >> decide_tac) >>
  `EL p (h ++ [obs]) = (inst,s)` by
    (simp[rich_listTheory.EL_APPEND1] >> metis_tac[LAST_EL, markerTheory.Abbrev_def]) >>
  `?base. bp_dynamic_root_event (h ++ [obs]) p aid base` by
    metis_tac[frame_history_completed_dalloca_event] >>
  drule bp_latest_dynamic_root_event_spec >> strip_tac >>
  `p <= i` by metis_tac[] >>
  `i = p` by (fs[] >> decide_tac) >>
  `root = inst /\ pre = s` by metis_tac[PAIR_EQ] >>
  drule_all bp_dalloca_event_provenance_seed >> strip_tac >>
  `root' = root /\ pre' = pre` by metis_tac[PAIR_EQ] >>
  gvs[] >>
  rename1 `lookup_var out post = SOME root_state.vs_fmp` >>
  `n2w b = root_state.vs_fmp` by
    (qpat_x_assum `bp_dynamic_root_event _ _ _ b` mp_tac >>
     simp[bp_dynamic_root_event_def, bp_inst_output_def, inst_output_def] >> metis_tac[]) >>
  `b = w2n root_state.vs_fmp` by metis_tac[w2n_n2w, LESS_MOD] >>
  fs[step_prov_def, FLOOKUP_set_prov, lookup_var_def, n2w_w2n]
QED

Resume bp_frame_history_replay[block]:
  drule frame_history_current_endpoint >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
    o2_ptr_ok P fn /\ EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  pop_assum strip_assume_tac >>
  rename1 `enters_block fn post t` >>
  drule_all active_terminator_cfg_transition >> strip_tac >>
  `post.vs_prev_bb = SOME s.vs_current_bb /\ post.vs_current_bb = t.vs_current_bb` by
    metis_tac[enters_block_control_labels] >>
  pop_assum strip_assume_tac >>
  `fn_reachable fn t.vs_current_bb` by
    metis_tac[bp_frame_history_cfg_label, fn_reachable_step] >>
  `!src. lookup_var src post = lookup_var src s` by metis_tac[step_terminator_preserves_vars] >>
  qabbrev_tac `obs = (inst',t)` >>
  simp[bp_tracked_replay_at_def] >>
  disch_then assume_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  Cases_on `?bb phi. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM phi (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
    MEM v phi.inst_outputs`
  >- suspend "phi"
  >> `bp_definition_since_event fn h i v` by metis_tac[bp_definition_since_snoc] >>
  drule_all (SRULE [] (Q.INST [`sz` |-> `venomLayout$ceil32 (w2n size_word)`]
    bp_replay_at_older_definition)) >> strip_tac >>
  drule bp_entered_phi_lookup_frame >>
  disch_then (qspecl_then [`v`, `G`] mp_tac) >> simp[] >> metis_tac[]
QED

Resume bp_frame_history_replay[phi]:
  pop_assum strip_assume_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  pop_assum strip_assume_tac >>
  `MEM phi bb.bb_instructions` by metis_tac[MEM_TAKE] >>
  `phi.inst_opcode = PHI` by
    (qpat_x_assum `MEM phi (TAKE _ _)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `n < phi_prefix_length bb.bb_instructions` by fs[LENGTH_TAKE, phi_prefix_length_le] >>
     `phi = EL n bb.bb_instructions` by fs[EL_TAKE] >>
     metis_tac[phi_prefix_length_el_phi]) >>
  `MEM phi (fn_insts fn)` by metis_tac[fn_insts_def, fn_insts_blocks_MEM] >>
  `inst_wf phi` by metis_tac[fn_inst_wf_def] >>
  `phi.inst_outputs = [v]` by gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  `dfg_get_def (dfg_build_function fn) v = SOME phi` by metis_tac[bp_dfg_writer] >>
  `2 * LENGTH (phi_pairs phi.inst_operands) = LENGTH phi.inst_operands` by
    (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
     simp[Once bp_may_include_untracked_root_def]) >>
  `ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) bb.bb_instructions))` by
    metis_tac[ssa_form_def, fn_insts_def, venomFnInstsProofsTheory.ssa_block_outputs_all_distinct] >>
  `lookup_block post.vs_current_bb fn.fn_blocks = SOME bb` by fs[] >>
  `?src. resolve_phi s.vs_current_bb phi.inst_operands = SOME (Var src)` by
    (`eval_one_phi post phi <> NONE` suffices_by
       (Cases_on `resolve_phi s.vs_current_bb phi.inst_operands` >>
        simp[eval_one_phi_def] >>
        drule_all resolve_tracked_phi_var >> metis_tac[]) >>
     qpat_assum `enters_block _ _ _` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
     gvs[] >>
     `MEM v phi.inst_outputs` by simp[] >>
     drule_all venomExecPropsTheory.eval_phis_lookup_output >> strip_tac >> fs[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `p = PRE (LENGTH h)` >>
  `SUC p = LENGTH h` by (Cases_on `h` >> fs[Abbr`p`]) >>
  `p < LENGTH h /\ SUC p < LENGTH (h ++ [obs]) /\ i <= p` by
    (drule bp_latest_dynamic_root_event_spec >> strip_tac >> fs[] >> decide_tac) >>
  pop_assum strip_assume_tac >>
  `EL p (h ++ [obs]) = (inst,s) /\ EL (SUC p) (h ++ [obs]) = (inst',t)` by
    (simp[rich_listTheory.EL_APPEND1, rich_listTheory.EL_APPEND2, Abbr`obs`] >>
     metis_tac[LAST_EL, markerTheory.Abbrev_def]) >>
  pop_assum strip_assume_tac >>
  `frame_history vs C stk PG (entry_prov fn post G) (entry_taint_vars fn post tn)
    fn inst' t hs (h ++ [obs])` by
    (simp[Abbr`obs`] >> metis_tac[frame_history_rules]) >>
  `root.inst_id = aid` by
    (qpat_assum `bp_dynamic_root_event _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [bp_dynamic_root_event_def]) >> gvs[]) >>
  `fn_reachable fn bb.bb_label` by simp[] >>
  drule_all (SRULE [] (Q.INST [`dfg` |-> `dfg_build_function fn`,
    `bp` |-> `bp_analyze (cfg_analyze fn) fn`, `p` |-> `p`]
    frame_history_tracked_phi_source_ordered)) >>
  simp[TAKE_LENGTH_APPEND] >> strip_tac >>
  `MEM phi (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre)` by
    metis_tac[bp_scan_reachable_instruction] >>
  `inst_output phi = SOME v` by simp[inst_output_def] >>
  `MEM src (MAP SND (phi_pairs phi.inst_operands))` by
    (drule resolve_phi_var_pair >> simp[MEM_MAP] >> metis_tac[SND]) >>
  `!k. off = SOME k ==> src_off = SOME k` by
    (drule_all (SRULE [] (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`,
      `cfg` |-> `cfg_analyze fn`] bp_tracked_phi_source)) >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  drule_all (SRULE [] (Q.INST [`sz` |-> `venomLayout$ceil32 (w2n size_word)`]
    bp_replay_at_older_definition)) >> strip_tac >>
  drule_all bp_entered_phi_lookup_selected >> metis_tac[]
QED

Resume bp_frame_history_replay[return]:
  drule frame_history_local_structure_stack >> simp[] >> strip_tac >>
  drule frame_history_suspended_endpoints >> simp[] >> strip_tac >>
  qabbrev_tac `obs = (inst',s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` >>
  simp[bp_tracked_replay_at_def, lookup_var_def] >>
  disch_then assume_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `!v. MEM v f.cf_inst.inst_outputs ==>
    ~MEM f.cf_inst.inst_opcode [PHI; ASSIGN; ALLOCA; DALLOCA; BUMP; ADD; SUB]` by simp[] >>
  `~MEM v f.cf_inst.inst_outputs` by
    (strip_tac >> `ssa_form f.cf_fn` by fs[wf_ssa_def] >>
     `MEM f.cf_inst (fn_insts f.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
     metis_tac[bp_dfg_writer]) >>
  `bp_definition_since_event f.cf_fn caller_h i v` by
    metis_tac[bp_definition_since_snoc, is_terminator_def] >>
  drule_all (SRULE [] (Q.INST [`sz` |-> `venomLayout$ceil32 (w2n size_word)`]
    bp_replay_at_older_definition)) >> strip_tac >>
  simp[FLOOKUP_DRESTRICT] >>
  `lookup_var v s' = lookup_var v
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end))` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  Cases_on `ret.iret_adopt_fmp` >>
  fs[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]
QED

Finalise bp_frame_history_replay

Theorem bp_latest_dalloca_provenance_at_tracked_use:
  ^bp_latest_dalloca_provenance_at_tracked_use
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> gvs[] >>
  drule_all bp_tracked_definition_since_latest_dalloca >> strip_tac >>
  drule bp_latest_dynamic_root_event_spec >> strip_tac >>
  drule_all bp_dalloca_event_provenance_seed >> strip_tac >>
  `bp_dynamic_root_event h i aid (w2n pre.vs_fmp)` by
    (simp[bp_dynamic_root_event_def, inst_output_def]) >>
  drule_all bp_frame_history_replay >> strip_tac >>
  qpat_x_assum `bp_tracked_replay_at _ _ _ _` mp_tac >>
  simp[bp_tracked_replay_at_def] >>
  disch_then (qspecl_then
    [`i`, `aid`, `w2n pre.vs_fmp`, `root`, `pre`, `size_op`, `size_word`, `v`, `off`, `[]`]
    mp_tac) >>
  simp[wordsTheory.w2n_lt, ADD_COMM] >> strip_tac >>
  qexists_tac `w2n pre.vs_fmp` >> simp[wordsTheory.w2n_lt, ADD_COMM]
QED
