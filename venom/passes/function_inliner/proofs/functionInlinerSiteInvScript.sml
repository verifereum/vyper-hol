Theory functionInlinerSiteInv
Ancestors
  fcgReachableContext
  o2FunctionInlinerContract functionInlinerContract functionInlinerRestoreContract functionInlinerShapeCheck functionInlinerDefs o1PassContract lowerDloadDefs
  ptrDiscipline contextRawReachable unitMemInv unitTransformDefs callLayoutDefs
  unitShapeDefs contextCodegenRel venomExecSemantics venomWf venomInst venomState
  allocaFrontierBound ctxLookupAgreeHelpers fcgCorrectnessProof fcgDefs
  allocaBudgetProps actualAllocCredit ctxLookupAgree
  frameCfgBoundary frameRawProjection functionInlinerWf
  ptrDisciplineControl decodeStopReach venomExecProofs venomInstProofs venomMemProps
  arithmetic finite_map relation vyperCompiler
  cfgTransform list string words

Definition inliner_site_fresh_def:
  inliner_site_fresh C ist <=>
    EVERY (\id. id < ist.is_next_inst_id)
      (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) /\
    EVERY (\fn.
      EVERY (\l. ~isPREFIX "inl" l \/
                 ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) l)
        (fn_labels fn ++ fn_all_vars fn))
      (reachable_ctx C).ctx_functions
End

Definition rfp_cut_safe_at_def:
  rfp_cut_safe_at fn s <=>
    !bb i j.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\
      (s.vs_inst_idx = i \/ s.vs_inst_idx = j) ==>
      revert_forward_pair
        (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j - i)
End

Definition inliner_uncut_rfp_checked_def:
  inliner_uncut_rfp_checked lo C vs <=>
    !stk PG G tn fn inst s.
      frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      ~cut_safe_decode_stop G tn fn s /\ ~rfp_cut_safe_at fn s ==>
      access_ok lo G (fn with fn_blocks := []) inst s
End

Definition inliner_site_inv_at_def:
  inliner_site_inv_at shape D C vs ist <=>
    inliner_shape_ok_at shape C /\
    reserved_intervals_wf C.ctx_global_reserved /\ mem_inv raw_mem_ok C vs /\
    mem_inv (\ctx fn inst s.
      inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
      cut_safe_decode_read_at fn inst s) C vs /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?lo. fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
          inliner_uncut_rfp_checked lo C vs /\
          !stk PG G tn fn inst s.
            frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
              vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
            ptr_state_ok lo G tn fn inst s) /\
    taint_within D C vs /\ fmp_free_ctx C /\ mem_inv dload_offset_ok C vs /\
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             C.ctx_functions /\ inline_ptr_ok P W (reachable_ctx C)) /\
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    inliner_site_fresh C ist
End

Definition inliner_site_inv_o1_def:
  inliner_site_inv D C vs ist <=> inliner_site_inv_at ShapeO1 D C vs ist
End

Theorem inliner_site_inv_def =
  REWRITE_RULE [inliner_site_inv_at_def, inliner_shape_ok_at_o1]
    inliner_site_inv_o1_def

Theorem inliner_site_inv_at_o1[simp] = GSYM inliner_site_inv_o1_def

Definition inlined_frames_fit_def:
  inlined_frames_fit vs C <=>
    (!fn inst s.
       raw_reachable vs C fn inst s /\ inst.inst_opcode = ALLOCA /\
       FLOOKUP s.vs_allocas inst.inst_id = NONE ==>
       s.vs_alloca_next + alloca_size inst < dimword (:256) /\
       (ctx_has_dalloca C ==>
        s.vs_alloca_next + alloca_size inst <= w2n vs.vs_initial_fmp)) /\
    ((?fn inst s. raw_reachable vs C fn inst s) ==>
     vs.vs_alloca_next < dimword (:256) /\
     (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp))
End

Definition inliner_headroom_at_def:
  inliner_headroom_at C s <=>
    s.vs_alloca_next < 2 ** 254 /\
    (ctx_has_dalloca C ==> w2n s.vs_fmp < 2 ** 254)
End

Definition inliner_headroom_ok_def:
  inliner_headroom_ok vs C <=>
    mem_inv (\ctx fn inst s. inliner_headroom_at ctx s) C vs
End

Theorem inliner_headroom_ok_from_mem_inv:
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
    (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C vs ==>
  inliner_headroom_ok vs C
Proof
  simp[inliner_headroom_ok_def, mem_inv_raw_reachable, inliner_headroom_at_def] >>
  rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  metis_tac[LESS_EQ_ADD, LESS_EQ_LESS_TRANS, ADD_COMM]
QED

Theorem raw_reachable_call_path[local]:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    ?entry. C.ctx_entry = SOME entry /\ fcg_path C entry fn.fn_name
Proof
  ho_match_mp_tac raw_reachable_strongind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[lookup_function_selected_name, fcg_path_def, RTC_REFL]
  >- simp[]
  >- simp[]
  >> rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  `callee.fn_name = nm` by metis_tac[lookup_function_selected_name] >>
  `fn_directly_calls C fn.fn_name nm` by
    metis_tac[invoke_directly_calls, raw_reachable_lookup] >>
  fs[fcg_path_def] >> metis_tac[RTC_CASES2]
QED

Theorem frame_reachable_inliner_ctx:
  ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
  EVERY wf_function C.ctx_functions /\ mem_inv raw_mem_ok C vs /\
  frame_reachable vs C stk PG G tn fn inst s ==>
  MEM fn (reachable_ctx C).ctx_functions
Proof
  strip_tac >>
  `ctx_wf C` by
    (fs[mem_inv_raw_reachable, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  drule_all frame_reachable_raw >> strip_tac >>
  drule raw_reachable_call_path >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  simp[reachable_ctx_def, MEM_FILTER] >>
  irule fcg_analyze_reachable_complete_proof >>
  simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]
QED

Theorem inliner_stage_inv_site_inv_at:
  inliner_stage_inv_at shape D C vs /\ inliner_input_guard C /\ inliner_input_memory_ok C vs ==>
  inliner_site_inv_at shape D C vs
    <| is_inline_count := 0; is_label_counter := 0;
       is_next_inst_id :=
         FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |>
Proof
  strip_tac >>
  `EVERY (\fn.
     EVERY (\l. ~isPREFIX "inl" l)
       (fn_labels fn ++ fn_all_vars fn))
     (reachable_ctx C).ctx_functions` by
    (CONV_TAC (REWR_CONV EVERY_MEM) >> rpt strip_tac >> BETA_TAC >>
     irule inliner_input_guard_names >> qexists `C` >> simp[]) >>
  `EVERY inl_restore_discipline (reachable_ctx C).ctx_functions` by
    fs[inliner_input_guard_def, EVERY_MEM] >>
  fs[inliner_stage_inv_at_def, o1_src_inv_def, inliner_input_guard_def,
     inliner_input_memory_ok_def] >>
  `!lo. inliner_uncut_rfp_checked lo C vs` by
    (rw[inliner_uncut_rfp_checked_def] >>
     `MEM fn (reachable_ctx C).ctx_functions` by
       (irule frame_reachable_inliner_ctx >>
        drule frame_reachable_while_unrestricted >> strip_tac >>
        Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM] >> metis_tac[]) >>
     gvs[rfp_cut_safe_at_def] >>
     metis_tac[selected_block_mem]) >>
  `EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions` by fs[EVERY_MEM] >>
  simp[inliner_site_inv_at_def, inliner_site_fresh_def,
       inliner_initial_id_bound] >> fs[] >> metis_tac[]
QED

Theorem inliner_stage_inv_site_inv:
  inliner_stage_inv D C vs /\ inliner_input_guard C /\ inliner_input_memory_ok C vs ==>
  inliner_site_inv D C vs
    <| is_inline_count := 0; is_label_counter := 0;
       is_next_inst_id :=
         FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |>
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_site_inv_at_o1, inliner_stage_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_stage_inv_site_inv_at))
QED

Theorem inliner_site_inv_wf_at:
  inliner_site_inv_at shape D C vs ist ==> EVERY wf_function C.ctx_functions
Proof
  Cases_on `shape` >> simp[inliner_site_inv_at_def, inliner_site_inv_def,
                              inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM]
QED

Theorem inliner_site_inv_wf:
  inliner_site_inv D C vs ist ==> EVERY wf_function C.ctx_functions
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_site_inv_at_o1, inliner_stage_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_site_inv_wf_at))
QED

Theorem reachable_active_inst_mem[local]:
  active_inst fn inst s /\ fn_reachable fn s.vs_current_bb /\
  inst.inst_opcode <> PHI ==>
  MEM inst (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  qpat_assum `active_inst fn inst s`
    (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  gvs[] >> irule reachable_fn_mem_inst >> simp[] >> qexists `bb` >> simp[EL_MEM]
QED

Theorem reachable_alloca_budget_step[local]:
  active_inst fn inst s /\ fn_reachable fn s.vs_current_bb /\
  step_inst fuel C inst s = OK t ==>
  t.vs_alloca_next + remaining_alloca_budget (fn_insts (reachable_fn fn)) t <=
  s.vs_alloca_next + remaining_alloca_budget (fn_insts (reachable_fn fn)) s
Proof
  strip_tac >> irule step_inst_alloca_budget_le >>
  qexistsl [`C`, `fuel`, `inst`] >> simp[] >>
  strip_tac >> irule reachable_active_inst_mem >> simp[] >> metis_tac[]
QED

Theorem entry_after_phis[local]:
  enters_block fn t s /\ fn_entry_label fn = SOME t.vs_current_bb ==>
  fn_reachable fn s.vs_current_bb /\
  ?bb. entry_block fn = SOME bb /\ s.vs_current_bb = bb.bb_label /\
       s.vs_inst_idx = phi_prefix_length bb.bb_instructions
Proof
  strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by metis_tac[enters_block_current_bb] >>
  conj_tac >- metis_tac[fn_reachable_def, RTC_REFL] >>
  fs[enters_block_def, fn_entry_label_def, entry_block_def, lookup_block_def] >>
  Cases_on `fn.fn_blocks` >> gvs[lookup_block_def, FIND_thm]
QED

Theorem raw_reachable_entry_alloca_budget[local]:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
  EVERY wf_function C.ctx_functions ==>
  MEM fn C.ctx_functions /\ fn_reachable fn s.vs_current_bb /\
  ?entry_inst es bb.
    raw_reachable vs C fn entry_inst es /\ entry_block fn = SOME bb /\
    es.vs_current_bb = bb.bb_label /\
    es.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    s.vs_alloca_next + remaining_alloca_budget (fn_insts (reachable_fn fn)) s <=
      es.vs_alloca_next +
        SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA)
                                      (fn_insts (reachable_fn fn))))
Proof
  ho_match_mp_tac raw_reachable_strongind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >- (rename1 `active_inst fn i es` >>
      imp_res_tac lookup_function_MEM >>
      drule entry_after_phis >> simp[] >> strip_tac >>
      simp[] >> qexistsl_tac [`i`, `es`] >>
      simp[] >> conj_tac >- metis_tac[raw_reachable_entry] >>
      metis_tac[ADD_COMM, LE_ADD_LCANCEL, remaining_alloca_budget_le])
  >- (first_x_assum drule >> strip_tac >>
      drule_all step_preserves_control_flow >> strip_tac >>
      drule_all reachable_alloca_budget_step >> strip_tac >>
      simp[] >> qexistsl_tac [`entry_inst`, `es`] >>
      simp[remaining_alloca_budget_def] >>
      fs[remaining_alloca_budget_def] >> decide_tac)
  >- (first_x_assum drule >> strip_tac >>
      `wf_function fn` by fs[EVERY_MEM] >>
      drule_all active_terminator_cfg_transition >> strip_tac >>
      drule_all reachable_alloca_budget_step >> strip_tac >>
      drule enters_block_alloca_fields >> strip_tac >>
      `remaining_alloca_budget (fn_insts (reachable_fn fn)) s'' =
       remaining_alloca_budget (fn_insts (reachable_fn fn)) s'` by
        (irule remaining_alloca_budget_domain_cong >> simp[]) >>
      simp[] >> conj_tac >- metis_tac[fn_reachable_step] >>
      qexistsl_tac [`entry_inst`, `es`] >> simp[] >> decide_tac)
  >> rename1 `setup_callee callee args s = SOME cs` >>
  imp_res_tac lookup_function_MEM >>
  `fn_entry_label callee = SOME cs.vs_current_bb` by
    (fs[setup_callee_def, fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
     gvs[]) >>
  drule_all entry_after_phis >> strip_tac >>
  rename1 `active_inst callee ci ce` >>
  simp[] >> qexistsl_tac [`ci`, `ce`] >>
  simp[] >> conj_tac >- metis_tac[raw_reachable_callee] >>
  metis_tac[ADD_COMM, LE_ADD_LCANCEL, remaining_alloca_budget_le]
QED

Theorem inlined_alloca_budget_at_state[local]:
  EVERY wf_function C.ctx_functions /\ inlined_allocas_fit vs C /\
  raw_reachable vs C fn inst s ==>
  fn_reachable fn s.vs_current_bb /\
  s.vs_alloca_next + remaining_alloca_budget (fn_insts (reachable_fn fn)) s +
    32 * ctx_dload_count C < dimword (:256) /\
  (ctx_has_dalloca C ==>
   s.vs_alloca_next + remaining_alloca_budget (fn_insts (reachable_fn fn)) s +
     32 * ctx_dload_count C <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >> drule_all raw_reachable_entry_alloca_budget >> strip_tac >>
  fs[inlined_allocas_fit_def, LET_THM] >> first_x_assum drule_all >>
  rw[] >> fs[] >> decide_tac
QED

Theorem raw_reachable_inliner_root_entry[local]:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
  ?root first t bb.
    raw_reachable vs C root first t /\ entry_block root = SOME bb /\
    t.vs_current_bb = bb.bb_label /\
    t.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    t.vs_alloca_next = vs.vs_alloca_next
Proof
  ho_match_mp_tac raw_reachable_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rename1 `active_inst fn inst t` >>
      drule enters_block_alloca_fields >> simp[] >> strip_tac >>
      drule entry_after_phis >> simp[] >> strip_tac >>
      qexistsl_tac [`fn`, `inst`, `t`, `bb`] >> simp[] >>
      metis_tac[raw_reachable_entry]) >>
  metis_tac[]
QED

Theorem inlined_allocas_fit_frames_fit:
  EVERY wf_function C.ctx_functions /\ inlined_allocas_fit vs C ==>
  inlined_frames_fit vs C
Proof
  rewrite_tac[inlined_frames_fit_def] >> strip_tac >> conj_tac
  >- (rw[] >>
      drule_all inlined_alloca_budget_at_state >> strip_tac >>
      drule raw_reachable_active >> strip_tac >>
      `MEM inst (fn_insts (reachable_fn fn))` by
        (irule reachable_active_inst_mem >> simp[] >> metis_tac[]) >>
      `inst.inst_id NOTIN FDOM s.vs_allocas` by fs[FLOOKUP_DEF] >>
      drule_all_then assume_tac remaining_alloca_budget_member >>
      res_tac >> decide_tac) >>
  strip_tac >> drule raw_reachable_inliner_root_entry >> strip_tac >>
  fs[inlined_allocas_fit_def, LET_THM] >> first_x_assum drule_all >>
  rw[] >> fs[] >> decide_tac
QED

Theorem inliner_site_inv_stage_inv_static_at:
  inliner_site_inv_at shape D C vs ist /\ inlined_allocas_fit vs C /\
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254) C vs ==>
  inliner_stage_inv_at shape D C vs
Proof
  strip_tac >> drule inliner_site_inv_wf_at >> strip_tac >>
  fs[inliner_site_inv_at_def] >>
  `mem_inv dload_headroom_ok C vs` by
    (fs[mem_inv_raw_reachable] >>
     rpt gen_tac >> strip_tac >> simp[dload_headroom_ok_def] >>
     conj_tac >- metis_tac[] >>
     strip_tac >>
     drule_all inlined_alloca_budget_at_state >> strip_tac >>
     drule raw_reachable_initial_fmp >> strip_tac >>
     fs[ctx_has_dalloca_def] >> res_tac >> decide_tac) >>
  simp[inliner_stage_inv_at_def, o1_src_inv_def] >> metis_tac[]
QED

Theorem inliner_site_inv_stage_inv_static:
  inliner_site_inv D C vs ist /\ inlined_allocas_fit vs C /\
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254) C vs ==>
  inliner_stage_inv D C vs
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_site_inv_at_o1, inliner_stage_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_site_inv_stage_inv_static_at))
QED

Theorem inliner_site_inv_stage_inv:
  inliner_site_inv D C vs ist /\ inlined_allocas_fit vs C /\
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
    (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C vs ==>
  inliner_stage_inv D C vs
Proof
  strip_tac >> irule inliner_site_inv_stage_inv_static >>
  fs[mem_inv_raw_reachable] >> metis_tac[]
QED
