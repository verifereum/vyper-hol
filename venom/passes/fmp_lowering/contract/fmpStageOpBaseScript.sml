(*
 * The facts every step of FmpLowering's stage simulation starts from: what
 * row 3 says of the active function and instruction, and how the stage
 * relation relates an instruction's operands, and what the relation's
 * lowering witness is pinned to.
 *
 * TOP-LEVEL:
 *   fmp_stage_frame_facts - row 3's facts at a frame_reachable point
 *   fmp_stage_prov_support - only syntactic pointers carry provenance
 *   fmp_stage_operand     - an operand's source and target values
 *   fmp_stage_witness_pin - the relation's lowering witness agrees with C's
 *                           entry, and its runner is no source output
 *)
Theory fmpStageOpBase
Ancestors
  concretizePtrOperationalOpcodes
  fmpStageFocus fmpStageRel ptrStaticDiscipline ptrDiscipline o1PassContract
  fmpStepBridge fmpLowerDefs fmpWfDefs livenessProofs cfgHelpers pred_set
  contextCodegenRel venomExecSemantics venomInst list
  fmpStageOpBaseRoot fmpStageOpBaseActual o1LowerDloadGhost finite_map
  fmpRestoreErase fmpRestoreEraseShape fmpRestoreErasePlan venomWf venomWfProps
  fmpStageControlLayout fmpRestoreEraseEntry fmpEntryRootPhase decodeStopReach[qualified]

Theorem o1_static_inv_fmp_input_clauses:
  o1_static_inv D C vs ==>
    (?eom. max_live_eom C = SOME eom /\ mem_inv (static_mem_ok eom) C vs /\
           (!entry out.
              C.ctx_entry = SOME entry /\ lookup_function entry C.ctx_functions = SOME out ==>
              (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
              (!stk PG G tn fn inst s bound.
                 frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
                   vs C stk PG G tn fn inst s /\
                 FLOOKUP out.fn_bb_eom
                   (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
                   SOME bound ==>
                 decode_stop G tn fn s \/ access_ok bound G fn inst s)) /\
           ?P. EVERY (fn_static_o2_ptr_ok P) C.ctx_functions /\
               !stk PG G tn fn inst s.
                 frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
                   vs C stk PG G tn fn inst s ==>
                 ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s) /\
    taint_within F D C vs /\ fmp_free_ctx C
Proof
  PURE_REWRITE_TAC[o1_static_inv_def] >> strip_tac >>
  conj_tac
  >- (qexists_tac `eom` >> asm_rewrite_tac[] >>
      qexists_tac `P` >> fs[EVERY_MEM] >> metis_tac[fn_static_ptr_ok_o2]) >>
  asm_rewrite_tac[]
QED

(* Why: o1_inv 3 and o1_ctx_shape hold of every function, and
   o1_static_inv's access_ok/taint_ok of every frame_reachable point, at
   the eom fmp_stage_ctx names. *)
Theorem fmp_stage_frame_facts:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
  o1_fn_shape C fn /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ((frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s) ==>
   access_ok eom G fn inst s /\ taint_ok fn tn inst s) /\
  ?P. EVERY (fn_static_o2_ptr_ok P) C.ctx_functions
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[concretizePtrOperationalOpcodesTheory.ptr_frame_context_membership] >>
  `MEM inst (fn_insts fn)` by
    (gvs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[MEM_EL]) >>
  `o1_static_inv D C vs` by fs[fmp_stage_ctx_def, o1_inv_def] >>
  drule o1_static_inv_fmp_input_clauses >> strip_tac >>
  gvs[fmp_stage_ctx_def, o1_inv_def, o1_ctx_shape_def,
      o1_pre_def, fmp_free_ctx_def, o1_fn_row_def, EVERY_MEM, ptr_state_ok_def] >>
  metis_tac[]
QED

Theorem frame_reachable_entry_frame:
  !vs C stk PG G tn fn inst s.
  frame_reachable F vs C stk PG G tn fn inst s ==>
  ?name. C.ctx_entry = SOME name /\
    lookup_function name C.ctx_functions =
      SOME (if stk = [] then fn else (LAST stk).cf_fn)
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >> rpt strip_tac >>
  gvs[] >> Cases_on `stk` >> gvs[LAST_DEF] >> metis_tac[]
QED

Theorem fmp_static_frame_access_ceiling:
  ((?eom. max_live_eom C = SOME eom /\ mem_inv (static_mem_ok eom) C vs /\
           (!entry out.
              C.ctx_entry = SOME entry /\ lookup_function entry C.ctx_functions = SOME out ==>
              (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
              (!stk PG G tn fn inst s bound.
                 frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
                   vs C stk PG G tn fn inst s /\
                 FLOOKUP out.fn_bb_eom
                   (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
                   SOME bound ==>
                 decode_stop G tn fn s \/ access_ok bound G fn inst s)) /\
           ?P. EVERY (fn_static_o2_ptr_ok P) C.ctx_functions /\
               !stk PG G tn fn inst s.
                 frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
                   vs C stk PG G tn fn inst s ==>
                 ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s) /\
    taint_within F D C vs /\ fmp_free_ctx C) /\
  max_live_eom C = SOME eom /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  (!seed. floor = SOME seed /\ seed < eom ==>
    ?ending. FLOOKUP (if stk = [] then fn else (LAST stk).cf_fn).fn_bb_eom
      (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
        SOME ending /\ ending <= seed) ==>
  decode_stop G tn fn s \/
  access_ok (fmp_memory_ceiling eom floor) G fn inst s
Proof
  strip_tac >> Cases_on `decode_stop G tn fn s` >> simp[] >>
  irule fmp_memory_ceiling_access >> conj_tac
  >~ [`access_ok eom G fn inst s`]
  >- (fs[ptr_state_ok_def] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!seed. floor = SOME seed /\ seed < eom ==> _`
    (qspec_then `seed` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  qexists_tac `ending` >> simp[] >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_entry_frame >> strip_tac >>
  metis_tac[]
QED

Theorem fmp_stage_frame_access_ceiling:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor ==>
  decode_stop G tn fn s \/
  access_ok (fmp_memory_ceiling eom floor) G fn inst s
Proof
  strip_tac >>
  `o1_static_inv D C vs` by fs[fmp_stage_ctx_def, o1_inv_def] >>
  drule_then assume_tac o1_static_inv_fmp_input_clauses >>
  mp_tac (Q.INST [`D` |-> `D`, `PG` |-> `PG`, `vs` |-> `vs`]
    fmp_static_frame_access_ceiling) >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     gvs[fmp_stage_ctx_def, o1_inv_def] >> rpt strip_tac >>
     qpat_x_assum `floor = SOME seed` SUBST_ALL_TAC >>
     drule fmp_locked_floor_entry_bound >> strip_tac >>
     drule fmp_entry_snapshot_source >> strip_tac >>
     Cases_on `stk = []` >> gvs[] >> metis_tac[]) >>
  simp[]
QED

Theorem fmp_stage_frame_point_rel:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  fmp_stage_point_rel inst D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts
Proof
  strip_tac >> irule fmp_stage_point_from_access >> simp[] >>
  metis_tac[fmp_stage_frame_access_ceiling]
QED

Theorem fmp_static_use_retained:
  fn_static_o2_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode <> SETFMP ==>
  ptr_use_static_o2_ok P (fn_pv P fn) inst
Proof
  simp[fn_static_o2_ptr_ok_def] >> rpt strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` assume_tac) >>
  metis_tac[]
QED

Theorem static_invoke_prov_positions[local]:
  ptr_use_static_o2_ok P (fn_pv P fn) inst /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\ FDOM G SUBSET fn_pv P fn ==>
  !k site. k < LENGTH (MAP (op_prov G) ops) /\
    EL k (MAP (op_prov G) ops) = SOME site ==> k IN P nm
Proof
  simp[ptr_use_static_o2_ok_def, ptr_addr_only_def] >> rpt strip_tac >> gvs[] >>
  gvs[EL_MAP] >>
  Cases_on `EL k ops` >> gvs[op_prov_def] >>
  `s IN fn_pv P fn` by (fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem frame_reachable_static_prov_support[local]:
  !vs C stk PG G tn fn inst s.
  frame_reachable F vs C stk PG G tn fn inst s ==>
  !P. EVERY (fn_static_o2_ptr_ok P) C.ctx_functions ==>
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
      irule step_prov_support >> simp[] >>
      gvs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
      metis_tac[MEM_EL])
  >- (rpt strip_tac >>
      first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
      metis_tac[entry_prov_support])
  >- (rpt strip_tac >>
      first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
      imp_res_tac venomInstTheory.lookup_function_MEM >> gvs[] >>
      `MEM inst (fn_insts fn)` by
        (gvs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
         metis_tac[MEM_EL]) >>
      `ptr_use_static_o2_ok P (fn_pv P fn) inst` by
        (irule fmp_static_use_retained >> fs[EVERY_MEM]) >>
      `fn'.fn_name = nm` by
        (fs[lookup_function_def] >> drule venomExecProofsTheory.FIND_P >> simp[]) >>
      drule static_invoke_prov_positions >> simp[] >>
      disch_then (qspecl_then [`G`, `k`, `site`] mp_tac) >> simp[]) >>
  rpt strip_tac >>
  first_x_assum (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  gvs[FDOM_DRESTRICT, SUBSET_DEF]
QED

(* Why: as frame_reachable_prov_support (o1LowerDloadGhost) for
   fn_ptr_ok: only syntactic pointers carry provenance, and a callee's
   pointer parameters are at positions its pointer roots name.  The static
   discipline keeps the INVOKE clause and affine_pointer_ops that proof
   uses. *)
Theorem fmp_stage_prov_support:
  !vs C stk PG G tn fn inst s.
  frame_reachable F vs C stk PG G tn fn inst s ==>
  !P. EVERY (fn_static_o2_ptr_ok P) C.ctx_functions ==>
  FDOM G SUBSET fn_pv P fn /\
  (!k site. k < LENGTH PG /\ EL k PG = SOME site ==> k IN P fn.fn_name) /\
  EVERY (\f. FDOM f.cf_prov SUBSET fn_pv P f.cf_fn /\
    (!k site. k < LENGTH f.cf_params /\ EL k f.cf_params = SOME site ==>
      k IN P f.cf_fn.fn_name)) stk
Proof
  rpt strip_tac >>
  drule frame_reachable_static_prov_support >>
  disch_then (qspec_then `P` mp_tac) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem stage_operand_live:
  wf_function fn /\ make_ssa_input_ok fn /\ active_inst fn inst s /\
  MEM (Var v) inst.inst_operands ==>
  MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)
Proof
  strip_tac >>
  `fn_reachable fn s.vs_current_bb` by
    (gvs[make_ssa_input_ok_def, cfgWfTheory.all_reachable_def, active_inst_def] >>
     metis_tac[]) >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[venomWfPropsTheory.fn_reachable_in_cfg_dfs_pre] >>
  gvs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >>
     gvs[venomWfTheory.wf_function_def, fn_labels_def]) >>
  drule live_vars_at_uses >> simp[] >>
  disch_then irule >> goal_assum (drule_at Any) >>
  simp[operand_var_in_inst_uses]
QED

Theorem fmp_operand_erased_live:
  wf_function fn /\ all_reachable fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ idx < LENGTH bb.bb_instructions /\
  inst = EL idx bb.bb_instructions /\ inst.inst_opcode <> SETFMP /\
  MEM (Var v) inst.inst_operands ==>
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    lbl (fmp_erased_index bb.bb_instructions idx))
Proof
  strip_tac >>
  `fn_reachable fn lbl` by
    (drule venomExecProofsTheory.lookup_block_MEM >>
     drule venomExecProofsTheory.lookup_block_label >>
     fs[cfgWfTheory.all_reachable_def] >> metis_tac[]) >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  `MEM lbl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (irule fn_reachable_in_cfg_dfs_pre >> simp[] >>
     fs[fn_reachable_def, fmp_strip_cfg]) >>
  qpat_x_assum `inst = EL _ _` SUBST_ALL_TAC >>
  drule_all fmp_erased_index_insts >> strip_tac >>
  drule operand_var_in_inst_uses >> strip_tac >>
  mp_tac (Q.SPECL [`strip_dalloca_restores fn`, `lbl`,
    `bb with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions`,
    `fmp_erased_index bb.bb_instructions idx`, `v`] live_vars_at_uses) >>
  simp[LET_THM, fmp_strip_lookup_block, fmp_erased_index_insts, operand_var_in_inst_uses]
QED

Theorem stage_operand_erased_live:
  wf_function fn /\ make_ssa_input_ok fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ idx < LENGTH bb.bb_instructions /\
  inst = EL idx bb.bb_instructions /\ inst.inst_opcode <> SETFMP /\
  MEM (Var v) inst.inst_operands ==>
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    lbl (fmp_erased_index bb.bb_instructions idx))
Proof
  simp[make_ssa_input_ok_def] >> metis_tac[fmp_operand_erased_live]
QED

Theorem fmp_frame_operand_at:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\
  MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  eval_operand op s = SOME x ==>
  ?y. eval_operand op t = SOME y /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
     irule venomExecProofsTheory.MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `fmp_env_rel sm fn
     (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
       (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
     G tn.t_var s t /\ s.vs_labels = t.vs_labels` by
    fs[fmp_frame_rel_at_def] >>
  qpat_x_assum `EL _ _ = inst` (SUBST_ALL_TAC o SYM) >>
  Cases_on `op` >>
  gvs[venomStateTheory.eval_operand_def, op_prov_def, op_taint_def,
      fmp_value_rel_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_def,
      word_agree_except_def] >>
  gvs[venomStateTheory.lookup_var_def] >>
  rename1 `FLOOKUP s.vs_vars v = SOME x` >>
  `MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))` by
    (irule fmp_operand_erased_live >> simp[]) >>
  qpat_assum `fmp_env_rel _ _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`v`, `x`] o REWRITE_RULE [fmp_env_rel_def]) >>
  simp[op_taint_def] >>
  strip_tac >> qexists_tac `y` >>
  gvs[fmp_value_rel_def,
      o1LowerDloadRelocationKernelTheory.ld_value_agree_def, word_agree_except_def]
QED

Theorem fmp_stage_operand_point:
  wf_function fn /\ make_ssa_input_ok fn /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\
  MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  eval_operand op s = SOME x ==>
  ?y. eval_operand op t = SOME y /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  strip_tac >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_rel_focus_iff, fmp_focus_rel_at_def]) >>
  fs[make_ssa_input_ok_def] >> drule_all fmp_frame_operand_at >> simp[]
QED

Theorem fmp_stage_operand:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\
  MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  eval_operand op s = SOME x ==>
  ?y. eval_operand op t = SOME y /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  fs[o1_fn_shape_def] >> drule_all fmp_stage_operand_point >> simp[]
QED

(* Why: fmp_frame_rel lets its lowering witness (infos, ctx, runner) be
   any that produce fn' from fn.  When the witness has a root, fn' is
   pinned to the actual lowering (ctx_pass_stage, whose observed context
   has C's entry): INITIAL_FMP and FMP_PARAM appear only as the root, the
   former only in the entry's lowering, and the root writes the runner,
   which is fresh for fn. *)
Theorem fmp_stage_witness_pin:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
  (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name) /\
  !i. MEM i (fn_insts fn) ==> ~MEM runner i.inst_outputs
Proof
  strip_tac >> reverse conj_tac
  >- (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
      simp[fmp_stage_lowered_def] >> rpt strip_tac >>
      fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
         venomFnScheduleRunnerTheory.list_subset_def] >>
      Cases_on `fresh_ir_var sp` >> gvs[] >>
      drule_all fmpStepSupplyTheory.fresh_ir_var_outside_function >>
      fs[fn_insts_def, fn_insts_blocks_MEM] >>
      metis_tac[irSupplyTheory.fn_ir_vars_member]) >>
  drule_all fmp_stage_actual_witness >> strip_tac >>
  imp_res_tac fmp_stage_lowered_root_fingerprint >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  `fn_is_context_entry ctx fn ==>
     ?labels. fmp_entry_root_blocks infos efn = SOME labels /\
              FILTER (\bb. MEM bb.bb_label labels) fn.fn_blocks <> []` by
    (strip_tac >>
     `?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
       (Cases_on `FLOOKUP infos fn.fn_name` >> fs[fmp_stage_root_def] >>
        rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
        Cases_on `info.fi_needs_fmp` >> gvs[fmp_stage_root_def]) >>
     `?labels. fmp_entry_root_blocks infos efn = SOME labels` by
       (mp_tac (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`,
          `fn` |-> `fn`, `fn'` |-> `fn'`] fmp_control_rewrite) >>
        simp[fmp_strip_context_entry, Abbr `efn`] >> metis_tac[]) >>
     `wf_function efn` by
       (fs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM, Abbr `efn`] >>
        metis_tac[o1_fn_shape_def, fmp_strip_wf_function]) >>
     `!P. FILTER P (cfg_analyze efn).cfg_dfs_pre <> [] ==>
          ?lbl. MEM lbl (FILTER P (cfg_analyze efn).cfg_dfs_pre) /\
                MEM lbl (fn_labels efn)` by
       (rpt strip_tac >>
        qexists_tac `HD (FILTER P (cfg_analyze efn).cfg_dfs_pre)` >>
        conj_asm1_tac >- simp[rich_listTheory.HEAD_MEM] >>
        irule dfAnalyzePropsTheory.cfg_dfs_pre_subset_fn_labels >>
        fs[MEM_FILTER]) >>
     `?lbl. MEM lbl labels /\ MEM lbl (fn_labels efn)` by
       (drule fmp_entry_roots_nonempty >> strip_tac >>
        Cases_on `efn.fn_blocks` >>
        qpat_x_assum `fmp_entry_root_blocks infos efn = SOME labels` mp_tac >>
        simp[fmp_entry_root_blocks_def, LET_THM, AllCaseEqs()] >> strip_tac >> gvs[]
        >- simp[fn_labels_def] >>
        first_x_assum irule >> simp[]) >>
     `fn_labels efn = fn_labels fn` by simp[Abbr `efn`, fmp_strip_fn_labels] >>
     qexists `labels` >>
     fs[fn_labels_def, MEM_MAP, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `fn_is_context_entry ctx fn` >>
  Cases_on `fn_is_context_entry ctx0 fn` >>
  Cases_on `fmp_stage_root infos0 ctx0 fn` >> gvs[MAP_EQ_CONS] >>
  Cases_on `fmp_entry_root_blocks infos0 efn` >> gvs[MAP_EQ_CONS] >>
  qpat_x_assum `[(FMP_PARAM,_)] = MAP _ _` (mp_tac o SYM) >>
  simp[MAP_EQ_CONS]
QED
