Theory functionInlinerSiteReachOperands
Ancestors
  o2FunctionInlinerContract o2PassContract o2UnitShapeProps
  words contextActiveInstProps
  lowerDloadSafetyValues o1LowerDloadJointScalar lowerDloadPtrForward[qualified,ignore_grammar]
  functionInlinerSiteReachSync simplifyCfgAvailability simplifyCfgFramePrefixes
  frameRawProjection o1LowerDloadJointCompare frameRelocationGuardedValues
  contextCodegenRelProps fnFrameBoundaryEntryParams cfgNormSupplySim
  o1ContractSimplifyCfgSrcFrame simplifyCfgFragments o1LowerDloadOccurrence
  functionInlinerContract functionInlinerSiteRel functionInlinerSiteRun
  functionInlinerSiteStep functionInlinerSiteGuard o1PassContract
  ptrDiscipline finite_map pred_set list rich_list option pair arithmetic
  venomWf venomInst venomState venomExecSemantics contextCodegenRel
  o1LowerDloadJointRelation lowerDloadPtrRawReachable unitShapeDefs
  functionInlinerDefs functionInlinerSiteLayout string callLayoutDefs
  unitTransformDefs venomExecProofs venomInstProofs contextRawReachable functionInlinerOrigin
  ctxLookupAgree ctxLookupAgreeHelpers allocaFrontierBound stackPlanTypes
  functionInlinerSiteCall functionInlinerSiteShape pointerConfinedDefs memSafeRun

Theorem mapped_operand_taint_ok:
  taint_ok fn tn inst s ==>
  ti.inst_operands = MAP (ren : operand -> operand) inst.inst_operands ==>
  inst.inst_opcode = ti.inst_opcode /\
  (!op. MEM op inst.inst_operands ==> op_taint ttn (ren op) SUBSET op_taint tn op) /\
  (!b. inst.inst_opcode = MUL /\ MEM b inst.inst_operands /\ op_taint tn b = {} ==>
       eval_operand (ren b) t = eval_operand b s) /\
  MEM top ti.inst_operands /\ op_taint ttn top <> {} ==>
  ti.inst_opcode = ASSIGN \/
  (ti.inst_opcode = MUL /\
   ?b. (ti.inst_operands = [top; b] \/ ti.inst_operands = [b; top]) /\
       op_taint ttn b = {} /\
       (eval_operand b t = SOME 0w \/ eval_operand b t = SOME 1w)) \/
  ((ti.inst_opcode = SHL \/ ti.inst_opcode = SHR \/ ti.inst_opcode = SAR) /\
   ?n. ti.inst_operands = [n; top] /\ op_taint ttn n = {}) \/
  ((ti.inst_opcode = MSTORE \/ ti.inst_opcode = SSTORE \/
    ti.inst_opcode = TSTORE \/ ti.inst_opcode = ISTORE) /\
   ?a. ti.inst_operands = [a; top] /\ op_taint ttn a = {})
Proof
  ntac 2 disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[MEM_MAP, taint_ok_def] >>
  rename1 `MEM op inst.inst_operands` >>
  `op_taint tn op <> {}` by metis_tac[SUBSET_EMPTY] >>
  qpat_x_assum `!a. MEM a inst.inst_operands /\ op_taint tn a <> {} ==> _`
    (qspec_then `op` mp_tac) >> simp[] >>
  strip_tac >> gvs[SUBSET_EMPTY] >> metis_tac[SUBSET_EMPTY]
QED

Theorem branch_operand_untainted:
  taint_ok fn tn inst s ==> inst.inst_opcode = ti.inst_opcode ==>
  MEM ti.inst_opcode [JNZ; DJMP] /\
  (!u. MEM (Var u) ti.inst_operands ==>
       ?v. MEM (Var v) inst.inst_operands /\ op_taint ttn (Var u) SUBSET op_taint tn (Var v)) /\
  MEM top ti.inst_operands ==> op_taint ttn top = {}
Proof
  ntac 2 disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `top` >> simp[op_taint_def] >>
  rename1 `MEM (Var u) ti.inst_operands` >>
  qpat_assum `!u. MEM (Var u) ti.inst_operands ==> _` drule >> strip_tac >>
  `op_taint tn (Var v) = {}` by
    (qpat_x_assum `taint_ok fn tn inst s` mp_tac >>
     Cases_on `ti.inst_opcode = JNZ` >> fs[taint_ok_def, MEM] >> metis_tac[]) >>
  fs[SUBSET_EMPTY, op_taint_def]
QED

Theorem raw_prefix_non_phi:
  wf_function fn /\ raw_reachable vs C fn inst s ==> inst.inst_opcode <> PHI
Proof
  simp[Once raw_reachable_cases] >>
  disch_then strip_assume_tac
  >- metis_tac[entered_active_non_phi]
  >- (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
      imp_res_tac active_inst_block_lookup >>
      drule_all step_preserves_control_flow >> strip_tac >>
      drule_then assume_tac step_inst_ok_imp_not_phi >>
      gvs[get_instruction_def, AllCaseEqs()] >>
      `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
      fs[bb_well_formed_def] >> metis_tac[prim_recTheory.LESS_SUC_REFL])
  >- metis_tac[entered_active_non_phi] >>
  metis_tac[entered_active_non_phi]
QED

Theorem inl_reach_aligned_source:
  inliner_guarded_site_inv D C vs ist /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state
Proof
  strip_tac >>
  drule inliner_guarded_shape_ptr >> strip_tac >>
  fs[inl_reach_aligned_def, inl_reach_guarded_def] >>
  metis_tac[guarded_frame_reachable_plain]
QED

Theorem aligned_source_cursor[local]:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  MEM fn (reachable_ctx C).ctx_functions /\ wf_function fn /\ i.inst_opcode <> PHI /\
  (!v. MEM (Var v) i.inst_operands ==> v IN FDOM s.vs_vars)
Proof
  strip_tac >>
  drule_all inl_reach_source_shape >> strip_tac >>
  drule_all inl_reach_source_cursor >> strip_tac >>
  simp[] >> rpt strip_tac >>
  `IS_SOME (lookup_var v s)` by metis_tac[] >>
  Cases_on `v IN FDOM s.vs_vars` >> gvs[lookup_var_def, FLOOKUP_DEF]
QED

Theorem aligned_clean_operand:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ ~retpc_var f.if_fn v) /\
  op_prov f.if_prov op = NONE /\ op_taint tn op = {} ==>
  eval_operand (inl_map_operand f.if_var op) t = eval_operand op f.if_state
Proof
  strip_tac >>
  `op_prov f.if_occ op = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
     Cases_on `op_prov f.if_occ op` >> simp[occurrence_param_ok_def]) >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  Cases_on `op` >> fs[inl_map_operand_def, eval_operand_def] >>
  rename1 `Var v` >>
  `?x. lookup_var v f.if_state = SOME x` by fs[lookup_var_def, FLOOKUP_DEF] >>
  drule_at (Pat `inl_vars_agree _ _ _ _`) inl_eval_operand >>
  disch_then (qspecl_then [`x`, `tn`, `Var v`] mp_tac) >>
  simp[eval_operand_def, inl_value_agree_def] >>
  fs[op_prov_def, op_taint_def] >> metis_tac[word_agree_except_empty]
QED

Theorem aligned_operand_ghost[local]:
  inl_reach_frame_ghost sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> v IN FDOM f.if_state.vs_vars) ==>
  op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op /\
  inl_reach_prov sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
    (op_prov tG (inl_map_operand f.if_var op))
Proof
  strip_tac >>
  irule inl_reach_live_operand >> simp[] >>
  qexists_tac `{}:string set` >>
  fs[inl_reach_frame_ghost_def, inl_reach_live_ghost_def]
QED

(* The per-cursor syntax contract permits synthesized ASSIGN and JMP,
   and ignores label renaming only when following variable operands. *)
Definition aligned_inst_fields_def:
  aligned_inst_fields ren i j <=>
    (~MEM j.inst_opcode [ASSIGN; JMP; PHI] ==> i.inst_opcode = j.inst_opcode) /\
    (!u. MEM (Var u) j.inst_operands /\ j.inst_opcode <> ASSIGN ==>
         ?v. MEM (Var v) i.inst_operands /\ ren v = u) /\
    (~MEM j.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
         inl_operands_mapped ren i j)
End

Theorem aligned_fields_mapped[local]:
  i.inst_opcode = j.inst_opcode /\ inl_operands_mapped ren i j ==>
  aligned_inst_fields ren i j
Proof
  simp[aligned_inst_fields_def, inl_operands_mapped_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM op i.inst_operands` >>
  Cases_on `op` >> gvs[inl_map_operand_def] >> metis_tac[]
QED

Theorem aligned_fields_id[local]:
  aligned_inst_fields I i i
Proof
  irule aligned_fields_mapped >>
  `inl_map_operand I = I` by simp[inl_map_operand_id] >>
  simp[inl_operands_mapped_def, MAP_ID]
QED

Theorem aligned_fields_cloned[local]:
  inline_inst_fields j = inline_inst_fields (clone_instruction p labs i) /\
  (~MEM i.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
    MAP (clone_operand p labs) i.inst_operands = MAP (inl_map_operand (STRCAT p)) i.inst_operands) ==>
  aligned_inst_fields (STRCAT p) i j
Proof
  simp[inline_inst_fields_def, clone_instruction_def, aligned_inst_fields_def,
       inl_operands_mapped_def] >> strip_tac >> simp[inline_da_clone_operand_var] >> metis_tac[]
QED

Triviality aligned_fields_cloned_invoke_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  active_inst fn i s /\ i.inst_opcode = INVOKE ==>
  MAP (clone_operand p (fn_labels fn)) i.inst_operands =
  MAP (inl_map_operand (STRCAT p)) i.inst_operands
Proof
  strip_tac >> `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  drule_all inliner_root_invoke_at >> strip_tac >>
  `inst_shape_ok_at shape i` by
    (mp_tac (Q.INST [`fn` |-> `fn`] (SPEC_ALL inliner_reachable_fn_shape_at)) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     Cases_on `shape` >>
     fs[o1_fn_shape_def, o1_fn_shape_at_def, fn_shape_ok_def, fn_shape_ok_at_components, EVERY_MEM]) >>
  drule_all inst_shape_ok_at_invoke_args >> strip_tac >>
  `~MEM callee.fn_name (fn_labels fn)` by
    (drule_all_then ACCEPT_TAC inliner_reachable_call_target_external_at) >>
  irule inl_clone_unrenamed_label_operands >> fs[EVERY_MEM, MEM] >>
  metis_tac[is_label_operand_def]
QED

Theorem aligned_caller_fields[local]:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  active_inst site.site_caller i s /\ i.inst_opcode <> PHI /\
  inl_caller_pc site.site_block.bb_label site.site_index site.site_return s t /\
  active_inst site.site_target j t ==>
  aligned_inst_fields I i j
Proof
  strip_tac >> drule_all inl_site_caller_fetch_at >>
  Cases_on `s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index` >>
  simp[] >> strip_tac >> gvs[aligned_inst_fields_def, aligned_fields_id]
QED

Theorem aligned_clone_head[local]:
  inl_site_layout C C' id ist ist' site /\
  lookup_block t0.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
  get_instruction cb t0.vs_inst_idx = SOME i /\ inl_clone_pc site.site_prefix t0 t /\
  active_inst site.site_target j t ==>
  ?ix call.
    get_instruction site.site_block site.site_index = SOME call /\
    ?tail. MAP inline_inst_fields
       (FST (rewrite_inline_inst (rotate_invoke_ops call.inst_operands) call.inst_outputs
         site.site_return (clone_instruction site.site_prefix (fn_labels site.site_callee) i) ix)) =
       inline_inst_fields j :: tail
Proof
  strip_tac >>
  `wf_function site.site_callee /\ wf_function site.site_target` by
    fs[inl_site_layout_def, LET_THM] >>
  `bb_well_formed cb /\ MEM t0.vs_current_bb (fn_labels site.site_callee)` by
    metis_tac[lookup_block_label, lookup_block_MEM, wf_function_def, fn_labels_def, MEM_MAP] >>
  `?call. get_instruction site.site_block site.site_index = SOME call /\
     call.inst_opcode = INVOKE /\
     EL site.site_index site.site_block.bb_instructions = call` by
    (fs[inl_site_layout_def, LET_THM] >> gvs[get_instruction_def, AllCaseEqs()]) >>
  qabbrev_tac `args = rotate_invoke_ops call.inst_operands` >>
  qabbrev_tac `cl = clone_instruction site.site_prefix (fn_labels site.site_callee) i` >>
  qabbrev_tac `ix = SND (rewrite_inline_insts args call.inst_outputs site.site_return
    (MAP (clone_instruction site.site_prefix (fn_labels site.site_callee))
      (TAKE t0.vs_inst_idx cb.bb_instructions)) 0)` >>
  qabbrev_tac `w = rewrite_inline_inst args call.inst_outputs site.site_return cl ix` >>
  `FST w <> []` by
    (simp[Abbr `w`, rewrite_inline_inst_def, LET_THM] >>
     rpt (COND_CASES_TAC >> simp[])) >>
  `?tb tail. lookup_block t.vs_current_bb site.site_target.fn_blocks = SOME tb /\
     MAP inline_inst_fields (DROP t.vs_inst_idx tb.bb_instructions) =
       MAP inline_inst_fields (FST w ++ tail)` by
    (qpat_assum `inl_clone_pc _ _ _` (strip_assume_tac o REWRITE_RULE[inl_clone_pc_def]) >>
     asm_rewrite_tac[] >>
     unabbrev_all_tac >>
     qpat_assum `inl_site_layout C C' id ist ist' site`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     `site.site_index < LENGTH site.site_block.bb_instructions` by decide_tac >>
     `~MEM (STRCAT site.site_prefix t0.vs_current_bb) (fn_labels site.site_caller) /\
      STRCAT site.site_prefix t0.vs_current_bb <> site.site_return` by metis_tac[] >>
     `(EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by simp[] >>
     drule_all inl_site_clone_rewrite >>
     simp[LET_THM] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels site.site_target)` by fs[wf_function_def] >>
  `get_instruction tb t.vs_inst_idx = SOME j` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  `DROP t.vs_inst_idx tb.bb_instructions = j :: DROP (SUC t.vs_inst_idx) tb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs(), DROP_CONS_EL] >>
  `?tail1. MAP inline_inst_fields (FST w) = inline_inst_fields j :: tail1` by
    (Cases_on `FST w` >> fs[]) >>
  qexistsl_tac [`ix`, `call`] >> unabbrev_all_tac >> simp[]
QED

Triviality aligned_clone_kept_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  active_inst fn i s /\
  inline_inst_fields (clone_instruction p (fn_labels fn) i) = inline_inst_fields j ==>
  aligned_inst_fields (STRCAT p) i j
Proof
  strip_tac >> irule aligned_fields_cloned >> qexists_tac `fn_labels fn` >>
  simp[] >> strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (irule aligned_fields_cloned_invoke_at >> metis_tac[]) >>
  irule inl_clone_unrenamed_label_operands >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `~MEM i.inst_opcode [DJMP;JMP;JNZ;PHI;INVOKE]` by simp[MEM] >>
  drule_all inline_source_value_label_at >> simp[]
QED

Triviality aligned_clone_fields_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  active_inst site.site_callee i s /\ i.inst_opcode <> PHI /\
  inl_clone_pc site.site_prefix s t /\ active_inst site.site_target j t ==>
  aligned_inst_fields (STRCAT site.site_prefix) i j
Proof
  strip_tac >>
  `wf_function site.site_callee /\ MEM site.site_callee (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `ALL_DISTINCT (fn_labels site.site_callee)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  drule_all aligned_clone_head >> strip_tac >>
  `!p labs. (clone_instruction p labs i).inst_opcode = i.inst_opcode` by
    simp[clone_instruction_def] >>
  qpat_x_assum `MAP inline_inst_fields (FST _) = _` mp_tac >>
  simp[rewrite_inline_inst_def, LET_THM] >>
  Cases_on `is_param_opcode i.inst_opcode` >> simp[]
  >- (COND_CASES_TAC >> simp[]
      >- (simp[inline_inst_fields_def, aligned_inst_fields_def] >>
          simp[clone_instruction_def]) >>
      strip_tac >> metis_tac[aligned_clone_kept_at])
  >> Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP` >> simp[]
  >- (Cases_on `FILTER (\op. ~is_label_op op)
        (TAKE (LENGTH (clone_instruction site.site_prefix (fn_labels site.site_callee) i).inst_operands - 1)
          (clone_instruction site.site_prefix (fn_labels site.site_callee) i).inst_operands)` >>
      simp[inline_inst_fields_def, aligned_inst_fields_def, indexedListsTheory.MAPi_def,
           clone_instruction_def] >> strip_tac >>
      qpat_x_assum `[Label _] = j.inst_operands` (simp o single o SYM)) >>
  strip_tac >> metis_tac[aligned_clone_kept_at]
QED

Theorem inl_reach_position_cases_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  active_inst a.ia_fn j a.ia_state ==>
  (fs = [] /\ f.if_fn = site.site_caller /\ f.if_var = I /\
   fn_entry_label site.site_callee = SOME site.site_callee.fn_name /\
   inl_caller_pc site.site_block.bb_label site.site_index site.site_return
     f.if_state a.ia_state /\ active_inst site.site_target j a.ia_state) \/
  (fs = [] /\ f.if_fn <> site.site_caller /\ f.if_var = I /\ i = j) \/
  (fs <> [] /\ f.if_fn = site.site_callee /\ f.if_var = STRCAT site.site_prefix /\
   inl_clone_pc site.site_prefix f.if_state a.ia_state /\
   active_inst site.site_target j a.ia_state)
Proof
  strip_tac >> Cases_on `fs` >> gvs[inl_site_frame_position_def] >>
  Cases_on `f.if_fn = site.site_caller` >> gvs[]
  >- (`MEM site.site_callee (reachable_ctx C).ctx_functions` by
        fs[inl_site_layout_def, LET_THM] >>
      drule_all inliner_reachable_fn_shape_at >>
      Cases_on `shape` >>
      simp[o1_fn_shape_def, o1_fn_shape_at_def, fn_shape_ok_def, fn_shape_ok_at_components]) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  metis_tac[active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_reach_position_cases:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  active_inst a.ia_fn j a.ia_state ==>
  (fs = [] /\ f.if_fn = site.site_caller /\ f.if_var = I /\
   fn_entry_label site.site_callee = SOME site.site_callee.fn_name /\
   inl_caller_pc site.site_block.bb_label site.site_index site.site_return
     f.if_state a.ia_state /\ active_inst site.site_target j a.ia_state) \/
  (fs = [] /\ f.if_fn <> site.site_caller /\ f.if_var = I /\ i = j) \/
  (fs <> [] /\ f.if_fn = site.site_callee /\ f.if_var = STRCAT site.site_prefix /\
   inl_clone_pc site.site_prefix f.if_state a.ia_state /\
   active_inst site.site_target j a.ia_state)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_position_cases_at))
QED

Theorem aligned_position_fields_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> PHI /\
  active_inst a.ia_fn j a.ia_state ==>
  aligned_inst_fields f.if_var i j
Proof
  strip_tac >> drule_all inl_reach_position_cases_at >> strip_tac >> gvs[]
  >- metis_tac[aligned_caller_fields]
  >- simp[aligned_fields_id]
  >> metis_tac[aligned_clone_fields_at]
QED

Theorem aligned_position_fields:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> PHI /\
  active_inst a.ia_fn j a.ia_state ==>
  aligned_inst_fields f.if_var i j
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] aligned_position_fields_at))
QED

Theorem inl_reach_aligned_operands:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  guarded_frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state /\
    active_inst s.rc_fn s.rc_inst s.rc_state /\ active_inst t.rc_fn t.rc_inst t.rc_state /\
    w.rw_frame.if_fn = s.rc_fn /\ w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_prov = s.rc_prov /\ w.rw_frame.if_tvar = s.rc_taint.t_var /\
    inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) (w.rw_frame::w.rw_coframes) t.rc_state /\
    s.rc_state.vs_alloca_next <= t.rc_state.vs_alloca_next /\
    t.rc_taint.t_stor SUBSET s.rc_taint.t_stor /\ t.rc_taint.t_trans SUBSET s.rc_taint.t_trans /\ t.rc_taint.t_imm SUBSET s.rc_taint.t_imm /\
    (~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI] ==> s.rc_inst.inst_opcode = t.rc_inst.inst_opcode) /\
    (!u. MEM (Var u) t.rc_inst.inst_operands /\ t.rc_inst.inst_opcode <> ASSIGN ==>
         ?v. MEM (Var v) s.rc_inst.inst_operands /\ w.rw_frame.if_var v = u /\
             op_taint t.rc_taint (Var u) SUBSET op_taint s.rc_taint (Var v)) /\
    (~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
      t.rc_inst.inst_operands = MAP (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op) s.rc_inst.inst_operands /\
      !op top. MEM op s.rc_inst.inst_operands /\ top = (case op of Var v => Var (w.rw_frame.if_var v) | _ => op) ==>
        op_taint t.rc_taint top SUBSET op_taint s.rc_taint op /\
        (case op_prov s.rc_prov op of
           NONE => op_prov t.rc_prov top = NONE
         | SOME (b,z) => ?b'. op_prov t.rc_prov top = SOME (b',z) /\
             (case op_prov w.rw_frame.if_occ op of
                SOME a => FLOOKUP w.rw_sites a = SOME (b,b',z)
              | NONE => FLOOKUP w.rw_dyn (b,z) = SOME b' \/ z = 0)) /\
        (op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
         (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
         eval_operand top t.rc_state = eval_operand op s.rc_state)) /\
    (!u v b z. MEM (Var u) s.rc_inst.inst_operands /\ MEM (Var v) s.rc_inst.inst_operands /\
       op_prov s.rc_prov (Var u) = SOME (b,z) /\ op_prov s.rc_prov (Var v) = SOME (b,z) /\
       0 < z /\ MEM t.rc_inst.inst_opcode [LT; GT; EQ] ==>
       op_prov t.rc_prov (Var (w.rw_frame.if_var u)) = op_prov t.rc_prov (Var (w.rw_frame.if_var v)))
Proof
  simp[LET_THM] >> strip_tac >>
  gvs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def,
      inl_site_boundary_def, inl_reach_shared_taint_def] >>
  `frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state` by
    metis_tac[occ_frame_reachable_projection] >>
  drule_all aligned_source_cursor >> strip_tac >>
  `aligned_inst_fields w.rw_frame.if_var s.rc_inst t.rc_inst` by
    metis_tac[aligned_position_fields] >>
  `s.rc_state.vs_alloca_next <= t.rc_state.vs_alloca_next` by
    metis_tac[inl_R_alloca_next] >>
  simp[] >>
  `!op. MEM op s.rc_inst.inst_operands ==>
    op_taint t.rc_taint (inl_map_operand w.rw_frame.if_var op) SUBSET op_taint s.rc_taint op /\
    inl_reach_prov w.rw_sites w.rw_dyn (op_prov w.rw_frame.if_occ op) (op_prov s.rc_prov op)
      (op_prov t.rc_prov (inl_map_operand w.rw_frame.if_var op))` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `w.rw_frame.if_prov = s.rc_prov`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     irule aligned_operand_ghost >> simp[] >> metis_tac[]) >>
  qpat_x_assum `aligned_inst_fields _ _ _`
    (strip_assume_tac o REWRITE_RULE [aligned_inst_fields_def]) >>
  simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `?v. MEM (Var v) s.rc_inst.inst_operands /\ w.rw_frame.if_var v = u` by
        metis_tac[] >>
      qexists_tac `v` >> gvs[] >>
      qpat_assum `!op. MEM op s.rc_inst.inst_operands ==> _`
        (qspec_then `Var v` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o CONJUNCT1) >>
      PURE_REWRITE_TAC [inl_map_operand_def] >> disch_then ACCEPT_TAC)
  >- (strip_tac >> conj_tac
      >- (fs[inl_operands_mapped_def] >> simp[inl_map_operand_fn]) >>
      rpt gen_tac >> strip_tac >>
      PURE_ONCE_REWRITE_TAC [GSYM inl_map_operand_case] >>
      qpat_assum `!op. MEM op s.rc_inst.inst_operands ==> _`
        (qspec_then `op` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [inl_reach_prov_def] >> strip_tac >>
      gvs[] >> strip_tac >>
      qpat_assum `w.rw_frame.if_state = s.rc_state`
        (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      irule aligned_clean_operand >> simp[] >>
      fs[occurrence_annotation_ok_def] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  qpat_assum `!op. MEM op s.rc_inst.inst_operands ==> _`
    (qspec_then `Var v` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o CONJUNCT2) >>
  qpat_assum `!op. MEM op s.rc_inst.inst_operands ==> _`
    (qspec_then `Var u` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o CONJUNCT2) >>
  PURE_REWRITE_TAC [inl_map_operand_def] >> rpt disch_tac >>
  metis_tac[aligned_prov_unique]
QED

Theorem inl_reach_aligned_value_pair:
  inl_reach_aligned vs C C' lo D site s t w /\
  (!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v) /\
  eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
  ?x. eval_operand a s.rc_state = SOME x /\
      inl_value_agree w.rw_sites w.rw_dyn
        (op_prov w.rw_occ a) (op_prov s.rc_prov a) (op_taint s.rc_taint a) x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
     (w.rw_frame::w.rw_coframes) t.rc_state /\
   w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_fn = s.rc_fn /\
   w.rw_frame.if_occ = w.rw_occ /\ w.rw_frame.if_prov = s.rc_prov /\
   w.rw_frame.if_tvar = s.rc_taint.t_var` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `s.rc_state.vs_labels = t.rc_state.vs_labels` by metis_tac[inl_R_vars_labels] >>
  `?x. eval_operand a s.rc_state = SOME x` by
    metis_tac[inl_mapped_eval_defined_back, IS_SOME_EXISTS] >>
  `eval_operand a w.rw_frame.if_state = SOME x /\
   (!v. a = Var v ==> ~retpc_var w.rw_frame.if_fn v)` by simp[] >>
  drule_all inl_eval_mapped_operand >> strip_tac >>
  qexists_tac `x` >> fs[] >> metis_tac[optionTheory.SOME_11]
QED

Theorem inl_reach_aligned_address:
  inl_reach_aligned vs C C' lo D site s t w /\
  (!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v) /\
  op_taint s.rc_taint a = {} /\
  eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
  ?x. eval_operand a s.rc_state = SOME x /\
      inl_value_agree w.rw_sites w.rw_dyn
        (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y
Proof
  strip_tac >> drule_all inl_reach_aligned_value_pair >> simp[]
QED

Theorem inl_reach_aligned_range_bytes:
  inl_reach_aligned vs C C' lo D site s t w /\
  access_ok lo s.rc_prov f s.rc_inst s.rc_state /\
  ~in_revert_forward f s.rc_state /\
  inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y /\
  (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
  io.iao_ofst = a /\
  MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    s.rc_inst s.rc_state) ==>
  !k mask. k < len /\ w2n x + k NOTIN mask ==>
    inl_memory_demand w.rw_sites w.rw_dyn lo mask (w2n x+k) (w2n y+k)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  rpt gen_tac >> strip_tac >> irule inl_ordinary_range_demands >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`w.rw_births`, `s.rc_prov`, `w.rw_occ`, `dyn_floor C vs`,
                `f`, `s.rc_inst`, `io`, `len`, `a`,
                `w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack`,
                `s.rc_state`, `t.rc_state`] >>
  Cases_on `writing` >> fs[ld_joint_geometry_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_reach_source_clean_operand:
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  ~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] /\
  (!v. ~retpc_use_ok i v) /\ ~is_pointer_preserving_op i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] ==>
  !op. MEM op i.inst_operands ==>
    op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var fn v) /\
    ((FILTER ($= op) i.inst_operands = [op] ==>
      !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
           io.iao_ofst <> op) ==> op_prov G op = NONE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rpt strip_tac
  >- (drule_all ld_numeric_operand_untainted >> simp[])
  >- metis_tac[ld_active_operand_non_retpc] >>
  metis_tac[inl_scalar_operand_provenance]
QED

Theorem inl_reach_halt_effect_clean_operand:
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  active_inst fn i s /\ wf_function fn /\ opaque_use_ok fn /\ taint_ok fn tn i s /\
  MEM i.inst_opcode [RETURN;SELFDESTRUCT;CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] ==>
  ~in_revert_forward fn s /\
  !op. MEM op i.inst_operands ==>
    op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var fn v) /\
    ((FILTER ($= op) i.inst_operands = [op] ==>
      !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
           io.iao_ofst <> op) ==> op_prov G op = NONE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
      drule_all active_inst_block_lookup >> strip_tac >>
      simp[in_revert_forward_def] >> rpt strip_tac >> gvs[] >>
      drule_all revert_forward_at_opcode >> fs[MEM]) >>
  `occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `(!v. ~retpc_use_ok i v) /\ ~is_pointer_preserving_op i.inst_opcode /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    fs[is_pointer_preserving_op_def, retpc_use_ok_def] >>
  drule inl_reach_source_clean_operand >> simp[] >> metis_tac[]
QED

Theorem inliner_cut_safe_window_active_opcode:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  inliner_cut_safe_window fn s ==>
  inst.inst_opcode = ASSIGN \/ inst.inst_opcode = REVERT
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  gvs[inliner_cut_safe_window_def] >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode >> simp[] >> metis_tac[]
QED

Theorem mapped_dload_offset:
  i.inst_opcode = j.inst_opcode /\ MAP f i.inst_operands = j.inst_operands /\
  ((j.inst_opcode = DLOAD /\ j.inst_operands = [top]) \/
   (j.inst_opcode = DLOADBYTES /\ ?dst sz. j.inst_operands = [dst;top;sz])) ==>
  ?op. MEM op i.inst_operands /\ top = f op /\
    ((i.inst_opcode = DLOAD /\ i.inst_operands = [op]) \/
     (i.inst_opcode = DLOADBYTES /\ ?dst sz. i.inst_operands = [dst;op;sz]))
Proof
  strip_tac >> gvs[MAP_EQ_CONS] >> metis_tac[]
QED
