Theory functionInlinerSiteFitBlock
Ancestors
  functionInlinerSiteReplayReturnFrames contextActiveInstProps
  lowerDloadPtrPhi[qualified,ignore_grammar] venomInstProps[qualified,ignore_grammar]
  functionInlinerSiteFitBoundary functionInlinerSiteFitDynamic functionInlinerSiteFitHistory
  functionInlinerSiteFitAllocNext functionInlinerSiteFitVarSupport
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReachBranch frameCfgBoundary
  functionInlinerSiteGuard functionInlinerSiteInv functionInlinerContract
  functionInlinerSiteShape functionInlinerOrigin o2FunctionInlinerContract o2UnitShapeProps o2PassContract
  functionInlinerDefs functionInlinerSiteLayout functionInlinerPhiTransport unitShapeDefs unitTransformDefs
  pointerConfinedDefs memLocDefs frameRelocationGuardedValues cfgNormBase
  stackPlanTypes simplifyCfgFragments simplifyCfgStruct cfgTransform
  o1PassContract o1LowerDloadOccurrence o1LowerDloadJointScalar
  o1LowerDloadEntryFetch o1LowerDloadJointRelation
  frameExecutionPrefix frameRawProjection contextRawReachable contextCodegenRel
  contextCodegenRelProps lowerDloadPtrRawReachable basePtrProofs
  ptrDiscipline venomExecProofs venomExecProps venomWf venomExecSemantics
  venomInst venomState finite_map pred_set string list words

Theorem inl_fit_block_shape_at:
  inliner_shape_ok_at shape C /\ raw_reachable vs C fn i s ==>
  wf_function fn /\ opaque_use_ok fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  MEM fn (reachable_ctx C).ctx_functions /\
  EVERY (\j. inst_shape_ok_at shape j /\ inst_wf j /\
     (j.inst_opcode = PHI ==>
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) j.inst_operands))
    (fn_insts fn)
Proof
  strip_tac >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf_at] >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_all inliner_reachable_fn_shape_at >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at shape fn` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  fs[fn_shape_ok_at_components, fmpStepStructuralTheory.fn_inst_wf_fn_insts,
     inliner_phi_labels_closed_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inl_fit_block_shape:
  inliner_shape_ok C /\ raw_reachable vs C fn i s ==>
  wf_function fn /\ opaque_use_ok fn /\
  EVERY (\j. inst_shape_ok j /\ inst_wf j /\
     (j.inst_opcode = PHI ==>
      EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) j.inst_operands))
    (fn_insts fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] inl_fit_block_shape_at) >>
  simp[]
QED

Theorem inl_fit_branch_opcode:
  inst_shape_ok i /\ is_terminator i.inst_opcode /\ step_inst fuel C i s = OK sp ==>
  (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) /\
  inliner_allocation_fits vs C i s
Proof
  strip_tac >> drule_all step_inst_ok_terminator_jump >>
  fs[inst_shape_ok_def] >> strip_tac >>
  simp[inliner_allocation_fits_def, dalloca_no_wrap_def]
QED

Triviality inl_fit_branch_syntax:
  inst_shape_ok i /\ (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) /\
  step_inst_base i s = OK sp ==>
  (i.inst_opcode = JMP /\ ?l. i.inst_operands = [Label l] /\ sp = jump_to l s) \/
  (i.inst_opcode = JNZ /\ ?op l r x.
      i.inst_operands = [op; Label l; Label r] /\ ~is_label_operand op /\
      eval_operand op s = SOME x /\ sp = jump_to (if x <> 0w then l else r) s)
Proof
  strip_tac
  >- gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> strip_tac >>
  gvs[inst_shape_ok_def, label_positions_ok_def]
QED

(* Cloning renames only labels of this function; the selected destination
   is one of those labels, as witnessed by the actual source block entry. *)
Theorem inl_fit_branch_fetch_outputs:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
  ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  a.ia_inst.inst_operands = MAP
    (\op. case op of Label l => Label
       (if fs <> [] /\ MEM l (fn_labels f.if_fn) then STRCAT site.site_prefix l else l)
     | _ => inl_map_operand f.if_var op) i.inst_operands
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fs`
  >- (`a.ia_inst = i` by (drule_all inl_site_replay_retained_code >> simp[]) >>
      `f.if_var = I` by fs[inl_site_frame_position_def] >>
      `(\op. case op of Label l => Label l | _ => inl_map_operand I op) = I` by
        (simp[FUN_EQ_THM, inl_map_operand_id] >> Cases >> simp[]) >>
      simp[]) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  gvs[inl_site_frame_position_def] >>
  drule_all inl_site_layout_clone_inst >> strip_tac >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `a.ia_inst = j` by
    (fs[inl_clone_pc_def] >> metis_tac[active_inst_block_lookup, optionTheory.SOME_11]) >>
  fs[inline_inst_fields_def, clone_instruction_def] >>
  conj_tac >- (irule MAP_CONG >> simp[]) >>
  irule MAP_CONG >> simp[inl_clone_operand_case]
QED

Theorem inl_fit_branch_fetch:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
  ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\
  a.ia_inst.inst_operands = MAP
    (\op. case op of Label l => Label
       (if fs <> [] /\ MEM l (fn_labels f.if_fn) then STRCAT site.site_prefix l else l)
     | _ => inl_map_operand f.if_var op) i.inst_operands
Proof
  strip_tac >> drule_all inl_fit_branch_fetch_outputs >> simp[]
QED

Triviality inl_fit_branch_jump:
  inst_shape_ok i /\ (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) /\
  step_inst_base i f.if_state = OK sp /\
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (\op. case op of Label l => Label (rename l)
                              | _ => inl_map_operand f.if_var op) i.inst_operands /\
  (!op x. i.inst_opcode = JNZ /\ MEM op i.inst_operands /\
     eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) t = SOME x) /\
  inl_R lo D tn sites dyn ids (f::fs) t ==>
  ?l. sp = jump_to l f.if_state /\
      step_inst_base j t = OK (jump_to (rename l) t) /\
      inl_R lo D tn sites dyn ids ((f with if_state := sp)::fs) (jump_to (rename l) t) /\
      MEM l (get_successors i)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_fit_branch_syntax >> strip_tac
  >- (rename1 `i.inst_operands = [Label l]` >> qexists_tac `l` >>
      fs[step_inst_base_opcode_eqs, get_successors_def, is_terminator_def, get_label_def] >>
      metis_tac[inl_R_jump_to]) >>
  rename1 `i.inst_operands = [op; Label l; Label r]` >>
  rename1 `eval_operand op f.if_state = SOME x` >>
  `(case op of Label l => Label (rename l) | _ => inl_map_operand f.if_var op) =
   inl_map_operand f.if_var op` by (Cases_on `op` >> fs[is_label_operand_def]) >>
  `j.inst_operands = [inl_map_operand f.if_var op; Label (rename l); Label (rename r)]` by simp[] >>
  `eval_operand (inl_map_operand f.if_var op) t = SOME x` by simp[] >>
  qexists_tac `if x <> 0w then l else r` >>
  Cases_on `x = 0w` >> simp[step_inst_base_opcode_eqs, get_successors_def, is_terminator_def] >>
  (conj_tac >- metis_tac[inl_R_jump_to]) >>
  Cases_on `op` >> simp[get_label_def]
QED

(* Domain monotonicity includes old values and all successfully written
   phi destinations, even when a value has been overwritten. *)
Triviality inl_fit_phi_domain:
  !xs s t. eval_phis s xs = OK t ==>
  (!v. IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
  (!i v. MEM i (TAKE (phi_prefix_length xs) xs) /\ MEM v i.inst_outputs ==>
         IS_SOME (lookup_var v t))
Proof
  rpt strip_tac >> fs[lookup_var_def, FLOOKUP_DEF] >>
  metis_tac[eval_phis_vars_grow, eval_phis_outputs_in_fdom_mem, SUBSET_DEF]
QED

Triviality inl_fit_phi_prefix_len:
  MAP inline_inst_fields (TAKE (phi_prefix_length ys) ys) =
  MAP (inline_inst_fields o rewrite) (TAKE (phi_prefix_length xs) xs) ==>
  phi_prefix_length ys = phi_prefix_length xs
Proof
  disch_then (mp_tac o Q.AP_TERM `LENGTH`) >>
  simp[LENGTH_TAKE_EQ, phi_prefix_length_le]
QED

Triviality inl_fit_block_phi_available:
  MAP inline_inst_fields (TAKE (phi_prefix_length ys) ys) =
  MAP (inline_inst_fields o rewrite) (TAKE (phi_prefix_length xs) xs) /\
  (!i. (rewrite i).inst_outputs = MAP f.if_var i.inst_outputs) /\
  eval_phis s xs = OK sp /\ eval_phis t ys = OK tp /\
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  s.vs_labels = f.if_state.vs_labels /\ s.vs_vars = f.if_state.vs_vars ==>
  EVERY (\g. inl_available g.if_var g.if_state (tp with vs_inst_idx := k))
    ((f with <|if_state := sp with vs_inst_idx := j;
        if_occ := H; if_prov := G; if_tvar := tv|>)::fs)
Proof
  simp[] >> strip_tac >> conj_tac
  >- (`inl_available f.if_var s t` by fs[inl_available_def, lookup_var_def] >>
      `inl_available f.if_var sp tp` by
       (`MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length ys) ys) =
         MAP (\i. MAP f.if_var i.inst_outputs) (TAKE (phi_prefix_length xs) xs)` by
          (qpat_assum `MAP inline_inst_fields _ = _`
             (mp_tac o Q.AP_TERM `MAP (SND o SND)`) >>
           simp[MAP_MAP_o, combinTheory.o_DEF, inline_inst_fields_def]) >>
        metis_tac[inl_phis_available]) >>
      fs[inl_available_def, lookup_var_def]) >>
  fs[EVERY_MEM, inl_available_def, lookup_var_def] >>
  metis_tac[inl_fit_phi_domain, eval_phis_preserves_labels, lookup_var_def]
QED

Triviality inl_fit_block_jump_available:
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) ==>
  EVERY (\g. inl_available g.if_var g.if_state (jump_to lbl t)) (f::fs)
Proof
  simp[EVERY_MEM, inl_available_def, jump_to_def, lookup_var_def]
QED

Triviality inl_fit_block_return_edge:
  wf_function fn /\ lookup_block sb fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i /\ is_terminator i.inst_opcode /\
  SUC index < LENGTH bb.bb_instructions /\ MEM l (get_successors i) ==>
  index < k /\ MEM l (bb_succs <|bb_label := r;
      bb_instructions := DROP (SUC index) bb.bb_instructions|>)
Proof
  strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `i = LAST bb.bb_instructions` by
    metis_tac[bb_well_formed_terminator_last, EL_MEM] >>
  `k = PRE (LENGTH bb.bb_instructions)` by fs[bb_well_formed_def] >>
  conj_tac >- decide_tac >>
  Cases_on `DROP (SUC index) bb.bb_instructions` >> fs[DROP_EQ_NIL, bb_succs_def, MEM_nub] >>
  metis_tac[last_drop]
QED

Definition inl_fit_block_frame_def:
  inl_fit_block_frame f sp bb tn sn =
    f with <|if_state := sn;
      if_occ := phis_prov sp.vs_prev_bb f.if_occ bb.bb_instructions;
      if_prov := phis_prov sp.vs_prev_bb f.if_prov bb.bb_instructions;
      if_tvar := phis_taint sp.vs_prev_bb tn bb.bb_instructions|>
End

Triviality inl_fit_phis_close:
  lookup_block t.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  eval_phis sp bb.bb_instructions = OK post /\ eval_phis t tb.bb_instructions = OK tp /\
  f.if_tvar = tn.t_var /\
  inl_R lo D tn sites dyn ids (inl_fit_block_frame f sp bb tn post::fs) tp /\
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  sp.vs_labels = f.if_state.vs_labels /\ sp.vs_vars = f.if_state.vs_vars /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP (inline_inst_fields o rewrite) (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
  (!i. (rewrite i).inst_outputs = MAP f.if_var i.inst_outputs) ==>
  enters_block a.ia_fn t (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
  (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions).vs_current_bb = t.vs_current_bb /\
    (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions).vs_inst_idx = (post with
    vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_inst_idx /\
  (post with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_current_bb = sp.vs_current_bb /\
  inl_R lo D (tn with t_var := (inl_fit_block_frame f sp bb tn post).if_tvar) sites dyn ids
    (inl_fit_block_frame f sp bb tn (post with vs_inst_idx := phi_prefix_length
    bb.bb_instructions)::fs) (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
  EVERY (\g. inl_available g.if_var g.if_state (tp with vs_inst_idx := phi_prefix_length tb.bb_instructions))
    (inl_fit_block_frame f sp bb tn (post with vs_inst_idx := phi_prefix_length bb.bb_instructions)::fs)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >> simp[LET_THM] >>
  conj_tac >- metis_tac[enters_block_def] >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions` by
    metis_tac[inl_fit_phi_prefix_len] >>
  simp[] >>
  conj_tac >- metis_tac[eval_phis_preserves_current_bb] >>
  conj_tac >- metis_tac[eval_phis_preserves_current_bb] >>
  conj_tac
  >- (qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
      simp[inl_R_def, LET_THM, inl_fit_block_frame_def, inl_vars_agree_def,
        inl_frontier_def, inl_paid_allocas_cons, lookup_var_def,
        o1LowerDloadSharedTheory.ld_shared_agree_def] >> strip_tac >> gvs[]) >>
  simp[inl_fit_block_frame_def] >>
  irule (SIMP_RULE (srw_ss()) [] inl_fit_block_phi_available) >>
  qexistsl_tac [`rewrite`, `sp`, `t`, `bb.bb_instructions`, `tb.bb_instructions`] >> fs[]
QED

(* With a real destination block, a caller edge arriving at the cut block
   enters its phi prefix, never the continuation created after the call. *)
Triviality inl_fit_block_cut_prefix:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_caller.fn_blocks = SOME bb ==>
  (l = site.site_block.bb_label ==> phi_prefix_length bb.bb_instructions <= site.site_index)
Proof
  simp[inl_site_layout_def, LET_THM] >> rpt strip_tac >> gvs[] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  irule blockPrefixEquivTheory.phi_prefix_length_non_phi >> simp[]
QED

Triviality inl_fit_retained_phis:
  lookup_block sp.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  sp.vs_current_bb = t.vs_current_bb /\ sp.vs_prev_bb = t.vs_prev_bb /\
  sp.vs_prev_bb = SOME pred /\ MEM pred (fn_labels f.if_fn) /\
  f.if_var = I /\ eval_phis sp bb.bb_instructions = OK post /\
  EVERY (\j. MEM j (fn_insts f.if_fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) j.inst_operands)) bb.bb_instructions /\
  inl_R lo D tn sites dyn ids [f with if_state := sp] t /\
  inl_available I sp t /\ f.if_tvar = tn.t_var ==>
  ?tp. eval_phis t bb.bb_instructions = OK tp /\
      inl_R lo D tn sites dyn ids [inl_fit_block_frame f sp bb tn post] tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST [`f` |-> `f with if_state := sp`, `repair` |-> `F`,
    `clone_ids` |-> `ids`,
    `labels` |-> `fn_labels f.if_fn`, `instrs` |-> `bb.bb_instructions`,
    `tinstrs` |-> `bb.bb_instructions`, `prev` |-> `pred`,
    `fresh` |-> `FST (seek_fresh_name "" (fn_labels f.if_fn) 0 (LENGTH (fn_labels f.if_fn)))`]
    (SPEC_ALL inl_caller_phis)) >>
  simp[irSupplyTheory.seek_fresh_name_fresh] >>
  impl_tac >- (fs[inl_available_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  simp[inl_fit_block_frame_def]
QED

Theorem inl_fit_block_post:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  is_terminator i.inst_opcode /\ MEM l (get_successors i) /\
  sp = jump_to l f.if_state /\
  t = jump_to (if fs = [] then l else STRCAT site.site_prefix l) a.ia_state /\
  lookup_block l f.if_fn.fn_blocks = SOME bb /\
  eval_phis sp bb.bb_instructions = OK post /\
  EVERY (\j. MEM j (fn_insts f.if_fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) j.inst_operands)) bb.bb_instructions /\
  f.if_tvar = tn.t_var /\
  inl_R lo D tn sites dyn ids ((f with if_state := sp)::fs) t /\
  EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) ==>
  ?target.
    enters_block a.ia_fn t target /\
    inl_site_frame_position site (inl_fit_block_frame f sp bb tn (post with vs_inst_idx :=
      phi_prefix_length bb.bb_instructions)) fs (a with ia_state := target) /\
    inl_R lo D (tn with t_var := (inl_fit_block_frame f sp bb tn (post with vs_inst_idx :=
      phi_prefix_length bb.bb_instructions)).if_tvar) sites dyn ids ((inl_fit_block_frame f sp bb tn
      (post with vs_inst_idx := phi_prefix_length bb.bb_instructions))::fs) target /\
    EVERY (\g. inl_available g.if_var g.if_state target) ((inl_fit_block_frame f sp bb tn (post with
      vs_inst_idx := phi_prefix_length bb.bb_instructions))::fs)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >> simp[LET_THM] >>
  `EVERY (\g. inl_available g.if_var g.if_state t) (f::fs)` by
    metis_tac[inl_fit_block_jump_available] >>
  `sp.vs_current_bb = l /\ sp.vs_labels = f.if_state.vs_labels /\
   sp.vs_vars = f.if_state.vs_vars /\ sp.vs_prev_bb = SOME f.if_state.vs_current_bb` by
    simp[jump_to_def] >>
  `MEM l (fn_labels f.if_fn)` by
    metis_tac[fn_labels_def, MEM_MAP, lookup_block_label, lookup_block_MEM] >>
  `MEM f.if_state.vs_current_bb (fn_labels f.if_fn)` by
    (fs[active_inst_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `inl_available f.if_var sp t` by fs[inl_available_def, lookup_var_def, jump_to_def] >>
  qabbrev_tac `pred = f.if_state.vs_current_bb` >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >> Cases_on `f.if_fn = site.site_caller`
      >- suspend "caller" >>
      suspend "retained") >>
  suspend "clone"
QED

Resume inl_fit_block_post[retained]:
  `sp.vs_prev_bb = t.vs_prev_bb /\ sp.vs_current_bb = t.vs_current_bb` by
    fs[jump_to_def, Abbr`pred`] >>
  `?tp. eval_phis t bb.bb_instructions = OK tp /\
        inl_R lo D tn sites dyn ids [inl_fit_block_frame f sp bb tn post] tp` by
    metis_tac[inl_fit_retained_phis] >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `lookup_block t.vs_current_bb a.ia_fn.fn_blocks = SOME bb` by fs[] >>
  mp_tac (Q.INST [`rewrite` |-> `I`, `tb` |-> `bb`, `fs` |-> `[]`]
    (SPEC_ALL inl_fit_phis_close)) >>
  gvs[inl_fit_block_frame_def, inl_site_frame_position_def, jump_to_def, Abbr`pred`]
QED

Resume inl_fit_block_post[caller]:
  `l = site.site_block.bb_label ==> phi_prefix_length bb.bb_instructions <= site.site_index` by
    metis_tac[inl_fit_block_cut_prefix] >>
  `pred = site.site_block.bb_label ==> site.site_index < f.if_state.vs_inst_idx /\
     MEM l (bb_succs <|bb_label := site.site_return;
        bb_instructions := DROP (SUC site.site_index) site.site_block.bb_instructions|>)` by
    (strip_tac >> `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME site.site_block /\
       SUC site.site_index < LENGTH site.site_block.bb_instructions` by
       (fs[inl_site_layout_def, LET_THM, Abbr`pred`] >> (bossLib.gvs [])) >>
     metis_tac[inl_fit_block_return_edge, optionTheory.SOME_11]) >>
  qabbrev_tac `repair = MEM l (bb_succs <|bb_label := site.site_return;
         bb_instructions := DROP (SUC site.site_index) site.site_block.bb_instructions|>)` >>
  `t.vs_prev_bb = SOME (if repair /\ pred = site.site_block.bb_label then site.site_return else pred)` by
    (Cases_on `pred = site.site_block.bb_label` >>
     fs[inl_caller_pc_def, LET_THM, jump_to_def, Abbr`pred`, Abbr`repair`]) >>
  `t.vs_current_bb = l` by simp[jump_to_def] >>
  qpat_assum `inl_site_layout C C' id ist ist' site`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `lookup_block l site.site_caller.fn_blocks = SOME bb /\ a.ia_fn = site.site_target` by fs[] >>
  `site.site_return = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter` by
    metis_tac[] >>
  `?tb. lookup_block t.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
     MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
       MAP (\i. inline_inst_fields (if repair then subst_label_inst site.site_block.bb_label
            site.site_return i else i)) (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
    (drule_all inl_site_caller_phi_prefix >>
     `bb.bb_label = l` by metis_tac[lookup_block_label] >>
     simp[Abbr`repair`] >>
     IF_CASES_TAC >> simp[MAP_MAP_o, combinTheory.o_DEF, ETA_THM]) >>
  `!w x. lookup_var w sp = SOME x ==> ?y. lookup_var w t = SOME y` by
    metis_tac[inl_available_lookup, combinTheory.I_THM] >>
  mp_tac (Q.INST [`f` |-> `f with if_state := sp`, `clone_ids` |-> `ids`,
    `labels` |-> `fn_labels f.if_fn`, `instrs` |-> `bb.bb_instructions`,
    `tinstrs` |-> `tb.bb_instructions`, `prev` |-> `pred`,
    `old` |-> `site.site_block.bb_label`, `fresh` |-> `site.site_return`] (SPEC_ALL inl_caller_phis)) >>
  impl_tac >- (qpat_x_assum `sp = jump_to _ _` kall_tac >>
      qpat_x_assum `t = jump_to _ _` kall_tac >>
      qpat_x_assum `site.site_return = return_block_label (inline_prefix _) _` kall_tac >>
      qpat_x_assum `site.site_return = return_block_label site.site_prefix _` kall_tac >>
      simp[] >> metis_tac[]) >>
  SIMP_TAC (srw_ss()) [inl_fit_block_frame_def] >>
  disch_then (qx_choose_then `tp` strip_assume_tac) >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  mp_tac (Q.INST [`rewrite` |-> `\i. if repair then subst_label_inst site.site_block.bb_label
     site.site_return i else i`, `fs` |-> `[]`] (SPEC_ALL inl_fit_phis_close)) >>
  impl_tac >- ((qpat_x_assum `sp = jump_to _ _` kall_tac >>
      qpat_x_assum `t = jump_to _ _` kall_tac >>
      Cases_on `repair` >> simp[inl_fit_block_frame_def, subst_label_inst_def,
                                combinTheory.o_DEF, ETA_THM] >> (bossLib.gvs []))) >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions` by
    (qpat_assum `MAP inline_inst_fields _ = MAP _ _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[LENGTH_TAKE_EQ, phi_prefix_length_le]) >>
  gvs[inl_fit_block_frame_def, inl_site_frame_position_def, inl_caller_pc_def,
      LET_THM, jump_to_def, Abbr`pred`] >>
  `~(l = site.site_block.bb_label /\ site.site_index < phi_prefix_length bb.bb_instructions)` by
    metis_tac[arithmeticTheory.NOT_LESS] >> simp[]
QED

Resume inl_fit_block_post[clone]:
  `f.if_fn = site.site_callee /\ a.ia_fn = site.site_target /\
   f.if_var = STRCAT site.site_prefix /\ inl_clone_pc site.site_prefix f.if_state a.ia_state` by
    fs[inl_site_frame_position_def] >>
  `t.vs_current_bb = STRCAT site.site_prefix l /\
   t.vs_prev_bb = SOME (STRCAT site.site_prefix pred)` by
    fs[inl_clone_pc_def, jump_to_def, Abbr`pred`] >>
  drule inl_site_selected_invoke >> strip_tac >>
  qpat_assum `inl_site_layout C C' id ist ist' site`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `~MEM (STRCAT site.site_prefix l) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix l <> site.site_return` by fs[] >>
  `bb.bb_instructions <> []` by metis_tac[lookup_block_MEM, wf_function_def, bb_well_formed_def] >>
  `lookup_block l site.site_callee.fn_blocks = SOME bb` by fs[] >>
  drule_all inl_site_clone_phi_prefix >> strip_tac >>
  `lookup_block t.vs_current_bb a.ia_fn.fn_blocks = SOME tb` by metis_tac[] >>
  `!w x. lookup_var w sp = SOME x ==> ?y. lookup_var (STRCAT site.site_prefix w) t = SOME y` by
    metis_tac[inl_available_lookup] >>
  mp_tac (Q.INST [`f` |-> `f with if_state := sp`, `rest` |-> `h::t'`, `clone_ids` |-> `ids`,
    `p` |-> `site.site_prefix`, `labels` |-> `fn_labels site.site_callee`,
    `instrs` |-> `bb.bb_instructions`, `tinstrs` |-> `tb.bb_instructions`,
    `prev` |-> `pred`] (SPEC_ALL inl_clone_phis)) >>
  impl_tac >- (qpat_x_assum `sp = jump_to _ _` kall_tac >>
      qpat_x_assum `t = jump_to _ _` kall_tac >>
      qpat_x_assum `site.site_prefix = inline_prefix _` (assume_tac o SYM) >>
      gvs[] >> rpt strip_tac >>
      qpat_assum `!g u v. _ ==> g.if_var u <> _` (qspecl_then [`g`,`u`,`v`] mp_tac) >> gvs[]) >>
  SIMP_TAC (srw_ss()) [inl_fit_block_frame_def] >>
  disch_then (qx_choose_then `tp` strip_assume_tac) >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  mp_tac (Q.INST [`rewrite` |-> `clone_instruction site.site_prefix (fn_labels site.site_callee)`,
    `fs` |-> `h::t'`] (SPEC_ALL inl_fit_phis_close)) >>
  impl_tac >- (qpat_x_assum `sp = jump_to _ _` kall_tac >>
      qpat_x_assum `t = jump_to _ _` kall_tac >>
      qpat_x_assum `site.site_prefix = inline_prefix _` (assume_tac o SYM) >>
      gvs[inl_fit_block_frame_def, clone_instruction_def, ETA_THM] >>
      gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM]) >>
  gvs[inl_fit_block_frame_def, inl_site_frame_position_def, inl_clone_pc_def,
      LET_THM, jump_to_def, Abbr`pred`] >>
  metis_tac[inl_fit_phi_prefix_len]
QED

Finalise inl_fit_block_post

Theorem inl_fit_match_jump:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  inst_shape_ok i /\ (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) /\
  step_inst fuel C i f.if_state = OK sp /\ enters_block f.if_fn sp sn /\
  (!op x. i.inst_opcode = JNZ /\ MEM op i.inst_operands /\
     eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x) /\
  inl_R lo D tn sites dyn ids (f::fs) a.ia_state ==>
  ?l t. sp = jump_to l f.if_state /\ MEM l (get_successors i) /\
     t = jump_to (if fs = [] then l else STRCAT site.site_prefix l) a.ia_state /\
     is_terminator a.ia_inst.inst_opcode /\ t.vs_halted = sp.vs_halted /\
     step_inst 0 C' a.ia_inst a.ia_state = OK t /\
     inl_R lo D tn sites dyn ids ((f with if_state := sp)::fs) t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
   ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    fs[is_param_opcode_def] >>
  drule_all inl_fit_branch_fetch >> strip_tac >>
  `step_inst_base i f.if_state = OK sp` by metis_tac[step_inst_non_invoke] >>
  qabbrev_tac `rename = \l. if fs <> [] /\ MEM l (fn_labels f.if_fn)
                             then STRCAT site.site_prefix l else l` >>
  `a.ia_inst.inst_operands = MAP (\op. case op of Label l => Label (rename l)
      | _ => inl_map_operand f.if_var op) i.inst_operands` by simp[Abbr`rename`] >>
  drule_all inl_fit_branch_jump >> strip_tac >>
  `MEM l (fn_labels f.if_fn)` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     simp[enters_block_def, jump_to_def] >> strip_tac >>
     qpat_x_assum `lookup_block l _ = SOME _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[fn_labels_def, MEM_MAP, lookup_block_label, lookup_block_MEM]) >>
  `rename l = if fs = [] then l else STRCAT site.site_prefix l` by
    (simp[Abbr`rename`] >> Cases_on `fs = []` >> simp[]) >>
  qexistsl_tac [`l`,`jump_to (rename l) a.ia_state`] >>
  simp[] >>
  `a.ia_inst.inst_opcode <> INVOKE /\ is_terminator a.ia_inst.inst_opcode` by
    fs[is_terminator_def] >>
  `f.if_state.vs_halted = a.ia_state.vs_halted` by fs[inl_R_def, LET_THM] >>
  gvs[step_inst_non_invoke, jump_to_def]
QED

Theorem inl_fit_match_retained_djmp_selector:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [] a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode = DJMP /\ ~f.if_state.vs_halted /\
  (!sc labels. i.inst_operands = sc::labels ==>
    eval_operand sc f.if_state = eval_operand sc a.ia_state) /\
  ((?sp. step_inst fuel C i f.if_state = OK sp) \/
   (?tp. step_inst 0 C' a.ia_inst a.ia_state = OK tp)) /\
  inl_R lo D tn sites dyn ids [f] a.ia_state ==>
  ?l. MEM l (get_successors i) /\
    step_inst 0 C i f.if_state = OK (jump_to l f.if_state) /\
    a.ia_inst = i /\ ~(jump_to l a.ia_state).vs_halted /\
    step_inst 0 C' a.ia_inst a.ia_state = OK (jump_to l a.ia_state) /\
    inl_R lo D tn sites dyn ids [f with if_state := jump_to l f.if_state]
      (jump_to l a.ia_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> INVOKE` by simp[] >>
  `a.ia_inst = i` by (irule inl_site_replay_retained_code >> simp[] >> metis_tac[]) >>
  qpat_x_assum `(?sp. step_inst _ _ _ _ = _) \/ (?tp. step_inst _ _ _ _ = _)`
    (assume_tac o SIMP_RULE (srw_ss()) [ASSUME ``a.ia_inst = i``,
       ASSUME ``i.inst_opcode <> INVOKE``, step_inst_non_invoke]) >>
  `?selector targets. i.inst_operands = selector::targets` by
    (Cases_on `i.inst_operands` >> gvs[step_inst_base_opcode_eqs]) >>
  mp_tac (Q.INST [`j` |-> `i`, `t` |-> `a.ia_state`, `fs` |-> `[]`,
      `sc` |-> `selector`, `tc` |-> `selector`, `label_ops` |-> `targets`]
    (SPEC_ALL inl_reach_djmp_edge)) >>
  impl_tac >- (simp[] >> metis_tac[MEM]) >>
  disch_then (qx_choose_then `l` strip_assume_tac) >>
  `~(jump_to l f.if_state).vs_halted` by simp[jump_to_def] >>
  `~(jump_to l a.ia_state).vs_halted` by fs[inl_R_def, LET_THM, jump_to_def] >>
  `is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  drule_all_then assume_tac successful_terminator_successor >>
  qexists_tac `l` >>
  fs[step_inst_non_invoke, jump_to_def]
QED

Theorem inl_fit_match_retained_djmp:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [] a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode = DJMP /\ ~f.if_state.vs_halted /\
  (!op. MEM op i.inst_operands ==>
    eval_operand op f.if_state = eval_operand op a.ia_state) /\
  ((?sp. step_inst fuel C i f.if_state = OK sp) \/
   (?tp. step_inst 0 C' a.ia_inst a.ia_state = OK tp)) /\
  inl_R lo D tn sites dyn ids [f] a.ia_state ==>
  ?l. MEM l (get_successors i) /\
    step_inst 0 C i f.if_state = OK (jump_to l f.if_state) /\
    a.ia_inst = i /\ ~(jump_to l a.ia_state).vs_halted /\
    step_inst 0 C' a.ia_inst a.ia_state = OK (jump_to l a.ia_state) /\
    inl_R lo D tn sites dyn ids [f with if_state := jump_to l f.if_state]
      (jump_to l a.ia_state)
Proof
  strip_tac >> irule inl_fit_match_retained_djmp_selector >> fs[MEM] >>
  metis_tac[]
QED

Theorem inl_fit_djmp_retained:
  inliner_shape_ok_at shape C /\
  MEM f.if_fn (reachable_ctx C).ctx_functions /\ MEM i (fn_insts f.if_fn) /\
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f fs a /\
  i.inst_opcode = DJMP ==>
  fs = []
Proof
  strip_tac >> drule_all inliner_reachable_djmp_entry_at >> strip_tac >>
  Cases_on `fs` >- simp[] >>
  fs[inl_site_frame_position_def] >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM call (fn_insts site.site_caller)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `site.site_block` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     qpat_x_assum `get_instruction _ _ = SOME call` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  metis_tac[inliner_reachable_invoke_not_entry_at]
QED

Theorem inl_fit_match_branch_at:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  inliner_shape_ok_at shape C /\ MEM f.if_fn (reachable_ctx C).ctx_functions /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  inst_shape_ok_at shape i /\ is_terminator i.inst_opcode /\ ~f.if_state.vs_halted /\
  step_inst fuel C i f.if_state = OK sp /\ enters_block f.if_fn sp sn /\
  (!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x) /\
  inl_R lo D tn sites dyn ids (f::fs) a.ia_state ==>
  ?l t. sp = jump_to l f.if_state /\ MEM l (get_successors i) /\
     t = jump_to (if fs = [] then l else STRCAT site.site_prefix l) a.ia_state /\
     is_terminator a.ia_inst.inst_opcode /\ t.vs_halted = sp.vs_halted /\
     step_inst 0 C' a.ia_inst a.ia_state = OK t /\
     inl_R lo D tn sites dyn ids ((f with if_state := sp)::fs) t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = DJMP`
  >- (`MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
      drule_all inl_fit_djmp_retained >> strip_tac >> gvs[] >>
      `f.if_var = I` by fs[inl_site_frame_position_def] >>
      `!sc labels. i.inst_operands = sc::labels ==>
          eval_operand sc f.if_state = eval_operand sc a.ia_state` by
        (rpt gen_tac >> strip_tac >>
         `?x. eval_operand sc f.if_state = SOME x` by
           fs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(), LET_THM] >>
         first_x_assum (qspecl_then [`sc`,`x`] mp_tac) >>
         simp[inl_map_operand_id]) >>
      mp_tac (SPEC_ALL inl_fit_match_retained_djmp_selector) >>
      impl_tac >- (simp[] >> metis_tac[]) >>
      disch_then (qx_choose_then `l` strip_assume_tac) >>
      `i.inst_opcode <> INVOKE` by simp[] >>
      `sp = jump_to l f.if_state` by metis_tac[step_inst_non_invoke, exec_result_11] >>
      qexists_tac `l` >>
      fs[is_terminator_def, jump_to_def]) >>
  `i.inst_opcode = JMP \/ i.inst_opcode = JNZ` by
    (drule_all step_inst_ok_terminator_jump >> simp[]) >>
  `inst_shape_ok i` by fs[inst_shape_ok_at_regular_opcode, MEM] >>
  irule inl_fit_match_jump >> simp[] >> metis_tac[]
QED


Theorem inl_fit_block_act:
  inl_site_layout C C' id ist ist' site /\ wf_function f.if_fn /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  is_terminator a.ia_inst.inst_opcode /\ step_inst 0 C' a.ia_inst a.ia_state = OK t /\
  ~t.vs_halted /\ enters_block a.ia_fn t target /\
  inl_site_frame_position site fnxt fs (a with ia_state := target) ==>
  ?a'. inl_at_activation vs C' a' /\ inl_site_frame_position site fnxt fs a' /\
       a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\ a'.ia_state = target
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function a.ia_fn` by
    metis_tac[inl_site_position_wf] >>
  drule_all ld_wf_enters_block_fetch >> strip_tac >>
  qexists_tac `a with <|ia_state := target; ia_inst := inst|>` >>
  simp[inl_at_activation_def] >>
  conj_tac >- (fs[inl_at_activation_def] >> metis_tac[execution_prefix_active, execution_prefix_block]) >>
  Cases_on `fs` >> fs[inl_site_frame_position_def] >> gvs[AllCaseEqs()]
QED

Triviality inl_fit_block_reclose:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\ step_inst fuel C i s = OK sp /\
  ~sp.vs_halted /\ enters_block fn sp sn /\ active_inst fn j sn /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  f'.if_fn = fn /\ f'.if_state = sn /\ f'.if_owner = owner /\
  f'.if_occ = entry_prov fn sp H /\ f'.if_prov = entry_prov fn sp G /\
  f'.if_tvar = (entry_taint_vars fn sp tn).t_var /\
  inl_R lo D (entry_taint_vars fn sp tn) sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a'.ia_state) (f'::fs) /\
  sn.vs_params = s.vs_params /\ sn.vs_fmp = s.vs_fmp /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn j sn oms om' hs h')
    n owner U B HP (entry_prov fn sp H) f' fs a' suspended sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_site_boundary_def]) >>
  simp[inl_site_boundary_def] >>
  conj_tac >- (irule occ_frame_reachable_block >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sn a'.ia_state` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[inl_dynamic_geometry_def] >> asm_rewrite_tac[]) >>
  simp[] >>
  Cases_on `fs` >> fs[]
  >- (irule inl_fit_saved_advance >> qexistsl_tac [`a`,`dyn`,`sites`] >> simp[SUBMAP_REFL]) >>
  rename1 `inl_site_frame_position site f (g::gs) _` >>
  `gs = []` by fs[inl_site_frame_position_def] >>
  gvs[] >>
  irule inl_fit_saved_advance >> qexistsl_tac [`a`,`dyn`,`sites`] >> simp[SUBMAP_REFL]
QED

Theorem inl_fit_block_at:
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\ step_inst fuel C i s = OK sp /\
  ~sp.vs_halted /\ enters_block fn sp sn /\ active_inst fn j sn ==>
  ?f' a'.
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state.vs_params = a.ia_state.vs_params /\
    a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    inl_fit_at vs C C' lo D site
      (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn j sn
         oms (origin_entry fn sp om) hs
         (h ++ [OriginBlock fuel sp; OriginObserve
           (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) j sn)]))
      n owner U B HP (entry_prov fn sp H) f' fs a' suspended sites dyn
Proof
  pure_rewrite_tac[inl_fit_at_def] >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions] >>
  drule_all inl_fit_distinct_local_names >> strip_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_site_boundary_def]) >>
  `raw_reachable vs C fn i s` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  drule_all inl_fit_block_shape >> strip_tac >>
  `inst_shape_ok i` by (fs[EVERY_MEM] >> metis_tac[active_inst_mem_fn_insts]) >>
  drule_all inl_fit_branch_opcode >>
  disch_then (qspec_then `vs` (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  `taint_ok fn tn i s` by
    (drule_all_then (ACCEPT_TAC o CONJUNCT2) inliner_guarded_frame_access) >>
  `inl_vars_agree sites dyn f a.ia_state /\ s.vs_labels = a.ia_state.vs_labels` by
    (qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     gvs[inl_R_def, LET_THM] >> metis_tac[]) >>
  `!op x. i.inst_opcode = JNZ /\ MEM op i.inst_operands /\
     eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
    (simp[] >> rpt strip_tac >> irule inl_fit_branch_alloc_operand_eval >>
     conj_tac >- (qexistsl_tac [`dyn`,`sites`] >> simp[]) >>
     qexistsl_tac [`B`,`C`,`G`,`H`,`HP`,`PG`,`U`,`fn`,`i`,`n`,`owner`,`s`,`stk`,`tn`,`vs`] >>
     asm_rewrite_tac[] >> simp[MEM] >> metis_tac[]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
   step_inst fuel C i f.if_state = OK sp /\ enters_block f.if_fn sp sn` by simp[] >>
  drule_all inl_fit_match_jump >> strip_tac >>
  `?bb post. lookup_block l f.if_fn.fn_blocks = SOME bb /\
     eval_phis sp bb.bb_instructions = OK post /\
     sn = post with vs_inst_idx := phi_prefix_length bb.bb_instructions` by
    (qpat_x_assum `enters_block f.if_fn _ _` mp_tac >>
     simp[enters_block_def, jump_to_def] >> metis_tac[]) >>
  `EVERY (\j. MEM j (fn_insts f.if_fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) j.inst_operands)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     rename1 `MEM u bb.bb_instructions` >>
     `MEM u (fn_insts fn)` by
       (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> qexists_tac `bb` >>
        simp[] >> metis_tac[lookup_block_MEM]) >>
     qpat_assum `EVERY _ (fn_insts fn)` (mp_tac o Q.SPEC `u` o REWRITE_RULE[EVERY_MEM]) >>
     simp[] >> metis_tac[inst_wf_phi_well_formed]) >>
  drule_all inl_fit_block_post >> SIMP_TAC bool_ss [LET_THM] >> strip_tac >>
  `~t.vs_halted` by simp[] >>
  drule_all inl_fit_block_act >> strip_tac >>
  qabbrev_tac `f' = inl_fit_block_frame f sp bb tn
    (post with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  `sn.vs_params = s.vs_params /\ sn.vs_fmp = s.vs_fmp /\
   a'.ia_state.vs_params = a.ia_state.vs_params /\ a'.ia_state.vs_fmp = a.ia_state.vs_fmp` by
    (qpat_assum `enters_block fn sp sn` (mp_tac o MATCH_MP inl_replay_enter_fields) >>
     qpat_assum `enters_block a.ia_fn t target` (mp_tac o MATCH_MP inl_replay_enter_fields) >>
     simp[jump_to_def]) >>
  `lookup_block sp.vs_current_bb fn.fn_blocks = SOME bb` by (fs[jump_to_def] >> (metisTools.METIS_TAC [])) >>
  qexistsl_tac [`f'`,`a'`] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- (irule guarded_frame_reachable_block >> metis_tac[]) >>
  reverse conj_tac >- (irule occurrence_annotation_block >> metis_tac[]) >>
  `f'.if_fn = fn /\ f'.if_state = sn /\ f'.if_owner = owner /\
   f'.if_occ = entry_prov fn sp H /\ f'.if_prov = entry_prov fn sp G /\
   entry_taint_vars fn sp tn = (tn with t_var := f'.if_tvar)` by
    gvs[Abbr `f'`, inl_fit_block_frame_def, entry_taint_vars_def, entry_prov_def] >>
  irule inl_fit_block_reclose >>
  gvs[] >>
  qexistsl_tac [`a`,`f`,`fuel`,`h`,`i`,`om`,`f.if_state`] >> simp[]
QED
