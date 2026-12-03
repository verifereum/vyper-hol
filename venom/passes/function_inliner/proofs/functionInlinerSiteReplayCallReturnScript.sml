Theory functionInlinerSiteReplayCallReturn
Ancestors
  functionInlinerSiteRun functionInlinerSiteCall functionInlinerSiteStep
  functionInlinerSiteRel functionInlinerSiteInv functionInlinerContract
  functionInlinerDefs functionInlinerSiteLayout o1ScheduleDecompHelpers
  frameJointTransition frameHistoryCfg o1LowerDloadOccurrence
  o1LowerDloadJointRelation allocaFrontierBound ctxLookupAgreeHelpers
  contextCodegenRel contextCodegenRelProps lowerDloadPtrRawReachable
  venomExecSemantics venomExecProofs venomInst venomWf
  unitShapeDefs ptrDiscipline callLayoutDefs simplifyCfgFragments venomState combin finite_map list pred_set

(* With no predecessor there are no executed PHIs in a callee prologue. *)
Triviality inl_replay_setup_entry:
  setup_callee fn args caller = SOME cs /\ enters_block fn cs s ==>
  s = cs /\
  ?bb. lookup_block cs.vs_current_bb fn.fn_blocks = SOME bb /\
       phi_prefix_length bb.bb_instructions = 0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[enters_block_def] >> strip_tac >>
  drule_all eval_phis_no_prev >> simp[]
QED

Triviality inl_replay_setup_transport:
  setup_callee fn args s = SOME cs /\ enters_block fn cs cs /\
  active_inst fn i cs /\ setup_callee fn targs t = SOME ct ==>
  enters_block fn ct ct /\ active_inst fn i ct
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_setup_entry >> strip_tac >>
  `cs.vs_current_bb = ct.vs_current_bb /\ cs.vs_inst_idx = ct.vs_inst_idx /\
   ct.vs_inst_idx = 0 /\ ct.vs_prev_bb = NONE` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  `lookup_block ct.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  conj_tac >-
    (simp[enters_block_def] >> qexists_tac `ct` >> simp[] >>
     PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >>
     simp[eval_phis_def]) >>
  fs[active_inst_def] >> metis_tac[]
QED

Triviality inl_replay_args:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
  (!op. MEM op ops ==> op_taint (entry_taint with t_var := f.if_tvar) op = {}) /\
  eval_operands ops f.if_state = SOME args ==>
  ?targs. eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME targs /\
    inl_param_values sites dyn (MAP (op_prov f.if_occ) ops)
      (MAP (op_prov f.if_prov) ops) args targs /\ LENGTH args = LENGTH ops
Proof
  qid_spec_tac `args` >> Induct_on `ops` >-
    simp[eval_operands_def, inl_param_values_def] >>
  simp[eval_operands_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  rename1 `eval_operand op f.if_state = SOME x` >>
  `?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
    inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y` by
    (qsuff_tac `?y. eval_operand (case op of Var v => Var (f.if_var v) | _ => op) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
         (op_taint (entry_taint with t_var := f.if_tvar) op) x y`
     >- (Cases_on `op` >> simp[inl_map_operand_def]) >>
     irule inl_eval_operand >> simp[]) >>
  qexists_tac `y::targs` >> simp[inl_param_values_def] >>
  fs[inl_param_values_def] >> Cases >> simp[]
QED

Triviality inl_replay_clone_entry:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ f.if_fn = site.site_caller /\
  f.if_state.vs_current_bb = site.site_block.bb_label /\
  f.if_state.vs_inst_idx = site.site_index /\
  setup_callee site.site_callee args f.if_state = SOME cs /\
  enters_block site.site_callee cs s /\
  inl_at_activation vs C' a /\ ~a.ia_state.vs_halted /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state ==>
  ?b. inl_at_activation vs C' b /\ b.ia_fn = a.ia_fn /\
    inl_site_frame_position site
      <| if_fn := site.site_callee; if_state := s; if_owner := n;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> [f] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site)
      [<| if_fn := site.site_callee; if_state := s; if_owner := n;
          if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
          if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |>; f] b.ia_state /\
    b.ia_state.vs_vars = a.ia_state.vs_vars /\
    b.ia_state.vs_params = a.ia_state.vs_params /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_setup_entry >> strip_tac >> gvs[] >>
  drule_all setup_enters_block_entry >> strip_tac >>
  fs[inl_site_frame_position_def, inl_at_activation_def, inl_caller_pc_def,
     inl_site_layout_def, LET_THM] >>
  `MEM bb site.site_callee.fn_blocks /\ bb.bb_label = cs.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb.bb_instructions <> [] /\ MEM cs.vs_current_bb (fn_labels site.site_callee)` by
    (conj_tac >- fs[wf_function_def, bb_well_formed_def] >>
     fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions /\
   (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `inl_R lo D (tn with t_var := FEMPTY) sites dyn
     (inl_site_clone_ids site) [f] a.ia_state` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
     strip_tac >> gvs[]) >>
  `~MEM (STRCAT site.site_prefix cs.vs_current_bb) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix cs.vs_current_bb <> site.site_return` by metis_tac[] >>
  `execution_prefix C' site.site_target a.ia_entry a.ia_inst a.ia_state` by metis_tac[] >>
  drule_all (Q.INST [`tn` |-> `tn with t_var := FEMPTY`] (SPEC_ALL inl_site_invoke_entry)) >>
  disch_then (qspecl_then [`n`, `site.site_alloca`] strip_assume_tac) >>
  qexists_tac `a with <| ia_inst := first;
    ia_state := jump_to (STRCAT site.site_prefix cs.vs_current_bb) a.ia_state |>` >>
  gvs[inl_site_frame_position_def, inl_at_activation_def, jump_to_def]
QED

Triviality inl_replay_clone_invoke_operands:
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
  label_positions_ok i /\ ~MEM name labs /\
  inline_inst_fields j = inline_inst_fields (clone_instruction p labs i) ==>
  j.inst_opcode = INVOKE /\ decode_invoke j = SOME (name,MAP (inl_map_operand (STRCAT p)) ops) /\
  j.inst_outputs = MAP (STRCAT p) i.inst_outputs
Proof
  simp[inline_inst_fields_def, clone_instruction_def, decode_invoke_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[clone_operand_def, label_positions_ok_def] >>
  irule MAP_CONG >> fs[EVERY_MEM] >> Cases >>
  simp[clone_operand_def,inl_map_operand_def] >>
  strip_tac >> res_tac >> fs[stackPlanTypesTheory.is_label_operand_def]
QED

(* Fetch the actual instruction; clone INVOKEs keep the callee name but
   use the clone names for both arguments and destination registers. *)
Triviality inl_replay_retained_fetch:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (name,ops) /\ label_positions_ok i /\
  ~MEM name (fn_labels f.if_fn) /\
  (fs = [] /\ f.if_fn = site.site_caller /\
   f.if_state.vs_current_bb = site.site_block.bb_label ==>
   f.if_state.vs_inst_idx <> site.site_index) ==>
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = INVOKE /\
      decode_invoke j = SOME (name,MAP (inl_map_operand f.if_var) ops) /\
      j.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  Cases_on `fs`
  >- (`inl_map_operand I = I` by (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
      fs[inl_site_frame_position_def] >> Cases_on `f.if_fn = site.site_caller`
      >- (gvs[inl_caller_pc_def, LET_THM] >>
          `i.inst_opcode <> PHI` by simp[] >>
          drule_all inl_site_layout_caller_inst >> simp[LET_THM] >> strip_tac >>
          qexists_tac `i` >> simp[] >>
          irule lookup_instruction_active >> metis_tac[]) >>
      gvs[] >> qexists_tac `i` >> simp[] >>
      irule lookup_instruction_active >> metis_tac[]) >>
  gvs[inl_site_frame_position_def, inl_clone_pc_def] >>
  `~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    simp[is_param_opcode_def] >>
  drule_all inl_site_layout_clone_inst >> strip_tac >>
  qexists_tac `j` >> conj_tac >- (irule lookup_instruction_active >> metis_tac[]) >>
  drule_all inl_replay_clone_invoke_operands >> simp[]
QED

Triviality inl_replay_retained_prologue:
  inl_site_layout C C' id ist ist' site /\
  setup_callee fn args s = SOME cs /\ enters_block fn cs cs /\ active_inst fn i cs /\
  tfn = (if fn = site.site_caller then site.site_target else fn) /\
  setup_callee tfn targs t = SOME ct ==>
  enters_block tfn ct ct /\ ?j. active_inst tfn j ct
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fn = site.site_caller` >-
    (gvs[inl_site_layout_def, LET_THM] >>
     `fn_entry_label site.site_caller = SOME cs.vs_current_bb` by
       metis_tac[setup_enters_block_entry] >>
     `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by gvs[setup_callee_def, AllCaseEqs()] >>
     drule_all (SIMP_RULE bool_ss [] (Q.INST [`entry` |-> `cs`, `lbl` |-> `cs.vs_current_bb`]
       (SPEC_ALL inl_site_caller_entry))) >> strip_tac >>
     `ct.vs_current_bb = cs.vs_current_bb /\ ct.vs_prev_bb = NONE /\ ct.vs_inst_idx = 0` by
       gvs[setup_callee_def, AllCaseEqs(), fn_entry_label_def, entry_block_def] >>
     `?bb. lookup_block ct.vs_current_bb site.site_target.fn_blocks = SOME bb /\
           phi_prefix_length bb.bb_instructions = 0` by
       (qpat_x_assum `enters_block site.site_target cs cs` mp_tac >>
        simp[enters_block_def] >> strip_tac >>
        drule_all eval_phis_no_prev >> simp[]) >>
     conj_tac >-
       (simp[enters_block_def] >> qexists_tac `ct` >> simp[] >>
        PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >> simp[eval_phis_def]) >>
     fs[active_inst_def, setup_callee_def, AllCaseEqs()] >> metis_tac[]) >>
  gvs[] >> drule_all inl_replay_setup_transport >> metis_tac[]
QED
