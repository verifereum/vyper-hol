Theory assignElimReach
Ancestors
  assignElimMap assignElimDefs passSharedDefs venomSsaAvailability[qualified, ignore_grammar]
  o1PassLift frameCfgBoundary contextCodegenRel venomWf venomWfProps
  venomInst venomState venomExecSemantics venomExecProofs venomExecProps venomInstProofs
  finite_map list arithmetic algebraicOptDominanceProofs

Theorem available_before_succ:
  wf_function fn /\ MEM bb fn.fn_blocks /\ SUC n < LENGTH bb.bb_instructions /\
  ~MEM v (EL n bb.bb_instructions).inst_outputs /\
  def_available_at fn bb (SOME (EL (SUC n) bb.bb_instructions)) v ==>
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) v
Proof
  strip_tac >> fs[def_available_at_def] >> qexistsl [`def_bb`,`def_inst`] >>
  simp[] >> strip_tac >> gvs[] >>
  `j = SUC n` by (irule inst_ids_el_eq >> qexistsl [`bb`,`fn`] >> fs[wf_function_def]) >>
  `i <> n` by (strip_tac >> gvs[]) >>
  qexistsl [`i`,`n`] >> simp[] >> decide_tac
QED

Triviality assign_ok_eval_copy:
  inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [v] /\ inst.inst_operands = [src] /\
  step_inst k C inst s = OK t ==>
  eval_operand (Var v) t = eval_operand src t
Proof
  strip_tac >>
  qpat_x_assum `step_inst k C inst s = OK t` mp_tac >>
  simp[Once step_inst_def, step_inst_base_def, AllCaseEqs()] >> strip_tac >>
  gvs[eval_operand_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  Cases_on `src` >> gvs[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  rw[]
QED

Triviality assign_elim_copy_step:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  SUC n < LENGTH bb.bb_instructions /\ i = EL n bb.bb_instructions /\
  ~is_terminator i.inst_opcode /\ step_inst k C i s = OK t /\
  (!v src. FLOOKUP (assign_elim_copy fn) v = SOME src /\
      def_available_at fn bb (SOME i) v ==>
      eval_operand (Var v) s = eval_operand src s) /\
  FLOOKUP (assign_elim_copy fn) v = SOME src /\
  def_available_at fn bb (SOME (EL (SUC n) bb.bb_instructions)) v ==>
  eval_operand (Var v) t = eval_operand src t
Proof
  strip_tac >> Cases_on `MEM v i.inst_outputs`
  >- (drule assign_elim_copy_lookup >> strip_tac >>
      rename1 `is_forwardable_assign _ di` >>
      `MEM i bb.bb_instructions` by (gvs[] >> simp[EL_MEM]) >>
      `di = i` by metis_tac[ssa_form_output_unique, MEM] >>
      `di.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
      irule assign_ok_eval_copy >> metis_tac[]) >>
  `def_available_at fn bb (SOME i) v` by
    metis_tac[available_before_succ] >>
  `eval_operand (Var v) s = eval_operand src s` by metis_tac[] >>
  `lookup_var v t = lookup_var v s` by metis_tac[step_preserves_non_output_vars] >>
  `eval_operand src t = eval_operand src s` suffices_by gvs[eval_operand_def] >>
  Cases_on `src` >> simp[eval_operand_def]
  >- (rename1 `FLOOKUP (assign_elim_copy fn) v = SOME (Var w)` >>
      `def_available_at fn bb (SOME i) w` by metis_tac[assign_elim_copy_available] >>
      `MEM i bb.bb_instructions` by (gvs[] >> simp[EL_MEM]) >>
      `~MEM w i.inst_outputs` by metis_tac[venomSsaAvailabilityTheory.ssa_output_unavailable_at_definition] >>
      metis_tac[step_preserves_non_output_vars]) >>
  metis_tac[step_inst_preserves_labels_always]
QED

Triviality assign_elim_copy_entry_location:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
  FLOOKUP (assign_elim_copy fn) v = SOME src /\
  def_available_at fn bb (SOME (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v ==>
  ?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
    di.inst_outputs = [v] /\ di.inst_operands = [src] /\
    di.inst_opcode = ASSIGN /\ db <> bb /\ fn_dominates fn db.bb_label bb.bb_label
Proof
  strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
  rename1 `is_forwardable_assign (phi_used_vars fn) di` >>
  rename1 `MEM di db.bb_instructions` >>
  `di.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
  `MEM v di.inst_outputs` by simp[] >>
  drule_all assign_elim_available_writer >>
  disch_then (qspecl_then [`SOME (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)`,`bb`] mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl [`db`,`di`] >> simp[] >> spose_not_then assume_tac >>
  qpat_x_assum `db = bb ==> _` drule >> strip_tac >> gvs[] >>
  `j = phi_prefix_length bb.bb_instructions` by
    (irule inst_ids_el_eq >> qexistsl [`bb`,`fn`] >> fs[wf_function_def]) >>
  `i < phi_prefix_length bb.bb_instructions` by decide_tac >>
  drule phi_prefix_length_el_phi >> simp[]
QED

Theorem assign_elim_entry_copy_unavailable:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
  fn_entry_label fn = SOME bb.bb_label /\
  FLOOKUP (assign_elim_copy fn) v = SOME src ==>
  ~def_available_at fn bb (SOME (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v
Proof
  strip_tac >> spose_not_then assume_tac >>
  drule_all assign_elim_copy_entry_location >> strip_tac >>
  fs[fn_dominates_def] >>
  first_x_assum (qspec_then `[bb.bb_label]` mp_tac) >>
  simp[is_fn_path_def] >> metis_tac[same_label_same_block]
QED

Theorem assign_elim_copy_pred_available:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\ MEM next fn.fn_blocks /\
  fn_reachable fn bb.bb_label /\ fn_cfg_edge fn bb.bb_label next.bb_label /\
  is_terminator term.inst_opcode /\ term = LAST bb.bb_instructions /\
  phi_prefix_length next.bb_instructions < LENGTH next.bb_instructions /\
  FLOOKUP (assign_elim_copy fn) v = SOME src /\
  def_available_at fn next (SOME (EL (phi_prefix_length next.bb_instructions) next.bb_instructions)) v ==>
  def_available_at fn bb (SOME term) v
Proof
  strip_tac >> drule_all assign_elim_copy_entry_location >> strip_tac >>
  rename1 `di.inst_opcode = ASSIGN` >> rename1 `MEM di db.bb_instructions` >>
  `db.bb_label <> next.bb_label` by metis_tac[same_label_same_block] >>
  `fn_dominates fn db.bb_label bb.bb_label` by metis_tac[fn_dominates_predecessor] >>
  simp[def_available_at_def] >> qexistsl [`db`,`di`] >> simp[] >>
  strip_tac >> gvs[] >>
  `bb.bb_instructions <> []` by fs[wf_function_def, bb_well_formed_def] >>
  `MEM di bb.bb_instructions` by simp[] >>
  qpat_x_assum `MEM di bb.bb_instructions` mp_tac >> simp[MEM_EL] >> strip_tac >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  qexistsl [`n`,`PRE (LENGTH bb.bb_instructions)`] >> simp[LAST_EL] >>
  `n <> PRE (LENGTH bb.bb_instructions)` by
    (strip_tac >> gvs[LAST_EL, is_terminator_def]) >> decide_tac
QED

Theorem assign_elim_copy_phi_no_write:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
  FLOOKUP (assign_elim_copy fn) v = SOME src /\
  def_available_at fn bb (SOME (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v ==>
  !i. MEM i (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
      ~MEM v i.inst_outputs /\ (!w. src = Var w ==> ~MEM w i.inst_outputs)
Proof
  strip_tac >> drule_all assign_elim_copy_entry_location >> strip_tac >>
  rename1 `di.inst_opcode = ASSIGN` >> rename1 `MEM di db.bb_instructions` >>
  rpt strip_tac >> drule phi_prefix_mem >> strip_tac
  >- (`i = di` by metis_tac[ssa_form_output_unique, MEM] >> gvs[]) >>
  gvs[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME (Var w)` >>
  drule_all assign_elim_copy_available >> strip_tac >>
  rename1 `is_forwardable_assign (phi_used_vars fn) writer` >>
  rename1 `MEM writer writer_bb.bb_instructions` >>
  `writer = di` by metis_tac[ssa_form_output_unique, MEM] >>
  `writer_bb = db` by metis_tac[wf_function_instruction_block] >> gvs[] >>
  `fn_dominates fn bb.bb_label db.bb_label` by
    (qpat_x_assum `def_available_at fn db (SOME di) w` mp_tac >>
     simp[def_available_at_def] >> strip_tac >>
     `def_inst = i` by metis_tac[ssa_form_output_unique] >>
     `def_bb = bb` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
  `db.bb_label = bb.bb_label` by metis_tac[ao_fn_dominates_antisym] >>
  metis_tac[same_label_same_block]
QED

Triviality assign_elim_copy_phi_frame:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
  FLOOKUP (assign_elim_copy fn) v = SOME src /\
  def_available_at fn bb (SOME (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v /\
  eval_phis s bb.bb_instructions = OK t ==>
  eval_operand (Var v) t = eval_operand (Var v) s /\
  eval_operand src t = eval_operand src s
Proof
  strip_tac >>
  `!i. MEM i (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
      ~MEM v i.inst_outputs /\ (!w. src = Var w ==> ~MEM w i.inst_outputs)` by
    metis_tac[assign_elim_copy_phi_no_write] >>
  `lookup_var v t = lookup_var v s` by
    (irule eval_phis_lookup_frame >> qexists_tac `bb.bb_instructions` >> simp[] >> metis_tac[]) >>
  simp[eval_operand_def] >> Cases_on `src` >> simp[eval_operand_def]
  >- (irule eval_phis_lookup_frame >> qexists_tac `bb.bb_instructions` >> simp[] >> metis_tac[]) >>
  metis_tac[eval_phis_preserves_labels]
QED

Triviality assign_elim_copy_at_entry:
  wf_function fn /\ ssa_form fn /\ fn_entry_state fn s0 /\
  enters_block fn s0 s /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  fn_reachable fn bb.bb_label /\
  (!v src. FLOOKUP (assign_elim_copy fn) v = SOME src /\
           def_available_at fn bb (SOME inst) v ==>
           eval_operand (Var v) s = eval_operand src s)
Proof
  strip_tac >> fs[enters_block_def, fn_entry_state_def] >>
  `s_phi.vs_current_bb = s0.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >> drule lookup_block_label >> strip_tac >>
  conj_tac >- simp[fn_reachable_def] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  fs[active_inst_def] >>
  `bb' = bb` by metis_tac[same_label_same_block] >> gvs[] >>
  metis_tac[assign_elim_entry_copy_unavailable]
QED

Theorem assign_elim_frame_direct_copy:
  !C fn s0 inst s. frame_reach C fn s0 inst s ==>
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_entry_state fn s0 ==>
    !bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      fn_reachable fn bb.bb_label /\
      (!v src. FLOOKUP (assign_elim_copy fn) v = SOME src /\
        def_available_at fn bb (SOME inst) v ==>
        eval_operand (Var v) s = eval_operand src s)
Proof
  ho_match_mp_tac frame_reach_strongind >> rpt conj_tac
  >- metis_tac[assign_elim_copy_at_entry]
  >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt strip_tac >>
      `s'.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      gvs[] >>
      `active_inst fn inst s` by metis_tac[frame_reach_active] >>
      `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
        metis_tac[lookup_block_MEM, lookup_block_label] >>
      fs[active_inst_def] >>
      rename1 `EL s.vs_inst_idx before_bb.bb_instructions = inst` >>
      rename1 `EL (SUC s.vs_inst_idx) after_bb.bb_instructions = _` >>
      `before_bb = bb /\ after_bb = bb` by metis_tac[same_label_same_block] >> gvs[] >>
      rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME current_bb` >>
      `eval_operand (Var v) s' = eval_operand src s'` by
        (irule assign_elim_copy_step >> simp[] >>
         qexistsl [`C`,`current_bb`,`fn`,`fuel`,`s.vs_inst_idx`,`s`] >> simp[]) >>
      Cases_on `src` >> gvs[eval_operand_def, lookup_var_def]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `enters_block fn post entered` >>
  `active_inst fn inst s` by metis_tac[frame_reach_active] >>
  drule_all active_terminator_cfg_transition >> strip_tac >>
  `?old. lookup_block s.vs_current_bb fn.fn_blocks = SOME old` by
    (qpat_x_assum `active_inst fn inst s` mp_tac >> simp[active_inst_def] >>
     strip_tac >> rename1 `EL s.vs_inst_idx prev.bb_instructions = inst` >>
     qexists_tac `prev` >> irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `fn_reachable fn old.bb_label /\
   (!v src. FLOOKUP (assign_elim_copy fn) v = SOME src /\
     def_available_at fn old (SOME inst) v ==>
     eval_operand (Var v) s = eval_operand src s)` by metis_tac[] >>
  `MEM old fn.fn_blocks /\ MEM bb fn.fn_blocks /\
   old.bb_label = s.vs_current_bb /\ bb.bb_label = entered.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  conj_tac >- metis_tac[fn_reachable_step] >>
  rpt strip_tac >>
  `s.vs_inst_idx < LENGTH old.bb_instructions /\ EL s.vs_inst_idx old.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  `bb_well_formed old` by fs[wf_function_def] >>
  `inst = LAST old.bb_instructions` by
    (fs[bb_well_formed_def, LAST_EL] >> metis_tac[]) >>
  qpat_x_assum `enters_block fn post entered` mp_tac >> simp[enters_block_def] >> strip_tac >>
  `s_phi.vs_current_bb = post.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
   EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions = inst'` by
    (fs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  `def_available_at fn bb (SOME (EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v` by metis_tac[] >>
  `def_available_at fn old (SOME (LAST old.bb_instructions)) v` by
    (irule assign_elim_copy_pred_available >> simp[] >> qexists_tac `bb` >> simp[]) >>
  `eval_operand (Var v) s = eval_operand src s` by metis_tac[] >>
  drule_all assign_elim_copy_phi_frame >> strip_tac >>
  drule_all step_terminator_preserves_vars >> strip_tac >>
  drule step_inst_preserves_labels_always >> strip_tac >>
  Cases_on `src` >> gvs[eval_operand_def, lookup_var_def]
QED

Theorem assign_elim_eval_resolve:
  !n op.
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
    (!v. op = Var v ==> def_available_at fn bb point v) /\
    (!v src. FLOOKUP (assign_elim_copy fn) v = SOME src /\
      def_available_at fn bb point v ==>
      eval_operand (Var v) s = eval_operand src s) ==>
    eval_operand (assign_elim_resolve (assign_elim_copy fn) n op) s = eval_operand op s
Proof
  Induct >> simp[assign_elim_resolve_def] >> rpt strip_tac >>
  Cases_on `op` >> simp[] >> rename1 `FLOOKUP _ v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >>
  `def_available_at fn bb point v` by metis_tac[] >>
  `!w. src = Var w ==> def_available_at fn bb point w` by
    metis_tac[assign_elim_copy_available] >>
  metis_tac[]
QED

Theorem assign_elim_frame_subst_operand:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_entry_state fn s0 /\
  frame_reach C fn s0 inst s /\ inst.inst_opcode <> PHI /\
  MEM op inst.inst_operands ==>
  eval_operand (subst_op_map (assign_elim_copies fn) op) s = eval_operand op s /\
  (!w. subst_op_map (assign_elim_copies fn) op = Var w ==>
       w NOTIN FDOM (assign_elim_copy fn))
Proof
  strip_tac >> Cases_on `op` >> simp[subst_op_map_def] >>
  rename1 `MEM (Var v) inst.inst_operands` >>
  `active_inst fn inst s` by metis_tac[frame_reach_active] >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  drule_all assign_elim_frame_direct_copy >> strip_tac >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `def_on_all_paths fn bb (SOME inst) v` by
    (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >> simp[fn_defs_reach_uses_def] >>
     disch_then (qspecl_then [`bb`,`inst`] mp_tac) >> simp[]) >>
  `def_available_at fn bb (SOME inst) v` by metis_tac[def_on_all_paths_available] >>
  conj_tac
  >- (simp[assign_elim_copies_def, FLOOKUP_o_f] >>
      Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
      rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >>
      `eval_operand (Var v) s = eval_operand src s` by metis_tac[] >>
      `!w. src = Var w ==> def_available_at fn bb (SOME inst) w` by
        metis_tac[assign_elim_copy_available] >>
      `eval_operand (assign_elim_resolve (assign_elim_copy fn) (LENGTH (fn_insts fn)) src) s = eval_operand src s` by
        (irule assign_elim_eval_resolve >> simp[] >> metis_tac[]) >> simp[]) >>
  rpt strip_tac >> metis_tac[assign_elim_subst_available, subst_op_map_def]
QED
