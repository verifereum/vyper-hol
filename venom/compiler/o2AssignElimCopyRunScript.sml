Theory o2AssignElimCopyRun
Ancestors
  o2AssignElimWindow lowerDloadReachability assignElimReach assignElimMap
  assignElimStep assignElimDefs o2AssignElimPtr o1PassLift passSharedDefs venomState
  venomWf venomWfProps venomInst venomFnInstsProofs venomExecProofs
  ptrDiscipline contextCodegenRel algebraicOptDominanceProofs
  finite_map list rich_list[qualified] arithmetic

Theorem ae_frame_reach_value:
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable vs C stk PG G tn fn inst s ==>
  ?s0. fn_entry_state fn s0 /\ frame_reach C fn s0 inst s
Proof
  strip_tac >>
  `EVERY (\fn. ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)) C.ctx_functions` by
    fs[EVERY_MEM, wf_function_def, fn_labels_def] >>
  drule_all ld_frame_reachable_prefix_distinct >> strip_tac >>
  qexists_tac `s0` >> metis_tac[ld_stack_origin_fn_entry_state]
QED

Theorem ae_copy_use_available:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  n < LENGTH bb.bb_instructions /\ MEM (Var x) (EL n bb.bb_instructions).inst_operands /\
  FLOOKUP (assign_elim_copies fn) x = SOME r ==>
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) x
Proof
  strip_tac >>
  `(EL n bb.bb_instructions).inst_opcode <> PHI` by
    (strip_tac >> `x NOTIN FDOM (assign_elim_copy fn)` by
      metis_tac[assign_elim_phi_operand_kept, EL_MEM] >> fs[FLOOKUP_DEF]) >>
  irule def_on_all_paths_available >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses fn` (mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  disch_then (qspecl_then [`bb`,`EL n bb.bb_instructions`] mp_tac) >>
  simp[EL_MEM]
QED

Theorem ae_available_earlier:
  wf_function fn /\ MEM bb fn.fn_blocks /\ p <= n /\ n < LENGTH bb.bb_instructions /\
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) x /\
  (!m. p <= m /\ m < n ==> ~MEM x (EL m bb.bb_instructions).inst_outputs) ==>
  def_available_at fn bb (SOME (EL p bb.bb_instructions)) x
Proof
  strip_tac >> fs[def_available_at_def] >> qexistsl_tac [`def_bb`,`def_inst`] >>
  simp[] >> strip_tac >> gvs[] >>
  `j = n` by (irule inst_ids_el_eq >> qexistsl_tac [`bb`,`fn`] >> fs[wf_function_def]) >>
  `i < p` by (spose_not_then assume_tac >> `p <= i /\ i < n` by decide_tac >> metis_tac[]) >>
  qexistsl_tac [`i`,`p`] >> simp[] >> decide_tac
QED

Theorem ae_available_copy_value:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_entry_state fn s0 /\
  frame_reach C fn s0 inst s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  def_available_at fn bb (SOME inst) x /\ FLOOKUP (assign_elim_copies fn) x = SOME r ==>
  eval_operand r s = lookup_var x s
Proof
  strip_tac >> drule_all assign_elim_frame_direct_copy >> strip_tac >>
  `eval_operand (assign_elim_resolve (assign_elim_copy fn) (SUC (LENGTH (fn_insts fn))) (Var x)) s =
    eval_operand (Var x) s` by
    (irule assign_elim_eval_resolve >> simp[] >> metis_tac[]) >>
  fs[GSYM pin_subst_resolve, subst_op_map_def, eval_operand_def] >>
  qpat_x_assum `eval_operand _ s = lookup_var x s` mp_tac >> simp[]
QED

Theorem ae_copy_root_order:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ k < n /\ n < LENGTH bb.bb_instructions /\
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) x /\
  FLOOKUP (assign_elim_copies fn) x = SOME (Var v) /\
  MEM v (EL k bb.bb_instructions).inst_outputs ==>
  ?m. k < m /\ m < n /\ MEM x (EL m bb.bb_instructions).inst_outputs
Proof
  strip_tac >>
  `?src. FLOOKUP (assign_elim_copy fn) x = SOME src` by
    (fs[FLOOKUP_DEF] >> simp[]) >>
  drule assign_elim_copy_lookup >> strip_tac >>
  rename1 `is_forwardable_assign (phi_used_vars fn) di` >>
  rename1 `MEM di db.bb_instructions` >>
  `fn_dominates fn db.bb_label bb.bb_label` by
    (qpat_assum `def_available_at fn bb _ x` mp_tac >> PURE_REWRITE_TAC [def_available_at_def] >>
     strip_tac >> `def_inst = di` by metis_tac[ssa_form_output_unique, MEM] >>
     `def_bb = db` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
  `fn_reachable fn db.bb_label` by metis_tac[fn_dominates_dom_reachable] >>
  `ae_deleted fn di` by simp[ae_deleted_def] >>
  drule_all ae_copy_root >> strip_tac >>
  `subst_op_map (assign_elim_copies fn) src = Var v` by metis_tac[optionTheory.SOME_11] >>
  Cases_on `src` >> fs[subst_op_map_def] >>
  rename1 `di.inst_operands = [Var u]` >>
  `def_available_at fn db (SOME di) u` by
    (drule_all assign_elim_copy_available >> strip_tac >>
     rename1 `MEM di' db'.bb_instructions` >>
     `di' = di` by metis_tac[ssa_form_output_unique, MEM] >>
     `db' = db` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
  `subst_op_map (assign_elim_copies fn) (Var u) = Var v` by simp[subst_op_map_def] >>
  drule_all assign_elim_subst_available >> strip_tac >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  `MEM (EL k bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `fn_dominates fn bb.bb_label db.bb_label` by
    (qpat_assum `def_available_at fn db (SOME di) v` mp_tac >>
     PURE_REWRITE_TAC [def_available_at_def] >> strip_tac >>
     `def_inst = EL k bb.bb_instructions` by metis_tac[ssa_form_output_unique] >>
     `def_bb = bb` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
  `db = bb` by metis_tac[ao_fn_dominates_antisym, same_label_same_block] >>
  gvs[] >>
  `?m. m < n /\ EL m bb.bb_instructions = di` by
    (mp_tac (Q.INST [`db` |-> `bb`, `di` |-> `di`, `point` |-> `SOME (EL n bb.bb_instructions)`,
      `v` |-> `x`] assign_elim_available_writer) >>
     simp[] >> strip_tac >>
     `?i j. i < j /\ j < LENGTH bb.bb_instructions /\
           EL i bb.bb_instructions = di /\ EL j bb.bb_instructions = EL n bb.bb_instructions` by metis_tac[] >>
     `j = n` by (irule inst_ids_el_eq >> qexistsl_tac [`bb`,`fn`] >> fs[wf_function_def]) >>
     metis_tac[]) >>
  `k < m` by
    (mp_tac (Q.INST [`db` |-> `bb`, `di` |-> `EL k bb.bb_instructions`, `point` |-> `SOME di`,
        `v` |-> `v`] assign_elim_available_writer) >>
     simp[] >> strip_tac >>
     `?i j. i < j /\ j < LENGTH bb.bb_instructions /\
           EL i bb.bb_instructions = EL k bb.bb_instructions /\ EL j bb.bb_instructions = di` by metis_tac[] >>
     `i < LENGTH bb.bb_instructions /\ m < LENGTH bb.bb_instructions` by decide_tac >>
     `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
     `i = k` by (irule inst_ids_el_eq >> qexistsl_tac [`bb`,`fn`] >> simp[]) >>
     `j = m` by (irule inst_ids_el_eq >> qexistsl_tac [`bb`,`fn`] >> simp[]) >>
     decide_tac) >>
  qexists_tac `m` >> simp[]
QED
