Theory assignElimDataflow
Ancestors
  assignElimStructure assignElimMap assignElimStep
  assignElimDefs passSharedDefs venomInst venomWf venomWfProps cfgNormBase
  finite_map list rich_list relation arithmetic

Triviality pin_path_writer:
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\ MEM w di.inst_outputs /\
  w NOTIN FDOM (assign_elim_copy fn) ==>
  ?b i. MEM b (assign_elim_function fn).fn_blocks /\ MEM i b.bb_instructions /\
        b.bb_label = db.bb_label /\ MEM w i.inst_outputs
Proof
  strip_tac >> drule_all pin_writer_kept >> strip_tac >>
  qexistsl [`db with bb_instructions := FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) db.bb_instructions)`,
    `if di.inst_opcode = PHI then di else subst_operands_map (assign_elim_copies fn) di`] >>
  simp[pin_block_mem, pin_list_mem] >> conj_tac
  >- (qexists_tac `db` >> simp[]) >> qexists_tac `di` >> simp[]
QED

Theorem pin_def_on_paths:
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn /\
  MEM bb fn.fn_blocks /\ w NOTIN FDOM (assign_elim_copy fn) /\
  (case point of NONE => T | SOME i => ~is_forwardable_assign (phi_used_vars fn) i) /\
  def_on_all_paths fn bb point w ==>
  def_on_all_paths (assign_elim_function fn)
    (bb with bb_instructions := FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions))
    (OPTION_MAP (\i. if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies fn) i) point) w
Proof
  strip_tac >> simp[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `def_on_all_paths fn bb point w` mp_tac >>
  simp[def_on_all_paths_def] >> disch_then (qspec_then `path` mp_tac) >>
  `is_fn_path fn path` by metis_tac[pin_path] >> fs[pin_entry_label] >> strip_tac
  >- (disj1_tac >> drule_all pin_path_writer >> strip_tac >>
      qexistsl [`k`,`b`,`i`] >> simp[]) >>
  disj2_tac >>
  rename1 `i < LENGTH bb.bb_instructions` >>
  `MEM (EL i bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `~is_forwardable_assign (phi_used_vars fn) (EL i bb.bb_instructions)` by metis_tac[pin_writer_kept] >>
  Cases_on `point` >> gvs[]
  >- (`MEM (if (EL i bb.bb_instructions).inst_opcode = PHI then EL i bb.bb_instructions
           else subst_operands_map (assign_elim_copies fn) (EL i bb.bb_instructions))
         (FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions))` by
       (simp[pin_list_mem] >> qexists_tac `EL i bb.bb_instructions` >> simp[]) >>
      pop_assum (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `j < LENGTH (FLAT _)` >> qexists_tac `j` >> simp[] >> metis_tac[pin_kept_fields]) >>
  drule_all pin_list_order >> disch_then (qspec_then `assign_elim_copies fn`
    (qx_choose_then `newi` (qx_choose_then `newj` strip_assume_tac))) >>
  qexists_tac `newi` >> simp[] >>
  qexists_tac `newj` >> simp[]
QED

Triviality pin_def_unreachable:
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn /\
  ~fn_reachable fn bb.bb_label ==>
  def_on_all_paths (assign_elim_function fn)
    (bb with bb_instructions := FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions)) point w
Proof
  strip_tac >> simp[def_on_all_paths_def] >> rpt strip_tac >>
  `fn_entry_label fn = SOME (HD path)` by metis_tac[pin_entry_label] >>
  `fn_reachable fn (HD path)` by simp[fn_reachable_def] >>
  `is_fn_path fn path` by metis_tac[pin_path] >>
  `MEM bb.bb_label path` by metis_tac[LAST_MEM] >>
  metis_tac[is_fn_path_all_reachable]
QED

Triviality pin_var_operand:
  MEM (Var w) (subst_operands_map m i).inst_operands ==>
  ?v. MEM (Var v) i.inst_operands /\ subst_op_map m (Var v) = Var w
Proof
  simp[subst_operands_map_def, MEM_MAP] >> rpt strip_tac >>
  Cases_on `y` >> gvs[subst_op_map_def] >> metis_tac[subst_op_map_def]
QED

Triviality pin_ordinary_def:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode <> PHI /\
  ~is_forwardable_assign (phi_used_vars fn) i /\
  MEM (Var w) (subst_operands_map (assign_elim_copies fn) i).inst_operands ==>
  def_on_all_paths (assign_elim_function fn)
    (bb with bb_instructions := FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions))
    (SOME (subst_operands_map (assign_elim_copies fn) i)) w
Proof
  strip_tac >> Cases_on `fn_reachable fn bb.bb_label`
  >- (drule pin_var_operand >> strip_tac >>
      `def_on_all_paths fn bb (SOME i) v` by (fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
      `def_available_at fn bb (SOME i) v` by metis_tac[def_on_all_paths_available] >>
      drule_all assign_elim_subst_available >> strip_tac >>
      `def_on_all_paths fn bb (SOME i) w` by metis_tac[def_available_on_all_paths] >>
      mp_tac (Q.INST [`point` |-> `SOME i`] pin_def_on_paths) >> simp[]) >>
  metis_tac[pin_def_unreachable]
QED

Theorem assign_elim_preserves_defs_reach_uses:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_inst_wf fn /\
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn ==>
  fn_defs_reach_uses (assign_elim_function fn)
Proof
  strip_tac >> simp[fn_defs_reach_uses_def, pin_block_mem] >>
  rpt gen_tac >> strip_tac >> gvs[pin_list_mem] >>
  rename1 `MEM i bb.bb_instructions` >>
  Cases_on `i.inst_opcode = PHI`
  >- (gvs[] >> rpt gen_tac >> strip_tac >> gvs[pin_block_mem] >>
      rename1 `MEM pb fn.fn_blocks` >>
      `def_on_all_paths fn pb NONE v` by
        (fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
      `MEM (Var v) i.inst_operands` by metis_tac[phi_pairs_mem_var] >>
      `v NOTIN FDOM (assign_elim_copy fn)` by metis_tac[assign_elim_phi_operand_kept] >>
      mp_tac (Q.INST [`bb` |-> `pb`,`w` |-> `v`,`point` |-> `NONE`] pin_def_on_paths) >> simp[]) >>
  `(subst_operands_map (assign_elim_copies fn) i).inst_opcode <> PHI` by simp[subst_operands_map_def] >>
  simp[] >> rpt strip_tac >> irule pin_ordinary_def >> simp[]
QED
