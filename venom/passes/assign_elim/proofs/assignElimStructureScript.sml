Theory assignElimStructure
Ancestors
  assignElimDefs assignElimMap simplifyCfgDataflow[qualified, ignore_grammar]
  passSharedDefs passTransform passSimulationProps venomState venomInst venomWf venomWfProps
  venomFnInstsProofs finite_map list rich_list arithmetic

Theorem pin_block_mem:
  MEM b (assign_elim_function fn).fn_blocks <=>
    ?bb. MEM bb fn.fn_blocks /\ b = bb with bb_instructions :=
      FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions)
Proof
  simp[assign_elim_function_def, function_map_transform_def, MEM_MAP] >> metis_tac[]
QED

Theorem pin_list_mem:
  MEM inst (FLAT (MAP (assign_elim_inst pv m) xs)) <=>
  ?i. MEM i xs /\ ~is_forwardable_assign pv i /\
      inst = (if i.inst_opcode = PHI then i else subst_operands_map m i)
Proof
  Induct_on `xs` >> simp[assign_elim_inst_def, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  Cases_on `is_forwardable_assign pv h` >> simp[] >> Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Theorem pin_kept_fields[simp]:
  (if i.inst_opcode = PHI then i else subst_operands_map m i).inst_opcode = i.inst_opcode /\
  (if i.inst_opcode = PHI then i else subst_operands_map m i).inst_outputs = i.inst_outputs /\
  (if i.inst_opcode = PHI then i else subst_operands_map m i).inst_id = i.inst_id
Proof
  rw[subst_operands_map_def]
QED

Theorem pin_writer_kept:
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v i.inst_outputs /\
  v NOTIN FDOM (assign_elim_copy fn) ==>
  ~is_forwardable_assign (phi_used_vars fn) i
Proof
  strip_tac >> strip_tac >> drule assign_elim_forwardable_shape >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  gvs[assign_elim_copy_domain] >> metis_tac[]
QED

Theorem pin_list_order:
  !xs a b. a < b /\ b < LENGTH xs /\
    ~is_forwardable_assign pv (EL a xs) /\ ~is_forwardable_assign pv (EL b xs) ==>
    ?j k. j < k /\ k < LENGTH (FLAT (MAP (assign_elim_inst pv m) xs)) /\
      EL j (FLAT (MAP (assign_elim_inst pv m) xs)) =
        (if (EL a xs).inst_opcode = PHI then EL a xs else subst_operands_map m (EL a xs)) /\
      EL k (FLAT (MAP (assign_elim_inst pv m) xs)) =
        (if (EL b xs).inst_opcode = PHI then EL b xs else subst_operands_map m (EL b xs))
Proof
  Induct >- simp[] >> rpt gen_tac >> Cases_on `b` >- simp[] >> Cases_on `a`
  >- (simp[assign_elim_inst_def] >> rpt strip_tac >>
      `MEM (if (EL n xs).inst_opcode = PHI then EL n xs else subst_operands_map m (EL n xs))
         (FLAT (MAP (assign_elim_inst pv m) xs))` by
        (simp[pin_list_mem] >> qexists_tac `EL n xs` >> simp[EL_MEM]) >>
      fs[MEM_EL] >> rename1 `k < LENGTH (FLAT _)` >>
      qexistsl [`0`,`SUC k`] >> Cases_on `h.inst_opcode = PHI` >> simp[]) >>
  simp[assign_elim_inst_def] >> strip_tac >>
  first_x_assum (qspecl_then [`n'`,`n`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `is_forwardable_assign pv h` >> simp[]
  >- metis_tac[] >>
  qexistsl [`SUC j`,`SUC k`] >> Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Theorem pin_list_last:
  !xs. xs <> [] /\ ~is_forwardable_assign pv (LAST xs) ==>
    FLAT (MAP (assign_elim_inst pv m) xs) <> [] /\
    LAST (FLAT (MAP (assign_elim_inst pv m) xs)) =
      (if (LAST xs).inst_opcode = PHI then LAST xs else subst_operands_map m (LAST xs))
Proof
  Induct >- simp[] >> gen_tac >> Cases_on `xs = []`
  >- (Cases_on `h.inst_opcode = PHI` >> gvs[assign_elim_inst_def]) >>
  `LAST (h::xs) = LAST xs` by (Cases_on `xs` >> gvs[]) >>
  simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >> simp[LAST_APPEND_NOT_NIL]
QED

Triviality pin_get_label:
  !op. (!v l. op = Var v ==> FLOOKUP m v <> SOME (Label l)) ==>
    get_label (subst_op_map m op) = get_label op
Proof
  Cases >> simp[subst_op_map_def, get_label_def] >> rpt strip_tac >>
  Cases_on `FLOOKUP m s` >> simp[get_label_def] >>
  rename1 `FLOOKUP m s = SOME src` >> Cases_on `src` >> gvs[get_label_def]
QED

Triviality pin_label_list:
  !ops. (!v l. MEM (Var v) ops ==> FLOOKUP m v <> SOME (Label l)) ==>
  MAP get_label (MAP (subst_op_map m) ops) = MAP get_label ops
Proof
  Induct >> simp[] >> metis_tac[pin_get_label]
QED

Theorem pin_block_succs:
  bb_well_formed bb /\
  (!i v l. MEM i bb.bb_instructions /\ is_terminator i.inst_opcode /\ MEM (Var v) i.inst_operands ==>
    FLOOKUP m v <> SOME (Label l)) ==>
  bb_succs (bb with bb_instructions := FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions)) = bb_succs bb
Proof
  strip_tac >> fs[bb_well_formed_def] >>
  `~is_forwardable_assign pv (LAST bb.bb_instructions)` by
    metis_tac[assign_elim_forwardable_shape, EVAL ``is_terminator ASSIGN``] >>
  `((LAST bb.bb_instructions).inst_opcode <> PHI)` by metis_tac[EVAL ``is_terminator PHI``] >>
  drule_all pin_list_last >> disch_then (qspec_then `m` strip_assume_tac) >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by metis_tac[LAST_MEM] >>
  `MAP get_label (MAP (subst_op_map m) (LAST bb.bb_instructions).inst_operands) =
   MAP get_label (LAST bb.bb_instructions).inst_operands` by (irule pin_label_list >> metis_tac[]) >>
  simp[bb_succs_def, get_successors_def, subst_operands_map_def] >>
  Cases_on `bb.bb_instructions` >> Cases_on `FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions)` >> gvs[subst_operands_map_def]
QED

Theorem pin_cfg_edge:
  wf_function fn /\
  (!bb inst v l. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      is_terminator inst.inst_opcode /\ MEM (Var v) inst.inst_operands ==>
      FLOOKUP (assign_elim_copies fn) v <> SOME (Label l)) ==>
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn
Proof
  strip_tac >> rw[FUN_EQ_THM, fn_cfg_edge_def, pin_block_mem] >>
  `!bb. MEM bb fn.fn_blocks ==> bb_succs (bb with bb_instructions :=
      FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions)) = bb_succs bb` by
    (rpt strip_tac >> irule pin_block_succs >> gvs[wf_function_def] >> metis_tac[]) >>
  eq_tac >> rpt strip_tac >> gvs[]
  >- (rename1 `MEM org fn.fn_blocks` >> qexists_tac `org` >> simp[]) >>
  rename1 `MEM org fn.fn_blocks` >>
  qexists_tac `org with bb_instructions := FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) org.bb_instructions)` >>
  simp[] >> qexists_tac `org` >> simp[]
QED

Theorem pin_entry_label:
  fn_entry_label (assign_elim_function fn) = fn_entry_label fn
Proof
  simp[assign_elim_function_def] >> irule fmt_preserves_entry_label >> simp[]
QED

Theorem pin_path:
  fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn ==>
  !path. is_fn_path (assign_elim_function fn) path = is_fn_path fn path
Proof
  simp[FUN_EQ_THM] >> metis_tac[simplifyCfgDataflowTheory.is_fn_path_edge_mono]
QED

Theorem assign_elim_output_inst:
  MEM out (fn_insts (assign_elim_function fn)) ==>
  ?i. MEM i (fn_insts fn) /\
      out = if i.inst_opcode = PHI then i
            else subst_operands_map (assign_elim_copies fn) i
Proof
  strip_tac >> drule fn_insts_mem_block >> simp[pin_block_mem] >>
  rpt strip_tac >> gvs[pin_list_mem] >> metis_tac[MEM_fn_insts]
QED

Theorem assign_elim_function_invoke_origin:
  fn_inst_wf fn /\ MEM out (fn_insts (assign_elim_function fn)) /\
  out.inst_opcode = INVOKE /\ out.inst_operands = Label name :: args ==>
  ?i original. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
               i.inst_operands = Label name :: original
Proof
  strip_tac >> drule assign_elim_output_inst >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def] >>
  gvs[inst_wf_def, subst_op_map_def] >> metis_tac[]
QED
