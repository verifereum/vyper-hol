Theory o2M2vPhiSccpCopyScratch
Ancestors
  phiCopyRegion phiDefs sccpDefs sccpProofsBase
  venomInst venomWf venomWfProps venomFnInstsProofs
  finite_map list rich_list pred_set

Theorem m2v_phi_sccp_lookup_frame:
  ~MEM x i.inst_outputs ==>
  const_lookup (sccp_transfer_inst fn i a).sl_vals x = const_lookup a.sl_vals x
Proof
  simp[const_lookup_def, sccp_transfer_non_output_flookup]
QED

Theorem m2v_phi_sccp_fold_frame:
  !xs a. (!i. MEM i xs ==> ~MEM x i.inst_outputs) ==>
  const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_vals x =
  const_lookup a.sl_vals x
Proof
  Induct >> simp[] >> rpt strip_tac >> simp[m2v_phi_sccp_lookup_frame]
QED

Theorem m2v_phi_sccp_start_lookup[simp]:
  const_lookup (sccp_bottom with sl_executable := T).sl_vals x = CL_Top
Proof
  simp[sccp_bottom_def, const_lookup_def]
QED

Theorem m2v_phi_sccp_start_const_writer:
  const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) xs).sl_vals x = CL_Const c ==>
  ?i. MEM i xs /\ MEM x i.inst_outputs
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `!i. MEM i xs ==> ~MEM x i.inst_outputs` by metis_tac[] >>
  metis_tac[m2v_phi_sccp_fold_frame, m2v_phi_sccp_start_lookup, const_val_distinct]
QED

Theorem m2v_phi_sccp_copy_assign:
  i.inst_opcode = ASSIGN /\ i.inst_outputs = [x] /\
  assign_var_operand i = SOME y ==>
  const_lookup (sccp_transfer_inst fn i a).sl_vals x =
  if a.sl_executable then const_lookup a.sl_vals y else const_lookup a.sl_vals x
Proof
  strip_tac >>
  `i.inst_operands = [Var y]` by
    (Cases_on `i.inst_operands` >> gvs[assign_var_operand_def] >>
     Cases_on `t` >> gvs[] >> Cases_on `h` >> gvs[]) >>
  simp[sccp_transfer_inst_def, is_terminator_def, const_eval_operand_def,
       const_lookup_def, FLOOKUP_UPDATE] >>
  Cases_on `a.sl_executable` >> simp[FLOOKUP_UPDATE]
QED

(* A copy can use the exit only after some instruction has supplied its word.
   A fresh write to the exit therefore cannot invalidate any older word. *)
Theorem m2v_phi_sccp_copy_prefix:
  wf_ssa fn /\ MEM ub fn.fn_blocks /\ copy_region fn region {root} /\ root NOTIN region ==>
  !xs. EVERY (\i. MEM i ub.bb_instructions) xs /\
       ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) xs)) ==>
  !z c. z IN region UNION {root} /\
    const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (sccp_bottom with sl_executable := T) xs).sl_vals z = CL_Const c ==>
    const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (sccp_bottom with sl_executable := T) xs).sl_vals root = CL_Const c
Proof
  strip_tac >> ho_match_mp_tac SNOC_INDUCT >>
  simp[SNOC_APPEND, FOLDL_APPEND, ALL_DISTINCT_APPEND, EVERY_APPEND] >>
  conj_tac >- simp[sccp_bottom_def, const_lookup_def] >>
  rpt strip_tac >> gvs[] >>
  rename1 `MEM i ub.bb_instructions` >>
  qabbrev_tac `a = FOLDL (\lat j. sccp_transfer_inst fn j lat)
    (sccp_bottom with sl_executable := T) xs` >>
  Cases_on `MEM z i.inst_outputs`
  >- (drule_all copy_region_inst_inputs >> disch_then strip_assume_tac
      >- (fs[sccp_transfer_phi_identity] >> metis_tac[]) >>
      `~MEM root i.inst_outputs` by (simp[] >> metis_tac[]) >>
      simp[m2v_phi_sccp_lookup_frame] >>
      drule_all m2v_phi_sccp_copy_assign >>
      disch_then (qspecl_then [`fn`, `a`] assume_tac) >>
      Cases_on `a.sl_executable` >> fs[] >> metis_tac[]) >>
  fs[m2v_phi_sccp_lookup_frame] >>
  `const_lookup a.sl_vals root = CL_Const c` by metis_tac[] >>
  `~MEM root i.inst_outputs` by
    (`?j. MEM j xs /\ MEM root j.inst_outputs` by
       (irule m2v_phi_sccp_start_const_writer >> metis_tac[Abbr `a`]) >>
     `MEM root (FLAT (MAP (\j. j.inst_outputs) xs))` by
       (simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
     metis_tac[]) >>
  simp[m2v_phi_sccp_lookup_frame]
QED

Theorem m2v_phi_sccp_copy_const:
  wf_function fn /\ wf_ssa fn /\ MEM ub fn.fn_blocks /\
  copy_region fn region {root} /\ root NOTIN region /\
  a = FOLDL (\lat i. sccp_transfer_inst fn i lat)
        (sccp_bottom with sl_executable := T) ub.bb_instructions /\
  z IN region UNION {root} /\ const_lookup a.sl_vals z = CL_Const c ==>
  const_lookup a.sl_vals root = CL_Const c /\
  (?i. MEM i ub.bb_instructions /\ MEM root i.inst_outputs)
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ub.bb_instructions))` by
    metis_tac[wf_ssa_def, ssa_form_block_outputs_distinct] >>
  conj_asm1_tac
  >- (gvs[] >> irule m2v_phi_sccp_copy_prefix >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  metis_tac[m2v_phi_sccp_start_const_writer]
QED

Theorem m2v_phi_sccp_pseudo_output:
  is_pseudo i.inst_opcode /\ MEM x i.inst_outputs /\
  (const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) ==>
  const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Top \/
  const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Bottom
Proof
  `!opc. is_pseudo opc ==>
       ~is_terminator opc /\ opc <> ASSIGN /\ ~is_sccp_foldable opc` by
    (Cases >> simp[is_pseudo_def, is_terminator_def, is_sccp_foldable_def]) >>
  strip_tac >>
  Cases_on `~a.sl_executable \/ i.inst_opcode = PHI` >>
  gvs[sccp_transfer_inst_def] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
   ~is_sccp_foldable i.inst_opcode` by metis_tac[] >>
  `FLOOKUP (FOLDL (\m v. m |+ (v,CL_Bottom)) a.sl_vals i.inst_outputs) x =
   SOME CL_Bottom` by simp[foldl_fupdate_bottom] >>
  Cases_on `i.inst_outputs` >> gvs[] >> Cases_on `t` >>
  gvs[const_lookup_def, FLOOKUP_UPDATE]
QED

Theorem m2v_phi_sccp_pseudo_fold:
  ssa_form fn /\ MEM p (fn_insts fn) /\ is_pseudo p.inst_opcode /\
  MEM x p.inst_outputs ==>
  !xs a. EVERY (\i. MEM i (fn_insts fn)) xs /\
    (const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) ==>
    const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_vals x = CL_Top \/
    const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_vals x = CL_Bottom
Proof
  strip_tac >> Induct >> simp[] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac assume_tac) >>
  first_x_assum irule >> simp[] >>
  Cases_on `MEM x h.inst_outputs`
  >- (`h = p` by metis_tac[ssa_outputs_same_inst, fn_insts_def] >>
      metis_tac[m2v_phi_sccp_pseudo_output]) >>
  simp[m2v_phi_sccp_lookup_frame]
QED

Theorem m2v_phi_sccp_start_pseudos:
  wf_function fn /\ wf_ssa fn /\ MEM ub fn.fn_blocks /\
  a = FOLDL (\lat i. sccp_transfer_inst fn i lat)
        (sccp_bottom with sl_executable := T) ub.bb_instructions /\
  MEM p (fn_insts fn) /\ is_pseudo p.inst_opcode /\ p.inst_opcode <> PHI /\
  MEM x p.inst_outputs ==>
  const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom
Proof
  strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `EVERY (\i. MEM i (fn_insts fn)) ub.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  gvs[] >> irule m2v_phi_sccp_pseudo_fold >> metis_tac[m2v_phi_sccp_start_lookup]
QED
