Theory o2M2vPhiSccpEdgeScratch
Ancestors
  o2M2vMssaSccpEdgeScratch o2M2vMssaSccpOrderScratch
  phiSsa phiCopyRegion phiTransform phiDefs phiOrigins dfgDefs
  venomInst simplifyCfgDefs
  makeSsaCurrentLockstepShape sccpProofsBase sccpDefs venomWf venomWfProps
  venomFnInstsProofs sorting finite_map pred_set list

Theorem m2v_phi_edge_lookup_block:
  wf_function fn /\ wf_ssa fn /\ lookup_block v fn.fn_blocks = SOME bb ==>
  lookup_block v (phiTransform$transform_function fn).fn_blocks =
    SOME (phiTransform$transform_block (dfg_build_function fn) bb)
Proof
  strip_tac >> drule_all phi_transform_function_wf_ssa >> disch_then SUBST1_TAC >> simp[] >>
  irule lookup_block_map_relation >> simp[phiTransformTheory.transform_block_label]
QED

Theorem m2v_phi_edge_kept_member:
  (MEM i (phiTransform$transform_block dfg bb).bb_instructions /\
   i.inst_opcode = PHI) <=>
  (MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
   phi_single_origin dfg i = NONE)
Proof
  `!j. MEM j (transform_insts dfg bb.bb_instructions) <=>
       MEM j (MAP (phiTransform$transform_inst dfg) bb.bb_instructions)` by
    metis_tac[transform_insts_perm, PERM_MEM_EQ] >>
  simp[phiTransformTheory.transform_block_def, MEM_MAP] >>
  metis_tac[transform_inst_phi_iff, transform_inst_kept_phi, transform_inst_identity]
QED

Theorem m2v_phi_edge_block_outputs:
  wf_ssa fn /\ MEM bb fn.fn_blocks ==>
  ALL_DISTINCT (FLAT (MAP instruction_inst_outputs bb.bb_instructions)) /\
  ALL_DISTINCT (FLAT (MAP instruction_inst_outputs
    (phiTransform$transform_block dfg bb).bb_instructions))
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP instruction_inst_outputs bb.bb_instructions))` by
    metis_tac[wf_ssa_def, ssa_form_block_outputs_distinct] >>
  simp[phiTransformTheory.transform_block_def] >>
  `PERM (MAP instruction_inst_outputs (transform_insts dfg bb.bb_instructions))
        (MAP instruction_inst_outputs (MAP (phiTransform$transform_inst dfg) bb.bb_instructions))` by
    metis_tac[transform_insts_perm, PERM_SYM, PERM_MAP] >>
  drule PERM_FLAT >>
  simp[MAP_MAP_o, combinTheory.o_DEF, transform_inst_preserves_outputs, ETA_AX] >>
  metis_tac[ALL_DISTINCT_PERM]
QED

Theorem m2v_phi_edge_disjoint_blocks:
  wf_function fn /\ wf_ssa fn /\ MEM p fn.fn_blocks /\ MEM q fn.fn_blocks /\
  p.bb_label <> q.bb_label /\ MEM i p.bb_instructions /\ MEM x i.inst_outputs ==>
  !j. MEM j q.bb_instructions ==> ~MEM x j.inst_outputs
Proof
  rpt strip_tac >>
  `j = i` by metis_tac[wf_ssa_def, ssa_form_output_unique] >>
  `p = q` by metis_tac[wf_function_instruction_block] >> gvs[]
QED

Theorem m2v_phi_edge_selector:
  i.inst_outputs = [x] ==>
  sccp_eval_phi_for_edge u vs i =
  OPTION_MAP (\op. (x,const_eval_operand vs op)) (resolve_phi u i.inst_operands)
Proof
  strip_tac >> simp[sccp_eval_phi_for_edge_def, GSYM m2v_sccp_resolve_phi] >>
  Cases_on `FIND (\(l,v). l = u) (sccp_phi_pairs i.inst_operands)` >> simp[] >>
  rename1 `FIND _ _ = SOME pair` >> PairCases_on `pair` >> simp[]
QED

Theorem m2v_phi_edge_eval_output:
  sccp_eval_phi_for_edge u vs i = SOME (x,c) ==> i.inst_outputs = [x]
Proof
  Cases_on `i.inst_outputs` >> simp[sccp_eval_phi_for_edge_def] >>
  rename1 `_ = h::rest` >> Cases_on `rest` >>
  simp[sccp_eval_phi_for_edge_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem m2v_phi_edge_frame_inactive:
  !xs lat.
    (!i. MEM i xs /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs ==>
         sccp_eval_phi_for_edge u vs i = NONE) ==>
    const_lookup (sccp_eval_phis_for_edge u vs xs lat).sl_vals x =
    const_lookup lat.sl_vals x
Proof
  Induct >- simp[sccp_eval_phis_for_edge_def] >>
  rpt gen_tac >> strip_tac >>
  `!a. const_lookup (sccp_eval_phis_for_edge u vs xs a).sl_vals x =
       const_lookup a.sl_vals x` by (rpt gen_tac >> first_x_assum irule >> metis_tac[MEM]) >>
  simp[Once sccp_eval_phis_cons] >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `sccp_eval_phi_for_edge u vs h` >> simp[] >>
  rename1 `_ = SOME pair` >> PairCases_on `pair` >> simp[] >>
  `pair0 <> x` by metis_tac[m2v_phi_edge_eval_output, MEM, optionTheory.NOT_SOME_NONE] >>
  simp[const_lookup_def, FLOOKUP_UPDATE]
QED

(* Observe one destination name, whether the selector writes it or not. *)
Theorem m2v_phi_edge_lookup_writer:
  ALL_DISTINCT (FLAT (MAP instruction_inst_outputs xs)) /\
  MEM i xs /\ i.inst_opcode = PHI /\ i.inst_outputs = [x] /\
  (!j. MEM j xs /\ j.inst_opcode = PHI /\ MEM x j.inst_outputs ==> j = i) ==>
  const_lookup (sccp_eval_phis_for_edge u vs xs lat).sl_vals x =
    (case resolve_phi u i.inst_operands of
      NONE => const_lookup lat.sl_vals x
    | SOME op => const_eval_operand vs op)
Proof
  strip_tac >> Cases_on `resolve_phi u i.inst_operands`
  >- (simp[] >> irule m2v_phi_edge_frame_inactive >>
      `sccp_eval_phi_for_edge u vs i =
       OPTION_MAP (\op. (x,const_eval_operand vs op)) (resolve_phi u i.inst_operands)` by
        (irule m2v_phi_edge_selector >> simp[]) >>
      fs[] >> metis_tac[]) >>
  simp[] >> irule m2v_sccp_edge_phis_write >>
  metis_tac[m2v_sccp_eval_phi_resolve]
QED

Theorem m2v_phi_edge_phi_word_shape:
  fn_inst_wf fn /\ MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode = PHI /\ MEM x i.inst_outputs ==>
  i.inst_outputs = [x] /\ phi_well_formed i.inst_operands
Proof
  strip_tac >> `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  pop_assum mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  strip_tac >> gvs[]
QED

Theorem m2v_phi_edge_operand_word:
  (!x c. const_lookup a x = CL_Const c ==> const_lookup b x = CL_Const c) /\
  const_eval_operand a op = CL_Const c ==>
  const_eval_operand b op = CL_Const c
Proof
  Cases_on `op` >> simp[const_eval_operand_def] >> metis_tac[]
QED

Theorem m2v_phi_edge_keep_word:
  wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
  const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
                  (a with sl_targets := FEMPTY)).sl_vals x = CL_Const c /\
  ~(?i root. MEM i bb.bb_instructions /\ phi_single_origin dfg i = SOME root /\
             MEM x i.inst_outputs) ==>
  const_lookup (sccp_eval_phis_for_edge u b.sl_vals
                  (phiTransform$transform_block dfg bb).bb_instructions
                  (b with sl_targets := FEMPTY)).sl_vals x = CL_Const c
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `?i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs`
  >- (pop_assum strip_assume_tac >>
      `phi_single_origin dfg i = NONE` by (Cases_on `phi_single_origin dfg i` >> metis_tac[]) >>
      `i.inst_outputs = [x]` by metis_tac[m2v_phi_edge_phi_word_shape] >>
      `!j. MEM j bb.bb_instructions /\ MEM x j.inst_outputs ==> j = i` by
        metis_tac[wf_ssa_def, ssa_form_output_unique] >>
      `MEM i (phiTransform$transform_block dfg bb).bb_instructions` by
        metis_tac[m2v_phi_edge_kept_member] >>
      drule_all m2v_phi_edge_block_outputs >> disch_then strip_assume_tac >>
      `!j. MEM j (phiTransform$transform_block dfg bb).bb_instructions /\
           j.inst_opcode = PHI /\ MEM x j.inst_outputs ==> j = i` by
        metis_tac[m2v_phi_edge_kept_member] >>
      `!vs lat. const_lookup (sccp_eval_phis_for_edge u vs bb.bb_instructions lat).sl_vals x =
                  (case resolve_phi u i.inst_operands of NONE => const_lookup lat.sl_vals x
                   | SOME op => const_eval_operand vs op)` by
        (rpt gen_tac >> irule m2v_phi_edge_lookup_writer >> metis_tac[]) >>
      `!vs lat. const_lookup (sccp_eval_phis_for_edge u vs
                 (phiTransform$transform_block dfg bb).bb_instructions lat).sl_vals x =
                  (case resolve_phi u i.inst_operands of NONE => const_lookup lat.sl_vals x
                   | SOME op => const_eval_operand vs op)` by
        (rpt gen_tac >> irule m2v_phi_edge_lookup_writer >> metis_tac[]) >>
      Cases_on `resolve_phi u i.inst_operands` >> fs[] >>
      metis_tac[m2v_phi_edge_operand_word]) >>
  `!j. MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==> ~MEM x j.inst_outputs` by
    metis_tac[] >>
  `!j. MEM j (phiTransform$transform_block dfg bb).bb_instructions /\ j.inst_opcode = PHI ==>
       ~MEM x j.inst_outputs` by metis_tac[m2v_phi_edge_kept_member] >>
  fs[m2v_sccp_edge_phis_frame]
QED

Theorem m2v_phi_edge_written_word:
  wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs /\
  const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
                  (a with sl_targets := FEMPTY)).sl_vals x = CL_Const c /\
  const_lookup a.sl_vals x <> CL_Const c ==>
  ?z. resolve_phi u i.inst_operands = SOME (Var z) /\
      const_lookup a.sl_vals z = CL_Const c
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all m2v_phi_edge_phi_word_shape >> disch_then strip_assume_tac >>
  drule_all m2v_phi_edge_block_outputs >> disch_then strip_assume_tac >>
  `!j. MEM j bb.bb_instructions /\ j.inst_opcode = PHI /\ MEM x j.inst_outputs ==> j = i` by
    metis_tac[wf_ssa_def, ssa_form_output_unique] >>
  `const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
                   (a with sl_targets := FEMPTY)).sl_vals x =
   (case resolve_phi u i.inst_operands of NONE => const_lookup a.sl_vals x
     | SOME op => const_eval_operand a.sl_vals op)` by
    (mp_tac (Q.INST [`lat` |-> `a with sl_targets := FEMPTY`, `vs` |-> `a.sl_vals`,
                     `xs` |-> `bb.bb_instructions`] m2v_phi_edge_lookup_writer) >> simp[]) >>
  Cases_on `resolve_phi u i.inst_operands` >> fs[] >>
  drule_all resolve_phi_well_formed >> strip_tac >> gvs[const_eval_operand_def]
QED

Theorem m2v_phi_edge_copy_word:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM ub fn.fn_blocks /\ MEM bb fn.fn_blocks /\ ub.bb_label <> bb.bb_label /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
  (!S root z c. copy_region fn S {root} /\ root NOTIN S /\
    z IN S UNION {root} /\ const_lookup a.sl_vals z = CL_Const c ==>
    const_lookup a.sl_vals root = CL_Const c /\
    (?i. MEM i ub.bb_instructions /\ MEM root i.inst_outputs)) /\
  MEM i bb.bb_instructions /\ phi_single_origin (dfg_build_function fn) i = SOME root /\
  MEM x i.inst_outputs /\
  const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
                  (a with sl_targets := FEMPTY)).sl_vals x = CL_Const c ==>
  const_lookup (sccp_eval_phis_for_edge u b.sl_vals
     (phiTransform$transform_block (dfg_build_function fn) bb).bb_instructions
     (b with sl_targets := FEMPTY)).sl_vals root = CL_Const c /\
  (!j. MEM j bb.bb_instructions ==> ~MEM root j.inst_outputs)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  drule_all phi_single_origin_copy_region >>
  disch_then (qx_choose_then `out` (qx_choose_then `region` strip_assume_tac)) >>
  `i.inst_opcode = PHI` by metis_tac[phi_single_origin_boundary, is_phi_inst_def] >>
  `const_lookup a.sl_vals x <> CL_Const c` by
    (strip_tac >>
     qpat_assum `!S root z c. _ ==> _`
       (qspecl_then [`{}`,`x`,`x`,`c`] mp_tac) >>
     simp[copy_region_empty] >>
     metis_tac[m2v_phi_edge_disjoint_blocks]) >>
  drule_all m2v_phi_edge_written_word >> strip_tac >>
  `x IN region` by fs[] >>
  drule_all copy_region_inst_inputs >> strip_tac >> fs[] >>
  `z IN region UNION {root}` by
    (fs[SUBSET_DEF] >> metis_tac[resolve_phi_in_operands]) >>
  qpat_assum `!S root z c. _ ==> _`
    (qspecl_then [`region`,`root`,`z`,`c`] mp_tac) >>
  (impl_tac >- fs[]) >> strip_tac >>
  `!j. MEM j bb.bb_instructions ==> ~MEM root j.inst_outputs` by
    (rename1 `MEM wr ub.bb_instructions` >>
     mp_tac (Q.INST [`p` |-> `ub`, `q` |-> `bb`, `i` |-> `wr`, `x` |-> `root`]
                  m2v_phi_edge_disjoint_blocks) >> simp[]) >>
  `!j. MEM j (phiTransform$transform_block (dfg_build_function fn) bb).bb_instructions /\
       j.inst_opcode = PHI ==> ~MEM root j.inst_outputs` by
    metis_tac[m2v_phi_edge_kept_member] >>
  simp[m2v_sccp_edge_phis_frame]
QED

Theorem m2v_phi_edge_pseudo:
  wf_ssa fn /\ MEM bb fn.fn_blocks /\ MEM p fn.fn_blocks /\ MEM i p.bb_instructions /\
  is_pseudo i.inst_opcode /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs /\
  (const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) ==>
  const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
                   (a with sl_targets := FEMPTY)).sl_vals x = CL_Top \/
  const_lookup (sccp_eval_phis_for_edge u a.sl_vals bb.bb_instructions
                   (a with sl_targets := FEMPTY)).sl_vals x = CL_Bottom
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!j. MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==> ~MEM x j.inst_outputs` by
    metis_tac[wf_ssa_def, ssa_form_output_unique] >>
  simp[m2v_sccp_edge_phis_frame]
QED

Theorem m2v_phi_sccp_edge_refine:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM ub fn.fn_blocks /\ lookup_block v fn.fn_blocks = SOME bb /\
  ub.bb_label = u /\ u <> v /\
  a.sl_executable /\ b.sl_executable /\
  FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
  (!x p i. MEM p fn.fn_blocks /\ MEM i p.bb_instructions /\
    is_pseudo i.inst_opcode /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom) /\
  (!S root z c. copy_region fn S {root} /\ root NOTIN S /\
    z IN S UNION {root} /\ const_lookup a.sl_vals z = CL_Const c ==>
    const_lookup a.sl_vals root = CL_Const c /\
    (?i. MEM i ub.bb_instructions /\ MEM root i.inst_outputs)) /\
  s = sccp_edge_transfer fn u v a /\
  t = sccp_edge_transfer (phiTransform$transform_function fn) u v b ==>
  s.sl_executable /\ t.sl_executable /\ s.sl_targets = FEMPTY /\ t.sl_targets = FEMPTY /\
  (!x p i. MEM p fn.fn_blocks /\ MEM i p.bb_instructions /\
    is_pseudo i.inst_opcode /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup s.sl_vals x = CL_Top \/ const_lookup s.sl_vals x = CL_Bottom) /\
  (!x c. const_lookup s.sl_vals x = CL_Const c /\
    ~(?i root. MEM i bb.bb_instructions /\ phi_single_origin (dfg_build_function fn) i = SOME root /\
               MEM x i.inst_outputs) ==> const_lookup t.sl_vals x = CL_Const c) /\
  (!i root x c. MEM i bb.bb_instructions /\ phi_single_origin (dfg_build_function fn) i = SOME root /\
      MEM x i.inst_outputs /\ const_lookup s.sl_vals x = CL_Const c ==>
    const_lookup t.sl_vals root = CL_Const c /\
    (!j. MEM j bb.bb_instructions ==> ~MEM root j.inst_outputs))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule lookup_block_member_label >> disch_then strip_assume_tac >>
  drule_all m2v_phi_edge_lookup_block >> strip_tac >>
  simp[sccp_edge_transfer_def, m2v_sccp_edge_phis_metadata] >>
  conj_tac
  >- (rpt strip_tac >> irule m2v_phi_edge_pseudo >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> irule m2v_phi_edge_keep_word >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> irule m2v_phi_edge_copy_word >> simp[] >>
  qexistsl [`a`,`i`,`ub`,`x`] >> fs[] >> first_assum ACCEPT_TAC
QED
