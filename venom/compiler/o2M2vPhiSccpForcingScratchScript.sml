Theory o2M2vPhiSccpForcingScratch
Ancestors
  o2M2vStoreLineScratch o2M2vPhiSccpCopyScratch o2M2vPhiSccpBlockScratch
  o2M2vPhiSccpEdgeScratch phiTransform phiCopyRegion phiOrigins dfgDefs
  venomInst venomWf venomWfProps venomFnInstsProofs sccpDefs
  list rich_list finite_map pred_set simplifyCfgDefs

Theorem m2v_phi_sccp_last:
  bb_well_formed bb ==>
  (phiTransform$transform_block dfg bb).bb_instructions <> [] /\
  LAST (phiTransform$transform_block dfg bb).bb_instructions = LAST bb.bb_instructions
Proof
  strip_tac >> drule m2v_phi_sccp_layout >>
  disch_then (qspec_then `dfg` strip_assume_tac) >>
  qpat_x_assum `j = LAST _` kall_tac >> simp[LAST_APPEND]
QED

Theorem m2v_phi_sccp_start_block:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  ((LAST bb.bb_instructions).inst_opcode = JMP \/ (LAST bb.bb_instructions).inst_opcode = JNZ) /\
  a = FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (sccp_bottom with sl_executable := T) bb.bb_instructions /\
  b = FOLDL (\lat i. sccp_transfer_inst (phiTransform$transform_function fn) i lat)
      (sccp_bottom with sl_executable := T)
      (phiTransform$transform_block (dfg_build_function fn) bb).bb_instructions ==>
  a.sl_executable /\ b.sl_executable /\
  (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c) /\
  (!w. FDOM a.sl_targets = {w} ==> FDOM b.sl_targets = {w})
Proof
  strip_tac >> irule m2v_phi_sccp_block_refine >>
  qexistsl [`sccp_bottom with sl_executable := T`, `sccp_bottom with sl_executable := T`, `bb`, `fn`] >>
  simp[sccp_bottom_def,const_lookup_def] >> metis_tac[]
QED

Theorem m2v_phi_sccp_run_jmp_enabled:
  xs <> [] /\ (LAST xs).inst_opcode = JMP /\ (LAST xs).inst_operands = [Label v] /\
  a.sl_executable ==>
  FLOOKUP (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_targets v <> NONE
Proof
  Cases_on `xs` using SNOC_CASES >>
  simp[FOLDL_SNOC,m2v_phi_sccp_run_executable,Once sccp_transfer_inst_def,
       is_terminator_def,FDOM_FUPDATE_LIST,flookup_thm]
QED

Theorem m2v_phi_sccp_start_edge_jnz:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  lookup_block u fn.fn_blocks = SOME ub /\ lookup_block v fn.fn_blocks = SOME bb /\ u <> v /\
  (LAST ub.bb_instructions).inst_opcode = JMP /\ (LAST ub.bb_instructions).inst_operands = [Label v] /\
  (LAST bb.bb_instructions).inst_opcode = JNZ /\
  a = FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (sccp_bottom with sl_executable := T) ub.bb_instructions /\
  b = FOLDL (\lat i. sccp_transfer_inst (phiTransform$transform_function fn) i lat)
      (sccp_bottom with sl_executable := T)
      (phiTransform$transform_block (dfg_build_function fn) ub).bb_instructions /\
  r = FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (sccp_edge_transfer fn u v a) bb.bb_instructions /\
  t = FOLDL (\lat i. sccp_transfer_inst (phiTransform$transform_function fn) i lat)
      (sccp_edge_transfer (phiTransform$transform_function fn) u v b)
      (phiTransform$transform_block (dfg_build_function fn) bb).bb_instructions /\
  FDOM r.sl_targets = {w} ==>
  FDOM t.sl_targets = {w}
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM ub fn.fn_blocks /\ ub.bb_label = u /\ MEM bb fn.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `bb_well_formed ub` by fs[wf_function_def] >>
  `ub.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `a.sl_executable /\ b.sl_executable /\
   (!x c. const_lookup a.sl_vals x = CL_Const c ==> const_lookup b.sl_vals x = CL_Const c)` by
    (mp_tac (Q.INST [`bb` |-> `ub`] m2v_phi_sccp_start_block) >> simp[]) >>
  `FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE` by
    (conj_tac >- (simp[] >> irule m2v_phi_sccp_run_jmp_enabled >> simp[]) >>
     simp[] >> irule m2v_phi_sccp_run_jmp_enabled >> simp[m2v_phi_sccp_last]) >>
  `!x p i. MEM p fn.fn_blocks /\ MEM i p.bb_instructions /\
    is_pseudo i.inst_opcode /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x = CL_Top \/ const_lookup a.sl_vals x = CL_Bottom` by
    (rpt strip_tac >> irule m2v_phi_sccp_start_pseudos >> metis_tac[MEM_fn_insts]) >>
  `!S root z c. copy_region fn S {root} /\ root NOTIN S /\
    z IN S UNION {root} /\ const_lookup a.sl_vals z = CL_Const c ==>
    const_lookup a.sl_vals root = CL_Const c /\
    (?i. MEM i ub.bb_instructions /\ MEM root i.inst_outputs)` by
    (rpt gen_tac >> strip_tac >> irule m2v_phi_sccp_copy_const >> metis_tac[]) >>
  qpat_x_assum `a = FOLDL _ _ _` kall_tac >>
  qpat_x_assum `b = FOLDL _ _ _` kall_tac >>
  qabbrev_tac `s = sccp_edge_transfer fn u v a` >>
  qabbrev_tac `q = sccp_edge_transfer (phiTransform$transform_function fn) u v b` >>
  mp_tac (Q.INST [`s` |-> `s`, `t` |-> `q`] m2v_phi_sccp_edge_refine) >>
  (impl_tac >- (simp[Abbr `s`,Abbr `q`] >> conj_tac
    >- first_assum ACCEPT_TAC >> fs[])) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (Q.INST [`a` |-> `s`, `b` |-> `q`, `t` |-> `r`, `r` |-> `t`] m2v_phi_sccp_block_refine) >>
  (impl_tac >- (fs[Abbr `s`,Abbr `q`] >> conj_tac >> first_assum ACCEPT_TAC)) >> simp[]
QED

Theorem m2v_phi_branch_forces_walk_forward:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ branch_forces F fn u v w ==>
  branch_forces F (phiTransform$transform_function fn) u v w
Proof
  simp[branch_forces_def,LET_THM] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `?bb. _` strip_assume_tac >>
  rename1 `lookup_block v fn.fn_blocks = SOME bb` >>
  drule_all m2v_phi_edge_lookup_block >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  qexists `phiTransform$transform_block (dfg_build_function fn) bb` >>
  simp[m2v_phi_sccp_last] >>
  Cases_on `u = v` >> gvs[]
  >- (mp_tac (Q.INST [`a` |-> `FOLDL (\lat i. sccp_transfer_inst fn i lat)
          (sccp_bottom with sl_executable := T) bb.bb_instructions`,
        `b` |-> `FOLDL (\lat i. sccp_transfer_inst (phiTransform$transform_function fn) i lat)
          (sccp_bottom with sl_executable := T)
          (phiTransform$transform_block (dfg_build_function fn) bb).bb_instructions`]
        m2v_phi_sccp_start_block) >> simp[]) >>
  rename1 `lookup_block u fn.fn_blocks = SOME ub` >>
  drule_all (Q.INST [`v` |-> `u`, `bb` |-> `ub`] m2v_phi_edge_lookup_block) >> strip_tac >>
  `bb_well_formed ub` by metis_tac[lookup_block_member_label,wf_function_def] >>
  qexists `phiTransform$transform_block (dfg_build_function fn) ub` >>
  simp[m2v_phi_sccp_last] >>
  irule m2v_phi_sccp_start_edge_jnz >> simp[] >>
  qexistsl [`bb`,`fn`,`u`,`ub`,`v`] >> simp[]
QED
