Theory o2WalkAlgebraic
Ancestors
  algebraicOptDefs algebraicOptShapeProofs algebraicOptMainShapeProofs
  algebraicOptChainProofs algebraicOptWfProofs algebraicOptCmpScanProofs
  algebraicOptCmpCoherenceProofs algebraicOptSupplyProofs algebraicOptSsaCmpProofs
  o2UnitShapeDefs unitShapeDefs venomInst venomWf venomState stackPlanTypes passSharedDefs
  o2WalkLabelPositions irSupply option list alist arithmetic pred_set

Theorem ao_resolve_nontruthy_var:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  opc <> JNZ /\ opc <> ASSERT /\ opc <> ASSERT_UNREACHABLE ==>
  ?u. ao_resolve_iszero_op targets opc (Var v) = Var u
Proof
  strip_tac >>
  Cases_on `ALOOKUP targets v` >>
  simp[ao_resolve_iszero_op_def] >>
  Cases_on `opc = ISZERO` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `(LENGTH x - 1) MOD 2 < 2` by simp[MOD_LESS] >>
  `?j. 2 - (LENGTH x - 1) MOD 2 = SUC j /\ SUC j < LENGTH x` by
    (qexists_tac `1 - (LENGTH x - 1) MOD 2` >> decide_tac) >>
  asm_rewrite_tac[] >>
  `MEM (v,x) (ao_compute_iszero_targets insts)` by
    metis_tac[ALOOKUP_MEM, SUBSET_DEF] >>
  drule ao_compute_iszero_targets_member_chain >>
  Cases_on `x` >> gvs[EVERY_EL] >> metis_tac[]
QED

Theorem ao_label_add_operands:
  inst.inst_opcode = ADD /\ inst_wf inst /\ o2_label_positions_ok inst /\
  ~(?a l. inst.inst_operands = [a; Label l]) /\
  EXISTS is_label_operand inst.inst_operands ==>
  ?op. inst.inst_operands = [Label "code_end"; op] /\ ~is_label_operand op
Proof
  strip_tac >>
  `LENGTH inst.inst_operands = 2` by gvs[inst_wf_def] >>
  namedCases_on `inst.inst_operands` ["", "first tail"] >> gvs[] >>
  namedCases_on `tail` ["", "second rest"] >> gvs[] >>
  Cases_on `first` >> Cases_on `second` >> gvs[is_label_operand_def] >>
  qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, is_label_operand_def]
QED

Theorem ao_transform_label_add_o2:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  inst.inst_opcode = ADD /\ inst_wf inst /\ o2_label_positions_ok inst /\
  ~(?a l. inst.inst_operands = [a; Label l]) /\
  ao_handle_offset_inst inst = inst /\
  EXISTS is_label_operand inst.inst_operands ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >>
  drule_all ao_label_add_operands >> strip_tac >>
  `LENGTH inst.inst_outputs = 1` by gvs[inst_wf_def] >>
  `inst.inst_outputs <> []` by (strip_tac >> gvs[]) >>
  Cases_on `op` >> gvs[is_label_operand_def]
  >- (simp[ao_handle_offset_inst_def, ao_transform_inst_def,
          ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def,
          ao_opt_producer_def, ao_pre_flip_inst_def, ao_peephole_inst_def,
          ao_post_flip_result_def, ao_post_flip_inst_def, is_lit_op_def,
          is_comparator_def, inst_wf_def, inst_shape_ok_at_def,
          is_read0_opcode_def, o2_label_positions_ok_def] >>
      qpat_x_assum `ao_handle_offset_inst inst = inst`
        (mp_tac o AP_TERM ``λi:instruction. i.inst_opcode``) >>
      simp[ao_handle_offset_inst_def]) >>
  qspecl_then [`ADD`, `insts`, `targets`, `s`] mp_tac
    (Q.GENL [`opc`, `insts`, `targets`, `v`] ao_resolve_nontruthy_var) >>
  simp[] >> strip_tac >>
  `ao_resolve_iszero_op targets ADD
      (Label "code_end") = Label "code_end"` by simp[ao_resolve_iszero_op_def] >>
  simp[ao_handle_offset_inst_def, ao_transform_inst_def,
       ao_resolve_iszero_inst_def, ao_opt_producer_def, ao_pre_flip_inst_def,
       is_lit_op_def, is_comparator_def] >>
  simp[ao_peephole_inst_def, ao_opt_addsub_def, lit_eq_def,
       ao_post_flip_result_def, ao_post_flip_inst_def, is_lit_op_def] >>
  simp[inst_wf_def, inst_shape_ok_at_def, is_read0_opcode_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, is_label_operand_def]
QED

Theorem ao_resolve_phi_operands[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) ==>
  !ops. phi_well_formed ops ==>
    phi_well_formed (MAP (ao_resolve_iszero_op targets PHI) ops) /\
    MAP FST (phi_pairs (MAP (ao_resolve_iszero_op targets PHI) ops)) =
      MAP FST (phi_pairs ops)
Proof
  strip_tac >>
  ho_match_mp_tac phi_pairs_ind >>
  rw[phi_well_formed_def, phi_pairs_def] >>
  rename1 `ao_resolve_iszero_op targets PHI (Var v)` >>
  mp_tac (Q.INST [`opc` |-> `PHI`] ao_resolve_nontruthy_var) >>
  simp[] >> disch_then (qx_choose_then `u` assume_tac) >>
  `ao_resolve_iszero_op targets PHI (Label l) =
      Label l` by simp[ao_resolve_iszero_op_def] >>
  gvs[phi_well_formed_def, phi_pairs_def]
QED

Theorem ao_resolve_inst_wf_o2[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  inst_wf inst /\ inst.inst_opcode <> DRET ==>
  inst_wf (ao_resolve_iszero_inst targets inst)
Proof
  strip_tac >>
  qpat_x_assum `inst_wf inst` mp_tac >>
  simp[inst_wf_def, ao_resolve_iszero_inst_fields] >>
  Cases_on `inst.inst_opcode` >> simp[] >> rpt strip_tac >>
  simp[ao_resolve_iszero_inst_def]
  >~ [`phi_well_formed _`] >- metis_tac[ao_resolve_phi_operands] >>
  simp[ao_resolve_iszero_op_def] >>
  gvs[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def] >>
  fs[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM op label_ops` >>
  qpat_x_assum `!x. MEM x label_ops ==> IS_SOME (get_label x)`
    (qspec_then `op` mp_tac) >>
  Cases_on `op` >> simp[get_label_def, ao_resolve_iszero_op_def]
QED

Theorem ao_transform_inst_wf:
  set live SUBSET set (ao_compute_iszero_targets insts) /\ inst_wf i ==>
  EVERY inst_wf (ao_transform_inst dfg ra lbl idx live fr i)
Proof
  strip_tac >> Cases_on `is_comparator i.inst_opcode`
  >- (irule ao_transform_inst_comparator_wf >> simp[]) >>
  qabbrev_tac `r = ao_resolve_iszero_inst live i` >>
  `r.inst_opcode = i.inst_opcode /\ r.inst_outputs = i.inst_outputs` by
    simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
  `inst_wf r` by
    (Cases_on `i.inst_opcode = DRET`
     >- (fs[inst_wf_def, optionTheory.IS_SOME_EXISTS] >>
         metis_tac[ao_resolve_dret_shape, markerTheory.Abbrev_def]) >>
     metis_tac[ao_resolve_inst_wf_o2, markerTheory.Abbrev_def]) >>
  `!j. inst_wf j ==> inst_wf (ao_post_flip_inst j)` by
    (rpt strip_tac >> simp[ao_post_flip_inst_def] >> rpt (CASE_TAC >> gvs[]) >>
     fs[inst_wf_def] >> rpt (first_x_assum DISJ_CASES_TAC >> fs[])) >>
  `!xs. EVERY inst_wf xs ==> EVERY inst_wf (ao_post_flip_result xs)` by
    (simp[EVERY_MEM] >> metis_tac[ao_post_flip_result_mem]) >>
  simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  rpt (COND_CASES_TAC >> simp[]) >> Cases_on `ao_opt_producer dfg r` >> simp[] >>
  qpat_assum `!xs. _ ==> EVERY inst_wf (ao_post_flip_result xs)` irule
  >- (qabbrev_tac `p = ao_pre_flip_inst r` >>
      `~is_comparator p.inst_opcode` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
      `inst_wf p` by
        (simp[Abbr `p`, ao_pre_flip_inst_def] >> rpt (CASE_TAC >> gvs[]) >>
         fs[inst_wf_def] >> rpt (first_x_assum DISJ_CASES_TAC >> fs[])) >>
      Cases_on `MEM p.inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR;
        AND; MUL; Div; SDIV; Mod; SMOD; OR; EQ]`
      >- (irule ao_peephole_scalar_wf >> simp[]) >>
      fs[is_comparator_def, ao_peephole_inst_def]) >>
  qpat_x_assum `ao_opt_producer _ _ = SOME _` mp_tac >>
  simp[ao_opt_producer_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >> fs[inst_wf_def]
QED

Theorem ao_resolve_inst_shape_o2:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  inst_wf inst /\ inst_shape_ok_at ShapeO2 inst /\ inst.inst_opcode <> DRET /\
  EVERY o2_label_positions_ok insts ==>
  inst_wf (ao_resolve_iszero_inst targets inst) /\
  inst_shape_ok_at ShapeO2 (ao_resolve_iszero_inst targets inst)
Proof
  strip_tac >> conj_tac >- metis_tac[ao_resolve_inst_wf_o2] >>
  mp_tac ao_compute_iszero_targets_no_labels >> impl_tac >- fs[] >>
  strip_tac >>
  `MAP get_label (ao_resolve_iszero_inst targets inst).inst_operands =
     MAP get_label inst.inst_operands` by
    metis_tac[ao_resolve_iszero_inst_labels] >>
  `inst.inst_opcode = OFFSET ==> ao_resolve_iszero_inst targets inst = inst` by
    (strip_tac >> gvs[inst_wf_def, ao_resolve_iszero_inst_def,
                      ao_resolve_iszero_op_def, instruction_component_equality]) >>
  `o2_label_positions_ok (ao_resolve_iszero_inst targets inst)` by
    (mp_tac (Q.INST [`xs` |-> `(ao_resolve_iszero_inst targets inst).inst_operands`]
        o2_label_positions_projection) >>
     impl_tac >- metis_tac[] >>
     fs[inst_shape_ok_at_def, ao_resolve_iszero_inst_def]) >>
  simp[inst_shape_ok_at_def, ao_resolve_iszero_inst_fields] >>
  fs[inst_shape_ok_at_def] >> rpt strip_tac
  >~ [`is_read0_opcode _`] >- gvs[ao_resolve_iszero_inst_def] >>
  `phi_well_formed inst.inst_operands` by gvs[inst_wf_def] >>
  drule_then (qspec_then `inst.inst_operands` mp_tac) ao_resolve_phi_operands >>
  simp[ao_resolve_iszero_inst_def] >>
  metis_tac[LENGTH_MAP]
QED

Overload ao_binary[local] =
  ``\opc. MEM opc [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
                   Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT]``

Overload ao_numeric[local] =
  ``\i. LENGTH i.inst_outputs = 1 /\
    ((ao_binary i.inst_opcode /\ LENGTH i.inst_operands = 2) \/
     (MEM i.inst_opcode [ISZERO; NOT; ASSIGN; BALANCE; EXTCODESIZE] /\
      LENGTH i.inst_operands = 1) \/
     (i.inst_opcode = SELFBALANCE /\ i.inst_operands = []))``

Theorem ao_simple_peephole_numeric[local]:
  !inst out.
    LENGTH inst.inst_outputs = 1 /\ ao_binary inst.inst_opcode /\
    inst.inst_operands = [a;b] /\
    (MEM out (ao_opt_shift inst) \/
     MEM out (ao_opt_signextend ra lbl idx inst) \/
     MEM out (ao_opt_exp inst) \/
     MEM out (ao_opt_addsub inst) \/
     MEM out (ao_opt_and inst) \/
     MEM out (ao_opt_muldiv inst) \/
     MEM out (ao_opt_or dfg inst)) ==>
    ao_numeric out
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `MEM out _` mp_tac >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  rpt (CASE_TAC >> simp[]) >>
  simp[ISPEC ``MEM (out:instruction)`` COND_RAND] >>
  rpt strip_tac >> gvs[]
QED

Theorem ao_opt_eq_numeric[local]:
  inst.inst_opcode = EQ /\ LENGTH inst.inst_outputs = 1 /\
  inst.inst_operands = [a;b] ==>
  EVERY ao_numeric (ao_opt_eq dfg fr inst)
Proof
  strip_tac >> simp[ao_opt_eq_def] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  rpt (IF_CASES_TAC >> simp[])
QED

Theorem ao_opt_comparator_numeric[local]:
  is_comparator inst.inst_opcode /\ LENGTH inst.inst_outputs = 1 /\
  inst.inst_operands = [a;b] ==>
  EVERY ao_numeric (ao_opt_comparator dfg ra lbl idx fr inst)
Proof
  strip_tac >> simp[ao_opt_comparator_def] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >>
  simp[] >> rpt (pairarg_tac >> simp[]) >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def] >>
  rpt (pairarg_tac >> simp[]) >>
  simp[ISPEC ``EVERY (P : instruction -> bool)`` COND_RAND] >>
  gvs[is_comparator_def]
QED

Theorem ao_peephole_inst_numeric[local]:
  ao_numeric inst ==>
  EVERY ao_numeric (ao_peephole_inst dfg ra lbl idx fr inst)
Proof
  strip_tac >>
  Cases_on `ao_binary inst.inst_opcode`
  >- (
    `?a b. inst.inst_operands = [a;b]` by
      (fs[MEM, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
    pop_assum strip_assume_tac >>
    `LENGTH inst.inst_outputs = 1 /\ inst.inst_outputs <> []` by
      (fs[] >> strip_tac >> fs[]) >>
    `!out.
       (MEM out (ao_opt_shift inst) \/
        MEM out (ao_opt_signextend ra lbl idx inst) \/
        MEM out (ao_opt_exp inst) \/
        MEM out (ao_opt_addsub inst) \/
        MEM out (ao_opt_and inst) \/
        MEM out (ao_opt_muldiv inst) \/
        MEM out (ao_opt_or dfg inst)) ==> ao_numeric out` by
      metis_tac[ao_simple_peephole_numeric] >>
    fs[GSYM EVERY_MEM] >>
    `inst.inst_opcode = EQ ==> EVERY ao_numeric (ao_opt_eq dfg fr inst)` by
       metis_tac[ao_opt_eq_numeric] >>
    `is_comparator inst.inst_opcode ==>
       EVERY ao_numeric (ao_opt_comparator dfg ra lbl idx fr inst)` by
       metis_tac[ao_opt_comparator_numeric] >>
    simp[ao_peephole_inst_def, ISPEC ``EVERY (P : instruction -> bool)`` COND_RAND] >>
    gvs[EVERY_MEM, is_comparator_def] >> metis_tac[]) >>
  fs[MEM] >> gvs[ao_peephole_inst_def]
QED

Theorem ao_post_flip_inst_numeric[local]:
  ao_numeric inst ==> ao_numeric (ao_post_flip_inst inst)
Proof
  simp_tac bool_ss [ao_post_flip_inst_shape] >> strip_tac >>
  `inst.inst_opcode = SELFBALANCE ==> ao_post_flip_inst inst = inst` by
    (strip_tac >> gvs[] >> simp[ao_post_flip_inst_def]) >>
  fs[]
QED

Theorem ao_pre_flip_inst_numeric[local]:
  ao_numeric inst ==> ao_numeric (ao_pre_flip_inst inst)
Proof
  disch_tac >> Cases_on `is_comparator inst.inst_opcode`
  >- (
    `is_comparator (ao_pre_flip_inst inst).inst_opcode` by
      simp[ao_pre_flip_inst_shape] >>
    `ao_binary (ao_pre_flip_inst inst).inst_opcode /\
     LENGTH inst.inst_operands = 2` by gvs[is_comparator_def] >>
    fs[ao_pre_flip_inst_shape]) >>
  `(ao_pre_flip_inst inst).inst_opcode = inst.inst_opcode` by
     simp[ao_pre_flip_inst_shape] >>
  `inst.inst_opcode = SELFBALANCE ==> ao_pre_flip_inst inst = inst` by
    (strip_tac >> gvs[] >> simp[ao_pre_flip_inst_def]) >>
  fs[ao_pre_flip_inst_shape]
QED

Theorem ao_opt_producer_numeric[local]:
  ao_numeric inst /\ ao_opt_producer dfg inst = SOME outs ==>
  EVERY ao_numeric outs
Proof
  strip_tac >>
  qpat_x_assum `ao_opt_producer _ _ = _` mp_tac >>
  simp[ao_opt_producer_def] >>
  rpt (CASE_TAC >> simp[]) >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >> gvs[]
QED

Theorem ao_transform_inst_numeric[local]:
  ao_numeric inst ==> EVERY ao_numeric (ao_transform_inst dfg ra lbl idx ts fr inst)
Proof
  disch_tac >> simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qabbrev_tac `i = ao_resolve_iszero_inst ts inst` >>
  SUBGOAL_THEN ``ao_numeric i`` assume_tac
  >- fs[Abbr `i`, ao_resolve_iszero_inst_fields, ao_resolve_iszero_inst_def] >>
  `!xs. EVERY ao_numeric xs ==> EVERY ao_numeric (ao_post_flip_result xs)` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt gen_tac >> disch_tac >> gen_tac >>
     disch_tac >> drule ao_post_flip_result_mem >> strip_tac >>
     metis_tac[ao_post_flip_inst_numeric]) >>
  Cases_on `i.inst_outputs = []`
  >- (asm_simp_tac bool_ss [EVERY_DEF] >> fs[]) >>
  Cases_on `i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI \/ i.inst_opcode = PARAM`
  >- (asm_simp_tac bool_ss [EVERY_DEF] >> fs[]) >>
  Cases_on `ao_opt_producer dfg i` >> asm_simp_tac bool_ss [option_CLAUSES] >>
  qpat_x_assum `!xs. _ ==> EVERY _ (ao_post_flip_result xs)` match_mp_tac >>
  metis_tac[ao_opt_producer_numeric, ao_pre_flip_inst_numeric, ao_peephole_inst_numeric]
QED

Theorem ao_label_free_operands[local]:
  inst_ir_labels inst = [] <=>
  EVERY (\op. ~is_label_operand op) inst.inst_operands
Proof
  simp[inst_ir_labels_def] >>
  qspec_tac (`inst.inst_operands`, `ops`) >>
  Induct >> simp[operand_ir_labels_def] >>
  Cases_on `h` >> simp[operand_ir_labels_def, is_label_operand_def]
QED

Theorem ao_label_free_numeric_shape[local]:
  ao_numeric inst /\ inst_ir_labels inst = [] ==>
  inst_wf inst /\ inst_shape_ok_at ShapeO2 inst
Proof
  simp[ao_label_free_operands] >> disch_tac >> conj_tac
  >- (pop_assum mp_tac >> rpt strip_tac >>
      asm_simp_tac (srw_ss()) [Once inst_wf_def]) >>
  pop_assum mp_tac >> rpt strip_tac >>
  asm_simp_tac (srw_ss()) [inst_shape_ok_at_def, is_read0_opcode_def] >>
  asm_simp_tac (srw_ss()) [Once o2_label_positions_ok_def] >>
  asm_simp_tac (srw_ss()) [Once label_positions_ok_def] >>
  gvs[LENGTH_EQ_NUM_compute] >>
  rpt (CASE_TAC >> gvs[Once label_positions_ok_def, is_label_operand_def])
QED

Theorem ao_wf_numeric[local]:
  inst_wf inst /\ MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE] ==> ao_numeric inst
Proof
  simp[MEM] >> rpt strip_tac >>
  asm_simp_tac (srw_ss()) [Once inst_wf_def] >>
  fs[inst_wf_def]
QED

Theorem ao_transform_offset_inst_o2:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  inst_wf inst /\ inst_shape_ok_at ShapeO2 inst /\ inst.inst_opcode <> DRET /\
  (inst.inst_opcode = ADD ==> ~(?a l. inst.inst_operands = [a; Label l])) /\
  ao_handle_offset_inst inst = inst /\
  EVERY o2_label_positions_ok insts ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = ADD /\ inst_ir_labels inst <> []`
  >- (
    `EXISTS is_label_operand inst.inst_operands` by
      (gvs[ao_label_free_operands, EVERY_MEM, EXISTS_MEM] >> metis_tac[]) >>
    irule ao_transform_label_add_o2 >> fs[inst_shape_ok_at_def] >>
    qexists_tac `insts` >> simp[]) >>
  Cases_on `MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE]`
  >- (
    `inst_ir_labels inst = []` by
      (Cases_on `inst.inst_opcode = ADD` >- fs[] >>
       qpat_x_assum `inst_shape_ok_at ShapeO2 inst` mp_tac >>
       simp_tac bool_ss [inst_shape_ok_at_def, ao_label_free_operands] >>
       qpat_x_assum `MEM inst.inst_opcode _` mp_tac >>
       simp[] >> rpt strip_tac >>
       qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
       asm_simp_tac (srw_ss()) [Once o2_label_positions_ok_def] >>
       asm_simp_tac (srw_ss()) [Once label_positions_ok_def]) >>
    SUBGOAL_THEN ``ao_numeric inst`` assume_tac
    >- metis_tac[ao_wf_numeric] >>
    mp_tac (Q.INST [`ts` |-> `targets`]
      ao_transform_inst_numeric) >>
    impl_tac >- asm_rewrite_tac[] >>
    disch_tac >>
    simp[EVERY_MEM] >> rpt gen_tac >> disch_tac >>
    irule ao_label_free_numeric_shape >>
    `!v chain op. ALOOKUP targets v = SOME chain /\
                 MEM op chain ==> ~is_label_operand op` by
       metis_tac[ao_compute_iszero_targets_no_labels] >>
    conj_tac
    >- (mp_tac (Q.INST [`targets` |-> `targets`]
          ao_transform_inst_labels) >>
        impl_tac >- asm_rewrite_tac[] >>
        disch_then (qspec_then `out` mp_tac) >>
        simp[SUBSET_EMPTY]) >>
    qpat_x_assum `EVERY _ (ao_transform_inst _ _ _ _ _ _ _)`
      (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
    disch_then (qspec_then `out` mp_tac) >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss [ao_transform_inst_residual_singleton, EVERY_DEF] >>
  metis_tac[ao_resolve_inst_shape_o2]
QED

Triviality ao_pre_flip_not_add:
  i.inst_opcode <> ADD ==> (ao_pre_flip_inst i).inst_opcode <> ADD
Proof
  simp[ao_pre_flip_inst_def] >> rpt (CASE_TAC >> gvs[]) >>
  gvs[is_comparator_def, flip_comparison_opcode_def]
QED

Triviality ao_post_flip_not_add:
  i.inst_opcode <> ADD ==> (ao_post_flip_inst i).inst_opcode <> ADD
Proof
  simp[ao_post_flip_inst_def] >> rpt (CASE_TAC >> gvs[])
QED

Triviality ao_peephole_not_add:
  i.inst_opcode <> ADD ==>
  EVERY (\j. j.inst_opcode <> ADD) (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  simp[ao_opt_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
      (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> fs[] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "iz"` >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  rpt (IF_CASES_TAC >> gvs[])
QED

Theorem ao_transform_not_add:
  i.inst_opcode <> ADD ==>
  EVERY (\j. j.inst_opcode <> ADD) (ao_transform_inst dfg ra lbl idx targets fr i)
Proof
  strip_tac >> simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  `i0.inst_opcode <> ADD` by gvs[Abbr `i0`, ao_resolve_iszero_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >> CASE_TAC >> simp[] >>
  `!is. EVERY (\j. j.inst_opcode <> ADD) is ==>
    EVERY (\j. j.inst_opcode <> ADD) (ao_post_flip_result is)` by
     (recInduct ao_post_flip_result_ind >> simp[ao_post_flip_result_def, SF CONJ_ss] >>
      rw[] >> fs[ao_post_flip_not_add] >> metis_tac[ao_post_flip_not_add]) >>
  first_x_assum irule
  >- metis_tac[ao_peephole_not_add, ao_pre_flip_not_add] >>
  gvs[ao_opt_producer_def, AllCaseEqs()]
QED

Theorem ao_inst_no_label_second_add:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  EVERY o2_label_positions_ok insts /\
  (inst.inst_opcode = ADD ==> ~(?a l. inst.inst_operands = [a; Label l])) /\
  ao_handle_offset_inst inst = inst ==>
  EVERY (\out.
      (out.inst_opcode = ADD ==> ~(?a l. out.inst_operands = [a; Label l])) /\
      ao_handle_offset_inst out = out)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >> Cases_on `inst.inst_opcode = ADD`
  >- (`?read. !v. ao_resolve_iszero_op targets ADD (Var v) = Var (read v)` by
        (simp[GSYM SKOLEM_THM] >> gen_tac >> irule ao_resolve_nontruthy_var >> simp[] >> qexists_tac `insts` >> simp[]) >>
      `!n l. ao_resolve_iszero_op targets ADD (Lit n) = Lit n /\
             ao_resolve_iszero_op targets ADD (Label l) = Label l` by simp[ao_resolve_iszero_op_def] >>
      `!l v. inst.inst_operands <> [Label l; Lit v]` by
        (rpt strip_tac >> qpat_x_assum `ao_handle_offset_inst inst = inst`
           (mp_tac o AP_TERM ``\i:instruction. i.inst_opcode``) >> simp[ao_handle_offset_inst_def]) >>
      namedCases_on `inst.inst_operands` ["", "first tail"]
      >- (Cases_on `inst.inst_outputs = []` >>
          simp[ao_handle_offset_inst_def, ao_transform_inst_def, ao_resolve_iszero_inst_def,
               ao_opt_producer_def, ao_pre_flip_inst_def, ao_peephole_inst_def,
               ao_opt_addsub_def, ao_post_flip_result_def, ao_post_flip_inst_def]) >>
      namedCases_on `tail` ["", "second rest"]
      >- (Cases_on `first` >> Cases_on `inst.inst_outputs = []` >>
          simp[ao_handle_offset_inst_def, ao_transform_inst_def, ao_resolve_iszero_inst_def,
               ao_opt_producer_def, ao_pre_flip_inst_def, ao_peephole_inst_def,
               ao_opt_addsub_def, ao_post_flip_result_def, ao_post_flip_inst_def]) >>
      Cases_on `rest` >> Cases_on `inst.inst_outputs = []` >>
      Cases_on `first` >> Cases_on `second` >> gvs[] >>
      simp[ao_handle_offset_inst_def, ao_transform_inst_def,
           ao_resolve_iszero_inst_def, ao_opt_producer_def, ao_pre_flip_inst_def,
           is_lit_op_def, is_comparator_def] >>
      simp[ao_peephole_inst_def, ao_opt_addsub_def, lit_eq_def,
           ao_post_flip_result_def, ao_post_flip_inst_def, is_lit_op_def] >>
      rpt (IF_CASES_TAC >> gvs[ao_handle_offset_inst_def, ao_post_flip_result_def, ao_post_flip_inst_def])) >>
  drule_then (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) ao_transform_not_add >>
  simp[EVERY_MEM, ao_handle_offset_inst_def] >> rpt strip_tac >> res_tac >> gvs[]
QED

Overload no_second_label_add[local] = ``
  \i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]``

Theorem ao_cmp_apply_no_label_second_add:
  no_second_label_add i /\ ao_handle_offset_inst i = i /\
  (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==> opc <> ADD) ==>
  EVERY (\j. no_second_label_add j /\ ao_handle_offset_inst j = j)
    (ao_cmp_flip_apply_inst flips removes named i)
Proof
  strip_tac >> Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes` >- simp[ao_cmp_flip_apply_inst_def, ao_handle_offset_inst_def] >>
      Cases_on `ALOOKUP named i.inst_id` >- gvs[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named _ = SOME hit` >> PairCases_on `hit` >>
      Cases_on `i.inst_opcode = ADD` >> simp[ao_cmp_flip_apply_inst_def, ao_handle_offset_inst_def]) >>
  rename1 `ALOOKUP flips _ = SOME hit` >> PairCases_on `hit` >> res_tac >>
  simp[ao_cmp_flip_apply_inst_def, ao_handle_offset_inst_def]
QED

Theorem ao_comparator_label_free:
  is_comparator inst.inst_opcode /\ inst_shape_ok_at ShapeO2 inst ==>
  EVERY (\op. ~is_label_operand op) inst.inst_operands
Proof
  simp_tac bool_ss [is_comparator_def, inst_shape_ok_at_def] >> rpt strip_tac >>
  qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
  asm_simp_tac (srw_ss()) [Once o2_label_positions_ok_def] >>
  asm_simp_tac (srw_ss()) [Once label_positions_ok_def]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >> drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  Cases_on `ALOOKUP flips inst.inst_id`
  >- (
    simp[ao_cmp_flip_apply_inst_def] >>
    Cases_on `MEM inst.inst_id removes` >> simp[]
    >- (
      `inst.inst_opcode = ISZERO` by metis_tac[] >>
      `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
        (qpat_x_assum `inst_shape_ok_at ShapeO2 inst` mp_tac >>
         asm_simp_tac (srw_ss()) [inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
         asm_simp_tac (srw_ss()) [Once label_positions_ok_def]) >>
      fs[inst_wf_def] >>
      simp[inst_shape_ok_at_def, is_read0_opcode_def, Once o2_label_positions_ok_def] >>
      simp[Once label_positions_ok_def]) >>
    Cases_on `ALOOKUP named inst.inst_id` >> simp[] >>
    PairCases_on `x` >> simp[] >>
    rename1 `ALOOKUP named inst.inst_id = SOME (v,id,z)` >>
    `inst.inst_opcode = ASSERT` by
      (`?c. MEM (inst.inst_id,v,c) inserts` by
         metis_tac[ALOOKUP_MEM, ao_cmp_named_origin] >>
       qpat_x_assum `fn_inst_ids_distinct mid` mp_tac >>
       simp[ao_fn_inst_ids_distinct_alt] >> strip_tac >>
       drule_all ao_cmp_insert_lookup_cert >> strip_tac >> asm_rewrite_tac[]) >>
    fs[inst_wf_def] >>
    simp[inst_shape_ok_at_def, is_read0_opcode_def, Once o2_label_positions_ok_def] >>
    simp[Once o2_label_positions_ok_def] >>
    rpt conj_tac >> simp[Once label_positions_ok_def, is_label_operand_def]) >>
  PairCases_on `x` >>
  rename1 `ALOOKUP flips inst.inst_id = SOME (opc,w,op)` >>
  `is_comparator inst.inst_opcode /\ is_comparator opc` by metis_tac[] >>
  `ao_cmp_flip_cert (dfg_build_function mid) inst (inst.inst_id,opc,w,op)` by
    (irule ao_cmp_flip_lookup_cert >>
     qexistsl_tac [`flips`, `inserts`, `removes`, `fn_insts mid`] >>
     simp[GSYM ao_fn_inst_ids_distinct_alt]) >>
  `?old_w. inst.inst_operands = [op; Lit old_w] /\ LENGTH inst.inst_outputs = 1` by
    (qpat_x_assum `ao_cmp_flip_cert _ _ _` mp_tac >>
     simp[ao_cmp_flip_cert_def, ao_cmp_source_def] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `~is_label_operand op` by
    (drule_all ao_comparator_label_free >> simp[]) >>
  simp[ao_cmp_flip_apply_inst_def] >>
  irule ao_label_free_numeric_shape >>
  qpat_x_assum `is_comparator opc` mp_tac >>
  simp[is_comparator_def, ao_label_free_operands, is_label_operand_def] >>
  rpt strip_tac >> gvs[]
QED
*)
Theorem ao_cmp_flip_apply_inst_o2[local]:
  fn_inst_ids_distinct mid /\ MEM inst (fn_insts mid) /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_scan (dfg_build_function mid) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,s') /\
  inst_wf inst /\ inst_shape_ok_at ShapeO2 inst ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out)
    (ao_cmp_flip_apply_inst flips removes named inst)
Proof
  strip_tac >> simp[EVERY_CONJ] >> conj_tac >- metis_tac[ao_cmp_flip_apply_inst_wf] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >> Cases_on `ALOOKUP flips inst.inst_id`
  >- (simp[ao_cmp_flip_apply_inst_def] >> Cases_on `MEM inst.inst_id removes`
      >- (`inst.inst_opcode = ISZERO` by res_tac >> qpat_x_assum `inst_shape_ok_at _ inst` mp_tac >>
          simp[inst_shape_ok_at_def, is_read0_opcode_def, Once o2_label_positions_ok_def] >>
          simp[Once o2_label_positions_ok_def] >> simp[label_positions_ok_def]) >>
      Cases_on `ALOOKUP named inst.inst_id` >> simp[] >> rename1 `ALOOKUP named _ = SOME hit` >> PairCases_on `hit` >> simp[] >>
      `inst.inst_opcode = ASSERT` by
        (fs[ao_fn_inst_ids_distinct_alt] >> metis_tac[ALOOKUP_MEM, ao_cmp_named_origin, ao_cmp_insert_lookup_cert]) >>
      simp[inst_shape_ok_at_def, is_read0_opcode_def, Once o2_label_positions_ok_def] >>
      simp[Once o2_label_positions_ok_def] >> simp[label_positions_ok_def, is_label_operand_def]) >>
  rename1 `ALOOKUP flips _ = SOME hit` >> PairCases_on `hit` >> res_tac >>
  imp_res_tac ALOOKUP_MEM >> drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
  rename1 `MEM src insts` >> `src = inst` by (fs[SUBSET_DEF] >> metis_tac[ao_fn_inst_id_injective]) >>
  `~is_label_operand hit2` by (drule_all ao_comparator_label_free >> fs[]) >>
  qpat_x_assum `is_comparator hit0` mp_tac >>
  simp[is_comparator_def] >> rpt strip_tac >>
  gvs[ao_cmp_flip_apply_inst_def, inst_shape_ok_at_def, is_read0_opcode_def] >>
  simp[NoAsms, Once o2_label_positions_ok_def] >>
  simp[NoAsms, label_positions_ok_def, is_label_operand_def] >> asm_rewrite_tac[]
QED

Theorem ao_post_flip_cmp_inst_o2[local]:
  inst_wf inst /\ inst_shape_ok_at ShapeO2 inst ==>
  inst_wf (ao_post_flip_cmp_inst inst) /\ inst_shape_ok_at ShapeO2 (ao_post_flip_cmp_inst inst)
Proof
  strip_tac >>
  Cases_on `is_comparator inst.inst_opcode`
  >- (
    `?a b. inst.inst_operands = [a;b]` by
      (gvs[is_comparator_def, inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
    pop_assum strip_assume_tac >>
    `~is_label_operand a /\ ~is_label_operand b` by
      (drule_all ao_comparator_label_free >> simp[]) >>
    `LENGTH inst.inst_outputs = 1` by
      gvs[inst_wf_def, is_comparator_def] >>
    simp[ao_post_flip_cmp_inst_def] >> IF_CASES_TAC >> simp[] >>
    gvs[is_comparator_def, flip_comparison_opcode_def, inst_wf_def,
        inst_shape_ok_at_def, is_read0_opcode_def] >>
    simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def]) >>
  `ao_post_flip_cmp_inst inst = inst` by
    (simp[ao_post_flip_cmp_inst_def] >> rpt (CASE_TAC >> gvs[])) >>
  simp[]
QED

(* MOVED to algebraicOptMainShapeProofs - it is stated over a removed definition.
Theorem ao_transform_insts_supply_every[local]:
  !xs s idx ys s'.
    EVERY (\i. !idx s fr t. ao_alloc_fresh s = (fr,t) ==>
      EVERY P (ao_transform_inst dfg ra lbl idx targets fr i)) xs /\
    ao_transform_insts_supply dfg ra lbl targets s idx xs = (ys,s') ==>
    EVERY P ys
Proof
  Induct >> simp[Once ao_transform_insts_supply_def, AllCaseEqs(), EVERY_APPEND] >>
  rpt strip_tac >> gvs[EVERY_APPEND] >> metis_tac[]
QED
*)

(* MOVED to algebraicOptMainShapeProofs - it is stated over a removed definition.
Theorem ao_transform_blocks_supply_every:
  !bbs s bbs' s'.
    EVERY (\i. !lbl idx s fr t. ao_alloc_fresh s = (fr,t) ==>
      EVERY P (ao_transform_inst dfg ra lbl idx targets fr i))
      (fn_insts_blocks bbs) /\
    ao_transform_blocks_supply dfg ra targets s bbs = (bbs',s') ==>
    EVERY P (fn_insts_blocks bbs')
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def, EVERY_APPEND] >>
  rpt gen_tac >> strip_tac >>
  gvs[ao_transform_block_supply_def, AllCaseEqs(), fn_insts_blocks_def, EVERY_APPEND] >>
  conj_tac
  >- (irule ao_transform_insts_supply_every >>
      qexistsl_tac [`dfg`, `0`, `h.bb_label`, `ra`, `s`, `s1`, `targets`,
        `h.bb_instructions`] >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  first_x_assum irule >> qexists_tac `s1` >> simp[]
QED
*)

Theorem ao_transform_inst_protected_origin:
  inst_wf inst /\ MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  MEM out.inst_opcode [RET; RETFMP; DRET; RETPC_PARAM; PHI; INVOKE;
                       PARAM; FMP_PARAM; RETURN; STOP; OFFSET; CODECOPY] ==>
  out = ao_resolve_iszero_inst targets inst
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE]`
  >- (
    SUBGOAL_THEN ``ao_numeric inst`` assume_tac
    >- metis_tac[ao_wf_numeric] >>
    mp_tac (Q.INST [`ts` |-> `targets`] ao_transform_inst_numeric) >>
    asm_simp_tac bool_ss [EVERY_MEM] >>
    disch_then (qspec_then `out` mp_tac) >>
    asm_simp_tac bool_ss [] >>
    qpat_x_assum `MEM out.inst_opcode _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
    asm_simp_tac (srw_ss()) []) >>
  qpat_x_assum `MEM out (ao_transform_inst _ _ _ _ _ _ _)` mp_tac >>
  asm_simp_tac bool_ss [ao_transform_inst_residual_singleton, MEM]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    (fs[EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  drule_all ao_offset_function_label_contract >> strip_tac >>
  `fn_insts_blocks fn0.fn_blocks = MAP ao_handle_offset_inst (fn_insts fn)` by
     gvs[fn_insts_def, ao_offset_blocks_insts] >>
  qmatch_goalsub_abbrev_tac `EVERY P _` >>
  irule ao_transform_blocks_supply_every >>
  qexistsl_tac [`fn0.fn_blocks`, `dfg_build_function fn0`, `range_analyze fn0`,
    `s`, `s1`, `ao_compute_fn_iszero_targets fn0`] >>
  asm_simp_tac (srw_ss()) [EVERY_MAP, combinTheory.o_DEF, Abbr `P`] >>
  simp[Once EVERY_MEM] >> gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rewrite_tac[ao_compute_fn_iszero_targets_def] >>
  irule ao_transform_offset_inst_o2 >>
  fs[EVERY_MEM] >> metis_tac[]
QED
*)
Theorem ao_main_inst_shape_o2:
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ i.inst_opcode <> DRET /\
    (i.inst_opcode = ADD ==> ~(?a l. i.inst_operands = [a; Label l]))) (fn_insts fn) /\
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,s) (ao_places fn0) = (mid,s1) ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out) (fn_insts mid)
Proof
  strip_tac >> qabbrev_tac `P = \i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\
    i.inst_opcode <> DRET /\ no_second_label_add i /\ ao_handle_offset_inst i = i` >>
  drule ao_offset_function_insts >> drule ao_offset_function_ids_outputs >> strip_tac >> strip_tac >>
  `EVERY P (fn_insts fn0)` by
    (qpat_x_assum `fn_insts fn0 = _` SUBST1_TAC >> simp[Abbr `P`, EVERY_MAP, EVERY_MEM] >>
     qx_gen_tac `i` >> disch_tac >> fs[EVERY_MEM] >> res_tac >>
     simp[ao_handle_offset_inst_wf, ao_handle_offset_inst_idem] >>
     Cases_on `ao_handle_offset_inst i = i` >> simp[] >>
     `o2_label_positions_ok (ao_handle_offset_inst i)` by metis_tac[inst_shape_ok_at_def, ao_handle_offset_label_positions] >>
     qpat_x_assum `ao_handle_offset_inst i <> i` mp_tac >> simp[ao_handle_offset_inst_def] >>
     rpt CASE_TAC >> gvs[inst_shape_ok_at_def, ao_handle_offset_inst_def, is_read0_opcode_def]) >>
  `EVERY o2_label_positions_ok (fn_insts fn0)` by fs[Abbr `P`, EVERY_MEM, inst_shape_ok_at_def] >>
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `\ps g t. EVERY P (fn_insts g)`,
    `targets` |-> `ao_compute_fn_iszero_targets fn0`, `ra` |-> `range_analyze fn`] ao_fold_ids)) >>
  disch_then (qspecl_then [`ao_places fn0`,`fn0`,`s`,`mid`,`s1`] mp_tac) >>
  simp[] >> impl_tac >- (conj_tac
  >- (rpt gen_tac >> PairCases_on `p` >> strip_tac >>
      Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >- gvs[ao_visit_def] >>
      rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh t` >>
      rename1 `ao_alloc_fresh t = (fr,next)` >>
      qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)` >>
      qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)` >>
      qabbrev_tac `out = ao_transform_inst d (range_analyze fn) p0 p1 live fr i` >>
      qabbrev_tac `put = ao_put p2 out g` >>
      `ao_cmp_flip_function_supply (dfg_build_function put) next out put = (g',t')` by
        (imp_res_tac ao_visit_flip_dfg >> fs[ao_visit_def, LET_THM, Abbr `put`, Abbr `out`, Abbr `d`, Abbr `live`]) >>
      `set live SUBSET set (ao_compute_iszero_targets (fn_insts fn0))` by
        simp[Abbr `live`, ao_compute_fn_iszero_targets_def, ao_live_targets_subset] >>
      `EVERY P out` by
        (drule venomInstTheory.FIND_MEM >> fs[Abbr `out`, Abbr `P`, EVERY_MEM] >> rpt strip_tac >> res_tac >>
         imp_res_tac (SIMP_RULE bool_ss [EVERY_MEM, AND_IMP_INTRO] ao_transform_offset_inst_o2) >>
         imp_res_tac (SIMP_RULE bool_ss [EVERY_MEM, AND_IMP_INTRO] ao_inst_no_label_second_add) >>
         metis_tac[SIMP_RULE (srw_ss()) [] ao_transform_inst_protected_origin, ao_resolve_iszero_inst_fields]) >>
      `fn_insts put = FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) (fn_insts g))` by
        simp[Abbr `put`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
             MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
      imp_res_tac venomInstTheory.FIND_MEM >> imp_res_tac venomInstTheory.FIND_P >>
      `EVERY P (fn_insts put)` by (simp[EVERY_FLAT, EVERY_MAP] >> ONCE_REWRITE_TAC[EVERY_MEM] >> rpt strip_tac >> simp[] >> IF_CASES_TAC >> fs[EVERY_MEM]) >>
      `set out SUBSET set (fn_insts put)` by (simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> gvs[] >> metis_tac[]) >>
      `fn_inst_ids_distinct put` by (simp[Abbr `put`] >> irule ao_put_ids_distinct >> simp[] >>
        qexistsl_tac [`fr`,`t`,`next`] >> drule ao_alloc_fresh_props >> simp[Abbr `out`, ao_transform_inst_layout]) >>
      drule ao_cmp_flip_function_supply_cases >> strip_tac >- gvs[] >>
      qpat_x_assum `g' = ao_cmp_flip_apply_fn _ _ _ _` SUBST1_TAC >>
      simp_tac (srw_ss()) [ao_cmp_flip_apply_fn_insts, EVERY_FLAT, EVERY_MAP] >>
      ONCE_REWRITE_TAC[EVERY_MEM] >> qx_gen_tac `j` >> disch_tac >>
      `P j` by fs[EVERY_MEM] >> fs[Abbr `P`] >>
      `EVERY (\u. inst_wf u /\ inst_shape_ok_at ShapeO2 u)
        (ao_cmp_flip_apply_inst flips removes named j)` by
        (irule ao_cmp_flip_apply_inst_o2 >> simp[] >> metis_tac[]) >>
      `!opc w op. ALOOKUP flips j.inst_id = SOME (opc,w,op) ==>
         is_comparator opc /\ opc <> ADD` by
        (drule ao_cmp_flip_scan_opcodes >> simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[ALOOKUP_MEM]) >>
      `EVERY (\u. no_second_label_add u /\ ao_handle_offset_inst u = u)
        (ao_cmp_flip_apply_inst flips removes named j)` by
        (irule ao_cmp_apply_no_label_second_add >> simp[] >> metis_tac[]) >>
      `EVERY (\u. u.inst_opcode <> DRET) (ao_cmp_flip_apply_inst flips removes named j)` by
        (simp[ao_cmp_flip_apply_inst_def] >> rpt (CASE_TAC >> gvs[]) >>
         strip_tac >> gvs[] >> res_tac >> fs[EVAL ``is_comparator DRET``]) >>
      fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]) >>
    gvs[ao_fn_inst_ids_distinct_alt, EVERY_MAP, EVERY_MEM, MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape]) >>
  fs[Abbr `P`, EVERY_MEM]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  PairCases_on `r` >>
  fs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s r1` >>
  gvs[ao_cmp_flip_apply_fn_insts, EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM inst (fn_insts mid)` >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i)
      (ao_cmp_flip_apply_inst q r0 q' inst)` by
    (irule ao_cmp_flip_apply_inst_o2 >>
     simp[] >> qexistsl_tac [`r1`, `mid`, `s`, `r`] >> simp[]) >>
  fs[EVERY_MEM]
QED
*)
Theorem ao_cmp_flip_function_inst_shape_o2:
  fn_inst_ids_distinct mid /\
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) (fn_insts mid) /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (fn2,s2) ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out) (fn_insts fn2)
Proof
  strip_tac >> drule ao_cmp_flip_function_supply_cases >> strip_tac >- gvs[] >>
  gvs[ao_cmp_flip_apply_fn_insts] >> simp_tac bool_ss [EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  map_every qx_gen_tac [`j`,`i`] >> strip_tac >>
  `EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out)
     (ao_cmp_flip_apply_inst flips removes named i)` by
    (irule ao_cmp_flip_apply_inst_o2 >> fs[EVERY_MEM] >> res_tac >>
     qexistsl_tac [`inserts`,`insts`,`mid`,`s`,`s2`] >> simp[]) >>
  fs[EVERY_MEM]
QED

Theorem ao_post_flip_cmp_function_inst_shape_o2[local]:
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i) (fn_insts fn) ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out)
    (fn_insts (ao_post_flip_cmp_function fn))
Proof
  simp[ao_post_flip_cmp_function_def, fn_insts_def] >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[fn_insts_blocks_def, EVERY_APPEND, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM] >> metis_tac[ao_post_flip_cmp_inst_o2]
QED

Theorem ao_transform_function_supply_inst_shape_o2:
  wf_function fn /\ ir_supply_covers_fn s fn /\
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ i.inst_opcode <> DRET /\
     (i.inst_opcode = ADD ==> ~(?a l. i.inst_operands = [a; Label l]))) (fn_insts fn) /\
  ao_transform_function_supply s fn = (fn',s') ==>
  EVERY (\out. inst_wf out /\ inst_shape_ok_at ShapeO2 out) (fn_insts fn')
Proof
  strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule ao_initial_inst_id_bound >> strip_tac >>

  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `fn' = ao_post_flip_cmp_function mid` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  simp[] >> irule ao_post_flip_cmp_function_inst_shape_o2 >>
  irule ao_main_inst_shape_o2 >>
  qexistsl_tac [`fn`, `fn0`, `s`, `s1`] >> simp[Abbr `fn0`]
QED

Theorem ao_transform_inst_ir_vars_support:
  fr "xor" = fr "not" /\ SND (fr "not") IN V /\ SND (fr "iz") IN V /\
  set (inst_ir_vars i) SUBSET V /\
  (!k chn op. ALOOKUP targets k = SOME chn /\ MEM op chn ==>
    set (operand_vars [op]) SUBSET V) /\
  MEM out (ao_transform_inst dfg ra lbl idx targets fr i) ==>
  set (inst_ir_vars out) SUBSET V
Proof
  simp[inst_ir_vars_def, UNION_SUBSET] >> strip_tac >>
  `ao_rewrite_layout i fr (ao_transform_inst dfg ra lbl idx targets fr i)` by
    simp[ao_transform_inst_layout] >>
  conj_tac
  >- (drule ao_rewrite_layout_outputs >>
      simp[SUBSET_DEF, MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
      fs[SUBSET_DEF] >> metis_tac[]) >>
  mp_tac (Q.INST [`V` |-> `V`, `inst` |-> `i`] ao_transform_inst_support) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >> rpt strip_tac >>
      rename1 `ALOOKUP _ key = SOME chn` >>
      qpat_x_assum `!k chn op. ALOOKUP _ k = SOME chn /\ MEM op chn ==> _`
        (qspecl_then [`key`, `chn`, `op`] mp_tac) >> simp[]) >>
  disch_then (qspec_then `out` mp_tac) >> simp[SUBSET_DEF] >> metis_tac[]
QED

