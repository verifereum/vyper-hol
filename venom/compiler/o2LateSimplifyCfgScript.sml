Theory o2LateSimplifyCfg
Ancestors
  o2DynRootsDefs
  o2LateRowShared simplifyCfgInvariant simplifyCfgLabelProps simplifyCfgShape
  simplifyCfgStruct cfgTransform simplifyCfgDefs pointerClosure o1PassContract
  pred_set list venomInst pointerConfinedDefs ptrDiscipline o2LateRow

Theorem scfg_late_inst_origins:
  MEM j (fn_insts (FST (simplify_cfg_fn_with_labels fn))) ==>
  ?i. MEM i (fn_insts fn) /\
    (!v. MEM (Var v) j.inst_operands ==> MEM (Var v) i.inst_operands) /\
    (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
    (is_pointer_preserving_op j.inst_opcode ==> is_pointer_preserving_op i.inst_opcode) /\
    (MEM j.inst_opcode ([ALLOCA; DALLOCA; PARAM; BUMP; ADD; SUB; MSTORE; RETURN] ++ le_nonmemory_opcodes) ==>
      i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
      LIST_REL (\a b. a = b \/ ?l l'. a = Label l /\ b = Label l') i.inst_operands j.inst_operands)
Proof
  qabbrev_tac `rel = \j i:instruction.
    (!v. MEM (Var v) j.inst_operands ==> MEM (Var v) i.inst_operands) /\
    (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
    (is_pointer_preserving_op j.inst_opcode ==> is_pointer_preserving_op i.inst_opcode) /\
    (MEM j.inst_opcode ([ALLOCA; DALLOCA; PARAM; BUMP; ADD; SUB; MSTORE; RETURN] ++ le_nonmemory_opcodes) ==>
      i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
      LIST_REL (\a b. a = b \/ ?l l'. a = Label l /\ b = Label l') i.inst_operands j.inst_operands)` >>
  `!i. rel i i` by simp[le_nonmemory_opcodes_def, Abbr `rel`, LIST_REL_refl] >>
  `!i j k. rel i j /\ rel j k ==> rel i k` by
    (simp[le_nonmemory_opcodes_def, Abbr `rel`] >> rpt strip_tac >> gvs[] >>
     irule LIST_REL_trans_same >> metis_tac[]) >>
  `!ps i. rel (fix_phi_inst ps i) i` by
    (qpat_x_assum `Abbrev (rel = _)` (fn th => POP_ASSUM_LIST (K (ASSUME_TAC th))) >>
     simp[le_nonmemory_opcodes_def, Abbr `rel`] >> rpt gen_tac >> rpt conj_tac
     >- metis_tac[fix_phi_inst_var_subset]
     >- metis_tac[fix_phi_inst_outputs_subset] >>
     Cases_on `i.inst_opcode = PHI` >> simp[fix_phi_inst_non_phi, LIST_REL_refl] >>
     simp[fix_phi_inst_def, is_pointer_preserving_op_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> gvs[])) >>
  `!al bl i. rel (update_phi_bypass al bl i) i` by
    (qpat_x_assum `Abbrev (rel = _)` (fn th => POP_ASSUM_LIST (K (ASSUME_TAC th))) >>
     simp[le_nonmemory_opcodes_def, Abbr `rel`, update_phi_bypass_shape] >> rpt gen_tac >> conj_tac
     >- metis_tac[update_phi_bypass_var_subset] >>
     rpt strip_tac >> simp[update_phi_bypass_def, LIST_REL_refl]) >>
  `!i. rel (canon_jnz_inst i) i` by
    (qpat_x_assum `Abbrev (rel = _)` (fn th => POP_ASSUM_LIST (K (ASSUME_TAC th))) >>
     simp[le_nonmemory_opcodes_def, Abbr `rel`, canon_jnz_inst_def] >>
     gen_tac >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[is_pointer_preserving_op_def, LIST_REL_refl])) >>
  `!al bl i. rel (subst_label_inst al bl i) i` by
    (qpat_x_assum `Abbrev (rel = _)` (fn th => POP_ASSUM_LIST (K (ASSUME_TAC th))) >>
     simp[le_nonmemory_opcodes_def, Abbr `rel`, subst_label_inst_def, MEM_MAP, subst_label_op_var, LIST_REL_MAP2] >>
     rpt strip_tac >- metis_tac[subst_label_op_var] >> irule LIST_REL_refl >> gen_tac >> Cases_on `x` >> simp[subst_label_op_def] >> IF_CASES_TAC >> simp[]) >>
  `!lm i. rel (subst_block_labels_inst lm i) i` by
    (qpat_x_assum `Abbrev (rel = _)` (fn th => POP_ASSUM_LIST (K (ASSUME_TAC th))) >>
     simp[le_nonmemory_opcodes_def, Abbr `rel`, subst_block_labels_inst_def] >> rpt gen_tac >> IF_CASES_TAC >>
     simp[subst_label_map_inst_def, MEM_MAP, LIST_REL_MAP2, LIST_REL_refl] >>
     rpt strip_tac >> gvs[]
     >- (Cases_on `y` >> gvs[subst_label_map_op_def, AllCaseEqs()]) >>
     irule LIST_REL_refl >> Cases_on `x` >> simp[subst_label_map_op_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  `EVERY (\j. ?i. MEM i (fn_insts fn) /\ rel j i)
         (fn_insts (FST (simplify_cfg_fn_with_labels fn)))` by
    (irule simplify_cfg_fn_with_labels_every >> simp[EVERY_MEM] >> metis_tac[]) >>
  strip_tac >> qpat_x_assum `EVERY _ _` (mp_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
  disch_then (qspec_then `j` mp_tac) >> simp[] >>
  qpat_x_assum `Abbrev (rel = _)` (fn th => POP_ASSUM_LIST (K (ASSUME_TAC th))) >>
  simp[le_nonmemory_opcodes_def, Abbr `rel`]
QED

Theorem simplify_cfg_late_ptr_row_fn:
  simplify_cfg_fn_with_labels fn = (fn',labels) /\
  affine_pointer_ops fn (o2_roots P fn) /\ non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops fn' (o2_roots P fn') /\ non_mem_addr_ok fn' (o2_roots P fn') /\
  non_ptr_store_ok fn' (o2_roots P fn')
Proof
  strip_tac >>
  `fn'.fn_name = fn.fn_name` by
    (drule simplify_cfg_fn_with_labels_metadata >> simp[fn_identity_metadata_eq_def]) >>
  `!j. MEM j (fn_insts fn') ==> ?i. MEM i (fn_insts fn) /\
    (!v. MEM (Var v) j.inst_operands ==> MEM (Var v) i.inst_operands) /\
    (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
    (is_pointer_preserving_op j.inst_opcode ==> is_pointer_preserving_op i.inst_opcode) /\
    (MEM j.inst_opcode ([ALLOCA; DALLOCA; PARAM; BUMP; ADD; SUB; MSTORE; RETURN] ++ le_nonmemory_opcodes) ==>
      i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
      LIST_REL (\a b. a = b \/ ?l l'. a = Label l /\ b = Label l') i.inst_operands j.inst_operands)` by
    metis_tac[scfg_late_inst_origins, pairTheory.FST] >>
  `o2_roots P fn' SUBSET o2_roots P fn` by
    (simp[o2_roots_def, ptr_roots_def, alloca_roots_def, bump_roots_def, SUBSET_DEF] >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[inst_output_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `I`, `R` |-> `o2_roots P fn`, `R'` |-> `o2_roots P fn'`,
                  `fn` |-> `fn`, `fn'` |-> `fn'`] affine_non_mem_transport) >>
  simp[FINITE_o2_roots] >>
  impl_tac >-
    (rpt conj_tac
     >- metis_tac[SUBSET_DEF, pointer_derived_vars_roots, FINITE_o2_roots]
     >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
         irule pointer_derived_vars_closed >> simp[FINITE_o2_roots] >> metis_tac[]) >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[le_nonmemory_opcodes_def] >>
     qexists_tac `i` >> simp[] >>
     irule LIST_REL_mono >> qexists_tac `\a b. a = b \/ ?l l'. a = Label l /\ b = Label l'` >> simp[] >> rpt strip_tac >> gvs[]) >> simp[]
QED
