Theory o2LateSccp
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared sccpWeakSsa sccpCorrectnessProofs sccpDefs
  dfAnalyzeDefs pointerClosure pointerConfinedDefs ptrDiscipline
  venomInst venomWf venomFnInstsProofs passSharedDefs o1PassContract list rich_list indexedLists pred_set

Theorem sccp_late_inst_origins[local]:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' /\ MEM j (fn_insts fn') ==>
  ?i. MEM i (fn_insts fn) /\
      (j = i \/
       (?vals. j = i with inst_operands := MAP (const_subst_op vals) i.inst_operands /\
               (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands)) \/
       MEM j.inst_opcode [JMP; NOP])
Proof
  strip_tac >> drule sccp_block_image >> strip_tac >>
  qpat_x_assum `MEM j _` mp_tac >>
  asm_simp_tac std_ss [fn_insts_def, fn_insts_blocks_flat, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[MEM_FLAT, MEM_MAP, MEM_MAPi, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  rename1 `MEM bb fn.fn_blocks` >>
  qabbrev_tac `i = EL idx bb.bb_instructions` >>
  `MEM i (fn_insts fn)` by
    (simp[Abbr `i`, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  qexistsl_tac [`i`,`bb`] >> simp[] >> conj_tac >- simp[Abbr `i`, EL_MEM] >>
  mp_tac (Q.INST [`inst` |-> `i`, `bb` |-> `bb`, `idx` |-> `idx`] sccp_rewrite_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  disj2_tac >> disj1_tac >> qexists_tac `(df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals` >>
  simp[] >> strip_tac >> gvs[inst_wf_def, const_subst_op_def]
QED

Theorem sccp_late_ptr_row_fn:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' /\
  affine_pointer_ops fn (o2_roots P fn) /\ non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops fn' (o2_roots P fn') /\ non_mem_addr_ok fn' (o2_roots P fn') /\
  non_ptr_store_ok fn' (o2_roots P fn')
Proof
  strip_tac >>
  `fn'.fn_name = fn.fn_name` by metis_tac[sccp_function_fn_name] >>
  `!j. MEM j (fn_insts fn') ==> ?i. MEM i (fn_insts fn) /\
      (j = i \/
       (?vals. j = i with inst_operands := MAP (const_subst_op vals) i.inst_operands /\
               (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands)) \/
       MEM j.inst_opcode [JMP; NOP])` by metis_tac[sccp_late_inst_origins] >>
  `o2_roots P fn' SUBSET o2_roots P fn` by
    (simp[o2_roots_def, ptr_roots_def, alloca_roots_def, bump_roots_def, SUBSET_DEF] >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[inst_output_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `I`, `R` |-> `o2_roots P fn`, `R'` |-> `o2_roots P fn'`,
                  `fn` |-> `fn`, `fn'` |-> `fn'`] affine_non_mem_transport) >>
  simp[FINITE_o2_roots] >> impl_tac >-
    (rpt conj_tac
     >- metis_tac[SUBSET_DEF, pointer_derived_vars_roots, FINITE_o2_roots]
     >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[is_pointer_preserving_op_def, MEM_MAP, const_subst_var_preimage] >>
         irule pointer_derived_vars_closed >> simp[FINITE_o2_roots] >> metis_tac[is_pointer_preserving_op_def]) >>
     rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[le_nonmemory_opcodes_def] >>
     qexists_tac `i` >> simp[LIST_REL_refl, LIST_REL_MAP2] >>
     irule LIST_REL_refl >> simp[const_subst_var_preimage]) >> simp[]
QED
