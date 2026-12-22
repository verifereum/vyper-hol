Theory o2LateSccp
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared sccpWeakSsa sccpCorrectnessProofs sccpDefs
  cfgDefs dfAnalyzeDefs pointerClosure pointerConfinedDefs ptrDiscipline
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

(* SCCP's lattice state at an index of a block. *)
fun sccp_at lbl idx = ``
  df_at sccp_bottom (sccp_df_analyze fn) ^lbl ^idx``;

(* Every variable with a root in G is at bottom in lat. *)
fun rooted_bottom G lat = ``
  !v r. FLOOKUP ^G v = SOME (r : num # num) ==>
        const_lookup ^lat.sl_vals v = CL_Bottom``;

(* A rooted variable is at the lattice's bottom: kept across an instruction,
   from its index to the next, and across an edge, from the exit of src to the
   entry of lbl. *)
Theorem sccp_rooted_bottom:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  (!idx fuel ctx s s' R.
     idx < LENGTH bb.bb_instructions /\
     step_inst fuel ctx (EL idx bb.bb_instructions) s = OK s' /\
     sccp_lattice_agrees ^(sccp_at ``lbl:string`` ``idx:num``) s /\
     ^(rooted_bottom ``R.re_vars`` (sccp_at ``lbl:string`` ``idx:num``)) ==>
     ^(rooted_bottom ``(gen_step (EL idx bb.bb_instructions) s R).re_vars``
         (sccp_at ``lbl:string`` ``SUC idx``))) /\
  (!src pb G.
     MEM src (cfg_analyze fn).cfg_dfs_pre /\
     lookup_block src fn.fn_blocks = SOME pb /\
     MEM src (cfg_preds_of (cfg_analyze fn) lbl) /\
     lbl IN FDOM ^(sccp_at ``src:string``
                     ``LENGTH pb.bb_instructions``).sl_targets /\
     ^(rooted_bottom ``G : string |-> num # num``
         (sccp_at ``src:string`` ``LENGTH pb.bb_instructions``)) ==>
     ^(rooted_bottom ``phis_roots (SOME src) (G : string |-> num # num) bb.bb_instructions``
         (sccp_at ``lbl:string`` ``0n``)))
Proof
  cheat
QED
