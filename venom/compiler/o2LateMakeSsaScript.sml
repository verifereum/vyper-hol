Theory o2LateMakeSsa
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared o1ContractMakeSsaPtrOk pointerClosure
  ptrDiscipline pointerConfinedDefs makeSsaDefs makeSsaCurrentInputOk venomInst list pred_set

Theorem mssa_bump_roots_origin[local]:
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  v IN bump_roots fn' ==> orig v IN bump_roots fn
Proof
  simp[bump_roots_def] >> strip_tac >>
  first_x_assum drule >> simp[mssa_inst_origin_def] >> strip_tac >>
  gvs[] >> metis_tac[]
QED

Theorem make_ssa_late_ptr_row_fn:
  make_ssa_input_ok fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\
  affine_pointer_ops fn (o2_roots P fn) /\ non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops fn' (o2_roots P fn') /\ non_mem_addr_ok fn' (o2_roots P fn') /\
  non_ptr_store_ok fn' (o2_roots P fn')
Proof
  strip_tac >>
  `make_ssa_precondition fn` by fs[make_ssa_input_ok_iff_precondition] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `s` |-> `s`, `s'` |-> `s'`] mssa_origin) >> simp[make_ssa_input_ok_iff_precondition] >> strip_tac >>
  drule mssa_fields >> strip_tac >>
  `!v. v IN o2_roots P fn' ==> orig v IN o2_roots P fn` by
    (simp[o2_roots_def] >> metis_tac[mssa_ptr_roots_origin, mssa_bump_roots_origin]) >>
  mp_tac (Q.INST [`f` |-> `orig`, `R` |-> `o2_roots P fn`, `R'` |-> `o2_roots P fn'`,
                  `fn` |-> `fn`, `fn'` |-> `fn'`] affine_non_mem_transport) >>
  simp[FINITE_o2_roots, le_nonmemory_opcodes_def] >> impl_tac >-
    (rpt conj_tac
     >- metis_tac[SUBSET_DEF, pointer_derived_vars_roots, FINITE_o2_roots]
     >- metis_tac[mssa_origin_closure_step] >>
     rpt strip_tac >> first_x_assum drule >> simp[mssa_inst_origin_def] >> strip_tac >>
     gvs[] >> qexists_tac `inst` >> simp[] >>
     qpat_x_assum `MAP _ _ = inst.inst_operands` (SUBST1_TAC o SYM) >>
     simp[LIST_REL_MAP1, combinTheory.o_DEF] >>
     irule LIST_REL_refl >> gen_tac >> Cases_on `x` >> simp[]) >> simp[]
QED
