Theory o2LateRowShared
Ancestors
  o2DynRootsDefs
  o2LateRow o1LowerDloadClosure pointerClosure o1PassContract
  ptrDiscipline pointerConfinedDefs venomInst venomWf pred_set list

Theorem FINITE_o2_roots:
  FINITE (o2_roots P fn)
Proof
  simp[o2_roots_def, FINITE_ptr_roots] >>
  irule SUBSET_FINITE >>
  qexists_tac `set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` >>
  simp[SUBSET_DEF, bump_roots_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> qexists_tac `inst` >> simp[]
QED

Theorem o2_roots_alloc_outputs:
  fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
  inst.inst_outputs = out::rest ==>
  out IN o2_roots P fn
Proof
  rpt gen_tac >> disch_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = BUMP` >-
    (fs[o2_roots_def, bump_roots_def] >> metis_tac[]) >>
  `inst_output inst = SOME out` by
    (gvs[inst_wf_def, inst_output_def] >> Cases_on `rest` >> gvs[]) >>
  fs[o2_roots_def, ptr_roots_def, alloca_roots_def] >> metis_tac[]
QED

Theorem affine_non_mem_transport:
  FINITE R' /\
  (!r. r IN R' ==> f r IN pointer_derived_vars fn R) /\
  (!i' u w. MEM i' (fn_insts fn') /\ is_pointer_preserving_op i'.inst_opcode /\
            MEM (Var u) i'.inst_operands /\ MEM w i'.inst_outputs /\
            f u IN pointer_derived_vars fn R ==>
            f w IN pointer_derived_vars fn R) /\
  (!i'. MEM i' (fn_insts fn') /\
        MEM i'.inst_opcode ([ADD; SUB; MSTORE] ++ le_nonmemory_opcodes) /\
        (?u. MEM (Var u) i'.inst_operands) ==>
        ?i. MEM i (fn_insts fn) /\ i.inst_opcode = i'.inst_opcode /\
            LIST_REL (\op op'. !u. op' = Var u ==> op = Var (f u))
              i.inst_operands i'.inst_operands) /\
  affine_pointer_ops fn R /\ non_mem_addr_ok fn R /\
  non_ptr_store_ok fn R ==>
  affine_pointer_ops fn' R' /\ non_mem_addr_ok fn' R' /\
  non_ptr_store_ok fn' R'
Proof
  strip_tac >>
  `pointer_derived_vars fn' R' SUBSET {v | f v IN pointer_derived_vars fn R}` by
    (irule ptr_derived_least >> simp[SUBSET_DEF] >> metis_tac[]) >>
  `!v. v IN pointer_derived_vars fn' R' ==> f v IN pointer_derived_vars fn R` by
    fs[SUBSET_DEF] >>
  conj_tac
  >- (fs[affine_pointer_ops_def] >> rpt strip_tac >> gvs[] >>
      `MEM inst (fn_insts fn')` by
        (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      `?i. MEM i (fn_insts fn) /\ i.inst_opcode = inst.inst_opcode /\
        LIST_REL (\op op'. !u. op' = Var u ==> op = Var (f u))
          i.inst_operands inst.inst_operands` by metis_tac[MEM] >>
      fs[fn_insts_def, fn_insts_blocks_MEM] >>
      gvs[] >> metis_tac[]) >>
  conj_tac
  >- (fs[non_mem_addr_ok_def] >> rpt strip_tac >>
  `?i. MEM i (fn_insts fn) /\ i.inst_opcode = inst.inst_opcode /\
    LIST_REL (\op op'. !u. op' = Var u ==> op = Var (f u))
      i.inst_operands inst.inst_operands` by metis_tac[MEM] >>
  gvs[] >> metis_tac[]) >>
  fs[non_ptr_store_ok_def] >> rpt strip_tac >>
  `?i. MEM i (fn_insts fn) /\ i.inst_opcode = inst.inst_opcode /\
    LIST_REL (\op op'. !u. op' = Var u ==> op = Var (f u))
      i.inst_operands inst.inst_operands` by metis_tac[MEM, MEM_APPEND] >>
  gvs[] >> metis_tac[]
QED
