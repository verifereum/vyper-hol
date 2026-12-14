Theory instMapPointer
Ancestors
  list pred_set pointerClosure pointerConfinedDefs venomInst
  venomWf venomWfProps venomFnInstsProofs
  ptrDiscipline basePtrConvergenceOrbit

Theorem pointer_derived_vars_cases:
  FINITE roots /\ v IN pointer_derived_vars func roots ==>
  v IN roots \/
  ?inst u. MEM inst (fn_insts func) /\
    is_pointer_preserving_op inst.inst_opcode /\
    MEM v inst.inst_outputs /\ MEM (Var u) inst.inst_operands /\
    u IN pointer_derived_vars func roots
Proof
  strip_tac >> CCONTR_TAC >>
  `roots SUBSET pointer_derived_vars func roots DELETE v` by
    (drule_then (qspec_then `func` mp_tac) (GEN_ALL pointer_derived_vars_roots) >>
     simp[SUBSET_DEF] >> metis_tac[]) >>
  `pointer_derived_vars func roots SUBSET
   pointer_derived_vars func roots DELETE v` by
    (irule ptr_derived_least >> simp[] >> rpt strip_tac >>
     gvs[] >> metis_tac[pointer_derived_vars_closed]) >>
  fs[SUBSET_DEF]
QED

Theorem ssa_pointer_derived_at_definition:
  FINITE roots /\ ssa_form func /\ MEM inst (fn_insts func) /\
  MEM v inst.inst_outputs /\ v NOTIN roots /\
  is_pointer_preserving_op inst.inst_opcode ==>
  (v IN pointer_derived_vars func roots <=>
   ?u. MEM (Var u) inst.inst_operands /\ u IN pointer_derived_vars func roots)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> drule_all pointer_derived_vars_cases >>
      strip_tac >> gvs[] >>
      rename1 `MEM other (fn_insts func)` >>
      `other = inst` by metis_tac[fn_insts_mem_block, ssa_form_output_unique] >>
      metis_tac[]) >>
  metis_tac[pointer_derived_vars_closed]
QED

Theorem inst_map_pointer_derived_vars:
  fn_insts func' = MAP rewrite (fn_insts func) /\
  FINITE roots /\
  (!inst u v. MEM inst (fn_insts func) /\
    is_pointer_preserving_op inst.inst_opcode /\
    MEM (Var u) inst.inst_operands /\
    u IN pointer_derived_vars func' roots /\ MEM v inst.inst_outputs ==>
    v IN pointer_derived_vars func' roots) /\
  (!inst u v. MEM inst (fn_insts func) /\
    is_pointer_preserving_op (rewrite inst).inst_opcode /\
    MEM (Var u) (rewrite inst).inst_operands /\
    u IN pointer_derived_vars func roots /\ MEM v (rewrite inst).inst_outputs ==>
    v IN pointer_derived_vars func roots) ==>
  pointer_derived_vars func' roots = pointer_derived_vars func roots
Proof
  strip_tac >> simp[SET_EQ_SUBSET] >>
  conj_tac >> irule ptr_derived_least >>
  simp[pointer_derived_vars_roots, MEM_MAP] >> metis_tac[]
QED

Theorem ptr_roots_nonpropagating:
  v IN ptr_roots P func ==>
  ?inst. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
    ~is_pointer_preserving_op inst.inst_opcode
Proof
  simp[ptr_roots_def, alloca_roots_def] >>
  strip_tac >> qexists_tac `inst` >> gvs[is_pointer_preserving_op_def] >>
  metis_tac[inst_output_member]
QED
