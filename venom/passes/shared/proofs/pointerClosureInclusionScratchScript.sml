Theory pointerClosureInclusionScratch
Ancestors pointerClosure pointerConfinedDefs venomInst pred_set list

Theorem ptr_derived_edge_map:
  !fn fn' roots roots' orig.
    FINITE roots' /\
    (!r. r IN roots' ==> orig r IN pointer_derived_vars fn roots) /\
    (!inst u v.
       MEM inst (fn_insts fn') /\ is_pointer_preserving_op inst.inst_opcode /\
       MEM (Var u) inst.inst_operands /\ MEM v inst.inst_outputs /\
       orig u IN pointer_derived_vars fn roots ==>
       orig v IN pointer_derived_vars fn roots) ==>
    !v. v IN pointer_derived_vars fn' roots' ==>
        orig v IN pointer_derived_vars fn roots
Proof
  rpt gen_tac >> strip_tac >>
  `pointer_derived_vars fn' roots' SUBSET
     {v | orig v IN pointer_derived_vars fn roots}` suffices_by
    simp[SUBSET_DEF] >>
  irule ptr_derived_least >> simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem ptr_derived_trans:
  FINITE roots /\ u IN pointer_derived_vars fn roots ==>
  pointer_derived_vars fn {u} SUBSET pointer_derived_vars fn roots
Proof
  strip_tac >> irule ptr_derived_least >> simp[] >>
  metis_tac[pointer_derived_vars_closed]
QED
