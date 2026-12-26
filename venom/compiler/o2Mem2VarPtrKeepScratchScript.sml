Theory o2Mem2VarPtrKeepScratch
Ancestors
  ptrStaticDiscipline
  o2PtrRow o2PtrRowBase ptrDiscipline memLocDefs mem2varDefs
  mem2varProofs mem2varBlockSimHelpers mem2varSupplyIdEquiv venomRunIdEquiv
  o1LowerDloadClosure o1ContractMakeSsaPtrOk
  lowerDloadPtrClosure pointerConfinedProps
  pointerConfinedDefs venomInst venomFnInstsProofs venomWf venomWfProps venomExecProofs
  passTransform unitShapeDefs allocaRemapSSA basePtrConvergenceOrbit list pred_set

Theorem o2_ptr_ok_mstore_value_untracked:
  o2_ptr_ok P fn /\ wf_ssa fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
  inst.inst_operands = [a; Var u] ==> u NOTIN fn_pv P fn
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum ‘o2_ptr_ok P fn’
    (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  ‘ptr_use_o2_ok P (fn_pv P fn) inst’ by
    (qpat_x_assum ‘!i. MEM i (fn_insts fn) ==> _’ (qspec_then ‘inst’ mp_tac) >>
     simp[]) >>
  qpat_x_assum ‘ptr_use_o2_ok P _ inst’ (assume_tac o
    SIMP_RULE (srw_ss()) [ptr_use_o2_ok_def, is_pointer_preserving_op_def,
      ASSUME “inst.inst_opcode = MSTORE”]) >>
  qpat_x_assum ‘!v. _ ==> ptr_addr_only v inst’ (qspec_then ‘u’ mp_tac) >>
  simp[ptr_addr_only_def, mem_write_ops_def, mem_read_ops_def] >>
  Cases_on ‘a = Var u’ >> simp[]
QED

Theorem m2v_fresh_names_untracked:
  m2v_fresh_names_disjoint fn /\ MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
  pvar NOTIN fn_pv P fn
Proof
  strip_tac >> strip_tac >>
  drule m2v_promo_list_in_fresh_vars >> strip_tac >>
  ‘pvar IN ptr_roots P fn \/
   ?i u. MEM i (fn_insts fn) /\ MEM pvar i.inst_outputs /\
         is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
         u IN fn_pv P fn’ by
    metis_tac[fn_pv_def, mssa_derived_producer, FINITE_ptr_roots] >>
  fs[ptr_roots_def, alloca_roots_def, inst_output_def, AllCaseEqs(),
     m2v_fresh_names_disjoint_def] >> metis_tac[MEM]
QED

Theorem m2v_raw_member[local]:
  MEM j (fn_insts (m2v_transform_function_raw fn)) <=>
  ?i. MEM i (fn_insts fn) /\ MEM j (m2v_rewrite_inst fn i)
Proof
  simp[m2v_transform_eq_fmt, function_map_transform_def, fn_insts_def,
       MEM_fn_insts_blocks_iff, MEM_MAP, m2v_bt_instructions, MEM_FLAT,
       PULL_EXISTS] >> metis_tac[]
QED

Theorem m2v_supply_member:
  m2v_transform_function_supply s fn = SOME (out,s') ==>
  out.fn_name = fn.fn_name /\
  (!j. MEM j (fn_insts out) ==>
    ?i k. MEM i (fn_insts fn) /\ MEM k (m2v_rewrite_inst fn i) /\
         nonalloc_id_eq j k) /\
  (!i k. MEM i (fn_insts fn) /\ MEM k (m2v_rewrite_inst fn i) ==>
    ?j. MEM j (fn_insts out) /\ nonalloc_id_eq j k)
Proof
  disch_then (strip_assume_tac o MATCH_MP m2v_supply_id_eq_raw) >>
  conj_tac >- fs[ir_function_component_equality, m2v_transform_function_raw_def] >>
  conj_tac >> rpt strip_tac
  >- (qpat_x_assum ‘MEM j (fn_insts out)’
        (strip_assume_tac o REWRITE_RULE [fn_insts_def, MEM_fn_insts_blocks_iff]) >>
      drule_all LIST_REL_MEM_IMP >> strip_tac >> fs[BETA_THM] >>
      qpat_x_assum ‘LIST_REL nonalloc_id_eq _ _’
        (fn th => drule_then (qx_choose_then ‘raw’ strip_assume_tac)
          (MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO] LIST_REL_MEM_IMP) th)) >>
      ‘MEM raw (fn_insts (m2v_transform_function_raw fn))’ by
        metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
      fs[m2v_raw_member] >> metis_tac[]) >>
  ‘MEM k (fn_insts (m2v_transform_function_raw fn))’ by
    metis_tac[m2v_raw_member] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fn_insts_def, MEM_fn_insts_blocks_iff]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> fs[BETA_THM] >>
  qpat_x_assum ‘LIST_REL nonalloc_id_eq _ _’
    (fn th => drule_all (MATCH_MP (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO]
                                     LIST_REL_MEM_IMP_R) th)) >>
  metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff]
QED

Theorem m2v_rewrite_ptr_cases:
  MEM k (m2v_rewrite_inst fn i) ==>
  k = i \/
  (?ao pvar sz len.
    MEM (ao,pvar,sz) (m2v_promo_list fn) /\
    i.inst_opcode = RETURN /\ i.inst_operands = [Var ao; len] /\
    k.inst_opcode = MSTORE /\ k.inst_operands = [Var ao; Var pvar] /\
    k.inst_outputs = []) \/
  (?ao pvar sz a.
    MEM (ao,pvar,sz) (m2v_promo_list fn) /\
    i.inst_opcode = MSTORE /\ i.inst_operands = [Var ao; a] /\
    k.inst_opcode = ASSIGN /\ k.inst_operands = [a] /\
    k.inst_outputs = [pvar]) \/
  (?ao pvar sz.
    MEM (ao,pvar,sz) (m2v_promo_list fn) /\ i.inst_opcode = MLOAD /\
    k.inst_opcode = ASSIGN /\ k.inst_operands = [Var pvar] /\
    k.inst_outputs = i.inst_outputs)
Proof
  simp[m2v_rewrite_inst_def] >>
  CASE_TAC >- simp[] >>
  PairCases_on ‘x’ >>
  drule FIND_MEM >> strip_tac >>
  simp[m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[]) >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem m2v_rewrite_keeps_pointer_producer[local]:
  (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/
   i.inst_opcode = PARAM \/ is_pointer_preserving_op i.inst_opcode) ==>
  MEM i (m2v_rewrite_inst fn i)
Proof
  simp[m2v_rewrite_inst_def] >> CASE_TAC >> simp[] >>
  PairCases_on ‘x’ >>
  Cases_on ‘i.inst_opcode’ >>
  simp[is_pointer_preserving_op_def, m2v_promote_inst_def]
QED

Theorem m2v_supply_roots:
  m2v_transform_function_supply s fn = SOME (fn',s') ==>
  alloca_roots fn' = alloca_roots fn /\ ptr_roots P fn' = ptr_roots P fn
Proof
  strip_tac >>
  drule m2v_supply_member >> strip_tac >>
  ‘!op ops v. MEM op [ALLOCA; DALLOCA; PARAM] ==>
    ((?j. MEM j (fn_insts fn') /\ j.inst_opcode = op /\
          j.inst_operands = ops /\ inst_output j = SOME v) <=>
     (?i. MEM i (fn_insts fn) /\ i.inst_opcode = op /\
          i.inst_operands = ops /\ inst_output i = SOME v))’ by
    (rpt strip_tac >> eq_tac >> strip_tac
     >- (qpat_assum ‘!j. MEM j (fn_insts fn') ==> _’ drule >>
         strip_tac >> drule m2v_rewrite_ptr_cases >> strip_tac >>
         gvs[nonalloc_id_eq_def, inst_output_def] >> metis_tac[]) >>
     ‘MEM i (m2v_rewrite_inst fn i)’ by
       fs[m2v_rewrite_keeps_pointer_producer] >>
     qpat_assum ‘!i k. _ ==> ?j. _’ drule_all >> strip_tac >>
     gvs[nonalloc_id_eq_def, inst_output_def] >> metis_tac[]) >>
  simp[ptr_roots_def, alloca_roots_def, EXTENSION] >>
  metis_tac[MEM]
QED

Theorem m2v_supply_derived:
  m2v_transform_function_supply s fn = SOME (fn',s') /\
  (!inst a u. MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
    inst.inst_operands = [a; Var u] ==> u NOTIN fn_pv P fn) /\
  (!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
    pvar NOTIN fn_pv P fn) /\ roots SUBSET ptr_roots P fn ==>
  pointer_derived_vars fn' roots = pointer_derived_vars fn roots
Proof
  strip_tac >> drule m2v_supply_member >> strip_tac >>
  ‘FINITE roots’ by metis_tac[FINITE_ptr_roots, SUBSET_FINITE] >>
  ‘pointer_derived_vars fn roots SUBSET fn_pv P fn’ by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >> simp[FINITE_ptr_roots]) >>
  irule SUBSET_ANTISYM >> conj_tac >> irule pointer_derived_vars_least >>
  simp[SUBSET_DEF, roots_in_pointer_derived_vars] >> rpt strip_tac
  >- (qpat_assum ‘!j. MEM j (fn_insts fn') ==> _’ drule >>
      strip_tac >> drule m2v_rewrite_ptr_cases >> strip_tac >>
      gvs[nonalloc_id_eq_def, SUBSET_DEF] >>
      metis_tac[pointer_derived_vars_forward]) >>
  ‘MEM inst (m2v_rewrite_inst fn inst)’ by
    (irule m2v_rewrite_keeps_pointer_producer >> simp[]) >>
  qpat_assum ‘!i k. _ ==> ?j. _’ drule_all >> strip_tac >>
  fs[nonalloc_id_eq_def] >> metis_tac[pointer_derived_vars_forward]
QED

Theorem m2v_ptr_defs_ok:
  m2v_transform_function_supply s fn = SOME (fn',s') /\ ssa_form fn /\
  (!inst a u. MEM inst (fn_insts fn) /\ inst.inst_opcode = MSTORE /\
    inst.inst_operands = [a; Var u] ==> u NOTIN fn_pv P fn) /\
  (!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
    pvar NOTIN fn_pv P fn) /\
  ptr_defs_ok P fn ==> ptr_defs_ok P fn'
Proof
  strip_tac >> drule m2v_supply_member >> strip_tac >>
  ‘alloca_roots fn' = alloca_roots fn /\ ptr_roots P fn' = ptr_roots P fn’ by
    metis_tac[m2v_supply_roots] >>
  ‘fn_pv P fn' = fn_pv P fn’ by
    (simp[fn_pv_def] >>
     mp_tac (Q.INST [‘roots’ |-> ‘ptr_roots P fn’] m2v_supply_derived) >>
     simp[] >> impl_tac >- metis_tac[] >> simp[]) >>
  simp[ptr_defs_ok_def] >> rpt strip_tac >>
  qpat_assum ‘!j. MEM j (fn_insts fn') ==> _’ drule >>
  strip_tac >> drule m2v_rewrite_ptr_cases >> strip_tac >>
  gvs[nonalloc_id_eq_def] >>
  ‘!j. MEM j (fn_insts fn) /\ MEM v j.inst_outputs ==> j = i’ by
    metis_tac[ssa_unique_output] >>
  (Cases_on ‘v IN alloca_roots fn’
   >- (qpat_x_assum ‘v IN alloca_roots fn’
         (strip_assume_tac o SIMP_RULE (srw_ss()) [alloca_roots_def]) >>
       ‘i.inst_opcode = ALLOCA’ by metis_tac[inst_output_member] >> gvs[])) >>
  (Cases_on ‘v IN ptr_roots P fn’
   >- (qpat_x_assum ‘v IN ptr_roots P fn’
         (strip_assume_tac o SIMP_RULE (srw_ss()) [ptr_roots_def]) >>
       gvs[] >> rename1 ‘inst_output root = SOME v’ >>
       ‘root = i’ by
         (qpat_x_assum ‘!j. _ ==> j = i’ irule >>
          simp[] >> irule inst_output_member >> simp[]) >>
       gvs[])) >>
  ‘is_pointer_preserving_op i.inst_opcode /\
   ?u. MEM (Var u) i.inst_operands /\ u IN fn_pv P fn’ by
    metis_tac[mssa_derived_definition, FINITE_ptr_roots, fn_pv_def] >>
  gvs[is_pointer_preserving_op_def] >> metis_tac[]
QED
