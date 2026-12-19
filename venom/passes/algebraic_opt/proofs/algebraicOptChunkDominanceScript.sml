Theory algebraicOptChunkDominance
Ancestors
  algebraicOptDefs algebraicOptShapeProofs venomInst list pred_set

Triviality eq_chunk_use:
  j < LENGTH (ao_opt_eq dfg fr inst) /\
  MEM (Var v) (EL j (ao_opt_eq dfg fr inst)).inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  ?h. h < j /\ MEM v (EL h (ao_opt_eq dfg fr inst)).inst_outputs
Proof
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def] >>
  rename1 `inst.inst_operands = a::rest` >>
  Cases_on `rest` >> simp[ao_opt_eq_def]
  >- (rpt strip_tac >> gvs[]) >>
  rename1 `inst.inst_operands = a::b::rest` >>
  reverse (Cases_on `rest` >> simp[ao_opt_eq_def])
  >- (rpt strip_tac >> gvs[]) >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  namedCases_on `j` ["", "index"] >> simp[] >>
  Cases_on `index` >> simp[]
QED

Triviality cmp_chunk_use:
  j < LENGTH (ao_opt_comparator dfg ra lbl idx fr inst) /\
  MEM (Var v) (EL j (ao_opt_comparator dfg ra lbl idx fr inst)).inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  ?h. h < j /\ MEM v (EL h (ao_opt_comparator dfg ra lbl idx fr inst)).inst_outputs
Proof
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  rename1 `inst.inst_operands = a::rest` >>
  Cases_on `rest` >> simp[ao_opt_comparator_def]
  >- (rpt strip_tac >> gvs[]) >>
  rename1 `inst.inst_operands = a::b::rest` >>
  reverse (Cases_on `rest` >> simp[ao_opt_comparator_def])
  >- (rpt strip_tac >> gvs[]) >>
  Cases_on `a = b` >> simp[]
  >- (rpt strip_tac >> gvs[]) >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >> simp[]
  >- (pairarg_tac >> simp[] >>
      Cases_on `fr "not"` >> Cases_on `fr "iz"` >>
      Cases_on `fr "xor"` >> simp[] >>
      rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_zero_def,
        ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def]) >>
      rpt strip_tac >>
      `j = 0 \/ j = 1 \/ j = 2` by decide_tac >>
      gvs[] >>
      DISJ2_TAC >> qexists_tac `1` >> simp[]) >>
  rename1 `ao_opt_cmp_range _ _ _ _ _ _ = SOME replacement` >>
  drule ao_opt_cmp_range_support >>
  Cases_on `j` >> simp[operand_vars_def, operand_var_def] >>
  Cases_on `replacement` >> simp[operand_vars_def, operand_var_def]
QED

Triviality peephole_chunk_use:
  j < LENGTH (ao_peephole_inst dfg ra lbl idx fr inst) /\
  MEM (Var v) (EL j (ao_peephole_inst dfg ra lbl idx fr inst)).inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  ?h. h < j /\
      MEM v (EL h (ao_peephole_inst dfg ra lbl idx fr inst)).inst_outputs
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >> gvs[]
  >~ [`EL j (ao_opt_eq _ _ _) `]
  >- metis_tac[eq_chunk_use]
  >~ [`EL j (ao_opt_comparator _ _ _ _ _ _) `]
  >- metis_tac[cmp_chunk_use] >>
  imp_res_tac EL_MEM >>
  map_every imp_res_tac (CONJUNCTS (PURE_REWRITE_RULE [DISJ_IMP_THM]
    ao_simple_peephole_support)) >>
  gvs[inst_uses_def, SUBSET_DEF, MEM_operand_vars_eq_Var] >>
  metis_tac[cmp_chunk_use]
QED

Triviality post_flip_result_index:
  !xs. LENGTH (ao_post_flip_result xs) = LENGTH xs /\
    !j. j < LENGTH xs ==>
      (EL j (ao_post_flip_result xs)).inst_outputs = (EL j xs).inst_outputs /\
      set (inst_uses (EL j (ao_post_flip_result xs))) =
      set (inst_uses (EL j xs))
Proof
  ho_match_mp_tac ao_post_flip_result_ind >>
  simp[ao_post_flip_result_def, ao_post_flip_inst_shape] >>
  rpt strip_tac >> Cases_on `j` >> gvs[]
QED

Triviality post_flip_preserves_chunk_use:
  (!j v. j < LENGTH xs /\ MEM (Var v) (EL j xs).inst_operands ==>
     MEM (Var v) inst.inst_operands \/
     ?h. h < j /\ MEM v (EL h xs).inst_outputs) /\
  j < LENGTH (ao_post_flip_result xs) /\
  MEM (Var v) (EL j (ao_post_flip_result xs)).inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  ?h. h < j /\ MEM v (EL h (ao_post_flip_result xs)).inst_outputs
Proof
  strip_tac >>
  mp_tac (Q.SPEC `xs` post_flip_result_index) >> simp[] >>
  strip_tac >> fs[] >>
  `MEM (Var v) (EL j xs).inst_operands` by
    (qpat_x_assum `!j. _ ==> _` (qspec_then `j` mp_tac) >>
     simp[EXTENSION, inst_uses_def, MEM_operand_vars_eq_Var] >> metis_tac[]) >>
  qpat_x_assum `!j v. _ ==> _` (qspecl_then [`j`,`v`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  DISJ2_TAC >> qexists_tac `h` >> simp[]
QED

Theorem ao_transform_inst_chunk_use:
  j < LENGTH (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  MEM (Var v) (EL j (ao_transform_inst dfg ra lbl idx targets fr inst)).inst_operands ==>
  MEM (Var v) (ao_resolve_iszero_inst targets inst).inst_operands \/
  ?h. h < j /\
      MEM v (EL h (ao_transform_inst dfg ra lbl idx targets fr inst)).inst_outputs
Proof
  simp[ao_transform_inst_def] >>
  qabbrev_tac `inst0 = ao_resolve_iszero_inst targets inst` >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[] >>
  Cases_on `ao_opt_producer dfg inst0` >> gvs[]
  >- (`!j v. j < LENGTH (ao_peephole_inst dfg ra lbl idx fr
          (ao_pre_flip_inst inst0)) /\
        MEM (Var v) (EL j (ao_peephole_inst dfg ra lbl idx fr
          (ao_pre_flip_inst inst0))).inst_operands ==>
        MEM (Var v) inst0.inst_operands \/
        ?h. h < j /\ MEM v (EL h (ao_peephole_inst dfg ra lbl idx fr
             (ao_pre_flip_inst inst0))).inst_outputs` by
        (rpt strip_tac >> drule_all peephole_chunk_use >> strip_tac >> simp[] >>
         mp_tac (Q.INST [`inst` |-> `inst0`] ao_pre_flip_inst_shape) >>
         simp[EXTENSION, inst_uses_def, MEM_operand_vars_eq_Var] >> metis_tac[]) >>
      irule post_flip_preserves_chunk_use >> simp[]) >>
  drule ao_opt_producer_shape >> strip_tac >>
  gvs[ao_post_flip_result_def, ao_post_flip_inst_shape, SUBSET_DEF,
      EXTENSION, inst_uses_def, MEM_operand_vars_eq_Var] >>
  mp_tac (Q.INST [`inst` |-> `out`] ao_post_flip_inst_shape) >>
  simp[EXTENSION, inst_uses_def, MEM_operand_vars_eq_Var] >> metis_tac[]
QED
