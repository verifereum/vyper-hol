Theory algebraicOptShapeProofs
Ancestors
  algebraicOptDefs venomInst algebraicOptSupplyProofs irSupply
  venomWf venomState stackPlanTypes list pred_set passSharedDefs alist dretShapeDefs

Theorem ao_handle_offset_inst_shape:
  (ao_handle_offset_inst inst).inst_id = inst.inst_id /\
  (ao_handle_offset_inst inst).inst_outputs = inst.inst_outputs /\
  inst_uses (ao_handle_offset_inst inst) = inst_uses inst /\
  is_terminator (ao_handle_offset_inst inst).inst_opcode =
    is_terminator inst.inst_opcode /\
  ((ao_handle_offset_inst inst).inst_opcode = PHI <=> inst.inst_opcode = PHI) /\
  get_successors (ao_handle_offset_inst inst) = get_successors inst
Proof
  Cases_on `inst.inst_opcode = ADD` >>
  simp[ao_handle_offset_inst_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >>
  Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[] >>
  Cases_on `t'` >>
  gvs[inst_uses_def, operand_vars_def, operand_var_def, is_terminator_def,
      get_successors_def]
QED

Theorem ao_resolve_iszero_inst_fields:
  (ao_resolve_iszero_inst targets inst).inst_id = inst.inst_id /\
  (ao_resolve_iszero_inst targets inst).inst_outputs = inst.inst_outputs /\
  (ao_resolve_iszero_inst targets inst).inst_opcode = inst.inst_opcode /\
  LENGTH (ao_resolve_iszero_inst targets inst).inst_operands =
    LENGTH inst.inst_operands
Proof
  simp[ao_resolve_iszero_inst_def]
QED

Theorem ao_resolve_dret_shape:
  parse_dret_shape inst = SOME shape ==>
  parse_dret_shape (ao_resolve_iszero_inst targets inst) = SOME shape
Proof
  Cases_on `inst.inst_operands` >>
  simp[parse_dret_shape_def] >>
  Cases_on `h` >> simp[parse_dret_shape_def] >>
  simp[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def,
       parse_dret_shape_def]
QED

Theorem ao_pre_flip_inst_shape:
  (ao_pre_flip_inst inst).inst_id = inst.inst_id /\
  (ao_pre_flip_inst inst).inst_outputs = inst.inst_outputs /\
  (~is_comparator inst.inst_opcode ==>
     (ao_pre_flip_inst inst).inst_opcode = inst.inst_opcode) /\
  (is_comparator (ao_pre_flip_inst inst).inst_opcode <=>
     is_comparator inst.inst_opcode) /\
  set (inst_uses (ao_pre_flip_inst inst)) = set (inst_uses inst) /\
  LENGTH (ao_pre_flip_inst inst).inst_operands = LENGTH inst.inst_operands /\
  ((is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI) ==>
    ao_pre_flip_inst inst = inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `t` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `t'` >> simp[ao_pre_flip_inst_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  gvs[inst_uses_def, EXTENSION, MEM_operand_vars_eq_Var, DISJ_COMM,
      is_comparator_def, is_terminator_def] >>
  gvs[flip_comparison_opcode_def, is_terminator_def]
QED

Theorem ao_post_flip_inst_shape:
  (ao_post_flip_inst inst).inst_id = inst.inst_id /\
  (ao_post_flip_inst inst).inst_outputs = inst.inst_outputs /\
  (ao_post_flip_inst inst).inst_opcode = inst.inst_opcode /\
  set (inst_uses (ao_post_flip_inst inst)) = set (inst_uses inst) /\
  LENGTH (ao_post_flip_inst inst).inst_operands = LENGTH inst.inst_operands /\
  ((is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI) ==>
    ao_post_flip_inst inst = inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_post_flip_inst_def] >>
  Cases_on `t` >> simp[ao_post_flip_inst_def] >>
  Cases_on `t'` >> simp[ao_post_flip_inst_def] >>
  IF_CASES_TAC >> gvs[inst_uses_def, is_terminator_def] >>
  Cases_on `h` >> Cases_on `h'` >>
  gvs[operand_vars_def, operand_var_def, EXTENSION, DISJ_COMM]
QED

Theorem ao_post_flip_result_mem:
  MEM out (ao_post_flip_result xs) ==>
  ?i. MEM i xs /\ (out = i \/ out = ao_post_flip_inst i)
Proof
  qid_spec_tac `xs` >> ho_match_mp_tac ao_post_flip_result_ind >>
  rw[ao_post_flip_result_def] >> metis_tac[]
QED

Theorem ao_post_flip_result_layout[local]:
  MAP (\i. (i.inst_id,i.inst_outputs)) (ao_post_flip_result xs) =
  MAP (\i. (i.inst_id,i.inst_outputs)) xs
Proof
  qid_spec_tac `xs` >> ho_match_mp_tac ao_post_flip_result_ind >>
  simp[ao_post_flip_result_def, ao_post_flip_inst_shape]
QED

Theorem ao_post_flip_cmp_inst_shape:
  (ao_post_flip_cmp_inst inst).inst_id = inst.inst_id /\
  (ao_post_flip_cmp_inst inst).inst_outputs = inst.inst_outputs /\
  is_terminator (ao_post_flip_cmp_inst inst).inst_opcode =
    is_terminator inst.inst_opcode /\
  ((ao_post_flip_cmp_inst inst).inst_opcode = PHI <=> inst.inst_opcode = PHI) /\
  get_successors (ao_post_flip_cmp_inst inst) = get_successors inst
Proof
  Cases_on `inst.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t'` >> simp[ao_post_flip_cmp_inst_def] >>
  IF_CASES_TAC >> gvs[is_comparator_def] >>
  gvs[flip_comparison_opcode_def, is_terminator_def, get_successors_def]
QED

Theorem ao_opt_producer_shape:
  ao_opt_producer dfg inst = SOME outs ==>
  ?out. outs = [out] /\
    out.inst_id = inst.inst_id /\ out.inst_outputs = inst.inst_outputs /\
    set (inst_uses out) SUBSET set (inst_uses inst) /\
    is_terminator out.inst_opcode = is_terminator inst.inst_opcode /\
    (out.inst_opcode = PHI <=> inst.inst_opcode = PHI) /\
    ((out.inst_opcode = ISZERO \/ out.inst_opcode = ASSERT) ==> out = inst)
Proof
  simp[ao_opt_producer_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  gvs[inst_uses_def, operand_vars_def, operand_var_def,
      is_terminator_def, SUBSET_DEF]
QED

(* The layout records exactly which instructions own the old outputs and
   which optional slots own the allocated outputs.  Opcode arithmetic and
   operand evaluation are deliberately outside this syntactic interface. *)
Definition ao_rewrite_layout_def:
  ao_rewrite_layout inst fr outs <=>
    MAP (\i. (i.inst_id,i.inst_outputs)) outs =
      [(inst.inst_id,inst.inst_outputs)] \/
    MAP (\i. (i.inst_id,i.inst_outputs)) outs =
      [(FST (fr "not"),[SND (fr "not")]);
       (inst.inst_id,inst.inst_outputs)] \/
    MAP (\i. (i.inst_id,i.inst_outputs)) outs =
      [(FST (fr "iz"),[SND (fr "iz")]);
       (inst.inst_id,inst.inst_outputs)] \/
    MAP (\i. (i.inst_id,i.inst_outputs)) outs =
      [(FST (fr "not"),[SND (fr "not")]);
       (FST (fr "iz"),[SND (fr "iz")]);
       (inst.inst_id,inst.inst_outputs)]
End

Theorem ao_rewrite_layout_singleton[simp]:
  ao_rewrite_layout inst fr [out] <=>
    out.inst_id = inst.inst_id /\ out.inst_outputs = inst.inst_outputs
Proof
  simp[ao_rewrite_layout_def, EQ_SYM_EQ]
QED

Theorem ao_simple_peephole_layout:
  ao_rewrite_layout inst fr (ao_opt_shift inst) /\
  ao_rewrite_layout inst fr (ao_opt_signextend ra lbl idx inst) /\
  ao_rewrite_layout inst fr (ao_opt_exp inst) /\
  ao_rewrite_layout inst fr (ao_opt_addsub inst) /\
  ao_rewrite_layout inst fr (ao_opt_and inst) /\
  ao_rewrite_layout inst fr (ao_opt_muldiv inst) /\
  ao_rewrite_layout inst fr (ao_opt_or dfg inst)
Proof
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t'` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt conj_tac >> rpt (IF_CASES_TAC >> simp[ao_rewrite_layout_def])
QED

Theorem ao_opt_eq_layout:
  fr "xor" = fr "not" ==>
  ao_rewrite_layout inst fr (ao_opt_eq dfg fr inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def, ao_rewrite_layout_def] >>
  Cases_on `t` >> simp[ao_opt_eq_def, ao_rewrite_layout_def] >>
  Cases_on `t'` >> simp[ao_opt_eq_def, ao_rewrite_layout_def] >>
  rpt (IF_CASES_TAC >> simp[ao_rewrite_layout_def]) >>
  Cases_on `fr "not"` >> gvs[ao_rewrite_layout_def]
QED

Theorem ao_cmp_prefer_iz_layout:
  fr "xor" = fr "not" ==>
  ao_rewrite_layout inst fr (ao_cmp_prefer_iz_zero fr op1 inst) /\
  ao_rewrite_layout inst fr (ao_cmp_prefer_iz_max fr op1 inst) /\
  ao_rewrite_layout inst fr (ao_cmp_prefer_iz_general fr op1 op2 inst)
Proof
  strip_tac >> Cases_on `fr "not"` >> Cases_on `fr "iz"` >>
  gvs[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
      ao_cmp_prefer_iz_general_def, ao_rewrite_layout_def]
QED

Theorem ao_opt_comparator_layout:
  fr "xor" = fr "not" ==>
  ao_rewrite_layout inst fr (ao_opt_comparator dfg ra lbl idx fr inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  Cases_on `h = h'` >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >> simp[] >>
  pairarg_tac >> simp[] >>
  rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_layout]) >>
  Cases_on `fr "not"` >> Cases_on `fr "iz"` >>
  gvs[ao_rewrite_layout_def]
QED

Theorem ao_peephole_inst_layout:
  fr "xor" = fr "not" ==>
  ao_rewrite_layout inst fr (ao_peephole_inst dfg ra lbl idx fr inst)
Proof
  strip_tac >> simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >>
    simp[ao_simple_peephole_layout, ao_opt_eq_layout, ao_opt_comparator_layout])
QED

Theorem ao_rewrite_layout_post_flip:
  ao_rewrite_layout inst fr outs ==>
  ao_rewrite_layout inst fr (MAP ao_post_flip_inst outs)
Proof
  `MAP (\i. (i.inst_id,i.inst_outputs)) (MAP ao_post_flip_inst outs) =
   MAP (\i. (i.inst_id,i.inst_outputs)) outs` by
    (simp[MAP_MAP_o, combinTheory.o_DEF, ao_post_flip_inst_shape]) >>
  pure_rewrite_tac[ao_rewrite_layout_def] >> asm_rewrite_tac[]
QED

Theorem ao_rewrite_layout_source:
  inst1.inst_id = inst.inst_id /\ inst1.inst_outputs = inst.inst_outputs ==>
  (ao_rewrite_layout inst1 fr outs <=> ao_rewrite_layout inst fr outs)
Proof
  strip_tac >> pure_rewrite_tac[ao_rewrite_layout_def] >> asm_rewrite_tac[]
QED

Theorem ao_rewrite_layout_post_flip_result[local]:
  ao_rewrite_layout inst fr (ao_post_flip_result outs) <=>
  ao_rewrite_layout inst fr outs
Proof
  pure_rewrite_tac[ao_rewrite_layout_def, ao_post_flip_result_layout] >>
  REFL_TAC
QED

Theorem ao_transform_inst_layout:
  fr "xor" = fr "not" ==>
  ao_rewrite_layout inst fr
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >>
  `!outs. ao_rewrite_layout (ao_resolve_iszero_inst targets inst) fr outs =
          ao_rewrite_layout inst fr outs` by
    (rpt strip_tac >> irule ao_rewrite_layout_source >>
     simp[ao_resolve_iszero_inst_fields]) >>
  simp[ao_transform_inst_def] >>
  qabbrev_tac `inst0 = ao_resolve_iszero_inst targets inst` >>
  `!outs. ao_rewrite_layout inst fr outs = ao_rewrite_layout inst0 fr outs`
    by metis_tac[] >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  qpat_x_assum `!outs. _` kall_tac >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `ao_opt_producer dfg inst0`
  >- (simp[ao_rewrite_layout_post_flip_result] >>
      `ao_rewrite_layout (ao_pre_flip_inst inst0) fr
         (ao_peephole_inst dfg ra lbl idx fr (ao_pre_flip_inst inst0))` by
        simp[ao_peephole_inst_layout] >>
      metis_tac[ao_rewrite_layout_source, ao_pre_flip_inst_shape]) >>
  simp[ao_rewrite_layout_post_flip_result] >>
  drule ao_opt_producer_shape >> strip_tac >> gvs[]
QED

Theorem ao_rewrite_layout_distinct_ids:
  ao_rewrite_layout inst fr outs /\
  FST (fr "not") <> FST (fr "iz") /\
  FST (fr "not") <> inst.inst_id /\ FST (fr "iz") <> inst.inst_id ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) outs)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST (MAP (\i. (i.inst_id,i.inst_outputs)) outs))`
    suffices_by simp[MAP_MAP_o, combinTheory.o_DEF] >>
  gvs[ao_rewrite_layout_def]
QED

Theorem ao_rewrite_layout_distinct_outputs:
  ao_rewrite_layout inst fr outs /\ ALL_DISTINCT inst.inst_outputs /\
  SND (fr "not") <> SND (fr "iz") /\
  ~MEM (SND (fr "not")) inst.inst_outputs /\
  ~MEM (SND (fr "iz")) inst.inst_outputs ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) outs))
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP SND (MAP (\i. (i.inst_id,i.inst_outputs)) outs)))`
    suffices_by simp[MAP_MAP_o, combinTheory.o_DEF] >>
  gvs[ao_rewrite_layout_def]
QED

Theorem ao_rewrite_layout_ids:
  ao_rewrite_layout inst fr outs ==>
  set (MAP (\i. i.inst_id) outs) SUBSET
    {inst.inst_id; FST (fr "not"); FST (fr "iz")}
Proof
  strip_tac >>
  `set (MAP FST (MAP (\i. (i.inst_id,i.inst_outputs)) outs)) SUBSET
    {inst.inst_id; FST (fr "not"); FST (fr "iz")}`
    suffices_by simp[MAP_MAP_o, combinTheory.o_DEF] >>
  gvs[ao_rewrite_layout_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem ao_rewrite_layout_outputs:
  ao_rewrite_layout inst fr outs ==>
  set (FLAT (MAP (\i. i.inst_outputs) outs)) SUBSET
    (set inst.inst_outputs UNION {SND (fr "not"); SND (fr "iz")})
Proof
  strip_tac >>
  `set (FLAT (MAP SND (MAP (\i. (i.inst_id,i.inst_outputs)) outs))) SUBSET
    (set inst.inst_outputs UNION {SND (fr "not"); SND (fr "iz")})`
    suffices_by simp[MAP_MAP_o, combinTheory.o_DEF] >>
  gvs[ao_rewrite_layout_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem ao_transform_inst_supply_distinct:
  ir_supply_inst_ok s /\ ao_alloc_fresh s = (fr,s1) /\
  MEM inst.inst_id s.irs_used_inst_ids /\
  set inst.inst_outputs SUBSET set s.irs_used_vars /\
  ALL_DISTINCT inst.inst_outputs ==>
  ALL_DISTINCT (MAP (\i. i.inst_id)
    (ao_transform_inst dfg ra lbl idx targets fr inst)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
    (ao_transform_inst dfg ra lbl idx targets fr inst)))
Proof
  strip_tac >>
  drule ao_alloc_fresh_tags >>
  disch_then (qspec_then `"not"` mp_tac) >> simp[] >> strip_tac >>
  drule ao_alloc_fresh_tags >>
  disch_then (qspec_then `"xor"` mp_tac) >> simp[] >> strip_tac >>
  drule_all ao_alloc_fresh_contract >> strip_tac >>
  `ao_rewrite_layout inst fr
    (ao_transform_inst dfg ra lbl idx targets fr inst)` by
      simp[ao_transform_inst_layout] >>
  `~MEM (SND (fr "not")) inst.inst_outputs /\
   ~MEM (SND (fr "iz")) inst.inst_outputs` by
    (gvs[SUBSET_DEF] >> metis_tac[]) >>
  conj_tac
  >- (irule ao_rewrite_layout_distinct_ids >>
      qexistsl [`fr`,`inst`] >> gvs[] >> metis_tac[]) >>
  irule ao_rewrite_layout_distinct_outputs >>
  qexistsl [`fr`,`inst`] >> gvs[]
QED

Theorem ao_resolve_iszero_op_support:
  set (venomInst$operand_vars [op]) SUBSET V /\
  (!v chain p. ALOOKUP targets v = SOME chain /\ MEM p chain ==>
     set (venomInst$operand_vars [p]) SUBSET V) ==>
  set (venomInst$operand_vars [ao_resolve_iszero_op targets opc op]) SUBSET V
Proof
  strip_tac >> Cases_on `op` >>
  simp[ao_resolve_iszero_op_def] >>
  Cases_on `ALOOKUP targets s` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  first_x_assum irule >> metis_tac[MEM_EL]
QED

Theorem ao_operand_support:
  set (venomInst$operand_vars ops) SUBSET V <=>
  !op. MEM op ops ==> set (venomInst$operand_vars [op]) SUBSET V
Proof
  Induct_on `ops`
  >- simp[venomInstTheory.operand_vars_def, SUBSET_DEF] >>
  gen_tac >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `venomInst$operand_var h` >>
  simp[venomInstTheory.operand_vars_def, SUBSET_DEF] >>
  qpat_x_assum `_ <=> _` mp_tac >>
  simp[venomInstTheory.operand_vars_def, SUBSET_DEF,
       DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem ao_resolve_iszero_inst_support:
  set (inst_uses inst) SUBSET V /\
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     set (venomInst$operand_vars [op]) SUBSET V) ==>
  set (inst_uses (ao_resolve_iszero_inst targets inst)) SUBSET V
Proof
  simp[inst_uses_def, ao_resolve_iszero_inst_def] >>
  pure_once_rewrite_tac[ao_operand_support] >>
  simp[MEM_MAP] >> rpt strip_tac >> gvs[] >>
  irule ao_resolve_iszero_op_support >> metis_tac[]
QED

Theorem ao_simple_peephole_support:
  (MEM out (ao_opt_shift inst) \/
   MEM out (ao_opt_signextend ra lbl idx inst) \/
   MEM out (ao_opt_exp inst) \/
   MEM out (ao_opt_addsub inst) \/
   MEM out (ao_opt_and inst) \/
   MEM out (ao_opt_muldiv inst) \/
   MEM out (ao_opt_or dfg inst)) ==>
  set (inst_uses out) SUBSET set (inst_uses inst)
Proof
  pure_rewrite_tac[DISJ_IMP_THM] >> rpt conj_tac >>
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t'` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >>
  gvs[inst_uses_def, venomInstTheory.operand_vars_def,
      venomInstTheory.operand_var_def, SUBSET_DEF]
QED

Theorem ao_opt_eq_support:
  fr "xor" = fr "not" /\ MEM out (ao_opt_eq dfg fr inst) ==>
  set (inst_uses out) SUBSET
    (set (inst_uses inst) UNION {SND (fr "not"); SND (fr "iz")})
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def] >>
  Cases_on `t` >> simp[ao_opt_eq_def] >>
  Cases_on `t'` >> simp[ao_opt_eq_def] >>
  Cases_on `fr "not"` >> gvs[] >>
  Cases_on `h` >> Cases_on `h'` >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >> gvs[] >>
  gvs[inst_uses_def, venomInstTheory.operand_vars_def,
      venomInstTheory.operand_var_def, SUBSET_DEF]
QED

Theorem ao_opt_cmp_range_support:
  ao_opt_cmp_range ra lbl idx inst is_gt signed = SOME op ==>
  venomInst$operand_vars [op] = []
Proof
  simp[ao_opt_cmp_range_def] >> rpt strip_tac >>
  gvs[AllCaseEqs(), venomInstTheory.operand_vars_def,
      venomInstTheory.operand_var_def]
QED

Theorem ao_cmp_prefer_iz_support:
  !fr op1 op2 inst. fr "xor" = fr "not" ==>
  !out.
  (MEM out (ao_cmp_prefer_iz_zero fr op1 inst) \/
   MEM out (ao_cmp_prefer_iz_max fr op1 inst) \/
   MEM out (ao_cmp_prefer_iz_general fr op1 op2 inst)) ==>
  set (inst_uses out) SUBSET
    (set (venomInst$operand_vars [op1;op2]) UNION
     {SND (fr "not"); SND (fr "iz")})
Proof
  rpt gen_tac >> strip_tac >> Cases_on `fr "not"` >> Cases_on `fr "iz"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def] >> rpt strip_tac >> gvs[] >>
  Cases_on `op1` >> Cases_on `op2` >>
  gvs[inst_uses_def, venomInstTheory.operand_vars_def,
      venomInstTheory.operand_var_def, SUBSET_DEF]
QED

Theorem ao_opt_comparator_support:
  fr "xor" = fr "not" ==>
  !out. MEM out (ao_opt_comparator dfg ra lbl idx fr inst) ==>
  set (inst_uses out) SUBSET
    (set (inst_uses inst) UNION {SND (fr "not"); SND (fr "iz")})
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  Cases_on `h = h'`
  >- (simp[inst_uses_def, venomInstTheory.operand_vars_def,
           venomInstTheory.operand_var_def, SUBSET_DEF]) >>
  simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)`
  >- (qspecl_then [`fr`,`h`,`h'`,`inst`] mp_tac ao_cmp_prefer_iz_support >>
      simp[] >> strip_tac >>
      simp[] >> pairarg_tac >> simp[] >>
      rpt (IF_CASES_TAC >> simp[]) >>
      Cases_on `fr "not"` >> Cases_on `fr "iz"` >> simp[] >>
      Cases_on `h` >> Cases_on `h'` >>
      rpt strip_tac >> gvs[] >>
      gvs[inst_uses_def, venomInstTheory.operand_vars_def,
          venomInstTheory.operand_var_def, SUBSET_DEF] >> metis_tac[]) >>
  drule ao_opt_cmp_range_support >> strip_tac >>
  simp[inst_uses_def, SUBSET_DEF]
QED

Theorem ao_peephole_inst_support:
  fr "xor" = fr "not" ==>
  !out. MEM out (ao_peephole_inst dfg ra lbl idx fr inst) ==>
  set (inst_uses out) SUBSET
    (set (inst_uses inst) UNION {SND (fr "not"); SND (fr "iz")})
Proof
  strip_tac >> simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac
  >~ [`MEM out (ao_opt_eq dfg fr inst)`]
  >- (irule ao_opt_eq_support >> simp[] >> qexists_tac `dfg` >> simp[]) 
  >~ [`MEM out (ao_opt_comparator dfg ra lbl idx fr inst)`]
  >- (irule ao_opt_comparator_support >> simp[] >>
      qexistsl_tac [`dfg`,`idx`,`lbl`,`ra`] >> simp[]) >>
  irule SUBSET_TRANS >> qexists_tac `set (inst_uses inst)` >>
  simp[] >> irule ao_simple_peephole_support >>
  qexistsl_tac [`dfg`,`idx`,`lbl`,`ra`] >> simp[]
QED

Theorem ao_transform_inst_support:
  fr "xor" = fr "not" /\ set (inst_uses inst) SUBSET V /\
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     set (venomInst$operand_vars [op]) SUBSET V) ==>
  !out. MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) ==>
  set (inst_uses out) SUBSET (V UNION {SND (fr "not"); SND (fr "iz")})
Proof
  strip_tac >>
  `set (inst_uses (ao_resolve_iszero_inst targets inst)) SUBSET V`
    by (irule ao_resolve_iszero_inst_support >> metis_tac[]) >>
  simp[ao_transform_inst_def] >>
  qabbrev_tac `inst0 = ao_resolve_iszero_inst targets inst` >>
  `set (inst_uses inst0) SUBSET (V UNION {SND (fr "not"); SND (fr "iz")})`
    by (simp[SUBSET_DEF] >> metis_tac[SUBSET_DEF]) >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `ao_opt_producer dfg inst0`
  >- (rpt strip_tac >> gvs[] >> drule ao_post_flip_result_mem >> strip_tac >> gvs[] >>
      simp[ao_post_flip_inst_shape] >>
      irule SUBSET_TRANS >>
      qexists_tac `set (inst_uses (ao_pre_flip_inst inst0)) UNION
                     {SND (fr "not"); SND (fr "iz")}` >>
      (conj_tac
       >- (irule ao_peephole_inst_support >> simp[] >>
           qexistsl_tac [`dfg`,`idx`,`lbl`,`ra`] >> simp[]) >>
       gvs[ao_pre_flip_inst_shape, SUBSET_DEF] >> metis_tac[])) >>
  drule ao_opt_producer_shape >> strip_tac >> gvs[] >>
  simp[ao_post_flip_result_def, ao_post_flip_inst_shape] >>
  metis_tac[SUBSET_TRANS, SUBSET_UNION]
QED

Theorem ao_resolve_iszero_op_label:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) ==>
  get_label (ao_resolve_iszero_op targets opc op) = get_label op
Proof
  strip_tac >> Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  Cases_on `ALOOKUP targets s` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  qmatch_goalsub_abbrev_tac `EL k x` >>
  `k < LENGTH x` by gvs[Abbr `k`] >>
  `~is_label_operand (EL k x)` by
    (first_x_assum irule >> metis_tac[MEM_EL]) >>
  Cases_on `EL k x` >>
  gvs[stackPlanTypesTheory.is_label_operand_def, get_label_def]
QED

Theorem ao_resolve_iszero_inst_labels:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) ==>
  MAP get_label (ao_resolve_iszero_inst targets inst).inst_operands =
  MAP get_label inst.inst_operands
Proof
  strip_tac >> simp[ao_resolve_iszero_inst_def, MAP_MAP_o,
                    combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  irule ao_resolve_iszero_op_label >> metis_tac[]
QED

Theorem ao_resolve_iszero_inst_successors:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) ==>
  get_successors (ao_resolve_iszero_inst targets inst) = get_successors inst
Proof
  strip_tac >> drule ao_resolve_iszero_inst_labels >>
  simp[get_successors_def, ao_resolve_iszero_inst_fields]
QED

Theorem ao_simple_peephole_unary:
  LENGTH inst.inst_outputs = 1 /\
  inst.inst_opcode <> ISZERO /\ inst.inst_opcode <> ASSERT ==>
  !out.
    (MEM out (ao_opt_shift inst) \/
     MEM out (ao_opt_signextend ra lbl idx inst) \/
     MEM out (ao_opt_exp inst) \/
     MEM out (ao_opt_addsub inst) \/
     MEM out (ao_opt_and inst) \/
     MEM out (ao_opt_muldiv inst) \/
     MEM out (ao_opt_or dfg inst)) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    out.inst_opcode <> ASSERT
Proof
  strip_tac >> gen_tac >>
  pure_rewrite_tac[DISJ_IMP_THM] >> rpt conj_tac >>
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t'` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem ao_opt_eq_unary:
  LENGTH inst.inst_outputs = 1 /\
  inst.inst_opcode <> ISZERO /\ inst.inst_opcode <> ASSERT ==>
  !out. MEM out (ao_opt_eq dfg fr inst) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    out.inst_opcode <> ASSERT
Proof
  strip_tac >> gen_tac >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def] >>
  Cases_on `t` >> simp[ao_opt_eq_def] >>
  Cases_on `t'` >> simp[ao_opt_eq_def] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem ao_cmp_prefer_iz_unary:
  LENGTH inst.inst_outputs = 1 ==>
  !out.
    (MEM out (ao_cmp_prefer_iz_zero fr op1 inst) \/
     MEM out (ao_cmp_prefer_iz_max fr op1 inst) \/
     MEM out (ao_cmp_prefer_iz_general fr op1 op2 inst)) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    out.inst_opcode <> ASSERT
Proof
  strip_tac >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  Cases_on `fr "iz"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem ao_opt_comparator_unary:
  LENGTH inst.inst_outputs = 1 /\
  inst.inst_opcode <> ISZERO /\ inst.inst_opcode <> ASSERT ==>
  !out. MEM out (ao_opt_comparator dfg ra lbl idx fr inst) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    out.inst_opcode <> ASSERT
Proof
  strip_tac >> gen_tac >>
  `!op1 op2 out.
    (MEM out (ao_cmp_prefer_iz_zero fr op1 inst) \/
     MEM out (ao_cmp_prefer_iz_max fr op1 inst) \/
     MEM out (ao_cmp_prefer_iz_general fr op1 op2 inst)) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    out.inst_opcode <> ASSERT` by metis_tac[ao_cmp_prefer_iz_unary] >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  Cases_on `h = h'` >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >> simp[] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "not"` >> Cases_on `fr "iz"` >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem ao_peephole_inst_unary:
  !source inst. inst_wf source /\ inst.inst_opcode = source.inst_opcode /\
  LENGTH inst.inst_outputs = LENGTH source.inst_outputs /\
  LENGTH inst.inst_operands = LENGTH source.inst_operands ==>
  !out. MEM out (ao_peephole_inst dfg ra lbl idx fr inst) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  Cases_on `source.inst_opcode` >>
  full_simp_tac bool_ss [inst_wf_def] >> simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[] >>
  `inst.inst_opcode <> ISZERO /\ inst.inst_opcode <> ASSERT` by simp[] >>
  metis_tac[ao_simple_peephole_unary, ao_opt_eq_unary,
            ao_opt_comparator_unary]
QED

Theorem ao_inst_wf_unary:
  inst_wf inst ==>
    (inst.inst_opcode = ISZERO ==>
      LENGTH inst.inst_operands = 1 /\ LENGTH inst.inst_outputs = 1) /\
    (inst.inst_opcode = ASSERT ==> LENGTH inst.inst_operands = 1)
Proof
  Cases_on `inst.inst_opcode` >> simp[inst_wf_def]
QED

Theorem ao_transform_inst_unary:
  inst_wf inst ==>
  !out. MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) ==>
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1)
Proof
  strip_tac >> gen_tac >>
  drule ao_inst_wf_unary >> strip_tac >>
  simp[ao_transform_inst_def] >>
  qabbrev_tac `inst0 = ao_resolve_iszero_inst targets inst` >>
  `inst0.inst_opcode = inst.inst_opcode /\
   inst0.inst_outputs = inst.inst_outputs /\
   LENGTH inst0.inst_operands = LENGTH inst.inst_operands` by
    simp[Abbr `inst0`, ao_resolve_iszero_inst_fields] >>
  Cases_on `inst0.inst_outputs = []`
  >- (simp[] >> rpt strip_tac >> gvs[]) >>
  Cases_on `inst0.inst_opcode = ASSIGN \/ inst0.inst_opcode = PHI \/
            inst0.inst_opcode = PARAM`
  >- (simp[] >> rpt strip_tac >> gvs[]) >>
  simp[] >> Cases_on `ao_opt_producer dfg inst0`
  >- (`!out. MEM out (ao_peephole_inst dfg ra lbl idx fr
                       (ao_pre_flip_inst inst0)) ==>
        (out.inst_opcode = ISZERO ==>
          LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
        (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1)` by
        (Cases_on `is_comparator inst0.inst_opcode`
         >- (`is_comparator (ao_pre_flip_inst inst0).inst_opcode` by
               simp[ao_pre_flip_inst_shape] >>
             gvs[is_comparator_def] >>
             gvs[ao_peephole_inst_def, ao_pre_flip_inst_shape, inst_wf_def] >>
             mp_tac (Q.INST [`inst` |-> `ao_pre_flip_inst inst0`]
               ao_opt_comparator_unary) >>
             simp[ao_pre_flip_inst_shape] >> metis_tac[]) >>
         match_mp_tac ao_peephole_inst_unary >> qexists_tac `inst` >>
         simp[ao_pre_flip_inst_shape]) >>
      rpt strip_tac >> gvs[] >> drule ao_post_flip_result_mem >> strip_tac >>
      gvs[ao_post_flip_inst_shape] >> metis_tac[]) >>
  drule ao_opt_producer_shape >> strip_tac >> gvs[] >>
  simp[ao_post_flip_result_def, ao_post_flip_inst_shape] >> metis_tac[]
QED

Theorem ao_simple_peephole_control:
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI ==>
  !outs.
    (outs = ao_opt_shift inst \/
     outs = ao_opt_signextend ra lbl idx inst \/
     outs = ao_opt_exp inst \/ outs = ao_opt_addsub inst \/
     outs = ao_opt_and inst \/ outs = ao_opt_muldiv inst \/
     outs = ao_opt_or dfg inst) ==>
    outs <> [] /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI) outs
Proof
  strip_tac >> gen_tac >>
  pure_rewrite_tac[DISJ_IMP_THM] >> rpt conj_tac >>
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t'` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[is_terminator_def]
QED

Theorem ao_opt_eq_control:
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI ==>
  ao_opt_eq dfg fr inst <> [] /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
    (ao_opt_eq dfg fr inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def] >>
  Cases_on `t` >> simp[ao_opt_eq_def] >>
  Cases_on `t'` >> simp[ao_opt_eq_def] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  rpt (IF_CASES_TAC >> simp[is_terminator_def])
QED

Theorem ao_opt_comparator_control:
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI ==>
  ao_opt_comparator dfg ra lbl idx fr inst <> [] /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
    (ao_opt_comparator dfg ra lbl idx fr inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  Cases_on `h = h'` >> simp[is_terminator_def] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >>
  simp[is_terminator_def] >> pairarg_tac >> simp[] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_zero_def,
       ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def,
       is_terminator_def])
QED

Theorem ao_peephole_inst_control:
  ao_peephole_inst dfg ra lbl idx fr inst <> [] /\
  ((is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI) ==>
    ao_peephole_inst dfg ra lbl idx fr inst = [inst]) /\
  ((~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI) ==>
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
      (ao_peephole_inst dfg ra lbl idx fr inst))
Proof
  Cases_on `inst.inst_outputs = []`
  >- simp[ao_peephole_inst_def] >>
  Cases_on `inst.inst_opcode` >> simp[ao_peephole_inst_def, is_terminator_def] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI` by
    simp[is_terminator_def] >>
  metis_tac[ao_simple_peephole_control, ao_opt_eq_control,
            ao_opt_comparator_control]
QED

Theorem ao_transform_inst_control_owner:
  is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI ==>
  ao_transform_inst dfg ra lbl idx targets fr inst =
    [ao_resolve_iszero_inst targets inst]
Proof
  Cases_on `inst.inst_opcode` >> simp[is_terminator_def] >>
  simp[ao_transform_inst_def, ao_resolve_iszero_inst_fields,
       ao_opt_producer_def, ao_pre_flip_inst_shape,
       ao_peephole_inst_def, ao_post_flip_result_def, ao_post_flip_inst_shape,
       is_comparator_def, is_terminator_def]
QED

Theorem ao_post_flip_result_empty[local]:
  ao_post_flip_result xs = [] <=> xs = []
Proof
  Cases_on `xs` >> simp[ao_post_flip_result_def] >>
  Cases_on `t` >> simp[ao_post_flip_result_def]
QED

Theorem ao_transform_inst_noncontrol:
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI ==>
  ao_transform_inst dfg ra lbl idx targets fr inst <> [] /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >> simp[ao_transform_inst_def] >>
  qabbrev_tac `inst0 = ao_resolve_iszero_inst targets inst` >>
  `~is_terminator inst0.inst_opcode /\ inst0.inst_opcode <> PHI` by
    simp[Abbr `inst0`, ao_resolve_iszero_inst_fields] >>
  Cases_on `inst0.inst_outputs = []` >- simp[] >>
  Cases_on `inst0.inst_opcode = ASSIGN \/ inst0.inst_opcode = PHI \/
            inst0.inst_opcode = PARAM` >- simp[] >>
  simp[] >> Cases_on `ao_opt_producer dfg inst0`
  >- (simp[ao_post_flip_result_empty] >>
      `~is_terminator (ao_pre_flip_inst inst0).inst_opcode /\
       (ao_pre_flip_inst inst0).inst_opcode <> PHI` by
        (Cases_on `is_comparator inst0.inst_opcode` >>
         (simp[ao_pre_flip_inst_shape] >>
          `is_comparator (ao_pre_flip_inst inst0).inst_opcode` by
            simp[ao_pre_flip_inst_shape] >>
          gvs[is_comparator_def] >> simp[is_terminator_def])) >>
      `ao_peephole_inst dfg ra lbl idx fr (ao_pre_flip_inst inst0) <> [] /\
       EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
         (ao_peephole_inst dfg ra lbl idx fr (ao_pre_flip_inst inst0))` by
        metis_tac[ao_peephole_inst_control, ao_pre_flip_inst_shape] >>
      fs[EVERY_MEM] >> rpt strip_tac >>
      drule ao_post_flip_result_mem >> strip_tac >>
      gvs[ao_post_flip_inst_shape] >> metis_tac[]) >>
  simp[] >> drule ao_opt_producer_shape >> strip_tac >>
  gvs[ao_post_flip_result_def, ao_post_flip_inst_shape]
QED

Theorem ao_transform_inst_nonempty:
  ao_transform_inst dfg ra lbl idx targets fr inst <> []
Proof
  Cases_on `is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI`
  >- (gvs[] >> simp[ao_transform_inst_control_owner]) >>
  metis_tac[ao_transform_inst_noncontrol]
QED

Theorem ao_transform_inst_control:
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
    (FRONT (ao_transform_inst dfg ra lbl idx targets fr inst)) /\
  is_terminator (LAST (ao_transform_inst dfg ra lbl idx targets fr inst)).inst_opcode =
    is_terminator inst.inst_opcode /\
  ((LAST (ao_transform_inst dfg ra lbl idx targets fr inst)).inst_opcode = PHI <=>
    inst.inst_opcode = PHI)
Proof
  Cases_on `is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI`
  >- (gvs[] >> simp[ao_transform_inst_control_owner, ao_resolve_iszero_inst_fields]) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> PHI` by gvs[] >>
  `ao_transform_inst dfg ra lbl idx targets fr inst <> [] /\
   EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
     (ao_transform_inst dfg ra lbl idx targets fr inst)` by
    metis_tac[ao_transform_inst_noncontrol] >>
  gvs[EVERY_MEM] >> conj_tac
  >- metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL] >>
  metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]
QED

Theorem ao_transform_inst_successors:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) ==>
  get_successors (LAST (ao_transform_inst dfg ra lbl idx targets fr inst)) =
    get_successors inst
Proof
  strip_tac >>
  Cases_on `is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI`
  >- (gvs[] >> simp[ao_transform_inst_control_owner] >>
      metis_tac[ao_resolve_iszero_inst_successors]) >>
  `is_terminator
     (LAST (ao_transform_inst dfg ra lbl idx targets fr inst)).inst_opcode =
   is_terminator inst.inst_opcode` by metis_tac[ao_transform_inst_control] >>
  gvs[get_successors_def]
QED

Theorem ao_handle_offset_inst_labels:
  inst_ir_labels (ao_handle_offset_inst inst) = inst_ir_labels inst
Proof
  Cases_on `inst.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t'` >>
  simp[inst_ir_labels_def, operand_ir_labels_def]
QED

Theorem ao_flip_inst_labels:
  set (inst_ir_labels (ao_pre_flip_inst inst)) = set (inst_ir_labels inst) /\
  set (inst_ir_labels (ao_post_flip_inst inst)) = set (inst_ir_labels inst)
Proof
  Cases_on `inst.inst_operands` >>
  simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >>
  Cases_on `t` >> simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >>
  Cases_on `t'` >> simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >> Cases_on `h` >> Cases_on `h'` >>
  simp[inst_ir_labels_def, operand_ir_labels_def, EXTENSION, DISJ_COMM]
QED

Theorem ao_opt_producer_labels:
  ao_opt_producer dfg inst = SOME outs ==>
  !out. MEM out outs ==> set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)
Proof
  simp[ao_opt_producer_def] >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  simp[inst_ir_labels_def, operand_ir_labels_def]
QED

Theorem ao_simple_peephole_labels:
  (MEM out (ao_opt_shift inst) \/
   MEM out (ao_opt_signextend ra lbl idx inst) \/
   MEM out (ao_opt_exp inst) \/ MEM out (ao_opt_addsub inst) \/
   MEM out (ao_opt_and inst) \/ MEM out (ao_opt_muldiv inst) \/
   MEM out (ao_opt_or dfg inst)) ==>
  set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)
Proof
  pure_rewrite_tac[DISJ_IMP_THM] >> rpt conj_tac >>
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t'` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >>
  gvs[inst_ir_labels_def, operand_ir_labels_def, SUBSET_DEF]
QED

Theorem ao_opt_eq_labels:
  MEM out (ao_opt_eq dfg fr inst) ==>
  set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def] >>
  Cases_on `t` >> simp[ao_opt_eq_def] >>
  Cases_on `t'` >> simp[ao_opt_eq_def] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  Cases_on `h` >> Cases_on `h'` >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >>
  gvs[inst_ir_labels_def, operand_ir_labels_def, SUBSET_DEF]
QED

Theorem ao_opt_cmp_range_labels:
  ao_opt_cmp_range ra lbl idx inst is_gt signed = SOME op ==>
  operand_ir_labels [op] = []
Proof
  simp[ao_opt_cmp_range_def] >> rpt strip_tac >>
  gvs[AllCaseEqs(), operand_ir_labels_def]
QED

Theorem ao_cmp_prefer_iz_labels:
  !fr op1 op2 inst out.
  (MEM out (ao_cmp_prefer_iz_zero fr op1 inst) \/
   MEM out (ao_cmp_prefer_iz_max fr op1 inst) \/
   MEM out (ao_cmp_prefer_iz_general fr op1 op2 inst)) ==>
  set (inst_ir_labels out) SUBSET set (operand_ir_labels [op1;op2])
Proof
  rpt gen_tac >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  Cases_on `fr "iz"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def] >> rpt strip_tac >> gvs[] >>
  Cases_on `op1` >> Cases_on `op2` >>
  gvs[inst_ir_labels_def, operand_ir_labels_def, SUBSET_DEF]
QED

Theorem ao_opt_comparator_labels:
  !out. MEM out (ao_opt_comparator dfg ra lbl idx fr inst) ==>
  set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  Cases_on `h = h'`
  >- simp[inst_ir_labels_def, operand_ir_labels_def] >>
  simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)`
  >- (qspecl_then [`fr`,`h`,`h'`,`inst`] mp_tac ao_cmp_prefer_iz_labels >>
      simp[] >> strip_tac >> simp[] >> pairarg_tac >> simp[] >>
      rpt (IF_CASES_TAC >> simp[]) >>
      Cases_on `fr "not"` >> Cases_on `fr "iz"` >> simp[] >>
      Cases_on `h` >> Cases_on `h'` >> rpt strip_tac >> gvs[] >>
      simp[inst_ir_labels_def, operand_ir_labels_def, SUBSET_DEF] >>
      qpat_x_assum `!out. _ ==> _` (qspec_then `out` mp_tac) >>
      simp[inst_ir_labels_def, operand_ir_labels_def, SUBSET_DEF] >>
      metis_tac[]) >>
  drule ao_opt_cmp_range_labels >> strip_tac >>
  simp[inst_ir_labels_def, SUBSET_DEF]
QED

Theorem ao_peephole_inst_labels:
  !out. MEM out (ao_peephole_inst dfg ra lbl idx fr inst) ==>
  set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac
  >~ [`MEM out (ao_opt_eq dfg fr inst)`]
  >- (irule ao_opt_eq_labels >> qexists_tac `dfg` >> qexists_tac `fr` >> simp[])
  >~ [`MEM out (ao_opt_comparator dfg ra lbl idx fr inst)`]
  >- (irule ao_opt_comparator_labels >>
      qexistsl_tac [`dfg`,`fr`,`idx`,`lbl`,`ra`] >> simp[]) >>
  irule ao_simple_peephole_labels >>
  qexistsl_tac [`dfg`,`idx`,`lbl`,`ra`] >> simp[]
QED

Theorem ao_resolve_iszero_inst_ir_labels:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) ==>
  set (inst_ir_labels (ao_resolve_iszero_inst targets inst)) SUBSET
    set (inst_ir_labels inst)
Proof
  strip_tac >> simp[inst_ir_labels_def, SUBSET_DEF,
    MEM_operand_ir_labels, ao_resolve_iszero_inst_def, MEM_MAP] >>
  rpt strip_tac >>
  `get_label (ao_resolve_iszero_op targets inst.inst_opcode y) = get_label y` by
    metis_tac[ao_resolve_iszero_op_label] >>
  `get_label y = SOME x` by metis_tac[get_label_def] >>
  Cases_on `y` >> gvs[get_label_def]
QED

Theorem ao_transform_inst_labels:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) ==>
  !out. MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) ==>
    set (inst_ir_labels out) SUBSET set (inst_ir_labels inst)
Proof
  strip_tac >>
  `set (inst_ir_labels (ao_resolve_iszero_inst targets inst)) SUBSET
    set (inst_ir_labels inst)` by
    (irule ao_resolve_iszero_inst_ir_labels >> metis_tac[]) >>
  simp[ao_transform_inst_def] >>
  qabbrev_tac `inst0 = ao_resolve_iszero_inst targets inst` >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `ao_opt_producer dfg inst0`
  >- (rpt strip_tac >> gvs[] >> drule ao_post_flip_result_mem >> strip_tac >> gvs[] >>
      simp[ao_flip_inst_labels] >>
      metis_tac[ao_peephole_inst_labels, ao_flip_inst_labels, SUBSET_TRANS]) >>
  drule ao_opt_producer_labels >> strip_tac >>
  simp[] >> rpt strip_tac >> drule ao_post_flip_result_mem >> strip_tac >>
  gvs[ao_flip_inst_labels] >> metis_tac[SUBSET_TRANS]
QED

Theorem ao_residual_operand_order[local]:
  ~MEM inst.inst_opcode [ADD; MUL; AND; OR; XOR; EQ; GT; LT; SGT; SLT] ==>
  ao_pre_flip_inst inst = inst /\ ao_post_flip_inst inst = inst
Proof
  simp[MEM] >> strip_tac >> Cases_on `inst.inst_operands` >>
  simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >>
  Cases_on `t` >> simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >>
  Cases_on `t'` >>
  simp[ao_pre_flip_inst_def, ao_post_flip_inst_def, is_comparator_def]
QED

Theorem ao_transform_inst_residual_singleton:
  !inst dfg ra lbl idx targets fr.
  ~MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE] ==>
  ao_transform_inst dfg ra lbl idx targets fr inst =
    [ao_resolve_iszero_inst targets inst]
Proof
  rpt gen_tac >> strip_tac >>
  `~MEM (ao_resolve_iszero_inst targets inst).inst_opcode
     [ADD; MUL; AND; OR; XOR; EQ; GT; LT; SGT; SLT]` by
    gvs[MEM, ao_resolve_iszero_inst_fields] >>
  drule ao_residual_operand_order >> strip_tac >>
  gvs[MEM, ao_transform_inst_def, ao_resolve_iszero_inst_fields,
      ao_opt_producer_def, ao_peephole_inst_def, ao_post_flip_result_def] >>
  rpt (IF_CASES_TAC >> gvs[])
QED

(* EXTCODESIZE is not residual, but its transform is still the resolve. *)
Theorem ao_transform_inst_extcodesize_singleton:
  !inst dfg ra lbl idx targets fr.
  inst.inst_opcode = EXTCODESIZE ==>
  ao_transform_inst dfg ra lbl idx targets fr inst =
    [ao_resolve_iszero_inst targets inst]
Proof
  rpt gen_tac >> strip_tac >>
  `ao_post_flip_inst (ao_resolve_iszero_inst targets inst) = ao_resolve_iszero_inst targets inst` by
    (mp_tac (Q.INST [`inst` |-> `ao_resolve_iszero_inst targets inst`] ao_residual_operand_order) >>
     simp[ao_resolve_iszero_inst_fields]) >>
  simp[ao_transform_inst_def, ao_opt_producer_def, ao_resolve_iszero_inst_fields,
       ao_post_flip_result_def] >>
  Cases_on `(ao_resolve_iszero_inst targets inst).inst_outputs = []` >> simp[]
QED

(* The transform at the opcodes of its scalar rules, those of the comparators
   aside, and the rule SIGNEXTEND takes. *)
Theorem ao_transform_inst_scalar_dispatch:
  !inst dfg ra lbl idx targets fr.
  MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] ==>
  ao_transform_inst dfg ra lbl idx targets fr inst =
    (if inst.inst_outputs = [] then [ao_resolve_iszero_inst targets inst]
     else
       case ao_opt_producer dfg (ao_resolve_iszero_inst targets inst) of
         SOME result => ao_post_flip_result result
       | NONE =>
           ao_post_flip_result
             (ao_peephole_inst dfg ra lbl idx fr
                (ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)))) /\
  (inst.inst_opcode = SIGNEXTEND /\ inst.inst_outputs <> [] ==>
   ao_peephole_inst dfg ra lbl idx fr
     (ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)) =
   ao_opt_signextend ra lbl idx
     (ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)))
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qpat_x_assum `MEM _ _` mp_tac >> simp[MEM] >>
      rw[ao_transform_inst_def, ao_resolve_iszero_inst_fields] >> fs[]) >>
  strip_tac >>
  simp[ao_peephole_inst_def, ao_pre_flip_inst_shape, ao_resolve_iszero_inst_fields,
       is_comparator_def] >> fs[]
QED

Triviality ao_opt_signextend_member:
  MEM j (ao_opt_signextend ra lbl idx inst) /\ j.inst_opcode = SIGNEXTEND ==> j = inst
Proof
  simp[ao_opt_signextend_def, LET_THM] >> rpt CASE_TAC >> rpt strip_tac >> gvs[]
QED

(* A SIGNEXTEND written at a SIGNEXTEND is the resolved instruction. *)
Theorem ao_transform_inst_signextend_member:
  !inst dfg ra lbl idx targets fr j.
  inst.inst_opcode = SIGNEXTEND /\
  MEM j (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  j.inst_opcode = SIGNEXTEND ==>
  j = ao_resolve_iszero_inst targets inst
Proof
  rpt gen_tac >> strip_tac >> qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  `r.inst_opcode = SIGNEXTEND` by simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
  `ao_pre_flip_inst r = r /\ ao_post_flip_inst r = r` by
    (simp[ao_pre_flip_inst_def, ao_post_flip_inst_def] >> rpt CASE_TAC >> gvs[is_comparator_def]) >>
  mp_tac (Q.SPECL [`inst`,`dfg`,`ra`,`lbl`,`idx`,`targets`,`fr`] ao_transform_inst_scalar_dispatch) >>
  simp[] >> qpat_assum `Abbrev (r = _)`
    (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `inst.inst_outputs = []` >- (strip_tac >> fs[]) >>
  Cases_on `ao_opt_producer dfg r` >> strip_tac >> fs[]
  >- (drule ao_post_flip_result_mem >> strip_tac >>
      fs[ao_post_flip_inst_shape] >> drule_all ao_opt_signextend_member >> simp[]) >>
  qpat_x_assum `ao_opt_producer dfg r = SOME _` mp_tac >>
  simp[ao_opt_producer_def] >> rpt CASE_TAC >> rpt strip_tac >>
  gvs[ao_post_flip_result_def, ao_post_flip_inst_shape]
QED

Theorem ao_cmp_flip_apply_inst_ids:
  MAP (\i. i.inst_id) (ao_cmp_flip_apply_inst flips removes named inst) =
  if IS_SOME (ALOOKUP flips inst.inst_id) \/ MEM inst.inst_id removes then [inst.inst_id]
  else case ALOOKUP named inst.inst_id of
         NONE => [inst.inst_id]
       | SOME (out,id,v) => [id; inst.inst_id]
Proof
  Cases_on `ALOOKUP flips inst.inst_id`
  >- (simp[ao_cmp_flip_apply_inst_def] >>
      Cases_on `MEM inst.inst_id removes` >> simp[] >>
      Cases_on `ALOOKUP named inst.inst_id` >> simp[] >>
      PairCases_on `x` >> simp[]) >>
  PairCases_on `x` >> simp[ao_cmp_flip_apply_inst_def]
QED

Theorem ao_cmp_flip_apply_inst_id_origin:
  MEM j (ao_cmp_flip_apply_inst flips removes named i) ==>
  j.inst_id = i.inst_id \/
  ?out v. ALOOKUP named i.inst_id = SOME (out,j.inst_id,v)
Proof
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes`
      >- simp[ao_cmp_flip_apply_inst_def] >>
      Cases_on `ALOOKUP named i.inst_id`
      >- simp[ao_cmp_flip_apply_inst_def] >>
      PairCases_on `x` >>
      simp[ao_cmp_flip_apply_inst_def] >> rpt strip_tac >> gvs[]) >>
  PairCases_on `x` >> simp[ao_cmp_flip_apply_inst_def]
QED

Theorem ao_cmp_flip_apply_insts_distinct:
  ALL_DISTINCT (MAP (\i. i.inst_id) insts) /\
  EVERY (\i. i.inst_id < n) insts /\
  ALL_DISTINCT (MAP (\(a,out,id,v). id) named) /\
  EVERY (\(a,out,id,v). n <= id) named ==>
  ALL_DISTINCT (MAP (\i. i.inst_id)
    (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) insts)))
Proof
  Induct_on `insts` >> simp[] >> rpt strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id)
    (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) insts)))` by metis_tac[] >>
  simp[ao_cmp_flip_apply_inst_ids, ALL_DISTINCT_APPEND] >>
  `!i out id v. ALOOKUP named i = SOME (out,id,v) ==> n <= id` by
    (rpt strip_tac >> imp_res_tac ALOOKUP_MEM >>
     gvs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `!a out id v b out' v'.
    ALOOKUP named a = SOME (out,id,v) /\
    ALOOKUP named b = SOME (out',id,v') ==> a = b` by
    (rpt strip_tac >> imp_res_tac ALOOKUP_MEM >>
     metis_tac[ao_named_insert_id_injective]) >>
  Cases_on `ALOOKUP named h.inst_id` >> simp[] >>
  rpt pairarg_tac >> gvs[] >>
  Cases_on `IS_SOME (ALOOKUP flips h.inst_id) \/ MEM h.inst_id removes` >> simp[] >>
  gvs[EVERY_MEM, MEM_MAP] >>
  simp[MEM_MAP, MEM_FLAT] >>
  rpt strip_tac >> gvs[] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  imp_res_tac ao_cmp_flip_apply_inst_id_origin >> gvs[] >>
  res_tac >> gvs[] >> PairCases_on `x` >> gvs[] >>
  res_tac >> gvs[] >> metis_tac[]
QED

(* One visit's put keeps ids distinct.  The texts on distinct ids over a visit
   and over the fold in algebraicOptWfProofs are proved from this one and
   ao_fold_ids. *)
Theorem ao_put_ids_distinct:
  fn_inst_ids_distinct g /\
  EVERY (\i. i.inst_id < supply.irs_next_inst) (fn_insts g) /\
  ao_alloc_fresh supply = (fr,supply') /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  ao_rewrite_layout i fr out ==>
  fn_inst_ids_distinct (ao_put id out g)
Proof
  strip_tac >> drule venomInstTheory.FIND_P >> disch_then (assume_tac o CONV_RULE BETA_CONV) >>
  drule venomInstTheory.FIND_MEM >> rewrite_tac[MEM_SPLIT] >> strip_tac >>
  `!xs. ~MEM id (MAP (\j. j.inst_id) xs) ==>
    FLAT (MAP (\j. if j.inst_id = id then out else [j]) xs) = xs` by (Induct >> simp[]) >>
  `FLAT (MAP (\j. if j.inst_id = id then out else [j]) (fn_insts g)) = l1 ++ out ++ l2` by
    fs[ao_fn_inst_ids_distinct_alt,MAP_APPEND,ALL_DISTINCT_APPEND,FLAT_APPEND] >>
  `fn_insts (ao_put id out g) = l1 ++ out ++ l2` by
    (qpat_x_assum `FLAT (MAP _ (fn_insts g)) = _` (SUBST1_TAC o SYM) >>
     qpat_x_assum `fn_insts g = _` kall_tac >>
     simp[ao_put_def,fn_insts_def,venomFnInstsProofsTheory.fn_insts_blocks_flat,
          MAP_MAP_o,combinTheory.o_DEF,MAP_FLAT,rich_listTheory.FLAT_FLAT]) >>
  drule ao_alloc_fresh_props >> strip_tac >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) out)` by
    (irule ao_rewrite_layout_distinct_ids >> qexistsl_tac [`fr`,`i`] >> fs[EVERY_APPEND]) >>
  drule ao_rewrite_layout_ids >> strip_tac >>
  fs[ao_fn_inst_ids_distinct_alt,MAP_APPEND,ALL_DISTINCT_APPEND,EVERY_APPEND,EVERY_MEM,SUBSET_DEF] >>
  rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[DECIDE ``!n:num. ~(n < n) /\ ~(SUC n < n)``]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  map_every qid_spec_tac [`s'`, `outs`, `idx`, `s`] >>
  Induct_on `insts` >> simp[ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) insts` >>
  gvs[] >>
  drule ao_alloc_fresh_props >> strip_tac >>
  `EVERY (\i. i.inst_id < r.irs_next_inst) insts` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  `EVERY (\i. i.inst_id < r''.irs_next_inst) q'` by metis_tac[] >>
  `EVERY (\i. i.inst_id < r.irs_next_inst)
    (ao_transform_inst dfg ra lbl idx targets q h)` by
    (mp_tac (Q.INST [`inst` |-> `h`, `fr` |-> `q`, `s'` |-> `r`]
       ao_transform_inst_fresh_ids) >> simp[EVERY_MAP]) >>
  drule ao_transform_insts_supply_used_vars >> strip_tac >>
  gvs[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!i. MEM i (ao_transform_inst _ _ _ _ _ _ _) ==> _`
    drule >> simp[]
QED
*)
Theorem ao_transform_insts_supply_bound:
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  EVERY (\i. i.inst_id < s'.irs_next_inst) (fn_insts fn')
Proof
  PairCases_on `p` >> strip_tac >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)`
  >- gvs[ao_visit_def] >>
  rename1 `FIND _ _ = SOME i` >> drule venomInstTheory.FIND_MEM >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >> asm_simp_tac (srw_ss()) [ao_visit_def, LET_THM] >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 out fn` >> strip_tac >>
  drule ao_alloc_fresh_bounds >> drule ao_alloc_fresh_props >> strip_tac >> strip_tac >>
  `EVERY (\u. u.inst_id < t.irs_next_inst) (fn_insts mid)` by
    (`ao_rewrite_layout i fr out` by asm_simp_tac (srw_ss()) [Abbr `out`, ao_transform_inst_layout] >>
     drule ao_rewrite_layout_ids >>
     simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
          MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT,
          EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS, SUBSET_DEF] >>
     strip_tac >> rpt strip_tac >>
     rename1 `MEM b fn.fn_blocks` >> rename1 `MEM original b.bb_instructions` >>
     `MEM original (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
     `i.inst_id < s.irs_next_inst /\ original.inst_id < s.irs_next_inst` by fs[EVERY_MEM] >>
     Cases_on `original.inst_id = p2` >> fs[]
     >- (qpat_assum `!j. MEM j out ==> _` drule >> strip_tac >> decide_tac) >>
     decide_tac) >>
  Cases_on `ao_cmp_flip_scan dfg out` >> PairCases_on `r` >>
  rename1 `ao_cmp_flip_scan dfg out = (flips,removes,inserts)` >>
  Cases_on `NULL flips` >- gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply t inserts` >>
  rename1 `ao_name_inserts_supply t inserts = (named,next)` >>
  gvs[ao_cmp_flip_function_supply_def] >>
  drule ao_name_inserts_supply_numeric >> strip_tac >>
  simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       ao_cmp_flip_apply_fn_def, MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT,
       rich_listTheory.FLAT_FLAT, EVERY_MEM, MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
  rpt strip_tac >> drule ao_cmp_flip_apply_inst_id_origin >> strip_tac
  >- (`MEM y (fn_insts mid)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
      qpat_assum `EVERY _ (fn_insts mid)` (drule o REWRITE_RULE [EVERY_MEM]) >>
      simp[] >> decide_tac) >>
  drule_all ao_name_inserts_supply_lookup_bound >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  map_every qid_spec_tac [`s'`, `outs`, `idx`, `s`] >>
  Induct_on `insts` >> simp[ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) insts` >>
  gvs[] >> drule ao_alloc_fresh_props >> strip_tac >>
  `EVERY (\i. i.inst_id < r.irs_next_inst) insts` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) q')` by metis_tac[] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id)
     (ao_transform_inst dfg ra lbl idx targets q h)) /\
   EVERY (\id. id < r.irs_next_inst)
     (MAP (\i. i.inst_id) (ao_transform_inst dfg ra lbl idx targets q h))`
    by (mp_tac (Q.INST [`inst` |-> `h`, `fr` |-> `q`, `s'` |-> `r`]
      ao_transform_inst_fresh_ids) >> simp[]) >>
  simp[ALL_DISTINCT_APPEND] >>
  gen_tac >> strip_tac >> strip_tac >>
  `MEM e (MAP (\i. i.inst_id) insts) \/ r.irs_next_inst <= e`
    by metis_tac[ao_transform_insts_supply_id_origin] >>
  `e = h.inst_id \/ s.irs_next_inst <= e`
    by metis_tac[ao_transform_inst_supply_id_origin] >>
  gvs[EVERY_MEM, MEM_MAP] >>
  metis_tac[arithmeticTheory.NOT_LESS, arithmeticTheory.LESS_TRANS]
QED
*)
Theorem ao_transform_insts_supply_distinct_ids:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn'))
Proof
  PairCases_on `p` >> strip_tac >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)` >- gvs[ao_visit_def] >>
  rename1 `FIND _ _ = SOME i` >> drule venomInstTheory.FIND_MEM >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >> asm_simp_tac (srw_ss()) [ao_visit_def, LET_THM] >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 out fn` >> strip_tac >>
  drule ao_alloc_fresh_props >> strip_tac >>
  `ao_rewrite_layout i fr out` by asm_simp_tac (srw_ss()) [Abbr `out`, ao_transform_inst_layout] >>
  `fn_inst_ids_distinct mid` by
    (simp[Abbr `mid`] >> irule ao_put_ids_distinct >> simp[ao_fn_inst_ids_distinct_alt] >> metis_tac[]) >>
  Cases_on `ao_cmp_flip_scan dfg out` >> PairCases_on `r` >>
  rename1 `ao_cmp_flip_scan dfg out = (flips,removes,inserts)` >>
  Cases_on `NULL flips` >- gvs[ao_cmp_flip_function_supply_def, ao_fn_inst_ids_distinct_alt] >>
  Cases_on `ao_name_inserts_supply t inserts` >>
  rename1 `ao_name_inserts_supply t inserts = (named,next)` >>
  gvs[ao_cmp_flip_function_supply_def] >>
  `EVERY (\u. u.inst_id < t.irs_next_inst) (fn_insts mid)` by
    (drule ao_rewrite_layout_ids >>
     simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
          MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT,
          EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS, SUBSET_DEF] >>
     strip_tac >> rpt strip_tac >>
     rename1 `MEM b fn.fn_blocks` >> rename1 `MEM original b.bb_instructions` >>
     `i.inst_id < s.irs_next_inst /\ original.inst_id < s.irs_next_inst` by
       (fs[EVERY_MEM] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
     Cases_on `original.inst_id = p2` >> fs[]
     >- (qpat_assum `!j. MEM j out ==> _` drule >> strip_tac >> decide_tac) >> decide_tac) >>
  `fn_insts (ao_cmp_flip_apply_fn flips removes named mid) =
    FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) (fn_insts mid))` by
    simp[ao_cmp_flip_apply_fn_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
         MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
  asm_simp_tac bool_ss [] >> irule ao_cmp_flip_apply_insts_distinct >>
  drule ao_name_inserts_supply_numeric >> strip_tac >> fs[ao_fn_inst_ids_distinct_alt] >>
  qexists_tac `t.irs_next_inst` >> fs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]
QED

(* ===== The one induction over the fold ===== *)

(* Distinct ids, and the supply's bound on them, hold at every point of the
   fold.  A family of texts gives one visit's step under them, for a property Q
   of the places still to visit and the function carried; it needs no induction
   of its own.  A Q that names the function the fold starts from relates the
   two. *)
Theorem ao_places_ids:
  MAP (SND o SND) (ao_places fn) = MAP (\i. i.inst_id) (fn_insts fn)
Proof
  simp[ao_places_def,fn_insts_def,venomFnInstsProofsTheory.fn_insts_blocks_flat,MAP_FLAT,MAP_MAP_o,
       combinTheory.o_DEF] >> simp[ETA_AX,indexedListsTheory.MAPi_EQ_MAP]
QED

Theorem ao_fold_ids:
  !ps fn s fn' s'.
    (!p rest g t g' t'.
       fn_inst_ids_distinct g /\
       EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts g) /\
       Q (p::rest) g t /\ ao_visit ra targets (g,t) p = (g',t') ==>
       Q rest g' t') /\
    fn_inst_ids_distinct fn /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
    Q ps fn s /\
    FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
    fn_inst_ids_distinct fn' /\
    EVERY (\i. i.inst_id < s'.irs_next_inst) (fn_insts fn') /\
    Q [] fn' s'
Proof
  Induct_on `ps` >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `ao_visit ra targets (fn,s) h` >> fs[] >>
  rename1 `ao_visit ra targets (fn,s) h = (g,t)` >>
  `Q ps g t` by metis_tac[] >>
  `EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts g)` by
    metis_tac[ao_transform_insts_supply_bound] >>
  `fn_inst_ids_distinct g` by
    metis_tac[ao_fn_inst_ids_distinct_alt,ao_transform_insts_supply_distinct_ids] >>
  first_x_assum (qspecl_then [`g`,`t`,`fn'`,`s'`] mp_tac) >> simp[] >>
  impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

(* Off the comparator arm a visit is one put: no flip follows it. *)
Theorem ao_visit_one_put:
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  ~is_comparator i.inst_opcode /\ ao_alloc_fresh supply = (fr,supply') /\
  live = ao_live_targets (dfg_build_function g) targets ==>
  ao_visit ra targets (g,supply) (lbl,idx,id) =
    (ao_put id
       (ao_transform_inst
          (dfg_build_function (ao_put id [ao_resolve_iszero_inst live i] g))
          ra lbl idx live fr i) g, supply')
Proof
  strip_tac >> simp_tac bool_ss [ao_visit_def, LET_THM] >>
  asm_simp_tac bool_ss [LET_THM] >>
  qpat_x_assum `live = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live i] g)` >>
  qabbrev_tac `chunk = ao_transform_inst dfg ra lbl idx live fr i` >>
  `!xs. EVERY (\u. ~is_comparator u.inst_opcode) xs ==> ao_cmp_flip_scan dfg xs = ([],[],[])` by
    (Induct >> simp[ao_cmp_flip_scan_def]) >>
  `EVERY (\u. ~is_comparator u.inst_opcode) chunk` by
    (simp_tac bool_ss [Abbr `chunk`, ao_transform_inst_def, LET_THM] >>
     qabbrev_tac `r = ao_resolve_iszero_inst live i` >>
     `~is_comparator r.inst_opcode` by simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
     rpt (IF_CASES_TAC >> simp[]) >>
     `!xs. EVERY (\u. ~is_comparator u.inst_opcode) xs ==>
       EVERY (\u. ~is_comparator u.inst_opcode) (ao_post_flip_result xs)` by
       (simp[EVERY_MEM] >> rpt strip_tac >> drule ao_post_flip_result_mem >> strip_tac >>
        gvs[ao_post_flip_inst_shape] >> metis_tac[]) >>
     Cases_on `ao_opt_producer dfg r` >> simp[] >> first_x_assum irule
     >~ [`ao_opt_producer dfg r = SOME _`] >-
       (qpat_x_assum `ao_opt_producer dfg r = SOME _` mp_tac >>
        simp[ao_opt_producer_def, AllCaseEqs()] >> rpt strip_tac >> gvs[is_comparator_def]) >>
     qabbrev_tac `p = ao_pre_flip_inst r` >>
     `~is_comparator p.inst_opcode` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
     Cases_on `p.inst_opcode` >> fs[is_comparator_def, ao_peephole_inst_def] >>
     simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def,
          ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def, is_comparator_def] >>
     rpt ((IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC ORELSE pairarg_tac) >>
          simp[is_comparator_def])) >>
  res_tac >> simp[ao_cmp_flip_function_supply_def]
QED

(* A comparator the transform emits is all it emits. *)
Theorem ao_transform_inst_comparator_singleton:
  is_comparator inst.inst_opcode /\
  MEM u (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  is_comparator u.inst_opcode ==>
  ao_transform_inst dfg ra lbl idx targets fr inst = [u]
Proof
  strip_tac >> qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  `is_comparator r.inst_opcode` by simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
  qpat_x_assum `MEM u _` mp_tac >> simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `r.inst_outputs = []` >- simp[] >>
  `r.inst_opcode <> ASSIGN /\ r.inst_opcode <> PHI /\ r.inst_opcode <> PARAM` by fs[is_comparator_def] >>
  asm_simp_tac bool_ss [] >> Cases_on `ao_opt_producer dfg r` >> simp[]
  >- (qabbrev_tac `p = ao_pre_flip_inst r` >>
      `ao_peephole_inst dfg ra lbl idx fr p = ao_opt_comparator dfg ra lbl idx fr p` by
        (`is_comparator p.inst_opcode /\ p.inst_outputs <> []` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
         fs[is_comparator_def] >> simp[ao_peephole_inst_def]) >>
      asm_simp_tac bool_ss [] >>
      Cases_on `p.inst_operands` >> simp[ao_opt_comparator_def, ao_post_flip_result_def] >>
      Cases_on `t` >> simp[ao_opt_comparator_def, ao_post_flip_result_def] >>
      Cases_on `t'` >> simp[ao_opt_comparator_def, ao_post_flip_result_def] >>
      Cases_on `h = h'` >> simp[] >>
      Cases_on `ao_opt_cmp_range ra lbl idx p (p.inst_opcode = GT \/ p.inst_opcode = SGT)
        (p.inst_opcode = SGT \/ p.inst_opcode = SLT)` >> simp[ao_post_flip_result_def] >>
      pairarg_tac >> simp[] >> rpt (IF_CASES_TAC >> simp[ao_post_flip_result_def]) >>
      Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
      simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
           ao_cmp_prefer_iz_general_def, ao_post_flip_result_def] >>
      rpt strip_tac >> gvs[ao_post_flip_inst_shape, is_comparator_def]) >>
  drule ao_opt_producer_shape >> strip_tac >> simp[ao_post_flip_result_def]
QED
