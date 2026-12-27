Theory o2WalkAlgebraicRetpc
Ancestors
  algebraicOptDefs algebraicOptShapeProofs algebraicOptMainShapeProofs
  algebraicOptChainProofs algebraicOptSupplyProofs unitShapeDefs o2UnitShapeDefs
  algebraicOptWfProofs algebraicOptCmpCoherenceProofs algebraicOptCmpScanProofs
  algebraicOptSsaCmpProofs o2WalkAlgebraic copyPhiVarOrigin unitLabelMapIdentity fmpStepRetpcShape
  o2WalkRetpcFrame venomFnScheduleRunner passSharedDefs venomInst venomWf irSupply list rich_list pred_set alist option

Overload retpc_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var fn) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``
Overload retpc_return[local] =
  ``\fn i. MEM i.inst_opcode [RET; RETFMP; DRET] ==>
    ?front v. i.inst_operands = front ++ [Var v] /\ retpc_var fn v``
Overload retpc_use_from[local] =
  ``\fn i. !v. retpc_var fn v /\ MEM (Var v) i.inst_operands ==> retpc_use_ok i v``

Theorem ao_iszero_avoids_retpc[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ MEM i (fn_insts fn) /\
  i.inst_opcode = ISZERO ==>
  EVERY (\op. !v. op = Var v ==> ~retpc_var fn v) i.inst_operands /\
  EVERY (\v. ~retpc_var fn v) i.inst_outputs
Proof
  simp[EVERY_MEM] >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      gvs[] >> drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  rpt strip_tac >>
  qpat_x_assum `retpc_shape_ok fn`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
    (qspecl_then [`i`, `v`] mp_tac) >> simp[]
QED

Theorem ao_chain_avoids_retpc[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  ALOOKUP targets k = SOME chn ==>
  EVERY (\op. !v. op = Var v ==> ~retpc_var fn v) chn
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = ISZERO ==>
    EVERY (\op. !v. op = Var v ==> ~retpc_var fn v) i.inst_operands /\
    EVERY ((\op. !v. op = Var v ==> ~retpc_var fn v) o Var) i.inst_outputs) insts` by
     (simp[Once EVERY_MEM, combinTheory.o_DEF] >> gen_tac >> strip_tac >>
      disch_tac >> `MEM i (fn_insts fn)` by fs[EVERY_MEM] >>
      drule_all ao_iszero_avoids_retpc >> simp[]) >>
  mp_tac (Q.INST [`P` |-> `\op. !v. op = Var v ==> ~retpc_var fn v`]
    ao_compute_iszero_targets_member_property) >>
  impl_tac >- simp[] >>
  fs[SUBSET_DEF] >> metis_tac[ALOOKUP_MEM]
QED

Theorem ao_iszero_target_avoids_retpc[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  retpc_var fn v ==>
  ALOOKUP targets v = NONE
Proof
  strip_tac >> Cases_on `ALOOKUP targets v` >> simp[] >>
  rename1 `ALOOKUP targets v = SOME chn` >>
  `MEM (v,chn) (ao_compute_iszero_targets insts)` by
    (fs[SUBSET_DEF] >> metis_tac[ALOOKUP_MEM]) >>
  drule ao_compute_iszero_targets_member_chain >> strip_tac >>
  `MEM (Var v) chn` by metis_tac[LAST_MEM] >>
  drule_all ao_chain_avoids_retpc >>
  simp_tac bool_ss [EVERY_MEM] >> metis_tac[]
QED

Theorem ao_resolve_retpc_operand[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  retpc_var fn v ==>
  (ao_resolve_iszero_op targets opc op = Var v <=> op = Var v)
Proof
  strip_tac >> Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  rename1 `ALOOKUP _ u` >>
  Cases_on `ALOOKUP targets u` >> simp[] >>
  `u <> v` by metis_tac[ao_iszero_target_avoids_retpc, optionTheory.NOT_SOME_NONE] >>
  qmatch_goalsub_abbrev_tac `EL j x` >>
  rpt (IF_CASES_TAC >> simp[]) >>
  `MEM (EL j x) x` by simp[EL_MEM] >>
  `EVERY (\op. !v. op = Var v ==> ~retpc_var fn v) x` by
    metis_tac[ao_chain_avoids_retpc] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem ao_resolve_retpc_uses[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  retpc_var fn v ==>
  (MEM (Var v) (ao_resolve_iszero_inst targets i).inst_operands <=>
   MEM (Var v) i.inst_operands)
Proof
  strip_tac >> simp[ao_resolve_iszero_inst_def, MEM_MAP] >>
  metis_tac[ao_resolve_retpc_operand]
QED

Theorem ao_resolve_retpc_writers[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  inst_wf i /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ retpc_var fn v ==>
  ao_resolve_iszero_inst targets i = i
Proof
  strip_tac >>
  `!x. MEM (Var x) i.inst_operands ==> retpc_var fn x` by
    (qpat_x_assum `retpc_shape_ok fn`
       (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
       (qspecl_then [`i`, `v`] mp_tac) >>
     asm_simp_tac bool_ss [] >> strip_tac >> gvs[inst_wf_def]) >>
  simp[ao_resolve_iszero_inst_def, instruction_component_equality] >>
  GEN_REWRITE_TAC RAND_CONV empty_rewrites [GSYM MAP_ID] >>
  irule MAP_CONG >> simp[] >>
  Cases >> simp[ao_resolve_iszero_op_def] >>
  rpt strip_tac >>
  `ALOOKUP targets s = NONE` by
    metis_tac[ao_iszero_target_avoids_retpc] >> simp[]
QED

Theorem ao_retpc_copy_writes[local]:
  inst_wf i /\ MEM i (fn_insts fn) /\
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
  MEM (Var v) i.inst_operands /\ retpc_var fn v ==>
  ?x. MEM x i.inst_outputs /\ retpc_var fn x
Proof
  simp[retpc_var_def] >> rpt strip_tac
  >- (gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      irule (cj 2 copy_phi_var_rules) >> qexistsl_tac [`i`, `v`] >> simp[]) >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  irule (cj 3 copy_phi_var_rules) >> qexistsl_tac [`i`, `v`] >> simp[]
QED

Theorem ao_resolve_retpc_use_ok[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  retpc_var fn v /\ retpc_use_ok i v ==>
  retpc_use_ok (ao_resolve_iszero_inst targets i) v
Proof
  strip_tac >>
  qpat_x_assum `retpc_use_ok i v` mp_tac >>
  simp[retpc_use_ok_def, ao_resolve_iszero_inst_def] >>
  rpt strip_tac >> gvs[MAP_APPEND] >>
  `ao_resolve_iszero_op targets i.inst_opcode (Var v) = Var v`
    by metis_tac[ao_resolve_retpc_operand] >>
  simp[MEM_MAP] >> metis_tac[ao_resolve_retpc_operand]
QED

Theorem ao_transform_inst_retpc_free[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  fr "xor" = fr "not" /\ ~retpc_var fn (SND (fr "not")) /\
  ~retpc_var fn (SND (fr "iz")) /\
  EVERY (\v. ~retpc_var fn v) (inst_ir_vars i) /\
  MEM out (ao_transform_inst dfg ra lbl idx targets fr i) ==>
  EVERY (\v. ~retpc_var fn v) (inst_ir_vars out)
Proof
  strip_tac >>
  mp_tac (Q.INST [`V` |-> `{v | ~retpc_var fn v}`]
    ao_transform_inst_ir_vars_support) >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [SUBSET_DEF, MEM_operand_vars_eq_Var,
                            GSPECIFICATION] >>
      conj_tac >- fs[EVERY_MEM] >>
      rpt gen_tac >> strip_tac >> drule_all ao_chain_avoids_retpc >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  simp[SUBSET_DEF, EVERY_MEM]
QED

Theorem ao_retpc_return_source[local]:
  reachable_fn fn = fn /\ retpc_shape_ok fn /\ MEM i (fn_insts fn) ==>
  retpc_return fn i
Proof
  simp[retpc_shape_ok_def] >> metis_tac[]
QED

Theorem ao_retpc_writer_source[local]:
  retpc_shape_ok fn /\ inst_wf i /\ MEM i (fn_insts fn) /\ retpc_writer fn i ==>
  (i.inst_opcode = RETPC_PARAM \/ i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
  (?v. MEM v i.inst_outputs /\ retpc_var fn v)
Proof
  simp[EXISTS_MEM] >> rpt strip_tac >> gvs[]
  >- (gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      simp[retpc_var_def] >> irule (cj 1 copy_phi_var_rules) >> qexists_tac `i` >> simp[])
  >- (gvs[retpc_shape_ok_def] >> metis_tac[])
  >- (gvs[retpc_shape_ok_def] >> metis_tac[])
  >- metis_tac[ao_retpc_copy_writes]
  >- metis_tac[ao_retpc_copy_writes]
QED

Theorem ao_retpc_ir_vars_cases[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ MEM i (fn_insts fn) ==>
  retpc_writer fn i \/ MEM i.inst_opcode [RET; RETFMP; DRET] \/
  EVERY (\v. ~retpc_var fn v) (inst_ir_vars i)
Proof
  strip_tac >>
  Cases_on `retpc_writer fn i`
  >- (disj1_tac >> asm_rewrite_tac[]) >>
  disj2_tac >>
  Cases_on `MEM i.inst_opcode [RET; RETFMP; DRET]`
  >- (disj1_tac >> asm_rewrite_tac[]) >>
  disj2_tac >>
  simp[inst_ir_vars_def, EVERY_MEM, inst_uses_def, MEM_operand_vars_eq_Var] >>
  gen_tac >> strip_tac >> disch_tac
  >- (qpat_x_assum `~retpc_writer fn i` mp_tac >>
      simp[EXISTS_MEM] >> metis_tac[]) >>
  drule_all opaque_use_ok_retpc_use >>
  simp[retpc_use_ok_def] >>
  rpt strip_tac >>
  qpat_x_assum `~retpc_writer fn i` mp_tac >>
  fs[] >> metis_tac[]
QED

Theorem ao_offset_inst_change[local]:
  ao_handle_offset_inst i <> i ==>
  i.inst_opcode = ADD /\
  (ao_handle_offset_inst i).inst_opcode = OFFSET /\
  (ao_handle_offset_inst i).inst_outputs = i.inst_outputs /\
  (?l n. (ao_handle_offset_inst i).inst_operands = [Lit n; Label l])
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = ADD` >> gvs[ao_handle_offset_inst_def] >>
  rpt CASE_TAC >> gvs[]
QED

Theorem ao_offset_retpc_frame[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ MEM i (fn_insts fn) ==>
  (retpc_writer fn (ao_handle_offset_inst i) <=> retpc_writer fn i) /\
  (retpc_writer fn i ==> ao_handle_offset_inst i = i) /\
  (retpc_return fn i ==> retpc_return fn (ao_handle_offset_inst i)) /\
  retpc_use_from fn (ao_handle_offset_inst i) /\
  ((ao_handle_offset_inst i).inst_opcode = ISZERO ==> ao_handle_offset_inst i = i)
Proof
  strip_tac >>
  Cases_on `ao_handle_offset_inst i = i`
  >- (gvs[] >> metis_tac[opaque_use_ok_retpc_use]) >>
  drule ao_offset_inst_change >> strip_tac >>
  `~retpc_writer fn i` by
    (gvs[EXISTS_MEM, EVERY_MEM] >> rpt strip_tac >> gvs[] >>
     rename1 `MEM v i.inst_outputs` >>
     qpat_x_assum `retpc_shape_ok fn`
       (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
       (qspecl_then [`i`, `v`] mp_tac) >> simp[]) >>
  gvs[EXISTS_MEM, EVERY_MEM] >> metis_tac[]
QED

Theorem ao_resolve_retpc_return[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  retpc_return fn i ==>
  retpc_return fn (ao_resolve_iszero_inst targets i)
Proof
  simp_tac bool_ss [ao_resolve_iszero_inst_fields, ao_resolve_iszero_inst_def] >>
  rpt strip_tac >>
  qpat_x_assum `retpc_return fn i` mp_tac >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  rename1 `i.inst_operands = front ++ [Var v]` >>
  qexistsl_tac [`MAP (ao_resolve_iszero_op targets i.inst_opcode) front`, `v`] >>
  simp[MAP_APPEND] >> metis_tac[ao_resolve_retpc_operand]
QED

Theorem ao_transform_inst_retpc_frame[local]:
  set targets SUBSET set (ao_compute_iszero_targets insts) /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) insts /\
  (retpc_writer fn i ==> MEM i (fn_insts fn) /\ inst_wf i) /\
  (i.inst_opcode <> DRET ==> inst_wf i) /\
  retpc_return fn i /\ retpc_use_from fn i /\
  fr "xor" = fr "not" /\ ~retpc_var fn (SND (fr "not")) /\
  ~retpc_var fn (SND (fr "iz")) /\
  chunk = ao_transform_inst dfg ra lbl idx targets fr i ==>
  FILTER (retpc_writer fn) chunk = FILTER (retpc_writer fn) [i] /\
  EVERY (retpc_return fn) chunk /\ EVERY (retpc_use_from fn) chunk
Proof
  strip_tac >>
  Cases_on `retpc_writer fn i`
  >- (
    `MEM i (fn_insts fn) /\ inst_wf i` by metis_tac[] >>
    drule_all ao_retpc_writer_source >> strip_tac >>
    `ao_resolve_iszero_inst targets i = i` by metis_tac[ao_resolve_retpc_writers] >>
    `chunk = [i]` by
      (qsuff_tac `chunk = [ao_resolve_iszero_inst targets i]` >- simp[] >>
       qpat_x_assum `ao_resolve_iszero_inst _ i = i` (K ALL_TAC) >>
       asm_rewrite_tac[] >>
       irule ao_transform_inst_residual_singleton >> simp[]) >>
    qpat_x_assum `chunk = [i]` SUBST1_TAC >>
    asm_simp_tac bool_ss [FILTER, EVERY_DEF]) >>
  Cases_on `MEM i.inst_opcode [RET; RETFMP; DRET]`
  >- (
    `chunk = [ao_resolve_iszero_inst targets i]` by
      (qpat_x_assum `chunk = _` SUBST1_TAC >>
       irule ao_transform_inst_residual_singleton >> fs[]) >>
    asm_simp_tac bool_ss [FILTER, EVERY_DEF, ao_resolve_iszero_inst_fields] >>
    conj_tac >- (fs[ao_resolve_iszero_inst_fields, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
    conj_tac
    >- (mp_tac (Q.INST [`fn` |-> `fn`, `i` |-> `i`, `targets` |-> `targets`,
                        `insts` |-> `insts`] ao_resolve_retpc_return) >>
        asm_simp_tac bool_ss [ao_resolve_iszero_inst_fields]) >>
    rpt strip_tac >>
    `MEM (Var v) i.inst_operands` by metis_tac[ao_resolve_retpc_uses] >>
    metis_tac[ao_resolve_retpc_use_ok]) >>
  `EVERY (\v. ~retpc_var fn v) (inst_ir_vars i)` by
    (simp[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var] >>
     gen_tac >> strip_tac >> CCONTR_TAC >>
     qpat_x_assum `~retpc_writer fn i` mp_tac >>
     simp_tac bool_ss [NOT_CLAUSES, EXISTS_MEM] >- metis_tac[] >>
     qpat_assum `retpc_use_from fn i` (qspec_then `v` mp_tac) >>
     fs[retpc_use_ok_def] >> metis_tac[]) >>
  `EVERY (\out. EVERY (\v. ~retpc_var fn v) (inst_ir_vars out)) chunk` by
    (asm_simp_tac bool_ss [Once EVERY_MEM] >> rpt strip_tac >>
     irule ao_transform_inst_retpc_free >> metis_tac[]) >>
  `inst_wf i` by fs[] >>
  `EVERY (\out. ~MEM out.inst_opcode [RET; RETFMP; DRET; RETPC_PARAM]) chunk` by
    (asm_simp_tac bool_ss [EVERY_MEM] >> gen_tac >> strip_tac >> disch_tac >>
     `MEM out.inst_opcode [RET; RETFMP; DRET; RETPC_PARAM; PHI; INVOKE;
                             PARAM; FMP_PARAM; RETURN; STOP; OFFSET; CODECOPY]` by fs[] >>
     `out = ao_resolve_iszero_inst targets i` by
       (irule ao_transform_inst_protected_origin >> metis_tac[]) >>
     `out.inst_opcode = i.inst_opcode` by simp[ao_resolve_iszero_inst_fields] >>
     qpat_x_assum `MEM out.inst_opcode [RET; RETFMP; DRET; RETPC_PARAM]` mp_tac >>
     qpat_x_assum `~MEM i.inst_opcode [RET; RETFMP; DRET]` mp_tac >>
     qpat_x_assum `~retpc_writer fn i` mp_tac >>
     asm_simp_tac bool_ss [MEM] >> metis_tac[]) >>
  simp[FILTER_EQ_NIL, EVERY_MEM, EXISTS_MEM, inst_ir_vars_def, inst_uses_def,
       MEM_operand_vars_eq_Var] >>
  fs[EVERY_MEM, inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

Theorem ao_cmp_chunk_retpc_frame[local]:
  fn_inst_ids_distinct mid /\ MEM i (fn_insts mid) /\
  (i.inst_opcode = ASSERT ==> LENGTH i.inst_operands = 1) /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_scan (dfg_build_function mid) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (ns,t) /\ ir_supply_inst_ok s /\
  (!v. retpc_var fn v ==> MEM v s.irs_used_vars) /\
  (retpc_writer fn i ==> MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]) /\
  retpc_return fn i /\ retpc_use_from fn i /\
  chunk = ao_cmp_flip_apply_inst flips removes ns i ==>
  FILTER (retpc_writer fn) chunk = FILTER (retpc_writer fn) [i] /\
  EVERY (retpc_return fn) chunk /\ EVERY (retpc_use_from fn) chunk
Proof
  strip_tac >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (
    Cases_on `MEM i.inst_id removes`
    >- (`i.inst_opcode = ISZERO` by metis_tac[] >>
        `~retpc_writer fn i` by fs[] >>
        fs[ao_cmp_flip_apply_inst_def, retpc_use_ok_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
    Cases_on `ALOOKUP ns i.inst_id`
    >- (asm_simp_tac bool_ss [ao_cmp_flip_apply_inst_def, option_case_def, EVERY_DEF]) >>
    PairCases_on `x` >> rename1 `ALOOKUP ns i.inst_id = SOME (v,id,z)` >>
    drule_all ao_cmp_named_lookup >> strip_tac >>
    `i.inst_opcode = ASSERT` by
      (fs[ao_fn_inst_ids_distinct_alt] >> drule_all ao_cmp_insert_lookup_cert >> strip_tac >> simp[]) >>
    `i.inst_operands = [Var v]` by
      (mp_tac (Q.SPECL [`mid`,`flips`,`removes`,`inserts`,`s`,`ns`,`t`,
        `i`,`v`,`id`,`z`,`insts`] ao_cmp_named_shape) >>
       fs[ao_fn_inst_ids_distinct_alt]) >>
    `~retpc_var fn v /\ ~retpc_writer fn i` by fs[retpc_use_ok_def] >>
    `~retpc_var fn z` by (fs[] >> metis_tac[]) >>
    gvs[ao_cmp_flip_apply_inst_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
  PairCases_on `x` >> rename1 `ALOOKUP flips i.inst_id = SOME (opc,w,op)` >>
  `is_comparator i.inst_opcode /\ is_comparator opc` by metis_tac[] >>
  `MEM op i.inst_operands` by
    (drule ALOOKUP_MEM >> strip_tac >>
     drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
     `inst = i` by metis_tac[SUBSET_DEF, ao_fn_inst_id_injective] >>
     fs[]) >>
  `~MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
    (qpat_x_assum `is_comparator i.inst_opcode`
       (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >> simp[]) >>
  `~retpc_writer fn i` by metis_tac[] >>
  `!v. op = Var v ==> ~retpc_var fn v` by
    (rpt strip_tac >>
     qpat_x_assum `retpc_use_from fn i` (qspec_then `v` mp_tac) >>
     fs[is_comparator_def, retpc_use_ok_def]) >>
  gvs[ao_cmp_flip_apply_inst_def, is_comparator_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]
QED

Theorem ao_retpc_frame_concat[local]:
  !xs. (!i. MEM i xs ==>
         FILTER P (tr i) = FILTER P [i] /\ EVERY Q (tr i) /\ EVERY R (tr i)) ==>
    FILTER P (FLAT (MAP tr xs)) = FILTER P xs /\
    EVERY Q (FLAT (MAP tr xs)) /\ EVERY R (FLAT (MAP tr xs))
Proof
  Induct >> simp[FILTER_APPEND_DISTRIB, EVERY_APPEND] >>
  rpt gen_tac >> strip_tac >>
  `!i. MEM i xs ==> FILTER P (tr i) = FILTER P [i] /\
                        EVERY Q (tr i) /\ EVERY R (tr i)` by simp[] >>
  first_x_assum drule >> strip_tac >>
  first_assum (qspec_then `h` mp_tac) >> simp[] >>
  asm_simp_tac bool_ss [] >> IF_CASES_TAC >> simp[]
QED

Theorem ao_cmp_retpc_frame[local]:
  fn_inst_ids_distinct mid /\ ir_supply_inst_ok s /\
  EVERY (\i. i.inst_opcode = ASSERT ==> LENGTH i.inst_operands = 1) (fn_insts mid) /\
  (!v. retpc_var fn v ==> MEM v s.irs_used_vars) /\
  (!i. MEM i (fn_insts mid) /\ retpc_writer fn i ==>
       MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]) /\
  EVERY (retpc_return fn) (fn_insts mid) /\ EVERY (retpc_use_from fn) (fn_insts mid) /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (dst,t) ==>
  FILTER (retpc_writer fn) (fn_insts dst) = FILTER (retpc_writer fn) (fn_insts mid) /\
  EVERY (retpc_return fn) (fn_insts dst) /\ EVERY (retpc_use_from fn) (fn_insts dst)
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) insts` >>
  PairCases_on `r` >>
  fs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[ao_cmp_flip_apply_fn_insts] >>
  irule ao_retpc_frame_concat >>
  gen_tac >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `mid` |-> `mid`, `i` |-> `i`, `s` |-> `s`,
    `flips` |-> `q`, `removes` |-> `r0`, `inserts` |-> `r1`, `ns` |-> `q'`,
    `t` |-> `r`, `chunk` |-> `ao_cmp_flip_apply_inst q r0 q' i`]
    ao_cmp_chunk_retpc_frame) >>
  impl_tac >- (fs[EVERY_MEM] >> rpt conj_tac >> metis_tac[]) >>
  simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by
    metis_tac[ao_offset_function_insts] >>
  `EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) (fn_insts fn0)` by
    (asm_rewrite_tac[] >> simp[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
     rpt strip_tac >> rename1 `(ao_handle_offset_inst i).inst_opcode = ISZERO` >>
     Cases_on `ao_handle_offset_inst i = i` >- fs[] >>
     drule ao_offset_inst_change >> simp[] >> fs[]) >>
  `!v. retpc_var fn v ==> MEM v s.irs_used_vars` by metis_tac[retpc_var_supply_member] >>
  qspecl_then [`fn.fn_blocks`, `s`, `bbs`, `t`] mp_tac
    (Q.INST [`fn` |-> `fn`, `insts` |-> `fn_insts fn0`, `dfg` |-> `dfg`, `ra` |-> `ra`]
      ao_transform_blocks_supply_retpc) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >> conj_tac
      >- (simp[fn_insts_def, EVERY_MEM, MEM_fn_insts_blocks_iff] >>
          fs[fn_inst_wf_def] >> metis_tac[]) >>
      qpat_x_assum `ao_transform_blocks_supply _ _ _ _ _ = _` mp_tac >>
      simp[ao_compute_fn_iszero_targets_def]) >>
  simp[fn_insts_def]
QED
*)
Theorem ao_retpc_visit_input[local]:
  FILTER (retpc_writer fn) (fn_insts g) = FILTER (retpc_writer fn) (fn_insts fn) /\
  EVERY (retpc_return fn) (fn_insts g) /\ EVERY (retpc_use_from fn) (fn_insts g) /\
  EVERY inst_wf (fn_insts g) /\ MEM i (fn_insts g) /\
  (!v. retpc_var fn v ==> MEM v s.irs_used_vars) /\
  ao_alloc_fresh s = (fr,t) ==>
  (retpc_writer fn i ==> MEM i (fn_insts fn)) /\ inst_wf i /\
  retpc_return fn i /\ retpc_use_from fn i /\ fr "xor" = fr "not" /\
  ~retpc_var fn (SND (fr "not")) /\ ~retpc_var fn (SND (fr "iz"))
Proof
  strip_tac >> drule ao_alloc_fresh_props >> strip_tac >>
  `retpc_writer fn i ==> MEM i (fn_insts fn)` by
    (qpat_x_assum `FILTER _ _ = FILTER _ _` (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
     asm_simp_tac bool_ss [MEM_FILTER] >> metis_tac[]) >>
  fs[EVERY_MEM] >> rpt conj_tac >> metis_tac[]
QED

Theorem ao_main_retpc_frame[local]:
  fn_inst_wf fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\ reachable_fn fn = fn /\
  fn_inst_ids_distinct fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s)
    (ao_places fn0) = (mid,t) ==>
  FILTER (retpc_writer fn) (fn_insts mid) = FILTER (retpc_writer fn) (fn_insts fn) /\
  EVERY (retpc_return fn) (fn_insts mid) /\ EVERY (retpc_use_from fn) (fn_insts mid)
Proof
  strip_tac >>
  qabbrev_tac `frame = \g. FILTER (retpc_writer fn) (fn_insts g) = FILTER (retpc_writer fn) (fn_insts fn) /\
    EVERY (retpc_return fn) (fn_insts g) /\ EVERY (retpc_use_from fn) (fn_insts g)` >>
  `!put u out g' u'. fn_inst_ids_distinct put /\ set out SUBSET set (fn_insts put) /\
      frame put /\ EVERY inst_wf (fn_insts put) /\ ir_supply_inst_ok u /\
      (!v. retpc_var fn v ==> MEM v u.irs_used_vars) /\
      ao_cmp_flip_function_supply (dfg_build_function put) u out put = (g',u') ==>
      frame g' /\ EVERY inst_wf (fn_insts g') /\ ir_supply_inst_ok u' /\
      (!v. retpc_var fn v ==> MEM v u'.irs_used_vars)` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (`!i. MEM i (fn_insts put) /\ retpc_writer fn i ==>
              MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
           (gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
            `MEM i (FILTER (retpc_writer fn) (fn_insts put))` by simp[MEM_FILTER] >>
            fs[Abbr `frame`, fn_inst_wf_def] >>
            `MEM i (FILTER (retpc_writer fn) (fn_insts fn))` by metis_tac[] >> fs[MEM_FILTER] >>
            metis_tac[ao_retpc_writer_source, fn_insts_MEM, MEM]) >>
         `EVERY (\i. i.inst_opcode = ASSERT ==> LENGTH i.inst_operands = 1) (fn_insts put)` by
           (fs[EVERY_MEM] >> rpt strip_tac >>
            qpat_x_assum `!e. MEM e (fn_insts put) ==> inst_wf e` (qspec_then `i` mp_tac) >>
            simp[inst_wf_def]) >>
         fs[Abbr `frame`] >> drule_all (SIMP_RULE (srw_ss()) [] ao_cmp_retpc_frame) >> simp[])
     >> drule ao_cmp_flip_function_supply_cases >> strip_tac >> fs[]
     >> drule_all ao_cmp_named_supply_contract >> simp[SUBSET_DEF] >> strip_tac
     >> simp[ao_cmp_flip_apply_fn_insts, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF]
     >> simp[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM _ (ao_cmp_flip_apply_inst _ _ _ i)`
     >> `inst_wf i` by fs[EVERY_MEM]
     >> drule_all ao_cmp_flip_apply_inst_wf >> simp[EVERY_MEM]) >>
  drule ao_offset_function_insts >> strip_tac >>
  `EVERY (\i. i.inst_opcode = ISZERO ==> MEM i (fn_insts fn)) (fn_insts fn0)` by
    (simp[EVERY_MAP, combinTheory.o_DEF] >> simp[EVERY_MEM] >> rpt strip_tac >> drule_all ao_offset_retpc_frame >> simp[]) >>
  `fn_inst_ids_distinct fn0 /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (drule ao_offset_function_ids_outputs >> strip_tac >>
     qpat_x_assum `fn0 = _` kall_tac >> qpat_x_assum `fn_insts fn0 = _` kall_tac >>
     `EVERY (\id. id < s.irs_next_inst) (MAP (\i. i.inst_id) (fn_insts fn0))` by
       (asm_simp_tac bool_ss [] >> simp[EVERY_MAP, ao_initial_inst_id_bound]) >> fs[EVERY_MAP, ao_fn_inst_ids_distinct_alt]) >>
  qpat_x_assum `fn0 = _` kall_tac >>
  mp_tac (Q.INST [`targets` |-> `ao_compute_fn_iszero_targets fn0`, `Q` |->
    `\ps g u. frame g /\ EVERY inst_wf (fn_insts g) /\ ir_supply_inst_ok u /\
      (!v. retpc_var fn v ==> MEM v u.irs_used_vars)`]
    (Q.SPECL [`ao_places fn0`, `fn0`, `s`, `mid`, `t`] ao_fold_ids)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> conj_tac
     >- (rpt gen_tac >> strip_tac >> rename1 `ao_visit _ _ (g,u0) p = (g',u2)` >> PairCases_on `p` >>
         Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >- fs[ao_visit_def] >>
         rename1 `FIND _ _ = SOME i` >> drule FIND_MEM >> drule FIND_P >> strip_tac >> strip_tac >>
         Cases_on `ao_alloc_fresh u0` >> rename1 `ao_alloc_fresh u0 = (fr,u)` >>
         qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)` >>
         qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)` >>
         qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr i` >>
         qabbrev_tac `put = ao_put p2 out g` >>
         `fn_insts put = FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) (fn_insts g))` by
           simp[Abbr `put`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
             MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
         `fn_inst_ids_distinct put /\ set out SUBSET set (fn_insts put)` by
           (simp[Abbr `put`, SUBSET_DEF, MEM_FLAT, MEM_MAP] >> conj_tac
            >- (irule ao_put_ids_distinct >> drule ao_alloc_fresh_props >> strip_tac >>
                simp[Abbr `out`] >> metis_tac[ao_transform_inst_layout])
            >> rpt strip_tac >> qexists_tac `out` >> simp[] >> qexists_tac `i` >> fs[]) >>
         `ao_cmp_flip_function_supply (dfg_build_function put) u out put = (g',u2)` by
           (fs[ao_visit_def, GSYM markerTheory.Abbrev_def] >> metis_tac[ao_visit_flip_dfg]) >>
         `set live SUBSET set (ao_compute_iszero_targets (fn_insts fn0))` by
           simp[Abbr `live`, ao_compute_fn_iszero_targets_def, ao_live_targets_subset] >>
         qpat_assum `Abbrev (frame = _)` (fn th =>
           qpat_x_assum `frame g` (strip_assume_tac o
             SIMP_RULE bool_ss [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
         drule_all ao_retpc_visit_input >> strip_tac >>
         drule_all ao_alloc_fresh_contract >> strip_tac >>
         `FILTER (retpc_writer fn) out = FILTER (retpc_writer fn) [i] /\
           EVERY (retpc_return fn) out /\ EVERY (retpc_use_from fn) out` by
           (mp_tac (Q.INST [`fn` |-> `fn`, `i` |-> `i`, `dfg` |-> `d`,
              `fr` |-> `fr`, `idx` |-> `p1`, `insts` |-> `fn_insts fn0`,
              `lbl` |-> `p0`, `ra` |-> `ra`, `targets` |-> `live`, `chunk` |-> `out`]
              ao_transform_inst_retpc_frame) >>
            impl_tac >- (asm_simp_tac bool_ss [Abbr `out`] >>
                         rpt conj_tac >> first_assum ACCEPT_TAC) >>
            simp[]) >>
         `EVERY inst_wf out` by
           (simp[Abbr `out`] >> irule ao_transform_inst_wf >> asm_simp_tac bool_ss [] >>
            qexists_tac `fn_insts fn0` >> simp[]) >>
         `frame put /\ EVERY inst_wf (fn_insts put)` by
           (mp_tac (Q.INST [`P` |-> `retpc_writer fn`, `Q` |-> `retpc_return fn`,
              `R` |-> `\j. retpc_use_from fn j /\ inst_wf j`,
              `tr` |-> `\j. if j.inst_id = p2 then out else [j]`]
              (ISPEC ``fn_insts g`` ao_retpc_frame_concat)) >>
            impl_tac
            >- (qx_gen_tac `j` >> strip_tac >> BETA_TAC >> IF_CASES_TAC
                >- (`j = i` by metis_tac[ao_fn_inst_id_injective] >>
                    asm_simp_tac bool_ss [EVERY_CONJ]) >>
                map_every (fn pat => qpat_assum pat
                   (mp_tac o Q.SPEC `j` o REWRITE_RULE [EVERY_MEM]))
                  [`EVERY (\i. retpc_return fn i) (fn_insts g)`,
                   `EVERY (\i. retpc_use_from fn i) (fn_insts g)`,
                   `EVERY inst_wf (fn_insts g)`] >>
                asm_simp_tac bool_ss [EVERY_DEF]) >>
            asm_simp_tac bool_ss [Abbr `frame`, EVERY_CONJ]) >>
         first_x_assum irule >> qexistsl_tac [`out`, `put`, `u`] >>
         asm_simp_tac bool_ss [MEM]) >>
     `FILTER (retpc_writer fn o ao_handle_offset_inst) (fn_insts fn) =
        FILTER (retpc_writer fn) (fn_insts fn)` by
       (simp[FILTER_EQ, combinTheory.o_DEF] >> metis_tac[ao_offset_retpc_frame]) >>
     `FILTER (retpc_writer fn) (fn_insts fn0) = FILTER (retpc_writer fn) (fn_insts fn)` by
       (asm_simp_tac bool_ss [FILTER_MAP] >>
        GEN_REWRITE_TAC RAND_CONV empty_rewrites [GSYM MAP_ID] >>
        irule MAP_CONG >> simp[MEM_FILTER] >> metis_tac[ao_offset_retpc_frame]) >>
     `EVERY (retpc_return fn) (fn_insts fn)` by
       (simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
        qpat_assum `retpc_shape_ok fn`
          (mp_tac o Q.SPEC `i` o cj 1 o REWRITE_RULE [retpc_shape_ok_def]) >>
        asm_simp_tac bool_ss []) >>
     asm_simp_tac bool_ss [Abbr `frame`, EVERY_MAP, combinTheory.o_DEF] >>
     simp_tac bool_ss [EVERY_MEM] >>
     rpt conj_tac
     >- (qx_gen_tac `i` >> disch_tac >> drule_all ao_offset_retpc_frame >>
         qpat_assum `EVERY (\i. retpc_return fn i) (fn_insts fn)`
           (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >>
         asm_simp_tac bool_ss [])
     >- (rpt gen_tac >> disch_tac >> drule_all ao_offset_retpc_frame >> simp[])
     >- (rpt gen_tac >> disch_tac >> irule ao_handle_offset_inst_wf >>
         qpat_x_assum `MEM _ (fn_insts fn)` (strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
         qpat_assum `fn_inst_wf fn` (drule_all o REWRITE_RULE [fn_inst_wf_def]) >> simp[]) >>
     rpt strip_tac >> drule_all retpc_var_supply_member >> simp[]) >>
  simp[Abbr `frame`]
QED

Theorem ao_post_cmp_chunk_retpc_frame[local]:
  (retpc_writer fn i ==> MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]) /\
  retpc_return fn i /\ retpc_use_from fn i /\
  out = ao_post_flip_cmp_inst i ==>
  FILTER (retpc_writer fn) [out] = FILTER (retpc_writer fn) [i] /\
  retpc_return fn out /\ retpc_use_from fn out
Proof
  strip_tac >>
  Cases_on `out = i` >- asm_rewrite_tac[] >>
  `is_comparator i.inst_opcode /\
   ?a b. i.inst_operands = [a;b] /\ out = i with
     <|inst_opcode := flip_comparison_opcode i.inst_opcode; inst_operands := [b;a]|>` by
    (qpat_x_assum `out = ao_post_flip_cmp_inst i` mp_tac >>
     simp[ao_post_flip_cmp_inst_def] >> rpt CASE_TAC >> gvs[]) >>
  `~MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
    (qpat_x_assum `is_comparator i.inst_opcode`
      (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >> simp[]) >>
  `~retpc_writer fn i` by metis_tac[] >>
  `is_comparator (flip_comparison_opcode i.inst_opcode)` by
    fs[ao_flip_comparison_comparator] >>
  qpat_x_assum `out = ao_post_flip_cmp_inst i` (K ALL_TAC) >>
  gvs[is_comparator_def, retpc_use_ok_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]
QED

Theorem ao_post_cmp_retpc_frame[local]:
  (!i. MEM i (fn_insts mid) /\ retpc_writer fn i ==>
       MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]) /\
  EVERY (retpc_return fn) (fn_insts mid) /\ EVERY (retpc_use_from fn) (fn_insts mid) ==>
  FILTER (retpc_writer fn) (fn_insts (ao_post_flip_cmp_function mid)) =
    FILTER (retpc_writer fn) (fn_insts mid) /\
  EVERY (retpc_return fn) (fn_insts (ao_post_flip_cmp_function mid)) /\
  EVERY (retpc_use_from fn) (fn_insts (ao_post_flip_cmp_function mid))
Proof
  strip_tac >>
  `MAP ao_post_flip_cmp_inst (fn_insts mid) =
   FLAT (MAP (\i. [ao_post_flip_cmp_inst i]) (fn_insts mid))` by
    (qspec_tac (`fn_insts mid`, `xs`) >> Induct >> simp[]) >>
  asm_simp_tac bool_ss [algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts] >>
  irule ao_retpc_frame_concat >> gen_tac >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `i`, `fn` |-> `fn`, `out` |-> `ao_post_flip_cmp_inst i`]
    ao_post_cmp_chunk_retpc_frame) >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem ao_retpc_filtered_writer[local]:
  retpc_shape_ok fn /\ fn_inst_wf fn /\
  FILTER (retpc_writer fn) (fn_insts mid) = FILTER (retpc_writer fn) (fn_insts fn) ==>
  !i. MEM i (fn_insts mid) /\ retpc_writer fn i ==> MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]
Proof
  strip_tac >> gen_tac >>
  disch_then (fn th => assume_tac (cj 1 th) >> assume_tac (cj 2 th)) >>
  `MEM i (fn_insts fn)` by
    (qpat_x_assum `FILTER _ _ = FILTER _ _`
       (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
     asm_simp_tac bool_ss [MEM_FILTER]) >>
  `inst_wf i` by metis_tac[fn_insts_MEM, fn_inst_wf_def] >>
  drule_all ao_retpc_writer_source >> simp[]
QED

Theorem ao_transform_function_supply_retpc:
  wf_function fn /\ fn_inst_wf fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  reachable_fn fn = fn /\ reachable_fn dst = dst /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (dst,t) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>

  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `dst = ao_post_flip_cmp_function mid` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  `FILTER (retpc_writer fn) (fn_insts mid) = FILTER (retpc_writer fn) (fn_insts fn) /\
   EVERY (retpc_return fn) (fn_insts mid) /\ EVERY (retpc_use_from fn) (fn_insts mid)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn0` |-> `fn0`, `s` |-> `s`,
       `t` |-> `s1`, `mid` |-> `mid`, `ra` |-> `range_analyze fn`]
       ao_main_retpc_frame) >> simp[Abbr `fn0`]) >>
  `!i. MEM i (fn_insts mid) /\ retpc_writer fn i ==>
     MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
    metis_tac[ao_retpc_filtered_writer] >>
  drule_all ao_post_cmp_retpc_frame >> strip_tac >>
  match_mp_tac (Q.INST [`fn` |-> `fn`] retpc_frame_transport) >>
  asm_simp_tac bool_ss []
QED
