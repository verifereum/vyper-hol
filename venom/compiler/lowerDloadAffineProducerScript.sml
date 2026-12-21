Theory lowerDloadAffineProducer
Ancestors
  lowerDloadPureEffects
  lowerDloadProvenanceSupport lowerDloadOrdinaryExecution lowerDloadOwnership
  lowerDloadReachableDiscipline ptrDiscipline pointerConfinedDefs
  contextCodegenRel memLocDefs venomInst list pred_set
  lowerDloadVariableTransport lowerDloadMaskBounds lowerDloadPairedBoundary
  lowerDloadParamProducer lowerDloadOpaqueExecution
  venomExecSemantics venomState finite_map codegenRel o1PassContract

Theorem ld_annotated_affine_prov:
  (!f. MEM f ctx.ctx_functions ==> fn_ptr_ok P f) /\
  ld_annotated_reachable vs0 ctx astk k L AP AG tn fn i s /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_operands = [a;b] ==>
  ld_op_prov AG b = NONE \/
    (i.inst_opcode = ADD /\ ld_op_prov AG a = NONE)
Proof
  strip_tac >>
  `MEM fn ctx.ctx_functions` by metis_tac[ld_annotated_fn_member] >>
  `fn_ptr_ok P fn` by metis_tac[] >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (drule ld_annotated_active_inst >>
     simp[active_inst_def] >> metis_tac[EL_MEM]) >>
  `(~(?u v. a = Var u /\ b = Var v /\
       u IN fn_pv P fn /\ v IN fn_pv P fn)) /\
    (i.inst_opcode = SUB ==> !v. b = Var v ==> v NOTIN fn_pv P fn)` by
    (fs[fn_ptr_ok_def, affine_pointer_ops_def, fn_pv_def] >> metis_tac[]) >>
  (Cases_on `!v. b = Var v ==> v NOTIN fn_pv P fn`
  >- (disj1_tac >> irule ld_annotated_scalar_prov >>
      goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  disj2_tac >>
  `i.inst_opcode = ADD` by metis_tac[] >> simp[] >>
  irule ld_annotated_scalar_prov >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[])
QED

Theorem ld_annotated_affine_backward:
  (!f. MEM f ctx.ctx_functions ==> fn_ptr_ok P f) /\
  ptr_discipline F lo ctx vs0 /\
  ld_annotated_reachable vs0 ctx astk k L AP AG tn fn i s /\
  (?stk PG G. frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 ctx stk PG G tn fn i s /\ ~decode_stop G tn fn s /\
    (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
    (!v. FLOOKUP (ld_erase AG) v = NONE ==>
      FLOOKUP G v = NONE \/
      ?b z. FLOOKUP G v = SOME (b,z) /\ dyn_floor ctx vs0 <= b /\
            b + z < dimword (:256))) /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_operands = [a;b] /\ i.inst_outputs = [out] /\
  ld_owned_vars V E AG BH tn un s t /\
  (!v. a = Var v \/ b = Var v ==> v IN V) /\
  step_inst fuelT CT i t = OK t' ==>
  ?s'. step_inst fuelS ctx i s = OK s' /\
    ld_owned_vars V E (ld_step_prov AP AG L i) (ld_step_prov BP BH H i)
      (step_taint i s s' tn) (step_taint i t t' un) s' t'
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `taint_ok fn tn i s` by (drule_all ld_annotated_taint_ok >> simp[]) >>
  `op_taint tn a = {} /\ op_taint tn b = {}` by
    (qpat_assum `i.inst_opcode = ADD \/ i.inst_opcode = SUB` strip_assume_tac >>
     drule ld_taint_operand_clean >> simp[MEM]) >>
  `ld_op_prov AG b = NONE \/
    (i.inst_opcode = ADD /\ ld_op_prov AG a = NONE)` by
    metis_tac[ld_annotated_affine_prov] >>
  irule ld_owned_offset_cases_backward >> simp[] >> metis_tac[]
QED

Theorem ld_owned_first_selection:
  (!v. ld_owned_selection E (FLOOKUP AG v) (FLOOKUP BH v)) ==>
  !ops. ld_owned_selection E (ld_first_prov AG ops) (ld_first_prov BH ops)
Proof
  strip_tac >> Induct
  >- simp[ld_first_prov_def, ld_owned_selection_def] >>
  gen_tac >> pure_rewrite_tac[ld_first_prov_def] >>
  `ld_owned_selection E (ld_op_prov AG h) (ld_op_prov BH h)` by
    metis_tac[ld_owned_op_selection] >>
  Cases_on `ld_op_prov AG h` >> Cases_on `ld_op_prov BH h` >>
  gvs[ld_owned_selection_def]
QED

Theorem ld_affine_update:
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_outputs = [out] /\ step_inst fuel C i s = OK s' ==>
  ?w. s' = update_var out w s
Proof
  strip_tac >> irule ld_pure_update >>
  simp[MEM] >> metis_tac[]
QED

Theorem ld_affine_restore:
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_outputs = [out] /\ step_inst fuel C i s = OK s' ==>
  (s' with vs_vars := s.vs_vars) = s
Proof
  strip_tac >> `?w. s' = update_var out w s` by metis_tac[ld_affine_update] >>
  simp[ld_update_var_restore]
QED

Theorem ld_affine_defined:
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_outputs = [out] /\ step_inst fuel C i s = OK s' ==>
  !v. lookup_var v s' = NONE <=> v <> out /\ lookup_var v s = NONE
Proof
  strip_tac >> `?w. s' = update_var out w s` by metis_tac[ld_affine_update] >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem ld_affine_selection:
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  (!v. ld_owned_selection E (FLOOKUP AG v) (FLOOKUP BH v)) ==>
  !v. ld_owned_selection E (FLOOKUP (ld_step_prov AP AG L i) v)
    (FLOOKUP (ld_step_prov BP BH H i) v)
Proof
  strip_tac >> simp[ld_step_prov_def, ld_out_prov_def] >>
  irule ld_owned_set_selection >> simp[ld_owned_first_selection]
QED

Theorem ld_affine_taint_nonvar:
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  i.inst_operands = [a;b] /\
  i.inst_outputs = [out] /\ step_inst fuel C i s = OK s' ==>
  (step_taint i s s' tn).t_mem = tn.t_mem /\
  (step_taint i s s' tn).t_stor = tn.t_stor /\
  (step_taint i s s' tn).t_trans = tn.t_trans /\
  (step_taint i s s' tn).t_imm = tn.t_imm
Proof
  strip_tac >> irule ld_pure_taint_nonvar >>
  simp[MEM] >> metis_tac[]
QED
