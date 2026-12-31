Theory o2ConcretizePlacingPilotScratch
Ancestors
  concretizePtrRow ptrStaticDiscipline o2UnitShapeDefs
  concretizeAnalysisBaseModel concretizeAnalysisOriginFlow
  concretizePtrProductionCoverage concretizePtrCurrentRangeTransport
  concretizePtrCreateFamily concretizePtrObservationInterface
  concretizePtrHistoricalWriteExclusion concretizePtrWriteClassification stackPlanTypes
  venomExecProofs venomExecSemantics lowerDloadPtrOrdinary
  venomWfProps venomWf venomInst ptrDiscipline pointerConfinedDefs
  memLocDefs unitShapeDefs venomState list pred_set finite_map words

Theorem origin_flow_inherited_descriptor_weak:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/ inst.inst_opcode = ASSIGN) /\
  inst_output inst = SOME v /\ MEM (Var u) inst.inst_operands /\
  u IN fn_pv P fn /\ step_inst fuel ctx inst s = OK s' ==>
  ?seed sources. bp_descriptor inst = SOME (v,seed,sources) /\ u IN sources
Proof
  rpt strip_tac
  >- (`?op1 op2. inst.inst_operands = [op1;op2]` by
        (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
         simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
         strip_tac >> drule exec_pure2_output >> strip_tac >> metis_tac[]) >>
      Cases_on `op1` >> Cases_on `op2` >> gvs[bp_descriptor_def])
  >- (`?op1 op2. inst.inst_operands = [op1;op2]` by
        (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
         simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
         strip_tac >> drule exec_pure2_output >> strip_tac >> metis_tac[]) >>
      `!w. op2 = Var w ==> w NOTIN fn_pv P fn` by
        (gvs[fn_concretize_ptr_ok_def, fn_static_o2_ptr_ok_def,
             affine_pointer_ops_def, fn_pv_def,
             fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
             MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
      Cases_on `op1` >> Cases_on `op2` >>
      gvs[bp_descriptor_def] >> metis_tac[]) >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[assign_step_success] >> strip_tac >> gvs[bp_descriptor_def]
QED

Theorem ptr_flow_step_descriptor_weak:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  is_pointer_preserving_op inst.inst_opcode /\
  MEM (Var u) inst.inst_operands /\ u IN fn_pv P fn /\
  MEM out inst.inst_outputs ==>
  ?seed sources. bp_descriptor inst = SOME (out,seed,sources) /\ u IN sources
Proof
  strip_tac >>
  `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/
   inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI` by
    (Cases_on `inst.inst_opcode` >> fs[is_pointer_preserving_op_def]) >>
  `inst_output inst = SOME out` by
    (gvs[inst_wf_def, inst_output_def, AllCaseEqs()] >>
     Cases_on `inst.inst_outputs` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  gvs[inst_wf_def]
  >- (Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[] >>
      Cases_on `h` >> gvs[bp_descriptor_def])
  >- (Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[] >>
      Cases_on `h` >> gvs[bp_descriptor_def] >>
      gvs[fn_concretize_ptr_ok_def, fn_static_o2_ptr_ok_def,
          affine_pointer_ops_def, fn_pv_def,
          fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >> metis_tac[])
  >- (Cases_on `inst.inst_operands` >> gvs[bp_descriptor_def])
  >> simp[bp_descriptor_def] >>
  disj2_tac >>
  `!ops. phi_well_formed ops /\ MEM (Var u) ops ==>
     MEM u (MAP SND (phi_pairs ops))` suffices_by metis_tac[] >>
  ho_match_mp_tac phi_pairs_ind >>
  simp[phi_well_formed_def, phi_pairs_def] >> rpt strip_tac >> gvs[]
QED

Theorem ptr_read_max_size_not_pointer_weak:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  mem_read_ops inst = SOME ops /\ ops.iao_max_size = SOME sizeop ==>
  !v. sizeop = Var v ==> v NOTIN fn_pv P fn
Proof
  strip_tac >>
  `ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (irule (cj 7 fn_concretize_ptr_ok_non_setfmp) >> simp[] >> CCONTR_TAC >> fs[mem_read_ops_def]) >>
  qpat_x_assum `fn_concretize_ptr_ok P fn` kall_tac >>
  Cases_on `inst.inst_opcode` >>
  gvs[mem_read_ops_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
      mem_write_ops_def, mem_read_ops_def] >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >>
  strip_tac >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[]
  >> rpt (BasicProvers.FULL_CASE_TAC >> gvs[])
  >- metis_tac[MEM_REVERSE, MEM] >>
  `inst.inst_operands = REVERSE (Var v::Var v::v10::v11)` by
    metis_tac[REVERSE_REVERSE] >>
  gvs[FILTER_REVERSE, FILTER_APPEND_DISTRIB] >>
  qpat_x_assum `_ ++ _ = [_]` mp_tac >>
  disch_then (mp_tac o AP_TERM ``LENGTH:operand list -> num``) >>
  simp[]
QED

Theorem ptr_create_family_delegate_scalar_provenance_weak:
  ptr_use_static_o2_ok P pv inst /\
  (!v tag. FLOOKUP TG v = SOME tag ==> v IN pv) /\
  inst.inst_opcode = DELEGATECALL /\
  inst.inst_operands = [gas;addr;off;sz;ret;rsz] ==>
  op_prov TG gas = NONE /\ op_prov TG addr = NONE /\
  op_prov TG sz = NONE /\ op_prov TG rsz = NONE
Proof
  strip_tac >>
  `!v. MEM (Var v) [gas;addr;sz;rsz] ==> v NOTIN pv` by
    (rpt strip_tac >>
     fs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def] >>
     qpat_x_assum `!v. _ ==> _ \/ _` (qspec_then `v` mp_tac) >>
     gvs[] >> rpt strip_tac >> gvs[] >> fs[AllCaseEqs()] >> gvs[] >>
     rpt (BasicProvers.FULL_CASE_TAC >> gvs[])) >>
  rpt conj_tac >>
  map_every Cases_on [`gas`,`addr`,`sz`,`rsz`] >>
  gvs[op_prov_def] >> metis_tac[optionTheory.option_CASES]
QED

Theorem ptr_terminal_length_prov_weak:
  ptr_use_static_o2_ok P pv inst /\ FDOM G SUBSET pv /\
  (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
  inst.inst_operands = [addr;lenop] ==>
  op_prov G lenop = NONE
Proof
  strip_tac >> Cases_on `lenop` >> simp[op_prov_def] >>
  rename1 `FLOOKUP G v = NONE` >>
  Cases_on `FLOOKUP G v` >> simp[] >>
  `v IN FDOM G` by fs[FLOOKUP_DEF] >>
  `v IN pv` by fs[pred_setTheory.SUBSET_DEF] >>
  qpat_x_assum `ptr_use_static_o2_ok _ _ _` mp_tac >>
  simp[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
       mem_read_ops_def, mem_write_ops_def] >>
  qexists_tac `v` >> Cases_on `addr = Var v` >> gvs[]
QED

Theorem ptr_ordinary_write_descriptor_weak:
  inst.inst_opcode <> DRET /\ o2_label_positions_ok inst /\
  (!op. IS_SOME (eval_operand op src) = IS_SOME (eval_operand op tgt)) /\
  q IN range_bytes (step_writes inst tgt postt) ==>
  ?ops sizeop x z.
    mem_write_ops inst = SOME ops /\ ops.iao_max_size = SOME sizeop /\
    eval_operand ops.iao_ofst src = SOME x /\ eval_operand sizeop src = SOME z /\
    MEM (w2n x,w2n z) (source_memory_write_ranges inst src) /\
    ((?u. ops.iao_ofst = Var u) \/ (?y. ops.iao_ofst = Lit y)) /\
    ((?u. sizeop = Var u) \/ (?y. sizeop = Lit y)) /\
    MEM ops.iao_ofst inst.inst_operands /\
    (MEM sizeop inst.inst_operands \/ (?n. sizeop = Lit n))
Proof
  strip_tac >>
  `!op. IS_SOME (eval_operand op tgt) ==> ?x. eval_operand op src = SOME x` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!op. IS_SOME _ = _` (qspec_then `op` mp_tac) >>
     Cases_on `eval_operand op src` >> simp[]) >>
  `!op y. eval_operand op tgt = SOME y ==> ?x. eval_operand op src = SOME x` by
    (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `q IN range_bytes _` mp_tac >>
  pure_rewrite_tac[ptr_step_write_range] >> strip_tac >>
  drule (iffLR ptr_source_write_classification) >>
  simp[ptr_classified_write_range_def] >> strip_tac >>
  qpat_assum `!op y. eval_operand op tgt = SOME y ==> _` imp_res_tac >>
  gvs[mem_write_ops_def] >>
  qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
  simp[o2_label_positions_ok_def] >> strip_tac >>
  gvs[label_positions_ok_def, eval_operand_def,
      dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  simp[ptr_source_write_classification, ptr_classified_write_range_def] >>
  rpt conj_tac >> qmatch_goalsub_rename_tac `dest = Var _` >>
  Cases_on `dest` >> gvs[is_label_operand_def] >>
  BasicProvers.FULL_CASE_TAC >> gvs[is_label_operand_def]
QED
