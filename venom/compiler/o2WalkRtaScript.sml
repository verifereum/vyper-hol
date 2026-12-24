Theory o2WalkRta
Ancestors
  o2WalkCertIntro o2WalkCert o2WalkRtaOrigin o2WalkRtaCfg o2WalkRtaRetpc o2WalkSsaOutputs o2FnRowCheck
  o1PassContract o2PassContract o2UnitShapeDefs unitShapeDefs rtaDefs rtaSupplyProofs
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPassDispatcher
  venomWf venomWfProps venomInst venomExecProps venomWeakSsaDefs venomState unitLabelMapIdentity
  irSupply stackPlanTypes fmpStepBridge icfOutputsSingle list rich_list pred_set

Theorem rta_walk_inst_origin[local]:
  MEM oi (fn_insts (FST (rta_transform_function_supply s fn))) ==>
  MEM oi (fn_insts fn) \/
  ?i tail drop_label s0 t.
    MEM i (fn_insts fn) /\ MEM oi tail /\
    rta_transform_inst_supply drop_label s0 i = (tail,t) /\ tail <> [i]
Proof
  simp[fn_insts_MEM] >> strip_tac >>
  drule (BETA_RULE rta_walk_function_block_origin) >> strip_tac
  >- (disj1_tac >> qexists `source` >> fs[]) >>
  fs[MEM_APPEND]
  >- (disj1_tac >> qexists `source` >> simp[]) >>
  disj2_tac >> qexistsl [`i`, `tail`, `rev.bb_label`, `s'`, `t`] >> simp[] >>
  qexists `source` >> simp[]
QED

Theorem rta_walk_insts[local]:
  o1_fn_shape_at ShapeO2 ctx fn /\
  dst = FST (rta_transform_function_supply s fn) /\
  (!i. MEM i (fn_insts dst) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids) ==>
  EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts dst) /\
  (!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v)
Proof
  strip_tac >>
  mp_tac (Q.INST [`sh` |-> `ShapeO2`, `s` |-> `s`] walk_cert_insts_self) >>
  impl_tac >- simp[] >>
  PURE_REWRITE_TAC [EVERY_MEM] >> disch_tac >>
  `!oi. MEM oi (fn_insts dst) ==>
    walk_cert_inst ShapeO2 ctx fn s oi /\
    !v. MEM v oi.inst_outputs \/ MEM v (inst_uses oi) ==>
      MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v` suffices_by
    (simp[fn_ir_vars_member, fn_insts_MEM] >> metis_tac[]) >>
  qx_gen_tac `oi` >> disch_tac >>
  `MEM oi (fn_insts fn) \/
    ?i tail drop_label s0 t. MEM i (fn_insts fn) /\ MEM oi tail /\
      rta_transform_inst_supply drop_label s0 i = (tail,t) /\ tail <> [i]` by
    metis_tac[rta_walk_inst_origin]
  >- (simp[] >> metis_tac[fn_ir_vars_member, fn_insts_MEM]) >>
  qpat_x_assum `dst = FST _` (K ALL_TAC) >>
  drule_all_then strip_assume_tac rta_walk_rewrite >>
  (`inst_shape_ok_at ShapeO2 i /\ inst_label_refs_ok_at ShapeO2 (fn_labels fn) i` by
    (qpat_assum `MEM i (fn_insts fn)` (fn hm =>
       qpat_assum `!j. MEM j (fn_insts fn) ==> walk_cert_inst _ _ _ _ j` (fn hc =>
         map_every assume_tac
           (CONJUNCTS (PURE_REWRITE_RULE [walk_cert_inst_def] (MP (Q.SPEC `i` hc) hm))))) >>
     simp[])) >>
  (`get_label cond = NONE` by metis_tac[rta_walk_jnz_cond]) >>
  (`!v. cond = Var v ==> MEM v (fn_ir_vars fn)` by
    (qx_gen_tac `v` >> disch_tac >> simp[fn_ir_vars_member] >>
     qpat_assum `MEM i (fn_insts fn)` (strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
     qexistsl [`bb`, `i`] >> simp[inst_uses_def, MEM_operand_vars_eq_Var])) >>
  (qpat_assum `!i. MEM i (fn_insts dst) ==> _` (qspec_then `oi` mp_tac) >> simp[] >> strip_tac) >>
  Cases_on `cond` >>
  gvs[MEM, mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def, get_label_def] >>
  simp[walk_cert_inst_def, inst_label_refs_ok_at_def, is_param_opcode_def, Excl "isPREFIX"] >>
  simp[Once inst_wf_def, Once inst_shape_ok_at_def, Excl "isPREFIX"] >>
  simp[Once o2_label_positions_ok_def, is_read0_opcode_def, Excl "isPREFIX"] >>
  simp[Once label_positions_ok_def, is_label_operand_def, Excl "isPREFIX"] >>
  fs[inst_label_refs_ok_at_def, fn_data_label_operand_def, Excl "isPREFIX"] >>
  simp[NoAsms, inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
  asm_rewrite_tac[] >>
  rpt strip_tac >> gvs[Excl "isPREFIX"] >>
  drule fresh_ir_var_contract >> strip_tac >> simp[IS_PREFIX_APPEND, Excl "isPREFIX"]
QED

Theorem rta_walk_first_block[local]:
  wf_function fn /\ wf_function dst /\ first_block_no_phi fn /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  fn_labels dst = fn_labels fn /\ dst = FST (rta_transform_function_supply s fn) ==>
  first_block_no_phi dst
Proof
  strip_tac >>
  `fn.fn_blocks <> [] /\ dst.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `MEM (HD dst.fn_blocks) dst.fn_blocks /\ MEM (HD fn.fn_blocks) fn.fn_blocks /\
    (HD dst.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (Cases_on `dst.fn_blocks` >> Cases_on `fn.fn_blocks` >> fs[fn_labels_def]) >>
  mp_tac (Q.INST [`b` |-> `HD dst.fn_blocks`] rta_walk_block_frame) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `lookup_block (HD fn.fn_blocks).bb_label fn.fn_blocks = SOME source /\
    lookup_block (HD fn.fn_blocks).bb_label fn.fn_blocks = SOME (HD fn.fn_blocks)` by
    (conj_tac >> irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `source = HD fn.fn_blocks` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `dst = FST _` (K ALL_TAC) >>
  fs[first_block_no_phi_def, EVERY_MEM] >> rpt strip_tac >>
  qpat_assum `!i. _ ==> (MEM i (HD dst.fn_blocks).bb_instructions <=> _)`
    (qspec_then `inst` mp_tac) >> simp[] >> disch_tac >>
  metis_tac[]
QED

Theorem rta_walk_cert[local]:
  ssa_form fn /\ o1_fn_shape_at ShapeO2 ctx fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  rta_transform_function_supply s fn = (out.fpo_function,out.fpo_supply) /\
  out.fpo_label_map = [] ==>
  walk_cert ShapeO2 "formal_var_" ctx s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  qabbrev_tac `dst = out.fpo_function` >>
  qabbrev_tac `t = out.fpo_supply` >>
  `wf_function fn /\ first_block_no_phi fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn /\
   EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `dst = FST (rta_transform_function_supply s fn)` by simp[] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `wf_function dst /\ ssa_form dst` by
    metis_tac[rta_transform_function_supply_wf_function, rta_transform_function_supply_ssa_form] >>
  drule_all_then strip_assume_tac rta_walk_graph >>
  `first_block_no_phi dst` by metis_tac[rta_walk_first_block] >>
  `retpc_shape_ok dst /\ opaque_use_ok dst` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s`] rta_walk_retpc) >>
     rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `ir_supply_inst_ok t /\
   rta_fresh_ext s.irs_used_inst_ids t.irs_used_inst_ids (fn_ir_inst_ids fn) (fn_ir_inst_ids dst)` by
    (Cases_on `rta_transform_blocks_supply fn s fn.fn_blocks` >>
     fs[rta_transform_function_supply_def, fn_labels_def, fn_ir_inst_ids_def, block_ir_inst_ids_def] >>
     drule_all_then strip_assume_tac rta_transform_blocks_supply_fresh >>
     qpat_x_assum `r = t` (SUBST_ALL_TAC o SYM) >>
     qpat_x_assum `ir_supply_inst_ok s ==> _` mp_tac >>
     simp[GSYM block_ir_inst_ids_def, ETA_THM]) >>
  `!i. MEM i (fn_insts dst) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids` by
    (fs[rta_fresh_ext_def, fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids,
        GSYM fn_insts_def, MEM_MAP] >> metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts dst) /\
   (!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v)` by
    (match_mp_tac rta_walk_insts >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_x_assum `dst = FST _` (K ALL_TAC) >>
  `EVERY bb_well_formed dst.fn_blocks /\ fn_inst_ids_distinct dst` by fs[wf_function_def, EVERY_MEM, Excl "isPREFIX"] >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
  qpat_x_assum `Abbrev (dst = _)` (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (t = _)` (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  fs[ir_supply_inst_ok_def, EVERY_MEM, Excl "isPREFIX"] >>
  metis_tac[ssa_form_icf_outputs_single_def]
QED

Theorem o2_walk_cert_rta:
  o2_fn_row 21 fn /\
  fn_pass_step rp (CFP_Simple VP_RevertToAssert) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `rta_transform_function_supply s fn = (out.fpo_function,out.fpo_supply) /\
   out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `rta_transform_function_supply s fn` >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
     strip_tac >> gvs[]) >>
  irule rta_walk_cert >> simp[] >>
  fs[o2_fn_row_def, ssa_weak_def]
QED
