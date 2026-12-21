Theory o2WalkAlgebraicStep
Ancestors
  o2WalkAlgebraicRetpc o2WalkAlgebraicBlocks o2WalkAlgebraicNames o2WalkAlgebraicLabels
  o2WalkAlgebraic o2WalkCert o2WalkSsaOutputs o2FnRowCheck
  o1PassContract o2PassContract fmpStepBridge o1MakeSsaCfg o1ContractMakeSsaPtrOk
  algebraicOptDefs algebraicOptWfSsa o2UnitShapeDefs unitShapeDefs
  venomWf venomInst cfgWf stackPlanTypes dretDesugarDefs icfOutputsSingle
  irSupply venomPassDispatcher venomFnScheduleRunnerProps list pair arithmetic

Theorem ao_all_reachable_same_cfg[local]:
  MAP (\bb. (bb.bb_label,bb_succs bb)) dst.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) src.fn_blocks /\ all_reachable src ==>
  fn_labels dst = fn_labels src /\ fn_cfg_edge dst = fn_cfg_edge src /\ all_reachable dst
Proof
  strip_tac >>
  `fn_labels dst = fn_labels src` by
    (first_x_assum (mp_tac o AP_TERM ``MAP (FST : string # string list -> string)``) >>
     simp[MAP_MAP_o, combinTheory.o_DEF, fn_labels_def]) >>
  `fn_cfg_edge dst = fn_cfg_edge src` by metis_tac[cfg_blocks_edges] >>
  `fn_entry_label dst = fn_entry_label src` by
    (qpat_x_assum `fn_labels dst = fn_labels src` mp_tac >>
     Cases_on `src.fn_blocks` >> Cases_on `dst.fn_blocks` >>
     simp[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  `fn_reachable dst = fn_reachable src` by simp[FUN_EQ_THM, fn_reachable_def] >>
  asm_rewrite_tac[] >>
  fs[all_reachable_def, fn_labels_def] >> rpt strip_tac >>
  `MEM bb.bb_label (MAP (\b. b.bb_label) dst.fn_blocks)` by (simp[MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
  qpat_x_assum `MEM _ (MAP _ dst.fn_blocks)` mp_tac >>
  qpat_x_assum `MAP _ dst.fn_blocks = MAP _ src.fn_blocks` (fn th => REWRITE_TAC[th]) >>
  simp_tac bool_ss [MEM_MAP] >> metis_tac[]
QED

Theorem o2_walk_cert_algebraic_row_facts:
  MEM k [4;15;47] /\ o2_fn_row k fn /\
  fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function /\
  wf_ssa out.fpo_function /\ all_reachable out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `all_reachable fn /\ wf_ssa fn /\
   EVERY (\i. i.inst_opcode = ADD ==> ~(?a l. i.inst_operands = [a; Label l])) (fn_insts fn)` by
    (qpat_x_assum `o2_fn_row k fn` mp_tac >>
     fs[o2_fn_row_def] >> rpt strip_tac >> gvs[]) >>
  `MEM fn observed.cu_context.ctx_functions` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member] >>
  qabbrev_tac `dst = out.fpo_function` >>
  qabbrev_tac `t = out.fpo_supply` >>
  `ao_transform_function_supply s fn = (dst,t) /\ out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `ao_transform_function_supply s fn` >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def] >>
     strip_tac >> gvs[Abbr `dst`, Abbr `t`, fn_pass_output_def]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn /\
   EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ i.inst_opcode <> DRET /\
      (i.inst_opcode = ADD ==> ~(?a l. i.inst_operands = [a; Label l]))) (fn_insts fn)` by
    (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_inst_wf_def, no_dret_def, EVERY_MEM] >>
     metis_tac[fn_insts_blocks_MEM, fn_insts_def]) >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    (fs[EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn)` by
    (simp_tac bool_ss [Once EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >> disch_tac >>
     qpat_x_assum `EVERY o2_label_positions_ok (fn_insts fn)`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `i` mp_tac) >>
     asm_simp_tac (srw_ss()) [Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def]) >>
  `wf_ssa dst` by metis_tac[ao_preserves_wf_ssa] >>
  `wf_function dst /\ first_block_no_phi dst /\
   MAP (\bb. (bb.bb_label,bb_succs bb)) dst.fn_blocks =
     MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks` by
    metis_tac[ao_transform_function_supply_blocks] >>
  drule_all ao_all_reachable_same_cfg >> strip_tac >>
  `reachable_fn fn = fn /\ reachable_fn dst = dst` by
    metis_tac[mssa_reachable_fn_identity] >>
  drule_all ao_transform_function_supply_retpc >> strip_tac >>
  drule_all ao_transform_function_supply_names >> strip_tac >>
  drule_all ao_transform_function_supply_inst_shape_o2 >> strip_tac >>
  `EVERY (\i. inst_label_refs_ok_at ShapeO2 (fn_labels fn) i /\
    (i.inst_opcode = INVOKE ==>
       ?l rest. i.inst_operands = Label l :: rest /\ MEM l (ctx_fn_names observed.cu_context)) /\
    i.inst_opcode <> DRET /\
    (observed.cu_context.ctx_entry = SOME fn.fn_name ==>
       ~is_param_opcode i.inst_opcode /\ ~MEM i.inst_opcode [RET; RETFMP; DRET]) /\
    (observed.cu_context.ctx_entry <> SOME fn.fn_name ==> ~MEM i.inst_opcode [STOP; RETURN]))
    (fn_insts dst)` by metis_tac[ao_transform_function_supply_guards] >>
  `EVERY bb_well_formed dst.fn_blocks /\ fn_inst_ids_distinct dst` by fs[wf_function_def, EVERY_MEM] >>
  qpat_assum `Abbrev (dst = _)` (fn th =>
    REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  conj_tac
  >- (simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
      qpat_x_assum `Abbrev (dst = _)` (fn th =>
        REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
      qpat_x_assum `Abbrev (t = _)` (fn th =>
        REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
      qpat_x_assum `ir_supply_inst_ok t`
        (strip_assume_tac o REWRITE_RULE [ir_supply_inst_ok_def, EVERY_MEM]) >>
      asm_simp_tac bool_ss [] >>
      simp[walk_cert_inst_def, EVERY_MEM] >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  simp[] >> metis_tac[wf_ssa_def, ssa_form_icf_outputs_single_def]
QED

Theorem o2_walk_cert_algebraic:
  MEM k [4;15;47] /\ o2_fn_row k fn /\
  fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> drule_all o2_walk_cert_algebraic_row_facts >> simp[]
QED
