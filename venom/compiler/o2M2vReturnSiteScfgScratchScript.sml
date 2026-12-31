Theory o2M2vReturnSiteScfgScratch
Ancestors
  o2M2vReturnSiteScratch o2LateSimplifyCfg o2M2vStoreLineCarryScratch
  o2SimplifyCfgPtr simplifyCfgReach simplifyCfgDefs unitShapeDefs
  venomWf venomInst venomExecProofs venomWfProps o2M2vStoreLineScratch
  o2SimplifyCfgWalkInput simplifyCfgWfssa o2UnitShapeDefs
  functionInlinerContract fcgPruning
  list arithmetic o2WalkLinearSplitsScratch fnScheduleRowContract
  o2FnRowCheck o2PassContract venomPassSchedule

Triviality scfg_return_site_static:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  scfg_jnz_condition_ok fn /\ fn_defs_reach_uses fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  wf_function (simplify_cfg_fn fn) /\
  fn_inst_wf (simplify_cfg_fn fn) /\
  fn_defs_reach_uses (simplify_cfg_fn fn) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn fn)) /\
  all_reachable (simplify_cfg_fn fn)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`\ (f:ir_function) (g:ir_function). T`,
    `\f. wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
         scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
         EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)`] m2v_scfg_iter_lift) >>
  simp_tac bool_ss [] >> impl_tac
  >- (rpt conj_tac >> rpt gen_tac >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac)
      >- fs[wf_function_def]
      >- (match_mp_tac (CONJUNCT1 m2v_w1_static_edits) >> asm_rewrite_tac[])
      >- (drule m2v_w1_fix_all_phis_id >> disch_then SUBST1_TAC >> asm_rewrite_tac[])
      >- (drule_all m2v_w1_subst_id >> disch_then SUBST1_TAC >> asm_rewrite_tac[])
      >- (match_mp_tac (CONJUNCT1 (CONJUNCT2 m2v_w1_static_edits)) >>
          qexistsl [`f`,`a`,`b`] >> asm_rewrite_tac[]) >>
      drule_all (CONJUNCT2 (CONJUNCT2 m2v_w1_static_edits)) >> simp[]) >>
  disch_then (qspec_then `fn` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  simp[] >>
  mp_tac (Q.SPECL [`LENGTH fn.fn_blocks`,`fn`] simplify_cfg_iter_with_labels_reachable) >>
  simp[simplify_cfg_fn_def,simplify_cfg_fn_with_labels_def] >>
  fs[wf_function_def,fn_has_entry_def]
QED

Triviality scfg_return_site_origin:
  MEM inst (fn_insts (simplify_cfg_fn fn)) /\
  inst.inst_opcode = RETURN /\ inst.inst_operands = Var v :: rest ==>
  ?old tail. MEM old (fn_insts fn) /\ old.inst_opcode = RETURN /\
             old.inst_operands = Var v :: tail /\
             LIST_REL (\a b. a = b \/ ?l l'. a = Label l /\ b = Label l') tail rest
Proof
  strip_tac >> mp_tac (Q.INST [`j` |-> `inst`] scfg_late_inst_origins) >>
  simp[GSYM simplify_cfg_fn_def] >> strip_tac >>
  rename1 `MEM old (fn_insts fn)` >>
  Cases_on `old.inst_operands` >> fs[] >>
  rename1 `old.inst_operands = h::t` >>
  Cases_on `h` >> fs[] >> metis_tac[]
QED

Triviality scfg_return_site_writer_exists:
  wf_function f /\ fn_defs_reach_uses f /\ all_reachable f /\
  MEM use (fn_insts f) /\ use.inst_opcode <> PHI /\
  MEM (Var x) use.inst_operands ==>
  ?d. MEM d (fn_insts f) /\ MEM x d.inst_outputs
Proof
  strip_tac >>
  fs[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  rename1 `MEM use wb.bb_instructions` >>
  `fn_reachable f wb.bb_label` by fs[cfgWfTheory.all_reachable_def,EVERY_MEM] >>
  `?path. is_fn_path f path /\ path <> [] /\
          fn_entry_label f = SOME (HD path) /\ LAST path = wb.bb_label` by
    metis_tac[fn_reachable_def, venomExecProofsTheory.rtc_to_fn_path] >>
  qpat_x_assum `MEM use wb.bb_instructions` (mp_tac o REWRITE_RULE [MEM_EL]) >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  `fn_path_inst_before f path (LENGTH wb.bb_instructions)
      (LENGTH path - 1,n) use` by
    (`0 < LENGTH path` by simp[LENGTH_NON_NIL] >>
     simp[fn_path_inst_before_def] >> qexists `wb` >>
     simp[] >> metis_tac[LAST_EL, arithmeticTheory.PRE_SUB1]) >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  drule_all m2v_scfg_prefix_definition >> strip_tac >>
  drule m2v_path_inst_member >> simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Triviality scfg_return_site_writer:
  wf_function fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  wf_function (simplify_cfg_fn fn) /\
  fn_inst_wf (simplify_cfg_fn fn) /\
  fn_defs_reach_uses (simplify_cfg_fn fn) /\
  all_reachable (simplify_cfg_fn fn) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts (simplify_cfg_fn fn)) /\
  MEM use (fn_insts (simplify_cfg_fn fn)) /\ use.inst_opcode <> PHI /\
  MEM (Var x) use.inst_operands /\
  (!i. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==> i = d) ==>
  MEM d (fn_insts (simplify_cfg_fn fn)) /\
  (!i. MEM i (fn_insts (simplify_cfg_fn fn)) /\ MEM x i.inst_outputs ==> i = d)
Proof
  strip_tac >>
  `!i. MEM i (fn_insts (simplify_cfg_fn fn)) /\ MEM x i.inst_outputs ==> i = d` by
    (rpt gen_tac >> strip_tac >>
     `inst_wf i` by (fs[fn_inst_wf_def,fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
     `~is_terminator i.inst_opcode` by
       (strip_tac >> `i.inst_outputs = []` by metis_tac[terminator_no_outputs] >> fs[]) >>
     `i.inst_opcode <> PHI` by fs[EVERY_MEM] >>
     drule_all simplify_cfg_reachable_nonterm_no_phi >>
     strip_tac >> drule_all reachable_fn_insts_nonphi >> metis_tac[]) >>
  drule_all scfg_return_site_writer_exists >> metis_tac[]
QED

Theorem m2v_return_site_simplify_cfg_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    scfg_jnz_condition_ok fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    m2v_return_site_fact fn ==>
    m2v_return_site_fact (simplify_cfg_fn fn)
Proof
  gen_tac >> strip_tac >> drule_all scfg_return_site_static >> strip_tac >>
  qpat_x_assum `m2v_return_site_fact fn` mp_tac >>
  REWRITE_TAC[m2v_return_site_fact_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  drule_all scfg_return_site_origin >>
  disch_then (qx_choosel_then [`old`,`tail`] strip_assume_tac) >>
  qpat_x_assum `!inst v rest. _` (qspecl_then [`old`,`v`,`tail`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `d` strip_assume_tac) >>
  `MEM (Var v) inst.inst_operands` by simp[] >>
  `inst.inst_opcode <> PHI` by simp[] >>
  `MEM d (fn_insts (simplify_cfg_fn fn)) /\
   (!i. MEM i (fn_insts (simplify_cfg_fn fn)) /\ MEM v i.inst_outputs ==> i = d)` by
    (irule scfg_return_site_writer >> simp[] >> metis_tac[]) >>
  qexists `d` >> simp[]
  >- (strip_tac >> qpat_x_assum `_ ==> ?n. _` drule >> strip_tac >> gvs[] >>
      Cases_on `rest` >> fs[] >> Cases_on `h` >> fs[]) >>
  rename1 `d.inst_operands = [Var addrname; Lit c]` >>
  `d.inst_opcode <> PHI /\ MEM (Var addrname) d.inst_operands` by simp[] >>
  `MEM e (fn_insts (simplify_cfg_fn fn)) /\
   (!i. MEM i (fn_insts (simplify_cfg_fn fn)) /\ MEM addrname i.inst_outputs ==> i = e)` by
    (irule scfg_return_site_writer >> simp[] >> metis_tac[]) >>
  qexists `e` >> simp[]
QED

Theorem m2v_return_site_simplify_cfg_stage:
  !rp unit supply out supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    EVERY (\f. m2v_return_site_fact f /\ fn_defs_reach_uses f)
      unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (out,supply') ==>
    EVERY (\f. m2v_return_site_fact f /\ fn_defs_reach_uses f)
      out.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`\f. m2v_return_site_fact f /\ fn_defs_reach_uses f`,
    `rp`, `unit`, `supply`, `out`, `supply'`] o2_simplify_cfg_walk_input_with)) >>
  simp[] >> impl_tac
  >- (gen_tac >> strip_tac >>
      `EVERY o2_label_positions_ok (fn_insts f)` by
        (fs[fn_shape_ok_at_def, EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
      `scfg_jnz_condition_ok f` by metis_tac[o2_label_positions_ok_jnz_condition_ok] >>
      metis_tac[scfg_return_site_static, m2v_return_site_simplify_cfg_carry]) >>
  simp[]
QED

Theorem m2v_return_site_prune:
  !unit.
    EVERY m2v_return_site_fact (reachable_ctx unit.cu_context).ctx_functions ==>
    EVERY m2v_return_site_fact
      (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context.ctx_functions
Proof
  simp[EVERY_MEM, functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER,
       MEM_prune_unit_fcg_unreachable_functions]
QED

Theorem m2v_row0_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 0 rp (CFP_Simple VP_SimplifyCFG)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, listTheory.EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 0 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 0 rp (CFP_Simple VP_SimplifyCFG)` by
    (irule o2_walk_simplify_cfg_linear >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[o2WalkCertIntroTheory.walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `fn_defs_reach_uses fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)` by
    (qpat_assum `o2_fn_row_no_djmp 0 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `scfg_jnz_condition_ok fn` by
    (irule simplifyCfgWfssaTheory.o2_label_positions_ok_jnz_condition_ok >>
     qpat_assum `fn_shape_ok_at ShapeO2 fn` mp_tac >>
     simp[NoAsms, o2UnitShapePropsTheory.fn_shape_ok_at_components, listTheory.EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `out.fpo_function = simplify_cfg_fn fn` by metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_pass_step_function] >>
  `m2v_store_line 1 (simplify_cfg_fn fn)` by
    (irule m2v_store_line_simplify_cfg_carry >> simp[]) >>
  `m2v_return_site_fact (simplify_cfg_fn fn)` by
    (irule m2v_return_site_simplify_cfg_carry >> simp[]) >>
  `m2v_return_size_line 1 (simplify_cfg_fn fn)` by
    metis_tac[m2v_return_site_size_line] >>
  fs[m2v_fn_row_no_djmp_def]
QED
