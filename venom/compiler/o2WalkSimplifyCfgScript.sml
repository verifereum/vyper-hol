Theory o2WalkSimplifyCfg
Ancestors
  o2WalkSimplifyCfgShape o2PassContract o1PassContract o2UnitShapeDefs
  o1ContractSimplifyCfgStep simplifyCfgOpaque simplifyCfgRetpc
  simplifyCfgCorrectness simplifyCfgDefs simplifyCfgReferences simplifyCfgLabelProps
  simplifyCfgInvariant simplifyCfgStruct simplifyCfgPhiRepair simplifyCfgPhiShape o2ScfgDjumpPhiFixups
  simplifyCfgShape cfgTransform unitShapeDefs stackPlanTypes
  venomPassDispatcher venomWf venomInst irSupply unitLabelMapIdentity
  dretDesugarDefs list

Theorem labels_outside_cfg[local]:
  inst_wf i /\ o2_label_positions_ok i /\ i.inst_opcode <> INVOKE /\
  ~is_block_label_opcode i.inst_opcode /\ MEM (Label l) i.inst_operands ==>
  reserved_label l \/ fn_data_label_operand i l
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = OFFSET`
  >- (fs[inst_wf_def] >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      simp[Once o2_label_positions_ok_def, fn_data_label_operand_def] >>
      Cases_on `reserved_label l` >> simp[] >>
      strip_tac >> gvs[reserved_label_def]) >>
  Cases_on `i.inst_opcode = CODECOPY`
  >- (qpat_x_assum `MEM (Label l) i.inst_operands` mp_tac >>
      gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [dst; src; sz]` >>
      `reserved_label "runtime_begin"` by EVAL_TAC >>
      Cases_on `dst` >> Cases_on `src` >> Cases_on `sz` >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def] >>
      gvs[is_label_operand_def, fn_data_label_operand_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = ADD`
  >- (qpat_x_assum `MEM (Label l) i.inst_operands` mp_tac >>
      gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [a; b]` >>
      Cases_on `b` >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def] >>
      Cases_on `a` >> gvs[reserved_label_def, is_label_operand_def]) >>
  `i.inst_opcode <> DJMP` by
    (Cases_on `i.inst_opcode = DJMP` >> fs[is_block_label_opcode_def, is_terminator_def]) >>
  `label_positions_ok i` by
    (qpat_x_assum `o2_label_positions_ok i` mp_tac >>
     Cases_on `i.inst_opcode` >> gvs[Once o2_label_positions_ok_def]) >>
  drule_all label_positions_block_or_reserved >> simp[]
QED

Theorem simplify_cfg_refs[local]:
  wf_function g /\ fn_inst_wf g /\ fn_phi_labels_preds g /\
  EVERY o2_label_positions_ok (fn_insts g) ==>
  fn_label_refs_ok_at ShapeO2 g
Proof
  strip_tac >> simp[fn_label_refs_ok_at_def] >> rpt strip_tac >>
  Cases_on `is_block_label_opcode inst.inst_opcode`
  >- (disj1_tac >> irule phi_preds_block_labels >>
      fs[wf_function_def, GSYM EVERY_MEM, fn_phi_labels_preds_def,
         GSYM pred_labels_edge] >> metis_tac[]) >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_MEM] >> metis_tac[]) >>
  metis_tac[EVERY_MEM, labels_outside_cfg]
QED

Theorem first_block_phi_labels[local]:
  wf_function g /\ fn_inst_wf g /\ first_block_no_preds g /\
  fn_phi_labels_preds g /\
  (!i. MEM i (fn_insts g) /\ i.inst_opcode = PHI ==>
    2 <= LENGTH (phi_pairs i.inst_operands)) ==>
  first_block_no_phi g
Proof
  strip_tac >> simp[first_block_no_phi_def, EVERY_MEM] >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
  rename1 `MEM i (HD g.fn_blocks).bb_instructions` >>
  `g.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `MEM (HD g.fn_blocks) g.fn_blocks` by (Cases_on `g.fn_blocks` >> fs[]) >>
  `MEM i (fn_insts g) /\ inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_MEM] >>
  `phi_well_formed i.inst_operands` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  `i.inst_operands <> []` by
    (qpat_x_assum `!j. MEM j (fn_insts g) /\ _ ==> _` (qspec_then `i` mp_tac) >>
     Cases_on `i.inst_operands` >> simp[phi_pairs_def]) >>
  `?l v ops. i.inst_operands = Label l :: Var v :: ops` by
    (namedCases_on `i.inst_operands` ["", "a rest"] >> fs[] >>
     namedCases_on `rest` ["", "b ops"] >> fs[phi_well_formed_def] >>
     Cases_on `a` >> Cases_on `b` >> gvs[phi_well_formed_def]) >>
  `MEM l (pred_labels g (HD g.fn_blocks).bb_label)` by
    (fs[fn_phi_labels_preds_def, GSYM pred_labels_edge] >> metis_tac[MEM]) >>
  fs[pred_labels_mem, first_block_no_preds_def, EVERY_MEM] >> metis_tac[]
QED

Theorem simplify_cfg_o2_fn_shape[local]:
  o1_fn_shape_at ShapeO2 ctx f ==>
  o1_fn_shape_at ShapeO2 ctx (FST (simplify_cfg_fn_with_labels f))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `o1_fn_shape_at ShapeO2 ctx g` >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f` by
    fs[o1_fn_shape_at_def] >>
  `fn_identity_metadata_eq g f` by
    (simp[Abbr `g`, simplify_cfg_fn_with_labels_fst, simplify_cfg_fn_metadata]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `label_map_transition (fn_labels f) (SND (simplify_cfg_fn_with_labels f))
    (fn_labels g)` by simp[Abbr `g`, simplify_cfg_fn_with_labels_transition] >>
  `EVERY o2_label_positions_ok (fn_insts f) /\
    (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
      ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) /\ retpc_shape_ok f` by
    (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`e` |-> `(HD f.fn_blocks).bb_label`] (BETA_RULE o2_simplify_cfg_shape_core)) >>
  simp[] >> rewrite_tac[GSYM simplify_cfg_fn_with_labels_fst] >>
  qpat_x_assum `Abbrev (g = _)` (fn th =>
    rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
  strip_tac >>
  `!i. MEM i (fn_insts g) /\ i.inst_opcode = PHI ==>
       2 <= LENGTH (phi_pairs i.inst_operands)` by
    (simp[Abbr `g`, simplify_cfg_fn_with_labels_fst] >> metis_tac[simplify_cfg_phi_two_pairs]) >>
  `EVERY (\i. is_read0_opcode i.inst_opcode ==> i.inst_operands = []) (fn_insts g)` by
    (simp[Abbr `g`] >> irule simplify_cfg_read0_operands >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >> metis_tac[]) >>
  `opaque_use_ok g` by
    (simp[Abbr `g`] >> irule simplify_cfg_opaque_use_ok >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
  `g.fn_name = f.fn_name` by fs[fn_identity_metadata_eq_def] >>
  simp[o1_fn_shape_at_def] >> rpt conj_tac
  >- (simp[fn_shape_ok_at_def] >> rpt conj_tac
      >- (qpat_x_assum `o1_fn_shape_at ShapeO2 ctx f` mp_tac >>
          simp[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_entry_label_def, entry_block_def] >>
          fs[wf_function_def, fn_has_entry_def, NULL_EQ])
      >- (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, label_map_transition_def,
             EVERY_MEM, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
      fs[EVERY_MEM, inst_shape_ok_at_def] >> rpt strip_tac >> simp[])
  >- metis_tac[first_block_phi_labels]
  >- (simp[fn_invoke_ok_def] >> rpt strip_tac >>
      `inst_wf inst` by (fs[fn_inst_wf_def, fn_insts_MEM] >> metis_tac[]) >>
      `?lbl rest. inst.inst_operands = Label lbl :: rest` by
        (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def]) >>
      qexistsl_tac [`lbl`, `rest`] >> simp[] >>
      `MEM lbl (simplify_cfg_fn_invoke_labels g)` by
        (fs[simplify_cfg_fn_invoke_labels_mem, fn_insts_MEM] >> metis_tac[]) >>
      `MEM lbl (simplify_cfg_fn_invoke_labels f)` by
        (irule simplify_cfg_fn_with_labels_no_new_call_edges >>
         qpat_x_assum `Abbrev (g = _)` (fn th =>
           simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
      qpat_x_assum `MEM lbl (simplify_cfg_fn_invoke_labels f)`
        (strip_assume_tac o REWRITE_RULE [simplify_cfg_fn_invoke_labels_mem]) >>
      fs[o1_fn_shape_at_def, fn_invoke_ok_def, fn_insts_MEM] >>
      qpat_x_assum `!i. _ /\ i.inst_opcode = INVOKE ==> _`
        (qspec_then `inst'` mp_tac) >>
      simp[] >> metis_tac[])
  >- metis_tac[simplify_cfg_refs]
  >- (simp[no_dret_def, GSYM EVERY_MEM, Abbr `g`] >>
      ho_match_mp_tac simplify_cfg_fn_with_labels_opcodes >>
      fs[o1_fn_shape_at_def, no_dret_def, EVERY_MEM])
  >- (rpt gen_tac >> strip_tac >>
      `?old. MEM old (fn_insts f) /\ old.inst_opcode = DALLOCA /\
             MEM x old.inst_outputs` by
        (irule simplify_cfg_seed_source >> simp[] >> qexists_tac `inst` >> fs[Abbr `g`]) >>
      `~gas_var f x /\ ~retpc_var f x` by
        (fs[o1_fn_shape_at_def] >> metis_tac[]) >>
      metis_tac[simplify_cfg_gas_var, simplify_cfg_retpc_var,
                markerTheory.Abbrev_def])
  >- (strip_tac >> simp[Abbr `g`] >>
      fs[o1_fn_shape_at_def] >> metis_tac[simplify_cfg_entry_no_return,
                                        simplify_cfg_entry_no_params]) >>
  strip_tac >> simp[Abbr `g`] >>
  ho_match_mp_tac simplify_cfg_fn_with_labels_opcodes >> fs[o1_fn_shape_at_def]
QED

Theorem o2_simplify_cfg_structural:
  fn_pass_step rpolicy (CFP_Simple VP_SimplifyCFG) observed s f out /\
  o1_fn_shape_at ShapeO2 observed.cu_context f /\ ir_supply_inst_ok s ==>
  o1_fn_shape_at ShapeO2 observed.cu_context out.fpo_function /\
  fresh_names_ok s f out.fpo_function /\
  label_map_sources_ok f out.fpo_function out.fpo_label_map /\
  ir_supply_inst_ok out.fpo_supply
Proof
  strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context (FST (simplify_cfg_fn_with_labels f))` by
    metis_tac[simplify_cfg_o2_fn_shape] >>
  `ALL_DISTINCT (fn_labels f)` by fs[o1_fn_shape_at_def, wf_function_def] >>
  drule simplify_cfg_fn_with_labels_transition >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp[fn_pass_step_def, pairTheory.FORALL_PROD] >>
  Cases_on `simplify_cfg_fn_with_labels f` >> simp[] >> rpt strip_tac >> gvs[]
  >- (simp[fresh_names_ok_def] >> conj_tac
      >- (fs[label_map_transition_def, EVERY_MEM] >> metis_tac[]) >>
      rpt strip_tac >> disj1_tac >>
      mp_tac (Q.INST [`f` |-> `f`] simplify_cfg_fn_with_labels_ids) >>
      fs[fn_ir_inst_ids_def, block_ir_inst_ids_def, MEM_FLAT, MEM_MAP,
         fn_insts_MEM] >>
      impl_tac >- (gvs[MEM_MAP] >> metis_tac[]) >> strip_tac >>
      qexists_tac `MAP (\inst. inst.inst_id) bb.bb_instructions` >>
      simp[MEM_MAP] >> metis_tac[]) >>
  `MEM f.fn_name (fn_labels q)` by
    (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_entry_label_def,
        entry_block_def, NULL_EQ, fn_labels_def] >>
     Cases_on `q.fn_blocks` >> gvs[]) >>
  fs[label_map_sources_ok_def, label_map_transition_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem simplify_cfg_vars_subset:
  MEM v (fn_ir_vars (FST (simplify_cfg_fn_with_labels f))) ==>
  MEM v (fn_ir_vars f)
Proof
  `EVERY (\i. MEM v i.inst_outputs \/ MEM (Var v) i.inst_operands ==>
             MEM v (fn_ir_vars f))
    (fn_insts (FST (simplify_cfg_fn_with_labels f)))` suffices_by
    (simp[EVERY_MEM, fn_insts_MEM, fn_ir_vars_member, inst_uses_def,
          MEM_operand_vars_eq_Var] >> metis_tac[]) >>
  irule simplify_cfg_fn_with_labels_every >> BETA_TAC >> rpt conj_tac
  >- (rpt gen_tac >> Cases_on `canon_jnz_inst i = i` >> simp[] >>
      drule canon_jnz_inst_changed >> strip_tac >>
      simp[] >> metis_tac[])
  >- (simp[subst_label_inst_def, MEM_MAP, subst_label_op_var] >> metis_tac[])
  >- (rpt gen_tac >> Cases_on `i.inst_opcode = PHI` >>
      simp[update_phi_bypass_def] >> rpt strip_tac >>
      Cases_on `MEM (Label al) i.inst_operands` >>
      fs[MEM_MAP] >> gvs[]
      >- metis_tac[remove_phi_label_member] >>
      Cases_on `op` >> gvs[] >> Cases_on `s = bl` >> gvs[])
  >- metis_tac[fix_phi_inst_outputs_subset, fix_phi_inst_var_subset]
  >- (rpt gen_tac >> Cases_on `is_block_label_opcode i.inst_opcode` >>
      simp[subst_block_labels_inst_def, subst_label_map_inst_def,
           MEM_MAP, subst_label_map_op_var_iff] >> metis_tac[subst_label_map_op_var_iff]) >>
  simp[EVERY_MEM, fn_insts_MEM, fn_ir_vars_member, inst_uses_def,
       MEM_operand_vars_eq_Var] >> metis_tac[]
QED
