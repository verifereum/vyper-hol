Theory o2SimplifyCfgPreWalkFn
Ancestors
  o2WalkInputStatements o2UnitShapeDefs o2PassContract o2DataLayout
  simplifyCfgPreWalkShape simplifyCfgOpaque simplifyCfgLabelProps
  simplifyCfgWfssa simplifyCfgStruct simplifyCfgReachuses simplifyCfgDefs
  simplifyCfgPhiRepair simplifyCfgInvariant cfgTransform
  o1ContractSimplifyCfgStep o1PassContract
  unitShapeDefs cfgWf fmpRestoreCheck stackPlanTypes venomWf venomInst venomState
  list rich_list pred_set

Theorem o2_nonphi_label_operand_site:
  o2_label_positions_ok i /\ i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  MEM (Label l) i.inst_operands ==>
  is_terminator i.inst_opcode \/ reserved_label l \/ fn_data_label_operand i l
Proof
  Cases_on `i.inst_opcode` >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def] >>
  simp[is_terminator_def, fn_data_label_operand_def] >>
  rpt strip_tac >> gvs[CasePreds ["list", "operand"], EVERY_MEM, is_label_operand_def] >>
  fs[Once label_positions_ok_def] >>
  gvs[CasePreds ["list", "operand"], EVERY_MEM, is_label_operand_def] >>
  rpt (CASE_TAC >> gvs[EVERY_MEM, is_label_operand_def]) >>
  res_tac >> gvs[DISJ_IMP_THM, FORALL_AND_THM, is_label_operand_def, reserved_label_def]
QED

Triviality o2_nonphi_label_refs_ok:
  wf_function f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==> fn_label_refs_ok_at ShapeO2 f
Proof
  simp[fn_label_refs_ok_at_def, EVERY_MEM] >> rpt strip_tac >>
  `o2_label_positions_ok inst /\ inst.inst_opcode <> PHI` by metis_tac[] >>
  drule_all o2_nonphi_label_operand_site >> strip_tac >> simp[] >> disj1_tac >>
  fs[wf_function_def, fn_succs_closed_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `inst = LAST bb.bb_instructions /\ bb.bb_instructions <> []` by
    metis_tac[bb_well_formed_terminator_last, bb_well_formed_def] >>
  first_x_assum irule >> qexists_tac `bb` >> simp[] >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  simp[bb_succs_def, get_successors_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  qexists_tac `Label l` >> simp[get_label_def]
QED

Triviality simplify_cfg_o2_invoke_shape:
  fn_invoke_ok names f /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) ==>
  fn_invoke_ok names g
Proof
  simp[fn_invoke_ok_def, SUBSET_DEF, MEM_FILTER, is_terminator_def] >> metis_tac[]
QED

Triviality simplify_cfg_o2_dalloca_shape:
  (!i x. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA /\ MEM x i.inst_outputs ==>
       ~gas_var f x /\ ~retpc_var f x) ==>
  !i x. MEM i (fn_insts (simplify_cfg_fn f)) /\ i.inst_opcode = DALLOCA /\
        MEM x i.inst_outputs ==> ~gas_var (simplify_cfg_fn f) x /\
        ~retpc_var (simplify_cfg_fn f) x
Proof
  simp[simplify_cfg_fn_def] >> rpt strip_tac >>
  `?old. MEM old (fn_insts f) /\ old.inst_opcode = DALLOCA /\ MEM x old.inst_outputs` by
    (mp_tac (Q.INST [`origin` |-> `DALLOCA`] simplify_cfg_seed_source) >> simp[] >>
     disch_then irule >> metis_tac[]) >>
  metis_tac[simplify_cfg_gas_var, simplify_cfg_retpc_var]
QED

Theorem simplify_cfg_pre_walk_reachuses_inputs:
  o1_fn_shape_at ShapeO2 ctx f /\ fn_defs_reach_uses f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==>
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks
Proof
  simp[o1_fn_shape_at_def, fn_shape_ok_at_def] >> strip_tac >>
  `EVERY o2_label_positions_ok (fn_insts f)` by fs[EVERY_MEM, inst_shape_ok_at_def] >>
  `scfg_jnz_condition_ok f` by metis_tac[o2_label_positions_ok_jnz_condition_ok] >>
  fs[scfg_reachuses_inv_def, scfg_phi_safe_def, first_block_no_phi_def,
     no_phis_def, EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[]
QED

Theorem simplify_cfg_o2_pre_walk_fn:
  o1_fn_shape_at ShapeO2 ctx f /\ fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==>
  o1_fn_shape_at ShapeO2 ctx (simplify_cfg_fn f) /\ o1_fn_row 0 (simplify_cfg_fn f) /\
  (simplify_cfg_fn f).fn_name = f.fn_name /\
  set (fn_labels (simplify_cfg_fn f)) SUBSET set (fn_labels f) /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts (simplify_cfg_fn f))) SUBSET
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))
Proof
  strip_tac >> drule_all simplify_cfg_pre_walk_reachuses_inputs >> strip_tac >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `EVERY o2_label_positions_ok (fn_insts f) /\
   EVERY (\i. is_read0_opcode i.inst_opcode ==> i.inst_operands = []) (fn_insts f)` by
    fs[EVERY_MEM, inst_shape_ok_at_def] >>
  `scfg_jnz_condition_ok f` by fs[scfg_reachuses_inv_def] >>
  qabbrev_tac `g = simplify_cfg_fn f` >>
  `wf_function g /\ fn_inst_wf g /\ first_block_no_preds g /\ all_reachable g /\
   fn_defs_reach_uses g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g)` by
    (simp[Abbr `g`] >> metis_tac[simplify_cfg_o2_first_step]) >>
  `pre_fmp_syntax_ok g` by
    (simp[Abbr `g`] >> metis_tac[simplify_cfg_o2_pre_fmp_syntax_ok]) >>
  `retpc_shape_ok g /\ EVERY o2_label_positions_ok (fn_insts g)` by
    simp[Abbr `g`, simplify_cfg_pre_walk_shape] >>
  `fn_entry_label g = fn_entry_label f /\
   set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
     set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))` by
    simp[Abbr `g`, BETA_RULE simplify_cfg_pre_walk_entry_nonterminators] >>
  `EVERY (\i. is_read0_opcode i.inst_opcode ==> i.inst_operands = []) (fn_insts g)` by
    simp[Abbr `g`, simplify_cfg_fn_def, simplify_cfg_read0_operands] >>
  `fn_identity_metadata_eq g f` by simp[Abbr `g`, simplify_cfg_fn_metadata] >>
  `set (fn_labels g) SUBSET set (fn_labels f)` by
    (mp_tac (Q.INST [`func` |-> `f`] simplify_cfg_fn_with_labels_transition) >>
     simp[GSYM simplify_cfg_fn_def, GSYM (Abbr `g`), label_map_transition_def] >>
     fs[wf_function_def, EVERY_MEM, SUBSET_DEF]) >>
  `!bb i. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions ==> i.inst_opcode <> PHI` by
    (fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `first_block_no_phi g` by
    (simp[first_block_no_phi_def, EVERY_MEM] >>
     Cases_on `g.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >> metis_tac[]) >>
  `o1_fn_row 0 g` by
    (simp[o1_fn_row_def, make_ssa_input_ok_def, fn_phi_operands_single_def_def,
          fn_phis_cover_preds_def, fn_phi_outputs_single_def_def, fn_phis_non_degenerate_def] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `fn_invoke_ok (ctx_fn_names ctx) g` by metis_tac[simplify_cfg_o2_invoke_shape] >>
  `fn_label_refs_ok_at ShapeO2 g` by metis_tac[o2_nonphi_label_refs_ok] >>
  `EVERY (\i. ~MEM i.inst_opcode [DRET; STOP; RETURN] \/
                    (i.inst_opcode <> DRET /\ ctx.ctx_entry = SOME f.fn_name))
      (fn_insts g)` by
    (simp[Abbr `g`, simplify_cfg_fn_def] >> ho_match_mp_tac simplify_cfg_fn_with_labels_opcodes >>
     fs[dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\bb. ~reserved_label bb.bb_label) g.fn_blocks` by
    (fs[SUBSET_DEF, fn_labels_def, MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (inst_shape_ok_at ShapeO2) (fn_insts g)` by
    (simp[EVERY_MEM, inst_shape_ok_at_def] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `opaque_use_ok g` by simp[Abbr `g`, simplify_cfg_fn_def, simplify_cfg_opaque_use_ok] >>
  `!i x. MEM i (fn_insts g) /\ i.inst_opcode = DALLOCA /\ MEM x i.inst_outputs ==>
        ~gas_var g x /\ ~retpc_var g x` by
    (simp[Abbr `g`] >>
     qpat_assum `!i x. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA /\ _ ==> _`
       (ACCEPT_TAC o MATCH_MP simplify_cfg_o2_dalloca_shape)) >>
  `g.fn_name = f.fn_name` by fs[fn_identity_metadata_eq_def] >>
  `ctx.ctx_entry = SOME f.fn_name ==> entry_fn_no_return g /\ entry_fn_no_params g` by
    simp[Abbr `g`, simplify_cfg_fn_def, simplify_cfg_entry_no_return, simplify_cfg_entry_no_params] >>
  simp[dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]
QED
