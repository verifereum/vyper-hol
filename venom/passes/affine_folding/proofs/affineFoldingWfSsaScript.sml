Theory affineFoldingWfSsa
Ancestors
  affineFoldingDefs affineFoldingProofs affineFoldingBoundary
  affineFoldingCorrectness venomInst venomWf dfgDefs list cfgWf
  algebraicOptSsaTransport

Triviality af_instruction_shape:
  get_successors (af_transform_inst dfg info inst) = get_successors inst /\
  (af_transform_inst dfg info inst).inst_outputs = inst.inst_outputs
Proof
  Cases_on `af_rewrite_inst dfg info inst` >> simp[af_transform_inst_def] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[get_successors_def, is_terminator_def]
QED

Triviality af_block_successors:
  bb_succs (af_transform_block dfg info bb) = bb_succs bb
Proof
  Cases_on `bb.bb_instructions` >>
  simp[bb_succs_def, af_transform_block_def] >>
  pure_once_rewrite_tac[GSYM (CONJUNCT2 MAP)] >>
  simp[LAST_MAP, af_instruction_shape]
QED

Triviality af_cfg:
  fn_cfg_edge (af_transform_function fn) = fn_cfg_edge fn
Proof
  irule o1MakeSsaCfgTheory.cfg_blocks_edges >>
  simp[af_transform_function_def, MAP_MAP_o, combinTheory.o_DEF,
    af_transform_block_label, af_block_successors]
QED

Theorem af_preserves_wf_ssa:
  !fn. wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn ==>
    wf_ssa (af_transform_function fn)
Proof
  rpt strip_tac >>
  `ssa_form (af_transform_function fn)` by
    metis_tac[wf_ssa_def, af_preserves_ssa_form] >>
  simp[wf_ssa_def] >>
  qabbrev_tac `g = af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn)` >>
  irule expansion_def_dominates_uses >>
  qexistsl [`\bb. MAP (\i. [g i]) bb.bb_instructions`,`fn`] >>
  `(af_transform_function fn).fn_blocks =
    MAP (\bb. bb with bb_instructions := MAP g bb.bb_instructions) fn.fn_blocks` by
    simp[Abbr `g`, af_transform_function_def, af_transform_block_def, MAP_EQ_f] >>
  simp[af_cfg, doSwapSimTheory.flat_map_singleton, Abbr `g`, EL_MAP, af_instruction_shape] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `j = 0` by (qpat_x_assum `j < LENGTH (EL i (MAP _ _))` mp_tac >> simp[EL_MAP]) >>
      gvs[] >>
      rename1 `i < LENGTH bb.bb_instructions` >>
      qabbrev_tac `inst = EL i bb.bb_instructions` >>
      `MEM inst bb.bb_instructions` by simp[Abbr `inst`, EL_MEM] >>
      `if inst.inst_opcode = PHI then phi_edge_uses_wf fn bb inst
       else !v. MEM (Var v) inst.inst_operands ==> def_available_at fn bb (SOME inst) v`
        by metis_tac[wf_ssa_def, def_dominates_uses_def] >>
      Cases_on `inst.inst_opcode = PHI`
      >- fs[af_transform_inst_def] >>
      simp[af_transform_inst_not_phi] >>
      rpt strip_tac >>
      qpat_x_assum `MEM (Var v) (af_transform_inst _ _ _).inst_operands` mp_tac >>
      simp[af_transform_inst_def] >>
      Cases_on `af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) inst` >>
      gvs[] >> metis_tac[af_rewrite_operands_available]) >>
  simp[af_transform_function_def, af_transform_block_def, MAP_EQ_f, basic_block_component_equality, ETA_AX]
QED

Theorem af_preserves_all_reachable:
  all_reachable fn ==> all_reachable (af_transform_function fn)
Proof
  strip_tac >> irule expansion_all_reachable >>
  qexistsl [`\bb. MAP (\i. [af_transform_inst (dfg_build_function fn)
                (af_compute_fn_var_info fn) i]) bb.bb_instructions`,`fn`] >>
  simp[af_cfg, af_transform_function_def, af_transform_block_def, doSwapSimTheory.flat_map_singleton, MAP_EQ_f, basic_block_component_equality, ETA_AX]
QED
