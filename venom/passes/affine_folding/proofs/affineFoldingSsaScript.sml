Theory affineFoldingSsa
Ancestors
  affineFoldingBoundary affineFoldingCorrectness affineFoldingDefs
  affineFoldingProofs instMapSsa passTransform venomInst venomWf

Theorem af_transform_inst_rewrite:
  af_transform_inst dfg info inst = inst \/
  af_rewrite_inst dfg info inst = SOME (af_transform_inst dfg info inst)
Proof
  rw[af_transform_inst_def] >>
  Cases_on `af_rewrite_inst dfg info inst` >> simp[]
QED

Theorem af_function_as_inst_map:
  af_transform_function func =
  function_map_transform
    (block_map_transform (af_transform_inst
      (dfg_build_function func) (af_compute_fn_var_info func))) func
Proof
  simp[af_transform_function_def, af_transform_block_def,
       block_map_transform_def, function_map_transform_def,
       ir_function_component_equality, listTheory.MAP_EQ_f]
QED

Theorem af_preserves_wf_ssa:
  wf_function func /\ wf_ssa func ==>
  wf_ssa (af_transform_function func)
Proof
  strip_tac >>
  simp[wf_ssa_def, af_preserves_ssa_form] >>
  conj_tac >- metis_tac[wf_ssa_def, af_preserves_ssa_form] >>
  PURE_REWRITE_TAC[af_function_as_inst_map] >>
  `ALL_DISTINCT (fn_labels func) /\ def_dominates_uses func` by
    fs[wf_function_def, wf_ssa_def] >>
  irule inst_map_def_dominates_uses >> simp[] >>
  rpt conj_tac
  >~ [`fn_cfg_edge _ = fn_cfg_edge _`]
  >- (irule inst_map_cfg_edge >> gen_tac >>
      mp_tac (Q.INST [`dfg` |-> `dfg_build_function func`,
        `info` |-> `af_compute_fn_var_info func`] af_transform_inst_rewrite) >>
      strip_tac >> simp[] >>
      drule af_rewrite_inst_cases >> strip_tac >> gvs[get_successors_def, is_terminator_def])
  >~ [`(af_transform_inst _ _ _).inst_outputs = _`]
  >- (gen_tac >>
      mp_tac (Q.INST [`dfg` |-> `dfg_build_function func`,
        `info` |-> `af_compute_fn_var_info func`] af_transform_inst_rewrite) >>
      strip_tac >> simp[] >> drule af_rewrite_inst_cases >> strip_tac >> fs[])
  >~ [`(af_transform_inst _ _ _).inst_opcode = PHI ==> _`]
  >- (rpt strip_tac >>
      `inst.inst_opcode = PHI` by metis_tac[af_transform_inst_not_phi] >>
      simp[af_transform_inst_def]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function func`,
    `info` |-> `af_compute_fn_var_info func`] af_transform_inst_rewrite) >>
  simp[] >> strip_tac >>
  metis_tac[af_rewrite_operands_available]
QED
