Theory o2WalkSccp
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2FnRowCheck o2PassContract o1PassContract
  o2ScfgDjumpSccpRow o2ScfgDjumpSccp o2UnitShapeDefs o2UnitShapeProps
  sccpDefs sccpCorrectnessProofs dfAnalyzeDefs passSharedDefs venomWeakSsaDefs
  simplifyCfgLabelProps unitShapeDefs venomInst venomState venomWf indexedLists
  unitLabelMapIdentity rtaSupplyProofs venomPassDispatcher irSupply icfOutputsSingle list

Overload sccp_ins_image[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Theorem sccp_nonliteral_preimage[local]:
  (!w. op <> Lit w) /\ const_subst_op vals src = op ==> src = op
Proof
  Cases_on `src` >> simp[const_subst_op_def] >>
  rpt CASE_TAC >> simp[] >> metis_tac[]
QED

Theorem sccp_operand_labels[local]:
  inst_label_refs_ok_at ShapeO2 labels i ==>
  inst_label_refs_ok_at ShapeO2 labels
    (i with inst_operands := MAP (const_subst_op vals) i.inst_operands)
Proof
  simp[inst_label_refs_ok_at_def, MEM_MAP] >> rpt strip_tac >> gvs[] >>
  `y = Label l` by metis_tac[sccp_nonliteral_preimage, operand_distinct] >>
  qpat_x_assum `!l. _` (qspec_then `l` mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >> gvs[fn_data_label_operand_def, const_subst_op_def]
QED

Theorem sccp_cert_inst_image[local]:
  walk_cert_inst ShapeO2 ctx fn s i /\ j = sccp_ins_image fn b n i /\
  inst_wf j /\ inst_shape_ok_at ShapeO2 j ==>
  walk_cert_inst ShapeO2 ctx fn s j /\
  (!v. MEM v (inst_ir_vars j) ==> MEM v (inst_ir_vars i))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_wf i` by fs[walk_cert_inst_def] >>
  mp_tac (Q.INST [`f` |-> `fn`] scfg_sccp_inst_form) >> simp[] >>
  disch_then (strip_assume_tac o CONJUNCT1) >> gvs[]
  >- (conj_tac
      >- (qpat_x_assum `walk_cert_inst _ _ _ _ _`
            (map_every assume_tac o CONJUNCTS o REWRITE_RULE [walk_cert_inst_def]) >>
          asm_simp_tac bool_ss [walk_cert_inst_def, instruction_accfupds] >>
          conj_tac >- (irule sccp_operand_labels >> simp[]) >>
          strip_tac >> qpat_x_assum `i.inst_opcode = INVOKE ==> _` mp_tac >> simp[] >>
          strip_tac >> gvs[const_subst_op_def] >> metis_tac[]) >>
      simp[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, MEM_MAP] >>
      rpt strip_tac >> simp[] >>
      `y = Var v` by metis_tac[sccp_nonliteral_preimage, operand_distinct] >> metis_tac[]) >>
  fs[walk_cert_inst_def, inst_label_refs_ok_at_def, fn_data_label_operand_def,
     inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, mk_nop_inst_def, is_param_opcode_def]
QED

Theorem o2_walk_cert_sccp:
  fn_pass_step rp (CFP_Simple VP_SCCP) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  MEM k [5; 11; 19; 40] /\ o2_fn_row_djmp_inv k fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_ssa fn /\ scfg_djmp_inv (k <= 16) fn` by fs[o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `fn_shape_ok_at ShapeO2 fn /\ wf_function fn /\ fn_inst_wf fn /\
   first_block_no_phi fn /\ first_block_no_preds fn` by fs[o1_fn_shape_at_def] >>
  drule_all_then strip_assume_tac o2_sccp_row >>
  `out.fpo_label_map = [] /\ out.fpo_supply = s /\ sccp_function fn = SOME out.fpo_function` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  qabbrev_tac `dst = out.fpo_function` >>
  `fn_labels dst = fn_labels fn` by metis_tac[scfg_sccp_labels] >>
  `!a b. fn_cfg_edge dst a b ==> fn_cfg_edge fn a b` by
    (fs[wf_function_def] >>
     metis_tac[fn_cfg_edge_iff_fn_succ, scfg_sccp_succ_subset]) >>
  `retpc_shape_ok dst /\ opaque_use_ok dst /\
    EVERY (inst_shape_ok_at ShapeO2) (fn_insts dst)` by
    fs[fn_shape_ok_at_components] >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts fn)` by
    (irule walk_cert_insts_self >> simp[]) >>
  `!j. MEM j (fn_insts dst) ==>
    ?i b n. MEM i (fn_insts fn) /\ j = sccp_ins_image fn b n i` by
    (drule scfg_sccp_blocks >> strip_tac >>
     simp[fn_insts_MEM, MEM_MAP] >> rpt strip_tac >>
     gvs[scfg_sccp_block_image, MEM_MAPi] >> metis_tac[EL_MEM]) >>
  `!j. MEM j (fn_insts dst) ==> walk_cert_inst ShapeO2 observed.cu_context fn s j /\
    ?i. MEM i (fn_insts fn) /\ (!v. MEM v (inst_ir_vars j) ==> MEM v (inst_ir_vars i))` by
    (gen_tac >> strip_tac >>
     qpat_assum `!j. MEM j (fn_insts dst) ==> _` drule >>
     disch_then (qx_choosel_then [`i`, `b`, `n`] (map_every assume_tac o CONJUNCTS)) >>
     `inst_wf j` by metis_tac[fn_insts_MEM, fn_inst_wf_def] >>
     fs[EVERY_MEM] >>
     mp_tac (Q.INST [`j` |-> `j`, `i` |-> `i`, `fn` |-> `fn`, `s` |-> `s`,
       `ctx` |-> `observed.cu_context`] sccp_cert_inst_image) >>
     impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[]) >>
     simp[] >> metis_tac[]) >>
  `!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn)` by
    (simp_tac bool_ss [fn_ir_vars_member] >> rpt strip_tac >>
     `MEM inst (fn_insts dst)` by metis_tac[fn_insts_MEM] >>
     qpat_x_assum `!j. MEM j (fn_insts dst) ==> _ /\ ?i. _` drule >> strip_tac >>
     `MEM v (inst_ir_vars i)` by (first_x_assum irule >> simp[inst_ir_vars_def]) >>
     fs[inst_ir_vars_def] >> metis_tac[fn_insts_MEM]) >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def,
    GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (dst = out.fpo_function)``))] >>
  fs[wf_function_def, EVERY_MEM] >>
  metis_tac[ssa_weak_def, ssa_form_icf_outputs_single_def]
QED
