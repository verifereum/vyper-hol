Theory o2WalkRemoveUnused
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2PassContract o1PassContract o2FnRowCheck
  o1ContractMakeSsaPtrOk unitShapeDefs o2UnitShapeDefs
  removeUnusedDefs removeUnusedProofs removeUnusedStructProofs removeUnusedCarries
  copyPhiVarOrigin icfOutputsSingle passTransform passSharedDefs
  venomWf venomInst cfgWf irSupply venomPassDispatcher unitLabelMapIdentity
  rtaSupplyProofs indexedLists pred_set list rich_list While

Theorem prune_retained_writer[local]:
  ssa_form src /\ (!j. MEM j (fn_insts dst) ==> MEM j (fn_insts src)) /\
  MEM i (fn_insts src) /\ MEM v i.inst_outputs /\
  (?j. MEM j (fn_insts dst) /\ MEM v j.inst_outputs) ==> MEM i (fn_insts dst)
Proof
  strip_tac >>
  `icf_outputs_single_def UNIV src` by simp[ssa_form_icf_outputs_single_def] >>
  `i.inst_opcode IN UNIV` by simp[] >>
  metis_tac[icf_outputs_single_def_writer]
QED

Theorem prune_copy_phi_retained[local]:
  !origin src v. copy_phi_var origin src v ==>
    !dst. ssa_form src /\ wf_ssa dst /\
      (!j. MEM j (fn_insts dst) ==> MEM j (fn_insts src)) /\
      (?j. MEM j (fn_insts dst) /\ MEM v j.inst_outputs) ==> copy_phi_var origin dst v
Proof
  Induct_on `copy_phi_var` >> rpt strip_tac >>
  rename1 `MEM i (fn_insts src)` >>
  `MEM i (fn_insts dst)` by metis_tac[prune_retained_writer]
  >- metis_tac[copy_phi_var_rules] >>
  rename1 `copy_phi_var origin src u` >>
  `?writer. MEM writer (fn_insts dst) /\ MEM u writer.inst_outputs` by
    (irule mssa_operand_has_definition >> asm_simp_tac bool_ss [] >> qexists_tac `i` >> simp[]) >>
  metis_tac[copy_phi_var_rules]
QED

Theorem prune_retpc_retained_use[local]:
  wf_ssa src /\ wf_ssa dst /\
  (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts src)) /\
  MEM i (fn_insts dst) /\ MEM (Var v) i.inst_operands ==>
  (retpc_var dst v <=> retpc_var src v)
Proof
  strip_tac >> simp_tac bool_ss [retpc_var_def] >> eq_tac >> strip_tac
  >- (drule copy_phi_var_mono >> disch_then irule >> simp[]) >>
  metis_tac[prune_copy_phi_retained, mssa_operand_has_definition, wf_ssa_def]
QED

Theorem prune_retpc_opaque[local]:
  all_reachable src /\ all_reachable dst /\ wf_ssa src /\ wf_ssa dst /\
  (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts src)) /\
  retpc_shape_ok src /\ opaque_use_ok src ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  `reachable_fn src = src /\ reachable_fn dst = dst` by
    metis_tac[mssa_reachable_fn_identity] >>
  `!v. retpc_var dst v ==> retpc_var src v` by
    (simp_tac bool_ss [retpc_var_def] >> rpt strip_tac >>
     drule copy_phi_var_mono >> disch_then irule >> simp[]) >>
  `!i v. MEM i (fn_insts dst) /\ MEM (Var v) i.inst_operands ==>
       (retpc_var dst v <=> retpc_var src v)` by metis_tac[prune_retpc_retained_use] >>
  fs[retpc_shape_ok_def, opaque_use_ok_def] >>
  rpt conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- (
    `?front x. inst.inst_operands = front ++ [Var x] /\ retpc_var src x` by metis_tac[] >>
    qexistsl_tac [`front`,`x`] >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
  metis_tac[MEM]
QED

Theorem rusp_first_no_phi[local]:
  wf_function fn /\ first_block_no_phi fn ==>
  first_block_no_phi (remove_unused_single_pass_with preserve fn)
Proof
  strip_tac >>
  `fn.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  Cases_on `fn.fn_blocks` >> gvs[] >>
  fs[first_block_no_phi_def, remove_unused_single_pass_with_def, LET_THM,
     clear_nops_function_def, function_map_transform_def, clear_nops_block_def,
     remove_unused_block_with_def, EVERY_MEM, MEM_FILTER, MEM_MAPi] >>
  rpt strip_tac >> gvs[] >>
  qspecl_then [`live_after_at (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
      h.bb_label idx (LENGTH h.bb_instructions)`, `EL idx h.bb_instructions`]
    strip_assume_tac remove_unused_inst_cases >>
  gvs[mk_nop_inst_def] >> metis_tac[EL_MEM]
QED

Theorem rusp_frame[local]:
  wf_function src /\ first_block_no_phi src /\
  dst = remove_unused_single_pass_with preserve src ==>
  wf_function dst /\ first_block_no_phi dst /\
  fn_labels dst = fn_labels src /\ fn_cfg_edge dst = fn_cfg_edge src /\
  (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts src))
Proof
  rpt strip_tac >>
  gvs[rusp_preserves_wf_function, rusp_first_no_phi, rusp_preserves_labels, rusp_cfg_edge_eq] >>
  fs[fn_insts_MEM] >> drule_all rusp_mem_inst_original >> metis_tac[]
QED

Theorem rusp_iterate_frame[local]:
  !src dst. remove_unused_iterate_with preserve src = SOME dst ==>
    wf_function src /\ first_block_no_phi src ==>
    wf_function dst /\ first_block_no_phi dst /\
    fn_labels dst = fn_labels src /\ fn_cfg_edge dst = fn_cfg_edge src /\
    (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts src))
Proof
  simp[remove_unused_iterate_with_def] >>
  ho_match_mp_tac OWHILE_IND >> simp_tac bool_ss [BETA_THM] >>
  rpt strip_tac >> metis_tac[rusp_frame]
QED

Theorem remove_unused_frame[local]:
  wf_function fn /\ first_block_no_phi fn ==>
  wf_function (remove_unused_function fn) /\ first_block_no_phi (remove_unused_function fn) /\
  fn_labels (remove_unused_function fn) = fn_labels fn /\
  fn_cfg_edge (remove_unused_function fn) = fn_cfg_edge fn /\
  (!i. MEM i (fn_insts (remove_unused_function fn)) ==> MEM i (fn_insts fn))
Proof
  simp_tac bool_ss [remove_unused_function_instance, remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with remove_unused_must_preserve_op fn` >>
  simp[] >> metis_tac[rusp_iterate_frame]
QED

Theorem o2_walk_cert_remove_unused:
  o2_fn_row k fn /\ MEM k [27;32;35;44;49;54;56] /\
  fn_pass_step rp (CFP_Simple VP_RemoveUnusedVariables) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `all_reachable fn /\ wf_ssa fn` by fs[o2_fn_row_def] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn` by fs[o1_fn_shape_at_def] >>
  `out.fpo_function = remove_unused_function fn /\ out.fpo_label_map = [] /\ out.fpo_supply = s` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  qabbrev_tac `dst = remove_unused_function fn` >>
  `wf_ssa dst /\ all_reachable dst` by
    simp[Abbr `dst`, remove_unused_preserves_wf_ssa, remove_unused_preserves_all_reachable] >>
  `wf_function dst /\ first_block_no_phi dst /\ fn_labels dst = fn_labels fn /\
   fn_cfg_edge dst = fn_cfg_edge fn /\
   (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts fn))` by
    metis_tac[remove_unused_frame] >>
  `retpc_shape_ok fn /\ opaque_use_ok fn ==> retpc_shape_ok dst /\ opaque_use_ok dst` by
    metis_tac[prune_retpc_opaque] >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts dst)` by
    (drule walk_cert_insts_self >> simp[EVERY_MEM] >> metis_tac[]) >>
  `!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn)` by
    (simp_tac bool_ss [fn_ir_vars_member] >> metis_tac[fn_insts_MEM]) >>
  `EVERY bb_well_formed dst.fn_blocks /\ fn_inst_ids_distinct dst` by
    fs[wf_function_def, EVERY_MEM] >>
  simp[walk_cert_def, GSYM fn_labels_def, ir_supply_inst_ok_def, EVERY_MEM] >>
  metis_tac[wf_ssa_def, ssa_form_icf_outputs_single_def]
QED
