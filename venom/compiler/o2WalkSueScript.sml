Theory o2WalkSue
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkLabelPositions o2WalkSueNames o2FnRowCheck o2PassContract
  o1PassContract o1ContractSueStep o1ContractMakeSsaPtrOk o2UnitShapeDefs unitShapeDefs
  singleUseExpansionDefs singleUseExpansionSupplySim
  singleUseExpansionSupplyProofs singleUseExpansionJoinUses
  venomWf venomWfProps venomInst venomState venomFnInstsProofs
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPassDispatcher venomPassSchedule
  irSupply stackPlanTypes dretDesugarDefs rtaSupplyProofs fmpStepBridge o2WalkSsaOutputs icfOutputsSingle list

Triviality sue_walk_phi_labels:
  !ops other. phi_well_formed ops /\ phi_well_formed other /\
    MAP get_label other = MAP get_label ops ==>
    MAP FST (phi_pairs other) = MAP FST (phi_pairs ops)
Proof
  ho_match_mp_tac phi_pairs_ind >>
  rw[phi_well_formed_def, phi_pairs_def] >>
  namedCases_on `other` ["", "a rest"] >> gvs[get_label_def] >>
  Cases_on `a` >> gvs[get_label_def] >>
  namedCases_on `rest` ["", "b tail"] >> gvs[phi_well_formed_def] >>
  Cases_on `b` >> gvs[phi_well_formed_def, phi_pairs_def, get_label_def]
QED

Triviality sue_walk_ordinary_shape:
  inst_shape_ok_at ShapeO2 i /\ inst_wf i /\ inst_wf j /\
  j = i with inst_operands := j.inst_operands /\ i.inst_opcode <> OFFSET /\
  MAP get_label j.inst_operands = MAP get_label i.inst_operands ==>
  inst_shape_ok_at ShapeO2 j
Proof
  strip_tac >>
  `j.inst_opcode = i.inst_opcode` by
    (qpat_assum `j = _` (mp_tac o AP_TERM ``instruction_inst_opcode``) >> simp[]) >>
  `LENGTH j.inst_operands = LENGTH i.inst_operands` by metis_tac[LENGTH_MAP] >>
  `j.inst_opcode = PHI ==>
    MAP FST (phi_pairs j.inst_operands) = MAP FST (phi_pairs i.inst_operands)` by
    (strip_tac >>
     `i.inst_opcode = PHI` by metis_tac[] >>
     mp_tac (Q.SPECL [`i.inst_operands`, `j.inst_operands`] sue_walk_phi_labels) >>
     impl_tac >- (qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `inst_wf j` mp_tac >>
                  asm_simp_tac (srw_ss()) [inst_wf_def, opcode_case_def] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `o2_label_positions_ok j = o2_label_positions_ok i` by
    (mp_tac (Q.INST [`inst` |-> `i`, `xs` |-> `j.inst_operands`] o2_label_positions_projection) >>
     impl_tac >- fs[] >>
     qpat_x_assum `j = _` (fn th =>
       disch_then (ACCEPT_TAC o PURE_ONCE_REWRITE_RULE [GSYM th]))) >>
  fs[inst_shape_ok_at_def] >> rpt strip_tac >>
  metis_tac[LENGTH_MAP, LENGTH_NIL]
QED

Triviality sue_walk_offset_retained:
  wf_function f /\ fn_inst_wf f /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (g,t) /\ MEM j (fn_insts g) /\
  j.inst_opcode = OFFSET /\ inst_wf j ==>
  MEM j (fn_insts f)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac sue_expand_function_supply_label_projection
  >- gvs[] >>
  `?v. MEM v j.inst_outputs` by
    (Cases_on `j.inst_outputs` >> gvs[inst_wf_def] >> metis_tac[MEM]) >>
  `MEM v i.inst_outputs` by metis_tac[] >>
  drule_all_then assume_tac sue_supply_output_covered >>
  mp_tac (Q.INST [`fn` |-> `f`, `fn'` |-> `g`, `s'` |-> `t`]
    sue_expand_function_supply_old_skip) >>
  fs[wf_function_def, sue_should_skip_def] >> metis_tac[]
QED

Theorem sue_expand_function_supply_inst_shape_o2:
  wf_function f /\ fn_inst_wf f /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DRET) (fn_insts f) /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts f) /\
  sue_expand_function_supply s f = (g,t) ==>
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts g)
Proof
  strip_tac >>
  drule_all_then assume_tac sue_expand_function_supply_inst_wf >>
  simp[EVERY_MEM] >> gen_tac >> strip_tac >>
  rename1 `MEM j (fn_insts g)` >>
  `inst_wf j` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  Cases_on `j.inst_opcode = OFFSET`
  >- (drule_all_then assume_tac sue_walk_offset_retained >> fs[EVERY_MEM]) >>
  drule_all_then strip_assume_tac sue_expand_function_supply_origins >>
  qpat_x_assum `!j. MEM j _ ==> _` (qspec_then `j` mp_tac) >>
  asm_rewrite_tac [] >> strip_tac
  >- (fs[inst_shape_ok_at_def, is_read0_opcode_def] >>
      simp[Once o2_label_positions_ok_def] >>
      simp[Once label_positions_ok_def, is_label_operand_def] >>
      Cases_on `op` >> fs[is_label_operand_def] >> res_tac >> gvs[]) >>
  rename1 `MEM old (fn_insts f)` >>
  `MAP get_label j.inst_operands = MAP get_label old.inst_operands` by
    (irule sue_origin_rel_label_projection >> goal_assum (drule_at Any) >>
     rpt strip_tac >> res_tac >> gvs[get_label_def]) >>
  `inst_wf (old with inst_operands := j.inst_operands)` by
    fs[inst_wf_def, dretShapeDefsTheory.parse_dret_shape_def] >>
  `inst_shape_ok_at ShapeO2 (old with inst_operands := j.inst_operands) =
   inst_shape_ok_at ShapeO2 j` by (irule inst_shape_ok_at_fields >> simp[]) >>
  mp_tac (Q.INST [`i` |-> `old`, `j` |-> `old with inst_operands := j.inst_operands`]
    sue_walk_ordinary_shape) >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[fn_inst_wf_def, fn_insts_mem_block]) >>
  simp[]
QED

Triviality sue_walk_retpc_shape:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ all_reachable f /\
  fn_inst_wf g /\ wf_ssa g /\ all_reachable g /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\ retpc_shape_ok f /\
  sue_expand_function_supply s f = (g,t) ==> retpc_shape_ok g
Proof
  strip_tac >>
  `reachable_fn f = f /\ reachable_fn g = g` by metis_tac[mssa_reachable_fn_identity] >>
  rewrite_tac[retpc_shape_ok_def] >> rpt conj_tac
  >- metis_tac[sue_supply_retpc_return_operand]
  >- metis_tac[sue_supply_retpc_phi_homogeneous]
  >- metis_tac[sue_supply_retpc_legal_definition] >>
  metis_tac[sue_supply_retpc_unique_definition]
QED

Triviality sue_walk_codecopy_label:
  MAP get_label ops = MAP get_label [dst; Label l; sz] ==>
  ?a b. ops = [a; Label l; b]
Proof
  namedCases_on `ops` ["", "a xs"] >> simp[] >>
  namedCases_on `xs` ["", "b ys"] >> simp[] >>
  namedCases_on `ys` ["", "c rest"] >> simp[] >>
  Cases_on `b` >> simp[get_label_def]
QED

Triviality sue_walk_label_refs:
  wf_function f /\ fn_inst_wf f /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (g,t) /\ fn_label_refs_ok_at ShapeO2 f /\
  MEM j (fn_insts g) /\ inst_wf j ==>
  inst_label_refs_ok_at ShapeO2 (fn_labels f) j
Proof
  strip_tac >> simp[inst_label_refs_ok_at_def] >>
  gen_tac >> strip_tac >> Cases_on `j.inst_opcode = OFFSET`
  >- (drule_all_then assume_tac sue_walk_offset_retained >>
      metis_tac[fn_label_refs_ok_at_def]) >>
  drule_all_then strip_assume_tac sue_expand_function_supply_label_projection
  >- gvs[get_label_def] >>
  rename1 `MEM i (fn_insts f)` >>
  `MEM (Label l) i.inst_operands` by metis_tac[sue_label_projection_mem] >>
  `MEM l (fn_labels f) \/ reserved_label l \/ fn_data_label_operand i l` by
    metis_tac[fn_label_refs_ok_at_def] >>
  gvs[fn_data_label_operand_def] >>
  disj2_tac >> irule sue_walk_codecopy_label >>
  qexistsl_tac [`dst`, `sz`] >> simp[]
QED

Triviality sue_walk_certificate:
  wf_ssa f /\ all_reachable f /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
  o1_fn_shape_at sh ctx f /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (out.fpo_function,out.fpo_supply) /\
  out.fpo_label_map = [] ==>
  walk_cert sh "formal_var_" ctx s f out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  qabbrev_tac `g = out.fpo_function` >>
  qabbrev_tac `t = out.fpo_supply` >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_phi f /\
   fn_invoke_ok (ctx_fn_names ctx) f /\ fn_label_refs_ok_at sh f /\ no_dret f /\
   retpc_shape_ok f /\ opaque_use_ok f /\ EVERY (inst_shape_ok_at sh) (fn_insts f) /\
   (ctx.ctx_entry = SOME f.fn_name ==> entry_fn_no_return f /\ entry_fn_no_params f) /\
   (ctx.ctx_entry <> SOME f.fn_name ==> EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts f))` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, fn_shape_ok_at_def,
      o1_fn_shape_def, fn_shape_ok_def]) >>
  qpat_x_assum `o1_fn_shape_at sh ctx f` kall_tac >>
  `EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DRET) (fn_insts f)` by
    (fs[no_dret_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all_then assume_tac sue_expand_function_supply_inst_wf >>
  `EVERY (inst_shape_ok_at sh) (fn_insts g)` by
    (Cases_on `sh` >> fs[] >>
     metis_tac[sue_expand_function_supply_inst_shape,
               sue_expand_function_supply_inst_shape_o2]) >>
  drule_all_then assume_tac sue_expand_function_supply_wf_ssa >>
  drule_all_then assume_tac sue_expand_function_supply_wf_function >>
  drule_all_then assume_tac sue_expand_function_supply_all_reachable >>
  drule_all_then assume_tac sue_expand_function_supply_cfg_edge >>
  drule_all_then assume_tac sue_expand_function_supply_labels >>
  drule_all_then assume_tac sue_supply_first_block_no_phi >>
  drule_all_then assume_tac sue_supply_fn_invoke_ok >>
  drule_all_then assume_tac sue_supply_opaque_use_ok >>
  drule_all_then assume_tac sue_walk_retpc_shape >>
  `(!i. MEM i (fn_insts g) ==>
     MEM i.inst_id (fn_ir_inst_ids f) \/ ~MEM i.inst_id s.irs_used_inst_ids) /\
    ir_supply_inst_ok t` by
    (`sue_ids_supply_ok s (fn_ir_inst_ids f) (fn_ir_inst_ids g) t` by
       (irule sue_expand_function_supply_ids_ok >>
        fs[wf_function_def, fn_inst_ids_distinct_def, ir_supply_covers_fn_def,
           list_subset_def, fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def]) >>
     fs[sue_ids_supply_ok_def] >> conj_tac
     >- (fs[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >>
         metis_tac[]) >>
     metis_tac[sue_supply_extends_inst_ok]) >>
  `EVERY (\i. i.inst_opcode <> DRET /\
     (ctx.ctx_entry = SOME f.fn_name ==>
       ~is_param_opcode i.inst_opcode /\ ~MEM i.inst_opcode [RET; RETFMP; DRET]) /\
     (ctx.ctx_entry <> SOME f.fn_name ==> ~MEM i.inst_opcode [STOP; RETURN])) (fn_insts g)` by
    (drule_at (Pat `sue_expand_function_supply _ _ = _`) sue_expand_function_supply_opcodes >>
     disch_then (qspec_then `\op. op <> DRET /\
       (ctx.ctx_entry = SOME f.fn_name ==>
         ~is_param_opcode op /\ ~MEM op [RET; RETFMP; DRET]) /\
       (ctx.ctx_entry <> SOME f.fn_name ==> ~MEM op [STOP; RETURN])` mp_tac) >>
     simp[is_param_opcode_def] >>
     Cases_on `ctx.ctx_entry = SOME f.fn_name` >>
     fs[entry_fn_no_return_def, entry_fn_no_params_def, EVERY_MEM, is_param_opcode_def] >>
     metis_tac[]) >>
  `EVERY bb_well_formed g.fn_blocks /\ fn_inst_ids_distinct g` by fs[wf_function_def, EVERY_MEM] >>
  qunabbrev_tac `g` >> qunabbrev_tac `t` >>
  conj_tac
  >- (simp_tac bool_ss [walk_cert_def, LET_THM] >>
      asm_simp_tac bool_ss [ir_supply_inst_ok_def, EVERY_MEM] >>
      conj_tac
      >- (simp[EVERY_MEM, walk_cert_inst_def] >>
          qx_gen_tac `x` >> strip_tac >>
          `inst_wf x` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
          `inst_label_refs_ok_at sh (fn_labels f) x` by
            (Cases_on `sh`
             >- (`fn_label_refs_ok out.fpo_function` by
                   (fs[] >> metis_tac[sue_supply_fn_label_refs_ok]) >>
                 fs[fn_label_refs_ok_def, inst_label_refs_ok_at_def, fn_labels_def] >> metis_tac[])
             >> metis_tac[sue_walk_label_refs]) >>
          fs[EVERY_MEM, fn_invoke_ok_def] >> metis_tac[]) >>
      conj_tac
      >- (rpt strip_tac >> drule_all_then ACCEPT_TAC sue_expand_function_supply_vars_provenance) >>
      fs[ir_supply_inst_ok_def, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[wf_ssa_def, ssa_form_icf_outputs_single_def]
QED

Theorem walk_cert_sue:
  wf_ssa f /\ all_reachable f /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
  fn_pass_step rp (CFP_Simple VP_SingleUseExpansion) observed s f out /\
  o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert sh "formal_var_" observed.cu_context s f out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s f` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `sue_expand_function_supply s f = (out.fpo_function,out.fpo_supply) /\
    out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `sue_expand_function_supply s f` >>
     simp[fn_pass_step_def] >> strip_tac >> gvs[]) >>
  irule sue_walk_certificate >> simp[]
QED

Theorem o2_walk_cert_sue:
  o2_fn_row 57 f /\
  fn_pass_step rp (CFP_Simple VP_SingleUseExpansion) observed s f out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s f out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  simp[o2_fn_row_def] >> metis_tac[walk_cert_sue]
QED
