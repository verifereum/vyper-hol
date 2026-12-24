(*
 * SUE against the O1 pass contract: the step part.
 *
 * The dispatched transform is sue_expand_function_supply, which keeps every
 * block label and inserts ASSIGN copies whose outputs and instruction ids
 * come from the supply.  So one run keeps the O1 function shape, its new
 * ids are fresh against the supply it was given, its label map is empty,
 * the supply it returns still has its used ids below its next one, and it
 * adds no ALLOCA (o1_fn_row).
 *)
Theory o1ContractSueStep
Ancestors venomInstIdsProps[qualified,ignore_grammar]
  o1PassContract singleUseExpansionSupplyProofs singleUseExpansionSupplySim singleUseExpansionDefs
  venomPassDispatcher venomWf venomWfProps venomInst unitShapeDefs fmpStepFlagTransport
  singleUseExpansionBlockSegments venomExecProps

Theorem sue_label_projection_nonlabels:
  MAP get_label xs = MAP get_label ys ==>
  (EVERY (\op. ~is_label_operand op) xs <=>
   EVERY (\op. ~is_label_operand op) ys)
Proof
  qid_spec_tac `ys` >> Induct_on `xs` >> Cases_on `ys` >>
  simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `get_label a = get_label b` >>
  Cases_on `a` >> Cases_on `b` >>
  gvs[venomStateTheory.get_label_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem sue_label_projection_mem:
  MAP get_label xs = MAP get_label ys ==>
  (MEM (Label l) xs <=> MEM (Label l) ys)
Proof
  qid_spec_tac `ys` >> Induct_on `xs` >> Cases_on `ys` >>
  simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `get_label a = get_label b` >>
  Cases_on `a` >> Cases_on `b` >>
  gvs[venomStateTheory.get_label_def] >> metis_tac[]
QED

Theorem sue_label_projection_every:
  EVERY (\op. ~is_label_operand op) ops <=>
  EVERY (\a. a = NONE) (MAP get_label ops)
Proof
  Induct_on `ops` >> simp[] >> Cases_on `h` >>
  simp[venomStateTheory.get_label_def, stackPlanTypesTheory.is_label_operand_def]
QED


Theorem sue_label_positions_projection_nf:
  label_positions_ok inst <=>
  case (inst.inst_opcode, MAP get_label inst.inst_operands) of
    (JMP, [SOME l]) => T
  | (JNZ, [a; SOME t; SOME f]) => a = NONE /\ t <> f
  | (PHI, ops) => T
  | (INVOKE, SOME l :: args) => EVERY (\a. a = NONE) args
  | (ADD, [SOME l; a]) => l = "code_end" /\ a = NONE
  | (CODECOPY, [a; SOME l; b]) => l = "runtime_begin" /\ a = NONE /\ b = NONE
  | (_, ops) => EVERY (\a. a = NONE) ops
Proof
  Cases_on `inst.inst_opcode` >>
  pure_rewrite_tac [label_positions_ok_def] >>
  pure_asm_rewrite_tac [] >>
  CONV_TAC (computeLib.RESTR_EVAL_CONV [``EVERY``, ``MAP``]) >>
  simp[GSYM sue_label_projection_every] >>
  namedCases_on `inst.inst_operands` ["", "a xs"] >>
  gvs[] >>
  Cases_on `a` >>
  gvs[venomStateTheory.get_label_def, stackPlanTypesTheory.is_label_operand_def] >>
  namedCases_on `xs` ["", "b ys"] >>
  gvs[] >>
  Cases_on `b` >>
  gvs[venomStateTheory.get_label_def, stackPlanTypesTheory.is_label_operand_def,
      GSYM sue_label_projection_every] >>
  namedCases_on `ys` ["", "operand3 zs"] >> gvs[] >>
  Cases_on `operand3` >>
  gvs[venomStateTheory.get_label_def, stackPlanTypesTheory.is_label_operand_def,
      GSYM sue_label_projection_every]
QED

Theorem sue_label_positions_projection:
  MAP get_label xs = MAP get_label inst.inst_operands ==>
  (label_positions_ok (inst with inst_operands := xs) <=> label_positions_ok inst)
Proof
  strip_tac >> rewrite_tac [sue_label_positions_projection_nf] >>
  simp[]
QED

Theorem sue_inst_shape_projection:
  inst_shape_ok inst /\
  MAP get_label xs = MAP get_label inst.inst_operands /\
  (inst.inst_opcode = PHI ==> xs = inst.inst_operands) ==>
  inst_shape_ok (inst with inst_operands := xs)
Proof
  strip_tac >>
  `LENGTH xs = LENGTH inst.inst_operands` by
    metis_tac[listTheory.LENGTH_MAP] >>
  drule sue_label_positions_projection >> strip_tac >>
  gvs[inst_shape_ok_def] >> metis_tac[listTheory.LENGTH_NIL]
QED

Theorem sue_assign_inst_shape:
  ~is_label_operand op ==>
  inst_shape_ok (instruction iid ASSIGN [op] [v] NONE NONE)
Proof
  Cases_on `op` >> EVAL_TAC
QED

Theorem sue_expand_inst_supply_inst_shape:
  inst_shape_ok inst /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY inst_shape_ok out
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def] >>
  drule_then strip_assume_tac singleUseExpansionOperandSyntaxTheory.sue_expand_inst_supply_syntax >>
  simp[] >> conj_tac
  >- (fs[listTheory.EVERY_MEM] >> rpt strip_tac >>
      first_x_assum drule >> strip_tac >> gvs[] >>
      simp[inst_shape_ok_def, label_positions_ok_def, is_read0_opcode_def,
           stackPlanTypesTheory.is_label_operand_def]) >>
  irule sue_inst_shape_projection >> simp[] >> conj_tac
  >- (drule sue_expand_inst_supply_labels >> simp[sue_operand_label_get_label]) >>
  gvs[sue_should_skip_def]
QED

Theorem sue_expand_insts_supply_inst_shape:
  !insts s outs s'.
  EVERY inst_shape_ok insts /\
  sue_expand_insts_supply dfg s insts = (outs,s') ==>
  EVERY inst_shape_ok outs
Proof
  Induct_on `insts` >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  Cases_on `sue_expand_insts_supply dfg r insts` >>
  gvs[sue_expand_insts_supply_def] >>
  metis_tac[sue_expand_inst_supply_inst_shape]
QED

Theorem sue_expand_block_supply_inst_shape:
  EVERY inst_shape_ok bb.bb_instructions /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  EVERY inst_shape_ok bb'.bb_instructions
Proof
  strip_tac >> Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_inst_shape]
QED

Theorem sue_expand_blocks_supply_inst_shape:
  !bbs s bbs' s'.
  EVERY (\bb. EVERY inst_shape_ok bb.bb_instructions) bbs /\
  sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
  EVERY (\bb. EVERY inst_shape_ok bb.bb_instructions) bbs'
Proof
  Induct_on `bbs` >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  Cases_on `sue_expand_blocks_supply dfg r bbs` >>
  gvs[sue_expand_blocks_supply_def] >>
  metis_tac[sue_expand_block_supply_inst_shape]
QED

Theorem sue_copy_inst_shape[local]:
  a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
  a.inst_outputs = [v] /\ ~is_label_operand op ==> inst_shape_ok a
Proof
  strip_tac >> simp[inst_shape_ok_def, label_positions_ok_def, is_read0_opcode_def]
QED

Theorem sue_phi_shape[local]:
  inst_shape_ok i /\ i.inst_opcode = PHI /\
  MAP FST (phi_pairs i.inst_operands) = MAP FST (phi_pairs ops) ==>
  inst_shape_ok (i with inst_operands := ops)
Proof
  strip_tac >>
  `LENGTH (phi_pairs i.inst_operands) = LENGTH (phi_pairs ops)` by
    metis_tac[listTheory.LENGTH_MAP] >>
  gvs[inst_shape_ok_def,label_positions_ok_def,is_read0_opcode_def]
QED

Theorem sue_block_segment_inst_shape[local]:
  inst_shape_ok i /\ (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands) /\
  sue_block_seg_rel dfg s fn' i seg ==> EVERY inst_shape_ok seg
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_block_seg_phi >> strip_tac >> simp[] >>
      irule sue_phi_shape >> simp[] >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >>
      irule sue_phi_pair_labels >>
      fs[] >> qpat_x_assum `phi_well_formed _ ==> _` (drule_then strip_assume_tac) >>
      goal_assum (drule_at Any) >> PairCases >> PairCases >> simp[]) >>
  fs[sue_block_seg_rel_def] >> rpt strip_tac >>
  drule_all sue_expand_inst_supply_inst_shape >> strip_tac >>
  `out <> []` by metis_tac[sue_expand_inst_supply_nonempty] >>
  `EVERY inst_shape_ok (FRONT out) /\ inst_shape_ok (LAST out)` by
    metis_tac[listTheory.APPEND_FRONT_LAST,listTheory.EVERY_APPEND,listTheory.EVERY_DEF] >>
  simp[] >> rw[listTheory.EVERY_MEM] >>
  irule sue_copy_inst_shape >>
  fs[listTheory.EVERY_MEM] >> metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem sue_stage_lookup_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM bb' fn'.fn_blocks ==>
  ?bb segs. MEM bb fn.fn_blocks /\ bb' = bb with bb_instructions := FLAT segs /\
    LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions segs
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn'.fn_blocks)` by
    (drule sue_expand_function_supply_labels >> strip_tac >>
     gvs[wf_function_def,fn_labels_def]) >>
  `lookup_block bb'.bb_label fn'.fn_blocks = SOME bb'` by
    metis_tac[venomExecPropsTheory.MEM_lookup_block] >>
  drule_all sue_function_lookup_ready_back >> strip_tac >>
  metis_tac[lookup_block_MEM]
QED

Theorem sue_expand_function_supply_inst_shape:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  EVERY inst_shape_ok (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  EVERY inst_shape_ok (fn_insts fn')
Proof
  strip_tac >> simp[fn_insts_def,listTheory.EVERY_MEM,MEM_fn_insts_blocks_iff] >>
  rpt strip_tac >>
  drule_all sue_stage_lookup_back >> strip_tac >> gvs[] >>
  fs[listTheory.MEM_FLAT] >>
  drule_all listTheory.LIST_REL_MEM_IMP_R >> strip_tac >>
  `MEM x (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  `inst_shape_ok x` by fs[listTheory.EVERY_MEM] >>
  rename1 `MEM e segment` >>
  `EVERY inst_shape_ok segment` by metis_tac[sue_block_segment_inst_shape,
                                      singleUseExpansionJoinUsesTheory.sue_fn_inst_wf_phi] >>
  fs[listTheory.EVERY_MEM]
QED

Theorem sue_label_projection_head:
  MAP get_label xs = SOME l :: rest ==>
  ?tail. xs = Label l :: tail
Proof
  Cases_on `xs` >> simp[] >> Cases_on `h` >>
  simp[venomStateTheory.get_label_def]
QED

Theorem sue_supply_fn_invoke_ok:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn_invoke_ok names fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_invoke_ok names fn'
Proof
  strip_tac >> simp[fn_invoke_ok_def] >> rpt strip_tac >>
  drule_all sue_expand_function_supply_label_projection >>
  strip_tac >> gvs[] >>
  `?lbl rest. i.inst_operands = Label lbl :: rest /\ MEM lbl names` by
    metis_tac[fn_invoke_ok_def] >>
  gvs[venomStateTheory.get_label_def] >>
  drule sue_label_projection_head >> strip_tac >> simp[]
QED

Theorem sue_supply_fn_label_refs_ok:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn_label_refs_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_label_refs_ok fn'
Proof
  strip_tac >>
  drule_then assume_tac sue_expand_function_supply_labels >>
  simp[fn_label_refs_ok_def,fn_labels_def] >> rpt strip_tac >>
  drule_all sue_expand_function_supply_label_projection >> strip_tac
  >- gvs[venomStateTheory.get_label_def] >>
  drule sue_label_projection_mem >> disch_then (qspec_then `l` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `fn_label_refs_ok fn` mp_tac >>
  simp[fn_label_refs_ok_def,fn_labels_def] >>
  disch_then (qspecl_then [`i`,`l`] mp_tac) >> fs[]
QED

Theorem sue_supply_first_block_no_preds:
  wf_function fn /\ first_block_no_preds fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  first_block_no_preds fn'
Proof
  strip_tac >>
  `fn.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  drule sue_expand_function_supply_labels >> strip_tac >>
  `(HD fn'.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >> gvs[]) >>
  simp[first_block_no_preds_def,listTheory.EVERY_MEM] >> rpt strip_tac >>
  drule_all sue_function_syntax_member_back >> strip_tac >>
  drule_then assume_tac sue_segs_syntax_bb_succs >>
  gvs[first_block_no_preds_def,listTheory.EVERY_MEM]
QED

Theorem sue_supply_first_block_no_phi:
  wf_function fn /\ first_block_no_phi fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  first_block_no_phi fn'
Proof
  strip_tac >>
  `fn.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  drule sue_expand_function_supply_labels >> strip_tac >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >> gvs[] >>
  simp[first_block_no_phi_def] >>
  `lookup_block h.bb_label fn.fn_blocks = SOME h` by simp[lookup_block_def,listTheory.FIND_thm] >>
  drule_all sue_function_lookup_syntax >> strip_tac >>
  gvs[lookup_block_def,listTheory.FIND_thm] >>
  ho_match_mp_tac sue_segs_syntax_opcodes >>
  qexists_tac `h.bb_instructions` >> gvs[first_block_no_phi_def]
QED

Theorem sue_supply_entry_fn_no_return:
  entry_fn_no_return fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  entry_fn_no_return fn'
Proof
  strip_tac >>
  drule_at (Pat `sue_expand_function_supply _ _ = _`)
    sue_expand_function_supply_opcodes >>
  disch_then (qspec_then `\op. ~MEM op [RET; RETFMP; DRET]` mp_tac) >>
  gvs[entry_fn_no_return_def]
QED

Theorem sue_supply_entry_fn_no_params:
  entry_fn_no_params fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  entry_fn_no_params fn'
Proof
  strip_tac >>
  drule_at (Pat `sue_expand_function_supply _ _ = _`)
    sue_expand_function_supply_opcodes >>
  disch_then (qspec_then `\op. ~is_param_opcode op` mp_tac) >>
  gvs[entry_fn_no_params_def, is_param_opcode_def]
QED

Theorem sue_map_unique_head:
  MAP f xs = y::rest /\ f x = y /\ MEM x xs /\ ~MEM y rest ==>
  ?tail. xs = x::tail /\ ~MEM x tail
Proof
  Cases_on `xs` >> simp[] >> rpt strip_tac >> gvs[] >>
  gvs[listTheory.MEM_MAP] >> metis_tac[]
QED

Theorem sue_map_unique_last:
  MAP f xs = front ++ [y] /\ f x = y /\ MEM x xs /\ ~MEM y front ==>
  ?prefix. xs = prefix ++ [x] /\ ~MEM x prefix
Proof
  strip_tac >>
  `MAP f (REVERSE xs) = y::REVERSE front` by
    metis_tac[listTheory.MAP_REVERSE, listTheory.REVERSE_APPEND,
              listTheory.REVERSE_DEF, listTheory.APPEND] >>
  `?tail. REVERSE xs = x::tail /\ ~MEM x tail` by
    (irule sue_map_unique_head >> simp[] >>
     qexistsl_tac [`f`, `REVERSE front`] >> simp[]) >>
  qexists_tac `REVERSE tail` >>
  metis_tac[listTheory.REVERSE_REVERSE, listTheory.REVERSE_DEF,
            listTheory.MEM_REVERSE]
QED

Theorem sue_projection_gas_use:
  j.inst_opcode = i.inst_opcode /\
  MAP (\op. case op of Var w => project w | other => other)
    j.inst_operands = i.inst_operands /\
  project x = Var y /\ MEM (Var x) j.inst_operands /\ gas_use_ok i y ==>
  gas_use_ok j x
Proof
  simp[gas_use_ok_def] >> rpt strip_tac >> gvs[] >>
  drule sue_map_unique_head >> simp[] >>
  disch_then drule_all >> strip_tac >> metis_tac[]
QED

Theorem sue_projection_retpc_use:
  j.inst_opcode = i.inst_opcode /\
  MAP (\op. case op of Var w => project w | other => other)
    j.inst_operands = i.inst_operands /\
  project x = Var y /\ MEM (Var x) j.inst_operands /\ retpc_use_ok i y ==>
  retpc_use_ok j x
Proof
  simp[retpc_use_ok_def] >> rpt strip_tac >> gvs[] >>
  drule sue_map_unique_last >> simp[] >>
  disch_then drule_all >> strip_tac >> metis_tac[]
QED

Theorem sue_projection_copy_phi_var:
  !origin target x. copy_phi_var origin target x ==>
  !source project.
    origin <> ASSIGN /\
    (!j. MEM j (fn_insts target) ==>
      (j.inst_opcode = ASSIGN /\ ?v. j.inst_outputs = [v] /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = [project v]) \/
      (?i. MEM i (fn_insts source) /\ j.inst_opcode = i.inst_opcode /\
        j.inst_outputs = i.inst_outputs /\
        (!v. MEM v i.inst_outputs ==> project v = Var v) /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = i.inst_operands)) ==>
    ?y. project x = Var y /\ copy_phi_var origin source y
Proof
  Induct_on `copy_phi_var` >> rpt strip_tac
  >- (qpat_x_assum `!j. MEM j (fn_insts target) ==> _` drule >>
      strip_tac >> gvs[] >> metis_tac[copy_phi_var_rules])
  >- (qpat_x_assum `!source project. _` drule_all >> strip_tac >>
      qpat_x_assum `!j. MEM j (fn_insts target) ==> _` drule >>
      strip_tac >> gvs[] >> metis_tac[copy_phi_var_rules]) >>
  qpat_x_assum `!source project. _` drule_all >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts target) ==> _` drule >>
  strip_tac >> gvs[] >>
  `MEM (Var y) i.inst_operands` by
    (qpat_x_assum `MAP _ _ = _` (SUBST1_TAC o SYM) >>
     simp[listTheory.MEM_MAP] >> qexists_tac `Var x'` >> simp[]) >>
  metis_tac[copy_phi_var_rules]
QED

Theorem sue_projection_opaque_use_ok:
  (!j. MEM j (fn_insts target) ==>
    (j.inst_opcode = ASSIGN /\ ?v. j.inst_outputs = [v] /\
      MAP (\op. case op of Var w => project w | other => other)
        j.inst_operands = [project v]) \/
    (?i. MEM i (fn_insts source) /\ j.inst_opcode = i.inst_opcode /\
      j.inst_outputs = i.inst_outputs /\
      (!v. MEM v i.inst_outputs ==> project v = Var v) /\
      MAP (\op. case op of Var w => project w | other => other)
        j.inst_operands = i.inst_operands)) /\ opaque_use_ok source ==>
  opaque_use_ok target
Proof
  strip_tac >>
  `!x. gas_var target x ==> ?y. project x = Var y /\ gas_var source y` by
    (simp[gas_var_def] >> rpt strip_tac >>
     drule sue_projection_copy_phi_var >>
     disch_then (qspecl_then [`source`, `project`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!x. retpc_var target x ==> ?y. project x = Var y /\ retpc_var source y` by
    (simp[retpc_var_def] >> rpt strip_tac >>
     drule sue_projection_copy_phi_var >>
     disch_then (qspecl_then [`source`, `project`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  simp[opaque_use_ok_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts target) ==> _` drule >> strip_tac
  >- simp[gas_use_ok_def, retpc_use_ok_def] >>
  `!z y. MEM (Var z) inst.inst_operands /\ project z = Var y ==>
    MEM (Var y) i.inst_operands` by
    (rpt strip_tac >> qpat_x_assum `MAP _ _ = _` (SUBST1_TAC o SYM) >>
     simp[listTheory.MEM_MAP] >> qexists_tac `Var z` >> simp[]) >>
  metis_tac[sue_projection_retpc_use, opaque_use_ok_retpc_use]
QED


Theorem sue_supply_opaque_use_ok:
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ opaque_use_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==> opaque_use_ok fn'
Proof
  strip_tac >> drule_all sue_expand_function_supply_projection >> strip_tac >>
  irule sue_projection_opaque_use_ok >> goal_assum (drule_at Any) >> simp[]
QED

Theorem sue_label_projection_single_label:
  MAP get_label xs = [SOME l] <=> xs = [Label l]
Proof
  Cases_on `xs` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[venomStateTheory.get_label_def, EQ_SYM_EQ]
QED

Theorem sue_expand_blocks_supply_revert_path:
  !n bbs s bbs' s' l.
  sue_expand_blocks_supply dfg s bbs = (bbs',s') /\
  revert_path bbs n l ==> revert_path bbs' n l
Proof
  Induct_on `n` >- simp[revert_path_def] >>
  rpt gen_tac >> simp[revert_path_def] >>
  strip_tac >> gnvs[listTheory.EXISTS_MEM] >>
  qpat_x_assum `?bb. _` (qx_choose_then `bb`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  drule_all sue_expand_blocks_supply_member_forward >> strip_tac >>
  drule sue_expand_block_supply_label >> strip_tac >>
  drule_all sue_expand_block_supply_last >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE) bb'.bb_instructions` by
    (drule_at (Pat `sue_expand_block_supply _ _ _ = _`)
       sue_expand_block_supply_opcodes >>
     disch_then (qspec_then `\opc. opc <> INVOKE` mp_tac) >> simp[]) >>
  simp[listTheory.EXISTS_MEM] >> qexists_tac `bb'` >> simp[] >>
  Cases_on `(LAST bb.bb_instructions).inst_opcode = REVERT`
  >- gvs[] >>
  gvs[] >>
  Cases_on `(LAST bb.bb_instructions).inst_operands` >> gvs[] >>
  Cases_on `h` >> gvs[] >> Cases_on `t` >> gvs[] >>
  Cases_on `x0` >> gvs[venomStateTheory.get_label_def] >> metis_tac[]
QED

Theorem sue_copy_prefix_flags[local]:
  !assigns vs tail.
  EVERY (\a. a.inst_opcode = ASSIGN /\
    ?op v. a.inst_operands = [op] /\ a.inst_outputs = [v]) assigns /\
  ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) assigns)) /\
  (!v. MEM v (FLAT (MAP (\a. a.inst_outputs) assigns)) ==> ~MEM v vs) /\
  flag_path bbs
    (FLAT (MAP (\a. a.inst_outputs)
      (FILTER (\a. ?u. a.inst_operands = [Var u] /\ MEM u vs) assigns)) ++ vs) tail ==>
  flag_path bbs vs (assigns ++ tail)
Proof
  Induct_on `assigns` >> rpt gen_tac
  >- simp[] >>
  strip_tac >>
  gvs[listTheory.ALL_DISTINCT_APPEND] >>
  `FILTER (\x. x <> v) vs = vs` by
    (simp[listTheory.FILTER_EQ_ID, listTheory.EVERY_MEM] >> metis_tac[]) >>
  simp[Once flag_path_def, venomEffectsTheory.write_effects_def] >>
  disj2_tac >> Cases_on `op` >> gvs[] >>
  Cases_on `MEM s vs` >> gvs[] >>
  first_x_assum irule >> conj_tac >- (simp[] >> metis_tac[]) >>
  irule flag_path_mono >> goal_assum (drule_at Any) >>
  simp[listTheory.MEM_FLAT, listTheory.MEM_MAP,
       listTheory.MEM_FILTER] >> metis_tac[]
QED

Theorem sue_expand_ops_supply_flags:
  ir_supply_inst_ok s /\ ops = DROP k inst.inst_operands /\
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') /\
  EVERY (\v. MEM v s.irs_used_vars) vs /\
  (!v. MEM v vs ==> MEM v ws) ==>
  ?zs. zs = FLAT (MAP (\a. a.inst_outputs)
          (FILTER (\a. ?u. a.inst_operands = [Var u] /\ MEM u vs) assigns)) ++ vs /\
    (!v. MEM v vs ==> MEM v zs) /\
    LIST_REL (\op op'. !v. op = Var v /\ MEM v vs ==>
      ?w. op' = Var w /\ MEM w zs) ops new_ops /\
    (!tail. flag_path bbs zs tail ==> flag_path bbs ws (assigns ++ tail))
Proof
  strip_tac >> drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  drule_all sue_expand_ops_supply_copies >> strip_tac >>
  drule_all sue_expand_ops_supply_provenance >> strip_tac >>
  qabbrev_tac `endpoint = FLAT (MAP (\a. a.inst_outputs)
    (FILTER (\a. ?u. a.inst_operands = [Var u] /\ MEM u vs) assigns)) ++ vs` >>
  qexists_tac `endpoint` >> simp[] >>
  conj_tac >- simp[Abbr `endpoint`] >>
  conj_tac
  >- (irule listTheory.LIST_REL_mono >> gvs[] >> goal_assum (drule_at Any) >>
      rpt strip_tac >> gvs[] >>
      simp[Abbr `endpoint`, listTheory.MEM_FLAT, listTheory.MEM_MAP,
           listTheory.MEM_FILTER] >> metis_tac[listTheory.MEM]) >>
  rpt strip_tac >> irule flag_path_mono >>
  qexists_tac `vs` >> simp[] >>
  irule sue_copy_prefix_flags >>
  gvs[Abbr `endpoint`, listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_flag_fails_transport[local]:
  LENGTH bbs = LENGTH bbs' /\
  (!n l. revert_path bbs n l ==> revert_path bbs' n l) /\
  MAP get_label ops = MAP get_label inst.inst_operands /\
  LIST_REL (\op op'. !v. op = Var v /\ MEM v vs ==>
    ?w. op' = Var w /\ MEM w zs) inst.inst_operands ops /\
  flag_fails bbs vs inst ==>
  flag_fails bbs' zs (inst with inst_operands := ops)
Proof
  strip_tac >> Cases_on `inst.inst_opcode` >> gvs[flag_fails_def]
  >- (Cases_on `inst.inst_operands` >> gvs[] >>
      Cases_on `h` >> gvs[] >> Cases_on `t` >> gvs[] >>
      Cases_on `op'` >> gvs[venomStateTheory.get_label_def] >> metis_tac[])
  >- (Cases_on `inst.inst_operands` >> gvs[] >>
      Cases_on `h` >> gvs[] >> Cases_on `t` >> gvs[] >>
      Cases_on `h` >> gvs[] >> Cases_on `t'` >> gvs[] >>
      Cases_on `h` >> gvs[] >> Cases_on `t` >> gvs[] >>
      Cases_on `op''` >> gvs[venomStateTheory.get_label_def] >>
      rename1 `get_label failop = SOME _` >>
      Cases_on `failop` >> gvs[venomStateTheory.get_label_def] >> metis_tac[]) >>
  Cases_on `inst.inst_operands` >> gvs[] >>
  Cases_on `h` >> gvs[] >> Cases_on `t` >> gvs[]
QED

Theorem sue_flag_instruction_transport[local]:
  LENGTH bbs = LENGTH bbs' /\
  (!n l. revert_path bbs n l ==> revert_path bbs' n l) /\
  MAP get_label ops = MAP get_label inst.inst_operands /\
  LIST_REL (\op op'. !v. op = Var v /\ MEM v vs ==>
    ?w. op' = Var w /\ MEM w zs) inst.inst_operands ops /\
  (!v. MEM v vs ==> MEM v zs) /\
  (!xs ys. (!v. MEM v xs ==> MEM v (inst.inst_outputs ++ vs)) /\
    (!v. MEM v xs ==> MEM v ys) /\ flag_path bbs xs tail ==>
    flag_path bbs' ys tail') /\
  flag_path bbs vs (inst :: tail) ==>
  flag_path bbs' zs ((inst with inst_operands := ops) :: tail')
Proof
  strip_tac >>
  qpat_x_assum `flag_path bbs vs _` mp_tac >>
  simp[Once flag_path_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  simp[Once flag_path_def] >> disch_then DISJ_CASES_TAC
  >- (disj1_tac >> irule sue_flag_fails_transport >> metis_tac[]) >>
  disj2_tac >> first_x_assum irule >>
  goal_assum (drule_at Any) >>
  qpat_x_assum `flag_path _ _ _` kall_tac >>
  Cases_on `write_effects inst.inst_opcode = empty_effects`
  >- (simp[] >> Cases_on `inst.inst_opcode = ASSIGN`
      >- (gvs[] >> Cases_on `inst.inst_operands`
          >- (gvs[listTheory.MEM_FILTER] >> metis_tac[]) >>
          Cases_on `t`
          >- (Cases_on `h` >> gvs[listTheory.MEM_FILTER] >>
              Cases_on `x0` >> gvs[listTheory.MEM_FILTER] >>
              rpt IF_CASES_TAC >> simp[listTheory.MEM_FILTER] >> metis_tac[]) >>
          gvs[] >> Cases_on `h` >> Cases_on `op'` >>
          gvs[listTheory.MEM_FILTER] >> metis_tac[]) >>
      Cases_on `inst.inst_opcode` >> gvs[listTheory.MEM_FILTER] >> metis_tac[]) >>
  simp[]
QED

Theorem sue_expand_inst_supply_flags:
  ir_supply_inst_ok s /\
  sue_expand_inst_supply dfg s inst = (out,s') /\
  EVERY (\v. MEM v s.irs_used_vars) (inst.inst_outputs ++ vs) /\
  (!v. MEM v vs ==> MEM v ws) /\
  LENGTH bbs = LENGTH bbs' /\
  (!n l. revert_path bbs n l ==> revert_path bbs' n l) /\
  (!xs ys. ir_supply_inst_ok s' /\
    EVERY (\v. MEM v s'.irs_used_vars) xs /\
    (!v. MEM v xs ==> MEM v ys) /\ flag_path bbs xs tail ==>
    flag_path bbs' ys tail') /\
  flag_path bbs vs (inst :: tail) ==>
  flag_path bbs' ws (out ++ tail')
Proof
  strip_tac >>
  drule_all sue_expand_inst_supply_extends >> strip_tac >>
  `ir_supply_inst_ok s' /\
   (!v. MEM v s.irs_used_vars ==> MEM v s'.irs_used_vars)` by
    gvs[sue_supply_extends_def] >>
  Cases_on `sue_should_skip inst.inst_opcode`
  >- (gvs[sue_expand_inst_supply_def] >>
      irule (SRULE [] (Q.INST [`ops` |-> `inst.inst_operands`]
        sue_flag_instruction_transport)) >>
      goal_assum (drule_at Any) >> simp[listTheory.LIST_REL_refl] >>
      rpt strip_tac >> first_x_assum irule >>
      goal_assum (drule_at Any) >>
      gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  drule_then assume_tac sue_expand_inst_supply_labels >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (assigns,new_ops,s1)` >>
  gvs[sue_expand_inst_supply_def] >>
  `stored = DROP 0 (inst with inst_operands := stored).inst_operands` by simp[] >>
  drule_all sue_expand_ops_supply_flags >>
  disch_then (qspec_then `bbs'` strip_assume_tac) >>
  `LENGTH inst.inst_operands = LENGTH new_ops` by
    (drule listTheory.LIST_REL_LENGTH >> simp[Abbr `stored`,python_stack_operands_def]) >>
  qpat_x_assum `LIST_REL _ stored new_ops` mp_tac >>
  simp[Abbr `stored`,sue_stack_operands_rel] >> strip_tac >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  first_x_assum irule >>
  irule sue_flag_instruction_transport >>
  conj_tac >- fs[sue_operand_label_get_label] >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> first_x_assum irule >>
  goal_assum (drule_at Any) >>
  gvs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_insts_supply_flags:
  !insts s out s' vs ws.
  ir_supply_inst_ok s /\
  sue_expand_insts_supply dfg s insts = (out,s') /\
  EVERY (\i. EVERY (\v. MEM v s.irs_used_vars) i.inst_outputs) insts /\
  EVERY (\v. MEM v s.irs_used_vars) vs /\
  (!v. MEM v vs ==> MEM v ws) /\
  LENGTH bbs = LENGTH bbs' /\
  (!n l. revert_path bbs n l ==> revert_path bbs' n l) /\
  flag_path bbs vs insts ==>
  flag_path bbs' ws out
Proof
  Induct >- simp[flag_path_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  gvs[sue_expand_insts_supply_def] >>
  drule_all sue_expand_inst_supply_extends >> strip_tac >>
  drule sue_supply_extends_members >> strip_tac >>
  irule sue_expand_inst_supply_flags >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> first_x_assum irule >>
  goal_assum (drule_at Any) >>
  gvs[listTheory.EVERY_MEM] >> metis_tac[]
QED


Theorem sue_stage_segment_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM bb fn.fn_blocks ==>
  ?segs. MEM (bb with bb_instructions := FLAT segs) fn'.fn_blocks /\
    LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions segs
Proof
  strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def,fn_labels_def]) >>
  drule_all sue_expand_function_supply_lookup >> strip_tac >>
  metis_tac[lookup_block_MEM]
QED

Definition sue_stage_copy_def:
  sue_stage_copy fn op nop <=> nop = op \/
    ?a v. MEM a (fn_insts fn) /\ a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v] /\ nop = Var v
End

Theorem sue_stage_front_mem[local]:
  MEM a (FRONT xs) ==> MEM a xs
Proof
  Cases_on `xs` using listTheory.SNOC_CASES >>
  simp[listTheory.SNOC_APPEND,rich_listTheory.FRONT_APPEND_NOT_NIL]
QED

Theorem sue_stage_prefix_mem[local]:
  MEM a (FRONT seg) /\ MEM seg segs /\
  MEM (bb with bb_instructions := FLAT segs) fn.fn_blocks ==>
  MEM a (fn_insts fn)
Proof
  strip_tac >>
  irule venomFnInstsProofsTheory.MEM_fn_insts >>
  goal_assum (drule_at Any) >> simp[listTheory.MEM_FLAT] >>
  qexists_tac `seg` >> conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `seg` >- fs[] >> drule_then ACCEPT_TAC rich_listTheory.MEM_FRONT
QED

Theorem sue_stage_phi_var_copies[local]:
  i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
  sue_block_seg_rel dfg s fn' i seg ==>
  LIST_REL (\op nop. sue_stage_copy fn' op nop /\
    (op <> nop ==> ?w. op = Var w)) i.inst_operands (LAST seg).inst_operands
Proof
  strip_tac >> drule_all sue_block_seg_phi >> strip_tac >>
  qpat_x_assum `phi_well_formed _ ==> _` (drule_then strip_assume_tac) >>
  simp[] >> irule sue_phi_pair_list_rel >> simp[sue_stage_copy_def] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  PairCases >> PairCases >> simp[] >> rpt strip_tac >> gvs[] >>
  disj2_tac >> qexists_tac `a` >> simp[] >>
  irule fragExecTheory.lookup_block_fn_insts >> goal_assum (drule_at Any) >>
  drule_then ACCEPT_TAC sue_stage_front_mem
QED

Theorem sue_stage_phi_copies[local]:
  i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
  sue_block_seg_rel dfg s fn' i seg ==>
  LIST_REL (sue_stage_copy fn') i.inst_operands (LAST seg).inst_operands
Proof
  strip_tac >> drule_all sue_stage_phi_var_copies >> strip_tac >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]
QED

Theorem sue_stage_last_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM i (fn_insts fn) ==>
  ?j. MEM j (fn_insts fn') /\ j.inst_opcode = i.inst_opcode /\
      j.inst_outputs = i.inst_outputs /\
      LIST_REL (sue_stage_copy fn') i.inst_operands j.inst_operands
Proof
  strip_tac >> drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  drule_all sue_stage_segment_forward >> strip_tac >>
  drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  qexists_tac `LAST y` >> simp[] >> conj_tac
  >- (irule venomFnInstsProofsTheory.MEM_fn_insts >>
      goal_assum (drule_at Any) >> simp[listTheory.MEM_FLAT] >>
      metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]) >>
  Cases_on `i.inst_opcode = PHI`
  >- (irule sue_stage_phi_copies >> goal_assum (drule_at Any) >>
      metis_tac[singleUseExpansionJoinUsesTheory.sue_fn_inst_wf_phi]) >>
  drule_all sue_block_seg_operand_provenance >> strip_tac >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[sue_stage_copy_def] >> metis_tac[sue_stage_prefix_mem]
QED

Theorem sue_stage_copy_var[local]:
  copy_phi_var origin fn w /\ sue_stage_copy fn (Var w) op ==>
  ?v. op = Var v /\ copy_phi_var origin fn v
Proof
  rw[sue_stage_copy_def] >> metis_tac[copy_phi_var_assign,listTheory.MEM]
QED

Theorem sue_supply_copy_phi_var_forward:
  !origin fn x. copy_phi_var origin fn x ==>
  !s fn' s'. wf_function fn /\ fn_inst_wf fn /\
    ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
    sue_expand_function_supply s fn = (fn',s') ==>
    copy_phi_var origin fn' x
Proof
  Induct_on `copy_phi_var` >> rpt strip_tac >>
  drule_all sue_stage_last_forward >> strip_tac >> gvs[]
  >- metis_tac[copy_phi_var_seed]
  >- (first_x_assum (drule_all_then assume_tac) >>
      drule_all sue_stage_copy_var >> strip_tac >>
      metis_tac[copy_phi_var_assign]) >>
  first_x_assum (drule_all_then assume_tac) >>
  drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >>
  drule_all sue_stage_copy_var >> strip_tac >> metis_tac[copy_phi_var_phi]
QED

Theorem sue_supply_copy_phi_var_backward:
  !origin target x. copy_phi_var origin target x ==>
  !s source s'. origin <> ASSIGN /\ wf_function source /\ fn_inst_wf source /\
    ir_supply_inst_ok s /\ ir_supply_covers_fn s source /\
    sue_expand_function_supply s source = (target,s') /\
    MEM x s.irs_used_vars ==> copy_phi_var origin source x
Proof
  rpt strip_tac >> drule_all sue_expand_function_supply_projection_identity >>
  strip_tac >>
  drule sue_projection_copy_phi_var >>
  disch_then (qspecl_then [`source`,`project`] mp_tac) >>
  (impl_tac >- (conj_tac >- simp[] >> rpt strip_tac >> first_x_assum drule >> metis_tac[])) >>
  simp[]
QED

Theorem sue_supply_reachable_preds:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  reachable_preds fn' lbl = reachable_preds fn lbl
Proof
  strip_tac >>
  drule_all sue_expand_function_supply_cfg_edge >> strip_tac >>
  drule_all sue_expand_function_supply_reachable >> strip_tac >>
  drule_then assume_tac sue_expand_function_supply_labels >>
  simp[reachable_preds_def]
QED

Theorem sue_supply_reachable_inst:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  reachable_inst fn' lbl i = reachable_inst fn lbl i
Proof
  strip_tac >> drule_all sue_supply_reachable_preds >>
  disch_then (qspec_then `lbl` assume_tac) >> simp[reachable_inst_def]
QED

Theorem sue_related_filter[local]:
  (!x y. R x y ==> (P x <=> Q y)) /\
  (!x y. R x y /\ P x ==> rel x y) ==>
  !xs ys. LIST_REL R xs ys ==> LIST_REL rel (FILTER P xs) (FILTER Q ys)
Proof
  strip_tac >> Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  rename1 `R x y` >> `P x <=> Q y` by metis_tac[] >>
  Cases_on `Q y` >> fs[] >> metis_tac[]
QED

Theorem sue_stage_reachable_phi_copies[local]:
  i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
  sue_block_seg_rel dfg s fn' i seg ==>
  LIST_REL (sue_stage_copy (reachable_fn fn'))
    (filter_phi_ops (reachable_preds fn' lbl) i.inst_operands)
    (reachable_inst fn' lbl (LAST seg)).inst_operands
Proof
  strip_tac >> drule_all sue_block_seg_phi >> strip_tac >>
  qpat_x_assum `phi_well_formed _ ==> _` (drule_then strip_assume_tac) >>
  simp[reachable_inst_def] >> irule sue_phi_pair_list_rel >>
  simp[simplifyCfgShapeTheory.filter_phi_ops_well_formed, sue_stage_copy_def,
       simplifyCfgPhiRepairTheory.filter_phi_ops_pairs] >>
  irule sue_related_filter >> goal_assum (drule_at Any) >> simp[] >>
  conj_tac
  >- (PairCases >> PairCases >> simp[]) >>
  PairCases >> PairCases >> simp[] >> rpt strip_tac >> gvs[] >>
  disj2_tac >> qexists_tac `a` >> simp[] >>
  irule reachable_fn_mem_inst >>
  rename1 `lookup_block pred fn'.fn_blocks = SOME sbb` >>
  `MEM sbb fn'.fn_blocks /\ sbb.bb_label = pred` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  simp[] >> qexists_tac `sbb` >> simp[] >> conj_tac
  >- metis_tac[sue_stage_front_mem] >>
  fs[reachable_preds_def, listTheory.MEM_FILTER]
QED

Theorem sue_stage_skip_last[local]:
  i.inst_opcode <> PHI /\ sue_should_skip i.inst_opcode /\
  sue_block_seg_rel dfg s fn' i seg ==> LAST seg = i
Proof
  rw[sue_block_seg_rel_def,sue_expand_inst_supply_def] >> gvs[]
QED

Theorem sue_stage_ordinary_segment[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM i (fn_insts (reachable_fn fn)) /\
  i.inst_opcode <> PHI ==>
  ?seg. sue_block_seg_rel (dfg_build_function fn) s fn' i seg /\
    !j. MEM j seg /\ j.inst_opcode <> PHI ==> MEM j (fn_insts (reachable_fn fn'))
Proof
  strip_tac >> drule_all sue_expand_function_supply_reachable >> strip_tac >>
  fs[MEM_reachable_fn_insts] >>
  `i'.inst_opcode <> PHI` by metis_tac[reachable_inst_fields] >>
  gvs[reachable_inst_def] >>
  drule_all sue_stage_segment_forward >> strip_tac >>
  drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >>
  qexists_tac `y` >> simp[] >> rpt strip_tac >>
  qexistsl_tac [`bb with bb_instructions := FLAT segs`,`j`] >>
  simp[listTheory.MEM_FLAT] >> metis_tac[]
QED

Theorem sue_stage_prefix_fresh[local]:
  ir_supply_inst_ok s /\ sue_block_seg_rel dfg s fn' i seg /\
  MEM a (FRONT seg) ==> a.inst_opcode = ASSIGN /\
    !v. MEM v a.inst_outputs ==> ~MEM v s.irs_used_vars
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- gvs[sue_block_seg_rel_def] >>
  gvs[sue_block_seg_rel_def,rich_listTheory.FRONT_APPEND_NOT_NIL] >>
  `ir_supply_inst_ok si` by fs[sue_supply_extends_def] >>
  drule_all sue_expand_inst_supply_segment >> strip_tac >>
  gvs[rich_listTheory.FRONT_APPEND_NOT_NIL,listTheory.EVERY_MEM] >>
  rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  `MEM v (FLAT (MAP (\a. a.inst_outputs) assigns))` by
    (simp[listTheory.MEM_FLAT,listTheory.MEM_MAP] >> metis_tac[]) >>
  `~MEM v si.irs_used_vars` by fs[] >>
  gvs[sue_supply_extends_def]
QED

Theorem sue_stage_segment_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM bb' fn'.fn_blocks /\
  MEM j bb'.bb_instructions /\
  (j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars) ==>
  ?bb i seg. MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    MEM i bb.bb_instructions /\ j = LAST seg /\
    sue_block_seg_rel (dfg_build_function fn) s fn' i seg /\
    (!a. MEM a (FRONT seg) ==> MEM a bb'.bb_instructions)
Proof
  strip_tac >> drule_all sue_stage_lookup_back >> strip_tac >> gvs[] >>
  fs[listTheory.MEM_FLAT] >> drule_all listTheory.LIST_REL_MEM_IMP_R >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  rename1 `MEM j seg` >>
  `j = LAST seg` by
    (qpat_x_assum `MEM j seg` mp_tac >>
     `FRONT seg ++ [LAST seg] = seg` by simp[listTheory.APPEND_FRONT_LAST] >>
     pop_assum (fn th => simp[Once (GSYM th)]) >>
     metis_tac[sue_stage_prefix_fresh]) >>
  qexistsl_tac [`bb`,`x`,`seg`] >> simp[] >>
  metis_tac[sue_stage_front_mem]
QED

Theorem sue_stage_ordinary_segment_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM j (fn_insts (reachable_fn fn')) /\
  j.inst_opcode <> PHI /\
  (j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars) ==>
  ?i seg. MEM i (fn_insts (reachable_fn fn)) /\ i.inst_opcode <> PHI /\
    j = LAST seg /\ sue_block_seg_rel (dfg_build_function fn) s fn' i seg /\
    (!a. MEM a (FRONT seg) ==> MEM a (fn_insts (reachable_fn fn')))
Proof
  strip_tac >> drule_all sue_expand_function_supply_reachable >> strip_tac >>
  fs[MEM_reachable_fn_insts] >>
  `i.inst_opcode <> PHI` by metis_tac[reachable_inst_fields] >>
  gvs[reachable_inst_def] >> rename1 `MEM j bb'.bb_instructions` >>
  `?bb i seg. MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    MEM i bb.bb_instructions /\ j = LAST seg /\
    sue_block_seg_rel (dfg_build_function fn) s fn' i seg /\
    (!a. MEM a (FRONT seg) ==> MEM a bb'.bb_instructions)` by
    (irule sue_stage_segment_back >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  drule sue_block_seg_shape >> strip_tac >>
  qexistsl_tac [`i`,`seg`] >> fs[] >> conj_tac
  >- (qexistsl_tac [`bb`,`i`] >> simp[reachable_inst_def] >> metis_tac[]) >>
  rpt strip_tac >> qexistsl_tac [`bb'`,`a`] >> simp[reachable_inst_def] >>
  fs[listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_supply_reachable_skip_member:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM i (fn_insts (reachable_fn fn)) /\ sue_should_skip i.inst_opcode /\
  i.inst_opcode <> PHI ==> MEM i (fn_insts (reachable_fn fn'))
Proof
  strip_tac >> drule_all sue_stage_ordinary_segment >> strip_tac >>
  drule_all sue_stage_skip_last >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]
QED

Theorem sue_supply_reachable_old_skip:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM j (fn_insts (reachable_fn fn')) /\ MEM v j.inst_outputs /\
  MEM v s.irs_used_vars /\ sue_should_skip j.inst_opcode /\ j.inst_opcode <> PHI ==>
  MEM j (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  `j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars` by metis_tac[] >>
  drule_all sue_stage_ordinary_segment_back >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `sue_should_skip i.inst_opcode` by metis_tac[] >>
  drule_all sue_stage_skip_last >> metis_tac[]
QED

Theorem sue_supply_reachable_operand_copies:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM i (fn_insts (reachable_fn fn)) /\ i.inst_opcode <> PHI ==>
  ?j. MEM j (fn_insts (reachable_fn fn')) /\
    j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
    LIST_REL (sue_stage_copy (reachable_fn fn')) i.inst_operands j.inst_operands
Proof
  strip_tac >> drule_all sue_stage_ordinary_segment >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  qexists_tac `LAST seg` >> simp[] >> conj_tac
  >- metis_tac[rich_listTheory.MEM_LAST_NOT_NIL] >>
  drule_all sue_block_seg_operand_provenance >> strip_tac >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[sue_stage_copy_def] >> rpt strip_tac >> simp[] >>
  disj2_tac >> qexists_tac `a` >> simp[] >>
  first_x_assum irule >> simp[] >> drule_then ACCEPT_TAC sue_stage_front_mem
QED

Theorem sue_supply_reachable_operand_copies_back:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM j (fn_insts (reachable_fn fn')) /\
  j.inst_opcode <> PHI /\ j.inst_opcode <> ASSIGN ==>
  ?i. MEM i (fn_insts (reachable_fn fn)) /\
    j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
    LIST_REL (sue_stage_copy (reachable_fn fn')) i.inst_operands j.inst_operands
Proof
  strip_tac >>
  `j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars` by simp[] >>
  drule_all sue_stage_ordinary_segment_back >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >> qexists_tac `i` >> simp[] >>
  drule_all sue_block_seg_operand_provenance >> strip_tac >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[sue_stage_copy_def] >> metis_tac[]
QED

Theorem sue_stage_reachable_last_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM i (fn_insts (reachable_fn fn)) ==>
  ?j. MEM j (fn_insts (reachable_fn fn')) /\ j.inst_opcode = i.inst_opcode /\
      j.inst_outputs = i.inst_outputs /\
      LIST_REL (sue_stage_copy (reachable_fn fn')) i.inst_operands j.inst_operands
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_expand_function_supply_reachable >> strip_tac >>
      drule_all sue_supply_reachable_preds >> strip_tac >>
      fs[MEM_reachable_fn_insts] >>
      rename1 `MEM p bb.bb_instructions` >>
      qpat_x_assum `i = _` SUBST_ALL_TAC >>
      `p.inst_opcode = PHI` by fs[reachable_inst_fields] >>
      drule_all sue_stage_segment_forward >> strip_tac >>
      drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >>
      drule sue_block_seg_shape >> strip_tac >>
      qexists_tac `reachable_inst fn' bb.bb_label (LAST y)` >>
      simp[reachable_inst_fields] >> conj_tac
      >- (qexistsl_tac [`bb with bb_instructions := FLAT segs`,`LAST y`] >>
          simp[listTheory.MEM_FLAT] >> metis_tac[rich_listTheory.MEM_LAST_NOT_NIL]) >>
      `phi_well_formed p.inst_operands` by
        metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,
                  singleUseExpansionJoinUsesTheory.sue_fn_inst_wf_phi] >>
      simp[reachable_inst_def] >>
      drule_all sue_stage_reachable_phi_copies >> simp[reachable_inst_def]) >>
  drule_all sue_supply_reachable_operand_copies >> simp[]
QED

Theorem sue_supply_reachable_copy_phi_var_forward:
  !origin target x. copy_phi_var origin target x ==>
  !s fn fn' s'. target = reachable_fn fn /\ sue_should_skip origin /\
    wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
    sue_expand_function_supply s fn = (fn',s') ==>
    copy_phi_var origin (reachable_fn fn') x
Proof
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  drule_all sue_stage_reachable_last_forward >> strip_tac >> gvs[]
  >- metis_tac[copy_phi_var_seed]
  >- (first_x_assum (qspecl_then [`s`,`fn`,`fn'`,`s'`] mp_tac) >> simp[] >> strip_tac >>
      drule_all sue_stage_copy_var >> strip_tac >>
      metis_tac[copy_phi_var_assign]) >>
  first_x_assum (qspecl_then [`s`,`fn`,`fn'`,`s'`] mp_tac) >> simp[] >> strip_tac >>
  drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >>
  drule_all sue_stage_copy_var >> strip_tac >> metis_tac[copy_phi_var_phi]
QED

Theorem sue_filter_phi_project[local]:
  !ops. phi_well_formed ops ==>
    MAP (\op. case op of Var w => project w | other => other) (filter_phi_ops kept ops) =
    filter_phi_ops kept (MAP (\op. case op of Var w => project w | other => other) ops)
Proof
  recInduct phi_well_formed_ind >>
  simp[phi_well_formed_def, simplifyCfgDefsTheory.filter_phi_ops_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[simplifyCfgDefsTheory.filter_phi_ops_def]
QED

Theorem sue_stage_reachable_projection[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  ?project.
    (!v. MEM v s.irs_used_vars ==> project v = Var v) /\
    (!j. MEM j (fn_insts (reachable_fn fn')) ==>
      (j.inst_opcode = ASSIGN /\ ?v. j.inst_outputs = [v] /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = [project v]) \/
      (?i. MEM i (fn_insts (reachable_fn fn)) /\ j.inst_opcode = i.inst_opcode /\
        j.inst_outputs = i.inst_outputs /\
        (!v. MEM v i.inst_outputs ==> project v = Var v) /\
        MAP (\op. case op of Var w => project w | other => other)
          j.inst_operands = i.inst_operands))
Proof
  strip_tac >> drule_all sue_expand_function_supply_projection_identity >> strip_tac >>
  drule_all sue_supply_reachable_preds >> strip_tac >>
  drule_all sue_expand_function_supply_reachable >> strip_tac >>
  qexists_tac `project` >> simp[] >>
  gen_tac >> rename1 `MEM trimmed (fn_insts (reachable_fn fn'))` >>
  simp[Once MEM_reachable_fn_insts] >> strip_tac >>
  rename1 `MEM j bb'.bb_instructions` >>
  qpat_x_assum `trimmed = _` SUBST_ALL_TAC >>
  `MEM j (fn_insts fn')` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` drule >> strip_tac
  >- (disj1_tac >> fs[reachable_inst_def] >> metis_tac[]) >>
  `j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars` by
    (strip_tac >>
     `inst_wf i` by
       metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
     `!v. MEM v i.inst_outputs ==> MEM v s.irs_used_vars` by
       metis_tac[sue_supply_output_covered] >>
     Cases_on `i.inst_outputs` >> gvs[inst_wf_def]) >>
  drule_all sue_stage_segment_back >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  rename1 `MEM src bb.bb_instructions` >>
  `src = i` by
    metis_tac[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_inj,
              venomFnInstsProofsTheory.MEM_fn_insts] >>
  disj2_tac >> qexists_tac `reachable_inst fn bb.bb_label i` >>
  simp[reachable_inst_fields] >> conj_tac
  >- (simp[Once MEM_reachable_fn_insts] >> qexistsl_tac [`bb`,`i`] >> gvs[]) >>
  Cases_on `j.inst_opcode = PHI` >> gvs[reachable_inst_def] >>
  `phi_well_formed i.inst_operands` by
    metis_tac[singleUseExpansionJoinUsesTheory.sue_fn_inst_wf_phi] >>
  drule_all sue_block_seg_phi >> strip_tac >>
  qpat_x_assum `phi_well_formed _ ==> _` (drule_then strip_assume_tac) >>
  gvs[] >>
  drule sue_filter_phi_project >>
  disch_then (qspecl_then [`project`,`reachable_preds fn bb.bb_label`] mp_tac) >>
  simp[]
QED

Theorem sue_supply_reachable_copy_phi_var_backward:
  !origin target x. copy_phi_var origin target x ==>
  !s fn fn' s'. target = reachable_fn fn' /\ sue_should_skip origin /\ origin <> ASSIGN /\
    wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
    sue_expand_function_supply s fn = (fn',s') /\ MEM x s.irs_used_vars ==>
    copy_phi_var origin (reachable_fn fn) x
Proof
  rpt strip_tac >> drule_all sue_stage_reachable_projection >> strip_tac >>
  drule sue_projection_copy_phi_var >>
  disch_then (qspecl_then [`reachable_fn fn`,`project`] mp_tac) >>
  simp[]
QED

Theorem sue_supply_retpc_old_definition:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM j (fn_insts fn') /\ MEM x j.inst_outputs /\ MEM x s.irs_used_vars ==>
  ?i. MEM i (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\
    j.inst_outputs = i.inst_outputs /\
    LIST_REL (\op nop. sue_stage_copy fn' op nop /\
      (i.inst_opcode = PHI /\ op <> nop ==> ?w. op = Var w))
      i.inst_operands j.inst_operands
Proof
  strip_tac >> drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  `j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars` by metis_tac[] >>
  drule_all sue_stage_segment_back >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  qexists_tac `i` >> simp[] >> Cases_on `i.inst_opcode = PHI`
  >- (simp[] >> irule sue_stage_phi_var_copies >> goal_assum (drule_at Any) >>
      metis_tac[singleUseExpansionJoinUsesTheory.sue_fn_inst_wf_phi]) >>
  drule_all sue_block_seg_operand_provenance >> strip_tac >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[sue_stage_copy_def] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]
QED

Theorem sue_supply_fn_ids_ok[local]:
  wf_function fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  sue_ids_supply_ok s (fn_ir_inst_ids fn) (fn_ir_inst_ids fn') s'
Proof
  strip_tac >> irule sue_expand_function_supply_ids_ok >>
  gvs[wf_function_def, fn_inst_ids_distinct_def,
      irSupplyTheory.fn_ir_inst_ids_def, lambdify irSupplyTheory.block_ir_inst_ids_def,
      venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
      venomFnScheduleRunnerTheory.list_subset_def]
QED

Theorem sue_stage_old_output_id[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\
  MEM j (fn_insts fn') /\ MEM x j.inst_outputs /\ MEM x s.irs_used_vars ==>
  ?i. MEM i (fn_insts fn) /\ j.inst_id = i.inst_id /\ MEM x i.inst_outputs
Proof
  strip_tac >> drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  `j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars` by
    metis_tac[] >>
  drule_all sue_stage_segment_back >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]
QED

Theorem sue_supply_retpc_unique_definition:
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ retpc_shape_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  !i j x. MEM i (fn_insts fn') /\ MEM j (fn_insts fn') /\
    MEM x i.inst_outputs /\ MEM x j.inst_outputs /\ retpc_var fn' x ==> i = j
Proof
  rpt strip_tac >> Cases_on `MEM x s.irs_used_vars`
  >- (`retpc_var fn x` by
        (gvs[retpc_var_def] >> irule sue_supply_copy_phi_var_backward >>
         simp[] >> metis_tac[]) >>
      `i.inst_id = j.inst_id` by
        (`?src. MEM src (fn_insts fn) /\ i.inst_id = src.inst_id /\ MEM x src.inst_outputs` by
           (irule sue_stage_old_output_id >> simp[] >> qexistsl_tac [`fn'`,`s`,`s'`] >> simp[]) >>
         `?src. MEM src (fn_insts fn) /\ j.inst_id = src.inst_id /\ MEM x src.inst_outputs` by
           (irule sue_stage_old_output_id >> simp[] >> qexistsl_tac [`fn'`,`s`,`s'`] >> simp[]) >>
         gvs[retpc_shape_ok_def] >> metis_tac[]) >>
      drule_all sue_supply_fn_ids_ok >> strip_tac >>
      irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> simp[] >>
      qexists_tac `fn'` >> gvs[sue_ids_supply_ok_def, fn_inst_ids_distinct_def,
        irSupplyTheory.fn_ir_inst_ids_def, lambdify irSupplyTheory.block_ir_inst_ids_def]) >>
  irule sue_expand_function_supply_fresh_unique >> metis_tac[]
QED

Theorem sue_retpc_copy_operand[local]:
  retpc_var fn w /\ sue_stage_copy fn (Var w) op ==>
  ?v. op = Var v /\ retpc_var fn v
Proof
  simp[retpc_var_def] >> strip_tac >> drule_all sue_stage_copy_var >> simp[]
QED

Theorem sue_supply_retpc_legal_definition:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  retpc_shape_ok fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  !inst x. MEM inst (fn_insts fn') /\ MEM x inst.inst_outputs /\
    retpc_var fn' x ==>
    inst.inst_opcode = RETPC_PARAM \/
    (inst.inst_opcode = ASSIGN /\ ?y. inst.inst_operands = [Var y] /\
                                      retpc_var fn' y) \/
    (inst.inst_opcode = PHI /\
      (?y. MEM (Var y) inst.inst_operands /\ retpc_var fn' y) /\
      (!y. MEM (Var y) inst.inst_operands ==> retpc_var fn' y))
Proof
  rpt strip_tac >> Cases_on `MEM x s.irs_used_vars`
  >- (drule_all sue_supply_retpc_old_definition >> strip_tac >>
      `retpc_var fn x` by
        (fs[retpc_var_def] >>
         `RETPC_PARAM <> ASSIGN` by simp[] >>
         drule_all sue_supply_copy_phi_var_backward >> simp[]) >>
      `!y. retpc_var fn y ==> retpc_var fn' y` by
        (simp[retpc_var_def] >> rpt strip_tac >>
         drule_all sue_supply_copy_phi_var_forward >> simp[]) >>
      fs[retpc_shape_ok_def] >>
      qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ _ ==> _`
        (qspecl_then [`i`,`x`] mp_tac) >> simp[] >> strip_tac >> simp[]
      >- (fs[] >> metis_tac[sue_retpc_copy_operand]) >>
      conj_tac
      >- (drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >>
          metis_tac[sue_retpc_copy_operand]) >>
      rpt strip_tac >> drule_all listTheory.LIST_REL_MEM_IMP_R >> strip_tac >>
      fs[sue_stage_copy_def] >> metis_tac[retpc_var_def,copy_phi_var_assign,listTheory.MEM]) >>
  `inst.inst_opcode = ASSIGN` by
    (drule_all sue_expand_function_supply_origins >> strip_tac >>
     first_x_assum (qspec_then `inst` mp_tac) >> simp[] >> strip_tac >>
     gvs[] >> metis_tac[sue_supply_output_covered]) >>
  disj2_tac >> disj1_tac >> simp[] >>
  qpat_x_assum `retpc_var fn' x`
    (mp_tac o ONCE_REWRITE_RULE [copy_phi_var_cases] o REWRITE_RULE [retpc_var_def]) >>
  strip_tac >>
  `inst' = inst` by (irule sue_expand_function_supply_fresh_unique >> metis_tac[]) >>
  gvs[retpc_var_def]
QED

Theorem sue_supply_reachable_skip_back:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') /\ MEM j (fn_insts (reachable_fn fn')) /\
  sue_should_skip j.inst_opcode /\ j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
  MEM j (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  `j.inst_opcode = ASSIGN ==> ?v. MEM v j.inst_outputs /\ MEM v s.irs_used_vars` by simp[] >>
  drule_all sue_stage_ordinary_segment_back >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `sue_should_skip i.inst_opcode` by metis_tac[] >>
  drule_all sue_stage_skip_last >> metis_tac[]
QED

Theorem sue_retpc_view[local]:
  (!i. MEM i (fn_insts f) <=> MEM i (fn_insts g)) ==>
  (retpc_var f x <=> retpc_var g x)
Proof
  simp[retpc_var_def] >> metis_tac[unitShapeDefsTheory.copy_phi_var_mono]
QED

Theorem sue_supply_retpc_phi_homogeneous:
  wf_function fn /\ fn_inst_wf fn /\ fn_inst_wf fn' /\
  (!i. MEM i (fn_insts (reachable_fn fn')) <=> MEM i (fn_insts fn')) /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ retpc_shape_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  !inst x y. MEM inst (fn_insts (reachable_fn fn')) /\
    inst.inst_opcode = PHI /\ MEM (Var x) inst.inst_operands /\
    MEM (Var y) inst.inst_operands /\ retpc_var (reachable_fn fn') x ==>
    retpc_var (reachable_fn fn') y
Proof
  rpt strip_tac >> drule_then (assume_tac o GEN_ALL) sue_retpc_view >> fs[] >>
  `MEM inst (fn_insts fn')` by metis_tac[] >>
  `inst_wf inst` by
    (drule venomFnInstsProofsTheory.fn_insts_mem_block >> fs[fn_inst_wf_def]) >>
  `?v. inst.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf inst` mp_tac >>
     simp[inst_wf_def,listTheory.LENGTH_EQ_NUM_compute]) >>
  `retpc_var fn' v` by
    (simp[retpc_var_def] >> irule copy_phi_var_phi >>
     qexistsl_tac [`inst`,`x`] >> fs[retpc_var_def]) >>
  `MEM v inst.inst_outputs` by simp[] >>
  drule_all sue_supply_retpc_legal_definition >> simp[] >> metis_tac[]
QED

Theorem sue_supply_retpc_return_operand:
  wf_function fn /\ fn_inst_wf fn /\
  (!i. MEM i (fn_insts (reachable_fn fn)) <=> MEM i (fn_insts fn)) /\
  (!i. MEM i (fn_insts (reachable_fn fn')) <=> MEM i (fn_insts fn')) /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ retpc_shape_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  !inst. MEM inst (fn_insts (reachable_fn fn')) /\
    MEM inst.inst_opcode [RET; RETFMP; DRET] ==>
    ?front x. inst.inst_operands = front ++ [Var x] /\
      retpc_var (reachable_fn fn') x
Proof
  rpt strip_tac >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> ASSIGN` by gvs[] >>
  drule_all sue_supply_reachable_operand_copies_back >> strip_tac >>
  `?front x. i.inst_operands = front ++ [Var x] /\ retpc_var (reachable_fn fn) x` by
    (qpat_x_assum `retpc_shape_ok fn` (mp_tac o cj 1 o REWRITE_RULE [retpc_shape_ok_def]) >>
     disch_then (qspec_then `i` mp_tac) >> gvs[]) >>
  `retpc_var (reachable_fn fn') x` by
    (imp_res_tac sue_retpc_view >>
     `copy_phi_var RETPC_PARAM fn x` by metis_tac[retpc_var_def] >>
     drule_all sue_supply_copy_phi_var_forward >> metis_tac[retpc_var_def]) >>
  Cases_on `inst.inst_operands` using listTheory.SNOC_CASES
  >- gvs[] >>
  gvs[listTheory.SNOC_APPEND,rich_listTheory.LIST_REL_APPEND_SING] >>
  drule_all sue_retpc_copy_operand >> simp[]
QED

Theorem sue_reachable_insts_complete[local]:
  all_reachable fn /\ wf_ssa fn ==>
  (MEM i (fn_insts (reachable_fn fn)) <=> MEM i (fn_insts fn))
Proof
  strip_tac >>
  `!bb j. MEM bb fn.fn_blocks /\ MEM j bb.bb_instructions ==>
     reachable_inst fn bb.bb_label j = j` by
    (rpt strip_tac >> simp[reachable_inst_def] >>
     Cases_on `j.inst_opcode = PHI` >> simp[] >>
     `phi_edge_uses_wf fn bb j` by
       (fs[wf_ssa_def,def_dominates_uses_def] >>
        first_x_assum (qspecl_then [`bb`,`j`] mp_tac) >> simp[]) >>
     `filter_phi_ops (reachable_preds fn bb.bb_label) j.inst_operands =
      j.inst_operands` suffices_by simp[] >>
     irule simplifyCfgRepairDataflowTheory.filter_phi_ops_all_preds >>
     fs[phi_edge_uses_wf_def,reachable_preds_def,listTheory.MEM_FILTER,
        listTheory.MEM_MAP,cfgWfTheory.all_reachable_def] >> metis_tac[]) >>
  simp[MEM_reachable_fn_insts] >>
  metis_tac[cfgWfTheory.all_reachable_def,venomFnInstsProofsTheory.MEM_fn_insts,
            venomFnInstsProofsTheory.fn_insts_mem_block]
QED

Theorem sue_supply_retpc_shape_ok:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
  fn_inst_wf fn' /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ fn_shape_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==> retpc_shape_ok fn'
Proof
  strip_tac >>
  `retpc_shape_ok fn` by fs[fn_shape_ok_def] >>
  `wf_ssa fn'` by metis_tac[sue_expand_function_supply_wf_ssa] >>
  `all_reachable fn'` by metis_tac[sue_expand_function_supply_all_reachable] >>
  `!i. MEM i (fn_insts (reachable_fn fn)) <=> MEM i (fn_insts fn)` by
    simp[sue_reachable_insts_complete] >>
  `!i. MEM i (fn_insts (reachable_fn fn')) <=> MEM i (fn_insts fn')` by
    simp[sue_reachable_insts_complete] >>
  rewrite_tac[retpc_shape_ok_def] >> rpt conj_tac
  >- metis_tac[sue_supply_retpc_return_operand]
  >- metis_tac[sue_supply_retpc_phi_homogeneous]
  >- metis_tac[sue_supply_retpc_legal_definition] >>
  metis_tac[sue_supply_retpc_unique_definition]
QED
Theorem sue_supply_fn_shape_ok:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\ fn_inst_wf fn' /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ fn_shape_ok fn /\
  sue_expand_function_supply s fn = (fn',s') ==> fn_shape_ok fn'
Proof
  strip_tac >>
  drule sue_expand_function_supply_identity >> strip_tac >>
  drule_then assume_tac sue_expand_function_supply_labels >>
  `retpc_shape_ok fn'` by metis_tac[sue_supply_retpc_shape_ok] >>
  gvs[fn_shape_ok_def] >> rpt conj_tac
  >- metis_tac[sue_supply_opaque_use_ok]
  >- (`EVERY (\l. ~reserved_label l) (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
        simp[listTheory.EVERY_MAP] >>
      qpat_x_assum `MAP _ fn'.fn_blocks = _` (SUBST_ALL_TAC o SYM) >>
      gvs[listTheory.EVERY_MAP])
  >> metis_tac[sue_expand_function_supply_inst_shape]
QED

(* SUE's fresh copies don't make a DALLOCA output a gas or return-PC
   variable: every old name keeps its defining instruction kind. *)
Theorem sue_supply_dalloca_not_opaque:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  (!inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
     MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  !inst x. MEM inst (fn_insts fn') /\ inst.inst_opcode = DALLOCA /\
     MEM x inst.inst_outputs ==> ~gas_var fn' x /\ ~retpc_var fn' x
Proof
  strip_tac >> drule_all sue_expand_function_supply_projection >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_assum (drule_then strip_assume_tac) >- gvs[] >>
  `project x = Var x /\ MEM x i.inst_outputs /\ i.inst_opcode = DALLOCA` by
    gvs[] >>
  `~gas_var fn x /\ ~retpc_var fn x` by metis_tac[] >>
  rewrite_tac[gas_var_def, retpc_var_def] >> rpt strip_tac >>
  drule sue_projection_copy_phi_var >>
  disch_then (qspecl_then [`fn`,`project`] mp_tac) >>
  (impl_tac >- (conj_tac >- simp[] >> first_assum ACCEPT_TAC)) >>
  strip_tac >> gvs[gas_var_def, retpc_var_def]
QED

Theorem sue_supply_o1_fn_shape:
  wf_ssa fn /\ all_reachable fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\ o1_fn_shape ctx fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==> o1_fn_shape ctx fn'
Proof
  strip_tac >>
  drule sue_expand_function_supply_identity >> strip_tac >>
  `!P. P ASSIGN /\ EVERY (\i. P i.inst_opcode) (fn_insts fn) ==>
       EVERY (\i. P i.inst_opcode) (fn_insts fn')` by
    metis_tac[sue_expand_function_supply_opcodes] >>
  gvs[o1_fn_shape_def] >>
  `EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DRET) (fn_insts fn)` by
    gvs[dretDesugarDefsTheory.no_dret_def,listTheory.EVERY_MEM] >>
  drule_all sue_expand_function_supply_inst_wf >> strip_tac >>
  rpt conj_tac
  >- metis_tac[sue_expand_function_supply_wf_function]
  >- first_assum ACCEPT_TAC
  >- metis_tac[sue_supply_fn_shape_ok]
  >- metis_tac[sue_supply_first_block_no_preds]
  >- metis_tac[sue_supply_first_block_no_phi]
  >- metis_tac[sue_supply_fn_invoke_ok]
  >- metis_tac[sue_supply_fn_label_refs_ok]
  >- (simp[dretDesugarDefsTheory.no_dret_def, GSYM listTheory.EVERY_MEM] >>
      first_x_assum (qspec_then `\opc. opc <> DRET` mp_tac) >>
      gvs[dretDesugarDefsTheory.no_dret_def, listTheory.EVERY_MEM])
  >- (mp_tac sue_supply_dalloca_not_opaque >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[])
  >- (strip_tac >> gvs[] >> conj_tac
      >- metis_tac[sue_supply_entry_fn_no_return] >>
      metis_tac[sue_supply_entry_fn_no_params]) >>
  strip_tac >>
  first_x_assum (qspec_then `\opc. opc <> STOP /\ opc <> RETURN` mp_tac) >>
  simp[]
QED

(* Function rows 4 to 8: each pseudo-instruction has a singleton segment
   with the same opcode, even when a PHI's incoming variables change.
   The other segments add only ASSIGNs. This preserves the pseudo prefix
   and introduces no parameter instructions. *)

Theorem is_pseudo_sue_should_skip:
  is_pseudo opc ==> sue_should_skip opc
Proof
  Cases_on `opc` >> simp[is_pseudo_def] >>
  simp[sue_should_skip_def, is_param_opcode_def]
QED

Theorem sue_expand_inst_supply_pseudo:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  (is_pseudo inst.inst_opcode ==> out = [inst]) /\
  (~is_pseudo inst.inst_opcode ==> EVERY (\i. ~is_pseudo i.inst_opcode) out)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> imp_res_tac is_pseudo_sue_should_skip >>
      gvs[sue_expand_inst_supply_def]) >>
  strip_tac >>
  drule_at (Pat `sue_expand_inst_supply _ _ _ = _`)
    sue_expand_inst_supply_opcodes >>
  disch_then (qspec_then `\opc. ~is_pseudo opc` mp_tac) >>
  simp[is_pseudo_def]
QED

Theorem sue_expand_insts_supply_pseudo:
  !insts s outs s'.
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    (EVERY (\i. is_pseudo i.inst_opcode) insts ==> outs = insts) /\
    (EVERY (\i. ~is_pseudo i.inst_opcode) insts ==>
     EVERY (\i. ~is_pseudo i.inst_opcode) outs)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[sue_expand_insts_supply_def] >>
  gvs[sue_expand_insts_supply_def, AllCaseEqs()] >>
  first_x_assum drule >> strip_tac >>
  drule sue_expand_inst_supply_pseudo >> strip_tac >>
  rpt strip_tac >> gvs[]
QED

Theorem sue_expand_block_supply_pseudos_prefix:
  pseudos_prefix bb /\ sue_expand_block_supply dfg s bb = (bb',s') ==>
  pseudos_prefix bb'
Proof
  rw[pseudos_prefix_split] >>
  gvs[sue_expand_block_supply_def, sue_expand_insts_supply_append,
      AllCaseEqs()] >>
  imp_res_tac sue_expand_insts_supply_pseudo >> gvs[] >>
  metis_tac[]
QED

Theorem sue_expand_blocks_supply_pseudos_prefix:
  !bbs s bbs' s'.
    EVERY pseudos_prefix bbs /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    EVERY pseudos_prefix bbs'
Proof
  Induct >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def] >>
  gvs[sue_expand_blocks_supply_def, AllCaseEqs()] >>
  metis_tac[sue_expand_block_supply_pseudos_prefix]
QED

Theorem sue_stage_blocks_ordered[local]:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (fn',s') ==>
  LIST_REL (\bb bb'. ?segs. bb' = bb with bb_instructions := FLAT segs /\
    LIST_REL (sue_block_seg_rel (dfg_build_function fn) s fn') bb.bb_instructions segs)
    fn.fn_blocks fn'.fn_blocks
Proof
  strip_tac >> drule_then assume_tac sue_expand_function_supply_labels >>
  `LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks` by metis_tac[listTheory.LENGTH_MAP] >>
  simp[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
  rename1 `k < LENGTH fn.fn_blocks` >>
  `MEM (EL k fn'.fn_blocks) fn'.fn_blocks` by simp[listTheory.EL_MEM] >>
  drule_all sue_stage_lookup_back >> strip_tac >>
  `bb.bb_label = (EL k fn.fn_blocks).bb_label` by
    (qpat_x_assum `MAP _ fn'.fn_blocks = _` (mp_tac o AP_TERM ``EL k : string list -> string``) >>
     simp[listTheory.EL_MAP]) >>
  `MEM (EL k fn.fn_blocks) fn.fn_blocks` by simp[listTheory.EL_MEM] >>
  `bb = EL k fn.fn_blocks` by
    metis_tac[MEM_lookup_block,wf_function_def,fn_labels_def,optionTheory.SOME_11] >>
  qexists_tac `segs` >> gvs[listTheory.LIST_REL_EL_EQN]
QED

Theorem sue_pseudo_segment[local]:
  is_pseudo i.inst_opcode /\ sue_block_seg_rel dfg s fn' i seg ==>
  ?j. seg = [j] /\ j.inst_opcode = i.inst_opcode /\ (i.inst_opcode <> PHI ==> j = i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_block_seg_phi >> strip_tac >> simp[]) >>
  `sue_should_skip i.inst_opcode` by metis_tac[is_pseudo_sue_should_skip] >>
  `~is_terminator i.inst_opcode` by
    (Cases_on `i.inst_opcode` >> fs[is_pseudo_def,is_terminator_def,is_param_opcode_def]) >>
  gvs[sue_block_seg_rel_def,sue_expand_inst_supply_def]
QED

Theorem sue_segment_pseudos_prefix[local]:
  !xs segs. LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  pseudos_prefix (bb with bb_instructions := xs) ==>
  pseudos_prefix (bb with bb_instructions := FLAT segs)
Proof
  Induct >- (Cases_on `segs` >> simp[]) >>
  rpt gen_tac >> Cases_on `segs` >> simp[] >> strip_tac >>
  rename1 `sue_block_seg_rel _ _ _ i seg` >>
  Cases_on `is_pseudo i.inst_opcode`
  >- (drule_all sue_pseudo_segment >> strip_tac >> gvs[] >>
      `pseudos_prefix (bb with bb_instructions := xs)` by
        (fs[pseudos_prefix_split] >> Cases_on `ps` >> gvs[] >> metis_tac[]) >>
      first_x_assum drule_all >> simp[pseudos_prefix_split] >>
      strip_tac >> qexistsl_tac [`j::ps`,`rs`] >> simp[]) >>
  `EVERY (\i. ~is_pseudo i.inst_opcode) (i::xs)` by
    (fs[pseudos_prefix_split] >> Cases_on `ps` >> gvs[]) >>
  simp[pseudos_prefix_split] >> qexists_tac `[]` >> simp[] >>
  `LIST_REL sue_seg_syntax (i::xs) (seg::t)` by
    (simp[] >> conj_tac >- (drule_then ACCEPT_TAC sue_block_seg_syntax) >>
     irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >>
     metis_tac[sue_block_seg_syntax]) >>
  mp_tac (Q.INST [`P` |-> `\opc. ~is_pseudo opc`] sue_segs_syntax_opcodes) >>
  disch_then (qspecl_then [`i::xs`,`seg::t`] mp_tac) >>
  fs[is_pseudo_def]
QED

Theorem sue_expand_function_supply_pseudos_prefix:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn_pseudos_prefix fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  fn_pseudos_prefix fn'
Proof
  strip_tac >> simp[fn_pseudos_prefix_def] >> rpt strip_tac >>
  drule_all sue_stage_lookup_back >> strip_tac >>
  rename1 `LIST_REL _ source.bb_instructions segs` >>
  `pseudos_prefix source` by fs[fn_pseudos_prefix_def] >>
  gvs[] >> irule sue_segment_pseudos_prefix >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem sue_stage_block_params[local]:
  !xs segs. LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\ ~P ASSIGN ==>
    LENGTH (FILTER (\i. P i.inst_opcode) (FLAT segs)) =
    LENGTH (FILTER (\i. P i.inst_opcode) xs)
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  rename1 `sue_block_seg_rel _ _ _ i seg` >>
  drule sue_block_seg_shape >> strip_tac >>
  `FILTER (\i. P i.inst_opcode) (FRONT seg) = []` by
    (simp[listTheory.FILTER_EQ_NIL,listTheory.EVERY_MEM] >>
     fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `FRONT seg ++ [LAST seg] = seg` by simp[listTheory.APPEND_FRONT_LAST] >>
  qpat_x_assum `FRONT seg ++ _ = seg` (SUBST1_TAC o SYM) >>
  first_x_assum (drule_all_then assume_tac) >>
  Cases_on `P i.inst_opcode` >> simp[listTheory.FILTER_APPEND_DISTRIB]
QED

Theorem sue_stage_ordered_no_params[local]:
  !xs ys. LIST_REL (\bb bb'. ?segs. bb' = bb with bb_instructions := FLAT segs /\
      LIST_REL (sue_block_seg_rel dfg s fn') bb.bb_instructions segs) xs ys /\
    EVERY (\bb. no_param_insts bb.bb_instructions) xs ==>
    EVERY (\bb. no_param_insts bb.bb_instructions) ys
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >> simp[] >>
  drule_at Any sue_stage_block_params >>
  disch_then (qspec_then `is_param_opcode` mp_tac) >>
  simp[is_param_opcode_def,callLayoutDefsTheory.no_param_insts_def] >>
  `FILTER (\i. is_param_opcode i.inst_opcode) h'.bb_instructions = []` by
    fs[callLayoutDefsTheory.no_param_insts_def,listTheory.FILTER_EQ_NIL] >>
  simp[listTheory.LENGTH_NIL,listTheory.FILTER_EQ_NIL]
QED

Theorem sue_expand_function_supply_tl_no_param_insts:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn'.fn_blocks)
Proof
  strip_tac >> drule_all sue_stage_blocks_ordered >> strip_tac >>
  `fn.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >> gvs[] >>
  drule_all sue_stage_ordered_no_params >> simp[]
QED

Theorem sue_syntax_param_count[local]:
  !xs segs. LIST_REL sue_seg_syntax xs segs ==>
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) (FLAT segs)) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs)
Proof
  Induct >> Cases_on `segs` >> simp[] >> rpt strip_tac >>
  rename1 `sue_seg_syntax i seg` >> fs[sue_seg_syntax_def] >>
  `FILTER (\i. i.inst_opcode = PARAM) pre = []` by
    (simp[listTheory.FILTER_EQ_NIL,listTheory.EVERY_MEM] >>
     fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  first_x_assum (drule_then assume_tac) >>
  Cases_on `i.inst_opcode = PARAM` >> simp[listTheory.FILTER_APPEND_DISTRIB]
QED

Theorem sue_expand_function_supply_user_param_count:
  wf_function fn /\ sue_expand_function_supply s fn = (fn',s') ==>
  LENGTH (fn_user_param_insts fn') = LENGTH (fn_user_param_insts fn)
Proof
  strip_tac >> drule_then assume_tac sue_expand_function_supply_labels >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  gvs[callLayoutDefsTheory.fn_user_param_insts_def,
      callLayoutDefsTheory.fn_entry_insts_def,entry_block_def] >>
  `lookup_block h.bb_label fn.fn_blocks = SOME h` by simp[lookup_block_def,listTheory.FIND_thm] >>
  drule_all sue_function_lookup_syntax >> strip_tac >>
  gvs[lookup_block_def,listTheory.FIND_thm] >>
  drule_then ACCEPT_TAC sue_syntax_param_count
QED

Theorem sue_step_elim[local]:
  fn_pass_step rpolicy (CFP_Simple VP_SingleUseExpansion) observed s fn out /\
  o1_ctx_shape observed.cu_context ==>
  o1_fn_shape observed.cu_context fn /\ ir_supply_covers_fn s fn /\
  sue_expand_function_supply s fn = (out.fpo_function,out.fpo_supply) /\
  out.fpo_label_map = []
Proof
  simp[fn_pass_step_def] >> strip_tac >>
  drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >> strip_tac >>
  `o1_fn_shape observed.cu_context fn` by
    (gvs[o1_ctx_shape_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  Cases_on `sue_expand_function_supply s fn` >> gvs[] >>
  gvs[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
      venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
      venomFnScheduleRunnerTheory.list_subset_def,
      irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_vars_def,
      irSupplyTheory.unit_ir_labels_def, listTheory.EVERY_MEM,
      listTheory.MEM_FLAT, listTheory.MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem sue_step_contract:
  o1_step_contract_at 6 rpolicy (CFP_Simple VP_SingleUseExpansion)
Proof
  simp[o1_step_contract_at_def] >> rpt gen_tac >> strip_tac >>
  drule_all sue_step_elim >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
   fn_pseudos_prefix fn /\
   EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks) /\
   wf_ssa fn /\ all_reachable fn` by
    gvs[o1_fn_row_def] >>
  `sue_supply_extends s out.fpo_supply` by
    metis_tac[sue_expand_function_supply_extends] >>
  `fn_labels out.fpo_function = fn_labels fn` by
    (drule sue_expand_function_supply_labels >> simp[fn_labels_def]) >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_def] >>
  rpt conj_tac
  >- metis_tac[sue_supply_o1_fn_shape]
  >- (simp[fresh_names_ok_def] >>
      drule_all sue_supply_fn_ids_ok >>
      simp[sue_ids_supply_ok_def] >> metis_tac[])
  >- simp[label_map_sources_ok_def]
  >- gvs[sue_supply_extends_def] >>
  simp[o1_fn_row_def] >> rpt conj_tac
  >- (drule_at (Pat `sue_expand_function_supply _ _ = _`)
        sue_expand_function_supply_opcodes >>
      disch_then (qspec_then `\opc. opc <> ALLOCA` mp_tac) >> simp[])
  >- metis_tac[sue_expand_function_supply_pseudos_prefix]
  >- metis_tac[sue_expand_function_supply_tl_no_param_insts]
  >- (`wf_function fn /\ fn_inst_wf fn` by gvs[o1_fn_shape_def] >>
      metis_tac[sue_expand_function_supply_wf_ssa]) >>
  drule fn_pass_step_fmp_sig_no_param >>
  gvs[o1_fn_row_def, venomPassScheduleTheory.fn_pass_tag_def]
QED
