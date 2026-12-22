Theory o2WalkAffine
Ancestors
  affineFoldingDefs affineFoldingProofs affineFoldingBoundary affineFoldingWfSsa
  affineFoldingCorrectness dfgAnalysisProps dfgDefs o2WalkRetpcFrame
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2FnRowCheck o2UnitShapeDefs
  o2UnitShapeProps o2PassContract o1PassContract unitShapeDefs venomInst venomWf cfgWf irSupply
  unitLabelMapIdentity venomPassDispatcher rtaSupplyProofs icfOutputsSingle
  list pred_set option venomState stackPlanTypes simplifyCfgGraphShape o1MakeSsaCfg
  o1ContractMakeSsaPtrOk

Theorem affine_effective_base_avoids_retpc[local]:
  !dfg visited current lattice_base.
    dfg = dfg_build_function fn /\ opaque_use_ok fn /\
    (!v. current = Var v ==> ~retpc_var fn v) ==>
    !v. af_effective_base dfg visited current lattice_base = Var v ==> ~retpc_var fn v
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  strip_tac >> ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `current = lattice_base` >> ASM_REWRITE_TAC[] >- metis_tac[] >>
  Cases_on `current` >> PURE_ASM_REWRITE_TAC[operand_case_def, operand_distinct, operand_11] >>
  BETA_TAC
  >- simp[]
  >- (rename1 `Var u <> lattice_base` >>
      Cases_on `LENGTH (dfg_get_uses (dfg_build_function fn) u) > 1` >>
      ASM_REWRITE_TAC[] >>
      Cases_on `dfg_get_def (dfg_build_function fn) u` >>
      ASM_REWRITE_TAC[option_case_def] >> BETA_TAC >>
      rename1 `dfg_get_def (dfg_build_function fn) u = SOME prod` >>
      drule dfg_build_function_correct >> strip_tac >>
      Cases_on `prod.inst_id IN visited` >> ASM_REWRITE_TAC[] >>
      Cases_on `prod.inst_opcode = ASSIGN` >> ASM_REWRITE_TAC[]
      >- (Cases_on `prod.inst_operands` >> ASM_REWRITE_TAC[list_case_def] >>
          BETA_TAC >>
          Cases_on `t` >> ASM_REWRITE_TAC[list_case_def] >> BETA_TAC >>
          qpat_x_assum `!k p src rest. _ ==> _`
            (qspecl_then [`u`, `prod`, `h`, `[]`] mp_tac) >>
          ASM_REWRITE_TAC[operand_11] >>
          impl_tac >-
            (gen_tac >> strip_tac >> gvs[retpc_var_def] >> strip_tac >>
             qpat_x_assum `~copy_phi_var RETPC_PARAM fn u` mp_tac >> simp[] >>
             irule copy_phi_var_assign >> qexistsl_tac [`prod`, `v`] >> simp[]) >>
          simp[]) >>
      Cases_on `prod.inst_opcode = ADD` >> ASM_REWRITE_TAC[] >>
      Cases_on `af_extract_val_lit prod` >> ASM_REWRITE_TAC[option_case_def] >>
      BETA_TAC >>
      PairCases_on `x` >> ASM_REWRITE_TAC[pairTheory.pair_case_thm] >> BETA_TAC >>
      rename1 `af_extract_val_lit prod = SOME (src,lit)` >>
      qpat_x_assum `!k p prodpair src lit. _ ==> _`
        (qspecl_then [`u`, `prod`, `(src,lit)`, `src`, `lit`] mp_tac) >>
      ASM_REWRITE_TAC[operand_11] >>
      `MEM src prod.inst_operands` by
        (qpat_x_assum `af_extract_val_lit _ = _` mp_tac >>
         simp[af_extract_val_lit_def, AllCaseEqs()] >> metis_tac[MEM]) >>
      impl_tac
      >- (simp[] >> gen_tac >> strip_tac >> gvs[] >>
          strip_tac >> drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
      simp[])
  >- simp[]
QED

Theorem affine_rewrite_operands[local]:
  opaque_use_ok fn /\ MEM i (fn_insts fn) /\
  af_rewrite_inst (dfg_build_function fn) info i = SOME j ==>
  (!l. ~MEM (Label l) j.inst_operands) /\
  (!v. MEM (Var v) j.inst_operands ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by metis_tac[af_rewrite_inst_cases] >>
  `!v. MEM (Var v) i.inst_operands ==> ~retpc_var fn v` by
    (rpt strip_tac >> drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  `!src lit. af_extract_val_lit i = SOME (src,lit) \/
              af_extract_sub_val_lit i = SOME (src,lit) ==>
              MEM src i.inst_operands` by
    (simp[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
     metis_tac[MEM]) >>
  qpat_x_assum `af_rewrite_inst _ _ _ = _` mp_tac >>
  simp[af_rewrite_inst_def, AllCaseEqs(), LET_THM] >> rpt strip_tac >> gvs[] >>
  qpat_assum `af_effective_base _ _ _ _ = _` (fn th =>
    mp_tac (SPECL (snd (strip_comb (lhs (concl th)))) affine_effective_base_avoids_retpc)) >>
  asm_simp_tac bool_ss [] >> metis_tac[]
QED

Theorem affine_rewrite_records[local]:
  af_rewrite_inst dfg info i = SOME j ==>
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs /\
  LENGTH j.inst_outputs = 1 /\
  (j.inst_opcode = ASSIGN /\ LENGTH j.inst_operands = 1 \/
   j.inst_opcode = ADD /\ LENGTH j.inst_operands = 2)
Proof
  strip_tac >> conj_tac >- metis_tac[af_rewrite_inst_cases] >>
  conj_tac >- (pop_assum mp_tac >> simp[af_rewrite_inst_def, LET_THM, AllCaseEqs()] >>
                rpt strip_tac >> gvs[]) >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[]
QED

Theorem affine_instruction_shape[local]:
  opaque_use_ok fn /\ MEM i (fn_insts fn) /\ walk_cert_inst ShapeO2 ctx fn s i ==>
  walk_cert_inst ShapeO2 ctx fn s
    (af_transform_inst (dfg_build_function fn) info i)
Proof
  strip_tac >> simp_tac bool_ss [af_transform_inst_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  Cases_on `af_rewrite_inst (dfg_build_function fn) info i` >> simp[] >>
  rename1 `af_rewrite_inst _ _ _ = SOME j` >>
  drule_all affine_rewrite_operands >> strip_tac >>
  `EVERY (\op. ~is_label_operand op) j.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[is_label_operand_def]) >>
  drule affine_rewrite_records >> strip_tac >>
  fs[walk_cert_inst_def, inst_label_refs_ok_at_def, inst_wf_def, is_param_opcode_def,
     inst_shape_ok_at_def, is_read0_opcode_def] >>
  qpat_x_assum `LENGTH j.inst_operands = _` mp_tac >>
  simp[LENGTH_EQ_NUM_compute] >> strip_tac >> gvs[] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def] >>
  rpt (CASE_TAC >> gvs[is_label_operand_def]) >>
  simp[Once label_positions_ok_def, is_label_operand_def]
QED

Overload retpc_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var fn) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``
Overload retpc_return[local] =
  ``\fn i. MEM i.inst_opcode [RET; RETFMP; DRET] ==>
    ?front v. i.inst_operands = front ++ [Var v] /\ retpc_var fn v``
Overload retpc_use_from[local] =
  ``\fn i. !v. retpc_var fn v /\ MEM (Var v) i.inst_operands ==> retpc_use_ok i v``

Theorem affine_inst_retpc_frame[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ reachable_fn fn = fn /\
  MEM i (fn_insts fn) /\
  j = af_transform_inst (dfg_build_function fn) info i ==>
  (if retpc_writer fn j then [j] else []) = (if retpc_writer fn i then [i] else []) /\
  retpc_use_from fn j /\ retpc_return fn j
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `retpc_use_from fn i /\ retpc_return fn i` by
    (fs[retpc_shape_ok_def, opaque_use_ok_def] >> metis_tac[]) >>
  Cases_on `j = i` >- asm_simp_tac bool_ss [] >>
  `af_rewrite_inst (dfg_build_function fn) info i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ _` mp_tac >>
     simp[af_transform_inst_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  drule_all affine_rewrite_operands >> strip_tac >>
  drule affine_rewrite_records >> strip_tac >>
  `~EXISTS (retpc_var fn) i.inst_outputs` by
    (simp[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >> rpt strip_tac >>
     qpat_x_assum `retpc_shape_ok fn`
       (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
       (qspecl_then [`i`, `e`] mp_tac) >> simp[]) >>
  simp[retpc_use_ok_def] >> metis_tac[]
QED

Theorem affine_fn_insts[local]:
  fn_insts (af_transform_function fn) =
    MAP (af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn)) (fn_insts fn)
Proof
  simp[af_transform_function_def, fn_insts_def] >>
  qspec_tac (`fn.fn_blocks`, `blocks`) >> Induct >>
  simp[fn_insts_blocks_def, MAP_APPEND, af_transform_block_def]
QED

Theorem affine_retpc_transport[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  reachable_fn fn = fn /\ reachable_fn (af_transform_function fn) = af_transform_function fn ==>
  retpc_shape_ok (af_transform_function fn) /\ opaque_use_ok (af_transform_function fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`dst` |-> `af_transform_function fn`] retpc_frame_transport) >>
  asm_simp_tac bool_ss [affine_fn_insts] >> disch_then irule >>
  `!i. MEM i (fn_insts fn) ==>
    (if retpc_writer fn (af_transform_inst (dfg_build_function fn)
       (af_compute_fn_var_info fn) i)
     then [af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i] else []) =
     (if retpc_writer fn i then [i] else []) /\
    retpc_use_from fn (af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i) /\
    retpc_return fn (af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i)` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`info` |-> `af_compute_fn_var_info fn`,
                      `j` |-> `af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i`]
       affine_inst_retpc_frame) >> asm_simp_tac bool_ss []) >>
  qpat_x_assum `!i. _` mp_tac >>
  qabbrev_tac `src = fn_insts fn` >>
  qpat_x_assum `Abbrev _` kall_tac >>
  Induct_on `src` >> simp_tac bool_ss [MAP, MEM, FILTER, EVERY_DEF] >>
  gen_tac >> disch_tac >>
  qpat_assum `!i. _` (qspec_then `h` mp_tac) >> simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `(!i. MEM i src ==> _) ==> _` mp_tac >>
  impl_tac >-
    (gen_tac >> disch_tac >> qpat_assum `!i. _` (qspec_then `i` mp_tac) >> simp[]) >>
  strip_tac >>
  qabbrev_tac `p = retpc_writer fn h` >>
  qabbrev_tac `q = retpc_writer fn (af_transform_inst (dfg_build_function fn)
    (af_compute_fn_var_info fn) h)` >>
  Cases_on `p` >> Cases_on `q` >> gvs[] >> first_assum ACCEPT_TAC
QED

Theorem affine_vars_in_source[local]:
  wf_function fn /\ wf_ssa fn /\ MEM v (fn_ir_vars (af_transform_function fn)) ==>
  MEM v (fn_ir_vars fn)
Proof
  simp[fn_ir_vars_member, af_transform_function_def, af_transform_block_def, MEM_MAP] >>
  strip_tac >> gvs[MEM_MAP, af_transform_inst_outputs] >>
  rename1 `MEM bb fn.fn_blocks` >> rename1 `MEM i bb.bb_instructions`
  >- (qexistsl_tac [`bb`, `i`] >> simp[]) >>
  fs[inst_uses_def, MEM_operand_vars_eq_Var] >>
  Cases_on `MEM (Var v) i.inst_operands`
  >- (qexistsl_tac [`bb`, `i`] >> simp[]) >>
  `?j. af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i = SOME j /\
       MEM (Var v) j.inst_operands` by
    (qpat_x_assum `MEM (Var v) (af_transform_inst _ _ _).inst_operands` mp_tac >>
     simp_tac bool_ss [af_transform_inst_def] >>
     rpt IF_CASES_TAC >> simp[] >>
     Cases_on `af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >> simp[]) >>
  drule_all af_rewrite_operands_available >>
  simp[def_available_at_def] >> metis_tac[]
QED

Theorem affine_preserves_walk_geometry[local]:
  wf_function fn /\ first_block_no_phi fn ==>
  fn_labels (af_transform_function fn) = fn_labels fn /\
  fn_cfg_edge (af_transform_function fn) = fn_cfg_edge fn /\
  fn_ir_inst_ids (af_transform_function fn) = fn_ir_inst_ids fn /\
  first_block_no_phi (af_transform_function fn)
Proof
  strip_tac >>
  `!i. get_successors (af_transform_inst (dfg_build_function fn)
     (af_compute_fn_var_info fn) i) = get_successors i /\
     (af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i).inst_id = i.inst_id` by
    (gen_tac >> simp_tac bool_ss [af_transform_inst_def] >>
     rpt IF_CASES_TAC >> simp[] >>
     Cases_on `af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i` >> simp[] >>
     drule affine_rewrite_records >> strip_tac >> simp[get_successors_def, is_terminator_def]) >>
  rpt conj_tac
  >- simp[fn_labels_def, af_transform_function_def, MAP_MAP_o, combinTheory.o_DEF,
          af_transform_block_label]
  >- (irule cfg_blocks_edges >>
      simp[af_transform_function_def, af_transform_block_def, MAP_MAP_o, combinTheory.o_DEF] >>
      simp[MAP_EQ_f, bb_succs_map_preserve])
  >- (simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, affine_fn_insts,
           MAP_MAP_o, combinTheory.o_DEF] >>
      simp[MAP_EQ_f]) >>
  Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >>
  simp[af_transform_function_def, af_transform_block_def, first_block_no_phi_def] >>
  fs[first_block_no_phi_def, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
  metis_tac[af_transform_inst_not_phi]
QED

Theorem o2_walk_cert_affine:
  fn_pass_step rp (CFP_Simple VP_AffineFolding) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  MEM k [3; 14; 46] /\ o2_fn_row k fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_ssa fn /\ all_reachable fn` by fs[o2_fn_row_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `out.fpo_function = af_transform_function fn /\ out.fpo_label_map = [] /\ out.fpo_supply = s` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def] >> strip_tac >> gvs[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ retpc_shape_ok fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >>
  drule_all affine_preserves_walk_geometry >> strip_tac >>
  `wf_function (af_transform_function fn) /\ wf_ssa (af_transform_function fn) /\
   all_reachable (af_transform_function fn)` by
    metis_tac[af_preserves_wf_function, af_preserves_wf_ssa, af_preserves_all_reachable] >>
  `reachable_fn fn = fn /\ reachable_fn (af_transform_function fn) = af_transform_function fn` by
    metis_tac[mssa_reachable_fn_identity] >>
  drule_all affine_retpc_transport >> strip_tac >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts fn)` by
    (irule walk_cert_insts_self >> simp[]) >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts (af_transform_function fn))` by
    (simp_tac bool_ss [affine_fn_insts, EVERY_MAP, combinTheory.o_DEF] >>
     simp[EVERY_MEM] >>
     fs[EVERY_MEM] >> metis_tac[affine_instruction_shape]) >>
  simp[walk_cert_def, GSYM fn_labels_def] >> fs[wf_function_def, EVERY_MEM] >>
  metis_tac[affine_vars_in_source, wf_function_def, wf_ssa_def, ssa_form_icf_outputs_single_def]
QED
