Theory o2WalkAffine
Ancestors
  affineFoldingDefs affineFoldingProofs affineFoldingBoundary affineFoldingWfSsa
  affineFoldingCorrectness dfgAnalysisProps dfgDefs o2WalkRetpcFrame
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2FnRowCheck o2UnitShapeDefs
  o2UnitShapeProps o2PassContract o1PassContract unitShapeDefs venomInst venomWf cfgWf irSupply
  unitLabelMapIdentity venomPassDispatcher rtaSupplyProofs icfOutputsSingle
  list pred_set option venomState stackPlanTypes simplifyCfgGraphShape o1MakeSsaCfg
  o1ContractMakeSsaPtrOk relation

Theorem affine_effective_base_avoids_retpc[local]:
  !dfg visited current lattice_base.
    dfg = dfg_build_function gn /\ opaque_use_ok fn /\
    (!x. MEM x (fn_insts gn) ==>
       MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) /\
    (!v. current = Var v ==> ~retpc_var fn v) ==>
    !v. af_effective_base dfg visited current lattice_base = Var v ==> ~retpc_var fn v
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `dfg = dfg_build_function gn` SUBST_ALL_TAC >>
  gen_tac >> strip_tac >> drule af_effective_base_chain >>
  disch_then (qspecl_then [`visited`, `current`, `lattice_base`] mp_tac) >>
  asm_rewrite_tac[] >>
  qmatch_goalsub_abbrev_tac `RTC edge (Var v) current` >>
  qsuff_tac `!a. RTC edge a current ==> !w. a = Var w ==> ~retpc_var fn w`
  >- simp[] >>
  ho_match_mp_tac relationTheory.RTC_ALT_INDUCT >> simp[] >>
  rpt gen_tac >> strip_tac >> rpt strip_tac >> gvs[Abbr `edge`]
  >- (fs[retpc_var_def] >>
      qpat_x_assum `~copy_phi_var RETPC_PARAM fn _` mp_tac >> simp[] >>
      irule copy_phi_var_assign >> metis_tac[]) >>
  `MEM (Var w) i.inst_operands` by simp[] >>
  drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]
QED

Theorem affine_rewrite_operands[local]:
  opaque_use_ok fn /\ MEM i (fn_insts fn) /\
  af_inst_image fn i j /\ j <> i ==>
  (!l. ~MEM (Label l) j.inst_operands) /\
  (!v. MEM (Var v) j.inst_operands ==> ~retpc_var fn v)
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `af_inst_image fn i j` (qx_choose_then `gn` strip_assume_tac) >>
  `af_rewrite_inst (dfg_build_function gn) (af_compute_fn_var_info fn) i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ _` mp_tac >>
     simp[af_transform_inst_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by metis_tac[af_rewrite_inst_cases] >>
  `!v. MEM (Var v) i.inst_operands ==> ~retpc_var fn v` by
    (rpt strip_tac >> drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  `!src lit. af_extract_val_lit i = SOME (src,lit) \/
              af_extract_sub_val_lit i = SOME (src,lit) ==>
              MEM src i.inst_operands` by
    (simp[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
     metis_tac[MEM]) >>
  qpat_x_assum `j = af_transform_inst _ _ _` kall_tac >>
  qpat_x_assum `af_rewrite_inst _ _ _ = _` mp_tac >>
  simp[af_rewrite_inst_def, AllCaseEqs(), LET_THM] >> rpt strip_tac >> gvs[] >>
  qpat_assum `af_effective_base _ _ _ _ = Var _` (fn th =>
    mp_tac (Q.INST [`gn` |-> `gn`] (SPECL (snd (strip_comb (lhs (concl th))))
      affine_effective_base_avoids_retpc))) >>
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
  opaque_use_ok fn /\ MEM i (fn_insts fn) /\ af_inst_image fn i j /\
  walk_cert_inst ShapeO2 ctx fn s i ==>
  walk_cert_inst ShapeO2 ctx fn s j
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `j = i` >- simp[] >>
  drule_all affine_rewrite_operands >> strip_tac >>
  qpat_x_assum `af_inst_image fn i j` (qx_choose_then `gn` strip_assume_tac) >>
  `af_rewrite_inst (dfg_build_function gn) (af_compute_fn_var_info fn) i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ _` mp_tac >>
     simp[af_transform_inst_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  qpat_x_assum `j = af_transform_inst _ _ _` kall_tac >>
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
  af_inst_image fn i j ==>
  (if retpc_writer fn j then [j] else []) = (if retpc_writer fn i then [i] else []) /\
  retpc_use_from fn j /\ retpc_return fn j
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `retpc_use_from fn i /\ retpc_return fn i` by
    (fs[retpc_shape_ok_def, opaque_use_ok_def] >> metis_tac[]) >>
  Cases_on `j = i` >- asm_simp_tac bool_ss [] >>
  drule_all affine_rewrite_operands >> strip_tac >>
  qpat_x_assum `af_inst_image fn i j` (qx_choose_then `gn` strip_assume_tac) >>
  `af_rewrite_inst (dfg_build_function gn) (af_compute_fn_var_info fn) i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ _` mp_tac >>
     simp[af_transform_inst_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  qpat_x_assum `j = af_transform_inst _ _ _` kall_tac >>
  drule affine_rewrite_records >> strip_tac >>
  `~EXISTS (retpc_var fn) i.inst_outputs` by
    (simp[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >> rpt strip_tac >>
     qpat_x_assum `retpc_shape_ok fn`
       (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
       (qspecl_then [`i`, `e`] mp_tac) >> simp[]) >>
  simp[retpc_use_ok_def] >> metis_tac[]
QED

Theorem affine_retpc_transport[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  reachable_fn fn = fn /\ reachable_fn (af_transform_function fn) = af_transform_function fn ==>
  retpc_shape_ok (af_transform_function fn) /\ opaque_use_ok (af_transform_function fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`dst` |-> `af_transform_function fn`] retpc_frame_transport) >>
  asm_simp_tac bool_ss [] >> disch_then irule >>
  `!is js. LIST_REL (\i j. MEM i (fn_insts fn) /\ af_inst_image fn i j) is js ==>
      FILTER (retpc_writer fn) js = FILTER (retpc_writer fn) is /\
      EVERY (retpc_use_from fn) js /\ EVERY (retpc_return fn) js` by
    (Induct >> Cases_on `js` >> simp[] >> gen_tac >>
     DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
     rename1 `af_inst_image fn src out` >>
     drule_all affine_inst_retpc_frame >>
     DISCH_THEN (fn th =>
       strip_assume_tac (SIMP_RULE (srw_ss()) [] (CONJUNCT2 th)) >>
       assume_tac (CONV_RULE (BINOP_CONV (SIMP_CONV bool_ss [COND_RAND, COND_RATOR, APPEND]))
         (Q.AP_TERM `\xs. xs ++ FILTER (retpc_writer fn) is` (CONJUNCT1 th)))) >>
     asm_rewrite_tac[]) >>
  qpat_assum `!is js. LIST_REL _ is js ==> _` irule >>
  simp[LIST_REL_CONJ, af_transform_fn_insts, LIST_REL_EL_EQN, EL_MEM] >>
  metis_tac[LIST_REL_LENGTH, af_transform_fn_insts]
QED

Theorem affine_vars_in_source[local]:
  wf_function fn /\ wf_ssa fn /\ MEM v (fn_ir_vars (af_transform_function fn)) ==>
  MEM v (fn_ir_vars fn)
Proof
  strip_tac >>
  qpat_x_assum `MEM v (fn_ir_vars (af_transform_function fn))` mp_tac >>
  PURE_REWRITE_TAC[fn_ir_vars_member] >>
  disch_then (qx_choose_then `bb` (qx_choose_then `j` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) >>
  qpat_x_assum `MEM bb (af_transform_function fn).fn_blocks`
    (qx_choose_then `b` strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  qpat_x_assum `MEM j bb.bb_instructions`
    (qx_choose_then `i` strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  mp_tac (Q.SPEC `fn` af_transform_blocks) >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  `b < LENGTH fn.fn_blocks` by metis_tac[] >>
  qpat_assum `b < LENGTH fn.fn_blocks` (fn bound =>
    qpat_assum `!n. n < LENGTH fn.fn_blocks ==> _`
      (qspec_then `b` (strip_assume_tac o C MATCH_MP bound))) >>
  `i < LENGTH (EL b fn.fn_blocks).bb_instructions` by metis_tac[] >>
  qabbrev_tac `old = EL i (EL b fn.fn_blocks).bb_instructions` >>
  qpat_assum `i < LENGTH (EL b fn.fn_blocks).bb_instructions` (fn bound =>
    qpat_assum `!n. n < LENGTH (EL b fn.fn_blocks).bb_instructions ==> _`
      (qspec_then `i` (qx_choose_then `gn` strip_assume_tac o C MATCH_MP bound))) >>
  Cases_on `old.inst_opcode = PHI`
  >- (gvs[af_transform_inst_def] >> metis_tac[EL_MEM]) >>
  Cases_on `MEM v j.inst_outputs`
  >- (qexistsl_tac [`EL b fn.fn_blocks`, `old`] >>
      gvs[Abbr `old`, EL_MEM, af_transform_inst_outputs]) >>
  mp_tac (Q.SPECL [`fn`, `b`, `i`, `v`] af_transform_operands_available) >>
  impl_tac >- gvs[Abbr `old`, inst_uses_def, MEM_operand_vars_eq_Var] >>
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
  `!dfg info i. get_successors (af_transform_inst dfg info i) = get_successors i /\
     (af_transform_inst dfg info i).inst_id = i.inst_id` by
    (rpt gen_tac >> simp[af_transform_inst_id] >>
     rw[af_transform_inst_def, AllCaseEqs()] >>
     Cases_on `af_rewrite_inst dfg info i` >> simp[] >>
     drule affine_rewrite_records >> strip_tac >> simp[get_successors_def, is_terminator_def]) >>
  rpt conj_tac
  >- simp[fn_labels_def, af_transform_function_labels]
  >- (irule cfg_blocks_edges >> sym_tac >>
      mp_tac (Q.SPEC `fn` af_transform_blocks) >>
      simp[MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >> strip_tac >>
      rpt strip_tac >>
      `n < LENGTH fn.fn_blocks` by metis_tac[] >>
      first_x_assum drule >> strip_tac >>
      Cases_on `(EL n fn.fn_blocks).bb_instructions` >>
      Cases_on `(EL n (af_transform_function fn).fn_blocks).bb_instructions` >>
      gs[bb_succs_def, LAST_EL] >>
      rename1 `LENGTH old_tail = LENGTH new_tail` >>
      qpat_assum `!n'. _ ==> _`
        (qspec_then `LENGTH new_tail` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
      metis_tac[])
  >- (simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def] >>
      mp_tac (Q.SPEC `fn` af_transform_fn_insts) >>
      simp[MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >> metis_tac[]) >>
  qpat_x_assum `first_block_no_phi fn` mp_tac >>
  mp_tac (Q.SPEC `fn` af_transform_blocks) >>
  Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >>
  Cases_on `(af_transform_function fn).fn_blocks` >>
  simp[first_block_no_phi_def, EVERY_MEM] >>
  rpt strip_tac >> drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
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
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qspec_then `fn` assume_tac af_transform_fn_insts >>
     drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
     fs[EVERY_MEM] >> metis_tac[affine_instruction_shape]) >>
  simp[walk_cert_def, GSYM fn_labels_def] >> fs[wf_function_def, EVERY_MEM] >>
  metis_tac[affine_vars_in_source, wf_function_def, wf_ssa_def, ssa_form_icf_outputs_single_def]
QED
