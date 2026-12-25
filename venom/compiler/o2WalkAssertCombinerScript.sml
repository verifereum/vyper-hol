Theory o2WalkAssertCombiner
Ancestors
  acSupplyProofs acBlockTransformProofs assertCombinerDefs
  o2WalkReachable o2WalkRetpcFrame o2WalkCertIntro o2WalkCert o2WalkSsaOutputs o2FnRowCheck
  o2WalkBlockCfg o1PassContract o2PassContract o2UnitShapeDefs unitShapeDefs o1ContractMakeSsaPtrOk
  venomPassDispatcher venomFnScheduleRunner venomFnScheduleRunnerProps irSupply
  irSupplyFreshProps venomWf venomInst venomFnInstsProofs cfgWf icfOutputsSingle
  dfgAnalysisProps dfgDefs unitLabelMapIdentity rtaSupplyProofs fmpStepBridge
  stackPlanTypes copyPhiVarOrigin list rich_list pair alist pred_set

Overload ac_operand_ok[local] =
  ``\fn op. ~is_label_operand op /\
    !v. op = Var v ==> ~retpc_var fn v /\
      (MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v)``

Overload ac_edited[local] =
  ``\fn i. MEM i.inst_opcode [OR; ISZERO; ASSERT] /\
    EVERY (ac_operand_ok fn) i.inst_operands /\
    EVERY (\v. ~retpc_var fn v /\ isPREFIX "formal_var_" v) i.inst_outputs``

Overload ac_struct_rel[local] =
  ``\fn b dst. dst.bb_label = b.bb_label /\ bb_succs dst = bb_succs b /\
    (!i. MEM i b.bb_instructions /\ i.inst_opcode <> ASSERT ==> MEM i dst.bb_instructions) /\
    (!j. MEM j dst.bb_instructions ==> MEM j b.bb_instructions \/ ac_edited fn j)``

Theorem ac_iszero_walk_operand[local]:
  !dfg visited op pred.
    ac_get_iszero_operand dfg visited op = SOME pred ==>
    ?v i. dfg_get_def dfg v = SOME i /\ i.inst_opcode = ISZERO /\
      i.inst_operands = [pred] /\ ~is_label_operand pred
Proof
  ho_match_mp_tac ac_get_iszero_operand_ind >>
  rpt gen_tac >> strip_tac >>
  simp[Once ac_get_iszero_operand_def] >>
  BasicProvers.every_case_tac >>
  simp[is_label_operand_def] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem ac_scan_walk_operands[local]:
  opaque_use_ok fn /\
  MEM mc (ac_scan_block (dfg_build_function fn) is NONE) ==>
  ac_operand_ok fn mc.mc_first_pred /\ ac_operand_ok fn mc.mc_second_pred
Proof
  strip_tac >>
  qspecl_then [`dfg_build_function fn`, `is`, `NONE`, `mc`, `ac_operand_ok fn`]
    mp_tac ac_scan_block_preds >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> impl_tac
  >- (simp[Excl "isPREFIX"] >> rpt strip_tac >>
      drule_then strip_assume_tac ac_iszero_walk_operand >>
      drule dfg_build_function_correct >> strip_tac >>
      `MEM i (fn_insts fn)` by metis_tac[] >>
      simp[Excl "isPREFIX"] >> rpt strip_tac >> gvs[Excl "isPREFIX"]
      >~ [`F`]
      >- (`MEM (Var v) i.inst_operands` by simp[] >>
          drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
      fs[fn_ir_vars_member, fn_insts_def, fn_insts_blocks_MEM, inst_uses_def,
         MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
      disj1_tac >> qexistsl [`bb`,`i`] >> simp[]) >>
  simp_tac bool_ss []
QED

Theorem ac_mint_walk_var[local]:
  ir_supply_covers_fn s fn /\ fresh_ir_var s = (v,t) ==>
  ~retpc_var fn v /\ isPREFIX "formal_var_" v
Proof
  strip_tac >> drule fresh_ir_var_contract >> simp[IS_PREFIX_APPEND, Excl "isPREFIX"] >>
  strip_tac >> strip_tac >> fs[retpc_var_def] >>
  drule copy_phi_var_has_writer >> strip_tac >>
  fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_member,
     fn_insts_def, fn_insts_blocks_MEM, Excl "isPREFIX"] >>
  metis_tac[]
QED

Theorem ac_walk_chunk[local]:
  ir_supply_covers_fn s fn /\
  ac_merge_inst cs mp s i = (mp',out,t) /\
  (!mc. MEM mc cs ==> ac_operand_ok fn mc.mc_first_pred /\ ac_operand_ok fn mc.mc_second_pred) /\
  (!id op. MEM (id,op) mp ==> ac_operand_ok fn op) /\
  (!mc. MEM mc cs /\ (mc.mc_first_id = i.inst_id \/ mc.mc_second_id = i.inst_id) ==>
    i.inst_opcode = ASSERT) /\
  inst_wf i ==>
  (!id op. MEM (id,op) mp' ==> ac_operand_ok fn op) /\
  (!j. MEM j out ==> j = i \/ ac_edited fn j) /\
  (i.inst_opcode <> ASSERT ==> out = [i])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ac_merge_inst _ _ _ _ = _` mp_tac >>
  simp[ac_merge_inst_def, mk_inst_def, Excl "isPREFIX"] >>
  Cases_on `FIND (\mc. mc.mc_second_id = i.inst_id) cs` >> simp[Excl "isPREFIX"]
  >- (IF_CASES_TAC >> strip_tac >> gvs[EXISTS_MEM, Excl "isPREFIX"] >> metis_tac[]) >>
  rename1 `FIND _ _ = SOME mc` >>
  `MEM mc cs /\ mc.mc_second_id = i.inst_id` by (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[Excl "isPREFIX"]) >>
  `i.inst_opcode = ASSERT` by metis_tac[] >>
  `i.inst_outputs = []` by fs[Once inst_wf_def] >>
  qabbrev_tac `p = case ALOOKUP mp mc.mc_first_id of
                      NONE => mc.mc_first_pred | SOME p => p` >>
  `ac_operand_ok fn p /\ ac_operand_ok fn mc.mc_second_pred` by
    (qunabbrev_tac `p` >> Cases_on `ALOOKUP mp mc.mc_first_id` >>
     simp[Excl "isPREFIX"] >> imp_res_tac ALOOKUP_MEM >> metis_tac[]) >>
  Cases_on `p = mc.mc_second_pred`
  >- (simp[Excl "isPREFIX"] >> IF_CASES_TAC >> strip_tac >>
      gvs[Excl "isPREFIX"] >> metis_tac[]) >>
  Cases_on `fresh_inst_id s` >>
  rename1 `fresh_inst_id s = (or_id,s1)` >>
  Cases_on `fresh_ir_var s1` >>
  rename1 `fresh_ir_var s1 = (or_v,s2)` >>
  Cases_on `fresh_inst_id s2` >>
  rename1 `fresh_inst_id s2 = (iz_id,s3)` >>
  Cases_on `fresh_ir_var s3` >>
  rename1 `fresh_ir_var s3 = (iz_v,s4)` >>
  `ir_supply_covers_fn s1 fn /\ ir_supply_covers_fn s2 fn /\
   ir_supply_covers_fn s3 fn` by
    metis_tac[ac_supply_covers_fn_extends, fresh_inst_id_ir_supply_extends,
              fresh_ir_var_ir_supply_extends] >>
  `~retpc_var fn or_v /\ isPREFIX "formal_var_" or_v /\
   ~retpc_var fn iz_v /\ isPREFIX "formal_var_" iz_v` by metis_tac[ac_mint_walk_var] >>
  simp[Excl "isPREFIX"] >> IF_CASES_TAC >> strip_tac >>
  gvs[is_label_operand_def, Excl "isPREFIX"] >>
  rpt conj_tac >> rpt strip_tac >> gvs[is_label_operand_def, Excl "isPREFIX"] >>
  metis_tac[]
QED

Theorem ac_walk_list[local]:
  !is mp s out t.
    ir_supply_covers_fn s fn /\ ac_merge_insts cs mp s is = (out,t) /\
    (!mc. MEM mc cs ==> ac_operand_ok fn mc.mc_first_pred /\ ac_operand_ok fn mc.mc_second_pred) /\
    (!id op. MEM (id,op) mp ==> ac_operand_ok fn op) /\
    (!i mc. MEM i is /\ MEM mc cs /\ (mc.mc_first_id = i.inst_id \/ mc.mc_second_id = i.inst_id) ==>
         i.inst_opcode = ASSERT) /\
    EVERY inst_wf is ==>
    (!j. MEM j out ==> MEM j is \/ ac_edited fn j) /\
    (!i. MEM i is /\ i.inst_opcode <> ASSERT ==> MEM i out)
Proof
  Induct >- simp[ac_merge_insts_def] >>
  rpt gen_tac >>
  Cases_on `ac_merge_inst cs mp s h` >> Cases_on `r` >>
  rename1 `ac_merge_inst cs mp s h = (mid,a,u)` >>
  Cases_on `ac_merge_insts cs mid u is` >>
  rename1 `ac_merge_insts cs mid u is = (b,w)` >>
  asm_simp_tac bool_ss [Once ac_merge_insts_def, pairTheory.pair_case_thm,
    pairTheory.PAIR_EQ, MEM, EVERY_DEF, BETA_THM] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!mc. MEM mc cs /\ (mc.mc_first_id = h.inst_id \/ mc.mc_second_id = h.inst_id) ==>
    h.inst_opcode = ASSERT` by metis_tac[] >>
  drule_all_then strip_assume_tac (BETA_RULE ac_walk_chunk) >>
  drule_then strip_assume_tac ac_merge_inst_fresh >>
  `ir_supply_covers_fn u fn` by metis_tac[ac_supply_covers_fn_extends] >>
  qpat_x_assum `!mp s out t. _` (qspecl_then [`mid`,`u`,`b`,`w`] mp_tac) >>
  impl_tac >- (asm_simp_tac bool_ss [BETA_THM] >> metis_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `a ++ b = out` (SUBST_ALL_TAC o SYM) >>
  simp_tac bool_ss [MEM_APPEND, BETA_THM] >>
  conj_tac >> rpt strip_tac
  >~ [`MEM h a \/ MEM h b`]
  >- (qpat_x_assum `h = _` SUBST_ALL_TAC >> disj1_tac >>
      qpat_assum `_ <> ASSERT ==> a = [_]` drule >> simp[]) >>
  fs[MEM, Excl "isPREFIX"] >> metis_tac[]
QED

Theorem ac_walk_block_insts[local]:
  fn_inst_wf fn /\ wf_function fn /\ opaque_use_ok fn /\ MEM b fn.fn_blocks /\
  ir_supply_covers_fn s fn /\ ac_transform_block (dfg_build_function fn) s b = (dst,t) ==>
  (!j. MEM j dst.bb_instructions ==> MEM j b.bb_instructions \/ ac_edited fn j) /\
  (!i. MEM i b.bb_instructions /\ i.inst_opcode <> ASSERT ==> MEM i dst.bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ac_transform_block _ _ _ = _` mp_tac >>
  simp[ac_transform_block_def, AllCaseEqs(), Excl "isPREFIX"] >> strip_tac >>
  drule_at (Pat `ac_merge_insts _ _ _ _ = _`) (BETA_RULE ac_walk_list) >>
  disch_then (qspec_then `fn` mp_tac) >>
  impl_tac >-
    (simp[Excl "isPREFIX"] >> rpt conj_tac
     >- metis_tac[BETA_RULE ac_scan_walk_operands]
     >- metis_tac[ac_scan_names_asserts, fn_inst_ids_block_distinct, wf_function_def] >>
     fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[]) >>
  qpat_x_assum `_ = dst` (SUBST_ALL_TAC o SYM) >> simp[Excl "isPREFIX"]
QED

Theorem ac_walk_blocks[local]:
  !bs s bs' t.
    fn_inst_wf fn /\ wf_function fn /\ opaque_use_ok fn /\ ir_supply_covers_fn s fn /\
    EVERY (\b. MEM b fn.fn_blocks) bs /\
    ac_transform_blocks (dfg_build_function fn) s bs = (bs',t) ==>
    LIST_REL (ac_struct_rel fn) bs bs'
Proof
  Induct >- simp[ac_transform_blocks_def] >>
  simp_tac (srw_ss()) [Once ac_transform_blocks_def, Excl "isPREFIX"] >>
  rpt gen_tac >>
  Cases_on `ac_transform_block (dfg_build_function fn) s h` >>
  rename1 `ac_transform_block _ _ _ = (b,u)` >>
  Cases_on `ac_transform_blocks (dfg_build_function fn) u bs` >>
  simp[Excl "isPREFIX"] >> strip_tac >> gvs[Excl "isPREFIX"] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) h.bb_instructions) /\ bb_well_formed h` by
    (fs[wf_function_def, EVERY_MEM, Excl "isPREFIX"] >>
     metis_tac[fn_inst_ids_block_distinct]) >>
  drule_all_then strip_assume_tac ac_transform_block_shape >>
  drule_all_then strip_assume_tac (BETA_RULE ac_walk_block_insts) >>
  drule ac_transform_block_label >> strip_tac >>
  drule ac_transform_block_extends >> strip_tac >>
  `ir_supply_covers_fn u fn` by metis_tac[ac_supply_covers_fn_extends] >>
  qpat_assum `!s bs t. _` drule_all >> fs[MEM, Excl "isPREFIX"]
QED

Theorem ac_walk_retpc[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ reachable_fn fn = fn /\ reachable_fn dst = dst /\
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode <> ASSERT ==> MEM i (fn_insts dst)) /\
  (!j. MEM j (fn_insts dst) ==> MEM j (fn_insts fn) \/ ac_edited fn j) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  match_mp_tac (Q.INST [`fn` |-> `fn`, `ops` |-> `[OR; ISZERO; ASSERT]`]
    retpc_frame_transport_opcode_edits) >>
  simp[Excl "isPREFIX"] >> conj_tac
  >- (rpt strip_tac >> fs[]) >>
  rpt strip_tac >>
  `ac_edited fn i` by metis_tac[] >>
  fs[EVERY_MEM, Excl "isPREFIX"] >>
  metis_tac[]
QED

Theorem ac_edited_inst_cert[local]:
  ac_edited fn i /\ inst_wf i /\
  (MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids) ==>
  walk_cert_inst ShapeO2 ctx fn s i
Proof
  simp[MEM, EVERY_MEM, Excl "isPREFIX"] >> strip_tac >>
  `!op. MEM op i.inst_operands ==> ~is_label_operand op` by metis_tac[] >>
  `!l. ~MEM (Label l) i.inst_operands` by
    (rpt strip_tac >> first_x_assum drule >> simp[is_label_operand_def]) >>
  simp[walk_cert_inst_def, inst_shape_ok_at_def, inst_label_refs_ok_at_def,
       is_read0_opcode_def, Once o2_label_positions_ok_def, is_param_opcode_def] >>
  simp[Once label_positions_ok_def, EVERY_MEM]
QED

Theorem ac_walk_cert[local]:
  all_reachable fn /\ wf_ssa fn /\ o1_fn_shape_at ShapeO2 ctx fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  ac_transform_function s fn = (out.fpo_function,out.fpo_supply) /\
  out.fpo_label_map = [] ==>
  walk_cert ShapeO2 "formal_var_" ctx s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  qabbrev_tac `dst = out.fpo_function` >>
  qabbrev_tac `t = out.fpo_supply` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ ssa_form fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, wf_ssa_def] >>
  `wf_function dst /\ fn_inst_wf dst /\ ssa_form dst /\ ir_supply_inst_ok t` by
    metis_tac[ac_transform_function_wf_function, ac_transform_function_fn_inst_wf,
      ac_transform_function_ssa_form, ac_transform_function_supply, FST, SND] >>
  Cases_on `ac_transform_blocks (dfg_build_function fn) s fn.fn_blocks` >>
  rename1 `ac_transform_blocks _ _ _ = (bs,u)` >>
  `dst = fn with fn_blocks := bs /\ t = u` by fs[ac_transform_function_def] >>
  `LIST_REL (ac_struct_rel fn) fn.fn_blocks dst.fn_blocks` by
    (irule (BETA_RULE ac_walk_blocks) >> simp[EVERY_MEM, Excl "isPREFIX"] >> metis_tac[]) >>
  `fn_labels dst = fn_labels fn` by
    (drule_then (mp_tac o MATCH_MP (SPEC_ALL ac_list_rel_labels)) ac_transform_blocks_rel >>
     simp[fn_labels_def]) >>
  `fn_entry_label dst = fn_entry_label fn` by
    (qpat_x_assum `fn_labels dst = fn_labels fn` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `fn.fn_blocks` >> Cases_on `dst.fn_blocks` >>
     simp[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  `fn_cfg_edge dst = fn_cfg_edge fn` by
    (irule walk_block_relation_cfg >>
     qexists_tac `ac_struct_rel fn` >> simp[Excl "isPREFIX"]) >>
  `first_block_no_phi dst` by
    (qpat_x_assum `first_block_no_phi fn` mp_tac >>
     qpat_x_assum `LIST_REL _ fn.fn_blocks dst.fn_blocks` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `fn.fn_blocks` >> Cases_on `dst.fn_blocks` >>
     simp[first_block_no_phi_def, LIST_REL_def, EVERY_MEM, Excl "isPREFIX"] >>
     rpt strip_tac >>
     qpat_assum `!j. MEM j _.bb_instructions ==> MEM j _.bb_instructions \/ _` drule >>
     simp[Excl "isPREFIX"] >> metis_tac[]) >>
  `reachable_fn dst = dst` by
    (irule walk_reachable_preserved_phis >> asm_simp_tac bool_ss [] >>
     qexists_tac `fn` >> asm_simp_tac bool_ss [] >> rpt strip_tac >>
     `MEM b dst.fn_blocks` by
       (qpat_assum `dst = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     drule_all_then
       (strip_assume_tac o SIMP_RULE (srw_ss()) [Excl "isPREFIX"])
       LIST_REL_MEM_IMP_R >>
     rename1 `MEM src fn.fn_blocks` >> qexists_tac `src` >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY (sym_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `i.inst_opcode = PHI` (fn opcode =>
       qpat_assum `!j. MEM j b.bb_instructions ==> _`
         (drule_then (mp_tac o PURE_REWRITE_RULE [opcode]))) >>
     simp[NoAsms, Excl "isPREFIX"]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_opcode <> ASSERT ==> MEM i (fn_insts dst)` by
    (simp_tac bool_ss [fn_insts_def, fn_insts_blocks_MEM, PULL_EXISTS] >>
     rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[Excl "isPREFIX"] >> metis_tac[]) >>
  `!j. MEM j (fn_insts dst) ==> MEM j (fn_insts fn) \/ ac_edited fn j` by
    (simp_tac bool_ss [fn_insts_def, fn_insts_blocks_MEM, PULL_EXISTS] >>
     rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> simp[Excl "isPREFIX"] >> metis_tac[]) >>
  `retpc_shape_ok dst /\ opaque_use_ok dst` by
    (`reachable_fn fn = fn` by metis_tac[mssa_reachable_fn_identity] >>
     match_mp_tac (Q.INST [`fn` |-> `fn`] ac_walk_retpc) >>
     asm_rewrite_tac[]) >>
  `!j. MEM j (fn_insts dst) ==>
       MEM j.inst_id (fn_ir_inst_ids fn) \/ ~MEM j.inst_id s.irs_used_inst_ids` by
    (drule ac_transform_blocks_fresh >>
     simp[rta_fresh_ext_def, fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids,
          fn_insts_def, MEM_MAP, Excl "isPREFIX"] >>
     strip_tac >> metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts dst)` by
    (`EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts fn)` by
       metis_tac[walk_cert_insts_self] >>
     simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >> rename1 `MEM j (fn_insts dst)` >>
     Cases_on `MEM j (fn_insts fn)` >- metis_tac[EVERY_MEM] >>
     irule ac_edited_inst_cert >> metis_tac[fn_inst_wf_def, fn_insts_MEM]) >>
  `!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v` by
    (rpt gen_tac >> disch_then
       (strip_assume_tac o ONCE_REWRITE_RULE [fn_ir_vars_member]) >>
     `MEM inst (fn_insts dst)` by
       (simp_tac bool_ss [fn_insts_MEM] >> qexists_tac `bb` >> asm_rewrite_tac[]) >>
     (Cases_on `MEM inst (fn_insts fn)`
      >- metis_tac[fn_ir_vars_member, fn_insts_MEM] >>
      `ac_edited fn inst` by metis_tac[] >>
      fs[EVERY_MEM, inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
      metis_tac[])) >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
  fs[wf_function_def, EVERY_MEM, ir_supply_inst_ok_def, Excl "isPREFIX"] >>
  metis_tac[ssa_form_icf_outputs_single_def]
QED

Theorem o2_walk_cert_assert_combiner:
  o2_fn_row 48 fn /\
  fn_pass_step rp (CFP_Simple VP_AssertCombiner) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `ac_transform_function s fn = (out.fpo_function,out.fpo_supply) /\
    out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `ac_transform_function s fn` >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
     strip_tac >> gvs[]) >>
  irule ac_walk_cert >> fs[o2_fn_row_def] >> metis_tac[]
QED
