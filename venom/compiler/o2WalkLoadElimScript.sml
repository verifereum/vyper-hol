Theory o2WalkLoadElim
Ancestors
  o2WalkLoadElimInstructions o2WalkLoadElimSupply o2WalkReachable o2WalkRetpcFrame
  o2WalkCertIntro o2WalkCert o2WalkSsaOutputs o2FnRowCheck
  loadElimDefs loadElimRoundStructure o1ContractMakeSsaPtrOk simplifyCfgRepairDataflow
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPassDispatcher irSupply
  o1PassContract o2PassContract o2UnitShapeDefs unitShapeDefs
  venomWf venomWfProps venomInst cfgWf icfOutputsSingle unitLabelMapIdentity list rich_list pred_set
  rtaSupplyProofs fmpStepBridge

Theorem le_walk_reachable[local]:
  all_reachable fn /\ wf_ssa fn /\ fn_inst_wf dst /\
  fn_labels dst = fn_labels fn /\ fn_cfg_edge dst = fn_cfg_edge fn /\
  fn_entry_label dst = fn_entry_label fn /\
  (!b i. MEM b dst.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI ==>
     (?bb. MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\ MEM i bb.bb_instructions) \/
     (!a v. MEM (a,v) (phi_pairs i.inst_operands) ==> fn_cfg_edge fn a b.bb_label)) ==>
  reachable_fn dst = dst
Proof
  strip_tac >>
  `fn_reachable dst = fn_reachable fn` by simp[FUN_EQ_THM, fn_reachable_def] >>
  match_mp_tac walk_reachable_from_insts >> conj_tac
  >- (fs[all_reachable_def, fn_labels_def] >> metis_tac[MEM_MAP]) >>
  rpt gen_tac >> strip_tac >> simp[reachable_inst_def] >>
  `filter_phi_ops (reachable_preds dst b.bb_label) i.inst_operands =
   i.inst_operands` suffices_by simp[] >>
  match_mp_tac filter_phi_ops_all_preds >> conj_tac
  >- (`inst_wf i` by metis_tac[fn_inst_wf_def] >>
      qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  `!a v. MEM (a,v) (phi_pairs i.inst_operands) ==> fn_cfg_edge fn a b.bb_label` by
    (first_x_assum (qspecl_then [`b`, `i`] mp_tac) >> simp[] >>
     strip_tac >> fs[wf_ssa_def, def_dominates_uses_def, phi_edge_uses_wf_def] >>
     metis_tac[]) >>
  rpt strip_tac >> simp[reachable_preds_def, MEM_FILTER, GSYM fn_labels_def] >>
  fs[fn_cfg_edge_def, fn_labels_def, all_reachable_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem le_walk_retpc[local]:
  reachable_fn fn = fn /\ reachable_fn dst = dst /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  (!i. MEM i (fn_insts fn) /\
       ~MEM i.inst_opcode [MLOAD; SLOAD; TLOAD; DLOAD; CALLDATALOAD; MSTORE; SSTORE; TSTORE] ==>
       MEM i (fn_insts dst)) /\
  (!i. MEM i (fn_insts dst) ==>
       MEM i (fn_insts fn) \/
       (MEM i.inst_opcode [PHI; ASSIGN; NOP] /\
        !v. retpc_var fn v ==> ~MEM v i.inst_outputs /\ ~MEM (Var v) i.inst_operands)) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`fn` |-> `fn`] (BETA_RULE retpc_frame_transport_members)) >>
  asm_simp_tac bool_ss [EVERY_MEM] >>
  `!i. MEM i (fn_insts dst) /\ ~MEM i (fn_insts fn) ==>
       MEM i.inst_opcode [PHI; ASSIGN; NOP] /\
       !v. retpc_var fn v ==> ~MEM v i.inst_outputs /\ ~MEM (Var v) i.inst_operands` by
    metis_tac[] >>
  qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  conj_tac
  >- (gen_tac >> disch_tac >> EQ_TAC >> disch_tac
      >- (Cases_on `MEM i (fn_insts fn)` >> simp[] >>
          qpat_x_assum `!i. MEM i (fn_insts dst) /\ ~MEM i (fn_insts fn) ==> _`
            (qspec_then `i` mp_tac) >> simp[] >>
          gvs[EXISTS_MEM] >> metis_tac[]) >>
      qpat_assum `!i. MEM i (fn_insts fn) /\ _ ==> MEM i (fn_insts dst)`
        (qspec_then `i` irule) >> simp[] >>
      `MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
        (fs[EXISTS_MEM] >> metis_tac[]) >>
      fs[]) >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >> disch_tac >> Cases_on `MEM i (fn_insts fn)`
      >- (qpat_assum `reachable_fn fn = fn` (fn eq =>
            qpat_assum `!inst. MEM inst (fn_insts (reachable_fn fn)) /\ _ ==> _`
              (match_mp_tac o PURE_REWRITE_RULE [eq] o Q.SPEC `i`)) >>
          asm_simp_tac bool_ss []) >>
      qpat_assum `!i. MEM i (fn_insts dst) /\ ~MEM i (fn_insts fn) ==> _`
        (qspec_then `i` mp_tac) >> fs[] >> metis_tac[]) >>
  rpt strip_tac >> Cases_on `MEM i (fn_insts fn)`
  >- metis_tac[opaque_use_ok_retpc_use] >>
  qpat_assum `!i. MEM i (fn_insts dst) /\ ~MEM i (fn_insts fn) ==> _`
    (qspec_then `i` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem le_walk_insts[local]:
  o1_fn_shape_at ShapeO2 ctx fn /\
  fn_inst_wf dst /\
  (!i. MEM i (fn_insts dst) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids) /\
  (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts fn) \/
    (inst_shape_ok_at ShapeO2 i /\ MEM i.inst_opcode [PHI; ASSIGN; NOP] /\
     !l. MEM (Label l) i.inst_operands ==> MEM l (fn_labels fn))) ==>
  EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts dst)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule walk_cert_insts_self >> simp[EVERY_MEM] >> strip_tac >>
  qx_gen_tac `i` >> disch_tac >> Cases_on `MEM i (fn_insts fn)` >- metis_tac[] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_MEM] >>
  qpat_x_assum `!i. MEM i (fn_insts dst) ==> MEM i (fn_insts fn) \/ _`
    (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
  simp[walk_cert_inst_def, inst_label_refs_ok_at_def, is_param_opcode_def] >>
  metis_tac[]
QED

Theorem le_walk_cert[local]:
  all_reachable fn /\ wf_ssa fn /\ o1_fn_shape_at ShapeO2 ctx fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  load_elim_function_supplied s fn = (out.fpo_function,out.fpo_supply) /\
  out.fpo_label_map = [] ==>
  walk_cert ShapeO2 "" ctx s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  qabbrev_tac `dst = out.fpo_function` >>
  qabbrev_tac `t = out.fpo_supply` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
   ssa_form fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
   EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, wf_ssa_def] >>
  mp_tac (Q.INST [`s` |-> `s`, `fn` |-> `fn`] (BETA_RULE walk_load_elim_instructions)) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `dst` mp_tac) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`] walk_load_elim_supply) >>
  simp[] >> strip_tac >>
  `reachable_fn dst = dst` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`] le_walk_reachable) >> simp[] >> metis_tac[]) >>
  `retpc_shape_ok dst /\ opaque_use_ok dst` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`] le_walk_retpc) >>
     asm_simp_tac bool_ss [mssa_reachable_fn_identity] >>
     simp[fn_insts_MEM] >> metis_tac[]) >>
  `!i. MEM i (fn_insts dst) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids` by
    (fs[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >>
     metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts dst)` by
    (irule le_walk_insts >> asm_simp_tac bool_ss [] >>
     simp[fn_insts_MEM] >> metis_tac[]) >>
  `EVERY bb_well_formed dst.fn_blocks /\ fn_inst_ids_distinct dst` by fs[wf_function_def, EVERY_MEM] >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
  qpat_x_assum `Abbrev (dst = _)` (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (t = _)` (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  fs[ir_supply_inst_ok_def, EVERY_MEM, IS_PREFIX] >>
  metis_tac[ssa_form_icf_outputs_single_def]
QED

Theorem o2_walk_cert_load_elim:
  MEM k [16; 25; 43] /\ o2_fn_row k fn /\
  fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `load_elim_function_supplied s fn = (out.fpo_function,out.fpo_supply) /\
   out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `load_elim_function_supplied s fn` >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
     strip_tac >> gvs[]) >>
  irule le_walk_cert >> simp[] >>
  fs[o2_fn_row_def]
QED
