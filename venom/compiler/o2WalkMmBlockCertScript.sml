Theory o2WalkMmBlockCert
Ancestors
  o2WalkMmLocalFrame o2WalkMmLocalSyntax o2WalkMmSupply o2WalkMmGeometry
  mmSupplySsaProofs mmSupplyWfProofs mmLocalStructureProofs mmLocalPrefix mmWfProofs
  o2WalkCert o2WalkRetpcFrame o1ContractMakeSsaPtrOk o1PassContract
  copyPhiVarOrigin o2UnitShapeDefs unitShapeDefs
  venomWf venomWfProps venomInst irSupply venomFnScheduleRunner irSupplyFreshProps
  cfgWf list pair stackPlanTypes unitLabelMapIdentity venomFnInstsProofs rtaSupplyProofs

Overload mm_edited[local] =
  ``\i. MEM i.inst_opcode
    [NOP; MSTORE; MLOAD; CALLDATALOAD; DLOAD; MCOPY; CALLDATACOPY; DLOADBYTES; CALLDATASIZE]``

Overload mm_generated[local] =
  ``\s i. mm_edited i /\
    (!l. ~MEM (Label l) i.inst_operands) /\
    (i.inst_opcode = CALLDATASIZE ==> i.inst_operands = []) /\
    !v. MEM v (inst_ir_vars i) ==> isPREFIX "formal_var_" v /\ ~MEM v s.irs_used_vars``

Theorem mm_generated_walk_inst:
  inst_wf i /\ mm_edited i /\ (!l. ~MEM (Label l) i.inst_operands) /\
  (i.inst_opcode = CALLDATASIZE ==> i.inst_operands = []) /\
  (MEM i.inst_id (fn_ir_inst_ids root) \/ ~MEM i.inst_id reserved.irs_used_inst_ids) ==>
  walk_cert_inst ShapeO2 ctx root reserved i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[walk_cert_inst_def, inst_label_refs_ok_at_def] >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[is_label_operand_def] >> metis_tac[]) >>
  qpat_x_assum `mm_edited i` mp_tac >> simp[MEM] >>
  strip_tac >> simp[Once inst_shape_ok_at_def, is_read0_opcode_def, is_param_opcode_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def]
QED

Theorem mm_block_edit_origins[local]:
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (b,t) /\
  n < LENGTH fn.fn_blocks /\ dst = fn with fn_blocks := LUPDATE b n fn.fn_blocks ==>
  !i. MEM i (fn_insts dst) ==> MEM i (fn_insts fn) \/ mm_generated s i
Proof
  strip_tac >>
  drule mm_walk_local_output >>
  simp[EVERY_MEM, Excl "isPREFIX"] >> strip_tac >>
  simp[fn_insts_def, fn_insts_blocks_MEM, PULL_EXISTS, Excl "isPREFIX"] >>
  rpt strip_tac >>
  drule MEM_LUPDATE_E >> strip_tac >> fs[Excl "isPREFIX"] >>
  metis_tac[EL_MEM]
QED

Theorem mm_block_edit_keeps[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn s fn /\ n < LENGTH fn.fn_blocks /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (b,t) /\
  dst = fn with fn_blocks := LUPDATE b n fn.fn_blocks ==>
  !i. MEM i (fn_insts fn) /\ ~mm_edited i ==> MEM i (fn_insts dst)
Proof
  strip_tac >>
  simp[fn_insts_def, fn_insts_blocks_MEM, PULL_EXISTS] >>
  rpt strip_tac >>
  qpat_x_assum `MEM _ fn.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `k < LENGTH fn.fn_blocks` >>
  Cases_on `k = n`
  >- (qexists_tac `b` >> simp[MEM_LUPDATE, GSYM CONJ_ASSOC] >>
      match_mp_tac (Q.INST [`index` |-> `n`] (BETA_RULE mm_walk_local_keeps_retained)) >> fs[]) >>
  qexists_tac `EL k dst.fn_blocks` >>
  conj_tac >- (asm_simp_tac bool_ss [ir_function_accfupds, combinTheory.K_THM] >>
                irule EL_MEM >> simp[]) >> fs[EL_LUPDATE]
QED

Theorem mm_retpc_var_supply_member:
  retpc_var fn v /\ ir_supply_covers_fn s fn ==> MEM v s.irs_used_vars
Proof
  simp[retpc_var_def] >> strip_tac >>
  drule copy_phi_var_has_writer >> strip_tac >>
  fs[ir_supply_covers_fn_def, fn_ir_vars_member, list_subset_def, EVERY_MEM] >>
  metis_tac[fn_insts_MEM]
QED

Theorem mm_walk_reserved_id:
  ir_supply_inst_ok reserved /\ ir_supply_extends reserved s /\ s.irs_next_inst <= id ==>
  ~MEM id reserved.irs_used_inst_ids
Proof
  simp[ir_supply_inst_ok_def, ir_supply_extends_def, EVERY_MEM] >>
  rpt strip_tac >>
  `id < reserved.irs_next_inst` by metis_tac[] >>
  `id < s.irs_next_inst` by metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS] >>
  fs[arithmeticTheory.NOT_LESS]
QED

Theorem mm_walk_retained_id:
  EVERY (walk_cert_inst sh ctx root reserved) (fn_insts fn) /\
  MEM id (fn_ir_inst_ids fn) ==>
  MEM id (fn_ir_inst_ids root) \/ ~MEM id reserved.irs_used_inst_ids
Proof
  simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def,
       MEM_MAP, EVERY_MEM] >>
  strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
    (drule_then (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [walk_cert_inst_def])) >>
  simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP]
QED

Theorem mm_block_retpc[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ reachable_fn fn = fn /\ reachable_fn dst = dst /\
  ir_supply_covers_fn s fn /\
  (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts fn) \/ mm_generated s i) /\
  (!i. MEM i (fn_insts fn) /\ ~mm_edited i ==> MEM i (fn_insts dst)) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v. retpc_var fn v ==> MEM v s.irs_used_vars` by
    metis_tac[mm_retpc_var_supply_member] >>
  `!i. mm_generated s i ==> !v. retpc_var fn v ==>
       ~MEM v i.inst_outputs /\ ~MEM (Var v) i.inst_operands` by
    (simp[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
     metis_tac[]) >>
  match_mp_tac (Q.INST [`fn` |-> `fn`] (BETA_RULE retpc_frame_transport_members)) >>
  asm_simp_tac bool_ss [EVERY_MEM, EXISTS_MEM, MEM, BETA_THM] >>
  qpat_x_assum `retpc_shape_ok fn` (mp_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  asm_simp_tac bool_ss [EXISTS_MEM, MEM, BETA_THM] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i. MEM i (fn_insts dst) /\ ~MEM i (fn_insts fn) ==> mm_generated s i` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!i. MEM i (fn_insts dst) ==> _` (mp_tac o Q.SPEC `i`) >>
     asm_rewrite_tac[]) >>
  `!i. mm_generated s i ==> ~MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI; RET; RETFMP; DRET]` by
    (gen_tac >> disch_then (strip_assume_tac o SIMP_RULE bool_ss [MEM, BETA_THM] o CONJUNCT1) >>
     simp[]) >>
  rpt conj_tac
  >- (gen_tac >> disch_tac >> eq_tac >> strip_tac
      >- (Cases_on `MEM i (fn_insts fn)` >> simp[] >>
          `mm_generated s i` by metis_tac[] >>
          `~MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI; RET; RETFMP; DRET]` by metis_tac[] >>
          fs[MEM, Excl "isPREFIX"] >> metis_tac[]) >>
      `MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI]` by
        (qpat_x_assum `i.inst_opcode = RETPC_PARAM \/ _` strip_assume_tac >> simp[] >>
         qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
           (drule_all_then strip_assume_tac) >> simp[]) >>
      qpat_x_assum `!i. MEM i (fn_insts fn) /\ _ ==> MEM i (fn_insts dst)`
        (match_mp_tac o Q.SPEC `i`) >>
      fs[Excl "isPREFIX"])
  >- (rpt strip_tac >>
      `MEM i (fn_insts fn)` by
        (Cases_on `MEM i (fn_insts fn)` >> simp[] >>
         `mm_generated s i` by metis_tac[] >>
         `~MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI; RET; RETFMP; DRET]` by metis_tac[] >>
         fs[MEM, Excl "isPREFIX"]) >>
      metis_tac[]) >>
  rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (Cases_on `MEM i (fn_insts fn)` >> simp[] >>
     `mm_generated s i` by metis_tac[] >>
     metis_tac[]) >>
  metis_tac[opaque_use_ok_retpc_use]
QED

Theorem mm_block_ids_member:
  MEM b fn.fn_blocks /\ MEM id (MAP (\i. i.inst_id) b.bb_instructions) ==>
  MEM id (fn_ir_inst_ids fn)
Proof
  simp[fn_ir_inst_ids_def, block_ir_inst_ids_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem mm_walk_block_step:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  first_block_no_phi fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  ir_supply_covers_fn s fn /\ n < LENGTH fn.fn_blocks /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (b,t) /\
  dst = fn with fn_blocks := LUPDATE b n fn.fn_blocks /\
  ir_supply_extends reserved s /\ ir_supply_inst_ok reserved /\
  EVERY (walk_cert_inst ShapeO2 ctx root reserved) (fn_insts fn) ==>
  fn_inst_wf dst /\ wf_function dst /\ wf_ssa dst /\ all_reachable dst /\
  ir_supply_covers_fn t dst /\ ir_supply_extends reserved t /\
  fn_labels dst = fn_labels fn /\ fn_cfg_edge dst = fn_cfg_edge fn /\
  first_block_no_phi dst /\ retpc_shape_ok dst /\ opaque_use_ok dst /\
  EVERY (walk_cert_inst ShapeO2 ctx root reserved) (fn_insts dst) /\
  (!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_local_prefix fn s n 4 = (b,t)` by metis_tac[mm_local_supply_prefix] >>
  mp_tac (Q.INST [`fn0` |-> `fn`, `fn` |-> `dst`, `supply` |-> `s`,
    `index` |-> `n`, `k` |-> `4`, `bb` |-> `b`, `sk` |-> `t`] mm_local_prefix_structure) >>
  (impl_tac >- asm_simp_tac bool_ss [arithmeticTheory.LESS_EQ_REFL]) >>
  strip_tac >>
  drule_all_then strip_assume_tac (BETA_RULE mm_local_geometry) >>
  drule_then strip_assume_tac (BETA_RULE mm_cfg_projection) >>
  mp_tac (BETA_RULE mm_block_edit_origins) >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_tac >>
  mp_tac (BETA_RULE mm_block_edit_keeps) >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_tac >>
  `retpc_shape_ok dst /\ opaque_use_ok dst` by
    (irule (BETA_RULE mm_block_retpc) >>
     asm_simp_tac bool_ss [mssa_reachable_fn_identity] >>
     metis_tac[mssa_reachable_fn_identity]) >>
  `ir_supply_extends reserved t` by metis_tac[mm_local_supply_extends, ir_supply_extends_trans] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL n fn.fn_blocks).bb_instructions) /\
   EVERY (\i. i.inst_id < s.irs_next_inst) (EL n fn.fn_blocks).bb_instructions` by
    (conj_tac >- metis_tac[fn_inst_ids_block_distinct, wf_function_def, EL_MEM] >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `ir_supply_covers_fn s fn`
       (mp_tac o SIMP_RULE bool_ss [ir_supply_covers_fn_def, EVERY_MEM]) >>
     metis_tac[mm_block_ids_member, MEM_MAP, EL_MEM]) >>
  drule_all_then strip_assume_tac transform_block_supply_ids >>
  `EVERY (walk_cert_inst ShapeO2 ctx root reserved) (fn_insts dst)` by
    (simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
      Cases_on `MEM i (fn_insts fn)`
      >- metis_tac[EVERY_MEM] >>
      `mm_generated s i` by
        (qpat_assum `!i. MEM i (fn_insts dst) ==> _` drule >>
         qpat_assum `~MEM i (fn_insts fn)` (fn th => simp_tac bool_ss [th])) >>
      `MEM i b.bb_instructions` by
        (qpat_assum `MEM i (fn_insts dst)`
           (mp_tac o SIMP_RULE bool_ss [fn_insts_MEM]) >>
         asm_simp_tac bool_ss [ir_function_accfupds, combinTheory.K_THM] >>
         strip_tac >>
         drule MEM_LUPDATE_E >> strip_tac >> gvs[Excl "isPREFIX"] >>
         metis_tac[fn_insts_MEM]) >>
      match_mp_tac (BETA_RULE mm_generated_walk_inst) >>
      asm_simp_tac bool_ss [] >>
      `inst_wf i` by
        (qpat_assum `fn_inst_wf dst` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
         metis_tac[fn_insts_MEM]) >>
      asm_simp_tac bool_ss [] >>
      qpat_assum `!i. MEM i b.bb_instructions ==> _` drule >> strip_tac
      >- metis_tac[mm_walk_retained_id, mm_block_ids_member, EL_MEM] >>
      metis_tac[mm_walk_reserved_id]) >>
  `!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v` by
    (simp_tac bool_ss [fn_ir_vars_member, GSYM MEM_APPEND, GSYM inst_ir_vars_def] >>
     rpt strip_tac >>
     `MEM inst (fn_insts dst)` by metis_tac[fn_insts_MEM] >>
     Cases_on `MEM inst (fn_insts fn)`
     >- metis_tac[fn_insts_MEM] >>
     qpat_assum `!i. MEM i (fn_insts dst) ==> _` drule >>
     qpat_assum `~MEM inst (fn_insts fn)` (fn th => simp_tac bool_ss [th]) >> metis_tac[]) >>
  metis_tac[]
QED
