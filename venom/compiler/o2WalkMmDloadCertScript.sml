Theory o2WalkMmDloadCert
Ancestors
  o2WalkMmDloadCases o2WalkMmRetpcRename o2WalkMmOperands o2WalkMmBlockCert
  o2WalkMmGeometry o2WalkRetpcFrame o2WalkCert mmDloadProofs mmTransform
  o1ContractMakeSsaPtrOk copyPhiVarOrigin fmpStepRetpcShape o1PassContract o2UnitShapeDefs unitShapeDefs
  mmWfProofs rtaSupplyProofs venomInstIdsProps venomInst venomWf cfgWf
  irSupply irSupplyFreshProps venomFnScheduleRunner list rich_list pair stackPlanTypes unitLabelMapIdentity venomFnInstsProofs

Overload mm_fresh[local] =
  ``\_:instruction st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)``

Overload mm_rename_ops[local] =
  ``\old new. MAP (\op. if op = Var old then Var new else op)``

Overload mm_dload_memory[local] =
  ``\i. MEM i.inst_opcode [NOP; DLOADBYTES; MLOAD]``

Overload mm_dload_renamed[local] =
  ``\fn i j. ?old new. ~retpc_var fn old /\ ~retpc_var fn new /\
          isPREFIX "formal_var_" new /\
          j = i with inst_operands := mm_rename_ops old new i.inst_operands``

Overload mm_dload_created[local] =
  ``\fn s j. mm_dload_memory j /\
    (!l. ~MEM (Label l) j.inst_operands) /\
    (!v. retpc_var fn v ==> ~MEM v j.inst_outputs /\ ~MEM (Var v) j.inst_operands) /\
    (!v. MEM v (inst_ir_vars j) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v) /\
    (MEM j.inst_id (fn_ir_inst_ids fn) \/ s.irs_next_inst <= j.inst_id)``

Overload mm_retpc_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var fn) i.inst_outputs \/
    ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
      ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``

Theorem mm_dload_input_operands[local]:
  MEM li (fn_insts fn) /\ li.inst_opcode = DLOAD /\ li.inst_operands = [src] /\
  MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\ store.inst_operands = [addr; Var old] /\
  EVERY (walk_cert_inst ShapeO2 ctx root reserved) (fn_insts fn) /\ opaque_use_ok fn ==>
  (!l. src <> Label l /\ addr <> Label l) /\
  (!v. (src = Var v \/ addr = Var v) ==> ~retpc_var fn v /\ MEM v (fn_ir_vars fn))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_shape_ok_at ShapeO2 li /\ inst_shape_ok_at ShapeO2 store` by
    metis_tac[EVERY_MEM, walk_cert_inst_def] >>
  `~is_label_operand src` by
    (qpat_x_assum `inst_shape_ok_at ShapeO2 li` mp_tac >>
     simp[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def]) >>
  `~is_label_operand addr` by
    (qpat_x_assum `inst_shape_ok_at ShapeO2 store` mp_tac >>
     simp[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def, is_label_operand_def]) >>
  conj_tac
  >- (Cases_on `src` >> Cases_on `addr` >> gvs[is_label_operand_def]) >>
  `!i v. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands /\
          (i.inst_opcode = DLOAD \/ i.inst_opcode = MSTORE) ==>
          ~retpc_var fn v /\ MEM v (fn_ir_vars fn)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
     >- (strip_tac >> drule_all opaque_use_ok_retpc_use >>
         Cases_on `i.inst_opcode` >> fs[retpc_use_ok_def]) >>
     simp[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
     qpat_x_assum `MEM i (fn_insts fn)` (strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
     rename1 `MEM i b.bb_instructions` >> qexistsl [`b`, `i`] >> simp[]) >>
  gen_tac >> strip_tac >> first_x_assum irule
  >- (qexists_tac `li` >> fs[]) >>
  qexists_tac `store` >> fs[]
QED

Theorem mm_dload_fresh[local]:
  ir_supply_covers_fn s fn /\ ir_supply_extends reserved s /\
  fresh_inst_id s = (id,s1) /\ fresh_ir_var s1 = (v,t) ==>
  id = s.irs_next_inst /\ isPREFIX "formal_var_" v /\ ~retpc_var fn v /\
  ir_supply_extends reserved t
Proof
  strip_tac >>
  `id = s.irs_next_inst` by fs[fresh_inst_id_def] >>
  drule fresh_ir_var_contract >> strip_tac >>
  `ir_supply_extends s s1 /\ ir_supply_extends s1 t` by
    metis_tac[fresh_inst_id_ir_supply_extends, fresh_ir_var_ir_supply_extends] >>
  `~retpc_var fn v` by
    (strip_tac >>
     `MEM v s.irs_used_vars` by metis_tac[retpc_var_supply_member] >>
     fs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `ir_supply_extends reserved t` by metis_tac[ir_supply_extends_trans] >>
  asm_simp_tac bool_ss [IS_PREFIX_APPEND] >> qexists_tac `suffix` >> simp[]
QED

Theorem mm_dload_edit_origins[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\ index < LENGTH fn.fn_blocks /\
  MEM li (EL index fn.fn_blocks).bb_instructions /\ li.inst_opcode = DLOAD /\
  ir_supply_covers_fn s fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (walk_cert_inst ShapeO2 ctx root reserved) (fn_insts fn) /\ ir_supply_extends reserved s /\
  mm_merge_dload mm_fresh index (fn,s) li.inst_id = (dst,t) ==>
  ir_supply_extends reserved t /\
  (!j. MEM j (fn_insts dst) ==> MEM j (fn_insts fn) \/ mm_dload_created fn s j \/
    ?i. MEM i (fn_insts fn) /\ mm_dload_renamed fn i j) /\
  (!i. MEM i (fn_insts fn) /\ mm_retpc_writer fn i ==> MEM i (fn_insts dst))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM li (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `!i. MEM i (fn_insts fn) ==> MEM i.inst_id (fn_ir_inst_ids fn)` by
    (simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >>
     metis_tac[]) >>
  `!i. MEM i (fn_insts fn) /\ mm_retpc_writer fn i ==>
      i.inst_opcode <> DLOAD /\ i.inst_opcode <> MSTORE` by
    (simp[EXISTS_MEM] >> rpt strip_tac >> gvs[] >>
     qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     qpat_x_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\ _ ==> _`
       drule_all >> simp[]) >>
  drule_all_then strip_assume_tac (BETA_RULE mm_dload_merge_cases)
  >- gvs[Excl "isPREFIX"] >>
  drule_all_then strip_assume_tac mm_dload_input_operands >>
  gvs[Excl "isPREFIX"]
  >- (
    simp[dload_function_insts, MEM_MAP, PULL_EXISTS, Excl "isPREFIX"] >>
    conj_tac
    >- (rpt strip_tac >> simp[transform_dload_inst_def, FIND_thm, Excl "isPREFIX"] >>
        rpt IF_CASES_TAC >> gvs[mk_nop_from_def, mk_dloadbytes_inst_def, inst_ir_vars_def,
          inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >> metis_tac[]) >>
    rpt strip_tac >> qexists_tac `i` >> simp[transform_dload_inst_def, FIND_thm, Excl "isPREFIX"] >>
    rpt IF_CASES_TAC >> gvs[Excl "isPREFIX"] >> metis_tac[fn_inst_ids_distinct_inj]) >>
  drule_all_then strip_assume_tac mm_dload_fresh >>
  `~retpc_var fn old` by
    (strip_tac >>
     qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     metis_tac[MEM]) >>
  asm_simp_tac bool_ss [] >> conj_tac
  >- (
    simp[fn_insts_def, fn_insts_blocks_MEM, MEM_MAP, MEM_FLAT, PULL_EXISTS, Excl "isPREFIX"] >>
    rpt strip_tac >> rename1 `MEM input b.bb_instructions` >>
    Cases_on `input.inst_id = li.inst_id` >>
    Cases_on `input.inst_id = store.inst_id` >>
    gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def, inst_ir_vars_def,
      inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >> metis_tac[]) >>
  rpt strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_MEM] >>
  `i.inst_id <> li.inst_id /\ i.inst_id <> store.inst_id` by
    metis_tac[fn_inst_ids_distinct_inj] >>
  `?b. MEM b fn.fn_blocks /\ MEM i b.bb_instructions` by metis_tac[fn_insts_MEM] >>
  `i with inst_operands := mm_rename_ops old v i.inst_operands = i` by
    (mp_tac (Q.INST [`j` |-> `i with inst_operands := mm_rename_ops old v i.inst_operands`,
                     `new` |-> `v`] (BETA_RULE mm_retpc_rename_writer)) >>
     simp[] >> metis_tac[mssa_reachable_fn_identity]) >>
  simp[fn_insts_def, fn_insts_blocks_MEM, MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
  qexistsl [`b`, `i`] >> simp[mm_dload_multi_inst_def]
QED

Theorem mm_walk_dload_retpc[local]:
  fn_inst_wf fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  reachable_fn fn = fn /\ reachable_fn dst = dst /\
  (!j. MEM j (fn_insts dst) ==> MEM j (fn_insts fn) \/ mm_dload_created fn s j \/
    ?i. MEM i (fn_insts fn) /\ mm_dload_renamed fn i j) /\
  (!i. MEM i (fn_insts fn) /\ mm_retpc_writer fn i ==> MEM i (fn_insts dst)) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  match_mp_tac (Q.INST [`fn` |-> `fn`] (BETA_RULE retpc_frame_transport_members)) >>
  asm_simp_tac bool_ss [EVERY_MEM] >>
  `!i. MEM i (fn_insts fn) ==> inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_MEM] >>
  conj_tac
  >- (qx_gen_tac `j` >> disch_tac >> eq_tac >> strip_tac
      >- (qpat_assum `!j. MEM j (fn_insts dst) ==> _ \/ _` drule >>
          disch_then (DISJ_CASES_THEN2 ACCEPT_TAC
            (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) strip_assume_tac))
          >- (qpat_x_assum `mm_retpc_writer fn j` mp_tac >>
              qpat_x_assum `mm_dload_memory j` (strip_assume_tac o REWRITE_RULE [MEM]) >>
              simp[EXISTS_MEM, Excl "isPREFIX"] >> strip_tac >>
              qpat_x_assum `!v. retpc_var fn v ==> ~MEM v j.inst_outputs /\ _` drule >>
              simp[])
          >- (`inst_wf i` by metis_tac[] >>
              drule_all_then mp_tac (BETA_RULE mm_retpc_rename_writer) >>
              metis_tac[])) >>
      metis_tac[]) >>
  `!j. MEM j (fn_insts dst) ==>
    (MEM j.inst_opcode [RET; RETFMP; DRET] ==>
      ?front v. j.inst_operands = front ++ [Var v] /\ retpc_var fn v) /\
    (!v. retpc_var fn v /\ MEM (Var v) j.inst_operands ==> retpc_use_ok j v)` suffices_by
    metis_tac[] >>
  qx_gen_tac `j` >> strip_tac >>
  qpat_assum `!j. MEM j (fn_insts dst) ==> _ \/ _` drule >>
  disch_then (DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) strip_assume_tac))
  >- (qpat_x_assum `retpc_shape_ok fn` (mp_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
      asm_simp_tac bool_ss [] >> metis_tac[opaque_use_ok_retpc_use])
  >- (qpat_x_assum `mm_dload_memory j` (strip_assume_tac o REWRITE_RULE [MEM]) >>
      simp[] >> metis_tac[]) >>
  drule_all_then ACCEPT_TAC (BETA_RULE mm_retpc_rename_uses)
QED

Theorem mm_walk_dload_step:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  first_block_no_phi fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  ir_supply_covers_fn s fn /\ index < LENGTH fn.fn_blocks /\
  MEM li (EL index fn.fn_blocks).bb_instructions /\ li.inst_opcode = DLOAD /\
  mm_merge_dload mm_fresh index (fn,s) li.inst_id = (dst,t) /\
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
  drule_all_then (map_every assume_tac o (fn th => List.take (CONJUNCTS (SPEC_ALL th), 7)))
    mm_merge_dload_correct >>
  drule_all_then strip_assume_tac (BETA_RULE mm_dload_merge_geometry) >>
  drule_then strip_assume_tac (BETA_RULE mm_cfg_projection) >>
  drule_all_then strip_assume_tac (BETA_RULE mm_dload_edit_origins) >>
  `all_reachable dst /\ reachable_fn fn = fn /\ reachable_fn dst = dst` by
    metis_tac[mssa_reachable_fn_identity] >>
  drule_all_then strip_assume_tac (BETA_RULE mm_walk_dload_retpc) >>
  `!i. MEM i (fn_insts dst) ==> inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_MEM] >>
  simp[EVERY_MEM, Excl "isPREFIX"] >>
  conj_tac
  >- (qx_gen_tac `j` >> strip_tac >>
      qpat_assum `!j. MEM j (fn_insts dst) ==> _ \/ _` drule >>
      disch_then (DISJ_CASES_THEN2 ASSUME_TAC
        (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) strip_assume_tac))
      >- metis_tac[EVERY_MEM]
      >- (`inst_wf j` by metis_tac[] >>
          `MEM j.inst_opcode [NOP; MSTORE; MLOAD; CALLDATALOAD; DLOAD; MCOPY;
                              CALLDATACOPY; DLOADBYTES; CALLDATASIZE] /\
           (j.inst_opcode = CALLDATASIZE ==> j.inst_operands = [])` by
            (qpat_x_assum `mm_dload_memory j` (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]) >>
          match_mp_tac (BETA_RULE mm_generated_walk_inst) >>
          asm_simp_tac bool_ss [] >>
          qpat_x_assum `MEM j.inst_id (fn_ir_inst_ids fn) \/ _` strip_assume_tac
          >- metis_tac[mm_walk_retained_id]
          >- metis_tac[mm_walk_reserved_id]) >>
      qpat_x_assum `j = _` SUBST_ALL_TAC >>
      match_mp_tac (BETA_RULE mm_rename_inst_cert) >>
      metis_tac[EVERY_MEM]) >>
  simp_tac bool_ss [fn_ir_vars_member, GSYM MEM_APPEND, GSYM inst_ir_vars_def] >>
  rpt strip_tac >>
  `MEM inst (fn_insts dst)` by metis_tac[fn_insts_MEM] >>
  qpat_assum `!j. MEM j (fn_insts dst) ==> _ \/ _` drule >>
  disch_then (DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) strip_assume_tac))
  >- metis_tac[fn_insts_MEM]
  >- (qpat_x_assum `!v. MEM v (inst_ir_vars inst) ==> _` drule >>
      simp_tac bool_ss [fn_ir_vars_member, GSYM MEM_APPEND, GSYM inst_ir_vars_def]) >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  drule_then strip_assume_tac (BETA_RULE mm_rename_inst_vars) >>
  metis_tac[fn_insts_MEM, inst_ir_vars_def, MEM_APPEND]
QED
