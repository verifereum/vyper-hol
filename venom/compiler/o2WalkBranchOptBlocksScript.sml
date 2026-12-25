Theory o2WalkBranchOptBlocks
Ancestors
  o2WalkCert branchOptSupplyProofs branchOptDefs dfgAnalysisProps dfgDefs
  venomWf venomInst venomState cfgNormBase venomExecProps o1PassContract o2PassContract o2UnitShapeDefs unitShapeDefs
  irSupply irSupplyFreshProps venomFnScheduleRunner copyPhiVarOrigin list rich_list pair stackPlanTypes unitLabelMapIdentity
  fmpStepChunk fmpStepList fmpStepRetpcShape o2WalkMmBlockCert pred_set arithmetic

Theorem bo_condition_var[local]:
  MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands /\ opaque_use_ok fn /\
  (i.inst_opcode = ISZERO \/ i.inst_opcode = JNZ) ==>
  MEM v (fn_ir_vars fn) /\ ~retpc_var fn v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- (simp[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
      qpat_x_assum `MEM i (fn_insts fn)` (strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
      rename1 `MEM i b.bb_instructions` >> qexistsl [`b`, `i`] >> simp[]) >>
  strip_tac >> drule_all opaque_use_ok_retpc_use >>
  qpat_x_assum `i.inst_opcode = ISZERO \/ _` strip_assume_tac >>
  simp[retpc_use_ok_def]
QED

Theorem bo_walk_condition[local]:
  EVERY (walk_cert_inst ShapeO2 ctx fn reserved) (fn_insts fn) /\ opaque_use_ok fn /\
  dfg_get_def (dfg_build_function fn) v = SOME prev /\ prev.inst_opcode = ISZERO ==>
  ?op. prev.inst_operands = [op] /\ ~is_label_operand op /\
       !x. op = Var x ==> MEM x (fn_ir_vars fn) /\ ~retpc_var fn x
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst_wf prev /\ inst_shape_ok_at ShapeO2 prev` by
    metis_tac[EVERY_MEM, walk_cert_inst_def] >>
  `?op. prev.inst_operands = [op]` by
    (qpat_x_assum `inst_wf prev` mp_tac >> simp[Once inst_wf_def, LENGTH_EQ_NUM_compute] >>
     metis_tac[]) >>
  qexists_tac `op` >> simp[] >> conj_tac
  >- (qpat_x_assum `inst_shape_ok_at ShapeO2 prev` mp_tac >>
      simp[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
      simp[Once label_positions_ok_def]) >>
  gen_tac >> strip_tac >> irule bo_condition_var >> simp[] >> qexists_tac `prev` >> simp[]
QED

Theorem bo_walk_geometry[local]:
  bb_well_formed b /\
  b.bb_instructions = pre ++ [term] /\
  term.inst_opcode = JNZ /\ term.inst_operands = [Var v; Label a; Label c] /\
  dst = b with bb_instructions := pre ++ ins ++
    [term with inst_operands := [op; Label c; Label a]] /\
  ~is_label_operand op /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI) ins ==>
  bb_well_formed dst /\ set (bb_succs dst) = set (bb_succs b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `b.bb_instructions <> [] /\ dst.bb_instructions <> []` by simp[] >>
  conj_tac
  >- (`EVERY (\i. ~is_terminator i.inst_opcode) ins /\
       EVERY (\i. i.inst_opcode <> PHI) ins` by fs[EVERY_MEM] >>
      `list_prefix (\i. i.inst_opcode = PHI) ins` by metis_tac[list_prefix_none] >>
      qpat_x_assum `bb_well_formed b` mp_tac >>
      simp[bb_well_formed_list, list_terminal_append, list_prefix_append,
           list_terminal_def, list_prefix_def, is_terminator_def]) >>
  simp[bb_succs_nonempty, LAST_APPEND_CONS, get_successors_def, get_label_def] >>
  Cases_on `op` >> gvs[is_label_operand_def, get_label_def] >>
  simp[pred_setTheory.EXTENSION, DISJ_COMM, is_terminator_def]
QED

Theorem bo_walk_jnz[local]:
  walk_cert_inst ShapeO2 ctx fn s term /\ term.inst_opcode = JNZ /\
  term.inst_operands = [Var v; Label f; Label g] /\ ~is_label_operand op ==>
  walk_cert_inst ShapeO2 ctx fn s
    (term with inst_operands := [op; Label g; Label f])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `walk_cert_inst ShapeO2 ctx fn s term` mp_tac >>
  simp[walk_cert_inst_def, Once inst_wf_def] >> simp[Once inst_wf_def] >>
  simp[inst_shape_ok_at_def, is_read0_opcode_def, Once o2_label_positions_ok_def] >>
  simp[Once o2_label_positions_ok_def, Once label_positions_ok_def] >>
  simp[Once label_positions_ok_def, is_label_operand_def, inst_label_refs_ok_at_def] >>
  Cases_on `op` >> gvs[fn_data_label_operand_def, is_label_operand_def] >>
  metis_tac[]
QED

Theorem bo_walk_iszero[local]:
  ~MEM id s.irs_used_inst_ids ==>
  walk_cert_inst ShapeO2 ctx fn s
    <|inst_id := id; inst_opcode := ISZERO; inst_operands := [Var v]; inst_outputs := [tmp]; inst_error_msg := NONE; inst_alloc_pin := NONE|>
Proof
  simp[walk_cert_inst_def, Once inst_wf_def, inst_shape_ok_at_def, is_read0_opcode_def,
       Once o2_label_positions_ok_def, inst_label_refs_ok_at_def, is_param_opcode_def] >>
  simp[Once label_positions_ok_def, is_label_operand_def]
QED

Theorem bo_walk_block_cases:
  fn_inst_wf fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (walk_cert_inst ShapeO2 ctx fn reserved) (fn_insts fn) /\
  MEM b fn.fn_blocks /\ bb_well_formed b /\
  ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions) /\ ir_supply_inst_ok s /\
  ir_supply_extends reserved s /\ ir_supply_covers_fn s fn /\
  branch_opt_block_supply (dfg_build_function fn) live_at s b = (dst,t) ==>
  dst.bb_label = b.bb_label /\ bb_well_formed dst /\
  set (bb_succs dst) = set (bb_succs b) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) dst.bb_instructions) /\
  ir_supply_extends s t /\ ir_supply_extends reserved t /\
  ir_supply_inst_ok t /\ ir_supply_covers_fn t fn /\
  EVERY (walk_cert_inst ShapeO2 ctx fn reserved) dst.bb_instructions /\
  (!i. MEM i b.bb_instructions /\ i.inst_opcode <> JNZ ==> MEM i dst.bb_instructions) /\
  (!j. MEM j dst.bb_instructions ==> MEM j b.bb_instructions \/
      (MEM j.inst_opcode [ISZERO; JNZ] /\
       (!x. retpc_var fn x ==> ~MEM x j.inst_outputs /\ ~MEM (Var x) j.inst_operands) /\
       (!x. MEM x (inst_ir_vars j) ==> MEM x (fn_ir_vars fn) \/ isPREFIX "formal_var_" x) /\
       (j.inst_opcode = JNZ ==> MEM j.inst_id (MAP (\i. i.inst_id) b.bb_instructions)) /\
       (j.inst_opcode = ISZERO ==> s.irs_next_inst <= j.inst_id /\ j.inst_id < t.irs_next_inst)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (walk_cert_inst ShapeO2 ctx fn reserved) b.bb_instructions` by
    (fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `!x. retpc_var fn x ==> MEM x s.irs_used_vars` by metis_tac[retpc_var_supply_member] >>
  drule_then strip_assume_tac branch_opt_block_supply_cases
  >- gvs[ir_supply_extends_refl, Excl "isPREFIX"] >>
  (rename1 `b.bb_instructions = pre ++ [term]` >>
   `MEM term (fn_insts fn) /\ walk_cert_inst ShapeO2 ctx fn reserved term` by
     (conj_tac >- (simp[fn_insts_MEM] >> qexists_tac `b` >> simp[MEM_APPEND]) >>
      fs[EVERY_MEM, MEM_APPEND, Excl "isPREFIX"]) >>
   `MEM v (fn_ir_vars fn) /\ ~retpc_var fn v` by
     (irule bo_condition_var >> simp[] >> qexists_tac `term` >> simp[]) >>
   `term.inst_outputs = []` by
     (qpat_x_assum `walk_cert_inst ShapeO2 ctx fn reserved term` mp_tac >>
      simp[walk_cert_inst_def, Once inst_wf_def]) >>
   `f <> g` by
     (qpat_x_assum `walk_cert_inst ShapeO2 ctx fn reserved term` mp_tac >>
      simp[walk_cert_inst_def, inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
      simp[Once label_positions_ok_def, is_label_operand_def]))
  >- (
    drule_all_then strip_assume_tac bo_walk_condition >>
    `bb_well_formed dst /\ set (bb_succs dst) = set (bb_succs b)` by
      (match_mp_tac (Q.INST [`ins` |-> `[]`, `a` |-> `f`,
        `c` |-> `g`, `pre` |-> `pre`, `term` |-> `term`, `op` |-> `op`] bo_walk_geometry) >>
       simp[]) >>
    drule_all_then assume_tac bo_walk_jnz >>
    gvs[EVERY_APPEND, MEM_APPEND, MAP_APPEND, ALL_DISTINCT_APPEND,
        ir_supply_extends_refl, inst_ir_vars_def, inst_uses_def,
        MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
    rpt strip_tac >> gvs[Excl "isPREFIX"] >> metis_tac[]) >>
  drule fresh_ir_var_contract >> strip_tac >>
  `ir_supply_inst_ok s1` by metis_tac[fresh_ir_var_inst_ok] >>
  drule_all_then strip_assume_tac fresh_inst_id_contract >>
  `ir_supply_extends s s1 /\ ir_supply_extends s1 t` by
    metis_tac[fresh_ir_var_ir_supply_extends, fresh_inst_id_ir_supply_extends] >>
  `ir_supply_extends s t /\ ir_supply_extends reserved t /\ ir_supply_covers_fn t fn` by
    (fs[ir_supply_extends_def, ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  `~retpc_var fn tmp` by
    (fs[ir_supply_extends_def, ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     metis_tac[]) >>
  `~MEM id reserved.irs_used_inst_ids` by
    (qpat_assum `ir_supply_extends reserved s`
       (mp_tac o SIMP_RULE bool_ss [ir_supply_extends_def, list_subset_def, EVERY_MEM]) >>
     metis_tac[]) >>
  `!i. MEM i b.bb_instructions ==> i.inst_id < s.irs_next_inst` by
    (rpt strip_tac >>
     `MEM i.inst_id (fn_ir_inst_ids fn)` by metis_tac[mm_block_ids_member, MEM_MAP] >>
     qpat_assum `ir_supply_covers_fn s fn`
       (mp_tac o SIMP_RULE bool_ss [ir_supply_covers_fn_def, EVERY_MEM]) >>
     metis_tac[]) >>
  `bb_well_formed dst /\ set (bb_succs dst) = set (bb_succs b)` by
    (match_mp_tac (Q.INST [`a` |-> `f`, `c` |-> `g`, `op` |-> `Var tmp`,
        `ins` |-> `[<|inst_id := id; inst_opcode := ISZERO; inst_operands := [Var v];
                                      inst_outputs := [tmp];
                                      inst_error_msg := NONE; inst_alloc_pin := NONE|>]`] bo_walk_geometry) >>
     simp[is_terminator_def, is_label_operand_def, Excl "isPREFIX"] >>
     REWRITE_TAC[GSYM APPEND_ASSOC, APPEND]) >>
  `isPREFIX "formal_var_" tmp` by simp[IS_PREFIX_APPEND, Excl "isPREFIX"] >>
  qpat_x_assum `tmp = _` kall_tac >>
  `walk_cert_inst ShapeO2 ctx fn reserved
     (term with inst_operands := [Var tmp; Label g; Label f])` by
    (match_mp_tac (Q.INST [`v` |-> `v`] bo_walk_jnz) >> simp[is_label_operand_def]) >>
  `walk_cert_inst ShapeO2 ctx fn reserved
     <|inst_id := id; inst_opcode := ISZERO; inst_operands := [Var v]; inst_outputs := [tmp]; inst_error_msg := NONE; inst_alloc_pin := NONE|>` by
    metis_tac[bo_walk_iszero] >>
  gvs[EVERY_APPEND, MEM_APPEND, MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP,
      inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var,
      Excl "isPREFIX"] >>
  rpt strip_tac >> gvs[Excl "isPREFIX"]
  >~ [`F`] >- metis_tac[prim_recTheory.LESS_REFL]
  >~ [`F`] >- metis_tac[prim_recTheory.LESS_REFL] >>
  metis_tac[]
QED
