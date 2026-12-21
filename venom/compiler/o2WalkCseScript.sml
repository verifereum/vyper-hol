Theory o2WalkCse
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkRetpcFrame o2WalkSsaOutputs o2FnRowCheck
  cseDefs cseReachability cseTransformProps cseExecutionProps cfgReachability cfgWf cseSourceProps cseSsaProps cseWfSsa availOverwriteProofs
  availExprDefs passSharedDefs passSharedProps passTransform icfOutputsSingle
  o1PassContract o1MakeSsaCfg o1ContractMakeSsaPtrOk o2PassContract o2UnitShapeProps o2UnitShapeDefs unitShapeDefs
  venomFnScheduleRunner venomPassDispatcher venomWf venomWfProps venomInst venomFnInstsProofs
  irSupply list rich_list finite_map While

Overload cse_snapshot[local] =
  ``\result i. OPTION_BIND (avail_result_key result i) (\key.
       OPTION_MAP ($, key) (FLOOKUP result.aw_snapshots i.inst_id))``

Triviality cse_walk_rewrite:
  wf_function fn /\ avail_analyze fn = SOME result /\ MEM i (fn_insts fn) /\
  j = cse_inst cutoff ids (dfg_build_function fn) (cse_snapshot result i) i ==>
  j = i \/
  (~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN /\ ~is_terminator i.inst_opcode /\
   ((?x y src. i.inst_outputs = [x] /\ src.inst_outputs = [y] /\
       MEM src (fn_insts fn) /\ ~is_pseudo src.inst_opcode /\
       src.inst_opcode <> ASSIGN /\ j = mk_assign_inst i (Var y)) \/
    (i.inst_outputs = [] /\ j = mk_nop_inst i)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `dfg` |-> `dfg_build_function fn`,
    `snapshot` |-> `cse_snapshot result i`] cse_inst_replay_cases) >>
  disch_then strip_assume_tac >> gvs[] >>
  Cases_on `avail_result_key result i` >> gvs[] >>
  Cases_on `FLOOKUP result.aw_snapshots i.inst_id` >> gvs[] >>
  drule_all avail_analyze_snapshot_eligible >> strip_tac >> simp[] >>
  drule_all cse_avail_source_provenance >> strip_tac >> metis_tac[]
QED

Triviality cse_walk_inst:
  walk_cert_inst ShapeO2 ctx fn s i /\
  (j = i \/ (?x y. i.inst_outputs = [x] /\ j = mk_assign_inst i (Var y)) \/
   j = mk_nop_inst i) ==>
  walk_cert_inst ShapeO2 ctx fn s j
Proof
  strip_tac >> gvs[] >>
  fs[walk_cert_inst_def, mk_assign_inst_def, mk_nop_inst_def] >>
  simp_tac (srw_ss()) [Once inst_wf_def, inst_shape_ok_at_def,
       inst_label_refs_ok_at_def, is_read0_opcode_def, is_param_opcode_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def]
QED

Overload cse_writer[local] =
  ``\fn i. i.inst_opcode = RETPC_PARAM \/ EXISTS (retpc_var fn) i.inst_outputs \/
      ((i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) /\
       ?v. retpc_var fn v /\ MEM (Var v) i.inst_operands)``

Triviality cse_walk_retpc_inst:
  wf_function fn /\ wf_ssa fn /\ all_reachable fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
  avail_analyze fn = SOME result /\ MEM i (fn_insts fn) /\
  j = cse_inst cutoff ids (dfg_build_function fn) (cse_snapshot result i) i ==>
  (cse_writer fn j ==> j = i) /\ (cse_writer fn i ==> j = i) /\
  (MEM j.inst_opcode [RET; RETFMP; DRET] ==>
     ?front x. j.inst_operands = front ++ [Var x] /\ retpc_var fn x) /\
  (!x. retpc_var fn x /\ MEM (Var x) j.inst_operands ==> retpc_use_ok j x)
Proof
  strip_tac >>
  `reachable_fn fn = fn` by metis_tac[mssa_reachable_fn_identity] >>
  `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs /\
        ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN ==> ~retpc_var fn x` by
    (qx_genl_tac [`writer`, `v`] >> strip_tac >> strip_tac >>
     qpat_assum `retpc_shape_ok fn` (mp_tac o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
     disch_then (qspecl_then [`writer`, `v`] mp_tac) >>
     simp[] >> metis_tac[is_pseudo_def]) >>
  drule_all cse_walk_rewrite >>
  qpat_x_assum `j = cse_inst _ _ _ _ _` kall_tac >> strip_tac
  >- (gvs[retpc_shape_ok_def, opaque_use_ok_def] >> metis_tac[]) >>
  `i.inst_opcode <> RETPC_PARAM /\ i.inst_opcode <> PHI` by metis_tac[is_pseudo_def] >>
  gvs[mk_assign_inst_def, mk_nop_inst_def, retpc_use_ok_def] >>
  metis_tac[MEM]
QED

Triviality cse_walk_pass_inst:
  avail_analyze fn = SOME result /\ MEM j (fn_insts (cse_single_pass cutoff fn)) ==>
  ?i ids. MEM i (fn_insts fn) /\
    j = cse_inst cutoff ids (dfg_build_function fn) (cse_snapshot result i) i
Proof
  strip_tac >> fs[cse_single_pass_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       function_map_transform_def, cse_block_transform_def, MEM_MAP, PULL_EXISTS] >>
  gvs[MEM_MAP, cse_block_transform_def] >>
  metis_tac[]
QED

Triviality cse_filter_writers:
  !ins. (!i. MEM i ins ==> (p (f i) ==> f i = i) /\ (p i ==> f i = i)) ==>
        FILTER p (MAP f ins) = FILTER p ins
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `FILTER p (MAP f ins) = FILTER p ins` by metis_tac[] >>
  Cases_on `f h = h` >> gvs[] >>
  `~p h /\ ~p (f h)` by metis_tac[] >> simp[]
QED

Triviality cse_pass_writers:
  wf_function fn /\ wf_ssa fn /\ all_reachable fn /\ retpc_shape_ok fn /\ opaque_use_ok fn ==>
  FILTER (cse_writer fn) (fn_insts (cse_single_pass cutoff fn)) =
  FILTER (cse_writer fn) (fn_insts fn)
Proof
  strip_tac >> Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
  rename1 `avail_analyze fn = SOME result` >>
  simp_tac (srw_ss()) [fn_insts_def, fn_insts_blocks_flat, FILTER_FLAT,
    function_map_transform_def, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[cse_block_transform_def] >> irule cse_filter_writers >>
  qx_gen_tac `i` >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  mp_tac (Q.INST [`ids` |-> `set (MAP (\i. i.inst_id) x.bb_instructions)`,
                 `j` |-> `cse_inst cutoff (set (MAP (\i. i.inst_id) x.bb_instructions))
      (dfg_build_function fn) (cse_snapshot result i) i`] cse_walk_retpc_inst) >>
  simp[] >> strip_tac >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality cse_walk_pass_state:
  wf_function fn /\ all_reachable fn /\ wf_ssa fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  EVERY (walk_cert_inst ShapeO2 ctx src s) (fn_insts fn) ==>
  wf_function (cse_single_pass cutoff fn) /\ all_reachable (cse_single_pass cutoff fn) /\
  wf_ssa (cse_single_pass cutoff fn) /\ fn_inst_wf (cse_single_pass cutoff fn) /\
  first_block_no_phi (cse_single_pass cutoff fn) /\
  retpc_shape_ok (cse_single_pass cutoff fn) /\ opaque_use_ok (cse_single_pass cutoff fn) /\
  EVERY (walk_cert_inst ShapeO2 ctx src s) (fn_insts (cse_single_pass cutoff fn)) /\
  (!v. MEM v (fn_ir_vars (cse_single_pass cutoff fn)) ==> MEM v (fn_ir_vars fn))
Proof
  strip_tac >>
  qabbrev_tac `g = cse_single_pass cutoff fn` >>
  `wf_function g /\ fn_inst_wf g` by
    simp[Abbr `g`, cse_single_pass_preserves_wf_function, cse_single_pass_preserves_fn_inst_wf] >>
  `all_reachable g` by
    (irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[Abbr `g`, cse_single_pass_cfg]) >>
  `cse_reachable_wf_ssa g` by
    simp[Abbr `g`, cse_single_pass_preserves_cse_reachable_wf_ssa, wf_ssa_imp_cse_reachable_wf_ssa] >>
  `wf_ssa g` by
    (qpat_x_assum `cse_reachable_wf_ssa g` mp_tac >>
     simp[cse_reachable_wf_ssa_def, wf_ssa_def, def_dominates_uses_def] >>
     fs[all_reachable_def] >> metis_tac[fn_reachable_in_cfg_dfs_pre]) >>
  `first_block_no_phi g` by
    (simp[Abbr `g`] >> Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
     Cases_on `fn.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def] >>
     fs[first_block_no_phi_def, function_map_transform_def, cse_block_transform_def,
        EVERY_MAP, combinTheory.o_DEF, cse_inst_control_shape]) >>
  Cases_on `avail_analyze fn`
  >- fs[Abbr `g`, cse_single_pass_def] >>
  rename1 `avail_analyze fn = SOME result` >>
  `!j. MEM j (fn_insts g) ==> ?i ids. MEM i (fn_insts fn) /\
      j = cse_inst cutoff ids (dfg_build_function fn) (cse_snapshot result i) i` by
    (simp[Abbr `g`] >> metis_tac[cse_walk_pass_inst]) >>
  `retpc_shape_ok g /\ opaque_use_ok g` by
    (irule retpc_frame_transport >> simp[] >>
     `reachable_fn fn = fn /\ reachable_fn g = g` by metis_tac[mssa_reachable_fn_identity] >>
     simp[EVERY_MEM] >>
     `FILTER (cse_writer fn) (fn_insts g) = FILTER (cse_writer fn) (fn_insts fn)` by
       simp[Abbr `g`, cse_pass_writers] >>
     qexists_tac `fn` >> asm_simp_tac bool_ss [] >> rpt conj_tac >> gen_tac >> strip_tac >>
     qpat_assum `!j. MEM j (fn_insts g) ==> _` drule >> strip_tac >>
     drule_all cse_walk_retpc_inst >> simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[EVERY_MEM] >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!j. MEM j (fn_insts g) ==> _` drule >> strip_tac >>
      drule_all cse_walk_rewrite >> strip_tac >>
      fs[EVERY_MEM] >> metis_tac[cse_walk_inst]) >>
  `!f v. MEM v (fn_ir_vars f) <=> ?i. MEM i (fn_insts f) /\
          (MEM v i.inst_outputs \/ MEM v (inst_uses i))` by
    (simp[fn_ir_vars_member] >> metis_tac[MEM_fn_insts, fn_insts_mem_block]) >>
  gen_tac >> qpat_x_assum `!f v. MEM v (fn_ir_vars f) <=> _`
    (fn th => pure_rewrite_tac [th]) >>
  disch_then (qx_choose_then `j` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_assum `!j. MEM j (fn_insts g) ==> _` drule >> strip_tac >>
  drule_all cse_walk_rewrite >>
  qpat_x_assum `j = cse_inst _ _ _ _ _` kall_tac >> strip_tac >>
  gvs[mk_assign_inst_def, mk_nop_inst_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
  metis_tac[MEM]
QED

Overload cse_walk_state[local] =
  ``\ctx fn s g.
    wf_function g /\ all_reachable g /\ wf_ssa g /\ fn_inst_wf g /\ first_block_no_phi g /\
    retpc_shape_ok g /\ opaque_use_ok g /\
    EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts g) /\
    fn_labels g = fn_labels fn /\ fn_cfg_edge g = fn_cfg_edge fn /\
    (!v. MEM v (fn_ir_vars g) ==> MEM v (fn_ir_vars fn))``

Triviality cse_walk_fixpoint:
  cse_walk_state ctx fn s fn /\ cse_iterate cutoff fn = SOME g ==>
  cse_walk_state ctx fn s g
Proof
  strip_tac >>
  `!q. cse_walk_state ctx fn s q ==>
      cse_walk_state ctx fn s (cse_single_pass cutoff q)` by
    (gen_tac >> strip_tac >> drule_all cse_walk_pass_state >> strip_tac >>
     simp[cse_single_pass_cfg] >> metis_tac[]) >>
  mp_tac (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function``]
    |> Q.INST [`P` |-> `cse_walk_state ctx fn s`]) >>
  disch_then (qspecl_then [`\q. (cse_single_pass cutoff q).fn_blocks <> q.fn_blocks`,
                           `cse_single_pass cutoff`, `fn`] mp_tac) >>
  simp[GSYM cse_iterate_def] >> disch_then irule >> rpt strip_tac >>
  qpat_x_assum `!q. cse_walk_state _ _ _ q ==> _` (qspec_then `x` mp_tac) >> simp[]
QED

Triviality cse_walk_clear_nops:
  cse_walk_state ctx fn s g /\ reachable_fn (clear_nops_function g) = clear_nops_function g ==>
  wf_function (clear_nops_function g) /\ first_block_no_phi (clear_nops_function g) /\
  retpc_shape_ok (clear_nops_function g) /\ opaque_use_ok (clear_nops_function g) /\
  EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts (clear_nops_function g)) /\
  fn_labels (clear_nops_function g) = fn_labels fn /\
  fn_cfg_edge (clear_nops_function g) = fn_cfg_edge fn /\
  (!v. MEM v (fn_ir_vars (clear_nops_function g)) ==> MEM v (fn_ir_vars fn))
Proof
  strip_tac >>
  `reachable_fn g = g` by metis_tac[mssa_reachable_fn_identity] >>
  `!i. MEM i (fn_insts g) /\ i.inst_opcode = NOP ==> ~cse_writer g i` by
    ( gen_tac >> strip_tac >> `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
     qpat_x_assum `inst_wf i` (mp_tac o REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  `FILTER (cse_writer g) (fn_insts (clear_nops_function g)) =
   FILTER (cse_writer g) (fn_insts g)` by
    (simp[fn_insts_clear_nops_filter, FILTER_FILTER] >> irule (iffRL FILTER_EQ) >> simp[] >>
     metis_tac[]) >>
  `retpc_shape_ok (clear_nops_function g) /\ opaque_use_ok (clear_nops_function g)` by
    (irule retpc_frame_transport >> asm_simp_tac bool_ss [] >> qexists_tac `g` >>
     asm_simp_tac bool_ss [] >>
     simp[EVERY_MEM, fn_insts_clear_nops_filter, MEM_FILTER] >>
     qpat_assum `retpc_shape_ok g` (assume_tac o cj 1 o REWRITE_RULE [retpc_shape_ok_def]) >>
     fs[opaque_use_ok_def] >> metis_tac[]) >>
  simp[clear_nops_function_preserves_wf] >> rpt conj_tac
  >- (Cases_on `g.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def] >>
      fs[clear_nops_function_def, clear_nops_block_def, first_block_no_phi_def, EVERY_MEM, MEM_FILTER])
  >- (fs[EVERY_MEM, fn_insts_clear_nops_filter, MEM_FILTER] >> metis_tac[])
  >- fs[clear_nops_function_def, clear_nops_block_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
  >- (qpat_x_assum `fn_cfg_edge g = fn_cfg_edge fn` (fn th => once_rewrite_tac [GSYM th]) >>
      irule cfg_blocks_edges >>
      simp[clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF] >>
      irule MAP_CONG >> simp[] >> gen_tac >> strip_tac >>
      `bb_well_formed x` by metis_tac[wf_function_def] >>
      simp[clear_nops_succs] >> simp[clear_nops_block_def]) >>
  simp[fn_ir_vars_member, clear_nops_function_def, clear_nops_block_def, MEM_MAP, MEM_FILTER] >>
  gen_tac >> strip_tac >> gvs[fn_ir_vars_member, MEM_FILTER] >> metis_tac[]
QED

Theorem o2_walk_cert_cse:
  fn_pass_step rp (CFP_CSE cutoff) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  ((k = 33 /\ cutoff = 6) \/ (k = 52 /\ cutoff = 20)) /\ o2_fn_row k fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_ssa fn /\ all_reachable fn` by fs[o2_fn_row_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `out.fpo_function = cse_function cutoff fn /\ out.fpo_label_map = [] /\ out.fpo_supply = s` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def] >> strip_tac >> gvs[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn` by fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >>
  `cse_walk_state observed.cu_context fn s fn` by simp[walk_cert_insts_self] >>
  `wf_ssa (cse_function cutoff fn) /\ all_reachable (cse_function cutoff fn)` by
    metis_tac[cse_preserves_wf_ssa, cse_preserves_all_reachable] >>
  `reachable_fn (cse_function cutoff fn) = cse_function cutoff fn` by
    metis_tac[mssa_reachable_fn_identity] >>
  `?g. cse_function cutoff fn = clear_nops_function g /\ cse_walk_state observed.cu_context fn s g` by
    (Cases_on `cse_iterate cutoff fn` >> simp[cse_function_def]
     >- (qexists_tac `fn` >> simp[]) >>
     qexists_tac `x` >> simp[] >> irule cse_walk_fixpoint >> simp[] >> metis_tac[]) >>
  rename1 `cse_function cutoff fn = clear_nops_function core` >>
  `reachable_fn (clear_nops_function core) = clear_nops_function core` by fs[] >>
  `wf_function out.fpo_function /\ first_block_no_phi out.fpo_function /\
   retpc_shape_ok out.fpo_function /\ opaque_use_ok out.fpo_function /\
   EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts out.fpo_function) /\
   fn_labels out.fpo_function = fn_labels fn /\ fn_cfg_edge out.fpo_function = fn_cfg_edge fn /\
   (!v. MEM v (fn_ir_vars out.fpo_function) ==> MEM v (fn_ir_vars fn))` by
    (mp_tac (Q.INST [`g` |-> `core`, `ctx` |-> `observed.cu_context`]
       cse_walk_clear_nops) >> fs[]) >>
  `ssa_form out.fpo_function` by fs[wf_ssa_def] >>
  qpat_x_assum `out.fpo_function = _` kall_tac >>
  simp[walk_cert_def, GSYM fn_labels_def, ssa_form_icf_outputs_single_def] >>
  fs[wf_function_def, EVERY_MEM]
QED
