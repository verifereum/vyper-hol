Theory o2WalkMemMerge
Ancestors
  o2WalkMmDloadCert o2WalkMmBlockCert o2WalkMmSupply mmSupplyWalkWfProofs
  mmSupplyWfProofs mmWfProofs mmTransformSupply mmTransform
  o2WalkCertIntro o2WalkCert o2WalkSsaOutputs o2FnRowCheck
  o1PassContract o2PassContract o2UnitShapeDefs unitShapeDefs
  venomPassDispatcher venomFnScheduleRunner venomFnScheduleRunnerProps irSupply
  irSupplyFreshProps venomWf venomInst venomFnInstsProofs cfgWf icfOutputsSingle
  unitLabelMapIdentity fmpStepBridge venomWeakSsaDefs list rich_list pair pred_set

Overload mm_fresh[local] =
  ``\_:instruction st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)``

Overload mm_walk_inv[local] =
  ``\ctx root reserved fn s.
    fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    first_block_no_phi fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
    ir_supply_covers_fn s fn /\ ir_supply_extends reserved s /\
    fn_labels fn = fn_labels root /\ fn_cfg_edge fn = fn_cfg_edge root /\
    EVERY (walk_cert_inst ShapeO2 ctx root reserved) (fn_insts fn) /\
    (!v. MEM v (fn_ir_vars fn) ==> MEM v (fn_ir_vars root) \/ isPREFIX "formal_var_" v)``

Theorem mm_walk_dload_fold[local]:
  !ids fn s dst t.
    mm_walk_inv ctx root reserved fn s /\ ir_supply_inst_ok reserved /\
    index < LENGTH fn.fn_blocks /\ ALL_DISTINCT ids /\
    (!id. MEM id ids ==> ?d. MEM d (EL index fn.fn_blocks).bb_instructions /\
       d.inst_id = id /\ d.inst_opcode = DLOAD) /\
    FOLDL (mm_merge_dload mm_fresh index) (fn,s) ids = (dst,t) ==>
    mm_walk_inv ctx root reserved dst t
Proof
  Induct >- simp[] >>
  pure_rewrite_tac[FOLDL, ALL_DISTINCT, MEM] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!id. _ ==> ?d. _` (qspec_then `h` (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  Cases_on `mm_merge_dload mm_fresh index (fn,s) h` >>
  rename1 `mm_merge_dload _ _ _ _ = (mid,u)` >>
  qpat_x_assum `d.inst_id = h` (SUBST_ALL_TAC o SYM) >>
  drule_all_then strip_assume_tac (BETA_RULE mm_walk_dload_step) >>
  `mm_supply_wf_inv s fn` by metis_tac[wf_ssa_def, mm_supply_wf_inv_init] >>
  `MEM d (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  drule_all_then strip_assume_tac mm_merge_dload_supply_wf >>
  qpat_x_assum `!fn s dst t. _` (qspecl_then [`mid`, `u`, `dst`, `t`] match_mp_tac) >>
  `!id. MEM id ids ==> ?j. MEM j (EL index mid.fn_blocks).bb_instructions /\
       j.inst_id = id /\ j.inst_opcode = DLOAD` by
    (rpt strip_tac >>
     `?i. MEM i (EL index fn.fn_blocks).bb_instructions /\
         i.inst_id = id /\ i.inst_opcode = DLOAD` by
       (qpat_assum `!id. _ ==> ?d. MEM d (EL index fn.fn_blocks).bb_instructions /\ _`
          (match_mp_tac o Q.SPEC `id`) >> simp[]) >>
     qpat_x_assum `!i. MEM i (EL index fn.fn_blocks).bb_instructions /\ _ ==> _`
       (mp_tac o Q.SPEC `i`) >>
     impl_tac >- metis_tac[] >> fs[Excl "isPREFIX"]) >>
  `!v. MEM v (fn_ir_vars mid) ==> MEM v (fn_ir_vars root) \/ isPREFIX "formal_var_" v` by
    metis_tac[] >>
  asm_simp_tac bool_ss [] >> fs[Excl "isPREFIX"]
QED

Theorem mm_walk_supply_step[local]:
  mm_walk_inv ctx root reserved fn s /\ ir_supply_inst_ok reserved /\
  supply_step (fn,s) index = (dst,t) ==>
  mm_walk_inv ctx root reserved dst t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `supply_step _ _ = _` mp_tac >>
  reverse (Cases_on `index < LENGTH fn.fn_blocks`) >> simp[supply_step_def, Excl "isPREFIX"]
  >- (strip_tac >> gvs[Excl "isPREFIX"]) >>
  pairarg_tac >> simp[Excl "isPREFIX"] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1 (EL index updated.fn_blocks)` >>
  rename1 `transform_block_supply _ _ _ = (b,u)` >>
  simp[Excl "isPREFIX"] >> strip_tac >>
  qabbrev_tac `ids = MAP (\i. i.inst_id)
    (FILTER (\i. i.inst_opcode = DLOAD) (EL index fn.fn_blocks).bb_instructions)` >>
  `ALL_DISTINCT ids` by
    (simp[Abbr `ids`] >>
     metis_tac[wf_function_def, fn_inst_ids_block_distinct, EL_MEM,
       sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  `!id. MEM id ids ==> ?d. MEM d (EL index fn.fn_blocks).bb_instructions /\
    d.inst_id = id /\ d.inst_opcode = DLOAD` by
    (simp[Abbr `ids`, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `mm_walk_inv ctx root reserved updated s1` by
    (irule (BETA_RULE mm_walk_dload_fold) >>
     asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `index < LENGTH updated.fn_blocks` by
    (fs[fn_labels_def] >> metis_tac[LENGTH_MAP]) >>
  qpat_x_assum `u = t` SUBST_ALL_TAC >>
  qpat_x_assum `_ = dst` (assume_tac o SYM) >>
  drule_all_then strip_assume_tac (BETA_RULE mm_walk_block_step) >>
  fs[Excl "isPREFIX"] >> metis_tac[]
QED

Theorem mm_walk_supply_fold[local]:
  !indices fn s dst t.
    mm_walk_inv ctx root reserved fn s /\ ir_supply_inst_ok reserved /\
    FOLDL supply_step (fn,s) indices = (dst,t) ==>
    mm_walk_inv ctx root reserved dst t
Proof
  Induct >- simp[] >>
  simp_tac bool_ss [FOLDL] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `supply_step (fn,s) h` >>
  rename1 `supply_step (fn,s) h = (mid,u)` >>
  drule_all_then assume_tac (BETA_RULE mm_walk_supply_step) >>
  first_x_assum irule >> asm_simp_tac bool_ss [] >> qexistsl [`mid`, `u`] >> fs[Excl "isPREFIX"]
QED

Theorem o2_walk_cert_mem_merge_row_facts:
  o2_fn_row 42 fn /\
  fn_pass_step rp (CFP_MemMerge F) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function /\
  wf_ssa out.fpo_function /\ all_reachable out.fpo_function
Proof
  strip_tac >> drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `transform_function_supply s fn = (out.fpo_function,out.fpo_supply) /\
   out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `transform_function_supply s fn` >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
     strip_tac >> gvs[]) >>
  `all_reachable fn /\ wf_ssa fn` by fs[o2_fn_row_def] >>
  `mm_walk_inv observed.cu_context fn s fn s` by
    (simp[ir_supply_extends_refl, Excl "isPREFIX"] >>
     drule walk_cert_insts_self >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
  `mm_walk_inv observed.cu_context fn s out.fpo_function out.fpo_supply` by
    (irule (BETA_RULE mm_walk_supply_fold) >>
     asm_simp_tac bool_ss [] >>
     qexistsl [`fn`, `COUNT_LIST (LENGTH fn.fn_blocks)`, `s`] >>
     asm_simp_tac bool_ss [GSYM transform_function_supply_fold]) >>
  `ir_supply_inst_ok out.fpo_supply` by
    metis_tac[mm_walk_supply_ok, SND] >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
  fs[wf_function_def, wf_ssa_def, ir_supply_inst_ok_def, EVERY_MEM, Excl "isPREFIX"] >>
  metis_tac[ssa_form_icf_outputs_single_def]
QED


Theorem o2_walk_cert_mem_merge:
  o2_fn_row 42 fn /\
  fn_pass_step rp (CFP_MemMerge F) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> drule_all o2_walk_cert_mem_merge_row_facts >> simp[]
QED
