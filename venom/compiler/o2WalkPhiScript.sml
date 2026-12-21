Theory o2WalkPhi
Ancestors
  o2WalkCert o2WalkCertIntro o2FnRowCheck o2WalkSsaOutputs
  phiElimCorrectness phiTransform phiSsa phiCopyRegion phiOrigins phiDefs
  functionInlinerSiteShape copyPhiVarOrigin o2UnitShapeDefs o2UnitShapeProps
  unitShapeDefs o1PassContract o2PassContract venomWf venomWfProps venomInst
  venomFnInstsProofs venomFnScheduleRunner venomPassDispatcher venomWeakSsaDefs
  o2LatePhiElim[qualified,ignore_grammar] irSupply list sorting pred_set

Triviality closed_copy_region_reachable:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ copy_region fn region {} /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==> v NOTIN region
Proof
  strip_tac >> strip_tac >>
  qabbrev_tac `root = FST (seek_fresh_name "" (fn_ir_vars fn) 0
                               (LENGTH (fn_ir_vars fn)))` >>
  `~MEM root (fn_ir_vars fn)` by simp[Abbr `root`, seek_fresh_name_fresh] >>
  `!w. w IN region ==> MEM w (fn_ir_vars fn)` by
    (fs[copy_region_def] >>
     rpt strip_tac >> res_tac >>
     fs[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block, MEM]) >>
  `root NOTIN region` by metis_tac[] >>
  `copy_region fn region {root}` by metis_tac[copy_region_weaken, EMPTY_SUBSET] >>
  fs[first_block_no_phi_def] >>
  drule_all copy_region_root_available >>
  simp[def_available_at_def] >> strip_tac >>
  fs[fn_ir_vars_member] >> metis_tac[]
QED

Triviality phi_copy_operand_mem_iff:
  !ops v. phi_well_formed ops ==>
     (MEM v (phi_var_operands ops) <=> MEM (Var v) ops)
Proof
  recInduct phi_pairs_ind >>
  simp[phi_var_operands_def, phi_well_formed_def] >> metis_tac[]
QED

Triviality phi_single_origin_retpc_to_output:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM i (fn_insts fn) /\
  phi_single_origin (dfg_build_function fn) i = SOME root /\ retpc_var fn root /\
  MEM v i.inst_outputs ==>
  retpc_var fn v
Proof
  strip_tac >> drule_all phi_single_origin_copy_region >>
  disch_then (qx_choose_then `out` (qx_choose_then `region` strip_assume_tac)) >> gvs[] >>
  qabbrev_tac `unmarked = region DIFF {w | retpc_var fn w}` >>
  `copy_region fn unmarked {}` by
    (qpat_x_assum `copy_region fn region {root}` mp_tac >>
     simp[copy_region_def, Abbr `unmarked`, SUBSET_DEF] >> strip_tac >>
     gen_tac >> strip_tac >>
     qpat_x_assum `!v. v IN region ==> _` drule >>
     disch_then (qx_choose_then `writer` strip_assume_tac) >>
     qexists_tac `writer` >> simp[]
     >- (rpt strip_tac >>
         `MEM (Var x) writer.inst_operands` by metis_tac[o2LatePhiElimTheory.phi_var_operands_member] >>
         `x IN region \/ x = root` by metis_tac[] >>
         `~retpc_var fn x` by
           (strip_tac >> gvs[retpc_var_def] >> metis_tac[cj 3 copy_phi_var_rules, MEM]) >>
         metis_tac[]) >>
     `writer.inst_operands = [Var u]` by
       fs[assign_var_operand_def, AllCaseEqs()] >>
     `~retpc_var fn u` by
       (strip_tac >> gvs[retpc_var_def] >> metis_tac[cj 2 copy_phi_var_rules, MEM]) >>
     metis_tac[]) >>
  drule fn_insts_mem_block >> strip_tac >>
  `fn_reachable fn bb.bb_label` by metis_tac[phi_single_origin_reachable] >>
  `MEM out i.inst_outputs` by simp[] >>
  drule_all closed_copy_region_reachable >>
  simp[Abbr `unmarked`]
QED

Triviality phi_retpc_region_seed:
  !origin fn v. copy_phi_var origin fn v ==>
    !region root. origin = RETPC_PARAM /\ wf_ssa fn /\ fn_inst_wf fn /\
       copy_region fn region {root} /\ v IN region ==> retpc_var fn root
Proof
  Induct_on `copy_phi_var` >>
  rpt strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  `inst.inst_opcode = PHI ==> phi_well_formed inst.inst_operands` by
    (strip_tac >> `inst_wf inst` by metis_tac[fn_inst_wf_def] >>
     qpat_x_assum `inst_wf inst` (mp_tac o REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  drule_all copy_region_inst_inputs >>
  simp[assign_var_operand_def, SUBSET_DEF] >> strip_tac >>
  fs[retpc_var_def] >> metis_tac[phi_copy_operand_mem_iff]
QED

Triviality phi_single_origin_retpc:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ fn_inst_wf fn /\
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\
  phi_single_origin (dfg_build_function fn) i = SOME root ==>
  (retpc_var fn v <=> retpc_var fn root)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (drule_all phi_single_origin_copy_region >> strip_tac >>
      `v = out` by fs[] >> fs[retpc_var_def] >>
      metis_tac[phi_retpc_region_seed, retpc_var_def]) >>
  metis_tac[phi_single_origin_retpc_to_output]
QED

Triviality phi_output_inst_map:
  wf_function fn /\ wf_ssa fn ==>
  !j. (MEM j (fn_insts (transform_function fn)) <=>
   ?i. MEM i (fn_insts fn) /\ j = transform_inst (dfg_build_function fn) i)
Proof
  strip_tac >> gen_tac >> drule_all phi_transform_function_wf_ssa >>
  disch_then (fn th => once_rewrite_tac[th]) >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, transform_block_def,
       PULL_EXISTS] >>
  `!ops. PERM (MAP (transform_inst (dfg_build_function fn)) ops)
       (transform_insts (dfg_build_function fn) ops)` by simp[transform_insts_perm] >>
  metis_tac[PERM_MEM_EQ, MEM_MAP]
QED

Triviality phi_retpc_backward:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ fn_inst_wf fn ==>
  !x. retpc_var (transform_function fn) x ==> retpc_var fn x
Proof
  strip_tac >> simp_tac bool_ss [retpc_var_def] >>
  `!origin g x. copy_phi_var origin g x ==>
      origin = RETPC_PARAM /\ g = transform_function fn ==> copy_phi_var RETPC_PARAM fn x`
    suffices_by metis_tac[] >>
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  drule_all phi_output_inst_map >> strip_tac >> fs[] >> gvs[] >>
  rename1 `MEM i (fn_insts fn)` >>
  Cases_on `phi_single_origin (dfg_build_function fn) i` >>
  gvs[transform_inst_def]
  >~ [`phi_single_origin _ i = SOME _`]
  >- (fs[GSYM retpc_var_def] >> metis_tac[phi_single_origin_retpc_to_output]) >>
  metis_tac[copy_phi_var_rules]
QED

Triviality phi_retpc_writer:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ fn_inst_wf fn /\
  retpc_shape_ok fn /\ MEM j (fn_insts (transform_function fn)) /\
  MEM x j.inst_outputs /\ retpc_var fn x ==>
  j.inst_outputs = [x] /\
  (j.inst_opcode = RETPC_PARAM \/
   (j.inst_opcode = ASSIGN /\ ?y. j.inst_operands = [Var y] /\ retpc_var fn y) \/
   (j.inst_opcode = PHI /\ (?y. MEM (Var y) j.inst_operands /\ retpc_var fn y) /\
      (!y. MEM (Var y) j.inst_operands ==> retpc_var fn y)))
Proof
  strip_tac >> drule_all phi_output_inst_map >> strip_tac >> fs[] >> gvs[] >>
  rename1 `MEM i (fn_insts fn)` >>
  `MEM x i.inst_outputs` by fs[transform_inst_preserves_outputs] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `i.inst_opcode = RETPC_PARAM \/
   (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ retpc_var fn y) \/
   (i.inst_opcode = PHI /\ (?y. MEM (Var y) i.inst_operands /\ retpc_var fn y) /\
      (!y. MEM (Var y) i.inst_operands ==> retpc_var fn y))` by
    (qpat_assum `retpc_shape_ok fn` (mp_tac o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
     disch_then (qspecl_then [`i`, `x`] mp_tac) >> simp[]) >>
  `i.inst_outputs = [x]` by
    (qpat_x_assum `inst_wf i` (mp_tac o REWRITE_RULE [inst_wf_def]) >>
     Cases_on `i.inst_outputs` >> fs[] >> Cases_on `t` >> fs[]) >>
  Cases_on `phi_single_origin (dfg_build_function fn) i`
  >- fs[transform_inst_def] >>
  simp[transform_inst_def] >> metis_tac[phi_single_origin_retpc, MEM]
QED

Triviality phi_marked_reachable_writer:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  (!x. marked x ==> ?i. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\
    (i.inst_opcode = RETPC_PARAM \/
     (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ marked y) \/
     (i.inst_opcode = PHI /\ (!y. MEM (Var y) i.inst_operands ==> marked y)))) ==>
  !bb i x. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
    MEM i bb.bb_instructions /\ MEM x i.inst_outputs /\ marked x ==> retpc_var fn x
Proof
  strip_tac >>
  qabbrev_tac `region = {w | marked w /\ ~retpc_var fn w}` >>
  `copy_region fn region {}` by
    (simp[copy_region_def, Abbr `region`, SUBSET_DEF] >> conj_tac
     >- (irule SUBSET_FINITE_I >> qexists_tac `set (fn_ir_vars fn)` >>
         simp[SUBSET_DEF, fn_ir_vars_member] >>
         metis_tac[fn_insts_mem_block, MEM]) >>
     gen_tac >> strip_tac >>
     qpat_x_assum `!x. marked x ==> _` drule >>
     disch_then (qx_choose_then `writer` strip_assume_tac)
     >- (fs[retpc_var_def] >> metis_tac[cj 1 copy_phi_var_rules, MEM]) >>
     qexists_tac `writer` >> fs[assign_var_operand_def]
     >- (strip_tac >> fs[retpc_var_def] >> metis_tac[cj 2 copy_phi_var_rules, MEM]) >>
     gen_tac >> strip_tac >> drule o2LatePhiElimTheory.phi_var_operands_member >>
     fs[retpc_var_def] >> metis_tac[cj 3 copy_phi_var_rules, MEM]) >>
  rpt strip_tac >> drule_all closed_copy_region_reachable >> simp[Abbr `region`]
QED

Triviality phi_retpc_forward:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ fn_inst_wf fn /\
  fn_pseudos_prefix fn /\ first_block_no_preds fn /\ retpc_shape_ok fn ==>
  !x. retpc_var fn x ==> retpc_var (transform_function fn) x
Proof
  strip_tac >>
  `wf_function (transform_function fn) /\ wf_ssa (transform_function fn) /\
   first_block_no_phi (transform_function fn)` by
    metis_tac[phi_elim_preserves_wf_function, phi_elim_preserves_wf_ssa] >>
  mp_tac (Q.INST [`fn` |-> `fn`] phi_output_inst_map) >> simp[] >> strip_tac >>
  `!x. retpc_var fn x ==> ?j. MEM j (fn_insts (transform_function fn)) /\
      MEM x j.inst_outputs` by
    (simp[] >> gen_tac >> simp[retpc_var_def] >>
     disch_then (strip_assume_tac o MATCH_MP copy_phi_var_has_writer)
     >> qexists_tac `transform_inst (dfg_build_function fn) inst` >>
     simp[transform_inst_preserves_outputs] >> qexists_tac `inst` >> simp[]) >>
  `!x. retpc_var fn x ==> ?j. MEM j (fn_insts (transform_function fn)) /\
    j.inst_outputs = [x] /\
    (j.inst_opcode = RETPC_PARAM \/
     (j.inst_opcode = ASSIGN /\ ?y. j.inst_operands = [Var y] /\ retpc_var fn y) \/
     (j.inst_opcode = PHI /\ !y. MEM (Var y) j.inst_operands ==> retpc_var fn y))` by
    (gen_tac >> strip_tac >>
     `?j. MEM j (fn_insts (transform_function fn)) /\ MEM x j.inst_outputs` by
       metis_tac[] >>
     drule_all phi_retpc_writer >> strip_tac >> metis_tac[]) >>
  mp_tac (Q.INST [`marked` |-> `retpc_var fn`, `fn` |-> `transform_function fn`]
       phi_marked_reachable_writer) >> simp[] >> strip_tac >>
  `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs /\ retpc_var fn x /\
          (?r. phi_single_origin (dfg_build_function fn) i = SOME r) ==>
       retpc_var (transform_function fn) x` by
    (rpt strip_tac >> drule fn_insts_mem_block >> strip_tac >>
     `fn_reachable fn bb.bb_label` by metis_tac[phi_single_origin_reachable] >>
     `MEM (transform_block (dfg_build_function fn) bb) (transform_function fn).fn_blocks` by
       (mp_tac (Q.INST [`fn` |-> `fn`] phi_transform_function_wf_ssa) >>
        simp[] >> disch_then (fn th => once_rewrite_tac[th]) >>
        simp[MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
     qpat_x_assum `!bb i x. _` (qspecl_then
       [`transform_block (dfg_build_function fn) bb`,
        `transform_inst (dfg_build_function fn) i`, `x`] mp_tac) >>
     simp[transform_block_label, phi_transform_reachable,
          MEM_transform_inst_transform_block, transform_inst_preserves_outputs]) >>
  simp_tac bool_ss [retpc_var_def] >>
  `!origin g x. copy_phi_var origin g x ==> origin = RETPC_PARAM /\ g = fn ==>
       copy_phi_var RETPC_PARAM (transform_function fn) x`
    suffices_by metis_tac[] >>
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  `MEM (transform_inst (dfg_build_function fn) inst)
       (fn_insts (transform_function fn))` by metis_tac[] >>
  Cases_on `phi_single_origin (dfg_build_function fn) inst` >>
  fs[transform_inst_def] >>
  metis_tac[copy_phi_var_rules, retpc_var_def]
QED

Triviality phi_unchanged_reachable:
  wf_function fn /\ wf_ssa fn /\ MEM j (fn_insts (reachable_fn (transform_function fn))) /\
  j.inst_opcode <> PHI /\ j.inst_opcode <> ASSIGN ==>
  MEM j (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  qpat_x_assum `MEM j _` (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  drule_all phi_transform_function_wf_ssa >>
  disch_then (assume_tac o AP_TERM ``ir_function_fn_blocks``) >>
  fs[MEM_MAP] >> gvs[transform_block_label, phi_transform_reachable, transform_block_def] >>
  rename1 `MEM bb fn.fn_blocks` >>
  `MEM i (MAP (transform_inst (dfg_build_function fn)) bb.bb_instructions)` by
    metis_tac[transform_insts_perm, PERM_MEM_EQ] >>
  fs[MEM_MAP] >> rename1 `MEM src bb.bb_instructions` >> gvs[] >>
  Cases_on `phi_single_origin (dfg_build_function fn) src` >>
  gvs[transform_inst_def, reachable_inst_fields] >>
  metis_tac[reachable_fn_mem_inst]
QED

Triviality phi_transform_retpc_shape:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ fn_inst_wf fn /\
  fn_pseudos_prefix fn /\ first_block_no_preds fn /\
  fn_inst_wf (transform_function fn) /\ retpc_shape_ok fn /\ opaque_use_ok fn ==>
  retpc_shape_ok (transform_function fn) /\ opaque_use_ok (transform_function fn)
Proof
  strip_tac >>
  `wf_function (transform_function fn) /\ wf_ssa (transform_function fn) /\
   first_block_no_phi (transform_function fn)` by
    metis_tac[phi_elim_preserves_wf_function, phi_elim_preserves_wf_ssa] >>
  `!x. retpc_var (transform_function fn) x <=> retpc_var fn x` by
    metis_tac[phi_retpc_forward, phi_retpc_backward] >>
  conj_tac
  >- (irule inline_retpc_pruning_from_writers >> simp[] >>
      `fn_defs_reach_uses (transform_function fn)` by metis_tac[wf_ssa_defs_reach_uses] >>
      `fn_phis_cover_preds (transform_function fn)` by
        metis_tac[wf_ssa_ssa_weak, ssa_weak_def] >>
      simp[] >> rpt conj_tac
      >- (fs[wf_ssa_def] >> metis_tac[ssa_outputs_same_inst, fn_insts_def])
      >- (rpt strip_tac >> drule_all phi_retpc_writer >> simp[]) >>
      gen_tac >> strip_tac >>
      `MEM i (fn_insts (reachable_fn fn))` by
        (irule phi_unchanged_reachable >> gvs[]) >>
      qpat_assum `retpc_shape_ok fn` (mp_tac o cj 1 o REWRITE_RULE [retpc_shape_ok_def]) >>
      disch_then (qspec_then `i` mp_tac) >> simp[] >> strip_tac >> metis_tac[reachable_retpc_var]) >>
  simp[opaque_use_ok_def] >> rpt strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`] phi_output_inst_map) >> simp[] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  Cases_on `phi_single_origin (dfg_build_function fn) i` >>
  gvs[transform_inst_def, retpc_use_ok_def, opaque_use_ok_def] >>
  metis_tac[retpc_use_ok_def]
QED

Triviality phi_walk_inst:
  walk_cert_inst ShapeO2 ctx fn s i /\
  (j = i \/ j = transform_inst (dfg_build_function fn) i) ==>
  walk_cert_inst ShapeO2 ctx fn s j
Proof
  strip_tac >> gvs[] >>
  Cases_on `phi_single_origin (dfg_build_function fn) i` >>
  gvs[transform_inst_def] >>
  `i.inst_opcode = PHI` by
    metis_tac[phi_single_origin_is_phi, is_phi_inst_def] >>
  `LENGTH i.inst_outputs = 1` by fs[walk_cert_inst_def, inst_wf_def] >>
  fs[walk_cert_inst_def] >>
  simp_tac (srw_ss()) [Once inst_wf_def, inst_shape_ok_at_def,
       inst_label_refs_ok_at_def, is_read0_opcode_def, is_param_opcode_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def]
QED

Triviality phi_walk_source_vars:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM v (fn_ir_vars (transform_function fn)) ==>
  MEM v (fn_ir_vars fn)
Proof
  strip_tac >>
  drule_all phi_transform_function_wf_ssa >> strip_tac >>
  qpat_x_assum `MEM v (fn_ir_vars _)` mp_tac >>
  asm_simp_tac (srw_ss()) [fn_ir_vars_member, MEM_MAP] >>
  disch_then (qx_choose_then `new_bb` (qx_choose_then `new_i`
    (CONJUNCTS_THEN ASSUME_TAC))) >>
  qpat_x_assum `?bb. _` (qx_choose_then `bb` strip_assume_tac) >>
  gvs[transform_block_def] >>
  `MEM new_i (MAP (transform_inst (dfg_build_function fn)) bb.bb_instructions)` by
    metis_tac[transform_insts_perm, PERM_MEM_EQ] >>
  fs[MEM_MAP] >> rename1 `MEM i bb.bb_instructions` >>
  Cases_on `phi_single_origin (dfg_build_function fn) i`
  >- (fs[transform_inst_def, fn_ir_vars_member] >> metis_tac[]) >>
  fs[transform_inst_def, inst_uses_def, MEM_operand_vars_eq_Var,
     first_block_no_phi_def] >>
  simp[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
  TRY (qexistsl_tac [`bb`, `i`] >> asm_simp_tac bool_ss [] >> NO_TAC) >>
  `i.inst_opcode = PHI /\ fn_reachable fn bb.bb_label` by
    metis_tac[phi_single_origin_is_phi, is_phi_inst_def, phi_single_origin_reachable] >>
  drule_all phi_single_origin_strict_dominance >>
  strip_tac >> metis_tac[]
QED

Theorem o2_walk_cert_phi_elimination:
  fn_pass_step rp (CFP_Simple VP_PhiElimination) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  MEM k [2; 10; 17; 39; 50] /\ o2_fn_row k fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_ssa fn /\ fn_pseudos_prefix fn` by
    fs[o2_fn_row_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `out.fpo_function = transform_function fn /\ out.fpo_label_map = [] /\
   out.fpo_supply = s` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def] >> strip_tac >> gvs[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ first_block_no_preds fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn` by fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts fn)` by
    (irule walk_cert_insts_self >> simp[]) >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts (transform_function fn))` by
    (simp[EVERY_MEM] >> gen_tac >> disch_then (strip_assume_tac o
       MATCH_MP phi_transform_function_inst_mem) >>
     fs[EVERY_MEM] >> metis_tac[phi_walk_inst]) >>
  `fn_inst_wf (transform_function fn)` by
    (simp[fn_inst_wf_def] >> fs[EVERY_MEM, walk_cert_inst_def] >>
     metis_tac[MEM_fn_insts]) >>
  drule_all phi_transform_retpc_shape >> strip_tac >>
  `wf_function (transform_function fn) /\ ssa_form (transform_function fn) /\
   first_block_no_phi (transform_function fn)` by
    metis_tac[phi_elim_preserves_wf_function, phi_elim_preserves_wf_ssa, wf_ssa_def] >>
  simp[walk_cert_def, GSYM fn_labels_def, phi_elim_preserves_fn_labels,
       phi_transform_cfg_edge] >>
  fs[wf_function_def, EVERY_MEM] >>
  metis_tac[phi_walk_source_vars, wf_function_def, ssa_form_icf_outputs_single_def]
QED
