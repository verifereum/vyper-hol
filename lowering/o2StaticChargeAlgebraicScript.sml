Theory o2StaticChargeAlgebraic
Ancestors
  o2StaticChargeTransform algebraicOptDefs algebraicOptWfProofs
  algebraicOptSupplyProofs algebraicOptMainShapeProofs algebraicOptShapeProofs
  venomInst venomWf vyperCompiler passSharedDefs list rich_list arithmetic
  algebraicOptSsaCmpProofs algebraicOptCmpScanProofs

Triviality ao_resolve_static_carry:
  o2_static_list_carry [i] [ao_resolve_iszero_inst targets i]
Proof
  rw[o2_static_list_carry_def, ao_resolve_iszero_inst_def] >>
  gvs[ao_resolve_iszero_op_def, alloca_size_def]
QED

Triviality ao_offset_static_carry:
  o2_static_list_carry [i] [ao_handle_offset_inst i]
Proof
  Cases_on `i.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[o2_static_list_carry_def])
QED

Triviality ao_operand_order_static_carry:
  o2_static_list_carry [i] [ao_pre_flip_inst i] /\
  o2_static_list_carry [i] [ao_post_flip_inst i] /\
  o2_static_list_carry [i] [ao_post_flip_cmp_inst i]
Proof
  simp[ao_pre_flip_inst_def, ao_post_flip_inst_def, ao_post_flip_cmp_inst_def] >>
  rpt conj_tac >>
  rpt (CASE_TAC >> gvs[o2_static_list_carry_def, is_comparator_def,
                       flip_comparison_opcode_def])
QED

Triviality ao_cmp_static_carry:
  is_comparator i.inst_opcode ==>
  o2_static_list_carry [i] (ao_opt_comparator dfg ra lbl idx fr i)
Proof
  strip_tac >>
  Cases_on `fr "not"` >> Cases_on `fr "iz"` >> Cases_on `fr "xor"` >>
  Cases_on `i.inst_operands` >> simp[ao_opt_comparator_def] >>
  rename1 `i.inst_operands = lhs::rest` >> Cases_on `rest` >> simp[ao_opt_comparator_def] >>
  rename1 `i.inst_operands = lhs::rhs::rest` >> Cases_on `rest` >> simp[ao_opt_comparator_def] >>
  Cases_on `lhs = rhs` >> gvs[o2_static_list_carry_def] >>
  qmatch_goalsub_abbrev_tac `ao_opt_cmp_range ra lbl idx i gt signed` >>
  Cases_on `ao_opt_cmp_range ra lbl idx i gt signed` >>
  simp[] >>
  Cases_on `gt` >> Cases_on `signed` >>
  simp[ao_signed_boundaries_def, ao_unsigned_boundaries_def] >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  fs[is_comparator_def] >>
  rpt (IF_CASES_TAC >> gvs[is_comparator_def])
QED

Triviality ao_peephole_static_carry:
  o2_static_list_carry [i] (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  simp[ao_peephole_inst_def, LET_THM] >>
  rpt IF_CASES_TAC >> gvs[] >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[o2_static_list_carry_def]) >>
  simp[ao_opt_eq_def] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[o2_static_list_carry_def]) >>
  irule ao_cmp_static_carry >> simp[is_comparator_def]
QED

Triviality ao_producer_static_carry:
  ao_opt_producer dfg i = SOME out ==> o2_static_list_carry [i] out
Proof
  simp[ao_opt_producer_def] >>
  rpt (CASE_TAC >> gvs[]) >> strip_tac >> gvs[o2_static_list_carry_def]
QED

Triviality ao_post_flip_result_static_carry:
  !insts. o2_static_list_carry insts (ao_post_flip_result insts)
Proof
  recInduct ao_post_flip_result_ind >>
  simp[ao_post_flip_result_def, ao_operand_order_static_carry] >>
  rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`head` |-> `[i]`]
    o2_static_list_carry_cons)) >> simp[]
QED

Triviality ao_transform_inst_static_carry:
  o2_static_list_carry [i] (ao_transform_inst dfg ra lbl idx targets fr i)
Proof
  simp[ao_transform_inst_def] >>
  qabbrev_tac `j = ao_resolve_iszero_inst targets i` >>
  `o2_static_list_carry [i] [j]` by simp[Abbr `j`, ao_resolve_static_carry] >>
  irule o2_static_list_carry_trans >> qexists_tac `[j]` >> simp[] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_producer dfg j` >> simp[]
  >- (irule o2_static_list_carry_trans >>
      qexists_tac `ao_peephole_inst dfg ra lbl idx fr (ao_pre_flip_inst j)` >>
      simp[ao_post_flip_result_static_carry] >>
      irule o2_static_list_carry_trans >> qexists_tac `[ao_pre_flip_inst j]` >>
      simp[ao_peephole_static_carry, ao_operand_order_static_carry]) >>
  irule o2_static_list_carry_trans >> metis_tac[ao_producer_static_carry,
                                              ao_post_flip_result_static_carry]
QED

Triviality ao_cmp_flip_apply_static_carry:
  (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
    is_comparator i.inst_opcode /\ is_comparator opc) /\
  (MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
  (!out id v. ALOOKUP named i.inst_id = SOME (out,id,v) ==> i.inst_opcode = ASSERT) ==>
  o2_static_list_carry [i] (ao_cmp_flip_apply_inst flips removes named i)
Proof
  strip_tac >> simp[ao_cmp_flip_apply_inst_def] >>
  Cases_on `ALOOKUP flips i.inst_id` >> gvs[]
  >- (IF_CASES_TAC >> gvs[o2_static_list_carry_def] >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[] >>
      PairCases_on `x` >> gvs[o2_static_list_carry_def] >> metis_tac[]) >>
  PairCases_on `x` >> gvs[o2_static_list_carry_def] >>
  res_tac >> gvs[is_comparator_def]
QED

(* RETIRED: the statement applies ao_cmp_flip_function_supply with its old arguments.
Triviality ao_cmp_flip_function_static_carry:
  fn_inst_ids_distinct fn /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s fn = (out,t) ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn)` >>
  PairCases_on `r` >> simp[ao_cmp_flip_function_supply_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `EVERY (\i. MEM i (fn_insts fn)) (fn_insts fn)` by simp[EVERY_MEM] >>
  drule_all ao_cmp_flip_scan_provenance >> strip_tac >>
  gvs[ao_cmp_flip_apply_fn_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >> simp[] >> rpt strip_tac >>
  irule o2_static_list_carry_flat_map >> rpt strip_tac >>
  `MEM i (fn_insts_blocks fn.fn_blocks)` by
    (simp[passSimulationProofsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  irule ao_cmp_flip_apply_static_carry >> rpt conj_tac
  >- (rpt strip_tac >> drule_all ao_name_inserts_supply_lookup_key >>
      simp[MEM_MAP, pairTheory.EXISTS_PROD] >> rpt strip_tac >> gvs[] >>
      fs[EVERY_MEM, pairTheory.FORALL_PROD, GSYM fn_insts_def] >>
      metis_tac[ao_fn_inst_id_injective])
  >- metis_tac[] >>
  metis_tac[]
QED
*)
Triviality ao_cmp_flip_function_static_carry:
  fn_inst_ids_distinct fn /\ set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s insts fn = (out,t) ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  strip_tac >> drule ao_cmp_flip_function_supply_cases >> strip_tac >> simp[] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `EVERY (\i. MEM i (fn_insts fn)) insts` by fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >>
  drule_all ao_cmp_flip_scan_provenance >> strip_tac >>
  simp[ao_cmp_flip_apply_fn_insts] >>
  irule o2_static_list_carry_flat_map >> rpt strip_tac >>
  irule ao_cmp_flip_apply_static_carry >> rpt conj_tac
  >- (rpt strip_tac >> drule_all ao_name_inserts_supply_lookup_key >>
      simp[MEM_MAP, pairTheory.EXISTS_PROD] >> rpt strip_tac >> gvs[] >>
      fs[EVERY_MEM, pairTheory.FORALL_PROD, GSYM fn_insts_def] >>
      metis_tac[ao_fn_inst_id_injective])
  >- metis_tac[] >>
  metis_tac[]
QED

(* RETIRED: the statement names a definition that is gone.
Triviality ao_transform_insts_static_carry:
  !insts s idx out t.
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (out,t) ==>
    o2_static_list_carry insts out
Proof
  Induct >> simp[ao_transform_insts_supply_def] >> rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,s')` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s' (SUC idx) insts` >>
  simp[] >> strip_tac >> gvs[] >>
  irule o2_static_list_carry_cons >> simp[ao_transform_inst_static_carry] >>
  metis_tac[]
QED
*)
Triviality ao_transform_insts_static_carry:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  ao_visit ra targets (fn,s) p = (out,t) ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  strip_tac >> PairCases_on `p` >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)` >- gvs[ao_visit_def] >>
  rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,next)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `rw = ao_transform_inst
    (dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)) ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 rw fn` >>
  `fn_inst_ids_distinct mid` by
    (drule ao_alloc_fresh_props >> strip_tac >> simp[Abbr `mid`] >> irule ao_put_ids_distinct >>
     simp[] >> qexistsl_tac [`fr`, `s`, `next`] >> simp[Abbr `rw`, ao_transform_inst_layout]) >>
  drule venomInstTheory.FIND_MEM >> drule venomInstTheory.FIND_P >> simp[] >> strip_tac >> strip_tac >>
  `fn_insts mid = FLAT (MAP (\j. if j.inst_id = p2 then rw else [j]) (fn_insts fn))` by
    simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
         MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts mid` >> conj_tac
  >- (simp[] >> irule o2_static_list_carry_flat_map >> rpt strip_tac >> simp[] >> IF_CASES_TAC >> simp[] >>
      `i' = i` by metis_tac[ao_fn_inst_id_injective] >> simp[Abbr `rw`, ao_transform_inst_static_carry]) >>
  `set rw SUBSET set (fn_insts mid)` by
    (simp[pred_setTheory.SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  irule ao_cmp_flip_function_static_carry >>
  simp[] >> map_every qexists_tac [`rw`, `next`, `t`] >> simp[] >>
  gvs[ao_visit_def, Abbr `mid`, Abbr `rw`, Abbr `live`] >> metis_tac[ao_visit_flip_dfg]
QED

(* RETIRED: the statement names a definition that is gone.
Triviality ao_transform_blocks_static_carry:
  !bbs s out t.
    ao_transform_blocks_supply dfg ra targets s bbs = (out,t) ==>
    o2_static_list_carry (fn_insts_blocks bbs) (fn_insts_blocks out)
Proof
  Induct >> simp[ao_transform_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (head,s')` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s' bbs` >>
  simp[] >> strip_tac >> gvs[fn_insts_blocks_def] >>
  qpat_x_assum `ao_transform_block_supply _ _ _ _ _ = _` mp_tac >>
  simp[ao_transform_block_supply_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  irule o2_static_list_carry_append >>
  metis_tac[ao_transform_insts_static_carry]
QED
*)
Triviality ao_transform_blocks_static_carry:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (out,t) ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`ps`, `fn`, `s`, `out`, `t`] (Q.INST
    [`Q` |-> `\ps g t. o2_static_list_carry (fn_insts fn) (fn_insts g)`] ao_fold_ids)) >>
  impl_tac >- (simp[] >> rpt strip_tac >> drule_all ao_transform_insts_static_carry >>
              strip_tac >> irule o2_static_list_carry_trans >> goal_assum drule >> simp[]) >>
  simp[]
QED

(* TEMPORARILY CHEATED - the proof predates the ordered AlgebraicOptimization definition
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  pure_rewrite_tac[ao_transform_function_supply_def, LET_THM] >>
  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  simp[AllCaseEqs()] >> rpt strip_tac >>
  `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` by simp[Abbr `fn0`] >>
  drule ao_offset_function_insts >> strip_tac >>
  `o2_static_list_carry (fn_insts fn) (fn_insts fn0)` by
    (simp[] >> irule o2_static_list_carry_map >> simp[ao_offset_static_carry]) >>
  drule ao_initial_inst_id_bound >> strip_tac >>
  drule ao_initial_inst_ids_distinct >> strip_tac >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts_blocks fn0.fn_blocks)` by
    (once_rewrite_tac[GSYM fn_insts_def] >>
     simp[EVERY_MAP, ao_handle_offset_inst_shape]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts_blocks fn0.fn_blocks))` by
    (once_rewrite_tac[GSYM fn_insts_def] >>
     simp[MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape]) >>
  drule_all ao_transform_blocks_supply_distinct_ids >> strip_tac >>
  drule ao_transform_blocks_static_carry >> strip_tac >>
  `fn_inst_ids_distinct (fn0 with fn_blocks := bbs)` by
    simp[ao_fn_inst_ids_distinct_alt, fn_insts_def] >>
  drule_all ao_cmp_flip_function_static_carry >> strip_tac >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts fn0` >> simp[] >>
  irule o2_static_list_carry_trans >>
  qexists_tac `fn_insts (fn0 with fn_blocks := bbs)` >>
  conj_tac
  >- (qpat_x_assum `o2_static_list_carry (fn_insts_blocks fn0.fn_blocks) _` mp_tac >>
      fs[fn_insts_def] >> metis_tac[]) >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts fn2` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `ao_post_flip_cmp_function fn2 = out` (SUBST1_TAC o SYM) >>
  simp[ao_post_flip_cmp_function_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >> simp[] >> rpt strip_tac >>
  irule o2_static_list_carry_map >> simp[ao_operand_order_static_carry]
QED
*)
Theorem ao_transform_function_static_carry:
  wf_function fn /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (out,t) ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  pure_rewrite_tac[ao_transform_function_supply_def, LET_THM] >>
  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >> simp[] >> strip_tac >>
  rename1 `FOLDL _ _ _ = (mid,next)` >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by
    simp[Abbr `fn0`, ao_offset_function_insts] >>
  `o2_static_list_carry (fn_insts fn) (fn_insts fn0)` by
    (simp[] >> irule o2_static_list_carry_map >> simp[ao_offset_static_carry]) >>
  drule ao_initial_inst_id_bound >> strip_tac >>
  drule ao_initial_inst_ids_distinct >> strip_tac >>
  `fn_inst_ids_distinct fn0 /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    fs[ao_fn_inst_ids_distinct_alt, EVERY_MAP, MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape] >>
  qpat_x_assum `fn_insts fn0 = _` kall_tac >> drule_all ao_transform_blocks_static_carry >> strip_tac >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts fn0` >> simp[] >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts mid` >> simp[] >>
  qpat_x_assum `ao_post_flip_cmp_function mid = out` (SUBST1_TAC o SYM) >>
  simp[ao_post_flip_cmp_function_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >> simp[] >> rpt strip_tac >>
  irule o2_static_list_carry_map >> simp[ao_operand_order_static_carry]
QED
