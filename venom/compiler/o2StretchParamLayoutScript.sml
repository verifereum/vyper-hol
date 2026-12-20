(*
 * MakeSSA, PhiElimination and SCCP preserve the entry parameter layout.
 *)
Theory o2StretchParamLayout
Ancestors
  paramLayout callLayoutDefs makeSsaDefs phiTransform sccpDefs venomWf
  makeSsaCurrentLockstepShape makeSsaCurrentProps o1MakeSsaFormats
  makeSsaCurrentInduct simplifyCfgStruct cfgTransformProps makeSsaOrder
  venomInst venomExecProofs list rich_list
  forwardingParamLayout passTransform passSimulationProps indexedLists passSharedDefs

val pf = ``FILTER (\i. is_param_opcode i.inst_opcode)``
val norm_op = ``\op. case op of Var v => Var "" | _ => op``
val pn = rhs (concl (QCONV (SIMP_CONV (srw_ss()) []) ``\i. i with <|inst_id := 0; inst_outputs := REPLICATE (LENGTH i.inst_outputs) "";
                          inst_operands := MAP ^norm_op i.inst_operands|>``))
val pv = rhs (concl (QCONV (SIMP_CONV (srw_ss()) []) ``\xs. MAP ^pn (^pf xs)``))
val bv = rhs (concl (QCONV (SIMP_CONV (srw_ss()) []) ``\bb. ^pv bb.bb_instructions``))

Triviality param_norm_at:
  param_inst_at k (^pn i) <=> param_inst_at k i
Proof
  simp[param_inst_at_def] >> Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> metis_tac[]
QED

Triviality param_norm_none:
  no_param_insts (MAP ^pn xs) <=> no_param_insts xs
Proof
  simp[no_param_insts_def, EVERY_MAP]
QED

Triviality param_norm_after:
  canonical_after_fmp k (MAP ^pn xs) <=> canonical_after_fmp k xs
Proof
  Cases_on `xs` >> simp[canonical_after_fmp_def, SIMP_RULE (srw_ss()) [] param_norm_at, param_norm_none, no_param_insts_def, EVERY_MAP]
QED

Triviality param_norm_canon:
  !xs k. canonical_entry_params_from k (MAP ^pn xs) <=> canonical_entry_params_from k xs
Proof
  Induct >> gvs[canonical_entry_params_from_def, SIMP_RULE (srw_ss()) [] param_norm_at,
                SIMP_RULE (srw_ss()) [] param_norm_after, no_param_insts_def, EVERY_MAP]
QED

Triviality param_view_sort:
  ^pv (phi_partition_insts xs) = ^pv xs /\
  no_param_insts (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
    (phi_partition_insts xs))
Proof
  `!op. is_param_opcode op ==> is_pseudo op /\ ~is_terminator op` by
    (rw[is_param_opcode_iff] >> simp[is_pseudo_def, is_terminator_def]) >>
  conj_tac
  >- (simp[phi_partition_insts_def, FILTER_APPEND_DISTRIB, FILTER_FILTER] >>
      Induct_on `xs` >> simp[] >> gen_tac >> Cases_on `is_param_opcode h.inst_opcode` >> fs[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
     (FILTER (\i. is_pseudo i.inst_opcode) xs)` by
    (simp[EVERY_MEM, MEM_FILTER] >> rpt strip_tac >> gvs[is_pseudo_def]) >>
  drule dropWhile_APPEND_EVERY >>
  disch_then (qspec_then `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) xs ++
                           FILTER (\i. is_terminator i.inst_opcode) xs` assume_tac) >>
  simp_tac std_ss [phi_partition_insts_def, GSYM APPEND_ASSOC] >>
  asm_rewrite_tac[] >>
  simp[no_param_insts_def, EVERY_MEM] >> rpt strip_tac >>
  imp_res_tac MEM_dropWhile_IMP >> fs[MEM_APPEND, MEM_FILTER] >> metis_tac[]
QED

Triviality layout_from_param_views:
  param_layout_ok f /\ MAP ^bv g.fn_blocks = MAP ^bv f.fn_blocks /\
  (!bb. MEM bb g.fn_blocks ==> no_param_insts
    (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) bb.bb_instructions)) ==>
  param_layout_ok g
Proof
  Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >> simp[param_layout_ok_def] >>
  rpt strip_tac
  >- (mp_tac (Q.SPECL [`^pf h.bb_instructions`,`0`] param_norm_canon) >>
      mp_tac (Q.SPECL [`^pf h'.bb_instructions`,`0`] param_norm_canon) >> gvs[]) >>
  `EVERY (\xs. xs = []) (MAP ^bv t)` by
    (simp[EVERY_MAP] >> fs[EVERY_MEM, no_param_insts_def, FILTER_EQ_NIL] >> metis_tac[]) >>
  `EVERY (\xs. xs = []) (MAP ^bv t')` by gvs[] >>
  fs[EVERY_MAP, EVERY_MEM, no_param_insts_def, FILTER_EQ_NIL] >> metis_tac[]
QED

Triviality param_rename_operands:
  !xs. MAP ^norm_op (rename_current_operands rs xs) = MAP ^norm_op xs
Proof
  Induct >> simp[rename_current_operands_def] >> Cases_on `h` >> simp[rename_current_operands_def]
QED

Triviality param_rename_insts:
  !xs s rs rs' s' ys. rename_current_block_insts s rs xs = (rs',s',ys) ==>
  ^pv ys = ^pv xs
Proof
  Induct >> simp[rename_current_block_insts_def] >> rpt gen_tac >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> gvs[rename_current_inst_def] >>
  pairarg_tac >> gvs[] >> drule rename_current_outputs_length >> strip_tac >>
  simp[param_rename_operands, is_param_opcode_def] >> IF_CASES_TAC >> simp[instruction_component_equality, param_rename_operands]
QED

Triviality param_update_phis:
  ALL_DISTINCT (MAP basic_block_bb_label bs) ==>
  MAP ^bv (update_current_succ_phis rs lbl bs succs) = MAP ^bv bs
Proof
  qid_spec_tac `bs` >> Induct_on `succs` >> fs[update_current_succ_phis_def] >>
  rpt strip_tac >> Cases_on `lookup_block h bs` >> simp[] >>
  drule lookup_block_label >> strip_tac >>
  irule EQ_TRANS >> first_x_assum (irule_at Any) >>
  simp[fn_labels_replace_block] >> irule replace_block_projection >> simp[] >>
  simp[FILTER_MAP, MAP_MAP_o, combinTheory.o_DEF] >>
  POP_ASSUM_LIST (K ALL_TAC) >> qspec_tac (`x.bb_instructions`,`xs`) >> Induct >> simp[] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[is_param_opcode_def] >>
  IF_CASES_TAC >> simp[]
QED

Triviality param_rename_blocks:
  (!t s rs bs sm ctrs s' bs'.
    ALL_DISTINCT (MAP basic_block_bb_label bs) /\
    rename_current_blocks s rs bs sm t = (ctrs,s',bs') ==>
    MAP ^bv bs' = MAP ^bv bs) /\
  (!ts s ctrs stacks bs sm ctrs' s' bs'.
    ALL_DISTINCT (MAP basic_block_bb_label bs) /\
    rename_current_children s ctrs stacks bs sm ts = (ctrs',s',bs') ==>
    MAP ^bv bs' = MAP ^bv bs)
Proof
  ho_match_mp_tac current_dom_tree_induction >> rpt conj_tac
  >- (rpt strip_tac >> gvs[rename_current_blocks_def, AllCaseEqs()] >>
      pairarg_tac >> gvs[] >> drule lookup_block_label >> strip_tac >>
      drule param_rename_insts >> strip_tac >>
      first_x_assum (drule_at (Pat `rename_current_children _ _ _ _ _ _ = _`)) >>
      simp[update_current_succ_phis_labels,fn_labels_replace_block] >> strip_tac >>
      `ALL_DISTINCT (MAP basic_block_bb_label
        (replace_block lbl (bb with bb_instructions := insts') bs))` by simp[fn_labels_replace_block] >>
      drule param_update_phis >> disch_then (qspecl_then
        [`case ALOOKUP sm lbl of NONE => [] | SOME ss => ss`,`rs1`,`lbl`] assume_tac) >>
      `MAP ^bv (replace_block lbl (bb with bb_instructions := insts') bs) = MAP ^bv bs` by
        (irule replace_block_projection >> gvs[]) >> gvs[]) >>
  simp[rename_current_blocks_def] >> rpt strip_tac >> gvs[rename_current_blocks_def] >>
  pairarg_tac >> gvs[] >> drule (CONJUNCT1 rename_current_blocks_labels) >> strip_tac >>
  first_x_assum (drule_at (Pat `rename_current_blocks _ _ _ _ _ = _`)) >> simp[] >> strip_tac >>
  first_x_assum (drule_at (Pat `rename_current_children _ _ _ _ _ _ = _`)) >> simp[]
QED

Triviality param_add_phis:
  ALL_DISTINCT (MAP basic_block_bb_label bs) /\
  add_phi_nodes_supply s df pm li bs defs = (bs',s') ==>
  MAP ^bv bs' = MAP ^bv bs
Proof
  strip_tac >> drule add_phi_nodes_supply_labels >> strip_tac >>
  irule LIST_EQ >> fs[EL_MAP] >>
  `LENGTH bs' = LENGTH bs` by metis_tac[LENGTH_MAP] >> simp[EL_MAP] >>
  rpt strip_tac >>
  `(EL x bs').bb_label = (EL x bs).bb_label` by
    (qpat_x_assum `MAP _ bs' = MAP _ bs` (mp_tac o Q.AP_TERM `EL x`) >> simp[EL_MAP]) >>
  `lookup_block (EL x bs).bb_label bs = SOME (EL x bs) /\
   lookup_block (EL x bs).bb_label bs' = SOME (EL x bs')` by
    (conj_tac >> irule MEM_lookup_block >> simp[EL_MEM]) >>
  drule_all add_phi_nodes_supply_prefix >> strip_tac >> gvs[] >>
  simp[FILTER_APPEND_DISTRIB] >>
  `^pf pre = []` by fs[EVERY_MEM, FILTER_EQ_NIL, is_param_opcode_def] >> simp[]
QED

Triviality param_reassign_ids:
  !ids xs. ^pv (reassign_current_inst_ids ids xs) = ^pv xs
Proof
  Induct >> Cases_on `xs` >> simp[reassign_current_inst_ids_def] >> gen_tac >> IF_CASES_TAC >> gvs[]
QED

Triviality param_cleanup_parts:
  !xs phis ordinary. simplify_current_phi_prefix_parts xs = (phis,ordinary) ==>
  ^pv (phis ++ ordinary) = ^pv xs
Proof
  Induct >> simp[simplify_current_phi_prefix_parts_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> pairarg_tac >> gvs[] >>
  IF_CASES_TAC >> strip_tac >> gvs[] >>
  imp_res_tac simplify_current_phi_opcodes >> gvs[is_param_opcode_def, FILTER_APPEND_DISTRIB]
QED

Triviality param_cleanup_blocks:
  MAP ^bv (simplify_current_phis_if enabled bs) = MAP ^bv bs
Proof
  Cases_on `enabled` >> simp[simplify_current_phis_if_def,simplify_current_phis_def] >>
  IF_CASES_TAC >> simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp[] >>
  rpt strip_tac >> simp[simplify_current_phi_block_def] >> Cases_on `x.bb_instructions` >> simp[] >>
  IF_CASES_TAC >> simp[simplify_current_phi_prefix_def] >> pairarg_tac >> gvs[] >>
  drule param_cleanup_parts >> strip_tac >>
  mp_tac (Q.SPECL [`h.inst_id::MAP (\inst. inst.inst_id) t`,`phis ++ ordinary`] param_reassign_ids) >>
  gvs[is_param_opcode_def]
QED

Theorem make_ssa_current_fn_param_layout:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  param_layout_ok f /\ make_ssa_current_fn s f = (f', s') ==>
  param_layout_ok f'
Proof
  strip_tac >> Cases_on `fn_entry_label f` >> gvs[make_ssa_current_fn_def] >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  irule layout_from_param_views >> simp[MEM_MAP] >> conj_tac
  >- (simp[make_ssa_order_block_def, GSYM phi_partition_insts_def] >>
      rpt strip_tac >> gvs[] >> metis_tac[CONJUNCT2 (BETA_RULE param_view_sort)]) >>
  qexists `f` >> simp[] >>
  `ALL_DISTINCT (MAP basic_block_bb_label f.fn_blocks)` by fs[wf_function_def, fn_labels_def] >>
  drule_all param_add_phis >> strip_tac >>
  drule add_phi_nodes_supply_labels >> strip_tac >>
  `ALL_DISTINCT (MAP basic_block_bb_label bbs1)` by fs[] >>
  drule_all (CONJUNCT1 param_rename_blocks) >> strip_tac >>
  `MAP ^bv (MAP make_ssa_order_block (simplify_current_phis_if
      (blocks_have_leading_phi f.fn_blocks) bbs2)) =
   MAP ^bv (simplify_current_phis_if (blocks_have_leading_phi f.fn_blocks) bbs2)` by
    (simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp[] >>
     rpt strip_tac >> simp[make_ssa_order_block_def, GSYM phi_partition_insts_def] >>
     metis_tac[CONJUNCT1 (BETA_RULE param_view_sort)]) >>
  gvs[] >> mp_tac (Q.INST [`enabled` |-> `blocks_have_leading_phi f.fn_blocks`, `bs` |-> `bbs2`] param_cleanup_blocks) >> gvs[]
QED

Triviality phi_transform_param_view:
  !xs. ^pv (MAP (phiTransform$transform_inst dfg) xs) = ^pv xs
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `h.inst_opcode = PHI`
  >- (simp[phiTransformTheory.transform_inst_def] >> Cases_on `phi_single_origin dfg h` >> gvs[is_param_opcode_def]) >>
  `phiTransform$transform_inst dfg h = h` by
    metis_tac[phiTransformTheory.transform_inst_non_phi, is_phi_inst_def] >>
  simp[] >> IF_CASES_TAC >> gvs[]
QED

Theorem phi_transform_function_param_layout:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  param_layout_ok f ==>
  param_layout_ok (phiTransform$transform_function f)
Proof
  strip_tac >> irule layout_from_param_views >> simp[phiTransformTheory.transform_function_def, MEM_MAP] >>
  conj_tac
  >- (rpt strip_tac >> gvs[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def] >>
      Cases_on `cfg_reachable_of (cfg_analyze f) bb'.bb_label` >>
      simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def, BETA_RULE param_view_sort]) >>
  qexists `f` >> simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp[] >>
  rpt strip_tac >> IF_CASES_TAC >>
  simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def,
       BETA_RULE param_view_sort, BETA_RULE phi_transform_param_view]
QED

Triviality sccp_param_class:
  (is_param_opcode (sccp_inst lat i).inst_opcode <=> is_param_opcode i.inst_opcode) /\
  ((is_param_opcode i.inst_opcode /\ (?w. i.inst_operands = [Lit w])) ==> sccp_inst lat i = i) /\
  (((sccp_inst lat i).inst_opcode <> INVOKE /\ (sccp_inst lat i).inst_opcode <> DALLOCA) <=>
   (i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA))
Proof
  simp[sccp_inst_def] >> rpt CASE_TAC >> gvs[is_param_opcode_def, is_param_opcode_iff, mk_nop_inst_def] >>
  rpt strip_tac >> gvs[const_subst_op_def, instruction_component_equality] >> metis_tac[]
QED

Theorem sccp_function_param_layout:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  param_layout_ok f /\ sccp_function f = SOME f' ==>
  param_layout_ok f'
Proof
  simp[sccp_function_def, AllCaseEqs(), analysis_function_transform_def, function_map_transform_def] >>
  strip_tac >> gvs[] >> irule forwardingParamLayoutTheory.layout_map_blocks >> simp[] >>
  rpt gen_tac >> strip_tac >> irule (BETA_RULE forwardingParamLayoutTheory.list_rel_carry) >>
  simp[analysis_block_transform_def] >>
  simp[flat_mapi_singleton, LIST_REL_EL_EQN, EL_MAPi] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[sccp_param_class] >>
  fs[EVERY_EL] >> metis_tac[sccp_param_class]
QED
