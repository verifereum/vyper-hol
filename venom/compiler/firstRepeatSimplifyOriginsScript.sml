Theory firstRepeatSimplifyOrigins
Ancestors
  firstRepeatNonassignOutputs firstRepeatPhi firstRepeatPhiOrigins simplifyCfgDefs simplifyCfgInvariant simplifyCfgStruct
  simplifyCfgShape simplifyCfgReachuses simplifyCfgBypassDataflow
  cfgTransform cfgTransformProps o2UnitShapeDefs algebraicOptSupplyProofs unitShapeDefs venomInst venomWf
  list pred_set rich_list

Definition scfg_instruction_origin_def[local]:
  scfg_instruction_origin i j <=>
    j.inst_id = i.inst_id /\
    set j.inst_outputs SUBSET set i.inst_outputs /\
    (j.inst_outputs <> [] /\ j.inst_opcode <> ASSIGN ==>
      i.inst_opcode <> ASSIGN) /\
    (j.inst_outputs <> [] /\ j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
      i.inst_opcode <> PHI) /\
    (j.inst_opcode = PHI ==> i.inst_opcode = PHI /\
      !v. MEM (Var v) j.inst_operands ==> MEM (Var v) i.inst_operands)
End

Triviality instruction_origin_refl[simp]:
  scfg_instruction_origin i i
Proof
  simp[scfg_instruction_origin_def]
QED

Triviality instruction_origin_trans:
  scfg_instruction_origin i j /\ scfg_instruction_origin j k ==>
  scfg_instruction_origin i k
Proof
  rw[scfg_instruction_origin_def, SUBSET_DEF] >>
  Cases_on `j.inst_outputs` >> Cases_on `k.inst_outputs` >> gvs[] >> metis_tac[]
QED

Definition scfg_origins_def[local]:
  scfg_origins fn fn' <=>
    !j. MEM j (fn_insts fn') ==>
    ?i. MEM i (fn_insts fn) /\ scfg_instruction_origin i j
End

Triviality origins_refl[simp]:
  scfg_origins fn fn
Proof
  simp[scfg_origins_def] >> metis_tac[instruction_origin_refl]
QED

Triviality origins_trans:
  scfg_origins fn fn' /\ scfg_origins fn' fn'' ==> scfg_origins fn fn''
Proof
  rw[scfg_origins_def] >> metis_tac[instruction_origin_trans]
QED

Triviality prune_origins:
  scfg_origins fn (remove_unreachable_blocks fn)
Proof
  Cases_on `fn_entry_label fn` >>
  simp[scfg_origins_def, remove_unreachable_blocks_def, fn_insts_def,
       MEM_fn_insts_blocks_iff, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[instruction_origin_refl]
QED

Triviality repair_inst_origin:
  scfg_instruction_origin i (fix_phi_inst incoming i)
Proof
  simp[scfg_instruction_origin_def, fix_phi_inst_def] >>
  rpt CASE_TAC >> gvs[] >> rpt strip_tac >>
  irule MEM_filter_phi_ops >> qexistsl_tac [`incoming`] >> simp[]
QED

Triviality repair_origins:
  scfg_origins fn (fix_all_phis fn)
Proof
  simp[scfg_origins_def, fix_all_phis_def, fix_phis_in_block_def, fn_insts_def,
       MEM_fn_insts_blocks_iff, MEM_MAP, MEM_APPEND, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[repair_inst_origin]
QED

Triviality subst_var_origin:
  (!op. f op = Var v ==> op = Var v) /\
  MEM (Var v) (MAP f ops) ==> MEM (Var v) ops
Proof
  metis_tac[MEM_MAP]
QED

Triviality subst_inst_origin:
  scfg_instruction_origin i (subst_label_inst old new i)
Proof
  simp[scfg_instruction_origin_def, subst_label_inst_def] >>
  rpt strip_tac >>
  irule subst_var_origin >> goal_assum (drule_at Any) >>
  Cases_on `op` >> simp[subst_label_op_def] >> CASE_TAC >> simp[]
QED

Triviality subst_map_inst_origin:
  scfg_instruction_origin i (subst_block_labels_inst lm i)
Proof
  simp[subst_block_labels_inst_def] >> IF_CASES_TAC >> simp[] >>
  simp[scfg_instruction_origin_def, subst_label_map_inst_def] >>
  rpt strip_tac >>
  irule subst_var_origin >> goal_assum (drule_at Any) >>
  Cases_on `op` >> simp[subst_label_map_op_def] >> CASE_TAC >> simp[]
QED

Triviality subst_origins:
  scfg_origins fn (subst_block_labels_fn lm fn)
Proof
  simp[scfg_origins_def, subst_block_labels_fn_def, subst_block_labels_block_def,
       fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, PULL_EXISTS] >>
  metis_tac[subst_map_inst_origin]
QED

Triviality bypass_update_origin:
  scfg_instruction_origin i (update_phi_bypass a b i)
Proof
  simp[update_phi_bypass_def] >> rpt IF_CASES_TAC >> simp[] >>
  simp[scfg_instruction_origin_def] >> rpt strip_tac
  >- metis_tac[remove_phi_label_member] >>
  irule subst_var_origin >> goal_assum (drule_at Any) >>
  Cases_on `op` >> simp[] >> CASE_TAC >> simp[]
QED

Triviality canon_origin:
  scfg_instruction_origin i (canon_jnz_inst i)
Proof
  simp[canon_jnz_inst_def] >> rpt CASE_TAC >> gvs[scfg_instruction_origin_def]
QED

Triviality bypass_instruction_origin:
  scfg_instruction_origin i
    (if src = a then
      (if target = a then update_phi_bypass a b else I)
        (if ~is_terminator i.inst_opcode then i
         else canon_jnz_inst (subst_label_inst b target i))
     else if src = target then update_phi_bypass a b i else i)
Proof
  `scfg_instruction_origin i
    (if ~is_terminator i.inst_opcode then i
     else canon_jnz_inst (subst_label_inst b target i))` by
    (IF_CASES_TAC >> simp[] >>
     metis_tac[instruction_origin_trans, subst_inst_origin, canon_origin]) >>
  Cases_on `src = a` >> Cases_on `target = a` >> Cases_on `src = target` >>
  gvs[combinTheory.I_DEF] >> metis_tac[instruction_origin_trans, bypass_update_origin]
QED

Triviality bypass_origins:
  wf_function fn /\ lookup_block a.bb_label fn.fn_blocks = SOME a /\
  do_merge_jump fn a b lm = SOME (fn',lm') ==> scfg_origins fn fn'
Proof
  strip_tac >>
  simp[scfg_origins_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  rpt strip_tac >>
  drule_all do_merge_jump_block_map >> strip_tac >>
  fs[MEM_MAP] >> metis_tac[bypass_instruction_origin]
QED

Triviality chain_origins:
  wf_function fn /\ MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
  can_merge_blocks fn a b /\
  fn' = fn with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label fn.fn_blocks))
    (bb_succs (merge_blocks a b)) ==> scfg_origins fn fn'
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label)
    (replace_block a.bb_label (merge_blocks a b)
       (remove_block b.bb_label fn.fn_blocks)))` by
    (irule chain_merge_base_labels >> fs[wf_function_def]) >>
  simp[scfg_origins_def, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  rpt strip_tac >>
  qpat_x_assum `MEM bb (update_succ_phi_labels _ _ _ _)` mp_tac >>
  simp[update_succ_phi_labels_exact, MEM_MAP] >> strip_tac >>
  rename1 `MEM src (replace_block _ _ _)` >>
  Cases_on `MEM src.bb_label (bb_succs (merge_blocks a b))` >>
  gvs[MEM_MAP] >>
  drule_all chain_merge_base_inst_origin >>
  strip_tac >>
  metis_tac[subst_inst_origin, instruction_origin_refl]
QED

val from_origin = ``\fn. wf_function fn /\ first_block_no_preds fn /\
  scfg_origins root fn``;

Triviality collapse_origins:
  !fn lm vis lbl. ^from_origin fn ==> ^from_origin (FST (collapse_dfs fn lm vis lbl))
Proof
  BETA_TAC >> ho_match_mp_tac collapse_dfs_preserves_predicate >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> fs[] >>
      metis_tac[do_merge_jump_wf, do_merge_jump_first_block_no_preds,
                bypass_origins, origins_trans]) >>
  rpt gen_tac >> strip_tac >>
  `a.bb_label = lbl /\ b.bb_label = next` by metis_tac[lookup_block_member_label] >>
  qpat_x_assum `a.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `b.bb_label = next` (SUBST_ALL_TAC o SYM) >>
  fs[] >> imp_res_tac lookup_block_member_label >>
  metis_tac[chain_merge_wf, chain_merge_first_block_no_preds, chain_origins, origins_trans]
QED

Triviality round_origins:
  wf_function fn /\ first_block_no_preds fn ==>
  wf_function (FST (simplify_cfg_round_with_labels fn)) /\
  first_block_no_preds (FST (simplify_cfg_round_with_labels fn)) /\
  scfg_origins fn (FST (simplify_cfg_round_with_labels fn))
Proof
  strip_tac >> simp[GSYM simplify_cfg_round_def, simplify_cfg_round_wf,
                  simplify_cfg_round_first_block_no_preds] >>
  Cases_on `fn_entry_label fn` >>
  simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `pruned = remove_unreachable_blocks fn` >>
  qabbrev_tac `ready = fix_all_phis pruned` >>
  `wf_function ready /\ first_block_no_preds ready /\ scfg_origins fn ready` by
    (simp[Abbr `ready`, Abbr `pruned`, remove_unreachable_blocks_wf,
          remove_unreachable_blocks_first_block_no_preds,
          fix_all_phis_wf, fix_all_phis_first_block_no_preds] >>
     metis_tac[prune_origins, repair_origins, origins_trans]) >>
  Cases_on `collapse_dfs ready [] [] x` >> PairCases_on `r` >> simp[] >>
  `scfg_origins fn q` by
    (mp_tac (BETA_RULE (Q.INST [`root` |-> `fn`] collapse_origins)) >>
     disch_then (qspecl_then [`ready`,`[]`,`[]`,`x`] mp_tac) >> simp[]) >>
  qabbrev_tac `closed = if r0 = [] then q else subst_block_labels_fn r0 q` >>
  `scfg_origins fn closed` by
    (Cases_on `r0 = []` >> simp[Abbr `closed`] >>
     metis_tac[origins_trans, subst_origins]) >>
  metis_tac[prune_origins, repair_origins, origins_trans]
QED

Triviality iter_origins:
  !n fn. wf_function fn /\ first_block_no_preds fn ==>
    wf_function (FST (simplify_cfg_iter_with_labels n fn)) /\
    scfg_origins fn (FST (simplify_cfg_iter_with_labels n fn))
Proof
  Induct >> simp[simplify_cfg_iter_with_labels_def] >>
  rpt strip_tac >> Cases_on `simplify_cfg_round_with_labels fn` >> simp[] >>
  qpat_assum `simplify_cfg_round_with_labels fn = _` (fn th =>
    drule_all round_origins >> disch_then (strip_assume_tac o REWRITE_RULE [th, pairTheory.FST])) >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >> simp[] >>
  first_x_assum drule_all >> simp[] >> metis_tac[origins_trans]
QED

Theorem simplify_cfg_phi_operand_defs_assign_or_phi:
  (wf_function func /\ fn_inst_wf func /\ first_block_no_preds func /\
   fn_shape_ok_at ShapeO2 func /\ fn_phi_operand_defs_assign_or_phi func /\
   simplify_cfg_fn_with_labels func = (func',labels) ==>
   fn_phi_operand_defs_assign_or_phi func') : bool
Proof
  strip_tac >>
  qpat_assum `simplify_cfg_fn_with_labels _ = _`
    (assume_tac o REWRITE_RULE [simplify_cfg_fn_with_labels_def]) >>
  mp_tac (Q.SPECL [`LENGTH func.fn_blocks`,`func`] iter_origins) >> simp[] >> strip_tac >>
  simp[fn_phi_operand_defs_assign_or_phi_def] >> rpt gen_tac >> strip_tac >>
  CCONTR_TAC >> fs[DE_MORGAN_THM, scfg_origins_def] >>
  `?i. MEM i (fn_insts func) /\ scfg_instruction_origin i phi` by metis_tac[] >>
  `?j. MEM j (fn_insts func) /\ scfg_instruction_origin j inst` by metis_tac[] >>
  Cases_on `inst.inst_outputs` >> fs[scfg_instruction_origin_def, SUBSET_DEF] >>
  metis_tac[fn_phi_operand_defs_assign_or_phi_def]
QED

Triviality mapped_distinct_filter_one:
  !xs.
    ALL_DISTINCT (MAP (f:instruction -> num) xs) /\ MEM j xs /\ P j /\
    (!k. MEM k xs /\ P k ==> f k = f j) ==>
    FILTER P xs = [j]
Proof
  Induct >> simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> gvs[]
  >- (Cases_on `P h` >> gvs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `P h` >> gvs[] >> metis_tac[]
QED

Theorem simplify_cfg_unique_nonassign_defs:
  fn_nonassign_outputs_single_def func /\
  wf_function func /\ fn_inst_wf func /\
  first_block_no_preds func /\ fn_shape_ok_at ShapeO2 func /\
  simplify_cfg_fn_with_labels func = (func',labels) ==>
  fn_nonassign_outputs_single_def func'
Proof
  PURE_REWRITE_TAC [fn_nonassign_outputs_single_def_filter] >> strip_tac >>
  qpat_assum `simplify_cfg_fn_with_labels _ = _`
    (assume_tac o REWRITE_RULE [simplify_cfg_fn_with_labels_def]) >>
  mp_tac (Q.SPECL [`LENGTH func.fn_blocks`,`func`] iter_origins) >> simp[] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  irule (BETA_RULE (Q.INST [`f` |-> `\i:instruction. i.inst_id`] mapped_distinct_filter_one)) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts func'))` by
    fs[wf_function_def, ao_fn_inst_ids_distinct_alt] >>
  simp[] >>
  fs[scfg_origins_def] >>
  `?i. MEM i (fn_insts func) /\ scfg_instruction_origin i inst` by metis_tac[] >>
  `inst.inst_outputs <> []` by (Cases_on `inst.inst_outputs` >> fs[]) >>
  `i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs` by
    fs[scfg_instruction_origin_def, SUBSET_DEF] >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [i]` by metis_tac[] >>
  rpt strip_tac >>
  `?j. MEM j (fn_insts func) /\ scfg_instruction_origin j k` by metis_tac[] >>
  `MEM v j.inst_outputs` by fs[scfg_instruction_origin_def, SUBSET_DEF] >>
  `MEM j (FILTER (\i. MEM v i.inst_outputs) (fn_insts func))` by simp[MEM_FILTER] >>
  qpat_assum `FILTER _ (fn_insts func) = [i]` (fn th =>
    pop_assum (mp_tac o PURE_REWRITE_RULE [th])) >>
  simp[scfg_instruction_origin_def] >> strip_tac >> fs[scfg_instruction_origin_def]
QED
