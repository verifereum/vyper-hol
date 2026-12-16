(* Shape preserved while consuming the copy groups of a single scan. *)
Theory mmLocalCopyGroupShapeProofs
Ancestors
  mmLocalStructureProofs mmDfgProofs mmSupplySsaProofs mmWfProofs
  mmTransformSupply mmTransform mmScan mmCopy irSupply venomInst venomWf
  list rich_list sorting arithmetic alist venomFnScheduleRunner

Theorem mm_copy_emit_filter_id[local]:
  !lo mode ns reps s i out t.
    lo <= s.irs_next_inst /\
    apply_groups_inst_supply mode ns reps s i = (out,t) ==>
    FILTER (\id. id < lo) (MAP (\j. j.inst_id) out) =
    FILTER (\id. id < lo) [i.inst_id] /\
    s.irs_next_inst <= t.irs_next_inst
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def, fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs()] >>
  decide_tac
QED

Theorem mm_copy_flat_map_filter_ids[local]:
  !xs s ys t.
    lo <= s.irs_next_inst /\
    mm_flat_map_supply (apply_groups_inst_supply mode ns reps) s xs = (ys,t) ==>
    FILTER (\id. id < lo) (MAP (\i. i.inst_id) ys) =
    FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs)
Proof
  Induct >> simp[mm_flat_map_supply_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule_all mm_copy_emit_filter_id >> strip_tac >>
  `lo <= s1.irs_next_inst` by decide_tac >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `h.inst_id < lo` >> simp[MAP_APPEND, FILTER_APPEND_DISTRIB]
QED

Theorem mm_copy_group_filter_ids:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ lo <= s.irs_next_inst /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) ys) =
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs)
Proof
  strip_tac >> drule_all mm_copy_group_supply_flat_map >> strip_tac >>
  metis_tac[mm_copy_flat_map_filter_ids]
QED

Theorem mm_find_mem_id_filter[local]:
  !xs. OPTION_MAP (\i:instruction. i.inst_id)
    (FIND (\i. MEM i.inst_id ids) xs) =
    oHD (FILTER (\id. MEM id ids) (MAP (\i. i.inst_id) xs))
Proof
  Induct >> simp[FIND_thm, oHD_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[oHD_def]
QED

Theorem mm_copy_group_rep_id:
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep ==>
  rep_of_group xs cg = SOME (rep.inst_id,cg)
Proof
  strip_tac >>
  mp_tac (Q.SPEC `REVERSE xs`
    (Q.INST [`ids` |-> `cg.cg_inst_ids`] mm_find_mem_id_filter)) >>
  simp[sort_ids_by_block_def, rep_of_group_def, MAP_REVERSE, FILTER_REVERSE] >>
  Cases_on `REVERSE (FILTER (\id. MEM id cg.cg_inst_ids) (MAP (\i. i.inst_id) xs))` >>
  simp[oHD_def]
QED

Theorem mm_copy_group_rep_project:
  EVERY (\id. id < lo) cg.cg_inst_ids /\
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs) =
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) orig) ==>
  rep_of_group xs cg = rep_of_group orig cg
Proof
  strip_tac >>
  `!l:num list. FILTER (\id. MEM id cg.cg_inst_ids) (FILTER (\id. id < lo) l) =
                FILTER (\id. MEM id cg.cg_inst_ids) l` by
    (Induct >> simp[] >> rpt strip_tac >> fs[EVERY_MEM] >>
     rpt IF_CASES_TAC >> gvs[] >> metis_tac[]) >>
  simp[rep_of_group_def, sort_ids_by_block_def] >>
  qpat_x_assum `FILTER _ _ = FILTER _ _` (mp_tac o AP_TERM
    ``FILTER (\id. MEM id cg.cg_inst_ids)``) >>
  simp[]
QED

Theorem mm_copy_group_nop_member:
  MEM id (nop_ids_of_group dfg mode xs cg) ==>
  MEM id cg.cg_inst_ids
Proof
  simp[nop_ids_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block xs cg.cg_inst_ids)` >>
  simp[MEM_FILTER, MEM_REVERSE] >> strip_tac >>
  qpat_x_assum `REVERSE _ = _` (mp_tac o AP_TERM ``MEM (id:num)``) >>
  simp[MEM_FILTER, sort_ids_by_block_def, MEM_REVERSE]
QED

Theorem mm_copy_group_member_origin:
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_id < s.irs_next_inst /\ rep.inst_id <> j.inst_id /\
  j.inst_id < s.irs_next_inst /\ MEM j ys ==>
  ?i. MEM i xs /\ j.inst_id = i.inst_id /\
      (j = i \/ (MEM j.inst_id cg.cg_inst_ids /\ j = mk_nop_from i))
Proof
  strip_tac >>
  qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `FLAT _ = ys` (SUBST_ALL_TAC o SYM) >>
  fs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM i xs` >>
  qpat_x_assum `MEM j (if _ then _ else _)` mp_tac >>
  IF_CASES_TAC
  >- (strip_tac >>
     drule_all apply_groups_inst_supply_ids >> strip_tac >> metis_tac[NOT_LESS_EQUAL]) >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[mk_nop_from_def] >>
  metis_tac[mm_copy_group_nop_member]
QED

Theorem mm_copy_group_rep_graph:
  mm_supply_dfg_inv rest (xs,dfg,s) /\ MEM rep xs /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) ==>
  mm_supply_dfg_inv (FILTER (\i. i.inst_id <> rep.inst_id) xs ++ rest)
    (out, mm_replace_dfg_insts dfg [rep] out,t)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `?pre post. xs = pre ++ rep :: post` by metis_tac[MEM_SPLIT] >>
  `EVERY (\i. i.inst_id <> rep.inst_id) (pre ++ post)` by
    (fs[MAP_APPEND, ALL_DISTINCT_APPEND, EVERY_MEM, MEM_MAP, MEM_APPEND] >>
     metis_tac[]) >>
  `FILTER (\i. i.inst_id <> rep.inst_id) xs = pre ++ post` by
    (fs[EVERY_APPEND] >>
     `FILTER (\i. i.inst_id <> rep.inst_id) pre = pre /\
      FILTER (\i. i.inst_id <> rep.inst_id) post = post` by simp[FILTER_EQ_ID] >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `PERM (xs ++ rest) ([rep] ++ (pre ++ post ++ rest))` by
    (ONCE_REWRITE_TAC[PERM_SYM] >> simp[PERM_CONS_EQ_APPEND] >>
     qexistsl_tac [`pre`,`post ++ rest`] >> simp[]) >>
  irule mm_supply_rep_dfg >> simp[] >>
  metis_tac[mm_supply_dfg_inv_perm]
QED

Theorem mm_copy_nonload_nopped[local]:
  rep_of_group xs cg = SOME (rep.inst_id,cg) /\
  MEM u xs /\ u.inst_id <> rep.inst_id /\ MEM u.inst_id cg.cg_inst_ids /\
  u.inst_opcode <> mode_load_opcode mode /\
  dfg_get_inst_by_id g u.inst_id = SOME u /\
  rep_pin_id g mode rep.inst_id cg <> SOME u.inst_id ==>
  MEM u.inst_id (nop_ids_of_group g mode xs cg)
Proof
  simp[rep_of_group_def, nop_ids_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block xs cg.cg_inst_ids)` >> simp[] >>
  strip_tac >> gvs[MEM_FILTER] >>
  qpat_x_assum `REVERSE _ = _` (mp_tac o AP_TERM ``MEM (u:instruction).inst_id``) >>
  simp[sort_ids_by_block_def, MEM_REVERSE, MEM_FILTER, MEM_MAP] >> metis_tac[]
QED

Theorem mm_copy_rep_pin_has_output[local]:
  mm_dfg_matches g arena /\ ALL_DISTINCT (MAP (\i. i.inst_id) arena) /\
  MEM u arena /\ u.inst_outputs = [] ==>
  rep_pin_id g mode rid cg <> SOME u.inst_id
Proof
  rpt strip_tac >>
  qpat_x_assum `rep_pin_id _ _ _ _ = _` mp_tac >>
  simp[rep_pin_id_def, AllCaseEqs()] >>
  Cases_on `mode = DloadMerge` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  rename1 `dfg_get_def g v = SOME prod` >>
  `MEM prod arena /\ MEM v prod.inst_outputs` by metis_tac[mm_dfg_matches_def] >>
  `prod = u` by metis_tac[all_distinct_map_inv] >> gvs[]
QED

Theorem mm_copy_emitted_use_in_graph[local]:
  ys = FLAT (MAP (\i. if i.inst_id = rep.inst_id then out
                      else if MEM i.inst_id ns then [mk_nop_from i]
                      else [i]) xs) /\
  MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==>
  MEM u out \/ MEM u rest \/
  (MEM u xs /\ u.inst_id <> rep.inst_id /\ ~MEM u.inst_id ns)
Proof
  strip_tac >> gvs[MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM i xs` >>
  qpat_x_assum `MEM u (if _ then _ else _)` mp_tac >>
  rpt IF_CASES_TAC >> simp[] >> strip_tac >>
  gvs[mk_nop_from_def, inst_uses_def, operand_vars_def]
QED

Theorem mm_local_surviving_store_supply:
  u.inst_opcode = MSTORE /\ MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode ns rm s u = (out,t) /\ MEM u out ==>
  ~MEM u.inst_id ns /\
  (!cg. ALOOKUP rm u.inst_id = SOME cg ==> cg.cg_length = 32 /\ mode <> DloadMerge)
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def,
    venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
    venomInstTheory.operand_var_def] >>
  gvs[venomInstTheory.instruction_component_equality,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def]
QED

Theorem mm_copy_group_live_def:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_outputs = [] /\
  (!j. MEM j (xs ++ rest) /\ MEM j.inst_id cg.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))) /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  g = mm_replace_dfg_insts dfg [rep] out /\
  ns = nop_ids_of_group g mode xs cg /\
  ys = FLAT (MAP (\i. if i.inst_id = rep.inst_id then out
                      else if MEM i.inst_id ns then [mk_nop_from i]
                      else [i]) xs) /\
  MEM q xs /\ MEM v q.inst_outputs /\
  MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==>
  q.inst_id <> rep.inst_id /\ ~MEM q.inst_id ns
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  `rep_of_group xs cg = SOME (rep.inst_id,cg)` by metis_tac[mm_copy_group_rep_id] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (xs ++ rest))` by fs[mm_supply_dfg_inv_def] >>
  `q.inst_id <> rep.inst_id` by
    (strip_tac >> `q = rep` by metis_tac[all_distinct_map_inv, MEM_APPEND] >> gvs[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  `MEM q.inst_id (nop_ids_of_group g mode xs cg)` by metis_tac[] >>
  `MEM q.inst_id cg.cg_inst_ids` by metis_tac[mm_copy_group_nop_member] >>
  `q.inst_opcode = mode_load_opcode mode /\ q.inst_outputs = [v]` by
    (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _` (qspec_then `q` mp_tac) >>
     impl_tac >- metis_tac[MEM_APPEND] >> strip_tac >> gvs[]) >>
  qabbrev_tac `arena = out ++ (FILTER (\i. i.inst_id <> rep.inst_id) xs ++ rest)` >>
  `mm_dfg_matches g arena /\ ALL_DISTINCT (MAP (\i. i.inst_id) arena)` by
    (drule_all mm_copy_group_rep_graph >>
     simp[mm_supply_dfg_inv_def, Abbr `arena`]) >>
  drule_all mm_copy_emitted_use_in_graph >> disch_then assume_tac >>
  `MEM u arena` by (simp[Abbr `arena`, MEM_APPEND, MEM_FILTER] >> metis_tac[]) >>
  `dfg_get_inst_by_id g q.inst_id = SOME q /\ MEM u (dfg_get_uses g v)` by
    fs[mm_dfg_matches_def, Abbr `arena`, MEM_APPEND, MEM_FILTER, inst_uses_def] >>
  `EVERY (\i. MEM i.inst_id cg.cg_inst_ids) (dfg_get_uses g v)` by
    metis_tac[mm_local_deleted_load_users] >>
  `MEM u.inst_id cg.cg_inst_ids` by fs[EVERY_MEM] >>
  qpat_x_assum `MEM u out \/ _` strip_assume_tac
  >- (`MEM v s.irs_used_vars` by
        (fs[mm_supply_dfg_inv_def, list_subset_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
            PULL_EXISTS] >>
         qpat_assum `!x i. _ ==> MEM x s.irs_used_vars` (qspecl_then [`v`, `q`] mp_tac) >>
         simp[]) >>
      `u = rep` by (drule_all mm_local_mode_old_use >> metis_tac[]) >>
      qpat_x_assum `u = rep` SUBST_ALL_TAC >>
      `rep.inst_opcode = MSTORE /\ ?dst. rep.inst_operands = [Lit dst; Var v]` by
        (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _` (qspec_then `rep` mp_tac) >>
         impl_tac >- simp[MEM_APPEND] >> strip_tac >>
         gvs[inst_uses_def, operand_vars_def, operand_var_def]) >>
      drule_all mm_local_surviving_store_supply >> strip_tac >>
      `cg.cg_length = 32 /\ mode <> DloadMerge` by metis_tac[ALOOKUP_def] >>
      `dfg_get_inst_by_id g rep.inst_id = SOME rep /\ dfg_get_def g v = SOME q` by
        fs[mm_dfg_matches_def, Abbr `arena`, MEM_APPEND, MEM_FILTER] >>
      `rep_pin_id g mode rep.inst_id cg = SOME q.inst_id` by
        (qpat_x_assum `g = _` SUBST_ALL_TAC >> simp[rep_pin_id_def]) >>
      drule_all mm_local_deleted_unpinned >> strip_tac >> gvs[])
  >- (`MEM u xs` by (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _`
       (qspec_then `u` mp_tac) >> impl_tac >- simp[MEM_APPEND] >> strip_tac >> gvs[]) >>
      fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
  `u.inst_opcode = MSTORE /\ u.inst_outputs = []` by
    (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _` (qspec_then `u` mp_tac) >>
     impl_tac >- simp[MEM_APPEND] >> strip_tac >> gvs[]) >>
  `MEM u.inst_id (nop_ids_of_group g mode xs cg)` suffices_by metis_tac[] >>
  `mode_load_opcode mode <> MSTORE` by (Cases_on `mode` >> simp[mode_load_opcode_def]) >>
  `dfg_get_inst_by_id g u.inst_id = SOME u` by fs[mm_dfg_matches_def] >>
  `rep_pin_id g mode rep.inst_id cg <> SOME u.inst_id` by
    (drule_all mm_copy_rep_pin_has_output >> simp[]) >>
  metis_tac[mm_copy_nonload_nopped]
QED
