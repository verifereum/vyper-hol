(* Shape preserved while consuming the copy groups of a single scan. *)
Theory mmLocalCopyGroupShapeProofs
Ancestors
  mmLocalPrefix mmLocalStructureProofs mmDfgProofs mmSupplySsaProofs mmSupplyWfProofs mmWfProofs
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

Theorem mm_copy_scan_member[local]:
  mm_dfg_matches seed (bb.bb_instructions ++ rest) /\
  EVERY inst_wf bb.bb_instructions /\
  MEM cg (scan_block seed mode bb).ss_flushed /\ MEM id cg.cg_inst_ids ==>
  ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\
      (q.inst_outputs = [] \/
       (q.inst_opcode = mode_load_opcode mode /\ ?a. q.inst_outputs = [a])) /\
      (inst_uses q = [] \/ (q.inst_opcode = MSTORE /\
        q.inst_outputs = [] /\ ?dst w. q.inst_operands = [Lit dst; Var w]))
Proof
  strip_tac >>
  `EVERY (\i. MEM i (bb.bb_instructions ++ rest)) bb.bb_instructions` by
    simp[EVERY_MEM, MEM_APPEND] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (qexists_tac `st` >> simp[] >>
      fs[EVERY_MEM] >> first_x_assum drule >>
      simp[inst_wf_def, LENGTH_NIL])
  >- (rename1 `MEM cpy bb.bb_instructions` >>
      qexists_tac `cpy` >> simp[] >>
      fs[EVERY_MEM] >> first_x_assum drule >>
      Cases_on `mode` >>
      gvs[inst_wf_def, mode_copy_opcode_def, LENGTH_NIL,
          inst_uses_def, operand_vars_def, operand_var_def]) >>
  qexists_tac `q` >>
  simp[MEM_APPEND, inst_uses_def, operand_vars_def, operand_var_def]
QED

Theorem mm_copy_group_rep_orig[local]:
  mm_supply_dfg_inv rest (orig,seed,s0) /\ orig = bb.bb_instructions /\
  EVERY inst_wf orig /\
  MEM cg (scan_block seed mode bb).ss_flushed /\
  FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) xs) =
    MAP (\i. i.inst_id) orig /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  (!i. MEM i xs /\ MEM i.inst_id cg.cg_inst_ids ==>
    ?q. MEM q orig /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) ==>
  MEM rep orig /\ rep.inst_outputs = []
Proof
  strip_tac >>
  `mm_dfg_matches seed (bb.bb_instructions ++ rest)` by metis_tac[mm_supply_dfg_inv_def] >>
  `EVERY inst_wf bb.bb_instructions` by metis_tac[] >>
  `MEM rep xs /\ MEM rep.inst_id cg.cg_inst_ids` by
    (conj_tac >- (drule FIND_MEM >> simp[MEM_REVERSE]) >>
     drule venomInstTheory.FIND_P >> simp[]) >>
  drule_all mm_copy_group_rep_id >> strip_tac >>
  `EVERY (\id. id < s0.irs_next_inst) cg.cg_inst_ids` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all mm_copy_scan_member >> strip_tac >>
     fs[mm_supply_dfg_inv_def, EVERY_MEM, MEM_APPEND] >>
     metis_tac[]) >>
  `FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) orig) =
    MAP (\i. i.inst_id) orig` by
    (simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF] >>
     fs[mm_supply_dfg_inv_def, EVERY_APPEND]) >>
  `rep_of_group orig cg = SOME (rep.inst_id,cg)` by
    metis_tac[mm_copy_group_rep_project] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `EVERY (\i. MEM i (bb.bb_instructions ++ rest)) bb.bb_instructions` by
    simp[EVERY_MEM, MEM_APPEND] >>
  `rep_of_group bb.bb_instructions cg = SOME (rep.inst_id,cg)` by metis_tac[] >>
  `?p. MEM p bb.bb_instructions /\ p.inst_id = rep.inst_id /\
       (p.inst_outputs = [] \/ p.inst_opcode = mode_load_opcode mode)` by
    (drule_all mm_copy_scan_member >> metis_tac[]) >>
  `p.inst_outputs = []` by
    (Cases_on `p.inst_outputs = []` >> simp[] >>
     `p.inst_opcode = mode_load_opcode mode` by metis_tac[] >>
     drule_all mm_local_prefix_load_not_rep >> metis_tac[]) >>
  qpat_x_assum `!i. MEM i xs /\ _ ==> _` drule_all >> strip_tac >>
  `q = p` by metis_tac[all_distinct_map_inv] >>
  qpat_x_assum `q = p` SUBST_ALL_TAC >>
  FULL_SIMP_TAC bool_ss []
QED

Theorem mm_copy_group_current_roles[local]:
  mm_supply_dfg_inv rest (bb.bb_instructions,seed,s0) /\
  EVERY inst_wf bb.bb_instructions /\
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  MEM cg (scan_block seed mode bb).ss_flushed /\
  FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) xs) =
    MAP (\i. i.inst_id) bb.bb_instructions /\
  (!i. MEM i xs /\ MEM i.inst_id cg.cg_inst_ids ==>
    ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) ==>
  !i. MEM i (xs ++ rest) /\ MEM i.inst_id cg.cg_inst_ids ==>
    (i.inst_outputs = [] \/
     (i.inst_opcode = mode_load_opcode mode /\ ?a. i.inst_outputs = [a])) /\
    (inst_uses i = [] \/ (MEM i xs /\ i.inst_opcode = MSTORE /\
        i.inst_outputs = [] /\ ?dst w. i.inst_operands = [Lit dst; Var w]))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_dfg_matches seed (bb.bb_instructions ++ rest)` by
    fs[mm_supply_dfg_inv_def] >>
  drule_all mm_copy_scan_member >> strip_tac >>
  `MEM i.inst_id (MAP (\j. j.inst_id) xs)` by
    (qpat_x_assum `FILTER _ _ = _` (mp_tac o AP_TERM ``MEM (i:instruction).inst_id``) >>
     simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `MEM i xs` by
    (`ALL_DISTINCT (MAP (\j. j.inst_id) (xs ++ rest))` by fs[mm_supply_dfg_inv_def] >>
     qpat_x_assum `MEM _ (MAP _ xs)`
       (qx_choose_then `candidate` strip_assume_tac o SIMP_RULE bool_ss [MEM_MAP]) >>
     `MEM candidate (xs ++ rest)` by simp[MEM_APPEND] >>
     `candidate = i` by metis_tac[all_distinct_map_inv] >>
     metis_tac[]) >>
  qpat_x_assum `!i. MEM i xs /\ _ ==> _` drule_all >> strip_tac >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  rename1 `i.inst_id = origin.inst_id` >>
  `origin = q` by metis_tac[all_distinct_map_inv] >>
  FULL_SIMP_TAC bool_ss [] >>
  simp[mk_nop_from_def, inst_uses_def, operand_vars_def]
QED

Theorem mm_copy_group_live_emitter[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_outputs = [] /\
  (!j. MEM j (xs ++ rest) /\ MEM j.inst_id cg.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))) /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  ns = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) /\
  MEM q xs /\ MEM v q.inst_outputs /\
  MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==>
  !r. apply_groups_inst_supply mode (FILTER ($<> rep.inst_id) ns)
    [(rep.inst_id,cg)] r q = ([q],r)
Proof
  strip_tac >>
  `ys = FLAT (MAP (\i. if i.inst_id = rep.inst_id then out
                        else if MEM i.inst_id ns then [mk_nop_from i]
                        else [i]) xs)` by
    (qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
     simp[mm_apply_copy_group_def]) >>
  `q.inst_id <> rep.inst_id /\ ~MEM q.inst_id ns` by
    (irule mm_copy_group_live_def >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`cg`, `dfg`, `mm_replace_dfg_insts dfg [rep] out`,
       `mode`, `out`, `rest`, `s`, `t`, `u`, `v`, `xs`, `ys`] >> asm_rewrite_tac[]) >>
  rpt gen_tac >> simp[apply_groups_inst_supply_def, MEM_FILTER]
QED

Theorem mm_copy_group_pending[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  lo <= s.irs_next_inst /\ EVERY (\i. i.inst_id < lo) orig /\
  ALL_DISTINCT (FILTER
    (\id. ?q. MEM q orig /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids (cg::pending))) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  MEM rep orig /\ rep.inst_outputs = [] /\
  (!c i. MEM c pending /\ MEM i xs /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q orig /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) /\
  (!c. MEM c pending ==> EVERY (\id. id < lo) c.cg_inst_ids) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  !c i. MEM c pending /\ MEM i ys /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q orig /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `rep.inst_id < s.irs_next_inst /\ i.inst_id < s.irs_next_inst` by
    (simp[] >> fs[EVERY_MEM] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  `!rid. (?q. MEM q orig /\ q.inst_id = rid /\ q.inst_outputs = []) /\
          MEM rid cg.cg_inst_ids ==> ~MEM rid c.cg_inst_ids` by
    (gen_tac >> strip_tac >>
     fs[mm_local_group_ids_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND, MEM_FILTER] >>
     qpat_x_assum `!x. _ /\ MEM x cg.cg_inst_ids ==> _` (qspec_then `rid` mp_tac) >>
     simp[MEM_FLAT, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `rep.inst_id <> i.inst_id` by
    (drule venomInstTheory.FIND_P >> strip_tac >> metis_tac[]) >>
  drule_all mm_copy_group_member_origin >>
  disch_then (qx_choose_then `old` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!c i. MEM c pending /\ _ ==> _`
    (qspecl_then [`c`, `old`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qexists_tac `q` >> simp[] >>
  Cases_on `q.inst_outputs = []`
  >- (simp[] >> metis_tac[]) >>
  `mk_nop_from (mk_nop_from q) = mk_nop_from q` by simp[mk_nop_from_def] >>
  metis_tac[]
QED

Theorem mm_copy_group_use_transport[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_outputs = [] /\
  (!j. MEM j (xs ++ rest) /\ MEM j.inst_id cg.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  (!j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)) /\
  (!q u v. MEM q xs /\ MEM v q.inst_outputs /\
    MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==> MEM q ys)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  Cases_on `apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep` >>
  rename1 `apply_groups_inst_supply _ _ _ _ _ = (out,sp)` >>
  `t = sp` by
    (qpat_assum `mm_apply_copy_group _ _ _ _ = _`
       (mp_tac o REWRITE_RULE [mm_apply_copy_group_def]) >> simp[]) >>
  qpat_x_assum `t = sp` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `ns = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg` >>
  qabbrev_tac `emit = apply_groups_inst_supply mode
    (FILTER ($<> rep.inst_id) ns) [(rep.inst_id,cg)]` >>
  `mm_flat_map_supply emit s xs = (ys,t)` by
    (drule_all mm_copy_group_supply_flat_map_rep >> simp[Abbr `emit`, Abbr `ns`]) >>
  `!q u v. MEM q xs /\ MEM v q.inst_outputs /\
    MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==> !r. emit r q = ([q],r)` by
    (rpt gen_tac >> strip_tac >>
     `ns = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg` by
       simp[Abbr `ns`] >>
     drule_all mm_copy_group_live_emitter >> simp[Abbr `emit`]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      irule (INST_TYPE [alpha |-> ``:ir_supply``] mm_local_use_order_transport) >> simp[] >>
      qexistsl_tac [`emit`, `s`, `t`] >> simp[] >> conj_tac
      >- (rpt strip_tac >>
          `MEM u (ys ++ rest)` by simp[MEM_APPEND] >>
          qpat_assum `!q u v. MEM q xs /\ _ ==> _` drule_all >>
          disch_then (qspec_then `r` mp_tac) >> simp[]) >>
      simp[Abbr `emit`] >> rpt strip_tac >>
      drule_all mm_local_mode_chunk_use >> simp[]) >>
  rpt strip_tac >>
  `!r. emit r q = ([q],r)` by metis_tac[] >>
  drule mm_local_flat_map_supply_member >>
  disch_then (qspec_then `q` mp_tac) >> simp[]
QED

Theorem mm_copy_use_order_trans[local]:
  (!j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)) /\
  (!j v. j < LENGTH zs /\ MEM v (inst_uses (EL j zs)) ==>
    (?a. a < j /\ MEM v (EL a zs).inst_outputs) \/
    (?b. b < LENGTH ys /\ EL j zs = EL b ys /\
      !a. a < b /\ MEM v (EL a ys).inst_outputs ==>
          ?k. k < j /\ EL k zs = EL a ys)) ==>
  !j v. j < LENGTH zs /\ MEM v (inst_uses (EL j zs)) ==>
    (?a. a < j /\ MEM v (EL a zs).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j zs = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k zs = EL a xs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!k w. k < LENGTH zs /\ _ ==> _` drule_all >>
  strip_tac >- metis_tac[] >>
  `MEM v (inst_uses (EL b ys))` by metis_tac[] >>
  qpat_x_assum `!k w. k < LENGTH ys /\ _ ==> _` drule_all >>
  strip_tac
  >- (disj1_tac >>
      qpat_x_assum `!a. a < b /\ _ ==> _` drule_all >>
      strip_tac >> metis_tac[]) >>
  rename1 `c < LENGTH xs` >>
  disj2_tac >> qexists_tac `c` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!a. a < c /\ _ ==> _` drule_all >>
  disch_then (qx_choose_then `mid` strip_assume_tac) >>
  `MEM v (EL mid ys).inst_outputs` by metis_tac[] >>
  qpat_x_assum `!a. a < b /\ _ ==> _` drule_all >>
  strip_tac >> metis_tac[]
QED

Theorem mm_copy_group_old_use[local]:
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!u v. MEM u ys /\ MEM v (inst_uses u) /\ MEM v s.irs_used_vars ==> MEM u xs)
Proof
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)`
  >- simp[mm_apply_copy_group_def] >>
  rename1 `FIND _ _ = SOME rep` >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  simp[mm_apply_copy_group_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `_ = t` (SUBST_ALL_TAC o SYM) >>
  drule mm_local_mode_old_use >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `FLAT _ = ys` (SUBST_ALL_TAC o SYM) >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  qpat_x_assum `MEM _ (if _ then _ else _)` mp_tac >>
  rpt IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  gvs[mk_nop_from_def, inst_uses_def, operand_vars_def] >>
  metis_tac[inst_uses_def]
QED

Theorem mm_copy_groups_use_transport[local]:
  !groups xs dfg s ys g t.
  mm_supply_dfg_inv rest (bb.bb_instructions,seed,s0) /\
  EVERY inst_wf bb.bb_instructions /\
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  s0.irs_next_inst <= s.irs_next_inst /\
  (!cg. MEM cg groups ==> MEM cg (scan_block seed mode bb).ss_flushed) /\
  ALL_DISTINCT (FILTER
    (\id. ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids groups)) /\
  FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) xs) =
    MAP (\i. i.inst_id) bb.bb_instructions /\
  (!c i. MEM c groups /\ MEM i xs /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) /\
  FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (xs,dfg,s) groups = (ys,g,t) ==>
  (!j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)) /\
  (!q u v. MEM q xs /\ MEM v q.inst_outputs /\ MEM v (inst_uses u) /\
    MEM u (ys ++ rest) ==> MEM q ys) /\
  (!u v. MEM u ys /\ MEM v (inst_uses u) /\ MEM v s.irs_used_vars ==> MEM u xs)
Proof
  Induct
  >- (simp[mm_local_group_ids_def] >> rpt strip_tac >>
      disj2_tac >> qexists_tac `j` >> simp[] >> metis_tac[]) >>
  pop_assum (markerLib.hide_tac "copyGroupsIH") >>
  pure_rewrite_tac[FOLDL, MEM] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (FILTER
    (\id. ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids groups))` by
    fs[mm_local_group_ids_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND] >>
  `MEM h (scan_block seed mode bb).ss_flushed /\
    (!cg. MEM cg groups ==> MEM cg (scan_block seed mode bb).ss_flushed)` by metis_tac[] >>
  Cases_on `FIND (\i. MEM i.inst_id h.cg_inst_ids) (REVERSE xs)`
  >- (qpat_x_assum `FOLDL _ _ groups = _` mp_tac >>
      simp[mm_apply_copy_group_def] >> strip_tac >>
      markerLib.use_hidden_assum "copyGroupsIH" (qspecl_then [`xs`, `dfg`, `s`, `ys`, `g`, `t`] mp_tac) >>
      impl_tac >- (simp[] >> metis_tac[]) >>
      strip_tac >> rpt strip_tac >> metis_tac[MEM_APPEND]) >>
  rename1 `FIND _ _ = SOME rep` >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!i. MEM i xs /\ MEM i.inst_id h.cg_inst_ids ==>
        ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
            (i = q \/ q.inst_outputs <> [] /\ i = mk_nop_from q)` by
    (rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
  `MEM rep bb.bb_instructions /\ rep.inst_outputs = []` by
    (irule mm_copy_group_rep_orig >> simp[] >>
     qexistsl_tac [`bb`, `h`, `mode`, `rest`, `s0`, `seed`, `xs`] >>
     simp[]) >>
  `!j. MEM j (xs ++ rest) /\ MEM j.inst_id h.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))` by
    (mp_tac (Q.INST [`cg` |-> `h`] mm_copy_group_current_roles) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) xs /\
    EVERY (\i. i.inst_id < s0.irs_next_inst) bb.bb_instructions /\
    mm_dfg_matches seed (bb.bb_instructions ++ rest)` by
    fs[mm_supply_dfg_inv_def, EVERY_APPEND, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `!c. MEM c groups ==> EVERY (\id. id < s0.irs_next_inst) c.cg_inst_ids` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM c (scan_block seed mode bb).ss_flushed` by metis_tac[] >>
     drule_all mm_copy_scan_member >> strip_tac >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!c i. MEM c groups /\ MEM i xs /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
        (i = q \/ q.inst_outputs <> [] /\ i = mk_nop_from q)` by metis_tac[] >>
  drule_all mm_copy_group_supply_ids >> strip_tac >>
  drule_all mm_copy_group_supply_dfg >> strip_tac >>
  drule_all mm_copy_group_filter_ids >> strip_tac >>
  mp_tac (Q.INST [`orig` |-> `bb.bb_instructions`, `lo` |-> `s0.irs_next_inst`,
    `pending` |-> `groups`, `cg` |-> `h`, `ys` |-> `mid0`, `g` |-> `mid1`,
    `t` |-> `mid2`] mm_copy_group_pending) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_all mm_copy_group_use_transport >> strip_tac >>
  drule_at (Pat `mm_apply_copy_group _ _ _ _ = _`) mm_copy_group_old_use >> strip_tac >>
  markerLib.use_hidden_assum "copyGroupsIH" (qspecl_then [`mid0`, `mid1`, `mid2`, `ys`, `g`, `t`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  strip_tac >>
  conj_tac
  >- (mp_tac (Q.INST [`ys` |-> `mid0`, `zs` |-> `ys`] mm_copy_use_order_trans) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM v s.irs_used_vars` by
        (fs[mm_supply_dfg_inv_def, list_subset_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
            PULL_EXISTS] >>
         qpat_assum `!x i. _ ==> MEM x s.irs_used_vars` (qspecl_then [`v`, `q`] mp_tac) >>
         simp[MEM_APPEND]) >>
      `MEM u (mid0 ++ rest)` by (fs[MEM_APPEND] >> metis_tac[]) >>
      `MEM q mid0` by metis_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem mm_copy_phase_use_transport:
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\
  EVERY inst_wf bb.bb_instructions /\
  mm_local_phase dfg (SOME mode) (bb,s) = (cc,t) ==>
  (!j v. j < LENGTH cc.bb_instructions /\ MEM v (inst_uses (EL j cc.bb_instructions)) ==>
    (?a. a < j /\ MEM v (EL a cc.bb_instructions).inst_outputs) \/
    (?b. b < LENGTH bb.bb_instructions /\ EL j cc.bb_instructions = EL b bb.bb_instructions /\
      !a. a < b /\ MEM v (EL a bb.bb_instructions).inst_outputs ==>
          ?k. k < j /\ EL k cc.bb_instructions = EL a bb.bb_instructions)) /\
  (!q u v. MEM q bb.bb_instructions /\ MEM v q.inst_outputs /\ MEM v (inst_uses u) /\
    MEM u (cc.bb_instructions ++ rest) ==>
    MEM q cc.bb_instructions)
Proof
  strip_tac >>
  qabbrev_tac `groups = (scan_block dfg mode bb).ss_flushed` >>
  qabbrev_tac `result = FOLDL
    (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (bb.bb_instructions,dfg,s) groups` >>
  PairCases_on `result` >>
  qpat_x_assum `Abbrev (groups = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev _`
    (assume_tac o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  `cc.bb_instructions = result0 /\ t = result2` by
    (qpat_x_assum `mm_local_phase _ _ _ = _` mp_tac >>
     qpat_assum `groups = _` (fn eq =>
       simp[NoAsms, mm_local_phase_def, transform_block_mode_supply_def, mm_transform_mode_def, SYM eq]) >>
     qpat_assum `FOLDL _ _ groups = _` (fn eq => simp[NoAsms, eq]) >> strip_tac >> gvs[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (bb.bb_instructions ++ rest)) /\
   EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
   mm_dfg_matches dfg (bb.bb_instructions ++ rest)` by
    fs[mm_supply_dfg_inv_def, EVERY_APPEND] >>
  `ALL_DISTINCT (FILTER
    (\id. ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids (scan_block dfg mode bb).ss_flushed))` by
    (irule mm_local_scan_projected_unique >>
     conj_tac
     >- (simp[NoAsms] >> rpt strip_tac >>
         `MEM li (bb.bb_instructions ++ rest) /\ MEM v li.inst_outputs` by
           metis_tac[mm_dfg_matches_def] >>
         `MEM q (bb.bb_instructions ++ rest)` by simp[MEM_APPEND] >>
         `li = q` by metis_tac[all_distinct_map_inv] >> gvs[]) >>
     fs[MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  mp_tac (Q.SPECL [`groups`, `bb.bb_instructions`, `dfg`, `s`, `result0`, `result1`, `result2`]
    (Q.INST [`seed` |-> `dfg`, `s0` |-> `s`] mm_copy_groups_use_transport)) >>
  impl_tac >-
    (simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF] >> rpt strip_tac >>
     qexists_tac `i` >> simp[]) >>
  metis_tac[]
QED
