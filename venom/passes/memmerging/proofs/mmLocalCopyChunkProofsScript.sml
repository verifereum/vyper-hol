Theory mmLocalCopyChunkProofs
Ancestors
  mmLocalCopyGroupShapeProofs mmLocalStructureProofs mmSupplySsaProofs
  mmDfgProofs mmWfProofs mmTransformSupply mmTransform mmScan mmCopy
  irSupplyFreshProps irSupply venomFnScheduleRunner venomInst venomWf
  list rich_list alist arithmetic

Triviality copy_chunk_supply:
  apply_groups_inst_supply mode [] [(i.inst_id,cg)] s i = (out,t) ==>
  ir_supply_extends s t
Proof
  simp[apply_groups_inst_supply_def, ALOOKUP_def] >>
  rpt (IF_CASES_TAC >> simp[ir_supply_extends_refl]) >>
  Cases_on `fresh_inst_id s` >> simp[] >>
  rename1 `fresh_inst_id s = (_,s1)` >>
  Cases_on `fresh_ir_var s1` >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[fresh_inst_id_ir_supply_extends, fresh_ir_var_ir_supply_extends,
            ir_supply_extends_trans]
QED

Triviality copy_chunk_alloc:
  apply_groups_inst_supply mode [] [(i.inst_id,cg)] alloc i = (out,after) /\
  ir_supply_extends sk alloc /\ ir_supply_extends after sk' ==>
  if cg.cg_length <> 32 \/ mode = DloadMerge then
    out = [mk_bulk_copy_inst mode i cg]
  else if i.inst_opcode = MSTORE then
    out = [i]
  else
    ?alloc1 alloc2 lid v.
      fresh_inst_id alloc = (lid,alloc1) /\ fresh_ir_var alloc1 = (v,alloc2) /\
      sk.irs_next_inst <= lid /\ lid < sk'.irs_next_inst /\
      ~MEM v sk.irs_used_vars /\ MEM v sk'.irs_used_vars /\
      out = [mk_load_inst mode (i with inst_id := lid) cg.cg_src v;
             mk_mstore_from_load i cg.cg_dst v]
Proof
  simp[apply_groups_inst_supply_def, ALOOKUP_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `fresh_inst_id alloc` >> simp[] >>
  rename1 `fresh_inst_id alloc = (_,alloc1)` >>
  Cases_on `fresh_ir_var alloc1` >> simp[] >> strip_tac >> gvs[] >>
  drule fresh_ir_var_contract >> strip_tac >>
  gvs[fresh_inst_id_def, ir_supply_extends_def, list_subset_def, EVERY_MEM] >>
  metis_tac[LESS_LESS_EQ_TRANS, MEM]
QED

Triviality copy_chunk_compose:
  FLAT (MAP f (FLAT (MAP chunk xs))) =
    FLAT (MAP (\i. FLAT (MAP f (chunk i))) xs)
Proof
  Induct_on `xs` >> simp[MAP_APPEND]
QED

Triviality copy_chunk_singletons:
  !xs. FLAT (MAP (\i. [i]) xs) = xs
Proof
  Induct >> simp[]
QED

Triviality copy_chunk_keep:
  (!j. MEM j ch ==> j.inst_id = i.inst_id \/ lo <= j.inst_id) /\
  rep.inst_id < lo /\ EVERY (\id. id < lo) ns /\
  i.inst_id <> rep.inst_id /\ ~MEM i.inst_id ns ==>
  FLAT (MAP (\j. if j.inst_id = rep.inst_id then out
                 else if MEM j.inst_id ns then [mk_nop_from j]
                 else [j]) ch) = ch
Proof
  strip_tac >>
  `MAP (\j. if j.inst_id = rep.inst_id then out
             else if MEM j.inst_id ns then [mk_nop_from j]
             else [j]) ch = MAP (\j. [j]) ch` by
    (irule MAP_CONG >> simp[] >> rpt strip_tac >>
     fs[EVERY_MEM] >>
     `x.inst_id = i.inst_id \/ lo <= x.inst_id` by metis_tac[] >>
     `x.inst_id <> rep.inst_id /\ ~MEM x.inst_id ns` by
       metis_tac[NOT_LESS_EQUAL] >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[copy_chunk_singletons]
QED

Triviality copy_chunk_lookup_source:
  ALOOKUP (rep_map_of_groups orig groups) id = SOME cg ==>
  MEM cg groups /\ rep_of_group orig cg = SOME (id,cg) /\ MEM id cg.cg_inst_ids
Proof
  strip_tac >> drule ALOOKUP_MEM >>
  simp[rep_map_of_groups_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  qx_gen_tac `c` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `rep_of_group orig c` >> gvs[] >>
  drule mm_local_rep_member >> simp[]
QED

Triviality copy_chunk_append_map:
  rep_map_of_groups orig (pre ++ [cg]) =
  rep_map_of_groups orig pre ++
    case rep_of_group orig cg of NONE => [] | SOME entry => [entry]
Proof
  Cases_on `rep_of_group orig cg` >>
  simp[rep_map_of_groups_def, MAP_APPEND, FILTER_APPEND_DISTRIB]
QED

Triviality copy_chunk_write_not_shared:
  ALL_DISTINCT (FILTER
    (\id. ?i. MEM i orig /\ i.inst_id = id /\ i.inst_outputs = [])
    (mm_local_group_ids (pre ++ [cg]))) /\
  MEM i orig /\ i.inst_outputs = [] /\ MEM i.inst_id cg.cg_inst_ids ==>
  !c. MEM c pre ==> ~MEM i.inst_id c.cg_inst_ids
Proof
  simp[mm_local_group_ids_append, mm_local_group_ids_def, FILTER_APPEND_DISTRIB,
       ALL_DISTINCT_APPEND, MEM_FILTER, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality copy_chunk_find_absent:
  !xs. FIND P xs = NONE <=> EVERY (\i. ~P i) xs
Proof
  Induct >> simp[FIND_thm] >> rw[]
QED

Triviality copy_chunk_id_projection:
  EVERY (\i. i.inst_id < lo) orig /\
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs) = MAP (\i. i.inst_id) orig /\
  (!id. MEM id cg.cg_inst_ids ==> ?i. MEM i orig /\ i.inst_id = id) ==>
  rep_of_group xs cg = rep_of_group orig cg /\
  (FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = NONE ==>
   cg.cg_inst_ids = [] /\ rep_of_group orig cg = NONE) /\
  EVERY (\id. id < lo) cg.cg_inst_ids
Proof
  strip_tac >>
  `EVERY (\id. id < lo) cg.cg_inst_ids` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `FILTER (\id. id < lo) (MAP (\i. i.inst_id) orig) = MAP (\i. i.inst_id) orig` by
    simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF] >>
  `rep_of_group xs cg = rep_of_group orig cg` by
    (irule mm_copy_group_rep_project >>
     qexists_tac `lo` >> asm_rewrite_tac[]) >>
  simp[] >> strip_tac >>
  `cg.cg_inst_ids = []` by
    (Cases_on `cg.cg_inst_ids` >> simp[] >>
     qpat_x_assum `FIND _ _ = NONE` mp_tac >>
     simp[copy_chunk_find_absent, EVERY_MEM, MEM_REVERSE] >>
     qpat_x_assum `FILTER _ (MAP _ xs) = MAP _ orig` (mp_tac o AP_TERM ``MEM (h:num)``) >>
     simp[NoAsms, MEM_FILTER, MEM_MAP] >> metis_tac[MEM]) >>
  simp[rep_of_group_def, sort_ids_by_block_def, FILTER_EQ_NIL, EVERY_MEM]
QED

Triviality copy_chunk_scan_facts:
  mm_supply_dfg_inv rest (bb.bb_instructions,seed,sk) /\
  EVERY inst_wf bb.bb_instructions ==>
  ALL_DISTINCT (FILTER
    (\id. ?i. MEM i bb.bb_instructions /\ i.inst_id = id /\ i.inst_outputs = [])
    (mm_local_group_ids (scan_block seed mode bb).ss_flushed)) /\
  (!cg id. MEM cg (scan_block seed mode bb).ss_flushed /\ MEM id cg.cg_inst_ids ==>
    ?i. MEM i bb.bb_instructions /\ i.inst_id = id) /\
  (!cg i. MEM cg (scan_block seed mode bb).ss_flushed /\
    MEM i bb.bb_instructions /\ rep_of_group bb.bb_instructions cg = SOME (i.inst_id,cg)
    ==> i.inst_outputs = [])
Proof
  strip_tac >>
  `mm_dfg_matches seed (bb.bb_instructions ++ rest) /\
   ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (bb.bb_instructions ++ rest))` by
    metis_tac[mm_supply_dfg_inv_def] >>
  conj_tac
  >- (irule mm_local_scan_projected_unique >> simp[] >> rpt strip_tac >>
      `MEM li (bb.bb_instructions ++ rest) /\ MEM v li.inst_outputs` by
        metis_tac[mm_dfg_matches_def] >>
      `MEM i (bb.bb_instructions ++ rest)` by simp[MEM_APPEND] >>
      `li = i` by metis_tac[all_distinct_map_inv] >>
      gvs[]) >>
  conj_tac >- (rpt strip_tac >> drule_all mm_copy_scan_member >> metis_tac[]) >>
  rpt strip_tac >>
  `MEM i.inst_id cg.cg_inst_ids` by metis_tac[mm_local_rep_member] >>
  drule_all mm_copy_scan_member >>
  disch_then (qx_choose_then `j` (map_every assume_tac o CONJUNCTS)) >>
  `j = i` by metis_tac[all_distinct_map_inv] >>
  pop_assum SUBST_ALL_TAC >>
  Cases_on `i.inst_outputs = []` >> asm_rewrite_tac[] >>
  `i.inst_opcode = mode_load_opcode mode` by metis_tac[] >>
  `EVERY (\i. MEM i (bb.bb_instructions ++ rest)) bb.bb_instructions` by
    simp[EVERY_MEM, MEM_APPEND] >>
  drule_all mm_local_prefix_load_not_rep >> simp[]
QED

Triviality copy_chunk_pending_write:
  ALL_DISTINCT (FILTER
    (\id. ?j. MEM j orig /\ j.inst_id = id /\ j.inst_outputs = [])
    (mm_local_group_ids (pre ++ [cg]))) /\
  MEM i orig /\ i.inst_outputs = [] /\ MEM i.inst_id cg.cg_inst_ids /\
  (!id. MEM id ns ==> ?c. MEM c pre /\ MEM id c.cg_inst_ids) ==>
  ~MEM i.inst_id ns /\ ALOOKUP (rep_map_of_groups orig pre) i.inst_id = NONE
Proof
  strip_tac >>
  `!c. MEM c pre ==> ~MEM i.inst_id c.cg_inst_ids` by
    (mp_tac copy_chunk_write_not_shared >> asm_rewrite_tac[]) >>
  conj_tac >- metis_tac[] >>
  Cases_on `ALOOKUP (rep_map_of_groups orig pre) i.inst_id` >>
  simp[] >> drule copy_chunk_lookup_source >> metis_tac[]
QED

Triviality copy_chunk_new_nop:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\j. MEM j.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  MEM i xs /\ i.inst_id <> rep.inst_id /\ MEM i.inst_id cg.cg_inst_ids /\
  i.inst_outputs = [] /\ inst_wf i ==>
  MEM i.inst_id (nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg)
Proof
  strip_tac >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  drule_all mm_copy_group_rep_graph >> strip_tac >>
  qabbrev_tac `arena = out ++ (FILTER (\j. j.inst_id <> rep.inst_id) xs ++ rest)` >>
  `mm_dfg_matches (mm_replace_dfg_insts dfg [rep] out) arena /\
   ALL_DISTINCT (MAP (\j. j.inst_id) arena)` by fs[mm_supply_dfg_inv_def, Abbr `arena`] >>
  `MEM i arena` by simp[Abbr `arena`, MEM_APPEND, MEM_FILTER] >>
  `dfg_get_inst_by_id (mm_replace_dfg_insts dfg [rep] out) i.inst_id = SOME i` by
    fs[mm_dfg_matches_def] >>
  `rep_pin_id (mm_replace_dfg_insts dfg [rep] out) mode rep.inst_id cg <> SOME i.inst_id` by
    (irule mm_copy_rep_pin_has_output >> metis_tac[]) >>
  `i.inst_opcode <> mode_load_opcode mode` by
    (Cases_on `mode` >> simp[mode_load_opcode_def] >> strip_tac >>
     qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  drule mm_copy_group_rep_id >> strip_tac >>
  irule mm_copy_nonload_nopped >> simp[] >>
  qexists_tac `rep` >> asm_rewrite_tac[]
QED

Triviality copy_chunk_prefix_origin:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep_of_group xs cg = rep_of_group orig cg /\
  (!id. MEM id cg.cg_inst_ids ==> ?i. MEM i orig /\ i.inst_id = id) /\
  (!i. MEM i orig /\ rep_of_group orig cg = SOME (i.inst_id,cg) ==>
       i.inst_outputs = [] /\ chunk i = [i]) /\
  xs = FLAT (MAP chunk orig) ==>
  MEM rep orig /\ rep.inst_outputs = []
Proof
  strip_tac >>
  `MEM rep xs /\ MEM rep.inst_id cg.cg_inst_ids` by
    (conj_tac >- (drule FIND_MEM >> simp[MEM_REVERSE]) >>
     drule venomInstTheory.FIND_P >> simp[]) >>
  `rep_of_group orig cg = SOME (rep.inst_id,cg)` by
    metis_tac[mm_copy_group_rep_id] >>
  qpat_assum `!id. MEM id cg.cg_inst_ids ==> _` drule >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `i.inst_outputs = [] /\ chunk i = [i]` by metis_tac[] >>
  `MEM i xs` by (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[MEM]) >>
  `i = rep` by metis_tac[all_distinct_map_inv] >> gvs[]
QED

Triviality copy_chunk_snoc_element:
  rep_of_group orig cg = SOME (rep.inst_id,cg) /\
  rep.inst_id < lo /\ EVERY (\id. id < lo) fresh_nops /\
  ~MEM rep.inst_id fresh_nops /\
  (!j. MEM j old ==> j.inst_id = i.inst_id \/ lo <= j.inst_id) /\
  (i.inst_id = rep.inst_id ==> i = rep /\ ~MEM i.inst_id ns) /\
  (i.inst_outputs = [] /\ MEM i.inst_id cg.cg_inst_ids /\ i.inst_id <> rep.inst_id
   ==> MEM i.inst_id fresh_nops) /\
  (case ALOOKUP (rep_map_of_groups orig pre) i.inst_id of
     NONE =>
       old = (if MEM i.inst_id ns then [mk_nop_from i] else [i]) /\
       ((i.inst_outputs = [] /\ ?c. MEM c pre /\ MEM i.inst_id c.cg_inst_ids)
        ==> MEM i.inst_id ns)
   | SOME c =>
       ~MEM i.inst_id ns /\ i.inst_id <> rep.inst_id /\ ~MEM i.inst_id fresh_nops) /\
  next = FLAT (MAP (\j. if j.inst_id = rep.inst_id then out
                        else if MEM j.inst_id fresh_nops then [mk_nop_from j]
                        else [j]) old) ==>
  case ALOOKUP (rep_map_of_groups orig (pre ++ [cg])) i.inst_id of
    NONE =>
      next = (if MEM i.inst_id (fresh_nops ++ ns) then [mk_nop_from i] else [i]) /\
      ((i.inst_outputs = [] /\ ?c. MEM c (pre ++ [cg]) /\ MEM i.inst_id c.cg_inst_ids)
       ==> MEM i.inst_id (fresh_nops ++ ns))
  | SOME c =>
      ~MEM i.inst_id (fresh_nops ++ ns) /\
      ((ALOOKUP (rep_map_of_groups orig pre) i.inst_id = SOME c /\ next = old) \/
       (c = cg /\ i = rep /\ next = out))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[copy_chunk_append_map, ALOOKUP_APPEND] >>
  Cases_on `ALOOKUP (rep_map_of_groups orig pre) i.inst_id` >> fs[]
  >- (Cases_on `i.inst_id = rep.inst_id`
      >- (fs[] >> asm_rewrite_tac[ALOOKUP_def, MAP, FLAT, APPEND, MEM_APPEND]) >>
      simp[ALOOKUP_def, MEM_APPEND] >> conj_tac
      >- (Cases_on `MEM i.inst_id ns` >> Cases_on `MEM i.inst_id fresh_nops` >>
          gvs[mk_nop_from_def]) >>
      rpt strip_tac >> metis_tac[]) >>
  simp[MEM_APPEND] >> disj1_tac >> simp[] >>
  irule copy_chunk_keep >> qexistsl_tac [`i`, `lo`] >> asm_rewrite_tac[]
QED


Triviality copy_chunk_group_geometry:
  mm_supply_dfg_inv rest (xs,dfg,s) /\ EVERY inst_wf orig /\
  rep_of_group xs cg = rep_of_group orig cg /\
  (!id. MEM id cg.cg_inst_ids ==> ?i. MEM i orig /\ i.inst_id = id) /\
  (!i. MEM i orig /\ rep_of_group orig cg = SOME (i.inst_id,cg) ==>
       i.inst_outputs = []) /\
  ALL_DISTINCT (FILTER
    (\id. ?i. MEM i orig /\ i.inst_id = id /\ i.inst_outputs = [])
    (mm_local_group_ids (pre ++ [cg]))) /\
  (!id. MEM id ns ==> ?c. MEM c pre /\ MEM id c.cg_inst_ids) /\
  (!i. MEM i orig /\ ALOOKUP (rep_map_of_groups orig pre) i.inst_id = NONE ==>
       chunk i = (if MEM i.inst_id ns then [mk_nop_from i] else [i])) /\
  xs = FLAT (MAP chunk orig) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  fresh_nops = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg ==>
  MEM rep orig /\ rep.inst_outputs = [] /\ ~MEM rep.inst_id ns /\
  rep_of_group orig cg = SOME (rep.inst_id,cg) /\ ~MEM rep.inst_id fresh_nops /\
  (!id. MEM id fresh_nops ==> MEM id cg.cg_inst_ids) /\
  (!i. MEM i orig /\ i.inst_outputs = [] /\ MEM i.inst_id cg.cg_inst_ids /\
       i.inst_id <> rep.inst_id ==> MEM i.inst_id fresh_nops)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `!i. MEM i orig /\ i.inst_outputs = [] /\ MEM i.inst_id cg.cg_inst_ids ==>
       ~MEM i.inst_id ns /\ chunk i = [i]` by
    (rpt gen_tac >> strip_tac >>
     mp_tac copy_chunk_pending_write >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `!i. MEM i orig /\ rep_of_group orig cg = SOME (i.inst_id,cg) ==>
       i.inst_outputs = [] /\ chunk i = [i]` by
    (rpt strip_tac >> metis_tac[mm_local_rep_member]) >>
  drule_all copy_chunk_prefix_origin >> strip_tac >>
  `MEM rep.inst_id cg.cg_inst_ids` by (drule venomInstTheory.FIND_P >> simp[]) >>
  `rep_of_group orig cg = SOME (rep.inst_id,cg)` by metis_tac[mm_copy_group_rep_id] >>
  `~MEM rep.inst_id ns` by metis_tac[] >>
  `~MEM rep.inst_id fresh_nops` by
    (simp[] >> mp_tac (Q.INST [`dfg` |-> `mm_replace_dfg_insts dfg [rep] out`]
       mm_nop_ids_before_rep) >> asm_rewrite_tac[] >> simp[]) >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[mm_copy_group_nop_member] >>
  rpt gen_tac >> strip_tac >>
  `chunk i = [i]` by metis_tac[] >>
  `MEM i xs` by (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[MEM]) >>
  `inst_wf i` by fs[EVERY_MEM] >>
  drule_all copy_chunk_new_nop >> simp[]
QED


Triviality copy_chunk_emitted_ids:
  apply_groups_inst_supply mode [] [(i.inst_id,cg)] alloc i = (out,t) /\
  ir_supply_extends sk alloc /\ i.inst_id < sk.irs_next_inst ==>
  !j. MEM j out ==> j.inst_id = i.inst_id \/ sk.irs_next_inst <= j.inst_id
Proof
  strip_tac >>
  `sk.irs_next_inst <= alloc.irs_next_inst` by fs[ir_supply_extends_def] >>
  `i.inst_id < alloc.irs_next_inst` by decide_tac >>
  drule_all apply_groups_inst_supply_ids >> strip_tac >>
  rpt strip_tac >> metis_tac[LESS_EQ_TRANS]
QED

Triviality copy_chunks_fold:
  mm_supply_dfg_inv rest (orig,seed,sk) /\ EVERY inst_wf orig ==>
  !groups ys g t.
    ALL_DISTINCT (FILTER
      (\id. ?i. MEM i orig /\ i.inst_id = id /\ i.inst_outputs = [])
      (mm_local_group_ids groups)) /\
    (!cg id. MEM cg groups /\ MEM id cg.cg_inst_ids ==>
             ?i. MEM i orig /\ i.inst_id = id) /\
    (!cg i. MEM cg groups /\ MEM i orig /\ rep_of_group orig cg = SOME (i.inst_id,cg)
            ==> i.inst_outputs = []) /\
    FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (orig,seed,sk) groups = (ys,g,t) ==>
    mm_supply_dfg_inv rest (ys,g,t) /\ ir_supply_extends sk t /\
    FILTER (\id. id < sk.irs_next_inst) (MAP (\i. i.inst_id) ys) = MAP (\i. i.inst_id) orig /\
    ?ns chunk.
      ys = FLAT (MAP chunk orig) /\
      (!id. MEM id ns ==> ?cg. MEM cg groups /\ MEM id cg.cg_inst_ids) /\
      (!i. MEM i orig ==>
        case ALOOKUP (rep_map_of_groups orig groups) i.inst_id of
          NONE =>
            chunk i = (if MEM i.inst_id ns then [mk_nop_from i] else [i]) /\
            ((i.inst_outputs = [] /\ ?cg. MEM cg groups /\ MEM i.inst_id cg.cg_inst_ids)
             ==> MEM i.inst_id ns)
        | SOME cg =>
            ~MEM i.inst_id ns /\
            ?pre suf xs graph alloc alloc' .
              groups = pre ++ cg::suf /\
              FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
                (orig,seed,sk) pre = (xs,graph,alloc) /\
              ir_supply_extends sk alloc /\
              FIND (\j. MEM j.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME i /\
              apply_groups_inst_supply mode [] [(i.inst_id,cg)] alloc i = (chunk i,alloc') /\
              ir_supply_extends alloc' t)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_id < sk.irs_next_inst) orig` by
    fs[mm_supply_dfg_inv_def, EVERY_APPEND] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) orig)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- (simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF, rep_map_of_groups_def,
           ir_supply_extends_refl, mm_local_group_ids_def] >>
      qexistsl_tac [`[]`, `\i. [i]`] >> simp[copy_chunk_singletons]) >>
  qx_gen_tac `pre` >>
  disch_then (markerLib.hide_tac "copyChunksIH") >>
  qx_gen_tac `cg` >>
  simp[SNOC_APPEND, FOLDL_APPEND] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `mid = FOLDL
    (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (orig,seed,sk) pre` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  markerLib.use_hidden_assum "copyChunksIH"
    (qspecl_then [`mid0`, `mid1`, `mid2`] mp_tac) >>
  impl_tac
  >- (fs[mm_local_group_ids_append, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND] >>
      metis_tac[MEM_APPEND]) >>
  qpat_x_assum `marker$hide _ _` kall_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`ns`, `chunk`] (map_every assume_tac o CONJUNCTS))))) >>
  `!id. MEM id cg.cg_inst_ids ==> ?i. MEM i orig /\ i.inst_id = id` by
    (rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[MEM_APPEND, MEM]) >>
  drule_all copy_chunk_id_projection >> strip_tac >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE mid0)`
  >- (fs[] >>
      qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
      simp[mm_apply_copy_group_def] >> strip_tac >> gvs[] >>
      qexistsl_tac [`ns`, `chunk`] >> simp[copy_chunk_append_map] >>
      conj_tac >- metis_tac[MEM_APPEND] >>
      qx_gen_tac `i` >> strip_tac >>
      qpat_assum `!i. MEM i orig ==> option_CASE (ALOOKUP _ i.inst_id) _ _` drule >>
      Cases_on `ALOOKUP (rep_map_of_groups orig pre) i.inst_id` >>
      simp[MEM_APPEND] >- metis_tac[MEM] >>
      disch_then (CONJUNCTS_THEN2 assume_tac
        (qx_choosel_then [`earlier`, `suf`, `xs`, `graph`, `alloc`, `alloc'`]
          (map_every assume_tac o CONJUNCTS))) >>
      qexistsl_tac [`earlier`, `suf ++ [cg]`, `xs`, `graph`, `alloc`, `alloc'`] >>
      simp[] >> metis_tac[APPEND_ASSOC]) >>
  rename1 `FIND _ _ = SOME rep` >>
  qabbrev_tac `emitted = apply_groups_inst_supply mode [] [(rep.inst_id,cg)] mid2 rep` >>
  PairCases_on `emitted` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qabbrev_tac `fresh_nops = nop_ids_of_group
    (mm_replace_dfg_insts mid1 [rep] emitted0) mode mid0 cg` >>
  `t = emitted1` by
    (qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
     simp[mm_apply_copy_group_def]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) mid0)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `sk.irs_next_inst <= mid2.irs_next_inst` by fs[ir_supply_extends_def] >>
  `ir_supply_extends mid2 t` by metis_tac[copy_chunk_supply] >>
  drule_all mm_copy_group_supply_dfg >> strip_tac >>
  drule_all mm_copy_group_filter_ids >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[ir_supply_extends_trans] >>
  conj_tac >- metis_tac[] >>
  `!i. MEM i orig /\ ALOOKUP (rep_map_of_groups orig pre) i.inst_id = NONE ==>
       chunk i = (if MEM i.inst_id ns then [mk_nop_from i] else [i])` by
    (rpt strip_tac >>
     qpat_assum `!i. MEM i orig ==> option_CASE (ALOOKUP _ i.inst_id) _ _`
       (qspec_then `i` mp_tac) >>
     simp[NoAsms, ASSUME ``MEM (i:instruction) orig``,
          ASSUME ``ALOOKUP (rep_map_of_groups orig pre) i.inst_id = NONE``] >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `!i. MEM i orig /\ rep_of_group orig cg = SOME (i.inst_id,cg) ==> i.inst_outputs = []` by
    (metis_tac[MEM_APPEND, MEM]) >>
  `fresh_nops = nop_ids_of_group
     (mm_replace_dfg_insts mid1 [rep] emitted0) mode mid0 cg` by simp[Abbr `fresh_nops`] >>
  drule_all copy_chunk_group_geometry >> strip_tac >>
  qexistsl_tac [`fresh_nops ++ ns`,
    `\i. FLAT (MAP (\j. if j.inst_id = rep.inst_id then emitted0
                        else if MEM j.inst_id fresh_nops then [mk_nop_from j]
                        else [j]) (chunk i))`] >>
  conj_tac
  >- (qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
      simp[mm_apply_copy_group_def, Abbr `fresh_nops`, GSYM copy_chunk_compose]) >>
  conj_tac
  >- (simp[NoAsms, MEM_APPEND] >> metis_tac[]) >>
  qpat_x_assum `fresh_nops = nop_ids_of_group _ _ _ _` kall_tac >>
  qx_gen_tac `i` >> strip_tac >>
  `i.inst_id < sk.irs_next_inst /\ rep.inst_id < sk.irs_next_inst` by
    (qpat_assum `EVERY _ orig` (mp_tac o REWRITE_RULE[EVERY_MEM]) >> metis_tac[]) >>
  `EVERY (\id. id < sk.irs_next_inst) fresh_nops` by
    (qpat_assum `EVERY _ cg.cg_inst_ids` (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     simp[NoAsms, EVERY_MEM] >> metis_tac[]) >>
  `i.inst_id = rep.inst_id ==> i = rep /\ ~MEM i.inst_id ns` by
    metis_tac[all_distinct_map_inv] >>
  BETA_TAC >>
  qabbrev_tac `new_chunk = FLAT (MAP (\j. if j.inst_id = rep.inst_id then emitted0
                         else if MEM j.inst_id fresh_nops then [mk_nop_from j]
                         else [j]) (chunk i))` >>
  mp_tac (Q.INST [`lo` |-> `sk.irs_next_inst`, `out` |-> `emitted0`,
    `old` |-> `chunk i`, `next` |-> `new_chunk`] copy_chunk_snoc_element) >>
  impl_tac
  >- (qpat_assum `!i. MEM i orig /\ i.inst_outputs = [] /\
                     MEM i.inst_id cg.cg_inst_ids /\ _ ==> MEM i.inst_id fresh_nops`
        (qspec_then `i` (assume_tac o REWRITE_RULE[ASSUME ``MEM (i:instruction) orig``])) >>
      qpat_assum `Abbrev (new_chunk = _)`
        (fn th => REWRITE_TAC[REWRITE_RULE[markerTheory.Abbrev_def] th]) >>
      asm_rewrite_tac[] >>
      qpat_assum `!i. MEM i orig ==> option_CASE (ALOOKUP _ i.inst_id) _ _`
        (qspec_then `i` mp_tac) >>
      Cases_on `ALOOKUP (rep_map_of_groups orig pre) i.inst_id` >>
      qpat_assum `ALOOKUP (rep_map_of_groups orig pre) i.inst_id = _`
        (fn eq => simp[NoAsms, eq, ASSUME ``MEM (i:instruction) orig``])
      >- (disch_then (fn th => REWRITE_TAC[CONJUNCT1 th, CONJUNCT2 th]) >>
          Cases_on `MEM i.inst_id ns` >>
          (pop_assum (fn th => simp[NoAsms, th, mk_nop_from_def]))) >>
      rename1 `ALOOKUP _ i.inst_id = SOME c` >>
      disch_then (CONJUNCTS_THEN2 assume_tac
        (qx_choosel_then [`earlier`, `suf`, `xs`, `graph`, `alloc`, `alloc'`]
          (map_every assume_tac o CONJUNCTS))) >>
      drule copy_chunk_lookup_source >> strip_tac >>
      `i.inst_outputs = []` by metis_tac[] >>
      `~MEM i.inst_id cg.cg_inst_ids` by
        (strip_tac >> mp_tac copy_chunk_pending_write >> asm_rewrite_tac[] >>
         simp[NoAsms]) >>
      `i.inst_id <> rep.inst_id /\ ~MEM i.inst_id fresh_nops` by
        metis_tac[mm_local_rep_member] >>
      asm_rewrite_tac[] >>
      mp_tac (Q.INST [`cg` |-> `c`, `t` |-> `alloc'`, `out` |-> `chunk i`]
        copy_chunk_emitted_ids) >> asm_rewrite_tac[]) >>
  Cases_on `ALOOKUP (rep_map_of_groups orig (pre ++ [cg])) i.inst_id`
  >- (simp[NoAsms,
        ASSUME ``ALOOKUP (rep_map_of_groups orig (pre ++ [cg])) i.inst_id = NONE``] >>
      metis_tac[DISJ_COMM]) >>
  qpat_assum `ALOOKUP (rep_map_of_groups orig (pre ++ [cg])) i.inst_id = _`
    (fn eq => simp[NoAsms, eq]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  asm_rewrite_tac[]
  >- (rename1 `ALOOKUP (rep_map_of_groups orig pre) i.inst_id = SOME c` >>
      qpat_assum `!i. MEM i orig ==> option_CASE (ALOOKUP _ i.inst_id) _ _`
        (qspec_then `i` mp_tac) >>
      simp[NoAsms, ASSUME ``MEM (i:instruction) orig``,
        ASSUME ``ALOOKUP (rep_map_of_groups orig pre) i.inst_id = SOME c``] >>
      disch_then (CONJUNCTS_THEN2 assume_tac
        (qx_choosel_then [`earlier`, `suf`, `xs`, `graph`, `alloc`, `alloc'`]
          (map_every assume_tac o CONJUNCTS))) >>
      qexistsl_tac [`earlier`, `suf ++ [cg]`, `xs`, `graph`, `alloc`, `alloc'`] >>
      asm_rewrite_tac[APPEND_ASSOC] >> metis_tac[ir_supply_extends_trans]) >>
  qexistsl_tac [`pre`, `[]`, `mid0`, `mid1`, `mid2`, `t`] >>
  asm_rewrite_tac[ir_supply_extends_refl, APPEND_NIL]
QED

Theorem mm_copy_phase_chunks:
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,sk) /\
  EVERY inst_wf bb.bb_instructions /\
  groups = (scan_block dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups bb.bb_instructions groups /\
  transform_block_mode_supply dfg mode sk bb = (cc,sk') ==>
  ?ns chunk.
    cc.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
    (!id. MEM id ns ==>
       ?i cg. MEM i bb.bb_instructions /\ i.inst_id = id /\
              MEM cg groups /\ MEM id cg.cg_inst_ids) /\
    (!i. MEM i bb.bb_instructions ==>
      case ALOOKUP rs i.inst_id of
        NONE =>
          (chunk i = if MEM i.inst_id ns then [mk_nop_from i] else [i]) /\
          ((i.inst_outputs = [] /\ ?cg. MEM cg groups /\ MEM i.inst_id cg.cg_inst_ids)
           ==> MEM i.inst_id ns)
      | SOME cg =>
          ~MEM i.inst_id ns /\
          if cg.cg_length <> 32 \/ mode = DloadMerge then
            chunk i = [mk_bulk_copy_inst mode i cg]
          else if i.inst_opcode = MSTORE then
            chunk i = [i]
          else
            ?pre suf xs g alloc alloc1 alloc2 lid v.
              groups = pre ++ cg::suf /\
              FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
                (bb.bb_instructions,dfg,sk) pre = (xs,g,alloc) /\
              ir_supply_extends sk alloc /\
              FIND (\j. MEM j.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME i /\
              fresh_inst_id alloc = (lid,alloc1) /\ fresh_ir_var alloc1 = (v,alloc2) /\
              sk.irs_next_inst <= lid /\ lid < sk'.irs_next_inst /\
              ~MEM v sk.irs_used_vars /\ MEM v sk'.irs_used_vars /\
              chunk i = [mk_load_inst mode (i with inst_id := lid) cg.cg_src v;
                         mk_mstore_from_load i cg.cg_dst v])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `folded = FOLDL
    (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (bb.bb_instructions,dfg,sk) groups` >>
  PairCases_on `folded` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `cc.bb_instructions = folded0 /\ sk' = folded2` by
    (qpat_x_assum `transform_block_mode_supply _ _ _ _ = _` mp_tac >>
     qpat_assum `groups = _` (fn eq =>
       simp[NoAsms, transform_block_mode_supply_def, mm_transform_mode_def, SYM eq]) >>
     qpat_assum `FOLDL _ _ groups = _` (fn eq => simp[NoAsms, eq]) >>
     rw[] >> simp[NoAsms, basic_block_accfupds, combinTheory.K_THM]) >>
  mp_tac (Q.INST [`seed` |-> `dfg`] copy_chunk_scan_facts) >>
  asm_rewrite_tac[] >>
  qpat_assum `groups = _` (fn eq => simp[NoAsms, SYM eq]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `groups = _` kall_tac >>
  mp_tac (Q.INST [`orig` |-> `bb.bb_instructions`, `seed` |-> `dfg`] copy_chunks_fold) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`groups`, `folded0`, `folded1`, `folded2`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`ns`, `chunk`] (map_every assume_tac o CONJUNCTS))))) >>
  qexistsl_tac [`ns`, `chunk`] >> asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >>
  qx_gen_tac `i` >> strip_tac >>
  qpat_assum `!i. MEM i bb.bb_instructions ==> option_CASE (ALOOKUP _ i.inst_id) _ _`
    (qspec_then `i` mp_tac) >>
  Cases_on `ALOOKUP (rep_map_of_groups bb.bb_instructions groups) i.inst_id` >>
  qpat_assum `ALOOKUP (rep_map_of_groups bb.bb_instructions groups) i.inst_id = _`
    (fn eq => simp[NoAsms, eq, ASSUME ``MEM (i:instruction) bb.bb_instructions``]) >>
  rename1 `ALOOKUP _ i.inst_id = SOME cg` >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`pre`, `suf`, `xs`, `g`, `alloc`, `alloc'`]
      (map_every assume_tac o CONJUNCTS))) >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`after` |-> `alloc'`, `out` |-> `chunk i`, `sk'` |-> `folded2`]
    copy_chunk_alloc) >>
  asm_rewrite_tac[] >> simp[NoAsms] >>
  rpt (IF_CASES_TAC >> asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`alloc1`, `alloc2`, `lid`, `v`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`pre`, `suf`, `xs`, `g`, `alloc`, `alloc1`, `alloc2`, `lid`, `v`] >>
  asm_rewrite_tac[]
QED
