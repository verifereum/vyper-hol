Theory mmSupplyWalkWfProofs
Ancestors
  mmSupplyWfProofs mmSupplySsaProofs mmWfProofs mmDfgProofs
  mmTransform mmTransformSupply mmScan irSupply venomWf venomInst venomState
  venomFnInstsProofs venomInstIdsProps dfgAnalysisProps passSharedDefs dretShapeDefs
  venomFnScheduleRunner passSharedList cfgNormBase list rich_list arithmetic

(* Supply invariant: only output names need coverage for later SSA freshness. *)
Definition mm_supply_wf_inv_def:
  mm_supply_wf_inv s fn <=>
    fn_inst_wf fn /\ wf_function fn /\ ssa_form fn /\
    EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
    list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars
End

Theorem mm_supply_wf_inv_init:
  fn_inst_wf fn /\ wf_function fn /\ ssa_form fn /\
  ir_supply_covers_fn s fn ==> mm_supply_wf_inv s fn
Proof
  simp[mm_supply_wf_inv_def, ir_supply_covers_fn_def,
    fn_ir_inst_ids_def, block_ir_inst_ids_def] >> strip_tac >>
  simp[fn_insts_def] >> irule mm_outputs_covered_blocks >>
  gvs[fn_ir_vars_def]
QED

Theorem indexed_supply_ids:
  wf_function fn /\ EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  n < LENGTH fn.fn_blocks /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (cc,t) ==>
  fn_inst_ids_distinct (fn with fn_blocks := LUPDATE cc n fn.fn_blocks) /\
  EVERY (\id. id < t.irs_next_inst) (fn_ir_inst_ids (fn with fn_blocks := LUPDATE cc n fn.fn_blocks))
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL n fn.fn_blocks).bb_instructions)` by
    metis_tac[wf_function_def, fn_inst_ids_distinct_block, MEM_EL] >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (EL n fn.fn_blocks).bb_instructions` by
    (fs[(SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def), EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >> fs[EVERY_MEM] >>
     metis_tac[MEM_EL]) >>
  drule_all transform_block_supply_ids >> strip_tac >>
  simp[fn_inst_ids_distinct_def, (SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def)] >>
  irule mm_projection_lupdate_ids >>
  fs[wf_function_def, fn_inst_ids_distinct_def] >>
  simp[EVERY_MAP, combinTheory.o_DEF] >>
  qexists_tac `s.irs_next_inst` >> simp[GSYM (SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def)] >>
  metis_tac[MEM_MAP]
QED

Theorem indexed_supply_outputs:
  wf_function fn /\
  EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  n < LENGTH fn.fn_blocks /\ ssa_form fn /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (cc,t) ==>
  ssa_form (fn with fn_blocks := LUPDATE cc n fn.fn_blocks) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs)
    (fn_insts (fn with fn_blocks := LUPDATE cc n fn.fn_blocks)))) t.irs_used_vars
Proof
  simp[ssa_form_def, fn_insts_def] >> strip_tac >>
  drule_at (Pat `transform_block_supply _ _ _ = _`) mm_index_supply_block_context >>
  fs[mm_supply_context_def, wf_function_def, fn_inst_ids_distinct_def,
     venomFnInstsProofsTheory.fn_insts_blocks_map_id,
     SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def]
QED

Theorem indexed_supply_inv:
  mm_supply_wf_inv s fn /\ n < LENGTH fn.fn_blocks /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (cc,t) ==>
  mm_supply_wf_inv t (fn with fn_blocks := LUPDATE cc n fn.fn_blocks)
Proof
  simp[mm_supply_wf_inv_def] >> strip_tac >>
  drule_all indexed_supply_ids >> strip_tac >>
  drule_all indexed_supply_outputs >> strip_tac >>
  `MEM (EL n fn.fn_blocks) fn.fn_blocks` by metis_tac[MEM_EL] >>
  drule_all transform_block_supply_wf_last >> strip_tac >>
  drule_all transform_block_supply_succs >> strip_tac >>
  drule transform_block_supply_label >> strip_tac >>
  `EVERY inst_wf cc.bb_instructions` by
    (irule transform_block_supply_inst_wf >> goal_assum (drule_at Any) >>
     fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (fs[fn_inst_wf_def, EVERY_MEM] >> rw[MEM_LUPDATE] >> fs[] >> metis_tac[MEM_EL]) >>
  irule indexed_replacement_wf >> simp[]
QED

Theorem selected_dload_supply_inv:
  mm_supply_wf_inv s fn /\ MEM src fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i src.bb_instructions) ==>
  mm_supply_wf_inv s (fn with fn_blocks := MAP (transform_block_dload
    (find_dload_pairs (dfg_build_function fn) insts)) fn.fn_blocks)
Proof
  simp[mm_supply_wf_inv_def] >> strip_tac >>
  drule_all selected_dload_function_wf >> strip_tac >>
  fs[dload_function_inst_wf, dload_function_ssa,
     (SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def),
     MAP_MAP_o, combinTheory.o_DEF, dload_preserves_ids] >>
  fs[list_subset_def, EVERY_MEM] >> metis_tac[dload_function_output_mem]
QED

Theorem mm_dload_rename_phi[local]:
  !ops. phi_well_formed ops ==>
  phi_well_formed (MAP (subst_operand old (Var new)) ops)
Proof
  ho_match_mp_tac venomInstTheory.phi_pairs_ind >>
  simp[phi_well_formed_def, subst_operand_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[phi_well_formed_def]
QED

Theorem mm_dload_rename_labels[local]:
  !ops. MAP get_label (MAP (subst_operand old (Var new)) ops) = MAP get_label ops
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[subst_operand_def, get_label_def] >>
  IF_CASES_TAC >> simp[get_label_def]
QED

Theorem mm_dload_rename_inst_wf[local]:
  inst_wf i ==> inst_wf (subst_operands old (Var new) i)
Proof
  simp[inst_wf_def, subst_operands_def] >>
  Cases_on `i.inst_opcode` >> simp[] >> rpt strip_tac >>
  gvs[subst_operand_def]
  >- (rewrite_tac[GSYM EVERY_MAP, mm_dload_rename_labels] >> fs[EVERY_MAP])
  >- metis_tac[mm_dload_rename_phi]
  >- (Cases_on `i.inst_operands` >> gvs[parse_dret_shape_def] >>
      Cases_on `h` >> gvs[parse_dret_shape_def, subst_operand_def]) >>
  metis_tac[LENGTH_MAP, LENGTH_NIL]
QED

Theorem mm_dload_multi_split[local]:
  mm_dload_multi_inst lid sid old src dst id out i =
  (let j = subst_operands old (Var out) i in
   if j.inst_id = lid then [mk_nop_from j]
   else if j.inst_id = sid then
     [mk_dloadbytes_inst (j with inst_id := id) src dst;
      j with <| inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out] |>]
   else [j])
Proof
  `(\op. if op = Var old then Var out else op) = subst_operand old (Var out)` by
    (simp[FUN_EQ_THM] >> Cases >> simp[subst_operand_def]) >>
  simp[mm_dload_multi_inst_def, subst_operands_def] >>
  rpt IF_CASES_TAC >> simp[mk_nop_from_def, mk_dloadbytes_inst_def, instruction_component_equality]
QED

Theorem mm_dload_multi_block_shape:
  bb_well_formed bb /\
  (!i. MEM i bb.bb_instructions /\ i.inst_id = lid ==> i.inst_opcode = DLOAD) /\
  (!i. MEM i bb.bb_instructions /\ i.inst_id = sid ==> i.inst_opcode = MSTORE) /\
  cc = bb with bb_instructions :=
      FLAT (MAP (mm_dload_multi_inst lid sid old src dst id out) bb.bb_instructions) ==>
  bb_well_formed cc /\ bb_succs cc = bb_succs bb
Proof
  strip_tac >>
  qabbrev_tac `g = subst_operands old (Var out)` >>
  qabbrev_tac `b = bb with bb_instructions := MAP g bb.bb_instructions` >>
  qabbrev_tac `emit = \j.
    if j.inst_id = lid then [mk_nop_from j]
    else if j.inst_id = sid then
      [mk_dloadbytes_inst (j with inst_id := id) src dst;
       j with <| inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out] |>]
    else [j]` >>
  `cc = b with bb_instructions := FLAT (MAP emit b.bb_instructions)` by
    (simp[Abbr `b`, Abbr `g`, Abbr `emit`, MAP_MAP_o, combinTheory.o_DEF,
          basic_block_component_equality] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[mm_dload_multi_split]) >>
  `bb_well_formed b` by
    (simp[Abbr `b`] >> irule bb_well_formed_map_opcode_preserving >>
     simp[Abbr `g`, subst_operands_def]) >>
  `!i. MEM i b.bb_instructions /\ i.inst_id = lid ==> i.inst_opcode = DLOAD` by
    (simp[Abbr `b`, MEM_MAP, PULL_EXISTS, Abbr `g`, subst_operands_def]) >>
  `!i. MEM i b.bb_instructions /\ i.inst_id = sid ==> i.inst_opcode = MSTORE` by
    (simp[Abbr `b`, MEM_MAP, PULL_EXISTS, Abbr `g`, subst_operands_def]) >>
  `!i. emit i <> []` by (simp[Abbr `emit`] >> rw[]) >>
  `!i. MEM i b.bb_instructions /\ (i.inst_opcode = PHI \/ is_terminator i.inst_opcode)
      ==> emit i = [i]` by
    (rpt strip_tac >> simp[Abbr `emit`] >>
     rpt IF_CASES_TAC >> gvs[] >> res_tac >> fs[is_terminator_def]) >>
  `b.bb_instructions <> [] /\
    is_terminator (LAST b.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `emit (LAST b.bb_instructions) = [LAST b.bb_instructions]` by
    metis_tac[MEM_LAST_NOT_NIL] >>
  conj_tac
  >- (qpat_x_assum `cc = b with bb_instructions := _` SUBST1_TAC >>
      irule flat_map_bb_well_formed >> simp[] >> rpt strip_tac >>
      simp[Abbr `emit`] >>
      rw[mk_nop_from_def, mk_dloadbytes_inst_def, is_terminator_def] >>
      first_x_assum drule_all >> simp[]) >>
  `LAST cc.bb_instructions = LAST b.bb_instructions` by
    (qpat_x_assum `cc = b with bb_instructions := _` SUBST1_TAC >> simp[] >>
     irule last_flat_map_singleton >> simp[]) >>
  `cc.bb_instructions <> []` by
    (qpat_x_assum `cc = b with bb_instructions := _` SUBST1_TAC >> simp[] >>
     Cases_on `b.bb_instructions` >> gvs[FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM]) >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `LAST b.bb_instructions = g (LAST bb.bb_instructions)` by simp[Abbr `b`, LAST_MAP] >>
  simp[bb_succs_nonempty, Abbr `g`, get_successors_def, subst_operands_def, mm_dload_rename_labels]
QED

Theorem mm_dload_multi_inst_wf[local]:
  inst_wf i ==> EVERY inst_wf (mm_dload_multi_inst lid sid old src dst id out i)
Proof
  strip_tac >> simp[mm_dload_multi_split] >> rpt IF_CASES_TAC >>
  simp[inst_wf_mk_nop_from, mk_dloadbytes_inst_def, mm_dload_rename_inst_wf] >>
  simp[inst_wf_def]
QED

Theorem mm_dload_multi_function_wf:
  fn_inst_wf fn /\ wf_function fn /\
  MEM li (fn_insts fn) /\ li.inst_opcode = DLOAD /\
  MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\
  fn' = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    FLAT (MAP (mm_dload_multi_inst li.inst_id store.inst_id old src dst id out)
              bb.bb_instructions)) fn.fn_blocks /\
  fn_inst_ids_distinct fn' ==>
  fn_inst_wf fn' /\ wf_function fn'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `rewrite = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out` >>
  qabbrev_tac `bt = \bb. bb with bb_instructions := FLAT (MAP rewrite bb.bb_instructions)` >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `!bb. MEM bb fn.fn_blocks ==> bb_well_formed (bt bb) /\ bb_succs (bt bb) = bb_succs bb` by
    (gen_tac >> strip_tac >> simp[Abbr `bt`, Abbr `rewrite`] >>
     irule mm_dload_multi_block_shape >>
     simp[] >> rpt conj_tac
     >- metis_tac[wf_function_def] >>
     metis_tac[MEM_fn_insts, fn_insts_id_unique]) >>
  `fn_labels fn' = fn_labels fn` by
    simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, Abbr `bt`] >>
  `fn_has_entry fn' = fn_has_entry fn` by
    (Cases_on `fn.fn_blocks` >> simp[fn_has_entry_def, Abbr `bt`]) >>
  simp[wf_function_def, fn_inst_wf_def, MEM_MAP] >> rpt conj_tac
  >- (rpt strip_tac >>
      gvs[Abbr `bt`, MEM_FLAT, MEM_MAP] >>
      rename1 `MEM inst (rewrite orig)` >>
      `inst_wf orig` by metis_tac[fn_inst_wf_def] >>
      fs[Abbr `rewrite`] >> metis_tac[mm_dload_multi_inst_wf, EVERY_MEM])
  >- fs[wf_function_def] >>
  fs[fn_succs_closed_def, wf_function_def, MEM_MAP] >> metis_tac[]
QED

Theorem mm_single_dload_keeps_other[local]:
  wf_function fn /\
  find_dload_mstore_pair (dfg_build_function fn) li = SOME dp /\
  MEM i (fn_insts fn) /\ i.inst_opcode = DLOAD /\ i.inst_id <> li.inst_id ==>
  transform_dload_inst [dp] i = i
Proof
  strip_tac >>
  drule find_dload_pair_dload_id >> strip_tac >>
  drule find_dload_pair_mstore_in_uses >> strip_tac >>
  `MEM use_inst (dfg_get_uses (dfg_build_function fn) out_var)` by simp[] >>
  drule dfg_build_function_uses_sound >> strip_tac >>
  irule transform_dload_inst_unchanged >> simp[] >>
  strip_tac >> `use_inst = i` by metis_tac[wf_function_def, fn_insts_id_unique] >>
  gvs[]
QED

Theorem mm_multi_dload_keeps_other[local]:
  MEM i (fn_insts fn) /\ i.inst_opcode = DLOAD /\ i.inst_id <> lid /\
  MEM i bb.bb_instructions /\
  MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\ fn_inst_ids_distinct fn ==>
  ?j. MEM j (FLAT (MAP (mm_dload_multi_inst lid store.inst_id old src dst id out)
                         bb.bb_instructions)) /\
      j.inst_id = i.inst_id /\ j.inst_opcode = DLOAD
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `i.inst_id <> store.inst_id` by
    (strip_tac >> `i = store` by metis_tac[fn_insts_id_unique] >> gvs[]) >>
  qexists_tac `i with inst_operands :=
    MAP (\op. if op = Var old then Var out else op) i.inst_operands` >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qexists_tac `i` >> simp[mm_dload_multi_inst_def]
QED

Theorem mm_supply_wf_context[local]:
  mm_supply_wf_inv s fn <=>
  fn_inst_wf fn /\ wf_function fn /\ mm_supply_context s (fn_insts fn)
Proof
  `MAP (\i. i.inst_id) (fn_insts fn) = fn_ir_inst_ids fn` by
    (simp[fn_ir_inst_ids_def, fn_insts_def, fn_insts_blocks_map_id] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[block_ir_inst_ids_def]) >>
  simp[mm_supply_wf_inv_def, mm_supply_context_def, ssa_form_def] >>
  metis_tac[wf_function_def, fn_inst_ids_distinct_all_distinct]
QED

Theorem mm_merge_dload_supply_wf:
  n < LENGTH fn.fn_blocks /\ mm_supply_wf_inv s fn /\
  MEM li (fn_insts fn) /\ li.inst_opcode = DLOAD /\
  mm_merge_dload
    (\_ st. let (id,u) = fresh_inst_id st in
            let (v,t) = fresh_ir_var u in (id,v,t))
    n (fn,s) li.inst_id = (fn',t) ==>
  LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\ mm_supply_wf_inv t fn' /\
  (!i. MEM i (EL n fn.fn_blocks).bb_instructions /\
    i.inst_opcode = DLOAD /\ i.inst_id <> li.inst_id ==>
    ?j. MEM j (EL n fn'.fn_blocks).bb_instructions /\ j.inst_id = i.inst_id /\
        j.inst_opcode = DLOAD)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[mm_supply_wf_context] >>
  `mm_dfg_matches (dfg_build_function fn) (fn_insts fn)` by
    (irule mm_dfg_build_matches >> fs[mm_supply_context_def, ssa_form_def]) >>
  `dfg_get_inst_by_id (dfg_build_function fn) li.inst_id = SOME li` by
    fs[mm_dfg_matches_def] >>
  drule_all mm_merge_dload_supply_context >>
  simp[] >> strip_tac >>
  `fn_inst_ids_distinct fn'` by
    fs[mm_supply_context_def, fn_inst_ids_distinct_def, fn_insts_def,
       fn_insts_blocks_map_id] >>
  `!i. MEM i (EL n fn.fn_blocks).bb_instructions /\
    i.inst_opcode = DLOAD /\ i.inst_id <> li.inst_id ==>
    ?j. MEM j (EL n fn.fn_blocks).bb_instructions /\ j.inst_id = i.inst_id /\
        j.inst_opcode = DLOAD` by
    (rpt strip_tac >> qexists_tac `i` >> simp[]) >>
  gvs[Once mm_merge_dload_def] >>
  Cases_on `find_dload_mstore_pair (dfg_build_function fn) li`
  >- (gvs[] >>
      Cases_on `li.inst_operands` >> gvs[] >>
      rename1 `li.inst_operands = src::ops` >> Cases_on `ops` >> gvs[] >>
      Cases_on `li.inst_outputs` >> gvs[] >>
      rename1 `li.inst_outputs = old::outs` >> Cases_on `outs` >> gvs[] >>
      Cases_on `dfg_get_uses (dfg_build_function fn) old` >> gvs[] >>
      rename1 `dfg_get_uses _ old = first::uses` >> Cases_on `uses` >> gvs[] >>
      Cases_on `FIND (\i. MEM old (operand_vars i.inst_operands))
        (EL n fn.fn_blocks).bb_instructions` >> gvs[] >>
      rename1 `FIND _ _ = SOME store` >>
      Cases_on `dload_store_destination old store` >> gvs[] >>
      qpat_x_assum `_ = (fn',t)` mp_tac >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
      strip_tac >> gvs[] >>
      `store.inst_opcode = MSTORE` by fs[dload_store_destination_def, AllCaseEqs()] >>
      `MEM store (fn_insts fn)` by
        (irule MEM_fn_insts >> qexists_tac `EL n fn.fn_blocks` >> simp[EL_MEM] >>
         metis_tac[FIND_MEM]) >>
      conj_tac
      >- metis_tac[mm_dload_multi_function_wf] >>
      simp[EL_MAP] >> rpt strip_tac >>
      irule mm_multi_dload_keeps_other >> simp[] >>
      qexists_tac `fn` >> fs[wf_function_def] >> metis_tac[MEM_fn_insts, EL_MEM]) >>
  rename1 `find_dload_mstore_pair _ _ = SOME dp` >>
  gvs[] >>
  `find_dload_pairs (dfg_build_function fn) [li] = [dp]` by
    simp[find_dload_pairs_def] >>
  conj_tac
  >- (drule fn_insts_mem_block >> strip_tac >>
      `mm_supply_wf_inv s fn` by fs[mm_supply_wf_context] >>
      drule_at (Pat `mm_supply_wf_inv _ _`) selected_dload_supply_inv >>
      disch_then (qspecl_then [`bb`,`[li]`] mp_tac) >>
      simp[mm_supply_wf_context]) >>
  simp[EL_MAP, transform_block_dload_def, MEM_MAP] >>
  rpt strip_tac >> rename1 `MEM i (EL n fn.fn_blocks).bb_instructions` >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `transform_dload_inst [dp] i = i` by metis_tac[mm_single_dload_keeps_other] >>
  qexists_tac `i` >> simp[] >> qexists_tac `i` >> simp[]
QED

Theorem mm_dload_fold_supply_wf[local]:
  !ids fn s fn' t.
    n < LENGTH fn.fn_blocks /\ mm_supply_wf_inv s fn /\
    (!id. MEM id ids ==>
      ?li. MEM li (EL n fn.fn_blocks).bb_instructions /\
           li.inst_id = id /\ li.inst_opcode = DLOAD) /\
    ALL_DISTINCT ids /\
    FOLDL (mm_merge_dload
      (\_ st. let (id,u) = fresh_inst_id st in
              let (v,t) = fresh_ir_var u in (id,v,t)) n) (fn,s) ids = (fn',t) ==>
    LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\ mm_supply_wf_inv t fn'
Proof
  Induct >> simp[] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!id. _ ==> ?li. _` (qspec_then `h`
    (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  qabbrev_tac `mid = mm_merge_dload
      (\_ st. let (id,u) = fresh_inst_id st in
              let (v,t) = fresh_ir_var u in (id,v,t)) n (fn,s) h` >>
  Cases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_) = mm_merge_dload _ _ _ _` (assume_tac o SYM) >>
  `LENGTH q.fn_blocks = LENGTH fn.fn_blocks /\ mm_supply_wf_inv r q /\
   (!i. MEM i (EL n fn.fn_blocks).bb_instructions /\ i.inst_opcode = DLOAD /\
        i.inst_id <> h ==>
     ?j. MEM j (EL n q.fn_blocks).bb_instructions /\ j.inst_id = i.inst_id /\
         j.inst_opcode = DLOAD)` by
    (qsuff_tac
      `LENGTH q.fn_blocks = LENGTH fn.fn_blocks /\ mm_supply_wf_inv r q /\
       (!i. MEM i (EL n fn.fn_blocks).bb_instructions /\ i.inst_opcode = DLOAD /\
            i.inst_id <> li.inst_id ==>
         ?j. MEM j (EL n q.fn_blocks).bb_instructions /\ j.inst_id = i.inst_id /\
             j.inst_opcode = DLOAD)`
     >- simp[] >>
     irule mm_merge_dload_supply_wf >> simp[] >>
     `MEM li (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
     simp[] >> qexists_tac `s` >> simp[]) >>
  qpat_x_assum `!fn s fn' t. _` (qspecl_then [`q`,`r`,`fn'`,`t`] mp_tac) >>
  simp[] >> impl_tac
  >- (qpat_assum `mm_merge_dload _ _ _ _ = _` (fn eq => simp[eq]) >>
      metis_tac[]) >>
  simp[]
QED

Definition supply_step_def:
  supply_step (fn,s) n =
    if n < LENGTH fn.fn_blocks then
      let bb = EL n fn.fn_blocks in
      let ids = MAP (\i. i.inst_id)
                  (FILTER (\i. i.inst_opcode = DLOAD) bb.bb_instructions) in
      let (updated,s1) =
        FOLDL (mm_merge_dload
                 (\_ st. let (id,st') = fresh_inst_id st in
                         let (var,st'') = fresh_ir_var st' in (id,var,st''))
                 n) (fn,s) ids in
      case transform_block_supply (dfg_build_function updated) s1
             (EL n updated.fn_blocks) of
        (cc,t) => (updated with fn_blocks := LUPDATE cc n updated.fn_blocks,t)
    else (fn,s)
End

Theorem supply_step_inv:
  mm_supply_wf_inv s fn /\ supply_step (fn,s) n = (fn',t) ==>
  mm_supply_wf_inv t fn'
Proof
  simp[supply_step_def] >> IF_CASES_TAC >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  qpat_x_assum `_ = (fn',t)` mp_tac >> pairarg_tac >> simp[] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1
    (EL n updated.fn_blocks)` >> simp[] >> strip_tac >> gvs[] >>
  `LENGTH updated.fn_blocks = LENGTH fn.fn_blocks /\ mm_supply_wf_inv s1 updated` by
    (irule (Q.INST [`n` |-> `n`] mm_dload_fold_supply_wf) >>
     qexistsl_tac [`MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = DLOAD)
                        (EL n fn.fn_blocks).bb_instructions)`, `n`, `s`] >>
     simp[] >>
     `MEM (EL n fn.fn_blocks) fn.fn_blocks` by simp[EL_MEM] >>
     conj_tac
     >- (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
     fs[mm_supply_wf_inv_def, wf_function_def] >>
     metis_tac[fn_inst_ids_distinct_block, sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  irule indexed_supply_inv >> simp[] >> qexists_tac `s1` >> simp[]
QED

Theorem transform_function_supply_fold:
  transform_function_supply s fn =
    FOLDL supply_step (fn,s) (COUNT_LIST (LENGTH fn.fn_blocks))
Proof
  simp[transform_function_supply_def, transform_function_with_def] >>
  rpt AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, supply_step_def]
QED

Theorem supply_fold_inv:
  !ns fn s fn' t.
    mm_supply_wf_inv s fn /\ FOLDL supply_step (fn,s) ns = (fn',t) ==>
    mm_supply_wf_inv t fn'
Proof
  Induct >- (rpt gen_tac >> simp[] >> metis_tac[]) >>
  simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `supply_step (fn,s) h` >>
  drule_all supply_step_inv >> strip_tac >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[]
QED

Theorem mm_preserves_wf_function:
  ∀s fn fn' s'.
    fn_inst_wf fn ∧ wf_function fn ∧ ssa_form fn ∧
    ir_supply_covers_fn s fn ∧
    transform_function_supply s fn = (fn', s') ⇒
    wf_function fn'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all mm_supply_wf_inv_init >> strip_tac >>
  fs[transform_function_supply_fold] >>
  drule_all supply_fold_inv >> simp[mm_supply_wf_inv_def]
QED
