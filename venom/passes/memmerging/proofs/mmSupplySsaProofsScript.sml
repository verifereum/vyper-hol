(*
 * Memmerging — ssa_form preservation for the supply-threaded transform
 * (transform_function_supply).
 *)

Theory mmSupplySsaProofs
Ancestors
  arithmetic sorting rich_list passSharedList mmDfgProofs mmLocalPrefix
  mmTransform mmTransformSupply mmScan irSupply venomFnScheduleRunner venomWf venomInst
  venomFnInstsProofs
Libs
  listTheory

(* The inserted instructions (the load in front of a downsized 32-byte copy,
   the calldatasize in front of a memzero calldatacopy) take a fresh output
   var from the supply; every other instruction keeps its outputs or gets
   none. ir_supply_covers_fn puts the input's vars in irs_used_vars, and
   fresh_ir_var returns a name outside irs_used_vars and adds it there, so
   the fresh vars collide with nothing in the input or with each other. *)

Theorem mm_context_delete[local]:
  ALL_DISTINCT (L ++ X ++ R) ==> ALL_DISTINCT (L ++ R)
Proof
  simp[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[]
QED

Theorem mm_context_fresh[local]:
  ALL_DISTINCT (L ++ X ++ R) /\
  list_subset (L ++ X ++ R) U /\ ~MEM v U ==>
  ALL_DISTINCT (L ++ [v] ++ R)
Proof
  simp[ALL_DISTINCT_APPEND, list_subset_def, EVERY_MEM, MEM_APPEND] >>
  metis_tac[]
QED

Theorem mm_context_coverage[local]:
  list_subset (L ++ X ++ R) U ==>
  list_subset (L ++ R) U /\
  list_subset (L ++ [v] ++ R) (v::U)
Proof
  simp[list_subset_def, EVERY_MEM, MEM_APPEND] >> metis_tac[]
QED

Theorem mm_outputs_covered_blocks:
  !bbs U.
  list_subset (FLAT (MAP block_ir_vars bbs)) U ==>
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs))) U
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND,
    list_subset_def, EVERY_APPEND, block_ir_vars_def] >>
  rpt strip_tac
  >- (rw[EVERY_MEM, MEM_FLAT, MEM_MAP] >>
      gvs[] >>
      qpat_x_assum `EVERY _ (FLAT (MAP inst_ir_vars _))` mp_tac >>
      simp[EVERY_MEM, MEM_FLAT, MEM_MAP, inst_ir_vars_def] >>
      disch_then (qspec_then `x` mp_tac) >>
      impl_tac >- (qexists_tac `i.inst_outputs ++ inst_uses i` >>
        simp[] >> metis_tac[MEM_APPEND]) >> simp[])
  >> gvs[GSYM list_subset_def] >> first_x_assum irule >> simp[]
QED

Theorem mm_outputs_covered_fn:
  ir_supply_covers_fn s fn ==>
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))
    s.irs_used_vars
Proof
  simp[ir_supply_covers_fn_def, fn_ir_vars_def, fn_insts_def] >>
  metis_tac[mm_outputs_covered_blocks]
QED

Theorem mm_groups_supply_context[local]:
  apply_groups_inst_supply mode ns rm s inst = (out,t) /\
  ALL_DISTINCT (L ++ inst.inst_outputs ++ R) /\
  list_subset (L ++ inst.inst_outputs ++ R) s.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) out) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) out) ++ R) t.irs_used_vars
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def,
      mk_load_inst_def, mk_mstore_from_load_def, fresh_inst_id_def]
  >- metis_tac[mm_context_delete]
  >- metis_tac[mm_context_coverage]
  >- metis_tac[mm_context_delete]
  >- metis_tac[mm_context_coverage]
  >- metis_tac[mm_context_delete]
  >- metis_tac[mm_context_coverage]
  >> drule fresh_ir_var_contract >> strip_tac >> gvs[] >>
  metis_tac[mm_context_fresh, mm_context_coverage]
QED

Theorem mm_memzero_supply_context[local]:
  apply_memzero_inst_supply ns rm s inst = (out,t) /\
  ALL_DISTINCT (L ++ inst.inst_outputs ++ R) /\
  list_subset (L ++ inst.inst_outputs ++ R) s.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) out) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) out) ++ R) t.irs_used_vars
Proof
  rw[apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def,
      mk_memzero_calldatacopy_def, fresh_inst_id_def]
  >- metis_tac[mm_context_delete]
  >- metis_tac[mm_context_coverage]
  >- metis_tac[mm_context_delete]
  >- metis_tac[mm_context_coverage]
  >> drule fresh_ir_var_contract >> strip_tac >> gvs[] >>
  metis_tac[mm_context_fresh, mm_context_coverage]
QED

Theorem mm_flat_map_supply_context[local]:
  (!s inst out t L R.
    f s inst = (out,t) /\
    ALL_DISTINCT (L ++ inst.inst_outputs ++ R) /\
    list_subset (L ++ inst.inst_outputs ++ R) s.irs_used_vars ==>
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) out) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) out) ++ R) t.irs_used_vars) ==>
  !xs s ys t L R.
    mm_flat_map_supply f s xs = (ys,t) /\
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) xs) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) xs) ++ R) s.irs_used_vars ==>
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) ys) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) ys) ++ R) t.irs_used_vars
Proof
  strip_tac >> Induct
  >- simp[mm_flat_map_supply_def] >>
  simp[mm_flat_map_supply_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!s inst out t L R. _` drule >>
  disch_then (qspecl_then [`L`, `FLAT (MAP (\i. i.inst_outputs) xs) ++ R`] mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!s ys t L R. _` drule >>
  disch_then (qspecl_then [`L ++ FLAT (MAP (\i. i.inst_outputs) out)`, `R`] mp_tac) >>
  simp[APPEND_ASSOC]
QED

Theorem mm_map_delete_context[local]:
  (!i. (g i).inst_outputs = i.inst_outputs \/ (g i).inst_outputs = []) ==>
  !xs L R U.
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) xs) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) xs) ++ R) U ==>
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) (MAP g xs)) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) (MAP g xs)) ++ R) U
Proof
  strip_tac >> Induct >- simp[] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  first_x_assum (qspec_then `h` strip_assume_tac) >> simp[]
  >- (first_x_assum (qspecl_then [`L ++ h.inst_outputs`, `R`, `U`] mp_tac) >>
      simp[APPEND_ASSOC]) >>
  first_x_assum (qspecl_then [`L`, `R`, `U`] mp_tac) >>
  impl_tac
  >- (conj_tac
      >- (gvs[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[])
      >> gvs[list_subset_def, EVERY_MEM, MEM_APPEND] >> metis_tac[])
  >> simp[]
QED

Theorem mm_dload_context[local]:
  !L bb R U dfg.
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) U ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs)
    (transform_block_dload dfg bb).bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs)
    (transform_block_dload dfg bb).bb_instructions) ++ R) U
Proof
  rpt gen_tac >> simp[transform_block_dload_def] >> strip_tac >>
  irule mm_map_delete_context >>
  conj_tac
  >- (gen_tac >> simp[transform_dload_inst_def] >>
      rpt CASE_TAC >> simp[mk_nop_from_def, mk_dloadbytes_inst_def]) >>
  simp[]
QED

Theorem mm_dload_blocks_context[local]:
  !bbs L R U.
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) ++ R) U ==>
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs)
      (fn_insts_blocks (MAP (transform_block_dload pairs) bbs))) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs)
      (fn_insts_blocks (MAP (transform_block_dload pairs) bbs))) ++ R) U
Proof
  Induct >- simp[fn_insts_blocks_def] >>
  simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`L`, `h`,
    `FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) ++ R`, `U`, `pairs`]
    mp_tac mm_dload_context >>
  simp[APPEND_ASSOC] >> strip_tac >>
  first_x_assum (qspecl_then
    [`L ++ FLAT (MAP (\i. i.inst_outputs)
       (transform_block_dload pairs h).bb_instructions)`, `R`, `U`] mp_tac) >>
  simp[APPEND_ASSOC]
QED

Theorem mm_flat_map_supply_pure[local]:
  (!s i. MEM i xs ==> f s i = (emit i,s)) ==>
  mm_flat_map_supply f s xs = (FLAT (MAP emit xs),s)
Proof
  Induct_on `xs` >> simp[mm_flat_map_supply_def] >> metis_tac[]
QED

Theorem mm_flat_map_supply_one[local]:
  !key rep f emit out t xs s.
    ALL_DISTINCT (MAP key xs) /\ MEM rep xs /\
    (!s i. key i <> key rep ==> f s i = (emit i,s)) /\
    f s rep = (out,t) ==>
    mm_flat_map_supply f s xs =
      (FLAT (MAP (\i. if key i = key rep then out else emit i) xs),t)
Proof
  ntac 6 gen_tac >>
  Induct >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h = rep`
  >- (pop_assum SUBST_ALL_TAC >>
      qpat_x_assum `!s. ALL_DISTINCT (MAP key xs) /\ _ ==> _` kall_tac >>
      `!i. MEM i xs ==> key i <> key rep` by
        (fs[ALL_DISTINCT, MEM_MAP] >> metis_tac[]) >>
      `mm_flat_map_supply f t xs =
        (FLAT (MAP (\i. if key i = key rep then out else emit i) xs),t)` by
        (irule mm_flat_map_supply_pure >> rpt strip_tac >>
         `key i <> key rep` by metis_tac[] >> simp[]) >>
      asm_rewrite_tac[mm_flat_map_supply_def, MAP, FLAT] >> simp[]) >>
  `MEM rep xs` by fs[MEM] >>
  `key h <> key rep` by (fs[ALL_DISTINCT, MEM_MAP] >> metis_tac[]) >>
  `f s h = (emit h,s)` by metis_tac[] >>
  qpat_x_assum `!s. ALL_DISTINCT (MAP key xs) /\ _ ==> _` (qspec_then `s` mp_tac) >>
  impl_tac >- fs[ALL_DISTINCT] >>
  strip_tac >> asm_rewrite_tac[mm_flat_map_supply_def, MAP, FLAT] >> simp[]
QED

Theorem mm_copy_group_supply_flat_map_rep:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,dfg',t') ==>
  mm_flat_map_supply (apply_groups_inst_supply mode
    (FILTER ($<> rep.inst_id) (nop_ids_of_group
      (mm_replace_dfg_insts dfg [rep] out) mode xs cg))
    [(rep.inst_id,cg)]) s xs = (ys,t')
Proof
  strip_tac >>
  qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def] >> strip_tac >>
  qabbrev_tac `nops = nop_ids_of_group
    (mm_replace_dfg_insts dfg [rep] out) mode xs cg` >>
  qabbrev_tac `emit_group = apply_groups_inst_supply mode
    (FILTER ($<> rep.inst_id) nops) [(rep.inst_id,cg)]` >>
  mp_tac (Q.ISPECL [`\i:instruction. i.inst_id`, `rep:instruction`,
    `emit_group:ir_supply -> instruction -> instruction list # ir_supply`,
    `\i:instruction. if MEM i.inst_id nops then [mk_nop_from i] else [i]`,
    `out:instruction list`, `t:ir_supply`, `xs:instruction list`, `s:ir_supply`]
    mm_flat_map_supply_one) >>
  impl_tac
  >- (simp[] >> conj_tac >- metis_tac[FIND_MEM, MEM_REVERSE] >>
      conj_tac
      >- (rpt strip_tac >> simp[Abbr `emit_group`, apply_groups_inst_supply_def,
            MEM_FILTER] >> metis_tac[]) >>
      `emit_group s rep = apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep` by
        (qpat_assum `Abbrev (emit_group = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         simp[NoAsms, apply_groups_inst_supply_def, MEM_FILTER]) >>
      simp[]) >>
  simp[]
QED

Theorem mm_copy_group_supply_flat_map:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,dfg',t) ==>
  ?nops reps. mm_flat_map_supply (apply_groups_inst_supply mode nops reps)
    s xs = (ys,t)
Proof
  strip_tac >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)`
  >- (gvs[mm_apply_copy_group_def] >> qexistsl [`[]`, `[]`] >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      Induct_on `xs` >> simp[mm_flat_map_supply_def, apply_groups_inst_supply_def]) >>
  rename1 `FIND _ _ = SOME rep` >>
  Cases_on `apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep` >>
  metis_tac[mm_copy_group_supply_flat_map_rep]
QED

Theorem apply_groups_inst_supply_ids:
  !mode nops reps s i out t.
    apply_groups_inst_supply mode nops reps s i = (out,t) /\
    i.inst_id < s.irs_next_inst ==>
    ALL_DISTINCT (MAP (\j. j.inst_id) out) /\
    s.irs_next_inst <= t.irs_next_inst /\
    EVERY (\j. j.inst_id < t.irs_next_inst) out /\
    (!j. MEM j out ==> j.inst_id = i.inst_id \/
      (s.irs_next_inst <= j.inst_id /\ j.inst_id < t.irs_next_inst))
Proof
  rpt gen_tac >>
  simp[apply_groups_inst_supply_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem apply_memzero_inst_supply_ids:
  !nops reps s i out t.
    apply_memzero_inst_supply nops reps s i = (out,t) /\
    i.inst_id < s.irs_next_inst ==>
    ALL_DISTINCT (MAP (\j. j.inst_id) out) /\
    s.irs_next_inst <= t.irs_next_inst /\
    EVERY (\j. j.inst_id < t.irs_next_inst) out /\
    (!j. MEM j out ==> j.inst_id = i.inst_id \/
      (s.irs_next_inst <= j.inst_id /\ j.inst_id < t.irs_next_inst))
Proof
  rpt gen_tac >> simp[apply_memzero_inst_supply_def] >>
  Cases_on `MEM i.inst_id nops` >> simp[] >>
  Cases_on `ALOOKUP reps i.inst_id` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  gvs[fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs(),
      mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem mm_flat_map_supply_ids:
  !f (key:'a -> num) (next:'b -> num) xs s ys t.
    (!u i out v. f u i = (out,v) /\ key i < next u ==>
       ALL_DISTINCT (MAP key out) /\ next u <= next v /\
       EVERY (\j. key j < next v) out /\
       (!j. MEM j out ==> key j = key i \/
         (next u <= key j /\ key j < next v))) /\
    ALL_DISTINCT (MAP key xs) /\ EVERY (\i. key i < next s) xs /\
    mm_flat_map_supply f s xs = (ys,t) ==>
    ALL_DISTINCT (MAP key ys) /\ next s <= next t /\
    EVERY (\j. key j < next t) ys /\
    (!j. MEM j ys ==> MEM (key j) (MAP key xs) \/
      (next s <= key j /\ key j < next t))
Proof
  gen_tac >> gen_tac >> gen_tac >> Induct
  >- (simp_tac std_ss [mm_flat_map_supply_def, MAP, EVERY_DEF, ALL_DISTINCT,
                      MEM, pairTheory.PAIR_EQ, LE_REFL] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `mm_flat_map_supply _ _ _ = _` mp_tac >>
  simp[Once mm_flat_map_supply_def, AllCaseEqs()] >> strip_tac >>
  fs[ALL_DISTINCT, EVERY_DEF] >>
  qpat_assum `!u i out v. _`
    (qspecl_then [`s`, `h`, `out`, `s1`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `EVERY (\i. key i < next s1) xs` by
    (fs[EVERY_MEM] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  qpat_x_assum `!s ys t. _`
    (qspecl_then [`s1`, `outs`, `t`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  qpat_x_assum `!u i out v. _` kall_tac >>
  qpat_x_assum `f s h = _` kall_tac >>
  qpat_x_assum `mm_flat_map_supply _ _ _ = _` kall_tac >>
  `!k. MEM k (MAP key xs) ==> k < next s` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!a b. MEM a out /\ MEM b outs ==> key a <> key b` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!j. MEM j out ==> _` (qspec_then `a` mp_tac) >>
     qpat_x_assum `!j. MEM j outs ==> _` (qspec_then `b` mp_tac) >>
     simp[] >> rpt strip_tac >> gvs[] >>
     metis_tac[LESS_LESS_EQ_TRANS, NOT_LESS_EQUAL]) >>
  gvs[] >> conj_tac
  >- (simp[ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
  conj_tac
  >- (fs[EVERY_MEM] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  simp[] >> metis_tac[LESS_EQ_TRANS, LESS_LESS_EQ_TRANS]
QED

Theorem transform_block_memzero_supply_ids:
  !dfg s bb cc t.
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
    transform_block_memzero_supply dfg s bb = (cc,t) ==>
    ALL_DISTINCT (MAP (\i. i.inst_id) cc.bb_instructions) /\
    s.irs_next_inst <= t.irs_next_inst /\
    EVERY (\i. i.inst_id < t.irs_next_inst) cc.bb_instructions /\
    (!i. MEM i cc.bb_instructions ==>
      MEM i.inst_id (MAP (\j. j.inst_id) bb.bb_instructions) \/
      (s.irs_next_inst <= i.inst_id /\ i.inst_id < t.irs_next_inst))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_ids >>
  disch_then (qspecl_then [`\i. i.inst_id`, `\u. u.irs_next_inst`] mp_tac) >>
  simp[] >>
  (impl_tac >- metis_tac[apply_memzero_inst_supply_ids]) >> simp[]
QED

Theorem inst_id_interval_compose:
  !xs ys zs lo mid hi.
    lo <= mid /\ mid <= hi /\
    (!i. MEM i ys ==> MEM i.inst_id (MAP (\j. j.inst_id) xs) \/
      (lo <= i.inst_id /\ i.inst_id < mid)) /\
    (!i. MEM i zs ==> MEM i.inst_id (MAP (\j. j.inst_id) ys) \/
      (mid <= i.inst_id /\ i.inst_id < hi)) ==>
    !i. MEM i zs ==> MEM i.inst_id (MAP (\j. j.inst_id) xs) \/
      (lo <= i.inst_id /\ i.inst_id < hi)
Proof
  rpt strip_tac >>
  qpat_x_assum `!i. MEM i zs ==> _` (qspec_then `i` mp_tac) >>
  simp[MEM_MAP] >> strip_tac
  >- (rename1 `MEM source ys` >>
      qpat_x_assum `!i. MEM i ys ==> _` (qspec_then `source` mp_tac) >>
      simp[MEM_MAP] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  metis_tac[LESS_EQ_TRANS]
QED

Theorem mm_copy_group_supply_ids:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) xs /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,dfg',t) ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) ys) /\
  s.irs_next_inst <= t.irs_next_inst /\
  EVERY (\i. i.inst_id < t.irs_next_inst) ys /\
  (!i. MEM i ys ==> MEM i.inst_id (MAP (\j. j.inst_id) xs) \/
    (s.irs_next_inst <= i.inst_id /\ i.inst_id < t.irs_next_inst))
Proof
  strip_tac >> drule_all mm_copy_group_supply_flat_map >> strip_tac >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_ids >>
  disch_then (qspecl_then [`\i. i.inst_id`, `\u. u.irs_next_inst`] mp_tac) >>
  simp[] >> (impl_tac >- metis_tac[apply_groups_inst_supply_ids]) >> simp[]
QED

Theorem mm_copy_groups_supply_context[local]:
  !groups xs dfg s ys dfg' t.
    ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) xs /\
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) xs) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) xs) ++ R) s.irs_used_vars /\
    FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (xs,dfg,s) groups = (ys,dfg',t) ==>
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) ys) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) ys) ++ R) t.irs_used_vars
Proof
  Induct >- simp[] >>
  map_every qx_gen_tac [`cg`, `xs`, `dfg`, `s`, `ys`, `dfg'`, `t`] >>
  simp[] >> strip_tac >>
  qabbrev_tac `mid_state = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) cg` >>
  PairCases_on `mid_state` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_) = mm_apply_copy_group _ _ _ _` (assume_tac o SYM) >>
  rename1 `mm_apply_copy_group _ _ _ _ = (mid,g,u)` >>
  drule_all mm_copy_group_supply_ids >> strip_tac >>
  drule_all mm_copy_group_supply_flat_map >> strip_tac >>
  `ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) mid) ++ R) /\
   list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) mid) ++ R) u.irs_used_vars` by
    (irule mm_flat_map_supply_context >>
     qexistsl [`apply_groups_inst_supply mode nops reps`, `s`, `xs`] >>
     simp[] >> rpt strip_tac >> drule_all mm_groups_supply_context >> simp[]) >>
  first_x_assum irule >> metis_tac[]
QED

Theorem mm_mode_supply_context:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
  transform_block_mode_supply dfg mode s bb = (bb',t) /\
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) s.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions) ++ R) t.irs_used_vars
Proof
  simp[transform_block_mode_supply_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group
      (\m reps. apply_groups_inst_supply m [] reps) mode)
    (bb.bb_instructions,dfg,s) (scan_block dfg mode bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,rest)` >>
  Cases_on `rest` >> simp[] >> strip_tac >> gvs[] >>
  irule mm_copy_groups_supply_context >> metis_tac[]
QED

Theorem mm_memzero_supply_context_block:
  transform_block_memzero_supply dfg s bb = (bb',t) /\
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) s.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions) ++ R) t.irs_used_vars
Proof
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  irule mm_flat_map_supply_context >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[mm_memzero_supply_context]
QED

Definition mm_supply_dfg_inv_def:
  mm_supply_dfg_inv rest (xs,dfg,s) <=>
    mm_dfg_matches dfg (xs ++ rest) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (xs ++ rest)) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (xs ++ rest) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (xs ++ rest))) /\
    list_subset (FLAT (MAP (\i. i.inst_outputs) (xs ++ rest))) s.irs_used_vars
End

Theorem mm_supply_ids_with_rest[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) (xs ++ rest)) /\
  EVERY (\i. i.inst_id < lo) rest /\
  ALL_DISTINCT (MAP (\i. i.inst_id) ys) /\
  lo <= hi /\ EVERY (\i. i.inst_id < hi) ys /\
  (!i. MEM i ys ==> MEM i.inst_id (MAP (\j. j.inst_id) xs) \/ lo <= i.inst_id) ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (ys ++ rest)) /\
  EVERY (\i. i.inst_id < hi) (ys ++ rest)
Proof
  simp[MAP_APPEND, EVERY_APPEND, EVERY_MEM, ALL_DISTINCT_APPEND, MEM_MAP] >>
  metis_tac[LESS_LESS_EQ_TRANS, NOT_LESS_EQUAL]
QED

Theorem mm_mode_emit_retains_id[local]:
  apply_groups_inst_supply m ns rm s i = (out,t) ==>
  MEM i.inst_id (MAP (\j. j.inst_id) out)
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def]
QED

Theorem mm_zero_emit_retains_id[local]:
  apply_memzero_inst_supply ns rm s i = (out,t) ==>
  MEM i.inst_id (MAP (\j. j.inst_id) out)
Proof
  rw[apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def]
QED

Theorem mm_flat_map_supply_retains_ids[local]:
  (!s i out t. f s i = (out,t) ==> MEM i.inst_id (MAP (\j. j.inst_id) out)) ==>
  !xs s ys t i. mm_flat_map_supply f s xs = (ys,t) /\ MEM i xs ==>
    MEM i.inst_id (MAP (\j. j.inst_id) ys)
Proof
  strip_tac >> Induct >> simp[mm_flat_map_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[MAP_APPEND, MEM_APPEND] >> metis_tac[]
QED

Theorem mm_supply_memzero_dfg[local]:
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\
  transform_block_memzero_supply dfg s bb = (cc,t) ==>
  mm_supply_dfg_inv rest (cc.bb_instructions,
    mm_replace_dfg_insts dfg bb.bb_instructions cc.bb_instructions,t)
Proof
  simp[mm_supply_dfg_inv_def] >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (cc.bb_instructions ++ rest)) /\
   EVERY (\i. i.inst_id < t.irs_next_inst) (cc.bb_instructions ++ rest)` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
      EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions` by
       fs[MAP_APPEND, ALL_DISTINCT_APPEND, EVERY_APPEND] >>
     drule_all transform_block_memzero_supply_ids >> strip_tac >>
     irule mm_supply_ids_with_rest >> simp[] >>
     qexistsl_tac [`s.irs_next_inst`, `bb.bb_instructions`] >>
     fs[EVERY_APPEND] >> metis_tac[]) >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (cc.bb_instructions ++ rest))) /\
   list_subset (FLAT (MAP (\i. i.inst_outputs) (cc.bb_instructions ++ rest))) t.irs_used_vars` by
    (mp_tac (Q.INST [`bb'` |-> `cc`, `L` |-> `[]`,
        `R` |-> `FLAT (MAP (\i. i.inst_outputs) rest)`]
       mm_memzero_supply_context_block) >> fs[MAP_APPEND, FLAT_APPEND]) >>
  fs[MAP_APPEND, FLAT_APPEND, EVERY_APPEND] >>
  irule mm_dfg_replace_matches >> simp[MAP_APPEND, FLAT_APPEND] >>
  qpat_x_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  metis_tac[mm_flat_map_supply_retains_ids, mm_zero_emit_retains_id]
QED

Theorem mm_supply_dfg_inv_perm:
  PERM (xs ++ rest) (ys ++ rest') ==>
  (mm_supply_dfg_inv rest (xs,dfg,s) <=>
   mm_supply_dfg_inv rest' (ys,dfg,s))
Proof
  strip_tac >>
  `PERM (MAP (\i. i.inst_id) (xs ++ rest)) (MAP (\i. i.inst_id) (ys ++ rest'))` by
    metis_tac[PERM_MAP] >>
  `PERM (FLAT (MAP (\i. i.inst_outputs) (xs ++ rest)))
        (FLAT (MAP (\i. i.inst_outputs) (ys ++ rest')))` by
    metis_tac[PERM_MAP, PERM_FLAT] >>
  qpat_assum `PERM (MAP _ _) (MAP _ _)`
    (assume_tac o MATCH_MP ALL_DISTINCT_PERM) >>
  qpat_assum `PERM (FLAT _) (FLAT _)`
    (assume_tac o MATCH_MP ALL_DISTINCT_PERM) >>
  qpat_assum `PERM (FLAT _) (FLAT _)`
    (assume_tac o Q.INST [`P` |-> `\v. MEM v s.irs_used_vars`] o MATCH_MP PERM_EVERY) >>
  qpat_assum `PERM (xs ++ rest) (ys ++ rest')`
    (assume_tac o Q.INST [`P` |-> `\i. i.inst_id < s.irs_next_inst`] o MATCH_MP PERM_EVERY) >>
  qpat_assum `PERM (xs ++ rest) (ys ++ rest')`
    (assume_tac o Q.INST [`dfg` |-> `dfg`] o MATCH_MP mm_dfg_matches_perm) >>
  asm_simp_tac std_ss [mm_supply_dfg_inv_def, list_subset_def]
QED

Theorem mm_supply_rep_dfg:
  mm_supply_dfg_inv rest ([rep],dfg,s) /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) ==>
  mm_supply_dfg_inv rest (out,mm_replace_dfg_insts dfg [rep] out,t)
Proof
  simp[mm_supply_dfg_inv_def] >> strip_tac >>
  drule_all apply_groups_inst_supply_ids >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (out ++ rest)) /\
   EVERY (\i. i.inst_id < t.irs_next_inst) (out ++ rest)` by
    (irule mm_supply_ids_with_rest >> simp[] >>
     qexistsl_tac [`s.irs_next_inst`, `[rep]`] >> simp[] >> metis_tac[]) >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (out ++ rest))) /\
   list_subset (FLAT (MAP (\i. i.inst_outputs) (out ++ rest))) t.irs_used_vars` by
    (mp_tac (Q.INST [`inst` |-> `rep`, `ns` |-> `[]`, `rm` |-> `[(rep.inst_id,cg)]`,
        `L` |-> `[]`, `R` |-> `FLAT (MAP (\i. i.inst_outputs) rest)`]
       mm_groups_supply_context) >> fs[MAP_APPEND, FLAT_APPEND]) >>
  fs[MAP_APPEND, FLAT_APPEND, EVERY_APPEND] >>
  irule mm_dfg_replace_matches >> simp[MAP_APPEND, FLAT_APPEND] >>
  metis_tac[mm_mode_emit_retains_id]
QED

Theorem mm_supply_nop_dfg[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) ==>
  mm_supply_dfg_inv rest
    (MAP (\i. if P i then mk_nop_from i else i) xs,
     mm_replace_dfg_insts dfg (FILTER P xs) (MAP mk_nop_from (FILTER P xs)),s)
Proof
  simp[mm_supply_dfg_inv_def] >> strip_tac >>
  `MAP (\j. j.inst_id) (MAP (\i. if P i then mk_nop_from i else i) xs) =
   MAP (\j. j.inst_id) xs` by
    (simp[MAP_MAP_o] >> irule MAP_CONG >> rw[mk_nop_from_def]) >>
  `EVERY (\j. j.inst_id < s.irs_next_inst)
    (MAP (\i. if P i then mk_nop_from i else i) xs) <=>
    EVERY (\j. j.inst_id < s.irs_next_inst) xs` by
    simp[EVERY_MAP, combinTheory.o_DEF, mk_nop_from_def, COND_RATOR, COND_RAND] >>
  conj_tac >- (irule mm_dfg_nop_insts >> simp[]) >>
  simp[MAP_APPEND, EVERY_APPEND] >>
  mp_tac (Q.INST [`g` |-> `\i:instruction. if P i then mk_nop_from i else i`]
    mm_map_delete_context) >>
  simp[COND_RATOR, COND_RAND, mk_nop_from_def] >>
  disch_then (qspecl_then [`xs`, `[]`, `FLAT (MAP (\i. i.inst_outputs) rest)`,
                          `s.irs_used_vars`] mp_tac) >>
  fs[MAP_APPEND, FLAT_APPEND]
QED

Theorem mm_find_filter_head[local]:
  !xs. FIND P xs = SOME x ==> ?tail. FILTER P xs = x::tail
Proof
  Induct >> rw[FIND_thm] >> metis_tac[]
QED

Theorem mm_nop_ids_before_rep:
  ALL_DISTINCT (MAP (\j. j.inst_id) xs) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep ==>
  ~MEM rep.inst_id (nop_ids_of_group dfg mode xs cg) /\
  (!id. MEM id (nop_ids_of_group dfg mode xs cg) ==> MEM id (MAP (\j. j.inst_id) xs))
Proof
  strip_tac >> drule mm_find_filter_head >> strip_tac >>
  `REVERSE (sort_ids_by_block xs cg.cg_inst_ids) = rep.inst_id :: MAP (\j. j.inst_id) tail` by
    simp[sort_ids_by_block_def, GSYM MAP_REVERSE, GSYM FILTER_REVERSE, FILTER_MAP, combinTheory.o_DEF] >>
  `ALL_DISTINCT (REVERSE (sort_ids_by_block xs cg.cg_inst_ids))` by
    (simp_tac std_ss [sort_ids_by_block_def, ALL_DISTINCT_REVERSE, LET_THM] >>
     irule FILTER_ALL_DISTINCT >> simp[]) >>
  `~MEM rep.inst_id (MAP (\j. j.inst_id) tail)` by
    (qpat_assum `REVERSE _ = _` (mp_tac o AP_TERM ``ALL_DISTINCT : num list -> bool``) >>
     simp[]) >>
  simp[nop_ids_of_group_def, MEM_FILTER] >>
  rpt strip_tac >>
  `MEM id (REVERSE (sort_ids_by_block xs cg.cg_inst_ids))` by
    asm_simp_tac std_ss [MEM] >>
  pop_assum mp_tac >> simp[sort_ids_by_block_def, MEM_REVERSE, MEM_FILTER]
QED

Theorem mm_copy_group_map_region[local]:
  !xs. EVERY (\i. i.inst_id <> id) xs ==>
    FLAT (MAP (\i. if i.inst_id = id then out
                   else if P i then [mk_nop_from i] else [i]) xs) =
    MAP (\i. if P i then mk_nop_from i else i) xs
Proof
  Induct >> simp[] >> rw[]
QED

Theorem mm_copy_group_supply_dfg:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  mm_supply_dfg_inv rest (ys,g,t)
Proof
  strip_tac >> qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `FIND _ _ = SOME rep` >> pairarg_tac >> simp[] >> strip_tac >>
  rename1 `apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t')` >>
  qabbrev_tac `g' = mm_replace_dfg_insts dfg [rep] out` >>
  qabbrev_tac `nops = nop_ids_of_group g' mode xs cg` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
   EVERY (\i. i.inst_id < s.irs_next_inst) xs` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND, EVERY_APPEND] >>
  `~MEM rep.inst_id nops /\
    (!id. MEM id nops ==> MEM id (MAP (\i. i.inst_id) xs))` by
    (simp[Abbr `nops`] >> irule mm_nop_ids_before_rep >> simp[]) >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  `rep.inst_id < s.irs_next_inst` by fs[EVERY_MEM] >>
  drule_all apply_groups_inst_supply_ids >> strip_tac >>
  `EVERY (\i. ~MEM i.inst_id nops) out` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `!i. MEM i out ==> i.inst_id = rep.inst_id \/ s.irs_next_inst <= i.inst_id`
       by metis_tac[] >>
     `!id. MEM id (MAP (\i. i.inst_id) xs) ==> id < s.irs_next_inst`
       by (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
     metis_tac[NOT_LESS_EQUAL]) >>
  `?pre post. xs = pre ++ rep::post` by metis_tac[MEM_SPLIT, CONS_APPEND] >>
  `PERM (xs ++ rest) ([rep] ++ (pre ++ post ++ rest))` by
    (ONCE_REWRITE_TAC[PERM_SYM] >> simp[PERM_CONS_EQ_APPEND] >>
     qexistsl_tac [`pre`, `post ++ rest`] >> simp[APPEND_ASSOC]) >>
  `mm_supply_dfg_inv (pre ++ post ++ rest) ([rep],dfg,s)` by
    metis_tac[mm_supply_dfg_inv_perm] >>
  `mm_supply_dfg_inv (pre ++ post ++ rest) (out,g',t')` by
    (simp[Abbr `g'`] >> irule mm_supply_rep_dfg >> metis_tac[]) >>
  `PERM (out ++ (pre ++ post ++ rest)) ((pre ++ out ++ post) ++ rest)` by
    (PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[PERM_APPEND_IFF, PERM_APPEND]) >>
  `mm_supply_dfg_inv rest (pre ++ out ++ post,g',t')` by
    metis_tac[mm_supply_dfg_inv_perm] >>
  `EVERY (\i. i.inst_id <> rep.inst_id) pre /\
    EVERY (\i. i.inst_id <> rep.inst_id) post` by
    (fs[MAP_APPEND, ALL_DISTINCT_APPEND, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  qabbrev_tac `P = \i:instruction. MEM i.inst_id nops` >>
  `FILTER P (pre ++ out ++ post) = FILTER P xs` by
    (simp[Abbr `P`, FILTER_APPEND_DISTRIB] >>
     `FILTER (\i. MEM i.inst_id nops) out = []` suffices_by simp[] >>
     fs[FILTER_EQ_NIL, EVERY_MEM]) >>
  `MAP (\i. if P i then mk_nop_from i else i) out = MAP (\i. i) out` by
    (irule MAP_CONG >> fs[Abbr `P`, EVERY_MEM]) >>
  `ys = MAP (\i. if P i then mk_nop_from i else i) (pre ++ out ++ post)` by
    (qpat_x_assum `FLAT _ = ys` (SUBST1_TAC o SYM) >>
     gvs[MAP_APPEND, FLAT_APPEND, mm_copy_group_map_region, GSYM markerTheory.Abbrev_def]) >>
  `g = mm_replace_dfg_insts g' (FILTER P (pre ++ out ++ post))
         (MAP mk_nop_from (FILTER P (pre ++ out ++ post)))` by
    (qpat_assum `FILTER P (pre ++ out ++ post) = _` (fn th => REWRITE_TAC[th]) >>
     asm_simp_tac std_ss [Abbr `P`]) >>
  metis_tac[mm_supply_nop_dfg]
QED

Theorem mm_copy_groups_supply_dfg[local]:
  !groups xs dfg s ys g t.
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (xs,dfg,s) groups = (ys,g,t) ==>
  mm_supply_dfg_inv rest (ys,g,t)
Proof
  Induct >- simp[] >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid_state = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid_state` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_) = mm_apply_copy_group _ _ _ _` (assume_tac o SYM) >>
  drule_all mm_copy_group_supply_dfg >> metis_tac[]
QED

Theorem mm_local_phase_supply_dfg:
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\
  mm_local_phase_step (bb,dfg,s) phase = (cc,g,t) ==>
  mm_supply_dfg_inv rest (cc.bb_instructions,g,t)
Proof
  Cases_on `phase`
  >- (simp[mm_local_phase_step_def] >> pairarg_tac >> simp[AllCaseEqs()] >>
      metis_tac[mm_supply_memzero_dfg]) >>
  simp[mm_local_phase_step_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group
      (\m reps. apply_groups_inst_supply m [] reps) x)
    (bb.bb_instructions,dfg,s) (scan_block dfg x bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,tail)` >> Cases_on `tail` >>
  simp[] >> strip_tac >> gvs[] >>
  irule mm_copy_groups_supply_dfg >> metis_tac[]
QED

Theorem mm_local_phase_fold_dfg[local]:
  !phases bb dfg s cc g t.
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\
  FOLDL mm_local_phase_step (bb,dfg,s) phases = (cc,g,t) ==>
  mm_supply_dfg_inv rest (cc.bb_instructions,g,t)
Proof
  Induct >- simp[] >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_local_phase_step (bb,dfg,s) h` >>
  PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_) = mm_local_phase_step _ _` (assume_tac o SYM) >>
  drule_all mm_local_phase_supply_dfg >> metis_tac[]
QED

Theorem mm_supply_dfg_inv_init:
  wf_function fn /\ ssa_form fn /\
  EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars /\
  PERM (fn_insts fn) (xs ++ rest) ==>
  mm_supply_dfg_inv rest (xs,dfg_build_function fn,s)
Proof
  strip_tac >>
  `mm_supply_dfg_inv [] (fn_insts fn,dfg_build_function fn,s)` by
    (simp[mm_supply_dfg_inv_def] >> rpt conj_tac
     >- metis_tac[mm_dfg_build_matches]
     >- metis_tac[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct]
     >- (`MAP (\i. i.inst_id) (fn_insts fn) = fn_ir_inst_ids fn` by
          (simp[fn_ir_inst_ids_def, fn_insts_def, fn_insts_blocks_map_id] >>
           AP_TERM_TAC >> irule MAP_CONG >> simp[block_ir_inst_ids_def]) >>
         qpat_assum `MAP _ _ = fn_ir_inst_ids fn` (fn eq =>
           qpat_x_assum `EVERY _ (fn_ir_inst_ids fn)` (mp_tac o REWRITE_RULE [GSYM eq])) >>
         simp[EVERY_MAP, combinTheory.o_DEF]) >>
     fs[ssa_form_def]) >>
  metis_tac[mm_supply_dfg_inv_perm, APPEND_NIL]
QED

Theorem mm_local_prefix_dfg_frame:
  wf_function fn0 /\ ssa_form fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
  ?rest. mm_supply_dfg_inv rest
        (bb.bb_instructions,mm_local_prefix_dfg fn0 supply index k,sk) /\
      (!cc. PERM (fn_insts (fn0 with fn_blocks := LUPDATE cc index fn0.fn_blocks))
                 (cc.bb_instructions ++ rest))
Proof
  strip_tac >>
  `!bb. PERM (fn_insts_blocks (LUPDATE bb index fn0.fn_blocks))
      (bb.bb_instructions ++ (fn_insts_blocks (TAKE index fn0.fn_blocks) ++
         fn_insts_blocks (DROP (SUC index) fn0.fn_blocks)))` by
    (`!bbs index cc. index < LENGTH bbs ==>
       fn_insts_blocks (LUPDATE cc index bbs) =
       fn_insts_blocks (TAKE index bbs) ++ cc.bb_instructions ++
         fn_insts_blocks (DROP (SUC index) bbs)` by
       (Induct >> simp[] >> rpt gen_tac >> Cases_on `index'` >>
        simp[LUPDATE_def, fn_insts_blocks_def, TAKE, DROP, APPEND_ASSOC]) >>
     simp[] >> PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[PERM_APPEND_IFF, PERM_APPEND]) >>
  qabbrev_tac `rest = fn_insts_blocks (TAKE index fn0.fn_blocks) ++
    fn_insts_blocks (DROP (SUC index) fn0.fn_blocks)` >>
  `PERM (fn_insts fn0) ((EL index fn0.fn_blocks).bb_instructions ++ rest)` by
    (`LUPDATE (EL index fn0.fn_blocks) index fn0.fn_blocks = fn0.fn_blocks`
       by simp[LUPDATE_SAME] >>
     simp[fn_insts_def] >>
     qpat_assum `LUPDATE _ _ _ = fn0.fn_blocks` (fn eq =>
       qpat_assum `!bb. PERM _ _` (qspec_then `EL index fn0.fn_blocks`
         (ACCEPT_TAC o REWRITE_RULE [eq])))) >>
  `mm_supply_dfg_inv rest ((EL index fn0.fn_blocks).bb_instructions,
                           dfg_build_function fn0,supply)` by
    metis_tac[mm_supply_dfg_inv_init, mm_outputs_covered_fn, ir_supply_covers_fn_def] >>
  qabbrev_tac `state = mm_local_prefix_state fn0 supply index k` >>
  PairCases_on `state` >>
  qpat_x_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `(_,_,_) = mm_local_prefix_state _ _ _ _` (fn th =>
    qpat_x_assum `mm_local_prefix _ _ _ _ = _`
      (assume_tac o SIMP_RULE (srw_ss()) [mm_local_prefix_def, SYM th]) >>
    simp[NoAsms, mm_local_prefix_dfg_def, SYM th]) >>
  gvs[] >>
  `mm_supply_dfg_inv rest (bb.bb_instructions,state1,sk)` by
    (irule mm_local_phase_fold_dfg >>
     qexistsl_tac [`EL index fn0.fn_blocks`, `dfg_build_function fn0`,
       `TAKE k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]`, `supply`] >>
     fs[mm_local_prefix_state_def]) >>
  qexists_tac `rest` >> simp[fn_insts_def]
QED

Theorem mm_local_prefix_dfg_matches:
  wf_function fn0 /\ ssa_form fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
  mm_dfg_matches (mm_local_prefix_dfg fn0 supply index k)
    (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks))
Proof
  strip_tac >> drule_all mm_local_prefix_dfg_frame >> strip_tac >>
  fs[mm_supply_dfg_inv_def] >> metis_tac[mm_dfg_matches_perm]
QED

Theorem mm_copy_groups_supply_ids[local]:
  !groups xs dfg s ys g t.
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) xs /\
  FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (xs,dfg,s) groups = (ys,g,t) ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) ys) /\
  s.irs_next_inst <= t.irs_next_inst /\
  EVERY (\i. i.inst_id < t.irs_next_inst) ys /\
  (!i. MEM i ys ==> MEM i.inst_id (MAP (\j. j.inst_id) xs) \/
    (s.irs_next_inst <= i.inst_id /\ i.inst_id < t.irs_next_inst))
Proof
  Induct >- (simp[] >> metis_tac[MEM_MAP]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid_state = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid_state` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_) = mm_apply_copy_group _ _ _ _` (assume_tac o SYM) >>
  drule_all mm_copy_group_supply_ids >> strip_tac >>
  qpat_assum `mm_apply_copy_group _ _ _ _ = _` (fn th =>
    qpat_x_assum `FOLDL _ _ _ = _` (assume_tac o REWRITE_RULE [th])) >>
  qpat_x_assum `!xs dfg s ys g t. _`
    (qspecl_then [`mid_state0`, `mid_state1`, `mid_state2`, `ys`, `g`, `t`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  match_mp_tac inst_id_interval_compose >>
  qexistsl_tac [`mid_state0`, `mid_state2.irs_next_inst`] >> simp[]
QED

Theorem transform_block_mode_supply_ids:
  !dfg mode s bb cc t.
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
    transform_block_mode_supply dfg mode s bb = (cc,t) ==>
    ALL_DISTINCT (MAP (\i. i.inst_id) cc.bb_instructions) /\
    s.irs_next_inst <= t.irs_next_inst /\
    EVERY (\i. i.inst_id < t.irs_next_inst) cc.bb_instructions /\
    (!i. MEM i cc.bb_instructions ==>
      MEM i.inst_id (MAP (\j. j.inst_id) bb.bb_instructions) \/
      (s.irs_next_inst <= i.inst_id /\ i.inst_id < t.irs_next_inst))
Proof
  simp[transform_block_mode_supply_def, mm_transform_mode_def] >>
  rpt gen_tac >>
  Cases_on `FOLDL (mm_apply_copy_group
      (\m reps. apply_groups_inst_supply m [] reps) mode)
    (bb.bb_instructions,dfg,s) (scan_block dfg mode bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,tail)` >> Cases_on `tail` >>
  simp[] >> strip_tac >> gvs[] >>
  drule_all mm_copy_groups_supply_ids >> simp[]
QED

Theorem mm_block_supply_context[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
  transform_block_supply dfg s bb = (bb',t) /\
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) s.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions) ++ R) t.irs_used_vars
Proof
  strip_tac >>
  qabbrev_tac `zf = transform_block_memzero_supply dfg s bb` >>
  PairCases_on `zf` >>
  qpat_x_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `(_,_) = transform_block_memzero_supply _ _ _` (assume_tac o SYM) >>
  rename1 `transform_block_memzero_supply dfg s bb = (zeroed,u)` >>
  drule_all transform_block_memzero_supply_ids >> strip_tac >>
  drule_all mm_memzero_supply_context_block >> strip_tac >>
  qabbrev_tac `P = \(b,g:dfg_analysis,st).
    ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions) /\
    EVERY (\i. i.inst_id < st.irs_next_inst) b.bb_instructions /\
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) b.bb_instructions) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) b.bb_instructions) ++ R)
      st.irs_used_vars` >>
  `!mode b g st cb cg tt.
    P (b,g,st) /\
    mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps)
      mode (b,g,st) = (cb,cg,tt) ==> P (cb,cg,tt)` by
    (simp[Abbr `P`] >> rpt gen_tac >> strip_tac >>
     `transform_block_mode_supply g mode st b = (cb,tt)` by
       simp[transform_block_mode_supply_def] >>
     metis_tac[transform_block_mode_supply_ids, mm_mode_supply_context]) >>
  `!modes b g st.
    P (b,g,st) ==>
    P (FOLDL (\acc mode.
        mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps) mode acc)
      (b,g,st) modes)` by
    (Induct >> simp[] >> rpt gen_tac >> strip_tac >>
     qabbrev_tac `mid = mm_transform_mode
       (\m reps. apply_groups_inst_supply m [] reps) h (b,g,st)` >>
     PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`[CalldataMerge; DloadMerge; Mem2Mem]`, `zeroed`,
    `mm_replace_dfg_insts dfg bb.bb_instructions zeroed.bb_instructions`, `u`] mp_tac) >>
  impl_tac >- simp[Abbr `P`] >>
  qpat_x_assum `transform_block_supply dfg s bb = (bb',t)` mp_tac >>
  simp[transform_block_supply_def, mm_transform_block_def] >>
  pairarg_tac >> simp[Abbr `P`] >> metis_tac[]
QED

Theorem mm_index_supply_context:
  !bbs n s bb' t L R.
    n < LENGTH bbs /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (EL n bbs).bb_instructions) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (EL n bbs).bb_instructions /\
    transform_block_supply dfg s (EL n bbs) = (bb',t) /\
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) ++ R) s.irs_used_vars ==>
    ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs)
      (fn_insts_blocks (LUPDATE bb' n bbs))) ++ R) /\
    list_subset (L ++ FLAT (MAP (\i. i.inst_outputs)
      (fn_insts_blocks (LUPDATE bb' n bbs))) ++ R) t.irs_used_vars
Proof
  Induct >- simp[] >>
  Cases_on `n` >>
  simp[LUPDATE_def, fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  rpt gen_tac >> strip_tac
  >- (mp_tac (Q.INST [`bb` |-> `h`,
        `R` |-> `FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)) ++ R`]
        mm_block_supply_context) >> simp[APPEND_ASSOC]) >>
  first_x_assum (qspecl_then
    [`n'`, `s`, `bb'`, `t`,
     `L ++ FLAT (MAP (\i. i.inst_outputs) h.bb_instructions)`, `R`] mp_tac) >>
  simp[APPEND_ASSOC]
QED

Definition mm_dload_supply_emit_def:
  mm_dload_supply_emit load_id store_id old_var src dst new_var s i =
    if i.inst_id = store_id then
      let (id,u) = fresh_inst_id s in
      let (v,t) = fresh_ir_var u in
      (mm_dload_multi_inst load_id store_id old_var src dst id v i,t)
    else
      (mm_dload_multi_inst load_id store_id old_var src dst 0 new_var i,s)
End

Theorem mm_dload_supply_emit_ids[local]:
  mm_dload_supply_emit load_id store_id old_var src dst new_var s i = (out,t) /\
  i.inst_id < s.irs_next_inst ==>
  ALL_DISTINCT (MAP (\j. j.inst_id) out) /\
  s.irs_next_inst <= t.irs_next_inst /\
  EVERY (\j. j.inst_id < t.irs_next_inst) out /\
  (!j. MEM j out ==> j.inst_id = i.inst_id \/
      (s.irs_next_inst <= j.inst_id /\ j.inst_id < t.irs_next_inst))
Proof
  simp[mm_dload_supply_emit_def, fresh_inst_id_def] >>
  IF_CASES_TAC
  >- (pairarg_tac >> simp[] >> rpt strip_tac >> gvs[] >>
      drule fresh_ir_var_contract >> strip_tac >>
      Cases_on `i.inst_id = load_id` >>
      gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def]) >>
  Cases_on `i.inst_id = load_id` >>
  simp[mm_dload_multi_inst_def, mk_nop_from_def] >> rpt strip_tac >> gvs[]
QED

Theorem mm_dload_supply_emit_context[local]:
  mm_dload_supply_emit load_id store_id old_var src dst new_var s i = (out,t) /\
  ALL_DISTINCT (L ++ i.inst_outputs ++ R) /\
  list_subset (L ++ i.inst_outputs ++ R) s.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\j. j.inst_outputs) out) ++ R) /\
  list_subset (L ++ FLAT (MAP (\j. j.inst_outputs) out) ++ R) t.irs_used_vars
Proof
  simp[mm_dload_supply_emit_def, fresh_inst_id_def] >>
  IF_CASES_TAC
  >- (pairarg_tac >> simp[] >> rpt strip_tac >> gvs[] >>
      drule fresh_ir_var_contract >> strip_tac >>
      Cases_on `i.inst_id = load_id` >>
      gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def] >>
      metis_tac[mm_context_delete, mm_context_fresh, mm_context_coverage]) >>
  Cases_on `i.inst_id = load_id` >>
  simp[mm_dload_multi_inst_def, mk_nop_from_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[mm_context_delete, mm_context_coverage]
QED

Theorem mm_dload_multi_supply_flat_map[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ MEM store xs /\
  fresh_inst_id s = (id,u) /\ fresh_ir_var u = (v,t) ==>
  mm_flat_map_supply (mm_dload_supply_emit load_id store.inst_id old_var src dst v)
    s xs =
    (FLAT (MAP (mm_dload_multi_inst load_id store.inst_id old_var src dst id v) xs),t)
Proof
  strip_tac >>
  qspecl_then
    [`\i. i.inst_id`, `store`,
     `mm_dload_supply_emit load_id store.inst_id old_var src dst v`,
     `mm_dload_multi_inst load_id store.inst_id old_var src dst id v`,
     `mm_dload_multi_inst load_id store.inst_id old_var src dst id v store`,
     `t`, `xs`, `s`] mp_tac mm_flat_map_supply_one >>
  impl_tac
  >- (simp[mm_dload_supply_emit_def] >> rpt strip_tac >>
      simp[mm_dload_multi_inst_def]) >>
  disch_then SUBST1_TAC >>
  simp[] >> AP_TERM_TAC >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  `x.inst_id = store.inst_id ==> x = store` by
    (qpat_x_assum `MEM x xs`
       (qx_choose_then `ix` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qpat_x_assum `MEM store xs`
       (qx_choose_then `iy` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qpat_x_assum `ALL_DISTINCT (MAP _ xs)`
       (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ, LENGTH_MAP]) >>
     disch_then (qspecl_then [`ix`, `iy`] mp_tac) >>
     simp[EL_MAP] >> metis_tac[]) >>
  Cases_on `x.inst_id = store.inst_id` >> gvs[] >>
  simp[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def] >>
  Cases_on `store.inst_id = load_id` >> simp[instruction_component_equality]
QED

Theorem mm_rewrite_fn_insts[local]:
  !bbs. fn_insts_blocks
    (MAP (\b. b with bb_instructions := FLAT (MAP rewrite b.bb_instructions)) bbs) =
    FLAT (MAP rewrite (fn_insts_blocks bbs))
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED

Theorem mm_dload_fn_insts_ids[local]:
  !bbs. MAP (\i. i.inst_id)
    (fn_insts_blocks (MAP (transform_block_dload pairs) bbs)) =
    MAP (\i. i.inst_id) (fn_insts_blocks bbs)
Proof
  `!i. (transform_dload_inst pairs i).inst_id = i.inst_id` by
    (simp[transform_dload_inst_def] >> rpt strip_tac >>
     rpt CASE_TAC >> simp[mk_nop_from_def, mk_dloadbytes_inst_def]) >>
  `!is. MAP (\i. i.inst_id) (MAP (transform_dload_inst pairs) is) =
        MAP (\i. i.inst_id) is` by (Induct >> simp[]) >>
  Induct >> simp[fn_insts_blocks_def, transform_block_dload_def, MAP_APPEND]
QED

Definition mm_supply_context_def:
  mm_supply_context s xs <=>
    ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
    EVERY (\id. id < s.irs_next_inst) (MAP (\i. i.inst_id) xs) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) xs)) /\
    list_subset (FLAT (MAP (\i. i.inst_outputs) xs)) s.irs_used_vars
End

Theorem mm_dload_context_single[local]:
  mm_supply_context s (fn_insts_blocks bbs) ==>
  mm_supply_context s (fn_insts_blocks (MAP (transform_block_dload pairs) bbs))
Proof
  simp[mm_supply_context_def, mm_dload_fn_insts_ids] >> strip_tac >>
  qspecl_then [`bbs`, `[]`, `[]`, `s.irs_used_vars`] mp_tac mm_dload_blocks_context >>
  simp[]
QED

Theorem mm_dload_context_multi[local]:
  mm_supply_context s xs /\ MEM store xs /\
  fresh_inst_id s = (id,u) /\ fresh_ir_var u = (v,t) ==>
  mm_supply_context t
    (FLAT (MAP (mm_dload_multi_inst load_id store.inst_id old_var src dst id v) xs))
Proof
  simp[mm_supply_context_def, EVERY_MAP] >> strip_tac >>
  drule_all mm_dload_multi_supply_flat_map >>
  disch_then (qspecl_then [`src`,`old_var`,`load_id`,`dst`] assume_tac) >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_ids >>
  disch_then (qspecl_then [`\i. i.inst_id`, `\u. u.irs_next_inst`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[mm_dload_supply_emit_ids]) >>
  disch_then (strip_assume_tac o BETA_RULE) >>
  mp_tac (Q.ISPEC
    `mm_dload_supply_emit load_id store.inst_id old_var src dst v`
    (GEN_ALL mm_flat_map_supply_context)) >>
  impl_tac >- metis_tac[mm_dload_supply_emit_context] >>
  disch_then (qspecl_then [`xs`,`s`,
    `FLAT (MAP (mm_dload_multi_inst load_id store.inst_id old_var src dst id v) xs)`,
    `t`,`[]`,`[]`] mp_tac) >> simp[]
QED

Theorem mm_merge_dload_supply_context:
  index < LENGTH fn.fn_blocks /\ mm_supply_context s (fn_insts fn) /\
  mm_merge_dload
    (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st))
      index (fn,s) load_id = (fn',s') ==>
  LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\
  mm_supply_context s' (fn_insts fn')
Proof
  strip_tac >> gvs[Once mm_merge_dload_def] >>
  Cases_on `dfg_get_inst_by_id (dfg_build_function fn) load_id` >> gvs[] >>
  rename1 `dfg_get_inst_by_id _ load_id = SOME li` >>
  Cases_on `find_dload_mstore_pair (dfg_build_function fn) li`
  >- (gvs[] >>
      Cases_on `li.inst_operands` >> gvs[] >>
      rename1 `li.inst_operands = src::ops` >> Cases_on `ops` >> gvs[] >>
      Cases_on `li.inst_outputs` >> gvs[] >>
      rename1 `li.inst_outputs = old_var::outs` >> Cases_on `outs` >> gvs[] >>
      Cases_on `dfg_get_uses (dfg_build_function fn) old_var` >> gvs[] >>
      rename1 `dfg_get_uses _ old_var = first::uses` >> Cases_on `uses` >> gvs[] >>
      Cases_on `FIND (\i. MEM old_var (operand_vars i.inst_operands))
        (EL index fn.fn_blocks).bb_instructions` >> gvs[] >>
      rename1 `FIND _ _ = SOME store` >>
      Cases_on `dload_store_destination old_var store` >> gvs[] >>
      qpat_x_assum `_ = (fn',s')` mp_tac >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
      strip_tac >> gvs[fn_insts_def, mm_rewrite_fn_insts] >>
      Cases_on `fresh_ir_var u` >> gvs[] >>
      irule mm_dload_context_multi >> simp[] >>
      conj_tac
      >- (irule mem_fn_insts_blocks >>
          qexists_tac `EL index fn.fn_blocks` >> simp[EL_MEM] >>
          qpat_x_assum `FIND _ _ = SOME _` (assume_tac o MATCH_MP FIND_MEM) >>
          first_assum ACCEPT_TAC) >>
      qexistsl_tac [`s`,`u`] >> simp[]) >>
  gvs[fn_insts_def] >> metis_tac[mm_dload_context_single]
QED

Theorem transform_block_supply_ids:
  !dfg s bb cc t.
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
    transform_block_supply dfg s bb = (cc,t) ==>
    ALL_DISTINCT (MAP (\i. i.inst_id) cc.bb_instructions) /\
    s.irs_next_inst <= t.irs_next_inst /\
    EVERY (\i. i.inst_id < t.irs_next_inst) cc.bb_instructions /\
    (!i. MEM i cc.bb_instructions ==>
      MEM i.inst_id (MAP (\j. j.inst_id) bb.bb_instructions) \/
      (s.irs_next_inst <= i.inst_id /\ i.inst_id < t.irs_next_inst))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `transform_block_supply _ _ _ = _` mp_tac >>
  simp[transform_block_supply_def, mm_transform_block_def] >>
  pairarg_tac >> simp[] >>
  rename1 `transform_block_memzero_supply dfg s bb = (zeroed,sz)` >>
  drule_all transform_block_memzero_supply_ids >> strip_tac >>
  qabbrev_tac `P = \(b,g:dfg_analysis,st).
    ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions) /\
    EVERY (\i. i.inst_id < st.irs_next_inst) b.bb_instructions /\
    s.irs_next_inst <= st.irs_next_inst /\
    (!i. MEM i b.bb_instructions ==>
      MEM i.inst_id (MAP (\j. j.inst_id) bb.bb_instructions) \/
      (s.irs_next_inst <= i.inst_id /\ i.inst_id < st.irs_next_inst))` >>
  `!modes b g st. P (b,g,st) ==>
    P (FOLDL (\acc m.
        mm_transform_mode (\mode reps. apply_groups_inst_supply mode [] reps) m acc)
        (b,g,st) modes)` by
    (Induct >> simp[] >> rpt gen_tac >> disch_tac >>
     qabbrev_tac `next =
       mm_transform_mode (\mode reps. apply_groups_inst_supply mode [] reps) h (b,g,st)` >>
     PairCases_on `next` >> first_x_assum irule >>
     `transform_block_mode_supply g h st b = (next0,next2)` by
       (simp[transform_block_mode_supply_def] >>
        qpat_assum `Abbrev _` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        simp[]) >>
     qpat_x_assum `P (b,g,st)` mp_tac >> simp[Abbr `P`] >> strip_tac >>
     drule_all transform_block_mode_supply_ids >> strip_tac >>
     simp[] >>
     match_mp_tac inst_id_interval_compose >>
     qexistsl_tac [`b.bb_instructions`, `st.irs_next_inst`] >> simp[]) >>
  first_x_assum (qspecl_then [`[CalldataMerge; DloadMerge; Mem2Mem]`, `zeroed`,
    `mm_replace_dfg_insts dfg bb.bb_instructions zeroed.bb_instructions`, `sz`] mp_tac) >>
  impl_tac >- simp[Abbr `P`] >>
  rpt (pairarg_tac >> simp[]) >>
  simp[Abbr `P`] >> metis_tac[]
QED

Theorem mm_flat_projection_split:
  n < LENGTH xs ==>
  FLAT (MAP p xs) = FLAT (MAP p (TAKE n xs)) ++ p (EL n xs) ++
    FLAT (MAP p (DROP (SUC n) xs))
Proof
  map_every qid_spec_tac [`n`, `xs`] >>
  Induct >> simp[] >> Cases_on `n` >> simp[]
QED

Theorem mm_id_frame_replace:
  ALL_DISTINCT (L ++ X ++ R) /\ EVERY (\id:num. id < a) (L ++ X ++ R) /\
  ALL_DISTINCT Y /\ EVERY (\id. id < b) Y /\ a <= b /\
  (!id. MEM id Y ==> MEM id X \/ a <= id) ==>
  ALL_DISTINCT (L ++ Y ++ R) /\ EVERY (\id. id < b) (L ++ Y ++ R)
Proof
  simp[ALL_DISTINCT_APPEND, EVERY_APPEND, EVERY_MEM, MEM_APPEND] >>
  metis_tac[LESS_LESS_EQ_TRANS, NOT_LESS_EQUAL]
QED

Theorem mm_projection_lupdate_ids:
  n < LENGTH xs /\ ALL_DISTINCT (FLAT (MAP p xs)) /\
  EVERY (\id:num. id < a) (FLAT (MAP p xs)) /\
  ALL_DISTINCT (p x) /\ EVERY (\id. id < b) (p x) /\ a <= b /\
  (!id. MEM id (p x) ==> MEM id (p (EL n xs)) \/ a <= id) ==>
  ALL_DISTINCT (FLAT (MAP p (LUPDATE x n xs))) /\
  EVERY (\id. id < b) (FLAT (MAP p (LUPDATE x n xs)))
Proof
  strip_tac >>
  `FLAT (MAP p xs) = FLAT (MAP p (TAKE n xs)) ++ p (EL n xs) ++
    FLAT (MAP p (DROP (SUC n) xs))` by
    (irule mm_flat_projection_split >> simp[]) >>
  gvs[passSharedListTheory.lupdate_take_drop, MAP_APPEND, FLAT_APPEND] >>
  metis_tac[mm_id_frame_replace, EVERY_APPEND]
QED

Theorem mm_index_supply_block_context:
  n < LENGTH bbs /\ mm_supply_context s (fn_insts_blocks bbs) /\
  transform_block_supply dfg s (EL n bbs) = (cc,t) ==>
  mm_supply_context t (fn_insts_blocks (LUPDATE cc n bbs))
Proof
  simp[mm_supply_context_def, fn_insts_blocks_map_id] >> strip_tac >>
  qabbrev_tac `ids = \b. MAP (\i. i.inst_id) b.bb_instructions` >>
  `FLAT (MAP ids bbs) = FLAT (MAP ids (TAKE n bbs)) ++ ids (EL n bbs) ++
    FLAT (MAP ids (DROP (SUC n) bbs))` by
    (irule mm_flat_projection_split >> simp[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL n bbs).bb_instructions) /\
   EVERY (\i. i.inst_id < s.irs_next_inst) (EL n bbs).bb_instructions` by
    (fs[ALL_DISTINCT_APPEND, EVERY_APPEND, Abbr `ids`, EVERY_MAP]) >>
  drule_all transform_block_supply_ids >> strip_tac >>
  drule_all (SRULE [] (Q.SPECL [`bbs`,`n`,`s`,`cc`,`t`,`[]`,`[]`] mm_index_supply_context)) >>
  strip_tac >> simp[] >>
  `ALL_DISTINCT (FLAT (MAP ids (LUPDATE cc n bbs))) /\
   EVERY (\id. id < t.irs_next_inst) (FLAT (MAP ids (LUPDATE cc n bbs)))` by
    (irule mm_projection_lupdate_ids >> fs[Abbr `ids`, EVERY_MAP] >>
     qexists_tac `s.irs_next_inst` >> simp[MEM_MAP] >> rpt strip_tac >>
     qpat_x_assum `!i. MEM i cc.bb_instructions ==> _` drule >>
     simp[MEM_MAP] >> metis_tac[]) >>
  fs[Abbr `ids`]
QED

Theorem mm_dload_fold_supply_context:
  !ids fn s fn' t.
    index < LENGTH fn.fn_blocks /\ mm_supply_context s (fn_insts fn) /\
    FOLDL (mm_merge_dload
      (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st))
        index) (fn,s) ids = (fn',t) ==>
    LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks /\ mm_supply_context t (fn_insts fn')
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `FOLDL _ mid _` >> PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all mm_merge_dload_supply_context >> strip_tac >>
  first_x_assum (qspecl_then [`mid0`,`mid1`,`fn'`,`t`] mp_tac) >> simp[]
QED

Theorem mm_function_supply_context[local]:
  wf_function fn /\
  EVERY (\id. id < s.irs_next_inst) (fn_ir_inst_ids fn) /\
  transform_function_supply s fn = (fn',t) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) /\
  list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) t.irs_used_vars
Proof
  simp[transform_function_supply_def, transform_function_with_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL mmstep (fn,s) indices` >>
  qabbrev_tac `P = \(f,st). mm_supply_context st (fn_insts f)` >>
  `!acc index. P acc ==> P (mmstep acc index)` by
    (qx_gen_tac `acc` >> PairCases_on `acc` >>
     simp[Abbr `P`, Abbr `mmstep`] >>
     gen_tac >> disch_tac >>
     IF_CASES_TAC >> simp[] >>
     pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
     drule_all mm_dload_fold_supply_context >> strip_tac >>
     qpat_x_assum `_ = (f',st)` mp_tac >> simp[] >>
     Cases_on `transform_block_supply (dfg_build_function updated) st'
       (EL index updated.fn_blocks)` >> simp[] >> strip_tac >> gvs[fn_insts_def] >>
     irule mm_index_supply_block_context >> simp[] >>
     metis_tac[]) >>
  `!xs acc. P acc ==> P (FOLDL mmstep acc xs)` by
    (Induct >> simp[] >> metis_tac[]) >>
  strip_tac >>
  qpat_x_assum `!xs acc. P acc ==> P (FOLDL mmstep acc xs)`
    (qspecl_then [`indices`, `(fn,s)`] mp_tac) >>
  fs[Abbr `P`, mm_supply_context_def, wf_function_def, fn_inst_ids_distinct_def,
     fn_insts_def, fn_insts_blocks_map_id,
     SIMP_RULE std_ss [lambdify block_ir_inst_ids_def] fn_ir_inst_ids_def]
QED

Theorem mm_preserves_ssa_form:
  ∀s fn fn' s'.
    wf_function fn ∧ ssa_form fn ∧ ir_supply_covers_fn s fn ∧
    transform_function_supply s fn = (fn', s') ⇒
    ssa_form fn'
Proof
  rpt gen_tac >> strip_tac >>
  drule mm_outputs_covered_fn >> strip_tac >>
  fs[ssa_form_def, ir_supply_covers_fn_def] >> metis_tac[mm_function_supply_context]
QED
