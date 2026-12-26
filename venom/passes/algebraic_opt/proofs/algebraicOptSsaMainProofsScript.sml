Theory algebraicOptSsaMainProofs
Ancestors
  algebraicOptDefs algebraicOptSupplyProofs algebraicOptShapeProofs venomInst
  algebraicOptSsaCmpProofs list pred_set

Theorem ao_transform_inst_supply_coverage:
  ao_alloc_fresh s = (fr,t) /\
  set inst.inst_outputs SUBSET set s.irs_used_vars /\
  inst.inst_id < s.irs_next_inst ==>
  set (FLAT (MAP (\i. i.inst_outputs)
    (ao_transform_inst dfg ra lbl idx targets fr inst))) SUBSET set t.irs_used_vars /\
  EVERY (\i. i.inst_id < t.irs_next_inst)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  rpt gen_tac >> strip_tac >> drule ao_alloc_fresh_props >> strip_tac >>
  drule ao_transform_inst_layout >>
  disch_then (qspecl_then [`targets`,`ra`,`lbl`,`inst`,`idx`,`dfg`] mp_tac) >>
  simp[ao_rewrite_layout_def] >> strip_tac >> gvs[MAP_EQ_CONS, SUBSET_DEF] >>
  metis_tac[MEM]
QED

Theorem ao_transform_inst_supply_frame:
  !s fr t inst V K.
  ao_alloc_fresh s = (fr,t) /\
  ALL_DISTINCT inst.inst_outputs /\
  inst.inst_id < s.irs_next_inst /\
  set inst.inst_outputs SUBSET set s.irs_used_vars /\
  V SUBSET set s.irs_used_vars /\
  (!k. k IN K ==> k < s.irs_next_inst) /\
  DISJOINT V (set inst.inst_outputs) /\
  inst.inst_id NOTIN K ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
    (ao_transform_inst dfg ra lbl idx targets fr inst))) /\
  ALL_DISTINCT (MAP (\i. i.inst_id)
    (ao_transform_inst dfg ra lbl idx targets fr inst)) /\
  DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs)
    (ao_transform_inst dfg ra lbl idx targets fr inst)))) /\
  DISJOINT K (set (MAP (\i. i.inst_id)
    (ao_transform_inst dfg ra lbl idx targets fr inst)))
Proof
  rpt gen_tac >> strip_tac >> drule ao_alloc_fresh_props >> strip_tac >>
  drule ao_transform_inst_layout >>
  disch_then (qspecl_then [`targets`,`ra`,`lbl`,`inst`,`idx`,`dfg`] mp_tac) >>
  simp[ao_rewrite_layout_def] >> strip_tac >>
  gvs[MAP_EQ_CONS, SUBSET_DEF, DISJOINT_DEF, EXTENSION] >>
  rpt (qpat_x_assum `[_] = _.inst_outputs` (assume_tac o SYM)) >>
  gvs[] >> rpt conj_tac >> rpt gen_tac >>
  metis_tac[prim_recTheory.LESS_REFL, prim_recTheory.LESS_SUC]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >- simp[ao_transform_insts_supply_def] >>
  pop_assum (mk_asm "ih") >> rpt gen_tac >>
  pure_rewrite_tac[Once ao_transform_insts_supply_def, LET_THM] >> BETA_TAC >>
  Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) xs` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) xs = (zs,t1)` >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `head ++ zs = ys` >>
  gvs[ALL_DISTINCT_APPEND] >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) head)) /\
   ALL_DISTINCT (MAP (\i. i.inst_id) head) /\
   DISJOINT (V UNION set (FLAT (MAP (\i. i.inst_outputs) xs)))
     (set (FLAT (MAP (\i. i.inst_outputs) head))) /\
   DISJOINT (K' UNION set (MAP (\i. i.inst_id) xs))
     (set (MAP (\i. i.inst_id) head))` by
    (qunabbrev_tac `head` >> irule ao_transform_inst_supply_frame >>
     simp[DISJOINT_SYM, DISJOINT_DEF, EXTENSION] >>
     conj_tac >- (gvs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     qexistsl [`s`,`s1`] >>
     gvs[EVERY_MEM, MEM_MAP, PULL_EXISTS, SUBSET_DEF] >>
     metis_tac[]) >>
  `set (FLAT (MAP (\i. i.inst_outputs) head)) SUBSET set s1.irs_used_vars /\
   EVERY (\i. i.inst_id < s1.irs_next_inst) head` by
    (qunabbrev_tac `head` >> irule ao_transform_inst_supply_coverage >>
     qexists `s` >> simp[]) >>
  drule (cj 1 ao_alloc_fresh_bounds) >> strip_tac >>
  drule (cj 9 ao_alloc_fresh_bounds) >> strip_tac >>
  asm_x "ih" (drule_then (qspecl_then
    [`V UNION set (FLAT (MAP (\i. i.inst_outputs) head))`,
     `K' UNION set (MAP (\i. i.inst_id) head)`] mp_tac)) >>
  impl_tac >-
    (gvs[DISJOINT_DEF, EXTENSION, SUBSET_DEF, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
     rpt conj_tac >> rpt gen_tac >>
     metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  strip_tac >> drule ao_transform_insts_supply_used_vars >> strip_tac >>
  gvs[DISJOINT_DEF, EXTENSION, SUBSET_DEF, EVERY_MEM] >>
  rpt conj_tac >> rpt gen_tac >>
  metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]
QED
*)
Theorem ao_transform_insts_supply_frame:
  !fn s p fn' t V K.
    ao_visit ra targets (fn,s) p = (fn',t) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
    set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) SUBSET set s.irs_used_vars /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
    V SUBSET set s.irs_used_vars /\
    (!k. k IN K ==> k < s.irs_next_inst) /\
    DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))) /\
    DISJOINT K (set (MAP (\i. i.inst_id) (fn_insts fn))) ==>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn')) /\
    set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) SUBSET set t.irs_used_vars /\
    EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts fn') /\
    DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn')))) /\
    DISJOINT K (set (MAP (\i. i.inst_id) (fn_insts fn')))
Proof
  rpt gen_tac >> PairCases_on `p` >> strip_tac >>
  rename1 `DISJOINT ids (set (MAP (\j. j.inst_id) (fn_insts fn)))` >>
  drule_all ao_transform_insts_supply_distinct_ids >> strip_tac >>
  drule_all ao_transform_insts_supply_bound >> strip_tac >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)` >- gvs[ao_visit_def] >>
  rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t1)` >>
  qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >> asm_simp_tac (srw_ss()) [ao_visit_def, LET_THM] >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 out fn` >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o CONV_RULE BETA_CONV) >>
  drule venomInstTheory.FIND_MEM >> rewrite_tac[MEM_SPLIT] >> strip_tac >>
  `!xs. ~MEM p2 (MAP (\j. j.inst_id) xs) ==>
     FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) xs) = xs` by (Induct >> simp[]) >>
  `FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) (fn_insts fn)) = l1 ++ out ++ l2` by
    fs[MAP_APPEND, ALL_DISTINCT_APPEND, FLAT_APPEND] >>
  `fn_insts mid = l1 ++ out ++ l2` by
    (qpat_x_assum `FLAT (MAP _ (fn_insts fn)) = _` (SUBST1_TAC o SYM) >>
     qpat_x_assum `fn_insts fn = _` kall_tac >>
     simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
          MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT]) >>
  qabbrev_tac `front_out = FLAT (MAP (\j. j.inst_outputs) l1)` >>
  qabbrev_tac `back_out = FLAT (MAP (\j. j.inst_outputs) l2)` >>
  `ssa_form mid /\ set (FLAT (MAP (\j. j.inst_outputs) (fn_insts mid))) SUBSET set t1.irs_used_vars /\
     DISJOINT V (set (FLAT (MAP (\j. j.inst_outputs) (fn_insts mid)))) /\ DISJOINT ids (set (MAP (\j. j.inst_id) (fn_insts mid)))` by
    (`ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) out)) /\
       DISJOINT (V UNION set front_out UNION set back_out) (set (FLAT (MAP (\j. j.inst_outputs) out))) /\
       DISJOINT ids (set (MAP (\j. j.inst_id) out))` by
       (qunabbrev_tac `out` >> drule ao_transform_inst_supply_frame >>
        disch_then (qspecl_then [`live`, `ra`, `p0`, `p1`, `dfg`, `i`, `V UNION set front_out UNION set back_out`, `ids`] mp_tac) >>
        fs[EVERY_APPEND, MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND, Abbr `front_out`, Abbr `back_out`,
           DISJOINT_DEF, EXTENSION, SUBSET_DEF] >> metis_tac[]) >>
     `set (FLAT (MAP (\j. j.inst_outputs) out)) SUBSET set t1.irs_used_vars` by
       (qunabbrev_tac `out` >> irule (DISCH_ALL (CONJUNCT1 (UNDISCH ao_transform_inst_supply_coverage))) >>
        qexists_tac `s` >> fs[EVERY_APPEND, MAP_APPEND, FLAT_APPEND, SUBSET_DEF]) >>
     drule ao_alloc_fresh_bounds >> fs[venomWfTheory.ssa_form_def, MAP_APPEND, FLAT_APPEND,
         ALL_DISTINCT_APPEND, DISJOINT_DEF, EXTENSION, SUBSET_DEF, Abbr `front_out`, Abbr `back_out`] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) (fn_insts mid))` by
    (simp[Abbr `mid`, GSYM ao_fn_inst_ids_distinct_alt] >> irule ao_put_ids_distinct >>
     conj_tac >- fs[ao_fn_inst_ids_distinct_alt] >>
     qexistsl_tac [`fr`, `i`, `s`, `t1`] >> fs[ao_fn_inst_ids_distinct_alt, Abbr `out`] >>
     drule ao_alloc_fresh_props >> simp[ao_transform_inst_layout]) >>
  drule_all ao_cmp_flip_function_supply_ssa >> strip_tac >>
  Cases_on `ao_cmp_flip_scan dfg out` >> PairCases_on `r` >>
  Cases_on `NULL q` >- gvs[ao_cmp_flip_function_supply_def, venomWfTheory.ssa_form_def] >>
  Cases_on `ao_name_inserts_supply t1 r1` >> gvs[ao_cmp_flip_function_supply_def, venomWfTheory.ssa_form_def] >>
  drule_then strip_assume_tac ao_name_inserts_supply_fresh >>
  drule_then strip_assume_tac ao_named_inserts_extend >>
  `!(ins:(num # string # num) list) sp ns st. ao_name_inserts_supply sp ins = (ns,st) ==>
    !a out id v. MEM (a,out,id,v) ns ==> MEM v st.irs_used_vars` by
    (Induct >> simp[ao_name_inserts_supply_def] >> rpt gen_tac >> PairCases_on `h` >>
     Cases_on `fresh_inst_id sp` >> rename1 `fresh_inst_id sp = (id,sp1)` >>
     Cases_on `fresh_ir_var sp1` >> rename1 `fresh_ir_var sp1 = (v,sp2)` >>
     Cases_on `ao_name_inserts_supply sp2 ins` >> simp[ao_name_inserts_supply_def] >>
     strip_tac >> gvs[] >> rpt gen_tac >> simp[] >> strip_tac
     >- (qpat_assum `ao_name_inserts_supply sp2 ins = _` (mp_tac o MATCH_MP ao_named_inserts_extend) >>
         simp[venomFnScheduleRunnerTheory.ir_supply_extends_def, venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >>
         strip_tac >> drule irSupplyTheory.fresh_ir_var_contract >> simp[]) >>
     qpat_x_assum `!sp ns st. ao_name_inserts_supply sp ins = _ ==> _` drule >> simp[] >> metis_tac[]) >>
  pure_rewrite_tac[ao_cmp_flip_apply_fn_insts] >> rpt conj_tac
  >- (simp[NoAsms, SUBSET_DEF] >> rpt strip_tac >> drule ao_cmp_flip_apply_output_mem >> strip_tac
      >- (gvs[MAP_APPEND, FLAT_APPEND, Abbr `front_out`, Abbr `back_out`,
            venomFnScheduleRunnerTheory.ir_supply_extends_def, venomFnScheduleRunnerTheory.list_subset_def,
            SUBSET_DEF, EVERY_MEM] >> res_tac) >>
      drule alistTheory.ALOOKUP_MEM >> strip_tac >> res_tac)
  >- (irule ao_cmp_flip_apply_output_disjoint >>
      drule ao_alloc_fresh_bounds >> gvs[MAP_APPEND, FLAT_APPEND, Abbr `front_out`, Abbr `back_out`,
         DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]) >>
  simp[NoAsms, DISJOINT_ALT, MEM_MAP, MEM_FLAT, PULL_EXISTS] >> rpt strip_tac >>
  CCONTR_TAC >> pop_assum (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES]) >> drule ao_cmp_flip_apply_inst_id_origin >> strip_tac
  >- (gvs[DISJOINT_ALT, MEM_MAP, PULL_EXISTS] >> res_tac) >>
  drule_all ao_name_inserts_supply_lookup_bound >> drule ao_alloc_fresh_bounds >> strip_tac >>
  res_tac >> decide_tac
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_frame:
  !s bb bb' t V K.
    ao_transform_block_supply dfg ra targets s bb = (bb',t) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    set (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) SUBSET set s.irs_used_vars /\
    EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
    V SUBSET set s.irs_used_vars /\
    (!k. k IN K ==> k < s.irs_next_inst) /\
    DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))) /\
    DISJOINT K (set (MAP (\i. i.inst_id) bb.bb_instructions)) ==>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions)) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) bb'.bb_instructions) /\
    set (FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions)) SUBSET set t.irs_used_vars /\
    EVERY (\i. i.inst_id < t.irs_next_inst) bb'.bb_instructions /\
    DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions))) /\
    DISJOINT K (set (MAP (\i. i.inst_id) bb'.bb_instructions))
Proof
  rpt gen_tac >> rewrite_tac[ao_transform_block_supply_def] >>
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0 bb.bb_instructions` >>
  simp[] >> strip_tac >> gvs[] >>
  drule ao_transform_insts_supply_frame >>
  disch_then (qspecl_then [`V`,`K'`] mp_tac) >> simp[]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >- simp[ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  pop_assum (mk_asm "ih") >> rpt gen_tac >>
  pure_rewrite_tac[Once ao_transform_blocks_supply_def, LET_THM] >> BETA_TAC >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  rename1 `ao_transform_blocks_supply dfg ra targets s1 bbs = (bs,t1)` >>
  simp[fn_insts_blocks_def, MAP_APPEND, ALL_DISTINCT_APPEND] >> strip_tac >> gvs[] >>
  drule ao_transform_block_supply_frame >>
  disch_then (qspecl_then
    [`V UNION set (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)))`,
     `K' UNION set (MAP (\i. i.inst_id) (fn_insts_blocks bbs))`] mp_tac) >>
  impl_tac >-
    (gvs[DISJOINT_DEF, EXTENSION, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
     metis_tac[]) >>
  strip_tac >> drule ao_transform_block_supply_used_vars >> strip_tac >>
  asm_x "ih" (drule_then (qspecl_then
    [`V UNION set (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))`,
     `K' UNION set (MAP (\i. i.inst_id) bb.bb_instructions)`] mp_tac)) >>
  impl_tac >-
    (gvs[DISJOINT_DEF, EXTENSION, SUBSET_DEF, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
     rpt conj_tac >> rpt gen_tac >>
     metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  strip_tac >> drule ao_transform_blocks_supply_used_vars >> strip_tac >>
  gvs[fn_insts_blocks_def, MAP_APPEND, ALL_DISTINCT_APPEND,
      DISJOINT_DEF, EXTENSION, SUBSET_DEF, EVERY_MEM] >>
  rpt conj_tac >> rpt gen_tac >>
  metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]
QED
*)
Theorem ao_transform_blocks_supply_frame:
  !ps fn s fn' t V K.
    FOLDL (ao_visit ra targets) (fn,s) ps = (fn',t) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
    set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) SUBSET set s.irs_used_vars /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
    V SUBSET set s.irs_used_vars /\
    (!k. k IN K ==> k < s.irs_next_inst) /\
    DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))) /\
    DISJOINT K (set (MAP (\i. i.inst_id) (fn_insts fn))) ==>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn')) /\
    set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) SUBSET set t.irs_used_vars /\
    EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts fn') /\
    DISJOINT V (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn')))) /\
    DISJOINT K (set (MAP (\i. i.inst_id) (fn_insts fn')))
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `DISJOINT ids (set (MAP (\j. j.inst_id) (fn_insts fn)))` >>
  Cases_on `ao_visit ra targets (fn,s) h` >> fs[] >>
  rename1 `ao_visit _ _ _ _ = (g,sp)` >>
  drule ao_transform_insts_supply_used_vars >> strip_tac >>
  drule_all ao_transform_insts_supply_frame >> strip_tac >>
  last_x_assum (qspecl_then [`g`, `sp`, `fn'`, `t`, `V`, `ids`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  metis_tac[SUBSET_TRANS, arithmeticTheory.LESS_LESS_EQ_TRANS]
QED
