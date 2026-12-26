Theory algebraicOptMainShapeProofs
Ancestors
  algebraicOptShapeProofs algebraicOptDefs algebraicOptSupplyProofs
  algebraicOptSsaCmpProofs algebraicOptCmpScanProofs
  venomWf venomInst venomFnScheduleRunner irSupply rtaSupplyProofs
  unitShapeDefs o2UnitShapeDefs stackPlanTypes list pred_set alist rich_list[qualified]

Theorem ao_handle_offset_inst_wf:
  inst_wf inst ==> inst_wf (ao_handle_offset_inst inst)
Proof
  Cases_on `inst.inst_opcode = ADD` >>
  simp[ao_handle_offset_inst_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >>
  Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[] >>
  Cases_on `t'` >> simp[inst_wf_def]
QED

Theorem ao_offset_blocks_insts:
  !bbs.
    fn_insts_blocks
      (MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) bbs) =
    MAP ao_handle_offset_inst (fn_insts_blocks bbs)
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND]
QED

Theorem ao_offset_function_insts:
  fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
  fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)
Proof
  strip_tac >> gvs[fn_insts_def, ao_offset_blocks_insts]
QED

Theorem ao_offset_function_inst_wf:
  fn_inst_wf fn /\
  fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
  fn_inst_wf fn0
Proof
  strip_tac >> gvs[fn_inst_wf_def, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[ao_handle_offset_inst_wf]
QED

Theorem ao_offset_function_ids_outputs:
  fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
  MAP (\i. i.inst_id) (fn_insts fn0) = MAP (\i. i.inst_id) (fn_insts fn) /\
  MAP (\i. i.inst_outputs) (fn_insts fn0) =
    MAP (\i. i.inst_outputs) (fn_insts fn)
Proof
  strip_tac >> drule ao_offset_function_insts >>
  simp[MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape]
QED

(* ===== Per-instruction properties ===== *)

(* A property of single instructions that the rewrite and the flip keep is kept
   by a visit and by the fold.  Nothing is asked of the ids: an instruction
   that shares an id is rewritten or flipped with it, and P survives that. *)
Theorem ao_transform_insts_supply_every:
  (!i d d1 lbl idx s0 fr s1.
     P i /\ ao_alloc_fresh s0 = (fr,s1) ==>
     EVERY P (ao_transform_inst d ra lbl idx (ao_live_targets d1 targets) fr i)) /\
  (!i d insts flips removes inserts s0 named s1.
     P i /\ EVERY P insts /\
     (ALOOKUP flips i.inst_id <> NONE ==> MEM i insts) /\
     ao_cmp_flip_scan d insts = (flips,removes,inserts) /\
     ao_name_inserts_supply s0 inserts = (named,s1) ==>
     EVERY P (ao_cmp_flip_apply_inst flips removes named i)) /\
  EVERY P (fn_insts fn) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  EVERY P (fn_insts fn')
Proof
  strip_tac >> PairCases_on `p` >> Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)`
  >- gvs[ao_visit_def] >> rename1 `FIND _ _ = SOME i` >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,next)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr i` >>
  `EVERY P out` by (fs[Abbr `out`, Abbr `live`] >> drule venomInstTheory.FIND_MEM >> fs[EVERY_MEM] >> metis_tac[]) >>
  `fn_insts (ao_put p2 out fn) =
     FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) (fn_insts fn))` by
    simp[ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MAP_MAP_o,
         combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
  `EVERY P (fn_insts (ao_put p2 out fn))` by
    (simp[EVERY_FLAT, EVERY_MAP] >> ONCE_REWRITE_TAC[EVERY_MEM] >> rpt strip_tac >> simp[] >> IF_CASES_TAC >> fs[EVERY_MEM]) >>
  Cases_on `~is_comparator i.inst_opcode` >-
    (mp_tac (Q.INST [`g` |-> `fn`, `supply` |-> `s`, `supply'` |-> `next`, `id` |-> `p2`,
       `lbl` |-> `p0`, `idx` |-> `p1`] ao_visit_one_put) >>
      fs[Abbr `out`, Abbr `d`, Abbr `live`] >> strip_tac >> gvs[]) >>
  `ao_cmp_flip_function_supply d next out (ao_put p2 out fn) = (fn',s')` by
    fs[ao_visit_def, LET_THM, Abbr `out`, Abbr `d`, Abbr `live`] >>
  Cases_on `ao_cmp_flip_scan d out` >> PairCases_on `r` >>
  Cases_on `NULL q` >- gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply next r1` >> gvs[ao_cmp_flip_function_supply_def] >>
  simp[NoAsms, ao_cmp_flip_apply_fn_insts, EVERY_FLAT, EVERY_MAP] >> ONCE_REWRITE_TAC[EVERY_MEM] >>
  rpt strip_tac >> rename1 `MEM x (fn_insts (ao_put _ _ _))` >> simp[] >>
  qpat_x_assum `!u d insts flips removes inserts s0 named s1. _ ==> EVERY P (ao_cmp_flip_apply_inst flips removes named u)`
    (qspecl_then [`x`, `d`, `out`, `q`, `r0`, `r1`, `next`, `q'`, `r`] mp_tac) >>
  impl_tac >- (simp[] >> conj_tac >- (gvs[EVERY_MEM] >> res_tac) >>
     Cases_on `ALOOKUP q x.inst_id` >> fs[] >> rename1 `ALOOKUP _ _ = SOME hit` >> PairCases_on `hit` >>
     drule_then assume_tac ALOOKUP_MEM >> drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
     `out = [inst]` by (fs[Abbr `out`] >> metis_tac[ao_transform_inst_comparator_singleton]) >>
     `fr "xor" = fr "not"` by
       (drule ao_alloc_fresh_tags >> disch_then (fn th => mp_tac (Q.SPEC `"xor"` th) >> mp_tac (Q.SPEC `"not"` th)) >> simp[]) >>
     `ao_rewrite_layout i fr out` by metis_tac[ao_transform_inst_layout, markerTheory.Abbrev_def] >>
     `x.inst_id = p2` by (imp_res_tac venomInstTheory.FIND_P >> gvs[ao_rewrite_layout_def]) >>
     qpat_x_assum `MEM x (fn_insts (ao_put _ _ _))` mp_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> rename1 `MEM j (fn_insts fn)` >> Cases_on `j.inst_id = p2` >> fs[]) >> simp[]
QED

Theorem ao_transform_blocks_supply_every:
  (!i d d1 lbl idx s0 fr s1.
     P i /\ ao_alloc_fresh s0 = (fr,s1) ==>
     EVERY P (ao_transform_inst d ra lbl idx (ao_live_targets d1 targets) fr i)) /\
  (!i d insts flips removes inserts s0 named s1.
     P i /\ EVERY P insts /\
     (ALOOKUP flips i.inst_id <> NONE ==> MEM i insts) /\
     ao_cmp_flip_scan d insts = (flips,removes,inserts) /\
     ao_name_inserts_supply s0 inserts = (named,s1) ==>
     EVERY P (ao_cmp_flip_apply_inst flips removes named i)) /\
  EVERY P (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  EVERY P (fn_insts fn')
Proof
  map_every qid_spec_tac [`s`, `fn`, `ps`] >> Induct >> simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_visit ra targets (fn,s) h` >>
  rename1 `ao_visit _ _ _ _ = (g,t)` >> fs[] >>
  `EVERY P (fn_insts g)` by
    (mp_tac (Q.INST [`p` |-> `h`, `fn'` |-> `g`, `s'` |-> `t`] ao_transform_insts_supply_every) >>
     asm_simp_tac bool_ss [] >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  last_x_assum (qspecl_then [`g`, `t`] mp_tac) >> asm_simp_tac bool_ss [] >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def, EVERY_APPEND] >>
  first_x_assum drule_all >> strip_tac >>
  simp[EVERY_MEM] >> metis_tac[ao_transform_inst_unary]
QED
*)
Theorem ao_transform_insts_supply_unary:
  EVERY inst_wf (fn_insts fn) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  EVERY (\out.
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1)) (fn_insts fn')
Proof
  cheat
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_unary:
  EVERY inst_wf bb.bb_instructions /\
  ao_transform_block_supply dfg ra targets s bb = (bb',s') ==>
  EVERY (\out.
    (out.inst_opcode = ISZERO ==>
      LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
    (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1))
    bb'.bb_instructions
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  metis_tac[ao_transform_insts_supply_unary]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  rename1 `ao_transform_blocks_supply dfg ra targets s1 bbs = (tail,s2)` >>
  gvs[Once ao_transform_blocks_supply_def, fn_insts_blocks_def, EVERY_APPEND] >>
  first_x_assum drule_all >> strip_tac >>
  metis_tac[ao_transform_block_supply_unary]
QED
*)
Theorem ao_transform_blocks_supply_unary:
  EVERY inst_wf (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  EVERY (\out.
      (out.inst_opcode = ISZERO ==>
        LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
      (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1)) (fn_insts fn')
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  rpt gen_tac >> strip_tac >>
  `fn_inst_wf fn0` by metis_tac[ao_offset_function_inst_wf] >>
  `EVERY (\bb. EVERY inst_wf bb.bb_instructions) fn0.fn_blocks` by
    (gvs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all ao_transform_blocks_supply_unary >>
  gvs[fn_insts_def]
QED
*)
Theorem ao_main_function_unary:
  !fn fn0 sup mid sup1.
    fn_inst_wf fn /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,sup) (ao_places fn0) = (mid,sup1) ==>
    EVERY (\out.
      (out.inst_opcode = ISZERO ==>
        LENGTH out.inst_operands = 1 /\ LENGTH out.inst_outputs = 1) /\
      (out.inst_opcode = ASSERT ==> LENGTH out.inst_operands = 1)) (fn_insts mid)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  simp[ao_transform_block_supply_def] >> strip_tac >> gvs[]
QED
*)
Theorem ao_transform_block_supply_label:
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  MAP (\bb. bb.bb_label) fn'.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  rename1 `ao_transform_blocks_supply dfg ra targets s1 bbs = (tail,s2)` >>
  gvs[Once ao_transform_blocks_supply_def] >>
  first_x_assum drule >> simp[] >>
  metis_tac[ao_transform_block_supply_label]
QED
*)
Theorem ao_transform_blocks_supply_labels:
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  MAP (\bb. bb.bb_label) fn'.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  cheat
QED

Theorem ao_transform_inst_supply_keys:
  !s fr s1 inst.
    ir_supply_inst_ok s /\ ao_alloc_fresh s = (fr,s1) ==>
    set (MAP (\i. i.inst_id)
      (ao_transform_inst dfg ra lbl idx targets fr inst)) SUBSET
      ({inst.inst_id} UNION
        (set s1.irs_used_inst_ids DIFF set s.irs_used_inst_ids)) /\
    set (FLAT (MAP (\i. i.inst_outputs)
      (ao_transform_inst dfg ra lbl idx targets fr inst))) SUBSET
      (set inst.inst_outputs UNION
        (set s1.irs_used_vars DIFF set s.irs_used_vars))
Proof
  rpt gen_tac >> strip_tac >>
  `fr "not" = fr "inner"` by
    (drule ao_alloc_fresh_tags >> disch_then (qspec_then `"not"` mp_tac) >> simp[]) >>
  `fr "xor" = fr "inner"` by
    (drule ao_alloc_fresh_tags >> disch_then (qspec_then `"xor"` mp_tac) >> simp[]) >>
  `ao_rewrite_layout inst fr
    (ao_transform_inst dfg ra lbl idx targets fr inst)` by
      simp[ao_transform_inst_layout] >>
  drule ao_rewrite_layout_ids >> strip_tac >>
  drule ao_rewrite_layout_outputs >> strip_tac >>
  drule_all ao_alloc_fresh_contract >> strip_tac >>
  gvs[SUBSET_DEF] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def] >>
  drule_all ao_alloc_fresh_contract >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all ao_transform_insts_supply_mono >> strip_tac >>
  drule_all ao_transform_inst_supply_keys >>
  strip_tac >>
  gvs[MAP_APPEND, FLAT_APPEND, SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_insts_supply_keys:
  ir_supply_inst_ok s /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  set (MAP (\i. i.inst_id) (fn_insts fn')) SUBSET
    (set (MAP (\i. i.inst_id) (fn_insts fn)) UNION
      (set s'.irs_used_inst_ids DIFF set s.irs_used_inst_ids)) /\
  set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) SUBSET
    (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) UNION
      (set s'.irs_used_vars DIFF set s.irs_used_vars))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def] >>
  `ir_supply_inst_ok s1 /\
   set s.irs_used_inst_ids SUBSET set s1.irs_used_inst_ids /\
   set s.irs_used_vars SUBSET set s1.irs_used_vars` by
    (drule_all ao_alloc_fresh_contract >> strip_tac >> gvs[SUBSET_DEF]) >>
  `set (MAP (\i. i.inst_id) insts) SUBSET set s1.irs_used_inst_ids /\
   set (FLAT (MAP (\i. i.inst_outputs) insts)) SUBSET set s1.irs_used_vars` by
    (gvs[SUBSET_DEF] >> metis_tac[]) >>
  gvs[ALL_DISTINCT_APPEND] >>
  first_x_assum drule_all >> strip_tac >>
  `MEM h.inst_id s.irs_used_inst_ids /\
   set h.inst_outputs SUBSET set s.irs_used_vars` by
    (gvs[SUBSET_DEF] >> metis_tac[]) >>
  drule_all ao_transform_inst_supply_distinct >> strip_tac >>
  drule_all ao_transform_insts_supply_keys >> strip_tac >>
  drule_all ao_transform_inst_supply_keys >> strip_tac >>
  gvs[SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_insts_supply_distinct:
  ir_supply_inst_ok s /\
  set (MAP (\i. i.inst_id) (fn_insts fn)) SUBSET set s.irs_used_inst_ids /\
  set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) SUBSET set s.irs_used_vars /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn')) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn')))
Proof
  cheat
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_keys:
  ir_supply_inst_ok s /\
  ao_transform_block_supply dfg ra targets s bb = (bb',s') ==>
  set (MAP (\i. i.inst_id) bb'.bb_instructions) SUBSET
    (set (MAP (\i. i.inst_id) bb.bb_instructions) UNION
      (set s'.irs_used_inst_ids DIFF set s.irs_used_inst_ids)) /\
  set (FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions)) SUBSET
    (set (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) UNION
      (set s'.irs_used_vars DIFF set s.irs_used_vars))
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  metis_tac[ao_transform_insts_supply_keys]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_distinct:
  ir_supply_inst_ok s /\
  set (MAP (\i. i.inst_id) bb.bb_instructions) SUBSET set s.irs_used_inst_ids /\
  set (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) SUBSET set s.irs_used_vars /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  ao_transform_block_supply dfg ra targets s bb = (bb',s') ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) bb'.bb_instructions) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb'.bb_instructions))
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  metis_tac[ao_transform_insts_supply_distinct]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  rename1 `ao_transform_blocks_supply dfg ra targets s1 bbs = (tail,s2)` >>
  gvs[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  drule_all ao_transform_block_supply_mono >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all ao_transform_blocks_supply_mono >> strip_tac >>
  drule_all ao_transform_block_supply_keys >> strip_tac >>
  gvs[MAP_APPEND, FLAT_APPEND, SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_blocks_supply_keys:
  ir_supply_inst_ok s /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  set (MAP (\i. i.inst_id) (fn_insts fn')) SUBSET
    (set (MAP (\i. i.inst_id) (fn_insts fn)) UNION
      (set s'.irs_used_inst_ids DIFF set s.irs_used_inst_ids)) /\
  set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn'))) SUBSET
    (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) UNION
      (set s'.irs_used_vars DIFF set s.irs_used_vars))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  rename1 `ao_transform_blocks_supply dfg ra targets s1 bbs = (tail,s2)` >>
  gvs[Once ao_transform_blocks_supply_def, fn_insts_blocks_def,
      MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
  drule_all ao_transform_block_supply_mono >> strip_tac >>
  `set (MAP (\i. i.inst_id) (fn_insts_blocks bbs)) SUBSET set s1.irs_used_inst_ids /\
   set (FLAT (MAP (\i. i.inst_outputs) (fn_insts_blocks bbs))) SUBSET set s1.irs_used_vars` by
    (gvs[SUBSET_DEF] >> metis_tac[]) >>
  first_x_assum drule_all >> strip_tac >>
  drule_all ao_transform_block_supply_distinct >> strip_tac >>
  drule_all ao_transform_blocks_supply_keys >> strip_tac >>
  drule_all ao_transform_block_supply_keys >> strip_tac >>
  gvs[SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_blocks_supply_distinct:
  ir_supply_inst_ok s /\
  set (MAP (\i. i.inst_id) (fn_insts fn)) SUBSET set s.irs_used_inst_ids /\
  set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) SUBSET set s.irs_used_vars /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn')) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn')))
Proof
  cheat
QED

Theorem ao_offset_function_key_contract:
  !fn fn0 sup.
    wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn sup fn /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn0)) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn0))) /\
    set (MAP (\i. i.inst_id) (fn_insts fn0)) SUBSET set sup.irs_used_inst_ids /\
    set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn0))) SUBSET set sup.irs_used_vars
Proof
  rpt gen_tac >> strip_tac >>
  drule ao_offset_function_ids_outputs >> strip_tac >>
  gvs[wf_function_def, wf_ssa_def, ssa_form_def,
      fn_inst_ids_distinct_def, ir_supply_covers_fn_def,
      fn_ir_inst_ids_def, fn_ir_vars_def, list_subset_def,
      fn_insts_def, fn_insts_blocks_inst_ids, block_ir_inst_ids_def,
      SUBSET_DEF, EVERY_MEM] >>
  conj_tac
  >- gvs[lambdify block_ir_inst_ids_def] >>
  metis_tac[fn_insts_blocks_outputs_ir_vars]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  rpt gen_tac >> strip_tac >>
  drule_all ao_offset_function_key_contract >> strip_tac >>
  gvs[fn_insts_def] >>
  metis_tac[ao_transform_blocks_supply_distinct]
QED
*)
Theorem ao_main_function_distinct:
  !fn fn0 sup mid sup1.
    wf_function fn /\ wf_ssa fn /\ ir_supply_inst_ok sup /\
    ir_supply_covers_fn sup fn /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,sup) (ao_places fn0) = (mid,sup1) ==>
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts mid)) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts mid)))
Proof
  cheat
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_main_function_output_support:
  !fn fn0 sup bbs sup1 mid.
    ir_supply_inst_ok sup /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
      (ao_compute_fn_iszero_targets fn0) sup fn0.fn_blocks = (bbs,sup1) /\
    mid = fn0 with fn_blocks := bbs ==>
    set (FLAT (MAP (\i. i.inst_outputs) (fn_insts mid))) SUBSET
      (set (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) UNION
        (set sup1.irs_used_vars DIFF set sup.irs_used_vars))
Proof
  rpt gen_tac >> strip_tac >>
  drule ao_offset_function_ids_outputs >> strip_tac >>
  drule_all ao_transform_blocks_supply_keys >> strip_tac >>
  gvs[fn_insts_def]
QED
*)

Theorem ao_main_function_labels:
  !fn fn0 sup mid sup1.
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,sup) (ao_places fn0) = (mid,sup1) ==>
    fn_labels mid = fn_labels fn /\ fn_entry_label mid = fn_entry_label fn
Proof
  rpt gen_tac >> strip_tac >>
  drule ao_transform_blocks_supply_labels >> strip_tac >>
  `MAP (\bb. bb.bb_label) mid.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks` by
    gvs[MAP_MAP_o, combinTheory.o_DEF] >>
  simp[fn_labels_def, fn_entry_label_def, entry_block_def] >>
  Cases_on `mid.fn_blocks` >> Cases_on `fn.fn_blocks` >> fs[]
QED

Theorem ao_compute_iszero_step_chain_property:
  (!v chain. ALOOKUP targets v = SOME chain ==> EVERY P chain) /\
  (inst.inst_opcode = ISZERO ==>
    EVERY P inst.inst_operands /\ EVERY (P o Var) inst.inst_outputs) ==>
  !v chain. ALOOKUP (ao_compute_iszero_step targets inst) v = SOME chain ==>
    EVERY P chain
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = ISZERO`
  >- (Cases_on `inst.inst_operands`
      >- (gvs[ao_compute_iszero_step_def] >> metis_tac[]) >>
      Cases_on `t`
      >- (Cases_on `inst.inst_outputs`
          >- (gvs[ao_compute_iszero_step_def] >> metis_tac[]) >>
          Cases_on `t`
          >- (Cases_on `h`
              >- (gvs[ao_compute_iszero_step_def, AllCaseEqs(), EVERY_SNOC,
                      combinTheory.o_DEF] >> rpt strip_tac >> gvs[] >> metis_tac[]) 
              >- (Cases_on `ALOOKUP targets s` >>
                  gvs[ao_compute_iszero_step_def, AllCaseEqs(), EVERY_SNOC,
                      combinTheory.o_DEF] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
              gvs[ao_compute_iszero_step_def, AllCaseEqs(), EVERY_SNOC,
                  combinTheory.o_DEF] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
          (gvs[ao_compute_iszero_step_def] >> metis_tac[])) >>
      (Cases_on `inst.inst_outputs`
       >- (gvs[ao_compute_iszero_step_def] >> metis_tac[]) >>
       Cases_on `t` >> gvs[ao_compute_iszero_step_def] >> metis_tac[])) >>
  (gvs[ao_compute_iszero_step_def] >> metis_tac[])
QED

Theorem ao_compute_iszero_fold_chain_property:
  !insts targets.
    (!v chain. ALOOKUP targets v = SOME chain ==> EVERY P chain) /\
    EVERY (\inst. inst.inst_opcode = ISZERO ==>
      EVERY P inst.inst_operands /\ EVERY (P o Var) inst.inst_outputs) insts ==>
    !v chain. ALOOKUP (FOLDL ao_compute_iszero_step targets insts) v = SOME chain ==>
      EVERY P chain
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\tbl. !v chain. ALOOKUP tbl v = SOME chain ==> EVERY P chain`,
    `ao_compute_iszero_step`, `ao_compute_iszero_step`, `insts`, `targets`]
    mp_tac rich_listTheory.FOLDL_CONG_invariant >>
  simp[] >> impl_tac
  >- (conj_tac >- (first_assum ACCEPT_TAC) >> rpt gen_tac >> strip_tac >>
      match_mp_tac ao_compute_iszero_step_chain_property >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  simp[]
QED

(* The live chains are a sublist, so a fact about them is asked of every entry,
   not only of the one ALOOKUP finds. *)
Theorem ao_compute_iszero_targets_member_property:
  EVERY (\inst. inst.inst_opcode = ISZERO ==>
    EVERY P inst.inst_operands /\ EVERY (P o Var) inst.inst_outputs) insts ==>
  !v chain. MEM (v,chain) (ao_compute_iszero_targets insts) ==> EVERY P chain
Proof
  `!xs targets.
      (!v chain. MEM (v,chain) targets ==> EVERY P chain) /\
      EVERY (\i. i.inst_opcode = ISZERO ==>
        EVERY P i.inst_operands /\ EVERY (P o Var) i.inst_outputs) xs ==>
      !v chain. MEM (v,chain) (FOLDL ao_compute_iszero_step targets xs) ==>
        EVERY P chain` suffices_by
    (strip_tac >> first_x_assum (qspecl_then [`insts`,`[]`] mp_tac) >>
     simp[ao_compute_iszero_targets_def]) >>
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `ao_compute_iszero_step targets h` mp_tac) >>
  simp[] >> impl_tac
  >- (simp[ao_compute_iszero_step_def] >> rpt (CASE_TAC >> gvs[]) >>
      rpt strip_tac >> gvs[EVERY_SNOC, combinTheory.o_DEF] >> metis_tac[ALOOKUP_MEM]) >>
  simp[]
QED

Theorem ao_compute_iszero_targets_chain_property:
  EVERY (\inst. inst.inst_opcode = ISZERO ==>
    EVERY P inst.inst_operands /\ EVERY (P o Var) inst.inst_outputs) insts ==>
  !v chain. ALOOKUP (ao_compute_iszero_targets insts) v = SOME chain ==>
    EVERY P chain
Proof
  strip_tac >> drule ao_compute_iszero_targets_member_property >>
  metis_tac[ALOOKUP_MEM]
QED

Theorem ao_compute_iszero_targets_support:
  EVERY (\inst. set (inst_ir_vars inst) SUBSET V) insts ==>
  !v chain op. ALOOKUP (ao_compute_iszero_targets insts) v = SOME chain /\
    MEM op chain ==> set (venomInst$operand_vars [op]) SUBSET V
Proof
  strip_tac >>
  `EVERY (\inst. inst.inst_opcode = ISZERO ==>
     EVERY (\op. set (venomInst$operand_vars [op]) SUBSET V) inst.inst_operands /\
     EVERY ((\op. set (venomInst$operand_vars [op]) SUBSET V) o Var)
       inst.inst_outputs) insts` by
    (gvs[EVERY_MEM] >> gen_tac >> strip_tac >>
     `set inst.inst_outputs SUBSET V /\ set (inst_uses inst) SUBSET V` by
       (gvs[inst_ir_vars_def, SUBSET_DEF] >> metis_tac[]) >>
     strip_tac >> conj_tac
     >- (qpat_x_assum `set (inst_uses _) SUBSET _` mp_tac >>
         rewrite_tac[inst_uses_def] >>
         pure_once_rewrite_tac[ao_operand_support] >> simp[EVERY_MEM]) >>
     gvs[EVERY_MEM, combinTheory.o_DEF, venomInstTheory.operand_vars_def,
         venomInstTheory.operand_var_def, SUBSET_DEF]) >>
  drule ao_compute_iszero_targets_member_property >>
  simp[EVERY_MEM] >> metis_tac[ALOOKUP_MEM]
QED

Theorem ao_transform_inst_supply_vars:
  !s fr s1 inst.
    ir_supply_inst_ok s /\ ao_alloc_fresh s = (fr,s1) /\
    set (inst_ir_vars inst) SUBSET set s.irs_used_vars /\
    (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
      set (venomInst$operand_vars [op]) SUBSET set s.irs_used_vars) ==>
    EVERY (\out. set (inst_ir_vars out) SUBSET set s1.irs_used_vars)
      (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  rpt gen_tac >> strip_tac >>
  `fr "not" = fr "inner" /\ fr "xor" = fr "inner"` by
    (conj_tac
     >- (drule ao_alloc_fresh_tags >> disch_then (qspec_then `"not"` mp_tac) >> simp[]) >>
     drule ao_alloc_fresh_tags >> disch_then (qspec_then `"xor"` mp_tac) >> simp[]) >>
  `set (inst_uses inst) SUBSET set s.irs_used_vars /\
   set inst.inst_outputs SUBSET set s.irs_used_vars` by
    gvs[inst_ir_vars_def, SUBSET_DEF] >>
  drule_all ao_transform_inst_supply_keys >> strip_tac >>
  `!out. MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) ==>
    set (inst_uses out) SUBSET
      (set s.irs_used_vars UNION {SND (fr "not"); SND (fr "iz")})` by
    (match_mp_tac ao_transform_inst_support >> simp[] >> metis_tac[]) >>
  drule_all ao_alloc_fresh_contract >> strip_tac >>
  gvs[EVERY_MEM, inst_ir_vars_def, SUBSET_DEF, MEM_FLAT, MEM_MAP] >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def, EVERY_APPEND] >>
  `ir_supply_inst_ok s1 /\ set s.irs_used_vars SUBSET set s1.irs_used_vars` by
    (drule_all ao_alloc_fresh_contract >> strip_tac >> gvs[SUBSET_DEF]) >>
  `EVERY (\inst. set (inst_ir_vars inst) SUBSET set s1.irs_used_vars) insts /\
   (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
      set (venomInst$operand_vars [op]) SUBSET set s1.irs_used_vars)` by
    (gvs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  first_x_assum drule_all >> strip_tac >>
  drule_all ao_transform_inst_supply_vars >> strip_tac >>
  drule_all ao_transform_insts_supply_mono >> strip_tac >>
  gvs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_insts_supply_vars:
  ir_supply_inst_ok s /\
  EVERY (\inst. set (inst_ir_vars inst) SUBSET set s.irs_used_vars) (fn_insts fn) /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
      set (venomInst$operand_vars [op]) SUBSET set s.irs_used_vars) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  EVERY (\out. set (inst_ir_vars out) SUBSET set s'.irs_used_vars) (fn_insts fn')
Proof
  cheat
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_vars:
  ir_supply_inst_ok s /\
  EVERY (\inst. set (inst_ir_vars inst) SUBSET set s.irs_used_vars) bb.bb_instructions /\
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
    set (venomInst$operand_vars [op]) SUBSET set s.irs_used_vars) /\
  ao_transform_block_supply dfg ra targets s bb = (bb',s') ==>
  EVERY (\out. set (inst_ir_vars out) SUBSET set s'.irs_used_vars) bb'.bb_instructions
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  metis_tac[ao_transform_insts_supply_vars]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  rename1 `ao_transform_blocks_supply dfg ra targets s1 bbs = (tail,s2)` >>
  gvs[Once ao_transform_blocks_supply_def, fn_insts_blocks_def, EVERY_APPEND] >>
  drule_all ao_transform_block_supply_mono >> strip_tac >>
  `EVERY (\inst. set (inst_ir_vars inst) SUBSET set s1.irs_used_vars)
     (fn_insts_blocks bbs) /\
   (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
      set (venomInst$operand_vars [op]) SUBSET set s1.irs_used_vars)` by
    (gvs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  first_x_assum drule_all >> strip_tac >>
  drule_all ao_transform_block_supply_vars >> strip_tac >>
  drule_all ao_transform_blocks_supply_mono >> strip_tac >>
  gvs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_blocks_supply_vars:
  ir_supply_inst_ok s /\
  EVERY (\inst. set (inst_ir_vars inst) SUBSET set s.irs_used_vars) (fn_insts fn) /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
      set (venomInst$operand_vars [op]) SUBSET set s.irs_used_vars) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  EVERY (\out. set (inst_ir_vars out) SUBSET set s'.irs_used_vars) (fn_insts fn')
Proof
  cheat
QED

Theorem ao_offset_function_vars:
  !fn fn0 sup.
    ir_supply_covers_fn sup fn /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
    EVERY (\inst. set (inst_ir_vars inst) SUBSET set sup.irs_used_vars) (fn_insts fn0)
Proof
  rpt gen_tac >> strip_tac >>
  drule ao_offset_function_insts >> strip_tac >>
  gvs[EVERY_MEM, MEM_MAP, ir_supply_covers_fn_def, list_subset_def,
      fn_ir_vars_def, fn_insts_def] >>
  rpt strip_tac >> gvs[inst_ir_vars_def, ao_handle_offset_inst_shape, SUBSET_DEF] >>
  rpt strip_tac >>
  qpat_x_assum `!x. MEM x (FLAT (MAP block_ir_vars _)) ==> _` irule >>
  gvs[unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
      MEM_FLAT, MEM_MAP, block_ir_vars_def, inst_ir_vars_def] >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[inst_ir_vars_def, MEM_APPEND]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `ir_supply_inst_ok supply` >>
  drule_all ao_offset_function_vars >> strip_tac >>
  drule ao_compute_iszero_targets_support >> strip_tac >>
  `!v chain op. ALOOKUP (ao_compute_fn_iszero_targets fn0) v = SOME chain /\
    MEM op chain ==> set (venomInst$operand_vars [op]) SUBSET set supply.irs_used_vars` by
    (rewrite_tac[ao_compute_fn_iszero_targets_def] >> metis_tac[]) >>
  gvs[fn_insts_def] >>
  drule_all ao_transform_blocks_supply_vars >> simp[]
QED
*)
Theorem ao_main_function_vars:
  !fn fn0 sup mid sup1.
    ir_supply_inst_ok sup /\ ir_supply_covers_fn sup fn /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,sup) (ao_places fn0) = (mid,sup1) ==>
    EVERY (\inst. set (inst_ir_vars inst) SUBSET set sup1.irs_used_vars) (fn_insts mid)
Proof
  cheat
QED

Theorem ao_compute_iszero_targets_no_labels:
  EVERY o2_label_positions_ok insts ==>
  !v chain op. ALOOKUP (ao_compute_iszero_targets insts) v = SOME chain /\
    MEM op chain ==> ~is_label_operand op
Proof
  strip_tac >>
  `EVERY (\inst. inst.inst_opcode = ISZERO ==>
     EVERY (\op. ~is_label_operand op) inst.inst_operands /\
     EVERY ((\op. ~is_label_operand op) o Var) inst.inst_outputs) insts` by
    (gvs[EVERY_MEM, combinTheory.o_DEF,
         stackPlanTypesTheory.is_label_operand_def] >> rpt strip_tac >>
     `o2_label_positions_ok inst` by metis_tac[] >>
     qpat_x_assum `!e. MEM e insts ==> o2_label_positions_ok e` kall_tac >>
     qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
     simp[Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def] >>
     rpt (CASE_TAC >> gvs[]) >>
     simp[EXISTS_MEM, combinTheory.o_DEF] >>
     metis_tac[]) >>
  drule ao_compute_iszero_targets_member_property >>
  simp[EVERY_MEM] >> metis_tac[ALOOKUP_MEM]
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_noncontrol:
  !insts s idx outs s'.
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI) insts /\
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI) outs
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  gvs[Once ao_transform_insts_supply_def, EVERY_APPEND] >>
  metis_tac[ao_transform_inst_noncontrol]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_nonempty:
  !insts s idx outs s'.
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
    (outs = [] <=> insts = [])
Proof
  Cases >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) t` >>
  simp[Once ao_transform_insts_supply_def] >>
  metis_tac[ao_transform_inst_nonempty]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_last:
  !insts s idx outs s'.
    insts <> [] /\
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
    is_terminator (LAST outs).inst_opcode =
      is_terminator (LAST insts).inst_opcode /\
    ((LAST outs).inst_opcode = PHI <=> (LAST insts).inst_opcode = PHI)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def] >>
  Cases_on `insts = []`
  >- (gvs[] >> fs[ao_transform_insts_supply_def] >>
      metis_tac[ao_transform_inst_control]) >>
  `tail <> []` by metis_tac[ao_transform_insts_supply_nonempty] >>
  `ao_transform_inst dfg ra lbl idx targets fr h <> []` by
    metis_tac[ao_transform_inst_nonempty] >>
  simp[rich_listTheory.LAST_APPEND_NOT_NIL, LAST_DEF] >>
  first_x_assum drule_all >> simp[]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_successors:
  !insts s idx outs s'.
    insts <> [] /\
    (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
       ~is_label_operand op) /\
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
    get_successors (LAST outs) = get_successors (LAST insts)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def] >>
  Cases_on `insts = []`
  >- (gvs[] >> fs[ao_transform_insts_supply_def] >>
      metis_tac[ao_transform_inst_successors]) >>
  `tail <> []` by metis_tac[ao_transform_insts_supply_nonempty] >>
  simp[rich_listTheory.LAST_APPEND_NOT_NIL, LAST_DEF] >>
  first_x_assum drule_all >> simp[]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_last:
  bb.bb_instructions <> [] /\
  ao_transform_block_supply dfg ra targets s bb = (bb',s') ==>
  bb'.bb_instructions <> [] /\
  is_terminator (LAST bb'.bb_instructions).inst_opcode =
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
  ((LAST bb'.bb_instructions).inst_opcode = PHI <=>
    (LAST bb.bb_instructions).inst_opcode = PHI)
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  metis_tac[ao_transform_insts_supply_nonempty, ao_transform_insts_supply_last]
QED
*)

Theorem ao_transform_inst_phis:
  FILTER (\i. i.inst_opcode = PHI)
    (ao_transform_inst dfg ra lbl idx targets fr inst) =
  if inst.inst_opcode = PHI then [ao_resolve_iszero_inst targets inst] else []
Proof
  Cases_on `is_terminator inst.inst_opcode \/ inst.inst_opcode = PHI`
  >- (gvs[] >> simp[ao_transform_inst_control_owner,
        ao_resolve_iszero_inst_fields]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI)
      (ao_transform_inst dfg ra lbl idx targets fr inst)` by
    metis_tac[ao_transform_inst_noncontrol] >>
  gvs[EVERY_MEM, FILTER_EQ_NIL] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  gvs[Once ao_transform_insts_supply_def, FILTER_APPEND_DISTRIB] >>
  first_x_assum drule_all >>
  simp[ao_transform_inst_phis] >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[]
QED
*)
Theorem ao_transform_insts_supply_phis:
  fn_inst_ids_distinct fn /\
  ao_visit ra targets (fn,s) (lbl,idx,id) = (fn',s') ==>
  FILTER (\i. i.inst_opcode = PHI) (fn_insts fn') =
    MAP (\i. if i.inst_id = id then
               ao_resolve_iszero_inst
                 (ao_live_targets (dfg_build_function fn) targets) i
             else i)
      (FILTER (\i. i.inst_opcode = PHI) (fn_insts fn))
Proof
  cheat
QED

Theorem ao_transform_inst_not_terminator:
  ~is_terminator inst.inst_opcode ==>
  EVERY (\i. ~is_terminator i.inst_opcode)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  strip_tac >> Cases_on `inst.inst_opcode = PHI`
  >- simp[ao_transform_inst_control_owner, ao_resolve_iszero_inst_fields,
          is_terminator_def] >>
  drule_all ao_transform_inst_noncontrol >> simp[EVERY_MEM] >> metis_tac[]
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_front:
  !insts s idx outs s'.
    EVERY (\i. ~is_terminator i.inst_opcode) (FRONT insts) /\
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
    EVERY (\i. ~is_terminator i.inst_opcode) (FRONT outs)
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gvs[Once ao_transform_insts_supply_def] >>
  Cases_on `insts = []`
  >- (gvs[] >> fs[ao_transform_insts_supply_def] >>
      qspec_then `h` mp_tac (Q.GEN `inst` (cj 1 ao_transform_inst_control)) >>
      simp[EVERY_MEM]) >>
  `tail <> []` by metis_tac[ao_transform_insts_supply_nonempty] >>
  gvs[FRONT_DEF, rich_listTheory.FRONT_APPEND_NOT_NIL, EVERY_APPEND] >>
  metis_tac[ao_transform_inst_not_terminator]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  gvs[Once ao_transform_insts_supply_def] >>
  first_x_assum drule_all >> strip_tac >>
  drule ao_transform_inst_labels >> strip_tac >>
  gvs[SUBSET_DEF, MEM_FLAT, MEM_MAP] >> metis_tac[]
QED
*)
Theorem ao_transform_insts_supply_labels:
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~is_label_operand op) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  set (FLAT (MAP inst_ir_labels (fn_insts fn'))) SUBSET
    set (FLAT (MAP inst_ir_labels (fn_insts fn)))
Proof
  cheat
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_block_supply_labels:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~is_label_operand op) /\
  ao_transform_block_supply dfg ra targets s bb = (bb',s') ==>
  set (block_ir_labels bb') SUBSET set (block_ir_labels bb)
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  drule_all ao_transform_insts_supply_labels >>
  simp[block_ir_labels_def, SUBSET_DEF] >> metis_tac[]
QED
*)

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[Once ao_transform_blocks_supply_def] >>
  first_x_assum drule_all >> strip_tac >>
  drule_all ao_transform_block_supply_labels >>
  fs[SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_transform_blocks_supply_label_support:
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~is_label_operand op) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  set (FLAT (MAP block_ir_labels fn'.fn_blocks)) SUBSET
    set (FLAT (MAP block_ir_labels fn.fn_blocks))
Proof
  cheat
QED

Theorem ao_handle_offset_label_positions:
  o2_label_positions_ok inst ==> o2_label_positions_ok (ao_handle_offset_inst inst)
Proof
  Cases_on `inst.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t'` >> simp[] >>
  strip_tac >>
  rename1 `inst.inst_operands = [Label label; Lit delta]` >>
  `label = "code_end"` by
    (qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
     simp[Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def, is_label_operand_def]) >>
  simp[Once o2_label_positions_ok_def]
QED

Theorem ao_offset_function_label_list:
  fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
  fn_ir_labels fn0 = fn_ir_labels fn
Proof
  strip_tac >>
  gvs[fn_ir_labels_def, block_ir_labels_def, MAP_MAP_o, combinTheory.o_DEF,
      ao_handle_offset_inst_labels] >>
  simp[lambdify block_ir_labels_def, ETA_THM]
QED

Theorem ao_offset_function_label_contract:
  !fn fn0.
    EVERY o2_label_positions_ok (fn_insts fn) /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
    EVERY o2_label_positions_ok (fn_insts fn0) /\
    fn_ir_labels fn0 = fn_ir_labels fn
Proof
  rpt gen_tac >> strip_tac >>
  drule ao_offset_function_insts >> strip_tac >> conj_tac
  >- (gvs[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP] >>
      metis_tac[ao_handle_offset_label_positions]) >>
  drule ao_offset_function_label_list >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  rpt gen_tac >> strip_tac >>
  drule_all ao_offset_function_label_contract >>
  disch_then (assume_tac o CONJUNCT1) >>
  drule ao_offset_function_label_list >> strip_tac >>
  drule ao_compute_iszero_targets_no_labels >> strip_tac >>
  `!v chain op. ALOOKUP (ao_compute_fn_iszero_targets fn0) v = SOME chain /\
    MEM op chain ==> ~is_label_operand op` by
    (rewrite_tac[ao_compute_fn_iszero_targets_def] >> metis_tac[]) >>
  drule_all ao_transform_blocks_supply_label_support >> strip_tac >>
  gvs[fn_ir_labels_def, SUBSET_DEF] >> metis_tac[]
QED
*)
Theorem ao_main_function_label_support:
  !fn fn0 supply mid supply1.
    EVERY o2_label_positions_ok (fn_insts fn) /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,supply) (ao_places fn0) = (mid,supply1) ==>
    set (fn_ir_labels mid) SUBSET set (fn_ir_labels fn)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  rpt gen_tac >> strip_tac >>
  drule_all ao_main_function_vars >> strip_tac >>
  drule_all ao_main_function_label_support >> strip_tac >>
  drule_all ao_transform_blocks_supply_mono >> strip_tac >>
  drule_all ao_transform_blocks_supply_keys >> strip_tac >>
  drule ao_offset_function_ids_outputs >> strip_tac >>
  `set (fn_ir_inst_ids mid) SUBSET set supply1.irs_used_inst_ids` by
    (gvs[fn_ir_inst_ids_def, fn_insts_def, fn_insts_blocks_inst_ids,
       ir_supply_covers_fn_def, list_subset_def, SUBSET_DEF, EVERY_MEM] >>
     gvs[lambdify block_ir_inst_ids_def] >> metis_tac[]) >>
  gvs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, SUBSET_DEF,
      ir_supply_inst_ok_def] >>
  qpat_x_assum `!inst. MEM inst (fn_insts _) ==> _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
       fn_ir_vars_def, block_ir_vars_def, MEM_FLAT, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP] >> metis_tac[]
QED
*)
Theorem ao_main_function_coverage:
  !fn fn0 supply mid supply1.
    ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,supply) (ao_places fn0) = (mid,supply1) ==>
    ir_supply_inst_ok supply1 /\ ir_supply_covers_fn supply1 mid
Proof
  cheat
QED

Theorem ao_prefix_order_cons[local]:
  (!i j. i < j /\ j < LENGTH (h::xs) /\ P (EL j (h::xs)) ==>
     P (EL i (h::xs))) <=>
  ((!i j. i < j /\ j < LENGTH xs /\ P (EL j xs) ==> P (EL i xs)) /\
   (P h \/ EVERY (\x. ~P x) xs))
Proof
  eq_tac
  >- (strip_tac >> conj_tac
      >- (rpt strip_tac >>
          first_x_assum (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[]) >>
      Cases_on `P h` >> simp[EVERY_EL] >> rpt strip_tac >>
      first_x_assum (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[]) >>
  strip_tac >> rpt gen_tac >>
  Cases_on `i` >> Cases_on `j` >> simp[] >>
  rpt strip_tac >> gvs[EVERY_EL] >> metis_tac[]
QED

Theorem ao_prefix_order_split:
  !xs.
  (!i j. i < j /\ j < LENGTH xs /\ P (EL j xs) ==> P (EL i xs)) <=>
  (?ps rest. xs = ps ++ rest /\ EVERY P ps /\ EVERY (\x. ~P x) rest)
Proof
  Induct >- simp[] >> gen_tac >>
  rewrite_tac[ao_prefix_order_cons] >>
  Cases_on `P h` >> simp[] >> eq_tac
  >- (strip_tac >> gvs[] >> qexistsl [`h::ps`,`rest`] >> simp[]) 
  >- (strip_tac >> Cases_on `ps` >> gvs[] >> metis_tac[]) 
  >- (strip_tac >> qexistsl [`[]`,`h::xs`] >> simp[]) >>
  strip_tac >> Cases_on `ps` >> gvs[] >>
  qexistsl [`[]`,`xs`] >> simp[]
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_no_phis:
  EVERY (\i. i.inst_opcode <> PHI) insts /\
  ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
  EVERY (\i. i.inst_opcode <> PHI) outs
Proof
  strip_tac >> drule ao_transform_insts_supply_phis >>
  gvs[GSYM FILTER_EQ_NIL]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Theorem ao_transform_insts_supply_phi_prefix:
  !insts s idx outs s'.
    (!i j. i < j /\ j < LENGTH insts /\ (EL j insts).inst_opcode = PHI ==>
       (EL i insts).inst_opcode = PHI) /\
    ao_transform_insts_supply dfg ra lbl targets s idx insts = (outs,s') ==>
    (!i j. i < j /\ j < LENGTH outs /\ (EL j outs).inst_opcode = PHI ==>
       (EL i outs).inst_opcode = PHI)
Proof
  Induct >- simp[ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  gnvs[ao_prefix_order_cons] >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts = (tail,s2)` >>
  gnvs[Once ao_transform_insts_supply_def, Excl "LENGTH_APPEND"] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`ao_transform_inst dfg ra lbl idx targets fr h =
         [ao_resolve_iszero_inst targets h]` by
        (irule ao_transform_inst_control_owner >> simp[]) >>
      gvs[] >>
      qpat_x_assum `!s idx outs s'. _` (qspecl_then [`s1`,`SUC idx`,`tail`,`s'`] mp_tac) >>
      simp[] >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      rpt gen_tac >> Cases_on `i` >> Cases_on `j` >>
      simp[ao_resolve_iszero_inst_fields, GSYM arithmeticTheory.ADD1] >> metis_tac[]) >>
  gvs[] >>
  `EVERY (\i. i.inst_opcode <> PHI) (h::insts)` by simp[] >>
  `EVERY (\i. i.inst_opcode <> PHI)
      (ao_transform_inst dfg ra lbl idx targets fr h ++ tail)` by
    (`ao_transform_insts_supply dfg ra lbl targets s idx (h::insts) =
        (ao_transform_inst dfg ra lbl idx targets fr h ++ tail,s')` by
       simp[Once ao_transform_insts_supply_def] >>
     metis_tac[ao_transform_insts_supply_no_phis]) >>
  qpat_x_assum `EVERY _ (_ ++ _)` mp_tac >>
  rpt (pop_assum kall_tac) >>
  pure_rewrite_tac[EVERY_EL] >> simp[] >> metis_tac[]
QED
*)

Theorem ao_last_only_front:
  !xs.
    (!i. i < LENGTH xs /\ P (EL i xs) ==> i = PRE (LENGTH xs)) <=>
    EVERY (\x. ~P x) (FRONT xs)
Proof
  Induct >- simp[] >> gen_tac >> Cases_on `xs = []`
  >- (gvs[] >> simp[FRONT_DEF]) >>
  simp[FRONT_DEF] >>
  eq_tac
  >- (strip_tac >> conj_tac
      >- (first_x_assum (qspec_then `0` mp_tac) >> simp[] >>
          Cases_on `xs` >> gvs[]) >>
      first_x_assum (irule o iffLR) >> rpt strip_tac >>
      first_x_assum (qspec_then `SUC i` mp_tac) >>
      Cases_on `xs` >> gvs[]) >>
  strip_tac >> gen_tac >> Cases_on `i` >> simp[] >>
  first_x_assum (mp_tac o iffRL) >> simp[] >>
  Cases_on `xs` >> gvs[] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  drule_all ao_transform_block_supply_last >> strip_tac >>
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def, bb_well_formed_def] >>
  gvs[ao_last_only_front] >>
  conj_tac >- metis_tac[ao_transform_insts_supply_front] >>
  metis_tac[ao_transform_insts_supply_phi_prefix]
QED
*)
Theorem ao_transform_block_supply_well_formed:
  fn_inst_ids_distinct fn /\
  EVERY bb_well_formed fn.fn_blocks /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  EVERY bb_well_formed fn'.fn_blocks
Proof
  cheat
QED

Theorem ao_offset_block_well_formed:
  bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions)
Proof
  simp[bb_well_formed_def, LAST_MAP, ao_handle_offset_inst_shape, EL_MAP] >>
  rpt strip_tac >> gvs[EL_MAP, ao_handle_offset_inst_shape] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[Once ao_transform_blocks_supply_def] >>
  metis_tac[ao_transform_block_supply_well_formed]
QED
*)
Theorem ao_transform_blocks_supply_well_formed:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  EVERY bb_well_formed fn.fn_blocks /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  EVERY bb_well_formed fn'.fn_blocks
Proof
  cheat
QED

Theorem ao_offset_inst_successors:
  get_successors (ao_handle_offset_inst inst) = get_successors inst
Proof
  Cases_on `inst.inst_opcode = ADD` >>
  simp[ao_handle_offset_inst_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >>
  Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[] >>
  Cases_on `t'` >> simp[get_successors_def, is_terminator_def]
QED

Theorem ao_offset_block_successors:
  bb_succs (bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) = bb_succs bb
Proof
  Cases_on `bb.bb_instructions` >>
  simp[bb_succs_def, LAST_DEF, LAST_MAP, ao_offset_inst_successors] >>
  Cases_on `t = []` >> simp[LAST_MAP, ao_offset_inst_successors]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  drule ao_transform_insts_supply_nonempty >> strip_tac >>
  Cases_on `bb.bb_instructions = []` >> gvs[bb_succs_def] >>
  drule_all ao_transform_insts_supply_successors >> strip_tac >>
  Cases_on `q` >> Cases_on `bb.bb_instructions` >> gvs[]
QED
*)
Theorem ao_transform_block_supply_successors:
  fn_inst_ids_distinct fn /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~is_label_operand op) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[Once ao_transform_blocks_supply_def] >>
  metis_tac[ao_transform_block_supply_successors, ao_transform_block_supply_label]
QED
*)
Theorem ao_transform_blocks_supply_successors:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~is_label_operand op) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  cheat
QED

Theorem ao_main_function_successors:
  !fn fn0 sup mid sup1.
    fn_inst_ids_distinct fn /\
    EVERY (\i. i.inst_id < sup.irs_next_inst) (fn_insts fn) /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,sup) (ao_places fn0) = (mid,sup1) ==>
    MAP (\bb. (bb.bb_label,bb_succs bb)) mid.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  map_every qx_gen_tac [`fn`, `fn0`, `s0`, `mid`, `s1`] >> strip_tac >>
  drule ao_offset_function_ids_outputs >> strip_tac >>
  `fn_inst_ids_distinct fn0` by fs[ao_fn_inst_ids_distinct_alt] >>
  `EVERY (\i. i.inst_id < s0.irs_next_inst) (fn_insts fn0)` by
    (qpat_x_assum `MAP _ (fn_insts fn0) = _`
       (mp_tac o AP_TERM ``EVERY (\id. id < s0.irs_next_inst)``) >>
     simp[EVERY_MAP, combinTheory.o_DEF]) >>
  drule_all ao_offset_function_label_contract >>
  disch_then (assume_tac o cj 1) >>
  `!v chain op. MEM (v,chain) (ao_compute_fn_iszero_targets fn0) /\ MEM op chain ==>
    ~is_label_operand op` by
    (simp[ao_compute_fn_iszero_targets_def] >>
     mp_tac (Q.INST [`P` |-> `\op. ~is_label_operand op`, `insts` |-> `fn_insts fn0`]
       ao_compute_iszero_targets_member_property) >>
     impl_tac
     >- (simp[EVERY_MEM, combinTheory.o_DEF, is_label_operand_def] >> rpt strip_tac >>
         rename1 `inst.inst_opcode = ISZERO` >>
         `o2_label_positions_ok inst` by metis_tac[EVERY_MEM] >>
         qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
         simp[Once o2_label_positions_ok_def] >>
         simp[Once label_positions_ok_def] >>
         rpt (CASE_TAC >> gvs[]) >>
         simp[EXISTS_MEM, combinTheory.o_DEF] >> metis_tac[]) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all ao_transform_blocks_supply_successors >> strip_tac >>
  gvs[MAP_MAP_o, combinTheory.o_DEF, ao_offset_block_successors]
QED

(* TO DELETE - it is stated over a removed definition.
Theorem ao_main_function_well_formed:
  !fn fn0 sup bbs sup1 mid.
    wf_function fn /\ wf_ssa fn /\ ir_supply_inst_ok sup /\
    ir_supply_covers_fn sup fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
      (ao_compute_fn_iszero_targets fn0) sup fn0.fn_blocks = (bbs,sup1) /\
    mid = fn0 with fn_blocks := bbs ==>
    wf_function mid
Proof
  rpt gen_tac >> strip_tac >>
  drule_all ao_main_function_distinct >> strip_tac >>
  drule_all ao_main_function_labels >> strip_tac >>
  drule_all ao_main_function_successors >> strip_tac >>
  `EVERY bb_well_formed fn0.fn_blocks` by
    (gvs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >>
     irule ao_offset_block_well_formed >> fs[wf_function_def]) >>
  drule_all ao_transform_blocks_supply_well_formed >> strip_tac >>
  `fn_succs_closed mid` by
    (fs[fn_succs_closed_def] >> rpt strip_tac >>
     `MEM (bb.bb_label,bb_succs bb)
       (MAP (\bb. (bb.bb_label,bb_succs bb)) mid.fn_blocks)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     `MEM (bb.bb_label,bb_succs bb)
       (MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks)` by gvs[] >>
     qpat_x_assum `MEM _ (MAP _ fn.fn_blocks)` mp_tac >>
     simp[MEM_MAP] >> strip_tac >> gvs[] >>
     metis_tac[wf_function_def, fn_succs_closed_def]) >>
  gvs[wf_function_def, fn_inst_ids_distinct_def, fn_insts_def,
      MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF, EVERY_MEM] >>
  conj_tac
  >- (gvs[fn_has_entry_def, fn_labels_def] >>
      Cases_on `bbs` >> gvs[]) >>
  gvs[fn_insts_blocks_inst_ids, lambdify block_ir_inst_ids_def]
QED
*)
