Theory o2RowAlgebraicFmp
Ancestors
  o1PassContract o2PassContract venomPassDispatcher venomInst venomWf
  algebraicOptDefs algebraicOptChainProofs algebraicOptWfProofs
  algebraicOptSupplyProofs algebraicOptShapeProofs algebraicOptCmpCoherenceProofs
  algebraicOptSsaProofs fmpRestoreCheck fmpRestoreEraseProps fmpStepBridge
  venomFnScheduleRunnerProps venomWfProps venomFnInstsProofs
  o2RowPreFmp passSharedDefs alist pair rich_list list sum

Overload fmp_cell[local] = ``\i.
  if i.inst_opcode = DALLOCA then [INR i.inst_outputs] else
  if pre_fmp_opcode i.inst_opcode then [] else [INL i]``

Overload fmp_cells[local] = ``\xs. FLAT (MAP fmp_cell xs)``

Triviality ao_offset_fmp_cell:
  fmp_cell (ao_handle_offset_inst i) = fmp_cell i
Proof
  Cases_on `i.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  rpt CASE_TAC >> gvs[pre_fmp_opcode_def]
QED

Triviality ao_comparator_fmp_op:
  is_comparator op ==> pre_fmp_opcode op /\ op <> DALLOCA /\
      pre_fmp_opcode (flip_comparison_opcode op) /\ flip_comparison_opcode op <> DALLOCA
Proof
  simp[is_comparator_def] >> rpt strip_tac >>
  gvs[pre_fmp_opcode_def, flip_comparison_opcode_def]
QED

Triviality ao_post_flip_fmp_cell:
  fmp_cell (ao_post_flip_inst i) = fmp_cell i /\
  fmp_cell (ao_post_flip_cmp_inst i) = fmp_cell i
Proof
  simp[ao_post_flip_inst_def, ao_post_flip_cmp_inst_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `~is_lit_op h /\ is_lit_op h'` >> simp[] >>
  Cases_on `is_comparator i.inst_opcode` >> simp[ao_comparator_fmp_op] >>
  Cases_on `i.inst_opcode = ADD \/ i.inst_opcode = MUL \/ i.inst_opcode = AND \/
            i.inst_opcode = OR \/ i.inst_opcode = XOR \/ i.inst_opcode = EQ` >>
  gvs[pre_fmp_opcode_def, is_comparator_def]
QED

Triviality ao_post_flip_result_fmp_cells:
  !xs. fmp_cells (ao_post_flip_result xs) = fmp_cells xs
Proof
  recInduct ao_post_flip_result_ind >> simp[ao_post_flip_result_def, ao_post_flip_fmp_cell]
QED

Triviality ao_peephole_fmp_cells:
  fmp_cells (ao_peephole_inst dfg ra lbl idx fr i) = fmp_cell i
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[pre_fmp_opcode_def] >> rpt (pairarg_tac >> gvs[]) >>
  simp[ao_opt_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[pre_fmp_opcode_def] >>
  Cases_on `t` >> simp[pre_fmp_opcode_def] >>
  Cases_on `t'` >> simp[pre_fmp_opcode_def] >>
  IF_CASES_TAC >> simp[pre_fmp_opcode_def] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
      (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> fs[pre_fmp_opcode_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "iz"` >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >> gvs[pre_fmp_opcode_def, is_comparator_def]
QED

Triviality ao_main_fmp_cells:
  fmp_cells (ao_transform_inst dfg ra lbl idx targets fr i) =
  fmp_cell (ao_resolve_iszero_inst targets i)
Proof
  simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  Cases_on `i0.inst_outputs = []` >> simp[] >>
  Cases_on `i0.inst_opcode = ASSIGN \/ i0.inst_opcode = PHI \/ i0.inst_opcode = PARAM` >> simp[] >>
  Cases_on `ao_opt_producer dfg i0` >>
  simp[ao_post_flip_result_fmp_cells, ao_peephole_fmp_cells]
  >- (simp[ao_pre_flip_inst_def] >>
      Cases_on `i0.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
      Cases_on `is_lit_op h /\ ~is_lit_op h'` >> simp[] >>
      Cases_on `is_comparator i0.inst_opcode` >> simp[ao_comparator_fmp_op] >>
      Cases_on `i0.inst_opcode = ADD \/ i0.inst_opcode = MUL \/ i0.inst_opcode = AND \/
                i0.inst_opcode = OR \/ i0.inst_opcode = XOR \/ i0.inst_opcode = EQ` >>
      gvs[pre_fmp_opcode_def, is_comparator_def, flip_comparison_opcode_def]) >>
  gvs[ao_opt_producer_def, AllCaseEqs(), pre_fmp_opcode_def]
QED

Triviality ao_alloca_no_chain:
  FILTER (\d. MEM v d.inst_outputs) xs = [alloc] /\ alloc.inst_opcode = DALLOCA ==>
  ALOOKUP (ao_compute_iszero_targets xs) v = NONE
Proof
  strip_tac >> Cases_on `ALOOKUP (ao_compute_iszero_targets xs) v` >> simp[] >>
  drule_then assume_tac ao_compute_iszero_targets_min_length >>
  drule_then strip_assume_tac ao_compute_iszero_targets_endpoint >>
  `SUC (LENGTH x - 2) = PRE (LENGTH x) /\ SUC (LENGTH x - 2) < LENGTH x` by decide_tac >>
  drule_all_then strip_assume_tac
    (Q.SPEC `LENGTH x - 2` (Q.GEN `j` ao_compute_iszero_targets_adjacent)) >>
  `LAST x = EL (PRE (LENGTH x)) x` by (irule LAST_EL >> simp[]) >>
  `v = y` by
    (qpat_x_assum `SUC (LENGTH x - 2) = PRE (LENGTH x)` (SUBST_ALL_TAC o SYM) >> fs[]) >>
  qpat_x_assum `FILTER _ _ = [alloc]`
    (mp_tac o AP_TERM (Term `MEM (prod:instruction)`)) >>
  simp[MEM_FILTER] >> strip_tac >> gvs[]
QED

Triviality ao_resolve_preserves_fmp_cell:
  pre_fmp_syntax_ok f /\ MEM i (fn_insts f) ==>
  fmp_cell (ao_resolve_iszero_inst (ao_compute_iszero_targets (fn_insts f)) i) =
  fmp_cell i
Proof
  strip_tac >> drule_all pre_fmp_syntax_ok_opcode >> strip_tac >>
  simp[ao_resolve_iszero_inst_def] >>
  drule_all_then strip_assume_tac pre_fmp_syntax_ok_restore >>
  drule_all ao_alloca_no_chain >>
  simp[ao_resolve_iszero_op_def, pre_fmp_opcode_def, instruction_component_equality]
QED

Triviality ao_cmp_apply_fmp_cells:
  (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
      is_comparator i.inst_opcode /\ is_comparator opc) /\
  (MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
  (!v id z. ALOOKUP named i.inst_id = SOME (v,id,z) ==> i.inst_opcode = ASSERT) ==>
  fmp_cells (ao_cmp_flip_apply_inst flips removes named i) = fmp_cell i
Proof
  strip_tac >>
  Cases_on `ALOOKUP flips i.inst_id` >> simp[ao_cmp_flip_apply_inst_def]
  >- (Cases_on `MEM i.inst_id removes` >> gvs[pre_fmp_opcode_def] >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[] >>
      PairCases_on `x` >> fs[pre_fmp_opcode_def]) >>
  PairCases_on `x` >> fs[ao_comparator_fmp_op]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function f) (fn_insts f)` >>
  PairCases_on `r` >> rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  fs[ao_cmp_flip_function_supply_def, AllCaseEqs()] >> gvs[] >>
  drule_all_then strip_assume_tac ao_cmp_flip_scan_lookup_safety >>
  rename1 `ao_name_inserts_supply s inserts = (named,t)` >>
  `!i v id z. MEM i (fn_insts f) /\ ALOOKUP named i.inst_id = SOME (v,id,z) ==>
      i.inst_opcode = ASSERT` by
    (rpt strip_tac >> drule_then assume_tac ALOOKUP_MEM >>
     drule_all_then strip_assume_tac ao_cmp_named_origin >>
     `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
       fs[ao_fn_inst_ids_distinct_alt] >>
     drule_all_then strip_assume_tac ao_cmp_insert_lookup_cert >> simp[]) >>
  `!i. MEM i (fn_insts f) ==>
      fmp_cells (ao_cmp_flip_apply_inst flips removes named i) = fmp_cell i` by
    (rpt strip_tac >> irule ao_cmp_apply_fmp_cells >> metis_tac[]) >>
  simp[ao_cmp_flip_apply_fn_def, fn_insts_def, fn_insts_blocks_flat,
       MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, FLAT_FLAT] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts f) ==> _` irule >>
  metis_tac[MEM_fn_insts]
QED
*)
Triviality ao_cmp_fmp_cells:
  fn_inst_ids_distinct f /\
  set insts SUBSET set (fn_insts f) /\
  ao_cmp_flip_function_supply (dfg_build_function f) s insts f = (g,t) ==>
  fmp_cells (fn_insts g) = fmp_cells (fn_insts f)
Proof
  strip_tac >> drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >> strip_tac >> gvs[] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `!i v id z. MEM i (fn_insts f) /\ ALOOKUP named i.inst_id = SOME (v,id,z) ==> i.inst_opcode = ASSERT` by
    (fs[ao_fn_inst_ids_distinct_alt] >> metis_tac[ALOOKUP_MEM, ao_cmp_named_origin, ao_cmp_insert_lookup_cert]) >>
  `!i. MEM i (fn_insts f) ==> fmp_cells (ao_cmp_flip_apply_inst flips removes named i) = fmp_cell i` by
    (rpt strip_tac >> irule ao_cmp_apply_fmp_cells >> metis_tac[]) >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MAP_FLAT,
       rich_listTheory.FLAT_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> simp[MAP_EQ_f]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_insts_supply_def] >> rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) xs` >>
  simp[] >> strip_tac >> gvs[MAP_APPEND, FLAT_APPEND, ao_main_fmp_cells] >>
  first_x_assum drule_all >> simp[]
QED
*)
Triviality ao_seq_fmp_cells:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  ao_visit ra targets (fn,s) p = (fn',s') /\
  (!d i. MEM i (fn_insts fn) ==>
     fmp_cell (ao_resolve_iszero_inst (ao_live_targets d targets) i) = fmp_cell i) ==>
  fmp_cells (fn_insts fn') = fmp_cells (fn_insts fn)
Proof
  PairCases_on `p` >> strip_tac >> fs[ao_visit_def] >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)` >> gvs[] >>
  rename1 `FIND _ _ = SOME i` >> drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >>
  Cases_on `ao_alloc_fresh s` >> gvs[] >> rename1 `ao_alloc_fresh s = (fr,s1)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put i.inst_id [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >>
  qabbrev_tac `put = ao_put i.inst_id out fn` >>
  `fn_inst_ids_distinct put` by
    (simp[Abbr `put`, Abbr `out`] >> irule ao_put_ids_distinct >>
     metis_tac[ao_alloc_fresh_props,ao_transform_inst_layout]) >>
  `fn_insts put = FLAT (MAP (\k. if k.inst_id = i.inst_id then out else [k]) (fn_insts fn))` by
    simp[Abbr `put`,ao_put_def,fn_insts_def,fn_insts_blocks_flat,MAP_MAP_o,combinTheory.o_DEF,MAP_FLAT,FLAT_FLAT] >>
  `set out SUBSET set (fn_insts put)` by
    (simp[pred_setTheory.SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]) >>
  `fmp_cells (fn_insts put) = fmp_cells (fn_insts fn)` by
    (simp[MAP_FLAT,FLAT_FLAT,MAP_MAP_o,combinTheory.o_DEF] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
     IF_CASES_TAC >> simp[Abbr `out`,ao_main_fmp_cells] >>
     fs[Abbr `live`] >> metis_tac[ao_fn_inst_id_injective]) >>
  `ao_cmp_flip_function_supply (dfg_build_function put) s1 out put = (fn',s')` by
    (qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >>
     simp[Abbr `put`] >> metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,markerTheory.Abbrev_def]) >>
  metis_tac[ao_cmp_fmp_cells]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets r bbs` >>
  simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule_all >> strip_tac >>
  fs[ao_transform_block_supply_def, AllCaseEqs()] >>
  drule ao_seq_fmp_cells >>
  impl_tac >- (simp[AllCaseEqs()] >> metis_tac[]) >>
  gvs[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED
*)
Triviality ao_blocks_fmp_cells:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') /\
  (!d i. MEM i (fn_insts fn) ==>
     fmp_cell (ao_resolve_iszero_inst (ao_live_targets d targets) i) = fmp_cell i) ==>
  fmp_cells (fn_insts fn') = fmp_cells (fn_insts fn)
Proof
  qid_spec_tac `s'` >> qid_spec_tac `fn'` >> qid_spec_tac `s` >>
  qid_spec_tac `fn` >> Induct_on `ps` >> simp[] >>
  rpt gen_tac >> Cases_on `ao_visit ra targets (fn,s) h` >>
  strip_tac >> gvs[] >>
  drule_all ao_seq_fmp_cells >> strip_tac >>
  drule_all ao_transform_insts_supply_bound >> strip_tac >>
  `fn_inst_ids_distinct q` by
    (fs[ao_fn_inst_ids_distinct_alt] >>
     metis_tac[ao_transform_insts_supply_distinct_ids]) >>
  `!d i. MEM i (fn_insts q) ==>
    fmp_cell (ao_resolve_iszero_inst (ao_live_targets d targets) i) = fmp_cell i` by
    (rpt strip_tac >> Cases_on `i.inst_opcode = DALLOCA \/ pre_fmp_opcode i.inst_opcode`
     >- gvs[ao_resolve_iszero_inst_fields] >>
     `MEM (INL i : instruction + string list) (fmp_cells (fn_insts q))` by
       (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> qexists_tac `i` >> fs[]) >>
     `MEM (INL i : instruction + string list) (fmp_cells (fn_insts fn))` by metis_tac[] >>
     pop_assum mp_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> rename1 `MEM (INL i) (fmp_cell src)` >>
     Cases_on `src.inst_opcode = DALLOCA` >> gvs[] >>
     Cases_on `pre_fmp_opcode src.inst_opcode` >> gvs[] >> metis_tac[]) >>
  first_x_assum drule_all >> simp[]
QED

Triviality ao_offset_fn_insts:
  fn_insts (f with fn_blocks := MAP (\bb. bb with bb_instructions :=
                MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks) =
  MAP ao_handle_offset_inst (fn_insts f)
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  pure_rewrite_tac[ao_transform_function_supply_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `ao_transform_blocks_supply dfg ra targets s input` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s input` >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `ao_cmp_flip_function_supply dfg1 r mid` >>
  Cases_on `ao_cmp_flip_function_supply dfg1 r mid` >>
  simp[] >> strip_tac >> gvs[] >>
  `fn_insts_blocks input = MAP ao_handle_offset_inst (fn_insts f)` by
     simp[Abbr `input`, fn_insts_def, fn_insts_blocks_flat, MAP_FLAT,
          MAP_MAP_o, combinTheory.o_DEF] >>
  `targets = ao_compute_iszero_targets (fn_insts f)` by
    simp[Abbr `targets`, Abbr `input`, ao_compute_fn_iszero_targets_def,
         ao_offset_fn_insts, ao_compute_iszero_targets_offset] >>
  `!j. MEM j (fn_insts_blocks input) ==>
        fmp_cell (ao_resolve_iszero_inst targets j) = fmp_cell j` by
    (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM i (fn_insts f)` >>
     `fmp_cell (ao_resolve_iszero_inst targets (ao_handle_offset_inst i)) =
         fmp_cell (ao_resolve_iszero_inst targets i)` by
       (simp[ao_handle_offset_inst_def] >>
        Cases_on `i.inst_opcode = ADD` >> simp[] >>
        rpt CASE_TAC >> gvs[ao_resolve_iszero_inst_def, pre_fmp_opcode_def]) >>
     fs[ao_offset_fmp_cell] >> metis_tac[ao_resolve_preserves_fmp_cell]) >>
  drule_all ao_blocks_fmp_cells >>
  simp[GSYM fn_insts_def, MAP_MAP_o, combinTheory.o_DEF, ao_offset_fmp_cell] >>
  strip_tac >>
  `fn_inst_ids_distinct mid` by
    (simp[Abbr `mid`, ao_fn_inst_ids_distinct_alt, fn_insts_def] >>
     mp_tac (Q.INST [`bbs` |-> `input`, `bbs'` |-> `q`, `dfg` |-> `dfg`,
       `ra` |-> `ra`, `targets` |-> `targets`, `s` |-> `s`, `s'` |-> `r`]
       ao_transform_blocks_supply_distinct_ids) >>
     simp[MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape, EVERY_MAP] >>
     simp[ao_initial_inst_id_bound, ao_initial_inst_ids_distinct]) >>
  `fmp_cells (fn_insts q') = fmp_cells (fn_insts mid)` by
    (irule ao_cmp_fmp_cells >> simp[] >> qexistsl_tac [`r`, `r''`] >>
     simp[Abbr `dfg1`]) >>
  fs[Abbr `mid`, ao_post_flip_cmp_function_def, fn_insts_def, fn_insts_blocks_flat,
       MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF, ao_post_flip_fmp_cell] >> metis_tac[]
QED
*)
Triviality ao_function_fmp_cells:
  pre_fmp_syntax_ok f /\ wf_function f /\ ir_supply_covers_fn s f /\
  ao_transform_function_supply s f = (g,t) ==>
  fmp_cells (fn_insts g) = fmp_cells (fn_insts f)
Proof
  strip_tac >> qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qabbrev_tac `f0 = f with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) f.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0))
     (f0,s) (ao_places f0)` >> simp[] >> strip_tac >>
  `fn_insts f0 = MAP ao_handle_offset_inst (fn_insts f)` by
    simp[Abbr `f0`, ao_offset_fn_insts] >>
  `ao_compute_fn_iszero_targets f0 = ao_compute_iszero_targets (fn_insts f)` by
    simp[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_offset] >>
  `fn_inst_ids_distinct f0 /\
   EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts f0)` by
    (imp_res_tac ao_initial_inst_id_bound >>
     fs[ao_fn_inst_ids_distinct_alt, wf_function_def, MAP_MAP_o, EVERY_MAP,
        combinTheory.o_DEF, ao_handle_offset_inst_shape]) >>
  `!d j. MEM j (fn_insts f0) ==>
       fmp_cell (ao_resolve_iszero_inst (ao_live_targets d (ao_compute_fn_iszero_targets f0)) j) =
       fmp_cell j` by
    (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM i (fn_insts f)` >>
     Cases_on `i.inst_opcode = DALLOCA \/ pre_fmp_opcode i.inst_opcode`
     >- (drule_all pre_fmp_syntax_ok_opcode >> strip_tac >>
         gvs[ao_handle_offset_inst_def, ao_resolve_iszero_inst_fields, pre_fmp_opcode_def] >>
         rpt CASE_TAC >> gvs[ao_resolve_iszero_inst_fields, pre_fmp_opcode_def]) >>
     drule_all pre_fmp_syntax_ok_opcode >> strip_tac >> gvs[] >>
     drule_all_then strip_assume_tac pre_fmp_syntax_ok_restore >>
     drule_all_then assume_tac ao_alloca_no_chain >>
     `ALOOKUP (ao_live_targets d (ao_compute_iszero_targets (fn_insts f))) v = NONE` by
       (fs[ao_live_targets_def, ALOOKUP_FAILS, MEM_FILTER] >> metis_tac[]) >>
     gvs[ao_handle_offset_inst_def, ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def,
         pre_fmp_opcode_def, instruction_component_equality]) >>
  drule_all ao_blocks_fmp_cells >> strip_tac >>
  gvs[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts, MAP_MAP_o,
      combinTheory.o_DEF, ao_post_flip_fmp_cell, ao_offset_fmp_cell]
QED

Triviality ao_fmp_cell_member:
  (MEM (INL i) (fmp_cell j) <=> i = j /\ ~pre_fmp_opcode i.inst_opcode) /\
  (MEM (INR vs) (fmp_cell j) <=> j.inst_opcode = DALLOCA /\ vs = j.inst_outputs)
Proof
  Cases_on `j.inst_opcode = DALLOCA` >>
  Cases_on `pre_fmp_opcode j.inst_opcode` >> gvs[pre_fmp_opcode_def] >>
  eq_tac >> rpt strip_tac >> gvs[pre_fmp_opcode_def]
QED

Theorem o2_algebraic_opt_pre_fmp_syntax_ok:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_AlgebraicOptimization) unit s f out /\
    pre_fmp_syntax_ok f /\ o1_fn_shape_at ShapeO2 unit.cu_context f /\ ssa_form f ==>
    pre_fmp_syntax_ok out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  rename1 `ao_transform_function_supply s f = (g,t)` >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  `ir_supply_covers_fn s f` by
    metis_tac[ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `ssa_form g` by metis_tac[ao_preserves_ssa_form_proof] >>
  drule_all ao_function_fmp_cells >> strip_tac >>
  irule pre_fmp_syntax_ok_intro >> rpt gen_tac >> strip_tac >>
  `MEM i (fn_insts f)` by
    (qpat_assum `fmp_cells (fn_insts g) = fmp_cells (fn_insts f)`
       (mp_tac o AP_TERM (Term `MEM (INL i : instruction + string list)`)) >>
     simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, ao_fmp_cell_member,
          GSYM CONJ_ASSOC, EQ_IMP_THM]) >>
  `i.inst_opcode = SETFMP` by (drule_all pre_fmp_syntax_ok_opcode >> simp[]) >>
  drule_all_then strip_assume_tac pre_fmp_syntax_ok_restore >>
  simp[] >>
  `MEM alloc (fn_insts f)` by
    (qpat_x_assum `FILTER _ _ = [alloc]`
       (mp_tac o AP_TERM (Term `MEM (alloc:instruction)`)) >> simp[MEM_FILTER]) >>
  `?a. MEM a (fn_insts g) /\ a.inst_opcode = DALLOCA /\ a.inst_outputs = [v]` by
    (qpat_x_assum `fmp_cells (fn_insts g) = fmp_cells (fn_insts f)`
      (mp_tac o AP_TERM (Term `MEM (INR [v] : instruction + string list)`)) >>
     simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, ao_fmp_cell_member] >>
     metis_tac[]) >>
  qexists_tac `a` >> simp[] >>
  irule o2RowPreFmpTheory.restore_def_from_ssa >> simp[]
QED
