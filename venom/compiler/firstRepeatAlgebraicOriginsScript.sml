Theory firstRepeatAlgebraicOrigins
Ancestors
  firstRepeatPhi firstRepeatPhiOrigins firstRepeatAlgebraicOpt algebraicOptDefs algebraicOptMainShapeProofs
  algebraicOptChainProofs algebraicOptSupplyProofs algebraicOptCmpCoherenceProofs
  algebraicOptCmpLayoutProofs algebraicOptShapeProofs algebraicOptWfProofs
  unitShapeDefs venomInst venomWf irSupply passSharedDefs
  list pred_set alist

Triviality main_inst_origin:
  ir_supply_inst_ok s /\ ao_alloc_fresh s = (fr,s1) /\
  MEM v s.irs_used_vars /\
  MEM j (ao_transform_inst dfg ra lbl idx targets fr i) /\
  MEM v j.inst_outputs /\ j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
  MEM v i.inst_outputs /\ i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI
Proof
  strip_tac >>
  drule_all ao_transform_inst_supply_keys >>
  disch_then (qspecl_then [`targets`,`ra`,`lbl`,`idx`,`dfg`,`i`] strip_assume_tac) >>
  conj_tac
  >- (qpat_x_assum `set (FLAT (MAP _ _)) SUBSET _` mp_tac >>
      simp[SUBSET_DEF, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  CCONTR_TAC >> gvs[] >>
  Cases_on `i.inst_outputs = []` >>
  gvs[ao_transform_inst_def, ao_resolve_iszero_inst_fields]
QED

Triviality cmp_inst_origin:
  MEM i (fn_insts fn) /\
  fn_inst_ids_distinct fn /\ ir_supply_inst_ok s /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts =
    (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,s') /\
  MEM v s.irs_used_vars /\
  MEM j (ao_cmp_flip_apply_inst flips removes named i) /\
  MEM v j.inst_outputs /\ j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
  MEM v i.inst_outputs /\ i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI
Proof
  strip_tac >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes` >> gvs[ao_cmp_flip_apply_inst_def] >>
      Cases_on `ALOOKUP named i.inst_id` >> gvs[] >>
      PairCases_on `x` >> gvs[] >>
      `MEM (i.inst_id,x0,x1,v) named` by metis_tac[ALOOKUP_MEM] >>
      drule_all ao_cmp_named_supply_contract >> strip_tac >>
      first_x_assum (qspecl_then [`i.inst_id`,`x0`,`x1`,`v`] mp_tac) >>
      simp[IN_DIFF]) >>
  PairCases_on `x` >> gvs[ao_cmp_flip_apply_inst_def] >>
  `is_comparator i.inst_opcode` by metis_tac[] >>
  Cases_on `i.inst_opcode` >> gvs[is_comparator_def]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) insts` >>
  simp[MEM_APPEND] >> strip_tac >> gvs[]
  >- (drule_all main_inst_origin >> strip_tac >> qexists_tac `h` >> simp[]) >>
  drule_all ao_alloc_fresh_contract >> strip_tac >>
  first_x_assum (qspecl_then [`s1`,`SUC idx`,`q`,`r`] mp_tac) >>
  simp[] >> metis_tac[]
QED
*)
Triviality main_insts_origin:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
  ao_visit ra targets (fn,s) p = (fn',s') /\
  MEM j (fn_insts fn') /\ MEM v j.inst_outputs /\
  j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
  ?i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\
    i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI
Proof
  PairCases_on `p` >> strip_tac >> fs[ao_visit_def] >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)` >> gvs[] >- metis_tac[] >>
  rename1 `FIND _ _ = SOME i` >> drule venomInstTheory.FIND_MEM >> strip_tac >> drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >>
  Cases_on `ao_alloc_fresh s` >> gvs[] >>
  rename1 `ao_alloc_fresh s = (fr,s1)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put i.inst_id [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >>
  qabbrev_tac `put = ao_put i.inst_id out fn` >>
  `fn_insts put = FLAT (MAP (\k. if k.inst_id = i.inst_id then out else [k]) (fn_insts fn))` by
    simp[Abbr `put`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
         MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
  `!k. MEM k (fn_insts put) /\ MEM v k.inst_outputs /\ k.inst_opcode <> ASSIGN /\ k.inst_opcode <> PHI ==>
      ?u. MEM u (fn_insts fn) /\ MEM v u.inst_outputs /\ u.inst_opcode <> ASSIGN /\ u.inst_opcode <> PHI` by
    (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> rename1 `MEM k0 (fn_insts fn)` >>
     Cases_on `k0.inst_id = i.inst_id` >> gvs[Abbr `out`] >> metis_tac[main_inst_origin]) >>
  `fn_inst_ids_distinct put` by
    (simp[Abbr `put`, Abbr `out`] >> irule ao_put_ids_distinct >>
     drule ao_alloc_fresh_props >> strip_tac >> metis_tac[ao_transform_inst_layout]) >>
  `set out SUBSET set (fn_insts put)` by
    (simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  drule_all ao_alloc_fresh_contract >> strip_tac >>
  qpat_x_assum `fn_insts put = _` kall_tac >>
  `ao_cmp_flip_function_supply (dfg_build_function put) s1 out put = (fn',s')` by
    (qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >>
     simp[Abbr `put`] >> metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg, markerTheory.Abbrev_def]) >>
  drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >> strip_tac >> gvs[]
  >- (first_x_assum irule >> qexists_tac `j` >> simp[]) >>
  qpat_x_assum `MEM j (fn_insts (ao_cmp_flip_apply_fn _ _ _ _))` mp_tac >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> `MEM v s1.irs_used_vars` by simp[] >>
  drule_all cmp_inst_origin >> strip_tac >> first_x_assum drule_all >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  simp[fn_insts_blocks_def, MEM_APPEND] >> strip_tac >> gvs[fn_insts_blocks_def, MEM_APPEND]
  >- (qpat_x_assum `ao_transform_block_supply _ _ _ _ _ = _` mp_tac >>
      simp[ao_transform_block_supply_def, pairTheory.pair_case_eq] >>
      strip_tac >> gvs[] >>
      drule_all (Q.INST [`j` |-> `j`, `v` |-> `v`] main_insts_origin) >>
      metis_tac[]) >>
  drule_all ao_transform_block_supply_mono >> strip_tac >>
  first_x_assum (qspecl_then [`s1`,`q`,`r`] mp_tac) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED
*)
Triviality main_blocks_origin:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') /\
  MEM j (fn_insts fn') /\ MEM v j.inst_outputs /\
  j.inst_opcode <> ASSIGN /\ j.inst_opcode <> PHI ==>
  ?i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\
    i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI
Proof
  qid_spec_tac `s'` >> qid_spec_tac `fn'` >> qid_spec_tac `s` >>
  qid_spec_tac `fn` >> Induct_on `ps` >- (simp[] >> metis_tac[]) >> simp[] >>
  rpt gen_tac >> Cases_on `ao_visit ra targets (fn,s) h` >>
  strip_tac >> gvs[] >>
  drule_all ao_transform_insts_supply_mono >> strip_tac >>
  drule_all ao_transform_insts_supply_bound >> strip_tac >>
  `fn_inst_ids_distinct q` by
    (fs[ao_fn_inst_ids_distinct_alt] >>
     metis_tac[ao_transform_insts_supply_distinct_ids]) >>
  `MEM v r.irs_used_vars` by fs[SUBSET_DEF] >>
  first_x_assum drule_all >> strip_tac >>
  metis_tac[main_insts_origin]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  simp[fn_insts_blocks_def, MEM_APPEND] >> strip_tac >> gvs[fn_insts_blocks_def, MEM_APPEND]
  >- (qpat_x_assum `ao_transform_block_supply _ _ _ _ _ = _` mp_tac >>
      simp[ao_transform_block_supply_def, pairTheory.pair_case_eq] >>
      strip_tac >> gvs[] >>
      drule ao_transform_insts_supply_phis >>
      disch_then (mp_tac o AP_TERM ``MEM (j:instruction)``) >>
      simp[MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  metis_tac[]
QED
*)
Triviality main_blocks_phi_origin:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) (ao_places fn) = (fn',s') /\
  MEM j (fn_insts fn') /\ j.inst_opcode = PHI ==>
  ?i d. MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
    j = ao_resolve_iszero_inst (ao_live_targets d targets) i
Proof
  strip_tac >>
  qpat_x_assum `MEM j (fn_insts fn')` mp_tac >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> strip_tac >>
  drule_all firstRepeatAlgebraicOptTheory.main_phi_source >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Triviality offset_copies:
  i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI ==>
  ao_handle_offset_inst i = i
Proof
  rpt strip_tac >> simp[ao_handle_offset_inst_def]
QED

Triviality phi_var_covered:
  set (inst_ir_vars i) SUBSET set s.irs_used_vars /\
  MEM (Var v) i.inst_operands ==> MEM v s.irs_used_vars
Proof
  simp[inst_ir_vars_def, inst_uses_def, SUBSET_DEF, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  drule ao_offset_function_insts >> strip_tac >>
  drule_all ao_offset_function_vars >> simp[EVERY_MEM] >> strip_tac >>
  `ao_compute_fn_iszero_targets fn0 = ao_compute_fn_iszero_targets fn` by
    simp[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_offset] >>
  simp[fn_phi_operand_defs_assign_or_phi_def] >> rpt strip_tac >>
  `MEM phi (fn_insts_blocks bbs) /\ MEM inst (fn_insts_blocks bbs)` by
    fs[fn_insts_def] >>
  drule_all (Q.INST [`j` |-> `phi`] main_blocks_phi_origin) >> strip_tac >>
  `MEM i (fn_insts fn0)` by gvs[fn_insts_def] >>
  `MEM i (fn_insts fn)` by
    (`MEM i (MAP ao_handle_offset_inst (fn_insts fn))` by metis_tac[] >>
     pop_assum mp_tac >> simp[MEM_MAP] >>
     metis_tac[ao_handle_offset_inst_shape, offset_copies]) >>
  `phi = i` by metis_tac[algebraic_opt_phi_iszero_identity] >>
  `set (inst_ir_vars i) SUBSET set s.irs_used_vars` by metis_tac[] >>
  `MEM v s.irs_used_vars` by metis_tac[phi_var_covered] >>
  CCONTR_TAC >> fs[DE_MORGAN_THM] >>
  drule_all (Q.INST [`j` |-> `inst`, `v` |-> `v`] main_blocks_origin) >>
  strip_tac >>
  rename1 `MEM bad (fn_insts_blocks fn0.fn_blocks)` >>
  `MEM bad (MAP ao_handle_offset_inst (fn_insts fn))` by gvs[fn_insts_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
  rename1 `bad = ao_handle_offset_inst src` >>
  `MEM v src.inst_outputs` by metis_tac[ao_handle_offset_inst_shape] >>
  `src.inst_opcode = ASSIGN \/ src.inst_opcode = PHI` by
    metis_tac[fn_phi_operand_defs_assign_or_phi_def] >>
  metis_tac[offset_copies]
QED
*)
Triviality main_origins:
  fn_inst_ids_distinct fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  fn_phi_operand_defs_assign_or_phi fn /\
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,s) (ao_places fn0) = (mid,s1) ==>
  fn_phi_operand_defs_assign_or_phi mid
Proof
  strip_tac >>
  drule ao_offset_function_insts >> strip_tac >>
  drule_all ao_offset_function_vars >> simp[EVERY_MEM] >> strip_tac >>
  `ao_compute_fn_iszero_targets fn0 = ao_compute_fn_iszero_targets fn` by
    simp[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_offset] >>
  `fn_inst_ids_distinct fn0 /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (imp_res_tac ao_offset_function_ids_outputs >>
     imp_res_tac ao_initial_inst_id_bound >>
     fs[ao_fn_inst_ids_distinct_alt, EVERY_MAP, combinTheory.o_DEF,
        ao_handle_offset_inst_shape]) >>
  simp[fn_phi_operand_defs_assign_or_phi_def] >> rpt strip_tac >>
  drule_all (Q.INST [`j` |-> `phi`] main_blocks_phi_origin) >> strip_tac >>
  `MEM i (fn_insts fn)` by
    (qpat_x_assum `MEM i (fn_insts fn0)` mp_tac >> simp[MEM_MAP] >>
     metis_tac[ao_handle_offset_inst_shape, offset_copies]) >>
  `set (MAP FST (ao_live_targets d (ao_compute_fn_iszero_targets fn0))) SUBSET
    set (MAP FST (ao_compute_fn_iszero_targets fn))` by
    (`set (ao_live_targets d (ao_compute_fn_iszero_targets fn0)) SUBSET
        set (ao_compute_fn_iszero_targets fn0)` by irule ao_live_targets_subset >>
     fs[SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  `phi = i` by metis_tac[algebraic_opt_phi_iszero_identity] >>
  `set (inst_ir_vars i) SUBSET set s.irs_used_vars` by metis_tac[] >>
  `MEM v s.irs_used_vars` by metis_tac[phi_var_covered] >>
  CCONTR_TAC >> fs[DE_MORGAN_THM] >>
  drule_all (Q.INST [`j` |-> `inst`, `v` |-> `v`] main_blocks_origin) >>
  strip_tac >> rename1 `MEM bad (fn_insts fn0)` >>
  `MEM bad (MAP ao_handle_offset_inst (fn_insts fn))` by metis_tac[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
  rename1 `bad = ao_handle_offset_inst src` >>
  `MEM v src.inst_outputs` by metis_tac[ao_handle_offset_inst_shape] >>
  `src.inst_opcode = ASSIGN \/ src.inst_opcode = PHI` by
    metis_tac[fn_phi_operand_defs_assign_or_phi_def] >>
  metis_tac[offset_copies]
QED

(* TO DELETE - nothing cites it once the pass is one fold.
Triviality cmp_origins:
  fn_phi_operand_defs_assign_or_phi fn /\
  EVERY (\i. set (inst_ir_vars i) SUBSET set s.irs_used_vars) (fn_insts fn) /\
  fn_inst_ids_distinct fn /\ ir_supply_inst_ok s /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s fn = (fn',s') ==>
  fn_phi_operand_defs_assign_or_phi fn'
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn)` >>
  PairCases_on `r` >>
  gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[] >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  rename1 `ao_name_inserts_supply s inserts = (named,s')` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    fs[ao_fn_inst_ids_distinct_alt] >>
  `!j. MEM j (fn_insts (ao_cmp_flip_apply_fn flips removes named fn)) ==>
    ?i. MEM i (fn_insts fn) /\ MEM j (ao_cmp_flip_apply_inst flips removes named i)` by
    (simp[ao_cmp_flip_apply_fn_def, fn_insts_def, MEM_fn_insts_blocks_iff,
          MEM_MAP, MEM_FLAT, PULL_EXISTS] >> metis_tac[]) >>
  simp[fn_phi_operand_defs_assign_or_phi_def] >> rpt gen_tac >> strip_tac >>
  `?src. MEM src (fn_insts fn) /\
     MEM phi (ao_cmp_flip_apply_inst flips removes named src)` by metis_tac[] >>
  `src.inst_opcode = PHI` by
    (CCONTR_TAC >>
     drule_all (Q.INST [`inst` |-> `src`, `ns` |-> `named`] ao_cmp_nonphi_chunk) >>
     disch_then (qspec_then `named` mp_tac) >>
     rewrite_tac[EVERY_MEM] >> metis_tac[]) >>
  drule_all (Q.INST [`inst` |-> `src`] ao_cmp_phi_chunk) >>
  strip_tac >> `phi = src` by fs[] >>
  `set (inst_ir_vars src) SUBSET set s.irs_used_vars` by fs[EVERY_MEM] >>
  `MEM v s.irs_used_vars` by metis_tac[phi_var_covered] >>
  `?old. MEM old (fn_insts fn) /\
     MEM inst (ao_cmp_flip_apply_inst flips removes named old)` by metis_tac[] >>
  CCONTR_TAC >> fs[DE_MORGAN_THM] >>
  drule_all (Q.INST [`i` |-> `old`, `j` |-> `inst`, `v` |-> `v`] cmp_inst_origin) >>
  metis_tac[fn_phi_operand_defs_assign_or_phi_def]
QED
*)

Triviality post_cmp_copy:
  i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI ==> ao_post_flip_cmp_inst i = i
Proof
  Cases_on `i.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t'` >> simp[ao_post_flip_cmp_inst_def, is_comparator_def] >>
  strip_tac >> simp[]
QED

Triviality post_cmp_origins:
  fn_phi_operand_defs_assign_or_phi fn ==>
  fn_phi_operand_defs_assign_or_phi (ao_post_flip_cmp_function fn)
Proof
  strip_tac >>
  `!j. MEM j (fn_insts (ao_post_flip_cmp_function fn)) ==>
    ?i. MEM i (fn_insts fn) /\ j = ao_post_flip_cmp_inst i` by
    (simp[ao_post_flip_cmp_function_def, fn_insts_def, MEM_fn_insts_blocks_iff,
          MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  simp[fn_phi_operand_defs_assign_or_phi_def] >> rpt gen_tac >> strip_tac >>
  `MEM phi (fn_insts fn)` by metis_tac[ao_post_flip_cmp_inst_shape, post_cmp_copy] >>
  `?src. MEM src (fn_insts fn) /\ inst = ao_post_flip_cmp_inst src` by metis_tac[] >>
  `MEM v src.inst_outputs` by metis_tac[ao_post_flip_cmp_inst_shape] >>
  `src.inst_opcode = ASSIGN \/ src.inst_opcode = PHI` by
    metis_tac[fn_phi_operand_defs_assign_or_phi_def] >>
  metis_tac[post_cmp_copy]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qabbrev_tac `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
    (ao_compute_fn_iszero_targets fn0) supply fn0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ _ _ = (bbs,s1)` >>
  simp[] >> qabbrev_tac `mid = fn0 with fn_blocks := bbs` >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid` >>
  simp[] >> strip_tac >>
  `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` by simp[Abbr `fn0`] >>
  `mid = fn0 with fn_blocks := bbs` by simp[Abbr `mid`] >>
  `func' = ao_post_flip_cmp_function q` by gvs[markerTheory.Abbrev_def] >>
  qpat_x_assum `pair_CASE (ao_transform_blocks_supply _ _ _ _ _) _ = _` kall_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn0)) /\
   EVERY (\i. i.inst_id < supply.irs_next_inst) (fn_insts fn0)` by
    (drule ao_offset_function_ids_outputs >> strip_tac >>
     conj_tac >- metis_tac[ao_initial_inst_ids_distinct] >>
     drule ao_initial_inst_id_bound >> strip_tac >>
     `EVERY (\id. id < supply.irs_next_inst) (MAP (\i. i.inst_id) (fn_insts func))` by
       (SIMP_TAC bool_ss [EVERY_MAP, combinTheory.o_DEF] >> first_assum ACCEPT_TAC) >>
     `EVERY (\id. id < supply.irs_next_inst) (MAP (\i. i.inst_id) (fn_insts fn0))` by
       metis_tac[] >>
     pop_assum mp_tac >> SIMP_TAC bool_ss [EVERY_MAP, combinTheory.o_DEF]) >>
  `fn_inst_ids_distinct mid` by
    (qpat_assum `ALL_DISTINCT (MAP _ (fn_insts fn0))`
       (assume_tac o REWRITE_RULE [fn_insts_def]) >>
     qpat_assum `EVERY _ (fn_insts fn0)`
       (assume_tac o REWRITE_RULE [fn_insts_def]) >>
     `mid.fn_blocks = bbs` by
       (qpat_assum `mid = _` (fn th => SIMP_TAC (srw_ss()) [th])) >>
     qpat_assum `mid.fn_blocks = bbs`
       (fn th => rewrite_tac[ao_fn_inst_ids_distinct_alt, fn_insts_def, th]) >>
     drule_all ao_transform_blocks_supply_distinct_ids >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  drule_all ao_transform_blocks_supply_mono >> strip_tac >>
  drule_all ao_main_function_vars >> strip_tac >>
  drule_all main_origins >> strip_tac >>
  drule_all cmp_origins >> disch_then (assume_tac o MATCH_MP post_cmp_origins) >>
  metis_tac[]
QED
*)
Theorem algebraic_opt_phi_operand_defs_assign_or_phi:
  (wf_function func /\ fn_inst_wf func /\ fn_shape_ok_at ShapeO2 func /\
   ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
   fn_phi_operand_defs_assign_or_phi func /\
   ao_transform_function_supply supply func = (func',supply') ==>
   fn_phi_operand_defs_assign_or_phi func') : bool
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qabbrev_tac `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze func) (ao_compute_fn_iszero_targets fn0))
    (fn0,supply) (ao_places fn0)` >> simp[] >> strip_tac >>
  `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` by simp[Abbr `fn0`] >>
  `fn_inst_ids_distinct func` by fs[wf_function_def] >>
  drule_all main_origins >> metis_tac[post_cmp_origins]
QED
