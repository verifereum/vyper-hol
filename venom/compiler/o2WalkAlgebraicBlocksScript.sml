Theory o2WalkAlgebraicBlocks
Ancestors
  algebraicOptDefs algebraicOptMainShapeProofs algebraicOptWfProofs
  algebraicOptShapeProofs algebraicOptCmpCoherenceProofs algebraicOptSupplyProofs
  o2UnitShapeDefs o1PassContract o1MakeSsaCfg venomWf venomInst cfgWf
  irSupply passSharedDefs unitShapeDefs list rich_list alist option

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Cases_on `fn.fn_blocks` >>
  simp[Once ao_transform_blocks_supply_def, first_block_no_phi_def] >>
  rpt strip_tac >>
  Cases_on `ao_transform_insts_supply dfg ra h.bb_label targets s 0
            (MAP ao_handle_offset_inst h.bb_instructions)` >>
  rename1 `ao_transform_insts_supply _ _ _ _ _ 0 _ = (head,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1
    (MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions) t')` >>
  gvs[Once ao_transform_blocks_supply_def, ao_transform_block_supply_def] >>
  `EVERY (\i. i.inst_opcode <> PHI) (MAP ao_handle_offset_inst h.bb_instructions)` by
    simp[ao_handle_offset_inst_shape, EVERY_MAP, combinTheory.o_DEF] >>
  drule_all ao_transform_insts_supply_no_phis >> simp[]
QED
*)
Theorem ao_main_first_block_no_phi[local]:
  first_block_no_phi fn /\ fn.fn_blocks <> [] /\
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
  FOLDL (ao_visit ra targets) (fn0,s) (ao_places fn0) = (mid,t) ==>
  first_block_no_phi mid
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  PairCases_on `r` >>
  Cases_on `NULL q` >> gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[] >>
  `fn_inst_ids_distinct mid` by fs[wf_function_def] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `!i. MEM i (fn_insts mid) ==>
    (!opc w op. ALOOKUP q i.inst_id = SOME (opc,w,op) ==>
      is_comparator i.inst_opcode /\ is_comparator opc) /\
    (MEM i.inst_id r0 ==> i.inst_opcode = ISZERO) /\
    (!v id z. ALOOKUP q' i.inst_id = SOME (v,id,z) ==> i.inst_opcode = ASSERT)` by
    (rpt strip_tac
     >~ [`i.inst_opcode = ASSERT`]
     >- (fs[ao_fn_inst_ids_distinct_alt] >> drule_all ao_cmp_named_lookup >> strip_tac >>
         drule_all ao_cmp_insert_lookup_cert >> strip_tac >> simp[]) >>
     metis_tac[]) >>
  simp[ao_cmp_flip_apply_fn_def, MAP_MAP_o, combinTheory.o_DEF] >>
  conj_tac
  >- (irule MAP_CONG >> simp[] >> rpt strip_tac >>
      irule (cj 2 ao_cmp_flip_apply_block_structure) >> simp[] >>
      fs[wf_function_def, EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
      metis_tac[]) >>
  Cases_on `mid.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >>
  simp[first_block_no_phi_def, EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM i h.bb_instructions` >>
  mp_tac (Q.INST [`inst` |-> `i`, `flips` |-> `q`,
                   `removes` |-> `r0`, `named` |-> `q'`]
    ao_cmp_flip_apply_inst_structure) >>
  impl_tac >- (qpat_x_assum `!i. _ ==> _ /\ _ /\ _` (qspec_then `i` mp_tac) >>
    simp[fn_insts_def, fn_insts_blocks_def]) >>
  disch_then (strip_assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  metis_tac[]
QED
*)
Theorem ao_cmp_blocks[local]:
  wf_function mid /\ ir_supply_inst_ok s /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (cmp,t) ==>
  MAP (\bb. (bb.bb_label, bb_succs bb)) cmp.fn_blocks =
    MAP (\bb. (bb.bb_label, bb_succs bb)) mid.fn_blocks /\
  (first_block_no_phi mid ==> first_block_no_phi cmp)
Proof
  cheat
QED

Theorem ao_post_cmp_blocks[local]:
  MAP (\bb. (bb.bb_label, bb_succs bb)) (ao_post_flip_cmp_function fn).fn_blocks =
    MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks /\
  (first_block_no_phi fn ==> first_block_no_phi (ao_post_flip_cmp_function fn))
Proof
  simp[ao_post_flip_cmp_function_def, MAP_MAP_o, combinTheory.o_DEF] >>
  conj_tac
  >- (irule MAP_CONG >> simp[] >> rpt strip_tac >>
      rename1 `MEM bb fn.fn_blocks` >> Cases_on `bb.bb_instructions` >>
      simp[bb_succs_def] >> pure_once_rewrite_tac[GSYM (cj 2 MAP)] >>
      simp[LAST_MAP, ao_post_flip_cmp_inst_shape]) >>
  Cases_on `fn.fn_blocks` >>
  simp[first_block_no_phi_def, EVERY_MAP, combinTheory.o_DEF, ao_post_flip_cmp_inst_shape]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  strip_tac >>
  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
      (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ s _ = (bbs,s1)` >>
  qabbrev_tac `mid = fn0 with fn_blocks := bbs` >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid` >>
  rename1 `ao_cmp_flip_function_supply _ _ mid = (cmp,s2)` >>
  `dst = ao_post_flip_cmp_function cmp` by gvs[ao_transform_function_supply_def] >>
  `wf_function mid /\ EVERY (\i. i.inst_id < s1.irs_next_inst) (fn_insts mid)` by
    (mp_tac (Q.SPECL [`fn`, `fn0`, `s`, `bbs`, `s1`, `mid`]
        ao_main_function_wf_and_bound) >> simp[Abbr `fn0`, Abbr `mid`]) >>
  `wf_function dst` by
    metis_tac[ao_cmp_flip_function_supply_well_formed, ao_post_flip_cmp_function_wf] >>
  `MAP (\bb. (bb.bb_label, bb_succs bb)) mid.fn_blocks =
   MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks` by
    (mp_tac (Q.SPECL [`fn`, `fn0`, `s`, `bbs`, `s1`, `mid`]
        ao_main_function_successors) >> simp[Abbr `fn0`, Abbr `mid`]) >>
  `fn.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `first_block_no_phi mid` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn0` |-> `fn0`, `mid` |-> `mid`,
       `bbs` |-> `bbs`, `s` |-> `s`, `t` |-> `s1`,
       `dfg` |-> `dfg_build_function fn0`, `ra` |-> `range_analyze fn0`,
       `targets` |-> `ao_compute_fn_iszero_targets fn0`] ao_main_first_block_no_phi) >>
     simp[Abbr `fn0`, Abbr `mid`]) >>
  `ir_supply_inst_ok s1` by metis_tac[ao_transform_blocks_supply_mono] >>
  drule_all ao_cmp_blocks >> strip_tac >>
  simp[ao_post_cmp_blocks] >> metis_tac[ao_post_cmp_blocks]
QED
*)
Theorem ao_transform_function_supply_blocks:
  wf_function fn /\ first_block_no_phi fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (dst,t) ==>
  wf_function dst /\
  MAP (\bb. (bb.bb_label, bb_succs bb)) dst.fn_blocks =
    MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks /\
  first_block_no_phi dst
Proof
  strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule ao_initial_inst_id_bound >> strip_tac >>

  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `dst = ao_post_flip_cmp_function mid` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  `wf_function mid` by
    (qspecl_then [`fn`, `fn0`, `s`, `mid`, `s1`] mp_tac
       ao_main_function_wf_and_bound >> simp[Abbr `fn0`]) >>
  `MAP (\bb. (bb.bb_label, bb_succs bb)) mid.fn_blocks =
   MAP (\bb. (bb.bb_label, bb_succs bb)) fn.fn_blocks` by
    (qspecl_then [`fn`, `fn0`, `s`, `mid`, `s1`] mp_tac
       ao_main_function_successors >> simp[Abbr `fn0`]) >>
  `fn.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `first_block_no_phi mid` by
    (irule ao_main_first_block_no_phi >>
     qexistsl_tac [`fn`, `fn0`, `range_analyze fn`, `s`, `s1`,
       `ao_compute_fn_iszero_targets fn0`] >>
     simp[Abbr `fn0`]) >>
  simp[ao_post_flip_cmp_function_wf, ao_post_cmp_blocks] >>
  metis_tac[ao_post_cmp_blocks]
QED
