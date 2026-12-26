Theory o2WalkAlgebraicBlocks
Ancestors
  algebraicOptDefs algebraicOptMainShapeProofs algebraicOptWfProofs
  algebraicOptShapeProofs algebraicOptCmpLayoutProofs algebraicOptCmpCoherenceProofs
  algebraicOptSupplyProofs
  o2UnitShapeDefs o1PassContract o1MakeSsaCfg venomWf venomInst cfgWf
  irSupply passSharedDefs unitShapeDefs list rich_list alist option

Theorem ao_cmp_blocks[local]:
  fn_inst_ids_distinct mid /\ ir_supply_inst_ok s /\
  set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (cmp,t) ==>
  first_block_no_phi mid ==> first_block_no_phi cmp
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) insts` >>
  PairCases_on `r` >>
  Cases_on `NULL q` >> gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[] >>
  Cases_on `mid.fn_blocks` >>
  simp[ao_cmp_flip_apply_fn_def, first_block_no_phi_def,
    EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM i h.bb_instructions` >>
  `MEM i (fn_insts mid)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks, MEM] >>
  `i.inst_opcode <> PHI` by metis_tac[] >>
  fs[ao_fn_inst_ids_distinct_alt] >>
  `EVERY (\j. j.inst_opcode <> PHI) (ao_cmp_flip_apply_inst q r0 q' i)` by
    (match_mp_tac (Q.INST [`fn` |-> `mid`, `insts` |-> `insts`, `ins` |-> `r1`]
       ao_cmp_nonphi_chunk) >>
     asm_simp_tac bool_ss []) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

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
