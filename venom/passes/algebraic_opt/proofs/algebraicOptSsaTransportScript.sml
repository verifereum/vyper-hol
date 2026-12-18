Theory algebraicOptSsaTransport
Ancestors
  venomWf venomInst venomExecProofs cfgWf
  algebraicOptFreshnessProofs singleUseExpansionSupplySim list o1MakeSsaCfg doSwapSim

Triviality expansion_entry:
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb))
                        fn.fn_blocks ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED

Triviality expansion_paths:
  fn_cfg_edge fn' = fn_cfg_edge fn ==>
  !path. is_fn_path fn' path <=> is_fn_path fn path
Proof
  strip_tac >> Induct >> simp[is_fn_path_def] >>
  Cases_on `path` >> simp[is_fn_path_def]
QED

Triviality expansion_dominates:
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb))
                        fn.fn_blocks /\
  fn_cfg_edge fn' = fn_cfg_edge fn ==>
  !d n. fn_dominates fn' d n <=> fn_dominates fn d n
Proof
  strip_tac >> drule expansion_entry >> strip_tac >>
  drule expansion_paths >> strip_tac >>
  simp[fn_dominates_def, fn_reachable_def]
QED

Triviality expansion_available_end:
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb))
                        fn.fn_blocks /\
  (!d n. fn_dominates fn' d n <=> fn_dominates fn d n) /\
  (!bb i. MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions ==>
    i < LENGTH (chunkf bb) /\
    ?ni. MEM ni (EL i (chunkf bb)) /\
         ni.inst_outputs = (EL i bb.bb_instructions).inst_outputs) /\
  def_available_at fn bb NONE v ==>
  def_available_at fn' (bb with bb_instructions := FLAT (chunkf bb)) NONE v
Proof
  strip_tac >> fs[def_available_at_def] >>
  qpat_x_assum `MEM def_inst def_bb.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `def_inst = EL k def_bb.bb_instructions` >>
  qpat_x_assum `!bb i. _ ==> _`
    (qspecl_then [`def_bb`,`k`] mp_tac) >> simp[] >>
  strip_tac >>
  qexistsl [`def_bb with bb_instructions := FLAT (chunkf def_bb)`,`ni`] >>
  simp[MEM_FLAT, MEM_MAP] >> metis_tac[EL_MEM]
QED

Triviality expansion_available_point:
  wf_function fn /\
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb))
                        fn.fn_blocks /\
  (!d n. fn_dominates fn' d n <=> fn_dominates fn d n) /\
  (!bb i. MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions ==>
    i < LENGTH (chunkf bb) /\
    ?ni. MEM ni (EL i (chunkf bb)) /\
         ni.inst_outputs = (EL i bb.bb_instructions).inst_outputs) /\
  MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions /\
  i < LENGTH (chunkf bb) /\ j < LENGTH (EL i (chunkf bb)) /\
  def_available_at fn bb (SOME (EL i bb.bb_instructions)) v ==>
  def_available_at fn' (bb with bb_instructions := FLAT (chunkf bb))
    (SOME (EL j (EL i (chunkf bb)))) v
Proof
  strip_tac >> fs[def_available_at_def] >>
  Cases_on `def_bb = bb`
  >- (fs[] >>
      `?k. k < i /\ MEM v (EL k bb.bb_instructions).inst_outputs` by
        metis_tac[ao_wf_instruction_index] >>
      qpat_x_assum `!bb i. _ ==> _`
        (qspecl_then [`bb`,`k`] mp_tac) >>
      impl_tac >- simp[] >>
      strip_tac >>
      qpat_x_assum `MEM ni (EL k (chunkf bb))`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `ni = EL m (EL k (chunkf bb))` >>
      qexistsl [`bb with bb_instructions := FLAT (chunkf bb)`,`ni`] >>
      simp[MEM_MAP, MEM_FLAT] >>
      conj_tac >- metis_tac[] >>
      conj_tac >- metis_tac[EL_MEM] >>
      qexistsl [`sue_segment_offset (chunkf bb) k + m`,
                `sue_segment_offset (chunkf bb) i + j`] >>
      simp[sue_segment_positions_ordered, sue_segment_position_bound,
           sue_segment_offset_el]) >>
  qpat_x_assum `MEM def_inst def_bb.bb_instructions`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `def_inst = EL k def_bb.bb_instructions` >>
  qpat_x_assum `!bb i. _ ==> _`
    (qspecl_then [`def_bb`,`k`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl [`def_bb with bb_instructions := FLAT (chunkf def_bb)`,`ni`] >>
  simp[MEM_MAP, MEM_FLAT] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[EL_MEM] >>
  conj_tac >- gvs[] >> strip_tac >>
  `def_bb.bb_label = bb.bb_label` by
    (qpat_x_assum `_ with bb_instructions := _ = _`
      (mp_tac o AP_TERM ``\b:basic_block. b.bb_label``) >> simp[]) >>
  metis_tac[same_label_same_block]
QED

Theorem expansion_def_dominates_uses:
  wf_function fn /\
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb))
                        fn.fn_blocks /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  (!bb. MEM bb fn.fn_blocks ==> LENGTH (chunkf bb) = LENGTH bb.bb_instructions) /\
  (!bb i. MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions ==>
    i < LENGTH (chunkf bb) /\
    ?ni. MEM ni (EL i (chunkf bb)) /\
         ni.inst_outputs = (EL i bb.bb_instructions).inst_outputs) /\
  (!bb i j. MEM bb fn.fn_blocks /\ i < LENGTH bb.bb_instructions /\
     j < LENGTH (EL i (chunkf bb)) ==>
     if (EL j (EL i (chunkf bb))).inst_opcode = PHI then
       phi_edge_uses_wf fn bb (EL j (EL i (chunkf bb)))
     else !v. MEM (Var v) (EL j (EL i (chunkf bb))).inst_operands ==>
       def_available_at fn bb (SOME (EL i bb.bb_instructions)) v \/
       (fn_reachable fn bb.bb_label /\
        ?h. h < j /\ MEM v (EL h (EL i (chunkf bb))).inst_outputs)) ==>
  def_dominates_uses fn'
Proof
  strip_tac >>
  `!d n. fn_dominates fn' d n <=> fn_dominates fn d n` by
    metis_tac[expansion_dominates] >>
  simp[def_dominates_uses_def, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  qpat_x_assum `MEM _ (FLAT (chunkf bb))`
    (strip_assume_tac o REWRITE_RULE [MEM_FLAT, MEM_EL]) >>
  gvs[] >>
  rename1 `i < LENGTH bb.bb_instructions` >>
  rename1 `j < LENGTH (EL i (chunkf bb))` >>
  qpat_x_assum `!bb i j. _ ==> _`
    (qspecl_then [`bb`,`i`,`j`] mp_tac) >> simp[] >>
  Cases_on `(EL j (EL i (chunkf bb))).inst_opcode = PHI` >> simp[]
  >- (simp[phi_edge_uses_wf_def] >> strip_tac >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac `pred_bb with bb_instructions := FLAT (chunkf pred_bb)` >>
      simp[MEM_MAP] >>
      conj_tac >- metis_tac[MEM_MAP] >>
      conj_tac >- (qexists_tac `(pred,v)` >> simp[]) >>
      irule expansion_available_end >> qexists_tac `fn` >> simp[]) >>
  strip_tac >> rpt strip_tac >>
  first_x_assum drule >> strip_tac
  >- (irule expansion_available_point >> metis_tac[]) >>
  `i < LENGTH (chunkf bb)` by simp[] >>
  `h < LENGTH (EL i (chunkf bb))` by decide_tac >>
  simp[def_available_at_def] >>
  qexistsl [`bb with bb_instructions := FLAT (chunkf bb)`,
            `EL h (EL i (chunkf bb))`] >>
  simp[MEM_MAP, MEM_FLAT] >>
  conj_tac >- metis_tac[MEM_MAP] >>
  conj_tac >- (qexists_tac `EL i (chunkf bb)` >> simp[EL_MEM]) >>
  conj_tac >- metis_tac[sue_reachable_self_dominates] >>
  qexistsl [`sue_segment_offset (chunkf bb) i + h`,
            `sue_segment_offset (chunkf bb) i + j`] >>
  simp[sue_segment_offset_el, sue_segment_position_bound]
QED

Theorem expansion_all_reachable:
  all_reachable fn /\
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb))
    fn.fn_blocks /\
  fn_cfg_edge fn' = fn_cfg_edge fn ==>
  all_reachable fn'
Proof
  strip_tac >> drule expansion_entry >> strip_tac >>
  fs[all_reachable_def, fn_reachable_def, MEM_MAP] >> rw[] >> simp[] >> metis_tac[]
QED

Theorem instruction_map_dominance:
  wf_function fn /\ def_dominates_uses fn /\
  fn'.fn_blocks = MAP (\bb. bb with bb_instructions := MAP g bb.bb_instructions)
    fn.fn_blocks /\
  (!i. (g i).inst_outputs = i.inst_outputs /\
       get_successors (g i) = get_successors i /\
       ((g i).inst_opcode = PHI <=> i.inst_opcode = PHI) /\
       (i.inst_opcode = PHI ==> g i = i) /\
       (!v. MEM (Var v) (g i).inst_operands ==> MEM (Var v) i.inst_operands)) ==>
  def_dominates_uses fn' /\ (all_reachable fn ==> all_reachable fn')
Proof
  strip_tac >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
     simp[MAP_EQ_f] >> rpt strip_tac >>
     rename1 `MEM bb fn.fn_blocks` >>
     Cases_on `bb.bb_instructions` >> simp[bb_succs_def] >>
     pure_once_rewrite_tac[GSYM (CONJUNCT2 MAP)] >> simp[LAST_MAP]) >>
  `fn'.fn_blocks =
     MAP (\bb. bb with bb_instructions := FLAT (MAP (\i. [g i]) bb.bb_instructions))
       fn.fn_blocks` by simp[flat_map_singleton] >>
  conj_tac >-
    (irule expansion_def_dominates_uses >>
     qexistsl [`\bb. MAP (\i. [g i]) bb.bb_instructions`,`fn`] >>
     simp[flat_map_singleton, EL_MAP] >>
     rpt strip_tac >> gvs[EL_MAP] >>
     rename1 `i < LENGTH bb.bb_instructions` >>
     qpat_x_assum `def_dominates_uses fn` mp_tac >>
     simp[def_dominates_uses_def] >>
     disch_then (qspecl_then [`bb`,`EL i bb.bb_instructions`] mp_tac) >>
     simp[EL_MEM] >>
     Cases_on `(EL i bb.bb_instructions).inst_opcode = PHI` >> simp[]) >>
  strip_tac >> irule expansion_all_reachable >>
  qexistsl [`\bb. MAP (\i. [g i]) bb.bb_instructions`,`fn`] >>
  simp[flat_map_singleton]
QED
