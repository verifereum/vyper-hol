Theory rtaWeakSsa
Ancestors
  rtaDefs rtaSupplyProofs cfgTransform venomExecProps venomInst
  venomWf venomWfProps venomWeakSsaDefs venomFnScheduleRunner
  venomState simplifyCfgDataflow list rich_list

Overload rta_block_image[local] = ``\src dst.
  dst.bb_label = src.bb_label /\
  (dst.bb_instructions = src.bb_instructions \/
   ?lbl sp sp'. rta_transform_insts_supply lbl sp src.bb_instructions =
     (dst.bb_instructions,sp'))``

Triviality rta_insts_rewritten_once:
  rta_transform_insts_supply lbl sp xs = (ys,sp') /\
  rta_transform_insts_supply next s ys = (zs,s') ==>
  ys = xs \/ zs = ys
Proof
  qspec_then `xs` strip_assume_tac SNOC_CASES >>
  gvs[rta_transform_insts_supply_def, SNOC_APPEND, REVERSE_APPEND] >>
  Cases_on `rta_transform_inst_supply lbl sp x` >> gvs[] >>
  strip_tac >> gvs[] >>
  drule rta_transform_inst_supply_cases >> strip_tac >>
  gvs[REVERSE_APPEND, rta_transform_inst_supply_non_jnz, mk_jmp_inst_def]
QED

Triviality rta_replace_block_image:
  ALL_DISTINCT (MAP (\b. b.bb_label) original) /\
  LIST_REL rta_block_image original blocks /\
  lookup_block pred blocks = SOME bb /\
  rta_transform_insts_supply lbl sp bb.bb_instructions = (insts,sp') ==>
  LIST_REL rta_block_image original
    (replace_block pred (bb with bb_instructions := insts) blocks)
Proof
  simp[LIST_REL_EL_EQN, replace_block_def, EL_MAP] >>
  strip_tac >>
  `MAP (\b. b.bb_label) original = MAP (\b. b.bb_label) blocks` by
    (simp[LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]) >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  `lookup_block pred blocks = SOME (EL n blocks)` by
    (irule MEM_lookup_block >> simp[EL_MEM] >> metis_tac[]) >>
  gvs[] >> metis_tac[rta_insts_rewritten_once]
QED

Triviality rta_block_images_refl[simp]:
  LIST_REL rta_block_image bbs bbs
Proof
  simp[LIST_REL_EL_EQN]
QED

Triviality rta_blocks_image:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) ==>
  LIST_REL rta_block_image bbs (FST (rta_transform_blocks_supply fn s bbs))
Proof
  strip_tac >>
  Cases_on `FILTER is_simple_revert_block fn.fn_blocks`
  >- simp[rta_transform_blocks_supply_def, LIST_REL_EL_EQN] >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"] >>
  qmatch_goalsub_abbrev_tac `FOLDL outer (bbs,s) (h::t)` >>
  qspecl_then [`\acc. LIST_REL rta_block_image bbs (FST acc)`,
    `outer`, `outer`, `h::t`, `(bbs,s)`] mp_tac FOLDL_CONG_invariant >>
  simp[] >> disch_then irule >> simp[Abbr `outer`] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `FST (FOLDL inner (a0,a1) pred_list)` >>
  qspecl_then [`\acc. LIST_REL rta_block_image bbs (FST acc)`,
    `inner`, `inner`, `pred_list`, `(a0,a1)`] mp_tac FOLDL_CONG_invariant >>
  simp[] >> disch_then irule >> simp[Abbr `inner`] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  pairarg_tac >> gvs[] >> IF_CASES_TAC >> gvs[] >>
  irule rta_replace_block_image >> simp[LIST_REL_EL_EQN] >> metis_tac[]
QED

Triviality rta_block_image_cases:
  rta_block_image src dst ==>
  dst.bb_label = src.bb_label /\
  (dst.bb_instructions = src.bb_instructions \/
   ?prefix term cond a b.
     src.bb_instructions = prefix ++ [term] /\
     term.inst_opcode = JNZ /\ term.inst_operands = [cond; Label a; Label b] /\
     ((?iz as tmp. dst.bb_instructions =
        prefix ++ [mk_iszero_inst iz cond tmp; mk_assert_inst as (Var tmp);
                   mk_jmp_inst term.inst_id b]) \/
      (?as. dst.bb_instructions =
        prefix ++ [mk_assert_inst as cond; mk_jmp_inst term.inst_id a])))
Proof
  simp[] >> strip_tac >> gvs[] >>
  qspec_then `src.bb_instructions` strip_assume_tac SNOC_CASES >>
  gvs[rta_transform_insts_supply_def, SNOC_APPEND, REVERSE_APPEND] >>
  Cases_on `rta_transform_inst_supply lbl sp x` >> gvs[] >>
  drule rta_transform_inst_supply_cases >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Triviality rta_block_edges_and_phis:
  rta_block_image src dst ==>
  (!l. MEM l (bb_succs dst) ==> MEM l (bb_succs src)) /\
  (!i. i.inst_opcode = PHI ==>
       (MEM i dst.bb_instructions <=> MEM i src.bb_instructions))
Proof
  strip_tac >> mp_tac (Q.INST [`src` |-> `src`, `dst` |-> `dst`] rta_block_image_cases) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> gvs[] >>
  gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def,
      bb_succs_def, get_successors_def, get_label_def, LAST_APPEND_CONS,
      is_terminator_def, MEM_APPEND] >>
  rpt strip_tac >> Cases_on `prefix` >>
  gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def,
      get_label_def, LAST_APPEND_CONS, LAST_CONS_cond, is_terminator_def] >>
  Cases_on `IS_SOME (get_label cond)` >> gvs[] >> eq_tac >> strip_tac >> gvs[]
QED

Triviality rta_block_defined_outputs:
  rta_block_image src dst /\ EVERY inst_wf src.bb_instructions /\
  MEM i src.bb_instructions /\ MEM v i.inst_outputs ==>
  MEM i dst.bb_instructions
Proof
  strip_tac >> mp_tac (Q.INST [`src` |-> `src`, `dst` |-> `dst`] rta_block_image_cases) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> gvs[] >>
  fs[EVERY_MEM, MEM_APPEND] >> rpt strip_tac >>
  gvs[inst_wf_def]
QED

Overload block_def_before[local] = ``\bb use v.
  ?i. i < LENGTH bb.bb_instructions /\
      MEM v (EL i bb.bb_instructions).inst_outputs /\
      case use of
        NONE => T
      | SOME use_inst =>
          ?j. i < j /\ j < LENGTH bb.bb_instructions /\
              EL j bb.bb_instructions = use_inst``

Triviality rta_block_def_at_exit:
  rta_block_image src dst /\ EVERY inst_wf src.bb_instructions /\
  block_def_before src NONE v ==>
  block_def_before dst NONE v
Proof
  simp[] >> strip_tac >>
  `MEM (EL i src.bb_instructions) dst.bb_instructions` by
    metis_tac[EL_MEM, rta_block_defined_outputs] >>
  gvs[MEM_EL] >> metis_tac[]
QED

Triviality rta_retained_use_definition:
  bb_well_formed src /\ src.bb_instructions = prefix ++ [term] /\
  dst.bb_instructions = prefix ++ out /\
  term.inst_opcode = JNZ /\ MEM use prefix /\
  block_def_before src (SOME use) v ==>
  block_def_before dst (SOME use) v
Proof
  simp[] >> strip_tac >> gvs[] >>
  `j < LENGTH prefix` by
    (spose_not_then assume_tac >>
     `j = LENGTH prefix` by decide_tac >> gvs[EL_APPEND_EQN] >>
     qpat_x_assum `MEM term prefix` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `n < LENGTH prefix` >>
     fs[bb_well_formed_def] >>
     qpat_x_assum `!k. _ /\ is_terminator _.inst_opcode ==> _`
       (qspec_then `n` mp_tac) >>
     simp[EL_APPEND_EQN] >> gvs[is_terminator_def]) >>
  `i < LENGTH prefix` by decide_tac >>
  fs[EL_APPEND_EQN] >>
  qexists_tac `i` >> simp[EL_APPEND_EQN] >>
  qexists_tac `j` >> simp[EL_APPEND_EQN]
QED

Triviality rta_jnz_use_definition:
  src.bb_instructions = prefix ++ [term] /\
  dst.bb_instructions = prefix ++ (use::tail) /\
  block_def_before src (SOME term) v ==>
  block_def_before dst (SOME use) v
Proof
  simp[] >> strip_tac >> gvs[] >>
  `i < LENGTH prefix` by decide_tac >>
  fs[EL_APPEND_EQN] >>
  qexists_tac `i` >> simp[EL_APPEND_EQN] >>
  qexists_tac `LENGTH prefix` >> simp[EL_APPEND_EQN]
QED

Triviality rta_block_use_definition:
  rta_block_image src dst /\
  bb_well_formed src /\ MEM inst dst.bb_instructions /\ inst.inst_opcode <> PHI /\
  MEM (Var v) inst.inst_operands ==>
  block_def_before dst (SOME inst) v \/
  ?old. MEM old src.bb_instructions /\ old.inst_opcode <> PHI /\
        MEM (Var v) old.inst_operands /\
        (block_def_before src (SOME old) v ==> block_def_before dst (SOME inst) v)
Proof
  strip_tac
  >- (disj2_tac >> qexists_tac `inst` >> metis_tac[]) >>
  Cases_on `dst.bb_instructions = src.bb_instructions`
  >- (disj2_tac >> qexists_tac `inst` >> metis_tac[]) >>
  mp_tac (Q.INST [`src` |-> `src`, `dst` |-> `dst`] rta_block_image_cases) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> gvs[] >>
  gvs[MEM_APPEND] >> rpt strip_tac
  >>~- ([`MEM inst prefix`, `MEM (Var v) inst.inst_operands`],
        disj2_tac >> qexists_tac `inst` >> simp[MEM_APPEND] >>
        qmatch_asmsub_abbrev_tac `dst.bb_instructions = prefix ++ tail` >>
        mp_tac (Q.INST [`out` |-> `tail`, `use` |-> `inst`]
          rta_retained_use_definition) >> simp[Abbr `tail`]) >>
  gvs[mk_jmp_inst_def]
  >~ [`MEM (Var v) (mk_iszero_inst _ _ _).inst_operands`]
  >- (gvs[mk_iszero_inst_def] >>
    disj2_tac >> qexists_tac `term` >> simp[] >>
    mp_tac (Q.INST [`src` |-> `src`, `dst` |-> `dst`,
      `prefix` |-> `prefix`, `term` |-> `term`, `use` |-> `mk_iszero_inst iz (Var v) tmp`,
      `tail` |-> `[mk_assert_inst as (Var tmp); mk_jmp_inst term.inst_id b]`,
      `v` |-> `v`] rta_jnz_use_definition) >>
    simp[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def])
  >~ [`MEM (Var v) (mk_assert_inst _ (Var _)).inst_operands`]
  >- (gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def] >>
    disj1_tac >> qexists_tac `LENGTH prefix` >> simp[EL_APPEND_EQN] >>
    qexists_tac `SUC (LENGTH prefix)` >> simp[EL_APPEND_EQN, arithmeticTheory.ADD1]) >>
  gvs[mk_assert_inst_def] >>
  disj2_tac >> qexists_tac `term` >> simp[] >>
  mp_tac (Q.INST [`src` |-> `src`, `dst` |-> `dst`,
    `prefix` |-> `prefix`, `term` |-> `term`, `use` |-> `mk_assert_inst as (Var v)`,
    `tail` |-> `[mk_jmp_inst term.inst_id a]`, `v` |-> `v`]
    rta_jnz_use_definition) >> simp[mk_assert_inst_def, mk_jmp_inst_def]
QED

Triviality rta_function_image:
  wf_function fn /\ rta_transform_function_supply s fn = (fn',s') ==>
  LIST_REL rta_block_image fn.fn_blocks fn'.fn_blocks
Proof
  strip_tac >> fs[wf_function_def, fn_labels_def] >>
  mp_tac (Q.INST [`s` |-> `s`, `fn` |-> `fn`, `bbs` |-> `fn.fn_blocks`] rta_blocks_image) >>
  gvs[rta_transform_function_supply_def, AllCaseEqs()]
QED

Triviality rta_entry_label:
  LIST_REL rta_block_image fn.fn_blocks fn'.fn_blocks ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED

Triviality rta_edge_origin:
  LIST_REL rta_block_image fn.fn_blocks fn'.fn_blocks /\
  fn_cfg_edge fn' a b ==> fn_cfg_edge fn a b
Proof
  simp[fn_cfg_edge_def] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  qexists_tac `x` >>
  metis_tac[rta_block_edges_and_phis]
QED

Triviality rta_def_on_all_paths:
  LIST_REL rta_block_image fn.fn_blocks fn'.fn_blocks /\ fn_inst_wf fn /\
  bb'.bb_label = bb.bb_label /\
  (block_def_before bb use v ==> block_def_before bb' use' v) /\
  def_on_all_paths fn bb use v ==>
  def_on_all_paths fn' bb' use' v
Proof
  strip_tac >>
  `fn_entry_label fn' = fn_entry_label fn` by metis_tac[rta_entry_label] >>
  `!path. is_fn_path fn' path ==> is_fn_path fn path` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `fn'` |-> `fn`] is_fn_path_edge_mono) >>
     metis_tac[rta_edge_origin]) >>
  fs[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `!path. is_fn_path fn path /\ _ ==> _`
    (qspec_then `path` mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac)
  >- (disj1_tac >> drule_all LIST_REL_MEM_IMP >>
      disch_then (qx_choose_then `def_bb'` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
      `EVERY inst_wf def_bb.bb_instructions` by
        metis_tac[fn_inst_wf_def, EVERY_MEM] >>
      `MEM def_inst def_bb'.bb_instructions` by
        metis_tac[rta_block_defined_outputs] >>
      qexistsl_tac [`k`, `def_bb'`, `def_inst`] >> fs[]) >>
  disj2_tac >> metis_tac[]
QED

Triviality rta_defs_reach_uses:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  LIST_REL rta_block_image fn.fn_blocks fn'.fn_blocks ==>
  fn_defs_reach_uses fn'
Proof
  simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >>
  disch_then (qx_choose_then `old_bb` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `bb.bb_label = old_bb.bb_label` by fs[] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (rpt strip_tac >>
      `MEM inst old_bb.bb_instructions` by metis_tac[rta_block_edges_and_phis] >>
      drule_all LIST_REL_MEM_IMP_R >>
      disch_then (qx_choose_then `old_pred` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
      `pred_bb.bb_label = old_pred.bb_label` by fs[] >>
      `EVERY inst_wf old_pred.bb_instructions` by metis_tac[fn_inst_wf_def, EVERY_MEM] >>
      `fn_cfg_edge fn old_pred.bb_label old_bb.bb_label` by
        metis_tac[rta_edge_origin] >>
      `def_on_all_paths fn old_pred NONE v` by metis_tac[] >>
      irule rta_def_on_all_paths >>
      qexistsl_tac [`old_pred`, `fn`, `NONE:instruction option`] >>
      metis_tac[rta_block_def_at_exit]) >>
  rpt strip_tac >>
  `bb_well_formed old_bb` by metis_tac[wf_function_def, EVERY_MEM] >>
  mp_tac (Q.INST [`src` |-> `old_bb`, `dst` |-> `bb`,
    `inst` |-> `inst`, `v` |-> `v`] rta_block_use_definition) >>
  impl_tac >- (fs[] >> metis_tac[]) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (simp[def_on_all_paths_def] >> metis_tac[]) >>
  rename1 `MEM old_inst old_bb.bb_instructions` >>
  `def_on_all_paths fn old_bb (SOME old_inst) v` by metis_tac[] >>
  irule rta_def_on_all_paths >>
  qexistsl_tac [`old_bb`, `fn`, `SOME old_inst`] >> metis_tac[]
QED

Theorem rta_preserves_ssa_weak:
  wf_function fn /\ fn_inst_wf fn /\ ssa_weak fn /\ ir_supply_covers_fn s fn ==>
  ssa_weak (FST (rta_transform_function_supply s fn))
Proof
  strip_tac >> Cases_on `rta_transform_function_supply s fn` >> simp[] >>
  `LIST_REL rta_block_image fn.fn_blocks q.fn_blocks` by
    metis_tac[rta_function_image] >>
  fs[ssa_weak_def] >>
  simp[ssa_weak_def] >> conj_tac
  >- (mp_tac (Q.SPECL [`s`, `fn`] rta_transform_function_supply_ssa_form) >>
      fs[wf_function_def]) >>
  conj_tac >- metis_tac[rta_defs_reach_uses] >>
  simp[fn_phis_cover_preds_def] >>
  rpt conj_tac >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  metis_tac[rta_edge_origin, rta_block_edges_and_phis, fn_phis_cover_preds_def]
QED
