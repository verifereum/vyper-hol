Theory affineFoldingWfSsa
Ancestors
  affineFoldingDefs affineFoldingProofs affineFoldingBoundary
  venomInst venomWf dfgDefs list cfgWf
  algebraicOptSsaTransport indexedLists
  algebraicOptFreshnessProofs[qualified,ignore_grammar]
  simplifyCfgGraphShape
  cfgReachability[qualified,ignore_grammar] cfgNormBase[qualified,ignore_grammar]

Triviality af_instruction_shape:
  get_successors (af_transform_inst dfg info inst) = get_successors inst /\
  (af_transform_inst dfg info inst).inst_outputs = inst.inst_outputs
Proof
  simp[af_transform_inst_outputs] >>
  Cases_on `af_rewrite_inst dfg info inst` >> simp[af_transform_inst_def] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[get_successors_def, is_terminator_def]
QED

Triviality af_visit_edges:
  b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions /\
  bb = EL b cur.fn_blocks /\
  bb' = bb with bb_instructions :=
    LUPDATE (af_transform_inst dfg info (EL i bb.bb_instructions)) i bb.bb_instructions ==>
  fn_cfg_edge (cur with fn_blocks := LUPDATE bb' b cur.fn_blocks) = fn_cfg_edge cur
Proof
  strip_tac >> irule o1MakeSsaCfgTheory.cfg_blocks_edges >>
  `i < LENGTH bb.bb_instructions` by simp[] >>
  `LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions` by simp[] >>
  `bb'.bb_instructions <> [] /\ bb.bb_instructions <> []` by
    (Cases_on `bb.bb_instructions` >> Cases_on `bb'.bb_instructions` >> fs[]) >>
  `bb_succs bb' = bb_succs bb` by
    (qpat_x_assum `bb = EL b _` kall_tac >>
     qpat_x_assum `bb' = _` mp_tac >>
     asm_simp_tac bool_ss [cfgNormBaseTheory.bb_succs_nonempty, LAST_EL] >>
     strip_tac >> simp[EL_LUPDATE] >> rw[af_instruction_shape]) >>
  simp[LUPDATE_MAP] >> irule LIST_EQ >>
  rw[EL_MAP, EL_LUPDATE] >> gvs[]
QED

Triviality af_flat_singletons:
  FLAT (MAPi (\n j. [g n j]) ls) = MAPi g ls
Proof
  qid_spec_tac `g` >> Induct_on `ls` >> simp[combinTheory.o_DEF] >>
  gen_tac >> irule LIST_EQ >> simp[]
QED

Triviality af_visit_dominates_uses:
  wf_function cur /\ wf_ssa cur /\
  b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions /\
  bb = EL b cur.fn_blocks /\
  bb' = bb with bb_instructions :=
    LUPDATE (af_transform_inst (dfg_build_function cur) info (EL i bb.bb_instructions))
      i bb.bb_instructions ==>
  def_dominates_uses (cur with fn_blocks := LUPDATE bb' b cur.fn_blocks)
Proof
  strip_tac >>
  qabbrev_tac `rewrite_at = \block n j.
    if block = bb /\ n = i then af_transform_inst (dfg_build_function cur) info j else j` >>
  qabbrev_tac `chunkf = \block. MAPi (\n j. [rewrite_at block n j]) block.bb_instructions` >>
  `ALL_DISTINCT cur.fn_blocks` by (fs[wf_function_def, fn_labels_def] >> metis_tac[ALL_DISTINCT_MAP]) >>
  `!block. FLAT (chunkf block) = MAPi (rewrite_at block) block.bb_instructions` by
    (simp[Abbr `chunkf`, af_flat_singletons] >> gen_tac >> irule LIST_EQ >> simp[]) >>
  `LUPDATE bb' b cur.fn_blocks =
     MAP (\block. block with bb_instructions := FLAT (chunkf block)) cur.fn_blocks` by
    (irule LIST_EQ >>
     simp[EL_MAP, EL_LUPDATE, basic_block_component_equality] >>
     rpt strip_tac >> rename1 `n < LENGTH cur.fn_blocks` >>
     `(EL n cur.fn_blocks = bb) <=> n = b` by
       (eq_tac >- metis_tac[ALL_DISTINCT_EL_IMP] >> simp[]) >>
     Cases_on `n = b` >> gvs[] >>
     irule LIST_EQ >> simp[Abbr `rewrite_at`, EL_MAPi, EL_LUPDATE] >> rw[]) >>
  `fn_cfg_edge (cur with fn_blocks := LUPDATE bb' b cur.fn_blocks) = fn_cfg_edge cur` by
    (irule af_visit_edges >> asm_simp_tac bool_ss [] >>
     qexistsl [`dfg_build_function cur`, `i`, `info`] >> simp[]) >>
  irule expansion_def_dominates_uses >>
  qexistsl [`chunkf`, `cur`] >> simp[Abbr `chunkf`, EL_MAPi] >>
  reverse conj_tac >- (rw[Abbr `rewrite_at`] >> simp[af_transform_inst_outputs]) >>
  qx_genl_tac [`old_bb`, `k`, `j`] >> strip_tac >>
  `EL k (MAPi (\n x. [rewrite_at old_bb n x]) old_bb.bb_instructions) =
     [rewrite_at old_bb k (EL k old_bb.bb_instructions)]` by simp[] >>
  `j = 0` by (qpat_x_assum `j < LENGTH _` mp_tac >> simp[]) >> fs[] >>
  qabbrev_tac `inst = EL k old_bb.bb_instructions` >>
  `MEM inst old_bb.bb_instructions` by simp[Abbr `inst`, EL_MEM] >>
  `if inst.inst_opcode = PHI then phi_edge_uses_wf cur old_bb inst
   else !v. MEM (Var v) inst.inst_operands ==>
            def_available_at cur old_bb (SOME inst) v` by metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  Cases_on `old_bb = bb /\ k = i` >> simp[Abbr `rewrite_at`]
  >- (Cases_on `inst.inst_opcode = PHI` >- gvs[af_transform_inst_def] >>
      simp[af_transform_inst_not_phi] >>
      Cases_on `af_rewrite_inst (dfg_build_function cur) info inst` >>
      gvs[af_transform_inst_def, AllCaseEqs()] >>
      metis_tac[af_rewrite_operands_available]) >>
  Cases_on `inst.inst_opcode = PHI` >> metis_tac[]
QED

Triviality af_visit_projection:
  b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions /\
  bb = EL b cur.fn_blocks /\
  bb' = bb with bb_instructions := LUPDATE inst i bb.bb_instructions /\
  p inst = p (EL i bb.bb_instructions) ==>
  MAP (\blk. (blk.bb_label, MAP p blk.bb_instructions)) (LUPDATE bb' b cur.fn_blocks) =
  MAP (\blk. (blk.bb_label, MAP p blk.bb_instructions)) cur.fn_blocks
Proof
  strip_tac >>
  `MAP p bb'.bb_instructions = MAP p bb.bb_instructions` by
    (simp[LUPDATE_MAP] >> rw[LIST_EQ_REWRITE, EL_LUPDATE, EL_MAP] >> IF_CASES_TAC >> fs[]) >>
  irule LIST_EQ >> simp[] >> rw[EL_LUPDATE, EL_MAP] >> IF_CASES_TAC >> fs[]
QED

Triviality af_visit_inst_wf:
  fn_inst_wf cur /\
  b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions /\
  bb = EL b cur.fn_blocks /\
  bb' = bb with bb_instructions :=
    LUPDATE (af_transform_inst dfg info (EL i bb.bb_instructions)) i bb.bb_instructions ==>
  fn_inst_wf (cur with fn_blocks := LUPDATE bb' b cur.fn_blocks)
Proof
  rpt strip_tac >> fs[fn_inst_wf_def] >> rpt strip_tac >>
  drule MEM_LUPDATE_E >> strip_tac
  >- (gvs[] >> drule MEM_LUPDATE_E >> strip_tac
      >- (`inst_wf (EL i (EL b cur.fn_blocks).bb_instructions)` by metis_tac[EL_MEM] >>
          Cases_on `af_rewrite_inst dfg info (EL i (EL b cur.fn_blocks).bb_instructions)` >>
          simp[af_transform_inst_def] >>
          drule af_rewrite_inst_cases >> strip_tac >> simp[inst_wf_def]) >>
      metis_tac[EL_MEM]) >>
  metis_tac[]
QED

Triviality af_ssa_projection:
  MAP (\bb. (bb.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) bb.bb_instructions))
    gn.fn_blocks =
  MAP (\bb. (bb.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) bb.bb_instructions))
    fn.fn_blocks ==>
  ssa_form gn = ssa_form fn
Proof
  disch_then (mp_tac o Q.AP_TERM `\xs. MAP (MAP FST o SND) xs`) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, ssa_form_def, fn_insts_def,
       venomFnInstsProofsTheory.fn_insts_blocks_flat, rich_listTheory.MAP_FLAT]
QED

Triviality af_fold_wf:
  wf_function fn /\ wf_ssa fn ==>
  wf_function (af_transform_function fn) /\
  wf_ssa (af_transform_function fn) /\
  (fn_inst_wf fn ==> fn_inst_wf (af_transform_function fn)) /\
  fn_cfg_edge (af_transform_function fn) = fn_cfg_edge fn /\
  MAP (\bb. (bb.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) bb.bb_instructions))
    (af_transform_function fn).fn_blocks =
  MAP (\bb. (bb.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) bb.bb_instructions))
    fn.fn_blocks
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE (Q.SPECL
    [`\gn. wf_function gn /\ wf_ssa gn /\ (fn_inst_wf fn ==> fn_inst_wf gn) /\
       fn_cfg_edge gn = fn_cfg_edge fn /\
       MAP (\bb. (bb.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) bb.bb_instructions))
         gn.fn_blocks =
       MAP (\bb. (bb.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) bb.bb_instructions))
         fn.fn_blocks`, `fn`] af_transform_function_preserves)) >>
  asm_rewrite_tac [] >> rpt gen_tac >> strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  qabbrev_tac `bb = EL b cur.fn_blocks` >>
  qabbrev_tac `info = af_compute_fn_var_info fn` >>
  qabbrev_tac `old = EL i bb.bb_instructions` >>
  qabbrev_tac `new = af_transform_inst (dfg_build_function cur) info old` >>
  qabbrev_tac `bb' = bb with bb_instructions := LUPDATE new i bb.bb_instructions` >>
  qabbrev_tac `gn = cur with fn_blocks := LUPDATE bb' b cur.fn_blocks` >>
  `wf_function gn` by simp[Abbr `gn`, Abbr `bb'`, Abbr `new`, Abbr `old`, Abbr `bb`,
                           af_visit_wf_function] >>
  `MAP (\blk. (blk.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) blk.bb_instructions))
     gn.fn_blocks =
   MAP (\blk. (blk.bb_label, MAP (\x. (x.inst_outputs, x.inst_opcode = PHI)) blk.bb_instructions))
     cur.fn_blocks` by
    (simp_tac (srw_ss()) [Abbr `gn`] >>
     match_mp_tac (Q.INST [`bb` |-> `bb`, `i` |-> `i`, `inst` |-> `new`] af_visit_projection) >>
     simp[Abbr `bb'`, Abbr `new`, Abbr `old`, Abbr `bb`, af_transform_inst_outputs] >>
     Cases_on `(EL i (EL b cur.fn_blocks).bb_instructions).inst_opcode = PHI` >>
     simp[af_transform_inst_def, af_transform_inst_not_phi]) >>
  `ssa_form gn` by metis_tac[af_ssa_projection, wf_ssa_def] >>
  `def_dominates_uses gn` by
    (simp[Abbr `gn`] >>
     match_mp_tac (Q.INST [`bb` |-> `bb`, `i` |-> `i`, `info` |-> `info`] af_visit_dominates_uses) >>
     simp[Abbr `bb'`, Abbr `new`, Abbr `old`, Abbr `bb`]) >>
  `fn_cfg_edge gn = fn_cfg_edge cur` by
    (simp_tac (srw_ss()) [Abbr `gn`] >>
     match_mp_tac (Q.INST [`bb` |-> `bb`, `i` |-> `i`,
       `dfg` |-> `dfg_build_function cur`, `info` |-> `info`] af_visit_edges) >>
     simp[Abbr `bb'`, Abbr `new`, Abbr `old`, Abbr `bb`]) >>
  simp[wf_ssa_def] >> strip_tac >>
  simp[Abbr `gn`] >>
  match_mp_tac (Q.INST [`bb` |-> `bb`, `i` |-> `i`,
    `dfg` |-> `dfg_build_function cur`, `info` |-> `info`] af_visit_inst_wf) >>
  simp[Abbr `bb'`, Abbr `new`, Abbr `old`, Abbr `bb`]
QED

Theorem af_transform_operands_available:
  !fn b i v.
    wf_function fn /\ wf_ssa fn /\
    b < LENGTH fn.fn_blocks /\ i < LENGTH (EL b fn.fn_blocks).bb_instructions /\
    (EL i (EL b fn.fn_blocks).bb_instructions).inst_opcode <> PHI /\
    MEM (Var v) (EL i (EL b (af_transform_function fn).fn_blocks).bb_instructions).inst_operands ==>
    def_available_at fn (EL b fn.fn_blocks)
      (SOME (EL i (EL b fn.fn_blocks).bb_instructions)) v
Proof
  rpt gen_tac >> strip_tac >> drule_all af_fold_wf >> strip_tac >>
  qabbrev_tac `gn = af_transform_function fn` >>
  `LENGTH gn.fn_blocks = LENGTH fn.fn_blocks /\
   !n. n < LENGTH fn.fn_blocks ==>
     (EL n gn.fn_blocks).bb_label = (EL n fn.fn_blocks).bb_label /\
     LENGTH (EL n gn.fn_blocks).bb_instructions = LENGTH (EL n fn.fn_blocks).bb_instructions /\
     !k. k < LENGTH (EL n fn.fn_blocks).bb_instructions ==>
       (EL k (EL n gn.fn_blocks).bb_instructions).inst_outputs =
         (EL k (EL n fn.fn_blocks).bb_instructions).inst_outputs /\
       ((EL k (EL n gn.fn_blocks).bb_instructions).inst_opcode = PHI <=>
        (EL k (EL n fn.fn_blocks).bb_instructions).inst_opcode = PHI)` by
    (qpat_assum `MAP _ gn.fn_blocks = _`
       (assume_tac o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `LENGTH`) >>
     simp[] >> qx_gen_tac `n` >> strip_tac >>
     `n < LENGTH gn.fn_blocks` by simp[] >>
     qpat_x_assum `MAP _ gn.fn_blocks = _` (mp_tac o Q.AP_TERM `EL n`) >>
     simp[EL_MAP] >> strip_tac >>
     qpat_assum `MAP _ (EL n gn.fn_blocks).bb_instructions = _`
       (assume_tac o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `LENGTH`) >>
     simp[] >> qx_gen_tac `k` >> strip_tac >>
     `k < LENGTH (EL n gn.fn_blocks).bb_instructions` by simp[] >>
     qpat_x_assum `MAP _ (EL n gn.fn_blocks).bb_instructions = _`
       (mp_tac o Q.AP_TERM `EL k`) >> simp[EL_MAP]) >>
  `fn_entry_label gn = fn_entry_label fn` by
    (`MAP (\bb. bb.bb_label) gn.fn_blocks = MAP (\bb. bb.bb_label) fn.fn_blocks` by
       simp[Abbr `gn`, af_transform_function_labels] >>
     qpat_x_assum `MAP (\bb. bb.bb_label) gn.fn_blocks = _` mp_tac >>
     Cases_on `gn.fn_blocks` >> Cases_on `fn.fn_blocks` >> simp[fn_entry_label_def, entry_block_def]) >>
  `!path. is_fn_path gn path <=> is_fn_path fn path` by
    (Induct >> simp[is_fn_path_def] >> Cases_on `path` >> simp[is_fn_path_def]) >>
  `!d n. fn_dominates gn d n <=> fn_dominates fn d n` by
    simp[fn_dominates_def, fn_reachable_def] >>
  `b < LENGTH gn.fn_blocks /\ i < LENGTH (EL b gn.fn_blocks).bb_instructions /\
   (EL i (EL b gn.fn_blocks).bb_instructions).inst_opcode <> PHI` by metis_tac[] >>
  qabbrev_tac `dst = EL b gn.fn_blocks` >>
  `MEM dst gn.fn_blocks /\ MEM (EL i dst.bb_instructions) dst.bb_instructions` by
    simp[Abbr `dst`, EL_MEM] >>
  `def_available_at gn dst (SOME (EL i dst.bb_instructions)) v` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  drule_all algebraicOptFreshnessProofsTheory.ao_available_at_index >> strip_tac >>
  qpat_x_assum `MEM db gn.fn_blocks` mp_tac >> simp[MEM_EL] >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  `?k. k < LENGTH db.bb_instructions /\ EL k db.bb_instructions = di /\ (db = dst ==> k < i)` by
    (Cases_on `db = dst` >- (gvs[] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
     metis_tac[MEM_EL]) >>
  `d < LENGTH fn.fn_blocks /\ k < LENGTH (EL d fn.fn_blocks).bb_instructions` by metis_tac[] >>
  `db.bb_label = (EL d fn.fn_blocks).bb_label /\ dst.bb_label = (EL b fn.fn_blocks).bb_label /\
   di.inst_outputs = (EL k (EL d fn.fn_blocks).bb_instructions).inst_outputs` by metis_tac[] >>
  `fn_dominates fn (EL d fn.fn_blocks).bb_label (EL b fn.fn_blocks).bb_label /\
   MEM v (EL k (EL d fn.fn_blocks).bb_instructions).inst_outputs` by metis_tac[] >>
  simp[def_available_at_def] >>
  qexistsl [`EL d fn.fn_blocks`, `EL k (EL d fn.fn_blocks).bb_instructions`] >>
  simp[EL_MEM] >> disch_tac >>
  `MEM db gn.fn_blocks` by metis_tac[EL_MEM] >>
  `db = dst` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
  qexistsl [`k`, `i`] >> simp[]
QED

Theorem af_preserves_wf_ssa:
  !fn. wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn ==>
    wf_ssa (af_transform_function fn)
Proof
  metis_tac[af_fold_wf]
QED

Triviality af_cfg:
  fn_cfg_edge (af_transform_function fn) = fn_cfg_edge fn
Proof
  match_mp_tac (BETA_RULE (Q.SPECL [`\cur. fn_cfg_edge cur = fn_cfg_edge fn`, `fn`]
    af_transform_function_preserves)) >>
  simp[] >> rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  simp_tac (srw_ss()) [GSYM (ASSUME ``fn_cfg_edge cur = fn_cfg_edge fn``)] >>
  match_mp_tac (Q.INST [`bb` |-> `EL b cur.fn_blocks`, `i` |-> `i`,
    `dfg` |-> `dfg_build_function cur`, `info` |-> `af_compute_fn_var_info fn`] af_visit_edges) >>
  simp[]
QED

Theorem af_preserves_all_reachable:
  all_reachable fn ==> all_reachable (af_transform_function fn)
Proof
  strip_tac >> irule cfgReachabilityTheory.cfg_preserves_all_reachable >>
  qexists_tac `fn` >> simp[af_cfg, fn_labels_def, af_transform_function_labels] >>
  mp_tac (Q.SPEC `fn` af_transform_function_labels) >>
  Cases_on `(af_transform_function fn).fn_blocks` >>
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED
