Theory asmOptOwnMergeJumpdestsO2
Ancestors
  asmOwnMergeSimulation asmOwnMergeStepO2 asmOwnMergeCodecopy asmOwnSpliceStepO2
  staticAbortOptMergeJumpdestsWalk asmOptMergeJumpdests asmSpliceOwnO2
  asmSpliceSimulation asmSymTable asmSymOwnCode asmSymPcOwn asmSymSem
  asmOptimizer asmIR asmWf asmSem list

Theorem rename_static_wf_tbl[local]:
  asm_static_wf_tbl p /\ (MEM (AsmLabel y) p \/ MEM y (asm_label_refs p)) ==>
  asm_static_wf_tbl (MAP (rename_push_label x y) p)
Proof
  pure_rewrite_tac[asm_static_wf_tbl_def] >> strip_tac >>
  mp_tac rename_static_wf_parts >>
  impl_tac >- metis_tac[] >>
  simp[mem_rename]
QED

Theorem sym_run_own_tbl_splice_equations[local]:
  splice_run_equations p (sym_step_own_tbl p env own) (sym_run_own_tbl p env own)
Proof
  conj_tac >> rpt gen_tac >> simp[Once sym_run_own_tbl_def]
QED

Theorem rename_refines_own_tbl[local]:
  (next = AsmLabel y /\ y <> x \/
   next = AsmPushLabel y /\ third = AsmOp "JUMP") ==>
  asm_refines_own_tbl (pre ++ AsmLabel x :: next :: third :: more)
    (MAP (rename_push_label x y) (pre ++ AsmLabel x :: next :: third :: more))
Proof
  disch_tac >>
  qabbrev_tac `P = pre ++ AsmLabel x :: next :: third :: more` >>
  simp[asm_refines_own_tbl_def, rename_filter_data] >> strip_tac >>
  `asm_labels_unique P` by fs[asm_static_wf_tbl_def] >>
  mp_tac (Q.INST [`p` |-> `P`] rename_site_facts) >>
  impl_tac >- simp[Abbr `P`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `asm_static_wf_tbl (MAP (rename_push_label x y) P)`
    by (irule rename_static_wf_tbl >> simp[]) >>
  asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
  `~sym_data_label P env x`
    by (fs[sym_data_label_def, asm_static_wf_tbl_def] >>
        metis_tac[INDEX_OF_eq_NONE, optionTheory.NOT_SOME_NONE]) >>
  mp_tac (Q.INST
    [`p` |-> `P`, `i` |-> `LENGTH (pre:asm_inst list)`,
     `srcStep` |-> `sym_step_own_tbl P env own`,
     `srcRun` |-> `sym_run_own_tbl P env own`,
     `dstStep` |-> `sym_step_own_tbl (MAP (rename_push_label x y) P) env own`,
     `dstRun` |-> `sym_run_own_tbl (MAP (rename_push_label x y) P) env own`]
    rename_run_by_steps) >>
  impl_tac
  >- (asm_rewrite_tac[sym_run_own_tbl_splice_equations] >> rpt conj_tac
      >- (rpt strip_tac >> irule sym_step_own_tbl_base_stack >>
          goal_assum (drule_at Any) >> simp[])
      >- (mp_tac (Q.INST [`p` |-> `P`] rename_step_own_tbl_under) >>
          simp[codecopy_rel_own]) >>
      rpt strip_tac >> rename1 `sym_terminal (sym_run_own_tbl P env own remaining t)` >>
      mp_tac (Q.INST [`p` |-> `P`, `sfx` |-> `third :: more`,
        `fuel` |-> `remaining`,
        `srcStep` |-> `sym_step_own_tbl P env own`,
        `srcRun` |-> `sym_run_own_tbl P env own`] rename_skip_by_steps) >>
      simp[sym_run_own_tbl_splice_equations, sym_step_own_tbl_agrees,
           sym_step_own_eq, Abbr `P`]) >>
  disch_then (qspecl_then [`fuel`, `sym_init s`, `sym_init s`] mp_tac) >>
  simp[rn_rel_def, sym_init_def, ml_rel_def, mem_blocks_ok_def]
QED

Theorem merge_jumpdests_refines_own_tbl:
  ∀p. asm_refines_own_tbl p (FST (merge_jumpdests p))
Proof
  gen_tac >>
  mp_tac (Q.SPEC `asm_refines_own_tbl`
    merge_jumpdests_walk_preserves_preorder) >>
  impl_tac
  >- (rpt conj_tac
      >- simp[asm_refines_own_tbl_refl]
      >- metis_tac[asm_refines_own_tbl_trans] >>
      rpt strip_tac >> irule rename_refines_own_tbl >> simp[]) >>
  disch_then (qspecl_then [`LENGTH p`, `[]`, `p`, `F`] mp_tac) >>
  simp[merge_jumpdests_def]
QED
