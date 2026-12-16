(* The two merge-iszero windows read the same fixed own-code bytes. *)
Theory asmOptOwnMergeIszero
Ancestors
  staticAbortOptMergeIszeroWalk asmOptMergeIszeroWindow
  asmSpliceOwn asmSymPcOwn finalizerContractOwn asmSymOwnCode
  asmOptMergeIszero asmSplice asmSymPc finalizerContract asmSymSem
  asmOptimizer asmWf asmSem vfmExecution list

Theorem iszero_pair_window_results:
  asm_returns_zero_or_one x /\
  ss.sym_base.as_pc = LENGTH pfx /\ ss.sym_base.as_stack = [] ==>
  own_window_results pfx [x; AsmOp "ISZERO"; AsmOp "ISZERO"] [x] rest env own ss 3 1
Proof
  strip_tac >> BETA_TAC >>
  mp_tac (Q.INST [`p` |-> `pfx ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ rest`,
                   `q` |-> `pfx ++ [x] ++ rest`,
                   `stepFn` |-> `\prog. sym_step_own prog env own`,
                   `steps` |-> `\prog. sym_steps_own prog env own`] iszero_pair_steps
    |> BETA_RULE) >>
  gvs[sym_steps_own_def, sym_step_own_eq, asm_returns_zero_or_one_def]
QED

Theorem iszero_pair_window_refines_own:
  asm_returns_zero_or_one x ⇒
  asm_window_refines_own pfx [x; AsmOp "ISZERO"; AsmOp "ISZERO"] [x] rest
Proof
  strip_tac >> irule own_window_results_refines >>
  qexistsl_tac [`3`, `1`] >> simp[] >>
  rpt gen_tac >> strip_tac >> mp_tac (BETA_RULE iszero_pair_window_results) >> simp[]
QED

Theorem merge_iszero_pairs_refines_own_under:
  ∀sfx pfx. asm_refines_own (pfx ++ sfx) (pfx ++ FST (merge_iszero_pairs sfx))
Proof
  mp_tac (Q.INST [`R` |-> `asm_refines_own`] merge_iszero_pairs_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_refl] >> conj_tac
      >- metis_tac[asm_refines_own_trans] >>
      rpt strip_tac >>
      drule iszero_pair_splice_ok >> strip_tac >>
      mp_tac (Q.INST [`pat` |-> `[x; AsmOp "ISZERO"; AsmOp "ISZERO"]`,
                      `repl` |-> `[x]`, `pfx` |-> `pre`, `sfx` |-> `tail`]
        asm_splice_window_refines_own) >>
      simp[iszero_pair_window_refines_own]) >>
  simp[]
QED

Theorem iszero_jumpi_window_results:
  ss.sym_base.as_pc = LENGTH pfx /\ ss.sym_base.as_stack = [] ==>
  own_window_results pfx [AsmOp "ISZERO"; AsmOp "ISZERO"] []
    (AsmPushLabel l :: AsmOp "JUMPI" :: rest) env own ss 4 2
Proof
  strip_tac >> BETA_TAC >>
  mp_tac (Q.INST [`p` |-> `pfx ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++
                             AsmPushLabel l :: AsmOp "JUMPI" :: rest`,
                   `q` |-> `pfx ++ [] ++
                             AsmPushLabel l :: AsmOp "JUMPI" :: rest`,
                   `stepFn` |-> `\prog. sym_step_own prog env own`,
                   `steps` |-> `\prog. sym_steps_own prog env own`] iszero_jumpi_steps
    |> BETA_RULE) >>
  simp[sym_steps_own_def, sym_step_own_eq]
QED

Theorem iszero_jumpi_window_refines_own:
  asm_window_refines_own pfx [AsmOp "ISZERO"; AsmOp "ISZERO"] []
    (AsmPushLabel l :: AsmOp "JUMPI" :: rest)
Proof
  irule own_window_results_refines >>
  qexistsl_tac [`4`, `2`] >> simp[] >>
  rpt gen_tac >> strip_tac >> mp_tac (BETA_RULE iszero_jumpi_window_results) >> simp[]
QED

Theorem merge_iszero_jumpi_refines_own_under:
  ∀sfx pfx. asm_refines_own (pfx ++ sfx) (pfx ++ FST (merge_iszero_jumpi sfx))
Proof
  mp_tac (Q.INST [`R` |-> `asm_refines_own`] merge_iszero_jumpi_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_refl] >> conj_tac
      >- metis_tac[asm_refines_own_trans] >>
      rpt gen_tac >>
      mp_tac (Q.INST [`pat` |-> `[AsmOp "ISZERO"; AsmOp "ISZERO"]`,
                      `repl` |-> `[]`, `pfx` |-> `pre`,
                      `sfx` |-> `AsmPushLabel l :: AsmOp "JUMPI" :: tail`]
        asm_splice_window_refines_own) >>
      simp[iszero_jumpi_splice_ok, iszero_jumpi_window_refines_own]) >>
  simp[]
QED

Theorem merge_iszero_refines_own:
  ∀p. asm_refines_own p (FST (merge_iszero p))
Proof
  gen_tac >> simp[merge_iszero_fst] >>
  irule asm_refines_own_trans >>
  qexists_tac `FST (merge_iszero_pairs p)` >>
  qspecl_then [`p`, `[]`] mp_tac merge_iszero_pairs_refines_own_under >>
  qspecl_then [`FST (merge_iszero_pairs p)`, `[]`] mp_tac
    merge_iszero_jumpi_refines_own_under >>
  simp[]
QED
