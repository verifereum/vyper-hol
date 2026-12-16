Theory staticAbortOptConditionalJumpsWalk
Ancestors
  asmOptimizer asmOptInefficientJumps

Theorem conditional_jumps_walk_preserves_under:
  (!pre a b c d e tail.
    asm_jumpi_over_jump a b c d e /\
    P (pre ++ [a;b;c;d;e] ++ tail) ==>
    P (pre ++ [AsmOp "ISZERO";c;AsmOp "JUMPI";e] ++ tail)) ==>
  !sfx pre. P (pre ++ sfx) ==> P (pre ++ FST (optimize_inefficient_jumps sfx))
Proof
  strip_tac >>
  ho_match_mp_tac optimize_inefficient_jumps_ind >>
  reverse (rpt conj_tac)
  >- simp[optimize_inefficient_jumps_def]
  >- simp[optimize_inefficient_jumps_def]
  >- simp[optimize_inefficient_jumps_def]
  >- simp[optimize_inefficient_jumps_def]
  >- simp[optimize_inefficient_jumps_def] >>
  rpt gen_tac >> strip_tac >>
  simp[optimize_inefficient_jumps_fst] >>
  reverse IF_CASES_TAC
  >- (gvs[] >> rpt strip_tac >>
      first_x_assum (qspec_then `pre ++ [a]` mp_tac) >>
      pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
      simp[]) >>
  gvs[] >> rpt strip_tac >>
  first_x_assum irule >>
  qpat_x_assum `!pre a b c d e tail. _`
    (mp_tac o REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  disch_then irule >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem conditional_jumps_walk_preserves_contextual:
  (!pre a b c d e tail.
    asm_jumpi_over_jump a b c d e /\
    P (pre ++ [a;b;c;d;e] ++ tail) ==>
    P (pre ++ [AsmOp "ISZERO";c;AsmOp "JUMPI";e] ++ tail)) ==>
  !p. P p ==> P (FST (optimize_inefficient_jumps p))
Proof
  strip_tac >> drule conditional_jumps_walk_preserves_under >>
  disch_then (fn th => rpt strip_tac >> mp_tac (Q.SPECL [`p`, `[]`] th)) >>
  simp[]
QED

Theorem conditional_jumps_walk_refines_under:
  (!p. R p p) /\
  (!p q r. R p q /\ R q r ==> R p r) /\
  (!pre x y tail. R (pre ++ [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"] ++
        AsmLabel x :: tail) (pre ++ [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"] ++
        AsmLabel x :: tail)) ==>
  !sfx pre. R (pre ++ sfx) (pre ++ FST (optimize_inefficient_jumps sfx))
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `R ((pre:asmIR$asm_inst list) ++ sfx)`]
    conditional_jumps_walk_preserves_under)) >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!p q r. R p q /\ R q r ==> _` irule >>
      goal_assum (drule_at Any) >>
      Cases_on `a` >> Cases_on `e` >> gvs[asm_jumpi_over_jump_def] >>
      Cases_on `c` >> gvs[asm_is_push_label_def] >>
      RULE_ASSUM_TAC (REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
      pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
      metis_tac[]) >>
  disch_then (qspecl_then [`sfx`, `pre`] mp_tac) >> simp[]
QED
