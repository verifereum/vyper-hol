Theory staticAbortOptPruneJumpsWalk
Ancestors
  asmOptimizer asmOptPruneJumps

(* Syntax-only lifting: semantic clients must prove the contextual rewrite. *)
Theorem prune_jumps_walk_preserves_under:
  (!pre a b c tail.
     asm_jump_to_next a b c /\ P (pre ++ [a;b;c] ++ tail) ==>
     P (pre ++ [c] ++ tail)) ==>
  !sfx pre. P (pre ++ sfx) ==>
    P (pre ++ FST (prune_inefficient_jumps sfx))
Proof
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  strip_tac >>
  recInduct prune_inefficient_jumps_ind >>
  reverse (rpt conj_tac)
  >- simp[prune_inefficient_jumps_def]
  >- simp[prune_inefficient_jumps_def]
  >- simp[prune_inefficient_jumps_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  simp[prune_inefficient_jumps_fst] >>
  IF_CASES_TAC
  >- (gvs[] >> first_x_assum irule >>
      qpat_x_assum `!pre a b c tail. _` mp_tac >>
      disch_then irule >> qexistsl [`a`, `b`] >> simp[]) >>
  gvs[] >>
  first_x_assum (qspec_then `pre ++ [a]` mp_tac) >>
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  simp[]
QED

Theorem prune_jumps_walk_preserves_contextual:
  (!pre a b c tail.
     asm_jump_to_next a b c /\ P (pre ++ [a;b;c] ++ tail) ==>
     P (pre ++ [c] ++ tail)) ==>
  !p. P p ==> P (FST (prune_inefficient_jumps p))
Proof
  strip_tac >> drule prune_jumps_walk_preserves_under >>
  disch_then (fn th => rpt strip_tac >> mp_tac (Q.SPECL [`p`, `[]`] th)) >>
  simp[]
QED

Theorem prune_jumps_walk_refines_under:
  (!p. R p p) /\
  (!p q r. R p q /\ R q r ==> R p r) /\
  (!pre a b c tail. asm_jump_to_next a b c ==>
     R (pre ++ [a;b;c] ++ tail) (pre ++ [c] ++ tail)) ==>
  !sfx pre. R (pre ++ sfx) (pre ++ FST (prune_inefficient_jumps sfx))
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `R ((pre:asmIR$asm_inst list) ++ sfx)`]
    prune_jumps_walk_preserves_under)) >>
  impl_tac >- (rpt strip_tac >>
    qpat_x_assum `!p q r. R p q /\ R q r ==> _` irule >>
    goal_assum (drule_at Any) >> metis_tac[]) >>
  disch_then (qspecl_then [`sfx`, `pre`] mp_tac) >> simp[]
QED
