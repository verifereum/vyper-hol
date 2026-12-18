(* Syntactic closure of both iszero traversals, including head rechecks. *)
Theory staticAbortOptMergeIszeroWalk
Ancestors
  asmOptimizer asmOptMergeIszero list

Theorem merge_iszero_pairs_walk_preserves_under:
  (!pre x tail.
    asm_returns_zero_or_one x /\ P (pre ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ tail) ==>
    P (pre ++ [x] ++ tail)) ==>
  !sfx pre. P (pre ++ sfx) ==> P (pre ++ FST (merge_iszero_pairs sfx))
Proof
  strip_tac >>
  rule_assum_tac (REWRITE_RULE[GSYM APPEND_ASSOC, APPEND]) >>
  ho_match_mp_tac merge_iszero_pairs_ind >>
  reverse (rpt conj_tac)
  >- simp[merge_iszero_pairs_def]
  >- simp[merge_iszero_pairs_def]
  >- simp[merge_iszero_pairs_def] >>
  rpt gen_tac >> strip_tac >> simp[merge_iszero_pairs_fst] >>
  IF_CASES_TAC
  >- (gvs[] >> rpt strip_tac >> first_x_assum irule >>
      qpat_x_assum `!pre x tail. asm_returns_zero_or_one x /\ _ ==> _`
        irule >> simp[]) >>
  gvs[] >> rpt strip_tac >>
  first_x_assum (qspec_then `pre ++ [x]` mp_tac) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Theorem merge_iszero_jumpi_walk_preserves_under:
  (!pre l tail.
    P (pre ++ [AsmOp "ISZERO"; AsmOp "ISZERO";
              AsmPushLabel l; AsmOp "JUMPI"] ++ tail) ==>
    P (pre ++ [AsmPushLabel l; AsmOp "JUMPI"] ++ tail)) ==>
  !sfx pre. P (pre ++ sfx) ==> P (pre ++ FST (merge_iszero_jumpi sfx))
Proof
  strip_tac >>
  rule_assum_tac (REWRITE_RULE[GSYM APPEND_ASSOC, APPEND]) >>
  ho_match_mp_tac merge_iszero_jumpi_ind >>
  reverse (rpt conj_tac)
  >- simp[merge_iszero_jumpi_def]
  >- simp[merge_iszero_jumpi_def]
  >- simp[merge_iszero_jumpi_def]
  >- simp[merge_iszero_jumpi_def] >>
  rpt gen_tac >> strip_tac >> simp[merge_iszero_jumpi_fst] >>
  IF_CASES_TAC
  >- (Cases_on `c` >> gvs[asm_is_push_label_def] >>
      rpt strip_tac >> first_x_assum irule >>
      qpat_x_assum `!pre l tail.
        P (pre ++ AsmOp "ISZERO" :: _ :: _ :: _ :: tail) ==> _`
        irule >> simp[]) >>
  gvs[] >> rpt strip_tac >>
  first_x_assum (qspec_then `pre ++ [a]` mp_tac) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Theorem merge_iszero_walks_preserve_contextual:
  (!pre x tail.
    asm_returns_zero_or_one x /\
    P (pre ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ tail) ==>
    P (pre ++ [x] ++ tail)) /\
  (!pre l tail.
    P (pre ++ [AsmOp "ISZERO"; AsmOp "ISZERO";
               AsmPushLabel l; AsmOp "JUMPI"] ++ tail) ==>
    P (pre ++ [AsmPushLabel l; AsmOp "JUMPI"] ++ tail)) ==>
  !p. P p ==> P (FST (merge_iszero p))
Proof
  strip_tac >> rpt strip_tac >> simp[merge_iszero_fst] >>
  drule merge_iszero_pairs_walk_preserves_under >>
  disch_then (qspecl_then [`p`, `[]`] mp_tac) >> simp[] >>
  strip_tac >>
  drule merge_iszero_jumpi_walk_preserves_under >>
  disch_then (qspecl_then [`FST (merge_iszero_pairs p)`, `[]`] mp_tac) >> simp[]
QED

Theorem merge_iszero_pairs_walk_refines_under:
  (!p. R p p) /\
  (!p q r. R p q /\ R q r ==> R p r) /\
  (!pre x tail. asm_returns_zero_or_one x ==>
     R (pre ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ tail) (pre ++ [x] ++ tail)) ==>
  !sfx pre. R (pre ++ sfx) (pre ++ FST (merge_iszero_pairs sfx))
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `R ((pre:asmIR$asm_inst list) ++ sfx)`]
    merge_iszero_pairs_walk_preserves_under)) >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!p q r. R p q /\ R q r ==> _` irule >>
      goal_assum (drule_at Any) >>
      metis_tac[]) >>
  disch_then (qspecl_then [`sfx`, `pre`] mp_tac) >> simp[]
QED

Theorem merge_iszero_jumpi_walk_refines_under:
  (!p. R p p) /\
  (!p q r. R p q /\ R q r ==> R p r) /\
  (!pre l tail. R (pre ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++
        AsmPushLabel l :: AsmOp "JUMPI" :: tail) (pre ++ AsmPushLabel l :: AsmOp "JUMPI" :: tail)) ==>
  !sfx pre. R (pre ++ sfx) (pre ++ FST (merge_iszero_jumpi sfx))
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `R ((pre:asmIR$asm_inst list) ++ sfx)`]
    merge_iszero_jumpi_walk_preserves_under)) >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!p q r. R p q /\ R q r ==> _` irule >>
      goal_assum (drule_at Any) >>
      RULE_ASSUM_TAC (REWRITE_RULE[GSYM APPEND_ASSOC, APPEND]) >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      metis_tac[]) >>
  disch_then (qspecl_then [`sfx`, `pre`] mp_tac) >> simp[]
QED
