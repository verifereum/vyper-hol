(* Conditional syntactic preservation only: elementary global renames must
   preserve P. No concrete execution or pending-state invariant is assumed. *)
Theory staticAbortOptMergeJumpdestsWalk
Ancestors
  asmOptimizer list

Theorem merge_jumpdests_walk_preserves_under:
  !P.
    (!pre x y third tail.
      y <> x /\ P (pre ++ [AsmLabel x; AsmLabel y; third] ++ tail) ==>
      P (MAP (rename_push_label x y)
           (pre ++ [AsmLabel x; AsmLabel y; third] ++ tail))) /\
    (!pre x y tail.
      P (pre ++ [AsmLabel x; AsmPushLabel y; AsmOp "JUMP"] ++ tail) ==>
      P (MAP (rename_push_label x y)
           (pre ++ [AsmLabel x; AsmPushLabel y; AsmOp "JUMP"] ++ tail))) ==>
    !n done rest changed. LENGTH rest = n /\ P (REVERSE done ++ rest) ==>
       P (FST (merge_jumpdests_walk done rest changed))
Proof
  gen_tac >> strip_tac >>
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `rest` >- (simp[Once merge_jumpdests_walk_def] >> gvs[]) >>
  rename1 `h :: t` >> Cases_on `t`
  >- (simp[Once merge_jumpdests_walk_def] >> gvs[]) >>
  rename1 `h :: next :: t` >> Cases_on `t`
  >- (simp[Once merge_jumpdests_walk_def] >> gvs[]) >>
  rename1 `h :: next :: third :: more` >>
  Cases_on `h` >>
  simp[Once merge_jumpdests_walk_def, LET_THM] >>
  TRY (first_x_assum irule >> conj_tac
       >- (pure_rewrite_tac[REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
           first_assum ACCEPT_TAC) >>
       gvs[] >> NO_TAC) >>
  Cases_on `next` >> simp[] >> rpt IF_CASES_TAC >> gvs[] >>
  TRY (first_x_assum irule >> conj_tac
       >- (pure_rewrite_tac[REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
           first_assum ACCEPT_TAC) >>
       simp[] >> NO_TAC) >>
  first_x_assum irule >> (reverse conj_tac >- simp[]) >>
  pure_rewrite_tac[REVERSE_DEF, GSYM APPEND_ASSOC, APPEND, GSYM MAP_REVERSE] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  metis_tac[]
QED

Theorem merge_jumpdests_walk_preserves_contextual:
  !P.
    (!pre x y third tail.
      y <> x /\ P (pre ++ [AsmLabel x; AsmLabel y; third] ++ tail) ==>
      P (MAP (rename_push_label x y)
           (pre ++ [AsmLabel x; AsmLabel y; third] ++ tail))) /\
    (!pre x y tail.
      P (pre ++ [AsmLabel x; AsmPushLabel y; AsmOp "JUMP"] ++ tail) ==>
      P (MAP (rename_push_label x y)
           (pre ++ [AsmLabel x; AsmPushLabel y; AsmOp "JUMP"] ++ tail))) ==>
    !p. P p ==> P (FST (merge_jumpdests p))
Proof
  rpt strip_tac >> simp[merge_jumpdests_def] >>
  mp_tac (Q.SPEC `P` merge_jumpdests_walk_preserves_under) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`LENGTH p`, `[]`, `p`, `F`] mp_tac) >> simp[]
QED

Theorem merge_jumpdests_walk_preserves_preorder:
  !R. (!p. R p p) /\
      (!p q r. R p q /\ R q r ==> R p r) /\
      (!pre x y next third more.
        (next = AsmLabel y /\ y <> x \/
         next = AsmPushLabel y /\ third = AsmOp "JUMP") ==>
        R (pre ++ AsmLabel x :: next :: third :: more)
          (MAP (rename_push_label x y)
            (pre ++ AsmLabel x :: next :: third :: more))) ==>
      !n done rest changed. LENGTH rest = n ==>
        R (REVERSE done ++ rest) (FST (merge_jumpdests_walk done rest changed))
Proof
  gen_tac >> strip_tac >> rpt strip_tac >>
  mp_tac (Q.SPEC `R (REVERSE (done:asmIR$asm_inst list) ++ rest)`
    merge_jumpdests_walk_preserves_under) >> BETA_TAC >>
  impl_tac
  >- (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      conj_tac >> rpt strip_tac >>
      qpat_x_assum `!p q r. _` irule >>
      goal_assum (drule_at Any) >>
      qpat_x_assum `!pre x y next third more. _` mp_tac >>
      simp[FORALL_AND_THM, DISJ_IMP_THM] >> metis_tac[]) >>
  disch_then (qspecl_then [`n`, `done`, `rest`, `changed`] mp_tac) >> simp[]
QED
