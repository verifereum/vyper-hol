(* A different source table makes the simulation premises unreachable. *)
Theory bodyFullMismatchedSource
Ancestors bodyFullPredsMods bodyInvSplit alist

Theorem body_full_ok_mods_mismatched_source:
  (!mods exps cx e. ALOOKUP cx.sources cx.txn.target <> SOME mods ==>
    body_expr_full_ok_mods mods exps cx e) /\
  (!mods exps cx es. ALOOKUP cx.sources cx.txn.target <> SOME mods ==>
    body_exprs_full_ok_mods mods exps cx es)
Proof
  ho_match_mp_tac body_expr_full_ok_mods_ind >> rpt conj_tac >> rpt strip_tac
  >- (`!ctx ce. ~contract_inv mods exps ctx ce cx` by simp[contract_inv_def] >>
      pure_once_rewrite_tac[body_expr_full_ok_mods_def] >>
      simp[] >> metis_tac[])
  >- simp[Once body_exprs_full_ok_mods_def] >>
  pure_once_rewrite_tac[body_exprs_full_ok_mods_def] >> metis_tac[]
QED
