Theory worklistPendingProofs
Ancestors
  worklistDefs worklistWfProofs

Theorem wl_iterate_fixpoint_pending:
  (!l s. changed l s (process l s) <=> process l s <> s) /\
  wl_deps_complete changed process deps /\
  (!l. MEM l labels /\ process l st <> st ==> MEM l wl) /\
  (?n. FST (FUNPOW (wl_step changed process deps) n (wl,st)) = []) ==>
  is_fixpoint process labels (SND (wl_iterate changed process deps wl st))
Proof
  strip_tac >>
  qspecl_then [`changed`, `process`, `deps`, `wl`, `st`,
    `\p. !l. MEM l labels /\ process l (SND p) <> SND p ==>
             MEM l (FST p)`] mp_tac wl_iterate_exit_invariant >>
  impl_tac
  >- (rpt conj_tac
      >- (qexists_tac `n` >> simp[])
      >- simp[]
      >> simp[] >> gen_tac >> strip_tac >>
      qspecl_then [`changed`, `process`, `deps`, `labels`, `p`]
        mp_tac wl_step_preserves_pending >>
      simp[]) >>
  simp[is_fixpoint_def] >> strip_tac >> fs[] >> metis_tac[]
QED
