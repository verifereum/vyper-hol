Theory functionInlinerCandidateTransport
Ancestors
  functionInlinerCandidateFold functionInlinerCandidateMask
  functionInlinerSiteFit functionInlinerSiteGuard functionInlinerSiteInv functionInlinerSiteDiscipline
  functionInlinerContract functionInlinerDefs o1PassContract ptrDiscipline
  fcgDefs venomInst list pair

Theorem inliner_snapshot_fold_rule:
  !D vs reach callee R sites C ist fns ist'.
    o1_run_state_ok vs /\ dead_wf D /\
    (!A j. inliner_guarded_site_inv D A vs j ==> R A j A j) /\
    (!A j id fs k F l.
       inliner_guarded_site_inv D A vs j /\
       MEM callee (reachable_ctx A).ctx_functions /\
       inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) /\
       R (A with ctx_functions := fs) k F l ==> R A j F l) /\
    FOLDL (\(fs,j) site. inline_at_site reach callee site.inst_id fs j)
      (C.ctx_functions,ist) sites = (fns,ist') /\
    inliner_guarded_site_inv D C vs ist /\
    lookup_function callee.fn_name C.ctx_functions = SOME callee /\
    ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                  call.inst_operands = Label callee.fn_name::args) /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
      inliner_guarded_site_inv D (C with ctx_functions := fns) vs ist' /\
      (!nm. nm <> callee.fn_name ==>
            (MEM nm reach <=> fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
      R C ist (C with ctx_functions := fns) ist'
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`Inv` |-> `\A j. inliner_guarded_site_inv D A vs j`]
    (SPEC_ALL inliner_snapshot_fold_with_inv)) >> BETA_TAC >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- simp[inliner_guarded_site_inv_def] >>
     rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) (fcg_analyze A).fcg_reachable` by
       simp[EVERY_MEM, fcg_is_reachable_def] >>
     drule_all_then ACCEPT_TAC inline_site_guarded_inv) >>
  disch_then ACCEPT_TAC
QED

(* Compose the snapshot with a motive that spends the final fits backwards. *)
Theorem inline_candidate_guarded_transport:
  !D vs callee Rel.
    o1_run_state_ok vs /\ dead_wf D /\
    (!A j. inliner_guarded_site_inv D A vs j ==> Rel A A) /\
    (!A B Z. Rel A B /\ Rel B Z ==> Rel A Z) /\
    (!A j id fs k.
       inliner_site_inv D A vs j /\
       MEM callee (reachable_ctx A).ctx_functions /\
       inline_at_site (fcg_analyze A).fcg_reachable callee id
         A.ctx_functions j = (fs,k) /\
       inlined_frames_fit vs (A with ctx_functions := fs) /\
       inlined_dallocas_fit vs (A with ctx_functions := fs) /\ inliner_headroom_ok vs (A with ctx_functions := fs) ==>
       Rel A (A with ctx_functions := fs)) ==>
    !C ist Z ist'.
      inline_candidate C (fcg_analyze C) callee ist = (Z,ist') /\
      MEM callee (reachable_ctx C).ctx_functions /\
      inliner_guarded_site_inv D C vs ist /\
      inlined_frames_fit vs Z /\ inlined_dallocas_fit vs Z /\ inliner_headroom_ok vs Z ==>
      inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
      Rel C Z /\ inliner_site_inv D Z vs ist'
Proof
  rpt gen_tac >> strip_tac >>
  `!A j id fs k Z (l:inline_state).
     inliner_guarded_site_inv D A vs j /\
     MEM callee (reachable_ctx A).ctx_functions /\
     inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) /\
     (inlined_frames_fit vs Z /\ inlined_dallocas_fit vs Z /\ inliner_headroom_ok vs Z ==>
      inlined_frames_fit vs (A with ctx_functions := fs) /\
      inlined_dallocas_fit vs (A with ctx_functions := fs) /\ inliner_headroom_ok vs (A with ctx_functions := fs) /\
      Rel (A with ctx_functions := fs) Z) ==>
     inlined_frames_fit vs Z /\ inlined_dallocas_fit vs Z /\ inliner_headroom_ok vs Z ==>
     inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ inliner_headroom_ok vs A /\ Rel A Z` by
    (rpt gen_tac >> strip_tac >> strip_tac >>
     `inlined_frames_fit vs (A with ctx_functions := fs) /\
      inlined_dallocas_fit vs (A with ctx_functions := fs) /\ inliner_headroom_ok vs (A with ctx_functions := fs) /\
      Rel (A with ctx_functions := fs) Z` by metis_tac[] >>
     `EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm)
        (fcg_analyze A).fcg_reachable` by simp[EVERY_MEM, fcg_is_reachable_def] >>
     drule_all inline_site_fit_back >> strip_tac >>
     `inliner_site_inv D A vs j` by metis_tac[inliner_guarded_site_inv_full] >>
     metis_tac[]) >>
  `!A j. inliner_guarded_site_inv D A vs j ==>
         inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ inliner_headroom_ok vs A ==>
         inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ inliner_headroom_ok vs A /\ Rel A A` by metis_tac[] >>
  qpat_x_assum `!a b z. Rel a b /\ Rel b z ==> Rel a z` kall_tac >>
  qpat_x_assum `!a j id fs k. inliner_site_inv _ _ _ _ /\ _ ==> _` kall_tac >>
  qpat_x_assum `!a j. inliner_guarded_site_inv _ _ _ _ ==> Rel a a` kall_tac >>
  rpt gen_tac >> pure_rewrite_tac[inline_candidate_def, LET_THM] >> pairarg_tac >>
  strip_tac >>
  qpat_assum `FOLDL _ _ _ = _` (fn fold_eq =>
    qpat_x_assum `(\(a,b). _) _ = _`
      (strip_assume_tac o SIMP_RULE bool_ss [fold_eq, UNCURRY, PAIR_EQ, FST, SND])) >>
  qpat_x_assum `_ = Z` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = ist'` (SUBST_ALL_TAC o SYM) >>
  `inliner_shape_ok C` by
    (qpat_assum `inliner_guarded_site_inv _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [inliner_guarded_site_inv_def]) >>
     first_assum ACCEPT_TAC) >>
  drule_all inliner_reachable_callee_lookup >> strip_tac >>
  `!nm. nm <> callee.fn_name ==>
         (MEM nm (fcg_analyze C).fcg_reachable <=> fcg_is_reachable (fcg_analyze C) nm)` by
    simp[fcg_is_reachable_def] >>
  qpat_assum `FOLDL _ _ _ = _`
    (mp_then (Pat `FOLDL _ _ _ = _`) mp_tac
      (BETA_RULE (Q.INST [`R` |-> `\A j Z l.
          inlined_frames_fit vs Z /\ inlined_dallocas_fit vs Z /\ inliner_headroom_ok vs Z ==>
          inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ inliner_headroom_ok vs A /\ Rel A Z`]
          (SPEC_ALL inliner_snapshot_fold_rule)))) >>
  disch_then (qspecl_then [`vs`,`Rel`,`D`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  strip_tac >> metis_tac[inliner_guarded_site_inv_full]
QED
