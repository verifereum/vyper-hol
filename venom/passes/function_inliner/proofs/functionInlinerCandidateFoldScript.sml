Theory functionInlinerCandidateFold
Ancestors
  fcgReachableContext
  functionInlinerCandidateMask functionInlinerCandidateReach
  functionInlinerSiteDiscipline functionInlinerSiteGuard
  functionInlinerContract functionInlinerDefs o1PassContract fcgDefs
  venomInst list pair

Triviality snapshot_reachable_step:
  inline_at_site reach callee id C.ctx_functions ist = (fns,k) /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\ dead_wf D /\
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                call.inst_operands = Label callee.fn_name::args) /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
    inliner_guarded_site_inv D (C with ctx_functions := fns) vs k /\
    lookup_function callee.fn_name (C with ctx_functions := fns).ctx_functions = SOME callee /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
    ((fns,k) = (C.ctx_functions,ist) \/
     MEM callee (reachable_ctx C).ctx_functions /\
     inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist = (fns,k))
Proof
  strip_tac >> simp[] >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inliner_snapshot_site_mask >>
  disch_then (qspecl_then [`ist`,`id`] mp_tac) >> simp[] >> strip_tac >>
  simp[] >>
  Cases_on `fcg_is_reachable (fcg_analyze C) callee.fn_name`
  >- (`MEM callee (reachable_ctx C).ctx_functions` by
        (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[lookup_function_MEM]) >>
      `EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) (fcg_analyze C).fcg_reachable` by
        simp[EVERY_MEM, fcg_is_reachable_def] >>
      conj_tac >- metis_tac[inline_site_guarded_inv] >>
      simp[] >> rpt strip_tac >> metis_tac[inline_at_site_reachable_other]) >>
  `inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist =
   (C.ctx_functions,ist)` by metis_tac[inliner_unreachable_callee_site_noop] >>
  gvs[]
QED

(* Compose from the suffix back to the head; intermediate fits need not
   hold until supplied by the already-composed suffix motive. *)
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
  ntac 5 gen_tac >> Induct
  >- (simp[] >> metis_tac[]) >>
  pop_assum (mk_asm "suffix") >>
  rpt gen_tac >> pure_rewrite_tac[FOLDL, UNCURRY, LET_THM, FST, SND] >>
  BETA_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `inline_at_site reach callee site.inst_id _ _` >>
  Cases_on `inline_at_site reach callee site.inst_id C.ctx_functions ist` >>
  rename1 `inline_at_site reach callee _ _ _ = (fs,k)` >>
  drule_all snapshot_reachable_step >> pure_rewrite_tac[LET_THM] >>
  BETA_TAC >> strip_tac
  >- (qpat_x_assum `(fs,k) = (C.ctx_functions,ist)`
        (strip_assume_tac o REWRITE_RULE[PAIR_EQ]) >>
      qpat_x_assum `fs = C.ctx_functions` SUBST_ALL_TAC >>
      qpat_x_assum `k = ist` SUBST_ALL_TAC >>
      asm "suffix" (qspecl_then [`C`,`ist`,`fns`,`ist'`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  qabbrev_tac `A = C with ctx_functions := fs` >>
  asm "suffix" (qspecl_then [`A`,`k`,`fns`,`ist'`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `A`])) >>
  simp[Abbr `A`] >> metis_tac[]
QED
