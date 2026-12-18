Theory functionInlinerCandidateFold
Ancestors
  o2FunctionInlinerContract
  fcgReachableContext
  functionInlinerCandidateMask functionInlinerCandidateReach
  functionInlinerContract functionInlinerDefs o1PassContract fcgDefs
  venomInst list pair

Triviality snapshot_reachable_step_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,k) /\
  inliner_shape_ok_at shape C /\
  lookup_function callee.fn_name C.ctx_functions = SOME callee /\
  ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                call.inst_operands = Label callee.fn_name::args) /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
    lookup_function callee.fn_name (C with ctx_functions := fns).ctx_functions = SOME callee /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
    ((fns,k) = (C.ctx_functions,ist) \/
     MEM callee (reachable_ctx C).ctx_functions /\
     inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist = (fns,k))
Proof
  strip_tac >> simp[] >>
  drule_all inliner_snapshot_site_mask_at >>
  disch_then (qspecl_then [`ist`,`id`] mp_tac) >> simp[] >> strip_tac >>
  simp[] >>
  Cases_on `fcg_is_reachable (fcg_analyze C) callee.fn_name`
  >- (`MEM callee (reachable_ctx C).ctx_functions` by
        (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[lookup_function_MEM]) >>
      `EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) (fcg_analyze C).fcg_reachable` by
        simp[EVERY_MEM, fcg_is_reachable_def] >>
      simp[] >> rpt strip_tac >> metis_tac[inline_at_site_reachable_other_at]) >>
  `inline_at_site (fcg_analyze C).fcg_reachable callee id C.ctx_functions ist =
   (C.ctx_functions,ist)` by metis_tac[inliner_unreachable_callee_site_noop_at] >>
  gvs[]
QED

(* Compose from the suffix back to the head; intermediate fits need not
   hold until supplied by the already-composed suffix motive. *)
Theorem inliner_snapshot_fold_with_inv_at:
  !Inv reach callee R sites C ist fns ist'.
    (!A j. Inv A j ==> inliner_shape_ok_at shape A) /\
    (!A j id fs k.
       Inv A j /\ MEM callee (reachable_ctx A).ctx_functions /\
       inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) ==>
       Inv (A with ctx_functions := fs) k) /\
    (!A j. Inv A j ==> R A j A j) /\
    (!A j id fs k F l.
       Inv A j /\
       MEM callee (reachable_ctx A).ctx_functions /\
       inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) /\
       R (A with ctx_functions := fs) k F l ==> R A j F l) /\
    FOLDL (\(fs,j) site. inline_at_site reach callee site.inst_id fs j)
      (C.ctx_functions,ist) sites = (fns,ist') /\
    Inv C ist /\
    lookup_function callee.fn_name C.ctx_functions = SOME callee /\
    ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                  call.inst_operands = Label callee.fn_name::args) /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
      Inv (C with ctx_functions := fns) ist' /\
      (!nm. nm <> callee.fn_name ==>
            (MEM nm reach <=> fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
      R C ist (C with ctx_functions := fns) ist'
Proof
  ntac 4 gen_tac >> Induct
  >- (simp[] >> metis_tac[]) >>
  pop_assum (mk_asm "suffix") >>
  rpt gen_tac >> pure_rewrite_tac[FOLDL, UNCURRY, LET_THM, FST, SND] >>
  BETA_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `inline_at_site reach callee site.inst_id _ _` >>
  Cases_on `inline_at_site reach callee site.inst_id C.ctx_functions ist` >>
  rename1 `inline_at_site reach callee _ _ _ = (fs,k)` >>
  `inliner_shape_ok_at shape C` by metis_tac[] >>
  drule_all snapshot_reachable_step_at >> pure_rewrite_tac[LET_THM] >>
  BETA_TAC >> strip_tac
  >- (qpat_x_assum `(fs,k) = (C.ctx_functions,ist)`
        (strip_assume_tac o REWRITE_RULE[PAIR_EQ]) >>
      qpat_x_assum `fs = C.ctx_functions` SUBST_ALL_TAC >>
      qpat_x_assum `k = ist` SUBST_ALL_TAC >>
      asm "suffix" (qspecl_then [`C`,`ist`,`fns`,`ist'`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  qabbrev_tac `A = C with ctx_functions := fs` >>
  `Inv A k` by (simp[Abbr `A`] >> metis_tac[]) >>
  asm "suffix" (qspecl_then [`A`,`k`,`fns`,`ist'`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `A`])) >>
  simp[Abbr `A`] >> metis_tac[]
QED

Theorem inliner_snapshot_fold_with_inv:
  !Inv reach callee R sites C ist fns ist'.
    (!A j. Inv A j ==> inliner_shape_ok A) /\
    (!A j id fs k.
       Inv A j /\ MEM callee (reachable_ctx A).ctx_functions /\
       inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) ==>
       Inv (A with ctx_functions := fs) k) /\
    (!A j. Inv A j ==> R A j A j) /\
    (!A j id fs k F l.
       Inv A j /\
       MEM callee (reachable_ctx A).ctx_functions /\
       inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) /\
       R (A with ctx_functions := fs) k F l ==> R A j F l) /\
    FOLDL (\(fs,j) site. inline_at_site reach callee site.inst_id fs j)
      (C.ctx_functions,ist) sites = (fns,ist') /\
    Inv C ist /\
    lookup_function callee.fn_name C.ctx_functions = SOME callee /\
    ~(?call args. MEM call (fn_insts callee) /\ call.inst_opcode = INVOKE /\
                  call.inst_operands = Label callee.fn_name::args) /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) ==>
      Inv (C with ctx_functions := fns) ist' /\
      (!nm. nm <> callee.fn_name ==>
            (MEM nm reach <=> fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
      R C ist (C with ctx_functions := fns) ist'
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_snapshot_fold_with_inv_at))
QED
