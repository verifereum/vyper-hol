Theory intCallCalleeInterleavedTransport
Ancestors
  bodyFullShared exprLoweringProps localPtrsProps loweringStateRelDefs
  compileEnv ptrDiscipline venomState venomInst finite_map words

(* Scratch may add a slot, but it does not change the witnesses of a
   local region: the binding in ce_vars, its source scope, or its address. *)
Theorem intcall_callee_scratch_local_frame:
  ce'.ce_vars = ce.ce_vars /\ scopes' = scopes /\
  u.vs_memory = s.vs_memory /\
  (!n x sz. FLOOKUP ce.ce_vars n = SOME (PtrVar (Var x) sz) ==>
    not_fresh_at pre x) /\
  (!x. not_fresh_at pre x ==> lookup_var x u = lookup_var x s) /\
  (!aid r. FLOOKUP s.vs_allocas aid = SOME r ==>
    FLOOKUP u.vs_allocas aid = SOME r) /\
  (!aid b sz. FLOOKUP u.vs_allocas aid = SOME (b,sz) /\
    FLOOKUP s.vs_allocas aid = NONE ==> s.vs_alloca_next <= b) /\
  s.vs_alloca_next <= u.vs_alloca_next ==>
  (!n b sz. local_region ce' scopes' u n b sz <=>
           local_region ce scopes s n b sz) /\
  (local_ptrs_rel func ce scopes s ==> local_ptrs_rel func ce' scopes' u)
Proof
  strip_tac >>
  `!n x sz. FLOOKUP ce.ce_vars n = SOME (PtrVar (Var x) sz) ==>
    lookup_var x u = lookup_var x s` by metis_tac[] >>
  conj_tac
  >- (simp[local_region_def] >> metis_tac[]) >>
  strip_tac >> gvs[] >>
  irule local_ptrs_rel_cenv_cong >> qexists_tac `ce` >> simp[] >>
  irule local_ptrs_rel_mem_agree >> qexists_tac `s` >>
  simp[] >> metis_tac[]
QED

Theorem intcall_callee_scratch_return_sep:
  return_buf_sep d ce es s /\
  (!n b sz. local_region ce' ee.scopes u n b sz ==>
            local_region ce es.scopes s n b sz) /\
  (!aid r. FLOOKUP s.vs_allocas aid = SOME r ==>
    FLOOKUP u.vs_allocas aid = SOME r) /\
  (!aid b sz. FLOOKUP u.vs_allocas aid = SOME (b,sz) /\
    FLOOKUP s.vs_allocas aid = NONE ==> s.vs_alloca_next <= b) /\
  (!w sz. d = SOME (w,sz) ==> w2n w + sz <= s.vs_alloca_next) ==>
  return_buf_sep d ce' ee u
Proof
  strip_tac >> irule return_buf_sep_transport >>
  reverse conj_tac
  >- (qexistsl_tac [`ce`,`es`,`s`] >> simp[]) >>
  rpt gen_tac >> strip_tac >> gvs[bodySimFullTheory.return_buf_sep_def] >>
  fs[allocas_from_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP s.vs_allocas aid`
  >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  Cases_on `x` >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]
QED
