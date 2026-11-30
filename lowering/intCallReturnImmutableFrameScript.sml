(* Immutable metadata survives source-side return, even when values change. *)
Theory intCallReturnImmutableFrame
Ancestors
  bodyIntCallSeams externalBodySupport vyperImmutableMetadataFrame
  vyperPlaceWriteSoundness exprLoweringProps placeMemoryProtectedFrame bodyInvSplit

Theorem intcall_return_immutable_metadata:
  intcall_callee_src_at cx src name mut nr ss es = (INL v,ee) /\
  unlock_if_nr cx nr (is_view_mut mut) ee = (INL (),out) ==>
  immutable_metadata_frame es out
Proof
  strip_tac >>
  `out.immutables = ee.immutables` by
    (qpat_x_assum `unlock_if_nr _ _ _ _ = _` mp_tac >>
     simp[vyperInterpreterTheory.unlock_if_nr_def] >>
     Cases_on `nr /\ mut <> View /\ mut <> Pure` >>
     simp[vyperStateTheory.return_def] >>
     Cases_on `cx.nonreentrant_slot` >> simp[vyperStateTheory.return_def] >>
     metis_tac[vyperStatePreservationTheory.release_nonreentrant_lock_immutables]) >>
  qpat_x_assum `intcall_callee_src_at _ _ _ _ _ _ _ = _` mp_tac >>
  simp[intcall_callee_src_at_def, Excl "lock_if_nr_def"] >>
  Cases_on `lock_if_nr cx nr (is_view_mut mut) es` >> Cases_on `q` >>
  gvs[vyperStateTheory.ignore_bind_def, vyperStateTheory.bind_def, Excl "lock_if_nr_def"] >>
  strip_tac >>
  drule_then strip_assume_tac external_body_lock_frame >>
  rename1 `lock_if_nr _ _ _ _ = (INL (),locked)` >>
  Cases_on `eval_stmts (cx with stk updated_by CONS (src,name)) ss locked` >>
  rename1 `eval_stmts _ _ _ = (res,last)` >>
  drule_then assume_tac (cj 2 eval_metadata_frame_mutual) >>
  `last.immutables = out.immutables` by
    (Cases_on `res` >>
     gvs[vyperStateTheory.try_def, vyperStateTheory.ignore_bind_def,
         vyperStateTheory.bind_def, vyperStateTheory.return_def, vyperStateTheory.raise_def] >>
     rename1 `eval_stmts _ _ _ = (INR err,last)` >>
     Cases_on `err` >>
     gvs[vyperInterpreterTheory.handle_function_def,
         vyperStateTheory.return_def, vyperStateTheory.raise_def]) >>
  fs[immutable_metadata_frame_def] >> metis_tac[]
QED

Theorem immutable_alloca_sep_metadata_fields:
  immutable_alloca_sep func ce cx es s /\
  immutable_metadata_frame es eo /\
  q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next /\
  (!id b sz. local_region ce eo.scopes q id b sz ==>
             local_region ce es.scopes s id b sz) ==>
  immutable_alloca_sep func ce cx eo q
Proof
  simp_tac bool_ss [immutable_alloca_sep_def, immutable_decl_sep_alt] >>
  strip_tac >> conj_tac >- metis_tac[] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?old. FLOOKUP
      (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables ce.ce_module imms) name = SOME (tv,old)` by
    (drule (REWRITE_RULE [GSYM AND_IMP_INTRO]
              vyperPlaceWriteSoundnessTheory.immutable_metadata_frame_value_lookup) >>
     disch_then (qspecl_then [`cx.txn.target`, `ce.ce_module`, `name`, `tv`, `v`] mp_tac) >>
     Cases_on `ALOOKUP eo.immutables cx.txn.target` >>
     Cases_on `ALOOKUP es.immutables cx.txn.target` >>
     gvs[vyperStateTheory.get_source_immutables_def, alistTheory.ALOOKUP_def]) >>
  first_x_assum drule_all >> metis_tac[]
QED

Theorem intcall_return_decl_sep_mods:
  stmt_state_rel H ctx func ce cx es s ==>
  immutable_decl_sep_mods ce cx es.scopes s.vs_vars s.vs_allocas s.vs_alloca_next
Proof
  strip_tac >> rw[immutable_decl_sep_mods_def] >>
  `immutable_alloca_sep func (ce with ce_module := src) cx es s` by
    (irule stmt_state_rel_immutable_alloca_sep_source >>
     simp[] >> metis_tac[]) >>
  fs[immutable_alloca_sep_def]
QED
