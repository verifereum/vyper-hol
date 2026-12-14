Theory vyperEvalScopesProgress
Ancestors
  pair sum pred_set vyperPlaceInvariants vyperValueOperation vyperMisc vyperContext vyperState vyperCreate vyperCreateFrame vyperInterpreter vyperLookup
  vyperScopePreservation vyperStatePreservation vyperPlaceFrames vyperCallFrame vyperCallOutcomeFrame
  vyperCallOutcome[ignore_grammar] vyperEvalExprPreservesScopesDom

(* A retained entry is unchanged or loses readable paths at the same type. *)
Definition scopes_progress_def:
  scopes_progress sc sc' <=>
    !n e e'. lookup_scopes n sc = SOME e /\ lookup_scopes n sc' = SOME e' ==>
      e' = e \/
      (e'.type = e.type /\
       {path | ISL (evaluate_subscripts e'.type e'.value path)} PSUBSET
       {path | ISL (evaluate_subscripts e.type e.value path)})
End

Theorem scopes_progress_refl[simp]:
  scopes_progress sc sc
Proof
  rw[scopes_progress_def] >> gvs[]
QED

Theorem lookup_scopes_dom_some[local]:
  !sc1 sc2 n e. MAP FDOM sc1 = MAP FDOM sc2 /\ lookup_scopes n sc1 = SOME e ==>
    ?e2. lookup_scopes n sc2 = SOME e2
Proof
  Induct >> Cases_on `sc2` >> simp[lookup_scopes_def] >> rpt gen_tac >>
  strip_tac >> Cases_on `FLOOKUP h' n` >> gvs[AllCaseEqs()] >>
  gvs[finite_mapTheory.FLOOKUP_DEF] >> metis_tac[]
QED

Theorem scopes_progress_trans:
  MAP FDOM sc1 = MAP FDOM sc2 /\
  scopes_progress sc1 sc2 /\ scopes_progress sc2 sc3 ==> scopes_progress sc1 sc3
Proof
  rw[scopes_progress_def] >>
  drule_all lookup_scopes_dom_some >> strip_tac >>
  rpt (first_x_assum drule_all >> strip_tac) >>
  gvs[] >> metis_tac[PSUBSET_TRANS]
QED

Theorem scopes_progress_lookup_eq_endpoints:
  scopes_progress sc mid /\ scopes_progress mid sc' /\
  lookup_scopes n sc = SOME e /\ lookup_scopes n mid = SOME m /\
  lookup_scopes n sc' = SOME e ==> m = e
Proof
  rw[scopes_progress_def] >>
  rpt (first_x_assum drule_all >> strip_tac) >>
  gvs[] >> metis_tac[PSUBSET_TRANS, PSUBSET_IRREFL]
QED

Theorem scopes_progress_update:
  find_containing_scope id sc = SOME (pre,env,entry,rest) /\
  (entry' = entry \/
   (entry'.type = entry.type /\
    {path | ISL (evaluate_subscripts entry'.type entry'.value path)} PSUBSET
    {path | ISL (evaluate_subscripts entry.type entry.value path)})) ==>
  scopes_progress sc (pre ++ (env |+ (id,entry'))::rest)
Proof
  strip_tac >>
  drule find_containing_scope_lookup >> strip_tac >>
  drule find_containing_scope_pre_none >> strip_tac >>
  drule find_containing_scope_structure >> strip_tac >>
  rw[scopes_progress_def] >> Cases_on `n = id` >>
  gvs[lookup_scopes_update,
      lookup_scopes_update_other] >> metis_tac[]
QED

Theorem entry_pop_step_progress[local]:
  entry_pop_step entry path entry' ==>
  entry'.type = entry.type /\
  {k | ISL (evaluate_subscripts entry'.type entry'.value k)} PSUBSET
  {k | ISL (evaluate_subscripts entry.type entry.value k)}
Proof
  simp[entry_pop_step_def] >> strip_tac >> gvs[] >>
  Cases_on `arr` >> gvs[popped_value_def, pop_element_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >>
  gvs[popped_value_def, pop_element_def, AllCaseEqs()] >>
  irule pop_readable_paths_proper_subset >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem scope_pop_step_scopes_progress[local]:
  scope_pop_step sc ev sc' ==> scopes_progress sc sc'
Proof
  PairCases_on `ev` >> rw[scope_pop_step_def] >>
  drule entry_pop_step_progress >> strip_tac >>
  drule scopes_progress_update >> disch_then (qspec_then `next` mp_tac) >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >> simp[]
QED

Theorem scope_pop_trace_scopes_progress[local]:
  !events sc sc'. scope_pop_trace sc events sc' ==> scopes_progress sc sc'
Proof
  Induct >- simp[scope_pop_trace_def] >>
  rw[scope_pop_trace_def] >>
  `scope_pop_trace sc [h] middle` by simp[scope_pop_trace_def] >>
  drule scope_pop_trace_scopes_dom >> strip_tac >>
  drule scope_pop_step_scopes_progress >> strip_tac >>
  irule scopes_progress_trans >> metis_tac[]
QED

Theorem scope_pop_effect_scopes_progress[local]:
  f st = (res,st') ==> scope_pop_effect f ==> scopes_progress st.scopes st'.scopes
Proof
  rw[scope_pop_effect_def] >> first_x_assum drule >> strip_tac >>
  drule scope_pop_trace_scopes_progress >> simp[]
QED

Theorem pop_place_scopes_progress[local]:
  pop_place cx p st = (res,st') ==> scopes_progress st.scopes st'.scopes
Proof
  metis_tac[scope_pop_effect_scopes_progress, pop_place_scope_effect]
QED

Theorem finally_set_scopes_then_scopes[local]:
  finally f (bind (set_scopes prev) k) st = (res,st') ==>
  (!s r t. k () s = (r,t) ==> t.scopes = s.scopes) ==>
  st'.scopes = prev
Proof
  rpt strip_tac >>
  fs[finally_def, AllCaseEqs(), ignore_bind_def, bind_def,
     set_scopes_def, return_def, raise_def] >>
  gvs[] >> first_x_assum drule >> simp[]
QED

(* The callee's scopes are restored whether or not it halts, and the lock
   release after it leaves them alone. *)
Theorem finally_unless_halt_set_scopes_then[local]:
  !f prev g st res st'.
    finally_unless_halt (finally f (set_scopes prev)) g st = (res,st') ==>
    (!s r t. g s = (r,t) ==> t.scopes = s.scopes) ==>
    st'.scopes = prev
Proof
  rw[finally_unless_halt_def, ignore_bind_def, bind_def, return_def,
     raise_def, AllCaseEqs()] >>
  imp_res_tac finally_set_scopes >> gvs[] >> res_tac >> gvs[]
QED

Theorem eval_mutual_scopes_progress[local]:
  (!cx:evaluation_context. !s:stmt. T) /\
  (!cx:evaluation_context. !ss:stmt list. T) /\
  (!cx:evaluation_context. !it:iterator. T) /\
  (!cx:evaluation_context. !tv:type_value. !id:string. !body:stmt list.
    !cur:(eval_result # num) option. !vs:eval_result list. T) /\
  (!cx e st res st'. eval_expr cx e st = (res,st') ==>
    scopes_progress st.scopes st'.scopes) /\
  (!cx es st res st'. eval_exprs cx es st = (res,st') ==>
    scopes_progress st.scopes st'.scopes) /\
  (!cx bt st res st'. eval_base_place cx bt st = (res,st') ==>
    scopes_progress st.scopes st'.scopes) /\
  (!cx bt st res st'. eval_target_place cx bt st = (res,st') ==>
    scopes_progress st.scopes st'.scopes) /\
  (!cx:evaluation_context. !g:assignment_target. !v:value. T) /\
  (!cx:evaluation_context. !gs:assignment_target list. !vs:value list. T)
Proof
  simp[] >> rpt conj_tac >> rpt strip_tac >>
  drule scope_pop_effect_scopes_progress >> simp[eval_mutual_scope_pop_effect]
QED

Theorem eval_scopes_progress:
  (!cx e st res st'. eval_expr cx e st = (res,st') ==>
     scopes_progress st.scopes st'.scopes) /\
  (!cx es st res st'. eval_exprs cx es st = (res,st') ==>
     scopes_progress st.scopes st'.scopes) /\
  (!cx bt st res st'. eval_base_place cx bt st = (res,st') ==>
     scopes_progress st.scopes st'.scopes) /\
  (!cx bt st res st'. eval_target_place cx bt st = (res,st') ==>
     scopes_progress st.scopes st'.scopes)
Proof
  metis_tac[eval_mutual_scopes_progress]
QED
