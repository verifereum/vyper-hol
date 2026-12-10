Theory vyperEvalScopesProgress
Ancestors
  pair sum vyperMisc vyperContext vyperState vyperCreate vyperCreateFrame vyperInterpreter vyperLookup
  vyperScopePreservation vyperStatePreservation vyperPlaceFrames vyperCallFrame vyperCallOutcomeFrame
  vyperCallOutcome[ignore_grammar] vyperEvalExprPreservesScopesDom

(* Every local of sc that sc' still has is unchanged in sc' or has more
   popped history.  Within an expression the only write to a local is a
   memory pop, which records one entry in the local's popped history
   (record_pop conses; replace_popped keeps the history's length); an
   internal call runs the callee in its own scopes and restores the
   caller's.  So a local whose entry is the same at both ends of an
   evaluation is the same at every point in between: the relation is
   transitive. *)
Definition scopes_progress_def:
  scopes_progress sc sc' <=>
    !n e e'. lookup_scopes n sc = SOME e /\ lookup_scopes n sc' = SOME e' ==>
             e' = e \/ LENGTH e.popped < LENGTH e'.popped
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
  rpt (first_x_assum drule_all >> strip_tac) >> gvs[]
QED

Theorem replace_popped_length[local]:
  !history tv path replacement history'.
    replace_popped tv path replacement history = SOME history' ==>
    LENGTH history' = LENGTH history
Proof
  Induct >> simp[Once replace_popped_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[Once replace_popped_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  first_x_assum drule >> simp[]
QED

Theorem scopes_progress_update:
  find_containing_scope id sc = SOME (pre,env,entry,rest) /\
  (entry' = entry \/ LENGTH entry.popped < LENGTH entry'.popped) ==>
  scopes_progress sc (pre ++ (env |+ (id,entry'))::rest)
Proof
  strip_tac >>
  drule find_containing_scope_lookup >> strip_tac >>
  drule find_containing_scope_pre_none >> strip_tac >>
  drule find_containing_scope_structure >> strip_tac >>
  rw[scopes_progress_def] >> Cases_on `n = id` >>
  gvs[lookup_scopes_update, lookup_scopes_update_other] >> metis_tac[]
QED

Theorem record_pop_length_on_success[local]:
  pop_element arr = INL shortened ==>
  LENGTH (record_pop path arr p history) = SUC (LENGTH history)
Proof
  Cases_on `arr` >> simp[vyperValueOperationTheory.pop_element_def, record_pop_def] >>
  rename1 `pop_element (ArrayV av) = _` >> Cases_on `av` >>
  simp[vyperValueOperationTheory.pop_element_def, record_pop_def]
QED

Theorem entry_pop_step_progress[local]:
  entry_pop_step entry path entry' ==>
  LENGTH entry.popped < LENGTH entry'.popped
Proof
  rw[entry_pop_step_def] >> imp_res_tac replace_popped_length >>
  drule_then (fn th => simp[th]) record_pop_length_on_success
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
  Cases_on `p`
  >- metis_tac[pop_storage_place_scopes_immutables, scopes_progress_refl]
  >- (rename1 `MemoryPlace id path` >> strip_tac >>
      Cases_on `find_containing_scope id st.scopes` >>
      gvs[pop_place_def, bind_def, get_scopes_def, lift_option_type_def,
          return_def, raise_def] >> PairCases_on `x` >>
      gvs[bind_def, ignore_bind_def, lift_sum_def, type_check_def, assert_def,
          check_def, set_scopes_def, return_def, raise_def, AllCaseEqs()] >>
      fs[GSYM lift_sum_def, GSYM lift_option_type_def] >>
      imp_res_tac lift_sum_state >> imp_res_tac lift_option_type_state >> gvs[] >>
      pairarg_tac >> gvs[bind_def, ignore_bind_def, set_scopes_def, return_def] >>
      irule scopes_progress_update >> goal_assum (drule_at Any) >>
      gvs[lift_option_type_def, lift_sum_def, sum_CASE_rator, option_CASE_rator,
          return_def, raise_def, AllCaseEqs()] >>
      imp_res_tac replace_popped_length >> simp[record_pop_def]) >>
  simp[pop_place_def, bind_def, get_immutables_def,
       get_address_immutables_def, lift_option_type_def, lift_sum_def,
       return_def, raise_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[bind_def, ignore_bind_def,
           lift_option_type_def, lift_sum_def, get_immutables_def,
           get_address_immutables_def, return_def, raise_def]) >>
  metis_tac[set_immutable_scopes, scopes_progress_refl]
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
