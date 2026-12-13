Theory bodyLoopImmutableFrame
Ancestors
  alist list relation vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperTypeContract vyperTypeSystem vyperStorageAccessFrame
  vyperTypeCallGraphSoundness vyperAST vyperState vyperInterpreter
  vyperBareGlobalName vyperImmutablesPreservation vyperStoragePlaceProvenance
  vyperContext vyperCallOutcomeFrame vyperEvalFrame vyperMachineFrame
  vyperScopePreservation vyperCreateFrame vyperLookupStorage vyperMisc
  whitelistForIterImmFrame bodyStorageCases rich_list
  vyperGuardedTargetBind vyperLiveObservationFrame[qualified]

(* A loop's initial calls generate a set closed under callable bodies and
   defaults. The checker guards each member of this set against writes. *)
Theorem loop_calls_reachable_writes:
  immutable_place mods p /\
  EVERY (callee_writes_ok mods p) calls ==>
  ?reached.
    EVERY reached calls /\
    !sid fn ts deploy mut nr args dflts ret body.
      reached (sid,fn) /\
      ALOOKUP mods sid = SOME ts /\
      lookup_callable_function deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (callee_write_ok p)) dflts /\
      stmts_writes_ok (callee_write_ok p) body /\
      EVERY reached (function_int_calls dflts body)
Proof
  strip_tac >>
  qexists_tac
    `\callee. ?origin. MEM origin calls /\
      (origin = callee \/
       TC (call_edge_rel (contract_call_edges mods)) origin callee)` >>
  conj_tac >- (simp[EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `origin` (CONJUNCTS_THEN assume_tac)) STRIP_ASSUME_TAC) >>
  rename1 `lookup_callable_function deploy fn ts =
             SOME (mut,nr,args,dflts,ret,bod)` >>
  Cases_on `dflts = [] /\ bod = []`
  >- gvs[stmt_writes_ok_def, function_int_calls_def, int_calls_expr_def,
         int_calls_stmt_def] >>
  `?vis mut' nr' raw args' ret'.
     MEM (FunctionDecl vis mut' nr' raw fn args' dflts ret' bod) ts` by
    metis_tac[lookup_callable_function_SOME_decompose] >>
  strip_tac >>
  drule ALOOKUP_MEM >> strip_tac >>
  `EVERY (expr_writes_ok (callee_write_ok p)) dflts /\
   stmts_writes_ok (callee_write_ok p) bod` by
    (qpat_x_assum `EVERY _ calls` mp_tac >>
     simp[EVERY_MEM] >> disch_then drule >>
     simp[callee_writes_ok_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
     disch_then (drule_at Any) >> disch_then (drule_at Any) >>
     simp[contract_reachable_TC] >> metis_tac[]) >>
  simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM ((sid,fn),callee) (contract_call_edges mods)` by
    (irule contract_call_edges_function >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
     metis_tac[]) >>
  metis_tac[TC_SUBSET, TC_TRANSITIVE, transitive_def, call_edge_rel_def]
QED

Theorem extend_immutable_array_field_error[local]:
  lookup_immutable cx st src name = SOME (ArrayTV elem bound,ArrayV av) ==>
  ?err. extend_place cx (PlaceR (ImmutablePlace src name []))
          (AttrSubscript fld) st = (INR err,st)
Proof
  simp[lookup_immutable_def, extend_place_def, read_place_def,
       place_type_value_def, get_immutables_def, get_address_immutables_def,
       bind_def, ignore_bind_def, lift_option_type_def, lift_sum_def,
       return_def, raise_def, subscripts_type_def, evaluate_subscripts_def] >>
  Cases_on `ALOOKUP st.immutables cx.txn.target` >> simp[] >>
  strip_tac >> simp[return_def, raise_def, subscripts_type_def,
                    evaluate_subscripts_def]
QED

Theorem eval_base_place_immutable_array_access[local]:
  !target cx st st' src name path elem bound av.
    lookup_immutable cx st src name = SOME (ArrayTV elem bound,ArrayV av) /\
    eval_base_place cx target st =
      (INL (PlaceR (ImmutablePlace src name path)),st') ==>
    !pending. place_access target pending = (TopLevelNameTarget (src,name),[]) \/
      (target = TopLevelNameTarget (src,name) /\ path = [])
Proof
  measureInduct_on `base_assignment_target_size target` >>
  Cases_on `target` >> rpt strip_tac
  >~ [`eval_base_place _ (NameTarget _) _ = _`]
  >- gvs[Once eval_base_place_eqs, Once evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
         type_check_def, assert_def, return_def, raise_def, AllCaseEqs()]
  >~ [`eval_base_place _ (TopLevelNameTarget _) _ = _`]
  >- (rename1 `eval_base_place cx (TopLevelNameTarget nsid) st = _` >>
      PairCases_on `nsid` >> gvs[Once eval_base_place_eqs, Once evaluate_def] >>
      metis_tac[lookup_global_immutable_root]) >>
  gvs[Once eval_base_place_eqs, Once evaluate_def, bind_def, AllCaseEqs(), raise_def] >>
  drule extend_place_immutable_root >> strip_tac >> gvs[] >>
  rename1 `eval_base_place cx inner st = _` >>
  first_x_assum (qspec_then `inner` mp_tac) >> simp[] >> strip_tac >>
  simp[place_access_def] >>
  first_x_assum (qspecl_then [`cx`,`st`] mp_tac) >>
  disch_then drule_all >> strip_tac
  >~ [`place_access inner [] = _`]
  >- (first_x_assum (qspec_then `[]` strip_assume_tac) >>
      gvs[place_access_def]) >>
  gvs[place_access_def] >>
  qmatch_asmsub_rename_tac
    `extend_place cx (PlaceR (ImmutablePlace src name child)) (AttrSubscript fld) mid` >>
  first_x_assum (qspec_then `fld::pending` strip_assume_tac) >> gvs[] >>
  gvs[Once eval_base_place_eqs, Once evaluate_def] >>
  drule lookup_global_immutables >> strip_tac >>
  `?err. extend_place cx (PlaceR (ImmutablePlace src name []))
           (AttrSubscript fld) mid = (INR err,mid)` by
    (irule extend_immutable_array_field_error >>
     qexistsl [`av`,`bound`,`elem`] >> gvs[lookup_immutable_def]) >>
  gvs[]
QED

Theorem immutable_array_guarded_target:
  lookup_immutable cx st src name = SOME (ArrayTV elem bound,ArrayV av) /\
  callee_write_ok (TopLevelNameTarget (src,name)) target /\
  eval_target_place cx target st = (INL pl,st') ==>
  !path. pl <> ImmutablePlace src name path
Proof
  rpt strip_tac >> gvs[Once eval_target_place_eq, Once evaluate_def, bind_def, get_place_def,
                      return_def, raise_def, AllCaseEqs()] >>
  rename1 `get_place pv _ = _` >> Cases_on `pv` >>
  gvs[get_place_def, return_def, raise_def] >>
  drule_all eval_base_place_immutable_array_access >>
  disch_then (qspec_then `[]` strip_assume_tac) >>
  gvs[callee_write_ok_def, place_contains_def, place_access_def]
QED

Theorem callee_write_ok_global[local]:
  FST (place_access p []) = TopLevelNameTarget nid ==>
  callee_write_ok p = (\w. ~place_contains w p)
Proof
  simp[FUN_EQ_THM, callee_write_ok_def] >> strip_tac >> gen_tac >>
  Cases_on `FST (place_access w [])` >> simp[place_contains_def]
QED

Theorem loop_iterator_place_in_expr_places[local]:
  !e p. loop_iterator_place e = SOME p ==> MEM p (expr_places e)
Proof
  measureInduct_on `expr_size e` >>
  Cases_on `e` >> simp[loop_iterator_place_def,expr_places_def,AllCaseEqs(),MEM_MAP] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  first_x_assum drule >> simp[]
QED

val selected_cell = ``\s. ?v. lookup_immutable cx s src name = SOME (root_ty,v) /\
                          evaluate_subscripts root_ty v path = INL selected``;
val selected_relation = rhs (concl (DEPTH_CONV BETA_CONV
  ``\s t. ^selected_cell s ==> ^selected_cell t``));

Theorem guarded_immutable_body_observation_mods[local]:
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  loop_iterator_place e = SOME p /\
  immutable_place mods p /\
  FST (place_access p []) = TopLevelNameTarget nid /\
  iterator_unmodified (Array e) ss /\
  stmt_loop_calls_ok mods (For id et (Array e) bound ss) /\
  (!cy target s pl t.
    cy.txn.target = cx.txn.target /\ callee_write_ok p target /\
    eval_target_place cy target s = (INL pl,t) /\
    obs s.immutables /\ obs t.immutables ==>
    (!v. state_rel_frame (\x y. obs x.immutables ==> obs y.immutables)
            (write_place cy pl v)) /\
    (!v. state_rel_frame (\x y. obs x.immutables ==> obs y.immutables)
            (append_place cy pl v)) /\
    state_rel_frame (\x y. obs x.immutables ==> obs y.immutables)
      (pop_place cy pl)) /\
  obs st.immutables /\ eval_stmts cx ss st = (res,st') ==>
  obs st'.immutables
Proof
  simp[iterator_unmodified_def, stmt_loop_calls_ok_def] >> rpt strip_tac >>
  qpat_x_assum `case loop_iterator_place e of NONE => T | SOME _ => _` mp_tac >>
  simp[] >> strip_tac >> drule_all loop_calls_reachable_writes >> strip_tac >>
  `stmts_writes_ok (callee_write_ok p) ss` by
    (drule callee_write_ok_global >> disch_then SUBST1_TAC >>
     fs[EVERY_MEM] >> metis_tac[loop_iterator_place_in_expr_places]) >>
  `state_rel_frame (\s t. obs s.immutables ==> obs t.immutables)
     (eval_stmts cx ss)` by
    (mp_tac (BETA_RULE (Q.INST [`addr` |-> `cx.txn.target`, `deploy` |-> `cx.in_deploy`,
       `M` |-> `ALOOKUP mods`, `G` |-> `callee_write_ok p`, `P` |-> `reached`]
       (cj 2 vyperLiveObservationFrameTheory.live_guarded_list_observation_frames))) >>
     impl_tac >-
       (conj_tac >-
          (rpt strip_tac >>
           qpat_assum `!sid fn ts deploy mut nr args dflts ret body. _`
             (drule_all_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
        first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`cx`,`ss`] mp_tac) >>
     simp[FUN_EQ_THM,get_module_code_def]) >>
  drule_all state_rel_frame_at >> simp[]
QED

Theorem for_selected_immutable_body_frame_from_guard_mods:
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  loop_iterator_place e = SOME p /\
  immutable_place mods p /\
  FST (place_access p []) = TopLevelNameTarget (src,name) /\
  iterator_unmodified (Array e) ss /\
  stmt_loop_calls_ok mods (For id et (Array e) bound ss) /\
  (!cx' target s pl t.
      cx'.txn.target = cx.txn.target /\ callee_write_ok p target /\
      eval_target_place cx' target s = (INL pl,t) /\
      (?v. lookup_immutable cx s src name = SOME (root_ty,v) /\
           evaluate_subscripts root_ty v path = INL selected) /\
      (?v. lookup_immutable cx t src name = SOME (root_ty,v) /\
           evaluate_subscripts root_ty v path = INL selected) ==>
      (!v. state_rel_frame ^selected_relation (write_place cx' pl v)) /\
      (!v. state_rel_frame ^selected_relation (append_place cx' pl v)) /\
      state_rel_frame ^selected_relation (pop_place cx' pl)) /\
  (?v. lookup_immutable cx st src name = SOME (root_ty,v) /\
       evaluate_subscripts root_ty v path = INL selected) /\
  eval_stmts cx ss st = (res,st') ==>
  ?v. lookup_immutable cx st' src name = SOME (root_ty,v) /\
      evaluate_subscripts root_ty v path = INL selected
Proof
  mp_tac (Q.INST [`obs` |-> `\imm. ^selected_cell (st with immutables := imm)`,
                  `nid` |-> `(src,name)`] guarded_immutable_body_observation_mods) >>
  simp[lookup_immutable_def]
QED

(* The guarded mutation rule sees the target's actual success. Its frame is
   transported to the eventual mutation, even across RHS evaluation. *)
Theorem for_selected_immutable_body_frame_from_guard:
  ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\
  loop_iterator_place e = SOME p /\
  immutable_place [(NONE,tops)] p /\
  FST (place_access p []) = TopLevelNameTarget (src,name) /\
  iterator_unmodified (Array e) ss /\
  stmt_loop_calls_ok [(NONE,tops)] (For id et (Array e) bound ss) /\
  (!cx' target s pl t.
      cx'.txn.target = cx.txn.target /\ callee_write_ok p target /\
      eval_target_place cx' target s = (INL pl,t) /\
      (?v. lookup_immutable cx s src name = SOME (root_ty,v) /\
           evaluate_subscripts root_ty v path = INL selected) /\
      (?v. lookup_immutable cx t src name = SOME (root_ty,v) /\
           evaluate_subscripts root_ty v path = INL selected) ==>
      (!v. state_rel_frame ^selected_relation (write_place cx' pl v)) /\
      (!v. state_rel_frame ^selected_relation (append_place cx' pl v)) /\
      state_rel_frame ^selected_relation (pop_place cx' pl)) /\
  (?v. lookup_immutable cx st src name = SOME (root_ty,v) /\
       evaluate_subscripts root_ty v path = INL selected) /\
  eval_stmts cx ss st = (res,st') ==>
  ?v. lookup_immutable cx st' src name = SOME (root_ty,v) /\
      evaluate_subscripts root_ty v path = INL selected
Proof
  ACCEPT_TAC (Q.INST [`mods` |-> `[(NONE,tops)]`]
    for_selected_immutable_body_frame_from_guard_mods)
QED
