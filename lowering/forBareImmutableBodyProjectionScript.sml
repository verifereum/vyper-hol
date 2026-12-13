Theory forBareImmutableBodyProjection
Ancestors
  forImmutableBodyProjection vyperTypeContract vyperTypeSystem
  vyperInterpreter vyperBareGlobalName

Theorem for_bare_immutable_array_body_observation_mods:
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  immutable_place mods (TopLevelNameTarget (src,name)) /\
  iterator_unmodified (Array (TopLevelName (ArrayT et bd) (src,name))) ss /\
  stmt_loop_calls_ok mods
    (For id fty (Array (TopLevelName (ArrayT et bd) (src,name))) bound ss) /\
  lookup_immutable cx st src name = SOME (tv,ArrayV av) /\
  eval_stmts cx ss st = (res,st') ==>
  lookup_immutable cx st' src name = lookup_immutable cx st src name
Proof
  strip_tac >>
  `?v. lookup_immutable cx st' src name = SOME (tv,v) /\
       evaluate_subscripts tv v [] = INL (ArrayV av)` by
    (irule for_selected_immutable_array_body_observation_mods >>
     goal_assum (drule_at (Pat `eval_stmts _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `stmt_loop_calls_ok _ _`)) >>
     goal_assum (drule_at (Pat `lookup_immutable _ _ _ _ = _`)) >>
     simp[loop_iterator_place_def,place_access_def,vyperStateTheory.evaluate_subscripts_def]) >>
  gvs[vyperStateTheory.evaluate_subscripts_def]
QED
