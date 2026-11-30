(* Successful list evaluation preserves the linked source invariant and
   supplies the runtime types of the values read. *)
Theory bodyEvalExprsTypingMods
Ancestors
  exprSimHypsDefs vyperTypeEvalSoundness vyperTypeExprSoundness
  vyperEvalOutcomeSuffix stmtPoppedKeys

Theorem eval_exprs_typed_mods:
  expr_sim_inv_mods mods cenv cx env st /\ well_typed_exprs env es /\
  call_evaluation_safe cx (int_calls_exprs es) /\
  eval_exprs cx es st = (INL vs,fin) ==>
  expr_sim_inv_mods mods cenv cx env fin /\ exprs_runtime_typed env es vs
Proof
  strip_tac >>
  drule_then assume_tac (cj 6 eval_outcome_suffix_mutual) >>
  fs[expr_sim_inv_mods_def] >>
  drule_all_then assume_tac (CONJUNCT1 (SPEC_ALL (cj 6 eval_scc_type_sound_mutual))) >>
  drule_all_then assume_tac eval_exprs_popped_keys_indexed >>
  `outcomes_accounts_typed fin.outcomes` by
    (rw[outcomes_accounts_typed_def] >>
     drule_then irule outcome_suffix_EVERY >>
     fs[outcomes_accounts_typed_def]) >>
  `IS_SOME fin.outcomes` by
    gvs[outcome_suffix_def] >>
  gvs[] >> conj_tac >> first_assum ACCEPT_TAC
QED
