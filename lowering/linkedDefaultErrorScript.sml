(* Exclude the source exemption while evaluating omitted checked defaults. *)
Theory linkedDefaultError
Ancestors
  runtimeDefaultErrorDescent groupedRejectSourceError sourceExemptMods e2eDefs
  supportedProgram supportedExprTraverse whitelistCheckerConsts constSubst
  vyperABI vyperAST vyperInterpreter contractABI list

Theorem runtime_constant_defaults_no_exempt_mods:
  EVERY (runtime_constant_expr mods) ds /\ no_sha256_exprs ds /\
  eval_exprs cx ds st = (INR (Error err),ee) ==>
  ~unspecified_behaviour_exempt_mods mods err
Proof
  strip_tac >> strip_tac >>
  `unspecified_behaviour_exempt [] err` by
    fs[unspecified_behaviour_exempt_mods_def, unspecified_behaviour_exempt_def] >>
  `!st ee. eval_exprs cx ds st <> (INR (Error err),ee)` by
    (irule default_eval_error_if_descent >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `mods` >> simp[] >> rpt gen_tac >> strip_tac >>
     drule grouped_default_error_descent >> disch_then irule >>
     simp[] >> qexists_tac `mods` >> simp[] >>
     first_assum ACCEPT_TAC) >>
  metis_tac[]
QED
