Theory functionInlinerRemovalAgree
Ancestors
  functionInlinerDefs ctxLookupAgree fcgCorrectnessProof fcgDefs
  venomExecSemantics venomInst list relation

Theorem lookup_function_remove_function:
  lookup_function nm (remove_function name C).ctx_functions =
  if nm = name then NONE else lookup_function nm C.ctx_functions
Proof
  simp[remove_function_def, lookup_function_def] >>
  qspec_tac (`C.ctx_functions`, `fs`) >> Induct >> simp[FIND_thm] >>
  gen_tac >> Cases_on `h.fn_name = name` >> Cases_on `h.fn_name = nm` >>
  gvs[FIND_thm]
QED

(* Reachable functions stay closed under calls once unresolved targets are
   included: they need not be reachable in the analyzed graph. *)
Theorem remove_function_run_agreement:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  ?R. ctx_agree R C (remove_function name C) /\
      (!entry. C.ctx_entry = SOME entry ==> R entry)
Proof
  strip_tac >>
  qexists_tac `\nm. fcg_is_reachable (fcg_analyze C) nm \/
                    lookup_function nm C.ctx_functions = NONE` >>
  reverse conj_tac
  >- (simp[] >> metis_tac[fcg_analyze_entry_reachable]) >>
  simp[ctx_agree_def] >> qx_gen_tac `caller` >> disch_tac >> conj_tac
  >- (Cases_on `caller = name` >> gvs[lookup_function_remove_function]) >>
  simp[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >>
  rpt strip_tac >>
  Cases_on `lookup_function nm C.ctx_functions` >> simp[] >>
  `fcg_is_reachable (fcg_analyze C) caller` by gvs[] >>
  drule_all fcg_analyze_reachable_sound_proof >>
  disch_then (qx_choose_then `entry` strip_assume_tac) >>
  `fn_directly_calls C caller nm` by
    (simp[fn_directly_calls_def] >>
     gvs[decode_invoke_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM nm (ctx_fn_names C)` by
    metis_tac[ctx_fn_names_def, lookup_function_mem] >>
  irule fcg_analyze_reachable_complete_proof >> fs[fcg_path_def] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >>
  qexists_tac `caller` >> simp[]
QED
