(* Provenance of the fallback selected by linked classification. *)
Theory fallbackClassification
Ancestors
  compileUnit compileVyper vyperCalldata vyperAST alist list pair

Theorem fallback_fold_slot:
  !tops.
    (FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) = NONE ==>
       ~(list$EXISTS is_default_decl tops)) /\
    (!m nr rr nm aa ds r b.
       FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) =
          SOME (m,nr,rr,nm,aa,ds,r,b) ==> nm = "__default__")
Proof
  Induct >- simp[] >> gen_tac >>
  qabbrev_tac `fold = FOLDR classify_function ([],[],NONE,NONE) tops` >>
  PairCases_on `fold` >> gvs[GSYM markerTheory.Abbrev_def] >>
  Cases_on `h` >>
  TRY (rename1 `FunctionDecl vis` >> Cases_on `vis`) >>
  pure_rewrite_tac[classify_function_def, is_default_decl_def,
    pairTheory.FST, pairTheory.SND, vyperASTTheory.function_visibility_case_def] >>
  TRY (rename1 `if nm = "__default__" then _ else _` >>
       Cases_on `nm = "__default__"` >> asm_rewrite_tac[]) >>
  simp_tac std_ss [] >> metis_tac[]
QED

Theorem exported_fallback_slot:
  !exps src f.
    exported_fallback mods exps = SOME (src,f) ==>
    ?n tops. src = SOME n /\ MEM ("__default__",n) exps /\
      ALOOKUP mods src = SOME tops /\
      FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) = SOME f
Proof
  Induct >- simp[exported_fallback_def] >>
  gen_tac >> PairCases_on `h` >> rename1 `(name,n)::exps` >>
  Cases_on `name = "__default__"` >> gvs[exported_fallback_def]
  >- (Cases_on `ALOOKUP mods (SOME n)` >> gvs[]
      >- metis_tac[] >>
      rename1 `ALOOKUP mods (SOME n) = SOME tops` >>
      qabbrev_tac `fold = FOLDR classify_function ([],[],NONE,NONE) tops` >>
      PairCases_on `fold` >> Cases_on `fold2` >>
      gvs[GSYM markerTheory.Abbrev_def] >> metis_tac[]) >>
  metis_tac[]
QED
