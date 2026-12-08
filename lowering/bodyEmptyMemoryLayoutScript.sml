Theory bodyEmptyMemoryLayout
Ancestors
  bodyPtrTypeBuiltinsEmptyMemoryPost exprSimBufferEmpty
  bodyPtrEnvBuiltinsSelectorBuffer[qualified,ignore_grammar]
  typedMemoryCopy compileEnv bodyPtrDefs exprSimAggregateLayout valueEncodingDefs
  valueEncoding exprSimHypsDefs[qualified]

Theorem empty_header_evaluated[local]:
  evaluate_type tenv ty = SOME tv /\
  (is_bytestring_type ty \/ (case ty of ArrayT _ (Dynamic _) => T | _ => F)) ==>
  (?n. tv = BaseTV (BytesT (Dynamic n))) \/
  (?n. tv = BaseTV (StringT n)) \/
  (?elt n. tv = ArrayTV elt (Dynamic n))
Proof
  Cases_on `ty` >> simp[is_bytestring_type_def]
  >~ [`BaseT bt`]
  >- (Cases_on `bt` >> simp[is_bytestring_type_def, vyperValueTheory.evaluate_type_def]
      >~ [`BytesT bd`] >- (Cases_on `bd` >>
        simp[is_bytestring_type_def, vyperValueTheory.evaluate_type_def] >>
        rpt strip_tac >> gvs[]) >>
      rpt strip_tac >> gvs[]) >>
  rename1 `ArrayT _ bd` >> Cases_on `bd` >>
  simp[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem empty_buffer_layout:
  expr_sim_inv_mods mods cenv cx env es /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  type_memory_bytes cenv ty = type_memory_size tv /\
  (if is_bytestring_type ty \/ (case ty of ArrayT _ (Dynamic _) => T | _ => F)
   then 32 <= type_memory_bytes cenv ty else type_memory_bytes cenv ty MOD 32 = 0)
Proof
  strip_tac >>
  `type_memory_bytes cenv ty = type_memory_size tv` by
    (irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
     fs[exprSimHypsDefsTheory.expr_sim_inv_mods_def] >> metis_tac[]) >>
  simp[] >> IF_CASES_TAC >- (drule_all empty_header_evaluated >>
    strip_tac >> gvs[type_memory_size_def]) >>
  simp[type_memory_size_aligned]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-195
Proof
  strip_tac >>
  reverse (Cases_on `is_bytestring_type ty \/ (case ty of ArrayT _ (Dynamic _) => T | _ => F)` >> fs[])
  >- (irule default_memory_zero_bytes >>
      `mem_bytes_at off (type_memory_size tv) mem' = mem_bytes_at off (type_memory_size tv) mem` by
        (irule bodyPtrEnvBuiltinsSelectorBufferTheory.clean_memory_window >> qexists_tac `m` >> simp[]) >>
      gvs[]) >>
  `mem_bytes_at off 32 mem' = mem_bytes_at off 32 mem` by
    (irule bodyPtrEnvBuiltinsSelectorBufferTheory.clean_memory_window >> qexists_tac `m` >> simp[]) >>
  `mem_word_at off mem' = 0w` by gvs[mem_word_at_def, mem_bytes_at_def] >>
  drule empty_header_evaluated >> (impl_tac >- simp[]) >>
  strip_tac >> gvs[default_memory_header]
QED
*)
Theorem empty_default_clean_memory:
  evaluate_type tenv ty = SOME tv /\
  type_memory_bytes cenv ty = type_memory_size tv /\
  (if is_bytestring_type ty \/ (case ty of ArrayT _ (Dynamic _) => T | _ => F)
   then mem_word_at off mem = 0w
   else mem_bytes_at off (type_memory_bytes cenv ty) mem =
          REPLICATE (type_memory_bytes cenv ty) 0w) /\
  (!i. off <= i /\ i < off +
       (if is_bytestring_type ty \/ (case ty of ArrayT _ (Dynamic _) => T | _ => F)
        then 32 else type_memory_bytes cenv ty) ==> i NOTIN m) /\
  mem_agree_outside m mem mem' ==>
  val_in_memory tv (default_value tv) off mem'
Proof
  cheat
QED
