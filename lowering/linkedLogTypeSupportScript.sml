Theory linkedLogTypeSupport
Ancestors
  bodyInvSplit bodyInvMetadataProps bodyCallSupport supportedDecls supportedTypes
  vyperTypeConstantFold structFieldsProps vyperTypeSystem vyperValue
  finite_map list option pair

Theorem linked_log_struct_headers:
  contract_inv mods exps ctx ce cx /\ FLOOKUP (get_tenv cx) k = SOME (StructArgs args) ==>
  ?tops. args <> [] /\ EVERY (supported_place_type tops o SND) args
Proof
  strip_tac >> PairCases_on `k` >>
  drule_then assume_tac contract_inv_type_env >>
  qpat_x_assum `contract_inv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [contract_inv_def]) >>
  gvs[FLOOKUP_type_env_all_modules, AllCaseEqs()] >>
  drule_then strip_assume_tac type_env_for_module_struct_mem >> gvs[] >>
  qpat_x_assum `!src tops. _ ==> supported_module_headers tops /\ _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `supported_module_headers _`
    (strip_assume_tac o REWRITE_RULE [supported_module_headers_def, EVERY_MEM]) >>
  rename1 `MEM (StructDecl nm args) ts` >>
  qpat_x_assum `!e. MEM e ts ==> supported_module_declaration_header ts e`
    (qspec_then `StructDecl nm args` mp_tac) >>
  simp[supported_module_declaration_header_def, supported_declaration_header_def, NULL_EQ] >>
  strip_tac >> qexists `ts` >> simp[]
QED

Theorem supported_nested_event_mono[local]:
  !leaf fuel tops ty. (!t. leaf t ==> supported_event_leaf_type t) /\
    supported_nested_type leaf fuel tops ty ==>
    supported_nested_type supported_event_leaf_type fuel tops ty
Proof
  recInduct supported_nested_type_ind >> rpt strip_tac >>
  qpat_x_assum `supported_nested_type leaf _ _ ty`
    (mp_tac o ONCE_REWRITE_RULE [supported_nested_type_def]) >>
  pure_once_rewrite_tac[supported_nested_type_def] >>
  Cases_on `ty` >> simp[] >> rpt strip_tac >> simp[]
  >~ [`supported_event_leaf_type (ArrayT _ _)`]
  >- (rename1 `ArrayT elem bd` >> Cases_on `bd` >> gvs[] >>
      disj2_tac >> first_x_assum irule >> simp[Once supported_nested_type_def])
  >~ [`supported_event_leaf_type (StructT _)`]
  >- (rename1 `StructT k` >> Cases_on `supported_struct_fields tops k` >>
      gvs[EVERY_MEM] >> metis_tac[]) >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem supported_nested_linked_assignable:
  !tenv ty.
    (?fuel tops. supported_nested_type supported_event_leaf_type fuel tops ty) /\
    (!k args. FLOOKUP tenv k = SOME (StructArgs args) ==>
       ?tops. args <> [] /\ EVERY (supported_place_type tops o SND) args) /\
    well_formed_type tenv ty ==> assignable_type tenv ty
Proof
  recInduct assignable_type_ind >> rpt conj_tac >> rpt gen_tac
  >- (simp[assignable_type_def, Once supported_nested_type_def] >>
      strip_tac >> CCONTR_TAC >> gvs[supported_event_leaf_type_def,
        supported_scalar_type_def, supported_word_type_def, supported_string_type_def])
  >- (strip_tac >> simp[assignable_type_def, Once supported_nested_type_def,
        supported_event_leaf_type_def, supported_scalar_type_def,
        supported_word_type_def, supported_string_type_def, NULL_EQ] >>
      rpt strip_tac >> fs[well_formed_type_def, evaluate_type_def,
        evaluate_types_OPT_MMAP, AllCaseEqs()] >>
      Cases_on `OPT_MMAP (evaluate_type tenv) tys` >> gvs[] >>
      `IS_SOME (OPT_MMAP (evaluate_type tenv) tys)` by simp[] >>
      fs[IS_SOME_OPT_MMAP, EVERY_MAP, EVERY_MEM, IS_SOME_EXISTS] >> metis_tac[])
  >- (strip_tac >> Cases_on `bd` >>
      simp[assignable_type_def, Once supported_nested_type_def,
        supported_event_leaf_type_def, supported_scalar_type_def,
        supported_word_type_def, supported_string_type_def] >>
      rpt strip_tac >> first_x_assum irule >>
      fs[well_formed_type_def, evaluate_type_def] >>
      Cases_on `evaluate_type tenv elem` >> gvs[] >> metis_tac[])
  >- (strip_tac >> rpt strip_tac >>
      qpat_assum `well_formed_type _ (StructT _)`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [well_formed_type_def,
          evaluate_type_def, evaluate_types_OPT_MMAP, AllCaseEqs()]) >>
      Cases_on `FLOOKUP tenv nsid` >> gvs[] >> Cases_on `x` >> gvs[] >>
      rename1 `FLOOKUP tenv nsid = SOME (StructArgs args)` >>
      Cases_on `OPT_MMAP (evaluate_type (tenv \\ nsid)) (MAP SND args)` >> gvs[] >>
      `IS_SOME (OPT_MMAP (evaluate_type (tenv \\ nsid)) (MAP SND args))` by simp[] >>
      qpat_assum `!k args. FLOOKUP tenv k = _ ==> _`
        (drule_then strip_assume_tac) >>
      simp[assignable_type_def, EVERY_MEM] >> rpt strip_tac >>
      rename1 `MEM fld args` >>
      qpat_x_assum `!x. MEM x args ==> _`
        (qspec_then `fld` mp_tac) >>
      simp[well_formed_type_def, DOMSUB_FLOOKUP_THM] >>
      fs[IS_SOME_OPT_MMAP, EVERY_MAP, EVERY_MEM, supported_place_type_def] >>
      metis_tac[supported_nested_event_mono, supported_event_leaf_type_def])
  >- simp[assignable_type_def] >>
  simp[assignable_type_def, Once supported_nested_type_def,
    supported_event_leaf_type_def, supported_scalar_type_def,
    supported_word_type_def, supported_string_type_def]
QED
