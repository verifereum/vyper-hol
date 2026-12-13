Theory defaultGetterArguments
Ancestors
  compileVyper compileEnv supportedProgram supportedDecls supportedTypes
  vyperAST vyperGetter list pair

val _ = Parse.hide "body";

Theorem supported_getter_key_decoder[local]:
  !ty. supported_hashmap_key_type ty ==>
    is_word_type ty \/ is_bytestring_type ty
Proof
  Cases >> simp[supported_hashmap_key_type_def, supported_scalar_type_def,
                supported_word_type_def, supported_string_type_def,
                is_word_type_def, is_bytestring_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >>
  simp[supported_word_type_def, supported_string_type_def,
       is_word_type_def, is_bytestring_type_def] >>
  rename1 `BytesT bd` >> Cases_on `bd` >>
  simp[supported_word_type_def, supported_string_type_def,
       is_word_type_def, is_bytestring_type_def]
QED

Theorem supported_build_getter_argument_types[local]:
  !e kt vt n.
    !args ret exp tops.
    supported_hashmap_key_type kt /\
    ((?ty. vt = Type ty) \/ supported_hashmap_value tops vt) /\
    build_getter e kt vt n = (args,ret,exp) ==>
    EVERY (\arg. is_word_type (SND arg) \/
                 is_bytestring_type (SND arg)) args
Proof
  recInduct build_getter_ind >> rpt strip_tac >>
  qpat_x_assum `build_getter _ _ _ _ = _`
    (mp_tac o ONCE_REWRITE_RULE [build_getter_def]) >>
  simp[supported_hashmap_value_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  all_tac >>~- ([`~is_ArrayT vt`], metis_tac[supported_getter_key_decoder]) >>
  all_tac >>~- ([`is_ArrayT vt`],
    pairarg_tac >> gvs[] >>
    `supported_hashmap_key_type (BaseT (UintT 256))` by
      simp[supported_hashmap_key_type_def, supported_scalar_type_def, supported_word_type_def,
           supported_int_width_def] >>
    metis_tac[supported_getter_key_decoder]) >>
  pairarg_tac >> gvs[supported_hashmap_value_def] >>
  metis_tac[supported_getter_key_decoder]
QED

Theorem supported_public_getter_argument_types[local]:
  supported_declaration_header tops decl /\
  public_getter decl = SOME (mut,nr,rr,name,args,ds,ret,body) ==>
  EVERY (\arg. is_word_type (SND arg) \/
               is_bytestring_type (SND arg)) args
Proof
  Cases_on `decl` >> simp[public_getter_def] >>
  Cases_on `v` >> simp[public_getter_def] >>
  rpt strip_tac
  >- (rename1 `VariableDecl (Public nr0) vm id typ slot` >>
      Cases_on `is_ArrayT typ` >> gvs[variable_getter_def, getter_def] >>
      `?as0 rt e.
         build_getter (TopLevelName typ (NONE,id)) (BaseT (UintT 256))
           (Type (ArrayT_type typ)) 0 = (as0,rt,e)` by metis_tac[pair_CASES] >>
      `supported_hashmap_key_type (BaseT (UintT 256))` by
        simp[supported_hashmap_key_type_def, supported_scalar_type_def,
             supported_word_type_def, supported_int_width_def] >>
      `EVERY (\arg. is_word_type (SND arg) \/
                    is_bytestring_type (SND arg)) as0` by
        metis_tac[supported_build_getter_argument_types] >>
      Cases_on `vm` >> gvs[] >>
      rename1 `supported_declaration_header _
                 (VariableDecl _ (Constant cin obase) _ _ _)` >>
      Cases_on `obase` >> gvs[]) >>
  rename1 `HashMapDecl (Public nr0) tr id kt vt slot` >>
  Cases_on `slot` >> gvs[supported_declaration_header_def, getter_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  metis_tac[supported_build_getter_argument_types]
QED

Theorem default_getter_argument_types:
  supported_program tops /\
  MEM (mut,nr,rr,name,args,ds,ret,body) (public_getters tops) ==>
  EVERY (\arg. is_word_type (SND arg) \/
               is_bytestring_type (SND arg)) args
Proof
  simp[MEM_public_getters] >> rpt strip_tac >>
  drule_all supported_program_declaration >> strip_tac >>
  metis_tac[supported_public_getter_argument_types]
QED
