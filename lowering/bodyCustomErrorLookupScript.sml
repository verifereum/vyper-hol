(* Connect source custom-error declarations to the qualified compiler table. *)
Theory bodyCustomErrorLookup
Ancestors
  bodyInvSplit bodyCallSupport supportedNames linkedNsidProps compileUnit
  vyperEvent alist list

Theorem lookup_custom_error_args_in_mem:
  !tops name params. lookup_custom_error_args_in name tops = SOME params ==>
    MEM (ErrorDecl name params) tops
Proof
  Induct >> simp[lookup_custom_error_args_in_def] >>
  Cases >> simp[lookup_custom_error_args_in_def] >>
  rw[] >> gvs[]
QED

Theorem lookup_custom_error_args_src_qualified[local]:
  !tops src owner name.
    (!n ps. MEM (ErrorDecl n ps) tops ==> ~MEM #"." n) /\ ~MEM #"." name ==>
    lookup_custom_error_args_src src (nsid_to_string (owner,name)) tops =
    if src = owner then lookup_custom_error_args_in name tops else NONE
Proof
  Induct >> simp[lookup_custom_error_args_src_def, lookup_custom_error_args_in_def] >>
  Cases >> simp[lookup_custom_error_args_src_def, lookup_custom_error_args_in_def] >>
  (rpt gen_tac >> strip_tac)
  >~ [`(if nsid_to_string _ = nsid_to_string _ then SOME _ else _) = _`] >-
    (rename1 `(if nsid_to_string (src,n) = _ then SOME ps else _) = _` >>
     `~MEM #"." n` by (first_x_assum (qspecl_then [`n`,`ps`] mp_tac) >> simp[]) >>
     `nsid_to_string (src,n) = nsid_to_string (owner,name) <=> src = owner /\ n = name` by
       (eq_tac >> simp[] >> strip_tac >>
        `((src,n):num option # string) = (owner,name)` by
          (irule nsid_to_string_dot_free_injective >> simp[]) >> gvs[]) >>
     first_x_assum (qspecl_then [`src`,`owner`,`name`] mp_tac) >>
     (impl_tac >- metis_tac[]) >>
     disch_then SUBST1_TAC >> Cases_on `src = owner` >> simp[]) >>
  first_x_assum (qspecl_then [`src`,`owner`,`name`] mp_tac) >>
  (impl_tac >- metis_tac[]) >> simp[]
QED

Theorem lookup_custom_error_args_mods_qualified:
  !mods src tops name params.
    (!s ts n ps. MEM (s,ts) mods /\ MEM (ErrorDecl n ps) ts ==> ~MEM #"." n) /\
    ALOOKUP mods src = SOME tops /\ lookup_custom_error_args_in name tops = SOME params ==>
    lookup_custom_error_args_mods mods (nsid_to_string (src,name)) = SOME params
Proof
  Induct >- simp[ALOOKUP_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> strip_tac >>
  `~MEM #"." name` by
    (drule lookup_custom_error_args_in_mem >>
     drule ALOOKUP_MEM >> metis_tac[]) >>
  `lookup_custom_error_args_src h0 (nsid_to_string (src,name)) h1 =
   if h0 = src then lookup_custom_error_args_in name h1 else NONE` by
    (irule lookup_custom_error_args_src_qualified >> simp[] >> metis_tac[MEM]) >>
  Cases_on `h0 = src`
  >- gvs[lookup_custom_error_args_mods_def, ALOOKUP_def] >>
  fs[lookup_custom_error_args_mods_def, ALOOKUP_def] >>
  first_x_assum irule >> conj_tac >- metis_tac[] >>
  qexists_tac `tops` >> simp[]
QED

Theorem contract_inv_custom_error_info:
  contract_inv mods exps ctx cenv cx /\ ALOOKUP mods src = SOME tops /\
  lookup_custom_error_args_in name tops = SOME params ==>
  cenv.ce_error_info (nsid_to_string (src,name)) = SOME params
Proof
  rpt strip_tac >>
  `cenv.ce_error_info = (\id. lookup_custom_error_args_mods mods id)` by
    fs[contract_inv_def, cenv_module_pins_mods_def] >>
  simp[] >> irule lookup_custom_error_args_mods_qualified >> simp[] >>
  rpt strip_tac >>
  `ALL_DISTINCT (MAP FST mods)` by fs[contract_inv_def] >>
  drule_all ALOOKUP_ALL_DISTINCT_MEM >> strip_tac >>
  `supported_module_headers ts` by
    (qpat_x_assum `contract_inv _ _ _ _ _` mp_tac >>
     simp[contract_inv_def] >>
     strip_tac >> qpat_x_assum `!src ts. ALOOKUP mods src = SOME ts ==> _`
       (qspecl_then [`s`,`ts`] mp_tac) >> simp[]) >>
  fs[supported_module_headers_def, supported_declaration_names_def, EVERY_MEM] >>
  first_x_assum (qspec_then `ErrorDecl n ps` mp_tac) >> simp[]
QED
