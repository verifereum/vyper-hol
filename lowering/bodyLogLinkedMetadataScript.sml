(* Resolve Log metadata using the event's owner, not the caller module. *)
Theory bodyLogLinkedMetadata
Ancestors bodyInvSplit bodyCallSupport bodyQualifiedStmtSupport
  bodyInvMetadataProps supportedNames supportedDecls compileUnit compileVyper
  linkedNsidProps vyperEvent list alist pair

Triviality event_info_src_at_key:
  !tops src owner name eim.
    !g. (!n fs. MEM (EventDecl n fs) tops ==> ~MEM #"." n) /\ ~MEM #"." name /\
    g name = eim (nsid_to_string (owner,name)) ==>
    build_event_info_src tenv src tops eim (nsid_to_string (owner,name)) =
      if src = owner then build_event_info tenv tops g name
      else eim (nsid_to_string (owner,name))
Proof
  Induct >> simp[build_event_info_src_def, build_event_info_def] >>
  Cases >> simp[build_event_info_src_def, build_event_info_def] >>
  rpt gen_tac >> strip_tac
  >~ [`event_hash _ _ _ (* sg *)`]
  >- (rename1 `nsid_to_string (src,nm)` >>
      `nsid_to_string (owner,name) = nsid_to_string (src,nm) <=> owner = src /\ name = nm` by
        (reverse eq_tac >- simp[] >> strip_tac >>
         `(owner,name) = (src,nm)` by (irule nsid_to_string_dot_free_injective >> simp[]) >> gvs[]) >>
      `!n fs. MEM (EventDecl n fs) tops ==> ~MEM #"." n` by metis_tac[] >>
      qmatch_goalsub_abbrev_tac `build_event_info_src tenv src tops ei' _` >>
      Cases_on `src = owner`
      >- (gvs[] >> qmatch_goalsub_abbrev_tac `build_event_info tenv tops g' name` >>
          qpat_assum `!src owner name eim g. _ ==> _`
            (qspecl_then [`owner`,`owner`,`name`,`ei'`,`g'`] mp_tac) >>
          simp[Abbr `ei'`, Abbr `g'`] >> asm_rewrite_tac []) >>
      `ei' (nsid_to_string (owner,name)) = eim (nsid_to_string (owner,name))` by
        simp[Abbr `ei'`] >>
      qpat_assum `!src owner name eim g. _ ==> _`
        (qspecl_then [`src`,`owner`,`name`,`ei'`,`g`] mp_tac) >> simp[] >> asm_rewrite_tac []) >>
  qpat_assum `!src owner name eim g. _ ==> _`
    (qspecl_then [`src`,`owner`,`name`,`eim`,`g`] match_mp_tac) >>
  asm_rewrite_tac []
QED


Triviality event_fields_metadata:
  !tops name fields.
    supported_event_fields tops (NONE,name) = SOME fields ==>
    MEM (EventDecl name fields) tops /\
    lookup_event_metadata_in tenv name tops =
      SOME (event_hash tenv name (MAP (SND o FST) fields),
            MAP (SND o FST) fields, MAP SND fields)
Proof
  Induct >> simp[supported_event_fields_def] >>
  Cases >> simp[supported_event_fields_def, lookup_event_metadata_in_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Triviality event_name_mem:
  !ts n fs. MEM (EventDecl n fs) ts ==> MEM n (supported_event_names ts)
Proof
  Induct >> simp[] >> Cases >> simp[supported_event_names_def] >> metis_tac[]
QED

Triviality event_name_unique:
  !ts n. ALL_DISTINCT (supported_event_names ts) ==> event_decl_unique n ts
Proof
  Induct >> simp[event_decl_unique_def, supported_event_names_def] >>
  Cases >> simp[] >> fs[event_decl_unique_def] >> metis_tac[event_name_mem]
QED

Triviality module_event_headers:
  supported_module_headers ts ==>
    (!n fs. MEM (EventDecl n fs) ts ==> ~MEM #"." n) /\
    (!n. event_decl_unique n ts)
Proof
  simp[supported_module_headers_def,supported_declaration_names_def] >>
  strip_tac >> conj_tac >- (fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> fs[]) >>
  simp[event_name_unique]
QED

Triviality event_info_mods_at_key:
  !mods owner name eim.
    ALL_DISTINCT (MAP FST mods) /\ EVERY (supported_module_headers o SND) mods /\
    ~MEM #"." name ==>
    build_event_info_mods tenv mods eim (nsid_to_string (owner,name)) =
      case ALOOKUP mods owner of
        NONE => eim (nsid_to_string (owner,name))
      | SOME tops => case lookup_event_metadata_in tenv name tops of
          NONE => eim (nsid_to_string (owner,name))
        | SOME metadata => SOME metadata
Proof
  Induct >> simp[build_event_info_mods_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[build_event_info_mods_def, ALOOKUP_def] >> strip_tac >>
  drule_then strip_assume_tac module_event_headers >>
  qpat_assum `!owner name eim. _ ==> _`
    (qspecl_then [`owner`,`name`,`build_event_info_src tenv h0 h1 eim`] mp_tac) >>
  simp[] >>
  mp_tac (Q.SPECL [`h1`,`h0`,`owner`,`name`,`eim`,
                   `K (eim (nsid_to_string (owner,name)))`] event_info_src_at_key) >>
  simp[build_event_info_lookup_event_metadata_in] >>
  Cases_on `h0 = owner` >> fs[ALOOKUP_NONE] >> asm_rewrite_tac [] >>
  disch_then (simp o single) >>
  `ALOOKUP mods owner = NONE` by metis_tac[ALOOKUP_NONE] >> simp[]
QED

Theorem body_log_linked_metadata:
  contract_inv mods exps ctx cenv cx /\
  qualified_stmt_decls_ok mods (Log id args) ==>
  ?event_tops (fields:((string # type) # bool) list) hash.
    ALOOKUP mods (FST id) = SOME event_tops /\
    LIST_REL (\e ((nm,ty),indexed). event_arg_compatible ty (expr_type e)) args fields /\
    cenv.ce_event_info (nsid_to_string id) =
      SOME (hash,MAP (SND o FST) fields,MAP SND fields) /\
    lookup_event_metadata (get_tenv cx) cx.sources cx.txn.target id =
      SOME (hash,MAP (SND o FST) fields,MAP SND fields) /\
    LENGTH (FILTER I (MAP SND fields)) <= 3 /\
    EVERY (\f. if SND f then supported_event_leaf_type (SND (FST f))
                else supported_nested_type supported_event_leaf_type
                       (LENGTH event_tops) event_tops (SND (FST f))) fields
Proof
  PairCases_on `id` >> simp[] >> strip_tac >>
  drule_then assume_tac contract_inv_type_env >>
  qpat_x_assum `contract_inv _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [contract_inv_def]) >>
  drule_then (qspec_then `type_env_all_modules mods` strip_assume_tac) event_fields_metadata >>
  `EVERY (supported_module_headers o SND) mods` by
    (simp[EVERY_MEM, FORALL_PROD] >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM]) >>
  `supported_module_headers tops` by metis_tac[] >>
  drule_then strip_assume_tac module_event_headers >>
  `~MEM #"." id1` by metis_tac[] >>
  map_every qexists_tac [`tops`,`fields`,
    `event_hash (get_tenv cx) id1 (MAP (SND o FST) fields)`] >>
  simp[lookup_event_metadata_def, event_info_mods_at_key] >>
  fs[supported_module_headers_def, EVERY_MEM] >>
  qpat_assum `!e. MEM e tops ==> supported_module_declaration_header tops e`
    (qspec_then `EventDecl id1 fields` mp_tac) >>
  simp_tac bool_ss [supported_module_declaration_header_def, supported_declaration_header_def,
    vyperASTTheory.toplevel_case_def, EVERY_MEM] >> metis_tac[]
QED
