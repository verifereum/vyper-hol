Theory linkedMainConstructorCalls
Ancestors
  vyperImportRefs vyperImportRefsProps vyperTypeContractStaticMaps
  vyperTypeCallGraphSoundness vyperTypeContract vyperTypeCallGraph
  vyperAST list pair alist relation

(* Imported functions may call main-module internals, but not its constructor. *)
Triviality imported_expr_main_constructor_calls:
  (!e. imported_expr_refs_ok e ==> ~MEM (NONE,"__init__") (int_calls_expr e)) /\
  (!t. imported_base_target_refs_ok t ==>
       ~MEM (NONE,"__init__") (int_calls_target t)) /\
  (!es. imported_exprs_refs_ok es ==>
        ~MEM (NONE,"__init__") (int_calls_exprs es)) /\
  (!opt. imported_optional_expr_refs_ok opt ==>
         ~MEM (NONE,"__init__") (int_calls_opt opt)) /\
  (!kes. imported_field_refs_ok kes ==>
         ~MEM (NONE,"__init__") (int_calls_named_exprs kes))
Proof
  ho_match_mp_tac (int_calls_expr_when_ind |> Q.SPECL [`\_ x. P0 x`, `\_ x. P1 x`, `\_ x. P2 x`, `\_ x. P3 x`, `\_ x. P4 x`] |> SIMP_RULE bool_ss [] |> GEN_ALL) >>
  simp[imported_expr_refs_ok_def, imported_call_refs_ok_def, int_calls_expr_def] >>
  rpt strip_tac >> gvs[]
QED

Triviality imported_atarget_main_constructor_calls:
  (!t. imported_target_refs_ok t ==> ~MEM (NONE,"__init__") (int_calls_atarget t)) /\
  (!ts. imported_targets_refs_ok ts ==> ~MEM (NONE,"__init__") (int_calls_atargets ts))
Proof
  ho_match_mp_tac (int_calls_atarget_when_ind |> Q.SPECL [`\_ x. P0 x`, `\_ x. P1 x`] |> SIMP_RULE bool_ss [] |> GEN_ALL) >>
  simp[int_calls_atarget_def, imported_target_refs_ok_def,
       imported_expr_main_constructor_calls]
QED

Theorem int_calls_exprs_append:
  !xs ys. int_calls_exprs (xs ++ ys) = int_calls_exprs xs ++ int_calls_exprs ys
Proof
  Induct >> simp[int_calls_expr_def]
QED

Triviality imported_custom_error_main_constructor_calls:
  !error. imported_error_refs_ok error ==>
    ~MEM (NONE,"__init__") (int_calls_exprs (custom_error_exprs error))
Proof
  `!kes. imported_field_refs_ok kes ==> imported_exprs_refs_ok (MAP SND kes)` by
    (Induct >> simp[imported_expr_refs_ok_def] >> Cases >> simp[imported_expr_refs_ok_def]) >>
  Cases >> simp[imported_error_refs_ok_def, custom_error_exprs_def,
                int_calls_exprs_append, imported_expr_main_constructor_calls]
QED

Theorem imported_stmt_main_constructor_calls:
  (!s. imported_stmt_refs_ok s ==> ~MEM (NONE,"__init__") (int_calls_stmt s)) /\
  (!ss. imported_stmts_refs_ok ss ==> ~MEM (NONE,"__init__") (int_calls_stmts ss))
Proof
  `!it. imported_iterator_refs_ok it ==> ~MEM (NONE,"__init__") (int_calls_iterator it)` by
    (Cases >> simp[imported_iterator_refs_ok_def, int_calls_iterator_def,
                   imported_expr_main_constructor_calls]) >>
  `!r. imported_assert_refs_ok r ==> ~MEM (NONE,"__init__") (int_calls_assert_reason r)` by
    (Cases >> simp[imported_assert_refs_ok_def, int_calls_assert_reason_def,
                   imported_expr_main_constructor_calls, imported_custom_error_main_constructor_calls]) >>
  `!r. imported_raise_refs_ok r ==> ~MEM (NONE,"__init__") (int_calls_raise_reason r)` by
    (Cases >> simp[imported_raise_refs_ok_def, int_calls_raise_reason_def,
                   imported_expr_main_constructor_calls, imported_custom_error_main_constructor_calls]) >>
  ho_match_mp_tac (int_calls_stmt_when_ind |> Q.SPECL [`\_ x. P0 x`, `\_ x. P1 x`] |> SIMP_RULE bool_ss [] |> GEN_ALL) >>
  simp[int_calls_stmt_def, imported_stmt_refs_ok_def,
       imported_expr_main_constructor_calls, imported_atarget_main_constructor_calls]
QED

Triviality imported_function_main_constructor_calls:
  imported_toplevel_refs_ok (FunctionDecl vis mut nr raw name args dflts ret ss) ==>
  ~MEM (NONE,"__init__") (function_int_calls dflts ss)
Proof
  simp[imported_toplevel_refs_ok_def, function_int_calls_def,
       imported_expr_main_constructor_calls, imported_stmt_main_constructor_calls]
QED

Theorem checked_function_no_main_constructor_call:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl Deploy mut nr raw name args dflts ret ss) tops ==>
  ~MEM (NONE,"__init__") (function_int_calls dflts ss)
Proof
  strip_tac >>
  `MEM (src,tops) mods` by drule_then ACCEPT_TAC ALOOKUP_MEM >>
  Cases_on `src`
  >- (`name = "__init__"` by
        (drule_all_then mp_tac check_contract_toplevel_decl_MEM_checked >>
         simp[check_toplevel_decl_def, function_header_ok_def]) >>
      strip_tac >>
      `TC (call_edge_rel (contract_call_edges mods)) (NONE,name) (NONE,name)` by
        (irule TC_SUBSET >> gvs[call_edge_rel_def] >>
         drule_all_then ACCEPT_TAC contract_call_edges_function) >>
      drule_then (mp_tac o Q.SPEC `(NONE,name)` o REWRITE_RULE [irreflexive_def])
        checked_contract_call_graph_irreflexive >> simp[]) >>
  fs[] >> drule_all check_contract_imported_toplevel_refs_ok >>
  simp[EVERY_MEM] >> disch_then drule >>
  disch_then (ACCEPT_TAC o MATCH_MP imported_function_main_constructor_calls)
QED
