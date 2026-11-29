(* Static information at a qualified immutable iterator root. *)
Theory forImmutableIteratorRoot
Ancestors
  moduleVariableKeyProps supportedNameRoot bodyCallSupport
  vyperTypeContractContext targetPlaceSim exprSimHypsDefs
  supportedExprTraverse loweringPosts list vyperAST
  vyperTypeContract[qualified,ignore_grammar]

Theorem immutable_iterator_decl_supported:
  contract_inv mods exps ctx c cx /\ ALOOKUP mods src = SOME ts /\
  is_immutable_decl name ts ==>
  IS_SOME (supported_immutable_type ts (NONE,name))
Proof
  strip_tac >>
  drule_then strip_assume_tac
    vyperTypeContractContextTheory.is_immutable_decl_MEM_Immutable_exists >>
  drule_then (drule_then assume_tac)
    moduleVariableKeyPropsTheory.contract_inv_unqualified_variable_keys >>
  drule_all_then assume_tac supportedNameRootTheory.supported_variable_decl_distinct_mem >>
  `supported_module_headers ts` by
    (qpat_assum `contract_inv _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [bodyInvSplitTheory.contract_inv_def]) >>
     qpat_assum `!src tops. _ ==> supported_module_headers _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  `supported_module_declaration_header ts (VariableDecl vis Immutable name ty init)` by
    (qpat_assum `supported_module_headers ts`
       (strip_assume_tac o REWRITE_RULE [supported_module_headers_def, EVERY_MEM]) >>
     first_assum irule >> first_assum ACCEPT_TAC) >>
  `supported_value_type ts ty` by
    (Cases_on `init` >> fs[supported_module_declaration_header_def,
                            supportedDeclsTheory.supported_declaration_header_def]) >>
  simp[supportedDeclsTheory.supported_immutable_type_def]
QED

Theorem iterator_root_not_constant:
  !e tgt. loop_iterator_place e = SOME tgt /\
    target_root tgt = TopLevelNameTarget nid /\
    ~supported_expr_exists (const_name_root_mods mods) e ==>
    ~cx_const_name_mods mods nid
Proof
  measureInduct_on `expr_size e` >> Cases_on `e` >>
  simp[vyperTypeContractTheory.loop_iterator_place_def, AllCaseEqs(),
       target_root_def, supported_expr_exists_def, const_name_root_mods_def] >>
  rpt strip_tac >> gvs[target_root_def] >>
  first_x_assum (qspec_then `e` mp_tac) >>
  simp[vyperASTTheory.expr_size_def]
QED

Theorem iterator_place_post_type:
  loop_iterator_place e = SOME tgt ==>
  post_value_type c e = expr_type e
Proof
  strip_tac >> irule post_value_type_not_int_call >> rpt strip_tac >>
  gvs[vyperTypeContractTheory.loop_iterator_place_def]
QED
