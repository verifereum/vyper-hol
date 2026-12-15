(* A function body that lookup_function returns has its ABI-decode targets
   among the program's: the premise that body_stmt(s)_ok and
   body_stmts_sim take, discharged for the frames that run a looked-up
   function's body. *)
Theory bodyAbiDecodeTarget
Ancestors
  supportedProgram supportedStmtTraverse supportedExprTraverse
  vyperGetter vyperInterpreter vyperAST vyperTypeContract alist
  constSubstStmtsPreserve vyperTypeContractStaticMaps list

Theorem build_getter_abi_decode_target[local]:
  !e kt vt n args ret exp target.
    build_getter e kt vt n = (args,ret,exp) /\
    supported_expr_exists (expr_abi_decode_target_root target) exp ==>
    supported_expr_exists (expr_abi_decode_target_root target) e
Proof
  recInduct build_getter_ind >> rpt conj_tac >> rpt gen_tac >>
  TRY (disch_tac) >> rpt gen_tac >>
  simp[Once build_getter_def] >> rw[] >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  TRY (first_x_assum (drule_then drule) >> simp[]) >>
  gvs[supported_expr_exists_def, expr_abi_decode_target_root_def]
QED

Theorem getter_no_abi_decode[local]:
  !nr src id typ kt vt gm gn args dflts ret body target.
    getter nr (TopLevelName typ (src,id)) kt vt = (gm,gn,args,dflts,ret,body) ==>
    ~supported_stmts_expr_exists (expr_abi_decode_target_root target) body
Proof
  rpt gen_tac >> simp[getter_def] >> pairarg_tac >> simp[] >>
  strip_tac >> gvs[supported_stmt_expr_exists_def, supported_expr_exists_def] >>
  metis_tac[build_getter_abi_decode_target, supported_expr_exists_def,
            expr_abi_decode_target_root_def]
QED

Theorem checked_variable_getter_no_abi_decode[local]:
  !mods art src nr mut id typ slot gm gn args dflts ret body target.
    check_toplevel_decl mods art src (VariableDecl (Public nr) mut id typ slot) /\
    variable_getter nr src id typ mut = (gm,gn,args,dflts,ret,body) ==>
    ~supported_stmts_expr_exists (expr_abi_decode_target_root target) body
Proof
  rpt gen_tac >>
  `!xs e. supported_expr_exists (expr_abi_decode_target_root target)
                (apply_getter_subscripts e xs) ==>
           supported_expr_exists (expr_abi_decode_target_root target) e` by
    (Induct >> simp[apply_getter_subscripts_def] >> PairCases >>
     rpt gen_tac >> simp[apply_getter_subscripts_def] >> strip_tac >>
     first_x_assum drule >>
     simp[supported_expr_exists_def, expr_abi_decode_target_root_def]) >>
  strip_tac >>
  qpat_x_assum `variable_getter _ _ _ _ _ = _` mp_tac >>
  simp[variable_getter_def] >> IF_CASES_TAC >-
    (strip_tac >> gvs[supported_stmt_expr_exists_def, supported_expr_exists_def,
                      expr_abi_decode_target_root_def]) >>
  pairarg_tac >> simp[] >>
  Cases_on `mut` >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  TRY (drule_then MATCH_ACCEPT_TAC getter_no_abi_decode >> NO_TAC) >>
  `constant_expr mods g` by
    (qpat_x_assum `check_toplevel_decl _ _ _ _` mp_tac >>
     simp[check_toplevel_decl_def]) >>
  simp[supported_stmt_expr_exists_def, supported_expr_exists_def] >>
  metis_tac[constant_expr_no_abi_decode]
QED

Theorem lookup_function_abi_decode_target_occurs_checked[local]:
  !tops src name vis mut nr args dflts ret body target.
    EVERY (check_toplevel_decl mods art src) tops /\
    lookup_function src name vis tops = SOME (mut,nr,args,dflts,ret,body) /\
    supported_stmts_expr_exists (expr_abi_decode_target_root target) body ==>
    occurs_abi_decode_target target tops
Proof
  Induct_on `tops` >>
  simp[lookup_function_def, occurs_abi_decode_target_def] >-
    (Cases_on `vis` >> rw[lookup_function_def, supported_stmt_expr_exists_def]) >>
  Cases >> rpt gen_tac >>
  simp[lookup_function_def, declaration_abi_decode_target_def] >>
  TRY (Cases_on `v`) >> Cases_on `vis` >>
  rw[lookup_function_def, declaration_abi_decode_target_def] >>
  gvs[getter_def, supported_stmt_expr_exists_def, supported_expr_exists_def,
      expr_abi_decode_target_root_def, occurs_abi_decode_target_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  TRY (disj2_tac >> first_x_assum irule >> metis_tac[] >> NO_TAC) >>
  TRY (first_x_assum irule >> metis_tac[] >> NO_TAC) >>
  imp_res_tac build_getter_abi_decode_target >>
  gvs[supported_stmt_expr_exists_def, supported_expr_exists_def,
      expr_abi_decode_target_root_def] >>
  metis_tac[checked_variable_getter_no_abi_decode]
QED
Theorem lookup_function_abi_decode_target_occurs:
  !src name vis tops mut nr args dflts ret body target.
    lookup_function src name vis tops = SOME (mut,nr,args,dflts,ret,body) /\
    check_contract mode layouts addr mods = SOME art /\
    ALOOKUP mods src = SOME tops /\
    supported_stmts_expr_exists (expr_abi_decode_target_root target) body ==>
    occurs_abi_decode_target target tops
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (check_toplevel_decl mods art src) tops` by
    (simp[EVERY_MEM] >> metis_tac[check_contract_toplevel_decl_MEM_checked]) >>
  metis_tac[lookup_function_abi_decode_target_occurs_checked]
QED
