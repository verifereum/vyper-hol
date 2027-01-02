(* Lift linked statement replay to lists of value-returning expressions. *)
Theory linkedExprListReplay
Ancestors linkedConstReplay constSubstModsCorrect constSubstMods constSubstCorrect
  vyperInterpreter vyperTypeSystem vyperTypeContract vyperTypeArgFits vyperExprNoControl
  vyperContext vyperState vyperAST vyperSubscriptOverlap list pair rich_list alist

Theorem linked_subst_exprs_drop:
  !n es. DROP n (subst_consts_exprs_mods E es) =
         subst_consts_exprs_mods E (DROP n es)
Proof
  Induct >> simp[] >> Cases >> simp[subst_consts_expr_mods_def]
QED

Triviality return_stmts_read:
  eval_stmts cx [Return (SOME e)] =
    bind (bind (eval_expr cx e) (read_result cx)) (\v. raise (ReturnException v))
Proof
  simp_tac bool_ss [Ntimes evaluate_def 2, ignore_bind_def, vyperStateTheory.bind_assoc] >>
  simp[FUN_EQ_THM, bind_def, raise_def, pairTheory.UNCURRY, AllCaseEqs()] >>
  gen_tac >> Cases_on `eval_expr cx e x` >> Cases_on `q` >> simp[] >>
  Cases_on `read_result cx x' r` >> Cases_on `q` >> simp[]
QED

Triviality eval_exprs_singleton_read:
  eval_exprs cx [e] =
    bind (bind (eval_expr cx e) (read_result cx)) (\v. return [v])
Proof
  simp[exprSimWordArgsTheory.eval_exprs_cons_action, Once evaluate_def, vyperStateTheory.bind_return]
QED

Triviality expr_read_no_return:
  bind (eval_expr cx e) (read_result cx) st <> (INR (ReturnException v),fin)
Proof
  strip_tac >> drule bind_no_control >>
  impl_tac >- (conj_tac >- metis_tac[cj 1 eval_expr_no_control] >>
               metis_tac[read_result_no_control]) >>
  simp[no_control_exc_def]
QED

Triviality return_stmts_injective:
  eval_stmts cx [Return (SOME e)] st = eval_stmts cx [Return (SOME f)] st ==>
  eval_exprs cx [e] st = eval_exprs cx [f] st
Proof
  simp[return_stmts_read, eval_exprs_singleton_read] >>
  Cases_on `bind (eval_expr cx e) (read_result cx) st` >>
  Cases_on `bind (eval_expr cx f) (read_result cx) st` >>
  Cases_on `q` >> Cases_on `q'` >>
  simp[bind_def, return_def, raise_def, pairTheory.UNCURRY] >>
  strip_tac >> gvs[] >> metis_tac[expr_read_no_return]
QED

Theorem eval_exprs_cons_singleton:
  eval_exprs cx (e::es) =
    bind (eval_exprs cx [e]) (\vs. bind (eval_exprs cx es) (\ws. return (HD vs::ws)))
Proof
  simp[exprSimWordArgsTheory.eval_exprs_cons_action, Once evaluate_def, vyperStateTheory.bind_assoc,
       vyperStateTheory.bind_return]
QED

Theorem const_subst_eval_exprs_mods:
  check_contract mode cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALL_DISTINCT (MAP FST mods) /\ env.type_defs = get_tenv cx /\
  (!addr src id tv root. MEM (addr,src,id,tv,root) roots ==>
    checked_frame_context cx mods art src id env) /\
  (!src id r. ALOOKUP (consts_env_mods mods) (src,id) = SOME r ==>
    declared_constant mods src id /\ constant_expr mods r /\
    vyperSubscriptOverlap$accesses_expr r = [] /\
    FLOOKUP env.bare_globals (src,id) = SOME (expr_type r) /\
    FLOOKUP env.toplevel_vtypes (src,id) = SOME (Type (expr_type r)) /\
    (?pv v. const_result_at roots cx (expr_type r)
        (PlaceR (ImmutablePlace src id [])) v /\
      const_result_at roots cx (expr_type r) pv v /\
      !s. const_cells_agree roots s ==>
        lookup_global cx src id s = (INL (PlaceR (ImmutablePlace src id [])),s) /\
        eval_expr cx r s = (INL pv,s))) ==>
  !es st. well_typed_exprs env es /\ EVERY (\e. expr_type e <> NoneT /\ ~is_inf_bytestring_type (expr_type e)) es /\
          const_cells_agree roots st ==>
    eval_exprs cx (subst_consts_exprs_mods (consts_env_mods mods) es) st = eval_exprs cx es st
Proof
  strip_tac >>
  `!salt xs. blueprint_literal_offset cx salt (subst_consts_exprs_mods (consts_env_mods mods) xs) =
             blueprint_literal_offset cx salt xs` by
    (drule_all const_subst_blueprint_literal_offset_mods >> simp[]) >>
  `!e st. well_typed_expr env e /\ expr_type e <> NoneT /\ ~is_inf_bytestring_type (expr_type e) /\ const_cells_agree roots st ==>
     eval_exprs cx [subst_consts_expr_mods (consts_env_mods mods) e] st = eval_exprs cx [e] st` by
    (rpt strip_tac >> irule return_stmts_injective >>
     `IS_SOME (type_stmts env (expr_type e) [Return (SOME e)])` by
       (simp[type_stmt_def] >> Cases_on `expr_type e` >> gvs[return_type_widens_to_def, type_widens_to_def] >>
        rename1 `BaseT bt` >> Cases_on `bt` >> gvs[return_type_widens_to_def, type_widens_to_def]) >>
     `eval_stmts cx (subst_consts_stmts_mods (consts_env_mods mods) [Return (SOME e)]) st =
      eval_stmts cx [Return (SOME e)] st` by
       (irule const_subst_eval_stmts_mods >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`art`,`env`,`mods`,`expr_type e`,`roots`] >>
        rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     fs[subst_consts_stmt_mods_def, subst_consts_expr_mods_def]) >>
  `const_subst_context roots cx env [] mods art` by
    (simp[const_subst_context_def, ALOOKUP_def] >> first_assum ACCEPT_TAC) >>
  Induct >- simp[subst_consts_expr_mods_def] >>
  simp[subst_consts_expr_mods_def, well_typed_expr_def] >> rpt strip_tac >>
  simp_tac bool_ss [Once eval_exprs_cons_singleton, SimpLHS] >>
  simp_tac bool_ss [Once eval_exprs_cons_singleton, SimpRHS] >>
  `eval_exprs cx [subst_consts_expr_mods (consts_env_mods mods) h] st = eval_exprs cx [h] st` by
    (first_x_assum irule >> simp[]) >>
  Cases_on `eval_exprs cx [h] st` >> Cases_on `q` >>
  simp[bind_def, pairTheory.UNCURRY] >>
  `const_cells_agree roots r` by
    ((irule const_subst_context_exprs_frame >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[well_typed_expr_def] >> (metisTools.METIS_TAC []))) >>
  simp[]
QED
