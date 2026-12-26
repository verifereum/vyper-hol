Theory typingEnvWellFormed
Ancestors
  vyperTypeContract vyperTypeSystem vyperAST finite_map
  bodySelectedCheckedBodySupportEnvMods[qualified] bodyExprPreFacts[qualified]
  bodyFullAnnAssign[qualified] bodyFullForFacts[qualified]

Theorem checked_entry_var_types_well_formed:
  !layouts addr mods art src vis mut nr args dflts ret ss id t.
    check_function_body layouts addr mods art src vis mut nr args dflts ret ss /\
    FLOOKUP (function_entry_env art mods src vis args).var_types id = SOME t ==>
    well_formed_type (function_entry_env art mods src vis args).type_defs t
Proof
  rpt gen_tac >> strip_tac >>
  drule bodySelectedCheckedBodySupportEnvModsTheory.selected_entry_formals_mods >>
  strip_tac >> irule assignable_type_well_formed >> metis_tac[]
QED

Theorem extend_local_var_types_well_formed[local]:
  (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
  assignable_type env.type_defs typ ==>
  !id t. FLOOKUP (extend_local env x typ a).var_types id = SOME t ==>
         well_formed_type (extend_local env x typ a).type_defs t
Proof
  simp[extend_local_def, FLOOKUP_UPDATE] >> rpt strip_tac >>
  Cases_on `x = id` >> gvs[] >> metis_tac[assignable_type_well_formed]
QED

Theorem type_stmt_preserves_var_types_well_formed[local]:
  (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
  type_stmt env ret s = SOME env' ==>
  !id t. FLOOKUP env'.var_types id = SOME t ==> well_formed_type env'.type_defs t
Proof
  strip_tac >> Cases_on `?x typ e. s = AnnAssign x typ e`
  >- (gvs[bodyFullAnnAssignTheory.type_stmt_annassign, AllCaseEqs()] >>
      metis_tac[extend_local_var_types_well_formed]) >>
  drule_all_then SUBST1_TAC bodyExprPreFactsTheory.type_stmt_other >>
  first_assum ACCEPT_TAC
QED

Theorem type_stmts_var_types_well_formed:
  (!env ret s env'.
     (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
     type_stmt env ret s = SOME env' ==>
     (!id t. FLOOKUP env'.var_types id = SOME t ==> well_formed_type env'.type_defs t) /\
     (!x typ it n body. s = For x typ it n body ==>
        !id t. FLOOKUP (extend_local env x typ F).var_types id = SOME t ==>
               well_formed_type (extend_local env x typ F).type_defs t)) /\
  (!env ret ss env'.
     (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
     type_stmts env ret ss = SOME env' ==>
     (!id t. FLOOKUP env'.var_types id = SOME t ==> well_formed_type env'.type_defs t))
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- metis_tac[type_stmt_preserves_var_types_well_formed] >>
      rpt gen_tac >> strip_tac >> gvs[] >>
      drule bodyFullForFactsTheory.type_stmt_for_projection >> strip_tac >>
      metis_tac[extend_local_var_types_well_formed]) >>
  Induct_on `ss`
  >- simp[Once type_stmt_def] >>
  rpt gen_tac >> simp[Once type_stmt_def] >>
  Cases_on `type_stmt env ret h` >> gvs[] >>
  strip_tac >> rename1 `type_stmt env ret h = SOME mid` >>
  qpat_x_assum `!env ret env'. _` (qspecl_then [`mid`,`ret`,`env'`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[type_stmt_preserves_var_types_well_formed]) >>
  simp[]
QED
