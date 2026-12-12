Theory linkedReplayOverlap
Ancestors
  constSubstMods constSubstStmts constSubstStmtsPreserve constSubstCorrect vyperInterpreter vyperTypeContract
  linkedBodyLoopCalls linkedConstantSubstitutionIdempotence
  vyperSubscriptOverlap vyperTypeCallGraph targetOverlapAccess alist list pair

Theorem linked_subst_accesses_aux[local]:
  ALL_DISTINCT (MAP FST mods) /\
  (!src id r. ALOOKUP E (src,id) = SOME r ==>
    declared_constant mods src id /\ constant_expr mods r /\ accesses_expr r = []) ==>
  ((!e. int_calls_expr (subst_consts_expr_mods E e) = int_calls_expr e /\
        nonconstant_reads mods (accesses_expr (subst_consts_expr_mods E e)) =
        nonconstant_reads mods (accesses_expr e) /\
        FILTER (\a. !r. a <> ReadAcc r) (accesses_expr (subst_consts_expr_mods E e)) =
        FILTER (\a. !r. a <> ReadAcc r) (accesses_expr e)) /\
   (!t. int_calls_target (subst_consts_btarget_mods E t) = int_calls_target t /\
        nonconstant_reads mods (accesses_target (subst_consts_btarget_mods E t)) =
        nonconstant_reads mods (accesses_target t) /\
        FILTER (\a. !r. a <> ReadAcc r) (accesses_target (subst_consts_btarget_mods E t)) =
        FILTER (\a. !r. a <> ReadAcc r) (accesses_target t)) /\
   (!es. int_calls_exprs (subst_consts_exprs_mods E es) = int_calls_exprs es /\
         nonconstant_reads mods (accesses_exprs (subst_consts_exprs_mods E es)) =
         nonconstant_reads mods (accesses_exprs es) /\
         FILTER (\a. !r. a <> ReadAcc r) (accesses_exprs (subst_consts_exprs_mods E es)) =
         FILTER (\a. !r. a <> ReadAcc r) (accesses_exprs es)) /\
   (!opt. int_calls_opt (subst_consts_opt_mods E opt) = int_calls_opt opt /\
          nonconstant_reads mods (accesses_opt (subst_consts_opt_mods E opt)) =
          nonconstant_reads mods (accesses_opt opt) /\
          FILTER (\a. !r. a <> ReadAcc r) (accesses_opt (subst_consts_opt_mods E opt)) =
          FILTER (\a. !r. a <> ReadAcc r) (accesses_opt opt)) /\
   (!fs. int_calls_named_exprs (subst_consts_fields_mods E fs) = int_calls_named_exprs fs /\
         nonconstant_reads mods (accesses_named_exprs (subst_consts_fields_mods E fs)) =
         nonconstant_reads mods (accesses_named_exprs fs) /\
         FILTER (\a. !r. a <> ReadAcc r) (accesses_named_exprs (subst_consts_fields_mods E fs)) =
         FILTER (\a. !r. a <> ReadAcc r) (accesses_named_exprs fs)))
Proof
  strip_tac >> ho_match_mp_tac accesses_expr_ind >>
  simp[subst_consts_expr_mods_def, int_calls_expr_def, accesses_expr_def,
       nonconstant_reads_append, FILTER_APPEND_DISTRIB] >>
  rpt strip_tac >> gvs[]
  >>~- ([`subst_consts_expr_mods E (TopLevelName _ _)`],
    rename1 `subst_consts_expr_mods E (TopLevelName ty ns)` >>
    PairCases_on `ns` >>
    simp[subst_consts_expr_mods_def, int_calls_expr_def, accesses_expr_def] >>
    Cases_on `ALOOKUP E (ns0,ns1)` >>
    simp[int_calls_expr_def, accesses_expr_def] >>
    first_x_assum drule >> strip_tac >>
    drule_all declared_constant_overlap_test >> strip_tac >>
    simp[nonconstant_reads_def] >>
    drule (CONJUNCT1 constant_expr_no_internal_calls) >> simp[]) >>
  Cases_on `t` >> gvs[int_calls_expr_def, accesses_expr_def]
QED

Theorem linked_replay_target_argument_rechecks:
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALL_DISTINCT (MAP FST mods) /\
  (!src id r. ALOOKUP E (src,id) = SOME r ==>
    declared_constant mods src id /\ constant_expr mods r /\ accesses_expr r = []) ==>
  target_argument_rechecks cx (subst_consts_btarget_mods E bt) (subst_consts_expr_mods E e) =
  target_argument_rechecks cx bt e
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all linked_subst_accesses_aux >>
  disch_then (fn th =>
    qspec_then `e` strip_assume_tac (cj 1 th) >>
    qspec_then `bt` strip_assume_tac (cj 2 th)) >>
  `!t. int_calls_expr (target_to_expr t) = int_calls_target t /\
      nonconstant_reads mods (accesses_expr (target_to_expr t)) =
      nonconstant_reads mods (accesses_target t)` by
    (ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
     simp[target_to_expr_def, int_calls_expr_def, accesses_expr_def,
          nonconstant_reads_append, nonconstant_reads_def] >>
     qx_gen_tac `ns` >> PairCases_on `ns` >>
     simp[nonconstant_reads_def] >>
     Cases_on `ALOOKUP mods ns0` >> simp[nonconstant_reads_def]) >>
  `nonconstant_reads mods (expr_accesses mods (target_to_expr (subst_consts_btarget_mods E bt))) =
   nonconstant_reads mods (expr_accesses mods (target_to_expr bt))` by
    simp[expr_accesses_def, reached_functions_def, nonconstant_reads_append] >>
  `!a. (!r. a <> ReadAcc r) ==>
       (MEM a (expr_accesses mods (subst_consts_expr_mods E e)) <=>
        MEM a (expr_accesses mods e))` by
    (gen_tac >> strip_tac >>
     qpat_assum `FILTER _ (accesses_expr (subst_consts_expr_mods E e)) = _`
       (mp_tac o AP_TERM ``MEM (a:var_access)``) >>
     simp[MEM_FILTER, expr_accesses_def, reached_functions_def, MEM_APPEND]) >>
  simp[target_argument_rechecks_def, target_argument_overlap_def, any_written_MEM,
       var_access_distinct]
QED

Theorem linked_replay_subscript_guard:
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALL_DISTINCT (MAP FST mods) /\
  (!src id r. ALOOKUP E (src,id) = SOME r ==>
    declared_constant mods src id /\ constant_expr mods r /\ accesses_expr r = []) /\
  (!k r. ALOOKUP E k = SOME r ==> ALOOKUP (consts_env_mods mods) k = SOME r) /\
  (!e. well_typed_expr env e \/ IS_SOME (type_place_expr env e) ==>
       expr_type (subst_consts_expr_mods E e) = expr_type e) /\
  (well_typed_expr env a \/ IS_SOME (type_place_expr env a)) ==>
  subscript_reads_base cx a b =
    subscript_reads_base cx (subst_consts_expr_mods E a) (subst_consts_expr_mods E b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all linked_subst_accesses_aux >>
  disch_then (fn th =>
    qspec_then `a` strip_assume_tac (CONJUNCT1 th) >>
    qspec_then `b` strip_assume_tac (CONJUNCT1 th)) >>
  `!z. MEM z (FILTER (\a. !r. a <> ReadAcc r)
                  (accesses_expr (subst_consts_expr_mods E b))) <=>
       MEM z (FILTER (\a. !r. a <> ReadAcc r) (accesses_expr b))` by simp[] >>
  `!z. (!r. z <> ReadAcc r) ==>
       (MEM z (accesses_expr (subst_consts_expr_mods E b)) <=>
        MEM z (accesses_expr b))` by
    (gen_tac >> strip_tac >>
     qpat_assum `!z. MEM z (FILTER _ _) <=> _` (qspec_then `z` mp_tac) >>
     pure_rewrite_tac[MEM_FILTER] >> simp[]) >>
  `!k r. ALOOKUP E k = SOME r ==>
      ALOOKUP (consts_env_mods mods) k = SOME r /\
      subst_consts_expr_mods (consts_env_mods mods) r = r` by
    (simp[pairTheory.FORALL_PROD] >> rpt strip_tac >>
     qpat_assum `!src id r. ALOOKUP E (src,id) = SOME r ==> _`
       (drule_then strip_assume_tac) >>
     metis_tac[CONJUNCT1 subst_consts_expr_mods_closed]) >>
  irule (Q.INST [`env` |-> `env`, `mods` |-> `mods`] const_subst_subscript_guard_mods) >>
  asm_rewrite_tac[] >>
  simp[expr_accesses_def, reached_functions_def, nonconstant_reads_append,
       any_written_MEM, MEM_APPEND] >>
  conj_tac >- metis_tac[] >>
  qexists `env` >> asm_rewrite_tac[]
QED

Triviality subst_consts_error_mods_lists:
  MAP SND (subst_consts_fields_mods E fs) = subst_consts_exprs_mods E (MAP SND fs) /\
  subst_consts_exprs_mods E (es ++ rest) =
    subst_consts_exprs_mods E es ++ subst_consts_exprs_mods E rest
Proof
  conj_tac >- (Induct_on `fs` >> simp[subst_consts_expr_mods_def] >>
              Cases_on `h` >> simp[subst_consts_expr_mods_def]) >>
  Induct_on `es` >> simp[subst_consts_expr_mods_def]
QED

Triviality subst_consts_error_mods_exprs:
  custom_error_exprs (subst_consts_error_mods E err) =
    subst_consts_exprs_mods E (custom_error_exprs err)
Proof
  Cases_on `err` >>
  simp[subst_consts_error_mods_def, vyperASTTheory.custom_error_exprs_def, subst_consts_error_mods_lists]
QED

Theorem subst_consts_expr_writeable_calls_mods[local]:
  (!env e.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    emits_writeable_call F (subst_consts_expr_mods env e) = emits_writeable_call F e) /\
  (!env t.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    emits_writeable_call_target F (subst_consts_btarget_mods env t) = emits_writeable_call_target F t) /\
  (!env es.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    emits_writeable_calls F (subst_consts_exprs_mods env es) = emits_writeable_calls F es) /\
  (!env opt.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    emits_writeable_call_opt F (subst_consts_opt_mods env opt) = emits_writeable_call_opt F opt) /\
  (!env fs.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    emits_writeable_call_named F (subst_consts_fields_mods env fs) =
    emits_writeable_call_named F fs)
Proof
  ho_match_mp_tac subst_consts_expr_mods_ind >>
  rpt strip_tac >> res_tac >>
  gvs[subst_consts_expr_mods_def, emits_writeable_call_def] >>
  Cases_on `ALOOKUP env (ns,id)` >> simp[emits_writeable_call_def] >>
  first_assum (drule_then ACCEPT_TAC)
QED

Theorem subst_consts_writeable_calls_all_mods[local]:
  (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
  (!e. emits_writeable_call F (subst_consts_expr_mods env e) = emits_writeable_call F e) /\
  (!t. emits_writeable_call_target F (subst_consts_btarget_mods env t) = emits_writeable_call_target F t) /\
  (!es. emits_writeable_calls F (subst_consts_exprs_mods env es) = emits_writeable_calls F es) /\
  (!opt. emits_writeable_call_opt F (subst_consts_opt_mods env opt) = emits_writeable_call_opt F opt)
Proof
  metis_tac[subst_consts_expr_writeable_calls_mods]
QED

Theorem subst_consts_target_writeable_calls_mods[local]:
  (!env t.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    atarget_emits_writeable_call F (subst_consts_target_mods env t) = atarget_emits_writeable_call F t) /\
  (!env ts.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    atargets_emit_writeable_call F (subst_consts_targets_mods env ts) = atargets_emit_writeable_call F ts)
Proof
  ho_match_mp_tac subst_consts_target_mods_ind >>
  rpt strip_tac >> res_tac >>
  drule_then strip_assume_tac subst_consts_writeable_calls_all_mods >>
  gvs[subst_consts_target_mods_def, atarget_emits_writeable_call_def]
QED

Theorem subst_consts_stmt_writeable_calls_mods[local]:
  (!env s.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    stmt_emits_writeable_call F (subst_consts_stmt_mods env s) = stmt_emits_writeable_call F s) /\
  (!env ss.
    (!nsid r. ALOOKUP env nsid = SOME r ==> ~emits_writeable_call F r) ==>
    stmts_emit_writeable_call F (subst_consts_stmts_mods env ss) = stmts_emit_writeable_call F ss)
Proof
  ho_match_mp_tac subst_consts_stmt_mods_ind >>
  rpt strip_tac >> res_tac >>
  drule_then strip_assume_tac subst_consts_writeable_calls_all_mods >>
  drule_then assume_tac (cj 1 subst_consts_target_writeable_calls_mods) >>
  gvs[subst_consts_stmt_mods_def, stmt_emits_writeable_call_def]
  >~ [`subst_consts_iter_mods`]
  >- (Cases_on `it` >> gvs[subst_consts_iter_mods_def, iterator_emits_writeable_call_def])
  >~ [`subst_consts_areason_mods`]
  >- (Cases_on `r` >>
      gvs[subst_consts_areason_mods_def, assert_reason_emits_writeable_call_def,
          subst_consts_error_mods_def, subst_consts_error_mods_exprs])
  >~ [`subst_consts_rreason_mods`]
  >- (Cases_on `r` >>
      gvs[subst_consts_rreason_mods_def, raise_reason_emits_writeable_call_def,
          subst_consts_error_mods_def, subst_consts_error_mods_exprs])
QED

Theorem subst_consts_stmts_mods_for_rereads_length:
  (!id r. ALOOKUP E id = SOME r ==> constant_expr mods r) ==>
  for_rereads_length cx (subst_consts_stmts_mods E ss) = for_rereads_length cx ss
Proof
  strip_tac >>
  `!id r. ALOOKUP E id = SOME r ==> int_calls_expr r = []` by
    metis_tac[constant_expr_no_internal_calls] >>
  `!id r. ALOOKUP E id = SOME r ==> ~emits_writeable_call F r` by
    metis_tac[constant_expr_no_writeable_calls] >>
  rewrite_tac[for_rereads_length_def, stmts_contain_writeable_call_def] >>
  drule_then (fn eq => rewrite_tac[eq]) qualified_const_subst_stmts_int_calls >>
  drule_then (fn eq => rewrite_tac[eq]) (cj 2 subst_consts_stmt_writeable_calls_mods)
QED
