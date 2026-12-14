Theory targetRecheckLocal
Ancestors
  list vyperAST vyperInterpreter vyperLocalAccessFrame vyperState
  vyperStatePreservation vyperSubscriptOverlap vyperEvalFrame vyperTyping
  vyperPlaceStatePreservation vyperPlaceResultTyping bodySimAugPlaceMemory
  vyperEvalExprPreservesScopesDom

Triviality target_local_read_to_expr:
  !t. MEM (ReadAcc (LocalRef id)) (accesses_target t) ==>
      MEM (ReadAcc (LocalRef id)) (accesses_expr (target_to_expr t))
Proof
  completeInduct_on `base_assignment_target_size t` >> Cases_on `t` >>
  rw[target_to_expr_def, accesses_expr_def, MEM_APPEND, expr_size_def] >>
  first_x_assum (qspec_then `base_assignment_target_size b` mp_tac) >>
  simp[] >> disch_then (qspec_then `b` mp_tac) >> simp[]
QED

Triviality local_read_survives_filter:
  !mods accs. MEM (ReadAcc (LocalRef id)) accs ==>
    MEM (LocalRef id) (nonconstant_reads mods accs)
Proof
  recInduct nonconstant_reads_ind >> rw[nonconstant_reads_def] >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Triviality local_write_overlaps_read:
  !reads. MEM (LocalRef id) reads /\ MEM (WriteAcc (LocalRef id)) accs ==>
    any_written reads accs
Proof
  Induct >> simp[any_written_def] >> metis_tac[]
QED

Triviality skipped_target_recheck_local_unwritten:
  MEM (ReadAcc (LocalRef id)) (accesses_expr (target_to_expr t)) /\
  ~target_argument_overlap mods t e ==>
  ~MEM (WriteAcc (LocalRef id)) (accesses_expr e)
Proof
  strip_tac >> strip_tac >>
  `MEM (LocalRef id) (nonconstant_reads mods (expr_accesses mods (target_to_expr t)))` by
    (irule local_read_survives_filter >> simp[expr_accesses_def]) >>
  `any_written (nonconstant_reads mods (expr_accesses mods (target_to_expr t)))
       (expr_accesses mods e)` by
    (irule local_write_overlaps_read >> qexists_tac `id` >> fs[expr_accesses_def]) >>
  gvs[target_argument_overlap_def] >>
  Cases_on `nonconstant_reads mods (expr_accesses mods (target_to_expr t))` >> gvs[]
QED

Theorem skipped_target_recheck_local_frame:
  eval_target_reference cx t st = (INL (PlaceR (MemoryPlace id path),sites),mid) /\
  ~target_argument_rechecks cx t e /\
  bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) = (res,fin) ==>
  lookup_scopes id fin.scopes = lookup_scopes id mid.scopes
Proof
  strip_tac >>
  `eval_base_place cx t st = (INL (PlaceR (MemoryPlace id path)),mid)` by
    metis_tac[eval_base_place_reference_bridge] >>
  drule eval_base_place_memory_read >> strip_tac >>
  drule target_local_read_to_expr >> strip_tac >>
  qpat_x_assum `~target_argument_rechecks _ _ _`
    (assume_tac o REWRITE_RULE [target_argument_rechecks_def]) >>
  drule_all skipped_target_recheck_local_unwritten >> strip_tac >>
  drule bind_split >> strip_tac >>
  drule_all eval_expr_unwritten_local >> simp[] >>
  metis_tac[read_result_state]
QED

Theorem append_recheck_prefix_member:
  !pre pv sel ee.
    recheck_target_indices cx pre ee = (INL (),ee) /\ MEM (pv,sel) pre ==>
    recheck_target_index cx pv sel ee = (INL (),ee)
Proof
  Induct >- simp[] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[recheck_target_indices_def,AllCaseEqs()] >> strip_tac >>
  `st' = ee` by
    metis_tac[vyperEvalFrameTheory.recheck_target_indices_state,pairTheory.SND] >>
  gvs[] >> metis_tac[]
QED

Theorem append_recheck_memory_prefix_live:
  !path tv.
    (!p v q. path = p ++ ValueSubscript v::q ==>
      MEM (PlaceR (MemoryPlace id p),ValueSubscript v) pre) /\
    recheck_target_indices cx pre ee = (INL (),ee) /\
    lookup_scopes id ee.scopes = SOME entry /\
    value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
    subscripts_type entry.type path = SOME tv ==>
    ?a. evaluate_subscripts entry.type entry.value path = INL a
Proof
  ho_match_mp_tac listTheory.SNOC_INDUCT >>
  conj_tac >- simp[evaluate_subscripts_def] >>
  rewrite_tac[listTheory.SNOC_APPEND] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `subscripts_type entry.type (path ++ [sb]) = SOME tv` >>
  `?ptv. subscripts_type entry.type path = SOME ptv /\
         subscript_type ptv sb = SOME tv` by
    (qpat_x_assum `subscripts_type _ (_ ++ [_]) = SOME _` mp_tac >>
     simp[vyperPlaceStatePreservationTheory.subscripts_type_append,
          subscripts_type_def, AllCaseEqs()]) >>
  `?v. evaluate_subscripts entry.type entry.value path = INL v` by
    (first_x_assum irule >> simp[] >>
     metis_tac[listTheory.APPEND_ASSOC,listTheory.APPEND]) >>
  Cases_on `sb`
  >- (rename1 `subscript_type ptv (ValueSubscript i) = SOME tv` >>
      `MEM (PlaceR (MemoryPlace id path),ValueSubscript i) pre` by metis_tac[] >>
      drule_all_then mp_tac append_recheck_prefix_member >>
      simp[recheck_target_index_def,ignore_bind_def,bind_def,return_def,AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      drule_all_then strip_assume_tac aug_place_extend_memory_live >>
      gvs[] >> metis_tac[]) >>
  `value_has_type ptv v` by metis_tac[vyperPlaceStatePreservationTheory.evaluate_subscripts_type] >>
  drule_all_then strip_assume_tac vyperPlaceResultTypingTheory.evaluate_subscripts_attribute_ready >>
  metis_tac[vyperPlaceResultTypingTheory.evaluate_subscripts_append]
QED

Theorem append_recheck_snoc_split:
  xs ++ [z] = pre ++ y::rest ==>
  (?tail. xs = pre ++ y::tail) \/ (xs = pre /\ z = y /\ rest = [])
Proof
  qid_spec_tac `xs` >> Induct_on `pre` >> Cases_on `xs` >> simp[] >>
  metis_tac[listTheory.APPEND_ASSOC,listTheory.APPEND]
QED

(* Track the current memory place as well as the ordered, captured sites.
 * Only value selectors, not attributes, add a site. *)
Theorem append_recheck_reference_memory_order:
  !bt st pv sites mid.
    eval_target_reference cx bt st = (INL (pv,sites),mid) ==>
    (!id path p v q.
       pv = PlaceR (MemoryPlace id path) /\ path = p ++ ValueSubscript v::q ==>
       MEM (PlaceR (MemoryPlace id p),ValueSubscript v) sites) /\
    (!pre id path sel rest p v q.
       sites = pre ++ (PlaceR (MemoryPlace id path),sel)::rest /\
       path = p ++ ValueSubscript v::q ==>
       MEM (PlaceR (MemoryPlace id p),ValueSubscript v) pre)
Proof
  let
    fun apply_reference_ih child =
      qpat_x_assum `!u. base_assignment_target_size u < _ ==> _`
        (qspec_then child mp_tac) >>
      simp[NoAsms, expr_size_def] >> strip_tac >>
      simp[Once evaluate_def, bind_def, pairTheory.UNCURRY, return_def, AllCaseEqs()] >>
      rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[] >>
      qpat_x_assum `!st pv sites mid. _` (drule_then strip_assume_tac)
    val split_memory_selector =
      rpt strip_tac >> gvs[] >>
      drule_then strip_assume_tac bodySimAugPlaceMemoryTheory.aug_place_extend_memory_inversion >>
      qpat_x_assum `_ ++ ValueSubscript _::_ = _` (assume_tac o SYM) >>
      drule_then strip_assume_tac append_recheck_snoc_split
  in
    measureInduct_on `base_assignment_target_size bt` >> Cases_on `bt`
    >- simp[evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
            type_check_def, assert_def, return_def, raise_def, AllCaseEqs()]
    >- (rename1 `TopLevelNameTarget nsid` >> PairCases_on `nsid` >>
        simp[evaluate_def, bind_def, return_def, AllCaseEqs()] >>
        metis_tac[vyperLocalAccessFrameTheory.lookup_global_not_memory])
    >- (rename1 `SubscriptTarget bt e` >> apply_reference_ih `bt` >> conj_tac
        >- (split_memory_selector >> gvs[listTheory.MEM_APPEND] >> metis_tac[]) >>
        rpt strip_tac >>
        qpat_x_assum `_ ++ [_] = _ ++ [_] ++ _` mp_tac >>
        pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,listTheory.APPEND] >>
        disch_tac >> drule_then strip_assume_tac append_recheck_snoc_split >>
        gvs[] >> metis_tac[listTheory.APPEND,listTheory.APPEND_ASSOC]) >>
    rename1 `AttributeTarget bt fld` >> apply_reference_ih `bt` >> conj_tac
    >- (split_memory_selector >> gvs[] >> metis_tac[]) >>
    metis_tac[]
  end
QED

Theorem target_memory_path_after_argument:
  eval_target_reference cx t start = (INL (PlaceR (MemoryPlace id path),sites),mid) /\
  bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) = (res,fin) /\
  (if target_argument_rechecks cx t e then recheck_target_indices cx sites else return ()) fin =
    (INL (),fin) /\
  lookup_scopes id mid.scopes = SOME initial /\
  evaluate_subscripts initial.type initial.value path = INL old /\
  lookup_scopes id fin.scopes = SOME entry /\
  value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
  subscripts_type entry.type path = SOME tv ==>
  ?live. evaluate_subscripts entry.type entry.value path = INL live
Proof
  strip_tac >>
  Cases_on `target_argument_rechecks cx t e`
  >- (`recheck_target_indices cx sites fin = (INL (),fin)` by fs[] >>
      drule_then strip_assume_tac append_recheck_reference_memory_order >>
      `!p v q. path = p ++ ValueSubscript v::q ==>
        MEM (PlaceR (MemoryPlace id p),ValueSubscript v) sites` by metis_tac[] >>
      drule_all_then ACCEPT_TAC append_recheck_memory_prefix_live) >>
  drule_all_then assume_tac skipped_target_recheck_local_frame >>
  gvs[] >> metis_tac[]
QED

Theorem aug_place_rhs_entry_type:
  bind (eval_expr cx e) (read_result cx) st = (r,st') /\
  lookup_scopes id st.scopes = SOME entry ==>
  ?entry'. lookup_scopes id st'.scopes = SOME entry' /\
           entry'.type = entry.type
Proof
  `!res fin. eval_expr cx e st = (res,fin) /\
     lookup_scopes id st.scopes = SOME entry ==>
     ?out. lookup_scopes id fin.scopes = SOME out /\ out.type = entry.type` by
    (rpt strip_tac >>
     `?events. scope_pop_trace st.scopes events fin.scopes` by
       metis_tac[eval_mutual_scope_pop_effect, scope_pop_effect_def] >>
     drule_all scope_pop_trace_lookup >> strip_tac >>
     drule entry_pop_trace_metadata >> metis_tac[]) >>
  simp[bind_def, AllCaseEqs()] >> disch_then strip_assume_tac >>
  imp_res_tac read_result_state >> gvs[] >> metis_tac[]
QED
