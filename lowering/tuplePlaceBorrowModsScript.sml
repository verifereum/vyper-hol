(* A borrowed tuple excludes every dynamic header that can change during
   target evaluation, including when the expression invariant is linked. *)
Theory tuplePlaceBorrowMods
Ancestors
  bodyRawLocalBytesLayoutMods tuplePlaceGeometry loweringPosts
  exprSimProps exprSimHypsDefs vyperValue valueEncoding list pair

Theorem type_path_offset_prefix_exists[local]:
  !pre cenv ty tail k t.
    type_path_offset cenv ty (pre ++ tail) = SOME (k,t) ==>
    ?j u. type_path_offset cenv ty pre = SOME (j,u)
Proof
  Induct >> simp[type_path_offset_def] >> rpt gen_tac >>
  simp[AllCaseEqs(), EXISTS_PROD, PULL_EXISTS] >> metis_tac[]
QED

Theorem tuple_borrow_header_not_below[local]:
  expr_sim_inv_mods mods cenv cx env es /\
  evaluate_type (get_tenv cx) ty = SOME root /\
  mem_path_offset root tuple_path = SOME (off,TupleTV tvs) /\
  type_path_offset cenv ty header_path = SOME (k,ArrayT et (Dynamic n)) /\
  (!pre sb rest j ts. header_path = pre ++ sb::rest ==>
     type_path_offset cenv ty pre <> SOME (j,TupleT ts)) ==>
  ~(?tail. header_path = tuple_path ++ tail)
Proof
  strip_tac >> strip_tac >>
  Cases_on `tail`
  >- (gvs[] >> drule_all type_path_offset_mem_mods >>
      simp[evaluate_type_def, AllCaseEqs()] >> metis_tac[]) >>
  rename1 `header_path = tuple_path ++ sb::rest` >>
  `?j u. type_path_offset cenv ty tuple_path = SOME (j,u)` by
    (irule type_path_offset_prefix_exists >> metis_tac[]) >>
  drule_all type_path_offset_mem_mods >> strip_tac >> gvs[] >>
  `?ts. u = TupleT ts` by
    (qpat_x_assum `evaluate_type _ u = _` mp_tac >>
     Cases_on `u` >> simp[evaluate_type_def, AllCaseEqs()]) >>
  metis_tac[]
QED

Theorem tuple_borrow_untupled_header_apart_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  local_path_at cenv cx id off (TupleTV tvs) /\
  dynarray_len_untupled cenv id k ==>
  off + type_memory_size (TupleTV tvs) <= k \/ k + 32 <= off
Proof
  rw[local_path_at_def, dynarray_len_untupled_def] >> gvs[] >>
  rename1 `mem_path_offset root tuple_path = SOME (off,TupleTV tvs)` >>
  rename1 `type_path_offset cenv ty header_path = SOME (k,ArrayT et (Dynamic n))` >>
  `~(?tail. header_path = tuple_path ++ tail)` by
    (irule tuple_borrow_header_not_below >>
     qexistsl_tac [`cenv`,`cx`,`env`,`es`,`et`,`k`,`mods`,`n`,`off`,`root`,`tvs`,`ty`] >>
     simp[APPEND_ASSOC]) >>
  drule_all type_path_offset_mem_mods >>
  simp[evaluate_type_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on `?tail. tuple_path = header_path ++ tail`
  >- (pop_assum (qx_choose_then `tail` SUBST_ALL_TAC) >>
      Cases_on `tail` >- gvs[] >>
      drule mem_path_offset_append_decompose >> strip_tac >> gvs[] >>
      fs[mem_path_offset_def, AllCaseEqs(), EXISTS_PROD] >>
      drule mem_step_offset_shape >> strip_tac >> gvs[] >> decide_tac) >>
  mp_tac (Q.SPECL [`tuple_path`,`root`,`header_path`] tuple_place_paths_apart) >>
  fs[NOT_EXISTS_THM] >> simp[type_memory_size_def] >> decide_tac
QED

Theorem tuple_borrow_locals_kept_mods:
  expr_sim_inv_mods mods cenv cx env inv_state /\
  locals_kept cenv es ee s0 s /\
  local_region cenv es.scopes s0 id b sz /\
  b <= off /\ off + type_memory_size (TupleTV tvs) <= b + sz /\
  local_path_at cenv cx id (off - b) (TupleTV tvs) ==>
  mem_bytes_at off (type_memory_size (TupleTV tvs)) s.vs_memory =
  mem_bytes_at off (type_memory_size (TupleTV tvs)) s0.vs_memory
Proof
  strip_tac >>
  qpat_x_assum `locals_kept _ _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [locals_kept_def]) >>
  disch_then irule >> qexistsl_tac [`b`,`id`,`sz`] >> simp[] >>
  rpt strip_tac >> drule_all tuple_borrow_untupled_header_apart_mods >> decide_tac
QED
