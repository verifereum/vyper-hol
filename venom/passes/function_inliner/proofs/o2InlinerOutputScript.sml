Theory o2InlinerOutput
Ancestors
  functionInlinerRestoreContract o2FunctionInlinerContract
  functionInlinerContract functionInlinerDefs functionInlinerPtrCheck
  o1PassContract ptrDiscipline functionInlinerPassEntry functionInlinerRemovalShape
  fcgDefs venomInst words list pred_set functionInlinerRound

(* The loop only uses this structural result of one selected candidate. *)
val candidate_preservation = ``
  !C walk ist name callee G st P W.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (G,st) /\
    inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
    fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) /\
    (keep_restore ==> EVERY inl_restore_discipline C.ctx_functions) ==>
    C.ctx_entry <> SOME name /\
    inliner_shape_ok_at shape G /\ inliner_site_fresh G st /\ fmp_free_ctx G /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx G).ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      G.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx G) /\
    (keep_restore ==> EVERY inl_restore_discipline G.ctx_functions) /\
    ~fcg_is_reachable (fcg_analyze G) name /\
    (!nm. nm <> name ==>
      (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze G) nm))
``;

Triviality inliner_loop_preserves:
  ^candidate_preservation ==>
  !n C walk ist C' P W.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) /\
    (keep_restore ==> EVERY inl_restore_discipline C.ctx_functions) ==>
    inliner_shape_ok_at shape C' /\
    (keep_restore ==> EVERY inl_restore_discipline C'.ctx_functions)
Proof
  strip_tac >> Induct >- (pop_assum kall_tac >> simp[function_inliner_loop_def]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `function_inliner_loop (SUC _) _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [function_inliner_loop_def, function_inliner_round_def] >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk`
  >- (qpat_x_assum `!D ws sc nm candidate out st P W. _ ==> _` kall_tac >>
      strip_tac >> gvs[]) >>
  rename1 `select_inline_candidate _ _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions`
  >- (qpat_x_assum `!D ws sc nm candidate out st P W. _ ==> _` kall_tac >>
      simp_tac (srw_ss()) [] >> strip_tac >> gvs[]) >>
  rename1 `lookup_function _ _ = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >>
  rename1 `inline_candidate _ _ _ _ = (G,st)` >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  qpat_x_assum `!D ws sc nm candidate out st P W.
    select_inline_candidate D _ _ _ = SOME nm /\ _ ==> _`
    (qspecl_then [`C`, `walk`, `ist`, `name`, `callee`, `G`, `st`, `P`, `writes`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `(case _ of NONE => _ | SOME x => _) = C'` mp_tac >>
  simp[LET_THM] >> disch_tac >>
  drule_all_then strip_assume_tac remove_function_shape_transport_at >>
  drule_all_then assume_tac remove_function_reachable_names >>
  first_x_assum (drule_then (qspecl_then [`P`, `writes`] mp_tac)) >>
  simp[] >> disch_then irule >>
  fs[fmp_free_ctx_def, remove_function_def, EVERY_FILTER, EVERY_MEM, MEM_FILTER] >>
  metis_tac[]
QED

Triviality inliner_entry_walk_reachable:
  inliner_shape_ok_at shape C ==>
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm)
    (case C.ctx_entry of NONE => [] | SOME entry =>
       build_call_walk (fcg_analyze C) entry)
Proof
  Cases_on `C.ctx_entry` >> simp[] >> metis_tac[entry_walk_reachable_at]
QED

val restore_site_preservation =
  #2 (boolSyntax.dest_imp (#1 (boolSyntax.dest_imp
    (concl inline_nonentry_candidate_preserves_at))));

Triviality selected_candidate_preserves:
  (keep_restore ==> ^restore_site_preservation) ==>
  ^candidate_preservation
Proof
  disch_then (mp_tac o MATCH_MP
    (Q.INST [`scoped` |-> `T`] inline_nonentry_candidate_preserves_at)) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  drule_all_then assume_tac select_inline_candidate_not_entry_at >>
  first_x_assum (qspecl_then [`C`, `ist`, `name`, `callee`, `G`, `st`, `P`, `writes`] mp_tac) >>
  simp[]
QED

Triviality inliner_ctx_preserves:
  (keep_restore ==> ^restore_site_preservation) ==>
  !C P W.
    inliner_shape_ok_at shape C /\
    inliner_site_fresh C
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |> /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    fmp_free_ctx C /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) /\
    (keep_restore ==> EVERY inl_restore_discipline C.ctx_functions) ==>
    inliner_shape_ok_at shape (function_inliner_ctx threshold C) /\
    (keep_restore ==>
     EVERY inl_restore_discipline (function_inliner_ctx threshold C).ctx_functions)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac inliner_entry_walk_reachable >>
  rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  qpat_x_assum `keep_restore ==> !G caller callee site ist out st. _`
    (mp_tac o MATCH_MP inliner_loop_preserves o MATCH_MP selected_candidate_preserves) >>
  disch_then (qspecl_then [`LENGTH C.ctx_functions`, `C`,
    `case C.ctx_entry of NONE => [] | SOME entry =>
       build_call_walk (fcg_analyze C) entry`,
    `<| is_inline_count := 0; is_label_counter := 0;
        is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
          (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |>`,
    `function_inliner_ctx threshold C`, `P`, `writes`] mp_tac) >>
  simp[function_inliner_ctx_def]
QED

(* The site fold and removal step carry the shape along with the
   freshness, entry length and pointer facts needed by the next site. *)
Theorem o2_inliner_output_shape:
  !P W.
    inliner_shape_ok_at ShapeO2 C /\
    inliner_site_fresh C
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |> /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    fmp_free_ctx C /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok_at ShapeO2 (function_inliner_ctx threshold C)
Proof
  map_every qx_gen_tac [`P`, `writes`] >> strip_tac >>
  mp_tac (SIMP_RULE bool_ss []
    (Q.INST [`shape` |-> `ShapeO2`, `keep_restore` |-> `F`] inliner_ctx_preserves)) >>
  disch_then (qspecl_then [`C`, `P`, `writes`] mp_tac) >> simp[]
QED
