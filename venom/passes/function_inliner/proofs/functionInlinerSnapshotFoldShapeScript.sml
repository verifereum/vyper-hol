Theory functionInlinerSnapshotFoldShape
Ancestors
  functionInlinerSnapshotGraph functionInlinerSnapshotCalls functionInlinerSnapshotScan
  functionInlinerSiteShape o2FunctionInlinerContract functionInlinerContract
  functionInlinerDefs functionInlinerFirstSplice
  fcgAnalysisProps fmpAnalysisProps fcgDefs venomWf venomInst venomFnInstsProofs relation list
  ctxLookupAgreeHelpers o1FnScheduleDecompHelpers icfOutputsSingle
  functionInlinerRemovalShape functionInlinerWf functionInlinerSiteInv firstRepeatCfg
  functionInlinerFirstRepeat

Theorem candidate_shape_index_facts:
  inliner_shape_ok_at shape G ==>
  ctx_wf G /\ ctx_inst_ids_distinct G /\
  (!fn. MEM fn G.ctx_functions ==> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)))
Proof
  strip_tac >> conj_tac
  >- metis_tac[inliner_shape_ctx_wf_at] >>
  `ctx_inst_ids_distinct G /\ EVERY wf_function G.ctx_functions` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def]) >>
  simp[] >> rpt strip_tac >> irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
  metis_tac[EVERY_MEM, wf_function_def]
QED

Theorem pending_invoke_snapshot:
  ctx_wf G ==>
  (pending_invoke G k i <=> MEM i (fcg_get_call_sites (fcg_analyze G) k))
Proof
  strip_tac >> eq_tac
  >- (simp[pending_invoke_def, reachable_ctx_def, MEM_FILTER] >> strip_tac >>
      `lookup_function fn.fn_name G.ctx_functions = SOME fn` by
        metis_tac[ctx_wf_lookup_function_self] >>
      drule_all_then ACCEPT_TAC fcg_analyze_call_sites_complete) >>
  strip_tac >> drule_all fcg_analyze_call_sites_sound >>
  simp[pending_invoke_def, reachable_ctx_def, MEM_FILTER] >>
  metis_tac[lookup_function_name, venomInstTheory.lookup_function_MEM]
QED

Theorem snapshot_ids_distinct:
  ctx_wf G /\ ctx_inst_ids_distinct G ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (fcg_get_call_sites (fcg_analyze G) k))
Proof
  strip_tac >> irule ALL_DISTINCT_MAP_INJ >>
  simp[fcg_analyze_call_sites_distinct, GSYM pending_invoke_snapshot] >>
  simp[pending_invoke_def, reachable_ctx_def, MEM_FILTER] >>
  metis_tac[source_instruction_unique]
QED

Theorem pending_invoke_not_entry:
  inliner_shape_ok_at shape G /\ pending_invoke G k i ==> G.ctx_entry <> SOME k
Proof
  simp[pending_invoke_def] >> strip_tac >>
  `(reachable_ctx G).ctx_entry = G.ctx_entry` by simp[reachable_ctx_def] >>
  Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def] >> metis_tac[]
QED

Theorem no_pending_invoke_unreachable:
  ctx_wf G /\ G.ctx_entry <> SOME k /\ (!i. ~pending_invoke G k i) ==>
  ~fcg_is_reachable (fcg_analyze G) k
Proof
  rpt strip_tac >> drule_all fcg_analyze_reachable_sound >> strip_tac >>
  `?caller. fcg_path G entry_name caller /\ fn_directly_calls G caller k`
    by (simp[fcg_path_def] >> fs[fcg_path_def] >> metis_tac[RTC_CASES2]) >>
  fs[fn_directly_calls_def] >>
  `MEM caller (ctx_fn_names G)` by
    metis_tac[lookup_function_mem, ctx_fn_names_def] >>
  `fcg_is_reachable (fcg_analyze G) caller` by
    metis_tac[fcg_analyze_reachable_complete, fcg_path_def] >>
  qpat_x_assum `!i. ~pending_invoke G k i` mp_tac >>
  simp[pending_invoke_def, reachable_ctx_def, MEM_FILTER] >>
  metis_tac[lookup_function_name, venomInstTheory.lookup_function_MEM]
QED

Theorem candidate_pending_inputs[local]:
  inliner_shape_ok_at shape G /\ MEM callee G.ctx_functions /\
  pending_invoke G callee.fn_name site /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze G) nm)) ==>
  MEM callee (reachable_ctx G).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze G) nm) reach /\
  ?caller args. MEM caller G.ctx_functions /\ MEM caller.fn_name reach /\
    MEM site (fn_insts caller) /\ site.inst_opcode = INVOKE /\
    site.inst_operands = Label callee.fn_name::args
Proof
  simp[pending_invoke_def] >> strip_tac >>
  `ctx_wf G` by metis_tac[candidate_shape_index_facts] >>
  `MEM callee.fn_name (ctx_fn_names G)` by
    (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `fcg_is_reachable (fcg_analyze G) callee.fn_name` by
    metis_tac[reachable_ctx_call_target] >>
  `fn.fn_name <> callee.fn_name` by
    metis_tac[inliner_reachable_call_target_not_self_at] >>
  fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]
QED

Theorem candidate_snapshot_step:
  inline_at_site reach callee site.inst_id G.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape G /\ MEM callee G.ctx_functions /\
  pending_invoke G callee.fn_name site /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze G) nm)) ==>
  MEM callee (reachable_ctx G).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze G) nm) reach /\
  MEM callee (G with ctx_functions := fns).ctx_functions /\
  (!nm. nm <> callee.fn_name ==>
        (MEM nm reach <=> fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) nm)) /\
  (!i. pending_invoke (G with ctx_functions := fns) callee.fn_name i <=>
       pending_invoke G callee.fn_name i /\ i.inst_id <> site.inst_id)
Proof
  simp[] >> strip_tac >>
  drule_all candidate_pending_inputs >> strip_tac >>
  drule candidate_shape_index_facts >> strip_tac >>
  drule_all inline_at_site_snapshot_hit >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller))` by metis_tac[] >>
  drule_all inline_one_site_snapshot_calls_at >> strip_tac >>
  drule_all inline_at_site_snapshot_transport_at >>
  simp[pending_invoke_def] >> metis_tac[]
QED

(* Each step consumes one site from the original snapshot. *)
Theorem candidate_snapshot_fold_invariant:
  !sites G ist fns ist'.
    FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
      (G.ctx_functions,ist) sites = (fns,ist') /\
    inliner_shape_ok_at shape G /\ P G ist /\
    (!A j site fs k.
      inline_at_site reach callee site.inst_id A.ctx_functions j = (fs,k) /\
      inliner_shape_ok_at shape A /\ P A j /\
      MEM callee (reachable_ctx A).ctx_functions /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach ==>
      inliner_shape_ok_at shape (A with ctx_functions := fs) /\
      P (A with ctx_functions := fs) k) /\
    G.ctx_entry <> SOME callee.fn_name /\ MEM callee G.ctx_functions /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze G) nm)) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) sites) /\
    (!i. pending_invoke G callee.fn_name i <=> MEM i sites) ==>
    inliner_shape_ok_at shape (G with ctx_functions := fns) /\
    P (G with ctx_functions := fns) ist' /\
    ~fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) callee.fn_name /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) nm))
Proof
  Induct >> simp[FOLDL]
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      drule candidate_shape_index_facts >> strip_tac >>
      irule no_pending_invoke_unreachable >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `!i. pending_invoke G callee.fn_name i <=> i = site \/ MEM i sites` >>
  `pending_invoke G callee.fn_name site` by simp[] >>
  Cases_on `inline_at_site reach callee site.inst_id G.ctx_functions ist` >>
  rename1 `inline_at_site _ _ _ _ _ = (fs,st)` >> fs[] >>
  drule_all candidate_snapshot_step >> simp[] >> strip_tac >>
  qpat_assum `!A j site fs k. _ ==> inliner_shape_ok_at _ _ /\ _`
    (drule_all_then strip_assume_tac) >>
  first_x_assum (qspecl_then [`G with ctx_functions := fs`, `st`, `fns`, `ist'`] mp_tac) >>
  simp[] >> disch_then irule >>
  conj_tac >- (gen_tac >> simp[] >> metis_tac[MEM_MAP]) >>
  first_assum ACCEPT_TAC
QED

Triviality inline_nonentry_candidate_invariant_o2:
  lookup_function name C.ctx_functions = SOME callee /\
  C.ctx_entry <> SOME name /\
  inline_candidate C (fcg_analyze C) callee ist = (C',ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  R C ist /\
  (!A reach site j fs k.
    inline_at_site reach callee site A.ctx_functions j = (fs,k) /\
    inliner_shape_ok_at ShapeO2 A /\ inliner_site_fresh A j /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx A).ctx_functions /\
    MEM callee (reachable_ctx A).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach /\
    R A j ==>
    R (A with ctx_functions := fs) k) ==>
  inliner_shape_ok_at ShapeO2 C' /\ inliner_site_fresh C' ist' /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C').ctx_functions /\
  R C' ist' /\
  ~fcg_is_reachable (fcg_analyze C') name /\
  (!nm. nm <> name ==>
    (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze C') nm))
Proof
  strip_tac >>
  drule lookup_function_name >> strip_tac >>
  drule venomInstTheory.lookup_function_MEM >> strip_tac >>
  drule candidate_shape_index_facts >> strip_tac >>
  qpat_x_assum `inline_candidate _ _ _ _ = _` mp_tac >>
  simp[inline_candidate_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule (BETA_RULE (Q.INST [
    `shape` |-> `ShapeO2`,
    `P` |-> `\G ist. inliner_site_fresh G ist /\
      EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx G).ctx_functions /\
      R G ist`]
    candidate_snapshot_fold_invariant)) >>
  disch_then (qspec_then `R:venom_context -> inline_state -> bool` mp_tac) >>
  simp[snapshot_ids_distinct, pending_invoke_snapshot, GSYM fcg_is_reachable_def] >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all inline_at_site_shape_ok_o2 >> strip_tac >>
      drule_all inline_at_site_dalloca_single_writers >> simp[] >>
      metis_tac[]) >>
  simp[]
QED

Theorem inline_nonentry_candidate_shape_o2:
  lookup_function name C.ctx_functions = SOME callee /\
  C.ctx_entry <> SOME name /\
  inline_candidate C (fcg_analyze C) callee ist = (C',ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions ==>
  inliner_shape_ok_at ShapeO2 C' /\ inliner_site_fresh C' ist' /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C').ctx_functions /\
  ~fcg_is_reachable (fcg_analyze C') name /\
  (!nm. nm <> name ==>
    (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze C') nm))
Proof
  strip_tac >>
  drule_all (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [`R` |-> `\(A:venom_context) (j:inline_state). T`]
    inline_nonentry_candidate_invariant_o2))) >>
  simp[]
QED

Triviality function_inliner_round_invariant_o2:
  function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  R C ist /\
  (!A reach callee site j fs k.
    inline_at_site reach callee site A.ctx_functions j = (fs,k) /\
    inliner_shape_ok_at ShapeO2 A /\ inliner_site_fresh A j /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx A).ctx_functions /\
    MEM callee (reachable_ctx A).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach /\
    R A j ==>
    R (A with ctx_functions := fs) k) /\
  (!A name j.
    ctx_wf A /\ ~fcg_is_reachable (fcg_analyze A) name /\ R A j ==>
    R (remove_function name A) j) ==>
  inliner_shape_ok_at ShapeO2 C' /\ inliner_site_fresh C' ist' /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C').ctx_functions /\
  R C' ist'
Proof
  simp[function_inliner_round_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `select_inline_candidate C _ _ _ = SOME name` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >> gvs[] >>
  `C.ctx_entry <> SOME name` by
    (drule select_inline_candidate_snapshot >> strip_tac >>
     drule candidate_shape_index_facts >> strip_tac >>
     qpat_x_assum `fcg_get_call_sites _ _ <> []` mp_tac >>
     Cases_on `fcg_get_call_sites (fcg_analyze C) name` >> gvs[] >>
     metis_tac[pending_invoke_snapshot, pending_invoke_not_entry, MEM]) >>
  `!A reach site j fs k.
    inline_at_site reach callee site A.ctx_functions j = (fs,k) /\
    inliner_shape_ok_at ShapeO2 A /\ inliner_site_fresh A j /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx A).ctx_functions /\
    MEM callee (reachable_ctx A).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach /\
    R A j ==>
    R (A with ctx_functions := fs) k` by metis_tac[] >>
  drule_all inline_nonentry_candidate_invariant_o2 >>
  strip_tac >>
  drule_all remove_function_shape_transport_at >> strip_tac >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem function_inliner_round_shape_o2:
  function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions ==>
  inliner_shape_ok_at ShapeO2 C' /\ inliner_site_fresh C' ist' /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C').ctx_functions
Proof
  strip_tac >>
  drule_all (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [`R` |-> `\(A:venom_context) (j:inline_state). T`]
    function_inliner_round_invariant_o2))) >>
  simp[]
QED

Theorem function_inliner_loop_invariant:
  (!A walk j B next k.
    P A walk j /\ function_inliner_round A walk threshold j = SOME (B,next,k) ==>
    P B next k) ==>
  !n C walk ist. P C walk ist ==>
    ?walk' ist'. P (function_inliner_loop n C walk threshold ist) walk' ist'
Proof
  strip_tac >> Induct
  >- (simp[function_inliner_loop_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `function_inliner_round C walk threshold ist`
  >- (`function_inliner_loop (SUC n) C walk threshold ist = C` by
        simp[Once function_inliner_loop_def] >>
      asm_rewrite_tac[] >> qexistsl_tac [`walk`, `ist`] >> simp[]) >>
  PairCases_on `x` >>
  `function_inliner_loop (SUC n) C walk threshold ist =
   function_inliner_loop n x0 x1 threshold x2` by
    simp[Once function_inliner_loop_def] >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Triviality function_inliner_loop_invariant_o2:
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  R C ist /\
  (!A reach callee site j fs k.
    inline_at_site reach callee site A.ctx_functions j = (fs,k) /\
    inliner_shape_ok_at ShapeO2 A /\ inliner_site_fresh A j /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx A).ctx_functions /\
    MEM callee (reachable_ctx A).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach /\
    R A j ==>
    R (A with ctx_functions := fs) k) /\
  (!A name j.
    ctx_wf A /\ ~fcg_is_reachable (fcg_analyze A) name /\ R A j ==>
    R (remove_function name A) j) ==>
  inliner_shape_ok_at ShapeO2 (function_inliner_loop n C walk threshold ist) /\
  EVERY (icf_outputs_single_def {DALLOCA})
    (reachable_ctx (function_inliner_loop n C walk threshold ist)).ctx_functions /\
  ?j. R (function_inliner_loop n C walk threshold ist) j
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `P` |-> `\G w j. inliner_shape_ok_at ShapeO2 G /\ inliner_site_fresh G j /\
      EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx G).ctx_functions /\
      R G j`]
    function_inliner_loop_invariant)) >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all function_inliner_round_invariant_o2 >> simp[]) >>
  disch_then (qspecl_then [`n`, `C`, `walk`, `ist`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >> metis_tac[]
QED

Theorem function_inliner_loop_shape_o2:
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions ==>
  inliner_shape_ok_at ShapeO2 (function_inliner_loop n C walk threshold ist) /\
  EVERY (icf_outputs_single_def {DALLOCA})
    (reachable_ctx (function_inliner_loop n C walk threshold ist)).ctx_functions
Proof
  strip_tac >>
  drule_all (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [`R` |-> `\(A:venom_context) (j:inline_state). T`]
    function_inliner_loop_invariant_o2))) >>
  simp[]
QED

Theorem function_inliner_ctx_invariant_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions /\
  (!j. j.is_inline_count = 0 ==> R C j) /\
  (!A reach callee site j fs k.
    inline_at_site reach callee site A.ctx_functions j = (fs,k) /\
    inliner_shape_ok_at ShapeO2 A /\ inliner_site_fresh A j /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx A).ctx_functions /\
    MEM callee (reachable_ctx A).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach /\
    R A j ==>
    R (A with ctx_functions := fs) k) /\
  (!A name j.
    ctx_wf A /\ ~fcg_is_reachable (fcg_analyze A) name /\ R A j ==>
    R (remove_function name A) j) ==>
  inliner_shape_ok_at ShapeO2 (function_inliner_ctx threshold C) /\
  EVERY (icf_outputs_single_def {DALLOCA})
    (reachable_ctx (function_inliner_ctx threshold C)).ctx_functions /\
  ?j. R (function_inliner_ctx threshold C) j
Proof
  strip_tac >>
  simp[function_inliner_ctx_def] >> irule function_inliner_loop_invariant_o2 >>
  asm_simp_tac bool_ss [] >> conj_tac >- first_assum ACCEPT_TAC >>
  simp[inliner_site_fresh_def, inliner_initial_id_bound] >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem function_inliner_ctx_reachable_invariant_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions /\
  R (reachable_ctx C) /\
  (!A reach callee site j fs k.
    inline_at_site reach callee site A.ctx_functions j = (fs,k) /\
    inliner_shape_ok_at ShapeO2 A /\ inliner_site_fresh A j /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx A).ctx_functions /\
    MEM callee (reachable_ctx A).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) reach /\
    R (reachable_ctx A) ==>
    R (reachable_ctx (A with ctx_functions := fs))) ==>
  inliner_shape_ok_at ShapeO2 (function_inliner_ctx threshold C) /\
  EVERY (icf_outputs_single_def {DALLOCA})
    (reachable_ctx (function_inliner_ctx threshold C)).ctx_functions /\
  R (reachable_ctx (function_inliner_ctx threshold C))
Proof
  strip_tac >>
  rename1 `P (reachable_ctx C)` >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\A (j:inline_state). P (reachable_ctx A)`]
    function_inliner_ctx_invariant_o2)) >>
  simp[] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >> drule_all reachable_ctx_remove_function >> simp[]) >>
  simp[]
QED

Theorem function_inliner_ctx_shape_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions ==>
  inliner_shape_ok_at ShapeO2 (function_inliner_ctx threshold C) /\
  EVERY (icf_outputs_single_def {DALLOCA})
    (reachable_ctx (function_inliner_ctx threshold C)).ctx_functions
Proof
  strip_tac >>
  drule_all (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [`R` |-> `\A:venom_context. T`]
    function_inliner_ctx_reachable_invariant_o2))) >>
  simp[]
QED

Theorem function_inliner_ctx_first_repeat_preds_bounded:
  !C threshold.
    inliner_shape_ok_at ShapeO2 C /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
    EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
      (reachable_ctx C).ctx_functions /\
    EVERY fn_first_repeat_preds_bounded C.ctx_functions ==>
    EVERY fn_first_repeat_preds_bounded (function_inliner_ctx threshold C).ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`R` |-> `\A (j:inline_state). EVERY fn_first_repeat_preds_bounded A.ctx_functions`]
    function_inliner_ctx_invariant_o2)) >>
  asm_simp_tac bool_ss [] >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >> simp[EVERY_MEM] >> gen_tac >> strip_tac >>
          drule_all inline_at_site_function_origin >> strip_tac
          >- fs[EVERY_MEM] >>
          `MEM src (reachable_ctx A).ctx_functions` by
            (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
          `fn_first_repeat_preds_bounded src /\ fn_first_repeat_preds_bounded callee` by
            fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
          drule_all inline_one_site_first_repeat_preds_bounded >> simp[])
      >> simp[remove_function_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  simp[]
QED
