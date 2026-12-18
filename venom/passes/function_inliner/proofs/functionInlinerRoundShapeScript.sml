Theory functionInlinerRoundShape
Ancestors
  o2FunctionInlinerContract functionInlinerOrigin
  fcgReachableContext functionInlinerRemovalShape
  functionInlinerFirstSplice functionInlinerDallocaClone functionInlinerDallocaFold
  functionInlinerCandidateMask functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline unitShapeDefs fcgDefs venomWf venomState list
  functionInlinerSiteShape functionInlinerSitePtr functionInlinerSnapshotScan
  functionInlinerSnapshotCalls functionInlinerSnapshotGraph o1FnScheduleDecompHelpers
  fcgAnalysisProps venomInst venomFnInstsProofs fmpAnalysisProps relation ctxLookupAgreeHelpers

Theorem candidate_shape_index_facts_at[local]:
  inliner_shape_ok_at shape G ==>
  ctx_wf G /\ ctx_inst_ids_distinct G /\
  (!fn. MEM fn G.ctx_functions ==> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)))
Proof
  strip_tac >> conj_tac
  >- metis_tac[inliner_shape_ctx_wf_at] >>
  Cases_on `shape` >> fs[inliner_shape_ok_def, inliner_shape_ok_at_def] >>
  rpt strip_tac >> irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
  metis_tac[EVERY_MEM, wf_function_def]
QED

Theorem pending_invoke_snapshot[local]:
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

Theorem snapshot_ids_distinct[local]:
  ctx_wf G /\ ctx_inst_ids_distinct G ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (fcg_get_call_sites (fcg_analyze G) k))
Proof
  strip_tac >> irule ALL_DISTINCT_MAP_INJ >>
  simp[fcg_analyze_call_sites_distinct, GSYM pending_invoke_snapshot] >>
  simp[pending_invoke_def, reachable_ctx_def, MEM_FILTER] >>
  metis_tac[source_instruction_unique]
QED

Theorem pending_invoke_not_entry_at[local]:
  inliner_shape_ok_at shape G /\ pending_invoke G k i ==> G.ctx_entry <> SOME k
Proof
  simp[pending_invoke_def] >> strip_tac >>
  metis_tac[inliner_reachable_invoke_not_entry_at]
QED

Theorem no_pending_invoke_unreachable[local]:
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

(* A pending call supplies a reachable callee, even at the last site. *)
Theorem candidate_pending_inputs_at[local]:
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
  `ctx_wf G` by metis_tac[candidate_shape_index_facts_at] >>
  `MEM callee.fn_name (ctx_fn_names G)` by
    (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `fcg_is_reachable (fcg_analyze G) callee.fn_name` by
    metis_tac[reachable_ctx_call_target] >>
  `fn.fn_name <> callee.fn_name` by
    metis_tac[inliner_reachable_call_target_not_self_at] >>
  fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[]
QED

Theorem candidate_snapshot_step_at[local]:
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
  drule_all candidate_pending_inputs_at >> strip_tac >>
  drule candidate_shape_index_facts_at >> strip_tac >>
  drule_all inline_at_site_snapshot_hit >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller))` by metis_tac[] >>
  drule_all inline_one_site_snapshot_calls_at >> strip_tac >>
  drule_all inline_at_site_snapshot_transport_at >>
  simp[pending_invoke_def] >> metis_tac[]
QED

(* The callee itself need not stay reachable once the suffix is empty. *)
Theorem candidate_snapshot_fold_shape_at[local]:
  !P W sites G ist fns ist'.
    FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
      (G.ctx_functions,ist) sites = (fns,ist') /\
    inliner_shape_ok_at shape G /\ inliner_site_fresh G ist /\ fmp_free_ctx G /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx G).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) G.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx G) /\
    G.ctx_entry <> SOME callee.fn_name /\ MEM callee G.ctx_functions /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze G) nm)) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) sites) /\
    (!i. pending_invoke G callee.fn_name i <=> MEM i sites) ==>
    inliner_shape_ok_at shape (G with ctx_functions := fns) /\ ctx_wf (G with ctx_functions := fns) /\ inliner_site_fresh (G with ctx_functions := fns) ist' /\
    fmp_free_ctx (G with ctx_functions := fns) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx (G with ctx_functions := fns)).ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) (G with ctx_functions := fns).ctx_functions /\
    inline_ptr_ok P W (reachable_ctx (G with ctx_functions := fns)) /\
    ~fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) callee.fn_name /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) nm))
Proof
  ntac 2 gen_tac >> Induct >> simp[FOLDL]
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      drule candidate_shape_index_facts_at >> strip_tac >>
      simp[] >> irule no_pending_invoke_unreachable >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `!i. pending_invoke G callee.fn_name i <=> i = site \/ MEM i sites` >>
  rename1 `inline_ptr_ok P writes (reachable_ctx G)` >>
  `pending_invoke G callee.fn_name site` by simp[] >>
  Cases_on `inline_at_site reach callee site.inst_id G.ctx_functions ist` >>
  rename1 `inline_at_site _ _ _ _ _ = (fs,st)` >> fs[] >>
  drule_all candidate_snapshot_step_at >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `G`, `site_id` |-> `site.inst_id`,
    `fns` |-> `fs`, `ist'` |-> `st`]
    (Q.SPECL [`P:string -> num set`,`writes:string -> num set`] inline_at_site_ptr_ok_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `EVERY (fn_ptr_ok P) fs` by fs[EVERY_MEM] >>
  drule_all inline_at_site_shape_ok_at >> strip_tac >>
  first_x_assum (qspecl_then [`G with ctx_functions := fs`, `st`, `fns`, `ist'`] mp_tac) >>
  simp[] >> disch_then irule >>
  gen_tac >> simp[] >> metis_tac[MEM_MAP]
QED

Theorem select_inline_candidate_not_entry_at:
  select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
  inliner_shape_ok_at shape C ==>
  C.ctx_entry <> SOME name
Proof
  strip_tac >>
  drule candidate_shape_index_facts_at >> strip_tac >>
  drule select_inline_candidate_snapshot >> strip_tac >>
  qpat_x_assum `fcg_get_call_sites _ _ <> []` mp_tac >>
  Cases_on `fcg_get_call_sites (fcg_analyze C) name` >> gvs[] >>
  metis_tac[pending_invoke_snapshot, pending_invoke_not_entry_at, MEM]
QED

Theorem select_inline_candidate_not_entry:
  select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
  inliner_shape_ok C ==>
  C.ctx_entry <> SOME name
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] select_inline_candidate_not_entry_at))
QED

(* Inlining any non-entry callee preserves the rest of the reachable graph's
   vertex set, independently of the order or threshold used to select it. *)
Theorem inline_nonentry_candidate_shape_at:
  !C ist name callee C' ist' P W.
    lookup_function name C.ctx_functions = SOME callee /\
    C.ctx_entry <> SOME name /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok_at shape C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\ fmp_free_ctx C' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    ~fcg_is_reachable (fcg_analyze C') name /\
    (!nm. nm <> name ==>
      (fcg_is_reachable (fcg_analyze C) nm <=>
       fcg_is_reachable (fcg_analyze C') nm))
Proof
  rpt gen_tac >> strip_tac >>
  drule lookup_function_name >> strip_tac >>
  drule venomInstTheory.lookup_function_MEM >> strip_tac >>
  drule candidate_shape_index_facts_at >> strip_tac >>
  qpat_x_assum `inline_candidate _ _ _ _ = _` mp_tac >>
  simp[inline_candidate_def] >> pairarg_tac >> simp[] >> strip_tac >>
  gvs[] >> rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  drule candidate_snapshot_fold_shape_at >>
  disch_then (qspecl_then [`shape`, `P`, `writes`] mp_tac) >>
  simp[snapshot_ids_distinct, pending_invoke_snapshot, fcg_is_reachable_def]
QED

Theorem inline_nonentry_candidate_shape:
  !C ist name callee C' ist' P W.
    lookup_function name C.ctx_functions = SOME callee /\
    C.ctx_entry <> SOME name /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\ fmp_free_ctx C' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    ~fcg_is_reachable (fcg_analyze C') name /\
    (!nm. nm <> name ==>
      (fcg_is_reachable (fcg_analyze C) nm <=>
       fcg_is_reachable (fcg_analyze C') nm))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_nonentry_candidate_shape_at))
QED

Theorem inline_candidate_shape_at:
  !C walk threshold ist name callee C' ist' P W.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok_at shape C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\ fmp_free_ctx C' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    ~fcg_is_reachable (fcg_analyze C') name
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac select_inline_candidate_not_entry_at >>
  drule_all_then strip_assume_tac inline_nonentry_candidate_shape_at >> simp[]
QED

Theorem inline_candidate_shape:
  !C walk threshold ist name callee C' ist' P W.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\ fmp_free_ctx C' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    ~fcg_is_reachable (fcg_analyze C') name
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_candidate_shape_at))
QED

Theorem function_inliner_round_has_dalloca_at:
  !C walk threshold ist name callee C' ist'.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok_at shape C /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    ctx_has_dalloca C' ==>
    ctx_has_dalloca (remove_function name C')
Proof
  rpt gen_tac >> strip_tac >> drule_all selected_candidate_first_splice_at >>
  disch_then (qspec_then `ist` strip_assume_tac) >>
  `callee.fn_name = name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  Cases_on `FOLDL
    (\(fns,s) i. inline_at_site (fcg_analyze C).fcg_reachable callee i.inst_id fns s)
    (C.ctx_functions,ist) (fcg_get_call_sites (fcg_analyze C) callee.fn_name)` >>
  rename1 `FOLDL _ _ _ = (fns,out_st)` >>
  qpat_x_assum `inline_candidate _ _ _ _ = _` mp_tac >>
  simp[inline_candidate_def] >> strip_tac >>
  Cases_on `EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee)`
  >- (drule_all inline_one_site_copies_dalloca >> strip_tac >>
      `ctx_has_dalloca (remove_function callee.fn_name
                         (C with ctx_functions := mid))` by
        (simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
         qexists_tac `caller'` >> simp[GSYM EXISTS_MEM]) >>
      `FOLDL
         (\(fns,s) i. inline_at_site (fcg_analyze C).fcg_reachable callee i.inst_id fns s)
         ((C with ctx_functions := mid).ctx_functions,st) sites = (fns,out_st)` by
        (qpat_x_assum `FOLDL _ _ _ = _` mp_tac >> simp[pairTheory.UNCURRY]) >>
      drule inline_site_fold_dalloca_witness >>
      disch_then (mp_tac o CONJUNCT1) >> simp[]) >>
  drule inline_site_fold_dalloca_witness >>
  disch_then (mp_tac o CONJUNCT2) >> impl_tac
  >- (simp[] >> `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
        metis_tac[inliner_shape_context_functions_at] >>
      rpt strip_tac >> drule_all venomInstPropsTheory.lookup_function_self >> simp[]) >>
  strip_tac >>
  qpat_x_assum `C with ctx_functions := fns = C'` (SUBST_ALL_TAC o SYM) >>
  fs[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
  qexists_tac `fn` >> simp[] >> reverse conj_tac
  >- (qexists_tac `inst` >> simp[]) >>
  strip_tac >>
  `fn = callee` by
    (qpat_assum `!fn. MEM fn fns /\ _ ==> _` (qspec_then `fn` mp_tac) >> simp[]) >>
  qpat_x_assum `EVERY _ (fn_insts callee)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `inst` mp_tac) >> fs[]
QED

Theorem function_inliner_round_has_dalloca:
  !C walk threshold ist name callee C' ist'.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok C /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    ctx_has_dalloca C' ==>
    ctx_has_dalloca (remove_function name C')
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] function_inliner_round_has_dalloca_at))
QED
