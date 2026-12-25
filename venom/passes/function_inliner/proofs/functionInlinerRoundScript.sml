Theory functionInlinerRound
Ancestors
  functionInlinerSiteCorrect functionInlinerSiteFit functionInlinerSiteInv
  functionInlinerSiteGuard functionInlinerRemovalAgree ctxLookupAgree
  functionInlinerRemovalShape functionInlinerGuardedAgree lowerDloadDefs
  functionInlinerFirstSplice functionInlinerDallocaClone functionInlinerDallocaFold
  functionInlinerCandidateFold functionInlinerCandidateMask
  functionInlinerContract o2FunctionInlinerContract functionInlinerDefs o1PassContract
  ptrDiscipline unitShapeDefs fcgDefs venomExecSemantics venomWf venomState list
  functionInlinerSiteShape functionInlinerSitePtr functionInlinerSnapshotScan
  functionInlinerSnapshotCalls functionInlinerSnapshotGraph
  o1FnScheduleDecompHelpers
  fcgAnalysisProps venomInst venomFnInstsProofs fmpAnalysisProps relation
  ctxLookupAgreeHelpers
  functionInlinerCandidateTransport functionInlinerResultTransport
  o2FunctionInlinerContract functionInlinerOrigin functionInlinerRestoreContract o2PtrRowBase

Theorem candidate_shape_index_facts:
  inliner_shape_ok_at shape G ==>
  ctx_wf G /\ ctx_inst_ids_distinct G /\
  (!fn. MEM fn G.ctx_functions ==> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)))
Proof
  strip_tac >> conj_tac
  >- metis_tac[functionInlinerOriginTheory.inliner_shape_ctx_wf_at] >>
  Cases_on `shape` >>
  fs[inliner_shape_ok_def, o2FunctionInlinerContractTheory.inliner_shape_ok_at_def] >>
  rpt strip_tac >> irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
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

Theorem pending_invoke_not_entry[local]:
  inliner_shape_ok G /\ pending_invoke G k i ==> G.ctx_entry <> SOME k
Proof
  simp[pending_invoke_def] >> strip_tac >>
  `(reachable_ctx G).ctx_entry = G.ctx_entry` by simp[reachable_ctx_def] >>
  fs[inliner_shape_ok_def] >> metis_tac[]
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

(* A pending call supplies a reachable callee, even at the last site. *)
Theorem candidate_pending_inputs_at:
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

Theorem candidate_snapshot_step_at:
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
  drule candidate_shape_index_facts >> strip_tac >>
  drule_all inline_at_site_snapshot_hit >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller))` by metis_tac[] >>
  drule_all inline_one_site_snapshot_calls_at >> strip_tac >>
  drule_all inline_at_site_snapshot_transport_at >>
  simp[pending_invoke_def] >> metis_tac[]
QED

(* The callee itself need not stay reachable once the suffix is empty. *)
Theorem candidate_snapshot_fold_shape[local]:
  !P W sites G ist fns ist'.
    FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
      (G.ctx_functions,ist) sites = (fns,ist') /\
    inliner_shape_ok G /\ inliner_site_fresh G ist /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx G).ctx_functions /\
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
    inliner_shape_ok (G with ctx_functions := fns) /\ ctx_wf (G with ctx_functions := fns) /\ inliner_site_fresh (G with ctx_functions := fns) ist' /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx (G with ctx_functions := fns)).ctx_functions /\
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
      drule (Q.INST [`shape` |-> `ShapeO1`] candidate_shape_index_facts
        |> REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]) >> strip_tac >>
      simp[] >> irule no_pending_invoke_unreachable >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `!i. pending_invoke G callee.fn_name i <=> i = site \/ MEM i sites` >>
  rename1 `inline_ptr_ok P writes (reachable_ctx G)` >>
  `pending_invoke G callee.fn_name site` by simp[] >>
  Cases_on `inline_at_site reach callee site.inst_id G.ctx_functions ist` >>
  rename1 `inline_at_site _ _ _ _ _ = (fs,st)` >> fs[] >>
  drule_all (Q.INST [`shape` |-> `ShapeO1`] candidate_snapshot_step_at
    |> REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]) >> simp[] >> strip_tac >>
  qspecl_then [`P`, `writes`] (drule_all_then strip_assume_tac) inline_at_site_ptr_ok >>
  `EVERY (fn_ptr_ok P) fs` by fs[EVERY_MEM] >>
  drule_all_then assume_tac inline_at_site_reachable_no_setfmp >>
  drule_all inline_at_site_shape_ok >> strip_tac >>
  first_x_assum (qspecl_then [`G with ctx_functions := fs`, `st`, `fns`, `ist'`] mp_tac) >>
  simp[] >> disch_then irule >>
  gen_tac >> simp[] >> metis_tac[MEM_MAP]
QED

Theorem select_inline_candidate_not_entry:
  select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
  inliner_shape_ok C ==>
  C.ctx_entry <> SOME name
Proof
  strip_tac >>
  drule (Q.INST [`shape` |-> `ShapeO1`] candidate_shape_index_facts
    |> REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]) >> strip_tac >>
  drule select_inline_candidate_snapshot >> strip_tac >>
  qpat_x_assum `fcg_get_call_sites _ _ <> []` mp_tac >>
  Cases_on `fcg_get_call_sites (fcg_analyze C) name` >> gvs[] >>
  metis_tac[pending_invoke_snapshot, pending_invoke_not_entry, MEM]
QED

(* Inlining any non-entry callee preserves the rest of the reachable graph's
   vertex set, independently of the order or threshold used to select it. *)
Theorem inline_nonentry_candidate_shape:
  !C ist name callee C' ist' P W.
    lookup_function name C.ctx_functions = SOME callee /\
    C.ctx_entry <> SOME name /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C').ctx_functions /\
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
  drule (Q.INST [`shape` |-> `ShapeO1`] candidate_shape_index_facts
    |> REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]) >> strip_tac >>
  qpat_x_assum `inline_candidate _ _ _ _ = _` mp_tac >>
  simp[inline_candidate_def] >> pairarg_tac >> simp[] >> strip_tac >>
  gvs[] >> rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  drule candidate_snapshot_fold_shape >>
  disch_then (qspecl_then [`P`, `writes`] mp_tac) >>
  simp[snapshot_ids_distinct, pending_invoke_snapshot, fcg_is_reachable_def]
QED

Theorem inline_candidate_shape:
  !C walk threshold ist name callee C' ist' P W.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    ~fcg_is_reachable (fcg_analyze C') name
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac select_inline_candidate_not_entry >>
  drule_all_then strip_assume_tac inline_nonentry_candidate_shape >> simp[]
QED

Theorem inline_candidate_guarded_inv:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D C' vs ist'
Proof
  rpt gen_tac >> simp[inline_candidate_def] >> pairarg_tac >>
  rpt strip_tac >> gvs[] >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inliner_reachable_callee_lookup >> strip_tac >>
  `!nm. MEM nm (fcg_analyze C).fcg_reachable <=>
         fcg_is_reachable (fcg_analyze C) nm` by simp[fcg_is_reachable_def] >>
  irule (CONJUNCT1 (SIMP_RULE (srw_ss()) [LET_THM, IMP_CONJ_THM]
    (Q.INST [`R` |-> `\a j b k. T`] (SPEC_ALL inliner_snapshot_fold_rule)))) >>
  metis_tac[]
QED

Theorem inline_candidate_correct:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`D`, `vs`, `callee`,
    `\A B. ctx_sim D A B vs vs /\
      (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
        ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
                  t.vs_returndata = s.vs_returndata)`]
    (mp_tac o BETA_RULE) inline_candidate_guarded_transport >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      qspecl_then [`D`, `vs`] mp_tac
        (SIMP_RULE pure_ss [LET_THM, BETA_THM] inliner_result_transport_laws) >>
      asm_rewrite_tac[] >> strip_tac >>
      conj_tac
      >- (rpt gen_tac >> disch_tac >>
          `inliner_shape_ok A` by fs[inliner_guarded_site_inv_def] >>
          qpat_assum `!a. inliner_shape_ok a ==> _` (drule_then ACCEPT_TAC)) >>
      conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
      rpt gen_tac >> strip_tac >>
      `EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm)
         (fcg_analyze A).fcg_reachable` by simp[EVERY_MEM, fcg_is_reachable_def] >>
      drule_all inline_site_correct >> strip_tac >>
      conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then drule_all >> strip_tac >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem remove_function_fits:
  !C vs name.
    ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    (inlined_dallocas_fit vs (remove_function name C) <=> inlined_dallocas_fit vs C) /\
    ((ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
     (inliner_headroom_ok vs (remove_function name C) <=> inliner_headroom_ok vs C)) /\
    ((ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
     (inlined_frames_fit vs (remove_function name C) <=> inlined_frames_fit vs C))
Proof
  rpt gen_tac >> strip_tac >> drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  `!fn inst s. raw_reachable vs (remove_function name C) fn inst s <=>
                raw_reachable vs C fn inst s` by
    metis_tac[raw_reachable_ctx_agree, ctx_agree_sym] >>
  conj_tac >- simp[inlined_dallocas_fit_def] >>
  PURE_REWRITE_TAC [GSYM IMP_CONJ_THM] >> strip_tac >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `(!n. C.ctx_entry = SOME n ==> R n)` by metis_tac[] >>
  `(inliner_headroom_ok vs (remove_function name C) <=> inliner_headroom_ok vs C)` by
    (simp[inliner_headroom_ok_def] >>
     eq_tac >> strip_tac >> irule mem_inv_ctx_agree
     >- (qexistsl_tac [`R`, `remove_function name C`] >>
         fs[inliner_headroom_at_def, ctx_agree_sym]) >>
     qexistsl_tac [`R`, `C`] >> fs[inliner_headroom_at_def]) >>
  simp[inlined_frames_fit_def]
QED

val remove_function_shape_agree_tac =
  drule_all remove_function_shape_transport >> strip_tac >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def];

Theorem remove_function_guarded_inv:
  !D C vs ist name.
    inliner_guarded_site_inv D C vs ist /\
    ~fcg_is_reachable (fcg_analyze C) name /\
    (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
    inliner_guarded_site_inv D (remove_function name C) vs ist
Proof
  rpt gen_tac >> strip_tac >> fs[inliner_guarded_site_inv_def] >>
  remove_function_shape_agree_tac >>
  `!stk PG G tn fn inst s.
     guarded_frame_reachable vs (remove_function name C) stk PG G tn fn inst s ==>
     guarded_frame_reachable vs C stk PG G tn fn inst s /\
     (!fuel. active_inst fn inst s ==>
      step_inst fuel (remove_function name C) inst s = step_inst fuel C inst s)` by
    (rpt gen_tac >> strip_tac >>
     drule_all guarded_frame_reachable_ctx_agree_back >> simp[]) >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `!s. inliner_headroom_at (remove_function name C) s <=> inliner_headroom_at C s` by
    simp[inliner_headroom_at_def] >>
  `!stk PG G tn fn inst s.
     inliner_checked_reachable vs (remove_function name C) stk PG G tn fn inst s ==>
     inliner_checked_reachable vs C stk PG G tn fn inst s /\
     (!fuel. active_inst fn inst s ==>
      step_inst fuel (remove_function name C) inst s = step_inst fuel C inst s)` by
    (rpt gen_tac >> strip_tac >>
     drule_all inliner_checked_reachable_ctx_agree_back >> simp[]) >>
  `(remove_function name C).ctx_global_reserved = C.ctx_global_reserved` by
    simp[remove_function_def] >>
  simp[inliner_guarded_site_inv_def] >> rpt conj_tac
  >- (qexistsl_tac [`fn`, `lbl`] >> simp[] >>
      fs[ctx_agree_def] >> metis_tac[])
  >- simp[remove_function_def, EVERY_FILTER_IMP]
  >- (qexists_tac `lo` >> conj_tac
      >- fs[fixed_region_reserved_def] >>
      fs[inliner_guarded_access_def] >> rpt gen_tac >> strip_tac >>
      qpat_assum `!a b c d e i t. guarded_frame_reachable vs (remove_function name C) a b c d e i t ==> _`
        (drule_then strip_assume_tac) >>
      qpat_assum `!a b c d e i t. guarded_frame_reachable vs C a b c d e i t ==> allocas_from lo t /\ _`
        (drule_then strip_assume_tac) >>
      simp[] >> strip_tac >>
      qpat_assum `!a b c d e i t. inliner_checked_reachable vs (remove_function name C) a b c d e i t ==> _`
        (drule_then strip_assume_tac) >>
      metis_tac[])
  >- (qpat_x_assum `inliner_guarded_taint D C vs` mp_tac >>
      simp[inliner_guarded_taint_def] >> strip_tac >> conj_tac
      >- (rpt gen_tac >> strip_tac >>
          first_assum (drule_then strip_assume_tac) >> metis_tac[]) >>
      rpt gen_tac >> simp[inliner_guarded_final_taint_def] >> strip_tac >>
      first_assum (drule_then strip_assume_tac) >>
      qpat_x_assum `!t tt ret. inliner_guarded_final_taint vs C t tt ret ==> _`
        (mp_tac o REWRITE_RULE [inliner_guarded_final_taint_def]) >> metis_tac[])
  >- fs[fmp_free_ctx_def, remove_function_def, EVERY_FILTER_IMP]
  >- (rpt gen_tac >> strip_tac >> first_assum (drule_then strip_assume_tac) >>
      fs[dload_offset_ok_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> first_assum (drule_then strip_assume_tac) >>
      fs[dload_offset_ok_def] >> metis_tac[])
  >> qexistsl_tac [`P`, `W'`] >> simp[remove_function_def, EVERY_FILTER_IMP]
QED

Theorem remove_function_correct:
  !D C vs ist name.
    inliner_site_inv D C vs ist /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    inliner_site_inv D (remove_function name C) vs ist /\
    (!fuel. run_context fuel (remove_function name C) vs = run_context fuel C vs)
Proof
  rpt gen_tac >> strip_tac >> fs[inliner_site_inv_def] >>
  remove_function_shape_agree_tac >>
  `(remove_function name C).ctx_global_reserved = C.ctx_global_reserved` by
    simp[remove_function_def] >>
  `!fn. MEM fn (remove_function name C).ctx_functions ==> MEM fn C.ctx_functions` by
    simp[remove_function_def, MEM_FILTER] >>
  reverse conj_tac
  >- (gen_tac >> sym_tac >> irule run_context_ctx_agree >> metis_tac[]) >>
  simp[inliner_site_inv_def] >> rpt conj_tac
  >- (irule mem_inv_ctx_agree >> metis_tac[unitMemInvTheory.raw_mem_ok_def])
  >- (irule mem_inv_ctx_agree >> qexistsl_tac [`R`, `C`] >> simp[])
  >- simp[remove_function_def, EVERY_FILTER_IMP]
  >- (qexists_tac `lo` >> rpt conj_tac
      >- fs[fixed_region_reserved_def]
      >- (irule ptrDisciplineAgreeTheory.ptr_discipline_ctx_agree >> metis_tac[]) >>
      fs[inliner_uncut_rfp_checked_def] >>
      rpt gen_tac >> strip_tac >>
      drule_all ptrDisciplineAgreeTheory.frame_reachable_while_ctx_agree_back >>
      strip_tac >> metis_tac[])
  >- (irule ptrDisciplineAgreeTheory.taint_within_ctx_agree >> metis_tac[])
  >- fs[fmp_free_ctx_def, remove_function_def, EVERY_FILTER_IMP]
  >- (irule mem_inv_ctx_agree >> metis_tac[dload_offset_ok_def])
  >> qexistsl_tac [`P`, `W'`] >> simp[remove_function_def, EVERY_FILTER_IMP]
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
  rpt gen_tac >> strip_tac >> drule_all selected_candidate_first_splice >>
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
        metis_tac[inliner_shape_distinct_fn_names] >>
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

(* The round's deletion consumes the pre-removal facts, while the
   next round starts with reachability in the filtered context. *)
Theorem inliner_round_success_boundary:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    ?name callee A.
      select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
      lookup_function name C.ctx_functions = SOME callee /\
      MEM callee (reachable_ctx C).ctx_functions /\
      inline_candidate C (fcg_analyze C) callee ist = (A,ist') /\
      C' = remove_function name A /\
      ctx_wf A /\ ~fcg_is_reachable (fcg_analyze A) name /\
      (ctx_has_dalloca A ==> ctx_has_dalloca C') /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk'
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  fs[function_inliner_round_def] >>
  rename1 `select_inline_candidate _ _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> gvs[] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >> gvs[] >>
  rename1 `inline_candidate C (fcg_analyze C) callee ist = (A,ist')` >>
  `callee.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `fcg_is_reachable (fcg_analyze C) name` by
    (fs[EVERY_MEM] >> metis_tac[select_inline_candidate_snapshot]) >>
  `MEM callee (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  qpat_assum `inliner_guarded_site_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inliner_guarded_site_inv_def]) >>
  drule_all inline_candidate_shape >> strip_tac >>
  `(ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A))` by
    metis_tac[function_inliner_round_has_dalloca] >>
  `!nm. nm <> name /\ fcg_is_reachable (fcg_analyze C) nm ==>
        fcg_is_reachable (fcg_analyze A) nm` by
    (drule_all inliner_reachable_callee_lookup >> strip_tac >>
     qpat_x_assum `inline_candidate C _ callee ist = _` mp_tac >>
     simp[inline_candidate_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
     `!nm. nm <> callee.fn_name ==>
           (fcg_is_reachable (fcg_analyze C) nm <=>
            fcg_is_reachable (fcg_analyze (C with ctx_functions := fns')) nm)` by
       (gen_tac >> disch_tac >>
        irule (CONJUNCT2 (SIMP_RULE (srw_ss()) [LET_THM, IMP_CONJ_THM]
         (Q.INST [`R` |-> `\a j b k. T`] (SPEC_ALL inliner_snapshot_fold_rule)))) >>
        simp[fcg_is_reachable_def] >> metis_tac[]) >>
     metis_tac[]) >>
  simp[EVERY_MEM, MEM_FILTER] >>
  metis_tac[EVERY_MEM, remove_function_reachable_names]
QED

Theorem function_inliner_round_correct:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> strip_tac >>
  drule_all inliner_round_success_boundary >> strip_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qpat_x_assum `C' = remove_function _ _` SUBST_ALL_TAC >>
  drule_all remove_function_fits >> strip_tac >>
  `inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\
   inliner_headroom_ok vs A` by metis_tac[] >>
  drule_all inline_candidate_correct >> strip_tac >>
  drule_all remove_function_correct >> strip_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- (simp[ctx_sim_def] >> fs[ctx_sim_def]) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  asm_rewrite_tac[] >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem function_inliner_round_guarded_inv:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inliner_guarded_site_inv D C' vs ist'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all inliner_round_success_boundary >> strip_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  drule_all inline_candidate_guarded_inv >> strip_tac >>
  gvs[] >> irule remove_function_guarded_inv >> simp[]
QED

Theorem pending_invoke_not_entry_at[local]:
  inliner_shape_ok_at shape G /\ pending_invoke G k i ==> G.ctx_entry <> SOME k
Proof
  simp[pending_invoke_def] >> strip_tac >>
  metis_tac[inliner_reachable_invoke_not_entry_at]
QED

Triviality inline_at_site_shape_ok_at:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  EVERY (fn_ptr_ok P) fns ==>
  inliner_shape_ok_at shape (C with ctx_functions := fns) /\
  inliner_site_fresh (C with ctx_functions := fns) ist' /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  Cases_on `shape`
  >- (rewrite_tac[inliner_shape_ok_at_o1] >> ACCEPT_TAC inline_at_site_shape_ok) >>
  strip_tac >>
  `EVERY (\fn. ptr_defs_ok P fn /\ phi_ptr_ok P fn) fns` by
    (fs[EVERY_MEM] >> metis_tac[fn_ptr_ok_ptr_defs_ok, fn_ptr_ok_def]) >>
  drule_all inline_at_site_o2_shape_ok >> simp[]
QED

val restore_site_preservation = ``
  !G caller callee site ist out st.
    inliner_shape_ok_at shape G /\ inliner_site_fresh G ist /\
    MEM caller (reachable_ctx G).ctx_functions /\
    MEM callee (reachable_ctx G).ctx_functions /\
    inl_restore_discipline caller /\ inl_restore_discipline callee /\
    inline_one_site caller callee site ist = SOME (out,st) ==>
    inl_restore_discipline out
``;

Triviality inline_at_site_restore_from_site:
  ^restore_site_preservation /\
  inline_at_site reach callee site_id G.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape G /\ inliner_site_fresh G ist /\
  MEM callee (reachable_ctx G).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze G) nm) reach /\
  EVERY inl_restore_discipline G.ctx_functions ==>
  EVERY inl_restore_discipline fns
Proof
  strip_tac >> drule inline_at_site_split >> strip_tac
  >- asm_rewrite_tac[] >>
  `MEM caller (reachable_ctx G).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `inl_restore_discipline caller /\ inl_restore_discipline callee` by
    fs[reachable_ctx_def, MEM_FILTER, EVERY_APPEND, EVERY_MEM] >>
  first_x_assum (qspecl_then [`G`, `caller`, `callee`, `site_id`, `ist`, `caller'`, `ist'`] mp_tac) >>
  fs[EVERY_APPEND]
QED

(* The callee itself need not stay reachable once the suffix is empty. *)
Theorem candidate_snapshot_fold_shape_at[local]:
  (keep_restore ==> ^restore_site_preservation) ==>
  !reach callee scoped P W sites G ist fns ist'.
    FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
      (G.ctx_functions,ist) sites = (fns,ist') /\
    inliner_shape_ok_at shape G /\ inliner_site_fresh G ist /\
    (if scoped then fmp_free_ctx G else
       shape = ShapeO1 /\
       EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
         (reachable_ctx G).ctx_functions) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx G).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) G.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx G) /\
    (keep_restore ==> EVERY inl_restore_discipline G.ctx_functions) /\
    G.ctx_entry <> SOME callee.fn_name /\ MEM callee G.ctx_functions /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze G) nm)) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) sites) /\
    (!i. pending_invoke G callee.fn_name i <=> MEM i sites) ==>
    inliner_shape_ok_at shape (G with ctx_functions := fns) /\ ctx_wf (G with ctx_functions := fns) /\ inliner_site_fresh (G with ctx_functions := fns) ist' /\
    (if scoped then fmp_free_ctx (G with ctx_functions := fns) else
       shape = ShapeO1 /\
       EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
         (reachable_ctx (G with ctx_functions := fns)).ctx_functions) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx (G with ctx_functions := fns)).ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) (G with ctx_functions := fns).ctx_functions /\
    inline_ptr_ok P W (reachable_ctx (G with ctx_functions := fns)) /\
    (keep_restore ==> EVERY inl_restore_discipline fns) /\
    ~fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) callee.fn_name /\
    (!nm. nm <> callee.fn_name ==>
          (MEM nm reach <=> fcg_is_reachable (fcg_analyze (G with ctx_functions := fns)) nm))
Proof
  strip_tac >> ntac 5 gen_tac >> Induct >> simp[FOLDL]
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      drule candidate_shape_index_facts >> strip_tac >>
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
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      Cases_on `scoped` >> fs[]) >>
  strip_tac >>
  `EVERY (fn_ptr_ok P) fs` by fs[EVERY_MEM] >>
  drule_all inline_at_site_shape_ok_at >> strip_tac >>
  `(if scoped then fmp_free_ctx (G with ctx_functions := fs) else
      shape = ShapeO1 /\
      EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
        (reachable_ctx (G with ctx_functions := fs)).ctx_functions)` by
    (Cases_on `scoped` >> fs[inliner_shape_ok_at_o1] >>
     drule_all_then ACCEPT_TAC inline_at_site_reachable_no_setfmp) >>
  `(keep_restore ==> EVERY inl_restore_discipline fs)` by
    (strip_tac >>
     mp_tac (Q.INST [`site_id` |-> `site.inst_id`, `fns` |-> `fs`, `ist'` |-> `st`]
       inline_at_site_restore_from_site) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       first_assum (fn th => first_assum (ACCEPT_TAC o MP th)))) >>
     disch_then ACCEPT_TAC) >>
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
  drule candidate_shape_index_facts >> strip_tac >>
  drule select_inline_candidate_snapshot >> strip_tac >>
  qpat_x_assum `fcg_get_call_sites _ _ <> []` mp_tac >>
  Cases_on `fcg_get_call_sites (fcg_analyze C) name` >> gvs[] >>
  metis_tac[pending_invoke_snapshot, pending_invoke_not_entry_at, MEM]
QED

Theorem inline_nonentry_candidate_preserves_at:
  (keep_restore ==> ^restore_site_preservation) ==>
  !C ist name callee C' ist' P W.
    lookup_function name C.ctx_functions = SOME callee /\
    C.ctx_entry <> SOME name /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
    (if scoped then fmp_free_ctx C else
       shape = ShapeO1 /\
       EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
         (reachable_ctx C).ctx_functions) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) /\
    (keep_restore ==> EVERY inl_restore_discipline C.ctx_functions) ==>
    inliner_shape_ok_at shape C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\
    (if scoped then fmp_free_ctx C' else
       shape = ShapeO1 /\
       EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
         (reachable_ctx C').ctx_functions) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    (keep_restore ==> EVERY inl_restore_discipline C'.ctx_functions) /\
    ~fcg_is_reachable (fcg_analyze C') name /\
    (!nm. nm <> name ==>
      (fcg_is_reachable (fcg_analyze C) nm <=>
       fcg_is_reachable (fcg_analyze C') nm))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule lookup_function_name >> strip_tac >>
  drule venomInstTheory.lookup_function_MEM >> strip_tac >>
  drule candidate_shape_index_facts >> strip_tac >>
  qpat_x_assum `inline_candidate _ _ _ _ = _` mp_tac >>
  simp[inline_candidate_def] >> pairarg_tac >> simp[] >> strip_tac >>
  gvs[] >> rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  qpat_x_assum `keep_restore ==> !G caller callee site ist out st. _`
    (mp_tac o MATCH_MP candidate_snapshot_fold_shape_at) >>
  rename1 `FOLDL _ _ _ = (out_fns,out_st)` >>
  disch_then (qspecl_then [`(fcg_analyze C).fcg_reachable`, `callee`,
    `scoped`, `P`, `writes`, `fcg_get_call_sites (fcg_analyze C) callee.fn_name`,
    `C`, `ist`, `out_fns`, `out_st`] mp_tac) >>
  simp[snapshot_ids_distinct, pending_invoke_snapshot, fcg_is_reachable_def]
QED
