Theory functionInlinerPassEntry
Ancestors
  functionInlinerDefs functionInlinerContract functionInlinerSiteInv
  fcgPostorder fcgCorrectnessProof cfgHelpers fcgDefs ctxLookupAgreeHelpers
  o1PassContract ctxLookupAgree venomWf venomInst relation list

(* Only reachable callers need valid targets: the full context may contain
   dead callers whose targets are no longer present. *)
Theorem reachable_callee_edge[local]:
  ctx_wf C /\ o1_ctx_shape (reachable_ctx C) /\
  fcg_is_reachable (fcg_analyze C) caller /\
  fcg_callee_edge (fcg_analyze C) caller callee ==>
  fcg_is_reachable (fcg_analyze C) callee
Proof
  strip_tac >>
  `fn_directly_calls C caller callee` by
    (irule fcg_analyze_callees_sound_proof >>
     fs[fcg_callee_edge_def, fmap_lookup_list_fcg_callees] >> metis_tac[]) >>
  fs[fn_directly_calls_def] >>
  `MEM func (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  `o1_fn_shape (reachable_ctx C) func` by
    fs[o1_ctx_shape_def, EVERY_MEM] >>
  `MEM callee (ctx_fn_names (reachable_ctx C))` by
    (fs[o1_fn_shape_def, fn_invoke_ok_def] >>
     qpat_x_assum `!i. MEM i (fn_insts func) /\ _ ==> _`
       (qspec_then `inst` mp_tac) >> simp[]) >>
  fs[ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER]
QED

Theorem entry_walk_reachable[local]:
  inliner_shape_ok C /\ C.ctx_entry = SOME entry ==>
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm)
    (build_call_walk (fcg_analyze C) entry)
Proof
  strip_tac >>
  `o1_ctx_shape (reachable_ctx C)` by fs[inliner_shape_ok_def] >>
  `ctx_wf C` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  simp[EVERY_MEM, build_call_walk_eq_fcg_postorder, fcg_postorder_def] >>
  `!nm. RTC (fcg_callee_edge (fcg_analyze C)) entry nm ==>
        fcg_is_reachable (fcg_analyze C) nm` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac
     >- simp[fcg_analyze_entry_reachable] >>
     metis_tac[reachable_callee_edge]) >>
  rpt strip_tac >> drule dfs_post_walk_sound_thm >>
  rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> simp[]
QED

Theorem function_inliner_ctx_loop_entry:
  inliner_stage_inv D C vs /\ inliner_input_guard C ==>
  ?walk ist.
    function_inliner_ctx threshold C =
      function_inliner_loop (LENGTH C.ctx_functions) C walk threshold ist /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_site_inv D C vs ist
Proof
  strip_tac >> drule_all inliner_stage_inv_site_inv >> strip_tac >>
  qexistsl_tac [
    `case C.ctx_entry of
       NONE => []
     | SOME entry => build_call_walk (fcg_analyze C) entry`,
    `<| is_inline_count := 0; is_label_counter := 0;
        is_next_inst_id :=
          FOLDL (\n id. MAX n (SUC id)) 0
            (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |>`] >>
  simp[function_inliner_ctx_def] >>
  Cases_on `C.ctx_entry` >> simp[] >>
  irule entry_walk_reachable >> fs[inliner_stage_inv_def]
QED
