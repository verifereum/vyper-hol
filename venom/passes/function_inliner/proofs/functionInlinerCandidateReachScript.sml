Theory functionInlinerCandidateReach
Ancestors
  functionInlinerSiteShape functionInlinerSiteRun functionInlinerSiteLayout
  functionInlinerOrigin functionInlinerWf functionInlinerDefs functionInlinerContract
  fcgAnalysisProps fcgDefs fmpAnalysisProps fmpLowerProps o1PassContract
  venomWf venomWfProps unitShapeDefs venomInst list rich_list relation arithmetic

(* These witnesses use list positions, not label lookups: the reachability
   statement does not require the generated labels to be fresh. *)
Triviality splice_retains_unselected:
  oEL b caller.fn_blocks = SOME source /\ i < LENGTH source.bb_instructions /\
  MEM inst (fn_insts caller) /\ inst <> EL i source.bb_instructions ==>
  MEM inst (fn_insts (SND (inline_call_site p r n caller callee b i)))
Proof
  strip_tac >>
  `b < LENGTH caller.fn_blocks /\ EL b caller.fn_blocks = source` by
    fs[oEL_THM, AllCaseEqs()] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  rename1 `MEM bb caller.fn_blocks` >>
  simp[MEM_APPEND] >>
  qmatch_goalsub_abbrev_tac `LUPDATE truncated b caller.fn_blocks` >>
  Cases_on `bb = source`
  >- (qpat_x_assum `bb = source` SUBST_ALL_TAC >>
      `MEM inst (TAKE i source.bb_instructions) \/
       MEM inst (DROP (SUC i) source.bb_instructions)` by
        (`MEM inst (TAKE i source.bb_instructions ++
                    [EL i source.bb_instructions] ++ DROP (SUC i) source.bb_instructions)` by
           asm_simp_tac bool_ss [TAKE_DROP_SUC] >>
         pop_assum mp_tac >>
         simp[MEM_APPEND] >> metis_tac[]) >>
      pop_assum strip_assume_tac
      >- (qexists_tac `truncated` >> simp[MEM_LUPDATE, Abbr `truncated`, oEL_THM]) >>
      qexists_tac `<|bb_label := r;
                     bb_instructions := DROP (SUC i) source.bb_instructions|>` >> simp[]) >>
  qexists_tac `bb` >> simp[] >> disj1_tac >> disj1_tac >>
  fs[MEM_EL, oEL_THM, MEM_LUPDATE] >> metis_tac[]
QED

Triviality splice_contains_cloned_invoke:
  oEL b caller.fn_blocks = SOME source /\
  MEM inst (fn_insts callee) /\ inst.inst_opcode = INVOKE ==>
  ?j. MEM j (fn_insts (SND (inline_call_site p r n caller callee b i))) /\
      inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  qabbrev_tac `args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands` >>
  qabbrev_tac `outs = (EL i source.bb_instructions).inst_outputs` >>
  qabbrev_tac `rewritten = FST (rewrite_inline_blocks args outs r (clone_function p callee).fn_blocks 0)` >>
  qabbrev_tac `cloned = clone_instruction p (fn_labels callee) inst` >>
  `MEM cloned (fn_insts_blocks rewritten)` by
    (qpat_x_assum `MEM inst (fn_insts callee)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
     rpt strip_tac >> rename1 `MEM bb callee.fn_blocks` >>
     qpat_x_assum `MEM inst bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
     simp[Abbr `rewritten`, rewrite_inline_blocks_map, clone_function_def,
          MEM_MAP, PULL_EXISTS] >> qexists_tac `bb` >>
     simp[clone_basic_block_def, rewrite_inline_block_def, pairTheory.UNCURRY,
          MAP_APPEND, rewrite_inline_insts_focus, MEM_APPEND, rewrite_inline_inst_def,
          Abbr `cloned`, clone_instruction_def, is_param_opcode_def]) >>
  `MAP inline_inst_fields (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) rewritten))) =
   MAP inline_inst_fields (fn_insts_blocks rewritten)` by
    (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  `MEM (inline_inst_fields cloned) (MAP inline_inst_fields (fn_insts_blocks rewritten))` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `MEM (inline_inst_fields _) (MAP _ _)` mp_tac >>
  qpat_x_assum `MAP _ _ = MAP _ _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[MEM_MAP, MEM_fn_insts_blocks_iff, PULL_EXISTS, fn_insts_def, MEM_APPEND] >>
  metis_tac[]
QED

Triviality repaired_splice_contains_invoke:
  caller' = (case lookup_block r raw.fn_blocks of
               NONE => raw | SOME rb => fix_inline_phis l r rb raw) /\
  MEM inst (fn_insts raw) /\ inst.inst_opcode = INVOKE ==>
  MEM inst (fn_insts caller')
Proof
  Cases_on `lookup_block r raw.fn_blocks` >> simp[] >> strip_tac >> gvs[] >>
  fs[fix_inline_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM bb raw.fn_blocks` >> qexists_tac `bb` >>
  Cases_on `MEM bb.bb_label (bb_succs x)` >> simp[MEM_MAP] >>
  qexists_tac `inst` >> simp[]
QED

Triviality splice_invoke_edges:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions ==>
  !target. (?inst args.
     MEM inst (fn_insts caller) /\ inst.inst_opcode = INVOKE /\
     inst.inst_operands = Label target::args /\ target <> callee.fn_name) \/
    (?inst args. MEM inst (fn_insts callee) /\ inst.inst_opcode = INVOKE /\
                 inst.inst_operands = Label target::args) ==>
    ?j args. MEM j (fn_insts caller') /\ j.inst_opcode = INVOKE /\
             j.inst_operands = Label target::args
Proof
  strip_tac >> drule inline_one_site_SOME >> strip_tac >> gvs[LET_THM] >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks)` by simp[oEL_THM] >>
  rpt strip_tac
  >- (`inst <> EL i (EL b caller.fn_blocks).bb_instructions` by
        (strip_tac >> gvs[]) >>
      `MEM inst (fn_insts raw)` by
        (simp[Abbr `raw`] >> irule splice_retains_unselected >> metis_tac[]) >>
      metis_tac[repaired_splice_contains_invoke]) >>
  drule_all inliner_reachable_clone_call_signature >> strip_tac >>
  `?j. MEM j (fn_insts raw) /\
       inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)` by
    (simp[Abbr `raw`] >> irule splice_contains_cloned_invoke >> metis_tac[]) >>
  gvs[inline_inst_fields_def] >> metis_tac[repaired_splice_contains_invoke]
QED

(* All edges survive except possibly caller -> callee. Every old successor
   of callee is also a successor of caller in the new graph. *)
Triviality splice_context_edges:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  lookup_function caller.fn_name C.ctx_functions = SOME caller /\
  (!nm. lookup_function nm C'.ctx_functions =
        if nm = caller.fn_name then SOME caller' else lookup_function nm C.ctx_functions) ==>
  (!a b. fn_directly_calls C a b /\ (a <> caller.fn_name \/ b <> callee.fn_name) ==>
         fn_directly_calls C' a b) /\
  (!b. fn_directly_calls C callee.fn_name b ==> fn_directly_calls C' caller.fn_name b)
Proof
  strip_tac >> simp[fn_directly_calls_def] >> conj_tac
  >- (rpt gen_tac >> Cases_on `a = caller.fn_name` >> simp[] >>
      rpt strip_tac >> gvs[] >>
      irule splice_invoke_edges >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `lookup_function callee.fn_name C.ctx_functions = SOME callee` by
    (irule venomInstPropsTheory.lookup_function_self >> fs[inliner_shape_ok_def, reachable_ctx_def, MEM_FILTER]) >>
  gvs[] >> irule splice_invoke_edges >> simp[] >> metis_tac[]
QED

Triviality selected_callee_not_entry:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  C.ctx_entry = SOME entry ==>
  entry <> callee.fn_name
Proof
  strip_tac >> drule inline_one_site_selected_call >> strip_tac >>
  fs[inliner_shape_ok_def, reachable_ctx_def] >> metis_tac[]
QED

(* In the right-induction invariant, at the bypassed vertex preserve
   reachability of each successor instead of reachability of the vertex. *)
Triviality rtc_splice_shortcut:
  !R Tgt e a k.
    e <> k /\
    (!x y. R x y /\ (x <> a \/ y <> k) ==> Tgt x y) /\
    (!y. R k y ==> Tgt a y) ==>
    !z. RTC R e z ==> z <> k ==> RTC Tgt e z
Proof
  rpt gen_tac >> strip_tac >>
  `!z. RTC R e z ==> if z = k then !y. R z y ==> RTC Tgt e y else RTC Tgt e z`
    suffices_by (rpt strip_tac >> first_x_assum (qspec_then `z` mp_tac) >> simp[]) >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[] >>
  rpt gen_tac >> Cases_on `y = k` >> Cases_on `z = k` >> gvs[] >>
  rpt strip_tac >> Cases_on `y = a` >> gvs[] >> metis_tac[RTC_RULES_RIGHT1]
QED

Theorem inline_at_site_reachable_other:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  nm <> callee.fn_name ==>
  (fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm <=>
   fcg_is_reachable (fcg_analyze C) nm)
Proof
  strip_tac >> iff_tac >- metis_tac[inline_at_site_reachable_name] >> strip_tac >>
  `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by fs[inliner_shape_ok_def] >>
  drule_all inl_site_context_lookup >> strip_tac >> simp[] >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `ctx_wf C` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `ctx_fn_names C' = ctx_fn_names C /\ C'.ctx_entry = C.ctx_entry` by
    (simp[Abbr `C'`, ctx_fn_names_def] >> metis_tac[inline_at_site_fn_names]) >>
  `ctx_wf C'` by fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
  drule_all fcg_analyze_reachable_sound >> strip_tac >>
  `MEM nm (ctx_fn_names C)` by metis_tac[fcg_analyze_reachable_in_context] >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  drule_all selected_callee_not_entry >> strip_tac >>
  `(!a b. fn_directly_calls C a b /\ (a <> caller.fn_name \/ b <> callee.fn_name) ==>
          fn_directly_calls C' a b) /\
   (!b. fn_directly_calls C callee.fn_name b ==> fn_directly_calls C' caller.fn_name b)` by
    (irule splice_context_edges >> simp[Abbr `C'`] >> metis_tac[]) >>
  irule fcg_analyze_reachable_complete >> simp[fcg_path_def] >>
  irule rtc_splice_shortcut >> fs[fcg_path_def] >> metis_tac[]
QED
