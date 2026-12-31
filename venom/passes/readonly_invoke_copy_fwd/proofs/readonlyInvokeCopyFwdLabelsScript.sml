Theory readonlyInvokeCopyFwdLabels
Ancestors
  readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs icfOutputsSingle
  readonlyInvokeCopyFwdReadonlyPositions
  venomInst venomWf venomFnInstsProofs passSharedDefs passSharedProps
  indexedLists While list rich_list pair combin arithmetic option

val ricf_trace_edit = ``\edit_needed bb out.
  (?es. ricf_block_trace bb es out) /\ (edit_needed ==> ricf_block_edit bb out)``

Triviality ricf_pass_block_live_trace:
  ricf_pass_block rule ctx fn pre post bb = SOME (changed,ctx',out) ==>
  ^ricf_trace_edit
    (ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) /\
     fn_inst_ids_distinct (fn with fn_blocks := pre ++ [bb] ++ post))
    bb out /\
  (ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) ==>
   ctx'.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [out] ++ post)) /\
  (ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) /\
   fn_inst_ids_distinct (fn with fn_blocks := pre ++ [bb] ++ post) ==>
   ricf_readonly_block_edit ctx.icf_functions ctx.icf_rma bb out) /\
  ctx'.icf_functions = ctx.icf_functions /\
  ctx'.icf_rma = ctx.icf_rma
Proof
  simp[ricf_pass_block_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  `!indices c s b done final out.
     FOLDL advance (SOME (c,s,b)) indices = SOME (done,final,out) ==>
     ^ricf_trace_edit (s.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [b] ++ post) /\
       fn_inst_ids_distinct (fn with fn_blocks := pre ++ [b] ++ post))
       b out /\
     (s.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [b] ++ post) ==>
      final.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [out] ++ post)) /\
     (s.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [b] ++ post) /\
      fn_inst_ids_distinct (fn with fn_blocks := pre ++ [b] ++ post) ==>
      ricf_readonly_block_edit s.icf_functions s.icf_rma b out) /\
     final.icf_functions = s.icf_functions /\ final.icf_rma = s.icf_rma`
    suffices_by metis_tac[] >>
  `!indices. FOLDL advance NONE indices = NONE` by
    (Induct >> simp[Abbr `advance`]) >>
  BETA_TAC >> Induct >- (simp[] >> metis_tac[ricf_block_trace_nil]) >>
  rpt gen_tac >> simp[Once FOLDL, Abbr `advance`] >>
  IF_CASES_TAC >-
    (qpat_x_assum `!c s b done final out. _`
       (qspecl_then [`c`,`s`,`b`,`done`,`final`,`out`] mp_tac) >> simp[]) >>
  IF_CASES_TAC >-
    (qpat_x_assum `!c s b done final out. _`
       (qspecl_then [`c`,`s`,`b`,`done`,`final`,`out`] mp_tac) >> simp[]) >>
  Cases_on `ricf_try_forward rule s (fn with fn_blocks := pre ++ [b] ++ post) b h` >- simp[] >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME attempt` >>
  Cases_on `attempt` >-
    (qpat_x_assum `!c s b done final out. _`
       (qspecl_then [`c`,`s`,`b`,`done`,`final`,`out`] mp_tac) >> simp[]) >>
  rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME edit)` >>
  PairCases_on `edit` >>
  qabbrev_tac `e = <| rfe_ctx := s; rfe_rule := rule;
                   rfe_live_fn := fn with fn_blocks := pre ++ [b] ++ post;
                   rfe_index := h; rfe_source := edit0; rfe_sites := edit1 |>` >>
  `ricf_event_ok e b` by simp[Abbr `e`, ricf_event_ok_def] >>
  qabbrev_tac `next = ricf_event_apply e b` >>
  qabbrev_tac `s' = s with icf_dfg := dfg_build_function (fn with fn_blocks := pre ++ [next] ++ post)` >>
  `ricf_apply_forward b.bb_instructions h
      (case edit0 of NONE => EL 1 (EL h b.bb_instructions).inst_operands | SOME sv => Var sv) edit1 =
    next.bb_instructions /\ (b with bb_instructions := next.bb_instructions) = next` by
    simp[Abbr `next`, Abbr `e`, ricf_event_apply_def, ricf_event_source_def] >>
  `(s with icf_dfg := dfg_build_function (fn with fn_blocks := pre ++ [next] ++ post)) = s'` by
    simp[Abbr `s'`] >>
  simp[] >>
  strip_tac >>
  qpat_x_assum `!c s b done final out. _`
    (qspecl_then [`T`,`s'`,`next`,`done`,`final`,`out`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp[Abbr `s'`] >> strip_tac >>
  `MAP (\i. i.inst_id) next.bb_instructions = MAP (\i. i.inst_id) b.bb_instructions` by
    simp[Abbr `next`, ricf_event_ids] >>
  conj_tac
  >- (conj_tac
      >- (qexists_tac `e::es` >> irule ricf_block_trace_cons >>
          qpat_x_assum `Abbrev (next = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
          simp[]) >>
      rpt strip_tac >> irule ricf_block_edit_trans >> qexists_tac `next` >>
      conj_tac
      >- (simp[Abbr `next`] >> irule ricf_event_block_edit >> simp[] >>
          mp_tac (Q.INST [`old` |-> `b`,`cur` |-> `b`,
            `fn` |-> `fn with fn_blocks := pre ++ [b] ++ post`]
            (SPEC_ALL ricf_event_current_sites)) >>
          impl_tac >-
            (conj_tac >- first_assum ACCEPT_TAC >>
             fs[Abbr `e`, fn_inst_ids_distinct_def,
                fn_insts_def, fn_insts_blocks_map_id] >> simp[MAP_APPEND]) >>
          simp[]) >>
      fs[fn_inst_ids_distinct_def, MAP_APPEND]) >>
  simp[] >> rpt strip_tac >>
  irule ricf_readonly_block_edit_trans >> qexists_tac `next` >>
  conj_tac >-
    (mp_tac (Q.INST [`e` |-> `e`, `cur` |-> `b`, `old` |-> `b`,
       `fn` |-> `fn with fn_blocks := pre ++ [b] ++ post`]
       ricf_event_readonly_block_edit) >>
     impl_tac >-
       fs[Abbr `e`, fn_inst_ids_distinct_def, fn_insts_def,
          fn_insts_blocks_map_id, MAP_APPEND] >>
     simp[Abbr `e`, Abbr `next`]) >>
  fs[fn_inst_ids_distinct_def, MAP_APPEND]
QED

Triviality ricf_trace_blocks_ids:
  LIST_REL (^ricf_trace_edit edit_needed) bs cs ==>
  MAP (\b. (b.bb_label, MAP (\i. i.inst_id) b.bb_instructions)) cs =
  MAP (\b. (b.bb_label, MAP (\i. i.inst_id) b.bb_instructions)) bs
Proof
  qid_spec_tac `cs` >> qid_spec_tac `bs` >>
  Induct >> Cases_on `cs` >> simp[] >> metis_tac[ricf_block_trace_ids]
QED

Triviality ricf_step_live_trace:
  ricf_function_step rule ctx fn = SOME (changed,ctx',fn') ==>
  LIST_REL (^ricf_trace_edit (ctx.icf_dfg = dfg_build_function fn /\ fn_inst_ids_distinct fn))
    fn.fn_blocks fn'.fn_blocks /\
  (ctx.icf_dfg = dfg_build_function fn ==>
   ctx'.icf_dfg = dfg_build_function fn') /\
  fn' = fn with fn_blocks := fn'.fn_blocks /\
  (ctx.icf_dfg = dfg_build_function fn /\ fn_inst_ids_distinct fn ==>
   LIST_REL (ricf_readonly_block_edit ctx.icf_functions ctx.icf_rma)
     fn.fn_blocks fn'.fn_blocks) /\
  ctx'.icf_functions = ctx.icf_functions /\
  ctx'.icf_rma = ctx.icf_rma
Proof
  PURE_REWRITE_TAC[ricf_function_step_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  qabbrev_tac `synced = (ctx.icf_dfg = dfg_build_function fn)` >>
  `!n c st acc. n <= LENGTH fn.fn_blocks /\
    FOLDL advance (SOME (F,ctx,[])) (COUNT_LIST n) = SOME (c,st,acc) ==>
    LIST_REL (^ricf_trace_edit (synced /\ fn_inst_ids_distinct fn))
      (TAKE n fn.fn_blocks) acc /\
    (synced ==>
      st.icf_dfg = dfg_build_function (fn with fn_blocks := acc ++ DROP n fn.fn_blocks)) /\
    (synced /\ fn_inst_ids_distinct fn ==>
     LIST_REL (ricf_readonly_block_edit ctx.icf_functions ctx.icf_rma)
       (TAKE n fn.fn_blocks) acc) /\
    st.icf_functions = ctx.icf_functions /\ st.icf_rma = ctx.icf_rma`
    suffices_by
      (disch_then (qspec_then `LENGTH fn.fn_blocks` mp_tac) >>
       Cases_on `FOLDL advance (SOME (F,ctx,[])) (COUNT_LIST (LENGTH fn.fn_blocks))`
       >- simp[] >>
       rename1 `FOLDL _ _ _ = SOME result` >> PairCases_on `result` >>
       simp[Abbr `synced`] >> metis_tac[]) >>
  BETA_TAC >> Induct >- simp[Abbr `synced`, COUNT_LIST_SNOC] >>
  rpt gen_tac >> strip_tac >>
  `n < LENGTH fn.fn_blocks` by simp[] >>
  qpat_x_assum `FOLDL _ _ (COUNT_LIST (SUC n)) = _`
    (assume_tac o REWRITE_RULE [COUNT_LIST_SNOC, FOLDL_SNOC]) >>
  Cases_on `FOLDL advance (SOME (F,ctx,[])) (COUNT_LIST n)` >- gvs[Abbr `advance`] >>
  rename1 `FOLDL _ _ (COUNT_LIST n) = SOME prefix` >> PairCases_on `prefix` >>
  first_x_assum (qspecl_then [`prefix0`,`prefix1`,`prefix2`] mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  qabbrev_tac `live = fn with fn_blocks :=
    prefix2 ++ EL n fn.fn_blocks :: DROP (SUC n) fn.fn_blocks` >>
  `synced ==> prefix1.icf_dfg = dfg_build_function live` by
    fs[Abbr `live`, DROP_CONS_EL, APPEND] >>
  `fn_inst_ids_distinct fn ==> fn_inst_ids_distinct live` by
    (drule (BETA_RULE ricf_trace_blocks_ids) >> strip_tac >>
     pop_assum (mp_tac o AP_TERM
       ``MAP (SND : string # num list -> num list)``) >>
     simp[MAP_MAP_o, combinTheory.o_DEF] >> strip_tac >>
     `fn_inst_ids_distinct live = fn_inst_ids_distinct fn` suffices_by simp[] >>
     qspecl_then [`n`,`fn.fn_blocks`] (mp_tac o SYM) TAKE_DROP >>
     disch_then (mp_tac o AP_TERM
       ``MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions)``) >>
     simp[MAP_APPEND, DROP_CONS_EL] >> strip_tac >>
     fs[Abbr `live`, APPEND, fn_inst_ids_distinct_def, MAP_APPEND]) >>
  Cases_on `ricf_pass_block rule prefix1 fn prefix2 (DROP (n + 1) fn.fn_blocks)
    (EL n fn.fn_blocks)` >- fs[Abbr `advance`] >>
  rename1 `ricf_pass_block _ _ _ _ _ _ = SOME result` >> PairCases_on `result` >>
  `st = result1 /\ acc = prefix2 ++ [result2]` by fs[Abbr `advance`] >>
  drule_then strip_assume_tac (BETA_RULE ricf_pass_block_live_trace) >>
  `TAKE (SUC n) fn.fn_blocks = TAKE n fn.fn_blocks ++ [EL n fn.fn_blocks]` by
    (ONCE_REWRITE_TAC[ADD1] >> asm_simp_tac bool_ss [TAKE_EL_SNOC, SNOC_APPEND]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  simp[GSYM SNOC_APPEND, LIST_REL_SNOC] >> conj_tac
  >- (fs[Abbr `live`, ADD1] >> metis_tac[]) >>
  simp_tac bool_ss [SNOC_APPEND, GSYM APPEND_ASSOC, APPEND] >>
  fs[Abbr `live`, ADD1, GSYM SNOC_APPEND, LIST_REL_SNOC] >> metis_tac[]
QED

Theorem ricf_transform_invariant:
  keep fn /\
  (!ctx cur changed ctx' next. ctx.icf_dfg = dfg_build_function cur /\ keep cur /\
     ricf_function_step rule ctx cur = SOME (changed,ctx',next) ==> keep next) /\
  (!cur. keep cur ==> out_ok cur /\ out_ok (clear_nops_function cur)) /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  out_ok fn'
Proof
  strip_tac >>
  qpat_x_assum `ricf_transform_function _ _ _ _ _ = SOME _` mp_tac >>
  PURE_REWRITE_TAC[ricf_transform_function_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >> simp[] >- metis_tac[] >>
  rename1 `OWHILE guard advance start = SOME result` >>
  Cases_on `result` >> simp[] >>
  rename1 `OWHILE guard advance start = SOME (SOME final)` >>
  PairCases_on `final` >> simp[] >> strip_tac >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # icf_ctx # ir_function) option``]
    |> Q.INST [`P` |-> `OPTION_ALL (\(_,ctx,cur).
         ctx.icf_dfg = dfg_build_function cur /\ keep cur)`]
    |> Q.SPECL [`guard`, `advance`, `start`]) >>
  impl_tac
  >- (simp[Abbr `start`, Abbr `advance`, icf_build_ctx_def, FORALL_OPTION, FORALL_PROD] >>
      rpt strip_tac >> qmatch_goalsub_rename_tac `ricf_function_step rule live cur` >>
      Cases_on `ricf_function_step rule live cur` >> simp[] >>
      rename1 `ricf_function_step _ _ _ = SOME next` >>
      PairCases_on `next` >> simp[] >>
      drule_then strip_assume_tac (BETA_RULE ricf_step_live_trace) >> metis_tac[]) >>
  disch_then (qspec_then `SOME (final0,final1,final2)` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality ricf_round_preserves_labels:
  ricf_function_step rule ctx fn = SOME (changed,ctx',fn') ==>
  fn_labels fn' = fn_labels fn
Proof
  strip_tac >> drule_then strip_assume_tac (BETA_RULE ricf_step_live_trace) >>
  drule (BETA_RULE ricf_trace_blocks_ids) >>
  disch_then (mp_tac o AP_TERM ``MAP (FST : string # num list -> string)``) >>
  simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem ricf_step_edits:
  ctx.icf_dfg = dfg_build_function fn /\ fn_inst_ids_distinct fn /\
  ricf_function_step rule ctx fn = SOME (changed,ctx',fn') ==>
  ricf_function_edit fn fn' /\
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts fn')
Proof
  strip_tac >> drule_then strip_assume_tac (BETA_RULE ricf_step_live_trace) >>
  conj_tac
  >- (fs[ricf_function_step_def, PULL_EXISTS, FORALL_PROD] >>
      rename1 `FOLDL _ _ _ = SOME visit` >> PairCases_on `visit` >>
      gvs[ricf_function_edit_def, LIST_REL_EL_EQN] >> metis_tac[]) >>
  simp[fn_insts_def] >> irule ricf_outputs_blocks >>
  fs[LIST_REL_EL_EQN] >> metis_tac[ricf_block_trace_outputs_rel, LIST_REL_EL_EQN]
QED

Theorem ricf_step_readonly_edit:
  ctx.icf_dfg = dfg_build_function fn /\
  fn_inst_ids_distinct fn /\
  ricf_function_step rule ctx fn = SOME (changed,ctx',fn') ==>
  ricf_readonly_function_edit ctx.icf_functions ctx.icf_rma fn fn' /\
  ctx'.icf_functions = ctx.icf_functions /\
  ctx'.icf_rma = ctx.icf_rma /\
  ctx'.icf_dfg = dfg_build_function fn'
Proof
  strip_tac >> drule_then strip_assume_tac (BETA_RULE ricf_step_live_trace) >>
  simp[ricf_readonly_function_edit_def] >> metis_tac[]
QED

Theorem ricf_transform_fn_labels:
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  fn_labels fn' = fn_labels fn
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`keeps` |-> `\cur. fn_labels cur = fn_labels fn`]
    ricf_transform_function_preserves)) >>
  rpt (first_assum (irule_at Any)) >> metis_tac[ricf_round_preserves_labels]
QED

Triviality ricf_edit_every:
  ricf_function_edit old cur /\
  (!i j. ricf_inst_edit i j /\ P i ==> P j) /\ EVERY P (fn_insts old) ==>
  EVERY P (fn_insts cur)
Proof
  strip_tac >> drule ricf_function_edit_insts >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >>
  rpt strip_tac >>
  `n < LENGTH (fn_insts old)` by metis_tac[] >>
  metis_tac[]
QED

Theorem ricf_transform_function_every:
  fn_inst_ids_distinct fn /\
  (!i j. ricf_inst_edit i j /\ P i ==> P j) /\ EVERY P (fn_insts fn) /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  EVERY P (fn_insts fn')
Proof
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  strip_tac >> simp[] >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ EVERY P (fn_insts cur)`,
    `out_ok` |-> `\cur. EVERY P (fn_insts cur)`] ricf_transform_invariant)) >>
  first_assum (irule_at Any) >> fs[] >> conj_tac
  >~ [`fn_insts (clear_nops_function _)`] >-
    (fs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]) >>
  rpt strip_tac >> `fn_inst_ids_distinct cur` by metis_tac[] >>
  drule_all_then strip_assume_tac ricf_step_edits >>
  metis_tac[ricf_function_edit_ids, ricf_edit_every]
QED

Theorem ricf_transform_function_add_label_first:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts fn) /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts fn')
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |->
    `\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]`]
    ricf_transform_function_every)) >>
  rpt (first_assum (irule_at Any)) >> simp[ricf_inst_edit_def] >> rpt strip_tac >> gvs[]
QED

Triviality ricf_step_single_writers:
  LIST_REL ricf_outputs_edit (fn_insts old) (fn_insts cur) /\ ricf_function_edit old cur /\
  NOP NOTIN ops /\ icf_outputs_single_def ops old ==>
  icf_outputs_single_def ops cur
Proof
  strip_tac >> irule icf_outputs_single_def_list_rel >> qexists_tac `old` >> simp[] >>
  drule ricf_function_edit_insts >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  fs[LIST_REL_EL_EQN, ricf_inst_edit_def, ricf_outputs_edit_def] >> metis_tac[]
QED

Theorem ricf_transform_function_single_writers_and_ids:
  fn_inst_ids_distinct fn /\ NOP NOTIN ops /\ icf_outputs_single_def ops fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  icf_outputs_single_def ops fn' /\ fn_inst_ids_distinct fn'
Proof
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  strip_tac >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ icf_outputs_single_def ops cur`,
    `out_ok` |-> `\cur. icf_outputs_single_def ops cur /\ fn_inst_ids_distinct cur`]
      ricf_transform_invariant)) >>
  first_assum (irule_at Any) >> simp[icf_outputs_single_def_clear_nops] >>
  conj_tac >~ [`fn_insts (clear_nops_function _)`] >-
    (simp[fn_insts_clear_nops_filter] >>
     metis_tac[sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  rpt strip_tac >>
  `fn_inst_ids_distinct cur` by metis_tac[] >>
  drule_all ricf_step_edits >> strip_tac >>
  metis_tac[ricf_function_edit_ids, ricf_step_single_writers]
QED

Theorem ricf_transform_function_single_writers:
  fn_inst_ids_distinct fn /\ NOP NOTIN ops /\ icf_outputs_single_def ops fn /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  icf_outputs_single_def ops fn'
Proof
  metis_tac[ricf_transform_function_single_writers_and_ids]
QED

Triviality ricf_apply_forward_arg_every:
  P src /\ EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands)) insts ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    (ricf_apply_forward insts index src sites)
Proof
  simp[EVERY_MEM, ricf_apply_forward_def, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `i < LENGTH insts` >>
  Cases_on `i = index` >> gvs[mk_nop_inst_def] >>
  qmatch_asmsub_abbrev_tac `NULL positions` >>
  Cases_on `NULL positions` >> fs[] >>
  qpat_x_assum `!x. MEM x insts ==> _` (qspec_then `EL i insts` mp_tac) >>
  simp[EL_MEM] >> strip_tac >>
  Cases_on `(EL i insts).inst_operands` >>
  gvs[MAPi_def, combinTheory.o_DEF, MEM_MAPi, PULL_EXISTS, AllCaseEqs()] >>
  metis_tac[EL_MEM]
QED

Triviality ricf_block_trace_arg_every:
  !bb events out. ricf_block_trace bb events out ==>
  Q MCOPY /\ (!v. P (Var v)) /\
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    bb.bb_instructions ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    out.bb_instructions
Proof
  ho_match_mp_tac ricf_block_trace_ind >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  simp[ricf_event_apply_def] >>
  irule ricf_apply_forward_arg_every >> simp[] >>
  drule ricf_event_copy_shape >> simp[ricf_event_copy_def] >> rpt strip_tac >>
  qpat_x_assum `EVERY _ bb.bb_instructions`
    (qspec_then `EL e.rfe_index bb.bb_instructions` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  Cases_on `e.rfe_source` >> simp[EL_MEM, ricf_event_source_def]
QED

Theorem ricf_transform_function_arg_every:
  Q MCOPY /\ (!v. P (Var v)) /\
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands)) (fn_insts fn) /\
  ricf_transform_function rule fn_meta ctx_fns rma fn = SOME fn' ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands)) (fn_insts fn')
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST
    [`keep` |-> `\cur. EVERY (\i. Q i.inst_opcode ==>
       EVERY P (DROP 1 i.inst_operands)) (fn_insts cur)`,
     `out_ok` |-> `\cur. EVERY (\i. Q i.inst_opcode ==>
       EVERY P (DROP 1 i.inst_operands)) (fn_insts cur)`]
    ricf_transform_invariant)) >>
  first_assum (irule_at Any) >> fs[] >> conj_tac
  >~ [`fn_insts (clear_nops_function _)`] >-
    (fs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]) >>
  (rpt gen_tac >> strip_tac >>
      drule_then (mp_tac o CONJUNCT1) (BETA_RULE ricf_step_live_trace) >>
      simp[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP] >>
      fs[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP] >>
      simp[LIST_REL_EL_EQN] >> strip_tac >>
      PURE_ONCE_REWRITE_TAC[EVERY_EL] >> rpt strip_tac >>
      qpat_x_assum `!n. n < LENGTH cur.fn_blocks ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- fs[] >>
      strip_tac >> BETA_TAC >>
      drule ricf_block_trace_arg_every >>
      disch_then (qspecl_then [`Q`,`P`] irule) >>
      fs[EVERY_EL] >> metis_tac[])
QED
