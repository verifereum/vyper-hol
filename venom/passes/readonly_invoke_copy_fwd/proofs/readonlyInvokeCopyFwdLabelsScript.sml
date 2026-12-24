Theory readonlyInvokeCopyFwdLabels
Ancestors
  readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs icfOutputsSingle
  venomInst venomWf venomFnInstsProofs passSharedDefs passSharedProps
  indexedLists While list rich_list pair combin arithmetic

val ricf_trace_edit = ``\edit_needed bb out.
  (?es. ricf_block_trace bb es out) /\ (edit_needed ==> ricf_block_edit bb out)``

Triviality ricf_pass_block_live_trace:
  ^ricf_trace_edit
    (ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) /\
     fn_inst_ids_distinct (fn with fn_blocks := pre ++ [bb] ++ post))
    bb (SND (SND (ricf_pass_block rule ctx fn pre post bb))) /\
  (ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) ==>
   (FST (SND (ricf_pass_block rule ctx fn pre post bb))).icf_dfg =
     dfg_build_function
       (fn with fn_blocks := pre ++ [SND (SND (ricf_pass_block rule ctx fn pre post bb))] ++ post))
Proof
  simp[ricf_pass_block_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  qabbrev_tac `live = \b. fn with fn_blocks := pre ++ [b] ++ post` >>
  `!indices c s b.
     ^ricf_trace_edit (s.icf_dfg = dfg_build_function (live b) /\ fn_inst_ids_distinct (live b))
       b (SND (SND (FOLDL advance (c,s,b) indices))) /\
     (s.icf_dfg = dfg_build_function (live b) ==>
      (FST (SND (FOLDL advance (c,s,b) indices))).icf_dfg =
        dfg_build_function (live (SND (SND (FOLDL advance (c,s,b) indices)))))`
    suffices_by simp[Abbr `live`] >>
  BETA_TAC >> Induct >- (simp[] >> metis_tac[ricf_block_trace_nil]) >>
  rpt gen_tac >> simp[Once FOLDL, Abbr `advance`] >>
  IF_CASES_TAC >- (first_x_assum (qspecl_then [`c`,`s`,`b`] mp_tac) >> simp[]) >>
  IF_CASES_TAC >- (first_x_assum (qspecl_then [`c`,`s`,`b`] mp_tac) >> simp[]) >>
  Cases_on `ricf_try_forward rule s (live b) b h`
  >- (first_x_assum (qspecl_then [`c`,`s`,`b`] mp_tac) >> simp[]) >>
  PairCases_on `x` >>
  qabbrev_tac `e = <| rfe_ctx := s; rfe_rule := rule; rfe_live_fn := live b;
                   rfe_index := h; rfe_source := x0; rfe_sites := x1 |>` >>
  `ricf_event_ok e b` by simp[Abbr `e`, ricf_event_ok_def] >>
  qabbrev_tac `next = ricf_event_apply e b` >>
  qabbrev_tac `s' = s with icf_dfg := dfg_build_function (live next)` >>
  `ricf_try_forward rule s (fn with fn_blocks := pre ++ [b] ++ post) b h =
    SOME (x0,x1)` by fs[Abbr `live`] >>
  `ricf_apply_forward b.bb_instructions h
      (case x0 of NONE => EL 1 (EL h b.bb_instructions).inst_operands | SOME sv => Var sv) x1 =
    next.bb_instructions /\ (b with bb_instructions := next.bb_instructions) = next` by
    simp[Abbr `next`, Abbr `e`, ricf_event_apply_def, ricf_event_source_def] >>
  simp[] >>
  `(s with icf_dfg := dfg_build_function (fn with fn_blocks := pre ++ [next] ++ post)) = s'`
    by simp[Abbr `s'`, Abbr `live`] >>
  simp[] >>
  first_x_assum (qspecl_then [`T`,`s'`,`next`] mp_tac) >>
  simp[Abbr `s'`] >> strip_tac >>
  conj_tac >- metis_tac[ricf_block_trace_cons] >>
  rpt strip_tac
  >- (irule ricf_block_edit_trans >> qexists_tac `next` >>
      conj_tac
      >- (simp[Abbr `next`] >> irule ricf_event_block_edit >> simp[] >>
          mp_tac (Q.INST [`old` |-> `b`,`cur` |-> `b`,`fn` |-> `(live : basic_block -> ir_function) b`]
            (SPEC_ALL ricf_event_current_sites)) >>
          impl_tac >-
            (conj_tac >- first_assum ACCEPT_TAC >>
             fs[Abbr `e`, Abbr `live`, fn_inst_ids_distinct_def,
                fn_insts_def, fn_insts_blocks_map_id] >> simp[MAP_APPEND]) >>
          simp[]) >>
      `MAP (\i. i.inst_id) next.bb_instructions = MAP (\i. i.inst_id) b.bb_instructions` by
        simp[Abbr `next`, ricf_event_ids] >>
      fs[Abbr `live`, fn_inst_ids_distinct_def, MAP_APPEND]) >>
  fs[Abbr `live`]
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
  LIST_REL (^ricf_trace_edit (ctx.icf_dfg = dfg_build_function fn /\ fn_inst_ids_distinct fn))
    fn.fn_blocks (SND (SND (ricf_function_step rule ctx fn))).fn_blocks /\
  (ctx.icf_dfg = dfg_build_function fn ==>
   (FST (SND (ricf_function_step rule ctx fn))).icf_dfg =
     dfg_build_function (SND (SND (ricf_function_step rule ctx fn))))
Proof
  simp[ricf_function_step_def, pairTheory.UNCURRY, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  qabbrev_tac `visited = \n. FOLDL advance (F,ctx,[]) (COUNT_LIST n)` >>
  qabbrev_tac `synced = (ctx.icf_dfg = dfg_build_function fn)` >>
  `!n. n <= LENGTH fn.fn_blocks ==>
    LIST_REL (^ricf_trace_edit (synced /\ fn_inst_ids_distinct fn))
      (TAKE n fn.fn_blocks) (SND (SND (visited n))) /\
    (synced ==>
      (FST (SND (visited n))).icf_dfg =
      dfg_build_function (fn with fn_blocks := SND (SND (visited n)) ++ DROP n fn.fn_blocks))`
    suffices_by
      (disch_then (qspec_then `LENGTH fn.fn_blocks` mp_tac) >>
       simp[Abbr `visited`, Abbr `synced`]) >>
  BETA_TAC >> Induct >- simp[Abbr `visited`, Abbr `synced`, COUNT_LIST_SNOC] >>
  strip_tac >> `n < LENGTH fn.fn_blocks` by simp[] >>
  `n <= LENGTH fn.fn_blocks` by simp[] >>
  first_x_assum drule >> strip_tac >>
  qabbrev_tac `acc = SND (SND (visited n))` >>
  qabbrev_tac `st = FST (SND (visited n))` >>
  qabbrev_tac `bb = EL n fn.fn_blocks` >>
  qabbrev_tac `post = DROP (SUC n) fn.fn_blocks` >>
  qabbrev_tac `live = fn with fn_blocks := acc ++ bb::post` >>
  `synced ==> st.icf_dfg = dfg_build_function live` by
    fs[Abbr `live`, Abbr `bb`, Abbr `post`, DROP_CONS_EL, APPEND] >>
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
     fs[Abbr `live`, Abbr `bb`, Abbr `post`, APPEND, fn_inst_ids_distinct_def, MAP_APPEND]) >>
  mp_tac (BETA_RULE (Q.INST [`ctx` |-> `st`,`pre` |-> `acc`,`post` |-> `post`,
     `bb` |-> `bb`] ricf_pass_block_live_trace)) >>
  `visited (SUC n) = advance (visited n) n` by simp[Abbr `visited`, COUNT_LIST_SNOC, FOLDL_SNOC] >>
  qpat_x_assum `visited (SUC n) = _` SUBST1_TAC >>
  `TAKE (SUC n) fn.fn_blocks = TAKE n fn.fn_blocks ++ [bb]` by
    (ONCE_REWRITE_TAC[ADD1] >> asm_simp_tac bool_ss [Abbr `bb`, TAKE_EL_SNOC, SNOC_APPEND]) >>
  `advance (visited n) n =
    (FST (visited n) \/ FST (ricf_pass_block rule st fn acc post bb),
     FST (SND (ricf_pass_block rule st fn acc post bb)),
     acc ++ [SND (SND (ricf_pass_block rule st fn acc post bb))])` by
    (Cases_on `visited n` >> PairCases_on `r` >>
     fs[Abbr `advance`, Abbr `st`, Abbr `acc`, Abbr `post`, Abbr `bb`, ADD1]) >>
  simp[] >> strip_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [GSYM APPEND_ASSOC, APPEND]) >> conj_tac
  >- (fs[Abbr `live`, APPEND] >> metis_tac[]) >>
  simp_tac bool_ss [GSYM APPEND_ASSOC] >>
  fs[Abbr `live`, Abbr `post`, APPEND] >> simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND]
QED

Triviality ricf_transform_invariant:
  keep fn /\
  (!ctx cur. ctx.icf_dfg = dfg_build_function cur /\ keep cur ==>
     keep (SND (SND (ricf_function_step rule ctx cur)))) /\
  (!cur. keep cur ==> out_ok cur /\ out_ok (clear_nops_function cur)) ==>
  out_ok (ricf_transform_function rule fn_meta ctx_fns rma fn)
Proof
  strip_tac >> simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance (T,ctx0,fn)` >>
  Cases_on `OWHILE guard advance (T,ctx0,fn)` >> simp[] >>
  rename1 `OWHILE guard advance _ = SOME result` >> PairCases_on `result` >>
  `keep result2` by
    (mp_tac (OWHILE_INV_IND
      |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
      |> Q.INST [`P` |-> `\(changed,ctx,cur).
           ctx.icf_dfg = dfg_build_function cur /\ keep cur`]
      |> Q.SPECL [`guard`, `advance`, `(T,ctx0,fn)`]) >>
     impl_tac
     >- (simp[Abbr `ctx0`, icf_build_ctx_def] >> gen_tac >> PairCases_on `x` >>
         simp[Abbr `guard`, Abbr `advance`] >>
         Cases_on `ricf_function_step rule x1 x2` >> PairCases_on `r` >>
         simp[] >> qpat_x_assum `!ctx cur. _` (qspecl_then [`x1`,`x2`] mp_tac) >>
         mp_tac (Q.INST [`ctx` |-> `x1`,`fn` |-> `x2`] ricf_step_live_trace) >>
         simp[]) >>
     disch_then (qspec_then `(result0,result1,result2)` mp_tac) >> simp[]) >>
  simp[pairTheory.UNCURRY] >> rw[] >> metis_tac[]
QED

Triviality ricf_round_preserves_labels:
  fn_labels (SND (SND (ricf_function_step rule ctx fn))) = fn_labels fn
Proof
  mp_tac (CONJUNCT1 (BETA_RULE ricf_step_live_trace)) >>
  disch_then (mp_tac o MATCH_MP (BETA_RULE ricf_trace_blocks_ids)) >>
  disch_then (mp_tac o AP_TERM ``MAP (FST : string # num list -> string)``) >>
  simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Triviality ricf_step_edits:
  ctx.icf_dfg = dfg_build_function fn /\ fn_inst_ids_distinct fn ==>
  ricf_function_edit fn (SND (SND (ricf_function_step rule ctx fn))) /\
  LIST_REL ricf_outputs_edit (fn_insts fn) (fn_insts (SND (SND (ricf_function_step rule ctx fn))))
Proof
  strip_tac >>
  mp_tac (CONJUNCT1 (BETA_RULE ricf_step_live_trace)) >> simp[] >> strip_tac >>
  conj_tac
  >- (simp[ricf_function_edit_def, ricf_function_step_def, pairTheory.UNCURRY, LET_THM] >>
      fs[ricf_function_step_def, pairTheory.UNCURRY, LET_THM, LIST_REL_EL_EQN] >> metis_tac[]) >>
  simp[fn_insts_def] >> irule ricf_outputs_blocks >>
  fs[LIST_REL_EL_EQN] >> metis_tac[ricf_block_trace_outputs_rel, LIST_REL_EL_EQN]
QED

Theorem ricf_transform_fn_labels:
  fn_labels (ricf_transform_function rule fn_meta ctx_fns rma fn) = fn_labels fn
Proof
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur. fn_labels cur = fn_labels fn`,
                           `out_ok` |-> `\cur. fn_labels cur = fn_labels fn`]
    ricf_transform_invariant)) >>
  simp[ricf_round_preserves_labels] >>
  simp[fn_labels_def, clear_nops_function_def, MAP_MAP_o, o_DEF, clear_nops_block_def]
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
  (!i j. ricf_inst_edit i j /\ P i ==> P j) /\ EVERY P (fn_insts fn) ==>
  EVERY P (fn_insts (ricf_transform_function rule fn_meta ctx_fns rma fn))
Proof
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  strip_tac >> simp[] >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ EVERY P (fn_insts cur)`,
    `out_ok` |-> `\cur. EVERY P (fn_insts cur)`] ricf_transform_invariant)) >>
  fs[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `ricf_function_edit cur (SND (SND (ricf_function_step rule ctx cur)))` by
        metis_tac[ricf_step_edits] >>
      conj_tac
      >- (drule ricf_function_edit_ids >> simp[]) >>
      drule_all ricf_edit_every >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]
QED

Theorem ricf_transform_function_add_label_first:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts (ricf_transform_function rule fn_meta ctx_fns rma fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |->
    `\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]`]
    ricf_transform_function_every)) >>
  simp[ricf_inst_edit_def] >> rpt strip_tac >> gvs[]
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
  fn_inst_ids_distinct fn /\ NOP NOTIN ops /\ icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (ricf_transform_function rule fn_meta ctx_fns rma fn) /\
  fn_inst_ids_distinct (ricf_transform_function rule fn_meta ctx_fns rma fn)
Proof
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  strip_tac >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ icf_outputs_single_def ops cur`,
    `out_ok` |-> `\cur. icf_outputs_single_def ops cur /\ fn_inst_ids_distinct cur`]
      ricf_transform_invariant)) >>
  simp[icf_outputs_single_def_clear_nops] >>
  reverse conj_tac
  >- (simp[fn_insts_clear_nops_filter] >>
      metis_tac[sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  rpt strip_tac >>
  `fn_inst_ids_distinct cur` by metis_tac[] >>
  drule_all ricf_step_edits >> strip_tac >>
  metis_tac[ricf_function_edit_ids, ricf_step_single_writers]
QED

Theorem ricf_transform_function_single_writers:
  fn_inst_ids_distinct fn /\ NOP NOTIN ops /\ icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (ricf_transform_function rule fn_meta ctx_fns rma fn)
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
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands)) (fn_insts fn) ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    (fn_insts (ricf_transform_function rule fn_meta ctx_fns rma fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST
    [`keep` |-> `\cur. EVERY (\i. Q i.inst_opcode ==>
       EVERY P (DROP 1 i.inst_operands)) (fn_insts cur)`,
     `out_ok` |-> `\cur. EVERY (\i. Q i.inst_opcode ==>
       EVERY P (DROP 1 i.inst_operands)) (fn_insts cur)`]
    ricf_transform_invariant)) >>
  fs[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`ctx` |-> `ctx`,`fn` |-> `cur`] (CONJUNCT1 (BETA_RULE ricf_step_live_trace))) >>
      simp[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP] >>
      fs[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP] >>
      simp[LIST_REL_EL_EQN] >> strip_tac >>
      PURE_ONCE_REWRITE_TAC[EVERY_EL] >> rpt strip_tac >>
      qpat_x_assum `!n. n < LENGTH cur.fn_blocks ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- fs[] >>
      strip_tac >> BETA_TAC >>
      drule ricf_block_trace_arg_every >>
      disch_then (qspecl_then [`Q`,`P`] irule) >>
      fs[EVERY_EL] >> metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]
QED
