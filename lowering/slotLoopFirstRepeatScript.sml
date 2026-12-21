Theory slotLoopFirstRepeat
Ancestors
  context compileEnv emitHelper emitHelperProps fragExec stmtLoweringMono exprLoweringProps
  firstRepeatCfg firstRepeatCfgWalk loweringFirstRepeatCompose cfgTransform venomWf venomInst venomState
  loweringStateRelDefs slotBodyFirstRepeat bodyFullStoreSlotsStaticLayout
  loweringFirstRepeatFragments runtimePeakMemoryCode
  loweringCopyLoopRegions wordCopyFirstRepeat
  loweringReservedLoopScope
  aggregateTypedCopyRawShape list rich_list pred_set arithmetic relation

Triviality begin_slot_loop_edges:
  begin_slot_loop prefix count_op sa = ((counter,header,exit_lbl),sb) ==>
  ?header_bb preheader_bb.
    sb.cs_blocks = header_bb :: preheader_bb :: sa.cs_blocks /\
    header_bb.bb_label = header /\
    bb_succs header_bb = [sb.cs_current_bb; exit_lbl] /\
    preheader_bb.bb_label = sa.cs_current_bb /\
    bb_succs preheader_bb = [header] /\
    header = fresh_label_output (prefix ++ "_cond") sa.cs_next_label /\
    sb.cs_current_bb = fresh_label_output (prefix ++ "_body") (sa.cs_next_label + 1) /\
    exit_lbl = fresh_label_output (prefix ++ "_exit") (sa.cs_next_label + 2) /\
    sb.cs_next_label = sa.cs_next_label + 3 /\ sb.cs_current_insts = []
Proof
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_inst_def, emit_op_def, emit_def, new_block_def,
       fresh_label_def, fresh_var_def, fresh_id_def] >>
  strip_tac >> gvs[] >>
  `fresh_label_output (prefix ++ "_exit") (sa.cs_next_label + 2) <>
   fresh_label_output (prefix ++ "_body") (sa.cs_next_label + 1)` by
    (strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  Cases_on `sa.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def,
       get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond]
QED

Triviality end_slot_loop_edges:
  end_slot_loop (counter,header,exit_lbl) sa = ((),sb) ==>
  ?latch_bb.
    sb.cs_blocks = latch_bb :: sa.cs_blocks /\
    latch_bb.bb_label = sa.cs_current_bb /\
    bb_succs latch_bb = [header] /\
    sb.cs_current_bb = exit_lbl /\ sb.cs_current_insts = [] /\
    sb.cs_next_label = sa.cs_next_label
Proof
  simp[end_slot_loop_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_inst_def, emit_op_def, emit_def, new_block_def,
       fresh_var_def, fresh_id_def] >>
  strip_tac >> gvs[] >>
  Cases_on `sa.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def,
       get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond]
QED

Theorem slot_loop_exit_path:
  begin_slot_loop prefix count_op st = ((counter,header,exit_lbl),body_st) /\
  end_slot_loop (counter,header,exit_lbl) latch_st = ((),exit_st) /\
  cs_extends st body_st /\ cs_extends body_st exit_st /\
  fn_has_code st exit_st fn ==>
  RTC (fn_succ fn) st.cs_current_bb exit_st.cs_current_bb
Proof
  strip_tac >> drule_then strip_assume_tac begin_slot_loop_edges >>
  drule_then strip_assume_tac end_slot_loop_edges >>
  `fn_has_code st body_st fn` by metis_tac[fn_has_code_split] >>
  `emitted_blocks st body_st = [header_bb;preheader_bb]` by
    (irule emitted_blocks_append >> simp[]) >>
  `lookup_block header fn.fn_blocks = SOME header_bb /\
   lookup_block st.cs_current_bb fn.fn_blocks = SOME preheader_bb` by
    (fs[fn_has_code_def] >> metis_tac[]) >>
  irule (cj 2 RTC_RULES_RIGHT1) >> qexists_tac `header` >> reverse conj_tac
  >- (irule RTC_SINGLE >> simp[fn_succ_def] >> qexists_tac `preheader_bb` >> simp[]) >>
  simp[fn_succ_def] >> qexists_tac `header_bb` >> simp[]
QED

Theorem compile_copy_elements_to_slots_loop:
  compile_copy_elements_to_slots cenv src slot elem count_op transient sa = ((),sd) ==>
  ?counter header exit_lbl sb sc copy_start src_elem slot_elem.
    begin_slot_loop "dyn" count_op sa = ((counter,header,exit_lbl),sb) /\
    copy_start.cs_blocks = sb.cs_blocks /\ copy_start.cs_current_bb = sb.cs_current_bb /\
    copy_start.cs_next_label = sb.cs_next_label /\
    EVERY (\i. ~is_terminator i.inst_opcode) copy_start.cs_current_insts /\
    compile_store_slots cenv src_elem slot_elem elem transient copy_start = ((),sc) /\
    end_slot_loop (counter,header,exit_lbl) sc = ((),sd)
Proof
  simp_tac bool_ss [Once compile_store_slots_def, comp_bind_def,
       comp_ignore_bind_def, LET_THM] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `begin_slot_loop _ _ _ = (loop_pair, _)` >>
  PairCases_on `loop_pair` >>
  rpt (goal_assum (drule_at Any)) >>
  drule begin_slot_loop_edges >> strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def, mk_inst_def, is_terminator_def]
QED

Theorem compile_store_empty_slots_fixed_loop:
  is_abi_dynamic cenv.ce_struct_fields (ArrayT elem (Fixed n)) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  compile_store_empty_slots cenv slot (ArrayT elem (Fixed n)) store_op sa = ((),sd) ==>
  ?counter header exit_lbl sb sc clear_start elem_slot.
    begin_slot_loop "clear_elements" (Lit (n2w n)) sa = ((counter,header,exit_lbl),sb) /\
    clear_start.cs_blocks = sb.cs_blocks /\ clear_start.cs_current_bb = sb.cs_current_bb /\
    clear_start.cs_next_label = sb.cs_next_label /\
    EVERY (\i. ~is_terminator i.inst_opcode) clear_start.cs_current_insts /\
    compile_store_empty_slots cenv elem_slot elem store_op clear_start = ((),sc) /\
    end_slot_loop (counter,header,exit_lbl) sc = ((),sd)
Proof
  simp_tac bool_ss [Once compile_store_empty_slots_def, is_bytestring_type_def,
       vyperASTTheory.type_case_def, LET_THM] >>
  rpt strip_tac >> gvs[] >> pop_assum mp_tac >>
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, LET_THM] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `begin_slot_loop _ _ _ = (loop_pair, _)` >>
  PairCases_on `loop_pair` >>
  rpt (goal_assum (drule_at Any)) >>
  drule begin_slot_loop_edges >> strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def, mk_inst_def, is_terminator_def]
QED

Theorem copy_elements_to_slots_exit_path:
  compile_copy_elements_to_slots cenv src slot elem count_op transient st = ((),st') /\
  fn_has_code st st' fn ==>
  RTC (fn_succ fn) st.cs_current_bb st'.cs_current_bb
Proof
  strip_tac >> drule_then strip_assume_tac compile_copy_elements_to_slots_loop >>
  `cs_extends sb copy_start` by
    (drule_then strip_assume_tac begin_slot_loop_edges >> irule cs_extends_same_block >> simp[]) >>
  `cs_extends st sb /\ cs_extends copy_start sc /\ cs_extends sc st'` by
    metis_tac[ci_mono_slot_loops, cj 1 ci_mono_compile_store_slots, ci_mono_def, pairTheory.SND] >>
  `cs_extends sb st'` by metis_tac[cs_extends_trans] >>
  drule_all slot_loop_exit_path >> simp[]
QED

Theorem slot_loop_header_region:
  begin_slot_loop prefix count_op sa = ((counter,header,exit_lbl),sb) /\
  cs_extends sb sc /\
  end_slot_loop (counter,header,exit_lbl) sc = ((),sd) /\
  func.fn_blocks = prefix_blocks ++ REVERSE (emitted_blocks sa sd) ++ suffix_blocks /\
  ALL_DISTINCT (fn_labels func) /\
  (!bb. MEM bb (emitted_blocks sb sc) ==> ~MEM header (bb_succs bb)) /\
  (!bb. MEM bb (prefix_blocks ++ suffix_blocks) ==>
    ~MEM header (bb_succs bb) /\ ~MEM sc.cs_current_bb (bb_succs bb) /\
    !inside. MEM inside (emitted_blocks sb sc) ==>
      ~MEM inside.bb_label (bb_succs bb)) ==>
  fn_cfg_edge func sc.cs_current_bb header /\ num_preds func header = 2 /\
  ?inside. inside sc.cs_current_bb /\
    (!entry. fn_entry_label func = SOME entry ==> ~inside entry) /\
    (!p q. fn_cfg_edge func p q /\ inside q /\ q <> header ==> inside p)
Proof
  strip_tac >>
  drule begin_slot_loop_edges >> strip_tac >>
  drule end_slot_loop_edges >> strip_tac >>
  `sc.cs_blocks = emitted_blocks sb sc ++ sb.cs_blocks` by
    (qpat_x_assum `cs_extends sb sc`
       (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
     metis_tac[emitted_blocks_append]) >>
  `emitted_blocks sa sd =
     [latch_bb] ++ emitted_blocks sb sc ++ [header_bb; preheader_bb]` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  qabbrev_tac `body_blocks = REVERSE (emitted_blocks sb sc)` >>
  `func.fn_blocks = prefix_blocks ++ [preheader_bb] ++
     (header_bb :: (body_blocks ++ [latch_bb])) ++ suffix_blocks` by
    simp[REVERSE_APPEND, APPEND_ASSOC] >>
  qpat_x_assum `func.fn_blocks = _ ++ REVERSE _ ++ _` kall_tac >>
  `header <> sb.cs_current_bb /\ header <> exit_lbl` by
    (rpt strip_tac >> gvs[] >> imp_res_tac fresh_label_output_inj >> fs[]) >>
  qpat_x_assum `header = fresh_label_output _ _` kall_tac >>
  qpat_x_assum `exit_lbl = fresh_label_output _ _` kall_tac >>
  qpat_x_assum `sb.cs_current_bb = fresh_label_output _ _` kall_tac >>
  conj_tac >- (simp[fn_cfg_edge_def] >> qexists_tac `latch_bb` >> simp[]) >>
  conj_tac
  >- (simp[num_preds_def, block_preds_def, FILTER_APPEND] >>
      `FILTER (\bb. MEM header (bb_succs bb)) prefix_blocks = [] /\
       FILTER (\bb. MEM header (bb_succs bb)) suffix_blocks = [] /\
       FILTER (\bb. MEM header (bb_succs bb)) body_blocks = []` suffices_by
        simp[] >>
      simp[FILTER_EQ_NIL, EVERY_MEM, Abbr `body_blocks`, MEM_REVERSE] >>
      metis_tac[MEM_APPEND]) >>
  qexists_tac `\l. MEM l
    (MAP (\bb. bb.bb_label) (header_bb :: (body_blocks ++ [latch_bb])))` >>
  simp[] >> conj_tac
  >- (qpat_x_assum `ALL_DISTINCT (fn_labels func)` mp_tac >>
      simp[fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND,
           fn_entry_label_def, entry_block_def] >>
      Cases_on `prefix_blocks` >> gvs[MEM_MAP] >> metis_tac[]) >>
  simp[fn_cfg_edge_def, MEM_MAP, Abbr `body_blocks`, MEM_REVERSE] >>
  rpt strip_tac >> gvs[MEM_REVERSE] >> metis_tac[]
QED

Triviality nested_slot_loop_edges:
  begin_slot_loop outer_prefix outer_count sa = ((oc,oh,ox),sb) /\
  pre_inner.cs_blocks = sb.cs_blocks /\
  pre_inner.cs_current_bb = sb.cs_current_bb /\
  pre_inner.cs_next_label = sb.cs_next_label /\
  begin_slot_loop inner_prefix inner_count pre_inner = ((ic,ih,ix),sc) /\
  pre_close.cs_blocks = sc.cs_blocks /\
  pre_close.cs_current_bb = sc.cs_current_bb /\
  end_slot_loop (ic,ih,ix) pre_close = ((),sd) /\
  end_slot_loop (oc,oh,ox) sd = ((),se) ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) (emitted_blocks sa se) =
    [(ix,[oh]); (sc.cs_current_bb,[ih]); (ih,[sc.cs_current_bb;ix]);
     (sb.cs_current_bb,[ih]); (oh,[sb.cs_current_bb;ox]);
     (sa.cs_current_bb,[oh])] /\
  se.cs_current_bb = ox /\ se.cs_current_insts = []
Proof
  rpt strip_tac >>
  imp_res_tac begin_slot_loop_edges >>
  imp_res_tac end_slot_loop_edges >>
  gvs[emitted_blocks_def, TAKE_LENGTH_APPEND]
QED

Triviality fresh_slot_labels_eq:
  fresh_label_output suffix k = fresh_label_output suffix' k' <=>
    suffix = suffix' /\ k = k'
Proof
  metis_tac[fresh_label_output_inj]
QED

Triviality fresh_slot_label_neq_current:
  compile_state_ok sa /\ sa.cs_next_label <= n ==>
  fresh_label_output suffix n <> sa.cs_current_bb
Proof
  rw[compile_state_ok_def, bound_labels_def, IN_DISJOINT] >>
  metis_tac[fresh_label_output_in_future]
QED

Theorem slot_loop_regions_from_body:
  compile_state_ok sa /\
  begin_slot_loop prefix count_op sa = ((counter,header,exit_lbl),sb) /\
  cs_extends sb sc /\ end_slot_loop (counter,header,exit_lbl) sc = ((),sd) /\
  func.fn_blocks = REVERSE (emitted_blocks sa sd) /\ ALL_DISTINCT (fn_labels func) /\
  (!bb. MEM bb (emitted_blocks sb sc) ==>
    ~MEM sa.cs_current_bb (bb_succs bb) /\ ~MEM header (bb_succs bb)) /\
  DISJOINT (header INSERT sc.cs_current_bb INSERT
    set (MAP (\bb. bb.bb_label) (emitted_blocks sb sc))) exposed /\
  lowering_loop_regions (header INSERT sb.cs_current_bb INSERT exit_lbl INSERT exposed)
    (func with fn_blocks := REVERSE (emitted_blocks sb sc)) ==>
  lowering_loop_regions exposed func
Proof
  strip_tac >> drule begin_slot_loop_edges >> strip_tac >>
  drule end_slot_loop_edges >> strip_tac >>
  `sc.cs_blocks = emitted_blocks sb sc ++ sb.cs_blocks` by
    (qpat_x_assum `cs_extends sb sc` (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
     metis_tac[emitted_blocks_append]) >>
  `emitted_blocks sa sd = [latch_bb] ++ emitted_blocks sb sc ++ [header_bb;preheader_bb]` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  `sa.cs_current_bb <> sb.cs_current_bb /\ sa.cs_current_bb <> exit_lbl /\
   header <> sb.cs_current_bb /\ header <> exit_lbl` by
    (fs[fresh_slot_labels_eq] >> metis_tac[fresh_slot_label_neq_current,
      fresh_slot_labels_eq, arithmeticTheory.LESS_EQ_ADD]) >>
  qpat_x_assum `header = fresh_label_output _ _` kall_tac >>
  qpat_x_assum `exit_lbl = fresh_label_output _ _` kall_tac >>
  qpat_x_assum `sb.cs_current_bb = fresh_label_output _ _` kall_tac >>
  irule lowering_loop_regions_enclose_child >>
  conj_tac >- first_assum ACCEPT_TAC >>
  map_every qexists_tac [`sb.cs_current_bb`,`func with fn_blocks := REVERSE (emitted_blocks sb sc)`,
                         `exit_lbl`,`header_bb`,`latch_bb`,`preheader_bb`] >>
  fs[REVERSE_APPEND, APPEND_ASSOC, fn_labels_def, MAP_REVERSE, LIST_TO_SET_REVERSE] >>
  metis_tac[]
QED

Theorem nested_slot_loop_first_repeat:
  compile_state_ok sa /\
  begin_slot_loop outer_prefix outer_count sa = ((oc,oh,ox),sb) /\
  pre_inner.cs_blocks = sb.cs_blocks /\
  pre_inner.cs_current_bb = sb.cs_current_bb /\
  pre_inner.cs_next_label = sb.cs_next_label /\
  begin_slot_loop inner_prefix inner_count pre_inner = ((ic,ih,ix),sc) /\
  pre_close.cs_blocks = sc.cs_blocks /\
  pre_close.cs_current_bb = sc.cs_current_bb /\
  end_slot_loop (ic,ih,ix) pre_close = ((),sd) /\
  end_slot_loop (oc,oh,ox) sd = ((),se) /\
  func.fn_blocks = REVERSE (emitted_blocks sa se) ++ [exit_bb] /\
  exit_bb.bb_label = se.cs_current_bb /\ bb_succs exit_bb = [] ==>
  num_preds func oh = 2 /\ num_preds func ih = 2 /\
  (!lbl. fn_first_repeat_label func lbl ==> lbl = oh \/ lbl = ih)
Proof
  strip_tac >> drule_all nested_slot_loop_edges >> strip_tac >>
  `ALL_DISTINCT [sa.cs_current_bb; oh; sb.cs_current_bb; ih;
                 sc.cs_current_bb; ix; ox]` by
    (imp_res_tac begin_slot_loop_edges >>
     gvs[fresh_slot_labels_eq, fresh_slot_label_neq_current]) >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) func.fn_blocks =
     [(sa.cs_current_bb,[oh]); (oh,[sb.cs_current_bb;ox]);
      (sb.cs_current_bb,[ih]); (ih,[sc.cs_current_bb;ix]);
      (sc.cs_current_bb,[ih]); (ix,[oh]); (ox,[])]` by
    simp[MAP_REVERSE] >>
  `fn_entry_label func = SOME sa.cs_current_bb` by
    (qpat_x_assum `func.fn_blocks = _` (K ALL_TAC) >>
     qpat_x_assum `MAP _ func.fn_blocks = _`
       (mp_tac o AP_TERM ``MAP (FST : string # string list -> string)``) >>
     Cases_on `func.fn_blocks` >>
     simp[MAP_MAP_o, combinTheory.o_DEF, fn_entry_label_def, entry_block_def]) >>
  `!lbl. num_preds func lbl =
     LENGTH (FILTER (\row. MEM lbl (SND row))
       [(sa.cs_current_bb,[oh]); (oh,[sb.cs_current_bb;ox]);
        (sb.cs_current_bb,[ih]); (ih,[sc.cs_current_bb;ix]);
        (sc.cs_current_bb,[ih]); (ix,[oh]); (ox,[])])` by
    (rpt gen_tac >>
     qpat_x_assum `MAP _ func.fn_blocks = _` (mp_tac o AP_TERM
       ``\rows : (string # string list) list.
         LENGTH (FILTER (\row. MEM lbl (SND row)) rows)``) >>
     simp[num_preds_def, block_preds_def, FILTER_MAP, combinTheory.o_DEF]) >>
  `num_preds func sa.cs_current_bb = 0` by fs[] >>
  qpat_x_assum `num_preds func _ = 0`
    (assume_tac o REWRITE_RULE [num_preds_def, LENGTH_NIL]) >>
  `!src entry. fn_entry_label func = SOME entry ==> ~fn_cfg_edge func src entry` by
    (rpt strip_tac >>
     qpat_x_assum `fn_cfg_edge _ _ _`
       (strip_assume_tac o REWRITE_RULE [fn_cfg_edge_def]) >>
     rename1 `MEM source_bb func.fn_blocks` >>
     `MEM source_bb (block_preds func entry)` by
       (simp_tac bool_ss [block_preds_def, MEM_FILTER] >> simp[]) >>
     gvs[]) >>
  `num_preds func oh = 2 /\ num_preds func ih = 2` by fs[] >>
  simp[] >> rpt strip_tac >>
  drule_all fn_first_repeat_label_num_preds_lower_bound >>
  fs[] >> rpt (IF_CASES_TAC >> fs[])
QED

Triviality slot_body_no_header_edge:
  begin_slot_loop prefix count_op sa = ((counter,header,exit_lbl),sb) /\
  copy_start.cs_blocks = sb.cs_blocks /\ cs_extends copy_start sc /\
  (!bb lbl. MEM bb (emitted_blocks copy_start sc) /\ MEM lbl (bb_succs bb) ==>
    lbl = sc.cs_current_bb \/
    MEM lbl (MAP (\b. b.bb_label) (emitted_blocks copy_start sc))) /\
  end_slot_loop (counter,header,exit_lbl) sc = ((),sd) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (emitted_blocks sa sd)) ==>
  !bb. MEM bb (emitted_blocks sb sc) ==> ~MEM header (bb_succs bb)
Proof
  strip_tac >>
  drule begin_slot_loop_edges >> strip_tac >>
  drule end_slot_loop_edges >> strip_tac >>
  qpat_x_assum `header = fresh_label_output _ _` kall_tac >>
  `sc.cs_blocks = emitted_blocks sb sc ++ sb.cs_blocks` by
    (qpat_x_assum `cs_extends copy_start sc` (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
     drule emitted_blocks_append >> simp[emitted_blocks_def]) >>
  `emitted_blocks sa sd =
     [latch_bb] ++ emitted_blocks sb sc ++ [header_bb; preheader_bb]` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  `emitted_blocks copy_start sc = emitted_blocks sb sc` by
    (qpat_x_assum `copy_start.cs_blocks = _`
       (fn th => simp_tac std_ss [th, emitted_blocks_def])) >>
  `sc.cs_current_bb <> header /\
   ~MEM header (MAP (\bb. bb.bb_label) (emitted_blocks sb sc))` by
    (gvs[ALL_DISTINCT_APPEND, MAP_APPEND] >> strip_tac >> res_tac >> fs[]) >>
  rpt strip_tac >>
  `MEM bb (emitted_blocks copy_start sc)` by simp[] >>
  qpat_x_assum `!bb lbl. MEM _ (emitted_blocks copy_start sc) /\ _ ==> _`
    (mp_tac o Q.SPECL [`bb`,`header`]) >>
  qpat_x_assum `emitted_blocks copy_start sc = _` SUBST_ALL_TAC >> simp[]
QED

Theorem slot_copy_body_no_header_edge:
  begin_slot_loop prefix count_op sa = ((counter,header,exit_lbl),sb) /\
  copy_start.cs_blocks = sb.cs_blocks /\
  EVERY (\i. ~is_terminator i.inst_opcode) copy_start.cs_current_insts /\
  compile_store_slots cenv src dst ty tr copy_start = ((),sc) /\
  end_slot_loop (counter,header,exit_lbl) sc = ((),sd) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (emitted_blocks sa sd)) ==>
  !bb. MEM bb (emitted_blocks sb sc) ==> ~MEM header (bb_succs bb)
Proof
  strip_tac >>
  `cs_extends copy_start sc` by
    (drule store_slots_fragment_syntax_shape >> simp[]) >>
  gen_tac >> DISCH_TAC >>
  irule slot_body_no_header_edge >>
  rpt (goal_assum (drule_at Any)) >>
  rpt strip_tac >>
  drule_all store_slots_emitted_successor >> strip_tac >> simp[] >>
  simp_tac std_ss [MEM_MAP] >>
  qpat_x_assum `MEM _ (MAP _ (FRONT _))`
    (strip_assume_tac o SIMP_RULE std_ss [MEM_MAP]) >>
  `emitted_blocks copy_start sc <> []` by (strip_tac >> fs[]) >>
  metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem slot_clear_body_no_header_edge:
  begin_slot_loop prefix count_op sa = ((counter,header,exit_lbl),sb) /\
  clear_start.cs_blocks = sb.cs_blocks /\
  EVERY (\i. ~is_terminator i.inst_opcode) clear_start.cs_current_insts /\
  (op = SSTORE \/ op = TSTORE) /\
  compile_store_empty_slots cenv dst ty op clear_start = ((),sc) /\
  end_slot_loop (counter,header,exit_lbl) sc = ((),sd) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (emitted_blocks sa sd)) ==>
  !bb. MEM bb (emitted_blocks sb sc) ==> ~MEM header (bb_succs bb)
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all clear_slots_control_region >> strip_tac >>
  gen_tac >> DISCH_TAC >>
  irule slot_body_no_header_edge >>
  rpt (goal_assum (drule_at Any)) >>
  rpt strip_tac >> res_tac >> fs[]
QED

Triviality slot_loop_body_state_ok:
  compile_state_ok a /\
  begin_slot_loop name count_op a = ((ctr,head,exit_label),start) /\
  b.cs_blocks = start.cs_blocks /\ b.cs_current_bb = start.cs_current_bb /\
  b.cs_next_label = start.cs_next_label ==>
  compile_state_ok b /\ exit_label NOTIN bound_labels b /\
  exit_label NOTIN compiler_labels_future b.cs_next_label
Proof
  strip_tac >> drule begin_slot_loop_edges >> strip_tac >>
  `!n i. a.cs_next_label <= i ==> fresh_label_output n i NOTIN bound_labels a` by
    (fs[compile_state_ok_def, DISJOINT_ALT] >>
     metis_tac[fresh_label_output_in_future]) >>
  `DISJOINT (bound_labels a) (compiler_labels_future (a.cs_next_label + 3))` by
    (irule DISJOINT_SUBSET >> qexists_tac `compiler_labels_future a.cs_next_label` >>
     fs[compiler_labels_future_antimono, compile_state_ok_def]) >>
  gvs[compile_state_ok_def, bound_labels_def, fresh_label_output_in_future,
      fresh_slot_labels_eq, DISJOINT_INSERT]
QED

Theorem slot_loop_scoped_regions:
  compile_state_ok a /\
  begin_slot_loop name count_op a = ((ctr,head,exit_label),start) /\
  b.cs_blocks = start.cs_blocks /\ b.cs_current_bb = start.cs_current_bb /\
  b.cs_next_label = start.cs_next_label /\
  EVERY (\i. ~is_terminator i.inst_opcode) b.cs_current_insts /\
  peak_emit_step {} b c /\ end_slot_loop (ctr,head,exit_label) c = ((),d) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >> drule_all slot_loop_body_state_ok >> strip_tac >>
  drule begin_slot_loop_edges >> strip_tac >>
  drule end_slot_loop_edges >> strip_tac >>
  `cs_extends b c /\ b.cs_next_label <= c.cs_next_label /\ compile_state_ok c` by
    fs[peak_emit_step_def] >>
  `exit_label NOTIN bound_labels c` by
    (drule peak_bound_labels_append >> fs[peak_emit_step_def, EVERY_MEM] >>
     metis_tac[]) >>
  `exit_label NOTIN compiler_labels_future c.cs_next_label` by
    metis_tac[compiler_labels_future_antimono, SUBSET_DEF] >>
  `compile_state_ok d` by
    gvs[compile_state_ok_def, bound_labels_def, DISJOINT_INSERT] >>
  `bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = []` by
    (irule lowering_open_block_live_no_successor >>
     Cases_on `b.cs_current_insts` >> fs[block_is_terminated_def] >>
     rename1 `b.cs_current_insts = i :: rest` >>
     `MEM (LAST (i::rest)) (i::rest)` by simp[LAST_MEM] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`, `header` |-> `header_bb`,
    `preheader` |-> `preheader_bb`, `latch` |-> `latch_bb`] lowering_counted_loop_regions_scoped) >>
  fs[fresh_label_output_in_future, bb_succs_def]
QED

Theorem slot_copy_elements_regions:
  compile_state_ok a /\
  compile_copy_elements_to_slots ce src dst ty count_op tr a = ((),d) /\
  (!b c x y. compile_state_ok b /\
    compile_store_slots ce x y ty tr b = ((),c) ==>
    lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks b c)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >> drule compile_copy_elements_to_slots_loop >> strip_tac >>
  drule_all slot_loop_body_state_ok >> strip_tac >>
  `peak_emit_step {} copy_start sc` by
    (mp_tac (Q.INST [`st` |-> `copy_start`, `cenv` |-> `ce`, `src` |-> `src_elem`,
       `slot` |-> `slot_elem`, `transient` |-> `tr`] peak_store_slots_copy_step) >>
     simp[peak_copy_step_def]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future copy_start.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks copy_start sc)` by metis_tac[] >>
  irule slot_loop_scoped_regions >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

val compose_copy_region = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
  irule lowering_copy_region_action_ignore_bind >> simp[]]) >> simp[];

Triviality slot_copy_primitives[simp]:
  lowering_copy_region_action (compile_lit_byte_offset addr off) /\
  lowering_copy_region_action (compile_bytestring_word_count src) /\
  lowering_copy_region_action (compile_word_copy_loop_op src dst cnt ld sd ctr) /\
  lowering_copy_region_action (compile_memory_to_storage src dst n) /\
  lowering_copy_region_action (compile_memory_to_transient src dst n)
Proof
  conj_tac >- (Cases_on `off = 0` >> Cases_on `addr` >> simp[compile_lit_byte_offset_def]) >>
  conj_tac >- (simp[compile_bytestring_word_count_def] >> compose_copy_region) >>
  simp[compile_word_copy_loop_op_def, compile_word_copy_loop_def,
       compile_memory_to_storage_def, compile_memory_to_transient_def]
QED

Triviality slot_copy_element_action:
  (!x y. lowering_copy_region_action (compile_store_slots ce x y ty tr)) ==>
  lowering_copy_region_action (compile_copy_elements_to_slots ce src dst ty cnt tr)
Proof
  strip_tac >> simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `compile_copy_elements_to_slots ce src dst ty cnt tr a` >>
  rename1 `compile_copy_elements_to_slots ce src dst ty cnt tr a = (ret_val,out)` >>
  Cases_on `ret_val` >>
  drule compile_copy_elements_to_slots_loop >> strip_tac >>
  drule_all slot_loop_body_state_ok >> strip_tac >>
  drule end_slot_loop_edges >> strip_tac >>
  `peak_emit_step {} a out` by metis_tac[cj 2 peak_store_slots_helper_steps,
      peak_copy_step_def, pairTheory.SND] >>
  `bb_succs <|bb_label := copy_start.cs_current_bb;
              bb_instructions := copy_start.cs_current_insts|> = []` by
    (irule lowering_open_block_live_no_successor >>
     Cases_on `copy_start.cs_current_insts` >> fs[block_is_terminated_def] >>
     rename1 `copy_start.cs_current_insts = i :: rest` >>
     `MEM (LAST (i::rest)) (i::rest)` by simp[LAST_MEM] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `!x y. lowering_copy_region_action _`
    (mp_tac o Q.SPECL [`src_elem`,`slot_elem`]) >>
  simp[lowering_copy_region_action_def] >>
  disch_then (qspec_then `copy_start` mp_tac) >> simp[] >> strip_tac >>
  simp[bb_succs_def] >> gen_tac >>
  mp_tac (Q.INST [`name` |-> `"dyn"`, `count_op` |-> `cnt`, `b` |-> `copy_start`,
    `c` |-> `sc`, `d` |-> `out`, `start` |-> `sb`, `ctr` |-> `counter`,
    `head` |-> `header`, `exit_label` |-> `exit_lbl`] slot_loop_scoped_regions) >>
  simp[]
QED

Theorem slot_store_loop_region_actions:
  (!ce src dst ty tr. lowering_copy_region_action (compile_store_slots ce src dst ty tr)) /\
  (!ce src dst members mo soff tr.
    lowering_copy_region_action (compile_store_slots_members ce src dst members mo soff tr)) /\
  (!ce src dst elem cnt tr.
    lowering_copy_region_action (compile_copy_elements_to_slots ce src dst elem cnt tr))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_slots_def]
  >- suspend "members"
  >> suspend "elements"
QED

Resume slot_store_loop_region_actions[dispatch]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
  Cases_on `tr` >> gvs[] >>
  rpt IF_CASES_TAC >> gvs[] >> compose_copy_region >>
  Cases_on `ty` >> gvs[] >> Cases_on `b` >>
  gvs[] >> compose_copy_region >> gvs[]
QED

Resume slot_store_loop_region_actions[members]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
  compose_copy_region >> gvs[]
QED

Resume slot_store_loop_region_actions[elements]:
  rpt gen_tac >> strip_tac >> irule slot_copy_element_action >>
  rpt gen_tac >> first_x_assum irule >> simp[]
QED

Finalise slot_store_loop_region_actions

Triviality slot_loop_opening_instructions:
  begin_slot_loop name cnt a = ((ctr,head,exit_label),b) ==>
  ?opening header_code.
    b.cs_blocks =
      <|bb_label := head; bb_instructions := header_code|> ::
      <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ opening|> ::
      a.cs_blocks /\
    EVERY (\i. EVERY (\l. l = head \/ l = b.cs_current_bb \/ l = exit_label)
      (get_successors i)) (opening ++ header_code)
Proof
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_inst_def, emit_op_def, emit_def, new_block_def,
       fresh_label_def, fresh_var_def, fresh_id_def] >> strip_tac >> gvs[] >>
  simp[GSYM APPEND_ASSOC, GSYM CONS_APPEND] >>
  rpt (goal_assum (drule_at Any)) >>
  simp[get_successors_def, mk_inst_def, get_label_def, is_terminator_def]
QED

Triviality slot_loop_closing_instructions:
  end_slot_loop (ctr,head,exit_label) c = ((),d) ==>
  ?closing.
    d.cs_blocks =
      <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts ++ closing|> ::
      c.cs_blocks /\
    EVERY (\i. EVERY (\l. l = head) (get_successors i)) closing
Proof
  simp[end_slot_loop_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_inst_def, emit_op_def, emit_def, new_block_def,
       fresh_var_def, fresh_id_def] >> strip_tac >> gvs[] >>
  simp[GSYM APPEND_ASSOC, GSYM CONS_APPEND] >>
  rpt (goal_assum (drule_at Any)) >>
  simp[get_successors_def, mk_inst_def, get_label_def, is_terminator_def]
QED

Triviality slot_loop_emits:
  compile_state_ok a /\ begin_slot_loop name cnt a = ((ctr,head,exit_label),b) /\
  peak_emit_step {} b c /\ end_slot_loop (ctr,head,exit_label) c = ((),d) ==>
  peak_emit_step {} a d
Proof
  strip_tac >> drule begin_slot_loop_edges >> strip_tac >>
  drule end_slot_loop_edges >> strip_tac >>
  drule slot_loop_opening_instructions >> strip_tac >>
  drule slot_loop_closing_instructions >> strip_tac >>
  `EVERY (\i. EVERY (\l. l = head \/ l = b.cs_current_bb \/ l = exit_label)
    (get_successors i)) (opening ++ header_code ++ closing)` by
    (qpat_x_assum `EVERY _ (opening ++ header_code)` mp_tac >>
     qpat_x_assum `EVERY _ closing` mp_tac >>
     PURE_REWRITE_TAC [EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  qpat_x_assum `b.cs_blocks = header_bb::preheader_bb::a.cs_blocks` kall_tac >>
  qpat_x_assum `d.cs_blocks = latch_bb::c.cs_blocks` kall_tac >>
  mp_tac (Q.INST [`hn` |-> `name ++ "_cond"`, `bn` |-> `name ++ "_body"`,
    `en` |-> `name ++ "_exit"`] lowering_reserved_loop_emits) >>
  qpat_x_assum `EVERY _ (opening ++ header_code ++ closing)` mp_tac >>
  asm_simp_tac bool_ss []
QED

Theorem closed_slot_loop_region_action:
  (!ctr. lowering_copy_region_action (work ctr)) ==>
  lowering_copy_region_action
    (do loop <- begin_slot_loop name cnt; work (FST loop); end_slot_loop loop od)
Proof
  strip_tac >> PURE_REWRITE_TAC [lowering_copy_region_action_def] >>
  gen_tac >> strip_tac >>
  simp[comp_bind_def, comp_ignore_bind_def] >> rpt (pairarg_tac >> fs[]) >>
  rename1 `begin_slot_loop name cnt a = (loop_data,b)` >>
  PairCases_on `loop_data` >> gvs[] >>
  rename1 `begin_slot_loop name cnt a = ((ctr,head,exit_label),b)` >>
  rename1 `work ctr b = (ignored,c)` >>
  drule begin_slot_loop_edges >> strip_tac >>
  `compile_state_ok b` by
    (mp_tac (Q.INST [`start` |-> `b`, `count_op` |-> `cnt`]
      slot_loop_body_state_ok) >> simp[]) >>
  Cases_on `end_slot_loop (ctr,head,exit_label) c` >>
  rename1 `end_slot_loop (ctr,head,exit_label) c = (ret_val,d)` >>
  Cases_on `ret_val` >> drule end_slot_loop_edges >> strip_tac >>
  qpat_x_assum `!ctr. lowering_copy_region_action (work ctr)` (mp_tac o Q.SPEC `ctr`) >>
  simp[lowering_copy_region_action_def] >> disch_then (qspec_then `b` mp_tac) >>
  simp[bb_succs_def] >> strip_tac >>
  `peak_emit_step {} a d` by (irule slot_loop_emits >> metis_tac[]) >>
  simp[] >> gen_tac >>
  mp_tac (Q.INST [`start` |-> `b`, `count_op` |-> `cnt`] slot_loop_scoped_regions) >>
  simp[]
QED

Triviality scalar_clear_slot_region_action[simp]:
  !n dst off. (opc = SSTORE \/ opc = TSTORE) ==>
  lowering_copy_region_action (clear_slot_words opc dst off n)
Proof
  Induct >> simp[clear_slot_words_def] >>
  rpt gen_tac >> strip_tac >> gvs[] >> compose_copy_region
QED

Triviality clear_fixed_slot_loop_region:
  is_abi_dynamic ce.ce_struct_fields (ArrayT elem (Fixed n)) /\
  acyclic_struct_metadata ce.ce_struct_fields /\ (opc = SSTORE \/ opc = TSTORE) /\
  (!addr. lowering_copy_region_action (compile_store_empty_slots ce addr elem opc)) ==>
  lowering_copy_region_action (compile_store_empty_slots ce dst (ArrayT elem (Fixed n)) opc)
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `compile_store_empty_slots ce dst (ArrayT elem (Fixed n)) opc =
    (do loop <- begin_slot_loop "clear_elements" (Lit (n2w n));
        (do off <- emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce elem DIV 32))];
            addr <- emit_op ADD [dst;off];
            compile_store_empty_slots ce addr elem opc od);
        end_slot_loop loop od)` by
    (simp[Once compile_store_empty_slots_def, comp_bind_assoc, comp_ignore_bind_def,
          is_bytestring_type_def]) >>
  asm_rewrite_tac [] >>
  irule (BETA_RULE (Q.INST [`work` |->
    `\ctr. do off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes ce elem DIV 32))];
              addr <- emit_op ADD [dst;off];
              compile_store_empty_slots ce addr elem opc od`]
    (INST_TYPE [alpha |-> ``:unit``] closed_slot_loop_region_action))) >>
  gen_tac >> compose_copy_region
QED

Theorem slot_clear_loop_region_actions:
  (!ce dst ty opc. (opc = SSTORE \/ opc = TSTORE) ==>
    lowering_copy_region_action (compile_store_empty_slots ce dst ty opc)) /\
  (!ce dst tys off opc. (opc = SSTORE \/ opc = TSTORE) ==>
    lowering_copy_region_action (compile_clear_slot_members ce dst tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[Once compile_store_empty_slots_def]
  >> suspend "members"
QED

Resume slot_clear_loop_region_actions[dispatch]:
  rpt gen_tac >> strip_tac >> DISCH_TAC >>
  ASM_CASES_TAC ``is_bytestring_type ty \/ (case ty of ArrayT _ (Dynamic _) => T | _ => F)`` >-
    (simp_tac std_ss [Once compile_store_empty_slots_def, LET_THM] >>
     ASM_REWRITE_TAC [] >> gvs[]) >>
  Cases_on `is_abi_dynamic ce.ce_struct_fields ty` >- suspend "dynamic" >>
  Cases_on `type_memory_bytes ce ty DIV 32 < 6` >-
    (simp_tac std_ss [Once compile_store_empty_slots_def, LET_THM] >>
     ASM_REWRITE_TAC [] >> metis_tac[scalar_clear_slot_region_action]) >>
  `compile_store_empty_slots ce dst ty opc =
    (do loop <- begin_slot_loop "clear_words" (Lit (n2w (type_memory_bytes ce ty DIV 32)));
        (do addr <- emit_op ADD [dst; Var (FST loop)];
            emit_void opc [addr;Lit 0w] od);
        end_slot_loop loop od)` by
    (simp[Once compile_store_empty_slots_def, comp_bind_assoc, comp_ignore_bind_def] >> gvs[]) >>
  asm_rewrite_tac [] >>
  irule (BETA_RULE (Q.INST [`work` |->
    `\ctr. do addr <- emit_op ADD [dst; Var ctr]; emit_void opc [addr;Lit 0w] od`]
      (INST_TYPE [alpha |-> ``:unit``] closed_slot_loop_region_action))) >>
  gen_tac >> gvs[] >> compose_copy_region
QED

Resume slot_clear_loop_region_actions[dynamic]:
  Cases_on `acyclic_struct_metadata ce.ce_struct_fields` >| [
    Cases_on `ty` >> gvs[is_bytestring_type_def] >>
    TRY (rename1 `ArrayT elem array_bound` >> Cases_on `array_bound` >>
         gvs[is_bytestring_type_def]),
    simp_tac std_ss [Once compile_store_empty_slots_def, LET_THM] >> fs[]
  ] >>
  FIRST [irule clear_fixed_slot_loop_region >> simp[] >> NO_TAC,
         simp_tac std_ss [Once compile_store_empty_slots_def, LET_THM] >>
         gvs[is_bytestring_type_def]]
QED

Resume slot_clear_loop_region_actions[members]:
  rpt gen_tac >> strip_tac >> DISCH_TAC >>
  simp_tac std_ss [Once compile_store_empty_slots_def] >>
  compose_copy_region >> gvs[]
QED

Finalise slot_clear_loop_region_actions
