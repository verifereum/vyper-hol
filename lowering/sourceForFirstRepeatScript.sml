Theory sourceForFirstRepeat
Ancestors
  loweringFirstRepeatCompose loweringFirstRepeatFragments loweringStateRelDefs runtimePeakMemoryCode
  loweringForwardRegions loweringShapeRules asmSplice stmtLowering compileEnv context
  emitHelper emitHelperProps fragExec venomInst venomState venomWf
  vyperAST finite_map list rich_list pred_set arithmetic

Theorem lowering_loop_regions_for_child:
  whole.fn_blocks = initial :: preheader :: head :: (child.fn_blocks ++ [latch]) /\
  ALL_DISTINCT (fn_labels whole) /\
  bb_succs initial = [preheader.bb_label] /\
  bb_succs preheader = [head.bb_label] /\
  bb_succs head = [body_label; exit_label] /\
  bb_succs latch = [head.bb_label] /\
  ~MEM initial.bb_label [exit_label;body_label] /\
  ~MEM preheader.bb_label [exit_label;body_label] /\
  ~MEM head.bb_label [exit_label;body_label] /\
  (!bb. MEM bb child.fn_blocks ==>
    ~MEM initial.bb_label (bb_succs bb) /\
    ~MEM preheader.bb_label (bb_succs bb) /\
    ~MEM head.bb_label (bb_succs bb)) /\
  DISJOINT (head.bb_label INSERT latch.bb_label INSERT set (fn_labels child))
    (preheader.bb_label INSERT exposed) /\
  lowering_loop_regions
    (head.bb_label INSERT body_label INSERT exit_label INSERT preheader.bb_label INSERT exposed)
    child ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >>
  qabbrev_tac `inner = whole with fn_blocks := preheader :: head :: (child.fn_blocks ++ [latch])` >>
  `ALL_DISTINCT (fn_labels inner) /\ ~MEM initial.bb_label (fn_labels inner) /\
   initial.bb_label <> preheader.bb_label` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels whole)` mp_tac >>
     simp[Abbr `inner`, fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `lowering_loop_regions (preheader.bb_label INSERT exposed) inner` by
    (irule lowering_loop_regions_enclose_child >> simp[] >>
     map_every qexists_tac [`body_label`,`child`,`exit_label`,`head`,`latch`,`preheader`] >>
     fs[Abbr `inner`, DISJOINT_INSERT, DISJOINT_ALT] >> metis_tac[]) >>
  `lowering_loop_regions UNIV (whole with fn_blocks := [initial])` by
    (irule lowering_loop_regions_singleton >> qexists_tac `initial` >> simp[]) >>
  irule lowering_loop_regions_append >>
  map_every qexists_tac [`UNIV`,`preheader.bb_label INSERT exposed`,
                         `whole with fn_blocks := [initial]`,`inner`] >>
  simp[Abbr `inner`, fn_labels_def, fn_cfg_edge_def, SUBSET_DEF, MAP_APPEND] >>
  fs[fn_labels_def, MAP_APPEND] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem lowering_loop_regions_for_blocks:
  whole.fn_blocks = initial :: preheader :: head :: (body_fn.fn_blocks ++ [tail;latch]) /\
  ALL_DISTINCT (fn_labels whole) /\
  bb_succs initial = [preheader.bb_label] /\
  bb_succs preheader = [head.bb_label] /\
  bb_succs head = [body_label; exit_label] /\
  bb_succs latch = [head.bb_label] /\
  ~MEM initial.bb_label [exit_label;body_label] /\
  ~MEM preheader.bb_label [exit_label;body_label] /\
  ~MEM head.bb_label [exit_label;body_label] /\
  (!bb. MEM bb (tail :: body_fn.fn_blocks) ==>
    ~MEM initial.bb_label (bb_succs bb) /\
    ~MEM preheader.bb_label (bb_succs bb) /\
    ~MEM head.bb_label (bb_succs bb)) /\
  (!q. MEM q (bb_succs tail) ==> q <> tail.bb_label /\ ~MEM q (fn_labels body_fn)) /\
  DISJOINT (head.bb_label INSERT tail.bb_label INSERT latch.bb_label INSERT
            set (fn_labels body_fn)) (preheader.bb_label INSERT exposed) /\
  lowering_loop_regions
    (head.bb_label INSERT body_label INSERT exit_label INSERT preheader.bb_label INSERT exposed)
    body_fn ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >>
  qabbrev_tac `child = whole with fn_blocks := body_fn.fn_blocks ++ [tail]` >>
  `lowering_loop_regions
    (head.bb_label INSERT body_label INSERT exit_label INSERT preheader.bb_label INSERT exposed)
    child` by
    (irule lowering_loop_regions_forward_tail >> qexistsl [`tail`,`body_fn`] >>
     simp[Abbr `child`] >> rpt conj_tac
     >- (qpat_x_assum `ALL_DISTINCT (fn_labels whole)` mp_tac >>
         simp[fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     metis_tac[]) >>
  irule lowering_loop_regions_for_child >> simp[] >>
  qexists_tac `child` >>
  fs[Abbr `child`, fn_labels_def, MAP_APPEND, LIST_TO_SET_APPEND, DISJOINT_INSERT,
     DISJOINT_UNION] >> metis_tac[]
QED

Triviality for_body_start_state_ok:
  compile_state_ok scope /\
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  initial.bb_label = scope.cs_current_bb /\
  preheader.bb_label = fresh_label_output enter scope.cs_next_label /\
  head.bb_label = fresh_label_output cond (scope.cs_next_label + 1) /\
  start.cs_current_bb = fresh_label_output body_name (scope.cs_next_label + 2) /\
  start.cs_next_label = scope.cs_next_label + 5 ==>
  compile_state_ok start
Proof
  strip_tac >>
  `!lbl. MEM lbl (scope.cs_current_bb :: MAP (\bb. bb.bb_label) scope.cs_blocks) ==>
    lbl NOTIN compiler_labels_future scope.cs_next_label` by
    (qpat_x_assum `compile_state_ok scope` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >> metis_tac[]) >>
  `ALL_DISTINCT (scope.cs_current_bb :: MAP (\bb. bb.bb_label) scope.cs_blocks)` by
    fs[compile_state_ok_def] >>
  `ALL_DISTINCT [start.cs_current_bb;head.bb_label;preheader.bb_label] /\
   EVERY (\lbl. lbl IN compiler_labels_future scope.cs_next_label /\
               lbl NOTIN compiler_labels_future start.cs_next_label)
     [start.cs_current_bb;head.bb_label;preheader.bb_label]` by
    (simp[fresh_label_output_in_future] >>
     rpt strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  `compiler_labels_future start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  qpat_x_assum `compile_state_ok scope` kall_tac >>
  simp_tac (srw_ss()) [compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >>
  simp[DISJOINT_ALT] >>
  fs[EVERY_MEM, SUBSET_DEF] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality range_rounds_open:
  (case (e,z) of
     (Literal _ (IntL a), Literal _ (IntL b)) => comp_return (Lit (i2w b - i2w a))
   | _ => emit_op SUB [last;first]) sa = (rounds,sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts
Proof
  strip_tac >> rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  gvs[comp_return_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
      fresh_var_def, fresh_id_def, emit_def, IS_PREFIX_APPEND]
QED

Triviality range_checks_same_blocks:
  compile_range_bound_checks first last rounds limit signed sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label
Proof
  Cases_on `signed` >>
  simp[compile_range_bound_checks_def, emit_op_def, emit_void_def, comp_return_def,
       comp_bind_def, comp_ignore_bind_def, fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[]
QED

Triviality range_checks_open:
  (case (e,z) of
     (Literal _ (IntL _), Literal _ (IntL _)) => comp_return ()
   | _ => compile_range_bound_checks first last rounds limit signed) sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label
Proof
  strip_tac >> rpt (BasicProvers.FULL_CASE_TAC >> gvs[comp_return_def]) >>
  imp_res_tac range_checks_same_blocks >> simp[]
QED

Triviality declare_local_open:
  declare_local cenv id typ sa = (bc,sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\ bc.ce_ctor_exit_label = cenv.ce_ctor_exit_label /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts
Proof
  Cases_on `cenv.ce_alloca_locals` >>
  simp[declare_local_def, LET_THM, comp_return_def, comp_bind_def, fresh_var_def] >>
  strip_tac >> gvs[]
QED

Triviality emit_local_alloca_open:
  emit_local_alloca cenv id sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts
Proof
  rw[emit_local_alloca_def] >> rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  gvs[emit_inst_def, comp_return_def, comp_bind_def, comp_ignore_bind_def,
      fresh_id_def, emit_def, IS_PREFIX_APPEND]
QED

Triviality range_save_item_open:
  (case FLOOKUP bc.ce_vars id of
     SOME (MemLoc off _) => emit_void MSTORE [Lit (n2w off); Var ctr]
   | SOME (PtrVar ptr_op _) => emit_void MSTORE [ptr_op; Var ctr]
   | _ => emit_void INVALID []) sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  (EVERY (\i. get_successors i = []) sb.cs_current_insts <=>
   EVERY (\i. get_successors i = []) sa.cs_current_insts)
Proof
  strip_tac >> rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  gvs[emit_void_def, comp_return_def, comp_bind_def, comp_ignore_bind_def,
      fresh_id_def, emit_def, EVERY_APPEND, get_successors_def, mk_inst_def, is_terminator_def]
QED

Triviality for_body_tail:
  emit_jmp_if_not_terminated incr sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts /\
  bb_succs <| bb_label := sb.cs_current_bb; bb_instructions := sb.cs_current_insts |> =
    if block_is_terminated sa then
      bb_succs <| bb_label := sa.cs_current_bb; bb_instructions := sa.cs_current_insts |>
    else [incr]
Proof
  simp[emit_jmp_if_not_terminated_def, comp_get_def, comp_bind_def] >>
  Cases_on `block_is_terminated sa` >- (simp[comp_return_def] >> strip_tac >> gvs[]) >>
  simp[emit_inst_def, comp_return_def, comp_bind_def, comp_ignore_bind_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[] >> Cases_on `sa.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def, IS_PREFIX_APPEND,
       get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond]
QED

Triviality return_applied:
  comp_return v sa = (v,sa)
Proof
  simp[comp_return_def]
QED

Triviality prefix_append_right:
  isPREFIX xs ys ==> isPREFIX xs (ys ++ zs)
Proof
  metis_tac[isPREFIX_TRANS, IS_PREFIX_APPEND3]
QED

Theorem compile_for_range_emitted_edges:
  compile_stmt cenv lctx ty (For id fty (Range e z) bound stmts) sa = ((),sb) ==>
  ?first last sm se bc body_start body_end initial preheader head tail latch incr exit_label.
    lower_value compile_expr cenv fty e sa = (first,sm) /\
    lower_value compile_expr cenv fty z sm = (last,se) /\
    compile_stmts bc (InLoop exit_label incr) ty stmts body_start = ((),body_end) /\
    body_start.cs_blocks = head :: preheader :: initial :: se.cs_blocks /\
    sb.cs_blocks = latch :: tail :: body_end.cs_blocks /\
    bc.ce_ctor_exit_label = cenv.ce_ctor_exit_label /\
    (compile_state_ok se ==> compile_state_ok body_start) /\
    initial.bb_label = se.cs_current_bb /\
    isPREFIX se.cs_current_insts initial.bb_instructions /\
    preheader.bb_label = fresh_label_output "for_entry" se.cs_next_label /\
    head.bb_label = fresh_label_output "for_cond" (se.cs_next_label + 1) /\
    body_start.cs_current_bb = fresh_label_output "for_body" (se.cs_next_label + 2) /\
    incr = fresh_label_output "for_incr" (se.cs_next_label + 3) /\
    exit_label = fresh_label_output "for_exit" (se.cs_next_label + 4) /\
    body_start.cs_next_label = se.cs_next_label + 5 /\
    EVERY (\i. get_successors i = []) body_start.cs_current_insts /\
    bb_succs initial = [preheader.bb_label] /\ bb_succs preheader = [head.bb_label] /\
    bb_succs head = [body_start.cs_current_bb;exit_label] /\
    tail.bb_label = body_end.cs_current_bb /\ latch.bb_label = incr /\
    isPREFIX body_end.cs_current_insts tail.bb_instructions /\
    bb_succs tail = (if block_is_terminated body_end then
      bb_succs <| bb_label := body_end.cs_current_bb; bb_instructions := body_end.cs_current_insts |>
      else [incr]) /\
    bb_succs latch = [head.bb_label] /\ sb.cs_current_bb = exit_label /\
    sb.cs_current_insts = []
Proof
  simp_tac bool_ss [Once compile_stmt_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
    emit_inst_def, emit_op_eq, new_block_def, fresh_label_def, fresh_var_def,
    fresh_id_def, emit_def, return_applied] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rpt (goal_assum (drule_at Any)) >>
  rename1 `lower_value compile_expr cenv fty e sa = (start_op,sm)` >>
  rename1 `lower_value compile_expr cenv fty z sm = (end_op,se)` >>
  rename1 `declare_local cenv id fty sr = (bc,sd)` >>
  `sr.cs_blocks = se.cs_blocks /\ sr.cs_current_bb = se.cs_current_bb /\
   sr.cs_next_label = se.cs_next_label /\
   isPREFIX se.cs_current_insts sr.cs_current_insts` by
    (mp_tac (SIMP_RULE bool_ss [pairTheory.pair_case_def]
       (Q.INST [`first` |-> `start_op`, `last` |-> `end_op`, `sa` |-> `se`,
                `sb` |-> `sr`] range_rounds_open)) >> simp[]) >>
  imp_res_tac (SIMP_RULE bool_ss [pairTheory.pair_case_def] range_checks_open) >>
  imp_res_tac declare_local_open >> imp_res_tac emit_local_alloca_open >>
  imp_res_tac range_save_item_open >> imp_res_tac for_body_tail >> gvs[] >>
  rpt (goal_assum (drule_at Any)) >> simp[] >>
  `fresh_label_output "for_exit" (se.cs_next_label + 4) <>
   fresh_label_output "for_body" (se.cs_next_label + 2)` by
    (strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  rename1 `bb_succs <| bb_label := _; bb_instructions := alloced.cs_current_insts ++ [_] |> = _` >>
  rename1 `bb_succs <| bb_label := _; bb_instructions := checked.cs_current_insts ++ [ _; _] |> = _` >>
  `isPREFIX se.cs_current_insts alloced.cs_current_insts` by metis_tac[isPREFIX_TRANS] >>
  `isPREFIX se.cs_current_insts (alloced.cs_current_insts ++
     [mk_inst alloced.cs_next_id JMP [Label (fresh_label_output "for_entry" se.cs_next_label)] []])` by
    (irule prefix_append_right >> simp[]) >>
  Cases_on `alloced.cs_current_insts` >> Cases_on `checked.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def,
    get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond, fresh_label_output_inj] >>
  strip_tac >> irule for_body_start_state_ok >> simp[] >>
  qexistsl_tac [`"for_body"`,`"for_cond"`,`"for_entry"`,`se`] >> simp[]
QED

Triviality array_len_open:
  (if dynamic then compile_ptr_load ctor imm loc src else comp_return (Lit (n2w capacity)))
    sa = (len,sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts
Proof
  Cases_on `dynamic` >> Cases_on `loc` >> Cases_on `imm` >> Cases_on `ctor` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def, emit_op_eq,
       comp_bind_def, comp_ignore_bind_def, return_applied] >> strip_tac >> gvs[IS_PREFIX_APPEND]
QED

Triviality array_stage_open:
  (if stage then
     do buf <- compile_alloc_buffer bytes; comp_return (SOME buf.buf_operand) od
   else comp_return NONE) sa = (staged,sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts
Proof
  Cases_on `stage` >>
  simp[compile_alloc_buffer_def, emit_op_eq, comp_bind_def, return_applied] >>
  strip_tac >> gvs[IS_PREFIX_APPEND]
QED

Triviality array_capacity_check_open:
  (if dynamic then
     do bad <- emit_op GT [len; Lit (n2w capacity)]; good <- emit_op ISZERO [bad];
        emit_void ASSERT [good] od
   else comp_return ()) sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label
Proof
  Cases_on `dynamic` >>
  simp[emit_void_def, emit_op_eq, comp_bind_def, return_applied, fresh_id_def, emit_def] >>
  strip_tac >> gvs[]
QED

Triviality array_done_open:
  (if reread then
     do cur_len <- compile_ptr_load ctor imm loc src;
        in_bounds <- emit_op LT [Var idx; cur_len];
        past_end <- emit_op ISZERO [in_bounds];
        emit_op OR [Var done_var; past_end] od
   else comp_return (Var done_var)) sa = (done_op,sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\ !lbl. done_op <> Label lbl
Proof
  Cases_on `reread` >>
  simp[comp_bind_def, return_applied, emit_op_eq] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  drule (SIMP_RULE bool_ss []
    (Q.INST [`dynamic` |-> `T`] array_len_open)) >> simp[]
QED

Triviality array_offset_open:
  (if offset > 0 then emit_op ADD [Lit (n2w offset); idx] else comp_return idx)
    sa = (addr,sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_next_label = sa.cs_next_label /\
  (EVERY (\i. get_successors i = []) sb.cs_current_insts <=>
   EVERY (\i. get_successors i = []) sa.cs_current_insts)
Proof
  Cases_on `offset > 0` >> simp[emit_op_eq, return_applied] >> strip_tac >>
  gvs[EVERY_APPEND, get_successors_def, mk_inst_def, is_terminator_def]
QED

Theorem compile_for_array_emitted_edges:
  compile_stmt cenv lctx ty (For id fty (Array e) bound stmts) sa = ((),sb) ==>
  ?vv se bc src arg staged loc copy_start copy_end body_end
     initial preheader head tail latch incr exit_label.
    compile_expr cenv (expr_type e) e sa = (vv,se) /\
    loc = (case vv_location vv of SOME l => l | NONE => LocMemory) /\
    src = (case expr_type e of ArrayT et _ => et | _ => fty) /\
    (case FLOOKUP bc.ce_vars id of
       SOME (MemLoc off _) =>
         (case staged of
            NONE => compile_iter_elem_copy cenv arg (Lit (n2w off))
                      (elem_size_in_location cenv loc src) loc (is_slot_addressed loc) fty src
          | SOME p =>
              do compile_iter_elem_copy cenv arg p (elem_size_in_location cenv loc src)
                   loc (is_slot_addressed loc) src src;
                 compile_store_memory cenv p (Lit (n2w off)) fty src od)
     | SOME (PtrVar ptr_op _) =>
         (case staged of
            NONE => compile_iter_elem_copy cenv arg ptr_op
                      (elem_size_in_location cenv loc src) loc (is_slot_addressed loc) fty src
          | SOME p =>
              do compile_iter_elem_copy cenv arg p (elem_size_in_location cenv loc src)
                   loc (is_slot_addressed loc) src src;
                 compile_store_memory cenv p ptr_op fty src od)
     | _ => emit_void INVALID []) copy_start = ((),copy_end) /\
    compile_stmts bc (InLoop exit_label incr) ty stmts copy_end = ((),body_end) /\
    copy_start.cs_blocks = head :: preheader :: initial :: se.cs_blocks /\
    sb.cs_blocks = latch :: tail :: body_end.cs_blocks /\
    bc.ce_ctor_exit_label = cenv.ce_ctor_exit_label /\
    (compile_state_ok se ==> compile_state_ok copy_start) /\
    initial.bb_label = se.cs_current_bb /\
    isPREFIX se.cs_current_insts initial.bb_instructions /\
    preheader.bb_label = fresh_label_output "iter_entry" se.cs_next_label /\
    head.bb_label = fresh_label_output "iter_cond" (se.cs_next_label + 1) /\
    copy_start.cs_current_bb = fresh_label_output "iter_body" (se.cs_next_label + 2) /\
    incr = fresh_label_output "iter_incr" (se.cs_next_label + 3) /\
    exit_label = fresh_label_output "iter_exit" (se.cs_next_label + 4) /\
    copy_start.cs_next_label = se.cs_next_label + 5 /\
    EVERY (\i. get_successors i = []) copy_start.cs_current_insts /\
    bb_succs initial = [preheader.bb_label] /\ bb_succs preheader = [head.bb_label] /\
    bb_succs head = [copy_start.cs_current_bb;exit_label] /\
    tail.bb_label = body_end.cs_current_bb /\ latch.bb_label = incr /\
    isPREFIX body_end.cs_current_insts tail.bb_instructions /\
    bb_succs tail = (if block_is_terminated body_end then
      bb_succs <| bb_label := body_end.cs_current_bb; bb_instructions := body_end.cs_current_insts |>
      else [incr]) /\
    bb_succs latch = [head.bb_label] /\ sb.cs_current_bb = exit_label /\
    sb.cs_current_insts = []
Proof
  simp_tac bool_ss [Once compile_stmt_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
    emit_inst_def, emit_op_eq, new_block_def, fresh_label_def, fresh_var_def,
    fresh_id_def, emit_def, return_applied] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rpt (goal_assum (drule_at Any)) >>
  imp_res_tac array_len_open >> imp_res_tac declare_local_open >>
  imp_res_tac emit_local_alloca_open >> imp_res_tac array_stage_open >>
  imp_res_tac array_capacity_check_open >> imp_res_tac array_done_open >>
  imp_res_tac array_offset_open >> imp_res_tac for_body_tail >> gvs[] >>
  simp[] >> rpt (goal_assum (drule_at Any)) >> simp[] >>
  rename1 `compile_expr cenv (expr_type e) e sa = (vv,se)` >>
  `fresh_label_output "iter_exit" (se.cs_next_label + 4) <>
   fresh_label_output "iter_body" (se.cs_next_label + 2)` by
    (strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  rename1 `bb_succs <| bb_label := _;
    bb_instructions := staged_state.cs_current_insts ++ [mk_inst _ JMP [Label (fresh_label_output "iter_entry" _)] []] |> = _` >>
  rename1 `bb_succs <| bb_label := _;
    bb_instructions := checked.cs_current_insts ++ [mk_inst _ JMP [Label (fresh_label_output "iter_cond" _)] []] |> = _` >>
  rename1 `bb_succs <| bb_label := _;
    bb_instructions := head_state.cs_current_insts ++ [mk_inst _ JNZ [done_op; _; _] []] |> = _` >>
  `isPREFIX se.cs_current_insts staged_state.cs_current_insts` by metis_tac[isPREFIX_TRANS] >>
  `isPREFIX se.cs_current_insts (staged_state.cs_current_insts ++
     [mk_inst staged_state.cs_next_id JMP [Label (fresh_label_output "iter_entry" se.cs_next_label)] []])` by
    (irule prefix_append_right >> simp[]) >>
  Cases_on `done_op` >> gvs[] >>
  Cases_on `staged_state.cs_current_insts` >> Cases_on `checked.cs_current_insts` >>
  Cases_on `head_state.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def,
    get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond] >>
  strip_tac >> irule for_body_start_state_ok >> simp[] >>
  qexistsl_tac [`"iter_body"`,`"iter_cond"`,`"iter_entry"`,`se`] >> simp[]
QED

Theorem for_scaffold_extends:
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  initial.bb_label = scope.cs_current_bb /\
  isPREFIX scope.cs_current_insts initial.bb_instructions /\
  cs_extends start last /\
  final.cs_blocks = latch :: tail :: last.cs_blocks /\
  tail.bb_label = last.cs_current_bb /\
  isPREFIX last.cs_current_insts tail.bb_instructions ==>
  cs_extends scope start /\ cs_extends last final /\ cs_extends scope final
Proof
  strip_tac >>
  `cs_extends scope start` by
    (simp[cs_extends_def] >> qexists_tac `[head;preheader;initial]` >> simp[]) >>
  `cs_extends last final` by
    (simp[cs_extends_def] >> qexists_tac `[latch;tail]` >> simp[]) >>
  metis_tac[cs_extends_trans]
QED

Theorem for_scaffold_child_scope:
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  initial.bb_label = scope.cs_current_bb /\
  final.cs_blocks = latch :: tail :: last.cs_blocks /\
  tail.bb_label = last.cs_current_bb /\ latch.bb_label = incr /\
  cs_extends start last /\ compile_state_ok final /\
  scope.cs_next_label <= start.cs_next_label /\
  DISJOINT allowed (bound_labels scope) /\
  DISJOINT allowed (compiler_labels_future scope.cs_next_label) /\
  EVERY (\lbl. lbl IN compiler_labels_future scope.cs_next_label)
    [head.bb_label;preheader.bb_label;start.cs_current_bb] /\
  incr NOTIN compiler_labels_future start.cs_next_label /\
  final.cs_current_bb NOTIN compiler_labels_future start.cs_next_label ==>
  DISJOINT (incr INSERT final.cs_current_bb INSERT allowed) (bound_labels start) /\
  DISJOINT (incr INSERT final.cs_current_bb INSERT allowed)
    (compiler_labels_future start.cs_next_label)
Proof
  strip_tac >>
  `bound_labels start SUBSET bound_labels last` by
    (drule lowering_bound_labels_append >> simp[SUBSET_DEF]) >>
  `incr NOTIN bound_labels last /\ final.cs_current_bb NOTIN bound_labels last` by
    (qpat_x_assum `compile_state_ok final` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, ALL_DISTINCT_APPEND]) >>
  `incr NOTIN bound_labels start /\ final.cs_current_bb NOTIN bound_labels start` by
    (fs[SUBSET_DEF] >> metis_tac[]) >>
  `compiler_labels_future start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  gvs[DISJOINT_INSERT, bound_labels_def, DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]
QED

Triviality for_scaffold_fragment:
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  final.cs_blocks = latch :: tail :: last.cs_blocks /\
  cs_extends start last ==>
  lowering_fragment_blocks scope final =
    initial :: preheader :: head :: (REVERSE (emitted_blocks start last) ++
      [tail;latch;<|bb_label := final.cs_current_bb; bb_instructions := final.cs_current_insts|>])
Proof
  strip_tac >>
  `last.cs_blocks = emitted_blocks start last ++ start.cs_blocks` by
    (fs[cs_extends_def] >> metis_tac[emitted_blocks_append]) >>
  `emitted_blocks scope final = latch :: tail :: (emitted_blocks start last ++ [head;preheader;initial])` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  simp[lowering_fragment_blocks_def, REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem for_scaffold_fragment_targets:
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  final.cs_blocks = latch :: tail :: last.cs_blocks /\
  bb_succs initial = [preheader.bb_label] /\
  bb_succs preheader = [head.bb_label] /\
  bb_succs head = [start.cs_current_bb;final.cs_current_bb] /\
  bb_succs latch = [head.bb_label] /\ latch.bb_label = incr /\
  bb_succs tail = (if block_is_terminated last then
    bb_succs <|bb_label := last.cs_current_bb; bb_instructions := last.cs_current_insts|>
    else [incr]) /\
  final.cs_current_insts = [] /\
  scope.cs_next_label <= start.cs_next_label /\
  EVERY (\lbl. lbl IN compiler_labels_future scope.cs_next_label)
    [preheader.bb_label;head.bb_label;start.cs_current_bb;incr;final.cs_current_bb] /\
  EVERY (\i. get_successors i = []) start.cs_current_insts /\
  peak_emit_step (incr INSERT final.cs_current_bb INSERT allowed) start last ==>
  !bb q. MEM bb (lowering_fragment_blocks scope final) /\ MEM q (bb_succs bb) ==>
    q IN compiler_labels_future scope.cs_next_label \/ q IN allowed
Proof
  strip_tac >>
  `cs_extends start last` by fs[peak_emit_step_def] >>
  drule_all for_scaffold_fragment >> strip_tac >>
  `compiler_labels_future start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `!bb q. MEM bb (lowering_fragment_blocks start last) /\ MEM q (bb_succs bb) ==>
    q IN compiler_labels_future scope.cs_next_label \/ q IN allowed` by
    (rpt strip_tac >> drule_all lowering_fragment_successor >> strip_tac >>
     fs[peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[MEM]) >>
  `bb_succs <|bb_label := final.cs_current_bb; bb_instructions := []|> = []` by
    simp[bb_succs_def] >>
  simp[MEM_APPEND, MEM_REVERSE] >> rpt strip_tac >> gvs[] >>
  Cases_on `block_is_terminated last` >>
  fs[lowering_fragment_blocks_def, MEM_REVERSE, MEM_APPEND] >> metis_tac[]
QED

Theorem lowering_for_regions_wrap:
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  final.cs_blocks = latch :: tail :: last.cs_blocks /\
  cs_extends start last /\ compile_state_ok start /\ compile_state_ok final /\
  bb_succs initial = [preheader.bb_label] /\
  bb_succs preheader = [head.bb_label] /\
  bb_succs head = [start.cs_current_bb;exit_label] /\
  bb_succs latch = [head.bb_label] /\ latch.bb_label = incr /\
  tail.bb_label = last.cs_current_bb /\
  bb_succs tail = (if block_is_terminated last then
    bb_succs <|bb_label := last.cs_current_bb; bb_instructions := last.cs_current_insts|>
    else [incr]) /\
  final.cs_current_bb = exit_label /\ final.cs_current_insts = [] /\
  (!bb. MEM bb (lowering_fragment_blocks start last) ==>
    ~MEM initial.bb_label (bb_succs bb) /\
    ~MEM preheader.bb_label (bb_succs bb) /\
    ~MEM head.bb_label (bb_succs bb)) /\
  DISJOINT (head.bb_label INSERT incr INSERT
    set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks start last))) exposed /\
  lowering_loop_regions
    (head.bb_label INSERT start.cs_current_bb INSERT exit_label INSERT preheader.bb_label INSERT exposed)
    (fn with fn_blocks := lowering_fragment_blocks start last) ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >>
  qabbrev_tac `body_blocks = REVERSE (emitted_blocks start last)` >>
  qabbrev_tac `open_block =
    <|bb_label := last.cs_current_bb; bb_instructions := last.cs_current_insts|>` >>
  qabbrev_tac `exit_block = <|bb_label := exit_label; bb_instructions := []|>` >>
  qabbrev_tac `child = fn with fn_blocks := body_blocks ++ [tail]` >>
  qabbrev_tac `closed = fn with fn_blocks := initial :: preheader :: head ::
    (body_blocks ++ [tail;latch])` >>
  `last.cs_blocks = emitted_blocks start last ++ start.cs_blocks` by
    (fs[cs_extends_def] >> metis_tac[emitted_blocks_append]) >>
  `lowering_fragment_blocks scope final = closed.fn_blocks ++ [exit_block]` by
    (drule_all for_scaffold_fragment >>
     simp[Abbr `closed`, Abbr `body_blocks`, Abbr `exit_block`, APPEND_ASSOC]) >>
  `ALL_DISTINCT (fn_labels (fn with fn_blocks := lowering_fragment_blocks scope final))` by
    (simp_tac (srw_ss()) [fn_labels_def] >>
     irule lowering_fragment_labels_distinct >> simp[]) >>
  `ALL_DISTINCT (fn_labels closed) /\ ~MEM exit_label (fn_labels closed) /\
   ~MEM incr (fn_labels child) /\
   ALL_DISTINCT (fn_labels (fn with fn_blocks := lowering_fragment_blocks start last))` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels (fn with fn_blocks := lowering_fragment_blocks scope final))` mp_tac >>
     simp[Abbr `closed`, Abbr `child`, Abbr `exit_block`, Abbr `open_block`, Abbr `body_blocks`, fn_labels_def,
          lowering_fragment_blocks_def, MAP_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `lowering_loop_regions
    (head.bb_label INSERT start.cs_current_bb INSERT exit_label INSERT preheader.bb_label INSERT exposed)
    child` by
    (irule lowering_loop_regions_retarget_last >>
     qexistsl_tac [`body_blocks`,`tail`,`open_block`,`fn with fn_blocks := lowering_fragment_blocks start last`] >>
     simp[Abbr `child`, Abbr `open_block`, Abbr `body_blocks`, lowering_fragment_blocks_def] >>
     rw[] >> gvs[fn_labels_def, MAP_APPEND, lowering_fragment_blocks_def]) >>
  `start.cs_current_bb <> initial.bb_label /\
   start.cs_current_bb <> preheader.bb_label /\
   start.cs_current_bb <> head.bb_label` by
    (qpat_x_assum `compile_state_ok start` mp_tac >> simp[compile_state_ok_def]) >>
  `~MEM initial.bb_label (bb_succs tail) /\
   ~MEM preheader.bb_label (bb_succs tail) /\
   ~MEM head.bb_label (bb_succs tail)` by
    (Cases_on `block_is_terminated last` >>
     fs[lowering_fragment_blocks_def, Abbr `open_block`, MEM_REVERSE, MEM_APPEND] >>
     qpat_x_assum `ALL_DISTINCT (fn_labels closed)` mp_tac >>
     simp[Abbr `closed`, fn_labels_def, MAP_APPEND] >> metis_tac[]) >>
  `lowering_loop_regions exposed closed` by
    (irule lowering_loop_regions_for_child >> simp[] >>
     qexistsl_tac [`start.cs_current_bb`,`child`,`exit_label`,`head`,`initial`,`latch`,`preheader`] >>
     fs[Abbr `child`, Abbr `closed`, Abbr `body_blocks`, Abbr `open_block`, fn_labels_def,
        lowering_fragment_blocks_def, MAP_APPEND, MEM_APPEND, LIST_TO_SET_APPEND,
        DISJOINT_ALT, DISJOINT_INSERT, APPEND_ASSOC] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  irule lowering_loop_regions_forward_tail >> qexistsl [`exit_block`,`closed`] >>
  simp[Abbr `exit_block`, bb_succs_def]
QED

Theorem lowering_for_regions_scoped:
  start.cs_blocks = head :: preheader :: initial :: scope.cs_blocks /\
  initial.bb_label = scope.cs_current_bb /\
  final.cs_blocks = latch :: tail :: last.cs_blocks /\
  compile_state_ok scope /\ compile_state_ok start /\ compile_state_ok final /\
  bb_succs initial = [preheader.bb_label] /\
  bb_succs preheader = [head.bb_label] /\
  bb_succs head = [start.cs_current_bb;exit_label] /\
  bb_succs latch = [head.bb_label] /\ latch.bb_label = incr /\
  tail.bb_label = last.cs_current_bb /\
  bb_succs tail = (if block_is_terminated last then
    bb_succs <|bb_label := last.cs_current_bb; bb_instructions := last.cs_current_insts|>
    else [incr]) /\
  final.cs_current_bb = exit_label /\ final.cs_current_insts = [] /\
  scope.cs_next_label <= start.cs_next_label /\
  DISJOINT allowed (compiler_labels_future scope.cs_next_label) /\
  initial.bb_label NOTIN allowed /\
  EVERY (\lbl. lbl IN compiler_labels_future scope.cs_next_label)
    [head.bb_label;preheader.bb_label;start.cs_current_bb;incr] /\
  exit_label NOTIN compiler_labels_future start.cs_next_label /\
  EVERY (\i. get_successors i = []) start.cs_current_insts /\
  peak_emit_step (incr INSERT exit_label INSERT allowed) start last /\
  EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start last) /\
  lowering_loop_regions
    (COMPL (compiler_labels_future start.cs_next_label) UNION
     (incr INSERT exit_label INSERT allowed))
    (fn with fn_blocks := lowering_fragment_blocks start last) ==>
  lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >>
  `compiler_labels_future start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `initial.bb_label NOTIN compiler_labels_future start.cs_next_label /\
   preheader.bb_label NOTIN compiler_labels_future start.cs_next_label /\
   head.bb_label NOTIN compiler_labels_future start.cs_next_label` by
    (qpat_x_assum `compile_state_ok start` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, DISJOINT_ALT]) >>
  `initial.bb_label <> incr /\ preheader.bb_label <> incr /\ head.bb_label <> incr /\
   initial.bb_label <> exit_label /\ preheader.bb_label <> exit_label /\ head.bb_label <> exit_label` by
    (qpat_x_assum `compile_state_ok final` mp_tac >>
     `last.cs_blocks = emitted_blocks start last ++ start.cs_blocks` by
       (fs[peak_emit_step_def, cs_extends_def] >> metis_tac[emitted_blocks_append]) >>
     simp[compile_state_ok_def, MAP_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `cs_extends start last` by fs[peak_emit_step_def] >>
  `!bb. MEM bb (lowering_fragment_blocks start last) ==>
    ~MEM initial.bb_label (bb_succs bb) /\ ~MEM preheader.bb_label (bb_succs bb) /\
    ~MEM head.bb_label (bb_succs bb)` by
    (rpt strip_tac >> drule_all lowering_fragment_successor >> strip_tac >>
     fs[peak_emit_step_def, EVERY_MEM, DISJOINT_ALT] >> metis_tac[MEM]) >>
  `DISJOINT (head.bb_label INSERT incr INSERT
    set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks start last)))
    (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)` by
    (drule lowering_fragment_labels >>
     simp[DISJOINT_INSERT, DISJOINT_ALT, EVERY_MEM] >> strip_tac >>
     fs[SUBSET_DEF, DISJOINT_ALT, EVERY_MEM] >> metis_tac[]) >>
  `lowering_loop_regions (head.bb_label INSERT start.cs_current_bb INSERT exit_label INSERT
      preheader.bb_label INSERT (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed))
    (fn with fn_blocks := lowering_fragment_blocks start last)` by
    (irule lowering_loop_regions_exposed_subset >>
     goal_assum (drule_at (Pat `lowering_loop_regions _ _`)) >>
     fs[SUBSET_DEF, DISJOINT_ALT, compile_state_ok_def, bound_labels_def] >> metis_tac[]) >>
  irule lowering_for_regions_wrap >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`exit_label`,`head`,`incr`,`initial`,`last`,`latch`,`preheader`,`start`,`tail`] >>
  asm_simp_tac bool_ss []
QED

Theorem compile_for_range_loop_regions:
  compile_stmt cenv lctx ty (For id fty (Range e z) bound stmts) sa = ((),final) /\
  compile_state_ok final /\
  (!first sm last scope.
    lower_value compile_expr cenv fty e sa = (first,sm) /\
    lower_value compile_expr cenv fty z sm = (last,scope) ==>
    compile_state_ok scope /\ scope.cs_current_bb NOTIN allowed /\
    DISJOINT allowed (compiler_labels_future scope.cs_next_label)) /\
  (!bc exit incr start last.
    bc.ce_ctor_exit_label = cenv.ce_ctor_exit_label /\ compile_state_ok start /\
    EVERY (\i. get_successors i = []) start.cs_current_insts /\
    compile_stmts bc (InLoop exit incr) ty stmts start = ((),last) ==>
    peak_emit_step (incr INSERT exit INSERT allowed) start last /\
    EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start last) /\
    lowering_loop_regions
      (COMPL (compiler_labels_future start.cs_next_label) UNION (incr INSERT exit INSERT allowed))
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  ?first sm last scope.
    lower_value compile_expr cenv fty e sa = (first,sm) /\
    lower_value compile_expr cenv fty z sm = (last,scope) /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >> drule compile_for_range_emitted_edges >> strip_tac >>
  qpat_x_assum `!first sm last scope. _` drule_all >> strip_tac >>
  `compile_state_ok body_start` by simp[] >>
  qpat_x_assum `!bc exit incr start last. _` drule_all >> strip_tac >>
  qexistsl_tac [`first`,`sm`,`last`,`se`] >> simp[] >>
  irule lowering_for_regions_scoped >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [`head`,`initial`,`body_end`,`latch`,`preheader`,`body_start`,`tail`] >>
  gvs[fresh_label_output_in_future]
QED
