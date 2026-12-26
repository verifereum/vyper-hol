Theory o2M2vStageTermsScratch
Ancestors
  o2DseSkeletonGenScratch o2PassContract o2PtrRow o2PtrProvenance
  o2DsePair mem2varReach o1PassContract list o2RowMem2Var o2FnRowCheck
  mem2varDefs venomInst unitMemInv o2PtrRunDriver o2RunAssignElim o2RunAssignElimCarry
  unitTransformDefs fnScheduleContextShape o2WalkReachable simplifyCfgRepairDataflow
  o2Mem2VarPtrKeepScratch mem2varCorrectness singleUseExpansionJoinUses
  venomWf unitShapeDefs cfgWf mem2varSupplyIdEquiv lowerDloadTerminalSafety
  lowerDloadRangeFrontier o2Mem2VarPtrRowScratch

(* Checked statement texts for the stage and its supplier port. *)
fun statement th = snd (strip_forall (concl th));

fun checked_statement name expected tm =
  let
    val vars = free_vars tm
    val names = List.map (fst o dest_var) vars
    val _ =
      if length names = length expected andalso
         List.all (fn n => List.exists (fn m => n = m) names) expected
      then ()
      else raise Fail (name ^ ": free variables: " ^ String.concatWith ", " names)
    val closed = list_mk_forall (vars, tm)
    val _ = if null (free_vars closed) then () else raise Fail name
  in
    closed
  end;

val (m2v_stage_hyps, _) = dest_imp (statement m2v_pullback);
val m2v_stage_cut_hyps = subst
  [``src_inv_of F o2_ptr_ok D C vs`` |-> ``o2_safe_cut D lo n C vs``] m2v_stage_hyps;

val stage_dispatch_text = checked_statement "dispatch"
  ["rpolicy", "view", "C", "C'", "D", "vs"] ``
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ src_inv_of F o2_ptr_ok D C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions ==>
  ^(mk_exists (``fsup:ir_function -> ir_supply``, m2v_stage_hyps))``;

val stage_static_text = checked_statement "static"
  ["rpolicy", "view", "C", "C'", "lo"] ``
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  fixed_region_reserved lo C /\ fmp_free_ctx C ==>
  reserved_intervals_wf C'.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
  fixed_region_reserved lo C' /\ fmp_free_ctx C'``;

val m2v_stage_taint = checked_statement "m2v_stage_taint"
  ["C", "C'", "D", "vs"] ``
  dead_wf D /\ taint_within F D C vs /\
  ^(snd (dest_imp (statement m2v_pull_request_premise))) /\
  ^(snd (dest_imp (statement m2v_pull_halt_premise))) ==>
  taint_within F D C' vs``;

val m2v_stage_taint_projected = CONV_RULE (REDEPTH_CONV BETA_CONV)
  (Q.INST [`project` |-> `\fn (t:venom_state).
    t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))`]
    dse_single_pass_taint_projected);

val _ =
  let
    fun last_hyp tm = List.last (strip_conj (fst (dest_imp tm)))
    val wanted = last_hyp (snd (strip_forall m2v_stage_taint))
    val supplied = last_hyp (concl m2v_stage_taint_projected)
  in
    if aconv wanted supplied then print "Mem2Var halt hypothesis matches the projection.\n"
    else raise Fail ("Mem2Var halt hypothesis differs.\nStage: " ^
      term_to_string wanted ^ "\nProjection: " ^ term_to_string supplied)
  end;

Theorem m2v_stage_taint:
  ^m2v_stage_taint
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac m2v_stage_taint_projected >>
  asm_rewrite_tac[] >> simp[]
QED

val stage_raw_mem_text = checked_statement "raw_mem"
  ["C", "C'", "D", "vs", "fsup"] ``
  ^m2v_stage_hyps ==> mem_inv raw_mem_ok C' vs``;

val m2v_stage_ptr_discipline = checked_statement "m2v_stage_ptr_discipline"
  ["rpolicy", "view", "C", "C'", "D", "vs", "fsup", "lo"] ``
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  ^m2v_stage_hyps /\ fixed_region_reserved lo C /\
  ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ptr_discipline_of F o2_ptr_ok lo C' vs``;

val stage_dload_offset_text = checked_statement "dload_offset"
  ["C", "C'", "D", "vs", "fsup"] ``
  ^m2v_stage_hyps ==> mem_inv dload_offset_ok C' vs``;

val stage_dload_headroom_text = checked_statement "dload_headroom"
  ["C", "C'", "D", "vs", "fsup"] ``
  ^m2v_stage_hyps ==> mem_inv dload_headroom_ok C' vs``;

Triviality m2v_step_raw_output:
  fn_pass_step policy (CFP_Simple VP_Mem2Var) observed supply func out ==>
  m2v_promo_sizes_bounded func /\
  out.fpo_function = FST (m2v_transform_function_supply_raw supply func)
Proof
  simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
       venomPassDispatcherTheory.fn_pass_output_def,
       mem2varDefsTheory.m2v_transform_function_supply_def,
       mem2varDefsTheory.m2v_transform_function_supply_checked_def,
       AllCaseEqs()] >> rpt strip_tac >>
  Cases_on `m2v_transform_function_supply_raw supply func` >> gvs[]
QED

Triviality m2v_stage_list_supply:
  !xs ys.
    ALL_DISTINCT xs /\
    LIST_REL (\func result. m2v_promo_sizes_bounded func /\
      ?supply. result = FST (m2v_transform_function_supply_raw supply func)) xs ys ==>
    EVERY m2v_promo_sizes_bounded xs /\
    ?fsup. ys = MAP (\func. FST (m2v_transform_function_supply_raw (fsup func) func)) xs
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `result = FST (m2v_transform_function_supply_raw supply func)` >>
  qpat_x_assum `!rest. _ /\ LIST_REL _ xs rest ==> _`
    (drule_all_then strip_assume_tac) >>
  rename1 `_ = MAP (\u. FST (m2v_transform_function_supply_raw (tail_supply u) u)) xs` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `\fun0. if fun0 = func then supply else tail_supply fun0` >> simp[] >>
  irule MAP_CONG >> simp[MEM] >> metis_tac[]
QED

Theorem m2v_stage_dispatch:
  !(vs :venom_state) (D :dead) (C' :venom_context) (C :venom_context)
      (view :venom_context -> ir_function -> compilation_unit -> bool)
      (rpolicy :resolved_compiler_policy).
    ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
    o1_ctx_shape_at ShapeO2 C /\
    EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions /\ dead_wf D /\
    o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ src_inv_of F o2_ptr_ok D C vs /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions ==>
    ?(fsup :ir_function -> ir_supply).
      (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
       code_layout_valid vs /\ dead_wf D /\ src_inv_of F o2_ptr_ok D C vs) /\
      o1_ctx_shape_at ShapeO2 C /\
      EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions /\
      EVERY m2v_promotable_wf C.ctx_functions /\
      EVERY m2v_return_size_bounded C.ctx_functions /\
      EVERY m2v_promo_sizes_bounded C.ctx_functions /\
      C' =
      C with
      ctx_functions :=
        MAP
          (\(fn :ir_function).
             FST (m2v_transform_function_supply_raw (fsup fn) fn))
          C.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  fs[ctx_pass_stage_def] >>
  `ALL_DISTINCT C.ctx_functions` by
    (fs[o1_ctx_shape_at_def, venomWfTheory.ctx_wf_def,
        venomWfTheory.ctx_distinct_fn_names_def, venomInstTheory.ctx_fn_names_def] >>
     drule_then ACCEPT_TAC ALL_DISTINCT_MAP) >>
  `LIST_REL (\func result. m2v_promo_sizes_bounded func /\
      ?supply. result = FST (m2v_transform_function_supply_raw supply func))
      C.ctx_functions C'.ctx_functions` by
    (qpat_assum `LIST_REL _ C.ctx_functions C'.ctx_functions` mp_tac >>
     match_mp_tac LIST_REL_mono >> BETA_TAC >> rpt gen_tac >> strip_tac >>
     drule_then strip_assume_tac m2v_step_raw_output >> simp[] >> metis_tac[]) >>
  drule_all_then strip_assume_tac m2v_stage_list_supply >>
  rename1 `C'.ctx_functions =
    MAP (\u. FST (m2v_transform_function_supply_raw (stage_supply u) u)) C.ctx_functions` >>
  qexists_tac `stage_supply` >> asm_rewrite_tac[] >>
  simp[venomInstTheory.venom_context_component_equality]
QED

(* m2v_stage_dispatch with the entry safety asked before the n-th reading;
   it hands on the hypotheses of m2v_boundary_run_upto. *)
Theorem m2v_stage_dispatch_upto:
  ^(subst [``src_inv_of F o2_ptr_ok D C vs`` |-> ``o2_safe_cut D lo n C vs``]
      (statement m2v_stage_dispatch))
Proof
  cheat
QED

Triviality m2v_stage_member:
  ctx_pass_stage policy (CFP_Simple VP_Mem2Var) view C C' /\
  MEM result C'.ctx_functions ==>
  ?func observed supply out.
    MEM func C.ctx_functions /\
    fn_pass_step policy (CFP_Simple VP_Mem2Var) observed supply func out /\
    out.fpo_function = result /\
    ctx_fn_names observed.cu_context = ctx_fn_names C /\
    observed.cu_context.ctx_entry = C.ctx_entry
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  metis_tac[]
QED

Triviality m2v_stage_row8:
  o2_fn_row_djmp_inv 8 func ==>
  EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars func) /\
  all_reachable func /\ wf_ssa func
Proof
  simp[o2_fn_row_djmp_inv_def, o2_fn_row_def, Excl "isPREFIX"]
QED

Theorem m2v_stage_static:
  !(lo :num) (C' :venom_context) (C :venom_context)
      (view :venom_context -> ir_function -> compilation_unit -> bool)
      (rpolicy :resolved_compiler_policy).
    ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
    EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions /\
    reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\(fn :ir_function). fn.fn_eom = (NONE :num option)) C.ctx_functions /\
    fixed_region_reserved lo C /\ fmp_free_ctx C ==>
    reserved_intervals_wf C'.ctx_global_reserved /\
    EVERY (\(fn :ir_function). fn.fn_eom = (NONE :num option)) C'.ctx_functions /\
    fixed_region_reserved lo C' /\ fmp_free_ctx C'
Proof
  rpt gen_tac >> strip_tac >>
  `C'.ctx_global_reserved = C.ctx_global_reserved` by fs[ctx_pass_stage_def] >>
  simp[ptrDisciplineTheory.fixed_region_reserved_def] >>
  fs[ptrDisciplineTheory.fixed_region_reserved_def, fmp_free_ctx_def, EVERY_MEM] >>
  conj_tac >> (rpt gen_tac >> strip_tac >>
    drule_all_then strip_assume_tac m2v_stage_member >>
    drule_then strip_assume_tac m2v_step_raw_output) >>
  rename1 `out.fpo_function = FST (m2v_transform_function_supply_raw supply func)` >>
  `func.fn_eom = NONE /\ func.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok func` by
    (rpt conj_tac >> first_x_assum drule >> simp[]) >>
  `FST (m2v_transform_function_supply_raw supply func) =
     func with fn_blocks := FST (m2v_rewrite_blocks_supply (m2v_promo_list func) supply func.fn_blocks)` by
    (simp[mem2varDefsTheory.m2v_transform_function_supply_raw_def] >>
     Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list func) supply func.fn_blocks` >> simp[]) >>
  `pre_fmp_syntax_ok out.fpo_function` by
    (`EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars func)` by
       (`o2_fn_row_djmp_inv 8 func` by metis_tac[] >>
        drule_then (ACCEPT_TAC o CONJUNCT1) m2v_stage_row8) >>
     drule_all_then ACCEPT_TAC o2_mem2var_pre_fmp_syntax_ok) >>
  qpat_x_assum `out.fpo_function = FST _` (SUBST_ALL_TAC o SYM) >> gvs[]
QED

Triviality m2v_mem_stage_entry:
  C' = C with ctx_functions :=
    MAP (\func. FST (m2v_transform_function_supply_raw (fsup func) func)) C.ctx_functions /\
  mem_inv M C vs ==>
  ?name func lbl. C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME func /\ fn_entry_label func = SOME lbl
Proof
  simp[mem_inv_raw_reachable] >> rpt strip_tac >>
  rename1 `lookup_function name C.ctx_functions = SOME func` >>
  rename1 `fn_entry_label func = SOME entry_lbl` >>
  qexistsl_tac [`name`, `FST (m2v_transform_function_supply_raw (fsup func) func)`, `entry_lbl`] >>
  simp[] >> conj_tac
  >- (`!src. (FST (m2v_transform_function_supply_raw (fsup src) src)).fn_name = src.fn_name` by
        (gen_tac >> simp[m2v_transform_function_supply_raw_def] >> CASE_TAC >> simp[]) >>
      simp[lookup_function_map]) >>
  Cases_on `func.fn_blocks` >>
  gvs[m2v_transform_function_supply_raw_def, m2v_rewrite_blocks_supply_def,
      fn_entry_label_def, entry_block_def] >>
  CASE_TAC >> CASE_TAC >> simp[]
QED

(* Use the same pair as the checked Mem2Var pullback, including its supplies. *)
Triviality m2v_mem_stage_coverage:
  ^m2v_stage_hyps /\ raw_reachable vs C' target j t ==>
  ?source i s. raw_reachable vs C source i s /\
    pullback_mem_pair vs C
      ^(List.last (snd (strip_comb (snd (dest_imp (statement m2v_stopped_pullback))))))
      source i s target j t
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "stage") assume_tac) >>
  irule pullback_mem_coverage >>
  asm "stage" strip_assume_tac >>
  rpt conj_tac
  >~ [`alloc_bound_ok _ _`]
  >- (BETA_TAC >> rpt gen_tac >> MATCH_ACCEPT_TAC (GEN_ALL m2v_pull_alloc_bound))
  >~ [`EVERY wf_function _`]
  >- fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]
  >~ [`pulls_back F _ _ _ _ _`]
  >- (qexistsl_tac [`C'`, `vs`] >> conj_tac >- first_assum ACCEPT_TAC >>
      match_mp_tac m2v_stopped_pullback >>
      conj_tac >- asm "stage" ACCEPT_TAC >>
      PURE_REWRITE_TAC [pulls_back_plain_def] >>
      match_mp_tac m2v_pullback >> asm "stage" ACCEPT_TAC)
QED

Theorem m2v_mem_same_operand:
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars func))) /\
  op_taint tn oper = {} /\
  (!v. oper = Var v ==> v NOTIN m2v_fresh_vars func) ==>
  eval_operand oper t = eval_operand oper s
Proof
  strip_tac >> drule_all_then mp_tac taintAgreeTheory.taint_agree_operand_clean >>
  Cases_on `oper` >>
  fs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
     finite_mapTheory.FLOOKUP_DRESTRICT, pred_setTheory.IN_COMPL]
QED

Theorem m2v_mem_pair_state_ok:
  src_inv_of F o2_ptr_ok D C vs /\
  frame_reachable_while F (\G tn func i s. ~decode_stop G tn func s)
    vs C stk PG G tn func i s /\ ~decode_stop G tn func s ==>
  ?lo. ptr_discipline_of F o2_ptr_ok lo C vs /\ ptr_state_ok lo G tn func i s
Proof
  strip_tac >>
  `?lo. ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[src_inv_of_def] >> metis_tac[]) >>
  rename1 `ptr_discipline_of F o2_ptr_ok lo C vs` >>
  qexists_tac `lo` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `ptr_discipline_of _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [ptr_discipline_of_run_ok, ptr_run_ok_def] >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Triviality m2v_raw_assign:
  j.inst_opcode = ASSIGN /\ alloc_bound_ok s t /\ raw_mem_ok C source i s ==>
  raw_mem_ok C' target j t
Proof
  simp[raw_mem_ok_def, alloc_bound_ok_def, dalloca_no_wrap_def,
       inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def] >> decide_tac
QED

(* The source decode-read exemption needs no simulation argument at a
   non-stopped point: pointer discipline already bounds all its reads. *)
Triviality m2v_mem_source_frontiers:
  raw_mem_ok C source i s /\ ~in_revert_forward source s /\
  frame_reachable_while F (\G tn func i s. ~decode_stop G tn func s)
    vs C stk PG G tn source i s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  access_ok lo G source i s ==>
  inst_mem_below_frontiers i s
Proof
  strip_tac >>
  `inst_mem_ok_in_fn source i s` by fs[raw_mem_ok_def] >>
  simp[inst_mem_below_frontiers_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `decode_read_at source i s`
      >- (drule_all_then strip_assume_tac taintAgreeReadWindowTheory.ld_frame_reachable_access_read_range >>
          simp[]) >>
      irule ld_source_range_frontier >>
      qexistsl_tac [`source`, `i`, `source_memory_read_ranges`, `s`] >> simp[]) >>
  rpt gen_tac >> strip_tac >> irule ld_source_range_frontier >>
  qexistsl_tac [`source`, `i`, `source_memory_write_ranges`, `s`] >> simp[]
QED

Triviality m2v_mem_kept_frontiers:
  inst_mem_below_frontiers i s /\ dalloca_no_wrap i s /\ i.inst_opcode <> DRET /\
  MEM i (fn_insts func) /\ m2v_fresh_names_disjoint func /\ taint_ok func tn i s /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars func))) ==>
  inst_mem_below_frontiers i t /\ dalloca_no_wrap i t
Proof
  strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars func` by
     (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars func))` >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_fmp = s.vs_fmp` by
    (drule_then mp_tac taintAgreeTheory.taint_agree_frame >>
     simp[Abbr `tr`, venomStateTheory.venom_state_component_equality]) >>
  `!oper. MEM oper i.inst_operands /\
    ~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] ==>
    eval_operand oper t = eval_operand oper s` by
    (rpt strip_tac >> irule m2v_mem_same_operand >>
     qexistsl_tac [`D`, `X`, `dyn`, `func`, `tn`] >>
     conj_tac >- metis_tac[] >>
     conj_tac >- (drule_all_then ACCEPT_TAC frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion) >>
     fs[Abbr `tr`]) >>
  `source_memory_read_ranges i t = source_memory_read_ranges i s` by
    (Cases_on `MEM i.inst_opcode [MLOAD; ILOAD; MCOPY; DRET; RETURN; REVERT;
                                  SHA3; LOG; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
     >- (irule o1ContractCfgNormTheory.supply_read_ranges_cong >> rpt strip_tac >>
         first_x_assum irule >> fs[MEM]) >>
     simp[o1FrameLockstepTheory.read_ranges_other]) >>
  `source_memory_write_ranges i tr = source_memory_write_ranges i s` by
    (drule_all_then ACCEPT_TAC taintAgreeTheory.taint_agree_write_ranges) >>
  `source_memory_write_ranges i tr = source_memory_write_ranges i t` by
    (irule o1ContractCfgNormTheory.supply_write_ranges_cong >> simp[Abbr `tr`] >>
     qx_gen_tac `oper` >> Cases_on `oper` >>
     simp[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
          finite_mapTheory.FLOOKUP_DRESTRICT, pred_setTheory.IN_COMPL]) >>
  `source_memory_write_ranges i t = source_memory_write_ranges i s` by metis_tac[] >>
  conj_tac >- fs[inst_mem_below_frontiers_def] >>
  fs[dalloca_no_wrap_def] >> rpt strip_tac >>
  rename1 `eval_operand size_operand t = SOME size_word` >>
  `eval_operand size_operand t = eval_operand size_operand s` by
    (first_x_assum irule >> simp[]) >> metis_tac[]
QED

Triviality m2v_mem_inserted_store:
  j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao;Var pvar] /\
  i.inst_opcode = RETURN /\ i.inst_operands = [Var ao;size_op] /\
  MEM i (fn_insts source) /\ m2v_fresh_names_disjoint source /\
  taint_ok source tn i s /\ alloca_inv s /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars source))) /\
  MEM (ao,pvar,n) (m2v_promo_list source) /\ 32 <= n /\
  (!ai addr. MEM ai (fn_insts source) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [ao] /\
      lookup_var ao s = SOME addr ==> FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr,n)) /\
  raw_mem_ok C source i s ==> raw_mem_ok C' target j t
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_fmp = s.vs_fmp` by
    (drule_then mp_tac taintAgreeTheory.taint_agree_frame >>
     simp[venomStateTheory.venom_state_component_equality]) >>
  `MEM (Var ao) i.inst_operands` by simp[] >>
  `~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by simp[] >>
  drule_all_then assume_tac frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion >>
  `ao NOTIN m2v_fresh_vars source` by (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `eval_operand (Var ao) t = eval_operand (Var ao) s` by
    (irule m2v_mem_same_operand >> qexistsl_tac [`D`, `X`, `dyn`, `source`, `tn`] >> simp[]) >>
  drule_then strip_assume_tac mem2varProofsTheory.m2v_promo_list_is_alloca >>
  rename1 `alloc_inst.inst_opcode = ALLOCA` >>
  fs[raw_mem_ok_def, dalloca_no_wrap_def] >>
  PURE_REWRITE_TAC [inst_mem_ok_in_fn_def] >> disj1_tac >>
  simp[inst_mem_below_frontiers_def, contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def, codegenRelTheory.fixed_source_write_range_def] >>
  Cases_on `eval_operand (Var ao) s` >> simp[] >>
  rename1 `eval_operand (Var ao) s = SOME addr` >>
  `lookup_var ao s = SOME addr` by fs[venomStateTheory.eval_operand_def] >>
  `w2n addr + n <= s.vs_alloca_next` by
    (fs[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
     `FLOOKUP s.vs_allocas alloc_inst.inst_id = SOME (w2n addr,n)` by
       (qpat_assum `!a. MEM a (fn_insts source) /\ _ ==> _`
          (qspec_then `alloc_inst` mp_tac) >> simp[]) >>
     metis_tac[arithmeticTheory.ADD_COMM]) >>
  Cases_on `eval_operand (Var pvar) t` >> simp[] >> decide_tac
QED

Triviality m2v_mem_return_post_store:
  i.inst_opcode = RETURN /\ w.inst_opcode = MSTORE /\
  step_inst_base w t0 = OK te /\
  inst_mem_below_frontiers i t0 /\ t0.vs_alloca_next < dimword (:256) /\
  w2n t0.vs_initial_fmp <= w2n t0.vs_fmp ==>
  raw_mem_ok C' target i (te with vs_inst_idx := k)
Proof
  strip_tac >> qabbrev_tac `t = te with vs_inst_idx := k` >>
  qpat_x_assum `step_inst_base w t0 = OK te` mp_tac >>
  simp[venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomExecSemanticsTheory.exec_write2_def,
    AllCaseEqs()] >> strip_tac >>
  rename1 `mstore (w2n addr) value t0 = te` >>
  `!oper. eval_operand oper t = eval_operand oper t0` by
    (qx_gen_tac `oper` >> Cases_on `oper` >> gvs[Abbr `t`, venomStateTheory.mstore_def,
     venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def]) >>
  `source_memory_read_ranges i t = source_memory_read_ranges i t0` by
    simp[o1ContractCfgNormTheory.supply_read_ranges_cong] >>
  `source_memory_write_ranges i t = source_memory_write_ranges i t0` by
    (irule o1ContractCfgNormTheory.supply_write_ranges_cong >> gvs[Abbr `t`, venomStateTheory.mstore_def]) >>
  `t.vs_alloca_next = t0.vs_alloca_next /\ t.vs_initial_fmp = t0.vs_initial_fmp /\
    t.vs_fmp = t0.vs_fmp` by gvs[Abbr `t`, venomStateTheory.mstore_def] >>
  `inst_mem_below_frontiers i t` by fs[inst_mem_below_frontiers_def] >>
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, dalloca_no_wrap_def]
QED

Triviality m2v_mem_raw_kept:
  raw_mem_ok C source i s /\ inst_mem_below_frontiers i s /\ i.inst_opcode <> DRET /\
  MEM i (fn_insts source) /\ m2v_fresh_names_disjoint source /\ taint_ok source tn i s /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars source))) ==>
  inst_mem_below_frontiers i t /\ raw_mem_ok C' target i t
Proof
  strip_tac >>
  `dalloca_no_wrap i s` by fs[raw_mem_ok_def] >>
  drule_all_then strip_assume_tac m2v_mem_kept_frontiers >>
  simp[] >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_fmp = s.vs_fmp` by
    (drule_then mp_tac taintAgreeTheory.taint_agree_frame >>
     simp[venomStateTheory.venom_state_component_equality]) >>
  fs[raw_mem_ok_def, inst_mem_ok_in_fn_def]
QED

Triviality m2v_mem_nonreturn_head:
  i.inst_opcode <> RETURN /\
  (HD (FST (m2v_rewrite_inst_supply promos supply i))).inst_opcode <> ASSIGN ==>
  HD (FST (m2v_rewrite_inst_supply promos supply i)) = i
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  rename1 `FIND _ promos = SOME promo` >> PairCases_on `promo` >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Triviality m2v_mem_return_store_head:
  i.inst_opcode = RETURN /\ HD (FST (m2v_rewrite_inst_supply promos supply i)) <> i ==>
  ?ao pvar n size_op.
    MEM (ao,pvar,n) promos /\ i.inst_operands = [Var ao;size_op] /\
    (HD (FST (m2v_rewrite_inst_supply promos supply i))).inst_opcode = MSTORE /\
    (HD (FST (m2v_rewrite_inst_supply promos supply i))).inst_operands = [Var ao;Var pvar]
Proof
  strip_tac >> fs[m2v_rewrite_inst_supply_def] >>
  CASE_TAC >> gvs[] >> rename1 `FIND _ promos = SOME promo` >>
  PairCases_on `promo` >> rename1 `FIND _ promos = SOME (ao,pvar,n)` >>
  drule_then assume_tac venomInstTheory.FIND_MEM >>
  `MEM (Var ao) i.inst_operands` by
    (drule_then mp_tac venomInstTheory.FIND_P >> simp[]) >>
  `m2v_promote_inst pvar ao n i <> [i]` by
    (strip_tac >> fs[m2v_promote_inst_supply_def]) >>
  drule_all_then strip_assume_tac mem2varBlockSimHelpersTheory.m2v_promote_return_format >>
  rename1 `i.inst_operands = [Var ao;size_operand]` >>
  Cases_on `fresh_inst_id supply` >>
  map_every qexists_tac [`ao`, `pvar`, `n`, `size_operand`] >>
  simp[m2v_promote_inst_supply_def]
QED

Triviality m2v_mem_raw_head:
  (j with inst_id := (HD (FST (m2v_rewrite_inst_supply
    (m2v_promo_list source) supply i))).inst_id) =
      HD (FST (m2v_rewrite_inst_supply (m2v_promo_list source) supply i)) /\
  (j.inst_id <> (HD (FST (m2v_rewrite_inst_supply (m2v_promo_list source) supply i))).inst_id ==>
    i.inst_opcode = RETURN /\ HD (FST (m2v_rewrite_inst_supply (m2v_promo_list source) supply i)) <> i) /\
  raw_mem_ok C source i s /\ inst_mem_below_frontiers i s /\ i.inst_opcode <> DRET /\
  MEM i (fn_insts source) /\ m2v_fresh_names_disjoint source /\ taint_ok source tn i s /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars source))) /\
  alloc_bound_ok s t /\ alloca_inv s /\ m2v_promo_sizes_bounded source /\
  (!ao pvar n ai. MEM (ao,pvar,n) (m2v_promo_list source) /\ MEM ai (fn_insts source) /\
    ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [ao] ==>
    !addr. lookup_var ao s = SOME addr ==> FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr,n)) ==>
  raw_mem_ok C' target j t
Proof
  strip_tac >>
  Cases_on `j.inst_opcode = ASSIGN`
  >- drule_all_then MATCH_ACCEPT_TAC m2v_raw_assign >>
  qabbrev_tac `head = HD (FST (m2v_rewrite_inst_supply (m2v_promo_list source) supply i))` >>
  Cases_on `head = i`
  >- (`j = i` by gvs[instruction_component_equality] >>
      qpat_x_assum `j = i` SUBST_ALL_TAC >>
      drule_all_then (MATCH_ACCEPT_TAC o CONJUNCT2 o SPEC_ALL) m2v_mem_raw_kept) >>
  `j.inst_opcode = head.inst_opcode /\ j.inst_operands = head.inst_operands` by
    fs[instruction_component_equality] >>
  `i.inst_opcode = RETURN` by
    (spose_not_then assume_tac >>
     `head.inst_opcode <> ASSIGN` by metis_tac[] >>
     fs[Abbr `head`] >> drule_all m2v_mem_nonreturn_head >> simp[]) >>
  fs[Abbr `head`] >>
  drule_all_then strip_assume_tac m2v_mem_return_store_head >>
  rename1 `MEM (ao,pvar,n) (m2v_promo_list source)` >>
  rename1 `i.inst_operands = [Var ao;size_op]` >>
  `j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao;Var pvar]` by simp[] >>
  `32 <= n` by (drule_all_then ACCEPT_TAC mem2varBlockSimHelpersTheory.m2v_promo_sizes_bounded_MEM) >>
  `!ai addr. MEM ai (fn_insts source) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [ao] /\
      lookup_var ao s = SOME addr ==> FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr,n)` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule_all >> simp[]) >>
  drule_all_then MATCH_ACCEPT_TAC m2v_mem_inserted_store
QED

(* Block lookup does not require freshness of the instruction ids. *)
Triviality m2v_mem_distinct_labels:
  wf_function source /\ m2v_promo_sizes_bounded source /\
  target = FST (m2v_transform_function_supply_raw supply source) ==>
  ALL_DISTINCT (fn_labels target)
Proof
  strip_tac >>
  `?su. m2v_transform_function_supply supply source = SOME (target,su)` by
    (simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def] >>
     Cases_on `m2v_transform_function_supply_raw supply source` >> simp[]) >>
  drule_then (assume_tac o CONJUNCT2) m2v_supply_id_eq_raw >>
  qpat_x_assum `target = FST _` kall_tac >>
  `fn_labels target = fn_labels (m2v_transform_function_raw source)` by
    (fs[fn_labels_def, LIST_REL_EL_EQN] >>
     simp[Once LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
     first_x_assum drule >> fs[EL_MAP]) >>
  fs[venomWfTheory.wf_function_def, fn_labels_def, m2v_transform_function_raw_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Triviality m2v_mem_closed_frame_raw:
  o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
  raw_mem_ok C fn i s /\ ~in_revert_forward fn s /\ ~decode_stop G tn fn s /\
  wf_function fn /\ active_inst fn i s /\ MEM i (fn_insts fn) /\
  m2v_fresh_names_disjoint fn /\ m2v_promo_sizes_bounded fn /\ i.inst_opcode <> DRET /\
  active_inst fn' j t /\ ALL_DISTINCT (fn_labels fn') /\ alloc_bound_ok s t ==>
  ^(List.last (snd (strip_comb (snd (dest_imp (statement m2v_stopped_pullback))))))
    stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
  raw_mem_ok C' fn' j t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  BETA_TAC >> strip_tac
  >- (drule_all_then strip_assume_tac m2v_mem_pair_state_ok >>
      fs[ptrDisciplineTheory.ptr_state_ok_def] >>
      drule_all_then assume_tac m2v_mem_source_frontiers >>
      `alloca_inv s` by
        (drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
         drule_all_then ACCEPT_TAC o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv) >>
      drule_all_then MATCH_ACCEPT_TAC m2v_mem_raw_head)
  >- (drule_all_then strip_assume_tac m2v_mem_pair_state_ok >>
      fs[ptrDisciplineTheory.ptr_state_ok_def] >>
      drule_all_then assume_tac m2v_mem_source_frontiers >>
      `i.inst_opcode <> DRET` by simp[] >>
      drule_all_then (strip_assume_tac o SPEC_ALL) m2v_mem_raw_kept >>
      drule_all_then strip_assume_tac m2v_mem_return_store_head >>
      rename1 `step_inst_base _ pre_store = OK post_store` >>
      `pre_store.vs_alloca_next < dimword (:256) /\
       w2n pre_store.vs_initial_fmp <= w2n pre_store.vs_fmp` by fs[raw_mem_ok_def] >>
      gvs[] >> drule_all_then MATCH_ACCEPT_TAC m2v_mem_return_post_store) >>
  (* The target interval certificate covers the terminal endpoint without
     needing to infer an endpoint exemption from the source guard. *)
  rename1 `revert_forward_pair src_bb first last` >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx` by
    (drule_then mp_tac taintAgreeTheory.taint_agree_frame >>
     simp[venomStateTheory.venom_state_component_equality]) >>
  drule_all_then (qspec_then `fsup` (qx_choose_then `dst_bb` strip_assume_tac)) m2v_supply_revert_pair >>
  drule_all_then (qx_choose_then `active_bb` strip_assume_tac)
    lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  qpat_x_assum `fn' = FST _` SUBST_ALL_TAC >>
  irule ld_forward_suffix_raw >>
  `get_instruction dst_bb t.vs_inst_idx = SOME j` by
    ((`active_bb = dst_bb` by
       ((qpat_assum `lookup_block t.vs_current_bb _ = SOME active_bb` mp_tac >> simp[] >> (bossLib.gvs []))) >>
     simp[] >> (metisTools.METIS_TAC []))) >>
  rpt conj_tac
  >- (fs[alloc_bound_ok_def, raw_mem_ok_def] >> decide_tac)
  >- fs[alloc_bound_ok_def, raw_mem_ok_def] >>
  qexistsl_tac [`dst_bb`, `first`, `last`] >> gvs[] >> decide_tac
QED

Triviality m2v_mem_raw_stopped:
  ^m2v_stage_hyps /\ raw_mem_ok C fn i s /\ active_inst fn' j t /\
  ALL_DISTINCT (fn_labels fn') /\ alloc_bound_ok s t /\ decode_stop G' tg fn' t ==>
  raw_mem_ok C' fn' j t
Proof
  strip_tac >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then (assume_tac o CONJUNCT1) decodeStopReachTheory.decode_stop_at_block >>
  `in_decode_abort_prefix fn' t` by
    (simp[decodeAbortDefsTheory.in_decode_abort_prefix_def] >> metis_tac[]) >>
  drule_then assume_tac m2v_supply_dload_count >>
  drule_then assume_tac m2v_supply_has_dalloca >>
  `!b. MEM b fn'.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME b` by
    (rpt strip_tac >> irule venomExecPropsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
  mp_tac decode_prefix_mem_carry >>
  (impl_tac >- (rpt conj_tac >> asm_rewrite_tac[] >> simp[])) >>
  disch_then (irule o CONJUNCT1) >> first_assum ACCEPT_TAC
QED

Triviality m2v_mem_raw_frame:
  ^m2v_stage_hyps /\ raw_mem_ok C fn i s /\
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn' j t ==>
  ^(List.last (snd (strip_comb (snd (dest_imp (statement m2v_stopped_pullback))))))
    stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
  raw_mem_ok C' fn' j t
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "stage") strip_assume_tac) >>
  asm "stage" strip_assume_tac >> BETA_TAC >> disch_tac >>
  `alloc_bound_ok s t` by (match_mp_tac m2v_pull_alloc_bound >> first_assum ACCEPT_TAC) >>
  drule_then (assume_tac o CONJUNCT1) ptrSafeRunTheory.frame_reachable_functions_member >>
  `wf_function fn /\ dretDesugarDefs$no_dret fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `o2_fn_row_djmp_inv 8 fn /\ m2v_promo_sizes_bounded fn` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn')` by
    (qpat_assum `(fn' = FST _) /\ _` (assume_tac o CONJUNCT1) >>
     drule_all_then ACCEPT_TAC m2v_mem_distinct_labels) >>
  Cases_on `decode_stop G tn fn s`
  >- (`decode_stop G' tg fn' t` by
        (mp_tac m2v_pull_decode_stop >>
         (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC)) >>
         simp[]) >>
      mp_tac m2v_mem_raw_stopped >>
      (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      simp[]) >>
  drule_then (assume_tac o CONJUNCT1) m2v_stage_row8 >>
  drule_then assume_tac m2v_row_fresh_names_disjoint >>
  drule_then assume_tac o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active >>
  drule_then assume_tac contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
  Cases_on `in_revert_forward fn s`
  >- (mp_tac m2v_pull_revert_boundary_mem >>
      (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (irule o CONJUNCT1) >> first_assum ACCEPT_TAC) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (mp_tac m2v_pull_assign_boundary_mem >>
      (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> first_assum ACCEPT_TAC)) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (irule o CONJUNCT1) >> first_assum ACCEPT_TAC) >>
  `i.inst_opcode <> DRET` by fs[dretDesugarDefsTheory.no_dret_def] >>
  mp_tac m2v_mem_closed_frame_raw >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  BETA_TAC >> (impl_tac >- first_assum ACCEPT_TAC) >> simp[]
QED

Theorem m2v_mem_raw_frame_upto:
  ^m2v_stage_cut_hyps /\ gas_cut n vs s /\ raw_mem_ok C fn i s /\
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn' j t ==>
  ^(List.last (snd (strip_comb (snd (dest_imp (statement m2v_stopped_pullback))))))
    stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
  raw_mem_ok C' fn' j t
Proof
  cheat
QED

Theorem m2v_stage_raw_mem:
  !(fsup :ir_function -> ir_supply) (C' :venom_context) (C :venom_context)
      (D :dead) (vs :venom_state).
    (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
     code_layout_valid vs /\ dead_wf D /\ src_inv_of F o2_ptr_ok D C vs) /\
    o1_ctx_shape_at ShapeO2 C /\
    EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    C' =
    C with
    ctx_functions :=
      MAP
        (\(fn :ir_function).
           FST (m2v_transform_function_supply_raw (fsup fn) fn))
        C.ctx_functions ==>
    mem_inv raw_mem_ok C' vs
Proof
  rpt gen_tac >> disch_then (fn th => mk_asm "stage" th >> strip_assume_tac th) >>
  `mem_inv raw_mem_ok C vs` by fs[src_inv_of_def] >>
  PURE_REWRITE_TAC [mem_inv_raw_reachable] >>
  conj_tac >- (irule m2v_mem_stage_entry >> metis_tac[]) >>
  map_every qx_gen_tac [`target`, `j`, `t`] >> strip_tac >>
  `active_inst target j t` by (drule_then ACCEPT_TAC contextRawReachableTheory.raw_reachable_active) >>
  mp_tac m2v_mem_stage_coverage >>
  (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `source` (qx_choose_then `i` (qx_choose_then `s`
    (CONJUNCTS_THEN2 assume_tac assume_tac)))) >>
  `raw_mem_ok C source i s` by fs[mem_inv_raw_reachable] >>
  qpat_x_assum `pullback_mem_pair _ _ _ _ _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [pullback_mem_pair_def] >>
  disch_then (DISJ_CASES_THEN2
    (qx_choose_then `stk` (qx_choose_then `PG` (qx_choose_then `G` (qx_choose_then `tn`
     (qx_choose_then `stk'` (qx_choose_then `PG'` (qx_choose_then `G'` (qx_choose_then `tg`
        (CONJUNCTS_THEN2 assume_tac (assume_tac o BETA_RULE)))))))))) strip_assume_tac)
  >- (mp_tac (Q.INST [`fn` |-> `source`, `fn'` |-> `target`] m2v_mem_raw_frame) >> BETA_TAC >>
      (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
  drule_then assume_tac m2v_supply_dload_count >>
  drule_then assume_tac m2v_supply_has_dalloca >>
  mp_tac (Q.INST [`fn'` |-> `target`, `fn` |-> `source`] decode_prefix_mem_carry) >>
  (impl_tac >- (rpt conj_tac >> asm_rewrite_tac[] >> simp[])) >>
  disch_then (irule o CONJUNCT1) >> first_assum ACCEPT_TAC
QED

Triviality m2v_mem_offset_shape:
  (j with inst_id := (HD (FST (m2v_rewrite_inst_supply promos supply i))).inst_id) =
      HD (FST (m2v_rewrite_inst_supply promos supply i)) /\
  (j.inst_opcode = DLOAD \/ j.inst_opcode = DLOADBYTES) ==>
  j.inst_opcode = i.inst_opcode /\ j.inst_operands = i.inst_operands
Proof
  disch_then (CONJUNCTS_THEN2
    (mp_tac o BETA_RULE o AP_TERM ``\(inst:instruction). (inst.inst_opcode,inst.inst_operands)``)
    assume_tac) >>
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  rename1 `FIND _ promos = SOME promo` >> PairCases_on `promo` >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def,
       irSupplyTheory.fresh_inst_id_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Triviality m2v_mem_offset_kept:
  (i.inst_opcode = DLOAD \/ i.inst_opcode = DLOADBYTES) /\
  i.inst_opcode = j.inst_opcode /\ i.inst_operands = j.inst_operands /\
  MEM i (fn_insts func) /\ m2v_fresh_names_disjoint func /\ taint_ok func tn i s /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars func))) /\
  dload_offset_ok C func i s ==>
  dload_offset_ok C' target j t
Proof
  strip_tac >>
  `t.vs_code = s.vs_code /\ t.vs_data_section = s.vs_data_section` by
    (drule_then mp_tac taintAgreeTheory.taint_agree_frame >>
     simp[venomStateTheory.venom_state_component_equality]) >>
  qpat_x_assum `dload_offset_ok C func i s`
    (mp_tac o PURE_REWRITE_RULE [lowerDloadDefsTheory.dload_offset_ok_def]) >>
  disch_then (mk_asm "offset") >>
  PURE_REWRITE_TAC [lowerDloadDefsTheory.dload_offset_ok_def] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "shape") assume_tac) >>
  rename1 `eval_operand oper t = SOME off` >>
  `MEM oper i.inst_operands` by (asm "shape" strip_assume_tac >> gvs[]) >>
  `op_taint tn oper = {}` by
    (`~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by
       (qpat_x_assum `i.inst_opcode = j.inst_opcode` kall_tac >> simp[]) >>
     drule_all_then ACCEPT_TAC frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion) >>
  `eval_operand oper t = eval_operand oper s` by
    (irule m2v_mem_same_operand >> qexistsl_tac [`D`, `X`, `dyn`, `func`, `tn`] >>
     fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `eval_operand oper s = SOME off` by metis_tac[] >>
  asm "offset" (qspecl_then [`oper`, `off`] mp_tac) >> asm "shape" mp_tac >> simp[]
QED

Triviality m2v_mem_offset_frame:
  src_inv_of F o2_ptr_ok D C vs /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  raw_reachable vs C source i s /\ frame_reachable F vs C stk PG G tn source i s /\
  (j.inst_opcode = DLOAD \/ j.inst_opcode = DLOADBYTES) /\
  (j with inst_id := (HD (FST (m2v_rewrite_inst_supply
     (m2v_promo_list source) supply i))).inst_id) =
      HD (FST (m2v_rewrite_inst_supply (m2v_promo_list source) supply i)) /\
  taint_agree (ctx_has_dalloca C) D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars source))) ==>
  dload_offset_ok C' target j t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac m2v_mem_offset_shape >>
  drule_then mp_tac decodeStopReachTheory.frame_reachable_outside_decode_window >>
  (impl_tac >- (qpat_x_assum `j.inst_opcode = DLOAD \/ j.inst_opcode = DLOADBYTES` strip_assume_tac >>
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def])) >>
  strip_tac >>
  drule_all_then strip_assume_tac m2v_mem_pair_state_ok >>
  `taint_ok source tn i s` by fs[ptrDisciplineTheory.ptr_state_ok_def] >>
  drule_then (assume_tac o CONJUNCT1) ptrSafeRunTheory.frame_reachable_functions_member >>
  `o2_fn_row_djmp_inv 8 source` by fs[EVERY_MEM] >>
  drule_then (assume_tac o CONJUNCT1) m2v_stage_row8 >>
  drule_then assume_tac m2v_row_fresh_names_disjoint >>
  drule_then (assume_tac o MATCH_MP contextActiveInstPropsTheory.active_inst_mem_fn_insts)
    contextRawReachableTheory.raw_reachable_active >>
  `dload_offset_ok C source i s` by fs[src_inv_of_def, mem_inv_raw_reachable] >>
  irule m2v_mem_offset_kept >>
  metis_tac[]
QED

Theorem m2v_mem_offset_frame_upto:
  o2_safe_cut D lo n C vs /\ gas_cut n vs s /\
  EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  raw_reachable vs C source i s /\ frame_reachable F vs C stk PG G tn source i s /\
  (j.inst_opcode = DLOAD \/ j.inst_opcode = DLOADBYTES) /\
  (j with inst_id := (HD (FST (m2v_rewrite_inst_supply
     (m2v_promo_list source) supply i))).inst_id) =
      HD (FST (m2v_rewrite_inst_supply (m2v_promo_list source) supply i)) /\
  taint_agree (ctx_has_dalloca C) D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars source))) ==>
  dload_offset_ok C' target j t
Proof
  cheat
QED

Theorem m2v_stage_dload_offset:
  !(fsup :ir_function -> ir_supply) (C' :venom_context) (C :venom_context)
      (D :dead) (vs :venom_state).
    (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
     code_layout_valid vs /\ dead_wf D /\ src_inv_of F o2_ptr_ok D C vs) /\
    o1_ctx_shape_at ShapeO2 C /\
    EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    C' =
    C with
    ctx_functions :=
      MAP
        (\(fn :ir_function).
           FST (m2v_transform_function_supply_raw (fsup fn) fn))
        C.ctx_functions ==>
    mem_inv dload_offset_ok C' vs
Proof
  rpt gen_tac >> disch_then (fn th => mk_asm "stage" th >> strip_assume_tac th) >>
  `mem_inv dload_offset_ok C vs` by fs[src_inv_of_def] >>
  drule_then assume_tac m2v_supply_dload_count >>
  drule_then assume_tac m2v_supply_has_dalloca >>
  PURE_REWRITE_TAC [mem_inv_raw_reachable] >>
  conj_tac >- (irule m2v_mem_stage_entry >> metis_tac[]) >>
  map_every qx_gen_tac [`target`, `j`, `t`] >> strip_tac >>
  Cases_on `j.inst_opcode = DLOAD \/ j.inst_opcode = DLOADBYTES`
  >- (mp_tac m2v_mem_stage_coverage >>
      (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> first_assum ACCEPT_TAC)) >>
      disch_then (qx_choose_then `source` (qx_choose_then `i` (qx_choose_then `s`
        (CONJUNCTS_THEN2 assume_tac mp_tac)))) >>
      PURE_REWRITE_TAC [pullback_mem_pair_def] >> BETA_TAC >> strip_tac
      >- (drule_all_then MATCH_ACCEPT_TAC m2v_mem_offset_frame)
      >- (fs[lowerDloadDefsTheory.dload_offset_ok_def])
      >- (drule_all_then MATCH_ACCEPT_TAC m2v_mem_offset_frame) >>
      mp_tac (Q.INST [`fn'` |-> `target`, `fn` |-> `source`] decode_prefix_mem_carry) >>
      (impl_tac >- (rpt conj_tac >> asm_rewrite_tac[] >> simp[])) >>
      disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  fs[lowerDloadDefsTheory.dload_offset_ok_def]
QED

Theorem m2v_stage_dload_headroom:
  !(fsup :ir_function -> ir_supply) (C' :venom_context) (C :venom_context)
      (D :dead) (vs :venom_state).
    (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
     code_layout_valid vs /\ dead_wf D /\ src_inv_of F o2_ptr_ok D C vs) /\
    o1_ctx_shape_at ShapeO2 C /\
    EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    C' =
    C with
    ctx_functions :=
      MAP
        (\(fn :ir_function).
           FST (m2v_transform_function_supply_raw (fsup fn) fn))
        C.ctx_functions ==>
    mem_inv
      (dload_headroom_ok :venom_context ->
                          ir_function -> instruction -> venom_state -> bool) C'
      vs
Proof
  rpt gen_tac >> disch_then (fn th =>
    mk_asm "stage" th >> strip_assume_tac th) >>
  `mem_inv dload_headroom_ok C vs` by fs[src_inv_of_def] >>
  drule_then assume_tac m2v_supply_dload_count >>
  drule_then assume_tac m2v_supply_has_dalloca >>
  PURE_REWRITE_TAC [mem_inv_raw_reachable] >>
  conj_tac >- (irule m2v_mem_stage_entry >> metis_tac[]) >>
  map_every qx_gen_tac [`target`, `j`, `t`] >> strip_tac >>
  mp_tac m2v_mem_stage_coverage >>
  (impl_tac >- (conj_tac >- asm "stage" ACCEPT_TAC >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `source` (qx_choose_then `i` (qx_choose_then `s`
    (CONJUNCTS_THEN2 assume_tac assume_tac)))) >>
  `alloc_bound_ok s t` by
    (qpat_x_assum `pullback_mem_pair _ _ _ _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [pullback_mem_pair_def] >> strip_tac
     >- first_assum (ACCEPT_TAC o MATCH_MP (GEN_ALL m2v_pull_alloc_bound) o BETA_RULE) >>
     first_assum ACCEPT_TAC) >>
  irule dload_headroom_transport >>
  qexistsl_tac [`C`, `source`, `i`, `s`] >> fs[alloc_bound_ok_def, mem_inv_raw_reachable]
QED

(* Before the n-th reading. *)
Theorem m2v_stage_dload_headroom_upto:
  ^m2v_stage_cut_hyps ==>
  mem_inv (\ctx fn i s. gas_cut n vs s ==> dload_headroom_ok ctx fn i s) C' vs
Proof
  cheat
QED

val m2v_stage_pull =
  List.last (snd (strip_comb (snd (dest_imp (statement m2v_stopped_pullback)))));

val m2v_stage_boundary_run = checked_statement "m2v_stage_boundary_run"
  ["C", "C'", "D", "vs", "fsup", "isup", "lo"] ``
  ^m2v_stage_hyps /\ fixed_region_reserved lo C /\
  ptr_discipline_of F o2_ptr_ok lo C vs ==>
  boundary_run_ok F lo vs C ^m2v_stage_pull``;

val stage_reachable_fn_text = checked_statement "reachable_fn"
  ["rpolicy", "view", "C", "C'"] ``
  ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions ==>
  EVERY (\fn. reachable_fn fn = fn) C'.ctx_functions``;

Triviality m2v_step_phi_operands_wf:
  fn_pass_step policy (CFP_Simple VP_Mem2Var) observed supply func out /\
  fn_inst_wf func /\ MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = PHI ==>
  phi_well_formed inst.inst_operands
Proof
  strip_tac >>
  `?su. m2v_transform_function_supply supply func = SOME (out.fpo_function,su)` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
          venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()] >>
     rpt strip_tac >> rename1 `m2v_transform_function_supply supply func = SOME p` >>
     PairCases_on `p` >> gvs[] >> metis_tac[]) >>
  drule_then (drule_then strip_assume_tac o CONJUNCT1 o CONJUNCT2) m2v_supply_member >>
  fs[venomRunIdEquivTheory.nonalloc_id_eq_def] >>
  drule_all_then assume_tac m2v_rewrite_inst_preserves_phi >>
  drule_then (assume_tac o Q.SPEC `func`) m2v_rewrite_inst_phi >> gvs[] >>
  drule_all_then ACCEPT_TAC sue_fn_inst_wf_phi
QED

Theorem m2v_stage_reachable_fn:
  !(C' :venom_context) (C :venom_context)
      (view :venom_context -> ir_function -> compilation_unit -> bool)
      (rpolicy :resolved_compiler_policy).
    ctx_pass_stage rpolicy (CFP_Simple VP_Mem2Var) view C C' /\
    o1_ctx_shape_at ShapeO2 C /\
    EVERY (o2_fn_row_djmp_inv (8 :num)) C.ctx_functions ==>
    EVERY (\(fn :ir_function). reachable_fn fn = fn) C'.ctx_functions
Proof
  rpt gen_tac >> strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac m2v_stage_member >>
  rename1 `fn_pass_step _ _ observed supply func out` >>
  `o1_fn_shape_at ShapeO2 C func` by (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `o1_fn_shape_at ShapeO2 observed.cu_context func` by
    (drule_all_then (fn th => REWRITE_TAC [th]) o1_fn_shape_at_ctx_eq >>
     first_assum ACCEPT_TAC) >>
  `fn_inst_wf func` by fs[o1_fn_shape_at_def] >>
  `o2_fn_row_djmp_inv 8 func` by fs[EVERY_MEM] >>
  drule_then strip_assume_tac m2v_stage_row8 >>
  qpat_x_assum `out.fpo_function = _` (SUBST_ALL_TAC o SYM) >>
  match_mp_tac walk_reachable_from_insts >> conj_asm1_tac
  >- (drule_all_then ACCEPT_TAC o2_mem2var_all_reachable) >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM bb out.fpo_function.fn_blocks` >>
  rename1 `MEM inst bb.bb_instructions` >>
  `MEM inst (fn_insts out.fpo_function)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule_all_then assume_tac m2v_step_phi_operands_wf >>
  drule_all_then (assume_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    o2_mem2var_phi_input_facts >>
  simp[reachable_inst_def] >>
  `filter_phi_ops (reachable_preds out.fpo_function bb.bb_label) inst.inst_operands =
   inst.inst_operands` suffices_by simp[] >>
  irule filter_phi_ops_all_preds >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM (pred, _) (phi_pairs inst.inst_operands)` >>
  `fn_cfg_edge out.fpo_function pred bb.bb_label` by metis_tac[] >>
  fs[reachable_preds_def, MEM_FILTER, fn_cfg_edge_def, all_reachable_def, EVERY_MEM] >>
  metis_tac[MEM_MAP]
QED

Theorem m2v_stage_ptr_discipline:
  ^m2v_stage_ptr_discipline
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac m2v_boundary_run >>
  drule_then assume_tac m2v_supply_has_dalloca >>
  `pulls_back F vs vs C C' ^m2v_stage_pull` by
    (match_mp_tac m2v_stopped_pullback >>
     conj_tac >- asm_rewrite_tac[] >>
     PURE_REWRITE_TAC [pulls_back_plain_def] >>
     match_mp_tac m2v_pullback >> asm_rewrite_tac[]) >>
  qpat_x_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
  PURE_REWRITE_TAC [ptr_discipline_of_run_ok] >> conj_tac
  >- (mp_tac (Q.INST [`vs'` |-> `vs`, `retaint` |-> `F`,
          `B` |-> `^m2v_stage_pull`] driver_ptr_run_carry) >>
      impl_tac >-
        (conj_tac >- fs[ptr_run_ok_def] >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- asm_rewrite_tac[] >>
         conj_tac >- first_assum (ACCEPT_TAC o Q.SPEC `isup`) >>
         first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  qexists_tac `P` >>
  drule_all_then assume_tac m2v_stage_reachable_fn >>
  PURE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_assum `EVERY (\fn. reachable_fn fn = fn) C'.ctx_functions`
    (drule_then SUBST1_TAC o SIMP_RULE bool_ss [EVERY_MEM]) >>
  drule_all_then strip_assume_tac m2v_stage_member >>
  rename1 `fn_pass_step _ _ observed supply func out` >>
  `?su. m2v_transform_function_supply supply func = SOME (out.fpo_function,su)` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
          venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()] >>
     rpt strip_tac >> rename1 `m2v_transform_function_supply supply func = SOME p` >>
     PairCases_on `p` >> gvs[] >> metis_tac[]) >>
  `o2_fn_row_djmp_inv 8 func` by
    (qpat_assum `EVERY (o2_fn_row_djmp_inv 8) _`
       (drule_then ACCEPT_TAC o REWRITE_RULE [EVERY_MEM])) >>
  drule_then strip_assume_tac m2v_stage_row8 >>
  `m2v_input_ok func` by
    (simp[m2v_input_ok_def] >> rpt conj_tac
     >- (qpat_assum `EVERY m2v_promotable_wf _`
           (drule_then ACCEPT_TAC o REWRITE_RULE [EVERY_MEM]))
     >- (irule m2v_row_fresh_names_disjoint >> first_assum ACCEPT_TAC)
     >- (qpat_assum `EVERY m2v_promo_sizes_bounded _`
           (drule_then ACCEPT_TAC o REWRITE_RULE [EVERY_MEM])) >>
     qpat_assum `EVERY m2v_return_size_bounded _`
       (drule_then ACCEPT_TAC o REWRITE_RULE [EVERY_MEM])) >>
  `o2_ptr_ok P func` by
    (qpat_assum `EVERY (\fn. o2_ptr_ok P fn /\ _) _`
       (drule_then (ACCEPT_TAC o CONJUNCT1) o SIMP_RULE bool_ss [EVERY_MEM])) >>
  drule_all_then assume_tac m2v_supply_o2_ptr_ok >>
  qpat_assum `out.fpo_function = _` (SUBST1_TAC o SYM) >> conj_tac >> first_assum ACCEPT_TAC
QED

val port_projection = checked_statement "port_projection"
  ["C", "C'", "D", "vs", "project"]
  (statement dse_single_pass_taint_projected);
val port_prov_support = checked_statement "port_prov_support" []
  (concl o2_frame_reachable_prov_support);
val port_root_use = checked_statement "port_root_use"
  ["v", "fn", "i"] (statement m2v_root_use);
val port_root_in_promo_list = checked_statement "port_root_in_promo_list"
  ["fn", "a", "v"] (statement m2v_root_in_promo_list);

val _ = List.app
  (fn (name, expected, th) =>
    if aconv expected (concl th) then ()
    else raise Fail ("Mem2Var stage " ^ name ^ ": literal statement differs"))
  [("dispatch", stage_dispatch_text, m2v_stage_dispatch),
   ("static", stage_static_text, m2v_stage_static),
   ("raw_mem", stage_raw_mem_text, m2v_stage_raw_mem),
   ("dload_offset", stage_dload_offset_text, m2v_stage_dload_offset),
   ("dload_headroom", stage_dload_headroom_text, m2v_stage_dload_headroom),
   ("reachable_fn", stage_reachable_fn_text, m2v_stage_reachable_fn)];

val _ = print "Position-9 dispatch, static, taint, output and port statements checked closed.\n";

(* Print the frozen split leaves and resolve their pass constants. *)
local
  val pass_names =
    ["transform_function", "transform_inst", "transform_block",
     "rewrite_function", "rewrite_inst", "rewrite_block",
     "m2v_transform_function_supply_raw", "m2v_rewrite_inst_supply",
     "m2v_promo_list", "m2v_fresh_vars"]

  fun is_pass_constant c =
    is_const c andalso List.exists (fn n => n = #Name (dest_thy_const c)) pass_names

  fun own_name c =
    let val {Thy, Name, ...} = dest_thy_const c in Thy ^ "$" ^ Name end

  fun show_var v =
    let val (name, ty) = dest_var v in name ^ " : " ^ Parse.type_to_string ty end

  fun show_leaf (name, th) =
    let
      val tm = statement th
      val owners = map own_name (find_terms is_pass_constant tm)
      val constants = List.foldl
        (fn (owner, seen) => if List.exists (fn x => x = owner) seen then seen
                             else seen @ [owner])
        [] owners
    in
      print ("MEM2VAR LEAF " ^ name ^ "\n" ^ Parse.term_to_string tm ^
             "\nFree variables: " ^ String.concatWith ", " (map show_var (free_vars tm)) ^
             "\nResolved pass constants: " ^ String.concatWith ", " constants ^ "\n")
    end
in
  val _ = List.app show_leaf
    [("m2v_coherence", m2v_coherence),
     ("m2v_pull_request_ordinary", m2v_pull_request_ordinary),
     ("m2v_pull_request_inserted_store", m2v_pull_request_inserted_store)]
end;

val _ = List.app
  (fn (name, th) => print ("MEM2VAR SUPPLIER " ^ name ^ "\n" ^
                           Parse.term_to_string (concl th) ^ "\n"))
  [("frameRawProjectionTheory.frame_reachable_raw",
     frameRawProjectionTheory.frame_reachable_raw),
   ("oracleExecPropsTheory.step_inst_base_oracle",
     oracleExecPropsTheory.step_inst_base_oracle),
   ("decodeStopReachTheory.frame_reachable_outside_decode_window",
     decodeStopReachTheory.frame_reachable_outside_decode_window),
   ("lowerDloadReturnBoundaryTheory.ld_bind_outputs_target_exists",
     lowerDloadReturnBoundaryTheory.ld_bind_outputs_target_exists),
   ("fmpStageBlockSimCodeTheory.active_inst_unique",
     fmpStageBlockSimCodeTheory.active_inst_unique)];
