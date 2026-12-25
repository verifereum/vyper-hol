Theory contextPlanSpillBound
Ancestors
  allocMono stackPlanGen stackPlanOps stackPlanTypes finite_map list rich_list
  arithmetic
Libs
  BasicProvers pairLib

Overload spill_count[local] =
  ``\ops. LENGTH (FILTER (\op. case op of SOSpill _ => T | _ => F) ops)``

Triviality spill_count_append[simp]:
  spill_count (xs ++ ys) = spill_count xs + spill_count ys
Proof
  simp[FILTER_APPEND_DISTRIB]
QED

Triviality alloc_spill_slot_upper:
  alloc_spill_slot a = (off,a') ==>
  a'.sa_next_offset <= a.sa_next_offset + 32
Proof
  Cases_on `a.sa_free_slots` >> simp[alloc_spill_slot_def] >>
  strip_tac >> gvs[]
QED

Triviality foldl_alloc_spill_bound:
  !items ops offs al.
    (SND (SND (FOLDL (\(ops,offs,al) item.
       (ops ++ [SOSpill (FST (alloc_spill_slot al))],
        SNOC (FST (alloc_spill_slot al)) offs,
        SND (alloc_spill_slot al))) (ops,offs,al) items))).sa_next_offset +
       32 * spill_count ops <=
    al.sa_next_offset + 32 * spill_count
      (FST (FOLDL (\(ops,offs,al) item.
       (ops ++ [SOSpill (FST (alloc_spill_slot al))],
        SNOC (FST (alloc_spill_slot al)) offs,
        SND (alloc_spill_slot al))) (ops,offs,al) items))
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `alloc_spill_slot al` >>
  rename1 `alloc_spill_slot al = (off,next)` >> simp[] >>
  drule alloc_spill_slot_upper >> strip_tac >>
  first_x_assum (qspecl_then [`ops ++ [SOSpill off]`, `SNOC off offs`, `next`] mp_tac) >>
  simp[] >> decide_tac
QED

Triviality do_spill_tos_bound:
  do_spill_tos ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[do_spill_tos_def] >> pairarg_tac >> simp[] >>
  strip_tac >> gvs[] >> drule alloc_spill_slot_upper >> simp[]
QED

Triviality do_spill_at_bound:
  do_spill_at dist ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[do_spill_at_def] >> IF_CASES_TAC >> gvs[]
  >- (strip_tac >> drule do_spill_tos_bound >> simp[]) >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule do_spill_tos_bound >> simp[]
QED

Triviality do_restore_bound:
  do_restore op ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[do_restore_def, AllCaseEqs()] >> strip_tac >>
  gvs[free_spill_slot_next_offset]
QED

Triviality restore_spilled_plan_bound:
  !targets ps ops post.
    restore_spilled_plan targets ps = (ops,post) ==>
    post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  Induct >> simp[restore_spilled_plan_def] >> rpt gen_tac >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  imp_res_tac do_restore_bound >> first_x_assum drule >> simp[] >> decide_tac
QED

Triviality do_swap_bound:
  do_swap dist ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[do_swap_def] >> rpt (IF_CASES_TAC >> gvs[]) >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> strip_tac >>
  gvs[foldl_free_next_offset] >>
  qspecl_then [`top_n (dist + 1) ps.ps_stack`, `[]`, `[]`, `ps.ps_alloc`]
    mp_tac foldl_alloc_spill_bound >> simp[SNOC_APPEND] >> decide_tac
QED

Triviality do_dup_bound:
  do_dup dist ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[do_dup_def] >> IF_CASES_TAC >> gvs[] >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> strip_tac >>
  gvs[foldl_free_next_offset] >>
  qspecl_then [`REVERSE (top_n (dist - 15) ps.ps_stack)`, `[]`, `[]`, `ps.ps_alloc`]
    mp_tac foldl_alloc_spill_bound >> simp[SNOC_APPEND] >> decide_tac
QED

Triviality reduce_depth_plan_bound:
  !fuel targets op f target_len ps ops post.
    reduce_depth_plan fuel targets op f target_len ps = (ops,post) ==>
    post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  Induct >> rpt gen_tac >> simp[reduce_depth_plan_def] >>
  every_case_tac >> gvs[] >> strip_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  imp_res_tac do_spill_at_bound >> first_x_assum drule >> simp[] >> decide_tac
QED

Triviality foldl_plan_steps_bound:
  !items (step : 'a -> plan_state -> stack_op list # plan_state) ops ps output post.
    (!item pre chunk next. step item pre = (chunk,next) ==>
      next.ps_alloc.sa_next_offset <= pre.ps_alloc.sa_next_offset + 32 * spill_count chunk) /\
    FOLDL (\(ops,st) item. let (chunk,next) = step item st in (ops ++ chunk,next))
      (ops,ps) items = (output,post) ==>
    post.ps_alloc.sa_next_offset + 32 * spill_count ops <=
      ps.ps_alloc.sa_next_offset + 32 * spill_count output
Proof
  Induct >> simp[] >> rpt gen_tac >> pairarg_tac >> simp[] >> strip_tac >>
  res_tac >>
  qpat_x_assum `!stp xs s ys t. _ /\ _ ==> _`
    (qspecl_then [`step`, `ops ++ chunk`, `next`, `output`, `post`] mp_tac) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >> decide_tac
QED

Triviality reorder_one_bound:
  reorder_one dfg targets i op ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  rewrite_tac[reorder_one_def] >>
  BasicProvers.LET_ELIM_TAC >>
  qpat_x_assum `_ = (_,post)` mp_tac >>
  BasicProvers.TOP_CASE_TAC
  >- (strip_tac >> gvs[AllCaseEqs()] >> imp_res_tac do_restore_bound >> decide_tac) >>
  BasicProvers.LET_ELIM_TAC >>
  qpat_x_assum `_ = (_,post)` mp_tac >>
  BasicProvers.TOP_CASE_TAC
  >- (strip_tac >> gvs[AllCaseEqs()] >> imp_res_tac do_restore_bound >>
      imp_res_tac reduce_depth_plan_bound >> decide_tac) >>
  BasicProvers.LET_ELIM_TAC >> gvs[AllCaseEqs()] >>
  imp_res_tac do_restore_bound >> imp_res_tac reduce_depth_plan_bound >>
  imp_res_tac do_swap_bound >> gvs[markerTheory.Abbrev_def] >> decide_tac
QED

Triviality reorder_prepare_plan_bound:
  reorder_prepare_plan targets ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[reorder_prepare_plan_def] >> pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  rename1 `FOLDL _ ([],restored) ordered = (spill_ops,post)` >>
  qspecl_then [`ordered`, `\op st. reduce_depth_plan
    (LENGTH st.ps_stack - LENGTH targets) targets op 0 0 st`,
    `[]`, `restored`, `spill_ops`, `post`] mp_tac foldl_plan_steps_bound >>
  simp[] >> impl_tac >- (rpt strip_tac >> drule reduce_depth_plan_bound >> simp[]) >>
  strip_tac >> imp_res_tac restore_spilled_plan_bound >> fs[] >> decide_tac
QED

Triviality reorder_plan_bound:
  reorder_plan dfg targets ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[reorder_plan_def] >> pairarg_tac >> simp[] >> strip_tac >>
  rename1 `FOLDL _ (prep,prepared) indexed = (ops,post)` >>
  qspecl_then [`indexed`, `\(i,op) st. reorder_one dfg targets i op st`,
    `prep`, `prepared`, `ops`, `post`] mp_tac foldl_plan_steps_bound >> simp[] >>
  impl_tac >-
    (conj_tac >- (Cases >> simp[] >> rpt strip_tac >> drule reorder_one_bound >> simp[]) >>
     qpat_assum `FOLDL _ (prep,prepared) indexed = (ops,post)`
       (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
     rpt AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
  strip_tac >> imp_res_tac reorder_prepare_plan_bound >> decide_tac
QED

Triviality emit_one_input_bound:
  emit_one_input opc live op ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  Cases_on `op` >> simp[emit_one_input_def, is_var_operand_def] >>
  every_case_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  every_case_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[] >> imp_res_tac do_restore_bound >> imp_res_tac do_dup_bound >>
  decide_tac
QED

Triviality emit_input_plan_bound:
  !opc operands live ps ops post.
    emit_input_plan opc operands live ps = (ops,post) ==>
    post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  gen_tac >> Induct >> simp[emit_input_plan_def] >> rpt gen_tac >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  imp_res_tac emit_one_input_bound >> first_x_assum drule >> simp[] >> decide_tac
QED

Triviality popmany_individual_bound:
  popmany_individual vars ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[popmany_individual_def] >> strip_tac >>
  rename1 `FOLDL _ ([],ps) sorted = (ops,post)` >>
  qabbrev_tac `step = \v st. case stack_get_depth v st.ps_stack of
    NONE => ([],st)
  | SOME dist =>
      let (swaps,next) = if dist = 0 then ([],st) else do_swap dist st in
      (swaps ++ [SOPop 1], next with ps_stack := stack_pop 1 next.ps_stack)` >>
  qspecl_then [`sorted`, `step`, `[]`, `ps`, `ops`, `post`]
    mp_tac foldl_plan_steps_bound >> simp[] >>
  impl_tac >-
    (conj_tac >-
       (simp[Abbr `step`] >> rpt gen_tac >> every_case_tac >> gvs[] >>
        rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
        imp_res_tac do_swap_bound >> decide_tac) >>
     qpat_assum `FOLDL _ ([],ps) sorted = (ops,post)`
       (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
     rpt AP_THM_TAC >> AP_TERM_TAC >>
     simp[Abbr `step`, FUN_EQ_THM, pairTheory.FORALL_PROD] >>
     rpt gen_tac >> every_case_tac >> simp[] >> rpt (pairarg_tac >> gvs[]) >>
     simp[APPEND_ASSOC]) >>
  simp[]
QED

Triviality popmany_plan_bound:
  popmany_plan vars ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  Cases_on `vars` >> simp[popmany_plan_def] >>
  every_case_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[] >>
  imp_res_tac do_swap_bound >> imp_res_tac popmany_individual_bound >> decide_tac
QED

Triviality optimistic_swap_plan_bound:
  optimistic_swap_plan dfg inst live is_term ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[optimistic_swap_plan_def] >> every_case_tac >> gvs[] >>
  strip_tac >> gvs[] >> imp_res_tac do_swap_bound >> decide_tac
QED

Triviality generate_phi_plan_bound:
  generate_phi_plan inst live halting ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[generate_phi_plan_def] >> every_case_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >> every_case_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  imp_res_tac do_dup_bound >> imp_res_tac popmany_plan_bound >> fs[] >> decide_tac
QED

Triviality generate_regular_inst_plan_bound:
  generate_regular_inst_plan liveness dfg cfg fn inst nl ih nit bbl ps = (ops, post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[generate_regular_inst_plan_def] >> rpt (pairarg_tac >> gvs[]) >>
  imp_res_tac emit_input_plan_bound >>
  `ps2.ps_alloc.sa_next_offset <= ps1.ps_alloc.sa_next_offset + 32 * spill_count join_ops` by
    (qpat_x_assum `(if _ then _ else _) = (join_ops,ps2)` mp_tac >>
     simp[AllCaseEqs()] >> strip_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
     imp_res_tac reorder_plan_bound >> imp_res_tac restore_spilled_plan_bound >> decide_tac) >>
  rpt BasicProvers.VAR_EQ_TAC >> imp_res_tac reorder_plan_bound >>
  `ps4.ps_alloc.sa_next_offset <= ps2.ps_alloc.sa_next_offset + 32 * spill_count reorder_ops` by
    (qpat_assum `(if _ then _ else _) = (reorder_ops,ps4)` mp_tac >>
     rw[AllCaseEqs()] >> gvs[] >> decide_tac) >>
  `ps8.ps_alloc.sa_next_offset <= ps7.ps_alloc.sa_next_offset + 32 * spill_count pop_ops` by
    (qpat_x_assum `(if _ then _ else _) = (pop_ops,ps8)` mp_tac >>
     rw[AllCaseEqs()] >> gvs[] >> imp_res_tac popmany_plan_bound >> simp[]) >>
  `ps9.ps_alloc.sa_next_offset <= ps8.ps_alloc.sa_next_offset + 32 * spill_count opt_ops` by
    (qpat_x_assum `(if _ then _ else _) = (opt_ops,ps9)` mp_tac >>
     rw[AllCaseEqs()] >> gvs[] >> imp_res_tac optimistic_swap_plan_bound >> simp[]) >>
  imp_res_tac generate_emit_ops_alloc >>
  rpt (qpat_x_assum `(if _ then _ else _) = _` kall_tac) >>
  IF_CASES_TAC >> strip_tac >> gvs[release_dead_spills_next_offset] >>
  qmatch_asmsub_abbrev_tac `FOLDL _ start outputs` >>
  `(FOLDL (\st out. st with ps_stack := stack_push (Var out) st.ps_stack)
      start outputs).ps_alloc = start.ps_alloc` by
    (MAP_EVERY qid_spec_tac [`start`, `outputs`] >> Induct >> simp[]) >>
  gvs[markerTheory.Abbrev_def] >> decide_tac
QED

Triviality generate_inst_plan_bound:
  generate_inst_plan liveness dfg cfg fn inst live halting term label ps = SOME (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[generate_inst_plan_def] >> every_case_tac >> gvs[] >>
  strip_tac >> gvs[generate_offset_plan_def, AllCaseEqs()] >>
  imp_res_tac generate_regular_inst_plan_bound >>
  imp_res_tac generate_phi_plan_bound >> simp[]
QED

Triviality prepare_params_plan_bound:
  prepare_params_plan liveness fn ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[prepare_params_plan_def] >> IF_CASES_TAC >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  imp_res_tac popmany_plan_bound >> imp_res_tac optimistic_swap_plan_bound >>
  `!(items : instruction list) start.
    (FOLDL (\st inst. st with ps_stack :=
        stack_push (Var (HD inst.inst_outputs)) st.ps_stack) start items).ps_alloc =
    start.ps_alloc` by (Induct >> simp[]) >>
  fs[] >> decide_tac
QED

Triviality clean_stack_plan_bound:
  clean_stack_plan liveness cfg fn bb ps = (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[clean_stack_plan_def] >> every_case_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  imp_res_tac popmany_plan_bound >> simp[]
QED

Triviality generate_block_insts_plan_bound:
  !insts liveness dfg cfg fn bb_label halting n_params block_len i ps ops post.
    generate_block_insts_plan liveness dfg cfg fn bb_label halting
      n_params block_len i insts ps = SOME (ops,post) ==>
    post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  Induct >> rpt gen_tac >> simp[Once generate_block_insts_plan_def] >>
  every_case_tac >> gvs[] >> strip_tac >> gvs[] >>
  imp_res_tac generate_inst_plan_bound >> first_x_assum drule >> simp[] >> decide_tac
QED

Triviality generate_block_plan_bound:
  generate_block_plan liveness dfg cfg fn bb ps = SOME (ops,post) ==>
  post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops
Proof
  simp[generate_block_plan_def] >> rpt (pairarg_tac >> gvs[]) >>
  every_case_tac >> gvs[] >> strip_tac >> gvs[] >>
  imp_res_tac prepare_params_plan_bound >> imp_res_tac clean_stack_plan_bound >>
  imp_res_tac generate_block_insts_plan_bound >> decide_tac
QED

Triviality fn_plan_aux_spill_bound:
  (!liveness dfg cfg fn worklist visited ps ops seen post.
    generate_fn_plan_aux liveness dfg cfg fn worklist visited ps = SOME (ops,seen,post) ==>
    post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops) /\
  (!liveness dfg cfg fn ss sp succs visited ps ops seen post.
    generate_succs_plan liveness dfg cfg fn ss sp succs visited ps = SOME (ops,seen,post) ==>
    post.ps_alloc.sa_next_offset <= ps.ps_alloc.sa_next_offset + 32 * spill_count ops)
Proof
  ho_match_mp_tac generate_fn_plan_aux_ind >> rpt conj_tac
  >- simp[Once generate_fn_plan_aux_def]
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `generate_fn_plan_aux _ _ _ _ (_::_) _ _ = _` mp_tac >>
      simp[Once generate_fn_plan_aux_def] >> every_case_tac >> gvs[] >>
      strip_tac >> gvs[] >> res_tac >> imp_res_tac generate_block_plan_bound >> decide_tac)
  >- simp[Once generate_fn_plan_aux_def] >>
  rpt gen_tac >> strip_tac >> simp[Once generate_fn_plan_aux_def] >>
  every_case_tac >> gvs[] >> strip_tac >> gvs[] >>
  res_tac >> gvs[MAX_LE] >> decide_tac
QED

Triviality generate_fn_plan_with_cleanup_bound:
  generate_fn_plan_with_cleanup ch growth fn spill_base labels = SOME (ops,post) ==>
  post.ps_alloc.sa_next_offset <= spill_base + 32 * spill_count ops
Proof
  simp[generate_fn_plan_with_cleanup_def, generate_fn_plan_with_cleanup_analyzed_def] >>
  every_case_tac >> gvs[] >> strip_tac >> gvs[] >>
  imp_res_tac (cj 1 fn_plan_aux_spill_bound) >>
  gvs[init_cleanup_plan_state_def, init_plan_state_def, init_spill_alloc_def]
QED

Triviality generate_context_regions_peak_bound:
  !fns acc next gen limit.
    (!fn base labels ops post. gen fn base labels = SOME (ops,post) ==>
      post.ps_alloc.sa_next_offset <= base + 32 * spill_count ops) /\
    MAX acc.cpa_peak_spill_end acc.cpa_next_spill_base <=
      limit + 32 * spill_count (FLAT (MAP (\r. r.sr_plan) acc.cpa_regions)) /\
    generate_context_regions gen fns acc = SOME next ==>
    next.cpa_peak_spill_end <=
      limit + 32 * spill_count (FLAT (MAP (\r. r.sr_plan) next.cpa_regions))
Proof
  Induct >> simp[generate_context_regions_def, MAX_LE] >>
  rpt gen_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  first_x_assum irule >> goal_assum (drule_at Any) >>
  simp[SNOC_APPEND, MAP_APPEND, FLAT_APPEND, MAX_LE] >>
  res_tac >> every_case_tac >> gvs[MAX_LE] >> decide_tac
QED

Theorem generate_context_plan_spill_bound:
  generate_context_plan ctx = SOME cplan /\
  max_live_eom ctx = SOME max_eom ==>
  cplan.cp_initial_fmp <= max_eom + 32 *
    LENGTH (FILTER (\op. case op of SOSpill _ => T | _ => F)
                   (context_plan_ops cplan))
Proof
  simp[generate_context_plan_def, generate_context_plan_with_def, AllCaseEqs()] >>
  strip_tac >> gvs[finish_context_plan_def, context_plan_ops_def, revert_postamble_def] >>
  irule generate_context_regions_peak_bound >> goal_assum (drule_at Any) >>
  simp[] >> rpt strip_tac >> drule generate_fn_plan_with_cleanup_bound >> simp[]
QED
