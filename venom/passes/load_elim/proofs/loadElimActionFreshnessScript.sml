Theory loadElimActionFreshness
Ancestors
  loadElimDefs loadElimOriginHelpers cfgTransform irSupply venomInst list rich_list pred_set

Definition le_new_vars_def:
  le_new_vars su fn =
    set (fn_ir_vars (FST (load_elim_function_supplied su fn))) DIFF set (fn_ir_vars fn)
End

Triviality le_operand_vars_flat:
  !ops. operand_vars ops = FLAT (MAP (\op. case op of Var v => [v] | _ => []) ops)
Proof
  Induct >> simp[operand_vars_def] >> Cases_on `h` >>
  simp[operand_vars_def, operand_var_def]
QED

Theorem le_fn_ir_vars_eq:
  fn_ir_vars fn = cfgTransform$fn_all_vars fn
Proof
  simp[fn_ir_vars_def, cfgTransformTheory.fn_all_vars_def] >>
  AP_TERM_TAC >> simp[MAP_EQ_f, block_ir_vars_def] >> rpt strip_tac >>
  AP_TERM_TAC >> simp[MAP_EQ_f, inst_ir_vars_def, inst_uses_def, le_operand_vars_flat]
QED

Triviality le_fresh_phi_var_used_vars:
  fresh_phi_var su = (name,su') ==>
  ~MEM name su.irs_used_vars /\ su'.irs_used_vars = name :: su.irs_used_vars
Proof
  Cases_on `seek_fresh_name "" su.irs_used_vars su.irs_next_var
                          (LENGTH su.irs_used_vars)` >>
  simp[fresh_phi_var_def] >> strip_tac >> gvs[] >>
  drule seek_fresh_name_interface >> simp[]
QED

Theorem le_compute_phi_action_used_vars:
  compute_phi_action su m cfg result key lbl inst = SOME (pa,su') ==>
  ~MEM pa.pa_phi_out su.irs_used_vars /\
  su'.irs_used_vars = pa.pa_phi_out :: su.irs_used_vars
Proof
  Cases_on `fresh_phi_var su` >>
  simp[compute_phi_action_def] >> strip_tac >> gvs[] >>
  drule le_fresh_phi_var_used_vars >> simp[]
QED

Triviality le_fold_preserves:
  !P advance. (!a x. P a ==> P (advance a x)) ==>
  !xs a. P a ==> P (FOLDL advance a xs)
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp[]
QED

Triviality le_visit_freshness:
  !actions s dfg insts item.
    ALL_DISTINCT (MAP (\pa. pa.pa_phi_out) actions) /\
    s.irs_used_vars = MAP (\pa. pa.pa_phi_out) actions ++ used /\
    DISJOINT (set (MAP (\pa. pa.pa_phi_out) actions)) (set used) ==>
    ALL_DISTINCT (MAP (\pa. pa.pa_phi_out)
      (FST (load_elim_visit_inst ctx cfg result m lbl (actions,s,dfg,insts) item))) /\
    (FST (SND (load_elim_visit_inst ctx cfg result m lbl (actions,s,dfg,insts) item))).irs_used_vars =
      MAP (\pa. pa.pa_phi_out)
        (FST (load_elim_visit_inst ctx cfg result m lbl (actions,s,dfg,insts) item)) ++ used /\
    DISJOINT (set (MAP (\pa. pa.pa_phi_out)
      (FST (load_elim_visit_inst ctx cfg result m lbl (actions,s,dfg,insts) item)))) (set used)
Proof
  rpt gen_tac >> PairCases_on `item` >> strip_tac >>
  simp[load_elim_visit_inst_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
  gvs[AllCaseEqs()] >>
  drule le_compute_phi_action_used_vars >> simp[] >> metis_tac[]
QED

Theorem le_collected_action_freshness:
  collect_phi_actions su m ctx cfg result original fn = (actions,su',blocks) ==>
  ALL_DISTINCT (MAP (\pa. pa.pa_phi_out) actions) /\
  su'.irs_used_vars = MAP (\pa. pa.pa_phi_out) actions ++ su.irs_used_vars /\
  DISJOINT (set (MAP (\pa. pa.pa_phi_out) actions)) (set su.irs_used_vars)
Proof
  simp[collect_phi_actions_def, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance ([],su,_,_) _` >>
  qabbrev_tac `fresh = \(acts:phi_action list,s:ir_supply).
    ALL_DISTINCT (MAP (\pa. pa.pa_phi_out) acts) /\
    s.irs_used_vars = MAP (\pa. pa.pa_phi_out) acts ++ su.irs_used_vars /\
    DISJOINT (set (MAP (\pa. pa.pa_phi_out) acts)) (set su.irs_used_vars)` >>
  `!a bb. fresh (FST a,FST (SND a)) ==>
            fresh (FST (advance a bb),FST (SND (advance a bb)))` by
    (rpt gen_tac >> PairCases_on `a` >>
     simp[Abbr `advance`, pairTheory.UNCURRY] >>
     strip_tac >>
     qmatch_goalsub_abbrev_tac `FOLDL visit initial items` >>
     `!a x. fresh (FST a,FST (SND a)) ==>
             fresh (FST (visit a x),FST (SND (visit a x)))` by
       (rpt gen_tac >> PairCases_on `a` >>
        simp[Abbr `visit`, Abbr `fresh`, pairTheory.UNCURRY] >>
        strip_tac >>
        irule le_visit_freshness >> simp[]) >>
     `fresh (FST (FOLDL visit initial items),FST (SND (FOLDL visit initial items)))` by
       (mp_tac (Q.ISPECL [`\a:phi_action list # ir_supply # dfg_analysis # instruction list.
                 (fresh:(phi_action list # ir_supply) -> bool) (FST a,FST (SND a))`, `visit:(phi_action list # ir_supply # dfg_analysis # instruction list) ->
                   num # instruction -> (phi_action list # ir_supply # dfg_analysis # instruction list)`]
                 le_fold_preserves) >>
        simp[] >> disch_then (qspecl_then [`items`, `initial`] mp_tac) >>
        fs[Abbr `initial`, Abbr `fresh`, pairTheory.UNCURRY]) >>
     PairCases_on `FOLDL visit initial items` >>
     fs[Abbr `fresh`, pairTheory.UNCURRY]) >>
  `fresh (FST (FOLDL advance ([],su,ctx.lctx_dfg,[]) fn.fn_blocks),
          FST (SND (FOLDL advance ([],su,ctx.lctx_dfg,[]) fn.fn_blocks)))` by
    (mp_tac (Q.ISPECL [`\a:phi_action list # ir_supply # dfg_analysis # basic_block list.
              (fresh:(phi_action list # ir_supply) -> bool) (FST a,FST (SND a))`, `advance:(phi_action list # ir_supply # dfg_analysis # basic_block list) ->
                  basic_block -> (phi_action list # ir_supply # dfg_analysis # basic_block list)`]
               le_fold_preserves) >>
     simp[] >> disch_then (qspecl_then [`fn.fn_blocks`, `([],su,ctx.lctx_dfg,[])`] mp_tac) >>
     simp[Abbr `fresh`, pairTheory.UNCURRY]) >>
  qabbrev_tac `final = FOLDL advance ([],su,ctx.lctx_dfg,[]) fn.fn_blocks` >>
  PairCases_on `final` >>
  gvs[Abbr `fresh`, pairTheory.UNCURRY] >> strip_tac >> gvs[]
QED

Theorem le_collected_action_source_disjoint:
  set (fn_all_vars fn) SUBSET set su.irs_used_vars /\
  MEM pa (FST (collect_phi_actions su m ctx cfg result original fn)) ==>
  ~MEM pa.pa_phi_out (fn_all_vars fn)
Proof
  qabbrev_tac `final = collect_phi_actions su m ctx cfg result original fn` >>
  PairCases_on `final` >> fs[markerTheory.Abbrev_def] >>
  simp[] >> strip_tac >> qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_collected_action_freshness o SYM) >>
  fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem le_collected_action_outputs_distinct:
  ALL_DISTINCT (MAP (\pa. pa.pa_phi_out)
    (FST (collect_phi_actions su m ctx cfg result original fn)))
Proof
  qabbrev_tac `final = collect_phi_actions su m ctx cfg result original fn` >>
  PairCases_on `final` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_collected_action_freshness o SYM) >> simp[]
QED

Theorem le_optional_mapi_output_sublist:
  !xs f. (!i x. f i x = [] \/ MAP out (f i x) = [g x]) ==>
  sublist (MAP out (FLAT (MAPi f xs))) (MAP g xs)
Proof
  Induct >- simp[sublist_def] >> rpt gen_tac >> strip_tac >>
  `sublist (MAP out (FLAT (MAPi (f o SUC) xs))) (MAP g xs)` by
    (first_x_assum irule >> gvs[combinTheory.o_DEF]) >>
  qpat_x_assum `!f'. (!i x. _) ==> _` kall_tac >>
  qpat_x_assum `!i x. _` (qspecl_then [`0`, `h`] strip_assume_tac) >>
  fs[indexedListsTheory.MAPi_def, combinTheory.o_DEF] >>
  metis_tac[sublist_cons, sublist_cons_include]
QED

Theorem le_optional_blocks_output_sublist:
  !bs. (!b i x. f b i x = [] \/ MAP out (f b i x) = [g x]) ==>
  sublist (MAP out (FLAT (MAP (\b. FLAT (MAPi (f b) (insts b))) bs)))
          (FLAT (MAP (\b. MAP g (insts b)) bs))
Proof
  Induct >- simp[sublist_def] >> rpt gen_tac >> strip_tac >>
  pure_rewrite_tac[MAP, FLAT, MAP_APPEND] >> BETA_TAC >>
  irule sublist_append_pair >> conj_tac
  >- (irule le_optional_mapi_output_sublist >> metis_tac[]) >>
  first_x_assum irule >> metis_tac[]
QED
