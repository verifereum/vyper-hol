Theory o2WalkLoadElimSupply
Ancestors
  loadElimDefs loadElimOriginHelpers loadElimRoundStructure loadElimRoundUniqueness
  irSupply venomWf venomInst unitLabelMapIdentity rtaSupplyProofs list arithmetic pair

Overload le_inst_supply_order[local] =
  ``\s t. s.irs_next_inst <= t.irs_next_inst /\
    (ir_supply_inst_ok s ==> ir_supply_inst_ok t)``

Theorem le_inst_supply_order_fold[local]:
  !supply advance. (!a x. le_inst_supply_order (supply a) (supply (advance a x))) ==>
  !xs a. le_inst_supply_order (supply a) (supply (FOLDL advance a xs))
Proof
  rpt gen_tac >> strip_tac >> Induct >- simp[] >>
  gen_tac >> pure_rewrite_tac [FOLDL] >>
  qpat_assum `!a x. _` (qspecl_then [`a`,`h`] strip_assume_tac) >>
  qpat_assum `!a. le_inst_supply_order _ (supply (FOLDL _ _ _))`
    (qspec_then `advance a h` strip_assume_tac) >>
  metis_tac[LESS_EQ_TRANS]
QED

Theorem le_compute_phi_inst_supply[local]:
  compute_phi_action s m cfg result k lbl i = SOME (pa,t) ==>
  le_inst_supply_order s t
Proof
  Cases_on `fresh_phi_var s` >>
  simp[compute_phi_action_def] >>
  strip_tac >> gvs[fresh_phi_var_def, AllCaseEqs(), ir_supply_inst_ok_def,
                  EVERY_MEM, MAX_DEF] >> rpt strip_tac >> res_tac >> decide_tac
QED

Theorem le_visit_inst_supply[local]:
  le_inst_supply_order (FST (SND a))
    (FST (SND (load_elim_visit_inst ctx cfg result m lbl a item)))
Proof
  PairCases_on `a` >> PairCases_on `item` >>
  simp_tac bool_ss [load_elim_visit_inst_def, UNCURRY, LET_THM, FST, SND] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
  gvs[AllCaseEqs()] >> metis_tac[le_compute_phi_inst_supply]
QED

Theorem le_collect_phi_action_inst_supply[local]:
  collect_phi_actions s m ctx cfg result original fn = (actions,t,bbs) ==>
  le_inst_supply_order s t
Proof
  simp[collect_phi_actions_def, UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance ([],s,_,_) _` >>
  `!a bb. le_inst_supply_order (FST (SND a)) (FST (SND (advance a bb)))` by
    (rpt gen_tac >> PairCases_on `a` >>
     simp[Abbr `advance`, UNCURRY] >>
     qmatch_goalsub_abbrev_tac `FOLDL visit initial items` >>
     mp_tac (Q.ISPECL [`(FST o SND) : phi_action list # ir_supply # dfg_analysis # instruction list -> ir_supply`,
                      `visit : phi_action list # ir_supply # dfg_analysis # instruction list ->
                                num # instruction -> phi_action list # ir_supply # dfg_analysis # instruction list`]
       le_inst_supply_order_fold) >>
     impl_tac >- simp[Abbr `visit`, le_visit_inst_supply, combinTheory.o_DEF] >>
     disch_then (qspecl_then [`items`,`initial`] mp_tac) >>
     Cases_on `FOLDL visit initial items` >> PairCases_on `r` >>
     simp[Abbr `initial`, combinTheory.o_DEF]) >>
  mp_tac (Q.ISPECL [`(FST o SND) : phi_action list # ir_supply # dfg_analysis # basic_block list -> ir_supply`,
                   `advance : phi_action list # ir_supply # dfg_analysis # basic_block list ->
                               basic_block -> phi_action list # ir_supply # dfg_analysis # basic_block list`]
    le_inst_supply_order_fold) >>
  impl_tac >- simp[combinTheory.o_DEF] >>
  disch_then (qspecl_then [`fn.fn_blocks`, `([],s,ctx.lctx_dfg,[])`] mp_tac) >>
  Cases_on `FOLDL advance ([],s,ctx.lctx_dfg,[]) fn.fn_blocks` >>
  PairCases_on `r` >> gvs[combinTheory.o_DEF] >> rpt strip_tac >> gvs[]
QED

Theorem le_round_inst_supply[local]:
  le_inst_supply_order s (SND (load_elim_one s ctx cfg result original fn))
Proof
  simp[load_elim_one_def, UNCURRY, pair_case_eq] >>
  Cases_on `collect_phi_actions s (MAX (fn_max_inst_id fn) (PRE s.irs_next_inst))
             ctx cfg result original fn` >>
  PairCases_on `r` >> simp[] >>
  metis_tac[le_collect_phi_action_inst_supply]
QED

Theorem le_round_inst_id_origin[local]:
  MEM id (fn_ir_inst_ids (FST (load_elim_one s ctx cfg result original fn))) ==>
  MEM id (fn_ir_inst_ids fn) \/ s.irs_next_inst <= id
Proof
  Cases_on `collect_phi_actions s (MAX (fn_max_inst_id fn) (PRE s.irs_next_inst))
             ctx cfg result original fn` >>
  PairCases_on `r` >> rename1 `_ = (acts,t,blocks)` >>
  qpat_assum `collect_phi_actions _ _ _ _ _ _ _ = _`
    (assume_tac o MATCH_MP le_round_blocks) >>
  simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >>
  rpt strip_tac >> gvs[] >> fs[fn_insts_MEM] >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[MEM_APPEND]
  >- (drule phis_for_block_member >> strip_tac >> gvs[] >>
      `MEM pa (FST (collect_phi_actions s (MAX (fn_max_inst_id fn) (PRE s.irs_next_inst))
             ctx cfg result original fn))` by simp[] >>
      drule collect_phi_actions_member >> strip_tac >>
      drule compute_phi_action_origin >> strip_tac >> gvs[fresh_phi_id_def, MAX_DEF] >>
      decide_tac) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[le_inst_id_preserved] >>
  metis_tac[]
QED

Theorem le_round_inst_supply_from[local]:
  (le_inst_supply_order s mid /\
   (!id. MEM id (fn_ir_inst_ids fn) ==> MEM id (fn_ir_inst_ids original) \/ s.irs_next_inst <= id)) ==>
  le_inst_supply_order s (SND (load_elim_one mid ctx cfg result original fn)) /\
  (!id. MEM id (fn_ir_inst_ids (FST (load_elim_one mid ctx cfg result original fn))) ==>
        MEM id (fn_ir_inst_ids original) \/ s.irs_next_inst <= id)
Proof
  strip_tac >>
  assume_tac (Q.INST [`s` |-> `mid`] le_round_inst_supply) >>
  metis_tac[le_round_inst_id_origin, LESS_EQ_TRANS]
QED

Theorem walk_load_elim_supply:
  ir_supply_inst_ok s ==>
  ir_supply_inst_ok (SND (load_elim_function_supplied s fn)) /\
  (!id. MEM id (fn_ir_inst_ids (FST (load_elim_function_supplied s fn))) ==>
        MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids)
Proof
  strip_tac >>
  `le_inst_supply_order s (SND (load_elim_function_supplied s fn)) /\
   (!id. MEM id (fn_ir_inst_ids (FST (load_elim_function_supplied s fn))) ==>
         MEM id (fn_ir_inst_ids fn) \/ s.irs_next_inst <= id)` by
    (PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, UNCURRY] >>
     BETA_TAC >> ntac 5 (match_mp_tac le_round_inst_supply_from) >> simp[]) >>
  fs[ir_supply_inst_ok_def, EVERY_MEM] >> metis_tac[NOT_LESS_EQUAL]
QED
