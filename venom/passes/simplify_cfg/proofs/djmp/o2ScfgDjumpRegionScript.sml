Theory o2ScfgDjumpRegion
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessSteps o2ScfgDjumpStickyAssert
  simplifyCfgDefs simplifyCfgStruct simplifyCfgDataflow simplifyCfgBypassDataflow
  simplifyCfgLabelProps venomInst venomWf cfgTransform o2UnitShapeDefs
  list relation pred_set

Triviality rtc_expand_edges:
  (!u v. edge u v ==> R u v \/ ?m. R u m /\ R m v) /\
  RTC edge x y ==> RTC R x y
Proof
  strip_tac >>
  `!u v. RTC edge u v ==> RTC R u v` by
    (ho_match_mp_tac RTC_INDUCT_RIGHT1 >> metis_tac[RTC_REFL, RTC_RULES_RIGHT1]) >>
  metis_tac[]
QED

Triviality scfg_merge_edge_paths:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) ==>
  !x y. fn_succ g x y ==>
    x <> b.bb_label /\ (fn_succ f x y \/
    x = a.bb_label /\ fn_succ f x b.bb_label /\ fn_succ f b.bb_label y)
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function g` by metis_tac[chain_merge_wf] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  rpt strip_tac >>
  `x <> b.bb_label` by
    (fs[fn_succ_def] >>
     `MEM x (fn_labels g)` by
       (drule lookup_block_member_label >> simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     gvs[chain_merge_fn_labels, MEM_FILTER]) >>
  `fn_succ f a.bb_label b.bb_label` by fs[fn_succ_def, can_merge_blocks_def] >>
  `(if x = a.bb_label then fn_cfg_edge f b.bb_label y else fn_cfg_edge f x y)` by
    (qpat_x_assum `g = _` SUBST_ALL_TAC >>
     metis_tac[chain_merge_edge, fn_cfg_edge_iff_fn_succ]) >>
  Cases_on `x = a.bb_label` >> fs[fn_cfg_edge_iff_fn_succ] >>
  metis_tac[fn_cfg_edge_iff_fn_succ]
QED

Triviality scfg_bypass_edge_paths:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  !x y. fn_succ g x y ==>
    fn_succ f x y \/
    x = a.bb_label /\ fn_succ f x b.bb_label /\ fn_succ f b.bb_label y
Proof
  strip_tac >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  rpt strip_tac >>
  `fn_cfg_edge g x y` by metis_tac[fn_cfg_edge_iff_fn_succ] >>
  drule_all do_merge_jump_edge_input >> strip_tac >>
  `fn_cfg_edge f a.bb_label b.bb_label` by
    (simp[fn_cfg_edge_def] >> qexists `a` >>
     fs[can_bypass_jump_def] >> metis_tac[lookup_block_member_label]) >>
  metis_tac[fn_cfg_edge_iff_fn_succ]
QED

Theorem scfg_merge_region_separation:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) ==>
  !x. RTC (fn_succ g) t x ==>
    ~reach_avoiding g (IMAGE (\p. if p = b.bb_label then a.bb_label else p) P) e x
Proof
  strip_tac >>
  `!u v. fn_succ g u v ==> u <> b.bb_label /\
    (fn_succ f u v \/ u = a.bb_label /\ fn_succ f u b.bb_label /\ fn_succ f b.bb_label v)` by
    (rpt strip_tac >> drule_all scfg_merge_edge_paths >> metis_tac[]) >>
  `!u v. RTC (fn_succ g) u v ==> RTC (fn_succ f) u v` by
    (rpt strip_tac >> irule rtc_expand_edges >> goal_assum (drule_at Any) >> metis_tac[]) >>
  gen_tac >> disch_tac >> CCONTR_TAC >> fs[] >>
  `RTC (\u v. fn_succ g u v /\
     u NOTIN IMAGE (\p. if p = b.bb_label then a.bb_label else p) P) e x` by
    metis_tac[reach_avoiding_def] >>
  `RTC (\u v. fn_succ f u v /\ u NOTIN P) e x` suffices_by
    metis_tac[reach_avoiding_def] >>
  irule rtc_expand_edges >> goal_assum (drule_at Any) >>
  simp[IN_IMAGE] >> rpt strip_tac >>
  `u <> b.bb_label /\
    (fn_succ f u v \/ u = a.bb_label /\ fn_succ f u b.bb_label /\ fn_succ f b.bb_label v)` by
    metis_tac[] >>
  `u NOTIN P` by metis_tac[] >>
  Cases_on `fn_succ f u v` >> simp[] >>
  qexists `b.bb_label` >> simp[] >> metis_tac[]
QED

Theorem scfg_bypass_region_transport:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ bb_succs b = [target] /\
  b.bb_label NOTIN P /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) ==>
  !x. RTC (fn_succ g) (if t = b.bb_label then target else t) x ==>
    ~reach_avoiding g P (if e = b.bb_label then target else e) x
Proof
  strip_tac >>
  `fn_succ f b.bb_label target` by simp[fn_succ_def] >>
  `!u v. fn_succ g u v ==>
    fn_succ f u v \/ u = a.bb_label /\ fn_succ f u b.bb_label /\ fn_succ f b.bb_label v` by
    (rpt strip_tac >> drule_all scfg_bypass_edge_paths >> simp[]) >>
  `!u v. RTC (fn_succ g) u v ==> RTC (fn_succ f) u v` by
    (rpt strip_tac >> irule rtc_expand_edges >> goal_assum (drule_at Any) >> metis_tac[]) >>
  `!u v. reach_avoiding g P u v ==> reach_avoiding f P u v` by
    (simp[reach_avoiding_def] >> rpt strip_tac >> irule rtc_expand_edges >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `RTC (fn_succ f) t x` by
    (Cases_on `t = b.bb_label` >> fs[] >> metis_tac[RTC_SINGLE, RTC_RTC]) >>
  `reach_avoiding f P (if e = b.bb_label then target else e) x` by metis_tac[] >>
  `reach_avoiding f P e x` by
    (Cases_on `e = b.bb_label`
     >- (qpat_x_assum `e = _` SUBST_ALL_TAC >>
         qpat_x_assum `reach_avoiding f P (if _ then _ else _) x` mp_tac >>
         PURE_REWRITE_TAC[reach_avoiding_def, REFL_CLAUSE, COND_CLAUSES] >>
         strip_tac >> irule (cj 2 RTC_RULES) >> qexists `target` >> simp[])
     >- metis_tac[]) >>
  metis_tac[]
QED

Theorem scfg_bypass_region_separation:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ bb_succs b = [target] /\
  (!p. p IN P ==> djmp_sticky local f P p) /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) ==>
  !x. RTC (fn_succ g) (if t = b.bb_label then target else t) x ==>
    ~reach_avoiding g P (if e = b.bb_label then target else e) x
Proof
  strip_tac >>
  `b.bb_label NOTIN P` by
    (CCONTR_TAC >> fs[] >> irule sticky_not_one_instruction_successor >>
     metis_tac[lookup_block_member_label]) >>
  mp_tac scfg_bypass_region_transport >> asm_rewrite_tac[]
QED
