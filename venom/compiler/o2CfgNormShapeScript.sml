Theory o2CfgNormShape
Ancestors
  o2DataLayout o2DataLayoutProofs o1ContractCfgNorm cfgNormSupplySim cfgNormDefs
  cfgNormSupplyProofs cfgNormSupplyScan cfgNormDjump cfgTransform irSupply
  venomCompilerTypes venomCompilerWf venomInst venomWf venomExecProofs
  unitShapeDefs o1PartialSchedule venomFnInstsProofs venomState list rich_list string pred_set
  venomFnScheduleRunnerProps sorting finite_map
Libs
  BasicProvers

Overload djmp_preds[local] = ``\fn l.
  set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l)))``

Overload djmp_block[local] = ``\fn l.
  ?bb. lookup_block l fn.fn_blocks = SOME bb /\ bb_ends_in_djmp bb``

Overload djmp_targets_from[local] = ``\fn a. {l | a IN djmp_preds fn l}``

Theorem insert_split_supply_label_delta[local]:
  insert_split_supply s fn pred target = (fn',s') ==>
  ?l suffix. fn_labels fn' = fn_labels fn ++ [l] /\
    (LAST fn'.fn_blocks).bb_label = l /\
    l = STRCAT "formal_label_" suffix /\ ~MEM l s.irs_used_labels
Proof
  strip_tac >>
  drule insert_split_supply_labels >> strip_tac >>
  qexists_tac `split_bb.bb_label` >> simp[] >>
  `(LAST fn'.fn_blocks).bb_label = split_bb.bb_label` by
    gvs[insert_split_supply_def] >>
  Cases_on `fresh_ir_label s` >>
  rename1 `fresh_ir_label s = (label,s1)` >>
  drule fresh_ir_label_contract >> strip_tac >>
  qpat_x_assum `build_split_block_supply s fn1 fn2 = _` mp_tac >>
  simp[build_split_block_supply_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[]
QED

Theorem find_and_split_supply_label_bounds[local]:
  !bbs snapshot fn s out changed rels t.
    find_and_split_supply snapshot fn s bbs = SOME (out,changed,rels,t) /\
    ir_supply_inst_ok s ==>
    cfg_supply_extends s t /\
    (!l. MEM l (fn_labels fn) ==> MEM l (fn_labels out)) /\
    (!l. MEM l (fn_labels out) /\ ~MEM l (fn_labels fn) ==>
         ~MEM l s.irs_used_labels /\ ?suffix. l = STRCAT "formal_label_" suffix) /\
    EVERY (\p. MEM (FST p) (fn_labels out) /\ MEM (SND p) (fn_labels out)) rels
Proof
  mp_tac (Q.INST [`P` |-> `\s f t g _ rels. ir_supply_inst_ok s ==>
    cfg_supply_extends s t /\
    (!l. MEM l (fn_labels f) ==> MEM l (fn_labels g)) /\
    (!l. MEM l (fn_labels g) /\ ~MEM l (fn_labels f) ==>
         ~MEM l s.irs_used_labels /\ ?suffix. l = STRCAT "formal_label_" suffix) /\
    EVERY (\p. MEM (FST p) (fn_labels g) /\ MEM (SND p) (fn_labels g)) rels`]
    find_and_split_supply_induct) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >- simp[cfg_supply_extends_refl] >>
      rpt gen_tac >> strip_tac >>
      `ir_supply_inst_ok s ==>
        cfg_supply_extends s u /\
        (!l. MEM l (fn_labels fn) ==> MEM l (fn_labels out)) /\
        (!l. MEM l (fn_labels out) /\ ~MEM l (fn_labels fn) ==>
          ~MEM l s.irs_used_labels /\ ?suffix. l = STRCAT "formal_label_" suffix) /\
        EVERY (\p. MEM (FST p) (fn_labels out) /\ MEM (SND p) (fn_labels out)) rels /\
        MEM target.bb_label (fn_labels out) /\
        MEM (LAST mid.fn_blocks).bb_label (fn_labels out)` suffices_by simp[] >>
      strip_tac >>
      drule_all insert_split_supply_contract >> simp[cfg_fn_supply_contract_def] >>
      strip_tac >> `ir_supply_inst_ok t` by fs[cfg_supply_extends_def] >>
      drule insert_split_supply_label_delta >> strip_tac >>
      fs[fn_labels_def, MEM_MAP] >>
      gvs[GSYM fn_labels_def, cfg_supply_extends_members] >>
      metis_tac[cfg_supply_extends_trans, cfg_supply_extends_members]) >>
  metis_tac[]
QED

Theorem cfg_norm_iter_supply_label_bounds[local]:
  !n s fn out rels t.
    cfg_norm_iter_supply n s fn = SOME (out,rels,t) /\ ir_supply_inst_ok s ==>
    cfg_supply_extends s t /\
    (!l. MEM l (fn_labels fn) ==> MEM l (fn_labels out)) /\
    (!l. MEM l (fn_labels out) /\ ~MEM l (fn_labels fn) ==>
         ~MEM l s.irs_used_labels /\ ?suffix. l = STRCAT "formal_label_" suffix) /\
    EVERY (\p. MEM (FST p) (fn_labels out) /\ MEM (SND p) (fn_labels out)) rels
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn` >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,rs,s1)` >>
  `find_and_split_supply fn fn s fn.fn_blocks = SOME (mid,changed,rs,s1)` by
    simp[GSYM cfg_norm_round_supply_def] >>
  drule_all find_and_split_supply_label_bounds >>
  strip_tac >>
  reverse (Cases_on `changed`) >- gvs[cfg_norm_iter_supply_def] >>
  gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
  `ir_supply_inst_ok s1` by fs[cfg_supply_extends_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[EVERY_MEM] >> metis_tac[cfg_supply_extends_trans, cfg_supply_extends_members]
QED

Theorem cfg_norm_function_supply_label_bounds:
  cfg_norm_function_supply s fn = SOME (out,rels,t) /\ ir_supply_inst_ok s ==>
  (!l. MEM l (fn_labels fn) ==> MEM l (fn_labels out)) /\
  (!l. MEM l (fn_labels out) /\ ~MEM l (fn_labels fn) ==>
       ~MEM l s.irs_used_labels /\ ?suffix. l = STRCAT "formal_label_" suffix) /\
  EVERY (\p. MEM (FST p) (fn_labels out) /\ MEM (SND p) (fn_labels out)) rels
Proof
  rw[cfg_norm_function_supply_def] >>
  drule_all cfg_norm_iter_supply_label_bounds >> simp[]
QED

Theorem djmp_pred_snapshot_choice[local]:
  wf_function snapshot /\ FIND (\p. num_succs p > 1) (block_preds snapshot l) = SOME p /\
  bb_ends_in_djmp p /\ ~(1 < LENGTH (FILTER bb_ends_in_djmp (block_preds snapshot l))) ==>
  djmp_preds snapshot l = {p.bb_label}
Proof
  strip_tac >> imp_res_tac venomExecPropsTheory.FIND_MEM >>
  `p.bb_label IN djmp_preds snapshot l` by
    (simp[MEM_FILTER, MEM_MAP] >> qexists_tac `p` >> simp[]) >>
  `CARD (djmp_preds snapshot l) <= 1` by simp[djmp_pred_labels_card] >>
  `CARD (djmp_preds snapshot l) <> 0` by
    metis_tac[CARD_EQ_0, FINITE_LIST_TO_SET, NOT_IN_EMPTY] >>
  `CARD (djmp_preds snapshot l) = 1` by decide_tac >>
  `SING (djmp_preds snapshot l)` by simp[SING_IFF_CARD1] >>
  fs[SING_DEF] >> metis_tac[IN_SING]
QED

Theorem cfg_norm_djmp_scan_choice[local]:
  wf_function snapshot /\ FIND (\p. num_succs p > 1) (block_preds snapshot l) = SOME p /\
  ~(bb_ends_in_djmp p /\ 1 < LENGTH (FILTER bb_ends_in_djmp (block_preds snapshot l))) /\
  lookup_block p.bb_label fn.fn_blocks = SOME pred /\
  (djmp_block fn p.bb_label <=> djmp_block snapshot p.bb_label) /\
  djmp_preds fn l = djmp_preds snapshot l ==>
  (bb_ends_in_djmp pred <=> bb_ends_in_djmp p) /\
  (bb_ends_in_djmp pred ==> djmp_preds fn l = {pred.bb_label})
Proof
  strip_tac >>
  `MEM p snapshot.fn_blocks` by
    (imp_res_tac venomExecPropsTheory.FIND_MEM >> fs[block_preds_def, MEM_FILTER]) >>
  `lookup_block p.bb_label snapshot.fn_blocks = SOME p` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  imp_res_tac lookup_block_label >> gvs[] >>
  Cases_on `bb_ends_in_djmp p` >> gvs[] >>
  metis_tac[djmp_pred_snapshot_choice]
QED

Theorem cfg_norm_djmp_scan_step[local]:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  (bb_ends_in_djmp pred ==> djmp_preds fn target.bb_label = {pred.bb_label}) /\
  insert_split_supply s fn pred target = (mid,t) ==>
  wf_function mid /\ ir_supply_covers_fn t mid /\ ir_supply_inst_ok t /\
  (!l. djmp_block mid l <=> djmp_block fn l) /\
  (!l. MEM l (fn_labels fn) /\ l <> target.bb_label ==>
    MEM l (fn_labels mid) /\ djmp_preds mid l = djmp_preds fn l) /\
  INJ (relabel_label (if bb_ends_in_djmp pred
                      then [(target.bb_label,(LAST mid.fn_blocks).bb_label)] else []))
    (set (fn_labels fn)) (set (fn_labels mid)) /\
  !a. djmp_targets_from mid a =
      IMAGE (relabel_label (if bb_ends_in_djmp pred
                            then [(target.bb_label,(LAST mid.fn_blocks).bb_label)] else []))
        (djmp_targets_from fn a)
Proof
  strip_tac >>
  drule insert_split_supply_labels >> strip_tac >>
  `LAST mid.fn_blocks = split_bb` by gvs[insert_split_supply_def] >>
  `~MEM split_bb.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  drule_all insert_split_supply_wf_function >>
  drule_all insert_split_supply_ir_covered >> simp[] >> strip_tac >> strip_tac >>
  conj_tac >- metis_tac[insert_split_supply_djmp_lookup] >>
  conj_tac
  >- (rpt strip_tac >> drule_all insert_split_supply_djmp_pred_labels >>
      disch_then (qspec_then `l` mp_tac) >> Cases_on `l = split_bb.bb_label` >> gvs[]) >>
  conj_tac
  >- (Cases_on `bb_ends_in_djmp pred` >> simp[INJ_DEF, relabel_label_def] >> metis_tac[]) >>
  drule_all insert_split_supply_djmp_targets >>
  Cases_on `bb_ends_in_djmp pred` >> simp[relabel_label_def, EXTENSION, IN_IMAGE]
QED

Theorem find_and_split_supply_djmp_trace[local]:
  !bbs snapshot fn s out changed rels t.
    wf_function snapshot /\ wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\
    (!l. djmp_block fn l <=> djmp_block snapshot l) /\
    (!bb. MEM bb bbs ==> MEM bb.bb_label (fn_labels fn) /\
                        djmp_preds fn bb.bb_label = djmp_preds snapshot bb.bb_label) /\
    find_and_split_supply snapshot fn s bbs = SOME (out,changed,rels,t) ==>
    wf_function out /\ ir_supply_covers_fn t out /\ ir_supply_inst_ok t /\
    INJ (relabel_label rels) (set (fn_labels fn)) (set (fn_labels out)) /\
    !a. djmp_targets_from out a = IMAGE (relabel_label rels) (djmp_targets_from fn a)
Proof
  Induct >- simp[find_and_split_supply_def, INJ_DEF, EXTENSION, IN_IMAGE, relabel_label_def] >>
  rpt gen_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  qpat_x_assum `find_and_split_supply _ _ _ (_::_) = _` mp_tac >>
  simp[Once find_and_split_supply_def, AllCaseEqs()] >>
  strip_tac >> fs[]
  >- (first_x_assum irule >> simp[] >> qexistsl [`changed`,`s`,`snapshot`] >> simp[])
  >- (first_x_assum irule >> simp[] >> qexistsl [`changed`,`s`,`snapshot`] >> simp[]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `FIND _ (block_preds snapshot head.bb_label) = SOME p` >>
  rename1 `lookup_block p.bb_label fn.fn_blocks = SOME pred` >>
  rename1 `lookup_block head.bb_label fn.fn_blocks = SOME target` >>
  rename1 `insert_split_supply s fn pred target = (mid,u)` >>
  rename1 `find_and_split_supply snapshot mid u bbs = SOME (out,_,later,t)` >>
  `djmp_preds fn head.bb_label = djmp_preds snapshot head.bb_label` by simp[] >>
  `djmp_block fn p.bb_label <=> djmp_block snapshot p.bb_label` by metis_tac[] >>
  `~(bb_ends_in_djmp p /\ 1 < LENGTH (FILTER bb_ends_in_djmp (block_preds snapshot head.bb_label)))` by
    simp[] >>
  drule_all cfg_norm_djmp_scan_choice >> strip_tac >>
  imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
  `bb_ends_in_djmp pred ==> djmp_preds fn target.bb_label = {pred.bb_label}` by metis_tac[] >>
  drule_all cfg_norm_djmp_scan_step >> strip_tac >>
  `!bb. MEM bb bbs ==> MEM bb.bb_label (fn_labels mid) /\
      djmp_preds mid bb.bb_label = djmp_preds snapshot bb.bb_label` by
    (rpt strip_tac >>
     `bb.bb_label <> target.bb_label` by (fs[MEM_MAP] >> metis_tac[]) >>
     metis_tac[]) >>
  `!l. djmp_block mid l <=> djmp_block snapshot l` by metis_tac[] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `INJ (relabel_label later o relabel_label (if bb_ends_in_djmp pred
           then [(target.bb_label,(LAST mid.fn_blocks).bb_label)] else []))
       (set (fn_labels fn)) (set (fn_labels out))` by
    (irule INJ_COMPOSE >> qexists_tac `set (fn_labels mid)` >> simp[]) >>
  Cases_on `bb_ends_in_djmp pred` >>
  fs[combinTheory.I_o_ID, GSYM IMAGE_COMPOSE] >>
  qpat_x_assum `target.bb_label = head.bb_label` SUBST_ALL_TAC >>
  `relabel_label ((head.bb_label,(LAST mid.fn_blocks).bb_label)::later) =
   relabel_label later o relabel_label [(head.bb_label,(LAST mid.fn_blocks).bb_label)]` by
    irule relabel_label_cons >>
  simp[]
QED

Theorem cfg_norm_round_supply_djmp_trace[local]:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_round_supply s fn = SOME (out,changed,rels,t) ==>
  wf_function out /\ ir_supply_covers_fn t out /\ ir_supply_inst_ok t /\
  INJ (relabel_label rels) (set (fn_labels fn)) (set (fn_labels out)) /\
  !a. djmp_targets_from out a = IMAGE (relabel_label rels) (djmp_targets_from fn a)
Proof
  simp[cfg_norm_round_supply_def] >> strip_tac >>
  irule find_and_split_supply_djmp_trace >> simp[] >>
  qexistsl [`fn.fn_blocks`,`changed`,`s`,`fn`] >>
  simp[GSYM fn_labels_def] >>
  fs[wf_function_def, fn_labels_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> qexists_tac `bb` >> simp[]
QED

Theorem cfg_norm_iter_supply_djmp_trace[local]:
  !n s fn out rels t.
    wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    cfg_norm_iter_supply n s fn = SOME (out,rels,t) ==>
    wf_function out /\ ir_supply_covers_fn t out /\ ir_supply_inst_ok t /\
    INJ (relabel_label rels) (set (fn_labels fn)) (set (fn_labels out)) /\
    !a. djmp_targets_from out a = IMAGE (relabel_label rels) (djmp_targets_from fn a)
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn` >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,rs,s1)` >>
  drule_all cfg_norm_round_supply_djmp_trace >> strip_tac >>
  reverse (Cases_on `changed`) >- gvs[cfg_norm_iter_supply_def] >>
  gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[relabel_label_append, GSYM IMAGE_COMPOSE] >>
  irule INJ_COMPOSE >> qexists_tac `set (fn_labels mid)` >> simp[]
QED

Theorem cfg_norm_function_supply_djmp_trace:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (out,rels,t) ==>
  INJ (relabel_label rels) (set (fn_labels fn)) (set (fn_labels out)) /\
  !a. djmp_targets_from out a = IMAGE (relabel_label rels) (djmp_targets_from fn a)
Proof
  simp[cfg_norm_function_supply_def] >> strip_tac >>
  drule_all cfg_norm_iter_supply_djmp_trace >> simp[]
QED

Theorem cfg_norm_stage_step_fn_names:
  cfg_norm_stage_step unit relss ctx ==>
  ctx_fn_names ctx = ctx_fn_names unit.cu_context
Proof
  simp[cfg_norm_stage_step_def, ctx_fn_names_def, LIST_EQ_REWRITE, EL_MAP] >>
  rpt strip_tac >>
  first_x_assum (qspec_then `x` mp_tac) >> simp[] >>
  metis_tac[cfg_norm_function_supply_identity]
QED

Theorem cfg_norm_stage_step_labels:
  cfg_norm_stage_step unit relss ctx /\ i < LENGTH ctx.ctx_functions ==>
  (!l. MEM l (fn_labels (EL i unit.cu_context.ctx_functions)) ==>
       MEM l (fn_labels (EL i ctx.ctx_functions))) /\
  (!l. MEM l (fn_labels (EL i ctx.ctx_functions)) /\
       ~MEM l (fn_labels (EL i unit.cu_context.ctx_functions)) ==>
       (?suffix. l = STRCAT "formal_label_" suffix) /\
       !ds. MEM ds unit.cu_data_segment ==> l <> ds.ds_label) /\
  EVERY (\p. MEM (FST p) (fn_labels (EL i ctx.ctx_functions)) /\
             MEM (SND p) (fn_labels (EL i ctx.ctx_functions))) (EL i relss)
Proof
  simp[cfg_norm_stage_step_def] >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
  drule_all cfg_norm_function_supply_label_bounds >>
  simp[] >> metis_tac[]
QED

Theorem cfg_norm_stage_step_relabel_perm:
  cfg_norm_stage_step unit relss ctx /\ PERM relss ordered ==>
  apply_unit_data_relabels (FLAT relss) materialized =
  apply_unit_data_relabels (FLAT ordered) materialized
Proof
  strip_tac >> irule apply_unit_data_relabels_perm >> simp[] >>
  simp[MEM_EL] >> rpt strip_tac >>
  `LENGTH relss = LENGTH ctx.ctx_functions /\
   ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions))` by
    fs[cfg_norm_stage_step_def] >>
  rename1 `xs = EL i relss` >> rename1 `ys = EL j relss` >>
  `i <> j` by metis_tac[] >>
  `EVERY (\p. MEM (FST p) (fn_labels (EL i ctx.ctx_functions)) /\
              MEM (SND p) (fn_labels (EL i ctx.ctx_functions))) (EL i relss)` by
    metis_tac[cfg_norm_stage_step_labels] >>
  `EVERY (\p. MEM (FST p) (fn_labels (EL j ctx.ctx_functions)) /\
              MEM (SND p) (fn_labels (EL j ctx.ctx_functions))) (EL j relss)` by
    metis_tac[cfg_norm_stage_step_labels] >>
  drule ALL_DISTINCT_FLAT_EL_disjoint >>
  disch_then (qspecl_then [`i`,`j`] mp_tac) >>
  simp[EL_MAP, DISJOINT_DEF, EXTENSION, MEM_MAP, PULL_EXISTS] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem cfg_norm_stage_step_label_namespace:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit ==>
  (!l. MEM l (unit_label_namespace unit) ==>
       MEM l (unit_label_namespace (unit with cu_context := ctx))) /\
  ~MEM "code_end" (unit_label_namespace (unit with cu_context := ctx)) /\
  ~MEM "revert" (unit_label_namespace (unit with cu_context := ctx)) /\
  !ds. MEM ds unit.cu_data_segment ==>
       ~MEM ds.ds_label (unit_label_namespace (unit with cu_context := ctx))
Proof
  strip_tac >>
  `LENGTH ctx.ctx_functions = LENGTH unit.cu_context.ctx_functions` by
    fs[cfg_norm_stage_step_def] >>
  `!i. i < LENGTH ctx.ctx_functions ==>
     !l. MEM l (fn_labels (EL i unit.cu_context.ctx_functions)) ==>
         MEM l (fn_labels (EL i ctx.ctx_functions))` by
    (rpt gen_tac >> strip_tac >> drule_all cfg_norm_stage_step_labels >> simp[]) >>
  `!i l. i < LENGTH ctx.ctx_functions /\
         MEM l (fn_labels (EL i ctx.ctx_functions)) /\
         ~MEM l (unit_label_namespace unit) ==>
     l <> "code_end" /\ l <> "revert" /\
     !ds. MEM ds unit.cu_data_segment ==> l <> ds.ds_label` by
    (rpt gen_tac >> strip_tac >>
     `~MEM l (fn_labels (EL i unit.cu_context.ctx_functions))` by
       (fs[unit_label_namespace_def, MEM_FLAT, MEM_MAP, EXISTS_MEM] >> metis_tac[EL_MEM]) >>
     drule_all cfg_norm_stage_step_labels >> strip_tac >>
     qpat_x_assum `!l. MEM l _ /\ ~MEM l _ ==> _` (qspec_then `l` mp_tac) >>
     simp[] >> strip_tac >> gvs[]) >>
  fs[unit_data_refs_ok_def] >>
  simp[unit_label_namespace_def, MEM_FLAT, MEM_MAP, EXISTS_MEM] >>
  fs[unit_label_namespace_def, MEM_FLAT, MEM_MAP, EXISTS_MEM] >>
  metis_tac[MEM_EL, EL_MEM]
QED

Theorem cfg_norm_stage_step_preserves_function_wf:
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  cfg_norm_stage_step unit relss ctx ==>
  EVERY wf_ssa ctx.ctx_functions /\ EVERY fn_inst_wf ctx.ctx_functions /\
  EVERY wf_function ctx.ctx_functions /\ EVERY first_block_no_preds ctx.ctx_functions
Proof
  simp[cfg_norm_stage_step_def, EVERY_EL] >> strip_tac >>
  `!i. i < LENGTH ctx.ctx_functions ==> ?s. supply_norm_inv s (EL i ctx.ctx_functions)` by
    (rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >>
     simp[] >> strip_tac >>
     qexists_tac `s'` >> irule cfg_norm_function_supply_norm_inv >>
     qexistsl_tac [`EL i unit.cu_context.ctx_functions`, `EL i relss`, `s`] >>
     simp[supply_norm_inv_def]) >>
  metis_tac[supply_norm_inv_projections]
QED

Theorem cfg_norm_stage_step_relabel_owner:
  cfg_norm_stage_step unit relss ctx /\ i < LENGTH ctx.ctx_functions /\
  MEM l (fn_labels (EL i ctx.ctx_functions)) ==>
  relabel_label (FLAT relss) l = relabel_label (EL i relss) l
Proof
  strip_tac >>
  `LENGTH relss = LENGTH ctx.ctx_functions /\
   ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions))` by
    fs[cfg_norm_stage_step_def] >>
  irule relabel_label_flat_owner >>
  qexists_tac `MAP fn_labels ctx.ctx_functions` >>
  simp[LIST_REL_EL_EQN, EL_MAP] >>
  rpt strip_tac >> drule_all cfg_norm_stage_step_labels >> simp[]
QED

Theorem cfg_norm_stage_step_function_relabel:
  cfg_norm_stage_step unit relss ctx /\ i < LENGTH ctx.ctx_functions /\
  wf_function (EL i unit.cu_context.ctx_functions) ==>
  INJ (relabel_label (FLAT relss))
    (set (fn_labels (EL i unit.cu_context.ctx_functions)))
    (set (fn_labels (EL i ctx.ctx_functions))) /\
  !a. djmp_targets_from (EL i ctx.ctx_functions) a =
      IMAGE (relabel_label (FLAT relss))
        (djmp_targets_from (EL i unit.cu_context.ctx_functions) a)
Proof
  strip_tac >>
  qpat_x_assum `cfg_norm_stage_step _ _ _` (fn th => assume_tac th >>
    mp_tac (REWRITE_RULE [cfg_norm_stage_step_def] th)) >>
  strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
  drule_all cfg_norm_function_supply_djmp_trace >> strip_tac >>
  drule_all cfg_norm_stage_step_labels >> strip_tac >>
  `!l. MEM l (fn_labels (EL i unit.cu_context.ctx_functions)) ==>
       relabel_label (FLAT relss) l = relabel_label (EL i relss) l` by
    (rpt strip_tac >> irule cfg_norm_stage_step_relabel_owner >>
     qexistsl [`ctx`,`unit`] >> simp[]) >>
  conj_tac >- (fs[INJ_DEF] >> metis_tac[]) >>
  `!a l. a IN djmp_preds (EL i unit.cu_context.ctx_functions) l ==>
          MEM l (fn_labels (EL i unit.cu_context.ctx_functions))` by
    (rpt strip_tac >> fs[MEM_MAP, block_preds_def, MEM_FILTER, wf_function_def,
                        fn_succs_closed_def] >> metis_tac[]) >>
  fs[EXTENSION, IN_IMAGE] >> metis_tac[]
QED

Theorem cfg_norm_stage_step_relabel_inj:
  cfg_norm_stage_step unit relss ctx /\ EVERY wf_function unit.cu_context.ctx_functions ==>
  INJ (relabel_label (FLAT relss)) (set (unit_label_namespace unit))
    (set (unit_label_namespace (unit with cu_context := ctx)))
Proof
  strip_tac >>
  `LENGTH ctx.ctx_functions = LENGTH unit.cu_context.ctx_functions /\
   ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions))` by
    fs[cfg_norm_stage_step_def] >>
  `!i. i < LENGTH ctx.ctx_functions ==>
       INJ (relabel_label (FLAT relss))
        (set (fn_labels (EL i unit.cu_context.ctx_functions)))
        (set (fn_labels (EL i ctx.ctx_functions)))` by
    (rpt strip_tac >>
     `wf_function (EL i unit.cu_context.ctx_functions)` by fs[EVERY_EL] >>
     drule_all cfg_norm_stage_step_function_relabel >> simp[]) >>
  `!i j l. i < LENGTH ctx.ctx_functions /\ j < LENGTH ctx.ctx_functions /\
           i <> j /\ MEM l (fn_labels (EL i ctx.ctx_functions)) ==>
           ~MEM l (fn_labels (EL j ctx.ctx_functions))` by
    (rpt strip_tac >> drule ALL_DISTINCT_FLAT_EL_disjoint >>
     disch_then (qspecl_then [`i`,`j`,`l`] mp_tac) >> simp[EL_MAP]) >>
  fs[INJ_DEF, unit_label_namespace_def, MEM_FLAT, MEM_MAP, EXISTS_MEM] >>
  conj_tac
  >- (rpt strip_tac >>
      `?i. i < LENGTH ctx.ctx_functions /\ fn = EL i unit.cu_context.ctx_functions`
        by metis_tac[MEM_EL] >>
      qexists_tac `EL i ctx.ctx_functions` >> simp[EL_MEM] >> metis_tac[]) >>
  rpt strip_tac >>
  `?i. i < LENGTH ctx.ctx_functions /\ MEM x (fn_labels (EL i unit.cu_context.ctx_functions))`
    by metis_tac[MEM_EL] >>
  `?j. j < LENGTH ctx.ctx_functions /\ MEM y (fn_labels (EL j unit.cu_context.ctx_functions))`
    by metis_tac[MEM_EL] >>
  metis_tac[]
QED

Theorem mem_terminator_last[local]:
  bb_well_formed bb /\ MEM inst bb.bb_instructions /\ is_terminator inst.inst_opcode ==>
  LAST bb.bb_instructions = inst
Proof
  simp[bb_well_formed_def] >> strip_tac >>
  `?i. i < LENGTH bb.bb_instructions /\ inst = EL i bb.bb_instructions` by
    metis_tac[MEM_EL] >>
  `i = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >>
  fs[LAST_EL]
QED

Theorem last_label_successor[local]:
  bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode ==>
  (MEM l (bb_succs bb) <=> MEM (Label l) (LAST bb.bb_instructions).inst_operands)
Proof
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def, get_successors_def, MEM_MAP, MEM_FILTER] >>
  `!op. IS_SOME (get_label op) /\ THE (get_label op) = l <=> op = Label l` by
    (Cases >> simp[get_label_def]) >>
  simp[PULL_EXISTS] >> metis_tac[]
QED

Theorem fn_terminator_value_labels[local]:
  wf_function fn /\ MEM inst (fn_insts fn) /\ is_terminator inst.inst_opcode /\
  MEM (Label l) inst.inst_operands ==> MEM l (fn_labels fn)
Proof
  strip_tac >> drule fn_insts_mem_block >> strip_tac >>
  fs[wf_function_def, fn_succs_closed_def] >>
  `bb_well_formed bb` by simp[] >>
  drule_all mem_terminator_last >> strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  metis_tac[last_label_successor]
QED

Theorem unit_djmp_selector_nonlabel:
  unit_data_refs_ok unit /\ EVERY wf_function unit.cu_context.ctx_functions /\
  MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = DJMP /\ inst.inst_operands = Label l :: rest ==> F
Proof
  strip_tac >>
  `wf_function fn` by fs[EVERY_MEM] >>
  `MEM l (fn_labels fn)` by
    (irule fn_terminator_value_labels >> simp[] >> qexists_tac `inst` >> simp[is_terminator_def]) >>
  `MEM l (unit_label_namespace unit)` by
    (simp[unit_label_namespace_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  fs[unit_data_refs_ok_def] >>
  qpat_x_assum `!fn inst l. _` (qspecl_then [`fn`,`inst`,`l`] mp_tac) >>
  simp[inst_value_operands_def] >> metis_tac[]
QED

Theorem ctx_djmp_listed_predecessors:
  EVERY wf_function ctx.ctx_functions /\
  (!fn i a rest. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) /\
    i.inst_opcode = DJMP ==> i.inst_operands <> Label a :: rest) ==>
  (ctx_djmp_listed ctx l <=> ?fn a. MEM fn ctx.ctx_functions /\ a IN djmp_preds fn l)
Proof
  strip_tac >> simp[ctx_djmp_listed_def] >> eq_tac
  >- (strip_tac >> drule fn_insts_mem_block >> strip_tac >>
      `bb_well_formed bb` by metis_tac[EVERY_MEM, wf_function_def] >>
      `LAST bb.bb_instructions = inst` by metis_tac[mem_terminator_last, is_terminator_def] >>
      `bb_ends_in_djmp bb` by fs[bb_ends_in_djmp_def, bb_well_formed_def] >>
      `MEM l (bb_succs bb)` by
        (fs[bb_ends_in_djmp_def] >> simp[last_label_successor, is_terminator_def]) >>
      qexistsl [`fn`,`bb.bb_label`] >>
      simp[MEM_MAP, MEM_FILTER, block_preds_def] >> metis_tac[]) >>
  simp[MEM_MAP, MEM_FILTER, block_preds_def, PULL_EXISTS] >>
  rpt strip_tac >> fs[bb_ends_in_djmp_def] >>
  qabbrev_tac `i = LAST bb.bb_instructions` >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, rich_listTheory.LAST_MEM] >>
  `MEM (Label l) i.inst_operands` by
    (qpat_x_assum `MEM l (bb_succs bb)` mp_tac >>
     simp[last_label_successor, is_terminator_def]) >>
  Cases_on `i.inst_operands` >> gvs[] >>
  qexistsl [`fn`,`i`,`h`,`t`] >> simp[] >> metis_tac[]
QED

Theorem cfg_norm_stage_step_data_labels:
  cfg_norm_stage_step unit relss ctx /\ unit_labels_wf unit /\
  EVERY wf_function unit.cu_context.ctx_functions ==>
  unit_labels_wf (apply_unit_data_relabels (FLAT relss) (unit with cu_context := ctx))
Proof
  strip_tac >> drule_all cfg_norm_stage_step_relabel_inj >> strip_tac >>
  `unit_data_label_refs (unit with cu_context := ctx) = unit_data_label_refs unit` by
    simp[unit_data_label_refs_def] >>
  `ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions))` by fs[cfg_norm_stage_step_def] >>
  fs[unit_labels_wf_def, unit_label_namespace_def, INJ_DEF, unit_data_labels_consistent_def,
     EVERY_MEM, Excl "MEM_unit_data_label_refs"] >>
  simp[apply_unit_data_relabels_refs, MEM_MAP, EVERY_MEM, PULL_EXISTS,
       apply_unit_data_relabels_context, Excl "MEM_unit_data_label_refs"] >>
  metis_tac[]
QED

Overload label_reads_ok[local] = ``\P fn.
  !i l. MEM i (fn_insts fn) /\ MEM (Label l) (inst_value_operands i) ==> P l``

Theorem phi_update_value_labels[local]:
  !ops. MEM (Label l) (phi_value_operands (update_phi_ops old new repls ops)) <=>
        MEM (Label l) (phi_value_operands ops)
Proof
  ho_match_mp_tac phi_value_operands_ind >>
  simp[phi_value_operands_def, update_phi_ops_def] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> simp[phi_value_operands_def]
QED

Theorem subst_label_op_map_identity[local]:
  !ops. ~MEM (Label old) ops ==> MAP (subst_label_op old new) ops = ops
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[subst_label_op_def] >> metis_tac[]
QED

Theorem subst_label_terminator_value_labels[local]:
  is_terminator inst.inst_opcode /\ ~MEM (Label old) (inst_value_operands inst) ==>
  (MEM (Label l) (inst_value_operands (subst_label_inst old new inst)) <=>
   MEM (Label l) (inst_value_operands inst))
Proof
  Cases_on `inst.inst_opcode` >>
  simp[is_terminator_def, inst_value_operands_def, subst_label_inst_def, AllCaseEqs()] >>
  rpt gen_tac >>
  Cases_on `inst.inst_operands` >>
  simp[subst_label_op_map_identity] >> Cases_on `h` >>
  simp[subst_label_op_def, subst_label_op_map_identity] >> metis_tac[]
QED

Theorem supply_inst_image_value_labels[local]:
  supply_inst_image pred target split repls i j /\
  ~MEM (Label target) (inst_value_operands i) ==>
  (MEM (Label l) (inst_value_operands j) <=> MEM (Label l) (inst_value_operands i))
Proof
  simp[supply_inst_image_def, DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >> gvs[]
  >- simp[inst_value_operands_def, phi_update_value_labels] >>
  metis_tac[subst_label_terminator_value_labels]
QED

Theorem value_operands_subset[local]:
  MEM op (inst_value_operands i) ==> MEM op i.inst_operands
Proof
  `!xs. MEM op (phi_value_operands xs) ==> MEM op xs` by
    (ho_match_mp_tac phi_value_operands_ind >> simp[phi_value_operands_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode` >> simp[inst_value_operands_def] >>
  Cases_on `i.inst_operands` >> simp[]
QED

Theorem split_reads_no_labels[local]:
  build_split_block_supply s pred target = (split,repls,t) ==>
  !i l. MEM i split.bb_instructions ==> ~MEM (Label l) (inst_value_operands i)
Proof
  strip_tac >> Cases_on `fresh_ir_label s` >>
  rename1 `fresh_ir_label s = (lbl,s1)` >>
  Cases_on `build_forwarding_assigns_supply s1
    (nub (phi_vars_needing_forward pred.bb_label pred target.bb_instructions))` >>
  PairCases_on `r` >>
  rename1 `build_forwarding_assigns_supply s1 _ = (rs,is,s2)` >>
  Cases_on `fresh_inst_id s2` >>
  gvs[build_split_block_supply_def, MEM_APPEND, PULL_EXISTS] >>
  drule supply_forwarding_no_labels >> simp[EVERY_MEM] >> rpt strip_tac >> gvs[]
  >- metis_tac[value_operands_subset] >>
  fs[inst_value_operands_def]
QED

Theorem insert_split_supply_label_reads[local]:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\ ~P target.bb_label /\
  insert_split_supply s fn pred target = (out,t) /\ label_reads_ok P fn ==>
  label_reads_ok P out
Proof
  strip_tac >> drule insert_split_supply_labels >> strip_tac >> rpt strip_tac >>
  drule_all insert_split_supply_inst_image >> strip_tac
  >- metis_tac[split_reads_no_labels] >>
  `~MEM (Label target.bb_label) (inst_value_operands old)` by metis_tac[] >>
  metis_tac[supply_inst_image_value_labels]
QED

Overload label_reads_supply[local] = ``\P s fn.
  supply_norm_inv s fn /\ label_reads_ok P fn /\
  (!l. MEM l (fn_labels fn) ==> ~P l) /\
  (!suffix. P (STRCAT "formal_label_" suffix) ==>
            MEM (STRCAT "formal_label_" suffix) s.irs_used_labels)``

Theorem split_label_reads_supply[local]:
  label_reads_supply P s fn /\ MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  1 < num_succs pred /\ fn_cfg_edge fn pred.bb_label target.bb_label /\
  insert_split_supply s fn pred target = (out,t) ==>
  label_reads_supply P t out
Proof
  strip_tac >> drule supply_norm_inv_projections >> strip_tac >>
  `~P target.bb_label` by
    (`MEM target.bb_label (fn_labels fn)` by
       (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     metis_tac[]) >>
  conj_tac >- metis_tac[insert_split_supply_norm_inv] >>
  conj_tac >- metis_tac[insert_split_supply_label_reads] >>
  conj_tac
  >- (drule insert_split_supply_label_delta >> strip_tac >>
      `~P l` by metis_tac[] >> fs[MEM_APPEND] >> metis_tac[]) >>
  drule_all insert_split_supply_contract >> simp[cfg_fn_supply_contract_def] >>
  strip_tac >> drule cfg_supply_extends_members >> fs[] >> metis_tac[]
QED

Theorem cfg_norm_split_steps_label_reads[local]:
  !s fn t out. label_reads_supply P s fn /\ RTC cfg_norm_split_step (s,fn) (t,out) ==>
               label_reads_supply P t out
Proof
  mp_tac (INST [``P : ir_supply -> ir_function -> bool`` |->
                ``\s fn. label_reads_supply P s fn``] cfg_norm_split_steps_invariant) >>
  BETA_TAC >> impl_tac
  >- (rpt gen_tac >> strip_tac >> irule split_label_reads_supply >>
      qexistsl [`f`,`pred`,`s`,`target`] >> ASM_REWRITE_TAC[]) >>
  DISCH_THEN ACCEPT_TAC
QED

Theorem cfg_norm_iter_supply_steps[local]:
  !n s fn out rels t. wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    cfg_norm_iter_supply n s fn = SOME (out,rels,t) ==> RTC cfg_norm_split_step (s,fn) (t,out)
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s fn` >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s fn = SOME (mid,changed,rs,s1)` >>
  drule_all cfg_norm_round_supply_cases >> strip_tac >>
  drule_all cfg_norm_round_supply_djmp_trace >> strip_tac >>
  reverse (Cases_on `changed`) >- gvs[cfg_norm_iter_supply_def] >>
  gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
  metis_tac[relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

Theorem cfg_norm_stage_step_preserves_label_reads:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions ==>
  !fn i l. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) /\
           MEM (Label l) (inst_value_operands i) ==>
           l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l
Proof
  strip_tac >>
  qabbrev_tac `P = \l:string. l = "code_end" \/
     ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l` >>
  `!fn. MEM fn unit.cu_context.ctx_functions ==> label_reads_ok P fn /\
       !l. MEM l (fn_labels fn) ==> ~P l` by
    (fs[Abbr `P`, unit_data_refs_ok_def, unit_label_namespace_def, MEM_MAP, MEM_FLAT] >>
     metis_tac[]) >>
  qpat_x_assum `cfg_norm_stage_step _ _ _` mp_tac >>
  simp[cfg_norm_stage_step_def, EVERY_EL] >> strip_tac >>
  `!n. n < LENGTH ctx.ctx_functions ==> label_reads_ok P (EL n ctx.ctx_functions)`
    suffices_by
      (disch_then (fn th => rpt gen_tac >> strip_tac >>
       `?n. n < LENGTH ctx.ctx_functions /\ fn = EL n ctx.ctx_functions` by metis_tac[MEM_EL] >>
       mp_tac (Q.SPEC `n` th) >> simp[] >>
       disch_then (qspecl_then [`i`,`l`] mp_tac) >> gvs[Abbr `P`])) >>
  rpt strip_tac >>
  qpat_x_assum `!i. i < LENGTH unit.cu_context.ctx_functions ==> ?s s'. _`
    (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  `label_reads_supply P s (EL n unit.cu_context.ctx_functions)` by
    (simp[supply_norm_inv_def, EL_MEM] >> fs[EVERY_EL] >>
     rpt strip_tac >> fs[Abbr `P`] >> gvs[] >> metis_tac[EL_MEM]) >>
  fs[cfg_norm_function_supply_def] >>
  `wf_function (EL n unit.cu_context.ctx_functions)` by fs[EVERY_EL] >>
  drule_all cfg_norm_iter_supply_steps >> strip_tac >>
  `label_reads_supply P s' (EL n ctx.ctx_functions)` by
    (irule cfg_norm_split_steps_label_reads >>
     qexistsl [`EL n unit.cu_context.ctx_functions`,`s`] >>
     ASM_REWRITE_TAC[] >> simp[]) >>
  qpat_x_assum `label_reads_ok P (EL n ctx.ctx_functions)`
    (qspecl_then [`i`,`l`] mp_tac) >> simp[]
QED

Theorem cfg_norm_stage_step_djmp_predecessors[local]:
  cfg_norm_stage_step unit relss ctx /\ EVERY wf_function unit.cu_context.ctx_functions ==>
  ((?fn a. MEM fn ctx.ctx_functions /\ a IN djmp_preds fn l) <=>
   ?k fn a. MEM fn unit.cu_context.ctx_functions /\ a IN djmp_preds fn k /\
            l = relabel_label (FLAT relss) k)
Proof
  strip_tac >>
  `LENGTH ctx.ctx_functions = LENGTH unit.cu_context.ctx_functions` by fs[cfg_norm_stage_step_def] >>
  `!i a k. i < LENGTH ctx.ctx_functions ==>
       (a IN djmp_preds (EL i ctx.ctx_functions) k <=>
        ?label. a IN djmp_preds (EL i unit.cu_context.ctx_functions) label /\
                k = relabel_label (FLAT relss) label)` by
    (rpt strip_tac >> `wf_function (EL i unit.cu_context.ctx_functions)` by fs[EVERY_EL] >>
     drule_all cfg_norm_stage_step_function_relabel >>
     strip_tac >> pop_assum (qspec_then `a` (mp_tac o AP_TERM ``\ss:string set. k IN ss``)) >>
     simp[IN_IMAGE, CONJ_COMM]) >>
  eq_tac >> strip_tac
  >- (`?i. i < LENGTH ctx.ctx_functions /\ fn = EL i ctx.ctx_functions` by metis_tac[MEM_EL] >>
      qpat_x_assum `!i a k. _` (qspecl_then [`i`,`a`,`l`] mp_tac) >>
      gvs[] >> strip_tac >> qexistsl [`label`,`EL i unit.cu_context.ctx_functions`,`a`] >>
      simp[EL_MEM]) >>
  `?i. i < LENGTH ctx.ctx_functions /\ fn = EL i unit.cu_context.ctx_functions` by metis_tac[MEM_EL] >>
  qexistsl [`EL i ctx.ctx_functions`,`a`] >> simp[EL_MEM] >>
  qpat_x_assum `!i a k. _` (qspecl_then [`i`,`a`,`l`] mp_tac) >> gvs[] >> metis_tac[]
QED

Theorem cfg_norm_stage_step_djmp_listed:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions ==>
  (ctx_djmp_listed ctx l <=>
   ?k. ctx_djmp_listed unit.cu_context k /\ l = relabel_label (FLAT relss) k)
Proof
  DISCH_THEN (fn th => assume_tac (MATCH_MP cfg_norm_stage_step_preserves_label_reads th) >>
                       strip_assume_tac th) >>
  drule_all cfg_norm_stage_step_preserves_function_wf >> strip_tac >>
  drule_all cfg_norm_stage_step_label_namespace >> strip_tac >>
  `!fn i a rest. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_opcode = DJMP ==>
    i.inst_operands <> Label a :: rest` by
    (rpt gen_tac >> strip_tac >> strip_tac >>
     `wf_function fn` by fs[EVERY_MEM] >>
     `MEM a (fn_labels fn)` by
       (irule fn_terminator_value_labels >> simp[] >>
        qexists_tac `i` >> simp[is_terminator_def]) >>
     `MEM a (unit_label_namespace (unit with cu_context := ctx))` by
       (simp[unit_label_namespace_def, MEM_MAP, MEM_FLAT] >> metis_tac[]) >>
     `MEM (Label a) (inst_value_operands i)` by simp[inst_value_operands_def] >>
     metis_tac[]) >>
  `!fn i a rest. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_opcode = DJMP ==>
    i.inst_operands <> Label a :: rest` by metis_tac[unit_djmp_selector_nonlabel] >>
  `!l. ctx_djmp_listed ctx l <=> ?fn a. MEM fn ctx.ctx_functions /\ a IN djmp_preds fn l` by
    (gen_tac >> MATCH_MP_TAC ctx_djmp_listed_predecessors >> ASM_REWRITE_TAC[]) >>
  `!l. ctx_djmp_listed unit.cu_context l <=>
       ?fn a. MEM fn unit.cu_context.ctx_functions /\ a IN djmp_preds fn l` by
    (gen_tac >> MATCH_MP_TAC ctx_djmp_listed_predecessors >> ASM_REWRITE_TAC[]) >>
  drule_all cfg_norm_stage_step_djmp_predecessors >> simp[PULL_EXISTS, CONJ_ASSOC]
QED

Theorem cfg_norm_stage_step_data_refs:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions ==>
  unit_data_refs_ok (apply_unit_data_relabels (FLAT relss) (unit with cu_context := ctx))
Proof
  DISCH_THEN (fn th => assume_tac (MATCH_MP cfg_norm_stage_step_preserves_label_reads th) >>
                       strip_assume_tac th) >>
  `!l. ctx_djmp_listed ctx l <=>
       ?k. ctx_djmp_listed unit.cu_context k /\ l = relabel_label (FLAT relss) k` by
    (gen_tac >> irule cfg_norm_stage_step_djmp_listed >> simp[]) >>
  drule_all cfg_norm_stage_step_label_namespace >> strip_tac >>
  `unit_data_label_refs (unit with cu_context := ctx) = unit_data_label_refs unit` by
    simp[unit_data_label_refs_def] >>
  `unit_label_namespace (apply_unit_data_relabels (FLAT relss) (unit with cu_context := ctx)) =
   unit_label_namespace (unit with cu_context := ctx)` by
    simp[unit_label_namespace_def, apply_unit_data_relabels_context] >>
  fs[unit_data_refs_ok_def, Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
  simp[apply_unit_data_relabels_context, apply_unit_data_relabels_headers,
       apply_unit_data_relabels_refs, Excl "MEM_unit_data_label_refs",
       Excl "MEM_unit_label_namespace"] >>
  conj_tac
  >- (simp[apply_unit_data_relabels_items, MEM_MAP, PULL_EXISTS,
           Excl "MEM_unit_label_namespace"] >> metis_tac[]) >>
  conj_tac
  >- (simp[MEM_MAP, PULL_EXISTS, Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
  simp[apply_unit_data_relabels_items, MEM_MAP, PULL_EXISTS,
       Excl "MEM_unit_label_namespace"] >> metis_tac[]
QED

Theorem cfg_norm_stage_step_layout_pullback:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\ unit_labels_wf unit /\
  unit_data_layout (apply_unit_data_relabels (FLAT relss) (unit with cu_context := ctx)) t ==>
  ?s. labels_relabeled unit (FLAT relss) s t /\ unit_data_layout unit s
Proof
  strip_tac >> irule unit_data_layout_pullback >> simp[Excl "MEM_unit_data_label_refs"] >>
  conj_tac
  >- (drule_all cfg_norm_stage_step_relabel_inj >> strip_tac >>
      fs[INJ_DEF, unit_labels_wf_def, unit_data_labels_consistent_def, EVERY_MEM,
         Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
      metis_tac[]) >>
  qexists_tac `ctx` >> simp[] >>
  drule_all cfg_norm_stage_step_data_labels >> strip_tac >>
  drule_all cfg_norm_stage_step_data_refs >> strip_tac >> ASM_REWRITE_TAC[] >>
  rpt strip_tac >> drule_all cfg_norm_stage_step_djmp_listed >> metis_tac[]
QED

(* Unlike the unannotated RTC, this trace retains the actual scan choices
   and the ordered relabels, including splits with no emitted relabel. *)
Datatype:
  o2_cfg_split = <|
    ocs_pred : basic_block;
    ocs_target : basic_block;
    ocs_forward : basic_block;
    ocs_repls : (string # string) list
  |>
End

Definition o2_cfg_split_relabels_def:
  o2_cfg_split_relabels e =
    if bb_ends_in_djmp e.ocs_pred then
      [(e.ocs_target.bb_label,e.ocs_forward.bb_label)]
    else []
End

Definition o2_cfg_djmp_targets_def:
  o2_cfg_djmp_targets f = {l | ?a. a IN djmp_preds f l}
End

Definition o2_cfg_split_shape_def:
  o2_cfg_split_shape (s,f) e (t,g) <=>
    supply_norm_inv s f /\ supply_norm_inv t g /\
    MEM e.ocs_pred f.fn_blocks /\ MEM e.ocs_target f.fn_blocks /\
    1 < num_succs e.ocs_pred /\ 1 < num_preds f e.ocs_target.bb_label /\
    fn_cfg_edge f e.ocs_pred.bb_label e.ocs_target.bb_label /\
    (bb_ends_in_djmp e.ocs_pred ==>
      djmp_preds f e.ocs_target.bb_label = {e.ocs_pred.bb_label}) /\
    build_split_block_supply s e.ocs_pred e.ocs_target =
      (e.ocs_forward,e.ocs_repls,t) /\
    insert_split_supply s f e.ocs_pred e.ocs_target = (g,t)
End

Definition o2_cfg_raw_trace_def:
  (o2_cfg_raw_trace x [] y <=> x = y) /\
  (o2_cfg_raw_trace x ((e,z)::rows) y <=>
    o2_cfg_split_shape x e z /\ o2_cfg_raw_trace z rows y)
End

Theorem o2_cfg_raw_trace_append[local]:
  !rows x y zs z.
    o2_cfg_raw_trace x rows y /\ o2_cfg_raw_trace y zs z ==>
    o2_cfg_raw_trace x (rows ++ zs) z
Proof
  Induct >- simp[o2_cfg_raw_trace_def] >>
  Cases >> simp[o2_cfg_raw_trace_def] >> metis_tac[]
QED

Definition o2_cfg_scan_inv_def:
  o2_cfg_scan_inv snapshot bbs f <=>
    wf_function snapshot /\ wf_function f /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\
    (!a. djmp_block f a <=> djmp_block snapshot a) /\
    (!bb. MEM bb bbs ==> MEM bb.bb_label (fn_labels f) /\
      num_preds f bb.bb_label = num_preds snapshot bb.bb_label /\
      djmp_preds f bb.bb_label = djmp_preds snapshot bb.bb_label) /\
    (!bb p. MEM bb bbs /\ MEM p (block_preds snapshot bb.bb_label) /\
      1 < num_succs p ==>
      ?b. lookup_block p.bb_label f.fn_blocks = SOME b /\
          MEM bb.bb_label (bb_succs b) /\ num_succs b = num_succs p)
End

Theorem o2_cfg_scan_inv_tail[local]:
  o2_cfg_scan_inv snapshot (b::bs) f ==> o2_cfg_scan_inv snapshot bs f
Proof
  simp[o2_cfg_scan_inv_def] >> metis_tac[]
QED

Theorem o2_cfg_scan_inv_start[local]:
  wf_function f ==> o2_cfg_scan_inv f f.fn_blocks f
Proof
  simp[o2_cfg_scan_inv_def, GSYM fn_labels_def] >>
  fs[wf_function_def, fn_labels_def, block_preds_def, MEM_FILTER, MEM_MAP] >>
  metis_tac[MEM_lookup_block]
QED

Theorem o2_cfg_scan_pick[local]:
  o2_cfg_scan_inv snapshot (b::bs) f /\
  1 < LENGTH (block_preds snapshot b.bb_label) /\
  FIND (\p. num_succs p > 1) (block_preds snapshot b.bb_label) = SOME p /\
  ~(bb_ends_in_djmp p /\
       1 < LENGTH (FILTER bb_ends_in_djmp (block_preds snapshot b.bb_label))) /\
  lookup_block p.bb_label f.fn_blocks = SOME pred /\
  lookup_block b.bb_label f.fn_blocks = SOME target ==>
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
  1 < num_succs pred /\ 1 < num_preds f target.bb_label /\
  fn_cfg_edge f pred.bb_label target.bb_label /\
  (bb_ends_in_djmp pred <=> bb_ends_in_djmp p) /\
  (bb_ends_in_djmp pred ==> djmp_preds f target.bb_label = {pred.bb_label})
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `target.bb_label = b.bb_label /\ pred.bb_label = p.bb_label` by
    metis_tac[lookup_block_label] >>
  `MEM pred f.fn_blocks /\ MEM target f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM p (block_preds snapshot b.bb_label) /\ 1 < num_succs p` by
    (imp_res_tac venomExecPropsTheory.FIND_MEM >>
     imp_res_tac venomExecPropsTheory.FIND_P >> fs[]) >>
  qpat_x_assum `o2_cfg_scan_inv _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_cfg_scan_inv_def]) >>
  `MEM b.bb_label (bb_succs pred) /\ num_succs pred = num_succs p` by
    (qpat_x_assum `!bb p'. _ ==> ?live. _` (qspecl_then [`b`,`p`] mp_tac) >>
     (impl_tac >- simp[]) >> simp[]) >>
  `fn_cfg_edge f pred.bb_label target.bb_label` by
    (simp[fn_cfg_edge_def] >> qexists_tac `pred` >> simp[]) >>
  qpat_x_assum `!bb. _ ==> MEM bb.bb_label (fn_labels f) /\ _`
    (qspec_then `b` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  `djmp_block f p.bb_label <=> djmp_block snapshot p.bb_label` by metis_tac[] >>
  `1 < num_preds f target.bb_label` by fs[num_preds_def] >>
  drule_all cfg_norm_djmp_scan_choice >> simp[]
QED

Theorem o2_cfg_scan_step[local]:
  o2_cfg_scan_inv snapshot (b::bs) f /\
  o2_cfg_split_shape (s,f) e (t,g) /\ e.ocs_target.bb_label = b.bb_label ==>
  o2_cfg_scan_inv snapshot bs g
Proof
  simp[o2_cfg_scan_inv_def, o2_cfg_split_shape_def] >> strip_tac >>
  qpat_assum `supply_norm_inv s f` (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  drule_all cfg_norm_djmp_scan_step >> strip_tac >>
  drule_all insert_split_supply_num_preds >> strip_tac >>
  `!bb. MEM bb bs ==> bb.bb_label <> e.ocs_target.bb_label` by
    (rpt strip_tac >> qpat_x_assum `~MEM _ (MAP _ bs)` mp_tac >>
     simp[MEM_MAP] >> qexists_tac `bb` >> fs[]) >>
  simp[] >> rpt strip_tac >>
  rename1 `MEM source (block_preds snapshot bb.bb_label)` >>
  qpat_x_assum `!bb p. _ ==> ?live. _` (qspecl_then [`bb`,`source`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (qx_choose_then `old` strip_assume_tac) >>
  `MEM old f.fn_blocks /\ old.bb_label = source.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?live. lookup_block old.bb_label g.fn_blocks = SOME live /\
    num_succs live = num_succs old` by
    (irule insert_split_supply_old_outdegree >>
     qexistsl [`f`,`e.ocs_pred`,`s`,`t`,`e.ocs_target`] >> simp[]) >>
  qexists_tac `live` >> simp[] >>
  `MEM bb.bb_label (fn_labels f)` by metis_tac[] >>
  `?bb0. MEM bb0 f.fn_blocks /\ bb0.bb_label = bb.bb_label` by
    (qpat_x_assum `MEM bb.bb_label (fn_labels f)`
       (qx_choose_then `b0` strip_assume_tac o SIMP_RULE (srw_ss()) [fn_labels_def,MEM_MAP]) >>
     qexists_tac `b0` >> simp[]) >>
  `bb0.bb_label <> e.ocs_target.bb_label` by
    (qpat_x_assum `!bb. MEM bb bs ==> bb.bb_label <> _` (qspec_then `bb` mp_tac) >>
     (impl_tac >- simp[]) >> simp[]) >>
  `fn_cfg_edge g old.bb_label bb0.bb_label <=> fn_cfg_edge f old.bb_label bb0.bb_label` by
    (drule_all insert_split_supply_incoming_edges >> simp[]) >>
  `MEM live g.fn_blocks /\ live.bb_label = old.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  metis_tac[fn_cfg_edge_member_label]
QED

Theorem o2_cfg_scan_raw_trace[local]:
  !bbs snapshot f s g changed rels t.
    supply_norm_inv s f /\ o2_cfg_scan_inv snapshot bbs f /\
    find_and_split_supply snapshot f s bbs = SOME (g,changed,rels,t) ==>
    ?rows. o2_cfg_raw_trace (s,f) rows (t,g) /\
           rels = FLAT (MAP (o2_cfg_split_relabels o FST) rows)
Proof
  Induct >- (simp[find_and_split_supply_def] >> rpt strip_tac >>
             qexists_tac `[]` >> simp[o2_cfg_raw_trace_def]) >>
  rpt gen_tac >> strip_tac >>
  drule o2_cfg_scan_inv_tail >> strip_tac >>
  qpat_x_assum `find_and_split_supply _ _ _ (_::_) = _` mp_tac >>
  simp[Once find_and_split_supply_def, AllCaseEqs()] >>
  strip_tac >> fs[]
  >- (first_x_assum irule >> simp[] >> qexistsl [`changed`,`snapshot`] >> simp[])
  >- (first_x_assum irule >> simp[] >> qexistsl [`changed`,`snapshot`] >> simp[]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `FIND _ (block_preds snapshot head.bb_label) = SOME p` >>
  rename1 `lookup_block p.bb_label f.fn_blocks = SOME pred` >>
  rename1 `lookup_block head.bb_label f.fn_blocks = SOME target` >>
  rename1 `insert_split_supply s f pred target = (mid,u)` >>
  rename1 `find_and_split_supply snapshot mid u bbs = SOME (g,more,later,t)` >>
  `1 < LENGTH (block_preds snapshot head.bb_label)` by decide_tac >>
  `~(bb_ends_in_djmp p /\ 1 < LENGTH (FILTER bb_ends_in_djmp (block_preds snapshot head.bb_label)))` by simp[] >>
  drule_all o2_cfg_scan_pick >> strip_tac >>
  drule insert_split_supply_labels >> strip_tac >>
  `supply_norm_inv u mid` by metis_tac[insert_split_supply_norm_inv] >>
  qabbrev_tac `e = <| ocs_pred := pred; ocs_target := target;
                        ocs_forward := split_bb; ocs_repls := repls |>` >>
  `target.bb_label = head.bb_label` by metis_tac[lookup_block_label] >>
  `LAST mid.fn_blocks = split_bb` by gvs[insert_split_supply_def] >>
  `o2_cfg_split_shape (s,f) e (u,mid)` by
    fs[Abbr `e`, o2_cfg_split_shape_def] >>
  `o2_cfg_scan_inv snapshot bbs mid` by
    (irule o2_cfg_scan_step >> qexistsl [`head`,`e`,`f`,`s`,`u`] >> simp[Abbr `e`]) >>
  first_x_assum (qspecl_then [`snapshot`,`mid`,`u`,`g`,`more`,`later`,`t`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexists_tac `(e,(u,mid))::rows` >>
  simp[o2_cfg_raw_trace_def, o2_cfg_split_relabels_def, Abbr `e`]
QED

Theorem o2_cfg_raw_trace_inv[local]:
  !rows x y. o2_cfg_raw_trace x rows y /\ supply_norm_inv (FST x) (SND x) ==>
    supply_norm_inv (FST y) (SND y)
Proof
  Induct >- simp[o2_cfg_raw_trace_def] >>
  PairCases >> simp[o2_cfg_raw_trace_def, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `o2_cfg_split_shape _ _ _` (strip_assume_tac o REWRITE_RULE [o2_cfg_split_shape_def]) >>
  qpat_x_assum `!x y. _ ==> supply_norm_inv (FST y) (SND y)`
    (drule_then mp_tac o SIMP_RULE (srw_ss()) [pairTheory.FORALL_PROD]) >> simp[]
QED

Theorem o2_cfg_iter_raw_trace[local]:
  !n s f g rels t. supply_norm_inv s f /\
    cfg_norm_iter_supply n s f = SOME (g,rels,t) ==>
    ?rows. o2_cfg_raw_trace (s,f) rows (t,g) /\
           rels = FLAT (MAP (o2_cfg_split_relabels o FST) rows)
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_norm_round_supply s f` >- gvs[cfg_norm_iter_supply_def] >>
  PairCases_on `x` >>
  rename1 `cfg_norm_round_supply s f = SOME (mid,changed,rs,u)` >>
  `find_and_split_supply f f s f.fn_blocks = SOME (mid,changed,rs,u)` by
    simp[GSYM cfg_norm_round_supply_def] >>
  `wf_function f` by fs[supply_norm_inv_def] >>
  drule o2_cfg_scan_inv_start >> strip_tac >>
  drule_all o2_cfg_scan_raw_trace >> strip_tac >>
  rename1 `o2_cfg_raw_trace (s,f) prefix (u,mid)` >>
  reverse (Cases_on `changed`)
  >- (gvs[cfg_norm_iter_supply_def] >> qexists_tac `prefix` >> simp[]) >>
  `supply_norm_inv u mid` by
    (drule_all (SIMP_RULE (srw_ss()) [pairTheory.FORALL_PROD] o2_cfg_raw_trace_inv) >> simp[]) >>
  gvs[cfg_norm_iter_supply_def, AllCaseEqs()] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexists_tac `prefix ++ rows` >> simp[] >> metis_tac[o2_cfg_raw_trace_append]
QED

Theorem o2_cfg_djmp_targets_labels:
  wf_function f ==> o2_cfg_djmp_targets f SUBSET set (fn_labels f)
Proof
  simp[o2_cfg_djmp_targets_def, SUBSET_DEF, block_preds_def, MEM_FILTER,
       MEM_MAP, wf_function_def, fn_succs_closed_def, PULL_EXISTS] >> metis_tac[]
QED

Theorem o2_cfg_split_targets:
  o2_cfg_split_shape (s,f) e (t,g) ==>
  INJ (relabel_label (o2_cfg_split_relabels e))
    (o2_cfg_djmp_targets f) (o2_cfg_djmp_targets g) /\
  o2_cfg_djmp_targets g =
    IMAGE (relabel_label (o2_cfg_split_relabels e)) (o2_cfg_djmp_targets f) /\
  !a. djmp_targets_from g a =
    IMAGE (relabel_label (o2_cfg_split_relabels e)) (djmp_targets_from f a)
Proof
  simp[o2_cfg_split_shape_def] >> strip_tac >>
  qpat_assum `supply_norm_inv s f` (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  `LAST g.fn_blocks = e.ocs_forward` by gvs[insert_split_supply_def] >>
  drule_all cfg_norm_djmp_scan_step >> simp[GSYM o2_cfg_split_relabels_def] >> strip_tac >>
  `o2_cfg_djmp_targets g =
     IMAGE (relabel_label (o2_cfg_split_relabels e)) (o2_cfg_djmp_targets f)` by
    (simp[o2_cfg_djmp_targets_def, EXTENSION, IN_IMAGE] >> gen_tac >>
     `!a k. a IN djmp_preds g k <=> ?l. a IN djmp_preds f l /\
          k = relabel_label (o2_cfg_split_relabels e) l` by
       (rpt gen_tac >> qpat_x_assum `!a. djmp_targets_from g a = _`
          (qspec_then `a` (mp_tac o AP_TERM ``\ls:string set. k IN ls``)) >> simp[IN_IMAGE,CONJ_COMM]) >>
     metis_tac[]) >>
  simp[] >> irule INJ_IMAGE >>
  qexists_tac `set (fn_labels g)` >>
  irule INJ_SUBSET >> qexistsl [`set (fn_labels f)`,`set (fn_labels g)`] >>
  simp[o2_cfg_djmp_targets_labels]
QED

Definition o2_cfg_reads_def:
  o2_cfg_reads P s f <=> label_reads_supply P s f
End

Theorem o2_cfg_split_shape_label_reads:
  o2_cfg_split_shape (s,f) e (t,g) /\ o2_cfg_reads P s f ==>
  o2_cfg_reads P t g
Proof
  rewrite_tac[o2_cfg_reads_def] >> strip_tac >>
  qpat_x_assum `o2_cfg_split_shape _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_cfg_split_shape_def]) >>
  irule split_label_reads_supply >> qexistsl [`f`,`e.ocs_pred`,`s`,`e.ocs_target`] >>
  simp[] >> first_assum ACCEPT_TAC
QED

(* Pair successful resolution for every listed target; this deliberately
   does not constrain how an address outside the listed targets resolves. *)
Definition o2_cfg_maps_def:
  o2_cfg_maps P A move m n <=>
    (!l. l IN P ==> FLOOKUP n l = FLOOKUP m l) /\
    !l. l IN A ==> ?a. resolve_label_addr m a = SOME l /\
                      resolve_label_addr n a = SOME (move l)
End

Definition o2_cfg_split_edge_def:
  o2_cfg_split_edge P (s,f) m e (t,g) n <=>
    o2_cfg_split_shape (s,f) e (t,g) /\
    o2_cfg_reads P s f /\ o2_cfg_reads P t g /\
    o2_cfg_maps P (o2_cfg_djmp_targets f)
      (relabel_label (o2_cfg_split_relabels e)) m n
End

(* The empty trace can still change the map: a function with no splits may
   be called in a unit in which another function emitted relabels. *)
Definition o2_cfg_split_trace_def:
  (o2_cfg_split_trace P x m [] y n <=>
    x = y /\ o2_cfg_reads P (FST x) (SND x) /\
    o2_cfg_maps P (o2_cfg_djmp_targets (SND x)) I m n) /\
  (o2_cfg_split_trace P x m ((e,z,p)::rows) y n <=>
    o2_cfg_split_edge P x m e z p /\ o2_cfg_split_trace P z p rows y n)
End

Theorem o2_cfg_split_trace_length:
  !rows P x m y n. o2_cfg_split_trace P x m rows y n ==>
    LENGTH rows + LENGTH (SND x).fn_blocks = LENGTH (SND y).fn_blocks
Proof
  Induct >- simp[o2_cfg_split_trace_def] >>
  PairCases >> simp[o2_cfg_split_trace_def, pairTheory.FORALL_PROD, o2_cfg_split_edge_def] >>
  rpt gen_tac >> strip_tac >>
  fs[o2_cfg_split_shape_def] >>
  drule insert_split_supply_block_count >> strip_tac >>
  first_x_assum drule >> simp[] >> decide_tac
QED

Theorem o2_cfg_flookup_on[local]:
  FINITE (keys : string set) ==>
  ?p. !l. FLOOKUP p l = if l IN keys then FLOOKUP (m : (string,bytes32) fmap) (back l) else NONE
Proof
  strip_tac >>
  qabbrev_tac `D = {l | back l IN FDOM m} INTER keys` >>
  `FINITE D` by simp[Abbr `D`, FINITE_INTER] >>
  qexists_tac `FUN_FMAP (\l. m ' (back l)) D` >>
  simp[FLOOKUP_FUN_FMAP, Abbr `D`, FLOOKUP_DEF] >>
  gen_tac >> Cases_on `l IN keys` >> simp[]
QED

Theorem o2_cfg_resolve_unique[local]:
  (!k. FLOOKUP p k = SOME a <=> k = l) ==> resolve_label_addr p a = SOME l
Proof
  strip_tac >>
  `{k | FLOOKUP p k = SOME a} = {l}` by simp[EXTENSION] >>
  simp[venomExecSemanticsTheory.resolve_label_addr_def, SING_DEF, CHOICE_SING]
QED

Theorem o2_cfg_intermediate_lookup[local]:
  FINITE (P : string set) /\ FINITE B /\ DISJOINT P A /\ DISJOINT P B /\
  INJ move A B /\ B = IMAGE move A ==>
  ?p. (!l. l IN P ==> FLOOKUP p l = FLOOKUP (m : (string,bytes32) fmap) l) /\
      (!l. l IN A ==> FLOOKUP p (move l) = FLOOKUP m l) /\
      (!l. l NOTIN (P UNION B) ==> FLOOKUP p l = NONE)
Proof
  strip_tac >>
  `FINITE (P UNION B)` by simp[] >>
  drule o2_cfg_flookup_on >>
  disch_then (qspecl_then [`m`,`\l. if l IN P then l else LINV move A l`] strip_assume_tac) >>
  qexists_tac `p` >> simp[] >>
  drule LINV_DEF >>
  fs[INJ_DEF, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

Theorem o2_cfg_intermediate_resolve[local]:
  DISJOINT P A /\ B = IMAGE move A /\
  (!l. l IN P ==> FLOOKUP p l = FLOOKUP m l) /\
  (!l. l IN A ==> FLOOKUP p (move l) = FLOOKUP m l) /\
  (!l. l NOTIN (P UNION B) ==> FLOOKUP p l = NONE) /\
  l IN A /\ resolve_label_addr m a = SOME l ==>
  resolve_label_addr p a = SOME (move l)
Proof
  strip_tac >> drule resolve_label_addr_some_unique >> strip_tac >>
  `FLOOKUP p (move l) = SOME a` by simp[] >>
  irule o2_cfg_resolve_unique >> gen_tac >> reverse eq_tac >- simp[] >>
  Cases_on `k IN P`
  >- (fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  Cases_on `k IN B` >-
    (`k IN IMAGE move A` by metis_tac[] >>
     qpat_x_assum `k IN IMAGE _ _` (strip_assume_tac o REWRITE_RULE [IN_IMAGE]) >>
     gvs[]) >>
  `FLOOKUP p k = NONE` by simp[] >> simp[]
QED

Theorem o2_cfg_maps_middle[local]:
  FINITE P /\ FINITE B /\ DISJOINT P A /\ DISJOINT P B /\
  INJ move A B /\ B = IMAGE move A /\
  o2_cfg_maps P A (next o move) m n ==>
  ?p. o2_cfg_maps P A move m p /\ o2_cfg_maps P B next p n
Proof
  strip_tac >> drule_all o2_cfg_intermediate_lookup >>
  disch_then (qspec_then `m` strip_assume_tac) >>
  `!l a. l IN A /\ resolve_label_addr m a = SOME l ==>
     resolve_label_addr p a = SOME (move l)` by
    (rpt strip_tac >> irule o2_cfg_intermediate_resolve >> qexistsl [`A`,`B`,`P`,`m`] >> simp[]) >>
  qexists_tac `p` >> fs[o2_cfg_maps_def] >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!l. l IN A ==> ?a. _`
        (drule_then strip_assume_tac) >> qexists_tac `a` >> simp[]) >>
  rpt strip_tac >> fs[IN_IMAGE] >>
  qpat_x_assum `!l. l IN A ==> ?a. _` (drule_then strip_assume_tac) >>
  qexists_tac `a` >> simp[]
QED

Theorem o2_cfg_target_domain[local]:
  o2_cfg_reads P s f ==>
  FINITE (o2_cfg_djmp_targets f) /\ DISJOINT P (o2_cfg_djmp_targets f)
Proof
  rewrite_tac[o2_cfg_reads_def] >> strip_tac >> `wf_function f` by fs[supply_norm_inv_def] >>
  drule o2_cfg_djmp_targets_labels >> strip_tac >> conj_tac
  >- metis_tac[SUBSET_FINITE_I, FINITE_LIST_TO_SET] >>
  fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF, IN_APP] >> metis_tac[]
QED

Theorem o2_cfg_annotate_trace[local]:
  !raw P s f m t g n.
    o2_cfg_raw_trace (s,f) raw (t,g) /\
    FINITE P /\ o2_cfg_reads P s f /\
    o2_cfg_maps P (o2_cfg_djmp_targets f)
      (relabel_label (FLAT (MAP (o2_cfg_split_relabels o FST) raw))) m n ==>
    ?rows. o2_cfg_split_trace P (s,f) m rows (t,g) n /\
           MAP (\(e,z,p). (e,z)) rows = raw
Proof
  Induct
  >- simp[o2_cfg_raw_trace_def, o2_cfg_split_trace_def] >>
  PairCases >> simp[o2_cfg_raw_trace_def, relabel_label_append] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `o2_cfg_split_shape (s,f) e (u,mid)` >>
  drule_all o2_cfg_split_shape_label_reads >>
  disch_then (fn th => assume_tac th >>
    strip_assume_tac (MATCH_MP o2_cfg_target_domain th)) >>
  qpat_assum `o2_cfg_reads P s f` (strip_assume_tac o MATCH_MP o2_cfg_target_domain) >>
  drule o2_cfg_split_targets >> strip_tac >>
  qabbrev_tac `next = relabel_label (FLAT (MAP (o2_cfg_split_relabels o FST) raw))` >>
  qabbrev_tac `move = relabel_label (o2_cfg_split_relabels e)` >>
  drule_all o2_cfg_maps_middle >> strip_tac >>
  `?rows. o2_cfg_split_trace P (u,mid) p rows (t,g) n /\
          MAP (\(e,z,p). (e,z)) rows = raw` by
    (first_x_assum irule >> fs[Abbr `next`]) >>
  qexists_tac `(e,(u,mid),p)::rows` >>
  fs[o2_cfg_split_trace_def, o2_cfg_split_edge_def, Abbr `move`]
QED

Definition o2_cfg_protected_def:
  o2_cfg_protected unit = "code_end" INSERT set (MAP (\ds. ds.ds_label) unit.cu_data_segment)
End

Theorem o2_cfg_protected_finite[simp]:
  FINITE (o2_cfg_protected unit)
Proof
  simp[o2_cfg_protected_def]
QED

Theorem o2_cfg_protected_member:
  o2_cfg_protected unit l <=>
    l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l
Proof
  CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [GSYM IN_APP])) >>
  simp[o2_cfg_protected_def, MEM_MAP] >> metis_tac[]
QED

Theorem o2_cfg_protected_inputs[local]:
  unit_data_refs_ok unit /\ MEM f unit.cu_context.ctx_functions /\ supply_norm_inv s f /\
  (!ds. MEM ds unit.cu_data_segment ==> MEM ds.ds_label s.irs_used_labels) ==>
  o2_cfg_reads (o2_cfg_protected unit) s f
Proof
  simp[o2_cfg_reads_def, o2_cfg_protected_member] >> strip_tac >>
  fs[unit_data_refs_ok_def, unit_label_namespace_def, MEM_MAP, MEM_FLAT] >>
  rpt strip_tac >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >> metis_tac[]
QED

Theorem o2_cfg_input_targets_listed[local]:
  unit_data_refs_ok unit /\ EVERY wf_function unit.cu_context.ctx_functions /\
  MEM f unit.cu_context.ctx_functions /\ l IN o2_cfg_djmp_targets f ==>
  ctx_djmp_listed unit.cu_context l
Proof
  simp[o2_cfg_djmp_targets_def, PULL_EXISTS] >> rpt strip_tac >>
  `!g i a rest. MEM g unit.cu_context.ctx_functions /\ MEM i (fn_insts g) /\
          i.inst_opcode = DJMP ==> i.inst_operands <> Label a :: rest` by
    metis_tac[unit_djmp_selector_nonlabel] >>
  drule_all ctx_djmp_listed_predecessors >> simp[] >> metis_tac[]
QED

Theorem o2_cfg_stage_targets_maps[local]:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  i < LENGTH unit.cu_context.ctx_functions /\
  labels_relabeled unit (FLAT relss) vs ws /\
  djmp_targets_resolve vs.vs_labels unit.cu_context /\
  djmp_targets_resolve ws.vs_labels ctx ==>
  o2_cfg_maps (o2_cfg_protected unit)
    (o2_cfg_djmp_targets (EL i unit.cu_context.ctx_functions))
    (relabel_label (EL i relss)) vs.vs_labels ws.vs_labels
Proof
  strip_tac >> simp[o2_cfg_maps_def] >> conj_tac
  >- (simp[o2_cfg_protected_def, MEM_MAP, DISJ_IMP_THM, FORALL_AND_THM, PULL_EXISTS] >>
      fs[labels_relabeled_def]) >>
  qx_gen_tac `l` >> strip_tac >>
  qabbrev_tac `f0 = EL i unit.cu_context.ctx_functions` >>
  `MEM f0 unit.cu_context.ctx_functions` by simp[Abbr `f0`, EL_MEM] >>
  `ctx_djmp_listed unit.cu_context l` by
    (drule_all o2_cfg_input_targets_listed >> simp[]) >>
  `ctx_djmp_listed ctx (relabel_label (FLAT relss) l)` by
    (drule_all cfg_norm_stage_step_djmp_listed >> simp[PULL_EXISTS] >> metis_tac[]) >>
  `MEM l (unit_data_label_refs unit)` by
    fs[unit_data_refs_ok_def, Excl "MEM_unit_data_label_refs"] >>
  `relabel_label (FLAT relss) l = relabel_label (EL i relss) l` by
    (`wf_function f0` by fs[EVERY_MEM] >>
     `MEM l (fn_labels f0)` by
       (drule o2_cfg_djmp_targets_labels >> simp[SUBSET_DEF]) >>
     `i < LENGTH ctx.ctx_functions` by fs[cfg_norm_stage_step_def] >>
     drule_all cfg_norm_stage_step_labels >> strip_tac >>
     irule cfg_norm_stage_step_relabel_owner >>
     qexistsl [`ctx`,`unit`] >> fs[Abbr `f0`]) >>
  fs[djmp_targets_resolve_def] >>
  qpat_x_assum `!l. ctx_djmp_listed unit.cu_context l ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `!l. ctx_djmp_listed ctx l ==> _` (drule_then strip_assume_tac) >>
  fs[labels_relabeled_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem o2_cfg_norm_stage_trace:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  i < LENGTH unit.cu_context.ctx_functions /\
  labels_relabeled unit (FLAT relss) vs ws /\
  djmp_targets_resolve vs.vs_labels unit.cu_context /\
  djmp_targets_resolve ws.vs_labels ctx ==>
  ?s t rows.
    let f = EL i unit.cu_context.ctx_functions in
    let g = EL i ctx.ctx_functions in
      o2_cfg_split_trace (o2_cfg_protected unit) (s,f) vs.vs_labels rows (t,g) ws.vs_labels /\
      FLAT (MAP (o2_cfg_split_relabels o FST) rows) = EL i relss /\
      LENGTH rows + LENGTH f.fn_blocks = LENGTH g.fn_blocks
Proof
  strip_tac >> drule_all o2_cfg_stage_targets_maps >> strip_tac >>
  qpat_x_assum `cfg_norm_stage_step unit relss ctx`
    (strip_assume_tac o REWRITE_RULE [cfg_norm_stage_step_def]) >>
  qpat_x_assum `!i. i < LENGTH unit.cu_context.ctx_functions ==> _`
    (qspec_then `i` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  simp[] >>
  `supply_norm_inv s (EL i unit.cu_context.ctx_functions)` by
    fs[supply_norm_inv_def, EVERY_EL] >>
  `o2_cfg_reads (o2_cfg_protected unit) s (EL i unit.cu_context.ctx_functions)` by
    (irule o2_cfg_protected_inputs >> simp[EL_MEM]) >>
  qpat_x_assum `cfg_norm_function_supply _ _ = _`
    (assume_tac o REWRITE_RULE [cfg_norm_function_supply_def]) >>
  drule_all o2_cfg_iter_raw_trace >> strip_tac >>
  rename1 `o2_cfg_raw_trace _ raw _` >>
  `FINITE (o2_cfg_protected unit)` by simp[] >>
  qpat_assum `EL i relss = _` (fn eq =>
    qpat_x_assum `o2_cfg_maps _ _ _ _ _` (assume_tac o REWRITE_RULE [eq])) >>
  drule_all o2_cfg_annotate_trace >> strip_tac >>
  qexistsl [`s`,`s'`,`rows`] >> simp[] >>
  conj_tac
  >- (qpat_x_assum `MAP _ rows = raw` (SUBST_ALL_TAC o SYM) >>
      simp[MAP_MAP_o, combinTheory.o_DEF, pairTheory.LAMBDA_PROD]) >>
  drule o2_cfg_split_trace_length >> simp[]
QED
