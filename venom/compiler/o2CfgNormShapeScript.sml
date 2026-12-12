Theory o2CfgNormShape
Ancestors
  o2DataLayout o2DataLayoutProofs o1ContractCfgNorm cfgNormSupplySim cfgNormDefs
  cfgNormSupplyProofs cfgNormSupplyScan cfgNormDjump cfgTransform irSupply
  venomCompilerTypes venomCompilerWf venomInst venomWf venomExecProofs
  unitShapeDefs o1PartialSchedule venomFnInstsProofs venomState list rich_list string pred_set
  venomFnScheduleRunnerProps sorting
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
