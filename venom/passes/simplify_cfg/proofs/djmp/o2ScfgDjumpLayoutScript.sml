Theory o2ScfgDjumpLayout
Ancestors
  o2ScfgDjumpStickyShape o2UnitShapeDefs simplifyCfgWffn
  o2DataLabelRefs o2DataLayout o2DataLayoutProofs o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessSteps simplifyCfgLabelProps
  simplifyCfgStruct simplifyCfgDefs o1PassContract venomPassDispatcher
  venomCompilerWf unitLabelMapIdentity venomInst venomWf list rich_list

Triviality djmp_listed_at_block:
  wf_function fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = DJMP /\
  inst.inst_operands = sel::ops /\ MEM (Label l) ops ==>
  ?d. djmp_lists fn d l
Proof
  rw[fn_insts_MEM] >>
  `ALL_DISTINCT (fn_labels fn) /\ bb_well_formed bb` by fs[wf_function_def] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
  `inst = LAST bb.bb_instructions` by
    (irule bb_well_formed_terminator_last >> simp[is_terminator_def]) >>
  `bb.bb_instructions <> []` by (strip_tac >> gvs[]) >>
  qexists `bb.bb_label` >> simp[djmp_lists_def] >> metis_tac[]
QED

Triviality djmp_listed_label_local:
  wf_function fn /\ djmp_lists fn d l ==> MEM l (fn_labels fn)
Proof
  rw[wf_function_def, fn_succs_closed_def] >>
  drule djmp_lists_successor >> metis_tac[]
QED

Triviality djmp_label_owner:
  !fns. ALL_DISTINCT (FLAT (MAP fn_labels fns)) /\
    MEM fn fns /\ MEM g fns /\ MEM l (fn_labels fn) /\ MEM l (fn_labels g) ==>
    fn = g
Proof
  Induct >> simp[ALL_DISTINCT_APPEND] >> rpt strip_tac >> gvs[] >>
  metis_tac[MEM_FLAT, MEM_MAP]
QED

Triviality relabel_absent_source:
  !rels. ~MEM l (MAP FST rels) ==> relabel_label rels l = l
Proof
  Induct >- simp[] >>
  Cases_on `h` >> simp[Once relabel_label_def] >>
  pure_rewrite_tac[GSYM relabel_label_def] >> simp[]
QED

Theorem simplify_cfg_resolved_relabel_sources:
  fn_pass_step rp (CFP_Simple VP_SimplifyCFG) observed s fn out /\
  wf_function fn /\ resolve_label_map out.fpo_label_map = SOME resolved ==>
  out.fpo_data_relabels = [] /\
  !l. MEM l (MAP FST resolved) ==>
      MEM l (fn_labels fn) /\ ~MEM l (fn_labels out.fpo_function)
Proof
  strip_tac >>
  drule resolve_label_map_sources >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule simplify_cfg_fn_with_labels_transition >> strip_tac >>
  fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
  Cases_on `simplify_cfg_fn_with_labels fn` >> gvs[] >>
  fs[label_map_transition_def, MEM_MAP, EVERY_MEM] >> metis_tac[]
QED

Theorem simplify_cfg_relabels_fix_foreign_djmp_target:
  fn_pass_step rp (CFP_Simple VP_SimplifyCFG) observed s fn out /\
  resolve_label_map out.fpo_label_map = SOME resolved /\
  unit_labels_wf unit /\
  MEM fn unit.cu_context.ctx_functions /\ MEM g unit.cu_context.ctx_functions /\
  wf_function fn /\ wf_function g /\ fn <> g /\ djmp_lists g d l ==>
  relabel_label (resolved ++ out.fpo_data_relabels) l = l
Proof
  strip_tac >> drule_all simplify_cfg_resolved_relabel_sources >> strip_tac >>
  drule_all djmp_listed_label_local >> strip_tac >>
  irule relabel_absent_source >> fs[unit_labels_wf_def, unit_label_namespace_def] >>
  metis_tac[djmp_label_owner]
QED

(* The local retention obligation is on the function that owns a table.
   Relabel entries of other functions need not be empty. *)
Theorem simplify_cfg_flat_relabels_fix_data_refs:
  unit_labels_wf unit /\
  LIST_REL
    (\fn (resolved, out).
      ?observed s.
        fn_pass_step rp (CFP_Simple VP_SimplifyCFG) observed s fn out /\
        resolve_label_map out.fpo_label_map = SOME resolved /\ wf_function fn /\
        (!d l. djmp_lists fn d l ==> MEM l (fn_labels out.fpo_function)))
    unit.cu_context.ctx_functions outputs /\
  (!l. MEM l (unit_data_label_refs unit) ==>
    ?fn d. MEM fn unit.cu_context.ctx_functions /\ reachable fn d /\ djmp_lists fn d l) ==>
  !l. MEM l (unit_data_label_refs unit) ==>
    relabel_label (FLAT (MAP (\(rs,out). rs ++ out.fpo_data_relabels) outputs)) l = l
Proof
  rpt strip_tac >>
  qpat_x_assum `!l. MEM l _ ==> _` drule >> strip_tac >>
  irule relabel_absent_source >> CCONTR_TAC >>
  fs[MEM_MAP, MEM_FLAT, pairTheory.EXISTS_PROD, PULL_EXISTS] >> gvs[MEM_APPEND] >>
  qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  strip_tac >>
  qpat_x_assum `MEM (_,_) outputs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `(rs,out) = EL n outputs` >>
  `n < LENGTH unit.cu_context.ctx_functions` by simp[] >>
  qpat_assum `(rs,out) = EL n outputs` (fn eq =>
    qpat_assum `!i. _ ==> _` (qspec_then `n` (fn imp =>
      qpat_assum `n < LENGTH unit.cu_context.ctx_functions` (fn lt =>
        strip_assume_tac (SIMP_RULE (srw_ss()) [GSYM eq] (MP imp lt)))))) >>
  rename1 `wf_function (EL n unit.cu_context.ctx_functions)` >>
  `MEM (EL n unit.cu_context.ctx_functions) unit.cu_context.ctx_functions` by
    simp[EL_MEM] >>
  `wf_function fn` by
    (qpat_x_assum `MEM fn unit.cu_context.ctx_functions`
       (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `fn = EL m _` >>
     qpat_x_assum `!i. _ ==> _` (qspec_then `m` mp_tac) >>
     simp[] >> Cases_on `EL m outputs` >> simp[] >> metis_tac[]) >>
  drule_all djmp_listed_label_local >> strip_tac >>
  drule_all simplify_cfg_resolved_relabel_sources >> strip_tac >> gvs[] >>
  `MEM l (MAP FST rs)` by (simp[MEM_MAP] >> qexists `(l,p_2)` >> simp[]) >>
  qpat_x_assum `!l. MEM l (MAP FST rs) ==> _` drule >> strip_tac >>
  `fn = EL n unit.cu_context.ctx_functions` by
    (fs[unit_labels_wf_def, unit_label_namespace_def] >> metis_tac[djmp_label_owner]) >>
  gvs[MEM_MAP] >> metis_tac[]
QED

Theorem simplify_cfg_listed_targets_resolve:
  EVERY wf_function source.ctx_functions /\
  (!fn d l. MEM fn source.ctx_functions /\ djmp_lists fn d l ==>
    ?g d'. MEM g target.ctx_functions /\ djmp_lists g d' l) /\
  djmp_targets_resolve labels target ==>
  djmp_targets_resolve labels source
Proof
  strip_tac >>
  `!l. ctx_djmp_listed source l ==> ctx_djmp_listed target l` by
    (rw[ctx_djmp_listed_def] >>
     `wf_function fn` by fs[EVERY_MEM] >>
     drule_all djmp_listed_at_block >> strip_tac >>
     qpat_x_assum `!fn d l. _ ==> _` drule_all >> strip_tac >>
     gvs[djmp_lists_def] >>
     rename1 `lookup_block _ g.fn_blocks = SOME target_bb` >>
     rename1 `(LAST target_bb.bb_instructions).inst_operands = selector::targets` >>
     qexistsl_tac [`g`, `LAST target_bb.bb_instructions`, `selector`, `targets`] >>
     simp[fn_insts_MEM] >> qexists `target_bb` >>
     qpat_assum `lookup_block _ g.fn_blocks = SOME target_bb`
       (assume_tac o MATCH_MP lookup_block_member_label) >>
     simp[LAST_MEM]) >>
  gvs[djmp_targets_resolve_def] >> metis_tac[]
QED

Theorem simplify_cfg_step_keeps_listed_target:
  fn_pass_step rp (CFP_Simple VP_SimplifyCFG) observed s fn out /\
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ scfg_djmp_inv F fn /\
  djmp_lists fn d l ==>
  ?d'. djmp_lists out.fpo_function d' l
Proof
  strip_tac >>
  drule_all simplify_cfg_keeps_listed_djmp_target >>
  fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
  Cases_on `simplify_cfg_fn_with_labels fn` >> gvs[]
QED

Overload o2_scfg_unit_steps[local] = Term `\rp source outputs.
  LIST_REL
    (\fn (resolved,out).
      ?observed s.
        fn_pass_step rp (CFP_Simple VP_SimplifyCFG) observed s fn out /\
        resolve_label_map out.fpo_label_map = SOME resolved /\
        wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
        EVERY o2_label_positions_ok (fn_insts fn) /\ scfg_djmp_inv F fn)
    source outputs`

Theorem o2_scfg_source_targets_resolve:
  o2_scfg_unit_steps rp source.ctx_functions outputs /\
  target.ctx_functions = MAP (\(rs,out). out.fpo_function) outputs /\
  djmp_targets_resolve labels target ==>
  djmp_targets_resolve labels source
Proof
  strip_tac >> irule simplify_cfg_listed_targets_resolve >>
  qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  strip_tac >> conj_tac
  >- (simp[EVERY_EL] >> rpt strip_tac >>
      first_x_assum (qspec_then `n` mp_tac) >>
      Cases_on `EL n outputs` >> simp[] >> metis_tac[]) >>
  qexists `target` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `MEM fn source.ctx_functions`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `!i. _ ==> _` (qspec_then `n` mp_tac) >>
  Cases_on `EL n outputs` >> simp[] >> strip_tac >>
  rename1 `EL n outputs = (rs,out)` >>
  `MEM out.fpo_function (MAP (\(rs,out). out.fpo_function) outputs)` by
    (simp[MEM_MAP] >> qexists `(rs,out)` >> simp[] >> metis_tac[EL_MEM]) >>
  qexists `out.fpo_function` >> simp[] >> metis_tac[simplify_cfg_step_keeps_listed_target]
QED

Theorem o2_scfg_flat_relabels_fix_data_refs:
  unit_labels_wf unit /\ o2_scfg_unit_steps rp unit.cu_context.ctx_functions outputs /\
  (!l. MEM l (unit_data_label_refs unit) ==>
    ?fn d. MEM fn unit.cu_context.ctx_functions /\ reachable fn d /\ djmp_lists fn d l) ==>
  !l. MEM l (unit_data_label_refs unit) ==>
    relabel_label (FLAT (MAP (\(rs,out). rs ++ out.fpo_data_relabels) outputs)) l = l
Proof
  strip_tac >> mp_tac simplify_cfg_flat_relabels_fix_data_refs >>
  asm_rewrite_tac[] >> impl_tac
  >- (qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
      first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
      Cases_on `EL n outputs` >> simp[] >>
      rpt strip_tac >> qexistsl [`observed`, `s`] >> simp[] >>
      rpt strip_tac >>
      `?d'. djmp_lists r.fpo_function d' l` by metis_tac[simplify_cfg_step_keeps_listed_target] >>
      `wf_function r.fpo_function` by
        (`wf_function (FST (simplify_cfg_fn_with_labels (EL n unit.cu_context.ctx_functions)))` by
           simp[simplify_cfg_fn_with_labels_def, simplify_cfg_iter_with_labels_wf] >>
         fs[fn_pass_step_def] >>
         Cases_on `simplify_cfg_fn_with_labels (EL n unit.cu_context.ctx_functions)` >> gvs[]) >>
      metis_tac[djmp_listed_label_local]) >> simp[NoAsms]
QED
