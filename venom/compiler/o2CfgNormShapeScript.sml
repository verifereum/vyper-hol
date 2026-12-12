Theory o2CfgNormShape
Ancestors
  o2DataLayout o1ContractCfgNorm cfgNormSupplySim cfgNormDefs
  cfgNormSupplyProofs cfgNormSupplyScan irSupply
  venomCompilerTypes venomCompilerWf venomInst venomWf unitShapeDefs list string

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
