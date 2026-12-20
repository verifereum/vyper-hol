Theory o2CfgNormCorrectness
Ancestors
  o2DataLabelRefs
  o2CfgNormChunks o2CfgNormShape o2CfgNormFrameFuel o2DataLayout
  o2CfgNormFrameTrace o2CfgNormFramePrefix o2CfgNormCallOracle
  o1PassLift o1PassContract o1ContractCfgNorm venomInst venomState
  passSimulationDefs venomExecSemantics rich_list list option arithmetic

Overload o2_stage_bound[local] =
  ``\ctx. MAX_LIST (MAP (\fn. LENGTH fn.fn_blocks) ctx.ctx_functions)``

(* Lookups select the same position, even without a distinct-name premise. *)
Theorem o2_stage_lookup_rel[local]:
  cfg_norm_stage_step unit relss ctx /\
  (!i. i < LENGTH unit.cu_context.ctx_functions ==>
       P (EL i unit.cu_context.ctx_functions) (EL i ctx.ctx_functions)) ==>
  !name. OPTREL P (lookup_function name unit.cu_context.ctx_functions)
                  (lookup_function name ctx.ctx_functions)
Proof
  strip_tac >> drule_then assume_tac cfg_norm_stage_step_fn_names >>
  `LIST_REL (\f g. g.fn_name = f.fn_name /\ P f g)
     unit.cu_context.ctx_functions ctx.ctx_functions` by
    (fs[LIST_REL_EL_EQN, ctx_fn_names_def, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]) >>
  drule list_rel_lookup_function >> simp[] >> strip_tac >> gen_tac >>
  irule OPTREL_MONO >> qexists_tac `\f g. g.fn_name = f.fn_name /\ P f g` >> simp[]
QED

Theorem o2_stage_lookup_entry[local]:
  cfg_norm_stage_step unit relss ctx /\
  lookup_function name unit.cu_context.ctx_functions = SOME f ==>
  ?g. lookup_function name ctx.ctx_functions = SOME g /\
      fn_entry_label g = fn_entry_label f
Proof
  strip_tac >>
  `!i. i < LENGTH unit.cu_context.ctx_functions ==>
       fn_entry_label (EL i ctx.ctx_functions) =
       fn_entry_label (EL i unit.cu_context.ctx_functions)` by
    (fs[cfg_norm_stage_step_def] >> rpt strip_tac >>
     first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
     metis_tac[cfg_norm_function_supply_identity]) >>
  drule o2_stage_lookup_rel >> disch_then (qspec_then
    `\f g. fn_entry_label g = fn_entry_label f` mp_tac) >>
  simp[] >> disch_then (qspec_then `name` mp_tac) >> simp[OPTREL_SOME]
QED

Theorem o2_stage_index_chunk[local]:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  i < LENGTH unit.cu_context.ctx_functions /\
  labels_relabeled unit (FLAT relss) s t /\
  djmp_targets_resolve s.vs_labels unit.cu_context /\
  djmp_targets_resolve t.vs_labels ctx ==>
  ?cut. o2_fn_chunk_ok (2 ** o2_stage_bound ctx) (\f g. cut)
          s.vs_labels t.vs_labels (EL i unit.cu_context.ctx_functions)
          (EL i ctx.ctx_functions)
Proof
  strip_tac >> drule_all o2_cfg_norm_stage_trace >> simp[] >> strip_tac >>
  rename1 `o2_cfg_split_trace _ (sr,_) _ rows _ _` >>
  qexists_tac `o2_trace_cut (sr, EL i unit.cu_context.ctx_functions) s.vs_labels rows t.vs_labels` >>
  `i < LENGTH ctx.ctx_functions` by fs[cfg_norm_stage_step_def] >>
  `LENGTH (EL i ctx.ctx_functions).fn_blocks <= o2_stage_bound ctx` by
    (irule MAX_LIST_PROPERTY >> simp[MEM_MAP] >> metis_tac[EL_MEM]) >>
  drule o2_cfg_trace_fn_chunk_ok >> simp[] >> disch_then irule >>
  fs[EVERY_EL]
QED

(* Select one cut relation for each pair of function records. Its witness
   is needed only for pairs reached by a lookup. *)
Theorem o2_stage_pick_cut[local]:
  (?cut. o2_fn_chunk_ok M (\f g. cut) m n a b) ==>
  o2_fn_chunk_ok M
    (\f g. @cut. o2_fn_chunk_ok M (\x y. cut) m n f g) m n a b
Proof
  simp[o2_fn_chunk_ok_def] >> strip_tac >> SELECT_ELIM_TAC >> metis_tac[]
QED

Theorem o2_stage_ctx_chunk[local]:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  labels_relabeled unit (FLAT relss) s t /\
  djmp_targets_resolve s.vs_labels unit.cu_context /\
  djmp_targets_resolve t.vs_labels ctx ==>
  ?R. o2_ctx_chunk_ok (2 ** o2_stage_bound ctx) R unit.cu_context ctx
          s.vs_labels t.vs_labels
Proof
  strip_tac >> qabbrev_tac `M:num = 2 ** o2_stage_bound ctx` >>
  qabbrev_tac `P = \f g. ?cut. o2_fn_chunk_ok M (\x y. cut) s.vs_labels t.vs_labels f g` >>
  `!i. i < LENGTH unit.cu_context.ctx_functions ==>
       P (EL i unit.cu_context.ctx_functions) (EL i ctx.ctx_functions)` by
    (rpt strip_tac >> drule_all o2_stage_index_chunk >> simp[Abbr `P`, Abbr `M`]) >>
  drule_all o2_stage_lookup_rel >> strip_tac >>
  qexists_tac `\f g. @cut. o2_fn_chunk_ok M (\x y. cut) s.vs_labels t.vs_labels f g` >>
  simp[o2_ctx_chunk_ok_def] >> conj_tac >- simp[Abbr `M`] >>
  gen_tac >> irule OPTREL_MONO >> qexists_tac `P` >>
  simp[] >> simp[Abbr `P`, o2_stage_pick_cut]
QED

Theorem o2_lift_scaled_fuel_lower[local]:
  0 < M ==> M * k <= lift_fuel (\n. M * n) k
Proof
  strip_tac >>
  `!n. n <= M * n` by
    (gen_tac >> qspecl_then [`1`,`M`,`n`] mp_tac LESS_MONO_MULT >> simp[] >> decide_tac) >>
  Induct_on `k` >- simp[lift_fuel_def] >>
  simp[lift_fuel_def] >>
  qpat_x_assum `!n. n <= M * n` (qspec_then `k` mp_tac) >> decide_tac
QED

Theorem o2_stage_forward_fuel[local]:
  frame_result_rel r (result_with_labels m
    (run_blocks (2 ** o2_stage_bound ctx * k) ctx g t)) ==>
  frame_result_rel r (result_with_labels m (run_blocks (cfg_norm_fuel ctx k) ctx g t))
Proof
  strip_tac >> drule frame_result_rel_terminates >> strip_tac >>
  `!a. terminates (result_with_labels m a) ==> terminates a` by
    (Cases >> simp[result_with_labels_def, terminates_def]) >>
  `terminates (run_blocks (2 ** o2_stage_bound ctx * k) ctx g t)` by metis_tac[] >>
  `2 ** o2_stage_bound ctx * k <= cfg_norm_fuel ctx k` by
    (pure_rewrite_tac[cfg_norm_fuel_def] >> irule o2_lift_scaled_fuel_lower >> simp[]) >>
  drule_all run_blocks_terminates_mono >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC
QED

Theorem o2_stage_entry_cut[local]:
  o2_fn_chunk_ok M R s.vs_labels t.vs_labels f g /\ fn_entry_state f s /\
  labels_relabeled unit rels s t ==> R f g s t
Proof
  simp[o2_fn_chunk_ok_def] >> strip_tac >>
  `t = s with vs_labels := t.vs_labels` by fs[labels_relabeled_def] >>
  metis_tac[]
QED

Theorem o2_cfg_norm_stage_execution[local]:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions ==>
  ctx_relabel_bisim (cfg_norm_fuel ctx) unit (FLAT relss) ctx
Proof
  strip_tac >> drule_then assume_tac cfg_norm_stage_step_fn_names >>
  simp[ctx_relabel_bisim_def] >>
  rpt gen_tac >> strip_tac >> drule_all o2_stage_lookup_entry >> strip_tac >>
  qexists_tac `g` >> simp[] >> rpt gen_tac >> strip_tac >>
  drule_all o2_stage_ctx_chunk >> strip_tac >>
  drule_all o2_ctx_chunk_ok_pair >> strip_tac >>
  drule_all o2_stage_entry_cut >> strip_tac >>
  drule_all o2_ctx_chunk_frames >> strip_tac >> conj_tac
  >- (rpt strip_tac >> irule o2_stage_forward_fuel >> simp[]) >>
  rpt strip_tac >> qexists_tac `fuel'` >> simp[]
QED

Theorem cfg_norm_djmp_split_correct_thm:
  cfg_norm_djmp_split_correct
Proof
  simp[cfg_norm_djmp_split_correct_def] >> rpt gen_tac >> strip_tac >>
  drule_all cfg_norm_stage_step_preserves_function_wf >> strip_tac >>
  simp[] >> conj_tac >- metis_tac[o2_cfg_norm_stage_execution] >>
  conj_tac >- metis_tac[cfg_norm_stage_step_layout_pullback] >>
  conj_tac >- metis_tac[cfg_norm_stage_step_data_labels] >>
  metis_tac[cfg_norm_stage_step_data_refs]
QED

Theorem cfg_norm_stage_step_frame_sim_rf:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  i < LENGTH unit.cu_context.ctx_functions /\
  fn_entry_state (EL i unit.cu_context.ctx_functions) s0 /\
  labels_relabeled unit (FLAT relss) s0 t0 /\
  djmp_targets_resolve s0.vs_labels unit.cu_context /\
  djmp_targets_resolve t0.vs_labels ctx /\
  frame_reach ctx (EL i ctx.ctx_functions) t0 inst' t /\
  inst_mem_ranges inst' t <> [] /\
  ~in_revert_forward (EL i ctx.ctx_functions) t ==>
  ?inst s.
    frame_reach unit.cu_context (EL i unit.cu_context.ctx_functions) s0 inst s /\
    ~in_revert_forward (EL i unit.cu_context.ctx_functions) s /\
    mem_corr inst s inst' t
Proof
  strip_tac >>
  drule_all o2_cfg_norm_stage_trace >> simp[] >> strip_tac >>
  rename1 `o2_cfg_split_trace _ (sr,_) _ rows _ _` >>
  `o2_trace_cut (sr, EL i unit.cu_context.ctx_functions)
    s0.vs_labels rows t0.vs_labels s0 t0` by
    (drule_then strip_assume_tac o2_cfg_trace_entry >>
     fs[labels_relabeled_def] >> metis_tac[]) >>
  `wf_function (EL i unit.cu_context.ctx_functions) /\
   fn_inst_wf (EL i unit.cu_context.ctx_functions)` by fs[EVERY_EL] >>
  drule_then strip_assume_tac o2_frame_reach_to_prefix >>
  first_x_assum (qspec_then `k` assume_tac) >> fs[] >>
  drule o2_cfg_trace_frame_prefix_sim_rf >> simp[] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `o2_frame_prefix _ (EL i unit.cu_context.ctx_functions) s0 inst s` >>
  drule_all_then strip_assume_tac o2_stage_ctx_chunk >>
  `o2_oracle_agree (o2_real_oracle ctx t0.vs_labels k)
    (o2_real_oracle unit.cu_context s0.vs_labels k)` by
    (irule o2_ctx_chunk_reverse_oracle_agree >> metis_tac[]) >>
  qexistsl_tac [`inst`,`s`] >> simp[] >> metis_tac[o2_frame_prefix_to_reach]
QED
