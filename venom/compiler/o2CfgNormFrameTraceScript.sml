(* Pull a finite memory observation back through each row of a split trace. *)
Theory o2CfgNormFrameTrace
Ancestors
  o2CfgNormChunks o2CfgNormFrameObservations o2CfgNormFramePrefix
  o2CfgNormOneSplit o2CfgNormShape cfgNormSupplySim o1PassLift
  contextCodegenRel venomExecSemantics venomExecProps list pair

Theorem o2_map_prefix_sim_rf[local]:
  wf_function f /\ fn_inst_wf f /\ o2_cfg_reads P sr f /\
  o2_cfg_maps P (o2_cfg_djmp_targets f) I m n /\
  o2_map_cut f m n s0 t0 /\ o2_frame_prefix oracle f t0 j t /\
  inst_mem_ranges j t <> [] /\ ~in_revert_forward f t ==>
  ?s. o2_frame_prefix oracle f s0 j s /\
      ~in_revert_forward f s /\ mem_corr j s j t
Proof
  strip_tac >> drule_all_then strip_assume_tac o2_map_frame_prefix_project >>
  qexists_tac `s` >> simp[] >>
  conj_tac >- fs[in_revert_forward_def] >>
  irule o2_frame_mem_same_inst >> simp[] >> qexists_tac `f` >> simp[]
QED

Theorem o2_split_prefix_sim_rf[local]:
  o2_cfg_split_edge P (sr,f) m e (tr,g) n /\ o2_split_cut f m e n s0 t0 /\
  o2_frame_prefix oracle g t0 j t /\ inst_mem_ranges j t <> [] /\
  ~in_revert_forward g t ==>
  ?i s. o2_frame_prefix oracle f s0 i s /\
        ~in_revert_forward f s /\ mem_corr i s j t
Proof
  strip_tac >>
  drule_all_then strip_assume_tac o2_split_frame_prefix_project
  >- (`MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
      `i = j` by metis_tac[o2_split_frame_mem_index] >>
      qpat_x_assum `i = j` SUBST_ALL_TAC >>
      qexistsl_tac [`j`, `s`] >> simp[] >> conj_tac
      >- (strip_tac >> drule_all o2_split_frame_revert_forward >> simp[]) >>
      irule o2_frame_mem_same_inst >> simp[] >> qexists_tac `f` >> simp[]) >>
  drule_all o2_forward_frame_no_ranges >> disch_then (qspec_then `t` mp_tac) >> simp[]
QED

Theorem o2_mem_corr_nonempty[local]:
  mem_corr i s j t /\ inst_mem_ranges j t <> [] ==> inst_mem_ranges i s <> []
Proof
  simp[mem_corr_def] >> metis_tac[]
QED

Theorem o2_cfg_trace_frame_prefix_sim_rf:
  !rows P x m y n oracle s0 t0 j t.
    o2_cfg_split_trace P x m rows y n /\
    wf_function (SND x) /\ fn_inst_wf (SND x) /\
    o2_trace_cut x m rows n s0 t0 /\
    o2_frame_prefix oracle (SND y) t0 j t /\ inst_mem_ranges j t <> [] /\
    ~in_revert_forward (SND y) t ==>
      ?i s. o2_frame_prefix oracle (SND x) s0 i s /\
            ~in_revert_forward (SND x) s /\ mem_corr i s j t
Proof
  Induct
  >- (simp[o2_cfg_split_trace_def, o2_trace_cut_def] >> rpt strip_tac >> gvs[] >>
      drule_all_then strip_assume_tac o2_map_prefix_sim_rf >> metis_tac[]) >>
  PairCases >> simp[o2_cfg_split_trace_def, o2_trace_cut_def, FORALL_PROD, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  `wf_function h2 /\ fn_inst_wf h2` by
    fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def, supply_norm_inv_def] >>
  first_x_assum (drule_then mp_tac) >> simp[] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  drule_all_then assume_tac o2_mem_corr_nonempty >>
  drule_all_then strip_assume_tac o2_split_prefix_sim_rf >>
  metis_tac[mem_corr_trans]
QED
