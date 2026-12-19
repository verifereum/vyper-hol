Theory loadElimNormalizedCuts
Ancestors
  loadElimSelectedGeneration loadElimDefinitionCuts loadElimNormalizeAvailability venomWfProps
  loadElimNormalizeHelpers loadElimTransferProvenance loadElimDefs loadElimConfiguredGeneration loadElimKeyShapeInvariant
  dfgDefs dfgAnalysisProps venomWf venomInst venomExecProofs
  simplifyCfgLabelProps simplifyCfgPhiRepair simplifyCfgWfssa simplifyCfgStruct simplifyCfgPhiSemantics
  finite_map list rich_list dfAnalyzeDefs cfgDefs simplifyCfgDataflow
  loadElimReachableSSA loadElimReachableNormalize loadElimCopyGraph

Theorem le_ssa_output_def:
  ssa_form fn /\ MEM gi (fn_insts fn) /\ MEM out gi.inst_outputs ==>
  dfg_get_def (dfg_build_function fn) out = SOME gi
Proof
  strip_tac >>
  drule_all dfg_build_function_defs_complete >> strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst' = gi` by
    (gvs[fn_insts_def, fn_insts_blocks_mem] >>
     metis_tac[ssa_form_output_unique]) >>
  gvs[]
QED

Theorem le_nonassign_output_normalize:
  ssa_form fn /\ MEM gi (fn_insts fn) /\ MEM out gi.inst_outputs /\
  gi.inst_opcode <> ASSIGN ==>
  normalize_operand (dfg_build_function fn) [] (Var out) = Var out
Proof
  strip_tac >> drule_all le_ssa_output_def >>
  simp[dfg_get_def_def] >> strip_tac >>
  simp[Once normalize_operand_def]
QED

Theorem le_nonassign_output_chain_valid:
  ssa_form fn /\ MEM gi (fn_insts fn) /\ MEM out gi.inst_outputs /\
  gi.inst_opcode <> ASSIGN ==>
  le_chain_valid (dfg_build_function fn) visited (Var out) s
Proof
  strip_tac >> drule_all le_ssa_output_def >>
  simp[dfg_get_def_def] >> strip_tac >>
  simp[Once le_chain_valid_def]
QED

Theorem le_normalized_generator_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  MEM gb fn.fn_blocks /\ MEM gi gb.bb_instructions /\
  fn_reachable fn gb.bb_label /\
  le_transfer_generates ctx gi key op /\
  normalize_operand ctx.lctx_dfg [] op = Var v ==>
  MEM v gi.inst_outputs \/ def_available_at fn gb (SOME gi) v
Proof
  strip_tac >>
  qpat_x_assum `le_transfer_generates _ _ _ _` mp_tac >>
  simp[le_transfer_generates_def] >> strip_tac
  >- (gvs[] >>
      `gi.inst_opcode <> ASSIGN` by
        (drule_all le_configured_load_opcode >> simp[] >> strip_tac >> gvs[]) >>
      `MEM gi (fn_insts fn)` by
        (simp[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
      `MEM out gi.inst_outputs` by simp[] >>
      `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
      drule_all le_nonassign_output_normalize >> strip_tac >> gvs[]) >>
  disj2_tac >>
  `gi.inst_opcode <> PHI` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def] >>
  irule le_reachable_normalize_ordinary_use_available >> metis_tac[MEM]
QED

Theorem le_ordinary_definition_normalized_cut:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  n < LENGTH bb.bb_instructions /\ MEM v (EL n bb.bb_instructions).inst_outputs /\
  (EL n bb.bb_instructions).inst_opcode <> PHI /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label n)) key = SOME vs ==>
  ~EVERY (\op. normalize_operand ctx.lctx_dfg [] op = Var v) vs
Proof
  strip_tac >> strip_tac >> `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  qpat_assum `fn_reachable fn bb.bb_label` mp_tac >>
  pure_rewrite_tac[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  drule_all is_fn_path_first_arrival >> strip_tac >>
  `fn_entry_label fn = SOME (HD (pre ++ [bb.bb_label]))` by metis_tac[] >>
  `n <= LENGTH bb.bb_instructions` by simp[] >>
  `MEM (EL n bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_member_generation >>
  disch_then (qspec_then `pre ++ [bb.bb_label]` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `op` assume_tac) >>
  `normalize_operand ctx.lctx_dfg [] op = Var v` by fs[EVERY_MEM] >>
  qpat_x_assum `MEM op vs /\ _` strip_assume_tac
  >- (`MEM gb.bb_label pre` by (gvs[EL_APPEND1] >> metis_tac[EL_MEM]) >>
      `fn_reachable fn gb.bb_label` by
        (irule entry_path_member_reachable >>
         qexistsl [`HD (pre ++ [bb.bb_label])`, `pre ++ [bb.bb_label]`] >>
         simp[]) >>
      drule_all le_normalized_generator_available >> strip_tac
      >- (drule_all le_first_arrival_no_earlier_output >> simp[EL_MEM]) >>
      drule_all le_first_arrival_no_earlier_available >> simp[EL_MEM]) >>
  `MEM inst bb.bb_instructions` by metis_tac[MEM_TAKE] >>
  drule_all le_normalized_generator_available >> strip_tac
  >- (drule_all le_before_definition_no_output >> simp[]) >>
  drule_all le_before_definition_no_available >> simp[]
QED

Theorem le_phi_definition_normalized_cut:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  MEM di bb.bb_instructions /\ di.inst_opcode = PHI /\ MEM v di.inst_outputs /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx fn) bb.bb_label 0)) key = SOME vs ==>
  ~EVERY (\op. normalize_operand ctx.lctx_dfg [] op = Var v) vs
Proof
  strip_tac >> strip_tac >> `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  qpat_assum `fn_reachable fn bb.bb_label` mp_tac >>
  pure_rewrite_tac[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  drule_all is_fn_path_first_arrival >> strip_tac >>
  `fn_entry_label fn = SOME (HD (pre ++ [bb.bb_label]))` by metis_tac[] >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_member_generation >>
  disch_then (qspec_then `pre ++ [bb.bb_label]` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `op` assume_tac) >>
  `normalize_operand ctx.lctx_dfg [] op = Var v` by fs[EVERY_MEM] >>
  qpat_x_assum `MEM op vs /\ _` strip_assume_tac
  >- (`MEM gb.bb_label pre` by (gvs[EL_APPEND1] >> metis_tac[EL_MEM]) >>
      `fn_reachable fn gb.bb_label` by
        (irule entry_path_member_reachable >>
         qexistsl [`HD (pre ++ [bb.bb_label])`, `pre ++ [bb.bb_label]`] >>
         simp[]) >>
      drule_all le_normalized_generator_available >> strip_tac
      >- (drule_all le_first_arrival_no_earlier_output >> simp[]) >>
      drule_all le_first_arrival_no_earlier_available >> simp[]) >>
  gvs[]
QED

Theorem le_frozen_generator_normalize_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_reachable_ssa original /\ le_configured_context ctx /\
  le_load_copy_graph ctx fn graph /\
  MEM ob original.fn_blocks /\ MEM oi ob.bb_instructions /\
  fn_reachable original ob.bb_label /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  i.inst_outputs = oi.inst_outputs /\
  (!u. def_available_at original ob (SOME oi) u ==>
       def_available_at fn bb (SOME i) u) /\
  le_transfer_generates ctx oi key op /\ normalize_operand graph [] op = Var v ==>
  MEM v i.inst_outputs \/ def_available_at fn bb (SOME i) v
Proof
  strip_tac >>
  qpat_x_assum `le_transfer_generates _ _ _ _` mp_tac >>
  simp[le_transfer_generates_def] >> strip_tac
  >- (gvs[] >>
      `MEM out i.inst_outputs` by simp[] >>
      `MEM v i.inst_outputs \/ def_available_at fn bb (SOME i) v` by
        (irule le_copy_graph_normalize_output_available >> metis_tac[]) >>
      gvs[]) >>
  disj2_tac >>
  `oi.inst_opcode <> PHI` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def] >>
  irule le_copy_graph_normalize_available >> simp[] >>
  qexistsl [`ctx`, `graph`, `op`, `[]`] >> simp[] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum irule >>
  irule le_reachable_ssa_ordinary_available >> simp[]
QED

Theorem le_frozen_definition_normalized_cut:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_labels original = fn_labels fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label original))
    (cfg_analyze original) original.fn_blocks) (cfg_analyze original).cfg_dfs_pre
    (load_analyze ctx original) /\
  MEM ob original.fn_blocks /\ MEM db fn.fn_blocks /\ ob.bb_label = db.bb_label /\
  fn_reachable original ob.bb_label /\
  n <= LENGTH ob.bb_instructions /\ d < LENGTH db.bb_instructions /\
  (!k. k < n ==> LENGTH db.bb_instructions - LENGTH ob.bb_instructions + k < d) /\
  MEM v (EL d db.bb_instructions).inst_outputs /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx original) ob.bb_label n)) key = SOME vs ==>
  ?op. MEM op vs /\ normalize_operand graph [] op <> Var v
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  `MEM (EL d db.bb_instructions) db.bb_instructions` by simp[EL_MEM] >>
  qpat_assum `fn_reachable original ob.bb_label` mp_tac >>
  pure_rewrite_tac[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  drule_all is_fn_path_first_arrival >> strip_tac >>
  `fn_entry_label original = SOME (HD (pre ++ [ob.bb_label]))` by metis_tac[] >>
  `is_fn_path fn (pre ++ [db.bb_label])` by
    (qpat_x_assum `ob.bb_label = db.bb_label` (assume_tac o SYM) >>
     irule is_fn_path_edge_mono >> qexists `original` >> simp[] >> metis_tac[]) >>
  `fn_entry_label fn = SOME (HD (pre ++ [db.bb_label]))` by metis_tac[] >>
  `!lbl. fn_reachable original lbl = fn_reachable fn lbl` by
    (qpat_assum `fn_cfg_edge original = fn_cfg_edge fn` (fn edge =>
       qpat_assum `fn_entry_label original = fn_entry_label fn` (fn entry =>
         pure_rewrite_tac[fn_reachable_def, edge, entry])) >> simp[]) >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_member_generation >>
  disch_then (qspec_then `pre ++ [ob.bb_label]` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `op` assume_tac) >>
  qexists `op` >> conj_tac >- metis_tac[] >> strip_tac >>
  `!gb bb k. MEM gb original.fn_blocks /\ MEM bb fn.fn_blocks /\
     gb.bb_label = bb.bb_label /\ fn_reachable original gb.bb_label /\
     fn_reachable fn bb.bb_label /\ k < LENGTH gb.bb_instructions /\
     le_transfer_generates ctx (EL k gb.bb_instructions) key op ==>
     LENGTH bb.bb_instructions - LENGTH gb.bb_instructions + k <
       LENGTH bb.bb_instructions /\
     (MEM v (EL (LENGTH bb.bb_instructions - LENGTH gb.bb_instructions + k)
        bb.bb_instructions).inst_outputs \/
      def_available_at fn bb
        (SOME (EL (LENGTH bb.bb_instructions - LENGTH gb.bb_instructions + k)
          bb.bb_instructions)) v)` by suspend "slot" >>
  qpat_x_assum `MEM op vs /\ _` strip_assume_tac
  >- suspend "earlier"
  >> suspend "same"
QED

Resume le_frozen_definition_normalized_cut[slot]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!ob bb. MEM ob original.fn_blocks /\ _ ==> _`
    (qspecl_then [`gb`, `bb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `LENGTH bb.bb_instructions - LENGTH gb.bb_instructions + k <
    LENGTH bb.bb_instructions` by decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule le_frozen_generator_normalize_available >> simp[EL_MEM] >>
  qexistsl [`ctx`, `graph`, `key`, `gb`, `EL k gb.bb_instructions`, `op`, `original`] >>
  simp[EL_MEM] >>
  qpat_x_assum `!k. k < LENGTH gb.bb_instructions ==> _`
    (qspec_then `k` mp_tac) >> simp[]
QED

Resume le_frozen_definition_normalized_cut[earlier]:
  `MEM gb.bb_label pre` by (gvs[EL_APPEND1] >> metis_tac[EL_MEM]) >>
  `fn_reachable original gb.bb_label` by
    (irule entry_path_member_reachable >>
     qexistsl [`HD (pre ++ [ob.bb_label])`, `pre ++ [ob.bb_label]`] >>
     simp[MEM_APPEND]) >>
  `MEM gb.bb_label (fn_labels original)` by
    (simp[NoAsms, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `MEM gb.bb_label (fn_labels fn)` by metis_tac[] >>
  `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = gb.bb_label` by
    (qpat_x_assum `MEM gb.bb_label (fn_labels fn)` mp_tac >>
     simp[NoAsms, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `fn_reachable fn bb.bb_label` by metis_tac[] >>
  `?k. k < LENGTH gb.bb_instructions /\ EL k gb.bb_instructions = inst` by
    metis_tac[MEM_EL] >>
  `MEM bb.bb_label pre /\ ~MEM db.bb_label pre` by metis_tac[] >>
  first_x_assum (qspecl_then [`gb`, `bb`, `k`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `MEM (EL (LENGTH bb.bb_instructions - LENGTH gb.bb_instructions + k)
    bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM]
  >- metis_tac[le_first_arrival_no_earlier_output] >>
  metis_tac[le_first_arrival_no_earlier_available]
QED

Resume le_frozen_definition_normalized_cut[same]:
  `?k. k < n /\ EL k ob.bb_instructions = inst` by
    (qpat_x_assum `MEM _ (TAKE n _)` mp_tac >>
     simp[MEM_EL, LENGTH_TAKE] >>
     disch_then (qx_choose_then `k` strip_assume_tac) >>
     qexists `k` >> gvs[EL_TAKE]) >>
  `k < LENGTH ob.bb_instructions` by decide_tac >>
  `fn_reachable fn db.bb_label` by metis_tac[] >>
  first_x_assum (qspecl_then [`ob`, `db`, `k`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `MEM (EL (LENGTH db.bb_instructions - LENGTH ob.bb_instructions + k)
      db.bb_instructions) (TAKE d db.bb_instructions)` by
    (simp[MEM_EL, LENGTH_TAKE] >>
     qexists `LENGTH db.bb_instructions - LENGTH ob.bb_instructions + k` >>
     simp[EL_TAKE]) >>
  metis_tac[le_before_definition_no_available, le_before_definition_no_output]
QED
Finalise le_frozen_definition_normalized_cut
