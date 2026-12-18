Theory loadElimFrozenLattice
Ancestors
  loadElimOccurrence loadElimKeyRead loadElimPaddedNoncall
  loadElimMemoryRel loadElimStructuralAvailability loadElimOccurrencePredecessor
  loadElimLatestRead loadElimBoundaryProvenance loadElimKeyShapeInvariant
  loadElimPhiCapture
  loadElimHomogeneousCurrentness loadElimStructuralCurrentness
  loadElimReachedSourceAgreement loadElimDefinitionCuts loadElimStaticGeneration
  loadElimAbsoluteKey loadElimSingletonCurrentness
  loadElimAssignSemantics loadElimCopyGraph loadElimReachedNormalize
  loadElimConfiguredGeneration loadElimKeyReadOperational
  loadElimGenerationSound loadElimLastWriter loadElimDefs
  cfgTransformProofs cfgTransform
  stateFrame venomExecProps venomExecProofs venomFnInstsProofs venomState venomWf venomWfProps
  memLocDefs list rich_list
  finite_map pred_set arithmetic

Definition le_key_address_at_def:
  (le_key_address_at site space (LK_Op op) s =
     OPTION_MAP w2n (eval_operand op s)) /\
  (le_key_address_at site space (LK_Loc ml) s =
     case (ml.ml_offset, ml.ml_size, ml.ml_alloca) of
       (SOME off, SOME sz, NONE) =>
         if sz = addr_space_word_scale space /\ off < dimword (:256)
         then SOME off else NONE
     | (SOME off, SOME sz, SOME (Allocation aid)) =>
         OPTION_BIND (site aid) (\p.
           let a = FST p + off in
           if sz = addr_space_word_scale space /\ a < dimword (:256)
           then SOME a else NONE)
     | _ => NONE)
End

Definition le_key_read_at_def:
  le_key_read_at site space key s =
    OPTION_BIND (le_key_address_at site space key s) (\a. le_read_address space a s)
End

Theorem le_key_read_at_allocas[simp]:
  le_key_read_at (FLOOKUP s.vs_allocas) space key s = le_key_read space key s
Proof
  `le_key_address_at (FLOOKUP s.vs_allocas) space key s = le_key_address space key s` by
    (Cases_on `key` >>
     simp[le_key_address_at_def, le_key_address_def, memloc_runtime_region_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
     gvs[AllCaseEqs(), arithmeticTheory.ADD_COMM]) >>
  simp[le_key_read_at_def, le_key_read_def] >>
  Cases_on `le_key_address space key s` >> simp[]
QED

Definition le_frozen_lattice_sound_def:
  le_frozen_lattice_sound C original fn sites space result s0 <=>
    (!h i s bb orig n key op.
      le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME [op] ==>
      ?w. le_key_read_at (sites h s) space key s = SOME w /\ eval_operand op s = SOME w) /\
    (!h i s bb orig n key vs pre join u p suffix.
      le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME vs /\ 1 < LENGTH vs /\
      h = pre ++ PhiOcc join u p :: suffix /\
      join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
      (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
      le_key_read_at (sites pre u) space key u = le_key_read_at (sites h s) space key s) /\
    (!h i s pre bb u p suffix pred key op.
      le_occ_prefix C fn s0 h i s /\
      h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
      u.vs_prev_bb = SOME pred /\
      FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key =
        SOME [op] ==>
      ?w. le_key_read_at (sites pre u) space key u = SOME w /\ eval_operand op u = SOME w)
End

Theorem le_frozen_point_key_var_source:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) bb.bb_label n))
    (LK_Op (Var v)) = SOME vs ==>
  MEM v (fn_all_vars fn)
Proof
  strip_tac >>
  qpat_assum `fn_reachable fn bb.bb_label` mp_tac >>
  pure_rewrite_tac[fn_reachable_def] >> strip_tac >>
  drule rtc_to_fn_path >> strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by metis_tac[le_analyze_accumulating_fixpoint] >>
  drule_at (Pat `FLOOKUP _ _ = SOME _`) le_static_path_presence_generation >>
  disch_then (qspec_then `path` mp_tac) >> impl_tac >- simp[] >>
  strip_tac
  >- (`MEM gb.bb_label path` by (asm_rewrite_tac[] >> irule EL_MEM >> decide_tac) >>
      `fn_reachable fn gb.bb_label` by
        (irule simplifyCfgDataflowTheory.entry_path_member_reachable >>
         qexistsl [`HD path`, `path`] >> simp[]) >>
      drule_all le_generator_key_variable_available >>
      simp[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]) >>
  `MEM inst bb.bb_instructions` by metis_tac[MEM_TAKE] >>
  drule_all le_generator_key_variable_available >>
  simp[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]
QED

Theorem le_frozen_visit_key_address:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  eval_operand addr s = SOME a /\
  ((i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
    key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i) \/
   (ctx.lctx_config.lc_store = SOME i.inst_opcode /\ i.inst_operands = [addr;value] /\
    key = load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i)) ==>
  le_key_address ctx.lctx_addr_space key s = SOME (w2n a)
Proof
  strip_tac >>
  `i.inst_opcode <> PHI /\ MEM addr i.inst_operands` by
    gvs[le_configured_context_def, memory_config_def, storage_config_def,
        transient_config_def, dload_config_def, calldataload_config_def] >>
  `eval_operand (normalize_operand graph [] addr) s = SOME a` by
    metis_tac[le_occ_operand_copy_normalize] >>
  qpat_x_assum `key = _` SUBST_ALL_TAC
  >- suspend "load" >>
  suspend "store"
QED

Resume le_frozen_visit_key_address[load]:
  drule_all le_configured_load_opcode >> strip_tac >>
  `load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i =
   load_get_read_key graph ctx.lctx_bp ctx.lctx_addr_space (normalize_operand graph []) i` by
    (irule le_empty_read_key_phi_sinks >> metis_tac[]) >>
  asm_rewrite_tac[] >> Cases_on `i.inst_opcode = DLOAD`
  >- (gvs[] >> irule le_dload_key_address >> simp[]) >>
  irule le_empty_read_key_address >> gvs[] >> metis_tac[]
QED

Resume le_frozen_visit_key_address[store]:
  drule_all le_configured_store_opcode >> strip_tac >>
  `load_get_write_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i =
   load_get_write_key graph ctx.lctx_bp ctx.lctx_addr_space (normalize_operand graph []) i` by
    (irule le_empty_write_key_phi_sinks >> metis_tac[]) >>
  asm_rewrite_tac[] >> irule le_empty_write_key_address >> metis_tac[]
QED
Finalise le_frozen_visit_key_address

Theorem le_frozen_visit_load_value:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ le_configured_context ctx /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. key = LK_Op (Var v) ==> v IN names) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  step_inst fuel C i s = OK t ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ t = update_var out w s
Proof
  strip_tac >> drule_all le_configured_load_opcode >> strip_tac >>
  `?a. eval_operand addr s = SOME a` by metis_tac[le_generating_load_address_exists] >>
  pop_assum strip_assume_tac >>
  `le_key_address ctx.lctx_addr_space key s = SOME (w2n a)` by
    (irule le_frozen_visit_key_address >> metis_tac[]) >>
  drule_all le_generating_load_state >> strip_tac >>
  qexists_tac `v` >> simp[le_key_read_def]
QED

Theorem le_frozen_lattice_sound_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_frozen_lattice_sound C fn fn (\h s aid. FLOOKUP s.vs_allocas aid)
    ctx.lctx_addr_space (load_analyze ctx fn) s0
Proof
  strip_tac >>
  simp[le_frozen_lattice_sound_def, SF ETA_ss] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[SF ETA_ss] >>
  qpat_x_assum `wf_function fn` (fn wf =>
    assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`]
      le_analyze_accumulating_fixpoint) wf) >> assume_tac wf)
  >- (drule_all le_occ_prefix_singleton_current_structural >> strip_tac >>
      drule_all le_occ_prefix_singleton_available_structural >> simp[])
  >- (rename1 `join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb` >>
      `find_join_block (cfg_analyze fn) {} s.vs_current_bb = join.bb_label` by simp[] >>
      `!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label` by metis_tac[] >>
      drule_all le_occ_latest_join_source_read >> simp[]) >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `prev.bb_label = t.vs_current_bb` by metis_tac[lookup_block_label] >>
  `FLOOKUP (unwrap_load_lattice
      (df_boundary NONE (load_analyze ctx fn) t.vs_current_bb)) key = SOME [op]` by fs[] >>
  drule_all le_occ_prefix_exit_singleton_value_structural >> simp[]
QED

Theorem le_padded_exec_key_read:
  padded_exec_equiv G s t /\
  (!v. key = LK_Op (Var v) ==> v NOTIN G) ==>
  le_key_read space key t = le_key_read space key s
Proof
  strip_tac >> irule le_key_read_transport >> reverse conj_tac
  >- (Cases_on `key`
      >- (rename1 `le_key_address space (LK_Op op) t = _` >>
          `eval_operand op t = eval_operand op s` by
            (irule le_padded_operand_agreement >> fs[padded_exec_equiv_def] >> metis_tac[]) >>
          simp[]) >>
      fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality,
         le_key_address_def, memloc_runtime_region_def]) >>
  rpt strip_tac >> Cases_on `space` >> simp[le_read_address_def]
  >- metis_tac[padded_exec_equiv_mload] >>
  fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality,
     sload_def, contract_storage_def, tload_def, contract_transient_def]
QED

Theorem le_frozen_aligned_homogeneous_current:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  vs <> [] /\ EVERY (\op. normalize_operand graph [] op = r) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand r s
Proof
  strip_tac >>
  `!bb n fuel u t. MEM (StepOcc bb n fuel u t) oes ==>
    le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_step_operands_valid] >>
  drule_all le_occ_prefix_homogeneous_generator_read >> strip_tac >>
  rename1 `le_transfer_generates ctx (EL n ob.bb_instructions) key op` >>
  qpat_x_assum `oes = _` SUBST_ALL_TAC >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[LIST_REL_SPLIT1, LIST_REL_CONS1, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `es = _` (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `es = live_pre ++ live_gen::live_suffix` >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  namedCases_on `live_gen` ["bb k f p q", "bb p q"] >>
  qpat_x_assum `le_frozen_occ_coordinates _ _ (StepOcc _ _ _ _ _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [le_frozen_occ_coordinates_def]) >>
  qpat_x_assum `padded_exec_equiv G (le_occ_post (StepOcc _ _ _ _ _)) _`
    (assume_tac o REWRITE_RULE [le_occ_post_def]) >>
  `MEM (EL n ob.bb_instructions) ob.bb_instructions` by simp[EL_MEM] >>
  `!v. key = LK_Op (Var v) ==> v NOTIN G` by suspend "key" >>
  `eval_operand op q = eval_operand op t` by suspend "value" >>
  `eval_operand (normalize_operand graph [] op) q = eval_operand op q` by suspend "copy" >>
  `le_key_read ctx.lctx_addr_space key s = le_key_read ctx.lctx_addr_space key os` by
    metis_tac[le_padded_exec_key_read] >>
  `eval_operand r s = eval_operand r q` by suspend "suffix" >>
  metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_current[key]:
  rpt strip_tac >> gvs[] >>
  `def_available_at original ob (SOME (EL n ob.bb_instructions)) v` by
    (irule le_generator_key_variable_available >> metis_tac[]) >>
  `MEM v (fn_all_vars original)` by
    (fs[def_available_at_def] >> metis_tac[inst_output_in_fn_all_vars]) >>
  fs[IN_DISJOINT] >> metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_current[value]:
  irule EQ_SYM >> irule (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >> simp[] >>
  rpt strip_tac >> fs[padded_exec_equiv_def, IN_DISJOINT] >>
  metis_tac[le_generating_var_source]
QED

Resume le_frozen_aligned_homogeneous_current[copy]:
  `MEM (StepOcc bb k f p q) (live_pre ++ StepOcc bb k f p q :: live_suffix)` by simp[] >>
  qpat_assum `!ob bb. MEM ob original.fn_blocks /\ _ ==> _`
    (qspecl_then [`ob`, `bb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!k. k < LENGTH ob.bb_instructions ==> _`
    (qspec_then `n` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  irule le_frozen_generator_copy_normalize_post >> metis_tac[]
QED

Resume le_frozen_aligned_homogeneous_current[suffix]:
  irule le_key_address_operand_injective >> qexists `ctx.lctx_addr_space` >>
  `!v. LK_Op r = LK_Op (Var v) ==> EVERY (\e. v NOTIN le_occ_writes e) live_suffix` by
    suspend "suffix_writes" >>
  `le_absolute_key ctx.lctx_addr_space (LK_Op r)` by simp[le_absolute_key_def] >>
  drule_all le_prefix_suffix_key_address >> simp[le_occ_post_def]
QED

Resume le_frozen_aligned_homogeneous_current[suffix_writes]:
  rpt gen_tac >> strip_tac >> fs[EVERY_EL, LIST_REL_EL_EQN] >>
  gen_tac >> strip_tac >> rename1 `j < LENGTH live_suffix` >>
  irule le_frozen_homogeneous_occ_value_no_write >>
  simp[] >>
  qexistsl [`ctx`, `EL j suffix`, `fn`, `graph`, `key`, `original`] >>
  metis_tac[]
QED
Finalise le_frozen_aligned_homogeneous_current

Theorem le_frozen_aligned_store_test_current:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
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
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv G (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv G os s /\ DISJOINT G (set (fn_all_vars original)) /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  i.inst_opcode <> PHI /\ MEM value i.inst_operands /\
  (!v. value = Var v ==> v IN names) /\
  (!v. MEM (Var v) vs ==> v IN names) /\
  vs <> [] /\ EVERY (\a. case (a,value) of
    (Var _,Var _) => normalize_operand live [] a = normalize_operand live [] value
    | _ => a = value) vs ==>
  le_key_read ctx.lctx_addr_space key s = eval_operand value s
Proof
  strip_tac >>
  `EVERY (\a. normalize_operand graph [] a = normalize_operand graph [] value) vs` by
    (irule le_copy_graph_phi_sink_store_test >> metis_tac[]) >>
  `eval_operand (normalize_operand graph [] value) s = eval_operand value s` by
    (irule le_occ_operand_copy_normalize >> metis_tac[]) >>
  qpat_x_assum `wf_function original` (fn wf =>
    assume_tac wf >> assume_tac (MATCH_MP (Q.INST [`ctx` |-> `ctx`]
      le_analyze_accumulating_fixpoint) wf)) >>
  drule_all le_frozen_aligned_homogeneous_current >> simp[]
QED

Theorem le_frozen_predecessor_phi_value:
  wf_function fn /\ fn_inst_wf fn /\ cfg_analyze fn = cfg_analyze original /\
  le_occ_prefix C fn s0 (pre ++ PhiOcc bb u p :: suffix) i s /\ pre <> [] /\
  le_frozen_lattice_sound C original fn sites space result s0 /\
  compute_phi_action visit_supply m (cfg_analyze original) result key lbl inst =
    SOME (pa,visit_supply') /\
  bb.bb_label = pa.pa_join_lbl ==>
  ?pred pairs v w.
    u.vs_prev_bb = SOME pred /\
    MEM pred (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl) /\
    pa.pa_phi_ops = mk_phi_ops_from_pairs pairs /\
    MAP FST pairs = cfg_preds_of (cfg_analyze original) pa.pa_join_lbl /\
    MEM (pred,v) pairs /\
    FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key = SOME [Var v] /\
    lookup_var v u = SOME w /\ le_key_read_at (sites pre u) space key u = SOME w
Proof
  strip_tac >>
  drule_all le_occ_prefix_phi_predecessor >> strip_tac >>
  `MEM prev.bb_label (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl)` by metis_tac[] >>
  drule_all le_compute_phi_action_selected >> strip_tac >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _` mp_tac >>
  simp[le_frozen_lattice_sound_def] >> strip_tac >>
  `?w. le_key_read_at (sites pre u) space key u = SOME w /\ eval_operand (Var v) u = SOME w` by
    (qpat_x_assum `!i s pre bb u p suffix pred key op. _ ==> _`
      (qspecl_then [`i`, `s`, `pre`, `bb`, `u`, `p`, `suffix`, `prev.bb_label`,
        `key`, `Var v`] mp_tac) >> simp[]) >>
  qexistsl [`pairs`, `w`] >> gvs[eval_operand_def]
QED

Theorem le_frozen_singleton_visit_sound:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  MEM bb fn.fn_blocks /\ lookup_block bb.bb_label original.fn_blocks = SOME orig /\
  n < LENGTH orig.bb_instructions /\ k < LENGTH bb.bb_instructions /\
  k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  i = EL k bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid)
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  le_occ_prefix C fn s0 es j s /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original) bb.bb_label n))
    key = SOME [op] ==>
  le_copy_graph_sound (dfg_add_defs graph [out] (mk_assign_inst i op)) es
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`,
    `j` |-> `j`, `s` |-> `s`, `s0` |-> `s0`] le_copy_graph_sound_add) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`b`, `idx`, `fuel`, `u`, `t`] >> strip_tac >>
  `le_occ_valid C fn (StepOcc b idx fuel u t)` by metis_tac[le_occ_prefix_member] >>
  fs[le_occ_valid_def] >>
  `b = bb` by
    (irule wf_function_instruction_block >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `idx = k` by
    (gvs[] >> metis_tac[mem2varBlockSimHelpersTheory.wf_bb_EL_inj, wf_function_def]) >>
  qpat_x_assum `b = bb` SUBST_ALL_TAC >>
  qpat_x_assum `idx = k` SUBST_ALL_TAC >>
  `?pre. le_occ_prefix C fn s0 pre i u /\ (!e. MEM e pre ==> MEM e es)` by
    metis_tac[loadElimSingletonAvailabilityTheory.le_occ_prefix_step_before] >>
  pop_assum strip_assume_tac >>
  `le_copy_graph_sound graph pre` by metis_tac[le_copy_graph_sound_subset] >>
  `u.vs_current_bb = bb.bb_label` by metis_tac[lookup_block_label] >>
  `!v. addr = Var v ==> v IN names` by
    (fs[SUBSET_DEF] >> metis_tac[inst_operand_var_in_fn_all_vars, MEM]) >>
  `!v. key = LK_Op (Var v) ==> v IN names` by suspend "key" >>
  `?w. le_key_read ctx.lctx_addr_space key u = SOME w /\ eval_operand op u = SOME w` by
    suspend "singleton" >>
  pop_assum strip_assume_tac >>
  `step_inst fuel C i u = OK t` by metis_tac[] >>
  drule_all le_frozen_visit_load_value >> strip_tac >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Resume le_frozen_singleton_visit_sound[key]:
  rpt strip_tac >>
  `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `fn_reachable original orig.bb_label` by
    (`orig.bb_label = bb.bb_label` by metis_tac[lookup_block_label] >>
     gvs[fn_reachable_def]) >>
  `MEM orig original.fn_blocks /\ orig.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM v (fn_all_vars original)` by
    (irule le_frozen_point_key_var_source >> simp[] >>
     qexistsl [`orig`, `ctx`, `n`, `[op]`] >>
     simp[] >> metis_tac[]) >>
  fs[SUBSET_DEF]
QED

Resume le_frozen_singleton_visit_sound[singleton]:
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`pre`, `i`, `u`, `bb`, `orig`, `n`, `key`, `op`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `u.vs_current_bb = bb.bb_label`
            (fn th => pure_rewrite_tac [th]) >> first_assum ACCEPT_TAC)
      >- metis_tac[] >>
      qpat_assum `u.vs_current_bb = bb.bb_label`
        (fn th => pure_rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  pure_rewrite_tac [le_key_read_at_allocas] >> disch_then ACCEPT_TAC
QED
Finalise le_frozen_singleton_visit_sound
