Theory loadElimReachedNormalize
Ancestors
  loadElimNormalizeHelpers loadElimNormalizeAvailability loadElimLastWriter
  loadElimAssignSemantics loadElimTemporalStability analysisSimProofsBase
  loadElimOccurrence loadElimReachableNormalize loadElimReachableSSA simplifyCfgLabelProps
  dfgDefs dfgAnalysisProps venomWf venomState venomInst venomExecProofs finite_map list
  loadElimCopyGraph loadElimKeyShapeInvariant passSharedDefs loadElimDefs
  basePtrProofs venomWfProps mem2varBlockSimHelpers

Theorem le_occ_available_assign_equality[local]:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  i.inst_opcode <> PHI /\ def_available_at fn bb (SOME i) v /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  di.inst_opcode = ASSIGN /\ di.inst_operands = [src] /\ di.inst_outputs = [v] ==>
  lookup_var v s = eval_operand src s
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  drule_all le_occ_available_last_writer >> strip_tac >>
  `MEM v di.inst_outputs` by simp[] >>
  drule_all le_occ_writer_static_unique >>
  namedCases_on `e` ["eb n k u t", "eb u t"] >> simp[] >> strip_tac
  >- (fs[le_occ_post_def] >>
      `step_inst k C di u = OK t` by fs[le_occ_valid_def] >>
      drule_all le_step_assign_result >> strip_tac >>
      Cases_on `src`
      >- gvs[eval_operand_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE]
      >- (rename1 `di.inst_operands = [Var x]` >>
          `lookup_var x s = lookup_var x t` by
            (rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
             ` (EL n eb.bb_instructions).inst_opcode = ASSIGN /\
               (EL n eb.bb_instructions).inst_operands = [Var x] /\
               (EL n eb.bb_instructions).inst_outputs = [v]` by simp[] >>
             drule_all le_occ_assign_source_lookup >> simp[]) >>
          gvs[eval_operand_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
          Cases_on `x = v` >> gvs[]) >>
      `eval_operand (Label s') t = eval_operand (Label s') s` by
        (rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
         drule le_occ_prefix_suffix_label >> simp[le_occ_post_def]) >>
      gvs[eval_operand_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  mp_tac (Q.SPEC `eb.bb_instructions` phi_prefix_all_phi) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `di` mp_tac) >> simp[]
QED

Theorem le_occ_available_chain_valid:
  !dfg visited op.
  dfg = dfg_build_function fn /\ wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
  le_chain_valid dfg visited op s
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      Cases_on `MEM v visited` >- gvs[Once le_chain_valid_def] >>
      Cases_on `FLOOKUP dfg.dfg_defs v` >- gvs[Once le_chain_valid_def] >>
      rename1 `FLOOKUP dfg.dfg_defs v = SOME di` >>
      reverse (Cases_on `di.inst_opcode = ASSIGN`)
      >- gvs[Once le_chain_valid_def] >>
      Cases_on `di.inst_operands` >- gvs[Once le_chain_valid_def] >>
      Cases_on `t` >> gvs[Once le_chain_valid_def] >>
      `dfg_get_def (dfg_build_function fn) v = SOME di` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM di db.bb_instructions` by
        (gvs[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
      `inst_wf di` by metis_tac[fn_inst_wf_def] >>
      `di.inst_outputs = [v]` by
        (fs[inst_wf_def] >> Cases_on `di.inst_outputs` >> gvs[] >>
         Cases_on `t` >> gvs[]) >>
      `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
      `fn_reachable fn db.bb_label` by
        (irule le_available_definition_reachable >> simp[] >>
         qexistsl_tac [`bb`, `di`, `SOME i`, `v`] >> simp[]) >>
      conj_tac
      >- (irule le_occ_available_assign_equality >> metis_tac[]) >>
      first_x_assum irule >> rpt strip_tac >> gvs[] >>
      `def_available_at fn db (SOME di) v'` by
        (irule le_reachable_ssa_ordinary_available >> simp[]) >>
      irule le_available_via_definition >> simp[] >>
      qexistsl [`db`, `di`, `v`] >> simp[])
  >- simp[le_chain_valid_def]
  >- simp[le_chain_valid_def]
QED

Theorem le_occ_available_normalize_eval:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
  eval_operand (normalize_operand (dfg_build_function fn) visited op) s =
  eval_operand op s
Proof
  strip_tac >> irule le_chain_valid_eval >>
  irule le_occ_available_chain_valid >> metis_tac[]
QED

Theorem le_frame_use_chain_valid:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  frame_reach C fn s0 i s /\ i.inst_opcode <> PHI /\ MEM op i.inst_operands ==>
  le_chain_valid (dfg_build_function fn) visited op s
Proof
  strip_tac >> drule_all le_occ_prefix_annotate >> strip_tac >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[lookup_block_MEM, EL_MEM] >>
  `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `!v. op = Var v ==> def_available_at fn bb (SOME i) v` by
    (rpt strip_tac >> irule le_reachable_ssa_ordinary_available >> metis_tac[]) >>
  metis_tac[le_occ_available_chain_valid]
QED

Theorem le_frame_use_normalize_eval:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  frame_reach C fn s0 i s /\ i.inst_opcode <> PHI /\ MEM op i.inst_operands ==>
  eval_operand (normalize_operand (dfg_build_function fn) visited op) s =
  eval_operand op s
Proof
  strip_tac >> irule le_chain_valid_eval >>
  irule le_frame_use_chain_valid >> metis_tac[]
QED

Triviality le_available_not_output:
  wf_function fn /\ ssa_form fn /\ MEM db fn.fn_blocks /\
  MEM di db.bb_instructions /\ def_available_at fn db (SOME di) w ==>
  ~MEM w di.inst_outputs
Proof
  simp[def_available_at_def] >> rpt strip_tac >>
  `def_inst = di` by metis_tac[ssa_form_output_unique] >>
  `def_bb = db` by metis_tac[wf_function_instruction_block] >>
  gvs[] >> `i = j` by metis_tac[wf_bb_EL_inj, arithmeticTheory.LESS_TRANS] >>
  decide_tac
QED

Triviality le_occ_available_copy_equality:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  i.inst_opcode <> PHI /\ def_available_at fn bb (SOME i) v /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\
  FLOOKUP graph.dfg_defs v = SOME copied /\ copied.inst_opcode = ASSIGN /\
  copied.inst_operands = [src] ==>
  lookup_var v s = eval_operand src s
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  fs[le_load_copy_graph_def] >> first_x_assum drule >> strip_tac
  >- (`dfg_get_def (dfg_build_function fn) v = SOME copied` by
        simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM copied db.bb_instructions` by
        (fs[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
      `inst_wf copied` by metis_tac[fn_inst_wf_def] >>
      `copied.inst_outputs = [v]` by
        (fs[inst_wf_def] >> Cases_on `copied.inst_outputs` >> gvs[] >>
         Cases_on `t` >> gvs[]) >>
      irule le_occ_available_assign_equality >> metis_tac[]) >>
  fs[mk_assign_inst_def] >>
  rename1 `MEM db fn.fn_blocks` >>
  qabbrev_tac `di = EL n db.bb_instructions` >>
  `MEM di db.bb_instructions` by simp[Abbr `di`, EL_MEM] >>
  `MEM v di.inst_outputs` by simp[] >>
  `fn_reachable fn db.bb_label` by metis_tac[le_available_definition_reachable] >>
  `di.inst_opcode <> PHI` by
    fs[le_configured_context_def, memory_config_def, storage_config_def,
       transient_config_def, dload_config_def, calldataload_config_def] >>
  drule_all le_occ_available_last_writer >> strip_tac >>
  drule_all le_occ_writer_static_unique >>
  namedCases_on `e` ["writer j k u t", "writer u t"] >> simp[] >> strip_tac
  >- (`MEM (StepOcc writer j k u t) es` by simp[] >>
      `lookup_var v t = eval_operand src u` by
        (qpat_x_assum `le_copy_graph_sound graph es` mp_tac >>
         PURE_REWRITE_TAC [le_copy_graph_sound_def] >>
         disch_then (qspecl_then [`writer`, `j`, `k`, `u`, `t`, `v`, `src`] mp_tac) >>
         simp[mk_assign_inst_def]) >>
      `writer = db` by
        (fs[le_occ_valid_def] >>
         metis_tac[lookup_block_MEM, EL_MEM, wf_function_instruction_block]) >>
      `j = n` by
        (fs[le_occ_valid_def, Abbr `di`] >> metis_tac[wf_bb_EL_inj]) >>
      qpat_x_assum `writer = db` SUBST_ALL_TAC >>
      qpat_x_assum `j = n` SUBST_ALL_TAC >>
      `step_inst k C di u = OK t` by fs[le_occ_valid_def, Abbr `di`] >>
      `eval_operand src u = eval_operand src t` by
        (Cases_on `src` >> simp[eval_operand_def, COND_RAND]
         >- (rename1 `lookup_var w u = lookup_var w t` >>
             `~MEM w di.inst_outputs` by metis_tac[le_available_not_output] >>
             metis_tac[step_inst_preserves_lookup]) >>
         metis_tac[step_inst_preserves_labels_always]) >>
      `eval_operand src t = eval_operand src s` by
        (Cases_on `src` >> simp[eval_operand_def]
         >- (rename1 `lookup_var w t = lookup_var w s` >>
             `def_available_at fn db (SOME di) w` by metis_tac[] >>
             `le_occ_prefix C fn s0 (pre ++ StepOcc db n k u t::suffix) i s` by
               metis_tac[] >>
             fs[Abbr `di`] >> drule_all le_occ_available_source_lookup >>
             simp[eval_operand_def]) >>
         `le_occ_prefix C fn s0 (pre ++ StepOcc db n k u t::suffix) i s` by
           metis_tac[] >>
         drule le_occ_prefix_suffix_label >> simp[le_occ_post_def, eval_operand_def]) >>
      fs[le_occ_post_def]) >>
  mp_tac (Q.SPEC `writer.bb_instructions` phi_prefix_all_phi) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `di` mp_tac) >> simp[]
QED

Theorem le_occ_available_copy_chain_valid:
  !graph visited op.
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\
  (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
  le_chain_valid graph visited op s
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      Cases_on `MEM v visited` >- gvs[Once le_chain_valid_def] >>
      Cases_on `FLOOKUP dfg.dfg_defs v` >- gvs[Once le_chain_valid_def] >>
      rename1 `FLOOKUP dfg.dfg_defs v = SOME copied` >>
      reverse (Cases_on `copied.inst_opcode = ASSIGN`)
      >- gvs[Once le_chain_valid_def] >>
      Cases_on `copied.inst_operands` >- gvs[Once le_chain_valid_def] >>
      Cases_on `t` >> gvs[Once le_chain_valid_def] >>
      conj_tac
      >- (irule le_occ_available_copy_equality >> metis_tac[]) >>
      first_x_assum irule >> rpt strip_tac >> gvs[] >>
      irule le_copy_graph_source_available >> metis_tac[])
  >- simp[le_chain_valid_def]
  >- simp[le_chain_valid_def]
QED

Theorem le_occ_operand_copy_normalize:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ i.inst_opcode <> PHI /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\ MEM op i.inst_operands ==>
  eval_operand (normalize_operand graph [] op) s = eval_operand op s
Proof
  strip_tac >>
  drule le_occ_prefix_active >> strip_tac >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label` by
    metis_tac[lookup_block_MEM, EL_MEM, optionTheory.SOME_11, le_occ_prefix_reachable] >>
  `le_chain_valid graph [] op s` by
    (irule le_occ_available_copy_chain_valid >> simp[] >>
     qexistsl [`C`, `bb`, `ctx`, `es`, `fn`, `i`, `s0`] >> simp[] >>
     rpt strip_tac >> gvs[] >> irule le_reachable_ssa_ordinary_available >> metis_tac[]) >>
  metis_tac[le_chain_valid_eval]
QED

Triviality le_step_available_operand:
  wf_function fn /\ le_reachable_ssa fn /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ step_inst fuel C i s = OK t /\
  (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
  eval_operand op t = eval_operand op s
Proof
  Cases_on `op` >> simp[eval_operand_def] >> strip_tac
  >- metis_tac[le_available_not_output, le_reachable_ssa_unique, step_inst_preserves_lookup] >>
  metis_tac[step_inst_preserves_labels_always]
QED

Theorem le_occ_available_copy_normalize_post:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\ step_inst fuel C i s = OK t /\
  (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
  eval_operand (normalize_operand graph visited op) t = eval_operand op t
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (drule le_occ_prefix_active >> strip_tac >>
     drule_all le_active_inst_lookup >> metis_tac[lookup_block_MEM, EL_MEM, optionTheory.SOME_11]) >>
  `le_chain_valid graph visited op s` by
    (irule le_occ_available_copy_chain_valid >> metis_tac[]) >>
  `!v. normalize_operand graph visited op = Var v ==> def_available_at fn bb (SOME i) v` by
    (rpt strip_tac >> irule le_copy_graph_normalize_available >> metis_tac[]) >>
  `eval_operand (normalize_operand graph visited op) t =
    eval_operand (normalize_operand graph visited op) s` by
    (irule le_step_available_operand >> metis_tac[]) >>
  `eval_operand op t = eval_operand op s` by
    (irule le_step_available_operand >> metis_tac[]) >>
  metis_tac[le_chain_valid_eval]
QED

Theorem le_occ_output_copy_normalize_post:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = i /\
  i.inst_opcode <> PHI /\ MEM v i.inst_outputs /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph (es ++ [StepOcc bb n fuel s t]) /\
  step_inst fuel C i s = OK t ==>
  eval_operand (normalize_operand graph [] (Var v)) t = lookup_var v t
Proof
  strip_tac >>
  Cases_on `FLOOKUP graph.dfg_defs v` >- simp[Once normalize_operand_def, eval_operand_def] >>
  rename1 `FLOOKUP graph.dfg_defs v = SOME copied` >>
  reverse (Cases_on `copied.inst_opcode = ASSIGN`)
  >- simp[Once normalize_operand_def, eval_operand_def] >>
  Cases_on `copied.inst_operands` >- simp[Once normalize_operand_def, eval_operand_def] >>
  Cases_on `t'` >> simp[Once normalize_operand_def, eval_operand_def] >>
  rename1 `copied.inst_operands = [src]` >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label` by
    metis_tac[lookup_block_MEM, EL_MEM, le_occ_prefix_reachable] >>
  `!w. src = Var w ==> def_available_at fn bb (SOME i) w` by
    (rpt strip_tac >> irule le_copy_graph_output_source_available >> metis_tac[]) >>
  `copied = mk_assign_inst i src /\ i.inst_outputs = [v]` by suspend "copied" >>
  `lookup_var v t = eval_operand src s` by
    (qpat_x_assum `le_copy_graph_sound _ _` mp_tac >>
     simp[le_copy_graph_sound_def] >> strip_tac >>
     first_x_assum (qspecl_then [`bb`, `n`, `fuel`, `s`, `t`, `v`, `src`] mp_tac) >>
     simp[]) >>
  `le_copy_graph_sound graph es` by
    (fs[le_copy_graph_sound_def] >> metis_tac[]) >>
  `eval_operand src t = eval_operand src s` by
    (irule le_step_available_operand >> metis_tac[]) >>
  `eval_operand (normalize_operand graph [v] src) t = eval_operand src t` by
    (irule le_occ_available_copy_normalize_post >> metis_tac[]) >>
  gvs[]
QED

Resume le_occ_output_copy_normalize_post[copied]:
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  qpat_x_assum `le_load_copy_graph _ _ _` mp_tac >>
  simp[le_load_copy_graph_def] >> strip_tac >>
  first_x_assum drule >> strip_tac
  >- (`dfg_get_def (dfg_build_function fn) v = SOME copied` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM copied db.bb_instructions` by
        (fs[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
      `copied = i` by metis_tac[ssa_form_output_unique] >>
      `inst_wf i` by metis_tac[fn_inst_wf_def] >>
      `i.inst_outputs = [v]` by
        (fs[inst_wf_def] >> Cases_on `i.inst_outputs` >> gvs[] >>
         Cases_on `t'` >> gvs[]) >>
      gvs[mk_assign_inst_def, instruction_component_equality]) >>
  `EL n' bb'.bb_instructions = i` by metis_tac[EL_MEM, ssa_form_output_unique, MEM] >>
  gvs[mk_assign_inst_def]
QED
Finalise le_occ_output_copy_normalize_post
