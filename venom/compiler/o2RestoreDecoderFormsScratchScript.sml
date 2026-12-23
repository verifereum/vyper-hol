Theory o2RestoreDecoderFormsScratch
Ancestors
  compileVyper compileUnit vyperTypeContract functionInlinerRestoreDiscipline
  o2LoweringNamesUsersScratch o2RestoreTypedChildScopeScratch
  simplifyCfgStaticInterface simplifyCfgDefs venomWf cfgTransform
  simplifyCfgMergePaths simplifyCfgBypassClosure simplifyCfgStruct
  venomPipelineRunner venomPassSchedule dretDesugarDefs irSupply
  venomInst list pred_set o1PassContract venomCompilerWf extendRestoreGeometry loweringCallBudgetHistory
  venomInstructionPositionProps venomFnInstsProofs venomExecProofs[qualified] relation
  dretDesugarProofs
  o1FnScheduleDecomp o1FnScheduleDecompHelpers o1ContractSimplifyCfgStep
  fnScheduleContextShape fnScheduleReplaceProps o1ContractSimplifyCfgSrcFrame
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPipelineRunnerProps
  unitLabelMapIdentity
  functionInlinerContract firstRepeatPhi

val universal_windows = ``
  \fn. !opening a mids closing r. extend_decode_window_ok fn opening a mids closing r
``;

(* The destination root walk in icf_assign_root_def follows only ASSIGN.
   A selected writer other than ASSIGN stays at the destination. The
   icf_is_alloca clause in ircf_try_forward_def and the ALLOCA opcode clause
   in ricf_try_forward_def then reject it. *)
val forward_safe_window = ``
  \fn opening a mids closing r.
    EVERY (\i. i.inst_opcode <> NOP /\
      (i.inst_opcode = MCOPY ==>
        !dst src size. i.inst_operands = [Var dst;src;size] ==>
          !writer. MEM writer (fn_insts fn) /\ MEM dst writer.inst_outputs ==>
            writer.inst_opcode <> ASSIGN /\ writer.inst_opcode <> ALLOCA))
      (inl_restore_interior opening a mids closing r)
``;

val witness_windows = ``
  \fn. !closing r.
    MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids v.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      inl_restore_confined fn opening a mids closing r /\
      (EL a opening.bb_instructions).inst_outputs = [v] /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) /\
      extend_decode_window_ok fn opening a mids closing r /\
      ^forward_safe_window fn opening a mids closing r
``;

Theorem forward_safe_window_image:
  ^forward_safe_window fn opening a mids closing r /\
  (!i. MEM i (inl_restore_interior op' a' mids' cl' r') /\
       MEM i.inst_opcode [NOP; MCOPY] ==>
       MEM i (inl_restore_interior opening a mids closing r)) /\
  (!writer. MEM writer (fn_insts out) /\
            MEM writer.inst_opcode [ASSIGN; ALLOCA] ==>
            MEM writer (fn_insts fn)) ==>
  ^forward_safe_window out op' a' mids' cl' r'
Proof
  simp_tac bool_ss [EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
  conj_tac
  >- (strip_tac >> `MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[MEM] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[MEM] >>
  metis_tac[MEM]
QED

val prune_input = ``
  \fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\
      extend_window_targets (LAST bb.bb_instructions) =
        get_successors (LAST bb.bb_instructions)) fn.fn_blocks
``;

val forwarding_pair = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
``;

val pre_inliner_runs = ``
  \rp raw st cfg st1 copied st2 src st3.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      raw st = SOME (cfg,st1) /\
    run_pipeline_stage rp ^forwarding_pair cfg st1 = SOME (copied,st2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      copied st2 = SOME (src,st3)
``;

Theorem lowered_unit_witness_decode_windows:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  EVERY wf_function unit.cu_context.ctx_functions ==>
  EVERY ^witness_windows unit.cu_context.ctx_functions
Proof
  cheat
QED

Theorem witness_decode_windows_prune:
  ^prune_input fn /\ ^witness_windows fn ==>
  ^witness_windows (remove_unreachable_blocks fn)
Proof
  BETA_TAC >> rpt strip_tac >>
  `MEM closing fn.fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`closing`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening a mids closing r` >>
  qabbrev_tac `kept = FILTER (\bb. fn_reachable fn bb.bb_label) mids` >>
  assume_tac (Q.INST [`v` |-> `v:string`] inl_restore_remove_unreachable_derived) >>
  qexistsl_tac [`opening`,`a`,`kept`,`v`] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- metis_tac[Abbr `kept`, inl_restore_remove_unreachable_window]
  >- (qpat_x_assum `inl_restore_confined fn _ _ _ _ _` mp_tac >>
      simp[functionInlinerRestoreContractTheory.inl_restore_confined_def, fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
      rpt strip_tac >>
      `MEM bb fn.fn_blocks /\ w IN pointer_derived_vars fn {v}` by
        metis_tac[remove_unreachable_blocks_member, SUBSET_DEF] >>
      `i = EL r closing.bb_instructions \/ MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[] >>
      fs[extend_restore_ok_def, LET_THM] >> metis_tac[Abbr `kept`, inl_restore_filtered_use])
  >- metis_tac[inl_restore_remove_unreachable_redefined, wf_function_def]
  >- metis_tac[Abbr `kept`, restore_decode_slices_prune] >>
  mp_tac (Q.INST [`op'` |-> `opening:basic_block`, `a'` |-> `a:num`, `mids'` |-> `kept:basic_block list`,
     `cl'` |-> `closing:basic_block`, `r'` |-> `r:num`, `out` |-> `remove_unreachable_blocks fn`]
     (BETA_RULE forward_safe_window_image)) >>
  asm_rewrite_tac[] >> impl_tac >- (conj_tac
    >- (mp_tac (Q.INST [`P` |-> `\bb. fn_reachable fn bb.bb_label`] inl_restore_interior_filter) >>
        simp[Abbr `kept`, SUBSET_DEF]) >>
    mp_tac (Q.INST [`fn` |-> `fn:ir_function`] inl_restore_remove_unreachable_insts) >> simp[SUBSET_DEF]) >> simp_tac bool_ss []
QED

val chain_writer_origin = ``
  \fn a b. !i. MEM i (fn_insts (scfg_chain fn a b)) /\ MEM i.inst_opcode [ASSIGN; ALLOCA] ==>
    MEM i (fn_insts fn)
``;

val interior_origin = ``
  \opening j mids closing r op' j' mids' cl' r' i.
    MEM i (inl_restore_interior op' j' mids' cl' r') /\ MEM i.inst_opcode [NOP; MCOPY] ==>
    MEM i (inl_restore_interior opening j mids closing r)
``;

val chain_interior_origin = ``
  \fn a b. !opening j mids closing r i.
    extend_restore_ok fn.fn_blocks opening j mids closing r ==>
    ^interior_origin opening j mids closing r
      (inl_restore_chain_block a b opening) (inl_restore_chain_index a b opening j)
      (inl_restore_chain_mids a b opening mids closing)
      (inl_restore_chain_block a b closing) (inl_restore_chain_index a b closing r) i
``;

val bypass_interior_origin = ``
  \fn a b. !opening j mids closing r i.
    extend_restore_ok fn.fn_blocks opening j mids closing r ==>
    ^interior_origin opening j mids closing r (scfg_bypass_block a b opening) j
      (MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids))
      (scfg_bypass_block a b closing) r i
``;

Triviality restore_chain_writer_origin:
  !fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks ==>
    ^chain_writer_origin fn a b
Proof
  BETA_TAC >> metis_tac[inl_restore_chain_forward_writer]
QED

Triviality restore_step_interior_origin:
  (!fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks ==>
    ^chain_interior_origin fn a b) /\
  (!fn a b out. scfg_bypass_hyp fn a b out /\ EVERY no_phis fn.fn_blocks ==>
    ^bypass_interior_origin fn a b)
Proof
  BETA_TAC >> metis_tac[inl_restore_chain_interior_origin, inl_restore_bypass_interior_origin]
QED

val forward_safe_image_for = Q.GENL [`fn`, `opening`, `a`, `mids`, `closing`, `r`,
    `out`, `op'`, `a'`, `mids'`, `cl'`, `r'`] (BETA_RULE forward_safe_window_image);

Triviality restore_step_witnesses:
  (!fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks ==>
    ^chain_writer_origin fn a b) /\
  ((!fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks ==>
     ^chain_interior_origin fn a b) /\
   (!fn a b out. scfg_bypass_hyp fn a b out /\ EVERY no_phis fn.fn_blocks ==>
     ^bypass_interior_origin fn a b)) ==>
  ((!fn a b. scfg_chain_hyp fn a b /\ EVERY no_phis fn.fn_blocks /\ ^witness_windows fn ==>
     ^witness_windows (scfg_chain fn a b)) /\
   (!fn a b out. scfg_bypass_hyp fn a b out /\ EVERY no_phis fn.fn_blocks /\ ^witness_windows fn ==>
     ^witness_windows out))
Proof
  BETA_TAC >> strip_tac >> conj_tac >> rpt strip_tac
  >- (drule_all_then strip_assume_tac inl_restore_chain_point_origin >>
      `(EL j src.bb_instructions).inst_opcode = SETFMP` by metis_tac[scfg_phi_image_opcode] >>
      qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`src`, `j`] mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      rename1 `extend_restore_ok fn.fn_blocks opening alloc mids src j` >>
      drule_all_then strip_assume_tac inl_restore_chain_decode_image >>
      qexistsl_tac [`inl_restore_chain_block a b opening`, `inl_restore_chain_index a b opening alloc`,
        `inl_restore_chain_mids a b opening mids src`, `v`] >>
      qpat_x_assum `closing = _` SUBST_ALL_TAC >> qpat_x_assum `r = _` SUBST_ALL_TAC >>
      asm_rewrite_tac[] >>
      mp_tac (Q.SPECL [`fn`, `opening`, `alloc`, `mids`, `src`, `j`,
        `scfg_chain fn a b`, `inl_restore_chain_block a b opening`, `inl_restore_chain_index a b opening alloc`,
        `inl_restore_chain_mids a b opening mids src`, `inl_restore_chain_block a b src`,
        `inl_restore_chain_index a b src j`] forward_safe_image_for) >> asm_rewrite_tac[] >> impl_tac >- (
        conj_tac >- metis_tac[inl_restore_chain_interior_origin] >>
        metis_tac[inl_restore_chain_forward_writer]) >> simp[]) >>
  drule_all_then strip_assume_tac inl_restore_bypass_setfmp_origin >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`src`, `r`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening j mids src r` >>
  qexistsl_tac [`scfg_bypass_block a b opening`, `j`,
    `MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids)`, `v`] >>
  qpat_x_assum `closing = _` SUBST_ALL_TAC >>
  rpt conj_tac
  >- metis_tac[inl_restore_bypass_window]
  >- metis_tac[inl_restore_bypass_confined]
  >- (`j < LENGTH opening.bb_instructions /\ MEM opening fn.fn_blocks /\
      (EL j opening.bb_instructions).inst_opcode = DALLOCA` by
      (qpat_assum `extend_restore_ok fn.fn_blocks opening j mids src r` mp_tac >>
       simp_tac bool_ss [extend_restore_ok_def, LET_THM] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
      metis_tac[inl_restore_bypass_anchors, MEM])
  >- metis_tac[inl_restore_bypass_redefined, inl_restore_bypass_derived]
  >- metis_tac[restore_decode_slices_bypass] >>
  mp_tac (Q.SPECL [`fn`, `opening`, `j`, `mids`, `src`, `r`,
    `out`, `scfg_bypass_block a b opening`, `j`,
    `MAP (scfg_bypass_block a b) (FILTER (\bb. bb.bb_label <> b.bb_label) mids)`,
    `scfg_bypass_block a b src`, `r`] forward_safe_image_for) >>
  asm_rewrite_tac[] >> impl_tac >- (
    conj_tac >- metis_tac[inl_restore_bypass_interior_origin] >>
    metis_tac[inl_restore_bypass_forward_writer]) >> simp[]
QED

Theorem witness_decode_windows_simplify_cfg:
  scfg_static fn /\ EVERY no_phis fn.fn_blocks /\ ^witness_windows fn ==>
  ^witness_windows (simplify_cfg_fn fn)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `^witness_windows`] scfg_preserves_no_phi_property) >>
  BETA_TAC >> impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> irule (BETA_RULE witness_decode_windows_prune) >> simp[]) >>
      strip_assume_tac (BETA_RULE
        (MATCH_MP restore_step_witnesses (CONJ restore_chain_writer_origin restore_step_interior_origin))) >>
      asm_rewrite_tac[]) >>
  simp_tac bool_ss []
QED

Theorem run_simplify_cfg_writeback_context:
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
    name unit s = SOME (out,s') /\
  o1_ctx_shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_inst_ok s ==>
  ?fn. lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\
    out.cu_context = unit.cu_context with ctx_functions :=
      replace_fn name (simplify_cfg_fn fn) unit.cu_context.ctx_functions /\
    unit_labels_wf out /\ ir_supply_inst_ok s'
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\k:num fn:ir_function. T`, `rpolicy` |-> `rp`,
    `passes` |-> `[CFP_Simple VP_SimplifyCFG]`, `name` |-> `name`,
    `unit` |-> `unit`, `unit'` |-> `out`, `s` |-> `s`, `s'` |-> `s'`]
    run_configured_fn_passes_decomp) >>
  impl_tac >- (mp_tac (Q.INST [`rpolicy` |-> `rp`] simplify_cfg_step_contract) >>
    simp[rows_step_contracts_from_def, rows_step_contract_def, o1_step_contract_def]) >>
  simp[fn_chain_def] >> rpt strip_tac >>
  qexists_tac `fn` >> simp[] >>
  fs[fn_pass_step_def] >>
  Cases_on `simplify_cfg_fn_with_labels fn` >> gvs[simplify_cfg_fn_def]
QED

val scfg_decoder_input = ``
  \fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks /\ ^witness_windows fn
``;

Triviality run_simplify_cfg_one_witness:
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
    name unit s = SOME (out,s') /\
  o1_ctx_shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_inst_ok s /\ EVERY ^scfg_decoder_input unit.cu_context.ctx_functions ==>
  o1_ctx_shape out.cu_context /\ ALL_DISTINCT (unit_label_namespace out) /\
  ir_supply_inst_ok s' /\ EVERY ^scfg_decoder_input out.cu_context.ctx_functions
Proof
  strip_tac >> drule_all_then strip_assume_tac run_simplify_cfg_writeback_context >>
  drule lookup_unique_function_member >> strip_tac >>
  qabbrev_tac `g = simplify_cfg_fn fn` >>
  `g.fn_name = name` by
    (simp[Abbr `g`] >> metis_tac[simplifyCfgLabelPropsTheory.simplify_cfg_fn_metadata,
      fn_identity_metadata_eq_def]) >>
  `o1_fn_shape unit.cu_context g` by
    (simp[Abbr `g`, simplify_cfg_fn_def] >> irule simplify_cfg_o1_fn_shape >>
     fs[o1_ctx_shape_def, EVERY_MEM]) >>
  `^scfg_decoder_input fn` by
    (qpat_assum `EVERY _ unit.cu_context.ctx_functions`
       (mp_tac o Q.SPEC `fn` o ONCE_REWRITE_RULE [EVERY_MEM]) >>
     asm_simp_tac bool_ss []) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  `^scfg_decoder_input g` by
    (simp_tac bool_ss [Abbr `g`] >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`] witness_decode_windows_simplify_cfg)) >>
     mp_tac (Q.SPECL [`LENGTH fn.fn_blocks`,`fn`] scfg_function_trace_iter) >>
     simp_tac bool_ss [GSYM simplify_cfg_fn_with_labels_def, simplify_cfg_fn_with_labels_fst] >>
     asm_simp_tac bool_ss []) >>
  `ctx_inst_ids_distinct out.cu_context` by
    (qpat_assum `run_configured_fn_passes _ _ _ _ _ _ = _` mp_tac >>
     pure_rewrite_tac[run_configured_fn_passes_def] >> strip_tac >>
     gvs[AllCaseEqs(), unit_global_inst_ids_distinct_def]) >>
  `ctx_fn_names out.cu_context = ctx_fn_names unit.cu_context /\
   out.cu_context.ctx_entry = unit.cu_context.ctx_entry` by
    simp[replace_fn_def, ctx_fn_names_MAP_replace] >>
  `ctx_wf out.cu_context` by
    (asm_rewrite_tac[replace_fn_def] >> irule ctx_wf_MAP_replace >> fs[o1_ctx_shape_def]) >>
  `EVERY (o1_fn_shape unit.cu_context) out.cu_context.ctx_functions` by
    (asm_rewrite_tac[replace_fn_def] >>
     simp_tac (srw_ss()) [EVERY_MAP, combinTheory.o_DEF] >>
     simp_tac bool_ss [EVERY_MEM] >>
     qx_gen_tac `h` >> strip_tac >> Cases_on `h.fn_name = name` >>
     fs[o1_ctx_shape_def, EVERY_MEM]) >>
  `EVERY (o1_fn_shape out.cu_context) out.cu_context.ctx_functions` by
    (simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `h` >> strip_tac >>
     qpat_assum `EVERY (o1_fn_shape unit.cu_context) _`
       (mp_tac o Q.SPEC `h` o REWRITE_RULE [EVERY_MEM]) >>
     mp_tac (SIMP_RULE std_ss [o2PassContractTheory.o1_fn_shape_at_def]
       (Q.INST [`shape` |-> `ShapeO1`, `ctx'` |-> `out.cu_context`,
         `ctx` |-> `unit.cu_context`, `fn` |-> `h`] o1_fn_shape_at_ctx_eq)) >>
     asm_simp_tac bool_ss []) >>
  `ALL_DISTINCT (unit_label_namespace out)` by fs[unit_labels_wf_def] >>
  asm_simp_tac bool_ss [o1_ctx_shape_def] >>
  asm_rewrite_tac[replace_fn_def] >>
  simp_tac (srw_ss()) [EVERY_MAP, combinTheory.o_DEF] >>
  once_rewrite_tac[EVERY_MEM] >>
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `scfg_static g /\ _` strip_assume_tac >>
  qx_gen_tac `h` >> strip_tac >> Cases_on `h.fn_name = name` >>
  asm_simp_tac bool_ss [] >>
  qpat_assum `EVERY _ unit.cu_context.ctx_functions`
    (mp_tac o Q.SPEC `h` o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  asm_simp_tac bool_ss []
QED

Theorem run_simplify_cfg_schedule_witness:
  !names unit s out s'.
    run_named_fn_schedules execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
      names unit s = SOME (out,s') /\
    o1_ctx_shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
    ir_supply_inst_ok s /\ EVERY ^scfg_decoder_input unit.cu_context.ctx_functions ==>
    EVERY ^witness_windows out.cu_context.ctx_functions
Proof
  Induct >- (simp[run_named_fn_schedules_def, EVERY_MEM] >> metis_tac[]) >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  drule_all run_simplify_cfg_one_witness >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

val internal_return_forwarding_function_text = ``
  !base fn observed s result.
    unit_with_current_fn base fn = SOME observed /\
    execute_configured_fn_pass rp (CFP_Simple VP_InternalReturnCopyForwarding)
      observed s fn = SOME result /\
    wf_function fn /\ ^witness_windows fn ==>
    wf_function result.fpo_function /\ ^witness_windows result.fpo_function
``;

val readonly_invoke_forwarding_function_text = ``
  !base fn observed s result.
    unit_with_current_fn base fn = SOME observed /\
    execute_configured_fn_pass rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding)
      observed s fn = SOME result /\
    wf_function fn /\ ^witness_windows fn ==>
    wf_function result.fpo_function /\ ^witness_windows result.fpo_function
``;

val forwarding_pair = ``
  [CFP_Simple VP_InternalReturnCopyForwarding;
   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
``;

Triviality forwarding_every_replace:
  EVERY P fns /\ P fn ==>
  EVERY P (MAP (\f. if f.fn_name = name then fn else f) fns)
Proof
  simp[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >> rw[]
QED

Triviality forwarding_observed_windows:
  unit_with_current_fn unit fn = SOME observed /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions /\
  wf_function fn /\ ^witness_windows fn ==>
  EVERY wf_function observed.cu_context.ctx_functions /\
  EVERY ^witness_windows observed.cu_context.ctx_functions
Proof
  strip_tac >> drule unit_with_current_fn_MAP >>
  simp[] >> strip_tac >> gvs[] >>
  conj_tac >- (irule forwarding_every_replace >> asm_rewrite_tac[]) >>
  irule (BETA_RULE (Q.INST [`P` |-> `^witness_windows`] forwarding_every_replace)) >>
  asm_rewrite_tac[]
QED

Triviality forwarding_pair_output_label_maps:
  MEM pass ^forwarding_pair /\
  execute_configured_fn_pass rp pass observed s fn = SOME result ==>
  result.fpo_label_map = []
Proof
  simp[] >> strip_tac >>
  gvs[venomPassDispatcherTheory.execute_configured_fn_pass_def,
      venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()]
QED

Triviality forwarding_fold_windows:
  ^internal_return_forwarding_function_text /\
  ^readonly_invoke_forwarding_function_text /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions /\
  wf_function fn /\ ^witness_windows fn /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp ^forwarding_pair
    unit s fn [] [] = SOME (fn',labels,relabels,s') ==>
  wf_function fn' /\ ^witness_windows fn' /\ labels = []
Proof
  simp[run_configured_fn_pass_fold_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  `!f ob. unit_with_current_fn unit f = SOME ob /\ wf_function f /\
     ^witness_windows f ==> EVERY wf_function ob.cu_context.ctx_functions /\
     EVERY ^witness_windows ob.cu_context.ctx_functions` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >>
     MATCH_MP_TAC (BETA_RULE (Q.INST [`fn` |-> `f`, `unit` |-> `unit`]
       forwarding_observed_windows)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!f ob. unit_with_current_fn unit f = SOME ob /\ _ ==> _`
    (qspecl_then [`fn`,`observed`] mp_tac o BETA_RULE) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `wf_function out.fpo_function /\ ^witness_windows out.fpo_function` by
    (BETA_TAC >>
     qpat_assum `!b f ob s r. _ /\ execute_configured_fn_pass _
         (CFP_Simple VP_InternalReturnCopyForwarding) _ _ _ = _ /\ _ ==> _`
       (qspecl_then [`unit`,`fn`,`observed`,`s`,`out`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  qpat_assum `!f ob. unit_with_current_fn unit f = SOME ob /\ _ ==> _`
    (qspecl_then [`out.fpo_function`,`observed'`] mp_tac o BETA_RULE) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!b f ob s r. _ /\ execute_configured_fn_pass _
         (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) _ _ _ = _ /\ _ ==> _`
    (qspecl_then [`unit`,`out.fpo_function`,`observed'`,`out.fpo_supply`,`out'`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  asm_rewrite_tac[] >> conj_tac >> irule forwarding_pair_output_label_maps >>
  simp[] >> metis_tac[]
QED

Triviality forwarding_one_windows:
  ^internal_return_forwarding_function_text /\
  ^readonly_invoke_forwarding_function_text /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp ^forwarding_pair
    name unit s = SOME (out,s') ==>
  EVERY wf_function out.cu_context.ctx_functions /\
  EVERY ^witness_windows out.cu_context.ctx_functions
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `wf_function fn /\ ^witness_windows fn` by fs[EVERY_MEM] >>
  drule_all forwarding_fold_windows >> strip_tac >> gvs[] >>
  drule apply_unit_label_map_context >> simp[] >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  gvs[apply_unit_data_relabels_context] >>
  conj_tac >- (irule forwarding_every_replace >> asm_rewrite_tac[]) >>
  irule (BETA_RULE (Q.INST [`P` |-> `^witness_windows`] forwarding_every_replace)) >>
  asm_rewrite_tac[]
QED

Theorem witness_decode_windows_forwarding_pair:
  ^internal_return_forwarding_function_text /\
  ^readonly_invoke_forwarding_function_text /\
  run_named_fn_schedules execute_configured_fn_pass rp ^forwarding_pair
    (ctx_fn_names unit.cu_context) unit supply = SOME (out,supply') /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions ==>
  EVERY ^witness_windows out.cu_context.ctx_functions
Proof
  strip_tac >>
  `!names unit supply out supply'.
    run_named_fn_schedules execute_configured_fn_pass rp ^forwarding_pair
      names unit supply = SOME (out,supply') /\
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY ^witness_windows unit.cu_context.ctx_functions ==>
    EVERY wf_function out.cu_context.ctx_functions /\
    EVERY ^witness_windows out.cu_context.ctx_functions` suffices_by metis_tac[] >>
  Induct >- simp[run_named_fn_schedules_def] >>
  rpt gen_tac >> strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  drule_all forwarding_one_windows >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem witness_decode_windows_dret:
  no_dret fn /\
  dret_desugar_function target supply fn = SOME (fn',supply') /\
  ^witness_windows fn ==> ^witness_windows fn'
Proof
  strip_tac >>
  drule_then (qspecl_then [`target`,`supply`] mp_tac) dret_desugar_function_identity >>
  gvs[]
QED

Triviality run_dret_no_dret_one_context:
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_DretDesugar]
    name unit s = SOME (out,s') /\ EVERY no_dret unit.cu_context.ctx_functions ==>
  out.cu_context = unit.cu_context
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `no_dret fn` by fs[EVERY_MEM] >>
  fs[run_configured_fn_pass_fold_def, dret_desugar_function_identity, AllCaseEqs()] >>
  drule replace_unique_function_MAP >> strip_tac >>
  `replace_fn name fn unit.cu_context.ctx_functions = unit.cu_context.ctx_functions` by
    metis_tac[replace_fn_unique_id] >>
  `mapped.cu_context = unit.cu_context` by
    (drule apply_unit_label_map_context >> gvs[GSYM replace_fn_def]) >>
  simp[apply_unit_data_relabels_context]
QED

Theorem run_dret_no_dret_schedule_context:
  !names unit s out s'.
    run_named_fn_schedules execute_configured_fn_pass rp [CFP_Simple VP_DretDesugar]
      names unit s = SOME (out,s') /\ EVERY no_dret unit.cu_context.ctx_functions ==>
    out.cu_context = unit.cu_context
Proof
  Induct >- simp[run_named_fn_schedules_def] >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  drule_all_then assume_tac run_dret_no_dret_one_context >>
  first_x_assum drule >> simp[]
QED

val restore_dalloca_writer_unique = ``
  \fn. !i j v. MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
      i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
      i.inst_outputs = [v] /\ j.inst_outputs = [v] ==> i = j
``;

val reachable_restore_geometry = ``
  \fn. ^prune_input fn /\
    (!bb. MEM bb fn.fn_blocks ==> fn_reachable fn bb.bb_label) /\
    ^restore_dalloca_writer_unique fn
``;

Triviality restore_window_anchors:
  extend_restore_ok bbs opening a mids closing r ==>
  MEM opening bbs /\ MEM closing bbs /\ EVERY (\bb. MEM bb bbs) mids /\
  a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  ?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
      (EL r closing.bb_instructions).inst_operands = [Var v]
Proof
  simp_tac bool_ss [extend_restore_ok_def, LET_THM] >> rpt strip_tac >> metis_tac[]
QED

Triviality restore_window_label_edges:
  ^prune_input fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  opening <> closing ==>
  (HD fn.fn_blocks).bb_label NOTIN set (MAP (\bb. bb.bb_label) mids) /\
  closing.bb_label NOTIN set (MAP (\bb. bb.bb_label) mids) /\
  !x y. fn_cfg_edge fn x y ==>
    (y IN closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) <=>
      x = opening.bb_label \/ x IN set (MAP (\bb. bb.bb_label) mids))
Proof
  BETA_TAC >> strip_tac >> drule_then strip_assume_tac restore_window_anchors >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] inl_restore_window_cfg) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => qpat_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [] o MATCH_MP (iffLR th))) >>
  `~MEM closing mids` by
    (strip_tac >>
     `MEM (EL r closing.bb_instructions) (inl_restore_interior opening a mids closing r)` by
       (asm_simp_tac bool_ss [inl_restore_interior_def, MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
        metis_tac[EL_MEM]) >>
     qpat_x_assum `EVERY _ (inl_restore_interior _ _ _ _ _)`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `EL r closing.bb_instructions` mp_tac) >> simp[]) >>
  `closing.bb_label NOTIN set (MAP (\bb. bb.bb_label) mids)` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[venomExecProofsTheory.same_label_same_block]) >>
  `inl_restore_cfg_region fn.fn_blocks opening mids closing` by
    (qpat_assum `~(opening = closing)` (fn neq =>
       qpat_assum `if opening = closing then _ else _`
         (ACCEPT_TAC o REWRITE_RULE [neq, COND_CLAUSES]))) >>
  mp_tac inl_restore_cfg_region_by_label >>
  impl_tac >- fs[wf_function_def] >>
  asm_rewrite_tac[] >> simp[IN_INSERT]
QED

Triviality restore_middle_membership_at_reachable:
  fn_entry_label fn = SOME entry /\ entry NOTIN m1 /\ entry NOTIN m2 /\
  exit_lbl NOTIN m1 /\ exit_lbl NOTIN m2 /\
  (!x y. fn_cfg_edge fn x y ==> (y IN exit_lbl INSERT m1 <=> x = start \/ x IN m1)) /\
  (!x y. fn_cfg_edge fn x y ==> (y IN exit_lbl INSERT m2 <=> x = start \/ x IN m2)) ==>
  !l. fn_reachable fn l ==> (l IN m1 <=> l IN m2)
Proof
  strip_tac >> asm_simp_tac bool_ss [fn_reachable_def, optionTheory.SOME_11] >>
  ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[] >>
  rpt strip_tac >> metis_tac[IN_INSERT]
QED

Triviality restore_middle_member_by_label:
  wf_function fn /\ EVERY (\bb. MEM bb fn.fn_blocks) blocks ==>
  !bb. MEM bb fn.fn_blocks ==>
    (bb.bb_label IN set (MAP (\x. x.bb_label) blocks) <=> MEM bb blocks)
Proof
  simp[MEM_MAP, EVERY_MEM] >>
  metis_tac[venomExecProofsTheory.same_label_same_block]
QED

Theorem reachable_restore_window_unique:
  ^reachable_restore_geometry fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  extend_restore_ok fn.fn_blocks other b extra closing r ==>
  other = opening /\ b = a /\ set extra = set mids
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `extend_restore_ok _ opening a mids closing r`
    (strip_assume_tac o MATCH_MP restore_window_anchors) >>
  qpat_assum `extend_restore_ok _ other b extra closing r`
    (strip_assume_tac o MATCH_MP restore_window_anchors) >>
  `MEM (EL a opening.bb_instructions) (fn_insts fn) /\
   MEM (EL b other.bb_instructions) (fn_insts fn)` by
    metis_tac[MEM_fn_insts, EL_MEM] >>
  `EL a opening.bb_instructions = EL b other.bb_instructions` by
    metis_tac[CONS_11, venomStateTheory.operand_11] >>
  `other = opening /\ b = a` by metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def] >>
  qpat_x_assum `other = opening` SUBST_ALL_TAC >>
  qpat_x_assum `b = a` SUBST_ALL_TAC >>
  Cases_on `opening = closing`
  >- (qpat_assum `opening = closing` (fn eq =>
        map_every (fn q => qpat_assum q
          (strip_assume_tac o SIMP_RULE bool_ss [eq, extend_restore_ok_def, LET_THM, COND_CLAUSES]))
          [`extend_restore_ok _ _ _ mids _ _`,`extend_restore_ok _ _ _ extra _ _`]) >>
      asm_rewrite_tac[]) >>
  simp_tac bool_ss [] >>
  `fn_entry_label fn = SOME (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  mp_tac (BETA_RULE restore_window_label_edges) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`mids` |-> `extra:basic_block list`] (BETA_RULE restore_window_label_edges)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!l. fn_reachable fn l ==>
      (l IN set (MAP (\bb. bb.bb_label) mids) <=> l IN set (MAP (\bb. bb.bb_label) extra))` by
    (mp_tac (Q.INST [`m1` |-> `set (MAP (\bb. bb.bb_label) mids)`,
       `m2` |-> `set (MAP (\bb. bb.bb_label) extra)`,`entry` |-> `(HD fn.fn_blocks).bb_label`,
       `start` |-> `opening.bb_label`,`exit_lbl` |-> `closing.bb_label`]
       restore_middle_membership_at_reachable) >> asm_simp_tac bool_ss [IN_INSERT, MEM]) >>
  map_every (fn q => qpat_assum q mp_tac)
    [`!l. fn_reachable fn l ==> _`, `!bb. MEM bb fn.fn_blocks ==> fn_reachable _ _`,
     `wf_function fn`, `EVERY _ mids`, `EVERY _ extra`] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  rpt strip_tac >>
  map_every (fn blocks =>
      mp_tac (Q.INST [`blocks` |-> blocks,`fn` |-> `fn`] restore_middle_member_by_label) >>
      impl_tac >- asm_rewrite_tac[] >> disch_tac) [`mids`,`extra`] >>
  simp_tac bool_ss [EXTENSION, MEM] >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem witness_decode_windows_guard:
  ^witness_windows fn /\
  (!opening a mids other b extra closing r.
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    extend_restore_ok fn.fn_blocks other b extra closing r ==>
    other = opening /\ b = a /\ set extra = set mids) ==>
  ^universal_windows fn
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  simp_tac bool_ss [extend_decode_window_ok_def] >> disch_tac >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    (qpat_assum `extend_restore_ok _ opening a mids closing r`
       (strip_assume_tac o SIMP_RULE bool_ss [loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM]) >>
     asm_rewrite_tac[]) >>
  qpat_assum `!c r. _ ==> ?b a ms v. _` (qspecl_then [`closing`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `!b a ms b' a' ms' c r. _` (qspecl_then
    [`opening`,`a`,`mids`,`opening'`,`a'`,`mids'`,`closing`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> gvs[] >>
  qpat_x_assum `extend_decode_window_ok _ _ _ _ _ _`
    (qspec_then `v` mp_tac o UNDISCH o REWRITE_RULE [extend_decode_window_ok_def]) >>
  asm_simp_tac bool_ss [] >>
  Cases_on `opening = closing` >>
  asm_simp_tac bool_ss [LET_THM, EVERY_APPEND, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, MEM_APPEND, MEM_MAP, MEM, DISJ_ASSOC] >>
  disch_then (MATCH_ACCEPT_TAC o BETA_RULE)
QED

Theorem witness_decode_windows_dret_guard:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
    copied s = SOME (src,s') /\
  EVERY no_dret copied.cu_context.ctx_functions /\
  EVERY ^witness_windows copied.cu_context.ctx_functions /\
  EVERY ^reachable_restore_geometry src.cu_context.ctx_functions ==>
  EVERY ^universal_windows src.cu_context.ctx_functions
Proof
  strip_tac >>
  `src.cu_context = copied.cu_context` by
    (mp_tac (Q.SPECL [`ctx_fn_names copied.cu_context`,`copied`,`s`,`src`,`s'`]
       run_dret_no_dret_schedule_context) >>
     fs[run_pipeline_stage_def, run_mapped_functions_def]) >>
  once_rewrite_tac[EVERY_MEM] >> qx_gen_tac `fn` >> strip_tac >>
  `MEM fn copied.cu_context.ctx_functions` by
    (qpat_assum `src.cu_context = copied.cu_context` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `^reachable_restore_geometry fn` by
    (qpat_assum `EVERY _ src.cu_context.ctx_functions`
       (mp_tac o Q.SPEC `fn` o ONCE_REWRITE_RULE [EVERY_MEM]) >>
     asm_simp_tac bool_ss [] >> strip_tac >> asm_rewrite_tac[]) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  `^witness_windows fn` by
    (qpat_assum `EVERY ^witness_windows copied.cu_context.ctx_functions`
       (mp_tac o Q.SPEC `fn` o ONCE_REWRITE_RULE [EVERY_MEM]) >> asm_simp_tac bool_ss []) >>
  RULE_ASSUM_TAC BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`] witness_decode_windows_guard)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> rpt gen_tac >> strip_tac >>
     MATCH_MP_TAC (BETA_RULE (Q.INST
       [`fn` |-> `fn`, `opening` |-> `opening`, `a` |-> `a`, `mids` |-> `mids`,
        `other` |-> `other`, `b` |-> `b`, `extra` |-> `extra`,
        `closing` |-> `closing`, `r` |-> `r`] reachable_restore_window_unique)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss []
QED

(* The 19 December O2 walk-input supplier provides the SimplifyCFG input
   context shape, distinct unit labels and valid instruction supply here. *)
Theorem witness_decode_windows_pre_inliner:
  ^pre_inliner_runs rp raw st cfg st1 copied st2 src st3 /\
  o1_ctx_shape raw.cu_context /\ ALL_DISTINCT (unit_label_namespace raw) /\
  ir_supply_inst_ok st /\
  EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
    raw.cu_context.ctx_functions /\
  EVERY wf_function cfg.cu_context.ctx_functions /\
  EVERY no_dret copied.cu_context.ctx_functions /\
  EVERY ^witness_windows raw.cu_context.ctx_functions /\
  EVERY ^reachable_restore_geometry src.cu_context.ctx_functions ==>
  EVERY ^universal_windows src.cu_context.ctx_functions
Proof
  cheat
QED

(* Restore lane. Apply the raw witness supplier, then the generic fold. *)
Theorem lowered_unit_witness_decode_windows_pre_inliner:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME raw /\
  check_contract deploy layouts addr mods = SOME art /\
  EVERY wf_function raw.cu_context.ctx_functions /\
  ^pre_inliner_runs rp raw st cfg st1 copied st2 src st3 /\
  o1_ctx_shape raw.cu_context /\ ALL_DISTINCT (unit_label_namespace raw) /\
  ir_supply_inst_ok st /\
  EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
    raw.cu_context.ctx_functions /\
  EVERY wf_function cfg.cu_context.ctx_functions /\
  EVERY no_dret copied.cu_context.ctx_functions /\
  EVERY ^reachable_restore_geometry src.cu_context.ctx_functions ==>
  EVERY ^universal_windows src.cu_context.ctx_functions
Proof
  cheat
QED

val extend_typed_store_operand_allocation_text = ``
  !src_data src_off dst_data dst_off src_elem dst_elem before_src before_dst before_copy.
    emit_op ADD [src_data;src_off] before_src = (src_elem,before_dst) /\
    emit_op ADD [dst_data;dst_off] before_dst = (dst_elem,before_copy) ==>
    (!v. src_elem = Var v ==> not_fresh_at before_copy v) /\
    (!v. dst_elem = Var v ==> not_fresh_at before_copy v)
``;

val typed_store_positions_walk_text = concl (GEN_ALL restore_typed_store_positions);

(* The two ADDs supply the operand premises at the concrete call.
   The walk itself starts at the typed-store call boundary. *)
val extend_typed_store_positions_fold_text = ``
  ^extend_typed_store_operand_allocation_text /\
  ^typed_store_positions_walk_text ==>
  !src_data src_off dst_data dst_off src_elem dst_elem sa sb sc sc'
      cenv elem src_ty fn closing r v.
    emit_op ADD [src_data;src_off] sa = (src_elem,sb) /\
    emit_op ADD [dst_data;dst_off] sb = (dst_elem,sc) /\
    compile_store_memory_typed cenv dst_elem elem src_elem src_ty sc = ((),sc') /\
    MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    compile_state_ok sc' /\
    wf_function fn /\ fn_has_code sc sc' fn /\
    ~not_fresh_at sc v /\ not_fresh_at sc' v /\
    ~MEM (EL r closing.bb_instructions) (added_insts sc sc') /\
    (!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
      MEM i (added_insts sc sc')) /\
    (!i lbl. MEM i (fn_insts fn) /\ MEM lbl (added_labels sc sc') /\
      MEM lbl (extend_window_targets i) ==> MEM i (added_insts sc sc')) ==>
    inl_restore_redefined_before_use fn closing r {v}
``;

Theorem extend_typed_store_positions_fold:
  ^extend_typed_store_positions_fold_text
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  `(!x. dst_elem = Var x ==> not_fresh_at sc x) /\
   (!x. src_elem = Var x ==> not_fresh_at sc x)` by metis_tac[] >>
  metis_tac[]
QED

val extend_slot_copy_operand_allocation_text = ``
  !staged old_len count_op sum_len bound fits dst field_offset elem_size
      src_data dst_data off dst_slot sa sb sc sd se sf sg sh before_copy.
    emit_op MLOAD [staged] sa = (count_op,sb) /\
    emit_op ADD [old_len;count_op] sb = (sum_len,sc) /\
    emit_op LT [sum_len;bound] sc = (fits,sd) /\
    emit_void ASSERT [fits] sd = ((),se) /\
    emit_op ADD [staged;Lit 32w] se = (src_data,sf) /\
    emit_op ADD [dst;field_offset] sf = (dst_data,sg) /\
    emit_op MUL [old_len;elem_size] sg = (off,sh) /\
    emit_op ADD [dst_data;off] sh = (dst_slot,before_copy) ==>
    (!v. src_data = Var v ==> not_fresh_at before_copy v) /\
    (!v. dst_slot = Var v ==> not_fresh_at before_copy v) /\
    (!v. count_op = Var v ==> not_fresh_at before_copy v)
``;

Theorem extend_typed_store_operand_allocation:
  ^extend_typed_store_operand_allocation_text
Proof
  rpt gen_tac >> strip_tac >> imp_res_tac emitHelperPropsTheory.emitted_insts_emit_op >>
  gvs[loweringStateRelDefsTheory.not_fresh_at_def, ASCIInumbersTheory.toString_inj]
QED

Theorem extend_slot_copy_operand_allocation:
  ^extend_slot_copy_operand_allocation_text
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac emitHelperPropsTheory.emitted_insts_emit_op >>
  imp_res_tac emitHelperPropsTheory.emitted_insts_emit_void >>
  gvs[loweringStateRelDefsTheory.not_fresh_at_def, ASCIInumbersTheory.toString_inj]
QED

val restore_guard_geometry_input = ``
  \rp raw st cfg st1 copied st2 src st3.
    ^pre_inliner_runs rp raw st cfg st1 copied st2 src st3 /\
    o1_ctx_shape raw.cu_context /\ ALL_DISTINCT (unit_label_namespace raw) /\
    ir_supply_inst_ok st /\
    EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
      raw.cu_context.ctx_functions /\
    EVERY wf_function cfg.cu_context.ctx_functions /\
    EVERY no_dret copied.cu_context.ctx_functions
``;

val restore_guard_blocks_reachable_text = ``
  !rp raw st cfg st1 copied st2 src st3.
    ^restore_guard_geometry_input rp raw st cfg st1 copied st2 src st3 ==>
    EVERY (\fn. !bb. MEM bb fn.fn_blocks ==> fn_reachable fn bb.bb_label)
      src.cu_context.ctx_functions
``;

val restore_guard_wf_targets_text = ``
  !rp raw st cfg st1 copied st2 src st3.
    ^restore_guard_geometry_input rp raw st cfg st1 copied st2 src st3 ==>
    EVERY ^prune_input src.cu_context.ctx_functions
``;

val restore_ircf_dalloca_writer_carry_text = ``
  !rp observed supply fn out.
    execute_configured_fn_pass rp (CFP_Simple VP_InternalReturnCopyForwarding)
      observed supply fn = SOME out /\
    wf_function fn /\ ^restore_dalloca_writer_unique fn ==>
    ^restore_dalloca_writer_unique out.fpo_function
``;

val restore_ricf_dalloca_writer_carry_text = ``
  !rp observed supply fn out.
    execute_configured_fn_pass rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding)
      observed supply fn = SOME out /\
    wf_function fn /\ ^restore_dalloca_writer_unique fn ==>
    ^restore_dalloca_writer_unique out.fpo_function
``;

val restore_guard_dalloca_writer_unique_text = ``
  !rp raw st cfg st1 copied st2 src st3.
    ^restore_guard_geometry_input rp raw st cfg st1 copied st2 src st3 /\
    EVERY fn_nonassign_outputs_single_def raw.cu_context.ctx_functions ==>
    EVERY ^restore_dalloca_writer_unique src.cu_context.ctx_functions
``;

val _ = List.app (fn (name, tm) =>
  let
    val constants = Lib.op_mk_set aconv (find_terms is_const tm)
    fun resolved c =
      let val {Thy, Name, Ty} = dest_thy_const c
      in print (Thy ^ "$" ^ Name ^ " : " ^ type_to_string Ty ^ "\n") end
  in
    print ("RESTORE ROW " ^ name ^ "\nFree variables: " ^
      Int.toString (length (free_vars tm)) ^ "\n");
    List.app resolved constants;
    print ("END RESTORE ROW " ^ name ^ "\n")
  end)
  [("extend_typed_store_operand_allocation_text", extend_typed_store_operand_allocation_text),
   ("extend_typed_store_positions_fold_text", extend_typed_store_positions_fold_text),
   ("extend_slot_copy_operand_allocation_text", extend_slot_copy_operand_allocation_text),
   ("restore_guard_blocks_reachable_text", restore_guard_blocks_reachable_text),
   ("restore_guard_wf_targets_text", restore_guard_wf_targets_text),
   ("restore_ircf_dalloca_writer_carry_text", restore_ircf_dalloca_writer_carry_text),
   ("restore_ricf_dalloca_writer_carry_text", restore_ricf_dalloca_writer_carry_text),
   ("restore_guard_dalloca_writer_unique_text", restore_guard_dalloca_writer_unique_text),
   ("lowered_unit_witness_decode_windows", concl (GEN_ALL lowered_unit_witness_decode_windows))];
