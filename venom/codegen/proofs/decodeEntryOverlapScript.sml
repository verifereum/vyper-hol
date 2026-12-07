(* Reach the first spill-overlapping source load by the ordinary simulation. *)
Theory decodeEntryOverlap
Ancestors
  contextRawReachableLabels
  decodeJointNonforward fnFrameSymbolicPrefix fnFrameSymbolicReady codegenSymRel asmSymOwnStep
  asmDataEnv contextCodegenRel contextCodegenRelProps contextRawReachable
  codegenEntrySim codegenLabelDisciplined codegenAsmStaticWf stackPlanGen venomWf fnPlanPlaceRevertPostamble
  asmSem asmSplice blockSimHelpers venomInst finite_map list

Triviality reachable_decode_symbolic_guard:
  codegen_reachability_package Inv C initial /\
  raw_reachable initial C fn inst s /\ code_end_offset_ok Inv C /\
  (!l. FLOOKUP initial.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
  source_memory_reads_disjoint cpl inst s /\
  context_source_memory_writes_disjoint cpl inst s ==>
  focus_s7_symbolic_guard_own lo cpl fn inst s
Proof
  strip_tac >>
  `s.vs_labels = initial.vs_labels` by metis_tac[raw_reachable_labels] >>
  `Inv C fn inst s` by metis_tac[raw_reachable_least] >>
  simp[focus_s7_symbolic_guard_own_def] >> rpt strip_tac >>
  fs[code_end_offset_ok_def] >> first_x_assum irule >>
  qexistsl_tac [`dst`, `fn`, `inst`, `sz`, `s`, `x`] >> simp[]
QED

Theorem decode_first_overlap_symbolic_entry:
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rp unit = SOME p /\ unit_shape_ok unit /\
  codegen_context_obligations Inv unit.cu_context cpl /\
  codegen_reachability_package Inv unit.cu_context vs /\
  codegen_asm_entry_rel cpl p vs (entry_asm_state vs es) /\
  label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
  sym_unit_static_ok unit /\
  raw_reachable vs unit.cu_context f i t /\ i.inst_opcode = MLOAD /\
  in_decode_abort_prefix f t /\ ~source_memory_reads_disjoint cpl i t ==>
  ?n ast ss fn inst s ra rest mem0 ret srest labs.
    raw_reachable vs unit.cu_context fn inst s /\
    inst.inst_opcode = MLOAD /\ in_decode_abort_prefix fn s /\
    ~source_memory_reads_disjoint cpl inst s /\
    asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
       p n (entry_asm_state vs es) = AsmOK ast /\
    sym_steps p (asm_data_env p vs.vs_code) n (sym_init (entry_asm_state vs es)) = SymOK ss /\
    active_frame_symbolic_plan_own (SND (compute_label_offsets p))
      (asm_data_env p vs.vs_code) vs.vs_code rp unit cpl p fn s ast
      ra rest mem0 ret srest labs ss
Proof
  strip_tac >>
  `codegen_ready unit.cu_context /\ codegen_memory_obligations Inv unit.cu_context cpl` by
    fs[codegen_context_obligations_def] >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    fs[codegen_ready_def, EVERY_MEM, codegen_ready_fn_def] >>
  drule_all decode_first_overlap_trace >>
  disch_then (qx_choosel_then [`q0`, `evs`, `qs`, `qlast`, `j`, `stk`, `PG`, `G`, `tn`,
      `fn`, `inst`, `s`, `oms`, `om`, `hs`, `h`] strip_assume_tac) >>
  `asm_static_wf p` by metis_tac[codegen_asm_static_wf] >>
  `focus_s7_symbolic_context_own F unit p` by simp[focus_s7_symbolic_context_own_def] >>
  `codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl` by
    (irule codegen_context_obligations_mono >> metis_tac[]) >>
  `codegen_asm_entry_rel_reloc (SND (compute_label_offsets p)) cpl p vs (entry_asm_state vs es)` by
    fs[codegen_asm_entry_rel_reloc_def, codegen_asm_entry_rel_def] >>
  `!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP (SND (compute_label_offsets p)) l)` by
    fs[codegen_asm_entry_rel_def] >>
  qspecl_then [`F`, `SND (compute_label_offsets p)`, `vs.vs_code`, `j`]
    mp_tac (Q.INST [`prog` |-> `p`, `vs0` |-> `vs`, `es0` |-> `es`,
                   `env` |-> `asm_data_env p vs.vs_code`, `rpolicy` |-> `rp`]
      normal_frame_symbolic_trace_prefix_own) >>
  impl_tac
  >- (simp[code_labels_agree_refl, asm_data_env_header_fdom,
           asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
      rpt gen_tac >> strip_tac >>
      first_assum (drule_at (Pat `EL _ _ = JointConfig _ _ _ _ _ _ _ _ _ _ _`)) >>
      simp[] >> strip_tac >> irule reachable_decode_symbolic_guard >>
      simp[] >> qexistsl_tac [`unit.cu_context`, `Inv`, `vs`] >> simp[]) >>
  disch_then (qx_choosel_then [`n`, `ast`, `ss`] strip_assume_tac) >>
  `active_inst fn inst s /\ ~is_param_opcode inst.inst_opcode /\
   code_labels_agree p (SND (compute_label_offsets p))` by
    (simp[is_param_opcode_def] >> metis_tac[raw_reachable_active]) >>
  gvs[] >> drule normal_frame_symbolic_plan_active_own >>
  simp[is_param_opcode_def] >>
  disch_then (qx_choosel_then [`m`, `ready`, `rss`, `ra`, `rest`, `mem0`, `ret`,
      `srest`, `labs`] strip_assume_tac) >>
  `asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
       p (n + m) (entry_asm_state vs es) = AsmOK ready` by
    (irule asm_steps_compose_ok >> qexists_tac `ast` >> simp[]) >>
  fs[sym_steps_mode_def] >>
  `sym_steps p (asm_data_env p vs.vs_code) (n + m)
     (sym_init (entry_asm_state vs es)) = SymOK rss` by
    (once_rewrite_tac[sym_steps_add] >> simp[]) >>
  qexistsl_tac [`n + m`, `ready`, `rss`, `fn`, `inst`, `s`, `ra`, `rest`,
                `mem0`, `ret`, `srest`, `labs`] >>
  simp[]
QED
