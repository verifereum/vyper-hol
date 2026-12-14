Theory e2eEntryO2
Ancestors
  e2eEntry e2eProducers immutableCodeLayout codegenSymO2Mode
  codegenO2Layout asmOptO2LayoutTrial o2DataSectionLayoutTrial o2DataLayout codegenAsmProgOk e2eModsLayoutDefs e2eModsDefs e2eDefs
  lowerDloadDefs codegen asmWf asmOptimizer asmIR symbolResolve
  venomState spillWordBounds list rich_list finite_map words arithmetic

Definition opt_entry_state_o2_def:
  opt_entry_state_o2 prog prog' cplan es =
    entry_venom_state prog' cplan es with
      vs_labels := n2w o_f lo_reloc_o2 prog prog'
End

Theorem opt_entry_code_layout_o2_final_header:
  (FST (HD es.contexts)).msgParams.code = assemble prog' ++ section /\
  LENGTH (FST (HD es.contexts)).msgParams.code <= 24576 /\
  prog' = prefix ++ [AsmDataHeader "code_end"] /\ asm_encoding_wf prog' ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >> drule_all immutable_code_end_length >> strip_tac >>
  qpat_x_assum `prog' = _` kall_tac >>
  `FLOOKUP (lo_reloc_o2 prog prog') "code_end" = SOME (LENGTH (assemble prog'))`
    by simp[lo_reloc_o2_def, FLOOKUP_FUNION] >>
  simp[opt_entry_state_o2_def, code_layout_valid_def,
       entry_venom_state_frame_fields, FLOOKUP_o_f, DROP_LENGTH_APPEND,
       dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  qpat_assum `(FST (HD es.contexts)).msgParams.code = _`
    (fn th => qpat_assum `LENGTH (FST (HD es.contexts)).msgParams.code <= _`
      (mp_tac o ONCE_REWRITE_RULE [th])) >>
  simp[LENGTH_APPEND] >> decide_tac
QED

Triviality accepted_finalizer_end_offset_from_optimizer:
  fin IN accepted_finalizers /\ codegen_assembly rpolicy unit = SOME prog /\
  unit_shape_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  LENGTH (assemble prog') < 65536 ==>
  (?head. prog' = head ++ [AsmDataHeader "code_end"]) /\ asm_encoding_wf prog'
Proof
  strip_tac >>
  drule_all codegen_assembly_asm_encoding_wf_o2 >> strip_tac >>
  drule e2eProducersTheory.codegen_assembly_success_shape >> strip_tac >>
  `?pre. prog = pre ++ [AsmDataHeader "code_end"]` by metis_tac[APPEND_ASSOC] >>
  Cases_on `fin = K SOME` >- gvs[] >>
  `fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
  qpat_x_assum `fin = asm_opt_finalizer` SUBST_ALL_TAC >>
  drule_all asm_opt_finalizer_end_offset_o2 >> simp[]
QED

Theorem opt_entry_code_layout_o2_from_installed:
  fin IN accepted_finalizers /\ codegen_assembly rpolicy unit = SOME prog /\
  unit_shape_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  (FST (HD es.contexts)).msgParams.code = assemble prog' ++ section /\
  LENGTH (FST (HD es.contexts)).msgParams.code <= 24576 ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >>
  `LENGTH (assemble prog') < 65536` by
    (qpat_assum `(FST (HD es.contexts)).msgParams.code = _`
      (fn th => qpat_assum `LENGTH (FST (HD es.contexts)).msgParams.code <= _`
        (mp_tac o ONCE_REWRITE_RULE [th])) >> simp[LENGTH_APPEND] >> decide_tac) >>
  drule_all accepted_finalizer_end_offset_from_optimizer >> strip_tac >>
  metis_tac[opt_entry_code_layout_o2_final_header]
QED

Theorem opt_entry_code_layout_o2_code:
  fin IN accepted_finalizers /\ codegen_assembly rpolicy unit = SOME prog /\
  unit_shape_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  call_state_rel tops (assemble prog') am tx es ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >>
  drule_then (Q.SPEC_THEN `cplan` strip_assume_tac) entry_venom_state_installed_section >>
  drule_then assume_tac call_state_rel_code_length >>
  fs[entry_venom_state_frame_fields] >>
  metis_tac[opt_entry_code_layout_o2_from_installed]
QED

Theorem opt_entry_code_layout_o2_code_mods:
  fin IN accepted_finalizers /\ codegen_assembly rpolicy unit = SOME prog /\
  unit_shape_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  call_state_rel_mods mods exps (assemble prog') am tx es ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >>
  `LENGTH (FST (HD es.contexts)).msgParams.code <= 24576` by
    (qpat_assum `call_state_rel_mods _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [call_state_rel_mods_def]) >> simp[]) >>
  `?section. (FST (HD es.contexts)).msgParams.code = assemble prog' ++ section`
    by fs[call_state_rel_mods_def, installed_code_rel_mods_def] >>
  metis_tac[opt_entry_code_layout_o2_from_installed]
QED

Triviality opt_entry_layout_o2_from_final_assembly:
  fin IN accepted_finalizers /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit /\
  sym_unit_static_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  (FST (HD es.contexts)).msgParams.code = assemble prog' ++ section /\
  LENGTH (FST (HD es.contexts)).msgParams.code <= 24576 /\
  prog' = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  EVERY (\i. ~is_data_inst i) code /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog')) /\
  data_refs_emitted unit prog' ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es) /\
  unit_data_layout unit (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >> conj_tac
  >- metis_tac[opt_entry_code_layout_o2_from_installed] >>
  `LENGTH (assemble prog') < 65536` by
    (qpat_assum `(FST (HD es.contexts)).msgParams.code = _`
      (fn th => qpat_assum `LENGTH (FST (HD es.contexts)).msgParams.code <= _`
        (mp_tac o ONCE_REWRITE_RULE [th])) >> simp[LENGTH_APPEND] >> decide_tac) >>
  drule_all accepted_finalizer_end_offset_from_optimizer >> strip_tac >>
  drule e2eProducersTheory.codegen_assembly_success_shape >> strip_tac >>
  `SUM (MAP asm_inst_size prog) < 65536` by fs[asm_symbols_ok_def] >>
  `unit_data_refs_ok unit` by fs[sym_unit_static_ok_at_def] >>
  irule unit_data_layout_with_final_assembly >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`code`, `prog`, `prog'`, `section`] >>
  simp_tac (srw_ss()) [opt_entry_state_o2_def, entry_venom_state_frame_fields] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem opt_entry_code_layout_o2_with_final_assembly:
  fin IN accepted_finalizers /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit /\
  sym_unit_static_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  call_state_rel tops (assemble prog') am tx es /\
  prog' = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  EVERY (\i. ~is_data_inst i) code /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog')) /\
  data_refs_emitted unit prog' ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es) /\
  unit_data_layout unit (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >>
  drule_then (Q.SPEC_THEN `cplan` strip_assume_tac) entry_venom_state_installed_section >>
  drule_then assume_tac call_state_rel_code_length >>
  fs[entry_venom_state_frame_fields] >>
  metis_tac[opt_entry_layout_o2_from_final_assembly]
QED

Theorem opt_entry_code_layout_o2_with_final_assembly_mods:
  fin IN accepted_finalizers /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit /\
  sym_unit_static_ok_at ShapeO2 unit /\ fin rpolicy prog = SOME prog' /\
  call_state_rel_mods mods exps (assemble prog') am tx es /\
  prog' = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  EVERY (\i. ~is_data_inst i) code /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog')) /\
  data_refs_emitted unit prog' ==>
  code_layout_valid (opt_entry_state_o2 prog prog' cplan es) /\
  unit_data_layout unit (opt_entry_state_o2 prog prog' cplan es)
Proof
  strip_tac >>
  `LENGTH (FST (HD es.contexts)).msgParams.code <= 24576` by
    (qpat_assum `call_state_rel_mods _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [call_state_rel_mods_def]) >> simp[]) >>
  `?section. (FST (HD es.contexts)).msgParams.code = assemble prog' ++ section`
    by fs[call_state_rel_mods_def, installed_code_rel_mods_def] >>
  metis_tac[opt_entry_layout_o2_from_final_assembly]
QED

Theorem opt_entry_code_layout_o2_identity:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit /\
  sym_unit_static_ok_at ShapeO2 unit /\ data_refs_emitted unit prog /\
  call_state_rel tops (assemble prog) am tx es ==>
  code_layout_valid (opt_entry_state_o2 prog prog cplan es) /\
  unit_data_layout unit (opt_entry_state_o2 prog prog cplan es)
Proof
  strip_tac >>
  drule e2eProducersTheory.codegen_assembly_success_shape >> strip_tac >>
  drule asm_symbols_ok_distinct >> strip_tac >>
  irule (Q.INST [
    `fin` |-> `K SOME`, `rpolicy` |-> `rpolicy`, `tops` |-> `tops`,
    `am` |-> `am`, `tx` |-> `tx`,
    `code` |-> `execute_plan cp'.cp_initial_fmp (context_plan_ops cp')`]
    opt_entry_code_layout_o2_with_final_assembly) >>
  simp[accepted_finalizers_def, execute_plan_no_data] >> metis_tac[]
QED
