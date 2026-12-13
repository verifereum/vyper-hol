Theory codegenO2Layout
Ancestors
  codegenSymO2Mode fnPlanPlaceRevertPostamble codegenEncodingWf codegen
  asmWf asmTargetSafety symbolResolve unitShapeDefs o2UnitShapeDefs finite_map
  planExec stackPlanGen stackPlanTypes list arithmetic

Theorem lo_reloc_o2_identity:
  lo_reloc_o2 prog prog = SND (compute_label_offsets prog)
Proof
  simp[fmap_eq_flookup, lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f,
       FLOOKUP_DRESTRICT] >>
  gen_tac >> Cases_on `FLOOKUP (SND (compute_label_offsets prog)) x` >> simp[]
QED

Theorem codegen_assembly_asm_encoding_wf_o2:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit ==>
  asm_encoding_wf prog
Proof
  strip_tac >>
  `?cp. generate_context_plan unit.cu_context = SOME cp /\
        assembly_target_safe rpolicy.rpol_target prog /\
        asm_symbols_ok prog /\
        prog = execute_plan cp.cp_initial_fmp (context_plan_ops cp) ++
               data_segment_asm unit.cu_data_segment ++
               [AsmDataHeader "code_end"]` by
    (qpat_x_assum `codegen_assembly _ _ = _` mp_tac >>
     simp[codegen_assembly_def, AllCaseEqs()] >> rw[] >> simp[]) >>
  `asm_push_ofst_ok prog` by fs[asm_symbols_ok_def] >>
  qpat_x_assum `prog = _` kall_tac >>
  `EVERY (\inst. !name. inst = AsmOp name ==>
                        IS_SOME (evm_opcode_byte name)) prog /\
   EVERY (\inst. !bytes. inst = AsmPush bytes ==> LENGTH bytes <= 32) prog` by
    (gvs[assembly_target_safe_def, EVERY_MEM] >> rw[] >> res_tac >>
     gvs[asm_inst_target_safe_def, asm_opcode_target_supported_def] >>
     Cases_on `bytes = []` >> gvs[]) >>
  `SUM (MAP asm_inst_size prog) < 65536` by fs[asm_symbols_ok_def] >>
  qspec_then `prog` strip_assume_tac compute_label_offsets_bound >>
  Cases_on `compute_label_offsets prog` >> gvs[asm_encoding_wf_def] >>
  rpt conj_tac >> rpt strip_tac
  >- (fs[EVERY_EL] >> res_tac >> fs[])
  >- (irule encode_num_bytes_length_le_symbol_size >> res_tac >> simp[])
  >- (irule encode_num_bytes_length_le_symbol_size >>
      `MEM (AsmPushOfst lbl d) prog` by (simp[MEM_EL] >> metis_tac[]) >>
      fs[asm_push_ofst_ok_def, EXISTS_MEM, EVERY_MEM] >>
      qpat_x_assum `(?x. _) ==> _` mp_tac >>
      impl_tac >- (qexists_tac `AsmPushOfst lbl d` >> simp[]) >>
      disch_then (qspec_then `AsmPushOfst lbl d` mp_tac) >> simp[])
  >- (fs[EVERY_EL] >> res_tac >> fs[])
QED
