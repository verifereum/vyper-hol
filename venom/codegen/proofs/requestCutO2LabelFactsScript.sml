Theory requestCutO2LabelFacts
Ancestors
  requestCutLabels codegenSymO2Mode o2DataLayout stackPlanGen stackPlanTypes
  venomInst codegen asmIR asmSymBridge asmToBytecodeProofs symBodyStaticFacts
  list rich_list finite_map symbolResolve

Theorem compute_label_is_value[local]:
  inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
  MEM (Label l) (inst_value_operands inst)
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode [JMP; DJMP; JNZ; INVOKE]`
  >- fs[compute_operands_def, get_non_label_operands_def, MEM_FILTER, is_label_operand_def] >>
  `inst_value_operands inst = inst.inst_operands` by
    (Cases_on `inst.inst_opcode` >> gvs[inst_value_operands_def]) >>
  fs[compute_operands_def] >>
  Cases_on `inst.inst_opcode = LOG` >>
  gvs[compute_operands_def]
  >- (Cases_on `inst.inst_operands` >> gvs[]) >>
  Cases_on `inst.inst_opcode = INITIAL_FMP` >> gvs[]
QED

Theorem request_cut_compute_header_o2:
  codegen_assembly rp unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit /\
  unit_data_refs_ok unit ==>
  !fn inst l.
    MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
    inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
    MEM (AsmDataHeader l) prog
Proof
  strip_tac >> rpt strip_tac >>
  drule_all compute_label_is_value >> strip_tac >>
  `l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l` by
    (fs[unit_data_refs_ok_def] >> metis_tac[]) >>
  gvs[codegen_assembly_def, AllCaseEqs(), MEM_APPEND] >>
  imp_res_tac data_segment_asm_header >> gvs[]
QED

Theorem request_cut_compute_labels_bound_o2:
  codegen_assembly rp unit = SOME prog /\ unit_shape_ok_at ShapeO2 unit /\
  unit_data_refs_ok unit ==>
  !fn inst l.
    MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
    inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
    IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)
Proof
  strip_tac >> rpt strip_tac >>
  `MEM (AsmDataHeader l) prog` by metis_tac[request_cut_compute_header_o2] >>
  `l IN FDOM (SND (compute_label_offsets prog))` by
    (simp[compute_label_offsets_def, clo_step_eq] >> irule clo_FDOM >> simp[]) >>
  simp[FLOOKUP_DEF]
QED
