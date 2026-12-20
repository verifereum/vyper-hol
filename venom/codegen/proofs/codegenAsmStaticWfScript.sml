(*
 * Codegen's assembly is statically well formed for the symbolic machine:
 * labels are unique and never also data headers, every referenced label is
 * defined, the data segment sits at the end, and the encoding fits.
 *)
Theory codegenAsmStaticWf
Ancestors
  codegenSymRel codegenAsmProgOk codegenEncodingWf codegen asmSymSem asmWf
  asmOptimizer unitShapeDefs stackPlanGen venomWf fnPlanCover fnBlockBodyHelpers asmSplice
  list rich_list planExec stackPlanTypes stackPlanOps finite_map
  fnPlanPlaceDfsBlock asmRelocDataEnv codegenSymStaticAt o2UnitShapeDefs asmSymTable

Definition plan_ref_def:
  plan_ref l ops <=>
    MEM (SOPushLabel l) ops \/ MEM (SOPush (Label l)) ops \/
    (?n. MEM (SOPushOfst l n) ops)
End

Definition generated_block_ref_slice_def:
  generated_block_ref_slice lv dfg cfg fn l visited ops <=>
    ?lbl bb start chunk stop pre post.
      lookup_block lbl fn.fn_blocks = SOME bb /\ MEM lbl visited /\
      generate_block_plan lv dfg cfg fn bb start = SOME (chunk, stop) /\
      plan_ref l chunk /\ ops = pre ++ chunk ++ post
End

Theorem label_positions_ok_add_refs:
  inst.inst_opcode = ADD /\ label_positions_ok inst /\
  MEM (Label l) inst.inst_operands ==> l = "code_end"
Proof
  rw[label_positions_ok_def, CasePreds ["list", "operand"]] >>
  gvs[EVERY_MEM, is_label_operand_def] >> metis_tac[is_label_operand_def]
QED

Theorem label_positions_ok_codecopy_refs:
  inst.inst_opcode = CODECOPY /\ label_positions_ok inst /\
  MEM (Label l) inst.inst_operands ==> l = "runtime_begin"
Proof
  rw[label_positions_ok_def, CasePreds ["list", "operand"]] >>
  gvs[EVERY_MEM, is_label_operand_def] >> metis_tac[is_label_operand_def]
QED

Theorem label_positions_ok_refs:
  label_positions_ok inst /\ inst.inst_opcode <> PHI /\
  MEM (Label l) inst.inst_operands ==>
  l = "code_end" \/ l = "runtime_begin" \/
  MEM inst.inst_opcode [JMP; JNZ; INVOKE]
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode [JMP; JNZ; PHI; INVOKE; ADD; CODECOPY]`
  >- (gvs[] >> metis_tac[label_positions_ok_add_refs,
        label_positions_ok_codecopy_refs]) >>
  drule_all label_positions_ok_other >>
  disch_then (qspec_then `Label l` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[is_label_operand_def]
QED

Theorem shaped_compute_operands_refs:
  inst_shape_ok inst /\ inst.inst_opcode <> PHI /\
  MEM (Label l) (compute_operands inst) ==>
  l = "code_end" \/
  (l = "runtime_begin" /\ MEM (Label "runtime_begin") inst.inst_operands)
Proof
  strip_tac >> drule compute_operands_labels >> strip_tac >>
  gvs[inst_shape_ok_def] >>
  drule_all label_positions_ok_refs >> simp[] >> metis_tac[]
QED

Theorem block_jump_ref_successor:
  bb_well_formed bb /\ MEM inst bb.bb_instructions /\
  MEM inst.inst_opcode [JMP; JNZ] /\ MEM (Label l) inst.inst_operands ==>
  MEM l (bb_succs bb)
Proof
  strip_tac >>
  `is_terminator inst.inst_opcode` by gvs[venomInstTheory.is_terminator_def] >>
  drule_all simplifyCfgStructTheory.bb_well_formed_terminator_last >>
  strip_tac >>
  gvs[venomInstTheory.bb_succs_def, bb_well_formed_def,
      simplifyCfgStructTheory.get_successors_mem_label, MEM_nub] >>
  Cases_on `bb.bb_instructions` >>
  gvs[MEM_nub, simplifyCfgStructTheory.get_successors_mem_label]
QED

Theorem data_section_bytes_no_refs:
  EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F) ds.ds_items ==>
  asm_label_refs (data_section_asm ds) = []
Proof
  simp[asmIRTheory.data_section_asm_def, asm_label_refs_def, MAP_MAP_o,
       combinTheory.o_DEF, FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `di` >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Theorem data_segment_bytes_no_refs:
  EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                     ds.ds_items) segs ==>
  asm_label_refs (data_segment_asm segs) = []
Proof
  pure_rewrite_tac[asmIRTheory.data_segment_asm_def] >>
  Induct_on `segs` >- simp[asm_label_refs_def] >>
  rw[label_refs_append] >> simp[data_section_bytes_no_refs]
QED

Theorem data_segment_header_mem:
  EXISTS (\ds. ds.ds_label = l) segs ==>
  MEM (AsmDataHeader l) (data_segment_asm segs)
Proof
  simp[EXISTS_MEM, asmIRTheory.data_segment_asm_def, MEM_FLAT, MEM_MAP,
       asmIRTheory.data_section_asm_def] >> metis_tac[MEM]
QED

Theorem asm_defined_symbols_mem:
  MEM l (FLAT (MAP asm_defined_symbols prog)) <=>
  MEM (AsmLabel l) prog \/ MEM (AsmDataHeader l) prog
Proof
  Induct_on `prog` >- simp[] >>
  Cases_on `h` >> simp[asm_defined_symbols_def] >> metis_tac[]
QED

Theorem distinct_symbols_labels_unique:
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog)) ==> asm_labels_unique prog
Proof
  Induct_on `prog` >- simp[asm_labels_unique_def] >>
  Cases_on `h` >>
  gvs[asm_defined_symbols_def, asm_labels_unique_def, asm_defined_symbols_mem,
       MEM_FILTER, MEM_MAP, AllCaseEqs()] >> metis_tac[]
QED

Theorem distinct_symbols_code_data_disjoint:
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog)) ==>
  !l. MEM (AsmLabel l) prog ==> ~MEM (AsmDataHeader l) prog
Proof
  Induct_on `prog` >- simp[] >>
  Cases_on `h` >> simp[asm_defined_symbols_def, asm_defined_symbols_mem] >> metis_tac[]
QED

Theorem data_suffix_discipline:
  asm_data_at_end (data_segment_asm segs ++ [AsmDataHeader "code_end"]) /\
  (!i. i < LENGTH (data_segment_asm segs ++ [AsmDataHeader "code_end"]) /\
       is_data_inst (EL i (data_segment_asm segs ++ [AsmDataHeader "code_end"])) ==>
       ?j l. j <= i /\
         EL j (data_segment_asm segs ++ [AsmDataHeader "code_end"]) = AsmDataHeader l)
Proof
  mp_tac data_suffix_all_data >>
  Cases_on `segs` >>
  rewrite_tac[asmIRTheory.data_segment_asm_def, asmIRTheory.data_section_asm_def,
              MAP, FLAT, APPEND, data_discipline_cons] >> simp[]
QED

Theorem plan_data_discipline:
  asm_data_at_end (execute_plan fmp ops ++ data_segment_asm segs ++
                  [AsmDataHeader "code_end"]) /\
  (!i. i < LENGTH (execute_plan fmp ops ++ data_segment_asm segs ++
                  [AsmDataHeader "code_end"]) /\
       is_data_inst (EL i (execute_plan fmp ops ++ data_segment_asm segs ++
                         [AsmDataHeader "code_end"])) ==>
       ?j l. j <= i /\ EL j (execute_plan fmp ops ++ data_segment_asm segs ++
                             [AsmDataHeader "code_end"]) = AsmDataHeader l)
Proof
  mp_tac execute_plan_no_data >>
  disch_then (mp_tac o MATCH_MP data_discipline_append) >>
  disch_then (qspec_then `data_segment_asm segs ++ [AsmDataHeader "code_end"]` mp_tac) >>
  simp[data_suffix_discipline]
QED

Theorem asm_no_refs_no_data_label:
  asm_label_refs prog = [] ==> !l. ~MEM (AsmDataLabel l) prog
Proof
  simp[asm_label_refs_def, FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem execute_plan_no_data_label:
  ~MEM (AsmDataLabel l) (execute_plan fmp ops)
Proof
  mp_tac execute_plan_no_data >>
  simp[EVERY_MEM] >> metis_tac[is_data_inst_def]
QED

Theorem codegen_assembly_symbols:
  codegen_assembly rpolicy unit = SOME prog ==>
  asm_labels_unique prog /\ (!l. MEM (AsmLabel l) prog ==> ~MEM (AsmDataHeader l) prog)
Proof
  simp[codegen_assembly_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule asm_symbols_ok_distinct >>
  metis_tac[distinct_symbols_labels_unique, distinct_symbols_code_data_disjoint, MEM_APPEND, MEM]
QED

Theorem codegen_assembly_data_discipline:
  codegen_assembly rpolicy unit = SOME prog ==>
  asm_data_at_end prog /\
  (!i. i < LENGTH prog /\ is_data_inst (EL i prog) ==>
       ?j l. j <= i /\ EL j prog = AsmDataHeader l)
Proof
  simp[codegen_assembly_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  simp[plan_data_discipline]
QED

Theorem codegen_assembly_no_data_label:
  codegen_assembly rpolicy unit = SOME prog /\ sym_unit_static_ok unit ==>
  !l. ~MEM (AsmDataLabel l) prog
Proof
  simp[codegen_assembly_def, AllCaseEqs()] >> strip_tac >>
  gvs[sym_unit_static_ok_def, MEM_APPEND, execute_plan_no_data_label] >>
  metis_tac[data_segment_bytes_no_refs, asm_no_refs_no_data_label]
QED

Theorem codegen_assembly_label_refs_closed:
  codegen_assembly rpolicy unit = SOME prog ==>
  !l. MEM l (asm_label_refs prog) ==>
      MEM (AsmLabel l) prog \/ MEM (AsmDataHeader l) prog
Proof
  strip_tac >> drule_then assume_tac codegen_assembly_symbols_ok >>
  `asm_push_labels_defined prog /\ asm_data_refs_defined prog` by fs[asm_symbols_ok_def] >>
  simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM ai prog` >> Cases_on `ai` >> gvs[]
  >- (fs[asm_push_labels_defined_def, EVERY_MEM] >> res_tac >> gvs[asm_defined_symbols_mem])
  >- (drule_all asm_symbols_ok_push_ofst >>
      simp[FLOOKUP_DEF, compute_label_offsets_domain]) >>
  fs[asm_data_refs_defined_def, EVERY_MEM] >> res_tac >> gvs[asm_defined_symbols_mem]
QED

Theorem codegen_asm_static_wf_tbl:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit /\
  sym_unit_static_ok_at sh unit /\ codegen_ready unit.cu_context ==>
  asm_static_wf_tbl prog
Proof
  strip_tac >> rewrite_tac[asm_static_wf_tbl_def] >>
  metis_tac[codegen_assembly_symbols, codegen_assembly_label_refs_closed,
    codegen_assembly_data_discipline, codegen_assembly_asm_encoding_wf_at]
QED

Theorem codegen_asm_static_wf:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
  sym_unit_static_ok unit /\ codegen_ready unit.cu_context ==>
  asm_static_wf prog
Proof
  simp[asm_static_wf_iff_tbl] >> strip_tac >>
  metis_tac[codegen_assembly_no_data_label,
    SIMP_RULE std_ss [unit_shape_ok_at_o1, sym_unit_static_ok_at_o1]
      (Q.INST [`sh` |-> `ShapeO1`] codegen_asm_static_wf_tbl)]
QED

Theorem exec_stack_op_label:
  MEM (AsmLabel l) (exec_stack_op fmp op) <=> op = SOLabel l
Proof
  Cases_on `op` >> simp[exec_stack_op_def, MEM_REPLICATE, EQ_SYM_EQ] >>
  rename1 `SOPush operand` >> Cases_on `operand` >>
  simp[exec_stack_op_def]
QED

Theorem execute_plan_label:
  MEM (AsmLabel l) (execute_plan fmp ops) <=> MEM (SOLabel l) ops
Proof
  simp[execute_plan_def, MEM_FLAT, MEM_MAP] >>
  metis_tac[exec_stack_op_label]
QED
