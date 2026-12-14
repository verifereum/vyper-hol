Theory codegenO2DataRefsTrial
Ancestors
  codegenSymO2Mode codegen codegenAsmStaticWf codegenAsmProgOk
  venomCompilerWf o2DataLayout asmIR asmWf list

Definition asm_data_refs_defined_def:
  asm_data_refs_defined prog <=>
    let symbols = FLAT (MAP asm_defined_symbols prog) in
      EVERY (\i. case i of AsmDataLabel l => MEM l symbols | _ => T) prog
End

Triviality asm_data_refs_defined_mem:
  asm_data_refs_defined prog <=>
  !l. MEM (AsmDataLabel l) prog ==> MEM l (FLAT (MAP asm_defined_symbols prog))
Proof
  simp[asm_data_refs_defined_def, EVERY_MEM] >>
  eq_tac >> strip_tac
  >- (gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  Cases >> simp[]
QED

Triviality data_segment_label_items:
  MEM (AsmDataLabel l) (data_segment_asm ds) <=>
  ?section. MEM section ds /\ MEM (DataLabel l) section.ds_items
Proof
  simp[data_segment_asm_def, data_section_asm_def, MEM_FLAT, MEM_MAP,
       PULL_EXISTS] >>
  `!item. AsmDataLabel l =
      (case item of DataBytes bs => AsmDataItem bs | DataLabel target => AsmDataLabel target)
      <=> item = DataLabel l` by (Cases >> simp[EQ_SYM_EQ]) >>
  metis_tac[]
QED

Triviality data_segment_header_items:
  MEM (AsmDataHeader l) (data_segment_asm ds) <=>
  ?section. MEM section ds /\ section.ds_label = l
Proof
  simp[data_segment_asm_def, data_section_asm_def, MEM_FLAT, MEM_MAP,
       PULL_EXISTS] >>
  `!item.
      (case item of DataBytes bs => AsmDataItem bs | DataLabel target => AsmDataLabel target)
      <> AsmDataHeader l` by (Cases >> simp[EQ_SYM_EQ]) >>
  metis_tac[]
QED

Triviality execute_plan_no_data_header:
  ~MEM (AsmDataHeader l) (execute_plan fmp ops)
Proof
  mp_tac execute_plan_no_data >>
  simp[EVERY_MEM] >> metis_tac[is_data_inst_def]
QED

Triviality namespace_not_data_header:
  unit_data_refs_ok unit /\ MEM l (unit_label_namespace unit) ==>
    l <> "code_end" /\
    ~MEM (AsmDataHeader l) (data_segment_asm unit.cu_data_segment)
Proof
  simp_tac bool_ss [data_segment_header_items, unit_data_refs_ok_def] >>
  metis_tac[]
QED

Theorem codegen_assembly_data_refs_emitted:
  codegen_assembly rpolicy unit = SOME prog /\
  asm_data_refs_defined prog /\ sym_unit_static_ok_at ShapeO2 unit ==>
  data_refs_emitted unit prog
Proof
  simp[data_refs_emitted_def, asm_data_refs_defined_mem,
       asm_defined_symbols_mem, sym_unit_static_ok_at_def] >>
  strip_tac >>
  `?cp. prog = execute_plan cp.cp_initial_fmp (context_plan_ops cp) ++
               data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"]`
    by (qpat_x_assum `codegen_assembly _ _ = _` mp_tac >>
        simp[codegen_assembly_def, AllCaseEqs()] >> rw[] >>
        rename1 `execute_plan pplan.cp_initial_fmp (context_plan_ops pplan)` >>
        qexists_tac `pplan` >> simp[]) >>
  rpt strip_tac >>
  `MEM l (unit_label_namespace unit)`
    by (fs[unit_data_labels_consistent_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM (AsmDataLabel l) prog`
    by (qpat_x_assum `prog = _` (fn th => simp[th, data_segment_label_items]) >>
        disj2_tac >> qexists_tac `section` >> simp[]) >>
  `~MEM (AsmDataHeader l) prog`
    by (drule_all namespace_not_data_header >> strip_tac >>
        qpat_x_assum `prog = _` (fn th => simp[th, execute_plan_no_data_header])) >>
  metis_tac[]
QED
