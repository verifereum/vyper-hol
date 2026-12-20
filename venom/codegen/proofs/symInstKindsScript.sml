(* Kind boundaries shared by symbolic instruction and control-flow proofs. *)
Theory symInstKinds
Ancestors
  codegenSymRel codegenSymOwnRel genFrameSim frameViewFacts unitShapeDefs
  contextCodegenRel frameRel asmSymSem list codegenSymO2Rel djmpStepFacts

Theorem op_kind_ok_word:
  ~retpc_var fn x /\ ~data_ptr_at sh fn x ==>
  op_kind_ok_at sh fn ret (Var x) (Val w)
Proof
  Cases_on `sh` >> simp[op_kind_ok_at_def, op_kind_ok_def]
QED

Theorem ordinary_output_not_code_end_at:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
  inst.inst_opcode <> ASSIGN /\ ~ptr_output_inst_at sh fn inst ==>
  ~data_ptr_at sh fn x
Proof
  Cases_on `sh` >> simp[data_ptr_at_def, ptr_output_inst_at_def] >>
  rpt strip_tac
  >- metis_tac[code_end_var_def_inst] >>
  drule_all data_ptr_var_def_inst >> metis_tac[]
QED

Theorem ordinary_output_kind_at:
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  MEM x inst.inst_outputs /\ inst.inst_opcode <> RETPC_PARAM /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  ~ptr_output_inst_at sh fn inst ==>
  op_kind_ok_at sh fn ret (Var x) (Val w)
Proof
  metis_tac[op_kind_ok_word, noncopy_output_not_retpc, ordinary_output_not_code_end_at]
QED

Theorem ordinary_output_kind:
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  MEM x inst.inst_outputs /\ inst.inst_opcode <> RETPC_PARAM /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI /\
  (~?op. inst.inst_opcode = ADD /\
         inst.inst_operands = [Label "code_end"; op]) ==>
  op_kind_ok fn ret (Var x) (Val w)
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] ordinary_output_kind_at) >> simp[]
QED

Theorem data_ptr_var_output_kind:
  data_ptr_var fn l z x /\ retpc_shape_ok fn /\
  d < dimword (:256) /\ (z ==> d = 0) ==>
  op_kind_ok_at ShapeO2 fn ret (Var x) (Lab l d)
Proof
  strip_tac >>
  `~retpc_var fn x` by metis_tac[data_ptr_var_not_retpc_var] >>
  simp[op_kind_ok_at_def, data_ptr_at_def] >> metis_tac[]
QED

Theorem spill_region_labels_outside_closure:
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  (!b. ~(r.sr_spill_base <= b /\ b < r.sr_spill_end) ==>
       FLOOKUP after b = FLOOKUP before b) ==>
  !b. ~closure_spill_byte ctx cplan fn.fn_name b ==>
      FLOOKUP after b = FLOOKUP before b
Proof
  metis_tac[closure_spill_byte_own]
QED

Theorem spill_disjoint_range_not_context:
  (len = 0 \/ !r. MEM r cplan.cp_regions ==>
      off + len <= r.sr_spill_base \/ r.sr_spill_end <= off \/
      r.sr_spill_end <= r.sr_spill_base) /\
  in_mem_range off len b ==> ~context_spill_byte cplan b
Proof
  rw[in_mem_range_def, context_spill_byte_def] >> gvs[] >>
  spose_not_then strip_assume_tac >> first_x_assum drule >> decide_tac
QED

Theorem spill_disjoint_ranges_no_labels:
  EVERY (\(off,len). len = 0 \/
    !r. MEM r cplan.cp_regions ==>
        off + len <= r.sr_spill_base \/ r.sr_spill_end <= off \/
        r.sr_spill_end <= r.sr_spill_base) ranges /\
  (!b. b IN FDOM labs ==> context_spill_byte cplan b) /\
  MEM (off,len) ranges /\ in_mem_range off len b ==>
  b NOTIN FDOM labs
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!e. MEM e ranges ==> _` drule >> simp[] >>
  metis_tac[spill_disjoint_range_not_context, arithmeticTheory.ADD_COMM]
QED

Theorem source_read_ranges_no_labels:
  source_memory_reads_disjoint cplan inst vs /\
  sym_kinds_ok cplan fn ret srest ps ss /\
  MEM (off,len) (source_memory_read_ranges inst vs) /\
  in_mem_range off len b ==>
  b NOTIN FDOM ss.sym_mem_labels
Proof
  metis_tac[spill_disjoint_ranges_no_labels, sym_kinds_ok_def,
            source_memory_reads_disjoint_def]
QED

Theorem source_write_ranges_no_labels_at:
  context_source_memory_writes_disjoint cplan inst vs /\
  sym_kinds_ok_at sh cplan fn ret srest ps ss /\
  MEM (off,len) (source_memory_write_ranges inst vs) /\
  in_mem_range off len b ==>
  b NOTIN FDOM ss.sym_mem_labels
Proof
  metis_tac[spill_disjoint_ranges_no_labels, sym_kinds_ok_at_def,
            context_source_memory_writes_disjoint_def]
QED

Theorem assign_output_code_end:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
  inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var y] ==>
  (code_end_var fn x <=> code_end_var fn y)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> drule_all code_end_var_def_inst >> simp[]) >>
  strip_tac >> irule code_end_var_assign >> metis_tac[]
QED

Theorem assign_var_output_kind_at:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
  inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var y] ==>
  (op_kind_ok_at sh fn ret (Var x) sv <=> op_kind_ok_at sh fn ret (Var y) sv)
Proof
  strip_tac >> drule_all assign_output_retpc >>
  Cases_on `sh`
  >- (drule_all assign_output_code_end >>
      simp[op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def]) >>
  `!l z. data_ptr_var fn l z x <=> data_ptr_var fn l z y` by
    (rpt gen_tac >> eq_tac >> strip_tac
     >- (drule_all data_ptr_var_def_inst >> simp[]) >>
     irule (cj 4 codegenO2VarsTheory.data_ptr_var_rules) >> metis_tac[]) >>
  simp[op_kind_ok_at_def, data_ptr_at_def, stackPlanGenTheory.dead_stack_marker_def]
QED

Theorem assign_lit_output_kind_at:
  ssa_form fn /\ MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
  inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Lit v] ==>
  (op_kind_ok_at sh fn ret (Var x) sv <=> op_kind_ok_at sh fn ret (Lit v) sv)
Proof
  strip_tac >>
  `~retpc_var fn x` by (strip_tac >> drule_all retpc_var_output_cases >> simp[]) >>
  Cases_on `sh`
  >- (`~code_end_var fn x` by
        (strip_tac >> drule_all code_end_var_def_inst >> simp[]) >>
      simp[op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def]) >>
  `!l z. ~data_ptr_var fn l z x` by
    (rpt strip_tac >> drule_all data_ptr_var_def_inst >> simp[]) >>
  simp[op_kind_ok_at_def, data_ptr_at_def, stackPlanGenTheory.dead_stack_marker_def]
QED

Theorem data_ptr_add_input_shape:
  label_flow_own_ok_at ShapeO2 ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
  MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x ==>
  z /\ ?op. (inst.inst_operands = [Var x; op] \/ inst.inst_operands = [op; Var x]) /\
     ~is_label_operand op /\ op <> Var x /\
     !y l' z'. op = Var y ==> ~data_ptr_var fn l' z' y
Proof
  simp[Once label_flow_own_ok_at_def] >> strip_tac >>
  qpat_x_assum `!fn inst. _ ==> _` (qspecl_then [`fn`, `inst`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`x`, `l`, `z`] mp_tac) >> simp[]
QED

Theorem data_ptr_add_input_kind:
  label_flow_own_ok_at ShapeO2 ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\ MEM (Var x) inst.inst_operands /\
  ~retpc_var fn x /\ data_ptr_at ShapeO2 fn x /\ op_kind_ok_at ShapeO2 fn ret (Var x) sv ==>
  ?l. sv = Lab l 0 /\ data_ptr_var fn l T x
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `op_kind_ok_at ShapeO2 _ _ _ _` mp_tac >>
  simp[op_kind_ok_at_def, stackPlanGenTheory.dead_stack_marker_def] >>
  disch_then (qx_choose_then `tgt` (qx_choose_then `is_zero` strip_assume_tac)) >>
  drule_all (Q.INST [`l` |-> `tgt`, `z` |-> `is_zero`] data_ptr_add_input_shape) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem ordinary_input_not_code_end_own:
  label_flow_own_ok_at sh ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ MEM (Var x) inst.inst_operands /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> CODECOPY ==>
  ~data_ptr_at sh fn x \/
  (sh = ShapeO2 /\ inst.inst_opcode = ADD /\ ?l. data_ptr_var fn l T x)
Proof
  Cases_on `sh`
  >- (simp[] >> strip_tac >> strip_tac >>
      qpat_x_assum `label_flow_own_ok ctx`
        (mp_tac o REWRITE_RULE [label_flow_own_ok_at_o1, label_flow_own_ok_def]) >>
      disch_then drule_all >> simp[] >> metis_tac[]) >>
  simp[label_flow_own_ok_at_def, data_ptr_at_def] >>
  rpt strip_tac >>
  qpat_x_assum `!fn inst. _ ==> _` (qspecl_then [`fn`, `inst`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `?l z. data_ptr_var fn l z x` >| [ALL_TAC, metis_tac[]] >>
  pop_assum (qx_choose_then `lbl` (qx_choose_then `is_zero` assume_tac)) >>
  first_x_assum (qspecl_then [`x`, `lbl`, `is_zero`] mp_tac) >>
  Cases_on `is_zero` >> simp[] >> metis_tac[]
QED

Theorem ordinary_input_not_code_end:
  label_flow_ok ctx /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ MEM (Var x) inst.inst_operands /\
  inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> CODECOPY ==>
  ~code_end_var fn x
Proof
  metis_tac[label_flow_ok_imp_label_flow_own_ok,
    SIMP_RULE (srw_ss()) [] (Q.INST [`sh` |-> `ShapeO1`] ordinary_input_not_code_end_own)]
QED

Theorem phi_var_output_kind_own_at:
  ssa_form fn /\ retpc_shape_ok fn /\ label_flow_own_ok_at sh ctx /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  MEM x inst.inst_outputs /\ inst.inst_opcode = PHI /\
  MEM (Var y) inst.inst_operands ==>
  (op_kind_ok_at sh fn ret (Var x) sv <=> op_kind_ok_at sh fn ret (Var y) sv)
Proof
  strip_tac >>
  `~ptr_output_inst_at sh fn inst` by (irule not_ptr_output_inst_at_opcode >> simp[]) >>
  `~data_ptr_at sh fn x` by
    (irule ordinary_output_not_code_end_at >> simp[] >> qexists `inst` >> simp[]) >>
  `~data_ptr_at sh fn y` by
    (mp_tac (Q.INST [`sh` |-> `sh`, `ctx` |-> `ctx`, `fn` |-> `fn`,
       `inst` |-> `inst`, `x` |-> `y`] ordinary_input_not_code_end_own) >>
     simp[]) >>
  drule_all frameViewFactsTheory.phi_output_retpc >>
  Cases_on `sh` >> gvs[data_ptr_at_def, op_kind_ok_at_def, op_kind_ok_def,
    stackPlanGenTheory.dead_stack_marker_def]
QED

Theorem phi_var_output_kind_own =
  PURE_REWRITE_RULE [label_flow_own_ok_at_o1, op_kind_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] phi_var_output_kind_own_at)

Theorem phi_var_output_kind:
  ssa_form fn /\ retpc_shape_ok fn /\ label_flow_ok ctx /\
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  MEM x inst.inst_outputs /\ inst.inst_opcode = PHI /\
  MEM (Var y) inst.inst_operands ==>
  (op_kind_ok fn ret (Var x) sv <=> op_kind_ok fn ret (Var y) sv)
Proof
  metis_tac[phi_var_output_kind_own, label_flow_ok_imp_label_flow_own_ok]
QED

Theorem op_kind_ok_numeric_at:
  ~is_label_operand op /\
  (!x. op = Var x ==> ~retpc_var fn x /\ ~data_ptr_at sh fn x) ==>
  (op_kind_ok_at sh fn ret op sv <=> ?w. sv = Val w)
Proof
  Cases_on `sh` >> Cases_on `op` >>
  simp[stackPlanTypesTheory.is_label_operand_def, op_kind_ok_def, op_kind_ok_at_def,
       stackPlanGenTheory.dead_stack_marker_def]
QED

Theorem op_kind_ok_numeric:
  ~is_label_operand op /\
  (!x. op = Var x ==> ~retpc_var fn x /\ ~code_end_var fn x) ==>
  (op_kind_ok fn ret op sv <=> ?w. sv = Val w)
Proof
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] op_kind_ok_numeric_at) >> simp[]
QED

Theorem code_end_add_nonlabel_operand:
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
  (inst.inst_operands = [Label "code_end"; op] \/
   (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) ==>
  ~is_label_operand op
Proof
  strip_tac >> drule_all fn_shape_ok_at_add_label_positions >>
  Cases_on `op` >>
  gvs[stackPlanTypesTheory.is_label_operand_def, Once label_positions_ok_def]
QED

Theorem code_end_add_output_kind:
  retpc_shape_ok fn /\ fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = ADD /\
  (inst.inst_operands = [Label "code_end"; op] \/
   (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) /\
  MEM x inst.inst_outputs /\ d < dimword (:256) ==>
  op_kind_ok_at sh fn ret (Var x) (Lab "code_end" d)
Proof
  Cases_on `sh` >> simp[] >> strip_tac
  >- (`code_end_var fn x` by metis_tac[code_end_var_seed] >>
      gvs[op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def,
          code_end_var_not_retpc_var] >> metis_tac[]) >>
  irule data_ptr_var_output_kind >> simp[] >>
  `~is_label_operand op` by metis_tac[code_end_add_nonlabel_operand] >>
  qexists `F` >> simp[] >>
  irule (cj 2 codegenO2VarsTheory.data_ptr_var_rules) >> metis_tac[]
QED

Theorem code_end_add_offset_frame_view:
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op] ==>
  eval_operand op (frame_view fn ra vs with vs_memory := m) =
  eval_operand op vs
Proof
  strip_tac >> irule eval_operand_frame_view >> gen_tac >> strip_tac >>
  irule ordinary_operand_not_retpc >> simp[] >> qexists `inst` >> simp[]
QED
