(* Normalize named instruction layouts before invoking the selected emitter.
   slo is the execution/concretization map; vlo is the source-value map. *)
Theory symEmitNamedDispatch
Ancestors symInstKinds codegenSymRel asmSem finite_map list codegenSymO2Mode
  djmpStepFacts o2UnitShapeDefs

Theorem named_codecopy_selection_shape:
  inst_wf inst /\ inst.inst_opcode = CODECOPY /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) ==>
  ?dst src sz. inst.inst_operands = [dst;src;sz] /\
    inst.inst_outputs = [] /\ selected = [sz;src;dst]
Proof
  strip_tac >>
  gvs[venomWfTheory.inst_wf_def, stackPlanGenTheory.compute_operands_def,
    venomEffectsTheory.is_commutative_def, venomInstTheory.python_stack_operands_def,
    venomInstTheory.ir_specific_operand_order_def, LENGTH_EQ_NUM_compute]
QED

Triviality named_add_selection_shape:
  inst_wf inst /\ inst.inst_opcode = ADD /\
  (inst.inst_operands = [a; b] \/ inst.inst_operands = [b; a]) /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) ==>
  (?x. inst.inst_outputs = [x]) /\
  (selected = [a; b] \/ selected = [b; a])
Proof
  strip_tac >>
  gvs[venomWfTheory.inst_wf_def, stackPlanGenTheory.compute_operands_def,
    venomInstTheory.python_stack_operands_def,
    venomInstTheory.ir_specific_operand_order_def, LENGTH_EQ_NUM_compute]
QED

Theorem numeric_add_label_free:
  label_positions_ok inst /\ inst.inst_opcode = ADD /\
  ~(?op. inst.inst_operands = [Label "code_end"; op]) ==>
  EVERY (\op. ~is_label_operand op) inst.inst_operands
Proof
  strip_tac >> gvs[unitShapeDefsTheory.label_positions_ok_def] >>
  last_x_assum mp_tac >>
  rpt BasicProvers.TOP_CASE_TAC >> gvs[stackPlanTypesTheory.is_label_operand_def]
QED

Triviality named_pointer_add_case:
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  venom_to_evm_name inst.inst_opcode = SOME name /\
  ptr_output_inst_at sh fn inst ==>
  inst.inst_opcode = ADD /\
  ((?op. inst.inst_operands = [Label "code_end"; op] \/
         (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) \/
   (sh = ShapeO2 /\ ?y op l. data_ptr_var fn l T y /\
     (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y])))
Proof
  Cases_on `sh` >- simp[PULL_EXISTS] >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> OFFSET` by
    (strip_tac >> fs[asmIRTheory.venom_to_evm_name_def]) >>
  qpat_x_assum `ptr_output_inst_at _ _ _` mp_tac >>
  simp[ptr_output_inst_at_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (DISJ_CASES_THEN2 (qx_choose_then `l` (qx_choose_then `op` assume_tac)) assume_tac)) >>
  simp[]
  >- (drule_all fn_shape_ok_at_add_label_positions >> simp[] >>
      disch_then (DISJ_CASES_THEN2 assume_tac
        (qx_choose_then `other` strip_assume_tac))
      >- (disj1_tac >> CCONTR_TAC >>
          `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
            (irule numeric_add_label_free >> simp[] >> metis_tac[]) >>
          qpat_x_assum `(_ = [Label l; op] \/ _) /\ _` strip_assume_tac >>
          fs[stackPlanTypesTheory.is_label_operand_def]) >>
      disj1_tac >> qexists `other` >> simp[]) >>
  metis_tac[]
QED

Theorem sym_named_source_emit_dispatch_at:
  ss.sym_base.as_pc = cs.as_pc /\
  asm_block_at p cs.as_pc [AsmOp name] /\
  asm_step slo o2pc (AsmOp name) cs = AsmOK cs' /\
  venom_to_evm_name inst.inst_opcode = SOME name /\ inst_wf inst /\
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  (ef_read0 inst.inst_opcode ==> inst.inst_operands = []) /\
  (selected = compute_operands inst \/
   (is_commutative inst.inst_opcode /\ 2 <= LENGTH (compute_operands inst) /\
    selected = TAKE (LENGTH (compute_operands inst) - 2) (compute_operands inst) ++
      [EL (LENGTH (compute_operands inst) - 1) (compute_operands inst);
       EL (LENGTH (compute_operands inst) - 2) (compute_operands inst)])) /\
  ps.ps_stack = residual ++ selected /\
  EVERY (\op. op <> dead_stack_marker) selected /\
  (!op. MEM op selected ==>
    eval_operand op (frame_view fn ra vs with vs_memory := m) =
    operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
  qs = ps with ps_stack := FOLDL (\stk out. stack_push (Var out) stk)
    (stack_pop (LENGTH selected) ps.ps_stack) inst.inst_outputs /\
  (case sh of
     ShapeO1 => !dst x sz w off. inst.inst_opcode = CODECOPY /\
       inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
       eval_operand (Var x) vs = SOME w /\ FLOOKUP slo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2
   | ShapeO2 => !dst x sz l z w off. inst.inst_opcode = CODECOPY /\
       inst.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
       eval_operand (Var x) vs = SOME w /\ FLOOKUP slo l = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2) /\
  (!dst src sz. inst.inst_opcode = CODECOPY /\
    inst.inst_operands = [dst;src;sz] /\ inst.inst_outputs = [] /\
    selected = [sz;src;dst] /\ ps.ps_stack = residual ++ [sz;src;dst] /\
    EVERY (\op. op <> dead_stack_marker) inst.inst_operands /\
    (!op. MEM op inst.inst_operands ==>
      eval_operand op (frame_view fn ra vs with vs_memory := m) =
      operand_val (frame_view fn ra vs with vs_memory := m) vlo op) /\
    (case sh of
       ShapeO1 => !x w off. src = Var x /\ code_end_var fn x /\
         eval_operand src vs = SOME w /\ FLOOKUP slo "code_end" = SOME off ==>
         w2n (w - n2w off) < dimword (:256) DIV 2
     | ShapeO2 => !x l z w off. src = Var x /\ data_ptr_var fn l z x /\
         eval_operand src vs = SOME w /\ FLOOKUP slo l = SOME off ==>
         w2n (w - n2w off) < dimword (:256) DIV 2) /\
    qs = ps with ps_stack := stack_pop 3 ps.ps_stack /\
    asm_block_at p cs.as_pc [AsmOp "CODECOPY"] /\
    asm_step slo o2pc (AsmOp "CODECOPY") cs = AsmOK cs' ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret srest qs ss') /\
  (!op x. inst.inst_opcode = ADD /\
    (inst.inst_operands = [Label "code_end"; op] \/
     (sh = ShapeO2 /\ inst.inst_operands = [op; Label "code_end"])) /\
    inst.inst_outputs = [x] /\
    (selected = [op;Label "code_end"] \/ selected = [Label "code_end";op]) /\
    name = "ADD" /\ asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] /\
    qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret srest qs ss') /\
  (!y op x. sh = ShapeO2 /\ inst.inst_opcode = ADD /\
    (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
    (?l. data_ptr_var fn l T y) /\ inst.inst_outputs = [x] /\
    (selected = [op; Var y] \/ selected = [Var y; op]) /\
    name = "ADD" /\ asm_block_at p ss.sym_base.as_pc [AsmOp "ADD"] /\
    qs = ps with ps_stack := stack_push (Var x) (stack_pop 2 ps.ps_stack) ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret srest qs ss') /\
  (!x. inst.inst_opcode = CODESIZE /\ inst.inst_operands = [] /\
    inst.inst_outputs = [x] /\
    qs = ps with ps_stack := stack_push (Var x) ps.ps_stack /\
    asm_block_at p cs.as_pc [AsmOp "CODESIZE"] /\
    asm_step slo o2pc (AsmOp "CODESIZE") cs = AsmOK cs' ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret srest qs ss') /\
  (inst.inst_opcode <> CODECOPY /\ inst.inst_opcode <> CODESIZE /\
    ~ptr_output_inst_at sh fn inst ==>
    ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
      ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret srest qs ss') ==>
  ?ss'. sym_steps_mode_at sh allow_own p env own 1 ss = SymOK ss' /\ R cs' ss' /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\ sym_kinds_ok_at sh cplan fn ret srest qs ss'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `inst.inst_opcode = CODECOPY`
  >- (drule_all named_codecopy_selection_shape >>
      disch_then (qx_choose_then `dst` (qx_choose_then `src` (qx_choose_then `sz` strip_assume_tac))) >>
      qpat_x_assum `!dst src sz. _ ==> ?ss'. _` (qspecl_then [`dst`, `src`, `sz`] irule) >>
      Cases_on `sh` >>
      fs[asmIRTheory.venom_to_evm_name_def, venomEffectsTheory.is_commutative_def,
         EVERY_MEM, MEM] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = CODESIZE`
  >- (gvs[asmIRTheory.venom_to_evm_name_def, venomWfTheory.inst_wf_def,
           stackPlanGenTheory.compute_operands_def, venomInstTheory.python_stack_operands_def,
           venomInstTheory.ir_specific_operand_order_def, LENGTH_EQ_NUM_compute,
           stackModelTheory.stack_pop_def, opcodeClassTheory.ef_read0_def] >> metis_tac[]) >>
  Cases_on `ptr_output_inst_at sh fn inst`
  >- (drule_all named_pointer_add_case >>
      disch_then (CONJUNCTS_THEN2 assume_tac
        (DISJ_CASES_THEN2 (qx_choose_then `op` assume_tac)
          (CONJUNCTS_THEN2 assume_tac (qx_choose_then `y` (qx_choose_then `op`
            (qx_choose_then `l` (CONJUNCTS_THEN assume_tac)))))))
      >- (mp_tac (Q.INST [`a` |-> `Label "code_end"`, `b` |-> `op`,
            `inst` |-> `inst`, `selected` |-> `selected`]
            named_add_selection_shape) >>
          impl_tac >- (rpt conj_tac >> asm_rewrite_tac [] >> metis_tac[]) >>
          disch_then (CONJUNCTS_THEN2 (qx_choose_then `x` assume_tac) assume_tac) >>
          qpat_x_assum `!op x. _ ==> ?ss'. _` (qspecl_then [`op`, `x`] irule) >>
          fs[asmIRTheory.venom_to_evm_name_def] >> metis_tac[]) >>
      mp_tac (Q.INST [`a` |-> `Var y`, `b` |-> `op`,
        `inst` |-> `inst`, `selected` |-> `selected`]
        named_add_selection_shape) >>
      impl_tac >- asm_rewrite_tac [] >>
      disch_then (CONJUNCTS_THEN2 (qx_choose_then `x` assume_tac) assume_tac) >>
      qpat_x_assum `!y op x. _ ==> ?ss'. _` (qspecl_then [`y`, `op`, `x`] irule) >>
      fs[asmIRTheory.venom_to_evm_name_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sym_named_source_emit_dispatch =
  PURE_REWRITE_RULE [sym_steps_mode_at_o1, sym_kinds_ok_at_o1, fn_shape_ok_at_o1,
    ptr_output_inst_at_o1, TypeBase.case_def_of ``:shape_level``,
    TypeBase.distinct_of ``:shape_level``, AND_CLAUSES, OR_CLAUSES, IMP_CLAUSES, FORALL_SIMP]
    (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
      sym_named_source_emit_dispatch_at)
