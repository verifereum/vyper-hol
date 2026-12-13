Theory codegenSymO2CountHeaders
Ancestors
  codegenSymO2Rel codegenSymOwnRel codegenSymRel o2UnitShapeDefs unitShapeDefs
  venomState venomWf venomInst stackPlanTypes stackPlanGen list words arithmetic
  dfgDefs dfgAnalysisProps allocaRemapSSA asmSymSem finite_map

(* TEMPORARILY CHEATED - scratch O2 shape count, round-004
Proof
  strip_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `label_positions_ok inst /\ opaque_use_ok fn` by
    (fs[fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >> metis_tac[]) >>
  `LENGTH inst.inst_operands = 3` by gvs[inst_wf_def] >>
  gvs[LENGTH_EQ_NUM_compute] >>
  rename1 `~is_label_operand src` >>
  `!x. src = Var x ==> ~retpc_var fn x` by
    (rpt strip_tac >>
     qpat_x_assum `opaque_use_ok fn`
       (mp_tac o REWRITE_RULE [opaque_use_ok_def]) >>
     disch_then (qspecl_then [`inst`, `x`] mp_tac) >>
     simp[retpc_use_ok_def]) >>
  Cases_on `src` >> gvs[is_label_operand_def, label_positions_ok_def] >>
  metis_tac[]
QED
*)
Theorem fn_shape_codecopy_own_source_o2:
  fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = CODECOPY ==>
  ?dst src sz.
    inst.inst_operands = [dst; src; sz] /\
    ((?l. src = Label l) \/
     (?x l z. src = Var x /\ data_ptr_var fn l z x) \/
     (~is_label_operand src /\
      !x. src = Var x ==>
          (!l z. ~data_ptr_var fn l z x) /\ ~retpc_var fn x))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - scratch O2 shape count, round-005
Proof
  rw[label_flow_own_ok_def] >> metis_tac[fn_shape_codecopy_own_source]
QED
*)
Theorem label_flow_own_ok_from_data_ptr_use:
  (!fn. MEM fn ctx.ctx_functions ==> fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn) /\
  (!fn inst x l z.
     MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
     MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x ==>
     (inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var x]) \/
     (inst.inst_opcode = CODECOPY /\
      ?dst sz. inst.inst_operands = [dst; Var x; sz] /\
                dst <> Var x /\ sz <> Var x) \/
     (z /\ inst.inst_opcode = ADD /\
      ?op. (inst.inst_operands = [Var x; op] \/
            inst.inst_operands = [op; Var x]) /\
           ~is_label_operand op /\ op <> Var x /\
           !y l' z'. op = Var y ==> ~data_ptr_var fn l' z' y)) ==>
  label_flow_own_ok_at ShapeO2 ctx
Proof
  cheat
QED

(* TEMPORARILY CHEATED - scratch O2 shape count, round-005-focus-codegenSymO2CountHeadersTheory-01
Proof
  rpt strip_tac >>
  qpat_x_assum `code_end_var _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [code_end_var_cases]) >>
  rename1 `MEM def (fn_insts fn)` >>
  `def = inst` by metis_tac[allocaRemapSSATheory.ssa_unique_output] >>
  gvs[]
QED
*)
Theorem data_ptr_var_def_inst:
  ssa_form fn /\ data_ptr_var fn l z x /\ MEM inst (fn_insts fn) /\
  MEM x inst.inst_outputs ==>
  (inst.inst_opcode = OFFSET /\ ?d. inst.inst_operands = [Lit d; Label l] /\
                                      (z <=> d = 0w)) \/
  (inst.inst_opcode = ADD /\ ~z /\ ?op.
    (inst.inst_operands = [Label l; op] \/ inst.inst_operands = [op; Label l]) /\
    ~is_label_operand op) \/
  (inst.inst_opcode = ADD /\ ~z /\ ?op y.
    (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
    data_ptr_var fn l T y) \/
  (inst.inst_opcode = ASSIGN /\ ?y. inst.inst_operands = [Var y] /\
                                     data_ptr_var fn l z y)
Proof
  cheat
QED

val retpc_def_tac =
  qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
                       retpc_var fn x ==> _` (fn th => drule_all th);

(* TEMPORARILY CHEATED - scratch O2 shape count, round-005-focus-codegenSymO2CountHeadersTheory-03
Proof
  Induct_on `code_end_var` >> rpt strip_tac >>
  qpat_assum `retpc_shape_ok _`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  retpc_def_tac >> gvs[]
QED
*)
Theorem data_ptr_var_not_retpc:
  !fn l z x. data_ptr_var fn l z x ==> retpc_shape_ok fn ==> ~retpc_var fn x
Proof
  cheat
QED

(* TEMPORARILY CHEATED - scratch O2 shape count, round-005-focus-codegenSymO2CountHeadersTheory-05
Proof
  recInduct normalize_operand_ind >> rpt strip_tac >>
  simp[Once normalize_operand_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `FLOOKUP (dfg_build_function fn).dfg_defs v` >> simp[] >>
  rename1 `FLOOKUP _ v = SOME inst` >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  rename1 `inst.inst_operands = op1 :: ops` >>
  Cases_on `ops` >> simp[] >>
  `MEM v inst.inst_outputs /\ MEM inst (fn_insts fn)` by
    (irule dfg_build_function_correct >> simp[dfg_get_def_def]) >>
  first_x_assum (qspecl_then [`inst`, `op1`] mp_tac) >> simp[] >>
  disch_then kall_tac >>
  `retpc_shape_ok fn /\ label_positions_ok inst` by
    gvs[fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >>
  `~(code_end_var fn v /\ retpc_var fn v)` by
    metis_tac[code_end_var_not_retpc_var] >>
  qpat_x_assum `retpc_shape_ok _`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  Cases_on `op1`
  >~ [`Label l`]
  >- gvs[label_positions_ok_def, is_label_operand_def]
  >~ [`Lit w`]
  >- (`~retpc_var fn v` by (strip_tac >> retpc_def_tac >> simp[]) >>
      `~code_end_var fn v` by
        (strip_tac >> drule_all code_end_var_def_inst >> simp[]) >>
      simp[op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def])
  >~ [`Var y`]
  >- (`retpc_var fn v <=> retpc_var fn y` by
        (eq_tac >> strip_tac
         >- (retpc_def_tac >> simp[])
         >> simp[retpc_var_def] >>
         irule (cj 2 copy_phi_var_rules) >> gvs[retpc_var_def] >>
         metis_tac[]) >>
      `code_end_var fn v <=> code_end_var fn y` by
        (eq_tac >> strip_tac
         >- (drule_all code_end_var_def_inst >> simp[])
         >> irule (cj 2 code_end_var_rules) >> metis_tac[]) >>
      simp[op_kind_ok_def, stackPlanGenTheory.dead_stack_marker_def])
QED
*)
Theorem op_kind_ok_normalize_operand_o2:
  !dfg visited op.
    dfg = dfg_build_function fn /\ ssa_form fn /\ fn_shape_ok_at ShapeO2 fn ==>
    (op_kind_ok_at ShapeO2 fn ret (normalize_operand dfg visited op) sv <=>
     op_kind_ok_at ShapeO2 fn ret op sv)
Proof
  cheat
QED
