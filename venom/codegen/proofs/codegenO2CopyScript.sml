Theory codegenO2Copy
Ancestors
  codegenSymO2Mode codegenSymRel codegenSymOwnRel o2UnitShapeDefs unitShapeDefs
  venomState venomWf venomInst stackPlanTypes stackPlanGen list words arithmetic

Theorem fn_shape_codecopy_own_source_o2:
  fn_shape_ok_at ShapeO2 fn /\ fn_inst_wf fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = CODECOPY ==>
  ?dst src sz. inst.inst_operands = [dst; src; sz] /\
    ((?l. src = Label l) \/
     (?x l z. src = Var x /\ data_ptr_var fn l z x) \/
     (~is_label_operand src /\
      !x. src = Var x ==> (!l z. ~data_ptr_var fn l z x) /\ ~retpc_var fn x))
Proof
  strip_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `opaque_use_ok fn` by fs[fn_shape_ok_at_def] >>
  `LENGTH inst.inst_operands = 3` by gvs[inst_wf_def] >>
  gvs[LENGTH_EQ_NUM_compute] >>
  rename1 `inst.inst_operands = [dst; src; sz]` >>
  `!x. src = Var x ==> ~retpc_var fn x` by
    (rpt strip_tac >>
     qpat_x_assum `opaque_use_ok fn`
       (mp_tac o REWRITE_RULE [opaque_use_ok_def]) >>
     disch_then (qspecl_then [`inst`, `x`] mp_tac) >>
     simp[retpc_use_ok_def]) >>
  Cases_on `src` >> gvs[is_label_operand_def] >>
  metis_tac[]
QED
