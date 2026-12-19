Theory djmpStepFacts
Ancestors
  venomExecSemantics venomExecProofs venomLabelOperands venomWf venomState
  venomInst o2UnitShapeDefs o2UnitShapeProps unitShapeDefs stackPlanTypes finite_map list
Libs
  stepInstBaseLib

Theorem step_inst_djmp_ok:
  inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: MAP Label ls ==>
  (step_inst fuel ctx inst s = OK t <=>
   ?a l. eval_operand sel s = SOME a /\
         resolve_label_addr s.vs_labels a = SOME l /\
         MEM l ls /\ t = jump_to l s)
Proof
  simp[step_inst_non_invoke, stepInstBaseLib.opcode_clause ``DJMP``,
       extract_labels_MAP_Label, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem djmp_selector_label:
  resolve_label_addr vs.vs_labels a = SOME l /\
  (!l. FLOOKUP vs.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) ==>
  ?off. FLOOKUP lo l = SOME off /\ a = n2w off
Proof
  strip_tac >> drule resolve_label_addr_some_unique >>
  disch_then (qspec_then `l` assume_tac) >>
  qpat_x_assum `!l. FLOOKUP _ l = _` (qspec_then `l` mp_tac) >>
  Cases_on `FLOOKUP lo l` >> fs[]
QED

Theorem djmp_label_operands[local]:
  !ops. EVERY (\op. IS_SOME (get_label op)) ops ==>
    ?ls. ops = MAP Label ls
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[get_label_def] >>
  strip_tac >> gvs[] >> qexists_tac `s :: ls` >> simp[]
QED

Theorem djmp_successors[local]:
  !ls. MAP THE (FILTER IS_SOME (MAP get_label (MAP Label ls))) = ls
Proof
  Induct >> simp[get_label_def]
QED

Theorem inst_shape_ok_at_djmp:
  inst_wf inst /\ inst_shape_ok_at sh inst /\ inst.inst_opcode = DJMP ==>
  sh = ShapeO2 /\
  ?sel tgts. inst.inst_operands = sel :: MAP Label tgts /\
             ~is_label_operand sel /\ tgts <> [] /\
             get_successors inst = tgts
Proof
  Cases_on `sh` >> simp[inst_shape_ok_at_def, inst_shape_ok_def] >>
  strip_tac >>
  qpat_x_assum `inst_wf _` mp_tac >>
  simp[Once inst_wf_def] >> strip_tac >>
  drule djmp_label_operands >> strip_tac >> gvs[] >>
  fs[Once o2_label_positions_ok_def] >>
  Cases_on `sel` >> gvs[is_label_operand_def, get_successors_def,
    is_terminator_def, get_label_def, djmp_successors]
QED

Theorem fn_shape_ok_at_label_positions:
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\
  ~MEM inst.inst_opcode [DJMP; OFFSET; CODECOPY; ADD] ==>
  label_positions_ok inst
Proof
  strip_tac >>
  `inst_shape_ok_at sh inst` by
    fs[fn_shape_ok_at_components, EVERY_MEM] >>
  gvs[inst_shape_ok_at_regular_opcode, inst_shape_ok_def]
QED

Theorem fn_shape_ok_at_add_label_positions:
  fn_shape_ok_at sh fn /\ MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD ==>
  label_positions_ok inst \/
  (sh = ShapeO2 /\ ?op. inst.inst_operands = [op; Label "code_end"] /\
                        ~is_label_operand op)
Proof
  strip_tac >>
  `inst_shape_ok_at sh inst` by
    fs[fn_shape_ok_at_components, EVERY_MEM] >>
  Cases_on `sh` >> gvs[inst_shape_ok_at_def, inst_shape_ok_def] >>
  qpat_x_assum `o2_label_positions_ok _` mp_tac >>
  simp[Once o2_label_positions_ok_def] >>
  rpt (CASE_TAC >> gvs[is_label_operand_def])
QED
