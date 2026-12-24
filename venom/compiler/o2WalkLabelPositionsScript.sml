Theory o2WalkLabelPositions
Ancestors
  o2UnitShapeDefs unitShapeDefs venomInst venomState stackPlanTypes
  o1ContractSueStep list option

Theorem is_label_operand_get_label[local]:
  is_label_operand op <=> IS_SOME (get_label op)
Proof
  Cases_on `op` >> simp[is_label_operand_def, get_label_def]
QED

Theorem o2_label_positions_projection:
  MAP get_label xs = MAP get_label inst.inst_operands /\
  (inst.inst_opcode = OFFSET ==>
     MAP (\op. ?w. op = Lit w) xs =
     MAP (\op. ?w. op = Lit w) inst.inst_operands) ==>
  (o2_label_positions_ok (inst with inst_operands := xs) <=>
   o2_label_positions_ok inst)
Proof
  strip_tac >> drule sue_label_positions_projection >> strip_tac >>
  Cases_on `inst.inst_opcode` >> simp[o2_label_positions_ok_def] >>
  namedCases_on `inst.inst_operands` ["", "a ops"] >>
  namedCases_on `xs` ["", "b new_ops"] >> gvs[]
  >~ [`EVERY is_label_operand _`] >- (
    `LENGTH new_ops = LENGTH ops` by metis_tac[LENGTH_MAP] >>
    `EVERY is_label_operand new_ops <=> EVERY is_label_operand ops` by
      (qpat_x_assum `MAP get_label new_ops = MAP get_label ops`
         (mp_tac o AP_TERM ``EVERY (IS_SOME : string option -> bool)``) >>
       simp_tac bool_ss [EVERY_MAP, combinTheory.o_DEF,
                         GSYM is_label_operand_get_label, ETA_THM]) >>
    Cases_on `ops` >> Cases_on `new_ops` >>
    gvs[is_label_operand_get_label]) >>
  namedCases_on `ops` ["", "c rest"] >>
  namedCases_on `new_ops` ["", "d new_rest"] >> gvs[] >>
  Cases_on `a` >> Cases_on `b` >>
  gvs[get_label_def, is_label_operand_def] >>
  Cases_on `c` >> Cases_on `d` >> gvs[get_label_def] >>
  namedCases_on `rest` ["", "e more"] >>
  namedCases_on `new_rest` ["", "f new_more"] >>
  gvs[is_label_operand_get_label] >>
  Cases_on `more` >> Cases_on `new_more` >> gvs[]
QED

Theorem inst_shape_ok_at_fields:
  i.inst_opcode = j.inst_opcode /\ i.inst_operands = j.inst_operands ==>
  (inst_shape_ok_at sh i <=> inst_shape_ok_at sh j)
Proof
  Cases_on `sh` >> strip_tac >>
  asm_rewrite_tac[inst_shape_ok_at_def, inst_shape_ok_def,
                  o2_label_positions_ok_def, label_positions_ok_def]
QED

Theorem inst_shape_ok_at_operand_projection:
  inst_shape_ok_at sh inst /\
  MAP get_label xs = MAP get_label inst.inst_operands /\
  (inst.inst_opcode = OFFSET ==>
     MAP (\op. ?w. op = Lit w) xs =
     MAP (\op. ?w. op = Lit w) inst.inst_operands) /\
  (inst.inst_opcode = PHI ==> xs = inst.inst_operands) ==>
  inst_shape_ok_at sh (inst with inst_operands := xs)
Proof
  Cases_on `sh`
  >- metis_tac[inst_shape_ok_at_o1, sue_inst_shape_projection] >>
  strip_tac >> drule_all o2_label_positions_projection >> strip_tac >>
  `LENGTH xs = LENGTH inst.inst_operands` by metis_tac[LENGTH_MAP] >>
  fs[inst_shape_ok_at_def] >> metis_tac[LENGTH_NIL]
QED
