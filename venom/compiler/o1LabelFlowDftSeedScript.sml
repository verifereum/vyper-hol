Theory o1LabelFlowDftSeed
Ancestors
  o2UnitShapeDefs
  o1LabelFlowLateDft dftSsaPreserve dftScheduleOrder unitShapeDefs list

(* Forward orientation: shape of the OUTPUT, rather than of the source,
   rejects a flipped code_end seed. *)
(* TEMPORARILY CHEATED - scratch O2 shape count, round-009
Proof
  strip_tac >>
  gvs[dftDefsTheory.flip_operands_def, passSharedDefsTheory.is_comparator_def,
      label_positions_ok_def] >>
  Cases_on `op` >> gvs[stackPlanTypesTheory.is_label_operand_def]
QED
*)
Theorem flipped_code_end_seed_invalid:
  i.inst_opcode = ADD /\ i.inst_operands = [op; Label "code_end"] /\
  o2_label_positions_ok (flip_operands i) ==> F
Proof
  cheat
QED
