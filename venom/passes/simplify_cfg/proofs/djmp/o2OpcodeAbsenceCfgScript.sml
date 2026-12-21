Theory o2OpcodeAbsenceCfg
Ancestors
  venomInst venomEffects cfgNormDefs dftDefs
  o1CfgOpcodePreservation o1DftOpcodePreservation passSharedDefs list

Theorem o2_opcode_absence_cfg_norm:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) /\
  cfg_norm_function_supply s f = SOME (g,rels,s') ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts g)
Proof
  mp_tac (Q.INST [`fn` |-> `f`, `fn'` |-> `g`, `P` |-> `\opc. opc <> op`]
    cfg_norm_function_supply_opcode_predicate) >>
  simp[EVERY_MEM] >> rw[] >> res_tac
QED

Triviality o2_flip_opcode_absence:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ i.inst_opcode <> op /\ is_flippable i.inst_opcode ==>
  (flip_operands i).inst_opcode <> op
Proof
  rw[MEM] >> Cases_on `i.inst_operands` >> fs[flip_operands_def] >>
  Cases_on `t` >> fs[flip_operands_def] >>
  Cases_on `t'` >> fs[flip_operands_def] >>
  Cases_on `i.inst_opcode` >>
  gvs[is_flippable_def, is_commutative_def, is_comparator_def, flip_comparison_opcode_def]
QED

Theorem o2_opcode_absence_dft:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts (dft_fn f))
Proof
  simp[EVERY_MEM] >> strip_tac >> ho_match_mp_tac dft_fn_opcode_predicate >>
  metis_tac[o2_flip_opcode_absence]
QED
