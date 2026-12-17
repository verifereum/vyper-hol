Theory dftGasAheadDefs
Ancestors
  dftGasOracleDefs venomEffects

Definition gas_ahead_agree_def:
  gas_ahead_agree orc p d fn t <=>
    !bb m.
      lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = GAS /\
      EVERY (\i. i.inst_opcode <> INVOKE)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) ==>
      orc (p, d, (EL m bb.bb_instructions).inst_id) =
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                   (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
                t.vs_gas_readings of
        [] => 0w
      | r :: _ => r
End

Definition gas_ahead_agree_upto_def:
  gas_ahead_agree_upto orc p d fn t n <=>
    !bb m.
      lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = GAS /\
      EVERY (\i. i.inst_opcode <> INVOKE)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
      EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
      LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) <= n ==>
      orc (p, d, (EL m bb.bb_instructions).inst_id) =
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                   (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
                t.vs_gas_readings of
        [] => 0w
      | r :: _ => r
End

Theorem gas_ahead_agree_upto_bridge:
  !orc p d fn t n.
    gas_ahead_agree orc p d fn t ==> gas_ahead_agree_upto orc p d fn t n
Proof
  simp[gas_ahead_agree_def, gas_ahead_agree_upto_def] >> metis_tac[]
QED
