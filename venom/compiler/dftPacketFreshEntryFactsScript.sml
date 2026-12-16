Theory dftPacketFreshEntryFacts
Ancestors
  dftPacketCallKeyFreshness
  dftIndexedExec venomExecSemantics venomExecProofs venomInst list rich_list

(* Before any scheduled instruction is visited, the admissible replay
   prefixes cannot contain an INVOKE. *)
Theorem dft_packet_fresh_prefix_no_invoke:
  k <= LENGTH xs /\
  EVERY (\i. ~is_terminator i.inst_opcode) (TAKE k xs) /\
  (!q. q < k /\ (EL q xs).inst_opcode = INVOKE ==> MEM q (TAKE 0 (row_order:num list))) ==>
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) (TAKE k xs)
Proof
  simp[EVERY_EL, EL_TAKE] >> metis_tac[]
QED

Theorem dft_packet_fresh_gas_keys_distinct:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) ==>
  ALL_DISTINCT (FLAT (GENLIST
    (\q. if (EL q xs).inst_opcode = GAS then [(a,e,(EL q xs).inst_id)] else [])
    (LENGTH xs)))
Proof
  simp[GENLIST_EL_MAP, dftPacketCallKeyFreshnessTheory.fresh_gas_keys_distinct]
QED

Theorem dft_packet_fresh_phi_index:
  bt.bb_instructions = ps ++ ys /\
  EVERY (\i. ~is_pseudo i.inst_opcode) ys ==>
  phi_prefix_length bt.bb_instructions <= LENGTH ps
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) ys` by
    (gvs[EVERY_MEM] >> metis_tac[is_pseudo_def]) >>
  simp[dft_phi_prefix_append, phi_prefix_length_le]
QED
