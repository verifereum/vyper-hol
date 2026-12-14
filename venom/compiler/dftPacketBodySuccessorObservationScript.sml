Theory dftPacketBodySuccessorObservation
Ancestors
  gasFocusHistoricalReplay dftGasFromListTraceDefs dftPacketNativePrefixFacts
  dftRunRel dftStructural venomWf venomInst venomState list rich_list

(* The packet already supplies two successful replay folds.  Comparing those
   folds does not require generating an extra source execution. *)
Theorem dft_packet_body_successor_observation:
  !C C' sf tf bb bt name ps xs ys be u v gs p d
    source_fuel target_fuel orc q k inst.
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    dft_fn_rel sf tf /\ MEM bb sf.fn_blocks /\
    lookup_block name sf.fn_blocks = SOME bb /\
    lookup_block name tf.fn_blocks = SOME bt /\
    bb.bb_instructions = ps ++ xs /\ bt.bb_instructions = ps ++ ys /\
    EVERY (\x. is_pseudo x.inst_opcode) ps /\
    EVERY (\x. ~is_pseudo x.inst_opcode) xs /\ bb_well_formed bt /\
    dft_remaining_inv sf bb xs be /\ be.vs_inst_idx = LENGTH ps /\
    q < LENGTH xs /\ k < LENGTH ys /\ EL q xs = inst /\ EL k ys = inst /\
    EVERY (\x. ~is_terminator x.inst_opcode) (TAKE q xs) /\
    FOLDR (dft_exec_cons source_fuel C) OK (TAKE q xs)
      (be with vs_gas_readings := gs) = OK u /\
    FOLDR (dft_exec_cons target_fuel C') OK (TAKE k ys) be = OK v /\
    trace_agrees orc (trace_block p d source_fuel C sf
      (bb with bb_instructions := TAKE (LENGTH ps + q) bb.bb_instructions)
      (be with vs_gas_readings := gs)) /\
    trace_agrees orc (trace_block p d target_fuel C' tf
      (bt with bb_instructions := TAKE (LENGTH ps + k) bt.bb_instructions) be) ==>
    (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op v) /\
    u.vs_initial_fmp = v.vs_initial_fmp
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (\x. ~is_terminator x.inst_opcode) (TAKE k ys)` by
    (irule dft_packet_native_prefix_nonterminating >> metis_tac[]) >>
  `ALL_DISTINCT xs` by fs[dft_remaining_inv_def] >>
  irule focus_historical_native_observation >>
  rpt (first_assum (irule_at Any)) >> simp[]
QED
