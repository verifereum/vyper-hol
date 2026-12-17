Theory dftCreateHaltWindowWitnessTypes
Ancestors
  dftCreateHaltWindow dftCreateHaltCore decodeAbortDefs sorting

val revised_window = ``
  !ws front s r tv n.
    (!i. kept i <=> ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                 DISJOINT (set i.inst_outputs) dirty) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb.bb_instructions = front ++ ws ++ c :: back /\
    s.vs_inst_idx = LENGTH front /\ j = LENGTH front + LENGTH ws /\
    tv SUBSET dirty /\
    (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
    s with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx;
             vs_outcomes := r.vs_outcomes;
             vs_gas_readings := r.vs_gas_readings|> = r /\
    s.vs_outcomes = TAKE n r.vs_outcomes /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) <= n /\
    gas_ahead_agree orc p d fn s /\
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\
               Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
    EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
               ~DISJOINT (set (inst_uses i)) dirty ==>
               set i.inst_outputs SUBSET dirty /\
               write_effects i.inst_opcode = empty_effects /\
               ~MEM i.inst_opcode [CREATE; CREATE2] /\
               ~is_alloca_op i.inst_opcode) ws /\
    (!a i b v. ws ++ [c] = a ++ i :: b /\ MEM v (inst_uses i) ==>
       v IN FDOM s.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a) /\
    (!i l. MEM i (ws ++ [c]) /\ MEM (Label l) i.inst_operands ==>
           l IN FDOM s.vs_labels) /\
    (!a i b ra cut. ws = a ++ i :: b /\ kept i /\
       Eff_MEMORY IN read_effects i.inst_opcode /\
       inv_ev_ftrace orc p d C (FILTER kept a) r ra /\
       cut = (ra with vs_inst_idx := LENGTH front + LENGTH a) ==>
       in_revert_forward fn cut \/
       EVERY (\(off,len). len = 0 \/ off + len <= eom \/
                         w2n cut.vs_initial_fmp <= off) (inst_mem_ranges i cut) \/
       (MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
        ?m u out. read_window_anchored bb.bb_instructions cut.vs_inst_idx m /\
          step_inst_base i cut = OK u /\ i.inst_outputs = [out] /\
          (!w. pure_decode_run
            (TAKE (m - cut.vs_inst_idx) (DROP (SUC cut.vs_inst_idx) bb.bb_instructions))
            (update_var out w u with vs_inst_idx := SUC cut.vs_inst_idx)) /\
          (!p v. cut.vs_inst_idx < p /\ p <= m /\
             MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
             ~(?q. cut.vs_inst_idx <= q /\ q < p /\
                   MEM v (EL q bb.bb_instructions).inst_outputs) ==>
             v NOTIN dirty))) /\
    MEM c.inst_opcode [CREATE; CREATE2] /\ DISJOINT (set (inst_uses c)) dirty /\
    (?rc. inv_ev_ftrace orc p d C (FILTER kept ws) r rc /\
          lowered_mem_fact eom C' fn c (rc with vs_inst_idx := j) /\
          ?u. step_inst_base c
                (rc with vs_outcomes :=
                   TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws))
                        rc.vs_outcomes) = Abort ExHalt_abort u) ==>
    create_halt_run (lowered_mem_fact eom C') fn bb j tv s
``;

val source_decoder_window = ``
  o1_ctx_shape C /\ MEM fn C.ctx_functions /\ dft_fn_rel fn (dft_fn fn) /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb (dft_fn fn).fn_blocks = SOME bt /\
  s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
  MEM bb fn.fn_blocks /\ bb.bb_instructions = pseudos ++ (srcpre ++ i::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\x. is_pseudo x.inst_opcode) pseudos /\
  EVERY (\x. ~is_pseudo x.inst_opcode) (srcpre ++ i::srcpost) /\
  MAP (\x. x.inst_id) bt.bb_instructions =
    MAP (\x. x.inst_id) (pseudos ++ (consumed ++ i::later)) /\
  PERM (consumed ++ i::later) (srcpre ++ i::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ i::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 t /\ t.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
  srcpost = before_create ++ c::after_create /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  (!v. v IN dirty ==> ?x. MEM x after_create /\ MEM v x.inst_outputs) /\
  decode_read_at fn i sS ==>
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ?m u out. read_window_anchored bt.bb_instructions t.vs_inst_idx m /\
    step_inst_base i t = OK u /\ i.inst_outputs = [out] /\
    (!w. pure_decode_run
      (TAKE (m - t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bt.bb_instructions))
      (update_var out w u with vs_inst_idx := SUC t.vs_inst_idx)) /\
    (!p v. t.vs_inst_idx < p /\ p <= m /\
       MEM (Var v) (EL p bt.bb_instructions).inst_operands /\
       ~(?q. t.vs_inst_idx <= q /\ q < p /\
             MEM v (EL q bt.bb_instructions).inst_outputs) ==>
       v NOTIN dirty)
``;
