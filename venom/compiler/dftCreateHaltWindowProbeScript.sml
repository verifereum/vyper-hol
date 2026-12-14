Theory dftCreateHaltWindowProbe
Ancestors
  createHaltDefs dftGasAheadDefs dftGasInvFlexibleTrace o1PassContract
  venomExecSemantics venomInst venomState venomEffects list

val create_halt_run_window_stmt = Term `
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
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\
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
    (!a i b ra. ws = a ++ i :: b /\ kept i /\
       Eff_MEMORY IN read_effects i.inst_opcode /\
       inv_ev_ftrace orc p d C (FILTER kept a) r ra ==>
       lowered_mem_fact eom C' fn i
         (ra with vs_inst_idx := LENGTH front + LENGTH a)) /\
    MEM c.inst_opcode [CREATE; CREATE2] /\ DISJOINT (set (inst_uses c)) dirty /\
    (?rc. inv_ev_ftrace orc p d C (FILTER kept ws) r rc /\
          lowered_mem_fact eom C' fn c (rc with vs_inst_idx := j) /\
          ?u. step_inst_base c
                (rc with vs_outcomes :=
                   TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws))
                        rc.vs_outcomes) = Abort ExHalt_abort u) ==>
    create_halt_run (lowered_mem_fact eom C') fn bb j tv s`;

Theorem create_halt_window_text = REFL create_halt_run_window_stmt
