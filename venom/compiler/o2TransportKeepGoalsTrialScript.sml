Theory o2TransportKeepGoalsTrial
Ancestors
  o2TransportKeepCutsTrial o2FramePullbackTrial
  o1PassContract ptrDiscipline unitTransformDefs venomWf
  venomInst removeUnusedDefs removeUnusedCorrectnessProofs list pred_set

val keep_chain_oracle_replay_goal = ``
  !C vs' eliminated.
    venom_wf C /\ EVERY wf_ssa C.ctx_functions /\ o1_run_state_ok vs' /\
    set eliminated = remove_unused_all_eliminated_with remove_unused_keep_alloca_op C ==>
    ?vs. gas_variant vs vs' /\
      !D. dead_wf D /\ o1_inv D 2 C vs ==>
        ctx_sim_fuel I D C (remove_unused_context_with remove_unused_keep_alloca_op C) vs vs' /\
        !stk' PG' G' tn' fn' j t.
          frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
            vs' (remove_unused_context_with remove_unused_keep_alloca_op C)
            stk' PG' G' tn' fn' j t ==>
          pullback_at (\G tn fn i s. ~decode_stop G tn fn s) vs C
            (keep_case_pair eliminated $=) stk' PG' G' tn' fn' j t
``;

val keep_guarded_o1_inv_transport_goal = ``
  !C C' vs vs' D eliminated.
    C' = remove_unused_context_with remove_unused_keep_alloca_op C /\
    venom_wf C /\ EVERY wf_ssa C.ctx_functions /\ o1_run_state_ok vs' /\
    set eliminated = remove_unused_all_eliminated_with remove_unused_keep_alloca_op C /\
    gas_variant vs vs' /\ dead_wf D /\ o1_inv D 2 C vs /\
    (!stk' PG' G' tn' fn' j t.
       frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
         vs' C' stk' PG' G' tn' fn' j t ==>
       pullback_at (\G tn fn i s. ~decode_stop G tn fn s) vs C
         (keep_case_pair eliminated $=) stk' PG' G' tn' fn' j t) ==>
    o1_inv D 2 C' vs'
``;

val () = List.app (fn tm => if type_of tm = type_of boolSyntax.T then ()
  else raise Fail "Expected a proposition")
  [keep_chain_oracle_replay_goal, keep_guarded_o1_inv_transport_goal];
