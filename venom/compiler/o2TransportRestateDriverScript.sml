Theory o2TransportRestateDriver
Ancestors
  o2FramePullbackTrial ptrDiscipline decodeAbortDefs venomState venomInst list

Definition at_or_stopped_before_def:
  at_or_stopped_before paired deleted fn G tn i s j <=>
    paired i j \/
    decode_stop G tn fn s /\
    ?bb k. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx < k /\ k < LENGTH bb.bb_instructions /\
      paired (EL k bb.bb_instructions) j /\
      !p. s.vs_inst_idx <= p /\ p < k ==> deleted fn (EL p bb.bb_instructions)
End

Definition stop_forward_def:
  stop_forward paired B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ ~paired i j ==>
      decode_stop G' tn' fn' t
End
