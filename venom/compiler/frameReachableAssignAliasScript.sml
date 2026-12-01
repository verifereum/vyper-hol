(* In a reachable frame, two operands that the ASSIGNs before the current
   instruction of the block make the same evaluate to the same value. *)
Theory frameReachableAssignAlias
Ancestors
  ptrDiscipline contextCodegenRel venomExecSemantics venomState venomInst
  venomWf venomExecProofs venomInstProofs venomInstProofs1
  analysisSimProofsBase simplifyCfgFrameRf frameHistoryInstructions
  frameHistoryCfg

(* Not yet proved: stated for the exact-revert-bytes repairs. *)
Theorem frame_reachable_same_after_assigns_eval:
  frame_reachable vs C stk PG G tn fn inst s /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p s = eval_operand q s
Proof
  cheat
QED
