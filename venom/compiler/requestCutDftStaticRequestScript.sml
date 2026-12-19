Theory requestCutDftStaticRequest
Ancestors
  dftGasInvTraceOrder[qualified,ignore_grammar]
  dftStaticAbortCompletion dftStaticAbortExtension dftStaticAbortTrace dftGasInvExtraction
  dftGasInvRequestFields dftGasInvCrossingProbe dftScheduleOrder dftRunRel
  dftGasOracleDefs o1PassContract unitShapeDefs contextCodegenRel
  venomEffects venomInst venomState venomWf passSharedDefs pred_set list
  staticAbortDefs

(* The static-write alternative at a scheduled observation cannot precede
   an external request that has already reached its scheduled cursor. *)
Theorem external_static_write_must_order:
  is_ext_call_op obs.inst_opcode /\ static_abort_terminal_opcode x.inst_opcode ==>
  dft_must_order x obs
Proof
  strip_tac >>
  `read_effects obs.inst_opcode = all_effects` by
    (Cases_on `obs.inst_opcode` >> gvs[is_ext_call_op_def, read_effects_def]) >>
  fs[static_abort_terminal_opcode_def, MEM] >> gvs[dft_must_order_def, write_effects_def, all_effects_def, DISJOINT_INSERT]
QED
