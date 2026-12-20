Theory o2FrameRunnerStatement
Ancestors
  decodeStopReach
  o2MiddleStretchDefs fmpStageRel gasCount gasOracleReplay
  ptrSafeRun arithmetic rich_list
  ptrDiscipline contextCodegenRel o1LowerDloadShared
  passSimulationDefs venomExecSemantics venomState venomInst finite_map list
  o2RunStackEvents gasEventPadding

Definition frame_gas_link_def:
  frame_gas_link del C fn gs p s t <=>
    (gs = p ++ s.vs_gas_readings \/
     s.vs_gas_readings = [] /\ isPREFIX gs p /\
     EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
    (!fuel. gas_event_pad del (frame_events_rest fuel C fn s)
              s.vs_gas_readings t.vs_gas_readings)
End
