Theory gasEventPadding
Ancestors
  gasOracleReplay list rich_list

Definition gas_event_pad_def:
  (gas_event_pad del [] src tgt <=> T) /\
  (gas_event_pad del (e::es) src tgt <=>
    if del e then gas_event_pad del es (DROP 1 src) tgt
    else gas_prefix 1 src = gas_prefix 1 tgt /\
         gas_event_pad del es (DROP 1 src) (DROP 1 tgt))
End

Theorem gas_event_pad_empty_readings:
  !es. gas_event_pad del es [] []
Proof
  Induct >> simp[gas_event_pad_def]
QED
