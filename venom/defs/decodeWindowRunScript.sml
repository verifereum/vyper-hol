Theory decodeWindowRun
Ancestors
  decodeAbortDefs venomExecSemantics venomInst venomState list

Definition decode_window_run_def:
  (decode_window_run step [] s <=> F) /\
  (decode_window_run step (i::is) s <=>
     decode_fault_at i s \/
     ((?u. step i s u) /\
      !u. step i s u ==>
          decode_window_run step is (u with vs_inst_idx := SUC s.vs_inst_idx)))
End
