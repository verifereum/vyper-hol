Theory storageTraceFrameProps
Ancestors
  vyperStorageTrace

Theorem storage_trace_frame_eval_read:
  storage_trace_frame (bind (eval_expr cx e) (read_result cx))
Proof
  irule storage_trace_frame_bind_all >>
  simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]
QED
