Theory fcgReachableContext
Ancestors
  fcgDefs venomInst

Definition reachable_ctx_def:
  reachable_ctx C =
    C with ctx_functions :=
      FILTER (\fn. fcg_is_reachable (fcg_analyze C) fn.fn_name)
        C.ctx_functions
End
