Theory o2M2vReadonlyReachScratch
Ancestors
  readonlyMemoryArgsDefs functionInlinerContract finite_map list pred_set

Theorem rma_reachable_table_supported:
  !C. ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) ==>
    !nm s k.
      FLOOKUP (DRESTRICT (readonly_mem_analyze C)
        (set (MAP (\f. f.fn_name) (reachable_ctx C).ctx_functions))) nm = SOME s /\
      k < LENGTH s /\ EL k s ==>
      ?f. MEM f (reachable_ctx C).ctx_functions /\ f.fn_name = nm /\
          k < LENGTH
            (rma_analyze_fn (reachable_ctx C).ctx_functions
              (DRESTRICT (readonly_mem_analyze C)
                (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
              (fn_var_defs f) (collect_param_info (icf_fn_meta_of (reachable_ctx C)) f) f) /\
          EL k
            (rma_analyze_fn (reachable_ctx C).ctx_functions
              (DRESTRICT (readonly_mem_analyze C)
                (set (MAP (\g. g.fn_name) (reachable_ctx C).ctx_functions)))
              (fn_var_defs f) (collect_param_info (icf_fn_meta_of (reachable_ctx C)) f) f)
Proof
  cheat
QED

Theorem rma_readonly_mark_in_context:
  !C nm k.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    rma_is_readonly (readonly_mem_analyze C) nm k ==>
    ?f. MEM f C.ctx_functions /\ f.fn_name = nm
Proof
  cheat
QED
