Theory fragGasCallContext
Ancestors fragGasPath fragExec venomExecProofs venomState

Theorem grouped_cut_call_ctx_edge[local]:
  gas_path_edge ctx fn s n (OK t) ==> t.vs_call_ctx = s.vs_call_ctx
Proof
  simp[gas_path_edge_def,exit_result_def] >> rpt strip_tac >> gvs[jump_to_def]
  >- metis_tac[step_inst_ok_preserves_call_ctx]
  >- (drule eval_phis_only_updates_vs_vars >>
      disch_then (fn th => once_rewrite_tac[th]) >> simp[] >>
      metis_tac[step_inst_ok_preserves_call_ctx]) >>
  qpat_x_assum `OK t = _` (fn eq => fs[GSYM eq,exit_result_def])
QED

Theorem grouped_cut_call_ctx:
  !ctx fn s n r. gas_path ctx fn s n r ==>
    !t. r = OK t ==> t.vs_call_ctx = s.vs_call_ctx
Proof
  ho_match_mp_tac gas_path_ind >> simp[exit_result_def] >>
  metis_tac[grouped_cut_call_ctx_edge]
QED
