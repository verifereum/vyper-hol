(* Storage typing at a forced bytestring's reached source state. *)
Theory bodyFullBopBytestringStorage
Ancestors
  bodyFullConvertEndpointPosts exprSimHypsDefs vyperStorageFootprint
  vyperStorageTrace vyperInterpreter vyperState exprSimAbiDecodeCompose

Theorem bop_bytestring_read_horizon:
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
    (res,ee with gas_obs := tail) /\
  valid_horizon cx st0 H ee.storage_trace ==>
  valid_horizon cx st0 H es.storage_trace
Proof
  strip_tac >>
  qpat_assum `bind _ _ _ = _`
    (mp_then Any mp_tac valid_horizon_frame) >>
  simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
       storage_trace_frame_read_result]
QED

Theorem bop_bytestring_read_storage:
  expr_body_pre_mods mods cenv cx env e es /\
  (valid_horizon cx st0 H es.storage_trace ==> storage_well_formed_on cx es (FST H)) /\
  valid_horizon cx st0 H ee.storage_trace /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
    (INL v,ee with gas_obs := []) ==>
  storage_well_formed_on cx ee (FST H)
Proof
  strip_tac >>
  `valid_horizon cx st0 H es.storage_trace` by
    (irule bop_bytestring_read_horizon >> goal_assum (drule_at Any) >> simp[]) >>
  `!st obs. storage_well_formed_on cx (st with gas_obs := obs) (FST H) <=>
     storage_well_formed_on cx st (FST H)` by
    (rpt gen_tac >> irule storage_well_formed_on_backends >> simp[]) >>
  qpat_assum `bind _ _ _ = _` (mp_then Any mp_tac dynamic_read_storage_well_formed) >>
  disch_then (qspecl_then [`st0`,`mods`,`env`,`cenv`,`H`] mp_tac) >>
  simp[abi_decode_pre_mods_gas_obs]
QED
