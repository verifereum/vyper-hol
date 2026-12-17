Theory dftCreateRowsStageTexts
Ancestors
  createHaltDefs dftGasAheadDefs dftGasOracleDefs dftGasInvCrossingProbe
  dftRunRel dftDefs o1PassContract staticAbortDefs venomInst venomState
  extCallOracle list

val lowered_inv_under_requests = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst u. ev_reachable orc s C p d fn inst u /\
    LENGTH u.vs_requests <= k ==>
    in_static_abort_prefix fn u \/ lowered_mem_fact eom C fn inst u) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (~s.vs_call_ctx.cc_static ==> gas_ahead_agree_upto orc p d fn' t (k - LENGTH t.vs_requests)) /\
  LENGTH t.vs_requests <= k ==>
  in_static_abort_prefix fn' t \/ lowered_mem_fact eom C' fn' inst t \/
  create_halt_exempt (lowered_mem_fact eom C') fn'
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)
``;

val observation_or_static_write = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C8 p d fn8 inst t /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (?fn7 u. ev_reachable orc initial C7 p d fn7 inst u /\ fn8 = dft_fn fn7 /\
    u.vs_current_bb = t.vs_current_bb /\ u.vs_initial_fmp = t.vs_initial_fmp /\
    u.vs_requests = t.vs_requests /\
    (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t)) \/
  (in_static_abort_prefix fn8 t /\ ?fn7 op s.
    ev_reachable orc initial C7 p d fn7 op s /\
    static_abort_terminal_opcode op.inst_opcode /\ s.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands op.inst_operands s)) \/
  (~initial.vs_call_ctx.cc_static /\
    ((?fn7 u extra. ev_reachable orc initial C7 p d fn7 inst u /\ fn8 = dft_fn fn7 /\
       u.vs_current_bb = t.vs_current_bb /\ u.vs_initial_fmp = t.vs_initial_fmp /\
       (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
       extra <> [] /\
       EVERY (\rq. rq.cr_kind = CreateCall \/ ?salt. rq.cr_kind = Create2Call salt) extra /\
       ((u.vs_requests = t.vs_requests ++ extra /\
         u.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes) \/
        (t.vs_requests = u.vs_requests ++ extra /\
         t.vs_outcomes = DROP (LENGTH extra) u.vs_outcomes))) \/
     (?fn7 bb create s n.
       fn8 = dft_fn fn7 /\ s.vs_current_bb = t.vs_current_bb /\
       lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
       get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
       ev_reachable orc initial C7 p d fn7 create s /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C7 create s =
         Abort ExHalt_abort (halt_state (set_returndata [] s)))))
``;

val () = List.app (fn statement =>
  if type_of statement = bool then () else raise Fail "Expected a proposition")
  [lowered_inv_under_requests, observation_or_static_write];
