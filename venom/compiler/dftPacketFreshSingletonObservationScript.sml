Theory dftPacketFreshSingletonObservation
Ancestors
  dftPacketFirstCursorFrame dftGasInvCrossingProbe dftRunRel unitShapeDefs
  venomExecSemantics venomInst venomState list

Theorem dft_packet_fresh_singleton_observation:
  !F. row_eval = (\F C owner (bb,e,z) s.
    case eval_phis s bb.bb_instructions of
      OK sp =>
       (gas_events_block (F-e) C owner
         (bb with bb_instructions :=
           TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions ++ z)
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions),
        FOLDR (dft_exec_cons (F-e) C) OK z
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
    | other => ([],other)) /\
  plan_eval = (\F C owner plan entry.
    FOLDL (\(es,r) row.
      case r of
        OK s => (es ++ FST (row_eval F C owner row s), SND (row_eval F C owner row s))
      | other => (es,other)) ([],OK entry) plan) /\
  LIST_REL (\f g. g = dft_fn f) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  ctf = dft_fn csf /\ dft_fn_rel csf ctf /\
  cb.bb_instructions = cps ++ cxs /\
  cbt.bb_instructions = cps ++ cys /\
  EVERY (\i. is_pseudo i.inst_opcode) cps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) cxs /\
  EVERY (\i. ~is_pseudo i.inst_opcode) cys /\
  MEM cb csf.fn_blocks /\
  lookup_block child_entry.vs_current_bb csf.fn_blocks = SOME cb /\
  lookup_block child_entry.vs_current_bb ctf.fn_blocks = SOME cbt /\
  EVERY inst_shape_ok cb.bb_instructions /\
  eval_phis child_entry (cps ++ cys) = OK csp /\
  FOLDR (dft_exec_cons g C8) OK
    (DROP (phi_prefix_length (cps ++ cys)) cps)
    (csp with vs_inst_idx := phi_prefix_length (cps ++ cys)) = OK be /\
  be.vs_inst_idx = LENGTH cps /\ dft_remaining_inv csf cb cxs be /\
  q < LENGTH cxs /\ cys <> [] /\ ci = HD cys /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) (TAKE q cxs) /\
  z = DROP (phi_prefix_length cb.bb_instructions) cps ++ TAKE q cxs /\
  cm = GENLIST (\r. if (EL r cxs).inst_opcode = GAS then [NONE] else []) (LENGTH cxs) /\
  ce = GENLIST (\r. if (EL r cxs).inst_opcode = GAS then [(csf.fn_name,(EL r cxs).inst_id)] else []) (LENGTH cxs) /\
  ck = GENLIST (\r. if (EL r cxs).inst_opcode = GAS then [((b:(num # num) list),SUC d,(EL r cxs).inst_id)] else []) (LENGTH cxs) /\
  Mc = FLAT (TAKE q cm) /\ SUC d <= F /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mc gs_child /\
  plan_eval F C7 csf.fn_name [(cb,SUC d,z)]
    (child_entry with vs_gas_readings := gs_child ++ tail) = (events,OK u) /\
  inv_memory_observation ci.inst_opcode /\ EL q cxs = ci ==>
  (!op. MEM op ci.inst_operands ==> eval_operand op u = eval_operand op be) /\
  u.vs_initial_fmp = be.vs_initial_fmp
Proof
  qx_gen_tac `fuel` >> strip_tac >>
  irule (Q.SPEC `fuel` dft_packet_fresh_singleton_first_frame) >>
  rpt (first_assum (irule_at Any))
QED
