Theory dftGasInvStaticResidualHalt
Ancestors
  dftGasInvResidualTrace dftGasInvCrossingProbe dftGasInvSSAProbe
  dftGasInvOracleFrame dftGasOracleDefs dftScheduleOrder dftAvailability dftRunRel
  venomExecSemantics venomInst venomState venomWf unitShapeDefs
  staticAbortDefs list option

Theorem inv_static_create_halt[local]:
  s.vs_call_ctx.cc_static /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  (!op. MEM op x.inst_operands ==> ?v. eval_operand op s = SOME v) ==>
  ev_step orc p d fuel ctx x s =
    Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  strip_tac >>
  `IS_SOME (eval_operands x.inst_operands s)` by
    simp[eval_operands_IS_SOME_EVERY, EVERY_MEM, IS_SOME_EXISTS] >>
  fs[MEM] >>
  simp[Once ev_step_def] >> simp[step_inst_base_opcode_eqs]
QED

Theorem inv_static_crossed_predecessor[local]:
  inst_wf x /\ inst_shape_ok x /\
  ~is_pseudo x.inst_opcode /\ ~is_terminator x.inst_opcode /\
  inv_memory_observation y.inst_opcode /\ ~dft_must_order x y /\
  s.vs_call_ctx.cc_static /\ ~static_abort_terminal_opcode x.inst_opcode /\
  (!op. MEM op x.inst_operands ==> ?v. eval_operand op s = SOME v) ==>
  (?u. ev_step orc p d fuel ctx x s = OK u) \/
  (MEM x.inst_opcode [CREATE; CREATE2] /\
   ev_step orc p d fuel ctx x s =
     Abort ExHalt_abort (halt_state (set_returndata [] s)))
Proof
  strip_tac >>
  drule inv_crossing_candidate_necessary >> strip_tac >>
  drule_all inv_fallible_crossing_classification >> strip_tac
  >- (disj1_tac >> Cases_on `x.inst_opcode = ALLOCA`
      >- metis_tac[inv_oracle_alloca_total] >>
      irule inv_oracle_nofail_total >> simp[])
  >- gvs[static_abort_terminal_opcode_def] >>
  disj2_tac >> simp[] >> irule inv_static_create_halt >> simp[]
QED

Theorem inv_remaining_trace_extension_static_or_create_halt:
  !pre s.
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  dft_remaining_inv fn bb (pre ++ y::post) s /\
  s.vs_call_ctx.cc_static /\
  EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode) pre /\
  inv_memory_observation y.inst_opcode /\
  EVERY (\x. inst_shape_ok x /\ ~is_terminator x.inst_opcode /\
    ~dft_must_order x y) pre ==>
  (?t. inv_ev_trace orc p d fuel ctx pre s t /\
    dft_remaining_inv fn bb (y::post) t /\
    (!op. MEM op y.inst_operands ==> eval_operand op t = eval_operand op s)) \/
  (?done x rest u. pre = done ++ x::rest /\
    inv_ev_trace orc p d fuel ctx done s u /\
    MEM x.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d fuel ctx x u =
      Abort ExHalt_abort (halt_state (set_returndata [] u)))
Proof
  Induct >> simp[inv_ev_trace_def] >> rpt strip_tac >>
  `h.inst_opcode <> INVOKE /\ h.inst_opcode <> CODECOPY` by
    metis_tac[inv_invoke_cannot_cross_memory, inv_codecopy_cannot_cross_memory,
              inv_crossing_candidate_necessary] >>
  `MEM h bb.bb_instructions /\ ~is_pseudo h.inst_opcode` by
    fs[dft_remaining_inv_def] >>
  `inst_wf h` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `!op. MEM op h.inst_operands ==> ?v. eval_operand op s = SOME v` by
    metis_tac[inv_remaining_head_operands, IS_SOME_EXISTS] >>
  `(?u. ev_step orc p d fuel ctx h s = OK u) \/
   (MEM h.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d fuel ctx h s =
      Abort ExHalt_abort (halt_state (set_returndata [] s)))` by
    (drule_all inv_static_crossed_predecessor >> simp[]) >>
  pop_assum strip_assume_tac
  >- (`dft_remaining_inv fn bb (pre ++ y::post)
        (u with vs_inst_idx := SUC s.vs_inst_idx)` by
        (irule (SRULE [] (Q.INST [`pre` |-> `[]`] inv_remaining_ev_step)) >>
         simp[] >> goal_assum (drule_at Any) >> simp[]) >>
      `u.vs_call_ctx = s.vs_call_ctx` by metis_tac[inv_ev_step_call_ctx] >>
      first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
      simp[] >> strip_tac
      >- (disj1_tac >> qexists_tac `t` >> simp[] >>
          metis_tac[inv_crossing_operand_frame]) >>
      rename1 `ev_step _ _ _ _ _ x at_create = Abort _ _` >>
      disj2_tac >> qexistsl_tac [`h::done`, `x`, `rest`, `at_create`] >>
      simp[Once inv_ev_trace_def] >> metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`[]`, `h`, `pre`, `s`] >>
  gvs[inv_ev_trace_def]
QED
