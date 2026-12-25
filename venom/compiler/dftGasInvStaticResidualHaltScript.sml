Theory dftGasInvStaticResidualHalt
Ancestors
  o2UnitShapeDefs
  dftStaticAbortExtension
  dftGasInvResidualTrace dftGasInvCrossingProbe dftGasInvSSAProbe
  dftGasInvOracleFrame dftGasOracleDefs dftScheduleOrder dftAvailability dftRunRel
  venomExecSemantics venomInst venomState venomWf unitShapeDefs
  staticAbortDefs list option

Theorem inv_remaining_trace_extension_static_or_create_halt:
  !pre s.
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  dft_remaining_inv fn bb (pre ++ y::post) s /\
  s.vs_call_ctx.cc_static /\
  EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode) pre /\
  inv_memory_observation y.inst_opcode /\
  EVERY (\x. inst_shape_ok_at shape x /\ ~is_terminator x.inst_opcode /\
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
  rpt strip_tac >> disj1_tac >>
  irule inv_remaining_trace_extension_no_static_writes_at >> simp[] >>
  qexists_tac `shape` >> simp[]
QED
