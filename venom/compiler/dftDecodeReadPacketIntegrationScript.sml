Theory dftDecodeReadPacketIntegration
Ancestors
  dftDecodePairedRead decodeAbortProps dftGasInvMemoryRanges dftGasInvForwardActive
  dftGasInvFlexibleTrace contextRawReachable contextCodegenRel o1PassContract unitMemInv venomExecProps
  unitShapeDefs venomInst
  dftGasInvCallerExtract dftGasInvExtraction dftGasNativePrefixReplay
  dftRunRel dftStructural dftCorrectness dftGasInvPrefixRun dftGasInvReachSlice
  gasOracleReplay dftScheduleOrder dftWf venomWf list rich_list sorting

Theorem dft_packet_native_decode_read:
  !C C' func func' bb bb' name ps pre i post scheduled yi later
    be u b0 gs p d source_fuel target_fuel orc.
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    dft_fn_rel func func' /\ MEM bb func.fn_blocks /\
    lookup_block name func.fn_blocks = SOME bb /\
    lookup_block name func'.fn_blocks = SOME bb' /\
    bb.bb_instructions = ps ++ (pre ++ i::post) /\
    EVERY (\x. is_pseudo x.inst_opcode) ps /\
    EVERY (\x. ~is_pseudo x.inst_opcode) (pre ++ i::post) /\
    EVERY inst_shape_ok bb.bb_instructions /\
    bb'.bb_instructions = ps ++ (scheduled ++ yi::later) /\
    yi = i /\
    o1_ctx_shape C /\ MEM func C.ctx_functions /\ func' = dft_fn func /\
    dft_remaining_inv func bb (pre ++ i::post) be /\
    be.vs_inst_idx = LENGTH ps /\ inv_memory_observation i.inst_opcode /\
    EVERY (\x. ~is_terminator x.inst_opcode) pre /\
    EVERY (\x. ~is_terminator x.inst_opcode) scheduled /\
    FOLDR (dft_exec_cons source_fuel C) OK pre
      (be with vs_gas_readings := gs) = OK u /\
    FOLDR (dft_exec_cons target_fuel C') OK scheduled be = OK b0 /\
    dftGasFromListTraceDefs$trace_agrees orc
      (dftGasFromListTraceDefs$trace_block p d source_fuel C func
        (bb with bb_instructions :=
          TAKE (LENGTH ps + LENGTH pre) bb.bb_instructions)
        (be with vs_gas_readings := gs)) /\
    dftGasFromListTraceDefs$trace_agrees orc
      (dftGasFromListTraceDefs$trace_block p d target_fuel C' func'
        (bb' with bb_instructions :=
          TAKE (LENGTH ps + LENGTH scheduled) bb'.bb_instructions) be) ==>
    (decode_read_at func i u ==> decode_read_at func' i b0)
Proof
  rpt gen_tac >> strip_tac >>
  `inv_ev_prefix orc p d C bb (LENGTH pre)
     (be with vs_gas_readings := b0.vs_gas_readings)
     (u with vs_gas_readings := b0.vs_gas_readings)` by
    (qspecl_then [`source_fuel`, `C`, `func`, `bb`,
       `be with vs_gas_readings := gs`, `u`, `p`, `d`, `LENGTH pre`,
       `orc`, `b0.vs_gas_readings`] mp_tac native_prefix_oracle >>
     simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
     disch_then irule >>
     qpat_x_assum `dftGasFromListTraceDefs$trace_agrees orc
       (dftGasFromListTraceDefs$trace_block _ _ source_fuel _ _ _ _)` mp_tac >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `inv_ev_prefix orc p d C' bb' (LENGTH scheduled)
     (be with vs_gas_readings := b0.vs_gas_readings) b0` by
    (qspecl_then [`target_fuel`, `C'`, `func'`, `bb'`, `be`, `b0`,
       `p`, `d`, `LENGTH scheduled`, `orc`, `b0.vs_gas_readings`]
       mp_tac native_prefix_oracle >>
     simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
     disch_then irule >>
     qpat_x_assum `dftGasFromListTraceDefs$trace_agrees orc
       (dftGasFromListTraceDefs$trace_block _ _ target_fuel _ _ _ _)` mp_tac >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  drule_all inv_ev_prefix_context_reflect >> strip_tac >>
  `inv_ev_ftrace orc p d C scheduled
     (be with vs_gas_readings := b0.vs_gas_readings) b0` by
    (drule_all inv_ev_prefix_ftrace >>
     simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `dft_remaining_inv func bb (pre ++ i::post)
     (be with vs_gas_readings := b0.vs_gas_readings)` by
    (irule dft_remaining_inv_gas_variant >> qexists_tac `be` >> simp[]) >>
  `(be with vs_gas_readings := b0.vs_gas_readings).vs_inst_idx = LENGTH ps` by simp[] >>
  `b0.vs_current_bb = name` by
    (`bb.bb_label = name` by metis_tac[lookup_block_label] >>
     `be.vs_current_bb = bb.bb_label` by metis_tac[dft_remaining_inv_def] >>
     qpat_assum `inv_ev_ftrace orc p d C scheduled _ b0`
       (mp_tac o MATCH_MP (SPEC_ALL dftGasInvTerminalReachTheory.inv_ev_ftrace_current_bb)) >> simp[]) >>
  `b0.vs_inst_idx = LENGTH ps + LENGTH scheduled` by
    (qpat_assum `inv_ev_ftrace orc p d C scheduled _ b0`
       (mp_tac o MATCH_MP (SPEC_ALL inv_ev_ftrace_idx)) >> simp[]) >>
  strip_tac >>
  `decode_read_at func i (u with vs_gas_readings := b0.vs_gas_readings)` by
    simp[decode_read_at_gas_readings] >>
  irule dft_paired_cut_decode_read_transfer >>
  qexistsl_tac [`C`, `bb`, `bb'`, `d`, `name`, `orc`, `p`, `ps`,
    `be with vs_gas_readings := b0.vs_gas_readings`,
    `u with vs_gas_readings := b0.vs_gas_readings`, `scheduled`, `func`,
    `post`, `pre`, `i`, `later`] >> simp[]

QED
