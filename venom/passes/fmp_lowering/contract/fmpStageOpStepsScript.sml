(*
 * FmpLowering's stage simulation, one source instruction at a time: an
 * ordinary instruction, a halting terminator, a jump, and the tail of a
 * revert forwarding.  The block simulation (fmpStageBlockSim) chains them
 * with the restores, DALLOCA, RETPC_PARAM and INVOKE steps.
 *
 * TOP-LEVEL:
 *   fmp_stage_op_step        - an ordinary instruction, to the next index
 *   fmp_stage_halt_step      - a halting terminator, to related halts
 *   fmp_stage_jump_step      - a jump, to the same label
 *   fmp_stage_revert_forward - a revert forwarding's RETURNDATACOPY, to
 *                              related ends of the block
 *)
Theory fmpStageOpSteps
Ancestors
  fmpStageOpSimMemEffects fmpStageOpCode
  fmpStageOpFrame fmpStageOpSimPure fmpStageOpSimMem fmpStageTermSim fmpStageControl
  fmpStageOpBase fmpStageRel ptrStaticDiscipline ptrDiscipline o1PassContract
  contextCodegenRel venomWf fmpReclaimDefs fmpAnalysisDefs
  venomExecProofs venomExecSemantics venomState venomInst list
  fmpStageOpFrameForwardAbort fmpStageOpFrameForwardFetch
  fmpStageOpFrameForwardScalars o1LowerDloadForwardInversion
  dftGasToListReachBoundary

(* Why: the opcodes the five simulation classes cover are exactly the
   ordinary ones row 3 allows: no FMP ops (pre_fmp_opcode), no ALLOCA and
   no MEMTOP (fn_static_o2_ptr_ok). *)
Theorem fmp_stage_op_class[local]:
  ~is_terminator op /\ ~MEM op [INVOKE; DALLOCA; RETPC_PARAM; PHI] /\
  pre_fmp_opcode op /\ op <> ALLOCA /\ op <> MEMTOP ==>
  MEM op [ADD; SUB; MUL; Div; Mod; SDIV; SMOD; Exp; ADDMOD; MULMOD;
     EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
     SIGNEXTEND; BYTE; OFFSET] \/
  MEM op [GAS; CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; CHAINID; COINBASE;
     TIMESTAMP; NUMBER; PREVRANDAO; GASLIMIT; BASEFEE; BLOBBASEFEE;
     CALLDATASIZE; CODESIZE; RETURNDATASIZE; SELFBALANCE;
     BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH;
     CALLDATALOAD; DLOAD; PARAM; ASSIGN; NOP; ASSERT; ASSERT_UNREACHABLE] \/
  MEM op [MLOAD; MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY;
     RETURNDATACOPY; EXTCODECOPY; DLOADBYTES; ILOAD; SHA3] \/
  MEM op [SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG] \/
  MEM op [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
Proof
  Cases_on `op` >> simp[is_terminator_def, fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED

Theorem fmp_stage_op_finish[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ step_inst k' C' inst t = r' /\
  (case r of
     OK s1 => ?t1. r' = OK t1 /\
          (!v. ~MEM v inst.inst_outputs ==>
               FLOOKUP s1.vs_vars v = FLOOKUP s.vs_vars v /\
               FLOOKUP t1.vs_vars v = FLOOKUP t.vs_vars v) /\
          (!v x. MEM v inst.inst_outputs /\ FLOOKUP s1.vs_vars v = SOME x ==>
             ?y. FLOOKUP t1.vs_vars v = SOME y /\
                 (~retpc_var fn v ==>
                  fmp_value_rel sm (FLOOKUP (step_prov PG G inst s1) v)
                    (op_taint (step_taint inst s s1 tn) (Var v)) x y)) /\
          (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
             (case floor of NONE => sm = FEMPTY
              | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
             ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
               (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory) /\
          ld_shared_agree D s.vs_call_ctx.cc_address
            (step_taint inst s s1 tn) s1 t1 /\
          s1.vs_returndata = t1.vs_returndata /\
          ~s1.vs_halted /\ ~t1.vs_halted /\
          s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
          s1.vs_inst_idx = s.vs_inst_idx /\ s1.vs_params = s.vs_params /\
          s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_tx_ctx = s.vs_tx_ctx /\
          s1.vs_block_ctx = s.vs_block_ctx /\
          s1.vs_data_section = s.vs_data_section /\
          s1.vs_labels = s.vs_labels /\ s1.vs_code = s.vs_code /\
          s1.vs_prev_hashes = s.vs_prev_hashes /\
          s1.vs_initial_fmp = s.vs_initial_fmp /\ s1.vs_fmp = s.vs_fmp /\
          t1.vs_current_bb = t.vs_current_bb /\ t1.vs_prev_bb = t.vs_prev_bb /\
          t1.vs_inst_idx = t.vs_inst_idx /\ t1.vs_params = t.vs_params /\
          t1.vs_call_ctx = t.vs_call_ctx /\ t1.vs_tx_ctx = t.vs_tx_ctx /\
          t1.vs_block_ctx = t.vs_block_ctx /\
          t1.vs_data_section = t.vs_data_section /\
          t1.vs_labels = t.vs_labels /\ t1.vs_code = t.vs_code /\
          t1.vs_prev_hashes = t.vs_prev_hashes /\
          t1.vs_initial_fmp = t.vs_initial_fmp /\ t1.vs_fmp = t.vs_fmp
   | Halt se => dead_result_rel D r r'
   | Abort ab se => dead_result_rel D r r'
   | _ => F) ==>
  case r of
    OK s1 =>
      ?t1. r' = OK t1 /\
        fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
          (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
          (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
          (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
  | Halt se => dead_result_rel D r r'
  | Abort ab se => dead_result_rel D r r'
  | _ => F
Proof
  strip_tac >> Cases_on `r` >> fs[] >> gvs[] >>
  irule fmp_stage_op_frame_locked >> simp[] >> metis_tac[]
QED

(* Why: the target runs the same instruction (fmp_stage_kept_inst, at the
   control map's index, since an ordinary instruction is no reclaim
   point), to a related local result (fmpStageOpSimPure, fmpStageOpSimMem), from which the
   relation at the next index follows (fmp_stage_op_frame). *)
Theorem fmp_stage_op_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\ ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; SETFMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C inst s = r /\ terminates r ==>
  ?inst' k' r'.
    active_inst fn' inst' t /\ step_inst k' C' inst' t = r' /\
    case r of
      OK s1 =>
        ?t1. r' = OK t1 /\
          fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
            (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
            (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
            (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
    | Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r'
    | _ => F
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; SETFMP]` by fs[] >>
  `~F ==> ~is_terminator inst.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst >> strip_tac >>
  `pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA /\
    inst.inst_opcode <> MEMTOP` by
    (drule_all fmp_stage_active_facts >> fs[MEM]) >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI]` by fs[] >>
  qexistsl_tac [`inst`] >> simp[] >>
  drule_all fmp_stage_op_class >> strip_tac
  >- (drule_all fmp_stage_sim_scalar >> strip_tac >>
      drule_all fmp_stage_op_finish >> metis_tac[])
  >- (drule_all fmp_stage_sim_read >> strip_tac >>
      drule_all fmp_stage_op_finish >> metis_tac[])
  >- (drule_all fmp_stage_sim_memory >> strip_tac >>
      drule_all fmp_stage_op_finish >> metis_tac[])
  >- (drule_all fmp_mem_effects_sim >> strip_tac >>
      drule_all fmp_stage_op_finish >> metis_tac[])
  >- (drule_all fmp_stage_sim_call >> strip_tac >>
      drule_all fmp_stage_op_finish >> metis_tac[])
QED

(* Why: the target runs the same terminator, past its point's restore
   (fmp_stage_kept_inst), to a related halt (fmp_stage_sim_halt). *)
Theorem fmp_stage_halt_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [JMP; JNZ; DJMP; RET] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C inst s = r /\ terminates r ==>
  ?inst' k' r'.
    active_inst fn' inst' t /\ step_inst k' C' inst' t = r' /\
    case r of
      OK s1 => s1.vs_halted /\
               ?t1. r' = OK t1 /\ t1.vs_halted /\
                    dead_result_rel D (Halt s1) (Halt t1)
    | Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r'
    | _ => F
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; SETFMP]` by
    (fs[] >> rpt strip_tac >> gvs[is_terminator_def]) >>
  `~T ==> ~is_terminator inst.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst >> strip_tac >>
  `pre_fmp_opcode inst.inst_opcode` by
    (drule_all fmp_stage_active_facts >> fs[MEM]) >>
  `MEM inst.inst_opcode [STOP; RETURN; REVERT; SINK; SELFDESTRUCT; INVALID]` by
    (Cases_on `inst.inst_opcode` >> gvs[is_terminator_def, fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  drule_all fmp_stage_sim_halt >> strip_tac >> metis_tac[]
QED

(* Why: a revert forwarding copies the callee's revert data and reverts
   with it, with only ASSIGNs in between, none of them reclaim points: the
   target runs the same instructions, and both runs end in a revert (or
   abort alike before it), which dead_result_rel relates whatever the
   memory holds.  The copy may write anywhere (access_ok exempts it), so
   no relation holds between the instructions. *)
Theorem fmp_stage_revert_forward:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ in_revert_forward fn s /\
  inst.inst_opcode = RETURNDATACOPY /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block k C bb s = r /\ terminates r ==>
  ?fn' bb' r'.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block k C' bb' t = r' /\ dead_result_rel D r r'
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by gvs[o1_fn_shape_def, wf_function_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  `revert_forward_at bb s.vs_inst_idx` by
    gvs[in_revert_forward_def] >>
  drule_all revert_forward_at_terminates_abort >> strip_tac >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (gvs[revert_forward_at_def]
     >- metis_tac[] >> gvs[revert_forward_pair_def]) >>
  drule_all fmp_forward_fetch >> strip_tac >>
  `?dst src sz. inst.inst_operands = [dst;src;sz]` by
    (gvs[revert_forward_pair_def] >> metis_tac[]) >>
  drule_all fmp_forward_copy_scalars >> strip_tac >>
  `s.vs_labels = t.vs_labels /\ s.vs_returndata = t.vs_returndata /\
   (!v x. FLOOKUP s.vs_vars v = SOME x ==>
     ?y. FLOOKUP t.vs_vars v = SOME y)` by
    (gvs[fmp_stage_rel_def, fmp_frame_rel_def, fmp_env_rel_def] >> metis_tac[]) >>
  `exec_block k C bb s = Abort reason se` by gvs[] >>
  drule_all fmp_forward_available_abort >>
  disch_then (qspec_then `C'` strip_assume_tac) >>
  qexistsl_tac [`fn'`, `bb'`, `Abort reason t1`] >>
  gvs[dead_result_rel_def]
QED
