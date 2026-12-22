(*
 * Scratch: the run stage of RemoveUnused's drop half, from the context
 * that keeps every ALLOCA to the pass output.  Admitted pieces and the
 * stage closed over them.
 *)
Theory o2RunRemoveUnusedDrop
Ancestors
  o2TransportDrop o2RemoveUnusedDropRelation o2RemoveUnusedDropAlloca
  o2PtrRunDriver o2PtrRow o2PassContract o1PassContract
  o1LowerDloadOccurrence contextCodegenRel codegenRel ptrDiscipline decodeStopReach
  removeUnusedProofs gasEvents unitMemInv pointerConfinedDefs
  venomInstProofs venomExecSemantics venomWf venomInst venomState
  list rich_list pred_set finite_map o1ContractSimplifyCfgSrcFrame[qualified]
  o2PtrProvenance lowerDloadPtrForward o1LowerDloadJointScalar
  dftGasFromListLookup deadStoreElimReturnDataCopySteps venomMemProps passSharedProps
  memLocDefs o1LowerDloadEnvironment unitShapeDefs o1LowerDloadJointRelation
  o1LowerDloadInvokeArguments o1LowerDloadOpaque o1LowerDloadJointPop
  o1LowerDloadJointRestore o1LowerDloadRestore ctxLookupAgreeHelpers passSimulationProps
  ptrDisciplineCallCtx o1LowerDloadShared o1LowerDloadEntryFetch
  venomFnInstsProofs contextActiveInstProps ptrSafeRun taintAgreeReadWindow instIdxIndep

(* A source state and a target state of one frame with the same retained
   instruction next: drop_pair before it asks the source to stand on that
   instruction. *)
Definition drop_aligned_def:
  drop_aligned vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target t <=>
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk') /\
      drop_ghosts lo (dyn_floor C vs) sites target HP H PG G tn PG' G' tn' /\
      drop_saved_frames C' lo (dyn_floor C vs) sites U stk stk'
End

(* The relation the drop half's induction carries: drop_rel's two arms and
   the target state reachable.  The pair arm holds away from the states
   after a revert forwarding's copy; the tail arm holds there, with the
   copied range, read through the copy's own operands, equal on both sides. *)
Definition ru_drop_inv_def:
  ru_drop_inv vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    ((drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t /\
      ~?bb b e. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
                revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e) \/
     (drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t /\
      ?bb b e p src rds x y len.
        lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e /\
        (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
        eval_operand p s = SOME x /\ eval_operand p t = SOME y /\
        eval_operand rds s = SOME len /\ eval_operand rds t = SOME len /\
        read_memory (w2n x) (w2n len) s = read_memory (w2n y) (w2n len) t)) /\
    frame_reachable F vs C' stk' PG' G' tn' target j t
End

Theorem ru_drop_inv_drop_rel:
  ru_drop_inv vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t ==>
  drop_rel vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t
Proof
  rewrite_tac[ru_drop_inv_def, drop_rel_def] >> strip_tac >> asm_rewrite_tac[]
QED

val not_stopped = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

val drop_input = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D Ck vs``;

val drop_stop_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    fixed_region_reserved lo Ck /\
    ptr_discipline_of F o2_ptr_ok lo Ck vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs Ck
      stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    decode_stop G tn fn s ==>
    decode_stop G' tn' fn' t``;

val drop_revert_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t u.
    fixed_region_reserved lo Ck /\
    ptr_discipline_of F o2_ptr_ok lo Ck vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs Ck
      stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    in_revert_forward fn s /\ i.inst_opcode = REVERT /\
    step_inst_base i s = Abort Revert_abort u ==>
    ?u'. step_inst_base j t = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

val lo_facts = ``
  fixed_region_reserved lo Ck /\ ptr_discipline_of F o2_ptr_ok lo Ck vs``;

val block_start = ``vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                               vs_inst_idx := 0 |>``;

(* The state s of f is after a revert forwarding's copy, up to its REVERT. *)
fun after_copy f s = ``?bb b e. lookup_block (^s).vs_current_bb (^f).fn_blocks = SOME bb /\
                                revert_forward_pair bb b e /\
                                b < (^s).vs_inst_idx /\ (^s).vs_inst_idx <= e``;
val source_after = after_copy ``fn:ir_function`` ``s:venom_state``;

val guarded_source = ``
  frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
  ~decode_stop G tn fn s``;

(* The five closure rules of target reachability, at the pull-back of the
   induction's relation. *)
val pulled = ``pullback_at F ^not_stopped vs Ck (ru_drop_inv vs Ck C' lo D)``;
val (entry_case, next_case, block_case, call_case, return_case) =
  case pullback_cases_def
       |> ISPECL [``F``, not_stopped, ``vs:venom_state``, ``C':venom_context``, pulled]
       |> BETA_RULE |> concl |> rhs |> strip_conj of
    [a, b, c, d, e] => (a, b, c, d, e)
  | _ => raise Fail "pullback_cases: five conjuncts expected";

(* 1a. The pointer row of a function that lost ALLOCAs nothing uses.  The
   landed ru_ptr_filter asks equal alloca_roots and ptr_roots, which fails
   here.  Owner: drop half, for ru_drop_statics, at fn and at reachable_fn.
   Exports owed by o2RunRemoveUnusedKeep, all [local] there: ru_fn_shape,
   ru_stage_functions, ru_pre_fmp_filter, ru_pointer_subset, ru_pointer_used,
   ru_obs_subset, ru_ptr_use_filter. *)
Theorem ru_ptr_filter_shrink:
  o2_ptr_ok P f /\ sublist (fn_insts g) (fn_insts f) /\
  alloca_roots g SUBSET alloca_roots f /\
  ptr_roots P g DIFF alloca_roots g = ptr_roots P f DIFF alloca_roots f /\
  (!v i. v IN alloca_roots f /\ v NOTIN alloca_roots g /\ MEM i (fn_insts f) ==>
         ~MEM (Var v) i.inst_operands) /\
  g.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  o2_ptr_ok P g
Proof
  cheat
QED

(* 1. The output context's static facts. *)
Theorem ru_drop_statics:
  ^drop_input /\ ^lo_facts ==>
  o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C' /\ EVERY (\fn. wf_ssa fn) C'.ctx_functions /\
  C'.ctx_entry = Ck.ctx_entry /\
  reserved_intervals_wf C'.ctx_global_reserved /\ fixed_region_reserved lo C' /\
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C' /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca Ck) /\
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions) /\
  (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
     ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
           unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn) /\
  (!name fn'. lookup_function name C'.ctx_functions = SOME fn' ==>
     ?fn. lookup_function name Ck.ctx_functions = SOME fn)
Proof
  cheat
QED

(* 2a. The ghosts through a block's PHIs.  Owner: drop half; model
   ru_phi_ghosts (o2RunRemoveUnusedKeepGas), stated for the keep ghosts. *)
Theorem ru_drop_phi_ghosts:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' ==>
  drop_ghosts lo fl sites fn' HP (entry_prov fn s H)
    PG (entry_prov fn s G) (entry_taint_vars fn s tn)
    PG' (entry_prov fn' t G') (entry_taint_vars fn' t tn')
Proof
  cheat
QED

(* 2b. The states through a jump and the next block's PHIs.  Owner: drop
   half; models ld_env_eval_phis and ld_joint_branch_entry, the latter over
   ld_joint_boundary. *)
Theorem ru_drop_branch_entry:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel s' t' s1 next.
    ^guarded_source /\ is_terminator i.inst_opcode /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
    ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn next s1 ==>
    ?t1. enters_block fn' t' t1 /\
      drop_boundary vs Ck C' lo D stk PG (entry_prov fn s' G)
        (entry_taint_vars fn s' tn) fn next s1 t1
        n a U B HP (entry_prov fn s' H) sites ts
Proof
  cheat
QED

(* 2c. One deleted ALLOCA.  Owner: drop half; cites drop_alloca_skip_next,
   and decode_stop_head_opcode for no decode stop at an ALLOCA. *)
Theorem ru_drop_alloca_skip:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ ~MEM i (fn_insts fn') ==>
    ?G1 tn1 i1 s1.
      frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn i1 s1 /\
      active_inst fn i1 s1 /\
      s1.vs_current_bb = s.vs_current_bb /\ s1.vs_inst_idx = SUC s.vs_inst_idx /\
      drop_aligned vs Ck C' lo D stk PG G1 tn1 fn i1 s1 stk' PG' G' tn' fn' t /\
      ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)
Proof
  cheat
QED

(* 2d. The walk over deleted ALLOCAs to the target's instruction, by
   induction on what is left of the block.  Owner: drop half. *)
Theorem ru_drop_alloca_walk:
  ^drop_input /\ ^lo_facts ==>
  !m stk PG G tn fn i s stk' PG' G' tn' fn' j t bb.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    LENGTH bb.bb_instructions - s.vs_inst_idx = m /\
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ active_inst fn' j t ==>
    ?G1 tn1 s1.
      frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn j s1 /\
      active_inst fn j s1 /\
      drop_aligned vs Ck C' lo D stk PG G1 tn1 fn j s1 stk' PG' G' tn' fn' t /\
      ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)
Proof
  cheat
QED

(* 2. The run's entry and block entry, both ways, and the walk over
   deleted ALLOCAs to the next retained instruction. *)
Theorem ru_drop_entry:
  ^drop_input /\ ^lo_facts ==>
  (!name fn fn' lbl i s.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn = SOME lbl /\
     enters_block fn (^block_start) s /\ active_inst fn i s ==>
     ?t. enters_block fn' (^block_start) t /\
         drop_aligned vs Ck C' lo D [] [] FEMPTY entry_taint fn i s
           [] [] FEMPTY entry_taint fn' t) /\
  ^entry_case /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' t s' s1 i1 fuel.
     ^guarded_source /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
     is_terminator i.inst_opcode /\ step_inst fuel Ck i s = OK s' /\ ~s'.vs_halted /\
     enters_block fn s' s1 /\ active_inst fn i1 s1 ==>
     ?t' t1. step_inst fuel C' i t = OK t' /\ ~t'.vs_halted /\ enters_block fn' t' t1 /\
       drop_aligned vs Ck C' lo D
         stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn i1 s1
         stk' PG' (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') fn' t1) /\
  ^block_case /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
     drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
     ~^source_after /\
     active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
     ^pulled stk' PG' G' tn' fn' j t)
Proof
  cheat
QED

(* 3. One retained instruction outside every revert forwarding.  The step
   lemmas of LowerDload are over ld_joint_boundary, whose target keeps
   every instruction; these are over ld_joint_core, which drop_boundary
   carries. *)
val core_premises = ``
  ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
  i.inst_opcode <> INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
  drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts``;

(* The step's results in pairs, with ok as the claim on two OK states. *)
fun paired_steps ok = ``
  case (step_inst fuel Ck i s, step_inst fuel C' i t) of
    (OK s', OK t') => ^ok s' t'
  | (Halt s', Halt t') => dead_result_rel D (Halt s') (Halt t')
  | (Abort ab s', Abort ab' t') =>
      ab' = ab /\ (ab = Revert_abort ==> t'.vs_returndata = s'.vs_returndata)
  | (IntRet r s', IntRet r' t') => T
  | (Error e, Error e') => T
  | _ => F``;

fun core_step guard ok = (rhs o concl o DEPTH_CONV BETA_CONV) ``
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel.
    ^core_premises /\ ^guard ==> ^(paired_steps ok)``;

val core_kept = ``\s' t'.
  ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\u. u.of_owner) U) B
    (occurrence_step a HP H i s') (step_prov PG G i s') sites fn'
    (step_taint i s s' tn) s' t'``;

val boundary_kept = ``\s' t'.
  ?next sites'.
    active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
      fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
      (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites' ts``;

fun class_step ops = core_step ``MEM i.inst_opcode ^ops`` core_kept;

(* 3a. Opcodes the O2 shape, the pointer row and the PHI prefix rule out. *)
Theorem ru_drop_core_excluded:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s.
    ^guarded_source /\ active_inst fn i s ==>
    ~MEM i.inst_opcode [PHI; BUMP; MEMTOP; GETFMP; FMP_PARAM; DRET; RETFMP]
Proof
  cheat
QED

(* 3b. Values of the operands.  Models: ld_joint_assign, arithmetic, binary,
   unary, ternary, shift, compare and residual_scalar _step. *)
Theorem ru_drop_core_values:
  ^(class_step ``[ASSIGN; ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
    EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
    SIGNEXTEND; BYTE; OFFSET]``)
Proof
  cheat
QED

(* 3c. Reads of the environment and the parameters, GAS among them.  Models:
   ld_joint_gas_step, ld_joint_retpc_step, ld_joint_param_next,
   ld_joint_residual_scalar_step. *)
Theorem ru_drop_core_environment:
  ^(class_step ``[CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
    TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
    BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
    RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP]``)
Proof
  cheat
QED

(* 3d. No effect on a normal exit.  Models: ld_joint_identity_step,
   ld_joint_assert_abort. *)
Theorem ru_drop_core_asserts:
  ^(class_step ``[NOP; ASSERT; ASSERT_UNREACHABLE]``)
Proof
  cheat
QED

(* 3e. Reads of memory and storage.  Models: ld_joint_mload_step,
   ld_joint_iload_step, ld_joint_range_read_next, ld_joint_storage_load_step. *)
Theorem ru_drop_core_reads:
  ^(class_step ``[MLOAD; ILOAD; SHA3; SLOAD; TLOAD]``)
Proof
  cheat
QED

(* 3f. Writes of memory.  Models: ld_joint_mstore_step, ld_joint_mcopy_step,
   ld_joint_clean_write_step, ld_joint_copy_abort. *)
Theorem ru_drop_core_memory_writes:
  ^(class_step ``[MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY]``)
Proof
  cheat
QED

(* 3g. The data section.  No model: LowerDload replaces both. *)
Theorem ru_drop_core_data:
  ^(class_step ``[DLOAD; DLOADBYTES]``)
Proof
  cheat
QED

(* 3h. Storage, immutables and logs.  Models: ld_joint_storage_store_step,
   ld_joint_istore_step, ld_joint_log_step, ld_joint_static_abort. *)
Theorem ru_drop_core_effects:
  ^(class_step ``[SSTORE; TSTORE; ISTORE; LOG]``)
Proof
  cheat
QED

(* 3i. External calls and creations.  Models: ld_joint_call_next,
   ld_joint_delegatecall_next, ld_joint_create_next, ld_joint_create_abort,
   ld_joint_static_abort. *)
Theorem ru_drop_core_external:
  ^(class_step ``[CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]``)
Proof
  cheat
QED

(* 3j. The frame pointer.  Models: ld_joint_dalloca_next_static,
   ld_joint_restore_next. *)
Theorem ru_drop_core_frame_pointer:
  ^(class_step ``[DALLOCA; SETFMP]``)
Proof
  cheat
QED

(* 3k. The general step over ld_joint_core: every instruction that neither
   ends a block, calls nor allocates.  From 3a to 3j by cases. *)
Theorem ru_drop_core_next:
  ^(core_step ``~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA`` core_kept)
Proof
  cheat
QED

(* 3l. A retained ALLOCA, fresh or repeated.  Cites
   drop_retained_alloca_lookup, drop_alloca_repeated_step,
   drop_alloca_fresh_step and drop_extend_geometry. *)
Theorem ru_drop_core_alloca:
  ^(core_step ``i.inst_opcode = ALLOCA`` boundary_kept)
Proof
  cheat
QED

(* 3m. Block ends.  Models: ld_joint_branch_step, ld_joint_ret_step,
   ld_joint_halt_result, ld_joint_static_abort. *)
Theorem ru_drop_core_terminator:
  ^(core_step ``is_terminator i.inst_opcode``
     ``\s':venom_state t':venom_state.
         s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
         s'.vs_halted = t'.vs_halted``)
Proof
  cheat
QED

(* 3n. From the core back to the boundary: control, frame and saved frames
   of a step that allocates nothing. *)
Theorem ru_drop_boundary_next:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel s' t'.
    ^core_premises /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    ^(beta_conv (mk_comb (beta_conv (mk_comb (core_kept, ``s':venom_state``)),
                          ``t':venom_state``))) ==>
    ?next. active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
      drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
        fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
        (t' with vs_inst_idx := SUC t.vs_inst_idx)
        n a U B HP (occurrence_step a HP H i s') sites ts
Proof
  cheat
QED

(* 3. Both sides end the same way, and a step that goes on keeps the
   boundary, with at most this instruction's site added.  From 3k to 3n. *)
Theorem ru_drop_core_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel.
    ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
    i.inst_opcode <> INVOKE /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (~is_terminator i.inst_opcode ==>
         ?next sites'.
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
           drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
             fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
             (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
             (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites' ts)
    | (Halt s', Halt t') => dead_result_rel D (Halt s') (Halt t')
    | (Abort ab s', Abort ab' t') =>
        ab' = ab /\ (ab = Revert_abort ==> t'.vs_returndata = s'.vs_returndata)
    | (IntRet r s', IntRet r' t') => T
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 4. The provenance, taint and saved frames of such a step. *)
Theorem ru_drop_ghost_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t n a U B HP H sites fuel s' t' next sites'.
    ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
    i.inst_opcode <> INVOKE /\
    ~is_terminator i.inst_opcode /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites
      (MAP (\f. f.cf_state) stk') /\
    drop_ghosts lo (dyn_floor Ck vs) sites fn' HP H PG G tn PG' G' tn' /\
    drop_saved_frames C' lo (dyn_floor Ck vs) sites U stk stk' /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
      fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
      (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites'
      (MAP (\f. f.cf_state) stk') ==>
    drop_ghosts lo (dyn_floor Ck vs) sites' fn' HP (occurrence_step a HP H i s')
      PG (step_prov PG G i s') (step_taint i s s' tn)
      PG' (step_prov PG' G' i t') (step_taint i t t' tn') /\
    drop_saved_frames C' lo (dyn_floor Ck vs) sites' U stk stk'
Proof
  cheat
QED

Triviality ru_drop_keeps_nonalloca:
  unused_alloca_drop fn fn' /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> ALLOCA ==>
  MEM i (fn_insts fn')
Proof
  simp[unused_alloca_drop_def] >> strip_tac >>
  simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
  qexists_tac `bb` >> simp[] >> metis_tac[]
QED

Triviality ru_drop_boundary_instruction:
  wf_function fn /\ active_inst fn i s /\
  (i.inst_opcode = INVOKE \/ i.inst_opcode = RET) ==>
  ~^source_after /\ ~decode_stop G tn fn s
Proof
  strip_tac >> drule_all wf_active_lookup >> strip_tac >> (conj_tac
  >- (CCONTR_TAC >> gvs[] >>
      `b <= s.vs_inst_idx /\ s.vs_inst_idx <= e` by decide_tac >>
      drule_all revert_forward_pair_interval_opcode >> simp[]) >>
  CCONTR_TAC >>
  imp_res_tac decode_stop_head_opcode >>
  gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
      decodeAbortDefsTheory.operand_only_opcode_def])
QED

Triviality ru_drop_boundary_pair:
  wf_function fn /\ active_inst fn i s /\
  (i.inst_opcode = INVOKE \/ i.inst_opcode = RET) /\
  ru_drop_inv vs C C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  drop_pair vs C C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  frame_reachable F vs C' stk' PG' G' tn' fn' j t /\ ~decode_stop G tn fn s
Proof
  simp[ru_drop_inv_def] >> metis_tac[ru_drop_boundary_instruction]
QED

Triviality ru_drop_saved_push:
  drop_saved_frames C' lo fl sites U stk stk' /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' ==>
  drop_saved_frames C' lo fl sites
    (<|of_owner := a; of_params := HP; of_prov := H |> :: U)
    (<|cf_fn := fn; cf_inst := i; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
    (<|cf_fn := fn'; cf_inst := i; cf_state := t;
       cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
Proof
  simp[drop_saved_frames_def] >> strip_tac >> Cases >> simp[] >>
  fs[drop_ghosts_def,entry_taint_def]
QED

Triviality ru_drop_operand_defined:
  active_inst fn' i t /\ ld_env_agree sites fn' H tn s t /\
  s.vs_labels = t.vs_labels /\ MEM op i.inst_operands ==>
  (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))
Proof
  metis_tac[ld_env_operand_defined,ld_active_operand_ir_var,MEM]
QED

Triviality ru_drop_call_args:
  ^guarded_source /\ ptr_discipline_of F o2_ptr_ok lo Ck vs /\
  active_inst fn' i t /\ opaque_use_ok fn' /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (nm,ops) /\
  ld_joint_core (dyn_floor Ck vs) lo D owners B H G sites fn' tn s t ==>
  (IS_SOME (eval_operands ops s) <=> IS_SOME (eval_operands ops t)) /\
  (!args. eval_operands ops s = SOME args ==>
     ?args'. eval_operands ops t = SOME args' /\ LENGTH args = LENGTH ops /\
       LENGTH args' = LENGTH ops /\
       !k. k < LENGTH ops ==>
           ld_value_agree sites (op_prov H (EL k ops)) {} (EL k args) (EL k args'))
Proof
  strip_tac >>
  `i.inst_operands = Label nm::ops` by gvs[decode_invoke_def,AllCaseEqs()] >>
  fs[ld_joint_core_def,ld_joint_local_fields_def] >>
  conj_tac
  >- (irule eval_operands_defined_iff >>
      simp[] >> metis_tac[ru_drop_operand_defined,MEM]) >>
  `taint_ok fn tn i s` by
    (fs[ptr_discipline_of_def,ptr_state_ok_def] >> metis_tac[]) >>
  gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`ops`,`args`] (Q.INST [`fn` |-> `fn'`] ld_env_operands_value)) >>
  impl_tac >- (simp[] >>
  fs[taint_ok_def] >>
  rpt conj_tac
  >- metis_tac[ld_active_operand_ir_var,MEM]
  >- (gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
      simp[] >> qexistsl_tac [`i`,`t`] >>
      simp[retpc_use_ok_def] >> metis_tac[MEM]) >>
  rpt strip_tac >> CCONTR_TAC >>
  qpat_assum `!op. MEM op i.inst_operands /\ _ ==> _` (qspec_then `op` mp_tac) >> simp[]) >>
  strip_tac >> qexists_tac `args'` >> simp[]
QED

Triviality ru_drop_ret_operands:
  ^guarded_source /\ ptr_discipline_of F o2_ptr_ok lo Ck vs /\
  active_inst fn' i t /\ opaque_use_ok fn' /\ i.inst_opcode = RET /\
  ld_joint_core (dyn_floor Ck vs) lo D owners B H G sites fn' tn s t ==>
  (!op. MEM op i.inst_operands ==>
       (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))) /\
  (!op. MEM op (FRONT i.inst_operands) ==> eval_operand op s = eval_operand op t)
Proof
  strip_tac >>
  `frame_reachable F vs Ck stk PG G tn fn i s /\ active_inst fn i s` by
    metis_tac[frame_reachable_while_unrestricted,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `MEM fn Ck.ctx_functions /\ MEM i (fn_insts fn) /\ MEM i (fn_insts fn')` by
    metis_tac[frame_reachable_functions_member,active_inst_mem_fn_insts] >>
  fs[ld_joint_core_def,ld_joint_local_fields_def] >>
  conj_tac >- metis_tac[ru_drop_operand_defined] >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo Ck vs`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
  `o2_ptr_ok pmap fn /\ EVERY (o2_ptr_ok pmap) Ck.ctx_functions` by fs[EVERY_MEM] >>
  `FDOM G SUBSET fn_pv pmap fn` by
    (drule o2_frame_reachable_prov_support >>
     disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  Cases_on `i.inst_operands = []` >> simp[] >>
  rpt strip_tac >>
  `MEM op i.inst_operands` by metis_tac[MEM_FRONT_NOT_NIL] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv pmap fn` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
     qpat_assum `o2_ptr_ok pmap fn` (mp_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
     strip_tac >> qpat_assum `!inst. MEM inst (fn_insts fn) ==> _`
       (qspec_then `i` mp_tac) >>
     simp[ptr_use_o2_ok_def,ptr_addr_only_def,is_pointer_preserving_op_def,
          mem_read_ops_def,mem_write_ops_def] >>
     qexists_tac `v` >> simp[]) >>
  `op_prov H op = NONE /\ op_taint tn op = {}` by
    (conj_tac >- (Cases_on `op` >> fs[op_prov_def] >> rename1 `FLOOKUP H v` >>
                 Cases_on `FLOOKUP H v` >> simp[] >>
                 qpat_assum `occurrence_env_ok _ _ _ H G`
                   (mp_tac o REWRITE_RULE [occurrence_env_ok_def]) >>
                 strip_tac >>
                 qpat_assum `!v id. FLOOKUP H v = SOME id ==> _`
                   (qspec_then `v` mp_tac) >> simp[]) >>
     CCONTR_TAC >> qpat_assum `taint_ok fn tn i s`
       (mp_tac o REWRITE_RULE [taint_ok_def]) >> strip_tac >>
     qpat_assum `!op. MEM op i.inst_operands /\ _ ==> _` (qspec_then `op` mp_tac) >>
     simp[]) >>
  `!v. op = Var v ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    metis_tac[ld_active_operand_ir_var,ret_front_non_retpc] >>
  irule ld_env_operand_clean >> metis_tac[]
QED

Triviality ru_drop_frame_restrict:
  drop_frame sites lo owner fn fn' HP s t /\ owner <> a /\
  (!id. MEM (SOME id) HP ==> FST id <> a) ==>
  drop_frame (DRESTRICT sites {id | FST id <> a}) lo owner fn fn' HP s t
Proof
  strip_tac >>
  `ld_params_agree (DRESTRICT sites {id | FST id <> a}) HP s t` by
    (irule ld_params_agree_restrict >> fs[drop_frame_def]) >>
  fs[drop_frame_def,ld_joint_allocas_def,FLOOKUP_DRESTRICT] >> rpt strip_tac >> res_tac
QED

Triviality ru_drop_site_restrict:
  (!id. h = SOME id ==> FST id <> a) ==>
  drop_site_reloc (DRESTRICT sites {id | FST id <> a}) h p =
  drop_site_reloc sites h p
Proof
  Cases_on `h` >> simp[drop_site_reloc_def,FLOOKUP_DRESTRICT]
QED

Triviality ru_drop_saved_ghost_restrict:
  drop_ghosts lo fl sites fn HP H PG G tn PG' G' tn' /\
  (!v id. FLOOKUP H v = SOME id ==> FST id <> a) /\
  (!id. MEM (SOME id) HP ==> FST id <> a) ==>
  drop_ghosts lo fl (DRESTRICT sites {id | FST id <> a}) fn
    HP H PG G tn PG' G' tn'
Proof
  simp[drop_ghosts_def] >> strip_tac >> rpt conj_tac
  >- (irule GENLIST_CONG >> simp[] >> rpt strip_tac >>
      CONV_TAC SYM_CONV >> irule ru_drop_site_restrict >>
      IF_CASES_TAC >> simp[] >> metis_tac[EL_MEM])
  >- (gen_tac >> first_x_assum (qspec_then `v` SUBST1_TAC) >>
      IF_CASES_TAC >> simp[] >>
      CONV_TAC SYM_CONV >> irule ru_drop_site_restrict >> metis_tac[]) >>
  rpt strip_tac >> gvs[FLOOKUP_DRESTRICT,AllCaseEqs()] >> metis_tac[]
QED

Triviality ru_drop_saved_restrict:
  !U stk stk'.
    drop_saved C' sites lo U stk (MAP (\f. f.cf_state) stk') /\
    drop_saved_frames C' lo fl sites U stk stk' /\
    occurrence_saved_ok fl B U stk /\ ~MEM a (MAP (\u. u.of_owner) U) ==>
    drop_saved C' (DRESTRICT sites {id | FST id <> a}) lo
      U stk (MAP (\f. f.cf_state) stk') /\
    drop_saved_frames C' lo fl (DRESTRICT sites {id | FST id <> a}) U stk stk'
Proof
  Induct >> Cases_on `stk` >> Cases_on `stk'` >>
  simp[drop_saved_def,drop_saved_frames_def,occurrence_saved_ok_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `occurrence_env_ok fl B _ saved.of_prov f.cf_prov` >>
  rename1 `drop_saved C' sites lo U stk (MAP (\f. f.cf_state) stk')` >>
  `!v id. FLOOKUP saved.of_prov v = SOME id ==> FST id <> a` by
    (fs[occurrence_env_ok_def] >> metis_tac[]) >>
  `!id. MEM (SOME id) saved.of_params ==> FST id <> a` by
    (rpt gen_tac >> simp[MEM_EL] >> strip_tac >>
     qpat_assum `LIST_REL _ saved.of_params f.cf_params`
       (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >> strip_tac >>
     qpat_assum `!n. n < LENGTH saved.of_params ==> _`
       (qspec_then `n` (mp_tac o UNDISCH)) >>
     qpat_x_assum `SOME id = EL n saved.of_params`
       (fn th => PURE_REWRITE_TAC [SYM th]) >>
     simp[occurrence_param_ok_def] >> metis_tac[]) >>
  `drop_saved C' sites lo U stk (MAP (\f. f.cf_state) stk') /\
   drop_saved_frames C' lo fl sites U stk stk'` by
    (simp[drop_saved_frames_def] >> rpt strip_tac >>
     qpat_assum `k < LENGTH stk` (fn bound =>
       qpat_assum `!k. k < SUC (LENGTH stk) ==> _`
         (qspec_then `SUC k` (strip_assume_tac o SIMP_RULE (srw_ss()) [bound,EL]))) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!stk stk'. drop_saved _ _ _ U _ _ /\ _ ==> _` drule_all >> strip_tac >>
  conj_tac
  >- (qexists_tac `target` >> simp[] >> conj_tac
      >- (irule ru_drop_frame_restrict >> metis_tac[])
      >> irule ld_env_agree_restrict >> simp[] >> metis_tac[]) >>
  Cases >> simp[]
  >- (qpat_assum `!k. k < SUC (LENGTH stk) ==> _`
        (qspec_then `0` (strip_assume_tac o SIMP_RULE (srw_ss()) [EL])) >>
      irule ru_drop_saved_ghost_restrict >> asm_rewrite_tac[]) >>
  fs[drop_saved_frames_def] >> metis_tac[]
QED

Triviality ru_drop_lookup_block:
  unused_alloca_drop fn fn' /\ lookup_block l fn.fn_blocks = SOME bb ==>
  lookup_block l fn'.fn_blocks =
    SOME (bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  qpat_x_assum `unused_alloca_drop fn fn'`
    (strip_assume_tac o PURE_REWRITE_RULE [unused_alloca_drop_def]) >>
  `!i. MEM i bb.bb_instructions ==> (MEM i (fn_insts fn') <=> ~Q i)` by
    (rpt strip_tac >> gvs[fn_insts_def,fn_insts_blocks_MEM,MEM_FILTER,MEM_MAP,PULL_EXISTS] >>
     metis_tac[]) >>
  qpat_x_assum `fn' = _` (fn th => simp_tac bool_ss [BETA_RULE (AP_TERM
    (Term `\fn:ir_function. fn.fn_blocks`) th)]) >>
  simp[lookup_block_map,basic_block_component_equality,FILTER_EQ]
QED

Triviality ru_drop_entry_state:
  s.vs_prev_bb = NONE /\ s.vs_inst_idx = 0 /\ enters_block fn s s1 ==>
  s1 = s
Proof
  simp[enters_block_def] >> strip_tac >>
  drule_all venomExecProofsTheory.eval_phis_no_prev >> simp[]
QED

Triviality ru_drop_callee_enters:
  first_block_no_phi fn /\ setup_callee fn args s = SOME cs ==> enters_block fn cs cs
Proof
  Cases_on `fn.fn_blocks` >>
  simp[setup_callee_def,first_block_no_phi_def,enters_block_def,lookup_block_def,FIND_thm] >>
  strip_tac >> qpat_x_assum `_ = cs` (SUBST_ALL_TAC o SYM) >>
  Cases_on `h.bb_instructions` >>
  gvs[venomExecProofsTheory.eval_phis_no_phis,phi_prefix_length_def,eval_phis_def]
QED

Triviality ru_drop_entry_image:
  wf_function fn /\ first_block_no_phi fn' /\ unused_alloca_drop fn fn' /\
  setup_callee fn args s = SOME cs /\ enters_block fn cs s1 ==>
  ?ct. setup_callee fn' args' t = SOME ct /\
       s1 = cs /\ enters_block fn' ct ct /\ drop_control fn fn' cs ct
Proof
  strip_tac >>
  `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by gvs[setup_callee_def] >>
  `s1 = cs` by metis_tac[ru_drop_entry_state] >>
  qpat_assum `unused_alloca_drop fn fn'`
    (strip_assume_tac o PURE_REWRITE_RULE [unused_alloca_drop_def]) >>
  `?ct. setup_callee fn' args' t = SOME ct` by gvs[setup_callee_def] >>
  `cs.vs_current_bb = ct.vs_current_bb /\ ct.vs_prev_bb = NONE /\ ct.vs_inst_idx = 0` by
    (Cases_on `fn.fn_blocks` >> gvs[setup_callee_def]) >>
  qpat_assum `enters_block fn cs s1`
    (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
  drule_all ru_drop_lookup_block >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `enters_block fn' ct ct` by metis_tac[ru_drop_callee_enters] >>
  `0 < LENGTH bb.bb_instructions` by
    (`bb_well_formed bb` by metis_tac[wf_function_def] >>
     Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def]) >>
  qexists_tac `ct` >> gvs[drop_control_def]
QED

Triviality ru_drop_call_aligned:
  drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites
    (MAP (\f. f.cf_state) stk') /\
  drop_ghosts lo (dyn_floor Ck vs) sites fn' HP H PG G tn PG' G' tn' /\
  drop_saved_frames C' lo (dyn_floor Ck vs) sites U stk stk' /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn i s /\ active_inst fn' i t /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (nm,ops) /\
  lookup_function nm Ck.ctx_functions = SOME callee /\
  lookup_function nm C'.ctx_functions = SOME callee' /\
  wf_function callee /\ first_block_no_phi callee' /\ unused_alloca_drop callee callee' /\
  eval_operands ops s = SOME args /\ eval_operands ops t = SOME args' /\
  LENGTH args = LENGTH ops /\ LENGTH args' = LENGTH ops /\
  (!k. k < LENGTH ops ==>
     ld_value_agree sites (op_prov H (EL k ops)) {} (EL k args) (EL k args')) /\
  setup_callee callee args s = SOME cs /\
  enters_block callee cs s1 /\ active_inst callee i1 s1 ==>
  ?ct. setup_callee callee' args' t = SOME ct /\ enters_block callee' ct ct /\
       drop_aligned vs Ck C' lo D
         (<| cf_fn := fn; cf_inst := i; cf_state := s;
             cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
         (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn callee i) callee i1 s1
         (<| cf_fn := fn'; cf_inst := i; cf_state := t;
             cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
         (MAP (op_prov G') ops) FEMPTY (callee_entry_taint F G' tn' callee' i) callee' ct
Proof
  strip_tac >> drule_all ru_drop_entry_image >>
  disch_then (qspecl_then [`t`,`args'`] strip_assume_tac) >>
  qexists_tac `ct` >> simp[] >>
  `lookup_function callee.fn_name C'.ctx_functions = SOME callee'` by
    metis_tac[lookup_function_selected_name] >>
  qhdtm_assum `drop_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [drop_boundary_def]) >>
  `target = fn'` by metis_tac[optionTheory.SOME_11] >> pop_assum SUBST_ALL_TAC >>
  `~MEM n (a::MAP (\u. u.of_owner) U)` by
    (CCONTR_TAC >> qhdtm_assum `occurrence_annotation_ok`
       (strip_assume_tac o BETA_RULE o REWRITE_RULE [occurrence_annotation_ok_def,EVERY_MEM]) >>
     qpat_assum `!x. MEM x (a::MAP _ U) ==> x < n`
       (qspec_then `n` mp_tac) >> impl_tac >- metis_tac[] >> simp[]) >>
  `!aid. FLOOKUP sites (n,aid) = NONE` by
    (fs[ld_joint_core_def,ld_joint_geometry_def,FLOOKUP_DEF] >>
     gen_tac >> CCONTR_TAC >> qpat_assum `!id. id IN FDOM sites ==> _`
       (qspec_then `(n,aid)` mp_tac) >> impl_tac >- fs[] >> fs[]) >>
  simp[drop_aligned_def] >>
  qexistsl_tac [`SUC n`,`n`,`<| of_owner := a; of_prov := H; of_params := HP |> :: U`,
    `B`,`MAP (op_prov H) ops`,`FEMPTY`,`sites`] >>
  rpt conj_tac
  >- suspend "boundary"
  >- suspend "ghosts"
  >> (drule_all ru_drop_saved_push >> simp[])
QED

Resume ru_drop_call_aligned[boundary]:
  rewrite_tac[drop_boundary_def] >> rpt conj_tac
  >- (irule occ_frame_reachable_call >> metis_tac[])
  >- (irule occurrence_annotation_call >> metis_tac[])
  >- (qexists_tac `callee'` >> simp[] >> suspend "callee")
  >- (simp[drop_saved_def] >>
      fs[ld_joint_core_def,ld_env_agree_def,op_taint_def] >> metis_tac[])
  >> gvs[sortingTheory.SORTED_EQ,setup_callee_def]
QED

Resume ru_drop_call_aligned[callee]:
  qhdtm_assum `ld_joint_core` (strip_assume_tac o PURE_REWRITE_RULE [ld_joint_core_def]) >>
  conj_tac
  >- (fs[drop_frame_def] >>
      gvs[setup_callee_def,ld_params_agree_def,EL_MAP,ld_joint_allocas_def]) >>
  `ld_joint_geometry sites FEMPTY lo (n::a::MAP (\u. u.of_owner) U)` by
    (fs[ld_joint_geometry_def] >> metis_tac[]) >>
  simp[ld_joint_core_def,occurrence_env_ok_def] >>
  gvs[setup_callee_def,ld_env_agree_def,ld_joint_local_fields_def,ld_shared_agree_def,
      ld_joint_geometry_def] >> metis_tac[]
QED

Resume ru_drop_call_aligned[ghosts]:
  simp[drop_ghosts_def] >> conj_tac
  >- (simp[LIST_EQ_REWRITE,EL_MAP,EL_GENLIST] >>
      rpt strip_tac >> Cases_on `EL x ops` >> simp[op_prov_def,drop_site_reloc_def] >>
      rename1 `FLOOKUP G v` >>
      `MEM (Var v) i.inst_operands` by
        (gvs[decode_invoke_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
      `MEM v (fn_ir_vars fn')` by metis_tac[ld_active_operand_ir_var] >>
      fs[drop_ghosts_def,drop_site_reloc_def]) >>
  fs[drop_ghosts_def,drop_site_reloc_def] >> metis_tac[]
QED

Finalise ru_drop_call_aligned

Triviality ru_drop_ret_opcode:
  o2_ptr_ok P fn /\ active_inst fn i s /\ step_inst fuel C i s = IntRet ret u ==>
  i.inst_opcode = RET
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  drule o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >>
  qpat_x_assum `o2_ptr_ok P fn` (mp_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` (qspec_then `i` mp_tac) >>
  Cases_on `i.inst_opcode` >> simp[]
QED

Triviality ru_drop_saved_next_control:
  wf_function fn /\ drop_control fn fn' s t /\ active_inst fn i s /\
  MEM i (fn_insts fn') /\ active_inst fn next (s with vs_inst_idx := SUC s.vs_inst_idx) ==>
  drop_control fn fn' (s with vs_inst_idx := SUC s.vs_inst_idx)
    (t with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`] wf_active_lookup) >> simp[] >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (mp_tac (Q.INST [`inst` |-> `next`,`s` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`]
      wf_active_lookup) >> simp[get_instruction_def,AllCaseEqs()] >> strip_tac >> fs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`func` |-> `fn`,`target` |-> `fn'`,`inst` |-> `i`] drop_control_next) >>
  gvs[get_instruction_def,AllCaseEqs()]
QED

Triviality ru_drop_saved_tail:
  drop_saved_frames C' lo fl sites (u::U) (f::stk) (f'::stk') ==>
  drop_saved_frames C' lo fl sites U stk stk'
Proof
  simp[drop_saved_frames_def] >> strip_tac >> gen_tac >> strip_tac >>
  qpat_assum `k < LENGTH stk` (fn bound =>
    qpat_assum `!k. k < SUC (LENGTH stk) ==> _`
      (qspec_then `SUC k` (strip_assume_tac o SIMP_RULE (srw_ss()) [bound,EL]))) >>
  asm_rewrite_tac[]
QED

Triviality ru_drop_return_align:
  drop_boundary vs Ck C' lo D (f::stk) PG G tn fn i s t
    n a (u::U) B HP H sites (f'.cf_state::MAP (\f. f.cf_state) stk') /\
  drop_saved_frames C' lo (dyn_floor Ck vs) sites (u::U) (f::stk) (f'::stk') /\
  drop_ghosts lo (dyn_floor Ck vs) sites fn' HP H PG G tn PG' G' tn' /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  wf_function f.cf_fn /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
  f.cf_inst.inst_opcode = INVOKE /\ active_inst fn i s /\
  step_inst fuel Ck i s = IntRet ret s /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (merge_callee_state f.cf_state s) = SOME s1 /\
  active_inst f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  ?t1.
    bind_outputs f'.cf_inst.inst_outputs ret.iret_values
      (merge_callee_state f'.cf_state t) = SOME t1 /\
    drop_aligned vs Ck C' lo D
      stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
      (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
      f'.cf_fn (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >>
  qhdtm_assum `drop_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [drop_boundary_def]) >>
  `occurrence_saved_ok (dyn_floor Ck vs) B (u::U) (f::stk) /\
   ~MEM a (MAP (\u. u.of_owner) (u::U))` by fs[occurrence_annotation_ok_def] >>
  qpat_assum `drop_saved _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [drop_saved_def]) >>
  `lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
   f'.cf_inst = f.cf_inst /\
   drop_ghosts lo (dyn_floor Ck vs) sites f'.cf_fn u.of_params u.of_prov
     f.cf_params f.cf_prov (entry_taint with t_var := f.cf_tvar)
     f'.cf_params f'.cf_prov (entry_taint with t_var := f'.cf_tvar)` by
    (qpat_assum `drop_saved_frames _ _ _ _ _ _ _`
      (mp_tac o SIMP_RULE (srw_ss()) [drop_saved_frames_def]) >>
     strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `target = fn' /\ target' = f'.cf_fn` by metis_tac[optionTheory.SOME_11] >>
  gvs[] >>
  mp_tac (Q.SPECL [`u::U`,`f::stk`,`f'::stk'`]
    (Q.INST [`fl` |-> `dyn_floor Ck vs`] ru_drop_saved_restrict)) >>
  simp[] >> strip_tac >>
  qabbrev_tac `ss = DRESTRICT sites {id | FST id <> a}` >>
  qpat_assum `drop_saved _ ss _ (u::U) _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [drop_saved_def]) >>
  `drop_frame ss lo u.of_owner f.cf_fn f'.cf_fn u.of_params f.cf_state f'.cf_state /\
   ld_env_agree ss f'.cf_fn u.of_prov (entry_taint with t_var := f.cf_tvar)
     f.cf_state f'.cf_state` by metis_tac[optionTheory.SOME_11] >>
  `ld_params_agree ss u.of_params f.cf_state f'.cf_state` by fs[drop_frame_def] >>
  drule_all ld_return_local_restore >> disch_then (qspec_then `t` strip_assume_tac) >>
  qexists_tac `t1` >> simp[drop_aligned_def] >>
  conj_tac >- metis_tac[optionTheory.SOME_11] >>
  qexistsl_tac [`n`,`u.of_owner`,`U`,`DRESTRICT B {id | FST id <> a}`,`u.of_params`,
    `DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs))`,`ss`] >>
  rpt conj_tac
  >- suspend "boundary"
  >- suspend "ghosts"
  >> metis_tac[ru_drop_saved_tail]
QED

Resume ru_drop_return_align[boundary]:
  `drop_control f.cf_fn f'.cf_fn f.cf_state f'.cf_state` by fs[drop_frame_def] >>
  `s1 = (merge_callee_state f.cf_state s) with vs_vars := s1.vs_vars /\
   t1 = (merge_callee_state f'.cf_state t) with vs_vars := t1.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  `active_inst f.cf_fn i1 (f.cf_state with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` by
    (qpat_x_assum `active_inst f.cf_fn i1 _` mp_tac >>
     qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
     simp[active_inst_def,merge_callee_state_def]) >>
  `unused_alloca_drop f.cf_fn f'.cf_fn` by metis_tac[optionTheory.SOME_11] >>
  `MEM f.cf_inst (fn_insts f'.cf_fn)` by
    (`?bb. MEM bb f.cf_fn.fn_blocks /\ MEM f.cf_inst bb.bb_instructions` by
       (qpat_assum `active_inst f.cf_fn f.cf_inst f.cf_state`
          (strip_assume_tac o REWRITE_RULE [active_inst_def]) >> metis_tac[EL_MEM]) >>
     rename1 `MEM f.cf_inst bb.bb_instructions` >>
     mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `f.cf_inst`,
                    `bb` |-> `bb`] ru_drop_keeps_nonalloca) >> simp[]) >>
  drule_all ru_drop_saved_next_control >> strip_tac >>
  `occurrence_annotation_ok (dyn_floor Ck vs) n u.of_owner U
     (DRESTRICT B {id | FST id <> a}) u.of_params
     (DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs))) stk f.cf_params
     (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
     (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` by
    (qpat_assum `occurrence_annotation_ok _ _ _ (_::_) _ _ _ _ _ _ _`
        (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          (Q.INST [`ret` |-> `ret`,`s_end` |-> `s`,`vals` |-> `ret.iret_values`,
            `s'` |-> `s1`,`idx` |-> `SUC f.cf_state.vs_inst_idx`] occurrence_annotation_return))) >>
      asm_simp_tac (srw_ss()) [adopt_return_fmp_def]) >>
  rewrite_tac[drop_boundary_def] >> rpt conj_tac
  >- (irule occ_frame_reachable_ret >> simp[] >>
      qexistsl_tac [`G`,`H`,`HP`,`PG`,`fn`,`fuel`,`ret`,`i`,`s`,`s`] >>
      simp[adopt_return_fmp_def])
  >- first_assum ACCEPT_TAC
  >- (qexists_tac `f'.cf_fn` >> simp[] >> conj_tac
      >- metis_tac[optionTheory.SOME_11] >> suspend "caller")
  >- fs[]
  >> (qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
      fs[sortingTheory.SORTED_EQ,relationTheory.transitive_def,merge_callee_state_def])
QED

Resume ru_drop_return_align[caller]:
  rewrite_tac[drop_frame_def,ld_joint_core_def] >> rpt conj_tac
  >- suspend "control"
  >- suspend "params"
  >- suspend "allocas"
  >- suspend "saved_sites"
  >- suspend "frontiers"
  >- suspend "bound"
  >- suspend "bound1"
  >- suspend "bound2"
  >- suspend "source_env"
  >- suspend "site_lookup"
  >- suspend "geometry"
  >- suspend "dynamic"
  >- suspend "env"
  >- suspend "fields"
  >- suspend "memory"
  >- suspend "dyn_memory"
  >- suspend "shared"
  >> suspend "returndata"
QED

val ru_drop_return_state_tac =
  qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
  qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]);

Resume ru_drop_return_align[control]:
  ru_drop_return_state_tac >>
  simp_tac (srw_ss()) [drop_control_def,merge_callee_state_def] >>
  qpat_assum `drop_control _ _ (f.cf_state with vs_inst_idx := _) _`
    (ACCEPT_TAC o SIMP_RULE (srw_ss()) [drop_control_def])
QED
Resume ru_drop_return_align[params]:
  ru_drop_return_state_tac >> fs[drop_frame_def,ld_params_agree_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[allocas]:
  ru_drop_return_state_tac >> fs[drop_frame_def,ld_joint_allocas_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[saved_sites]:
  ru_drop_return_state_tac >> fs[drop_frame_def,merge_callee_state_def] >> metis_tac[]
QED
Resume ru_drop_return_align[frontiers]:
  ru_drop_return_state_tac >> fs[drop_frame_def,merge_callee_state_def] >> metis_tac[]
QED
Resume ru_drop_return_align[bound]:
  ru_drop_return_state_tac >> fs[drop_frame_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[bound1]:
  ru_drop_return_state_tac >> fs[drop_frame_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[bound2]:
  ru_drop_return_state_tac >> fs[drop_frame_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[source_env]:
  fs[occurrence_annotation_ok_def]
QED
Resume ru_drop_return_align[site_lookup]:
  fs[ld_joint_core_def,Abbr `ss`,FLOOKUP_DRESTRICT,AllCaseEqs()] >> metis_tac[]
QED
Resume ru_drop_return_align[geometry]:
  fs[ld_joint_core_def,Abbr `ss`] >>
  drule ld_joint_geometry_drop_owner >> simp[]
QED
Resume ru_drop_return_align[dynamic]:
  fs[ld_joint_core_def,ld_dyn_floor_ok_def,Abbr `ss`,FLOOKUP_DRESTRICT,AllCaseEqs()] >>
  metis_tac[]
QED
Resume ru_drop_return_align[env]:
  fs[ld_env_agree_def,op_taint_def]
QED
Resume ru_drop_return_align[fields]:
  ru_drop_return_state_tac >> fs[ld_joint_local_fields_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[memory]:
  ru_drop_return_state_tac >>
  fs[ld_joint_core_def,merge_callee_state_def,Abbr `ss`] >>
  irule o1LowerDloadMapEvolutionTheory.ld_memory_agree_restrict >> simp[]
QED
Resume ru_drop_return_align[dyn_memory]:
  ru_drop_return_state_tac >> fs[ld_joint_core_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[shared]:
  `frame_reachable F vs Ck (f::stk) PG G tn fn i s` by
    metis_tac[occ_frame_reachable_projection] >>
  `s.vs_call_ctx = f.cf_state.vs_call_ctx` by metis_tac[ptr_reachable_stack_call_ctx,MEM] >>
  ru_drop_return_state_tac >> fs[ld_joint_core_def,ld_shared_agree_def,merge_callee_state_def]
QED
Resume ru_drop_return_align[returndata]:
  ru_drop_return_state_tac >> fs[ld_joint_core_def,merge_callee_state_def]
QED

Resume ru_drop_return_align[ghosts]:
  `drop_ghosts lo (dyn_floor Ck vs) ss f'.cf_fn u.of_params u.of_prov
     f.cf_params f.cf_prov (entry_taint with t_var := f.cf_tvar)
     f'.cf_params f'.cf_prov (entry_taint with t_var := f'.cf_tvar)` by
    (qpat_assum `drop_saved_frames _ _ _ ss _ _ _`
      (mp_tac o SIMP_RULE (srw_ss()) [drop_saved_frames_def]) >>
     strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `!id b c z k. FLOOKUP ss id = SOME (b,c,z) /\ k < z ==>
        (c+k IN tn'.t_mem <=> b+k IN tn.t_mem)` by
    (fs[drop_ghosts_def,Abbr `ss`,FLOOKUP_DRESTRICT,AllCaseEqs()] >> metis_tac[]) >>
  fs[drop_ghosts_def,DRESTRICT_DRESTRICT,INTER_COMM,FLOOKUP_DRESTRICT] >>
  simp[drop_site_reloc_def] >> rpt strip_tac >>
  Cases_on `v IN set f.cf_inst.inst_outputs` >> gvs[drop_site_reloc_def] >> metis_tac[]
QED

Finalise ru_drop_return_align

Triviality ru_drop_saved_call:
  !vs C stk PG G tn fn i s. frame_reachable F vs C stk PG G tn fn i s ==>
  EVERY (\f. active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> simp[] >> metis_tac[]
QED

Triviality ru_drop_saved_active:
  wf_function fn /\ active_inst fn i s /\ i.inst_opcode = INVOKE /\
  u.vs_current_bb = s.vs_current_bb ==>
  ?next. active_inst fn next (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all wf_active_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (fs[get_instruction_def,AllCaseEqs(),bb_well_formed_def] >>
     CCONTR_TAC >> `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     metis_tac[LAST_EL,venomExecProofsTheory.is_terminator_not_invoke]) >>
  qexists_tac `EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  simp[active_inst_def] >>
  qexists_tac `bb` >> simp[] >> metis_tac[venomExecPropsTheory.lookup_block_label]
QED

Triviality ru_drop_call_signature:
  ^drop_input /\ ^lo_facts ==>
  (!f. MEM f Ck.ctx_functions ==> wf_function f /\ first_block_no_phi f) /\
  (!f. MEM f C'.ctx_functions ==> wf_function f /\ first_block_no_phi f /\ opaque_use_ok f) /\
  (!nm f. lookup_function nm Ck.ctx_functions = SOME f ==>
     ?f'. lookup_function nm C'.ctx_functions = SOME f' /\ unused_alloca_drop f f') /\
  (!nm f'. lookup_function nm C'.ctx_functions = SOME f' ==>
     ?f. lookup_function nm Ck.ctx_functions = SOME f /\ unused_alloca_drop f f')
Proof
  strip_tac >> drule_all ru_drop_statics >> strip_tac >>
  fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM] >>
  metis_tac[optionTheory.SOME_11]
QED

Triviality ru_drop_ret_match:
  ^guarded_source /\ ptr_discipline_of F o2_ptr_ok lo Ck vs /\
  active_inst fn' i t /\ opaque_use_ok fn' /\ i.inst_opcode = RET /\
  ld_joint_core (dyn_floor Ck vs) lo D owners B H G sites fn' tn s t ==>
  (!ret u. step_inst fuel Ck i s = IntRet ret u ==>
      ?ret'. step_inst fuel C' i t = IntRet ret' t /\
             u = s /\ ret'.iret_values = ret.iret_values /\
             ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE) /\
  (!ret' u. step_inst fuel C' i t = IntRet ret' u ==>
      ?ret. step_inst fuel Ck i s = IntRet ret s /\
            u = t /\ ret'.iret_values = ret.iret_values /\
            ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE)
Proof
  strip_tac >> drule_all ru_drop_ret_operands >> strip_tac >>
  simp[step_inst_non_invoke] >> conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all ret_front_transfer >> metis_tac[]) >>
  mp_tac (Q.INST [`s` |-> `t`,`t` |-> `s`,`ir` |-> `ret'`,`s'` |-> `u`]
    ret_front_transfer) >>
  impl_tac >- metis_tac[] >> metis_tac[]
QED

(* 5. Call and return, both ways. *)
Theorem ru_drop_call_return:
  ^drop_input /\ ^lo_facts ==>
  (!stk PG G tn fn i s stk' PG' G' tn' fn' t nm ops callee args cs s1 i1.
     ^guarded_source /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
     i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
     lookup_function nm Ck.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee i1 s1 ==>
     ?callee' args' ct t1.
       lookup_function nm C'.ctx_functions = SOME callee' /\
       eval_operands ops t = SOME args' /\ setup_callee callee' args' t = SOME ct /\
       enters_block callee' ct t1 /\
       drop_aligned vs Ck C' lo D
         (<| cf_fn := fn; cf_inst := i; cf_state := s;
             cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
         (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn callee i) callee i1 s1
         (<| cf_fn := fn'; cf_inst := i; cf_state := t;
             cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
         (MAP (op_prov G') ops) FEMPTY (callee_entry_taint F G' tn' callee' i) callee' t1) /\
  ^call_case /\
  (!f stk PG G tn fn i s f' stk' PG' G' tn' fn' t ret s_end s1 i1 fuel.
     frame_reachable_while F ^not_stopped vs Ck (f::stk) PG G tn fn i s /\
     ~decode_stop G tn fn s /\
     ru_drop_inv vs Ck C' lo D (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' i t /\
     step_inst fuel Ck i s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s1 /\
     active_inst f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     ?ret' t_end t1.
       step_inst fuel C' i t = IntRet ret' t_end /\
       bind_outputs f'.cf_inst.inst_outputs ret'.iret_values
         (adopt_return_fmp ret' (merge_callee_state f'.cf_state t_end)) = SOME t1 /\
       drop_aligned vs Ck C' lo D
         stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
         (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
         f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
         stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
         (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
         f'.cf_fn (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)) /\
  ^return_case
Proof
  strip_tac >> drule_all ru_drop_call_signature >> strip_tac >>
  rpt conj_tac
  >- suspend "call_forward"
  >- suspend "call_back"
  >- suspend "return_forward"
  >> suspend "return_back"
QED

(* 6. A window's position facts.  One step further is in a window only if
   this position is, or is a copy. *)
Theorem ru_drop_window_position:
  (?b e. revert_forward_pair bb b e /\ b < SUC k /\ SUC k <= e) ==>
  (?b e. revert_forward_pair bb b e /\ b < k /\ k <= e) \/
  ?e. revert_forward_pair bb k e
Proof
  cheat
QED

(* 7. No position after a copy holds an ALLOCA, so none is skipped there. *)
Theorem ru_drop_window_no_alloca:
  revert_forward_pair bb b e /\ b < k /\ k <= e ==>
  ?i. get_instruction bb k = SOME i /\ (i.inst_opcode = ASSIGN \/ i.inst_opcode = REVERT)
Proof
  cheat
QED

(* 8. Dropping unused ALLOCAs keeps every window, with the same copy. *)
Theorem ru_drop_window_filter:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  MEM bb fn.fn_blocks /\ revert_forward_pair bb b e ==>
  revert_forward_pair
    (bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)))
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE e bb.bb_instructions))) /\
  EL (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)))
    (FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) = EL b bb.bb_instructions
Proof
  cheat
QED

(* 8a. One window around a position.  ru_drop_window_filter and this give 8b.
   Export owed: inl_revert_forward_unique_start, [local] in
   functionInlinerSiteAccessWindow, is the case of equal ends. *)
Theorem ru_drop_window_unique:
  revert_forward_pair bb b e /\ b < k /\ k <= e /\
  revert_forward_pair bb b' e' /\ b' < k /\ k <= e' ==>
  b' = b /\ e' = e
Proof
  cheat
QED

Triviality ru_drop_filter_prefix_mono:
  !xs (keep:instruction -> bool) m n.
    m <= n ==> LENGTH (FILTER keep (TAKE m xs)) <= LENGTH (FILTER keep (TAKE n xs))
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `m` >> Cases_on `n` >> Cases_on `keep h` >> simp[]
QED

(* 8b. The source window of ru_drop_inv's second arm and the target window
   of drop_revert_tail open with the same copy. *)
Theorem ru_drop_window_tie:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  drop_control fn fn' s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  revert_forward_pair bb' b' e' /\ b' < t.vs_inst_idx /\ t.vs_inst_idx <= e' ==>
  b' = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)) /\
  e' = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE e bb.bb_instructions)) /\
  EL b' bb'.bb_instructions = EL b bb.bb_instructions
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  qpat_assum `drop_control fn fn' s t` (strip_assume_tac o PURE_REWRITE_RULE [drop_control_def]) >>
  rename1 `t.vs_inst_idx = LENGTH (FILTER _ (TAKE s.vs_inst_idx ctrl_bb.bb_instructions))` >>
  `ctrl_bb = bb` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `bb' = bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  qabbrev_tac `keep = \i. MEM i (fn_insts fn')` >>
  qabbrev_tac `b1 = LENGTH (FILTER keep (TAKE b bb.bb_instructions))` >>
  qabbrev_tac `e1 = LENGTH (FILTER keep (TAKE e bb.bb_instructions))` >>
  `revert_forward_pair bb' b1 e1` by
    (mp_tac ru_drop_window_filter >> simp[Abbr `keep`,Abbr `b1`,Abbr `e1`]) >>
  `b < LENGTH bb.bb_instructions /\ (EL b bb.bb_instructions).inst_opcode = RETURNDATACOPY` by
    (qpat_assum `revert_forward_pair bb b e`
      (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()]) >>
  `keep (EL b bb.bb_instructions)` by
    (simp[Abbr `keep`] >> irule ru_drop_keeps_nonalloca >>
     `(EL b bb.bb_instructions).inst_opcode <> ALLOCA` by simp[] >>
     metis_tac[EL_MEM]) >>
  `SUC b1 = LENGTH (FILTER keep (TAKE (SUC b) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`b:num`] filter_take_keep) >>
     simp[Abbr `b1`]) >>
  `b1 < t.vs_inst_idx /\ t.vs_inst_idx <= e1` by
    (`SUC b <= s.vs_inst_idx` by decide_tac >>
     `SUC b1 <= t.vs_inst_idx /\ t.vs_inst_idx <= e1` suffices_by decide_tac >>
     conj_tac
     >- (qpat_assum `SUC b1 = _` (fn th => PURE_REWRITE_TAC [th]) >>
         simp[Abbr `keep`,ru_drop_filter_prefix_mono])
     >> simp[Abbr `keep`,Abbr `e1`,ru_drop_filter_prefix_mono]) >>
  `b' = b1 /\ e' = e1` by
    metis_tac[Q.INST [`bb` |-> `bb'`,`k` |-> `t.vs_inst_idx`,
                      `b` |-> `b1`,`e` |-> `e1`] ru_drop_window_unique] >>
  mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`b:num`] filter_take_el) >>
  simp[Abbr `keep`,Abbr `b1`,Abbr `e1`]
QED

(* 9. No case but the copy's step enters a window: an ordinary step, a
   block entry, the caller's next instruction after a return. *)
Theorem ru_drop_pair_stays:
  (!fuel ctx fn i s s'.
     step_inst fuel ctx i s = OK s' /\ ~is_terminator i.inst_opcode /\
     ~^source_after /\ ~in_revert_forward fn s ==>
     ~^(after_copy ``fn:ir_function`` ``s' with vs_inst_idx := SUC s.vs_inst_idx``)) /\
  (!fn s s1. enters_block fn s s1 ==> ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)) /\
  (!fn i s u.
     wf_function fn /\ active_inst fn i s /\ i.inst_opcode = INVOKE /\
     u.vs_current_bb = s.vs_current_bb ==>
     ~^(after_copy ``fn:ir_function`` ``u with vs_inst_idx := SUC s.vs_inst_idx``))
Proof
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `s'.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      CCONTR_TAC >> fs[] >>
      `(?b e. revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e) \/
       (?e. revert_forward_pair bb s.vs_inst_idx e)` by metis_tac[ru_drop_window_position] >>
      fs[in_revert_forward_def,revert_forward_at_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `enters_block fn s s1` (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
      `s_phi.vs_current_bb = s.vs_current_bb` by
        metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
      CCONTR_TAC >> gvs[] >>
      `(EL b bb.bb_instructions).inst_opcode = PHI` by simp[venomExecProofsTheory.phi_prefix_length_el_phi] >>
      fs[revert_forward_pair_def,get_instruction_def,AllCaseEqs()]) >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
  `get_instruction bb s.vs_inst_idx = SOME i` by metis_tac[wf_active_lookup,optionTheory.SOME_11] >>
  `b <= s.vs_inst_idx /\ s.vs_inst_idx <= e` by decide_tac >>
  mp_tac (Q.SPECL [`bb`,`b:num`,`e:num`,`s.vs_inst_idx`,`i:instruction`]
    revert_forward_pair_interval_opcode) >> simp[]
QED

val ru_drop_reached_tac =
  drule frame_reachable_while_unrestricted >> strip_tac >>
  imp_res_tac o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active >>
  imp_res_tac frame_reachable_functions_member;

val ru_drop_pre_call_tac =
  `wf_function fn` by metis_tac[] >>
  `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
   frame_reachable F vs C' stk' PG' G' tn' fn' i t /\
   ~decode_stop G tn fn s` by metis_tac[ru_drop_boundary_pair] >>
  qhdtm_assum `drop_pair`
    (strip_assume_tac o PURE_REWRITE_RULE [drop_pair_def]) >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `opaque_use_ok fn'` by metis_tac[] >>
  drule_all drop_boundary_core >> strip_tac >>
  drule_all ru_drop_call_args >> strip_tac;

val ru_drop_leave_frame_tac =
  mp_tac (Q.INST [`Ck` |-> `remove_unused_context_with remove_unused_keep_alloca_op C`]
    ru_drop_entry) >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (match_mp_tac o last o CONJUNCTS);

Resume ru_drop_call_return[call_forward]:
  rpt gen_tac >> strip_tac >> ru_drop_reached_tac >> ru_drop_pre_call_tac >>
  `?callee'. lookup_function nm C'.ctx_functions = SOME callee' /\
             unused_alloca_drop callee callee'` by metis_tac[] >>
  `wf_function callee /\ first_block_no_phi callee'` by metis_tac[lookup_function_MEM] >>
  first_x_assum drule >> strip_tac >>
  drule_all ru_drop_call_aligned >> metis_tac[]
QED

Resume ru_drop_call_return[call_back]:
  MAP_EVERY qx_gen_tac [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,
                       `nm`,`ops`,`callee'`,`args'`,`ct`,`t1`,`j1`] >>
  strip_tac >>
  qpat_x_assum `pullback_at _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [Once pullback_at_def]) >>
  ru_drop_reached_tac >>
  `i = j` by
    (imp_res_tac ru_drop_inv_drop_rel >> fs[drop_rel_def,drop_revert_tail_def,drop_pair_def] >> metis_tac[]) >>
  pop_assum SUBST_ALL_TAC >>
  rename1 `frame_reachable_while F _ vs Ck stk PG G tn fn i s` >>
  ru_drop_pre_call_tac >>
  `?callee. lookup_function nm Ck.ctx_functions = SOME callee /\
            unused_alloca_drop callee callee'` by metis_tac[] >>
  `wf_function callee /\ first_block_no_phi callee /\ first_block_no_phi callee'` by
    metis_tac[lookup_function_MEM] >>
  `?args. eval_operands ops s = SOME args` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
  first_x_assum drule >> strip_tac >>
  `?cs. setup_callee callee args s = SOME cs` by fs[wf_function_def,fn_has_entry_def,setup_callee_def,NULL_EQ] >>
  `enters_block callee cs cs` by metis_tac[ru_drop_callee_enters] >>
  drule_all ld_wf_enters_block_fetch >> strip_tac >>
  rename1 `active_inst callee i1 cs` >>
  drule_all ru_drop_call_aligned >> strip_tac >> gvs[] >>
  `t1 = ct` by (irule ru_drop_entry_state >> gvs[setup_callee_def] >> metis_tac[]) >>
  pop_assum SUBST_ALL_TAC >>
  ru_drop_leave_frame_tac >>
  qexistsl_tac [`<|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
       cf_prov := G; cf_tvar := tn.t_var|> :: stk`,`MAP (op_prov G) ops`,`FEMPTY`,`tn with t_var := FEMPTY`,
    `callee`,`i1`,`cs`] >>
  rpt conj_tac
  >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
      BETA_TAC >> simp[] >> metis_tac[])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- metis_tac[CONJUNCT1 (CONJUNCT2 ru_drop_pair_stays)]
  >- first_assum ACCEPT_TAC >>
  irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_call)) >> simp[] >> metis_tac[]
QED

val ru_drop_pre_return_tac =
  `wf_function fn` by metis_tac[] >>
  `drop_pair vs Ck C' lo D (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' i t /\
   frame_reachable F vs C' (f'::stk') PG' G' tn' fn' i t /\
   ~decode_stop G tn fn s` by metis_tac[ru_drop_boundary_pair] >>
  pop_assum strip_assume_tac >>
  qhdtm_assum `drop_pair`
    (strip_assume_tac o PURE_REWRITE_RULE [drop_pair_def]) >>
  `wf_function f.cf_fn /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
   f.cf_inst.inst_opcode = INVOKE` by
    (imp_res_tac ru_drop_saved_call >> fs[] >> metis_tac[]) >>
  `opaque_use_ok fn'` by metis_tac[lookup_function_MEM] >>
  drule_all drop_boundary_core >> strip_tac >>
  drule_all ru_drop_ret_match >>
  disch_then (qspecl_then [`fuel`,`C'`] strip_assume_tac) >>
  Cases_on `U` >- fs[drop_saved_frames_def] >> fs[];

Resume ru_drop_call_return[return_forward]:
  rpt gen_tac >> strip_tac >> ru_drop_reached_tac >>
  `i.inst_opcode = RET` by
    (fs[ptr_discipline_of_def,EVERY_MEM] >> metis_tac[ru_drop_ret_opcode]) >>
  ru_drop_pre_return_tac >>
  qpat_assum `!ret u. step_inst fuel _ i s = _ ==> _`
    (qspecl_then [`ret`,`s_end`]
      (fn th => qpat_assum `step_inst fuel _ i s = IntRet ret s_end`
        (strip_assume_tac o MATCH_MP th))) >>
  fs[adopt_return_fmp_def] >>
  drule_all ru_drop_return_align >> metis_tac[]
QED

Resume ru_drop_call_return[return_back]:
  rewrite_tac[pullback_return_case_def] >> BETA_TAC >>
  MAP_EVERY qx_gen_tac [`f'`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,
    `t`,`ret'`,`t_end`,`t1`,`j1`,`fuel`] >>
  strip_tac >>
  qpat_x_assum `pullback_at _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [Once pullback_at_def]) >>
  imp_res_tac ru_drop_inv_drop_rel >>
  Cases_on `stk`
  >- fs[drop_rel_def,drop_revert_tail_def,drop_pair_def,drop_saved_frames_def] >>
  rename1 `frame_reachable_while F _ vs _ (f::stk) PG G tn fn i s` >>
  ru_drop_reached_tac >>
  `i = j /\ lookup_function fn.fn_name C'.ctx_functions = SOME fn'` by
    (fs[drop_rel_def,drop_revert_tail_def,drop_pair_def] >> metis_tac[]) >>
  qpat_x_assum `i = j` (SUBST_ALL_TAC o SYM) >>
  `i.inst_opcode = RET` by
    (drule_all ru_drop_statics >>
     fs[EVERY_MEM] >> metis_tac[lookup_function_MEM,ru_drop_ret_opcode]) >>
  ru_drop_pre_return_tac >>
  qpat_assum `!ret' u. step_inst fuel C' i t = _ ==> _`
    (qspecl_then [`ret'`,`t_end`]
      (fn th => qpat_assum `step_inst fuel C' i t = IntRet ret' t_end`
        (strip_assume_tac o MATCH_MP th))) >>
  fs[adopt_return_fmp_def] >>
  `f'.cf_inst = f.cf_inst` by
    (qpat_assum `drop_saved_frames _ _ _ _ _ _ _`
      (mp_tac o SIMP_RULE (srw_ss()) [drop_saved_frames_def]) >>
     strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `?s1. bind_outputs f.cf_inst.inst_outputs ret.iret_values
          (merge_callee_state f.cf_state s) = SOME s1` by metis_tac[bind_outputs_def] >>
  `s1.vs_current_bb = f.cf_state.vs_current_bb` by
    (drule ld_bind_outputs_vars_only >>
     disch_then (mp_tac o AP_TERM ``(\u:venom_state. u.vs_current_bb)``) >>
     simp[merge_callee_state_def]) >>
  drule_all ru_drop_saved_active >> strip_tac >>
  drule_all ru_drop_return_align >> strip_tac >> gvs[] >>
  ru_drop_leave_frame_tac >>
  qexistsl_tac [`stk`,`f.cf_params`,`DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))`,
    `tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`,
    `f.cf_fn`,`next`,`s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx`] >>
  rpt conj_tac
  >- (irule frame_reachable_while_ret >> BETA_TAC >> simp[] >>
      qexistsl_tac [`G`,`PG`,`fn`,`fuel`,`ret`,`i`,`s`,`s`] >>
      simp[adopt_return_fmp_def])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (irule (CONJUNCT2 (CONJUNCT2 ru_drop_pair_stays)) >> metis_tac[])
  >- first_assum ACCEPT_TAC >>
  `f'.cf_inst.inst_outputs = f.cf_inst.inst_outputs` by metis_tac[] >>
  qpat_assum `f'.cf_inst.inst_outputs = _` (fn th => once_rewrite_tac[GSYM th]) >>
  irule frame_reachable_ret >> simp[] >>
  qexistsl_tac [`G'`,`PG'`,`fn'`,`fuel`,`ret'`,`i`,`t`,`t`] >>
  simp[adopt_return_fmp_def]
QED

Finalise ru_drop_call_return

Triviality ru_drop_copy_operand:
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [p; q; r] /\
  active_inst fn i s /\ opaque_use_ok fn' /\ active_inst fn' i t /\
  o2_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn i s /\
  occurrence_env_ok fl B owners H G /\ ld_env_agree sites fn' H tn s t /\
  s.vs_labels = t.vs_labels /\ (op = q \/ op = r) ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
     `ptr_use_o2_ok P (fn_pv P fn) i` by
       (qpat_assum `o2_ptr_ok P fn`
          (mp_tac o Q.SPEC `i` o cj 2 o PURE_REWRITE_RULE [o2_ptr_ok_def]) >> simp[]) >>
     pop_assum mp_tac >>
     simp[ptr_use_o2_ok_def,ptr_addr_only_def,is_pointer_preserving_op_def,
       mem_read_ops_def,mem_write_ops_def] >>
     qexists_tac `v` >> Cases_on `Var v = p` >> Cases_on `Var v = q` >>
     Cases_on `Var v = r` >> fs[] >> rw[]) >>
  `op_prov H op = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
     Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
  irule ld_env_operand_clean >>
  `MEM op i.inst_operands /\ (!v. ~retpc_use_ok i v)` by fs[retpc_use_ok_def] >>
  `op_taint tn op = {}` by
    (CCONTR_TAC >> qpat_assum `taint_ok fn tn i s`
      (mp_tac o Q.SPEC `op` o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  simp[] >> qexistsl_tac [`H`,`fn'`,`sites`,`tn`] >> simp[] >>
  metis_tac[ld_active_operand_ir_var,ld_active_operand_non_retpc]
QED

(* 10. The step of a copy that opens a window: pair arm to tail arm. *)
Theorem ru_drop_copy_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ in_revert_forward fn s /\ ~^source_after /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           ru_drop_inv vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Abort ab s', Abort ab' t') => ab' = ab /\ ab <> Revert_abort
    | (Error e, Error e') => T
    | _ => F
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
   frame_reachable F vs C' stk' PG' G' tn' fn' i t` by (fs[ru_drop_inv_def] >> metis_tac[]) >>
  `frame_reachable F vs Ck stk PG G tn fn i s /\ active_inst fn i s` by
    metis_tac[frame_reachable_while_unrestricted,o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ opaque_use_ok fn' /\ wf_function fn'` by
    (drule_all ru_drop_statics >> strip_tac >>
     fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM]) >>
  qpat_assum `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t`
    (strip_assume_tac o REWRITE_RULE [drop_pair_def,drop_boundary_def]) >>
  `target = fn'` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >> fs[drop_frame_def,drop_control_def] >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (qpat_assum `in_revert_forward fn s`
      (strip_assume_tac o PURE_REWRITE_RULE [in_revert_forward_def,revert_forward_at_def]) >>
     metis_tac[revert_forward_pair_def,optionTheory.SOME_11,DECIDE ``a <= a``]) >>
  rename1 `revert_forward_pair bb s.vs_inst_idx j` >>
  `i = EL s.vs_inst_idx bb.bb_instructions` by
    (mp_tac (Q.INST [`inst` |-> `i`] wf_active_lookup) >>
     simp[] >> strip_tac >> fs[get_instruction_def] >> metis_tac[optionTheory.SOME_11]) >>
  `i.inst_opcode = RETURNDATACOPY /\ ?p q r. i.inst_operands = [p;q;r]` by
    (qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
       (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()] >> metis_tac[]) >>
  `MEM i (fn_insts fn') /\ MEM bb fn.fn_blocks` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts,venomExecPropsTheory.lookup_block_MEM] >>
  `i.inst_outputs = []` by
    (`inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block,contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
     qpat_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  qabbrev_tac `keep = \x. MEM x (fn_insts fn')` >> qabbrev_tac `bt = bb with bb_instructions := FILTER keep bb.bb_instructions` >>
  `revert_forward_pair bt t.vs_inst_idx (LENGTH (FILTER keep (TAKE j bb.bb_instructions))) /\
   EL t.vs_inst_idx bt.bb_instructions = i` by
    (mp_tac (Q.INST [`b` |-> `s.vs_inst_idx`, `e` |-> `j`] ru_drop_window_filter) >>
     fs[Abbr `bt`,Abbr `keep`]) >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions /\ SUC s.vs_inst_idx <= j` by
    (qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
       (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()] >> decide_tac) >>
  `keep (EL (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (mp_tac (Q.INST [`b` |-> `s.vs_inst_idx`, `e` |-> `j`,
       `k` |-> `SUC s.vs_inst_idx`] ru_drop_window_no_alloca) >>
     `s.vs_inst_idx < SUC s.vs_inst_idx` by decide_tac >>
     simp[get_instruction_def,AllCaseEqs(),Abbr `keep`] >> strip_tac >>
     qpat_assum `unused_alloca_drop fn fn'`
       (strip_assume_tac o PURE_REWRITE_RULE [unused_alloca_drop_def]) >>
     simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
     qexists_tac `bb` >> simp[EL_MEM] >>
     CCONTR_TAC >> qpat_assum `!b i. MEM b fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`bb`,`EL (SUC s.vs_inst_idx) bb.bb_instructions`] mp_tac) >> fs[EL_MEM]) >>
  `SUC t.vs_inst_idx = LENGTH (FILTER keep (TAKE (SUC s.vs_inst_idx) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`s.vs_inst_idx`] filter_take_keep) >>
     qpat_assum `i = EL _ _` SUBST_ALL_TAC >> simp[Abbr `keep`]) >>
  `EL (SUC t.vs_inst_idx) bt.bb_instructions = EL (SUC s.vs_inst_idx) bb.bb_instructions` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`SUC s.vs_inst_idx`] filter_take_el) >>
     simp[Abbr `bt`,Abbr `keep`]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo Ck vs` (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
  `EVERY (o2_ptr_ok pmap) Ck.ctx_functions /\ o2_ptr_ok pmap fn` by fs[EVERY_MEM] >>
  `taint_ok fn tn i s` by
    (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[ptr_state_ok_def]) >>
  `FDOM G SUBSET fn_pv pmap fn` by
    (drule o2_frame_reachable_prov_support >> disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ s t`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
  `eval_operand q s = eval_operand q t /\ eval_operand r s = eval_operand r t` by metis_tac[ru_drop_copy_operand] >>
  `IS_SOME (eval_operand p s) <=> IS_SOME (eval_operand p t)` by
    (irule ld_env_operand_defined >>
     `!v. p = Var v ==> MEM v (fn_ir_vars fn')` by metis_tac[ld_active_operand_ir_var,MEM] >>
     metis_tac[]) >>
  qpat_assum `i.inst_opcode = RETURNDATACOPY` (fn th => PURE_REWRITE_TAC [MATCH_MP dse_returndatacopy_step th]) >>
  Cases_on `eval_operand p s` >> Cases_on `eval_operand p t` >>
  Cases_on `eval_operand q t` >> Cases_on `eval_operand r t` >>
  qpat_x_assum `IS_SOME _ <=> IS_SOME _` (strip_assume_tac o SIMP_RULE (srw_ss()) [optionTheory.IS_SOME_DEF]) >> simp[] >>
  rename1 `eval_operand p s = SOME x` >> rename1 `eval_operand p t = SOME y` >>
  rename1 `eval_operand q t = SOME off` >> rename1 `eval_operand r t = SOME len` >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `bytes = TAKE (w2n len) (DROP (w2n off) t.vs_returndata)` >>
  qabbrev_tac `s1 = write_memory_with_expansion (w2n x) bytes s` >>
  qabbrev_tac `t1 = write_memory_with_expansion (w2n y) bytes t` >>
  `LENGTH bytes = w2n len` by (simp[Abbr `bytes`,LENGTH_TAKE_EQ] >> decide_tac) >>
  `read_memory (w2n x) (w2n len) s1 = read_memory (w2n y) (w2n len) t1` by
    (qpat_x_assum `LENGTH bytes = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp[Abbr `s1`,Abbr `t1`,read_memory_def,TAKE_APPEND1,LENGTH_DROP,
          LENGTH_write_memory_with_expansion,arithmeticTheory.MAX_DEF,write_memory_with_expansion_read_self]) >>
  gen_tac >> disch_tac >>
  `active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `inst` |-> `next`,
       `s` |-> `t1 with vs_inst_idx := SUC t.vs_inst_idx`] wf_active_lookup) >>
     impl_tac >- (qpat_assum `SUC t.vs_inst_idx = _` (fn th => gvs[Abbr `t1`,GSYM th])) >> strip_tac >>
     fs[get_instruction_def,active_inst_def,Abbr `s1`,Abbr `t1`,AllCaseEqs(),
       write_memory_with_expansion_def,write_memory_def,expand_memory_def] >>
     qexists_tac `bb` >> fs[] >> metis_tac[venomExecPropsTheory.lookup_block_label,optionTheory.SOME_11]) >>
  `step_inst fuel Ck i s = OK s1 /\ step_inst fuel C' i t = OK t1` by
    (qpat_assum `i.inst_opcode = RETURNDATACOPY` (fn th => simp[MATCH_MP dse_returndatacopy_step th,Abbr `s1`,Abbr `t1`,Abbr `bytes`])) >>
  asm_rewrite_tac[ru_drop_inv_def] >> conj_tac
  >- (disj2_tac >> conj_tac >- metis_tac[drop_copy_tail] >>
      qexistsl_tac [`bb`,`s.vs_inst_idx`,`j`,`p`,`q`,`r`,`x`,`y`,`len`] >>
      qpat_assum `i = EL _ _` SUBST_ALL_TAC >>
      fs[Abbr `s1`,Abbr `t1`,eval_op_inst_idx,DECIDE ``n < SUC n``,read_memory_def,
         write_memory_with_expansion_def,write_memory_def,expand_memory_def] >>
      metis_tac[read_memory_def]) >>
  mp_tac (Q.SPECL [`F`,`vs`,`C'`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`i`,`next`,`t`,`t1`,`fuel`]
    (cj 2 frame_reachable_rules)) >>
  qpat_x_assum `SUC t.vs_inst_idx = _` kall_tac >> simp[is_terminator_def]
QED

(* 11a. An ASSIGN inside a window keeps the pair; ru_drop_core_step excludes
   windows.  Item 11 takes it at the target with the copied range put back
   and returns by drop_assign_frame; drop_copy_input_not_written gives the
   copy's operands the same values after it.  Models: ld_joint_assign_step,
   ld_joint_assign_next. *)
Theorem ru_drop_window_assign:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ ^source_after /\ i.inst_opcode = ASSIGN /\
    drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           drop_pair vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 11. The step of an ASSIGN inside a window: tail arm to tail arm. *)
Theorem ru_drop_assign_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ ^source_after /\ i.inst_opcode <> REVERT /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           ru_drop_inv vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 12. The final use at the window's REVERT, from the tail arm's equal
   bytes. *)
Theorem o2_drop_revert_forward_returndata:
  ^drop_input ==> ^drop_revert_clause
Proof
  cheat
QED

(* Held, admitted. *)
Theorem o2_drop_stop_transfer:
  ^drop_input ==> ^drop_stop_clause
Proof
  cheat
QED

(* 13. Pointer safety of the pair, and the driver's pointer run. *)
Theorem ru_drop_ptr_run:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  (pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==> ptr_run_ok F lo C' vs)
Proof
  cheat
QED

(* 14. The output's taint bound and memory rows. *)
Theorem ru_drop_taint_mem:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  taint_within F D C' vs /\ mem_inv raw_mem_ok C' vs /\
  mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs
Proof
  cheat
QED

val run_conclusion = ``
  ctx_sim_fuel I D Ck C' vs vs /\
  (!fuel u. run_context fuel Ck vs = Abort Revert_abort u ==>
     ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
          u'.vs_returndata = u.vs_returndata) /\
  (!name fn fn' lbl lbl' fuel.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl' ==>
     ?fuel' extra.
       gas_events_blocks fuel' C' fn'
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0 |>) =
       gas_events_blocks fuel Ck fn
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) ++
       extra)``;

(* 15a. The induction for the runner's gas events alone, at equal fuel: one
   block, then a run of blocks.  A normal exit hands back its last pair, so
   the caller continues by ru_drop_entry or ru_drop_call_return.  Halts and
   reverts are not in it: the simulation and the revert payload have no
   induction statement yet.  Models: ru_keep_sim_mutual, the LowerDload
   runner. *)
fun last_pair fuel source target = ``
  frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn i1 s1 /\
  ~decode_stop G1 tn1 fn s1 /\
  ru_drop_inv vs Ck C' lo D stk PG G1 tn1 fn i1 s1 stk' PG' G1' tn1' fn' i1 t1 /\
  step_inst ^fuel Ck i1 s1 = ^source /\ step_inst ^fuel C' i1 t1 = ^target``;

val aligned_start = ``
  active_inst fn i s /\ ~^source_after /\
  drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
  active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t``;

Theorem ru_drop_events_mutual:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  (!fuel stk PG G tn fn i s stk' PG' G' tn' fn' j t bb bb'.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
     (ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t \/
      ^aligned_start) /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' ==>
     isPREFIX (gas_events_block fuel Ck fn.fn_name bb s)
       (gas_events_block fuel C' fn'.fn_name bb' t) /\
     (!s'. exec_block fuel Ck bb s = OK s' ==>
        ?t' G1 tn1 i1 s1 G1' tn1' t1.
          exec_block fuel C' bb' t = OK t' /\
          gas_events_block fuel C' fn'.fn_name bb' t =
            gas_events_block fuel Ck fn.fn_name bb s /\
          is_terminator i1.inst_opcode /\
          ^(last_pair ``fuel:num`` ``OK s' : exec_result`` ``OK t' : exec_result``)) /\
     (!ret s_end. exec_block fuel Ck bb s = IntRet ret s_end ==>
        ?ret' t_end G1 tn1 i1 s1 G1' tn1' t1.
          exec_block fuel C' bb' t = IntRet ret' t_end /\
          gas_events_block fuel C' fn'.fn_name bb' t =
            gas_events_block fuel Ck fn.fn_name bb s /\
          ^(last_pair ``fuel:num`` ``IntRet ret s_end : exec_result``
              ``IntRet ret' t_end : exec_result``))) /\
  (!fuel stk PG G tn fn i s stk' PG' G' tn' fn' j t s0 t0.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
     ^aligned_start /\ enters_block fn s0 s /\ enters_block fn' t0 t ==>
     isPREFIX (gas_events_blocks fuel Ck fn s0) (gas_events_blocks fuel C' fn' t0) /\
     (!ret s_end. run_blocks fuel Ck fn s0 = IntRet ret s_end ==>
        ?ret' t_end fuel1 G1 tn1 i1 s1 G1' tn1' t1.
          run_blocks fuel C' fn' t0 = IntRet ret' t_end /\
          gas_events_blocks fuel C' fn' t0 = gas_events_blocks fuel Ck fn s0 /\
          ^(last_pair ``fuel1:num`` ``IntRet ret s_end : exec_result``
              ``IntRet ret' t_end : exec_result``)))
Proof
  cheat
QED

(* 15. The big-step run: simulation, revert payload and gas events. *)
Theorem ru_drop_runner:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\ ^drop_revert_clause ==>
  ^run_conclusion
Proof
  cheat
QED

(* The stage.  It cites the two admitted held statements,
   o2_drop_stop_transfer and o2_drop_revert_forward_returndata; both count
   among its admissions. *)
val source_next = SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next);
val target_next = SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_next);

val func_after = after_copy ``func:ir_function`` ``s:venom_state``;
val step_cases_tac =
  Cases_on `step_inst fuel Ck j s` >>
  qpat_assum `step_inst fuel C' j t = _` (fn th => simp_tac (srw_ss()) [th]);
val window_next_tac =
  step_cases_tac >>
  disch_then drule >> strip_tac >>
  rewrite_tac[pullback_at_def] >> goal_assum (first_assum o mp_then Any mp_tac) >>
  irule source_next >> BETA_TAC >> metis_tac[];

Theorem ru_drop_next[local]:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==> ^next_case
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `step_inst fuel C' j t = OK t'` >>
  rename1 `active_inst target next (t' with vs_inst_idx := _)` >>
  rewrite_tac[mode_step_taint_false] >>
  qpat_x_assum `pullback_at _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[Once pullback_at_def] >>
  disch_then (qx_choosel_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`i`,`s`] strip_assume_tac) >>
  imp_res_tac ru_drop_inv_drop_rel >>
  `~decode_stop G0 tn0 func s` by metis_tac[] >>
  `i = j` by fs[drop_rel_def, drop_pair_def, drop_revert_tail_def] >>
  pop_assum SUBST_ALL_TAC >>
  `active_inst func j s` by
    metis_tac[frame_reachable_while_unrestricted,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  Cases_on `^func_after`
  >- (
    mp_tac ru_drop_assign_step >> impl_tac >- asm_rewrite_tac[] >>
    disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,
      `stk`,`PG`,`G`,`tn`,`target`,`t`,`fuel`] mp_tac) >>
    impl_tac >- (asm_rewrite_tac[] >> strip_tac >> fs[is_terminator_def]) >>
    window_next_tac) >>
  Cases_on `in_revert_forward func s`
  >- (
    mp_tac ru_drop_copy_step >> impl_tac >- asm_rewrite_tac[] >>
    disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,
      `stk`,`PG`,`G`,`tn`,`target`,`t`,`fuel`] mp_tac) >>
    impl_tac >- asm_rewrite_tac[] >>
    window_next_tac) >>
  `drop_pair vs Ck C' lo D stk0 PG0 G0 tn0 func j s stk PG G tn target j t /\
   frame_reachable F vs C' stk PG G tn target j t` by
    (qpat_x_assum `ru_drop_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[ru_drop_inv_def] >> metis_tac[]) >>
  qpat_x_assum `drop_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[drop_pair_def] >> strip_tac >>
  mp_tac ru_drop_core_step >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,`target`,`t`,
    `n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk`,`fuel`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  step_cases_tac >>
  rename1 `step_inst fuel Ck j s = OK s'` >>
  disch_then (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  rename1 `active_inst func after (s' with vs_inst_idx := _)` >>
  mp_tac ru_drop_ghost_step >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,`stk`,`PG`,`G`,`tn`,
    `target`,`t`,`n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`fuel`,`s'`,`t'`,`after`,`sites'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_entry >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (match_mp_tac o last o CONJUNCTS) >>
  qexistsl_tac [`stk0`,`PG0`,`step_prov PG0 G0 j s'`,`step_taint j s s' tn0`,`func`,
    `after`,`s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (irule source_next >> BETA_TAC >> metis_tac[])
  >- (rewrite_tac[drop_aligned_def] >> asm_rewrite_tac[] >> metis_tac[])
  >- (irule (cj 1 ru_drop_pair_stays) >> metis_tac[]) >>
  irule target_next >> metis_tac[]
QED

Theorem ru_drop_stage:
  ^drop_input ==>
  src_inv_of F o2_ptr_ok D C' vs /\ ^run_conclusion
Proof
  strip_tac >>
  mp_tac o2_drop_stop_transfer >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `?lo. ^lo_facts` by
    (qpat_assum `src_inv_of _ _ _ _ _` mp_tac >> rewrite_tac[src_inv_of_def] >> metis_tac[]) >>
  mp_tac ru_drop_statics >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_ptr_run >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D)` by (
    rewrite_tac[pulls_back_plain_def] >>
    match_mp_tac frame_pullback_from_cases >>
    rewrite_tac[pullback_cases_def] >> BETA_TAC >>
    mp_tac ru_drop_entry >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    mp_tac ru_drop_next >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    mp_tac ru_drop_call_return >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac ru_drop_taint_mem >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac o2_drop_revert_forward_returndata >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_runner >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rewrite_tac[src_inv_of_def, ptr_discipline_of_run_ok] >>
  metis_tac[]
QED
