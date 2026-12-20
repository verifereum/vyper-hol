(*
 * Codegen End-to-End Correctness — Theorem Statements
 *
 * Composes venomToAsm and asmToBytecode to state: if Venom IR
 * execution halts/reverts, then EVM execution of the codegen output
 * (byte list) produces a corresponding result.
 *
 * TOP-LEVEL:
 *   codegen_correct    — planned S7 (run_context vs run_call/frame outcome)
 *   codegen_gas_sufficient — S7g: a resource-bounded Venom run needs bounded gas
 *   initial_ctx_rel, venom_frame_rel — exact initial/terminal frame interfaces
 *   TASK056: obsolete positioned codegen admission retired (inactive archive).
 *
 * codegen_correct composes codegenEntrySim$codegen_entry_asm_sim
 * (Venom to assembly) with codegenAsmRunCall$codegen_asm_run_call
 * (assembly to the EVM frame).  The entry relations are defined in
 * codegenEntryRel and re-exported here under their own names.
 *
 * MEMTOP Exclusion
 * ===============
 * MEMTOP correspondence is excluded: asm/EVM memory may be longer
 * than Venom memory due to spill slot expansion. Vyper never exposes
 * MEMTOP to user code (used internally for free memory pointer).
 * See memory_rel in codegenRelScript.sml.
 *
 * EVM Exception Classification
 * ============================
 * How each EVM exception is handled in the correctness argument:
 *
 * OutOfGas and StackOverflow — resource-starvation disjuncts of S7.
 *   S7 claims no sufficient-gas bound; S7g (codegen_gas_sufficient) does.
 *
 * StackUnderflow — discharged by construction (codegen stack model
 *   tracks height; well-formed plans never underflow).
 *
 * InvalidJumpDest — discharged by construction (label_offset_consistent,
 *   assemble_parse_correct ensure all jump targets are valid JUMPDESTs).
 *
 * Reverted — handled explicitly (separate case in theorem conclusion).
 *
 * WriteInStaticContext — a state write in a static frame faults on both
 *   sides: Venom aborts, the assembly faults, the EVM frame fails.
 *
 * OutOfBoundsRead — RETURNDATACOPY past returndata length. Should be
 *   discharged by construction: Venom ExHalt maps to this. The proof
 *   that Vyper lowering never generates OOB reads is a separate
 *   lowering correctness obligation. NOTE: if future Vyper versions
 *   expose raw returndata access to users, this may require a runtime
 *   bounds check instead.
 *
 * AddressCollision — CREATE-specific. Handled by a separate entry
 *   point (create_vyper_contract) that includes the collision check.
 *   TODO: define create_vyper_contract alongside call_vyper_contract.
 *
 * InvalidContractPrefix — CREATE code starts with 0xEF. Similar to
 *   AddressCollision: handled via create_vyper_contract.
 *
 * InvalidParameter, KZGProofError — precompile-internal failures.
 *   Contained within the CALL frame (returns 0 on stack). Never
 *   propagates to the calling contract's execution.
 *)

Theory codegenCorrectness
Ancestors
  fnFrameSymbolicPrefix
  fnFramePrefixDriver
  codegenEntryRel codegenEntrySim codegenAsmRunCall
  asmToBytecodeProps venomToAsmProps codegen vfmExecution
  codegenRel asmSem asmWf stackPlanGen stackPlanTypes planExec
  symbolResolve venomExecSemantics venomState venomInst contextCodegenRel
  stackOpSim list rich_list finite_map arithmetic
  frameOutcome callTrace unitShapeDefs o2UnitShapeDefs vfmExecutionProp unitMemInv
  frameGas venomRunBounded frameStep codegenEntryBounded
  codegenAsmProgOk asmFrameRel venomRetProps
  asmFrameGas asmFrameSurplus gasCount
Libs
  BasicProvers

(* ===== Context Correspondence Helpers ===== *)

Theorem msg_ctx_rel_def = codegenEntryRelTheory.msg_ctx_rel_def

Theorem tx_ctx_rel_def = codegenEntryRelTheory.tx_ctx_rel_def

Theorem block_ctx_rel_def = codegenEntryRelTheory.block_ctx_rel_def

Theorem blockhash_rel_def = codegenEntryRelTheory.blockhash_rel_def

Theorem stack_params_rel_def = codegenEntryRelTheory.stack_params_rel_def

(* ===== Initial State Correspondence ===== *)

Theorem initial_state_rel_def = codegenEntryRelTheory.initial_state_rel_def


(* ===== Return Value Correspondence ===== *)

(* After execution: return data and side effects match. *)
Definition final_state_rel_def:
  final_state_rel vs es ⇔
    (case es.contexts of
       (ctxt, rb) :: _ =>
         ctxt.returnData = vs.vs_returndata ∧
         ctxt.logs = vs.vs_logs ∧
         es.rollback.accounts = vs.vs_accounts ∧
         es.rollback.tStorage = vs.vs_transient ∧
         es.rollback.toDelete = vs.vs_pending_deletions
     | [] => F)
End

(* entry_fn_no_ret is defined in contextCodegenRel so context-wide
   obligations and this correctness interface share one constant. *)

(* ===== Composition Helpers ===== *)

(* Terminal state composition: venom_asm_terminal_rel + asm_evm_rel → final_state_rel.
   After asm execution ends at a terminal, the asm state relates to both Venom (terminal_rel)
   and EVM (evm_rel). Composing these gives the end-to-end final_state_rel. *)
Theorem terminal_asm_evm_final:
  !prog vs' as' es'.
    venom_asm_terminal_rel vs' as' /\
    asm_evm_rel prog as' es' ==>
    final_state_rel vs' es'
Proof
  rpt gen_tac >> strip_tac >>
  fs[venom_asm_terminal_rel_def, asm_evm_rel_def, final_state_rel_def] >>
  every_case_tac >> gvs[]
QED

(* The obsolete single-function codegen unfolding is intentionally absent:
   context codegen is exposed through [codegen_assembly] and the selected
   region is located by [ops_contain_at]. *)



(* ===== Whole-Context Frame Interface ===== *)

Theorem initial_codegen_state_rel_def = codegenEntryRelTheory.initial_codegen_state_rel_def

Theorem initial_ctx_rel_def = codegenEntryRelTheory.initial_ctx_rel_def

(* Terminal oracle leftovers are not observable. Only success compares the
   executed requests/effects/logs; each abort has its precise frame clause. *)
Definition venom_frame_rel_def:
  venom_frame_rel es r es' res <=>
    case res of
      Halt vs' =>
        frame_outcome es r es' NONE vs'.vs_returndata vs'.vs_logs /\
        es'.rollback.accounts = vs'.vs_accounts /\
        es'.rollback.toDelete = vs'.vs_pending_deletions /\
        es'.rollback.tStorage = vs'.vs_transient /\
        vs'.vs_requests = call_requests es
    | Abort Revert_abort vs' =>
        (?lgs. frame_outcome es r es' (SOME Reverted) vs'.vs_returndata lgs) /\
        frame_inst_raises es Reverted Revert
    | Abort ExHalt_abort vs' =>
        ?exc lgs. exc <> Reverted /\ frame_outcome es r es' (SOME exc) [] lgs
    | Error _ => T
    | OK _ => F
    | IntRet _ _ => F
End

(* S7, proved from its two halves: the Venom-to-assembly simulation
   (codegenEntrySim) and the assembly-to-EVM frame run (codegenAsmRunCall).
   Compose frame-aware Venom/assembly simulation with the observed EVM run.
   Venom starts with the frame's GAS readings (gas_readings es); generated
   assembly pops the same list in the same order.
   Actual reachability supplies memory obligations and shape excludes opaque
   GAS misuse/forbidden opcodes/label collisions. Resource starvation is an
   explicit disjunct; a starved computed precompile is an oracle outcome. No sufficient-gas existential,
   arbitrary label maps, or positional entry parameter is in this API. *)
Theorem codegen_correct_at:
  !sh fuel rpolicy unit cp prog Inv vs es.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    initial_ctx_rel cp prog unit.cu_context vs es
    ==>
    ?r es'. run_call es = SOME (r, es') /\
            (frame_resource_starved es r es' \/
             venom_frame_rel es r es' (run_context fuel unit.cu_context vs))
Proof
  rpt strip_tac >>
  drule_all codegen_asm_run_call_at >> strip_tac >>
  qexistsl_tac [`r`, `es'`] >> simp[] >>
  Cases_on `frame_resource_starved es r es'` >> gvs[] >>
  drule_all codegen_entry_asm_sim_at >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  simp[venom_frame_rel_def] >>
  Cases_on `run_context fuel unit.cu_context vs` >>
  gvs[run_context_not_ok]
  >- (res_tac >> gvs[venom_asm_terminal_rel_def]) >>
  rename1 `Abort a _` >> Cases_on `a` >>
  res_tac >> gvs[venom_asm_terminal_rel_def] >> metis_tac[]
QED

Theorem codegen_correct:
  !fuel rpolicy unit cp prog Inv vs es.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    initial_ctx_rel cp prog unit.cu_context vs es
    ==>
    ?r es'. run_call es = SOME (r, es') /\
            (frame_resource_starved es r es' \/
             venom_frame_rel es r es' (run_context fuel unit.cu_context vs))
Proof
  ACCEPT_TAC (REWRITE_RULE [unit_shape_ok_at_o1] (Q.SPEC `ShapeO1` codegen_correct_at))
QED

(* S7g's surplus form, for the stages that need gas left over after our
   frame's steps (D).  Given the Venom run's resource bound (fuel and memory,
   venom_run_bounded), some gas g, independent of the EVM state, is
   enough: with g' >= g more gas, each step at our depth avoids OutOfGas
   and leaves at least D. This includes
   forwarding a failed callee's revert data. The proof instantiates
   the program-generic asm_frame_gas_surplus (asmFrameSurplus) at the N
   and H of codegen_entry_asm_bounded (whose memory premise comes from
   venom_run_bounded's mem_inv, conjoined with Inv), from the entry
   relation asm_frame_rel_entry as codegen_asm_run_call sets it up. *)
Theorem codegen_gas_surplus_at:
  !sh rpolicy unit cp prog fuel M D.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit
    ==>
    ?g. !g' Inv vs es s op r s'.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      initial_ctx_rel cp prog unit.cu_context vs (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
      frame_inst_at (add_frame_gas g' es) s op /\
      step_inst op s = (r, s') /\ LENGTH s'.contexts = LENGTH s.contexts
      ==>
      r <> INR (SOME OutOfGas) /\ D <= frame_gas_left s'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_asm_bounded_run_at >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  qspecl_then [`H`, `N`, `D`] strip_assume_tac asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `e = add_frame_gas g' es` >>
  drule initial_ctx_codegen_asm_entry_rel >> strip_tac >>
  `asm_run_bounded (SND (compute_label_offsets prog))
     (build_offset_to_pc prog) prog H N (entry_asm_state vs e)` by
    metis_tac[] >>
  drule_all codegen_assembly_frame_prog_ok_at >> strip_tac >>
  `assemble prog <> []` by metis_tac[codegen_assembly_nonempty] >>
  `vs.vs_call_ctx.cc_created_in_tx \/ account_already_created
     (lookup_account (FST (HD e.contexts)).msgParams.callee
       e.rollback.accounts)` by
    (gvs[initial_ctx_rel_def] >> metis_tac[]) >>
  `asm_frame_rel prog vs.vs_data_section e (entry_asm_state vs e) e` by
    (irule asm_frame_rel_entry >> simp[] >> metis_tac[]) >>
  `g <= frame_gas_left e` by decide_tac >>
  metis_tac[]
QED

Theorem codegen_gas_surplus:
  !rpolicy unit cp prog fuel M D.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?g. !g' Inv vs es s op r s'.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      initial_ctx_rel cp prog unit.cu_context vs (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
      frame_inst_at (add_frame_gas g' es) s op /\
      step_inst op s = (r, s') /\ LENGTH s'.contexts = LENGTH s.contexts
      ==>
      r <> INR (SOME OutOfGas) /\ D <= frame_gas_left s'
Proof
  ACCEPT_TAC (REWRITE_RULE [unit_shape_ok_at_o1] (Q.SPEC `ShapeO1` codegen_gas_surplus_at))
QED

(* Lockstep corollary: our frame runs only instructions of prog (or STOP
   past the code's end), so code without an assembly RETURNDATACOPY has no
   frame state that runs one. *)
Theorem codegen_no_returndatacopy_at:
  !sh rpolicy unit cp prog fuel M Inv vs es t.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit /\ wf_state es /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    initial_ctx_rel cp prog unit.cu_context vs es /\
    venom_run_bounded fuel M unit.cu_context vs /\
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
    ~MEM (AsmOp "RETURNDATACOPY") prog
    ==>
    ~frame_inst_at es t ReturnDataCopy
Proof
  rpt strip_tac >>
  drule_all codegen_entry_asm_bounded_run_at >>
  disch_then (qspecl_then [`fuel`, `M`] strip_assume_tac) >>
  drule initial_ctx_codegen_asm_entry_rel >> strip_tac >>
  `asm_run_bounded (SND (compute_label_offsets prog))
     (build_offset_to_pc prog) prog H N (entry_asm_state vs es)` by
    metis_tac[] >>
  drule_all codegen_assembly_frame_prog_ok_at >> strip_tac >>
  `assemble prog <> []` by metis_tac[codegen_assembly_nonempty] >>
  `vs.vs_call_ctx.cc_created_in_tx \/ account_already_created
     (lookup_account (FST (HD es.contexts)).msgParams.callee
       es.rollback.accounts)` by
    (gvs[initial_ctx_rel_def] >> metis_tac[]) >>
  `asm_frame_rel prog vs.vs_data_section es (entry_asm_state vs es) es` by
    (irule asm_frame_rel_entry >> simp[] >> metis_tac[]) >>
  drule_all asm_frame_no_returndatacopy >> metis_tac[]
QED

Theorem codegen_no_returndatacopy:
  !rpolicy unit cp prog fuel M Inv vs es t.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit /\ wf_state es /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    initial_ctx_rel cp prog unit.cu_context vs es /\
    venom_run_bounded fuel M unit.cu_context vs /\
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs /\
    ~MEM (AsmOp "RETURNDATACOPY") prog
    ==>
    ~frame_inst_at es t ReturnDataCopy
Proof
  ACCEPT_TAC (REWRITE_RULE [unit_shape_ok_at_o1] (Q.SPEC `ShapeO1` codegen_no_returndatacopy_at))
QED

(* S7g (sufficient gas): codegen_gas_surplus with D = 0. *)
Theorem codegen_gas_sufficient_at:
  !sh rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit
    ==>
    ?g. !g' Inv vs es.
      g <= g' /\ wf_state es /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      initial_ctx_rel cp prog unit.cu_context vs (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)
Proof
  rpt strip_tac >>
  drule_all codegen_gas_surplus_at >>
  disch_then (qspecl_then [`fuel`, `M`, `0`] strip_assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  drule_all codegen_asm_run_call_at >> strip_tac >>
  qexistsl_tac [`r`, `es'`] >> simp[] >>
  rpt strip_tac >> gvs[frame_inst_raises_def] >>
  `wf_state (add_frame_gas g' es) /\
   g' <= frame_gas_left (add_frame_gas g' es)` by
    metis_tac[add_frame_gas_wf_state, wf_state_frame_gas_left] >>
  `LENGTH s.contexts = LENGTH (add_frame_gas g' es).contexts` by
    fs[frame_inst_at_step] >>
  first_x_assum (qspecl_then [`g'`, `Inv`, `vs`, `es`, `s`, `op`, `s'`]
                   mp_tac) >>
  metis_tac[]
QED

Theorem codegen_gas_sufficient:
  !rpolicy unit cp prog fuel M.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit
    ==>
    ?g. !g' Inv vs es.
      g <= g' /\ wf_state es /\
      codegen_context_obligations Inv unit.cu_context cp /\
      codegen_reachability_package Inv unit.cu_context vs /\
      initial_ctx_rel cp prog unit.cu_context vs (add_frame_gas g' es) /\
      venom_run_bounded fuel M unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) unit.cu_context vs
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)
Proof
  ACCEPT_TAC (REWRITE_RULE [unit_shape_ok_at_o1] (Q.SPEC `ShapeO1` codegen_gas_sufficient_at))
QED

Theorem initial_ctx_rel_gas_tail[local]:
  !cp prog ctx vs es tail. initial_ctx_rel cp prog ctx vs es ==>
  initial_ctx_rel_tail tail cp prog ctx
    (vs with vs_gas_readings := gas_readings es ++ tail) es
Proof
  simp[initial_ctx_rel_tail_def] >> rpt strip_tac >>
  `vs with vs_gas_readings := gas_readings es = vs` by
    gvs[initial_ctx_rel_def, venom_state_component_equality] >>
  gvs[]
QED

Theorem codegen_terminal_gas_tail_at[local]:
  !sh fuel rpolicy unit cp prog Inv vs es tail r es' vf.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    initial_ctx_rel_tail tail cp prog unit.cu_context vs es /\
    run_call es = SOME (r, es') /\ ~frame_resource_starved es r es' /\
    (run_context fuel unit.cu_context vs = Halt vf \/
     ?a. run_context fuel unit.cu_context vs = Abort a vf) ==>
    vf.vs_gas_readings = tail
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_asm_run_call_tail_at >> strip_tac >> gvs[] >>
  drule_all codegen_entry_asm_sim_tail_at >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  res_tac >> gvs[venom_asm_terminal_rel_def] >> metis_tac[]
QED

Theorem gas_prefix_padding[local]:
  !gs n. LENGTH gs <= n ==>
    gas_prefix n gs = gs ++ REPLICATE (n - LENGTH gs) 0w
Proof
  rpt strip_tac >>
  simp[gasOracleReplayTheory.gas_prefix_def, TAKE_APPEND,
       TAKE_LENGTH_TOO_LONG, evmStepSimTheory.take_replicate_le]
QED

(* The replay count cannot consume padding beyond the actual EVM readings. *)
Theorem codegen_gas_replay_count_bound_at:
  !sh fuel rpolicy unit cplan prog vs es r es' n vf.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit /\
    initial_ctx_rel cplan prog unit.cu_context vs es /\
    (!k. ?Inv.
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context
        (vs with vs_gas_readings := gas_readings es ++ REPLICATE k 0w)) /\
    run_call es = SOME (r, es') /\ ~frame_resource_starved es r es' /\
    gas_replay_at n (run_context fuel unit.cu_context) vs /\
    (run_context fuel unit.cu_context vs = Halt vf \/
     ?a. run_context fuel unit.cu_context vs = Abort a vf)
    ==> n <= LENGTH (gas_readings es)
Proof
  rpt gen_tac >> strip_tac >>
  spose_not_then assume_tac >>
  `vs.vs_gas_readings = gas_readings es` by gvs[initial_ctx_rel_def] >>
  `gas_prefix n vs.vs_gas_readings =
   gas_readings es ++ REPLICATE (n - LENGTH (gas_readings es)) 0w` by
    (gvs[] >> irule gas_prefix_padding >> simp[]) >>
  qpat_x_assum `gas_replay_at _ _ _` mp_tac >>
  pure_rewrite_tac[gasOracleReplayTheory.gas_replay_at_def] >>
  disch_then (qspec_then `[]` mp_tac) >>
  simp[stateEquivTheory.lift_result_def] >> strip_tac >>
  qpat_x_assum `!k. ?Inv. _`
    (qspec_then `n - LENGTH (gas_readings es)` strip_assume_tac) >>
  drule initial_ctx_rel_gas_tail >>
  disch_then (qspec_then `REPLICATE (n - LENGTH (gas_readings es)) 0w`
    assume_tac) >>
  Cases_on `run_context fuel unit.cu_context
    (vs with vs_gas_readings := gas_readings es ++
      REPLICATE (n - LENGTH (gas_readings es)) 0w)` >>
  gvs[stateEquivTheory.lift_result_def] >>
  `(vf with vs_gas_readings := []).vs_gas_readings =
    REPLICATE (n - LENGTH (gas_readings es)) (0w:256 word)` by
    (irule codegen_terminal_gas_tail_at >> metis_tac[]) >>
  pop_assum (mp_tac o AP_TERM ``LENGTH : (256 word) list -> num``) >> simp[]
QED

Theorem codegen_gas_replay_count_bound:
  !fuel rpolicy unit cplan prog vs es r es' n vf.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    initial_ctx_rel cplan prog unit.cu_context vs es /\
    (!k. ?Inv.
      codegen_context_obligations Inv unit.cu_context cplan /\
      codegen_reachability_package Inv unit.cu_context
        (vs with vs_gas_readings := gas_readings es ++ REPLICATE k 0w)) /\
    run_call es = SOME (r, es') /\ ~frame_resource_starved es r es' /\
    gas_replay_at n (run_context fuel unit.cu_context) vs /\
    (run_context fuel unit.cu_context vs = Halt vf \/
     ?a. run_context fuel unit.cu_context vs = Abort a vf)
    ==> n <= LENGTH (gas_readings es)
Proof
  ACCEPT_TAC (REWRITE_RULE [unit_shape_ok_at_o1] (Q.SPEC `ShapeO1` codegen_gas_replay_count_bound_at))
QED

(* TASK056 RETIRED SOURCE ARCHIVE. Replaced by initial_ctx_rel and S7 above;
   no equivalence bridge. Original legacy admission/proof preserved verbatim.
(* ===== Preserved Legacy Contract (removal owner TASK056) ===== *)

(* Initial correspondence at the selected context-entry region.  [off] is
   an assembly-instruction index and the EVM PC is its byte offset. *)
(* TEMPORARY COMPATIBILITY: exact old boundary, removal owner TASK056.
   This saved-snapshot/positioned relation is NOT the new live-frame API. *)
Definition initial_ctx_rel_legacy_def:
  initial_ctx_rel_legacy cp prog off ctx vs es ⇔
    (case es.contexts of
       (ctxt, rb) :: _ =>
         rb.accounts = vs.vs_accounts ∧
         rb.tStorage = vs.vs_transient ∧
         ctxt.returnData = vs.vs_returndata ∧
         ctxt.logs = vs.vs_logs ∧
         ctxt.stack = [] ∧
         context_memory_rel cp vs.vs_memory (buffer_to_list ctxt.memory) ∧
         ctxt.pc = asm_pc_to_offset prog off
     | [] => F)
End

(* Conditional whole-context correctness for an explicitly positioned named
   entry function in a complete compilation unit. *)
(* EXISTING LEGACY ADMISSION: statement and proof retained exactly modulo
   the boundary rename. Old e2e proof consumers require it until TASK056;
   it is not a producer/alias of S7 and is NOT certified. *)
Theorem codegen_correct_legacy:
  ∀fuel rpolicy unit cp prog name i r fn off Inv vs.
    generate_context_plan unit.cu_context = SOME cp ∧
    codegen_assembly rpolicy unit = SOME prog ∧
    unit.cu_context.ctx_entry = SOME name ∧
    lookup_function name unit.cu_context.ctx_functions = SOME fn ∧
    i < LENGTH unit.cu_context.ctx_functions ∧
    EL i unit.cu_context.ctx_functions = fn ∧
    EL i cp.cp_regions = r ∧
    ops_contain_at off
      (execute_plan cp.cp_initial_fmp (context_plan_ops cp))
      (execute_plan cp.cp_initial_fmp r.sr_plan) ∧
    codegen_context_obligations Inv unit.cu_context cp ∧
    codegen_reachability_package Inv unit.cu_context vs ⇒
    ∃gas_needed.
      ∀es. initial_ctx_rel_legacy cp prog off unit.cu_context vs es ∧
           (case es.contexts of
              (ctxt, rb) :: _ =>
                ctxt.msgParams.gasLimit ≥ gas_needed ∧
                ctxt.msgParams.code = assemble prog ∧
                ctxt.msgParams.parsed = parse_code 0 FEMPTY (assemble prog)
            | [] => F) ⇒
        (case run_context fuel unit.cu_context vs of
           Halt vs' =>
             ∃es'. run es = SOME (INR NONE, es') ∧
                   final_state_rel vs' es'
         | Abort Revert_abort vs' =>
             ∃es'. run es = SOME (INR (SOME Reverted), es') ∧
                   final_state_rel vs' es'
         | Abort ExHalt_abort vs' =>
             ∃es' exc. run es = SOME (INR (SOME exc), es') ∧
                       exc ≠ Reverted ∧
                       final_state_rel vs' es'
         | OK _ => F
         | IntRet _ _ => F
         | Error _ => T)
Proof
  cheat
QED
*)
