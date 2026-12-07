(*
 * Venom unit-transform boundary (PLAN §5.8, D17-D20).
 * TOP-LEVEL: unit_result_rel, ctx_transform_correct,
 *   checked_unit_transform_correct, o1_initial_state_ok,
 *   inst_mem_below_frontier, inst_mem_ok_in_fn, dalloca_no_wrap,
 *   raw_unit_memory_ok.
 * Forward simulation only, from ONE initial state; no GAS-reading list.
 * Successful runs compare observable_equiv, including executed requests.
 * Aborts compare neither states nor requests: REVERT alone must stay REVERT.
 * Raw memory uses the corrected post-PHI/incremented-index/callee-entry
 * reachability package, not an invariant on unincremented step results.
 *)
Theory unitTransformDefs
Ancestors
  venomCompilerTypes passSimulationDefs stateEquiv contextCodegenRel
  venomExecSemantics venomState finite_map words list

(* ===== Forward terminating-run contract ===== *)

Definition unit_result_rel_def:
  unit_result_rel res res' <=>
    case (res, res') of
      (Halt s, Halt s') => observable_equiv s s'
    | (Abort a s, Abort a' s') => (a = Revert_abort ==> a' = Revert_abort)
    | _ => F
End

Definition ctx_transform_correct_def:
  ctx_transform_correct ctx ctx' s <=>
    !fuel. terminates (run_context fuel ctx s) ==>
      ?fuel'. unit_result_rel (run_context fuel ctx s)
                             (run_context fuel' ctx' s)
End

Definition checked_unit_transform_correct_def:
  checked_unit_transform_correct
    (pipeline : resolved_compiler_policy -> compilation_unit ->
                pipeline_output option)
    rpolicy (unit : compilation_unit) s <=>
    ?out. pipeline rpolicy unit = SOME out /\
      ctx_transform_correct unit.cu_context out.po_unit.cu_context s
End

Theorem unit_result_rel_Halt:
  unit_result_rel (Halt s) res <=>
    ?s'. res = Halt s' /\ observable_equiv s s'
Proof
  Cases_on `res` >> simp[unit_result_rel_def]
QED

Theorem unit_result_rel_Abort:
  unit_result_rel (Abort a s) res <=>
    ?a' s'. res = Abort a' s' /\ (a = Revert_abort ==> a' = Revert_abort)
Proof
  Cases_on `res` >> simp[unit_result_rel_def]
QED

Theorem unit_result_rel_nonterminal:
  ~unit_result_rel (OK s) res /\
  ~unit_result_rel (IntRet vals s) res /\
  ~unit_result_rel (Error err) res /\
  ~unit_result_rel res (OK s) /\
  ~unit_result_rel res (IntRet vals s) /\
  ~unit_result_rel res (Error err)
Proof
  Cases_on `res` >> simp[unit_result_rel_def]
QED

Theorem unit_result_rel_terminates:
  unit_result_rel res res' ==> terminates res /\ terminates res'
Proof
  Cases_on `res` >> Cases_on `res'` >>
  simp[unit_result_rel_def, terminates_def]
QED

(* The forward boundary supplies a terminating output at possibly different
 * fuel; it says nothing about a nonterminating raw run. *)
Theorem ctx_transform_correct_forward:
  ctx_transform_correct ctx ctx' s /\ terminates (run_context fuel ctx s) ==>
  ?fuel'. unit_result_rel (run_context fuel ctx s)
                         (run_context fuel' ctx' s) /\
          terminates (run_context fuel' ctx' s)
Proof
  metis_tac[ctx_transform_correct_def, unit_result_rel_terminates]
QED

Theorem checked_unit_transform_correct_success:
  pipeline rpolicy unit = SOME out ==>
  (checked_unit_transform_correct pipeline rpolicy unit s <=>
   ctx_transform_correct unit.cu_context out.po_unit.cu_context s)
Proof
  simp[checked_unit_transform_correct_def]
QED

(* ===== Initial allocation frontier and raw-run memory ===== *)

(* The allocation frontier is free: a deploy unit's raw run starts it at
 * the end of its reserved immutables region, a runtime unit's at 0. *)
Definition o1_initial_state_ok_def:
  o1_initial_state_ok vs <=>
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ vs.vs_memory = [] /\
    vs.vs_allocas = FEMPTY
End

Definition inst_mem_below_frontier_def:
  inst_mem_below_frontier inst s <=>
    EVERY (\(off,len). len = 0 \/ off + len <= s.vs_alloca_next)
      (source_memory_read_ranges inst s ++ source_memory_write_ranges inst s)
End

(* Each range is empty, below the alloca frontier, or inside the dynamic
   region [vs_initial_fmp, vs_fmp) that DALLOCA allocates from. *)
Definition inst_mem_below_frontiers_def:
  inst_mem_below_frontiers inst s <=>
    EVERY (\(off,len). len = 0 \/ off + len <= s.vs_alloca_next \/
                       w2n s.vs_initial_fmp <= off /\
                       off + len <= w2n s.vs_fmp)
      (source_memory_read_ranges inst s ++ source_memory_write_ranges inst s)
End

Theorem inst_mem_below_frontier_frontiers:
  !inst s. inst_mem_below_frontier inst s ==> inst_mem_below_frontiers inst s
Proof
  simp[inst_mem_below_frontier_def, inst_mem_below_frontiers_def,
       EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]
QED

(* Raw memory may lie below the alloca frontier, in the dynamic region,
   or in a revert forwarding pair; a load may read anywhere when the rest
   of its block fails for every word it reads. *)
Definition inst_mem_ok_in_fn_def:
  inst_mem_ok_in_fn fn inst s <=>
    inst_mem_below_frontiers inst s \/
    (?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          revert_forward_at bb s.vs_inst_idx) \/
    (inst.inst_opcode = MLOAD \/ inst.inst_opcode = ILOAD \/
     inst.inst_opcode = SHA3) /\ decode_abort_off (\i. s.vs_alloca_next <= i) fn s
End

(* A DALLOCA's new free-memory pointer fits a word. *)
Definition dalloca_no_wrap_def:
  dalloca_no_wrap inst s <=>
    inst.inst_opcode = DALLOCA ==>
    !sz_op sz.
      inst.inst_operands = [sz_op] /\ eval_operand sz_op s = SOME sz ==>
      w2n s.vs_fmp + ceil32 (w2n sz) < dimword (:256)
End

Definition dalloca_fmp_headroom_def:
  dalloca_fmp_headroom inst s <=>
    inst.inst_opcode = DALLOCA ==>
    w2n s.vs_fmp +
      MAX (venomLayout$ceil32 (LENGTH s.vs_call_ctx.cc_calldata))
          (2 ** 255 + 2 ** 64) < dimword (:256)
End

(* S3's raw memory fact: the frontier fits a word and every access is below
   it or part of a revert forwarding; DALLOCA does not wrap and the
   free-memory pointer stays at or above its initial value. *)
Definition raw_unit_memory_ok_def:
  raw_unit_memory_ok ctx vs <=>
    ?Inv. codegen_reachability_package Inv ctx vs /\
      !fn inst s. Inv ctx fn inst s ==>
        s.vs_alloca_next < dimword (:256) /\ inst_mem_ok_in_fn fn inst s /\
        dalloca_no_wrap inst s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp
End

(* Boundary elimination keeps all three corrected reachability clauses. *)
Theorem raw_unit_memory_ok_invariant:
  raw_unit_memory_ok ctx vs ==>
  ?Inv. codegen_reachability_package Inv ctx vs /\
        reachability_closed Inv ctx /\
        (!fn inst s. Inv ctx fn inst s ==>
          s.vs_alloca_next < dimword (:256) /\ inst_mem_ok_in_fn fn inst s)
Proof
  rw[raw_unit_memory_ok_def] >> qexists_tac `Inv` >>
  fs[codegen_reachability_package_def] >> metis_tac[]
QED
