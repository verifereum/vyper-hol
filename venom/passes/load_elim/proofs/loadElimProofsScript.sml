(* The five rounds use the original analysis results and the live DFG at
   each visit. The simulation agrees on the original variables and
   compares memory up to trailing zero bytes. *)

Theory loadElimProofs
Ancestors
  loadElimDefs analysisSimProps passSimulationProps
  basePtrProps venomWf venomInst venomMemDefs venomExecSemantics
  cfgTransform dfgCorrectnessProof memoryCopyElisionSound stateEquiv
  stateFrame loadElimRoundComposition loadElimKeyShapeInvariant
  loadElimMemoryRel loadElimPaddedNoncall
  loadElimActionFreshness loadElimRoundNames
  loadElimSites o2DynRootsDefs pointerConfinedDefs venomFnScheduleRunner

(* Result relations for load elimination.  A redundant store the pass
   removes may be the one that grew memory (Venom's mload doesn't grow
   it), so memory is compared byte-wise with zero padding, i.e. up to
   trailing zero bytes; everything else as state_equiv/execution_equiv.
   MEMTOP, the only observer of memory length, is excluded by premise:
   the pinned compiler rejects it and lowering never emits it. *)
Definition le_exec_equiv_def:
  le_exec_equiv vars s1 s2 <=>
    (!v. v NOTIN vars ==> lookup_var v s1 = lookup_var v s2) /\
    (!i. read_memory i 1 s1 = read_memory i 1 s2) /\
    execution_frame (s1 with vs_memory := []) =
    execution_frame (s2 with vs_memory := [])
End

Definition le_state_equiv_def:
  le_state_equiv vars s1 s2 <=>
    le_exec_equiv vars s1 s2 /\
    s1.vs_current_bb = s2.vs_current_bb /\
    s1.vs_inst_idx = s2.vs_inst_idx /\
    s1.vs_prev_bb = s2.vs_prev_bb
End

Theorem le_exec_equiv_padded:
  le_exec_equiv vars = padded_exec_equiv vars
Proof
  simp[FUN_EQ_THM, le_exec_equiv_def, padded_exec_equiv_def]
QED

Theorem le_state_equiv_padded:
  le_state_equiv vars = le_padded_control vars
Proof
  simp[FUN_EQ_THM, le_state_equiv_def, le_padded_control_def,
       le_exec_equiv_padded]
QED

Theorem load_elim_function_correct_proof:
  !fuel X su fn s R.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
    EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
      X.ctx_functions /\
    ir_supply_covers_fn su fn /\
    FINITE R /\ affine_pointer_ops fn R /\
    (!inst out rest.
       MEM inst (fn_insts fn) /\
       (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
        inst.inst_opcode = BUMP) /\
       inst.inst_outputs = out::rest ==> out IN R) /\
    (* no tracked memory pointer is the address operand of a storage, transient,
       calldata or data-section load or store *)
    non_mem_addr_ok fn R /\
    (* No tracked memory pointer is stored as the value of an MSTORE. *)
    non_ptr_store_ok fn R /\
    fn_entry_state fn s /\
    (s.vs_call_ctx.cc_static ==> !k u. run_blocks k X fn s <> Abort ExHalt_abort u) /\
    le_sites_ok X fn s ==>
    lift_result (le_state_equiv (le_new_vars su fn)) (le_exec_equiv (le_new_vars su fn))
      (le_exec_equiv UNIV)
      (run_blocks fuel X fn s)
      (run_blocks fuel X (FST (load_elim_function_supplied su fn)) s)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [le_state_equiv_padded, le_exec_equiv_padded, le_new_vars_def] >>
  mp_tac (Q.INST [`C` |-> `X`, `R` |-> `R`] le_load_elim_supplied_run) >>
  PURE_REWRITE_TAC [listTheory.EVERY_MEM] >> BETA_TAC >>
  RULE_ASSUM_TAC (BETA_RULE o PURE_REWRITE_RULE [listTheory.EVERY_MEM]) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    match_mp_tac le_round_name_bound_covers_fn >> first_assum ACCEPT_TAC]) >>
  disch_then (qspec_then `fuel` ACCEPT_TAC)
QED
