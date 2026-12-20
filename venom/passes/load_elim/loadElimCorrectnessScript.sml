(* The result relation ignores the variables introduced by LoadElimination
   and compares memory byte-wise up to trailing zero bytes. *)

Theory loadElimCorrectness
Ancestors
  loadElimProofs loadElimWf loadElimRoundUniqueness
  loadElimSites o2DynRootsDefs pointerConfinedDefs venomFnScheduleRunner
  loadElimDefs analysisSimProps passSimulationProps
  basePtrProps venomWf venomInst venomMemDefs venomExecSemantics
  cfgTransform dfgCorrectnessProof memoryCopyElisionSound stateEquiv

Theorem load_elim_function_correct:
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
    fn_entry_state fn s /\ ~s.vs_call_ctx.cc_static /\
    le_sites_ok X fn s ==>
    (?e. run_blocks fuel X fn s = Error e) \/
    lift_result (le_state_equiv (le_new_vars su fn)) (le_exec_equiv (le_new_vars su fn))
      (le_exec_equiv UNIV)
      (run_blocks fuel X fn s)
      (run_blocks fuel X (FST (load_elim_function_supplied su fn)) s)
Proof
  ACCEPT_TAC load_elim_function_correct_proof
QED

Theorem load_elim_function_correct_census:
  !fuel X fn s R.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
    EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
      X.ctx_functions /\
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
    fn_entry_state fn s /\ ~s.vs_call_ctx.cc_static /\
    le_sites_ok X fn s ==>
    (?e. run_blocks fuel X fn s = Error e) \/
    lift_result (le_state_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (le_exec_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (le_exec_equiv UNIV)
      (run_blocks fuel X fn s)
      (run_blocks fuel X (load_elim_function fn) s)
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC [load_elim_function_def] >>
  mp_tac (Q.SPECL [`fuel`, `X`, `load_elim_census_supply fn`, `fn`, `s`, `R`]
    load_elim_function_correct) >>
  SIMP_TAC bool_ss [le_census_supply_covers_fn]
QED

(* ===== Obligations ===== *)

Theorem load_elim_preserves_ssa_form:
  !fn. wf_function fn /\ ssa_form fn  ==>
       ssa_form (load_elim_function fn)
Proof
  ACCEPT_TAC load_elim_function_preserves_ssa
QED

Theorem load_elim_preserves_wf_function:
  !fn. wf_function fn ==> wf_function (load_elim_function fn)
Proof
  ACCEPT_TAC load_elim_function_preserves_wf
QED
