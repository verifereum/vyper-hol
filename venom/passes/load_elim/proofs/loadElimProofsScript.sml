(* The five rounds use the original analysis results and the live DFG at
   each visit. The simulation agrees on the original variables and
   compares memory up to trailing zero bytes. *)

Theory loadElimProofs
Ancestors
  loadElimDefs analysisSimProps passSimulationProps
  basePtrProps venomWf venomInst venomMemDefs venomExecSemantics
  cfgTransform dfgCorrectnessProof memoryCopyElisionSound stateEquiv
  stateFrame loadElimRoundComposition loadElimKeyShapeInvariant
  loadElimMemoryRel loadElimPaddedNoncall loadElimBPEmpty
  loadElimReachableSSA loadElimRoundNames loadElimSentinelHelpers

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

Definition le_new_vars_def:
  le_new_vars su fn =
    set (fn_ir_vars (FST (load_elim_function_supplied su fn))) DIFF set (fn_ir_vars fn)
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
  !fuel ctx fn s.
    wf_function fn /\
    fn_inst_wf fn /\
    wf_ssa fn /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> DALLOCA /\ inst.inst_opcode <> BUMP) /\
    EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
      ctx.ctx_functions /\
    s.vs_inst_idx = 0 /\
    ~s.vs_call_ctx.cc_static /\
    fn_entry_label fn = SOME s.vs_current_bb /\
    dfg_assigns_sound (dfg_build_function fn) s /\
    bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) s /\
    alloca_inv s /\
    allocas_in_word s /\
    bp_ptrs_bounded (bp_analyze (cfg_analyze fn) fn) fn s /\
    bp_phis_closed (bp_analyze (cfg_analyze fn) fn) fn /\
    bp_assigns_stable (bp_analyze (cfg_analyze fn) fn) (dfg_build_function fn) /\
    (!bb s0 s_phi.
       MEM bb fn.fn_blocks /\
       MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
       eval_phis s0 bb.bb_instructions = OK s_phi /\
       dfg_assigns_sound (dfg_build_function fn) s0 ==>
       dfg_assigns_sound (dfg_build_function fn) s_phi) /\
    (!fuel' run_ctx bb inst s0 s1.
       MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       inst_wf inst /\
       dfg_assigns_sound (dfg_build_function fn) (s0 with vs_inst_idx := 0) /\
       bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) (s0 with vs_inst_idx := 0) /\
       allocas_non_overlapping (s0 with vs_inst_idx := 0) /\
       allocas_in_word (s0 with vs_inst_idx := 0) /\
       bp_ptrs_bounded (bp_analyze (cfg_analyze fn) fn) fn (s0 with vs_inst_idx := 0) /\
       step_inst fuel' run_ctx inst s0 = OK s1 ==>
       dfg_assigns_sound (dfg_build_function fn) (s1 with vs_inst_idx := 0) /\
       bp_ptr_sound (bp_analyze (cfg_analyze fn) fn) (s1 with vs_inst_idx := 0) /\
       allocas_non_overlapping (s1 with vs_inst_idx := 0) /\
       allocas_in_word (s1 with vs_inst_idx := 0) /\
       bp_ptrs_bounded (bp_analyze (cfg_analyze fn) fn) fn (s1 with vs_inst_idx := 0)) /\
    LENGTH s.vs_memory < dimword (:256) ==>
    (?e. run_blocks fuel ctx fn s = Error e) \/
    lift_result (le_state_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (le_exec_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (le_exec_equiv (le_new_vars (load_elim_census_supply fn) fn))
      (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx (load_elim_function fn) s)
Proof
  rpt gen_tac >> strip_tac >>
  `le_step_preserves (bp_analyze (cfg_analyze fn) fn)
     (dfg_build_function fn) fn` by
    (pure_rewrite_tac[le_step_preserves_def, le_step_invariants_def] >>
     qpat_x_assum `!fuel' run_ctx bb inst s0 s1. _` mp_tac >>
     simp[] >> metis_tac[]) >>
  `!v. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []` by
    (irule le_step_preserves_analyze_empty >> metis_tac[]) >>
  PURE_REWRITE_TAC [le_state_equiv_padded, le_exec_equiv_padded, le_new_vars_def,
    load_elim_function_def] >>
  match_mp_tac (Q.INST [`C` |-> `ctx`] le_load_elim_supplied_run) >>
  fs[listTheory.EVERY_MEM, le_wf_ssa_reachable, le_round_name_bound_initial] >> first_assum ACCEPT_TAC
QED
