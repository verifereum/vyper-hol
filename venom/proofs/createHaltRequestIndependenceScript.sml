Theory createHaltRequestIndependence
Ancestors
  createHaltRun createHaltDefs venomEffects venomExecSemantics venomInst
  venomInstProofs1 venomState venomWf venomExecProofs stateFrame
  finite_map list pred_set relation rich_list arithmetic venomCallOracleDefs
  dftGasInvRequestFields opcodeClass
Libs
  stepInstBaseLib


Overload operands_agree[local] =
  ``\i s t. !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t``

Overload agrees_after_step[local] =
  ``\i s t u v.
      state_frame u = state_frame v /\
      (operands_agree i s t ==>
       !out. MEM out i.inst_outputs ==> lookup_var out u = lookup_var out v)``

Triviality read0_success_frame:
  exec_read0 f i s = OK u /\
  exec_read0 f i (s with vs_vars := vars) = OK v /\
  f (s with vs_vars := vars) = f s ==>
  agrees_after_step i s (s with vs_vars := vars) u v
Proof
  rw[exec_read0_def, AllCaseEqs()] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, state_frame_def]
QED

Triviality read1_success_frame:
  exec_read1 f i s = OK u /\
  exec_read1 f i (s with vs_vars := vars) = OK v /\
  (!w. f w (s with vs_vars := vars) = f w s) ==>
  agrees_after_step i s (s with vs_vars := vars) u v
Proof
  simp[exec_read1_def, AllCaseEqs()] >> rw[] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, state_frame_def]
QED

Triviality pure1_success_frame:
  exec_pure1 f i s = OK u /\
  exec_pure1 f i (s with vs_vars := vars) = OK v ==>
  agrees_after_step i s (s with vs_vars := vars) u v
Proof
  simp[exec_pure1_def, AllCaseEqs()] >> rw[] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, state_frame_def]
QED

Triviality pure2_success_frame:
  exec_pure2 f i s = OK u /\
  exec_pure2 f i (s with vs_vars := vars) = OK v ==>
  agrees_after_step i s (s with vs_vars := vars) u v
Proof
  simp[exec_pure2_def, AllCaseEqs()] >> rw[] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, state_frame_def]
QED

Triviality pure3_success_frame:
  exec_pure3 f i s = OK u /\
  exec_pure3 f i (s with vs_vars := vars) = OK v ==>
  agrees_after_step i s (s with vs_vars := vars) u v
Proof
  simp[exec_pure3_def, AllCaseEqs()] >> rw[] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, state_frame_def]
QED

fun prove_read_frame aux step =
  qpat_assum `^step _ i s = OK u` (fn from =>
    qpat_assum `^step _ i (s with vs_vars := _) = OK v` (fn to =>
      mp_tac (MATCH_MP (MATCH_MP
        (REWRITE_RULE [GSYM AND_IMP_INTRO] aux) from) to))) >>
  simp[read_memory_def, mload_def, sload_def, tload_def,
       contract_storage_def, contract_transient_def]

val finish_envelope =
  FIRST [drule_all pure1_success_frame >> simp[],
         drule_all pure2_success_frame >> simp[],
         drule_all pure3_success_frame >> simp[],
         prove_read_frame read0_success_frame ``exec_read0``,
         prove_read_frame read1_success_frame ``exec_read1``,
         ALL_TAC]

Theorem base_success_frame_and_outputs:
  inst_wf i /\ step_inst_base i s = OK u /\
  step_inst_base i t = OK v /\
  state_frame s = state_frame t /\
  ~is_terminator i.inst_opcode /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (write_effects i.inst_opcode <> empty_effects ==> operands_agree i s t) ==>
  agrees_after_step i s t u v
Proof
  strip_tac >>
  qpat_x_assum `state_frame s = state_frame t`
    (assume_tac o REWRITE_RULE [state_frame_eq_reconstruct]) >>
  qpat_x_assum `(s with vs_vars := t.vs_vars) = t` (SUBST_ALL_TAC o SYM) >>
  Cases_on `i.inst_opcode` >>
  qpat_assum `i.inst_opcode = _` (fn th =>
    RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE
      [MATCH_MP (opcode_clause (rhs (concl th))) th])) >>
  finish_envelope >>
  fs[is_terminator_def] >>
  fs[write_effects_def, all_effects_def, empty_effects_def] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE
    [exec_write2_def, exec_gas_def, exec_alloca_def, exec_create_def]) >>
  fs[inst_wf_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [AllCaseEqs()]) >>
  fs[] >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE, state_frame_def,
      sstore_def, tstore_def, contract_storage_def, contract_transient_def,
      venom_create_request_def, read_memory_def] >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  `!op. MEM op (REVERSE rest) ==>
        eval_operand op s = eval_operand op (s with vs_vars := t.vs_vars)` by
    simp[] >>
  `eval_operands (DROP 2 (REVERSE rest)) s =
   eval_operands (DROP 2 (REVERSE rest)) (s with vs_vars := t.vs_vars)` by
    (irule eval_operands_agree >> metis_tac[MEM_DROP_IMP]) >>
  `1 < LENGTH (REVERSE rest)` by simp[] >>
  `MEM (EL 0 (REVERSE rest)) (REVERSE rest) /\
   MEM (EL 1 (REVERSE rest)) (REVERSE rest)` by
    (conj_tac >> irule EL_MEM >> decide_tac) >>
  fs[] >>
  metis_tac[optionTheory.SOME_11]
QED

Overload clip_outcomes[local] =
  ``\n s. s with vs_outcomes := TAKE n s.vs_outcomes``

Overload replay_agree[local] =
  ``\tv s t. (?n. state_frame s = state_frame (clip_outcomes n t)) /\
    (!x. x NOTIN tv ==> lookup_var x s = lookup_var x t)``

Overload uses_taint[local] =
  ``\i tv. ?x. MEM (Var x) i.inst_operands /\ x IN tv``

Overload replaced_step[local] =
  ``\M fn bb a b.
       ?i u.
         get_instruction bb a.vs_inst_idx = SOME i /\
         (MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
          (!e c. block_step bb a <> (Error e,c)) /\ b = next_inst a \/
          ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
          block_step bb a = (OK u,F) /\
          (b = u \/
           ?out w.
             Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i a /\
             i.inst_outputs = [out] /\ b = update_var out w u))``

Overload native_step[local] = ``\bb x y. block_step bb x = (OK y,F)``
