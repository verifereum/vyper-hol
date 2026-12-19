Theory createHaltRequestIndependence
Ancestors
  createHaltRun createHaltDefs venomEffects venomExecSemantics venomInst
  venomInstProofs1 venomState venomWf venomExecProofs stateFrame
  finite_map list pred_set relation rich_list arithmetic venomCallOracleDefs
  dftGasInvRequestFields opcodeClass
Libs
  stepInstBaseLib

Triviality unchecked_read_plain_successor:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run M fn bb j tv a /\ a.vs_inst_idx <> j /\
  get_instruction bb a.vs_inst_idx = SOME i /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE; CREATE; CREATE2] /\
  block_step bb a = (OK u,F) /\
  Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i a /\
  i.inst_outputs = [out] ==>
  create_halt_run M fn bb j (out INSERT tv) u
Proof
  strip_tac >>
  qpat_assum `create_halt_run M fn bb j tv a`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  fs[MEM] >> strip_tac >>
  drule_all halt_step_read_output >> strip_tac >>
  qpat_x_assum `!w. create_halt_run M fn bb j _ _`
    (qspec_then `w` mp_tac) >>
  simp[]
QED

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

Triviality untainted_operands_agree:
  state_frame s = state_frame (clip_outcomes n t) /\
  (!x. x NOTIN tv ==> lookup_var x s = lookup_var x t) /\
  ~uses_taint i tv ==> operands_agree i s t
Proof
  strip_tac >> fs[state_frame_def, venom_state_component_equality] >>
  Cases >> gvs[eval_operand_def] >> metis_tac[]
QED

Triviality replay_agree_idx:
  replay_agree tv s t ==> s.vs_inst_idx = t.vs_inst_idx
Proof
  strip_tac >> fs[state_frame_def, venom_state_component_equality]
QED

Triviality create_success_outcomes:
  MEM i.inst_opcode [CREATE; CREATE2] /\ step_inst_base i s = OK u ==>
  s.vs_outcomes <> []
Proof
  rw[MEM] >>
  with_opcode_clause (fn cs => gvs (cs @ [exec_create_def, AllCaseEqs()]))
QED

Triviality clipped_success:
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (MEM i.inst_opcode [CREATE; CREATE2] ==> n <> 0) /\
  step_inst_base i s = OK v ==>
  ?m. step_inst_base i (clip_outcomes n s) = OK (clip_outcomes m v)
Proof
  strip_tac >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >-
    (Cases_on `n` >> fs[] >>
     qexists_tac `n'` >> irule halt_create_clip_ok >> gvs[MEM]) >>
  qexists_tac `n` >> irule halt_plain_clip_ok >> gvs[MEM]
QED

Triviality paired_base_step:
  inst_wf i /\ ~is_terminator i.inst_opcode /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (write_effects i.inst_opcode <> empty_effects ==> ~uses_taint i tv) /\
  replay_agree tv a s /\
  step_inst_base i a = OK u /\ step_inst_base i s = OK v ==>
  replay_agree (if uses_taint i tv then tv UNION set i.inst_outputs else tv) u v
Proof
  strip_tac >>
  rename1 `state_frame a = state_frame (clip_outcomes n s)` >>
  `MEM i.inst_opcode [CREATE; CREATE2] ==> n <> 0` by
    (strip_tac >> spose_not_then assume_tac >>
     `a.vs_outcomes <> []` by metis_tac[create_success_outcomes] >>
     fs[state_frame_def, venom_state_component_equality]) >>
  `!op. eval_operand op (clip_outcomes n s) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `~uses_taint i tv ==> operands_agree i a s` by
    (mp_tac (Q.INST [`s` |-> `a`, `t` |-> `s`] untainted_operands_agree) >>
     asm_rewrite_tac[]) >>
  drule_all clipped_success >> strip_tac >>
  `agrees_after_step i a (clip_outcomes n s) u (clip_outcomes m v)` by
    (mp_tac (Q.INST [`s` |-> `a`, `t` |-> `clip_outcomes n s`,
                    `v` |-> `clip_outcomes m v`] base_success_frame_and_outputs) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `m` >> fs[]) >>
  gen_tac >> strip_tac >>
  Cases_on `MEM x i.inst_outputs` >-
    (Cases_on `?y. MEM (Var y) i.inst_operands /\ y IN tv` >>
     gvs[lookup_var_def]) >>
  `lookup_var x u = lookup_var x a /\ lookup_var x v = lookup_var x s` by
    (imp_res_tac step_inst_base_preserves_all >> simp[]) >>
  Cases_on `?y. MEM (Var y) i.inst_operands /\ y IN tv` >> gvs[]
QED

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

Triviality replay_agree_next:
  replay_agree tv a s ==> replay_agree tv (next_inst a) (next_inst s)
Proof
  strip_tac >> conj_tac
  >- (qexists_tac `n` >> fs[state_frame_def, next_inst_def,
                             venom_state_component_equality]) >>
  fs[next_inst_def, lookup_var_def]
QED

Triviality successful_assert_next:
  get_instruction bb s.vs_inst_idx = SOME i /\
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\ block_step bb s = (OK u,F) ==>
  u = next_inst s
Proof
  rw[MEM] >> drule_all halt_step_ok >> strip_tac >>
  with_opcode_clause (fn cs => gvs (cs @ [AllCaseEqs()]))
QED

Triviality paired_block_step:
  EVERY inst_wf bb.bb_instructions /\
  get_instruction bb a.vs_inst_idx = SOME i /\
  replay_agree tv a s /\ block_step bb a = (OK u,F) /\
  block_step bb s = (OK v,F) /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (write_effects i.inst_opcode <> empty_effects ==> ~uses_taint i tv) ==>
  replay_agree (if uses_taint i tv then tv UNION set i.inst_outputs else tv) u v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_wf i` by
    gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >>
  `get_instruction bb s.vs_inst_idx = SOME i` by metis_tac[replay_agree_idx] >>
  qpat_assum `get_instruction bb a.vs_inst_idx = SOME i` (fn fetch =>
    qpat_assum `block_step bb a = (OK u,F)` (fn step =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn fetch =>
    qpat_assum `block_step bb s = (OK v,F)` (fn step =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  qpat_x_assum `u = next_inst _` SUBST_ALL_TAC >>
  qpat_x_assum `v = next_inst _` SUBST_ALL_TAC >>
  irule replay_agree_next >>
  rename1 `step_inst_base i a = OK p` >>
  rename1 `step_inst_base i s = OK q` >>
  mp_tac (Q.INST [`u` |-> `p`, `v` |-> `q`] paired_base_step) >>
  BETA_TAC >> asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
  qexists_tac `n` >> REFL_TAC
QED

Triviality replaced_step_at_create:
  create_halt_run M fn bb j tv a /\ replaced_step M fn bb a b ==>
  a.vs_inst_idx <> j
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `create_halt_run M fn bb j tv a`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  gvs[MEM] >> metis_tac[]
QED

Triviality paired_replaced_step:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run M fn bb j tv a /\ replaced_step M fn bb a b /\
  replay_agree tv a s /\ block_step bb s = (OK v,F) ==>
  ?ts. create_halt_run M fn bb j ts b /\ replay_agree ts b v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `a.vs_inst_idx <> j` by metis_tac[replaced_step_at_create] >>
  qpat_x_assum `?i u. get_instruction _ _ = SOME i /\ _`
    (qx_choose_then `i` (qx_choose_then `u` (CONJUNCTS_THEN assume_tac))) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by metis_tac[replay_agree_idx] >>
  qpat_assum `create_halt_run M fn bb j tv a`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >-
    (fs[] >> strip_tac >>
     `v = next_inst s` by metis_tac[successful_assert_next,MEM] >>
     Cases_on `block_step bb a` >>
     rename1 `block_step bb a = (res,finished)` >> Cases_on `res` >> fs[] >>
     qexists_tac `tv` >> gvs[next_inst_def, lookup_var_def] >>
     qexists_tac `n` >> simp[]) >>
  fs[] >> strip_tac >>
  `Eff_MEMORY NOTIN write_effects i.inst_opcode /\
   (write_effects i.inst_opcode <> empty_effects ==> ~uses_taint i tv)` by
    (Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >>
     gvs[MEM, write_effects_def]) >>
  `replay_agree (if uses_taint i tv then tv UNION set i.inst_outputs else tv) u v` by
    (irule paired_block_step >> asm_rewrite_tac[] >>
     map_every qexists_tac [`a`,`bb`,`s`] >> asm_rewrite_tac[] >>
     qexists_tac `n` >> fs[]) >>
  Cases_on `b = u` >-
    (Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >-
       (fs[MEM] >>
        `~uses_taint i tv` by (BETA_TAC >> simp[]) >>
        qexists_tac `tv` >> gvs[] >> qexists_tac `n'` >> simp[]) >>
     Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i a` >-
       (fs[MEM] >> Cases_on `i.inst_outputs` >> fs[] >>
        rename1 `i.inst_outputs = out::rest` >> Cases_on `rest` >> fs[] >>
        qexists_tac `out INSERT tv` >>
        conj_tac >-
          (irule unchecked_read_plain_successor >> gvs[MEM] >>
           map_every qexists_tac [`a`,`i`] >> fs[]) >>
        Cases_on `?x. MEM (Var x) i.inst_operands /\ x IN tv` >>
        gvs[] >> TRY conj_tac >>
        FIRST [qexists_tac `n'` >> REFL_TAC, metis_tac[]]) >>
     qexists_tac `if uses_taint i tv then tv UNION set i.inst_outputs else tv` >>
     gvs[MEM] >> qexists_tac `n'` >> simp[]) >>
  fs[] >> rpt (qpat_x_assum `?w. _` strip_assume_tac) >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >> fs[MEM] >>
  rename1 `i.inst_outputs = [out]` >>
  qexists_tac `out INSERT tv` >>
  Cases_on `?x. MEM (Var x) i.inst_operands /\ x IN tv` >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >> TRY conj_tac >>
  FIRST [qexists_tac `n'` >> REFL_TAC, metis_tac[]]
QED

Overload native_step[local] = ``\bb x y. block_step bb x = (OK y,F)``

Triviality native_rtc_idx:
  !s t. RTC (native_step bb) s t ==>
    s.vs_inst_idx <= t.vs_inst_idx /\
    (s.vs_inst_idx = t.vs_inst_idx ==> s = t)
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >> rpt strip_tac >>
  drule block_step_increments_idx >> simp[]
QED

Triviality paired_replaced_prefix:
  EVERY inst_wf bb.bb_instructions ==>
  !a b. RTC (replaced_step M fn bb) a b ==>
    !tv s c. b.vs_inst_idx = j /\ c.vs_inst_idx = j /\
      create_halt_run M fn bb j tv a /\ replay_agree tv a s /\
      RTC (native_step bb) s c ==>
      ?ts. create_halt_run M fn bb j ts b /\ replay_agree ts b c
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> conj_tac
  >- (rpt strip_tac >>
      `s = c` by metis_tac[native_rtc_idx, replay_agree_idx] >>
      qexists_tac `tv` >> gvs[] >> qexists_tac `n` >> simp[]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  rename1 `replaced_step M fn bb a mid` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s <> c` by metis_tac[replay_agree_idx, replaced_step_at_create] >>
  qpat_x_assum `RTC (native_step bb) s c`
    (mp_tac o ONCE_REWRITE_RULE [RTC_CASES1]) >>
  simp[] >> strip_tac >>
  rename1 `block_step bb s = (OK v,F)` >>
  `?ts. create_halt_run M fn bb j ts mid /\ replay_agree ts mid v` by
    (mp_tac (Q.INST [`b` |-> `mid`] paired_replaced_step) >>
     BETA_TAC >> asm_rewrite_tac[]) >>
  qpat_x_assum `!tv s c. _ ==> ?ts. _`
    (qspecl_then [`ts`,`v`,`c`] mp_tac) >>
  BETA_TAC >> asm_rewrite_tac[] >>
  impl_tac >- (qexists_tac `n` >> asm_rewrite_tac[]) >>
  simp[]
QED

Theorem create_request_independent_of_replaced_reads:
  !M fn bb j n s b c fuel ctx inst c'.
    EVERY inst_wf bb.bb_instructions /\
    create_halt_run M fn bb j {} (s with vs_outcomes := TAKE n s.vs_outcomes) /\
    RTC (\a b.
       ?i u.
         get_instruction bb a.vs_inst_idx = SOME i /\
         (MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
          (!e c. block_step bb a <> (Error e,c)) /\ b = next_inst a \/
          ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
          block_step bb a = (OK u,F) /\
          (b = u \/
           ?out w.
             Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i a /\
             i.inst_outputs = [out] /\ b = update_var out w u)))
      (s with vs_outcomes := TAKE n s.vs_outcomes) b /\ b.vs_inst_idx = j /\
    RTC (\x y. block_step bb x = (OK y,F)) s c /\ c.vs_inst_idx = j /\
    get_instruction bb j = SOME inst /\ step_inst fuel ctx inst c = OK c' ==>
    ?b'.
      step_inst fuel ctx inst (b with vs_outcomes := c.vs_outcomes) = OK b' /\
      b'.vs_requests = c'.vs_requests
Proof
  rpt gen_tac >> strip_tac >>
  `replay_agree {} (clip_outcomes n s) s` by
    (simp[lookup_var_def] >> qexists_tac `n` >> simp[]) >>
  `?ts. create_halt_run M fn bb j ts b /\ replay_agree ts b c` by
    metis_tac[paired_replaced_prefix] >>
  `MEM inst.inst_opcode [CREATE; CREATE2] /\ ~uses_taint inst ts` by
    (qpat_x_assum `create_halt_run M fn bb j ts b`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
     gvs[MEM]) >>
  `operands_agree inst b c` by metis_tac[untainted_operands_agree] >>
  `!op. eval_operand op (b with vs_outcomes := c.vs_outcomes) = eval_operand op b` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `?u. step_inst fuel ctx inst (b with vs_outcomes := c.vs_outcomes) = OK u /\
       u.vs_requests = c'.vs_requests /\ u.vs_outcomes = c'.vs_outcomes` by
    (irule request_step_same_fields >> conj_tac >- fs[is_ext_call_op_def, MEM] >>
     map_every qexists_tac [`ctx`, `fuel`, `c`] >>
     fs[state_frame_def, venom_state_component_equality]) >>
  metis_tac[]
QED
