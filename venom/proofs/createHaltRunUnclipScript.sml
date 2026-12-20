Theory createHaltRunUnclip
Ancestors
  createHaltRun createHaltRunPin createHaltDefs requestCutOracleReplay instIdxIndep
  o1PassContract unitMemInv contextCodegenRel dftGasInvCreateCrossing dftGasOracleDefs
  loweringBudgetFrameOracleTransport loweringBudgetNonconsumingOracleTransport
  venomExecSemantics venomExecProofs venomInstProofs1 venomInst venomState
  venomWf venomEffects oracleExecProps vfmConstants extCallOracle venomCallOracleDefs
  arithmetic finite_map list rich_list pred_set words

Overload unclip_state[local] = ``\n s. s with vs_outcomes := TAKE n s.vs_outcomes``
Overload pinned[local] =
  ``\M j RQ SZ fn i st. M fn i st /\
    (st.vs_inst_idx = j ==>
       st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ)``

val _ = augment_srw_ss [rewrites [operand_outcomes_update]];

Triviality clip_ok_full:
  step_inst_base i (unclip_state n s) = OK v ==>
  step_inst_base i s = OK (v with vs_outcomes := v.vs_outcomes ++ DROP n s.vs_outcomes)
Proof
  strip_tac >>
  `s with vs_outcomes := s.vs_outcomes = s` by simp[venom_state_component_equality] >>
  mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `unclip_state n s`, `r` |-> `OK v`,
                  `tail` |-> `DROP n s.vs_outcomes`] step_inst_base_success_outcome_suffix) >>
  simp[venom_state_fupdcanon, exec_result_map_def, TAKE_DROP]
QED

Theorem clip_create_ok_back:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) = OK v ==>
  ?m u. n = SUC m /\ step_inst_base i s = OK u /\
        v = u with vs_outcomes := TAKE m u.vs_outcomes
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule clip_ok_full >> strip_tac >>
  namedCases_on `n` ["", "m"]
  >- gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_def] >>
  drule_all halt_create_clip_ok >> disch_then (qspec_then `m` mp_tac) >>
  simp[]
QED

Theorem clip_plain_ok_back:
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) = OK v ==>
  ?u. step_inst_base i s = OK u /\ v = u with vs_outcomes := TAKE n u.vs_outcomes
Proof
  strip_tac >> drule clip_ok_full >> strip_tac >>
  drule_all halt_plain_clip_ok >> disch_then (qspec_then `n` mp_tac) >> simp[]
QED

Overload full_stop_possible[local] =
  ``\SZ RQ s. w2n SZ > 2 * max_code_size \/ s.vs_call_ctx.cc_static \/
          LENGTH s.vs_outcomes <= LENGTH RQ - LENGTH s.vs_requests``

Overload create_at[local] = ``\i. MEM i.inst_opcode [CREATE; CREATE2]``


val _ = augment_srw_ss [rewrites [halt_next_clip, clip_update]];
