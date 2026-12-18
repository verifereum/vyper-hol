Theory loweringOutputFreshnessScratch
Ancestors
  compileUnit venomExecSemantics venomInst list pred_set arithmetic pair
  compileEnv emitHelper emitHelperProps exprLoweringProps compilerInstructionSuffix
  loweringShapeDefs loweringShapeRules loweringStateRelDefs loweringPackageInsts

val unique_nonassign_outputs = ``\unit.
  !func inst v.
    MEM func unit.cu_context.ctx_functions /\
    MEM inst (fn_insts func) /\ inst.inst_opcode <> ASSIGN /\
    MEM v inst.inst_outputs ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]``;

val lowering_runtime_unique_nonassign_outputs_statement = ``
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  ^unique_nonassign_outputs unit``;

val lowering_deploy_unique_nonassign_outputs_statement = ``
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit ==>
  ^unique_nonassign_outputs unit``;

val nonassign_output_identity = ``\code.
  !i j v. MEM i code /\ MEM j code /\ i.inst_opcode <> ASSIGN /\
    MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> j = i``;

val output_state_ok = ``\reserved st.
  ^nonassign_output_identity (state_insts st) /\
  (!i v. MEM i (state_insts st) /\ MEM v i.inst_outputs ==> not_fresh_at st v) /\
  (!v. v IN reserved ==> not_fresh_at st v /\
    !i. MEM i (state_insts st) /\ MEM v i.inst_outputs ==> i.inst_opcode = ASSIGN)``;

val preserves_outputs = ``\reserved (m:'a compiler).
  !st. ^output_state_ok reserved st ==> ^output_state_ok reserved (SND (m st))``;

Triviality output_state_initial:
  ^output_state_ok {} (initial_compile_state name)
Proof
  simp[initial_compile_state_insts]
QED

Triviality output_state_remove_reservations:
  ^output_state_ok reserved st /\ keep SUBSET reserved ==> ^output_state_ok keep st
Proof
  simp[SUBSET_DEF] >> rpt strip_tac >> metis_tac[]
QED

Triviality output_state_preserved_without_instructions:
  ^output_state_ok reserved st /\ st.cs_next_var <= st'.cs_next_var /\
  state_insts st' = state_insts st ==>
  ^output_state_ok reserved st'
Proof
  simp[] >> rpt strip_tac >> metis_tac[not_fresh_at_mono]
QED

Triviality output_state_append_instruction:
  ^output_state_ok reserved st /\ st.cs_next_var <= st'.cs_next_var /\
  state_insts st' = state_insts st ++ [inst] /\
  (!v. MEM v inst.inst_outputs ==> not_fresh_at st' v /\
    (inst.inst_opcode = ASSIGN /\ v IN reserved \/
     v NOTIN reserved /\ !i. MEM i (state_insts st) ==> ~MEM v i.inst_outputs)) ==>
  ^output_state_ok reserved st'
Proof
  simp[] >> strip_tac >> rpt conj_tac
  >- (rpt gen_tac >>
      disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) >>
      gvs[] >>
      metis_tac[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[not_fresh_at_mono]
QED

Triviality fresh_name_free:
  ^output_state_ok reserved st /\ st.cs_next_var <= n ==>
  STRING #"%" (toString n) NOTIN reserved /\
  !i. MEM i (state_insts st) ==> ~MEM (STRING #"%" (toString n)) i.inst_outputs
Proof
  simp[not_fresh_at_def] >> rpt strip_tac >> metis_tac[]
QED

Triviality generated_name_below_supply:
  n < st.cs_next_var ==> not_fresh_at st (STRING #"%" (toString n))
Proof
  rw[not_fresh_at_def] >> irule fresh_var_distinct >> decide_tac
QED

Triviality output_state_emit_op:
  ^(inst [alpha |-> ``:operand``] preserves_outputs) reserved (emit_op opc operands)
Proof
  BETA_TAC >> gen_tac >> disch_then ASSUME_TAC >> simp[NoAsms, emit_op_eq] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`, `inst` |->
    `mk_inst st.cs_next_id opc operands [STRING #"%" (toString st.cs_next_var)]`]
    output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC,
       mk_inst_def, generated_name_below_supply] >>
  disj2_tac >>
  mp_tac (BETA_RULE (Q.INST [`n` |-> `st.cs_next_var`] fresh_name_free)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[state_insts_def, all_blocks_def, FLAT_APPEND] >> strip_tac >> first_assum ACCEPT_TAC
QED

Triviality output_state_emit_inst:
  (outs = [] \/ opc = ASSIGN /\ EVERY (\v. v IN reserved) outs) ==>
  ^(inst [alpha |-> ``:unit``] preserves_outputs) reserved (emit_inst opc operands outs)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> disch_then ASSUME_TAC >>
  simp[NoAsms, emit_inst_eq] >>
  match_mp_tac (BETA_RULE (Q.INST [`st` |-> `st`,
    `inst` |-> `mk_inst st.cs_next_id opc operands outs`] output_state_append_instruction)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC, mk_inst_def] >>
  gvs[EVERY_MEM, state_insts_def, all_blocks_def, FLAT_APPEND, not_fresh_at_def] >>
  metis_tac[]
QED

Triviality output_state_bind:
  ^preserves_outputs reserved m /\ (!v. ^(inst [alpha |-> beta] preserves_outputs) reserved (k v)) ==>
  ^(inst [alpha |-> beta] preserves_outputs) reserved (comp_bind m k)
Proof
  BETA_TAC >> strip_tac >> gen_tac >> disch_then ASSUME_TAC >>
  Cases_on `m st` >> rename1 `m st = (value,mid)` >>
  qpat_assum `m st = _` (fn th =>
    simp_tac (srw_ss()) [NoAsms, comp_bind_def, pairTheory.UNCURRY_DEF, LET_THM, th]) >>
  qpat_x_assum `!v s. _ ==> _` (qspecl_then [`value`, `mid`] match_mp_tac) >>
  qpat_x_assum `!s. _ ==> _` (qspec_then `st` mp_tac) >>
  qpat_assum `m st = _` (fn th => simp_tac (srw_ss()) [NoAsms, th]) >>
  disch_then match_mp_tac >> first_assum ACCEPT_TAC
QED
