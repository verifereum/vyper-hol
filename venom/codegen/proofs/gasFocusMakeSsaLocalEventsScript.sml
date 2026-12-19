(* Semantic observations at MakeSSA's concrete paired instruction positions. *)
Theory gasFocusMakeSsaLocalEvents
Ancestors
  makeSsaCurrentPlacementDefs
  makeSsaCurrentCopyPrefixRuntime gasEvents gasEventsFuel
  venomExecSemantics venomState venomInst list rich_list arithmetic

Theorem make_ssa_copy_prefix_gas_events:
  !xs st post rest.
    current_prefix_steps fuel C xs st post /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) xs /\
    DROP st.vs_inst_idx bb.bb_instructions = xs ++ rest ==>
    gas_events_block fuel C owner bb st = gas_events_block fuel C owner bb post
Proof
  Induct >> simp[current_prefix_steps_def] >> rpt strip_tac >>
  `st.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_x_assum `DROP _ _ = _`
       (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  `get_instruction bb st.vs_inst_idx = SOME h` by
    (simp[get_instruction_def] >>
     qpat_x_assum `DROP _ _ = _`
       (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
     simp[HD_DROP]) >>
  drule_all gas_events_block_nonterminator >>
  disch_then (qspec_then `owner` mp_tac) >>
  simp[gas_events_step_def] >> disch_then SUBST1_TAC >>
  first_x_assum irule >> simp[] >> qexists `rest` >>
  qpat_x_assum `DROP _ _ = _`
    (mp_tac o AP_TERM ``DROP 1 : instruction list -> instruction list``) >>
  simp[DROP_DROP_T, ADD1, ADD_COMM]
QED
