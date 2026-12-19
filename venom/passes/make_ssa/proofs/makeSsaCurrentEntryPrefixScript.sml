Theory makeSsaCurrentEntryPrefix
Ancestors
  makeSsaCurrentLockstep makeSsaEntryPrefix o1MakeSsaCfg o1MakeSsaFormats
  venomWfProps analysisSimProofsBase
  o1PassLift o1PassContract venomWf cfgWf venomInst venomExecProofs venomExecSemantics list relation

Theorem current_target_entry_prefix_initial:
  make_ssa_current_fn s fn = (fn',s') /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\ fn_entry_state fn st ==>
  ?bb. lookup_block st.vs_current_bb fn'.fn_blocks = SOME bb /\
    fn_entry_state fn' st /\ enters_block fn' st st /\
    eval_phis st bb.bb_instructions = OK st /\
    phi_prefix_length bb.bb_instructions = 0 /\
    strict_dom_vars_defined fn' st /\ fn_reachable fn' st.vs_current_bb /\
    st.vs_inst_idx <= LENGTH bb.bb_instructions /\
    (!j x. j < st.vs_inst_idx /\ j < LENGTH bb.bb_instructions /\
      MEM x (EL j bb.bb_instructions).inst_outputs ==> IS_SOME (lookup_var x st))
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all make_ssa_current_fn_first_block_no_phi >> strip_tac >>
  drule make_ssa_current_fn_entry_label >> strip_tac >>
  `fn_entry_state fn' st` by gvs[fn_entry_state_def] >>
  drule_all entry_prefix_initial_no_phi >> simp[]
QED
