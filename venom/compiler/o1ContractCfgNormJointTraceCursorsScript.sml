Theory o1ContractCfgNormJointTraceCursors
Ancestors
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors o1ContractCfgNorm
  o1PassContract o1PassLift cfgNormDefs cfgNormSupplySim
  frameJointTrace frameJointTransition venomExecSemantics venomState
  venomInst venomWf venomWfProps list option finite_map

Triviality cfg_norm_joint_initial_back:
  ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
  vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted /\ joint_initial vs0 C9 q9 ==>
  ?q8. joint_initial vs0 C8 q8
Proof
  strip_tac >> drule cfg_norm_stage_functions >> strip_tac >>
  qpat_x_assum `joint_initial _ C9 _`
    (strip_assume_tac o REWRITE_RULE [Once joint_initial_cases]) >>
  rename1 `lookup_function name C9.ctx_functions = SOME fn9` >>
  rename1 `fn_entry_label fn9 = SOME lbl` >>
  qpat_assum `LIST_REL _ C8.ctx_functions C9.ctx_functions`
    (mp_then Any mp_tac list_rel_lookup_function) >>
  impl_tac >- metis_tac[cfg_norm_function_supply_identity] >>
  disch_then (qspec_then `name` mp_tac) >>
  Cases_on `lookup_function name C8.ctx_functions` >> simp[OPTREL_def] >>
  strip_tac >> rename1 `lookup_function name C8.ctx_functions = SOME fn8` >>
  `MEM fn8 C8.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all cfg_norm_stage_fn_ok >> strip_tac >>
  drule cfg_norm_function_supply_identity >> strip_tac >>
  rename1 `cfg_norm_function_supply supply fn8 = SOME (fn9,_,_)` >>
  `supply_norm_inv supply fn8` by simp[supply_norm_inv_def] >>
  drule_all cfg_norm_function_supply_cursors >> strip_tac >>
  `fn_entry_state fn8
    (vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)`
    by fs[fn_entry_state_def] >>
  first_x_assum (qspec_then `C8` mp_tac) >>
  disch_then drule >> disch_then drule >> disch_then drule >> strip_tac >>
  `active_inst fn8 first a` by
    (drule cfg_norm_cursors_lengths >> strip_tac >>
     Cases_on `rounds` >> Cases_on `cursors` >> gvs[] >>
     drule cfg_norm_cursors_head >> simp[]) >>
  simp[Once joint_initial_cases] >> metis_tac[]
QED

Triviality cfg_norm_joint_trace_follow:
  !es9 q9 qs9 end9 q8_0 es8 qs8 q8 current saved.
    joint_chain C9 q9 es9 qs9 end9 /\
    joint_trace vs0 C8 q8_0 es8 qs8 q8 /\
    cfg_norm_joint_cursors C8 C9 (schedules,current,saved) q8 q9 ==>
    ?es8' qs8' end8 current' saved'.
      joint_trace vs0 C8 q8_0 es8' qs8' end8 /\
      cfg_norm_joint_cursors C8 C9 (schedules,current',saved') end8 end9
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `qs9` >> simp[joint_chain_def] >> metis_tac[]) >>
  rpt gen_tac >> namedCases_on `qs9` ["", "next9 rest9"] >>
  simp[joint_chain_def] >> strip_tac >> Cases_on `q8` >> Cases_on `q9` >>
  drule_all_then (strip_assume_tac o cj 4) cfg_norm_joint_cursors_step
  >- (first_x_assum irule >> gvs[] >> metis_tac[]) >>
  drule_all joint_trace_snoc >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem cfg_norm_joint_trace_cursors:
  !rp view C8 C9.
    ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
    o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions ==>
    ?schedules.
      !vs0 q9_0 es9 qs9 q9.
        vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted /\
        joint_trace vs0 C9 q9_0 es9 qs9 q9 ==>
        ?q8_0 es8 qs8 q8 current saved.
          joint_trace vs0 C8 q8_0 es8 qs8 q8 /\
          cfg_norm_joint_cursors C8 C9 (schedules,current,saved) q8 q9
Proof
  rpt gen_tac >> strip_tac >> drule_all cfg_norm_joint_cursors_initial >>
  disch_then (qx_choose_then `schedules` assume_tac) >>
  qexists_tac `schedules` >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `joint_trace _ C9 _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [joint_trace_def]) >>
  drule_all cfg_norm_joint_initial_back >>
  disch_then (qx_choose_then `q8_0` assume_tac) >>
  first_x_assum (qspecl_then [`vs0`,`q8_0`,`q9_0`] mp_tac) >>
  simp[] >> strip_tac >>
  `joint_trace vs0 C8 q8_0 [] [] q8_0` by simp[joint_trace_def, joint_chain_def] >>
  drule_all cfg_norm_joint_trace_follow >> metis_tac[]
QED
