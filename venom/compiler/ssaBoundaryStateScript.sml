Theory ssaBoundaryState
Ancestors
  ssaAvailablePred o1PassLift venomWf venomWfProps venomExecProofs
  venomExecProps venomExecSemantics venomInstProps venomInst venomState
  singleUseExpansionSupplySim list rich_list finite_map relation

Definition fn_boundary_def:
  fn_boundary fn P s <=>
    !bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
         boundary_pred fn bb s.vs_inst_idx P
End

Definition fn_avail_def:
  fn_avail fn v s <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         ((?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
                   MEM v di.inst_outputs /\
                   fn_dominates fn db.bb_label bb.bb_label /\
                   db.bb_label <> bb.bb_label) \/
          (?j. j < s.vs_inst_idx /\ j < LENGTH bb.bb_instructions /\
               MEM v (EL j bb.bb_instructions).inst_outputs))
End

Theorem fn_boundary_avail:
  fn_boundary fn P s <=> !v. fn_avail fn v s ==> P v
Proof
  simp[fn_boundary_def, fn_avail_def, boundary_pred_def, dom_pred_def,
       prefix_pred_def] >>
  metis_tac[]
QED

Definition fn_local_fact_def:
  fn_local_fact fn (Q : string -> venom_state -> bool) <=>
    (!v s s' bb inst.
       MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       MEM v inst.inst_outputs /\
       s'.vs_labels = s.vs_labels /\
       lookup_var v s' = lookup_var v s /\
       (!u. def_available_at fn bb (SOME inst) u ==>
            lookup_var u s' = lookup_var u s) ==>
       (Q v s' <=> Q v s)) /\
    (!bb n v s s' fuel ctx.
       MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
       (EL n bb.bb_instructions).inst_opcode <> PHI /\
       MEM v (EL n bb.bb_instructions).inst_outputs /\
       s.vs_current_bb = bb.bb_label /\ s.vs_inst_idx = n /\
       fn_boundary fn (\u. Q u s) s /\
       step_inst fuel ctx (EL n bb.bb_instructions) s = OK s' ==>
       Q v s') /\
    (!bb inst v s.
       MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
       MEM v inst.inst_outputs /\
       (inst.inst_opcode = PHI \/ LENGTH inst.inst_outputs <> 1) ==>
       Q v s)
End

Definition boundary_state_def:
  boundary_state fn Q s <=>
    fn_reachable fn s.vs_current_bb /\
    fn_boundary fn (\u. IS_SOME (lookup_var u s) /\ Q u s) s
End

Theorem boundary_state_entry:
  fn_entry_state fn s ==> boundary_state fn Q s
Proof
  simp[fn_entry_state_def, boundary_state_def, fn_boundary_def,
       fn_reachable_def, boundary_pred_def] >>
  metis_tac[lookup_block_label, dom_pred_entry]
QED

Theorem strict_dominator_reads_exclude_output[local]:
  wf_function fn /\ ssa_form fn /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  fn_dominates fn db.bb_label bb.bb_label /\ db.bb_label <> bb.bb_label /\
  MEM w inst.inst_outputs ==>
  ~MEM w di.inst_outputs /\ ~def_available_at fn db (SOME di) w
Proof
  strip_tac >> conj_tac
  >- metis_tac[ssa_unique_output_block] >>
  CCONTR_TAC >> gvs[def_available_at_def] >>
  ‘def_bb = bb’ by metis_tac[ssa_unique_output_block] >>
  gvs[] >> metis_tac[fn_dominates_antisymmetric]
QED

Theorem earlier_reads_exclude_output[local]:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  i < j /\ j < LENGTH bb.bb_instructions /\
  MEM w (EL j bb.bb_instructions).inst_outputs ==>
  ~MEM w (EL i bb.bb_instructions).inst_outputs /\
  ~def_available_at fn bb (SOME (EL i bb.bb_instructions)) w
Proof
  strip_tac >>
  ‘fn_inst_ids_distinct fn’ by fs[wf_function_def] >>
  ‘i < LENGTH bb.bb_instructions’ by decide_tac >>
  ‘MEM (EL i bb.bb_instructions) bb.bb_instructions /\
   MEM (EL j bb.bb_instructions) bb.bb_instructions’ by simp[EL_MEM] >>
  conj_tac
  >- (strip_tac >>
      ‘i = j’ by metis_tac[ssa_unique_output_block, inst_ids_el_eq] >>
      decide_tac) >>
  CCONTR_TAC >> gvs[def_available_at_def] >>
  ‘def_bb = bb /\ def_inst = EL j bb.bb_instructions’
    by metis_tac[ssa_unique_output_block] >>
  gvs[] >>
  ‘i < LENGTH bb.bb_instructions’ by decide_tac >>
  ‘i' < LENGTH bb.bb_instructions’ by decide_tac >>
  ‘i' = j /\ j' = i’ by metis_tac[inst_ids_el_eq] >>
  decide_tac
QED

Theorem dom_facts_frame[local]:
  wf_function fn /\ ssa_form fn /\ fn_local_fact fn Q /\
  MEM bb fn.fn_blocks /\ s'.vs_labels = s.vs_labels /\
  (!w. (!inst. MEM inst bb.bb_instructions ==> ~MEM w inst.inst_outputs) ==>
       lookup_var w s' = lookup_var w s) /\
  dom_pred fn bb.bb_label (\v. IS_SOME (lookup_var v s) /\ Q v s) ==>
  dom_pred fn bb.bb_label (\v. IS_SOME (lookup_var v s') /\ Q v s')
Proof
  simp[dom_pred_def, fn_local_fact_def] >> rpt strip_tac >>
  ‘lookup_var v s' = lookup_var v s’ by
    metis_tac[strict_dominator_reads_exclude_output] >>
  ‘!u. def_available_at fn db (SOME di) u ==>
       lookup_var u s' = lookup_var u s’ by
    metis_tac[strict_dominator_reads_exclude_output] >>
  metis_tac[]
QED

Theorem boundary_state_phis:
  wf_function fn /\ wf_ssa fn /\ fn_local_fact fn Q /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn Q s /\ eval_phis s bb.bb_instructions = OK s' ==>
  boundary_state fn Q
    (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >>
  ‘s'.vs_current_bb = s.vs_current_bb’ by metis_tac[eval_phis_preserves_current_bb] >>
  ‘MEM bb fn.fn_blocks’ by metis_tac[lookup_block_MEM] >>
  ‘boundary_pred fn bb s.vs_inst_idx (\v. IS_SOME (lookup_var v s) /\ Q v s)’
    by fs[boundary_state_def, fn_boundary_def] >>
  fs[boundary_state_def, fn_boundary_def, boundary_pred_def, wf_ssa_def] >>
  conj_tac
  >- (irule dom_facts_frame >> simp[] >>
      qexists_tac ‘s’ >> simp[] >>
      conj_tac >- (rpt strip_tac >>
        ‘lookup_var w s' = lookup_var w s’
          by metis_tac[eval_phis_lookup_frame, phi_prefix_mem] >>
        fs[lookup_var_def]) >>
      metis_tac[eval_phis_preserves_labels]) >>
  simp[prefix_pred_def] >> rpt strip_tac
  >- (‘u IN FDOM s'.vs_vars’ by metis_tac[eval_phis_outputs_in_fdom_idx] >>
      simp[lookup_var_def, FLOOKUP_DEF]) >>
  fs[fn_local_fact_def] >>
  metis_tac[EL_MEM, phi_prefix_length_el_phi]
QED

Theorem prefix_facts_step[local]:
  wf_function fn /\ ssa_form fn /\ fn_local_fact fn Q /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  s'.vs_labels = s.vs_labels /\
  (!v. ~MEM v (EL n bb.bb_instructions).inst_outputs ==>
       lookup_var v s' = lookup_var v s) /\
  prefix_pred bb n (\v. IS_SOME (lookup_var v s) /\ Q v s) ==>
  prefix_pred bb n (\v. IS_SOME (lookup_var v s') /\ Q v s')
Proof
  simp[prefix_pred_def, fn_local_fact_def] >> rpt strip_tac >>
  ‘MEM (EL j bb.bb_instructions) bb.bb_instructions’ by simp[EL_MEM] >>
  ‘lookup_var v s' = lookup_var v s’ by metis_tac[earlier_reads_exclude_output] >>
  ‘!u. def_available_at fn bb (SOME (EL j bb.bb_instructions)) u ==>
       lookup_var u s' = lookup_var u s’ by metis_tac[earlier_reads_exclude_output] >>
  metis_tac[]
QED

Theorem boundary_state_single_output:
  wf_function fn /\ wf_ssa fn /\ fn_local_fact fn Q /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn Q s /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
  Q out (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx) ==>
  boundary_state fn Q (update_var out w s with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb`
    by metis_tac[lookup_block_MEM,lookup_block_label] >>
  fs[boundary_state_def,fn_boundary_def,boundary_pred_def,wf_ssa_def] >>
  conj_tac
  >- (qpat_assum `bb.bb_label = s.vs_current_bb` (ONCE_REWRITE_TAC o single o SYM) >>
      irule dom_facts_frame >> simp[] >> qexists_tac `s` >> simp[update_var_def] >>
      conj_tac
      >- (rpt strip_tac >> first_x_assum (qspec_then `EL s.vs_inst_idx bb.bb_instructions` mp_tac) >>
          simp[EL_MEM,lookup_var_def,FLOOKUP_UPDATE] >> metis_tac[]) >>
      first_x_assum (qspec_then `bb` mp_tac) >> simp[]) >>
  irule prefix_pred_suc >> simp[] >> conj_tac
  >- simp[lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
  irule (Q.INST [`fn` |-> `fn`, `s` |-> `s`] prefix_facts_step) >>
  simp[lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
  first_x_assum (qspec_then `bb` mp_tac) >> simp[lookup_var_def] >> strip_tac >> conj_tac >- (qexists_tac `fn` >> simp[]) >> qexists_tac `s` >> simp[]
QED

Theorem boundary_state_step:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_local_fact fn Q /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn Q s /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI /\
  ~is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode /\
  step_inst fuel ctx (EL s.vs_inst_idx bb.bb_instructions) s = OK s' ==>
  boundary_state fn Q (s' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  ‘s'.vs_current_bb = s.vs_current_bb’ by metis_tac[step_preserves_control_flow] >>
  ‘s'.vs_labels = s.vs_labels’ by metis_tac[step_inst_preserves_labels_always] >>
  ‘MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb’
    by metis_tac[lookup_block_MEM, lookup_block_label] >>
  qabbrev_tac ‘i = EL s.vs_inst_idx bb.bb_instructions’ >>
  ‘MEM i bb.bb_instructions’ by simp[Abbr‘i’, EL_MEM] >>
  ‘inst_wf i’ by metis_tac[fn_inst_wf_def] >>
  ‘!v. ~MEM v i.inst_outputs ==> lookup_var v s' = lookup_var v s’
    by metis_tac[step_preserves_non_output_vars] >>
  ‘fn_boundary fn (\v. Q v s) s’ by
    (fs[boundary_state_def, fn_boundary_avail] >> metis_tac[]) >>
  ‘!v. MEM v i.inst_outputs ==> Q v s'’
    by (fs[fn_local_fact_def, Abbr‘i’] >> metis_tac[]) >>
  ‘boundary_pred fn bb s.vs_inst_idx (\v. IS_SOME (lookup_var v s) /\ Q v s)’
    by fs[boundary_state_def, fn_boundary_def] >>
  fs[boundary_state_def, fn_boundary_def, boundary_pred_def, wf_ssa_def] >>
  conj_tac
  >- (qpat_assum ‘bb.bb_label = s.vs_current_bb’ (ONCE_REWRITE_TAC o single o SYM) >>
      irule dom_facts_frame >> simp[] >> qexists_tac ‘s’ >>
      simp[] >> fs[lookup_var_def] >> metis_tac[]) >>
  irule prefix_pred_suc >> simp[] >> conj_tac
  >- (rpt strip_tac
      >- (drule_all step_inst_fdom >> fs[lookup_var_def, FLOOKUP_DEF]) >>
      ‘!u. lookup_var u (s' with vs_inst_idx := SUC s.vs_inst_idx) = lookup_var u s'’
        by simp[lookup_var_def] >>
      fs[fn_local_fact_def] >>
      qpat_x_assum ‘!v st st' b inst. _ ==> (Q v st' <=> Q v st)’
        (qspecl_then [‘v’, ‘s'’, ‘s' with vs_inst_idx := SUC s.vs_inst_idx’,
                      ‘bb’, ‘i’] mp_tac) >>
      simp[]) >>
  irule prefix_facts_step >> simp[] >> conj_tac
  >- (qexists_tac ‘fn’ >> simp[]) >>
  qexists_tac ‘s’ >> fs[Abbr‘i’, lookup_var_def]
QED

Theorem boundary_state_jump[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn_local_fact fn Q /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn Q s /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode /\
  fn_cfg_edge fn s.vs_current_bb s'.vs_current_bb /\
  s'.vs_inst_idx = 0 /\ s'.vs_labels = s.vs_labels /\
  (!u. lookup_var u s' = lookup_var u s) ==>
  boundary_state fn Q s'
Proof
  strip_tac >>
  ‘MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb’
    by metis_tac[lookup_block_MEM, lookup_block_label] >>
  fs[boundary_state_def, fn_boundary_def] >>
  conj_tac >- metis_tac[fn_reachable_step] >>
  simp[boundary_pred_def] >> rpt strip_tac >>
  drule lookup_block_label >> strip_tac >>
  ‘dom_pred fn s'.vs_current_bb (\v. IS_SOME (lookup_var v s) /\ Q v s)’
    by (irule boundary_pred_exit >> simp[] >>
        qexistsl_tac [‘bb’, ‘s.vs_inst_idx’] >>
        fs[wf_function_def]) >>
  fs[dom_pred_def, fn_local_fact_def] >>
  metis_tac[]
QED

Theorem boundary_state_exec[local]:
  !fuel ctx bb s s'.
    wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_local_fact fn Q /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
    boundary_state fn Q s /\ exec_block fuel ctx bb s = OK s' ==>
    boundary_state fn Q s'
Proof
  rpt gen_tac >>
  measureInduct_on ‘LENGTH bb.bb_instructions - s.vs_inst_idx’ >>
  rpt strip_tac >>
  ‘MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb’
    by metis_tac[lookup_block_MEM, lookup_block_label] >>
  ‘bb_well_formed bb’ by fs[wf_function_def] >>
  ‘s'.vs_inst_idx = 0’ by metis_tac[exec_block_OK_inst_idx_0] >>
  qpat_x_assum ‘exec_block _ _ _ _ = _’ mp_tac >>
  simp[Once exec_block_def, get_instruction_def] >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac ‘i = EL s.vs_inst_idx bb.bb_instructions’ >>
  Cases_on ‘step_inst fuel ctx i s’ >> simp[] >>
  rename1 ‘step_inst fuel ctx i s = OK t’ >>
  Cases_on ‘is_terminator i.inst_opcode’ >> gvs[] >>
  strip_tac
  >- (gvs[AllCaseEqs()] >> irule boundary_state_jump >> simp[] >>
      qexistsl_tac [‘bb’, ‘s’] >> fs[Abbr‘i’] >>
      ‘EVERY inst_wf bb.bb_instructions’
        by metis_tac[EVERY_MEM, fn_inst_wf_def] >>
      metis_tac[sue_terminator_cfg_edge, step_terminator_preserves_vars,
                step_inst_preserves_labels_always]) >>
  ‘t.vs_current_bb = s.vs_current_bb’ by metis_tac[step_preserves_control_flow] >>
  ‘i.inst_opcode <> PHI’ by (fs[Abbr‘i’] >> metis_tac[sue_phi_suffix_nonphi]) >>
  ‘boundary_state fn Q (t with vs_inst_idx := SUC s.vs_inst_idx)’
    by (irule boundary_state_step >> simp[] >>
        qexistsl_tac [‘ctx’, ‘fuel’] >> simp[]) >>
  first_x_assum (qspec_then ‘SUC s.vs_inst_idx’ mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then ‘t with vs_inst_idx := SUC s.vs_inst_idx’ mp_tac) >>
  simp[]
QED

Theorem boundary_state_block:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_local_fact fn Q /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn Q s /\ run_block fuel ctx bb s = OK s' ==>
  boundary_state fn Q s'
Proof
  simp[Once run_block_def] >> strip_tac >>
  qspecl_then [‘s’, ‘bb.bb_instructions’] strip_assume_tac eval_phis_ok_or_error_defs >>
  gvs[] >>
  rename1 ‘eval_phis s bb.bb_instructions = OK t’ >>
  ‘t.vs_current_bb = s.vs_current_bb’ by metis_tac[eval_phis_preserves_current_bb] >>
  irule boundary_state_exec >> simp[] >>
  qexistsl_tac [‘bb’, ‘ctx’, ‘fuel’, ‘t with vs_inst_idx := phi_prefix_length bb.bb_instructions’] >>
  simp[] >> metis_tac[boundary_state_phis]
QED
