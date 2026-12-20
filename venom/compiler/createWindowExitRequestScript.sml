Theory createWindowExitRequest
Ancestors
  dftGasInvObservationSetup[qualified,ignore_grammar]
  o1ContractCfgNormCursors o1ContractCfgNormJointCursors o1ContractCfgNorm
  cfgNormSupplySim venomExecProofs venomInst venomState venomWf list pair option
  createHaltRunPin createHaltRun createHaltDefs stateEquiv venomInstProofs1
  venomExecSemantics venomEffects pred_set arithmetic
  stateFrame venomCallOracleDefs words
  o1PassContract o1RequestContract frameJointTransition
  dftCreateWalkReference dftCrossedCreateFields dftGasAheadDefs
  dftGasInvTraceOrder dftGasInvPairedHistory dftGasInvPairedPrefix
  dftGasInvReachAvailability dftGasInvMemoryObservation dftGasInvReachSlice
  dftGasInvFlexibleTrace dftGasOracleDefs dftGasToListReachBoundary
  dftGasInvCreateCrossing requestCutEventAbort dftContractGas
  dftCreateHaltSchedule dftStructural dftWf dftRunRel dftScheduleOrder dftCorrectness dftDefs
  contextCodegenRel unitShapeDefs venomExecProps extCallOracle rich_list sorting

Triviality cfg_cursors_create_slot:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
  !bb j.
    lookup_block (SND (FST (LAST cells))).vs_current_bb
      (FST (SND (LAST rounds))).fn_blocks = SOME bb /\
    j < LENGTH bb.bb_instructions /\
    MEM (EL j bb.bb_instructions).inst_opcode [CREATE; CREATE2] ==>
    ?src.
      lookup_block (SND (FST (HD cells))).vs_current_bb
        (FST (SND (HD rounds))).fn_blocks = SOME src /\
      (SND (FST (HD cells))).vs_current_bb =
        (SND (FST (LAST cells))).vs_current_bb /\
      (SND (FST (HD cells))).vs_inst_idx =
        (SND (FST (LAST cells))).vs_inst_idx /\
      j < LENGTH src.bb_instructions /\
      EL j src.bb_instructions = EL j bb.bb_instructions
Proof
  ho_match_mp_tac cfg_norm_cursors_ind >>
  pure_rewrite_tac [HD, LAST_CONS, FST, SND, NOT_CONS_NIL] >>
  rpt strip_tac
  >- metis_tac[]
  >- suspend "body"
  >> suspend "split"
QED

Resume cfg_cursors_create_slot[body]:
  first_x_assum drule_all >> strip_tac >>
  rename1 ‘MEM (supply_block_image pred target split repls src_block) next_fn.fn_blocks’ >>
  rename1 ‘lookup_block v.vs_current_bb next_fn.fn_blocks = SOME image’ >>
  ‘wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s’ by
    fs[supply_norm_inv_def] >>
  ‘~MEM split.bb_label (fn_labels fn)’ by metis_tac[supply_split_label_not_old] >>
  ‘split.bb_label <> src_block.bb_label’ by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  ‘lookup_block src_block.bb_label fn.fn_blocks = SOME src_block’ by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  ‘image = supply_block_image pred target split repls src_block’ by
    (drule_all insert_split_supply_image_lookup >>
     disch_then (fn image_lookup =>
       qpat_assum ‘v.vs_current_bb = src_block.bb_label’ (fn same_label =>
         qpat_assum ‘lookup_block v.vs_current_bb _ = SOME image’
           (mp_tac o PURE_REWRITE_RULE [same_label, image_lookup]))) >>
     simp[]) >>
  ‘j < LENGTH src_block.bb_instructions’ by
    (qpat_assum ‘image = _’ (fn image_eq =>
       qpat_assum ‘j < LENGTH image.bb_instructions’
         (ACCEPT_TAC o PURE_REWRITE_RULE [image_eq, supply_block_image_length]))) >>
  ‘EL j image.bb_instructions = EL j src_block.bb_instructions’ by
    (qpat_assum ‘image = _’ SUBST1_TAC >>
     ‘(EL j src_block.bb_instructions).inst_opcode =
      (EL j image.bb_instructions).inst_opcode’ by
       (qpat_assum ‘image = _’ SUBST1_TAC >>
        metis_tac[supply_block_image_index]) >>
     ‘MEM (EL j src_block.bb_instructions).inst_opcode [CREATE; CREATE2]’ by
       metis_tac[] >>
     pop_assum (strip_assume_tac o REWRITE_RULE [MEM]) >>
     asm_simp_tac (srw_ss()) [supply_block_image_body_index, is_terminator_def]) >>
  qexists_tac ‘src_block’ >> rpt conj_tac
  >- (qpat_assum ‘a.vs_current_bb = src_block.bb_label’
        (fn th => PURE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC)
  >- metis_tac[]
  >- metis_tac[]
  >- first_assum ACCEPT_TAC
  >> metis_tac[]
QED

Resume cfg_cursors_create_slot[split]:
  first_x_assum drule_all >> strip_tac >>
  rename1 ‘lookup_block v.vs_current_bb next_fn.fn_blocks = SOME image’ >>
  ‘ir_supply_covers_fn s fn /\ ir_supply_inst_ok s’ by fs[supply_norm_inv_def] >>
  ‘~MEM split.bb_label (fn_labels fn)’ by metis_tac[supply_split_label_not_old] >>
  ‘lookup_block split.bb_label next_fn.fn_blocks = SOME split’ by
    (irule insert_split_supply_split_lookup >> fs[fn_labels_def] >> metis_tac[]) >>
  ‘image = split’ by metis_tac[optionTheory.SOME_11] >>
  ‘j < LENGTH split.bb_instructions’ by metis_tac[] >>
  ‘MEM (EL j split.bb_instructions).inst_opcode [CREATE; CREATE2]’ by
    metis_tac[] >>
  drule_all_then (DISJ_CASES_THEN strip_assume_tac) supply_split_index_shape >>
  qpat_assum ‘(EL j split.bb_instructions).inst_opcode = _’ (fn opc =>
    qpat_assum ‘MEM (EL j split.bb_instructions).inst_opcode _’
      (CONTR_TAC o SIMP_RULE (srw_ss()) [opc, MEM]))
QED

Finalise cfg_cursors_create_slot[local]

Triviality supply_window_back:
  wf_function fn /\ MEM bb fn.fn_blocks /\ EVERY inst_wf bt.bb_instructions /\
  bt = supply_block_image pred target split repls bb /\
  (!i a b. a.vs_inst_idx = j /\ b.vs_inst_idx = j /\
    get_instruction bb j = SOME i /\ supply_state_agree fn a b /\
    M fn' i b ==> P fn i a) /\
  supply_state_agree fn s t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  create_halt_run M fn' bt j tv t ==>
  create_halt_run (\f i a. a.vs_inst_idx = j ==> P f i a) fn bb j {} s
Proof
  map_every qid_spec_tac [`s`, `tv`] >>
  measureInduct_on `LENGTH bt.bb_instructions - t.vs_inst_idx` >>
  rpt strip_tac >>
  drule_then (qx_choose_then `i` assume_tac) pin_run_fetch >>
  `t.vs_inst_idx < LENGTH bt.bb_instructions /\
   i = EL t.vs_inst_idx bt.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by metis_tac[supply_block_image_length] >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = i.inst_opcode` by
    metis_tac[supply_block_image_index] >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `i.inst_opcode <> PHI` by metis_tac[supply_body_non_phi] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    (Cases_on `t.vs_inst_idx = j` >-
      (drule_all pin_run_terminal >> simp[MEM] >> strip_tac >> fs[is_terminator_def]) >>
     Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >-
      fs[MEM, is_terminator_def] >>
     drule_all pin_run_plain >> strip_tac >>
     drule_all halt_step_ok >> strip_tac >>
     conj_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> fs[step_inst_base_opcode_eqs]) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    (simp[get_instruction_def] >>
     metis_tac[supply_block_image_body_index]) >>
  qpat_x_assum `i = EL _ _` kall_tac >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars fn)` by
    (`MEM i bb.bb_instructions` by
       (qpat_assum `get_instruction bb s.vs_inst_idx = SOME i`
          (SUBST1_TAC o SYM o SIMP_RULE bool_ss
            [get_instruction_def, optionTheory.SOME_11,
             ASSUME ``s.vs_inst_idx < LENGTH bb.bb_instructions``]) >>
        irule EL_MEM >> first_assum ACCEPT_TAC) >>
     rpt strip_tac >> irule supply_operand_in_fn >> qexistsl [`bb`, `i`] >>
     asm_rewrite_tac[]) >>
  `lift_result
      (\a b. supply_state_agree fn a b /\
        a.vs_current_bb = b.vs_current_bb /\ a.vs_inst_idx = b.vs_inst_idx)
      (supply_state_agree fn) (supply_state_agree fn)
      (step_inst_base i s) (step_inst_base i t)` by
    (mp_tac (Q.INST [`inst` |-> `i`, `st` |-> `s`, `st'` |-> `t`]
      supply_step_nonterm) >>
     simp[step_inst_non_invoke]) >>
  `!b a ts. b.vs_inst_idx = SUC t.vs_inst_idx /\
     a.vs_inst_idx = b.vs_inst_idx /\ a.vs_current_bb = b.vs_current_bb /\
     supply_state_agree fn a b /\ create_halt_run M fn' bt j ts b ==>
     create_halt_run (\f i a. a.vs_inst_idx = j ==> P f i a) fn bb j {} a` by
    (rpt strip_tac >>
     qpat_x_assum `!n:num. _` (qspec_then `b.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `b` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`ts`, `a`] mp_tac) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, decide_tac,
         qpat_assum `bt = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC]) >>
     simp[]) >>
  qpat_x_assum `!n:num. _` kall_tac >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  asm_simp_tac bool_ss [optionTheory.option_case_def, LET_THM, NOT_IN_EMPTY] >>
  Cases_on `t.vs_inst_idx = j` >- suspend "terminal" >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >- suspend "assert" >>
  suspend "step"
QED

Resume supply_window_back[terminal]:
  drule_all pin_run_terminal >> strip_tac >>
  `P fn i s` by metis_tac[] >>
  qpat_x_assum `block_step _ _ = (Abort _ _,T)` mp_tac >>
  simp[block_step_def] >>
  Cases_on `step_inst_base i t` >>
  Cases_on `step_inst_base i s` >>
  fs[lift_result_def, block_step_def]
QED

Resume supply_window_back[assert]:
  `create_halt_run M fn' bt j tv (next_inst t)` by metis_tac[pin_run_assert] >>
  `create_halt_run (\f i a. a.vs_inst_idx = j ==> P f i a) fn bb j {} (next_inst s)` by
    (first_x_assum (qspecl_then [`next_inst t`, `next_inst s`, `tv`] mp_tac) >>
     simp[next_inst_def, supply_state_agree_inst_idx, ADD1]) >>
  qpat_x_assum `create_halt_run M fn' bt j tv t`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  simp[block_step_def] >>
  Cases_on `step_inst_base i t` >>
  Cases_on `step_inst_base i s` >>
  fs[lift_result_def]
QED

Resume supply_window_back[step]:
  drule_all pin_run_plain >> strip_tac >>
  drule_all halt_step_ok >> strip_tac >>
  rename1 `step_inst_base i t = OK t'` >>
  `?s'. step_inst_base i s = OK s' /\ supply_state_agree fn s' t' /\
     s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_inst_idx = t'.vs_inst_idx` by
    (Cases_on `step_inst_base i s` >> fs[lift_result_def]) >>
  `create_halt_run (\f i a. a.vs_inst_idx = j ==> P f i a) fn bb j {} (next_inst s')` by
    (qpat_x_assum `u = next_inst t'` SUBST_ALL_TAC >>
     `t'.vs_inst_idx = t.vs_inst_idx` by metis_tac[step_inst_base_preserves_inst_idx] >>
     first_x_assum (qspecl_then [`next_inst t'`, `next_inst s'`, `ts`] mp_tac) >>
     impl_tac >- (rpt conj_tac >>
       FIRST [first_assum ACCEPT_TAC, simp[next_inst_def, supply_state_agree_inst_idx, ADD1]]) >>
     disch_then ACCEPT_TAC) >>
  `block_step bb s = (OK (next_inst s'),F)` by simp[block_step_def] >>
  simp[]
QED

Finalise supply_window_back[local]

Triviality window_reaches_index:
  EVERY inst_wf bb.bb_instructions /\ create_halt_run M fn bb j tv s /\
  s.vs_inst_idx <= n /\ n <= j ==>
  ?u ts. create_halt_run M fn bb j ts u /\ u.vs_inst_idx = n
Proof
  qid_spec_tac `tv` >> measureInduct_on `n - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `s.vs_inst_idx = n` >- metis_tac[] >>
  drule_then (qx_choose_then `i` assume_tac) pin_run_fetch >>
  `s.vs_inst_idx <> j` by decide_tac >>
  `?a as'. a.vs_inst_idx = SUC s.vs_inst_idx /\ create_halt_run M fn bb j as' a` by
    (Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >-
       (drule_all_then assume_tac pin_run_assert >>
        qexistsl [`next_inst s`, `tv`] >> simp[next_inst_def]) >>
     drule_all pin_run_plain >> strip_tac >> metis_tac[block_step_increments_idx]) >>
  first_x_assum (qspec_then `a.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `a` mp_tac) >>
  simp[] >> disch_then (qspec_then `as'` mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  simp[]
QED

Triviality supply_create_fields:
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ inst_wf i /\
  supply_state_agree fn a b /\ MEM i.inst_opcode [CREATE; CREATE2] ==>
  a.vs_requests = b.vs_requests /\ a.vs_gas_readings = b.vs_gas_readings /\
  (!n. n < LENGTH i.inst_operands ==>
       eval_operand (EL n i.inst_operands) a = eval_operand (EL n i.inst_operands) b) /\
  !value off sz salt. venom_create_request a value off sz salt =
                       venom_create_request b value off sz salt
Proof
  strip_tac >>
  qpat_assum `supply_state_agree fn a b`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [execution_frame_def, venom_state_component_equality] o
      cj 1 o REWRITE_RULE [supply_state_agree_def]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op a = eval_operand op b` by
    (Cases >> simp[eval_operand_def] >>
     rpt strip_tac >> irule supply_state_agree_lookup >> qexists_tac `fn` >>
     simp[] >> metis_tac[supply_operand_in_fn]) >>
  simp[EL_MEM] >> rpt gen_tac >>
  irule venom_create_request_eq_from_slice >> simp[read_memory_def]
QED

Overload clip_window[local] =
  ``\k pad s. s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                      vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>``

Triviality supply_agree_clip_window:
  supply_state_agree fn a b ==> supply_state_agree fn (clip_window k pad a) (clip_window k pad b)
Proof
  simp[supply_state_agree_def, execution_frame_def, lookup_var_def,
       venom_state_component_equality]
QED

Triviality cfg_cursors_window_back:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
  !bb M pinned.
    lookup_block (SND (FST (LAST cells))).vs_current_bb
      (FST (SND (LAST rounds))).fn_blocks = SOME bb /\
    j < LENGTH bb.bb_instructions /\
    MEM (EL j bb.bb_instructions).inst_opcode [CREATE; CREATE2] /\
    (!fn bb i a b. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ inst_wf i /\
       supply_state_agree fn a b /\ MEM i.inst_opcode [CREATE; CREATE2] /\
       pinned i b ==> pinned i a) /\
    create_halt_run (\fn i st. M fn i st /\ (st.vs_inst_idx = j ==> pinned i st))
      (FST (SND (LAST rounds))) bb j {}
      (clip_window k pad (SND (FST (LAST cells)))) ==>
    ?src. lookup_block (SND (FST (HD cells))).vs_current_bb
      (FST (SND (HD rounds))).fn_blocks = SOME src /\
      create_halt_run (\fn i st. st.vs_inst_idx = j ==> pinned i st)
        (FST (SND (HD rounds))) src j {} (clip_window k pad (SND (FST (HD cells))))
Proof
  ho_match_mp_tac cfg_norm_cursors_strongind >>
  pure_rewrite_tac [HD, LAST_CONS, FST, SND, NOT_CONS_NIL] >>
  rpt (conj_tac ORELSE gen_tac ORELSE disch_then (map_every assume_tac o CONJUNCTS))
  >- suspend "final"
  >- suspend "body"
  >> suspend "split"
QED

Resume cfg_cursors_window_back[final]:
  rename1 `lookup_block a.vs_current_bb fn.fn_blocks = SOME bb` >>
  `EVERY inst_wf bb.bb_instructions` by
    (drule_then assume_tac lookup_block_MEM >>
     fs[supply_norm_inv_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  qexists_tac `bb` >> asm_rewrite_tac[] >>
  irule create_halt_run_mono >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`\fn i st. M fn i st /\ (st.vs_inst_idx = j ==> pinned i st)`, `{}:string set`] >>
  simp[]
QED

Resume cfg_cursors_window_back[body]:
  first_x_assum drule_all >> strip_tac >>
  rename1 `MEM (supply_block_image pred target split repls src_block) next_fn.fn_blocks` >>
  rename1 `lookup_block v.vs_current_bb next_fn.fn_blocks = SOME image` >>
  `wf_function fn /\ fn_inst_wf fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s` by
    fs[supply_norm_inv_def] >>
  `fn_inst_wf next_fn` by
    (drule cfg_norm_cursors_head >> simp[supply_norm_inv_def]) >>
  `EVERY inst_wf image.bb_instructions` by
    (drule_then assume_tac lookup_block_MEM >> fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `~MEM split.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  `split.bb_label <> src_block.bb_label` by (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `lookup_block src_block.bb_label fn.fn_blocks = SOME src_block` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `image = supply_block_image pred target split repls src_block` by
    (drule_all insert_split_supply_image_lookup >> metis_tac[optionTheory.SOME_11]) >>
  `j < LENGTH image.bb_instructions /\ MEM (EL j image.bb_instructions).inst_opcode [CREATE; CREATE2]` by
    (drule_all_then (qx_choose_then `mapped` strip_assume_tac) cfg_cursors_create_slot >>
     `lookup_block v.vs_current_bb next_fn.fn_blocks = SOME mapped` by
       qpat_assum `lookup_block _ _ = SOME mapped`
         (ACCEPT_TAC o PURE_REWRITE_RULE [HD, FST, SND]) >>
     `mapped = image` by metis_tac[optionTheory.SOME_11] >>
     metis_tac[]) >>
  `j < LENGTH src_block.bb_instructions /\
   MEM (EL j src_block.bb_instructions).inst_opcode [CREATE; CREATE2]` by
    metis_tac[supply_block_image_length, supply_block_image_index] >>
  qexists_tac `src_block` >>
  conj_tac >- metis_tac[] >>
  mp_tac (Q.INST [`s` |-> `clip_window k pad a`, `t` |-> `clip_window k pad v`,
         `bb` |-> `src_block`, `bt` |-> `image`, `fn'` |-> `next_fn`,
         `M` |-> `\(f:ir_function) i st. st.vs_inst_idx = j ==> pinned i st`,
         `P` |-> `\(f:ir_function) i st. pinned i st`, `tv` |-> `{}:string set`]
       (INST_TYPE [alpha |-> ``:ir_function``] supply_window_back)) >>
  BETA_TAC >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     simp[supply_agree_clip_window] >>
     map_every qx_gen_tac [`i`, `pre`, `post`] >> strip_tac >>
     `i = EL j src_block.bb_instructions` by fs[get_instruction_def] >>
     `MEM i src_block.bb_instructions` by
       (pop_assum SUBST1_TAC >> irule EL_MEM >> first_assum ACCEPT_TAC) >>
     `inst_wf i` by
       (qpat_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
        disch_then irule >> metis_tac[]) >>
     qpat_x_assum `!fn bb i a b. _`
       (qspecl_then [`fn`, `src_block`, `i`, `pre`, `post`] mp_tac) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  simp[]
QED

Resume cfg_cursors_window_back[split]:
  drule_all cfg_cursors_create_slot >> simp[] >> strip_tac >>
  rename1 `lookup_block split.bb_label next_fn.fn_blocks = SOME image` >>
  `ir_supply_covers_fn s fn /\ ir_supply_inst_ok s` by fs[supply_norm_inv_def] >>
  `~MEM split.bb_label (fn_labels fn)` by metis_tac[supply_split_label_not_old] >>
  `lookup_block split.bb_label next_fn.fn_blocks = SOME split` by
    (irule insert_split_supply_split_lookup >> fs[fn_labels_def] >> metis_tac[]) >>
  `image = split` by metis_tac[optionTheory.SOME_11] >>
  `j < LENGTH split.bb_instructions /\
   MEM (EL j split.bb_instructions).inst_opcode [CREATE; CREATE2]` by metis_tac[] >>
  drule_all_then (DISJ_CASES_THEN strip_assume_tac) supply_split_index_shape >>
  qpat_assum `(EL j split.bb_instructions).inst_opcode = _` (fn opc =>
    qpat_assum `MEM (EL j split.bb_instructions).inst_opcode _`
      (CONTR_TAC o SIMP_RULE (srw_ss()) [opc, MEM]))
QED

Finalise cfg_cursors_window_back[local]

Triviality cfg_window_back:
  cfg_norm_joint_cursors C8 C9 packet
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb /\
  create_halt_run (\fn i st. M fn i st /\ (st.vs_inst_idx = j ==> pinned i st))
    fn9 bb j {} (clip_window k pad s9) /\
  (!fn bb i a b. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ inst_wf i /\
       supply_state_agree fn a b /\ MEM i.inst_opcode [CREATE; CREATE2] /\
       pinned i b ==> pinned i a) ==>
  ?bb8. lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8 /\
    EVERY inst_wf bb8.bb_instructions /\
    s8.vs_inst_idx <= j /\ j < LENGTH bb8.bb_instructions /\
    EL j bb8.bb_instructions = EL j bb.bb_instructions /\
    MEM (EL j bb8.bb_instructions).inst_opcode [CREATE; CREATE2] /\
    create_halt_run (\fn i st. st.vs_inst_idx = j ==> pinned i st)
      fn8 bb8 j {} (clip_window k pad s8)
Proof
  PairCases_on `packet` >> simp[cfg_norm_joint_cursors_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `EVERY _ packet0` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[] >> strip_tac >>
  qpat_x_assum `?pending. HD packet2 = _` strip_assume_tac >>
  `EVERY inst_wf bb.bb_instructions` by
    (drule cfg_norm_cursors_last >> simp[] >> strip_tac >>
     `MEM bb fn9.fn_blocks` by metis_tac[lookup_block_MEM] >>
     fs[supply_norm_inv_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `s9.vs_inst_idx <= j` by
    (drule createHaltRunTheory.create_halt_run_index_le >> simp[]) >>
  `j < LENGTH bb.bb_instructions /\ MEM (EL j bb.bb_instructions).inst_opcode [CREATE; CREATE2]` by
    (mp_tac (Q.INST [`n` |-> `j:num`, `fn` |-> `fn9:ir_function`,
         `s` |-> `clip_window k pad s9`, `tv` |-> `{}:string set`,
         `M` |-> `\fn i st. M fn i st /\ (st.vs_inst_idx = j ==> pinned i st)`]
       (INST_TYPE [alpha |-> ``:ir_function``] window_reaches_index)) >>
     simp[] >> disch_then (qx_choosel_then [`u`, `ts`] strip_assume_tac) >>
     drule_at_then (Pat `create_halt_run _ _ _ _ ts u`) strip_assume_tac pin_run_fetch >>
     drule_all pin_run_terminal >> fs[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  drule cfg_cursors_create_slot >>
  disch_then (qspecl_then [`bb`, `j`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8` >>
  `EVERY inst_wf bb8.bb_instructions` by
    (`MEM bb8 fn8.fn_blocks` by metis_tac[lookup_block_MEM] >>
     fs[supply_norm_inv_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  drule cfg_cursors_window_back >>
  disch_then (qspecl_then [`pad`, `k`, `j`, `bb`, `M`, `pinned`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  qpat_assum `HD packet1 = _` (fn src =>
    qpat_assum `HD packet2 = _` (fn head =>
      disch_then (qx_choose_then `mapped` (strip_assume_tac o
        PURE_REWRITE_RULE [src, head, FST, SND])))) >>
  `mapped = bb8` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  qexists_tac `bb8` >>
  fs[MEM]
QED

Triviality window_recorded_create:
  MEM y.inst_opcode [CREATE; CREATE2] /\ ev_step orc p d fuel C y s = OK u /\
  eval_operand (EL 0 y.inst_operands) s = SOME value /\
  eval_operand (EL 1 y.inst_operands) s = SOME off /\
  eval_operand (EL 2 y.inst_operands) s = SOME sz ==>
  u.vs_requests = s.vs_requests ++ [venom_create_request s value off sz
    (if y.inst_opcode = CREATE then NONE else eval_operand (EL 3 y.inst_operands) s)]
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[ev_step_def, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  gvs[exec_create_def, AllCaseEqs(), update_var_def, consume_create_outcome_eq,
      record_request_def]
QED

Overload create_fields[local] =
  ``\i st value off sz. venom_create_request st value off sz
     (if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) st)``

Overload window_fields[local] =
  ``\RQ SZ rq RD i st. st.vs_requests = RQ /\
    eval_operand (EL 2 i.inst_operands) st = SOME SZ /\ st.vs_gas_readings = RD /\
    ?value off. eval_operand (EL 0 i.inst_operands) st = SOME value /\
      eval_operand (EL 1 i.inst_operands) st = SOME off /\
      venom_create_request st value off SZ
        (if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) st) = rq``

Triviality supply_window_fields:
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ inst_wf i /\
  supply_state_agree fn a b /\ MEM i.inst_opcode [CREATE; CREATE2] /\
  window_fields RQ SZ rq RD i b ==>
  window_fields RQ SZ rq RD i a
Proof
  BETA_TAC >> strip_tac >> drule_all_then strip_assume_tac supply_create_fields >>
  `2 < LENGTH i.inst_operands /\
   (i.inst_opcode <> CREATE ==> 3 < LENGTH i.inst_operands)` by
     (Cases_on `i.inst_opcode` >> gvs[MEM, inst_wf_def]) >>
  `eval_operand (EL 0 i.inst_operands) a = eval_operand (EL 0 i.inst_operands) b /\
   eval_operand (EL 1 i.inst_operands) a = eval_operand (EL 1 i.inst_operands) b /\
   eval_operand (EL 2 i.inst_operands) a = eval_operand (EL 2 i.inst_operands) b` by
    (rpt conj_tac >> first_x_assum irule >> decide_tac) >>
  `(if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) a) =
   (if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) b)` by
    (Cases_on `i.inst_opcode = CREATE` >> simp[]) >>
  BETA_TAC >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >> qexistsl [`value`, `off`] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >> qpat_x_assum `create_fields i b value off SZ = rq` (mp_tac o BETA_RULE) >>
  Cases_on `i.inst_opcode = CREATE` >> simp[]
QED

Triviality create_slot_recording_order:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  bb.bb_instructions = ps ++ (pre ++ obs::post) /\
  get_instruction bb n = SOME obs /\
  get_instruction bb m = SOME y /\ m < n /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\ ~is_pseudo y.inst_opcode ==>
  ?before after. pre = before ++ y::after /\ m = LENGTH ps + LENGTH before
Proof
  strip_tac >>
  `get_instruction bb (LENGTH ps + LENGTH pre) = SOME obs` by
    simp[get_instruction_def, EL_APPEND_EQN] >>
  `n = LENGTH ps + LENGTH pre` by
    (qpat_x_assum `bb.bb_instructions = _` kall_tac >>
     mp_tac (Q.SPECL [`n`, `LENGTH (ps:instruction list) + LENGTH (pre:instruction list)`]
      (Q.ISPEC `MAP (\i:instruction. i.inst_id) bb.bb_instructions` ALL_DISTINCT_EL_IMP)) >>
     gvs[get_instruction_def, AllCaseEqs(), EL_MAP]) >>
  `LENGTH ps <= m` by
    (CCONTR_TAC >>
     `m < LENGTH ps` by decide_tac >>
     `y = EL m ps` by
       (qpat_x_assum `get_instruction bb m = SOME y` mp_tac >>
        simp[get_instruction_def, EL_APPEND_EQN] >> decide_tac) >>
     qpat_x_assum `EVERY _ ps` (qspec_then `m` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     fs[]) >>
  qabbrev_tac `idx = m - LENGTH ps` >>
  `idx < LENGTH pre /\ LENGTH ps + idx = m` by (fs[Abbr `idx`] >> decide_tac) >>
  `EL idx pre = y` by
    (qpat_x_assum `get_instruction bb m = SOME y` mp_tac >>
     simp[get_instruction_def, EL_APPEND_EQN, Abbr `idx`] >> decide_tac) >>
  qexistsl [`TAKE idx pre`, `DROP (SUC idx) pre`] >>
  conj_tac >-
    (qpat_assum `EL idx pre = y` (SUBST1_TAC o SYM) >>
     metis_tac[DROP_EL_CONS, TAKE_DROP, ADD1]) >>
  simp[LENGTH_TAKE_EQ]
QED

Theorem window_exit_request_agrees:
  !D rp view C7 C8 C9 orc vs0 p d fn7 bb7 y sy u7 m k packet
   stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8
   stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9 M bb j pad RQ SZ rq RD.
    dead_wf D /\
    LIST_REL (\f g. g = dft_fn f) C7.ctx_functions C8.ctx_functions /\
    LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
    C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
    ctx_labels_bound C7 vs0.vs_labels /\ o1_initial_state_ok vs0 /\
    vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
    ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
    cfg_norm_joint_cursors C8 C9 packet
      (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
    ev_reachable orc vs0 C8 p d fn8 inst8
      (s8 with vs_gas_readings := vs0.vs_gas_readings) /\
    inv_memory_observation inst8.inst_opcode /\
    fn8 = dft_fn fn7 /\
    ev_reachable orc vs0 C7 p d fn7 y sy /\
    sy.vs_current_bb = s8.vs_current_bb /\
    lookup_block sy.vs_current_bb fn7.fn_blocks = SOME bb7 /\
    get_instruction bb7 (SUC sy.vs_inst_idx + m) = SOME inst8 /\
    MEM y.inst_opcode [CREATE; CREATE2] /\
    LENGTH sy.vs_requests = k /\ ev_step orc p d 0 C7 y sy = OK u7 /\
    k < LENGTH u7.vs_requests /\
    LENGTH s9.vs_requests <= k /\
    lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb /\
    j < LENGTH bb.bb_instructions /\ (EL j bb.bb_instructions).inst_id = y.inst_id /\
    create_halt_run (\fn (i:instruction) st.
        M fn i st /\
        (st.vs_inst_idx = j ==>
         st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
         st.vs_gas_readings = RD /\
         ?value off.
           eval_operand (EL 0 i.inst_operands) st = SOME value /\
           eval_operand (EL 1 i.inst_operands) st = SOME off /\
           venom_create_request st value off SZ
             (if i.inst_opcode = CREATE then NONE
              else eval_operand (EL 3 i.inst_operands) st) = rq))
      fn9 bb j {}
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>) /\
    gas_ahead_agree_upto orc p d fn8
      (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)
      (k - LENGTH s8.vs_requests) ==>
    LENGTH RQ = k /\ request_agree_except D (EL k u7.vs_requests) rq
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "cfg"
QED

Resume window_exit_request_agrees[cfg]:
  mp_tac (Q.INST [`pinned` |-> `window_fields RQ SZ rq RD`] cfg_window_back) >>
  impl_tac >-
    (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     map_every qx_gen_tac [`src_fn`, `src_bb`, `i`, `src`, `dst`] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     irule supply_window_fields >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl [`dst`, `src_bb`, `src_fn`] >>
     asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `bb8` strip_assume_tac) >>
  qabbrev_tac `a = clip_window k pad s8` >>
  qabbrev_tac `tOracle = s8 with vs_gas_readings := vs0.vs_gas_readings` >>
  `ev_reachable orc vs0 C8 p d fn8 inst8 tOracle /\
   tOracle.vs_current_bb = s8.vs_current_bb /\ tOracle.vs_inst_idx = s8.vs_inst_idx` by
    simp[Abbr `tOracle`] >>
  `create_halt_run (\fn i st. st.vs_inst_idx = j ==> window_fields RQ SZ rq RD i st)
     fn8 bb8 j {} a` by
    (qpat_x_assum `create_halt_run _ fn8 bb8 j {} _` (mp_tac o BETA_RULE) >>
     simp[Abbr `a`]) >>
  `(EL j bb8.bb_instructions).inst_id = y.inst_id` by metis_tac[] >>
  suspend "walk"
QED

Resume window_exit_request_agrees[walk]:
  qabbrev_tac `pinned = \(fn:ir_function) i st. st.vs_inst_idx = j ==> window_fields RQ SZ rq RD i st` >>
  qpat_assum `EVERY inst_wf bb8.bb_instructions` (fn wf =>
    qpat_assum `create_halt_run pinned fn8 bb8 j {} a` (fn run =>
      mp_tac (MATCH_MP create_halt_run_pin (CONJ wf run)))) >>
  disch_then (qx_choosel_then [`qs`, `sz`, `req`, `reads`] strip_assume_tac) >>
  `qs = RQ /\ sz = SZ /\ req = rq /\ reads = RD` by
    (mp_tac (SIMP_RULE bool_ss [] (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.INST [`M1` |-> `pinned`, `M2` |-> `\(fn:ir_function) (i:instruction) (st:venom_state). T`,
       `j` |-> `j:num`, `rq1` |-> `qs`, `sz1` |-> `sz`, `req1` |-> `req`, `rd1` |-> `reads`,
       `rq2` |-> `RQ`, `sz2` |-> `SZ`, `req2` |-> `rq`, `rd2` |-> `RD`,
       `bb` |-> `bb8`, `fn` |-> `fn8`, `s` |-> `a`, `t` |-> `a`,
       `tv1` |-> `{}:string set`, `tv2` |-> `{}:string set`] (INST_TYPE [alpha |-> ``:ir_function``] pin_runs_agree)))) >>
     impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        FIRST [qpat_assum `create_halt_run pinned fn8 bb8 j {} a`
          (fn run => qpat_assum `Abbrev (pinned = _)` (fn th =>
             ACCEPT_TAC (REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th] run))),
          REFL_TAC, simp[]]) >>
     simp[]) >>
  `a.vs_inst_idx = s8.vs_inst_idx /\
   a.vs_current_bb = s8.vs_current_bb /\
   LENGTH a.vs_outcomes <= k - LENGTH s8.vs_requests` by
    simp[Abbr `a`, LENGTH_TAKE_EQ] >>
  `lookup_block a.vs_current_bb fn8.fn_blocks = SOME bb8 /\
   a.vs_inst_idx <= j` by metis_tac[] >>
  `gas_ahead_agree_upto orc p d fn8 a (k - LENGTH s8.vs_requests)` by
    simp[Abbr `a`] >>
  mp_tac (Q.INST [`a` |-> `a:venom_state`, `bb` |-> `bb8`, `fn` |-> `fn8`,
    `jy` |-> `j:num`, `n` |-> `k - LENGTH s8.vs_requests`,
    `tv` |-> `{}:string set`, `idx` |-> `s8.vs_inst_idx`,
    `M` |-> `\fn i st. pinned fn i st /\ (st.vs_inst_idx = j ==> window_fields qs sz req reads i st)`,
    `tail` |-> `DROP (k - LENGTH s8.vs_requests) s8.vs_outcomes`,
    `gs` |-> `vs0.vs_gas_readings`, `C` |-> `C7:venom_context`] walk_reference_prefix) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  disch_then (qx_choosel_then [`ry`, `z`, `zs`, `extra`] strip_assume_tac) >>
  suspend "oracle"
QED

Resume window_exit_request_agrees[oracle]:
  `(a with <|vs_outcomes := a.vs_outcomes ++ DROP (k - LENGTH s8.vs_requests) s8.vs_outcomes;
             vs_gas_readings := vs0.vs_gas_readings; vs_inst_idx := s8.vs_inst_idx|>) = tOracle` by
    simp[Abbr `a`, Abbr `tOracle`, TAKE_DROP, venom_state_component_equality, venom_state_fupdcanon] >>
  `inv_ev_ftrace orc p d C7
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
      (TAKE (j - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb8.bb_instructions)))
    tOracle ry` by
    (qpat_x_assum `inv_ev_ftrace orc p d C7 _ _ ry` mp_tac >>
     qpat_assum `_ = tOracle` (fn start =>
       qpat_assum `a.vs_inst_idx = _` (fn left =>
         qpat_assum `tOracle.vs_inst_idx = _` (fn right =>
           SIMP_TAC bool_ss [start, left, right])))) >>
  `get_instruction bb8 z.vs_inst_idx = SOME (EL j bb8.bb_instructions)` by
    simp[get_instruction_def] >>
  qpat_assum `create_halt_run _ fn8 bb8 j zs z` (fn run =>
    qpat_assum `z.vs_inst_idx = j` (fn at_j =>
      qpat_assum `get_instruction bb8 z.vs_inst_idx = SOME _` (fn fetch =>
        strip_assume_tac (BETA_RULE (MATCH_MP pin_run_terminal (CONJ run (CONJ at_j fetch))))))) >>
  suspend "source"
QED

Resume window_exit_request_agrees[source]:
  qpat_x_assum `ry = (z with <|vs_outcomes := _; vs_gas_readings := _; vs_inst_idx := _|>)` (fn rebase =>
    `ry.vs_requests = z.vs_requests /\ ry.vs_call_ctx = z.vs_call_ctx /\
     ry.vs_accounts = z.vs_accounts /\ ry.vs_transient = z.vs_transient /\
     (!op. eval_operand op ry = eval_operand op z) /\
     (!off sz. read_memory off sz ry = read_memory off sz z)` by
      (ONCE_REWRITE_TAC [rebase] >>
       simp[read_memory_def] >> Cases_on `op` >> simp[eval_operand_def, lookup_var_def])) >>
  qpat_assum `ev_reachable orc vs0 C8 p d fn8 inst8 tOracle`
    (mp_tac o Q.SPEC `C7` o MATCH_MP inv_paired_history_static) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`src_fn`, `entry`, `first`, `src_bb`, `dst_bb`, `n`] strip_assume_tac) >>
  `MEM fn7 C7.ctx_functions` by metis_tac[ev_reachable_function_member] >>
  `src_fn.fn_name = fn7.fn_name` by metis_tac[dft_fn_name_eom] >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) C7.ctx_functions)` by
    fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  `src_fn = fn7` by metis_tac[all_distinct_map_mem_inj] >>
  qpat_x_assum `src_fn = fn7` SUBST_ALL_TAC >>
  `src_bb = bb7 /\ dst_bb = bb8` by
    (qpat_assum `tOracle.vs_current_bb = entry.vs_current_bb` (fn same =>
       qpat_assum `tOracle.vs_current_bb = s8.vs_current_bb` (fn current =>
         assume_tac (TRANS (SYM same) current))) >>
     qpat_assum `lookup_block entry.vs_current_bb fn7.fn_blocks = SOME src_bb` mp_tac >>
     qpat_assum `lookup_block entry.vs_current_bb fn8.fn_blocks = SOME dst_bb` mp_tac >>
     qpat_assum `lookup_block sy.vs_current_bb fn7.fn_blocks = SOME bb7` mp_tac >>
     qpat_assum `lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8` mp_tac >>
     qpat_assum `entry.vs_current_bb = s8.vs_current_bb` (fn entry =>
       qpat_assum `sy.vs_current_bb = s8.vs_current_bb` (fn src =>
         SIMP_TAC bool_ss [entry, src, SOME_11] >> rpt strip_tac >> gvs[]))) >>
  qpat_x_assum `src_bb = bb7` SUBST_ALL_TAC >>
  qpat_x_assum `dst_bb = bb8` SUBST_ALL_TAC >>
  suspend "prefix"
QED

Resume window_exit_request_agrees[prefix]:
  `~is_pseudo inst8.inst_opcode` by metis_tac[dftGasInvObservationSetupTheory.inv_memory_observation_nonpseudo] >>
  mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `initial` |-> `vs0`,
    `fn` |-> `fn7`, `fn'` |-> `fn8`, `bb` |-> `bb7`, `bb'` |-> `bb8`,
    `t` |-> `tOracle`, `targetobs` |-> `inst8`] inv_paired_prefix_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ps`, `srcbody`, `scheduled`, `targetpost`, `s0`, `startinst`] strip_assume_tac
    o SIMP_RULE bool_ss [ASSUME ``~is_pseudo inst8.inst_opcode``]) >>
  `MEM bb7 fn7.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM inst8 srcbody` by
    (`MEM inst8 bb7.bb_instructions` by
       (qpat_assum `get_instruction bb7 _ = SOME inst8` mp_tac >>
        simp[NoAsms, get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
     `~MEM inst8 ps` by
       (qpat_assum `EVERY _ ps` (mp_tac o Q.SPEC `inst8` o REWRITE_RULE [EVERY_MEM]) >>
        simp[]) >>
     qpat_x_assum `MEM inst8 bb7.bb_instructions` mp_tac >> simp[MEM_APPEND]) >>
  `EVERY inst_shape_ok bb7.bb_instructions` by
    (qpat_assum `o1_ctx_shape C7` (strip_assume_tac o REWRITE_RULE [o1_ctx_shape_def, EVERY_MEM]) >>
     `o1_fn_shape C7 fn7` by (qpat_assum `!f. MEM f C7.ctx_functions ==> _` (mp_tac o Q.SPEC `fn7`) >> simp[]) >>
     qpat_x_assum `o1_fn_shape C7 fn7` (strip_assume_tac o REWRITE_RULE [o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM]) >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum irule >> simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists_tac `bb7` >> simp[]) >>
  `dft_remaining_inv fn7 bb7 srcbody s0` by
    (`FILTER (\i. is_pseudo i.inst_opcode) bb7.bb_instructions = ps /\
      FILTER (\i. ~is_pseudo i.inst_opcode) bb7.bb_instructions = srcbody` by
       (`FILTER (\i. is_pseudo i.inst_opcode) ps = ps /\
         FILTER (\i. ~is_pseudo i.inst_opcode) ps = [] /\
         FILTER (\i. is_pseudo i.inst_opcode) srcbody = [] /\
         FILTER (\i. ~is_pseudo i.inst_opcode) srcbody = srcbody` by
          ASM_SIMP_TAC bool_ss [FILTER_EQ_ID, FILTER_EQ_NIL] >>
        asm_rewrite_tac[FILTER_APPEND_DISTRIB, APPEND_NIL, APPEND]) >>
     mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `initial` |-> `vs0`,
       `fn` |-> `fn7`, `bb` |-> `bb7`, `t` |-> `s0`, `inst` |-> `startinst`]
       inv_ev_reachable_source_initialized_static_any) >>
     simp[]) >>
  `?srcpre srcpost. srcbody = srcpre ++ inst8::srcpost` by (PURE_REWRITE_TAC [GSYM MEM_SPLIT] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `srcbody = srcpre ++ inst8::srcpost` SUBST_ALL_TAC >>
  suspend "normalize"
QED

Resume window_exit_request_agrees[normalize]:
  mp_tac (Q.INST [`fn` |-> `fn7`, `fn'` |-> `fn8`, `bb` |-> `bb7`, `bb'` |-> `bb8`,
    `name` |-> `s0.vs_current_bb`, `pseudos` |-> `ps`,
    `targetobs` |-> `inst8`, `obs` |-> `inst8`, `sT` |-> `tOracle`, `ctx` |-> `C7`]
      inv_lookup_scheduled_observation_normalize) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  disch_then (qx_choosel_then [`consumed`, `later`] strip_assume_tac) >>
  qpat_assum `inv_ev_ftrace orc p d C7 consumed s0 tOracle` (fn run =>
    assume_tac (MATCH_MP inv_ev_ftrace_idx run) >>
    assume_tac (MATCH_MP inv_ev_ftrace_current_bb run)) >>
  `s0.vs_current_bb = sy.vs_current_bb` by
    (qpat_assum `tOracle.vs_current_bb = s0.vs_current_bb` (fn th =>
       qpat_assum `tOracle.vs_current_bb = s8.vs_current_bb` (fn curr =>
         qpat_assum `sy.vs_current_bb = s8.vs_current_bb` (fn src =>
           ACCEPT_TAC (TRANS (SYM th) (TRANS curr (SYM src))))))) >>
  `EVERY wf_function C7.ctx_functions` by metis_tac[o1_ctx_shape_wf_functions] >>
  `wf_function fn7` by
    (qpat_assum `EVERY wf_function C7.ctx_functions`
       (mp_tac o Q.SPEC `fn7` o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb7.bb_instructions)` by
    (irule wf_fn_block_inst_ids_distinct >> qexists_tac `fn7` >> simp[]) >>
  `get_instruction bb7 sy.vs_inst_idx = SOME y` by
    (qpat_assum `ev_reachable orc vs0 C7 p d fn7 y sy`
       (mp_tac o MATCH_MP inv_ev_reachable_slice) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`prev`, `ey`, `firsty`, `bby`, `ny`] strip_assume_tac) >>
     `bby = bb7` by
       (qpat_assum `lookup_block ey.vs_current_bb fn7.fn_blocks = SOME bby` mp_tac >>
        qpat_assum `sy.vs_current_bb = ey.vs_current_bb` (fn th => REWRITE_TAC [GSYM th]) >>
        simp[]) >>
     qpat_x_assum `bby = bb7` SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
  `~is_pseudo y.inst_opcode` by
    (qpat_x_assum `MEM y.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[is_pseudo_def]) >>
  mp_tac (Q.INST [`bb` |-> `bb7`, `ps` |-> `ps`, `pre` |-> `srcpre`, `post` |-> `srcpost`,
    `obs` |-> `inst8`, `m` |-> `sy.vs_inst_idx`, `n` |-> `SUC sy.vs_inst_idx + m`]
    create_slot_recording_order) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
  disch_then (qx_choosel_then [`ypre`, `ypost`] strip_assume_tac) >>
  `s0.vs_inst_idx <= sy.vs_inst_idx` by simp[] >>
  mp_tac (Q.INST [`C` |-> `C7`, `initial` |-> `vs0`, `fn` |-> `fn7`,
    `s` |-> `s0`, `t` |-> `sy`, `x` |-> `startinst`, `i` |-> `y`] event_visit_ordered_prefix) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  `b = bb7` by
    (qpat_x_assum `lookup_block s0.vs_current_bb fn7.fn_blocks = SOME b` mp_tac >> simp[]) >>
  qpat_x_assum `b = bb7` SUBST_ALL_TAC >>
  `inv_ev_ftrace orc p d C7 ypre s0 sy` by
    (mp_tac (Q.SPECL [`ypre`, `ps`, `s0`, `sy`] (Q.INST [`bb` |-> `bb7`,
       `ctx` |-> `C7`, `b` |-> `y::(ypost ++ inst8::srcpost)`] inv_ev_ftrace_slice)) >>
     simp[APPEND_ASSOC] >> disch_tac >>
     qpat_x_assum `inv_ev_prefix orc p d C7 bb7 _ s0 sy` mp_tac >> simp[]) >>
  suspend "cross"
QED

Resume window_exit_request_agrees[cross]:
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb8.bb_instructions)` by
    (`PERM (MAP (\i. i.inst_id) bb8.bb_instructions)
           (MAP (\i. i.inst_id) bb7.bb_instructions)` by
       (qpat_assum `MAP _ bb8.bb_instructions = _` SUBST1_TAC >>
        qpat_assum `bb7.bb_instructions = _` SUBST1_TAC >>
        PURE_REWRITE_TAC [Q.ISPECL [`\(i:instruction). i.inst_id`, `ps:instruction list`, `(srcpre:instruction list) ++ inst8::srcpost`] MAP_APPEND,
                          PERM_APPEND_IFF] >>
        irule PERM_MAP >> first_assum ACCEPT_TAC) >>
     qpat_assum `PERM (MAP _ bb8.bb_instructions) _`
       (mp_tac o MATCH_MP ALL_DISTINCT_PERM) >> simp[]) >>
  `tOracle.vs_inst_idx = LENGTH ps + LENGTH consumed` by simp[] >>
  `tOracle.vs_inst_idx <= j` by simp[] >>
  `~MEM y consumed` by
    (strip_tac >>
     qpat_x_assum `MEM y consumed`
       (qx_choose_then `l` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `LENGTH ps + l < tOracle.vs_inst_idx` by simp[] >>
     `LENGTH ps + l < LENGTH bb8.bb_instructions` by decide_tac >>
     `EL (LENGTH ps + l) (MAP (\i. i.inst_id) bb8.bb_instructions) = y.inst_id` by
       (qpat_assum `MAP _ bb8.bb_instructions = _` SUBST1_TAC >>
        simp[EL_APPEND_EQN, EL_MAP]) >>
     `EL j (MAP (\i. i.inst_id) bb8.bb_instructions) = y.inst_id` by simp[EL_MAP] >>
     mp_tac (Q.SPECL [`j`, `LENGTH (ps:instruction list) + l`]
       (Q.ISPEC `MAP (\i:instruction. i.inst_id) bb8.bb_instructions` ALL_DISTINCT_EL_IMP)) >>
     qpat_x_assum `bb8.bb_instructions = _` kall_tac >>
     qpat_x_assum `MAP _ bb8.bb_instructions = _` kall_tac >>
     ASM_SIMP_TAC bool_ss [LENGTH_MAP] >> decide_tac) >>
  `s0.vs_current_bb = tOracle.vs_current_bb` by
    (qpat_assum `tOracle.vs_current_bb = s0.vs_current_bb` (ACCEPT_TAC o SYM)) >>
  mp_tac (Q.INST [`fn` |-> `fn7`, `fn'` |-> `fn8`, `bb` |-> `bb7`, `bb'` |-> `bb8`,
     `pseudos` |-> `ps`, `inst` |-> `inst8`, `jy` |-> `j`, `C` |-> `C7`]
      crossed_create_fields) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "record"
QED

Resume window_exit_request_agrees[record]:
  `MEM (EL j bb8.bb_instructions) bb8.bb_instructions` by (irule EL_MEM >> first_assum ACCEPT_TAC) >>
  `MEM y bb7.bb_instructions` by simp[MEM_APPEND] >>
  `MEM (EL j bb8.bb_instructions) bb7.bb_instructions` by
    (mp_tac (Q.INST [`fn` |-> `fn7`, `fn'` |-> `fn8`, `bb` |-> `bb7`, `bb'` |-> `bb8`,
        `name` |-> `s0.vs_current_bb`] dft_fn_rel_lookup_order) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o CONJUNCT1) >>
     simp[NoAsms, dftScheduleOrderTheory.dft_block_rel_def] >>
     disch_then (qx_choose_then `target_body` strip_assume_tac o CONJUNCT2) >>
     qpat_assum `bb8.bb_instructions = FILTER _ _ ++ _` (fn th =>
       qpat_assum `MEM (EL j bb8.bb_instructions) bb8.bb_instructions`
         (strip_assume_tac o REWRITE_RULE [MEM_APPEND] o
           EQ_MP (BETA_RULE (Q.AP_TERM `MEM (EL j bb8.bb_instructions)` th))))
     >- (qpat_x_assum `MEM _ (FILTER _ _)` mp_tac >> simp[NoAsms, MEM_FILTER]) >>
     qpat_assum `EVERY (from_block _) target_body`
       (mp_tac o Q.SPEC `EL j bb8.bb_instructions` o REWRITE_RULE [EVERY_MEM]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp[NoAsms, from_block_def] >>
     disch_then (qx_choose_then `original` strip_assume_tac)
     >- (qpat_assum `EL j bb8.bb_instructions = original` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     qpat_assum `is_flippable original.inst_opcode`
       (strip_assume_tac o MATCH_MP create_halt_flip_fields) >>
     qpat_x_assum `MEM (EL j bb8.bb_instructions).inst_opcode _` mp_tac >>
     qpat_assum `EL j bb8.bb_instructions = flip_operands original` (fn th =>
       qpat_assum `~MEM (flip_operands original).inst_opcode _` (fn impossible =>
         SIMP_TAC bool_ss [th, MEM, SIMP_RULE bool_ss [MEM, DE_MORGAN_THM] impossible]))) >>
  `EL j bb8.bb_instructions = y` by
    (mp_tac (Q.ISPECL [`\(i:instruction). i.inst_id`, `bb7.bb_instructions`,
       `EL j bb8.bb_instructions`, `y:instruction`] all_distinct_map_mem_inj) >>
     BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `inst_wf y` by
    (qpat_assum `EVERY inst_wf bb8.bb_instructions`
       (mp_tac o Q.SPEC `j` o REWRITE_RULE [EVERY_EL]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `EL j bb8.bb_instructions = y` (fn th => simp[th])) >>
  qpat_x_assum `z.vs_inst_idx = j ==> _` (fn th =>
    qpat_assum `z.vs_inst_idx = j` (fn at_j =>
      qpat_assum `EL j bb8.bb_instructions = y` (fn same =>
        strip_assume_tac (BETA_RULE (PURE_REWRITE_RULE [same] (MATCH_MP th at_j)))))) >>
  `!n. n < LENGTH y.inst_operands ==>
       eval_operand (EL n y.inst_operands) sy = eval_operand (EL n y.inst_operands) z` by
    (qx_gen_tac `op_index` >> strip_tac >>
     `MEM (EL op_index y.inst_operands) y.inst_operands` by (irule EL_MEM >> first_assum ACCEPT_TAC) >>
     qpat_assum `MEM (EL op_index y.inst_operands) y.inst_operands` (fn member =>
       qpat_assum `!op. MEM op y.inst_operands ==> _` (fn agree =>
         qpat_assum `!op. eval_operand op ry = eval_operand op z` (fn rebase =>
           ACCEPT_TAC (TRANS (SYM (MATCH_MP (SPEC_ALL agree) member))
             (Q.SPEC `EL op_index y.inst_operands` rebase)))))) >>
  `2 < LENGTH y.inst_operands /\ (y.inst_opcode <> CREATE ==> 3 < LENGTH y.inst_operands)` by
    (qpat_x_assum `inst_wf y` mp_tac >>
     qpat_x_assum `MEM y.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[inst_wf_def]) >>
  `eval_operand (EL 0 y.inst_operands) sy = SOME value /\
   eval_operand (EL 1 y.inst_operands) sy = SOME off /\
   eval_operand (EL 2 y.inst_operands) sy = SOME sz` by
    (qpat_assum `!n. n < LENGTH y.inst_operands ==> _` (fn agree =>
      map_every (mp_tac o C Q.SPEC agree) [`0`, `1`, `2`]) >>
     `0 < LENGTH y.inst_operands /\ 1 < LENGTH y.inst_operands` by decide_tac >>
     simp[]) >>
  `(if y.inst_opcode = CREATE then NONE else eval_operand (EL 3 y.inst_operands) sy) =
   (if y.inst_opcode = CREATE then NONE else eval_operand (EL 3 y.inst_operands) z)` by
    (IF_CASES_TAC >> simp[]) >>
  `create_fields y sy value off sz = create_fields y z value off sz` by
    (BETA_TAC >>
     qpat_assum `(if y.inst_opcode = CREATE then NONE else eval_operand (EL 3 y.inst_operands) sy) = _` SUBST1_TAC >>
     irule venom_create_request_eq_from_slice >>
     qpat_assum `ry.vs_accounts = sy.vs_accounts` (fn lhs =>
       qpat_assum `ry.vs_accounts = z.vs_accounts` (assume_tac o TRANS (SYM lhs))) >>
     qpat_assum `ry.vs_transient = sy.vs_transient` (fn lhs =>
       qpat_assum `ry.vs_transient = z.vs_transient` (assume_tac o TRANS (SYM lhs))) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `!off sz. read_memory off sz ry = read_memory off sz sy` (fn src =>
       qpat_assum `!off sz. read_memory off sz ry = read_memory off sz z` (fn dst =>
         let val slice = Q.SPECL [`w2n (off:256 word)`, `w2n (sz:256 word)`]
         in ACCEPT_TAC (TRANS (SYM (slice src)) (slice dst)) end))) >>
  `u7.vs_requests = sy.vs_requests ++ [create_fields y sy value off sz]` by
    (BETA_TAC >> irule window_recorded_create >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexistsl [`C7`, `d`, `0`, `orc`, `p`] >>
     first_assum ACCEPT_TAC) >>
  `EL k u7.vs_requests = rq` by simp[EL_APPEND_EQN] >>
  conj_tac
  >- (qpat_assum `qs = RQ` (fn pin =>
        qpat_assum `z.vs_requests = qs` (fn native =>
          qpat_assum `ry.vs_requests = z.vs_requests` (fn rebase =>
            qpat_assum `ry.vs_requests = sy.vs_requests` (fn source =>
              ACCEPT_TAC (TRANS
                (Q.AP_TERM `LENGTH:call_request list -> num`
                  (TRANS (SYM pin) (TRANS (SYM native) (TRANS (SYM rebase) source))))
                (ASSUME ``LENGTH sy.vs_requests = k``))))))) >>
  qpat_assum `EL k u7.vs_requests = rq` SUBST1_TAC >>
  irule request_agree_except_refl
QED

Finalise window_exit_request_agrees
