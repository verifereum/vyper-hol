Theory createHaltRunPin
Ancestors
  createHaltDefs createHaltRun createHaltRequestIndependence
  dftGasRequestObservation venomExecSemantics venomExecProofs venomInstProofs1
  venomEffects venomInst venomState venomWf stateFrame venomCallOracleDefs
  arithmetic finite_map list rich_list pred_set pair venomRunBounded

Overload pin_predicate[local] =
  ``\M j RQ SZ fn i st. M fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ)``

Overload pin_request[local] =
  ``\M j RQ SZ rq RD. \fn i st. M fn i st /\
         (st.vs_inst_idx = j ==>
            st.vs_requests = RQ /\
            eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
            st.vs_gas_readings = RD /\
            ?value off.
              eval_operand (EL 0 i.inst_operands) st = SOME value /\
              eval_operand (EL 1 i.inst_operands) st = SOME off /\
              venom_create_request st value off SZ
                (if i.inst_opcode = CREATE then NONE
                 else eval_operand (EL 3 i.inst_operands) st) = rq)``

Overload uses_taint[local] =
  ``\i tv. ?x. MEM (Var x) i.inst_operands /\ x IN tv``

Overload agrees_outside[local] =
  ``\tv s t. state_frame s = state_frame t /\
             !x. x NOTIN tv ==> lookup_var x s = lookup_var x t``

Triviality pin_agree_next:
  agrees_outside tv s t ==> agrees_outside tv (next_inst s) (next_inst t)
Proof
  simp[next_inst_def, lookup_var_def, state_frame_def, venom_state_component_equality]
QED

Triviality pin_agree_operand:
  agrees_outside tv s t /\ ~uses_taint i tv /\ MEM op i.inst_operands ==>
  eval_operand op s = eval_operand op t
Proof
  Cases_on `op` >> simp[eval_operand_def] >> metis_tac[]
QED

Triviality pin_block_step_agree:
  EVERY inst_wf bb.bb_instructions /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  block_step bb s = (OK u,F) /\ block_step bb t = (OK v,F) /\
  agrees_outside tv s t /\ tv SUBSET ts /\
  (uses_taint i tv ==> set i.inst_outputs SUBSET ts) /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (write_effects i.inst_opcode <> empty_effects ==> ~uses_taint i tv) ==>
  agrees_outside ts u v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_frame_def, venom_state_component_equality] >>
  `inst_wf i` by gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >>
  `get_instruction bb t.vs_inst_idx = SOME i` by metis_tac[] >>
  qpat_assum `block_step bb s = (OK u,F)` (fn step =>
    qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn fetch =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  qpat_assum `block_step bb t = (OK v,F)` (fn step =>
    qpat_assum `get_instruction bb t.vs_inst_idx = SOME i` (fn fetch =>
      strip_assume_tac (MATCH_MP halt_step_ok (CONJ fetch step)))) >>
  qpat_x_assum `u = next_inst _` SUBST_ALL_TAC >>
  qpat_x_assum `v = next_inst _` SUBST_ALL_TAC >>
  irule pin_agree_next >>
  rename1 `step_inst_base i s = OK a` >>
  rename1 `step_inst_base i t = OK b` >>
  `~uses_taint i tv ==> !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    metis_tac[pin_agree_operand] >>
  mp_tac (Q.INST [`u` |-> `a`, `v` |-> `b`] base_success_frame_and_outputs) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac[] >> metis_tac[]) >>
  BETA_TAC >> strip_tac >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  Cases_on `MEM x i.inst_outputs`
  >- (`~uses_taint i tv` by (fs[SUBSET_DEF] >> metis_tac[]) >> metis_tac[]) >>
  `x NOTIN tv` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  imp_res_tac step_inst_base_preserves_all >> fs[]
QED

Theorem pin_run_fetch:
  create_halt_run M fn bb j tv s ==>
  ?i. get_instruction bb s.vs_inst_idx = SOME i
Proof
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[Once create_halt_run_def]
QED

Theorem pin_run_plain:
  EVERY inst_wf bb.bb_instructions /\ create_halt_run M fn bb j tv s /\
  s.vs_inst_idx <> j /\ get_instruction bb s.vs_inst_idx = SOME i /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
  ?u ts.
    block_step bb s = (OK u,F) /\
    Eff_MEMORY NOTIN write_effects i.inst_opcode /\
    (write_effects i.inst_opcode <> empty_effects ==> ~uses_taint i tv) /\
    tv SUBSET ts /\ (uses_taint i tv ==> set i.inst_outputs SUBSET ts) /\
    create_halt_run M fn bb j ts u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `create_halt_run M fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  asm_simp_tac bool_ss [LET_THM, optionTheory.option_case_def] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,done)` >>
  Cases_on `res` >> Cases_on `done` >> simp[] >>
  rename1 `block_step bb s = (OK u,F)` >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
  >- (strip_tac >> qexists_tac `tv` >>
      gvs[MEM, write_effects_def, empty_effects_def] >> metis_tac[]) >>
  strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> fs[]
  >- suspend "read" >>
  qexists_tac `if uses_taint i tv then tv UNION set i.inst_outputs else tv` >>
  IF_CASES_TAC >> gvs[SUBSET_DEF] >> metis_tac[]
QED

Resume pin_run_plain[read]:
  Cases_on `i.inst_outputs` >> fs[] >>
  rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
  `i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2` by fs[MEM] >>
  mp_tac (Q.INST [`bb` |-> `bb`, `i` |-> `i`, `s` |-> `s`,
                 `u` |-> `u`, `out` |-> `out`] halt_step_read_output) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `w` assume_tac) >>
  qexists_tac `out INSERT tv` >> simp[SUBSET_DEF] >>
  qpat_x_assum `!w. create_halt_run _ _ _ _ _ _` (qspec_then `w` mp_tac) >> simp[]
QED

Finalise pin_run_plain

Theorem pin_run_assert:
  create_halt_run M fn bb j tv s /\
  s.vs_inst_idx <> j /\ get_instruction bb s.vs_inst_idx = SOME i /\
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
  create_halt_run M fn bb j tv (next_inst s)
Proof
  strip_tac >>
  qpat_x_assum `create_halt_run M fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,done)` >>
  Cases_on `res` >> gvs[MEM] >> metis_tac[]
QED

Theorem pin_run_terminal:
  create_halt_run M fn bb j tv s /\ s.vs_inst_idx = j /\
  get_instruction bb s.vs_inst_idx = SOME i ==>
  MEM i.inst_opcode [CREATE; CREATE2] /\ ~uses_taint i tv /\ M fn i s /\
  ?u. block_step bb s = (Abort ExHalt_abort u,T)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `create_halt_run M fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  asm_simp_tac bool_ss [LET_THM, optionTheory.option_case_def]
QED

Theorem pin_runs_agree:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run (pin_request M1 j rq1 sz1 req1 rd1) fn bb j tv1 s /\
  create_halt_run (pin_request M2 j rq2 sz2 req2 rd2) fn bb j tv2 t /\
  agrees_outside (tv1 UNION tv2) s t ==>
  rq1 = rq2 /\ sz1 = sz2 /\ req1 = req2 /\ rd1 = rd2
Proof
  map_every qid_spec_tac [`tv2`, `tv1`, `t`] >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt (gen_tac ORELSE disch_then (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `create_halt_run _ _ _ _ tv1 s`
    (strip_assume_tac o MATCH_MP pin_run_fetch) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `s.vs_inst_idx = t.vs_inst_idx /\ s.vs_requests = t.vs_requests` by
    fs[state_frame_def, venom_state_component_equality] >>
  `get_instruction bb t.vs_inst_idx = SOME i` by metis_tac[] >>
  Cases_on `s.vs_inst_idx = j` >- suspend "terminal" >>
  `t.vs_inst_idx <> j` by metis_tac[] >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >- suspend "assert" >>
  suspend "body"
QED

Resume pin_runs_agree[terminal]:
  `t.vs_inst_idx = j` by metis_tac[] >>
  qpat_assum `create_halt_run _ _ _ _ tv1 s`
    (fn th => drule_all_then (strip_assume_tac o BETA_RULE)
      (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] pin_run_terminal) th)) >>
  qpat_assum `create_halt_run _ _ _ _ tv2 t`
    (fn th => drule_all_then (strip_assume_tac o BETA_RULE)
      (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] pin_run_terminal) th)) >>
  `inst_wf i` by gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >>
  `~uses_taint i (tv1 UNION tv2)` by (simp[IN_UNION] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    metis_tac[pin_agree_operand] >>
  `!n. n < LENGTH i.inst_operands ==>
       eval_operand (EL n i.inst_operands) s = eval_operand (EL n i.inst_operands) t` by
    simp[EL_MEM] >>
  `2 < LENGTH i.inst_operands` by gvs[MEM, inst_wf_def] >>
  `i.inst_opcode <> CREATE ==> 3 < LENGTH i.inst_operands` by gvs[MEM, inst_wf_def] >>
  `eval_operand (EL 0 i.inst_operands) s = eval_operand (EL 0 i.inst_operands) t /\
   eval_operand (EL 1 i.inst_operands) s = eval_operand (EL 1 i.inst_operands) t /\
   eval_operand (EL 2 i.inst_operands) s = eval_operand (EL 2 i.inst_operands) t` by
    (rpt conj_tac >> first_x_assum irule >> decide_tac) >>
  `(if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) s) =
   (if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) t)` by
    (IF_CASES_TAC >> simp[]) >>
  fs[state_frame_def, venom_state_component_equality] >>
  gvs[venom_create_request_def, read_memory_def]
QED

Resume pin_runs_agree[assert]:
  `create_halt_run (pin_request M1 j rq1 sz1 req1 rd1) fn bb j tv1 (next_inst s) /\
   create_halt_run (pin_request M2 j rq2 sz2 req2 rd2) fn bb j tv2 (next_inst t)` by
    metis_tac[pin_run_assert] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (simp[] >> decide_tac) >>
  disch_then (qspec_then `next_inst s` mp_tac) >>
  impl_tac >- simp[next_inst_def] >>
  disch_then (qspecl_then [`next_inst t`, `tv1`, `tv2`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> irule pin_agree_next >> asm_rewrite_tac[]) >>
  simp[]
QED

Resume pin_runs_agree[body]:
  qpat_assum `create_halt_run _ _ _ _ tv1 s` (fn th =>
    drule_all_then (qx_choosel_then [`u`, `ts1`] strip_assume_tac)
      (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] pin_run_plain)
        (ASSUME ``EVERY inst_wf bb.bb_instructions``) |>
       (fn rule => MATCH_MP rule th))) >>
  qpat_assum `create_halt_run _ _ _ _ tv2 t` (fn th =>
    drule_all_then (qx_choosel_then [`b`, `ts2`] strip_assume_tac)
      (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] pin_run_plain)
        (ASSUME ``EVERY inst_wf bb.bb_instructions``) |>
       (fn rule => MATCH_MP rule th))) >>
  `agrees_outside (ts1 UNION ts2) u b` by
    (irule pin_block_step_agree >>
     qexistsl [`bb`,`i`,`s`,`t`,`tv1 UNION tv2`] >>
     asm_rewrite_tac[] >> fs[SUBSET_DEF, IN_UNION] >> metis_tac[]) >>
  `u.vs_inst_idx = SUC s.vs_inst_idx` by metis_tac[block_step_increments_idx] >>
  first_x_assum (qspec_then `u.vs_inst_idx` mp_tac) >>
  impl_tac >- (simp[] >> decide_tac) >>
  disch_then (qspec_then `u` mp_tac) >>
  impl_tac >- REFL_TAC >>
  disch_then (qspecl_then [`b`, `ts1`, `ts2`] mp_tac) >>
  asm_rewrite_tac[]
QED

Finalise pin_runs_agree

Triviality pin_abort_operands:
  inst_wf i /\ MEM i.inst_opcode [CREATE; CREATE2] /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  block_step bb s = (Abort ExHalt_abort u,T) ==>
  ?v off sz. eval_operand (EL 0 i.inst_operands) s = SOME v /\
              eval_operand (EL 1 i.inst_operands) s = SOME off /\
              eval_operand (EL 2 i.inst_operands) s = SOME sz
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `step_inst_base i s = Abort ExHalt_abort u` by gvs[block_step_def, AllCaseEqs()] >>
  `IS_SOME (eval_operands i.inst_operands s)` by
    gvs[MEM, step_inst_base_opcode_eqs, AllCaseEqs(),
        eval_operands_IS_SOME_EVERY] >>
  `2 < LENGTH i.inst_operands` by gvs[inst_wf_def, MEM] >>
  `!n. n < LENGTH i.inst_operands ==> IS_SOME (eval_operand (EL n i.inst_operands) s)` by
    fs[eval_operands_IS_SOME_EVERY, EVERY_EL] >>
  `0 < LENGTH i.inst_operands /\ 1 < LENGTH i.inst_operands` by decide_tac >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Triviality pin_block_requests:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) ==>
  s.vs_requests <<= u.vs_requests
Proof
  strip_tac >> drule_all halt_step_ok >> strip_tac >>
  drule_then assume_tac step_inst_base_requests_prefix >> simp[next_inst_def]
QED

Theorem create_halt_run_pin:
  EVERY inst_wf bb.bb_instructions /\ create_halt_run M fn bb j tv s ==>
  ?RQ SZ rq RD. s.vs_requests <<= RQ /\
    create_halt_run
      (\fn i st. M fn i st /\
         (st.vs_inst_idx = j ==>
            st.vs_requests = RQ /\
            eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
            st.vs_gas_readings = RD /\
            ?value off.
              eval_operand (EL 0 i.inst_operands) st = SOME value /\
              eval_operand (EL 1 i.inst_operands) st = SOME off /\
              venom_create_request st value off SZ
                (if i.inst_opcode = CREATE then NONE
                 else eval_operand (EL 3 i.inst_operands) st) = rq))
      fn bb j tv s
Proof
  qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt (gen_tac ORELSE disch_then (map_every assume_tac o CONJUNCTS)) >>
  drule_then strip_assume_tac pin_run_fetch >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ inst_wf i` by
    gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >>
  `!u ts. u.vs_inst_idx = SUC s.vs_inst_idx /\
          s.vs_requests <<= u.vs_requests /\ create_halt_run M fn bb j ts u ==>
     ?rq sz req rd. s.vs_requests <<= rq /\ create_halt_run (pin_request M j rq sz req rd) fn bb j ts u` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `u.vs_inst_idx` mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >>
     disch_then (qspec_then `u` mp_tac) >>
     impl_tac >- REFL_TAC >>
     disch_then (qspec_then `ts` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     strip_tac >> qexistsl [`RQ`,`SZ`,`rq`,`RD`] >>
     asm_rewrite_tac[] >> metis_tac[IS_PREFIX_TRANS]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn th =>
    PURE_REWRITE_TAC [th, optionTheory.option_case_def, LET_THM]) >>
  Cases_on `s.vs_inst_idx = j` >- suspend "terminal" >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >- suspend "assert" >>
  suspend "body"
QED

Resume create_halt_run_pin[terminal]:
  drule_all_then strip_assume_tac pin_run_terminal >>
  drule_all_then (qx_choosel_then [`value`, `off`, `sz`] strip_assume_tac) pin_abort_operands >>
  qexistsl [`s.vs_requests`, `sz`,
    `venom_create_request s value off sz
       (if i.inst_opcode = CREATE then NONE else eval_operand (EL 3 i.inst_operands) s)`,
    `s.vs_gas_readings`] >>
  asm_simp_tac bool_ss [IS_PREFIX_REFL] >> metis_tac[]
QED

Resume create_halt_run_pin[assert]:
  drule_all_then assume_tac pin_run_assert >>
  first_x_assum (qspecl_then [`next_inst s`,`tv`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[next_inst_def]) >>
  strip_tac >>
  qexistsl [`rq`,`sz`,`req`,`rd`] >>
  qpat_x_assum `create_halt_run M fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  asm_simp_tac bool_ss [LET_THM, optionTheory.option_case_def] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,done)` >>
  Cases_on `res` >> simp[]
QED

Resume create_halt_run_pin[body]:
  qpat_x_assum `create_halt_run M fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  asm_simp_tac bool_ss [LET_THM, optionTheory.option_case_def] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,done)` >>
  Cases_on `res` >> Cases_on `done` >> simp[] >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_all_then assume_tac pin_block_requests >>
  drule_then assume_tac block_step_increments_idx >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2`
  >- (fs[MEM] >> strip_tac >>
      first_x_assum (qspecl_then [`u`,`tv`] mp_tac) >> asm_rewrite_tac[] >>
      strip_tac >> qexistsl [`rq`,`sz`,`req`,`rd`] >> asm_rewrite_tac[]) >>
  fs[MEM] >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> gvs[]
  >- suspend "read" >>
  first_x_assum (qspecl_then [`u`,
     `if uses_taint i tv then tv UNION set i.inst_outputs else tv`] mp_tac) >>
  asm_rewrite_tac[] >>
  strip_tac >> qexistsl [`rq`,`sz`,`req`,`rd`] >> asm_rewrite_tac[]
QED

Resume create_halt_run_pin[read]:
  Cases_on `i.inst_outputs` >> gvs[] >>
  rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> gvs[] >>
  `!w. ?rq sz req rd. s.vs_requests <<= rq /\
       create_halt_run (pin_request M j rq sz req rd) fn bb j (out INSERT tv) (update_var out w u)` by
    (gen_tac >> first_x_assum (qspecl_then [`update_var out w u`,`out INSERT tv`] mp_tac) >>
     simp[update_var_def]) >>
  qpat_assum `!w. ?rq sz req rd. _`
    (qspec_then `0w` (qx_choosel_then [`rq`,`sz`,`req`,`rd`] strip_assume_tac)) >>
  qexistsl [`rq`,`sz`,`req`,`rd`] >> asm_rewrite_tac[] >>
  qx_gen_tac `w` >>
  qpat_x_assum `!w. ?rq sz req rd. _`
    (qspec_then `w` (qx_choosel_then [`other_rq`,`other_sz`,`other_req`,`other_rd`] strip_assume_tac)) >>
  `other_rq = rq /\ other_sz = sz /\ other_req = req /\ other_rd = rd` by
    (irule pin_runs_agree >>
     qexistsl [`M`, `M`, `bb`, `fn`, `j`,
       `update_var out w u`, `update_var out 0w u`, `out INSERT tv`, `out INSERT tv`] >>
     asm_rewrite_tac[] >> simp[state_frame_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  gvs[]
QED

Finalise create_halt_run_pin

Triviality create_halt_run_pin_size_proof:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run (\fn i u. M fn i u /\ inst_create_size_ok i u) (fn0:ir_function) bb j tv s ==>
  ?RQ SZ rq RD. create_halt_run (pin_request M j RQ SZ rq RD) fn0 bb j tv s /\
    w2n SZ <= 2 * max_code_size
Proof
  strip_tac >>
  drule_all create_halt_run_pin >>
  disch_then (qx_choosel_then [`RQ`, `SZ`, `rq`, `RD`] strip_assume_tac) >>
  qexistsl_tac [`RQ`, `SZ`, `rq`, `RD`] >>
  conj_tac >-
    (BETA_TAC >> irule create_halt_run_mono >> simp[] >>
     first_assum (irule_at Any) >> simp[]) >>
  drule_then (qx_choosel_then [`t`, `i`] strip_assume_tac)
    create_halt_run_create_at_end >>
  `inst_wf i` by gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >>
  gvs[MEM, inst_wf_def, LENGTH_EQ_NUM_compute, inst_create_size_ok_def] >>
  metis_tac[]
QED

Theorem create_halt_run_pin_size =
  let val th = BETA_RULE create_halt_run_pin_size_proof
  in GENL (free_vars (concl th)) th end


Theorem create_halt_run_unpin:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run (pin_predicate M j RQ SZ) fn bb j tv s ==>
  create_halt_run M fn bb j tv s
Proof
  strip_tac >> irule create_halt_run_mono >> asm_rewrite_tac[] >>
  qexistsl [`pin_predicate M j RQ SZ`,`tv`] >> simp[]
QED

Theorem create_halt_run_index_le:
  !tv s. create_halt_run M fn bb j tv s ==> s.vs_inst_idx <= j
Proof
  rpt gen_tac >> qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  drule_then (qx_choose_then `i` assume_tac) pin_run_fetch >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  Cases_on `s.vs_inst_idx = j` >- simp[] >>
  `!u ts. u.vs_inst_idx = SUC s.vs_inst_idx /\ create_halt_run M fn bb j ts u ==>
          s.vs_inst_idx <= j` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `u.vs_inst_idx` mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >>
     disch_then (qspec_then `u` mp_tac) >>
     impl_tac >- REFL_TAC >>
     disch_then (qspec_then `ts` mp_tac) >>
     asm_rewrite_tac[] >> decide_tac) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (drule_all_then assume_tac pin_run_assert >>
      first_x_assum (qspecl_then [`next_inst s`,`tv`] mp_tac) >>
      simp[next_inst_def]) >>
  qpat_x_assum `create_halt_run M fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  asm_simp_tac bool_ss [LET_THM, optionTheory.option_case_def] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,done)` >>
  Cases_on `res` >> Cases_on `done` >> simp[] >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_then assume_tac block_step_increments_idx >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
  >- (gvs[MEM] >> strip_tac >> metis_tac[]) >>
  gvs[MEM] >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> gvs[]
  >- (Cases_on `i.inst_outputs` >> fs[] >>
      rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
      first_x_assum (qspecl_then [`update_var out 0w u`,`out INSERT tv`] mp_tac) >>
      simp[update_var_inst_idx]) >>
  metis_tac[]
QED
