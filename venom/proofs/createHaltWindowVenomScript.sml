Theory createHaltWindowVenom
Ancestors
  createHaltDefs venomExecSemantics venomEffects venomInst venomState venomWf
  venomExecProofs venomInstProofs1 finite_map list arithmetic relation
  oracleExecProps passSharedFrame venomCallOracleDefs extCallOracle

Triviality window_block_ok:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) ==>
  ?v. step_inst_base i s = OK v /\ ~is_terminator i.inst_opcode /\
      u = next_inst v
Proof
  strip_tac >> gvs[block_step_def, AllCaseEqs()]
QED

Theorem window_replaced_read_word:
  EVERY inst_wf bb.bb_instructions /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  block_step bb s = (OK u,F) /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
  Eff_MEMORY IN read_effects i.inst_opcode /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\ i.inst_outputs = [out] ==>
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3; MEMTOP] /\
  ?w. update_var out w u = u
Proof
  strip_tac >>
  ‘inst_wf i’ by gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >>
  drule_all window_block_ok >> strip_tac >>
  Cases_on ‘i.inst_opcode’ >>
  gvs[read_effects_def, write_effects_def, empty_effects_def,
      all_effects_def, inst_wf_def, is_terminator_def] >>
  gvs[step_inst_base_opcode_eqs, exec_read0_def, exec_read1_def,
      AllCaseEqs()] >>
  simp[next_inst_def, update_var_def] >>
  metis_tac[FUPDATE_EQ]
QED

Triviality window_exec_block_step:
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode <> INVOKE ==>
  exec_block fuel ctx bb s =
    case block_step bb s of
      (OK u,b) => if b then (if u.vs_halted then Halt u else OK u)
                  else exec_block fuel ctx bb u
    | (Halt u,_) => Halt u
    | (Abort a u,_) => Abort a u
    | (Error e,_) => Error e
    | (IntRet vals u,_) => IntRet vals u
Proof
  strip_tac >>
  simp[Once exec_block_def, Once step_inst_def, block_step_def] >>
  Cases_on ‘step_inst_base i s’ >> simp[] >>
  Cases_on ‘is_terminator i.inst_opcode’ >> simp[] >>
  drule step_inst_base_preserves_inst_idx >>
  simp[next_inst_def, ADD1]
QED

Triviality window_assert_step:
  get_instruction bb s.vs_inst_idx = SOME i /\
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\
  ~(?e b. block_step bb s = (Error e,b)) ==>
  block_step bb s = (OK (next_inst s),F) \/
  ?u. u.vs_requests = s.vs_requests /\
      block_step bb s =
        (Abort (if i.inst_opcode = ASSERT then Revert_abort else ExHalt_abort) u,T)
Proof
  rpt strip_tac >>
  gvs[block_step_def, step_inst_base_opcode_eqs, is_terminator_def,
      AllCaseEqs()] >>
  Cases_on ‘i.inst_operands’ >> gvs[] >>
  rename1 ‘i.inst_operands = arg::rest’ >> Cases_on ‘rest’ >> gvs[] >>
  Cases_on ‘eval_operand arg s’ >> gvs[] >>
  Cases_on ‘x = 0w’ >>
  gvs[halt_state_def, set_returndata_def, revert_state_def]
QED

Triviality window_create_abort_requests:
  get_instruction bb s.vs_inst_idx = SOME i /\
  block_step bb s = (Abort a u,T) ==>
  u.vs_requests = s.vs_requests
Proof
  strip_tac >> gvs[block_step_def, AllCaseEqs()] >>
  metis_tac[step_inst_base_abort_requests]
QED

Triviality window_step_requests:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) /\
  (MEM i.inst_opcode [CREATE; CREATE2] \/
   Eff_MEMORY NOTIN write_effects i.inst_opcode) ==>
  if MEM i.inst_opcode [CREATE; CREATE2] then
    ?rq. u.vs_requests = s.vs_requests ++ [rq]
  else u.vs_requests = s.vs_requests
Proof
  strip_tac >> drule_all window_block_ok >> strip_tac >>
  Cases_on ‘i.inst_opcode = CREATE’ >> Cases_on ‘i.inst_opcode = CREATE2’ >>
  gvs[] >>
  TRY (gvs[step_inst_base_opcode_eqs, exec_create_def, AllCaseEqs(),
           next_inst_def, update_var_def, record_request_def] >> NO_TAC) >>
  ‘i.inst_opcode <> CALL /\ i.inst_opcode <> STATICCALL /\
   i.inst_opcode <> DELEGATECALL’ by
    (rpt strip_tac >> gvs[write_effects_def, all_effects_def]) >>
  drule_all step_inst_base_oracle >> simp[next_inst_def]
QED

Triviality window_continue:
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run M fn bb j tv s /\
  get_instruction bb s.vs_inst_idx = SOME i /\ s.vs_inst_idx <> j /\
  block_step bb s = (OK u,F) ==>
  (?ts. create_halt_run M fn bb j ts u) /\
  (if MEM i.inst_opcode [CREATE; CREATE2] then
     ?rq. u.vs_requests = s.vs_requests ++ [rq]
   else u.vs_requests = s.vs_requests)
Proof
  strip_tac >>
  qpat_x_assum ‘create_halt_run _ _ _ _ _ _’
    (assume_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  gvs[] >>
  Cases_on ‘i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE’ >-
    (‘~(?e b. block_step bb s = (Error e,b))’ by simp[] >>
     drule_all window_assert_step >> simp[] >> strip_tac >>
     ‘u = next_inst s’ by metis_tac[exec_result_distinct] >>
     gvs[next_inst_def] >> metis_tac[]) >>
  Cases_on ‘i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2’ >-
    (gvs[] >>
     (conj_tac >- (qexists_tac ‘tv’ >> simp[]) >>
      mp_tac (Q.INST [‘i’ |-> ‘i’, ‘bb’ |-> ‘bb’, ‘s’ |-> ‘s’, ‘u’ |-> ‘u’]
                     window_step_requests) >> simp[])) >>
  gvs[] >>
  conj_tac >-
    (Cases_on ‘Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s’ >> gvs[] >-
       (Cases_on ‘i.inst_outputs’ >> fs[] >>
        rename1 ‘i.inst_outputs = out::outs’ >> Cases_on ‘outs’ >> fs[] >>
        drule_all window_replaced_read_word >> metis_tac[]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [‘i’ |-> ‘i’, ‘bb’ |-> ‘bb’, ‘s’ |-> ‘s’, ‘u’ |-> ‘u’]
                 window_step_requests) >> simp[]
QED

Theorem window_run_venom_exits:
  EVERY inst_wf bb.bb_instructions /\ create_halt_run M fn bb j tv s ==>
  ?v i a post.
    s.vs_inst_idx <= v.vs_inst_idx /\
    get_instruction bb v.vs_inst_idx = SOME i /\
    block_step bb v = (Abort a post,T) /\
    exec_block fuel ctx bb s = Abort a post /\
    post.vs_requests = v.vs_requests /\
    RTC (\x y. ?inst. get_instruction bb x.vs_inst_idx = SOME inst /\
                      block_step bb x = (OK y,F) /\
                      (if MEM inst.inst_opcode [CREATE; CREATE2] then
                         ?rq. y.vs_requests = x.vs_requests ++ [rq]
                       else y.vs_requests = x.vs_requests)) s v /\
    ((v.vs_inst_idx = j /\ MEM i.inst_opcode [CREATE; CREATE2] /\
      a = ExHalt_abort) \/
     (v.vs_inst_idx < j /\ i.inst_opcode = ASSERT /\ a = Revert_abort) \/
     (v.vs_inst_idx < j /\ i.inst_opcode = ASSERT_UNREACHABLE /\
      a = ExHalt_abort))
Proof
  qid_spec_tac ‘tv’ >>
  measureInduct_on ‘LENGTH bb.bb_instructions - s.vs_inst_idx’ >>
  rpt strip_tac >>
  qpat_assum ‘create_halt_run _ _ _ _ _ _’
    (assume_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on ‘get_instruction bb s.vs_inst_idx’ >> fs[] >>
  rename1 ‘get_instruction bb s.vs_inst_idx = SOME inst’ >>
  ‘s.vs_inst_idx < LENGTH bb.bb_instructions’ by
    gvs[get_instruction_def, AllCaseEqs()] >>
  Cases_on ‘s.vs_inst_idx = j’ >-
    (gvs[] >>
     ‘inst.inst_opcode <> INVOKE’ by fs[] >>
     drule_all window_exec_block_step >> strip_tac >>
     drule_all window_create_abort_requests >> strip_tac >>
     qexistsl_tac [‘s’,‘inst’] >> simp[] >>
     metis_tac[]) >>
  Cases_on ‘block_step bb s’ >>
  rename1 ‘block_step bb s = (result,done)’ >>
  Cases_on ‘result’ >> Cases_on ‘done’ >> fs[]
  >~ [‘block_step bb s = (OK u,F)’] >-
    (drule_all window_continue >> strip_tac >>
     ‘u.vs_inst_idx = SUC s.vs_inst_idx’ by
       metis_tac[block_step_increments_idx] >>
     ‘inst.inst_opcode <> INVOKE’ by
       metis_tac[window_block_ok, step_inst_base_OK_not_INVOKE] >>
     drule_all window_exec_block_step >> strip_tac >>
     qpat_x_assum ‘!n:num. _ < _ ==> _’ (qspec_then ‘u.vs_inst_idx’ mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then ‘u’ mp_tac) >> simp[] >>
     disch_then (qspec_then ‘ts’ mp_tac) >> simp[] >>
     disch_then (qx_choosel_then [‘exit’,‘i’,‘a’,‘post’]
       (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qexistsl_tac [‘exit’,‘i’,‘a’,‘post’] >> simp[] >>
     irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac ‘u’ >> fs[])
  >> gvs[AllCaseEqs()] >>
  mp_tac (Q.INST [‘i’ |-> ‘inst’, ‘bb’ |-> ‘bb’, ‘s’ |-> ‘s’] window_assert_step) >>
  simp[] >> strip_tac >> gvs[] >>
  ‘s.vs_inst_idx < j’ by
    (qpat_x_assum ‘!n:num. _ < _ ==> _’ (qspec_then ‘SUC s.vs_inst_idx’ mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then ‘next_inst s’ mp_tac) >> simp[next_inst_def, ADD1] >>
     disch_then (qspec_then ‘tv’ mp_tac) >>
     simp[GSYM next_inst_def, SimpLHS, ADD1] >>
     strip_tac >> decide_tac) >>
  ‘inst.inst_opcode <> INVOKE’ by simp[] >>
  drule_all window_exec_block_step >> strip_tac >>
  qexistsl_tac [‘s’,‘inst’] >> simp[] >> metis_tac[]
QED
