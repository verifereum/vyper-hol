(* Trial: the request the first CREATE issues after the hoisted read and its
   assert agrees with the request the source-order run issues there, and the
   CREATE2 counterparts of the row facts the certificate needs. *)
Theory createAbortCertTrialRequest
Ancestors
  createAbortCertTrialSchedule createAbortBlockTrial
  regularMemorySim memoryReadRel strongPrefixSim asmOpSim asmSem asmIR
  venomExecSemantics venomCallOracleDefs venomInst venomState extCallOracle
  vfmConstants finite_map words list rich_list arithmetic

(* ===== Venom: the hoisted guard changes only variables ===== *)

Triviality step_load_ok:
  step_inst_base hoisted_load s = OK s1 ==> ?v. s1 = update_var "loaded" v s
Proof
  simp[Once step_inst_base_def] >>
  simp[hoisted_load_def, mk_inst_def, exec_read1_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> irule_at Any EQ_REFL
QED

Triviality step_gt_ok:
  step_inst_base cert_gt s = OK s1 ==> ?v. s1 = update_var "ok" v s
Proof
  simp[Once step_inst_base_def] >>
  simp[cert_gt_def, mk_inst_def, exec_pure2_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> irule_at Any EQ_REFL
QED

Triviality step_assert_ok:
  step_inst_base cert_assert s = OK s1 ==> s1 = s
Proof
  simp[Once step_inst_base_def] >>
  simp[cert_assert_def, mk_inst_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
QED

Triviality step_proxy_create_ok:
  step_inst_base proxy_create s = OK p ==>
  ?off. lookup_var "proxy_buf" s = SOME off /\
        exec_create proxy_create s 0w off 54w NONE = OK p
Proof
  simp[Once step_inst_base_def] >>
  simp[proxy_create_def, mk_inst_def, eval_operand_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
QED

Theorem cert_trial_guard_keeps_state:
  step_inst_base hoisted_load s = OK s1 /\ step_inst_base cert_gt s1 = OK s2 /\
  step_inst_base cert_assert s2 = OK s3 ==>
  (?vars. s3 = s with vs_vars := vars) /\
  lookup_var "proxy_buf" s3 = lookup_var "proxy_buf" s
Proof
  strip_tac >> imp_res_tac step_load_ok >> imp_res_tac step_gt_ok >>
  imp_res_tac step_assert_ok >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  irule_at Any EQ_REFL
QED

(* The first CREATE, run after the guard, leaves the same request history
   (and outcome stream) as the source-order run's first CREATE: request k
   agrees. *)
Theorem cert_trial_first_create_request_k:
  step_inst_base hoisted_load s = OK s1 /\ step_inst_base cert_gt s1 = OK s2 /\
  step_inst_base cert_assert s2 = OK s3 /\
  step_inst_base proxy_create s = OK p /\
  step_inst_base proxy_create s3 = OK q ==>
  q.vs_requests = p.vs_requests /\ q.vs_outcomes = p.vs_outcomes
Proof
  strip_tac >> drule_all cert_trial_guard_keeps_state >> strip_tac >>
  imp_res_tac step_proxy_create_ok >> gvs[] >>
  qpat_x_assum `exec_create _ (_ with vs_vars := _) _ _ _ _ = _` mp_tac >>
  qpat_x_assum `exec_create _ s _ _ _ _ = _` mp_tac >>
  simp[exec_create_def, proxy_create_def, mk_inst_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[update_var_def, venom_create_request_def, read_memory_def]
QED

(* ===== asm: request agreement for any size and salt ===== *)

Theorem cert_create_request_agree:
  t.as_accounts = s.vs_accounts /\ t.as_transient = s.vs_transient /\
  (!i. i < w2n sz ==> read_byte (w2n off + i) t.as_memory =
                      read_byte (w2n off + i) s.vs_memory) ==>
  asm_create_request t v (w2n off) (w2n sz) salt =
  venom_create_request s v off sz salt
Proof
  strip_tac >>
  `TAKE (w2n sz) (DROP (w2n off)
     (asm_expand_memory (w2n off + w2n sz) t.as_memory)) =
   read_memory (w2n off) (w2n sz) s` by
    (simp_tac pure_ss [expanded_slice_padded_range, LESS_EQ_REFL,
       read_memory_def, venom_returndata_read_byte] >>
     irule GENLIST_CONG >> simp[ADD_COMM]) >>
  asm_simp_tac bool_ss [asm_create_request_def, venom_create_request_def,
                        LET_THM]
QED

(* The asm CREATE after the guard issues the source-order run's request k:
   its history after the step is the source-order run's. *)
Theorem cert_trial_first_create_asm_request_k:
  step_inst_base hoisted_load s = OK s1 /\ step_inst_base cert_gt s1 = OK s2 /\
  step_inst_base cert_assert s2 = OK s3 /\
  step_inst_base proxy_create s = OK p /\
  lookup_var "proxy_buf" s3 = SOME off /\
  t.as_stack = 0w::off::54w::stk /\ ~t.as_call_ctx.cc_static /\
  t.as_outcomes = s3.vs_outcomes /\ s3.vs_outcomes = oc::rest /\
  t.as_requests = s3.vs_requests /\
  t.as_accounts = s3.vs_accounts /\ t.as_transient = s3.vs_transient /\
  (!i. i < 54 ==> read_byte (w2n off + i) t.as_memory =
                   read_byte (w2n off + i) s3.vs_memory) ==>
  ?u. asm_step lo otp (AsmOp "CREATE") t = AsmOK u /\
      u.as_requests = p.vs_requests /\ u.as_outcomes = p.vs_outcomes
Proof
  strip_tac >> drule_all cert_trial_guard_keeps_state >> strip_tac >>
  drule_all create_trial_proxy_request >> strip_tac >>
  `t.as_outcomes = oc::rest` by simp[] >>
  drule_all create_trial_proxy_step >>
  disch_then (qspecl_then [`otp`, `lo`] strip_assume_tac) >>
  qexists_tac `u` >> imp_res_tac step_proxy_create_ok >> gvs[] >>
  drule_all create_trial_proxy_venom_step >> strip_tac >>
  gvs[venom_create_request_def, read_memory_def]
QED

(* ===== CREATE2: the same rows with a fourth operand ===== *)

Triviality asm_step_create2:
  asm_step lo otp (AsmOp "CREATE2") s = asm_exec_create2 s
Proof
  simp[asm_step_asmop, asm_step_op_def, asm_step_arith_def] >>
  simp[asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_step_extcall_def]
QED

Theorem cert_create2_step:
  t.as_stack = v::off::sz::salt::stk /\ ~t.as_call_ctx.cc_static /\
  w2n sz <= 2 * max_code_size /\ t.as_outcomes = oc::rest ==>
  ?u. asm_step lo otp (AsmOp "CREATE2") t = AsmOK u /\
      u.as_pc = SUC t.as_pc /\
      u.as_requests = t.as_requests ++
        [asm_create_request t v (w2n off) (w2n sz) (SOME salt)] /\
      u.as_outcomes = rest /\ TL u.as_stack = stk /\
      (!i. read_byte i u.as_memory = read_byte i t.as_memory)
Proof
  simp[asm_step_create2, asm_exec_create2_def, asm_consume_create_outcome_def,
       take_outcome_def, asm_create_request_def, computed_precompile_def] >>
  strip_tac >>
  simp[asm_next_def, record_request_def, adopt_outcome_def,
       asm_call_memory_def, read_byte_expand] >>
  rw[read_byte_expand]
QED

Theorem cert_create2_venom_step:
  s.vs_outcomes = oc::rest /\
  exec_create inst s v off sz (SOME salt) = OK u ==>
  u.vs_requests = s.vs_requests ++ [venom_create_request s v off sz (SOME salt)] /\
  u.vs_outcomes = rest
Proof
  simp[exec_create_def, AllCaseEqs(), take_outcome_def,
       venom_create_request_def, computed_precompile_def] >>
  strip_tac >> gvs[update_var_def, record_request_def]
QED

(* The stop row: an oversized CREATE2 faults in asm and halts in Venom,
   and neither run records a request. *)
Theorem cert_create2_oversize:
  t.as_stack = v::off::sz::salt::stk /\ w2n sz > 2 * max_code_size /\
  inst.inst_outputs = [out] ==>
  asm_step lo otp (AsmOp "CREATE2") t = AsmFault (t with as_returndata := []) /\
  exec_create inst s v off sz (SOME salt) =
    Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  simp[asm_step_create2, asm_exec_create2_def, exec_create_def]
QED

(* The asm CREATE2 issues the same request as the Venom CREATE2 once the
   accounts, transient storage and the window's bytes agree. *)
Theorem cert_create2_request_k:
  t.as_stack = v::off::sz::salt::stk /\ ~t.as_call_ctx.cc_static /\
  t.as_outcomes = s.vs_outcomes /\ s.vs_outcomes = oc::rest /\
  t.as_requests = s.vs_requests /\
  t.as_accounts = s.vs_accounts /\ t.as_transient = s.vs_transient /\
  (!i. i < w2n sz ==> read_byte (w2n off + i) t.as_memory =
                      read_byte (w2n off + i) s.vs_memory) /\
  exec_create inst s v off sz (SOME salt) = OK s1 ==>
  ?u. asm_step lo otp (AsmOp "CREATE2") t = AsmOK u /\
      u.as_requests = s1.vs_requests /\ u.as_outcomes = s1.vs_outcomes
Proof
  strip_tac >>
  `w2n sz <= 2 * max_code_size` by
    (qpat_x_assum `exec_create _ _ _ _ _ _ = _` mp_tac >>
     simp[exec_create_def, AllCaseEqs()] >> rpt strip_tac >> fs[]) >>
  drule_all cert_create_request_agree >>
  disch_then (qspecl_then [`v`, `SOME salt`] assume_tac) >>
  `t.as_outcomes = oc::rest` by simp[] >>
  drule_all cert_create2_step >>
  disch_then (qspecl_then [`otp`, `lo`] strip_assume_tac) >>
  drule_all cert_create2_venom_step >> strip_tac >>
  qexists_tac `u` >> gvs[]
QED
