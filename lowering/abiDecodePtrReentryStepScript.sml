(* Transport pointer checks and ghost updates across decoder reentry. *)
Theory abiDecodePtrReentryStep
Ancestors
  abiDecodePtrReentryObservations abiDecoderVarSequence abiDecoderVarExtend
  abiDecoderAbortReentry ptrSafeRun ptrDiscipline contextCodegenRel codegenRel
  venomExecSemantics venomState venomInst list

Theorem abi_decode_ptr_reentry_revert[local]:
  abi_decoder_vars_extend extras s t ==>
  (in_revert_forward fn s <=> in_revert_forward fn t)
Proof
  strip_tac >> drule abi_decode_ptr_reentry_frame >> strip_tac >>
  simp[in_revert_forward_def, active_inst_def]
QED

Theorem abi_decode_ptr_reentry_access[local]:
  abi_decoder_vars_extend extras s t /\ abi_decoder_inputs_defined inst s ==>
  (access_ok lo G fn inst s <=> access_ok lo G fn inst t)
Proof
  strip_tac >>
  drule abi_decode_ptr_reentry_eval >> disch_then drule >> strip_tac >>
  drule_all abi_decode_ptr_reentry_read_ranges >> strip_tac >>
  drule_all abi_decode_ptr_reentry_write_ranges >> strip_tac >>
  drule abi_decode_ptr_reentry_revert >> strip_tac >>
  simp[access_ok_def] >> metis_tac[MEM]
QED

Theorem abi_decode_ptr_reentry_taint_ok[local]:
  abi_decoder_vars_extend extras s t /\ abi_decoder_inputs_defined inst s ==>
  (taint_ok fn tn inst s <=> taint_ok fn tn inst t)
Proof
  strip_tac >>
  drule abi_decode_ptr_reentry_eval >> disch_then drule >> strip_tac >>
  drule_all abi_decode_ptr_reentry_read_ranges >> strip_tac >>
  drule abi_decode_ptr_reentry_revert >> strip_tac >>
  `!op b. inst.inst_operands = [op;b] \/ inst.inst_operands = [b;op] ==>
          eval_operand b t = eval_operand b s` by (rpt strip_tac >> gvs[]) >>
  `!op b. (inst.inst_operands = [op;b] \/ inst.inst_operands = [b;op]) /\
          op_taint tn b = {} /\
          (eval_operand b s = SOME 0w \/ eval_operand b s = SOME 1w) <=>
          (inst.inst_operands = [op;b] \/ inst.inst_operands = [b;op]) /\
          op_taint tn b = {} /\
          (eval_operand b t = SOME 0w \/ eval_operand b t = SOME 1w)` by
    (rpt gen_tac >>
     Cases_on `inst.inst_operands = [op;b] \/ inst.inst_operands = [b;op]` >>
     simp[] >> first_x_assum drule >> simp[]) >>
  asm_rewrite_tac[taint_ok_def]
QED

Theorem abi_decode_ptr_reentry_prov:
  abi_decoder_vars_extend extras u v /\ abi_decoder_reentry_opcode inst.inst_opcode ==>
  step_prov PG G inst u = step_prov PG G inst v
Proof
  strip_tac >> drule abi_decoder_vars_extend_observations >> strip_tac >>
  fs[abi_decoder_reentry_opcode_def] >>
  simp[step_prov_def, out_prov_def]
QED

Theorem abi_decode_ptr_reentry_new_site[local]:
  abi_decoder_vars_extend extras s t /\ abi_decoder_vars_extend more u v ==>
  new_site_bytes s u = new_site_bytes t v
Proof
  strip_tac >>
  imp_res_tac abi_decoder_vars_extend_observations >>
  imp_res_tac abi_decode_ptr_reentry_frame >> simp[new_site_bytes_def]
QED

Theorem abi_decode_ptr_reentry_taint:
  abi_decoder_vars_extend extras s t /\ abi_decoder_inputs_defined inst s /\
  abi_decoder_vars_extend more u v /\ abi_decoder_reentry_opcode inst.inst_opcode ==>
  step_taint inst s u tn = step_taint inst t v tn
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t`
    by metis_tac[abi_decode_ptr_reentry_eval] >>
  drule_all abi_decode_ptr_reentry_write_ranges >> strip_tac >>
  `new_site_bytes s u = new_site_bytes t v`
    by metis_tac[abi_decode_ptr_reentry_new_site] >>
  fs[abi_decoder_reentry_opcode_def] >>
  simp[step_taint_def, mem_taint_def, step_writes_def, adopt_reset_def,
       store_taint_def, imm_taint_def] >>
  namedCases_on `inst.inst_operands` ["", "a rest"] >>
  gvs[written_taint_def, out_taint_def] >>
  namedCases_on `rest` ["", "b tail"] >>
  gvs[written_taint_def, out_taint_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `tail` ["", "c ending"] >>
  gvs[written_taint_def, out_taint_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `ending` >>
  gvs[written_taint_def, out_taint_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem abi_decode_ptr_reentry_check_frame[local]:
  abi_decoder_vars_extend extras s t ==>
  s.vs_requests = t.vs_requests /\ s.vs_call_ctx = t.vs_call_ctx /\
  s.vs_accounts = t.vs_accounts /\ s.vs_transient = t.vs_transient /\
  s.vs_allocas = t.vs_allocas /\ s.vs_initial_fmp = t.vs_initial_fmp /\
  s.vs_fmp = t.vs_fmp
Proof
  strip_tac >> drule abi_decoder_vars_extend_restore >>
  disch_then (mp_tac o AP_TERM ``\z:venom_state.
    (z.vs_requests,z.vs_call_ctx,z.vs_accounts,z.vs_transient,
     z.vs_allocas,z.vs_initial_fmp,z.vs_fmp)``) >> simp[]
QED

Theorem abi_decode_ptr_reentry_inst:
  abi_decoder_vars_extend extras s t /\ abi_decoder_reentry_opcode inst.inst_opcode /\
  step_inst_base inst s = OK u /\ ptr_inst_ok D lo fuel ctx fn G tn inst s ==>
  ptr_inst_ok D lo fuel ctx fn G tn inst t
Proof
  strip_tac >> drule_all abi_decoder_step_inputs_defined >> strip_tac >>
  drule_all abi_decoder_step_vars_extend >> strip_tac >>
  drule_all abi_decode_ptr_reentry_access >> strip_tac >>
  drule_all abi_decoder_reentry_non_invoke >> strip_tac >>
  `step_inst fuel ctx inst s = OK u` by simp[step_inst_non_invoke] >>
  rename1 `step_inst_base inst t = OK v` >>
  `step_inst fuel ctx inst t = OK v` by simp[step_inst_non_invoke] >>
  qpat_assum `abi_decoder_vars_extend extras s t`
    (strip_assume_tac o MATCH_MP abi_decode_ptr_reentry_check_frame) >>
  qpat_assum `abi_decoder_vars_extend extras u v`
    (strip_assume_tac o MATCH_MP abi_decode_ptr_reentry_check_frame) >>
  qpat_x_assum `ptr_inst_ok D lo fuel ctx fn G tn inst s`
    (strip_assume_tac o REWRITE_RULE [ptr_inst_ok_def]) >>
  rewrite_tac[ptr_inst_ok_def] >>
  conj_tac >-
    (qpat_assum `!lo fn G. access_ok lo G fn inst s <=> _`
       (qspecl_then [`lo`, `fn`, `G`] (irule o iffLR)) >> simp[]) >>
  conj_tac >-
    (drule_all (INST_TYPE [``:'a`` |-> ``:ir_function``]
       abi_decode_ptr_reentry_taint_ok) >>
     disch_then (fn th => pure_rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
  conj_tac >-
    (strip_tac >> qpat_x_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` drule >>
     simp[allocas_below_fmp_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `inst.inst_opcode <> INVOKE ==> _` mp_tac >>
  simp[]
QED

Theorem abi_decode_ptr_reentry_revert_inst:
  abi_decoder_vars_extend extras s t /\ abi_decoder_reentry_opcode inst.inst_opcode /\
  step_inst_base inst s = Abort Revert_abort u /\
  ptr_inst_ok D lo fuel ctx fn G tn inst s ==>
  ptr_inst_ok D lo fuel ctx fn G tn inst t
Proof
  strip_tac >> drule_all abi_decoder_revert_inputs >> strip_tac >>
  drule_all abi_decoder_revert_vars_extend >> strip_tac >>
  drule_all abi_decode_ptr_reentry_access >> strip_tac >>
  drule_all abi_decoder_reentry_non_invoke >> strip_tac >>
  rename1 `step_inst_base inst t = Abort Revert_abort v` >>
  `step_inst fuel ctx inst t = Abort Revert_abort v` by
    simp[step_inst_non_invoke] >>
  drule abi_decode_ptr_reentry_check_frame >> strip_tac >>
  qpat_x_assum `ptr_inst_ok D lo fuel ctx fn G tn inst s`
    (strip_assume_tac o REWRITE_RULE [ptr_inst_ok_def]) >>
  simp[ptr_inst_ok_def] >>
  conj_tac >-
    (qpat_assum `!lo fn G. access_ok lo G fn inst s <=> _`
       (qspecl_then [`lo`, `fn`, `G`] (irule o iffLR)) >> simp[]) >>
  conj_tac >-
    (drule_all (INST_TYPE [``:'a`` |-> ``:ir_function``]
       abi_decode_ptr_reentry_taint_ok) >>
     disch_then (fn th => pure_rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
  strip_tac >> qpat_x_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` drule >>
  simp[allocas_below_fmp_def] >> strip_tac >> first_assum ACCEPT_TAC
QED
