Theory createRulesSourceCutTrial
Ancestors
  compileVyper venomPipelineDriver vyperAST venomCompilerTypes compileUnit
  venomExecSemantics venomCallOracleDefs venomState venomInst
  extCallOracle vyperCreate vyperCallOutcome vyperValue vfmExecution
  words list alist integer_word finite_map option
  e2eRequestCutDefs contextRawReachable contextCodegenRel unitMemInv
  unitTransformDefs memSafeRun venomMemProofs venomInstProofs1 venomInstProofs
  opcodeClass stepWriteFootprintBase dftGasRequestObservation rich_list
  arithmetic venomExecProofs venomMemProps frameAllocationEffects fragExec codegenRel
  oracleExecProps
Libs finite_mapLib computeLib intReduce wordsLib

(* Continue this one edge using the target's own failure snapshot. *)
Theorem exhausted_create_shadow_step:
  inst.inst_outputs = [out] /\ s.vs_outcomes = [] /\
  w2n sz <= 2 * max_code_size /\
  rq = venom_create_request s value offset sz salt ==>
  exec_create inst (s with vs_outcomes := [failed_outcome rq]) value offset sz salt =
    OK (update_var out 0w (s with <|vs_requests := s.vs_requests ++ [rq];
                                    vs_returndata := []|>))
Proof
  strip_tac >> gvs[] >>
  Cases_on `salt` >>
  simp[exec_create_def, venom_create_request_def, venomStateTheory.read_memory_def,
       failed_outcome_def, take_outcome_def, computed_precompile_def,
       record_request_def, adopt_outcome_def, adopt_outcome_deletions_def,
       update_var_def] >>
  simp[venom_state_component_equality]
QED

Theorem exhausted_create_cannot_issue_request_site_step:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\ s.vs_outcomes = [] ==>
  step_inst fuel ctx i s <> OK t
Proof
  strip_tac >> gvs[step_inst_non_invoke, step_inst_base_def, exec_create_def,
                    AllCaseEqs()]
QED

Theorem exhausted_soft_create_source_stops:
  es.outcomes = SOME [] ==>
  create_oracle_result salt value initcode F es =
    (INR (Error (RuntimeError "take_create_outcome")), es)
Proof
  simp[create_oracle_result_def, take_create_outcome_exhausted]
QED

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val witness = ``
  [FunctionDecl External Nonpayable F F "f" [("t", BaseT AddressT)] [] NoneT
     [Assert (Builtin (BaseT BoolT) (Bop NotEq)
       [Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F F [])
          [Name (BaseT AddressT) "t"; Literal (BaseT (UintT 256)) (IntL 0)] NONE;
        Name (BaseT AddressT) "t"]) AssertBare]]``

val lowering = ``lower_vyper_runtime_unit ^witness
    (THE (resolve_o1_policy (o1_policy all_capabilities)))``
val lowered = EVAL lowering
val unit = optionSyntax.dest_some (rhs (concl lowered))
val ctx = rhs (concl (EVAL ``(^unit).cu_context``))
val [func] = listSyntax.dest_list (rhs (concl (EVAL ``(^ctx).ctx_functions``))) |> #1
val func_blocks = EVAL ``(^func).fn_blocks``
val blocks = rhs (concl func_blocks)
fun block name = optionSyntax.dest_some
  (rhs (concl (EVAL ``lookup_block ^(stringSyntax.fromMLstring name) ^blocks``)))
val body = block "fn_f"
val body_insts = #1 (listSyntax.dest_list (rhs (concl (EVAL ``(^body).bb_instructions``))))
val assert_targets = map (fn name => EVAL
  ``lookup_block ^(stringSyntax.fromMLstring name) ^blocks``)
  ["@assert_ok_4", "@assert_fail_5"]

val _ = save_thm ("one_arg_assert_raw_lowering", lowered)

Triviality proxy_in_block:
  active_inst ^func i s /\ s.vs_current_bb = "fn_f" ==>
  s.vs_inst_idx < 27 /\ i = EL s.vs_inst_idx (^body).bb_instructions
Proof
  simp[active_inst_def] >> strip_tac >> gvs[]
QED

Triviality no_phi_entry_index:
  (!bb. MEM bb f.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  enters_block f s t ==> t.vs_inst_idx = 0
Proof
  rw[enters_block_def] >> simp[] >> metis_tac[lookup_block_MEM]
QED

Triviality reachable_inside_block_previous:
  raw_reachable vs ctx f i t /\ 0 < t.vs_inst_idx /\
  (!bb. MEM bb f.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) ==>
  ?j s u fuel.
    raw_reachable vs ctx f j s /\ active_inst f j s /\
    ~is_terminator j.inst_opcode /\ step_inst fuel ctx j s = OK u /\
    t = u with vs_inst_idx := SUC s.vs_inst_idx /\
    t.vs_current_bb = s.vs_current_bb
Proof
  strip_tac >> qpat_x_assum `raw_reachable _ _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [raw_reachable_cases]) >> gvs[] >>
  imp_res_tac no_phi_entry_index >> gvs[] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  goal_assum (drule_at Any) >> simp[] >> goal_assum (drule_at Any) >> simp[]
QED

Definition trial_slot_range_def:
  trial_slot_range p s <=>
    !off. eval_operand p s = SOME off ==>
      w2n off + 32 <= s.vs_alloca_next \/
      w2n s.vs_initial_fmp <= w2n off /\ w2n off + 32 <= w2n s.vs_fmp
End

Triviality proxy_mid_block_insts:
  !j. j < 22 ==> 14 <= j ==>
     (EL j (^body).bb_instructions).inst_opcode <> INVOKE /\
     (EL j (^body).bb_instructions).inst_opcode <> DALLOCA /\
     (EL j (^body).bb_instructions).inst_opcode <> SETFMP /\
     ~MEM "%11" (EL j (^body).bb_instructions).inst_outputs
Proof
  CONV_TAC (TOP_DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]
QED

Triviality proxy_no_phis:
  !bb. MEM bb (^func).fn_blocks ==> phi_prefix_length bb.bb_instructions = 0
Proof
  rpt strip_tac >> gvs[phi_prefix_length_def]
QED

Triviality slot_range_after_mid_step:
  trial_slot_range (Var x) s /\ ~MEM x i.inst_outputs /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP /\
  step_inst fuel ctx i s = OK u ==>
  trial_slot_range (Var x) (u with vs_inst_idx := k)
Proof
  strip_tac >> gvs[step_inst_non_invoke] >>
  drule_all step_inst_base_preserves_all >> strip_tac >>
  `lookup_var x u = lookup_var x s` by metis_tac[] >>
  `s.vs_alloca_next <= u.vs_alloca_next /\ u.vs_fmp = s.vs_fmp` by
    (Cases_on `i.inst_opcode = ALLOCA`
     >- (gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
         metis_tac[exec_alloca_preserves_fmp, exec_alloca_alloca_next_mono]) >>
     `~is_alloca_op i.inst_opcode` by (Cases_on `i.inst_opcode` >> gvs[is_alloca_op_def]) >>
     qspecl_then [`i`,`s`,`u`] mp_tac step_inst_base_preserves_alloca_next >> simp[]) >>
  gvs[trial_slot_range_def, eval_operand_def, lookup_var_def] >> metis_tac[LESS_EQ_TRANS]
QED

Triviality proxy_cut_has_slot_range:
  !n i s.
    raw_safe_rq_upto D 0 k ctx vs /\ raw_reachable vs ctx ^func i s /\
    request_cut k s /\ s.vs_current_bb = "fn_f" /\
    s.vs_inst_idx = 14 + n /\ n <= 8 ==>
    trial_slot_range (Var "%11") s
Proof
  Induct
  >- (rpt strip_tac >> imp_res_tac raw_reachable_active >>
      drule_all proxy_in_block >> strip_tac >> gvs[] >>
      qpat_assum `raw_safe_rq_upto _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [raw_safe_rq_upto_def]) >>
      qpat_assum `!f i s. raw_reachable _ _ f i s /\ request_cut _ s ==> _`
        (drule_all_then strip_assume_tac) >>
      fs[raw_mem_ok_def, inst_mem_ok_in_fn_def] >-
        (Cases_on `eval_operand (Var "%11") s` >>
         gvs[trial_slot_range_def, inst_mem_below_frontiers_def,
             source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
      `lookup_block "fn_f" (^func).fn_blocks = SOME ^body` by EVAL_TAC >> gvs[] >>
      `get_instruction ^body 14 = SOME ^(List.nth (body_insts,14))` by EVAL_TAC >>
      drule_all revert_forward_at_opcode >> simp[]) >>
  rpt strip_tac >> drule reachable_inside_block_previous >>
  simp[proxy_no_phis] >> strip_tac >>
  rename1 `step_inst fuel ctx j p = OK u` >>
  `p.vs_current_bb = "fn_f" /\ p.vs_inst_idx = 14 + n` by (gvs[] >> decide_tac) >>
  drule_all proxy_in_block >> strip_tac >>
  `p.vs_inst_idx < 22 /\ 14 <= p.vs_inst_idx` by decide_tac >>
  `j.inst_opcode <> INVOKE /\ j.inst_opcode <> DALLOCA /\ j.inst_opcode <> SETFMP /\
    ~MEM "%11" j.inst_outputs` by metis_tac[proxy_mid_block_insts] >>
  `request_cut k p` by
    (drule_all step_inst_requests_prefix >> strip_tac >>
     imp_res_tac IS_PREFIX_LENGTH >> fs[request_cut_def] >> decide_tac) >>
  `n <= 8` by decide_tac >>
  `trial_slot_range (Var "%11") p` by metis_tac[] >>
  gvs[] >> irule slot_range_after_mid_step >> simp[] >> metis_tac[]
QED

Triviality proxy_create_cursor:
  active_inst ^func i s /\ i.inst_opcode = CREATE ==>
  s.vs_current_bb = "fn_f" /\ s.vs_inst_idx = 22 /\ i = ^(List.nth (body_insts,22))
Proof
  `!bb. MEM bb ^blocks ==> !j. j < LENGTH bb.bb_instructions ==>
    (EL j bb.bb_instructions).inst_opcode = CREATE ==>
    bb.bb_label = "fn_f" /\ j = 22 /\ EL j bb.bb_instructions = ^(List.nth (body_insts,22))` by
    (simp[DISJ_IMP_THM, FORALL_AND_THM] >>
     CONV_TAC (TOP_DEPTH_CONV (numLib.BOUNDED_FORALL_CONV EVAL)) >> simp[]) >>
  strip_tac >> qpat_x_assum `active_inst _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [active_inst_def, func_blocks]) >>
  qpat_x_assum `!bb. MEM bb _ ==> !j. _` (qspec_then `bb` mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
  asm_rewrite_tac[]
QED

Definition proxy_suffix_cursor_def:
  proxy_suffix_cursor s <=>
    (s.vs_current_bb = "fn_f" /\ 23 <= s.vs_inst_idx /\ s.vs_inst_idx <= 26) \/
    ((s.vs_current_bb = "@assert_ok_4" \/ s.vs_current_bb = "@assert_fail_5") /\
     s.vs_inst_idx = 0)
End

Triviality proxy_suffix_inst:
  proxy_suffix_cursor s /\ active_inst ^func i s ==>
    (s.vs_current_bb = "fn_f" /\ s.vs_inst_idx = 23 /\ i = ^(List.nth (body_insts,23))) \/
    (s.vs_current_bb = "fn_f" /\ s.vs_inst_idx = 24 /\ i = ^(List.nth (body_insts,24))) \/
    (s.vs_current_bb = "fn_f" /\ s.vs_inst_idx = 25 /\ i = ^(List.nth (body_insts,25))) \/
    (s.vs_current_bb = "fn_f" /\ s.vs_inst_idx = 26 /\ i = ^(List.nth (body_insts,26))) \/
    i = EL 0 (^(block "@assert_ok_4")).bb_instructions \/
    i = EL 0 (^(block "@assert_fail_5")).bb_instructions
Proof
  simp[proxy_suffix_cursor_def] >> rpt strip_tac
  >- (`s.vs_inst_idx = 23 \/ s.vs_inst_idx = 24 \/ s.vs_inst_idx = 25 \/
       s.vs_inst_idx = 26` by decide_tac >> drule_all proxy_in_block >> strip_tac >> gvs[]) >>
  fs[active_inst_def] >> gvs[]
QED

Triviality proxy_suffix_next:
  proxy_suffix_cursor s /\ active_inst ^func i s /\
  ~is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u ==>
  proxy_suffix_cursor (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  u.vs_alloca_next = s.vs_alloca_next /\
  u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_fmp = s.vs_fmp /\
  lookup_var "%11" u = lookup_var "%11" s
Proof
  strip_tac >> drule_all proxy_suffix_inst >> strip_tac >> gvs[is_terminator_def] >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read1_def,
      exec_pure1_def, exec_pure2_def, AllCaseEqs(), eval_operand_def] >>
  gvs[proxy_suffix_cursor_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Triviality proxy_suffix_jump:
  proxy_suffix_cursor s /\ active_inst ^func i s /\
  is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u /\
  enters_block ^func u t ==>
  proxy_suffix_cursor t /\
  t.vs_alloca_next = s.vs_alloca_next /\
  t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp /\
  lookup_var "%11" t = lookup_var "%11" s
Proof
  strip_tac >> drule_all proxy_suffix_inst >> strip_tac >> gvs[is_terminator_def] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[jump_to_def] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp (enters_block_def :: func_blocks :: assert_targets) >>
  simp[eval_phis_no_phi, phi_prefix_length_def] >>
  strip_tac >> gvs[proxy_suffix_cursor_def, lookup_var_def]
QED

Triviality proxy_raw_single_function:
  !vs ctx f i s. raw_reachable vs ctx f i s ==>
  ctx.ctx_functions = [^func] ==> f = ^func
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt strip_tac >> imp_res_tac lookup_function_MEM >> gvs[]
QED

Triviality proxy_request_is_create:
  active_inst ^func i s /\ step_inst fuel ctx i s = OK u /\
  LENGTH s.vs_requests < LENGTH u.vs_requests ==>
  i = ^(List.nth (body_insts,22))
Proof
  `EVERY (\bb. EVERY (\j. j.inst_opcode <> INVOKE /\ j.inst_opcode <> CALL /\
        j.inst_opcode <> STATICCALL /\ j.inst_opcode <> DELEGATECALL /\
        j.inst_opcode <> CREATE2) bb.bb_instructions) ^blocks` by EVAL_TAC >>
  strip_tac >> qpat_assum `active_inst _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [active_inst_def, func_blocks]) >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  qpat_x_assum `EVERY _ _`
    (qspec_then `bb` (mp_tac o BETA_RULE) o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  asm_rewrite_tac[] >>
  disch_then (qspec_then `i` (mp_tac o BETA_RULE) o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  asm_rewrite_tac[] >> strip_tac >>
  `i.inst_opcode = CREATE` by
    (CCONTR_TAC >> `u.vs_requests = s.vs_requests` by
       metis_tac[step_inst_noninvoke_oracle] >> fs[]) >>
  drule_all proxy_create_cursor >> simp[]
QED

Triviality proxy_suffix_frame:
  !ctx f0 s0 f i s.
    frag_reachable ctx f0 s0 f i s ==>
    f0 = ^func /\ proxy_suffix_cursor s0 ==>
    f = ^func /\ proxy_suffix_cursor s /\ active_inst f i s /\
    s.vs_alloca_next = s0.vs_alloca_next /\
    s.vs_initial_fmp = s0.vs_initial_fmp /\ s.vs_fmp = s0.vs_fmp /\
    lookup_var "%11" s = lookup_var "%11" s0
Proof
  ho_match_mp_tac frag_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  disch_then strip_assume_tac
  >- asm_rewrite_tac[]
  >- (first_x_assum (drule_all_then strip_assume_tac) >>
      qpat_x_assum `f = _` SUBST_ALL_TAC >>
      drule_all_then strip_assume_tac proxy_suffix_next >>
      fs[lookup_var_def])
  >- (first_x_assum (drule_all_then strip_assume_tac) >>
      qpat_x_assum `f = _` SUBST_ALL_TAC >>
      drule_all_then strip_assume_tac proxy_suffix_jump >> simp[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac proxy_suffix_inst >>
  qpat_x_assum `_ = INVOKE` mp_tac >> simp[]
QED

Triviality proxy_suffix_memory:
  proxy_suffix_cursor s /\ active_inst ^func i s /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  trial_slot_range (Var "%11") s ==> raw_mem_ok ctx ^func i s
Proof
  strip_tac >> drule_all proxy_suffix_inst >> strip_tac >>
  gvs[raw_mem_ok_def, inst_mem_ok_in_fn_def, dalloca_no_wrap_def,
      inst_mem_below_frontiers_def, source_memory_read_ranges_def,
      source_memory_write_ranges_def, eval_operand_def, memory_range_of_operands_def] >>
  Cases_on `lookup_var "%11" s` >>
  gvs[trial_slot_range_def, eval_operand_def]
QED

(* The widened witness starts at the successor of just this CREATE.
   Both assert exits are terminal, so there is no later storage or
   request boundary in this fragment. *)
Definition proxy_failed_successor_def:
  proxy_failed_successor rq s =
    update_var "%21" 0w (s with <|
      vs_outcomes := []; vs_requests := s.vs_requests ++ [rq];
      vs_returndata := []; vs_inst_idx := SUC s.vs_inst_idx|>)
End

Theorem one_arg_assert_failed_create_edge:
  step_inst fuel ^ctx ^(List.nth (body_insts,22)) s = OK u ==>
  ?off. eval_operand (Var "%17") s = SOME off /\
    !t. t = s with vs_outcomes := [] ==>
      step_inst fuel ^ctx ^(List.nth (body_insts,22))
        (t with vs_outcomes := [failed_outcome (venom_create_request t 0w off 54w NONE)]) =
      OK ((proxy_failed_successor (venom_create_request t 0w off 54w NONE) t)
            with vs_inst_idx := t.vs_inst_idx)
Proof
  Cases_on `lookup_var "%17" s` >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operands_def,
       eval_operand_def, exec_create_def, vfmConstantsTheory.max_code_size_def] >>
  Cases_on `s.vs_call_ctx.cc_static` >> simp[] >> disch_then (K ALL_TAC) >>
  qmatch_goalsub_abbrev_tac `failed_outcome rq` >>
  `venom_create_request (s with vs_outcomes := [failed_outcome rq]) 0w x 54w NONE = rq` by
    (unabbrev_all_tac >> simp[venom_create_request_def, venomStateTheory.read_memory_def]) >>
  `rq.cr_kind = CreateCall /\ rq.cr_accounts = s.vs_accounts /\
   rq.cr_tStorage = s.vs_transient` by
    (unabbrev_all_tac >> simp[venom_create_request_def]) >>
  simp[proxy_failed_successor_def, update_var_def, failed_outcome_def,
       take_outcome_def, computed_precompile_def, record_request_def,
       adopt_outcome_def, adopt_outcome_deletions_def] >>
  simp[venom_state_component_equality]
QED

Theorem one_arg_assert_source_cut_memory:
  raw_safe_rq_upto D 0 k ^ctx vs /\
  raw_reachable vs ^ctx ^func ^(List.nth (body_insts,22)) s /\
  LENGTH s.vs_requests = k ==>
  active_inst ^func ^(List.nth (body_insts,23)) (proxy_failed_successor rq s) /\
  !f i t. frag_reachable ^ctx ^func (proxy_failed_successor rq s) f i t ==>
    raw_mem_ok ^ctx f i t
Proof
  strip_tac >> imp_res_tac raw_reachable_active >>
  drule proxy_create_cursor >> simp[] >> strip_tac >>
  `request_cut k s` by simp[request_cut_def] >>
  `trial_slot_range (Var "%11") s` by
    (`s.vs_inst_idx = 14 + 8 /\ 8 <= (8:num)` by simp[] >>
     metis_tac[Q.SPEC `8` proxy_cut_has_slot_range]) >>
  qpat_assum `raw_safe_rq_upto _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [raw_safe_rq_upto_def]) >>
  qpat_assum `!f i s. raw_reachable _ _ f i s /\ request_cut _ s ==> _`
    (drule_all_then strip_assume_tac) >>
  qpat_x_assum `raw_mem_ok _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [raw_mem_ok_def]) >>
  `proxy_suffix_cursor (proxy_failed_successor rq s)` by
    simp[proxy_suffix_cursor_def, proxy_failed_successor_def, update_var_def] >>
  conj_tac
  >- (simp[active_inst_def] >> qexists_tac `^body` >>
      simp[proxy_failed_successor_def, update_var_def]) >>
  rpt gen_tac >> strip_tac >> drule proxy_suffix_frame >> simp[] >> strip_tac >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  irule proxy_suffix_memory >>
  fs[proxy_failed_successor_def, update_var_def, trial_slot_range_def,
     eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]
QED

(* Instantiation of the existing request-site conclusion for the witness. *)
Theorem one_arg_assert_request_cut_memory:
  raw_safe_rq_upto D 0 k ^ctx vs /\ raw_reachable vs ^ctx f inst s /\
  LENGTH s.vs_requests = k /\ step_inst fuel ^ctx inst s = OK u /\
  k < LENGTH u.vs_requests ==>
  active_inst ^func ^(List.nth (body_insts,23)) (proxy_failed_successor rq s) /\
  !g i t. frag_reachable ^ctx ^func (proxy_failed_successor rq s) g i t ==>
    raw_mem_ok ^ctx g i t
Proof
  strip_tac >> drule proxy_raw_single_function >> simp[] >> strip_tac >> gvs[] >>
  imp_res_tac raw_reachable_active >> drule_all proxy_request_is_create >> strip_tac >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  irule one_arg_assert_source_cut_memory >> metis_tac[]
QED

(* The clipped state at the issuing instruction supplies its own snapshot.
   Only the issuing step is given the synthetic outcome. *)
Theorem one_arg_assert_widened_request_cut:
  raw_safe_rq_upto D 0 k ^ctx vs /\ raw_reachable vs ^ctx f inst s /\
  LENGTH s.vs_requests = k /\ step_inst fuel ^ctx inst s = OK u /\
  k < LENGTH u.vs_requests ==>
  ?off cut rq post.
    eval_operand (Var "%17") s = SOME off /\
    cut = (s with vs_outcomes := []) /\
    rq = venom_create_request cut 0w off 54w NONE /\
    step_inst fuel ^ctx inst (cut with vs_outcomes := [failed_outcome rq]) =
      OK (post with vs_inst_idx := cut.vs_inst_idx) /\
    post.vs_inst_idx = SUC cut.vs_inst_idx /\
    post.vs_outcomes = [] /\ post.vs_requests = cut.vs_requests ++ [rq] /\
    active_inst ^func ^(List.nth (body_insts,23)) post /\
    !g i t. frag_reachable ^ctx ^func post g i t ==> raw_mem_ok ^ctx g i t
Proof
  strip_tac >>
  `f = ^func` by metis_tac[proxy_raw_single_function, EVAL ``(^ctx).ctx_functions``] >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  imp_res_tac raw_reachable_active >>
  `LENGTH s.vs_requests < LENGTH u.vs_requests` by simp[] >>
  drule_all proxy_request_is_create >> strip_tac >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  drule one_arg_assert_failed_create_edge >> strip_tac >>
  qabbrev_tac `cut = s with vs_outcomes := []` >>
  qabbrev_tac `rq = venom_create_request cut 0w off 54w NONE` >>
  `proxy_failed_successor rq cut = proxy_failed_successor rq s` by
    simp[Abbr `cut`, proxy_failed_successor_def] >>
  `step_inst fuel ^ctx ^(List.nth (body_insts,22))
      (cut with vs_outcomes := [failed_outcome rq]) =
    OK ((proxy_failed_successor rq cut) with vs_inst_idx := cut.vs_inst_idx)` by
    (qpat_x_assum `!t. _ ==> _` (qspec_then `cut` mp_tac) >>
     simp[Abbr `rq`, Abbr `cut`]) >>
  `active_inst ^func ^(List.nth (body_insts,23)) (proxy_failed_successor rq s) /\
    !g i t. frag_reachable ^ctx ^func (proxy_failed_successor rq s) g i t ==>
      raw_mem_ok ^ctx g i t` by
    (irule one_arg_assert_source_cut_memory >> metis_tac[]) >>
  qexistsl [`off`, `cut`, `rq`, `proxy_failed_successor rq cut`] >>
  asm_rewrite_tac[] >>
  simp[Abbr `cut`, proxy_failed_successor_def, update_var_def]
QED
