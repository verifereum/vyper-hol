(* The exec clause is independent of the implementation of abort endpoints.
 * Its two endpoint contracts are explicit, closed hypotheses. *)
Theory o1LowerDloadRequestExec
Ancestors
  o1LowerDloadRequestRunner o1LowerDloadRunnerExec
  o1LowerDloadNonCallContinuation o1LowerDloadRunnerEndpoints
  o1LowerDloadUnchangedFetch o1LowerDloadRunnerBoundary
  o1ContractSimplifyCfg o1ContractSimplifyCfgSrcFrame o1PassContract
  ptrDiscipline o1SafeUpto dretDesugarDefs opcodeClass o1PassLift
  o1LowerDloadJointRelation o1LowerDloadOccurrence passSimulationDefs
  venomExecSemantics venomExecProps venomInstProps venomInst venomWf
  contextCodegenRel list

val ldRequestExecClause = fst (dest_conj (snd (dest_conj (fst (dest_imp
  (concl ld_request_runner_induction))))));
val ldRequestPacket = fst (strip_comb (fst (dest_imp
  (concl ld_request_runner_packet_terminates))));
val ldAbortEndpoint = ``
  !vs C C' lo D stk PG G tn fn inst s t n a U B HP H sites X ts fuel reason s1.
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  o1_ctx_shape C /\ ptr_discipline F lo C vs /\ opaque_use_ok fn /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?fn' bb' t1. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block fuel C' bb' t = Abort reason t1 /\
    LIST_REL (request_agree_except D) s1.vs_requests t1.vs_requests``;
val ldForwardEndpoint = ``
  !vs C C' lo D stk PG G tn fn inst s t n a U B HP H sites X ts bb fuel r.
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline F lo C vs /\ opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = r /\ terminates r ==>
  ?fn' bb' reason s1 t1. r = Abort reason s1 /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block fuel C' bb' t = Abort reason t1 /\
    LIST_REL (request_agree_except D) s1.vs_requests t1.vs_requests``;

(* Specialize the cut-sensitive leaves to the whole run. *)
fun ld_whole th = SIMP_RULE bool_ss [gas_cut_whole]
  (Q.INST [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`] th);

Theorem ld_request_runner_exec_conditional:
  ^ldAbortEndpoint /\ ^ldForwardEndpoint ==> ^ldRequestExecClause
Proof
  strip_tac >>
  qabbrev_tac `RR = ^ldRequestPacket` >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[] >>
  `active_inst fn i s` by
    (drule ld_joint_source >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `ptr_discipline_upto F lo (SUC (LENGTH vs.vs_gas_readings)) C vs /\
   taint_within_upto F D (SUC (LENGTH vs.vs_gas_readings)) C vs /\
   fmp_free_ctx C` by fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  `ptr_discipline F lo C vs` by metis_tac[ptr_discipline_upto_all] >>
  Cases_on `decode_stop G tn fn s` >- suspend "decode_abort" >>
  Cases_on `i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s`
  >- (fs[] >>
      `exec_block fuel C bb s = exec_block fuel C bb s` by simp[] >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      gvs[Abbr `RR`, ld_request_result_rel_abort]) >>
  Cases_on `step_inst fuel C i s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "ret"
  >> qpat_x_assum `terminates _` mp_tac >>
  simp[Once exec_block_def, terminates_def]
QED

Resume ld_request_runner_exec_conditional[decode_abort]:
  `mem_inv dload_headroom_ok C vs` by fs[o1_safe_upto_def] >>
  drule_all ld_joint_decode_abort_prefix >> strip_tac >>
  mp_tac (Q.INST [`owner` |-> `fn.fn_name`] ld_decode_abort_observations) >>
  simp[] >> disch_then (qx_choose_then `source_post` strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `bb` |-> `bb'`, `C` |-> `C'`,
                  `s` |-> `t`, `owner` |-> `fn'.fn_name`]
    ld_decode_abort_observations) >> simp[] >>
  disch_then (qx_choose_then `target_post` strip_assume_tac) >>
  `LIST_REL (request_agree_except D) s.vs_requests t.vs_requests` by
    fs[ld_joint_boundary_def, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  gvs[Abbr `RR`, ld_request_result_rel_abort]
QED

Resume ld_request_runner_exec_conditional[ok]:
  `~v.vs_halted` by metis_tac[ld_step_ok_halted] >>
  Cases_on `is_terminator i.inst_opcode`
  >- (drule_all (ld_whole ld_runner_branch_endpoint) >> strip_tac >>
      `exec_block fuel C bb s = OK v` by simp[Once exec_block_def] >>
      fs[Abbr `RR`] >> metis_tac[]) >>
  `v.vs_current_bb = s.vs_current_bb /\
   v.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address` by
    (conj_tac >- metis_tac[step_preserves_control_flow] >>
     metis_tac[ld_step_ok_call_ctx]) >>
  `terminates (exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx))` by
    (qpat_x_assum `terminates (exec_block fuel C bb s)` mp_tac >>
     simp[Once exec_block_def]) >>
  Cases_on `i.inst_opcode = INVOKE` >- suspend "call_ok" >>
  `~in_revert_forward fn s` by
    (spose_not_then assume_tac >>
     fs[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
     gvs[] >> fs[is_terminator_def]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] (ld_whole ld_joint_noncall_continue_static)) >>
  strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME inst2` by
    (qpat_x_assum `active_inst fn inst2 _` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb''` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG (step_prov PG G i v) (step_taint i s v tn) fn inst2
      (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule (SIMP_RULE (srw_ss()) []
       (Q.SPEC `F` ptrDisciplineTheory.frame_reachable_while_next)) >>
     metis_tac[]) >>
  qpat_x_assum `!s''. _` (qspec_then `v` mp_tac) >> simp[] >>
  disch_then (drule_all_then strip_assume_tac) >>
  `tnext.vs_current_bb = t.vs_current_bb` by
    (fs[ld_joint_boundary_def, ld_joint_frame_def, ld_joint_control_def] >>
     metis_tac[]) >>
  `exec_block fuel C bb s =
   exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  gvs[] >> simp[]
QED

Resume ld_request_runner_exec_conditional[halt]:
  rename1 `step_inst fuel C i s = Halt se` >>
  `exec_block fuel C bb s = Halt se` by simp[Once exec_block_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[terminates_def] >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
      drule_all ld_joint_unchanged_fetch >> strip_tac >>
      `exec_block fuel C' bb' t = Halt te` by simp[Once exec_block_def] >>
      gvs[Abbr `RR`]) >>
  drule_all (SIMP_RULE bool_ss [PULL_EXISTS] (ld_whole ld_runner_halt_endpoint)) >>
  strip_tac >>
  gvs[Abbr `RR`, ld_request_result_rel_halt]
QED

Resume ld_request_runner_exec_conditional[abort]:
  rename1 `step_inst fuel C i s = Abort reason se` >>
  `exec_block fuel C bb s = Abort reason se` by simp[Once exec_block_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[terminates_def] >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
      drule_all ld_joint_unchanged_fetch >> strip_tac >>
      `exec_block fuel C' bb' t = Abort reason te` by simp[Once exec_block_def] >>
      gvs[Abbr `RR`]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs[Abbr `RR`, ld_request_result_rel_abort]
QED

Resume ld_request_runner_exec_conditional[ret]:
  rename1 `step_inst fuel C i s = IntRet ir se` >>
  `exec_block fuel C bb s = IntRet ir se` by simp[Once exec_block_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[terminates_def] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by
    (drule ld_joint_source >> strip_tac >>
     drule occ_frame_reachable_annotation >> simp[]) >>
  `MEM i (fn_insts fn)` by
    (fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  `i.inst_opcode = RET` by (drule_all ld_fmp_free_intret_ret >> simp[]) >>
  drule_all (ld_whole ld_runner_ret_endpoint) >> strip_tac >>
  fs[Abbr `RR`] >> metis_tac[]
QED

Resume ld_request_runner_exec_conditional[call_ok]:
  gvs[terminates_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` by simp[] >>
  drule_all ld_joint_unchanged_fetch >> strip_tac >>
  `wf_function fn` by
    (drule ld_joint_source >> strip_tac >> drule occ_frame_reachable_annotation >>
     strip_tac >> fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG Gr tnr fn next (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `ld_joint_boundary vs C C' lo D stk PG Gr tnr fn next _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP ld_joint_source) >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     drule_all o1LowerDloadRunnerBoundaryTheory.ld_runner_invoke_before_decode >> simp[]) >>
  `get_instruction bb (SUC s.vs_inst_idx) = SOME next` by
    (qpat_x_assum `active_inst fn next _` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb''` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `t1.vs_current_bb = t.vs_current_bb` by
    (fs[ld_joint_boundary_def, ld_joint_frame_def, ld_joint_control_def] >>
     metis_tac[]) >>
  gvs[] >>
  `exec_block fuel C bb s =
   exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  `exec_block fuel C' bb' t =
   exec_block fuel C' bb' (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  simp[]
QED
Finalise ld_request_runner_exec_conditional
