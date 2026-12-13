Theory createCertificateFrameTrial
Ancestors
  asmSem asmIR asmOpSim asmFrameRun asmFrameSurplus asmRunBounded
  frameGas frameOutcome e2eDefs symbolResolve extCallOracle callTrace
  venomState ptrDiscipline
  words finite_map list arithmetic

(* The scheduled RETURNDATASIZE case, with q aliased to spill address 64
   and the CREATE operands specialised to the zero calldata case. *)
Definition trial_decoder_suffix_def:
  trial_decoder_suffix =
    [AsmOp "MLOAD"; AsmPush []; AsmPush []; AsmPush []; AsmOp "CREATE";
     AsmOp "RETURNDATASIZE"; AsmPush [1w]; AsmOp "XOR";
     AsmOp "DUP3"; AsmOp "MUL"; AsmOp "ISZERO";
     AsmPushLabel "revert"; AsmOp "JUMPI"; AsmOp "STOP";
     AsmLabel "revert"; AsmPush []; AsmOp "DUP1"; AsmOp "REVERT"]
End

Definition trial_decoder_labels_def:
  trial_decoder_labels = SND (compute_label_offsets trial_decoder_suffix)
End

Definition trial_decoder_pc_def:
  trial_decoder_pc = build_offset_to_pc trial_decoder_suffix
End

val trial_decoder_revert_label =
  EVAL ``FLOOKUP trial_decoder_labels "revert"``;

val trial_decoder_revert_pc =
  EVAL ``FLOOKUP trial_decoder_pc
    (THE (FLOOKUP trial_decoder_labels "revert"))``
  |> REWRITE_RULE [trial_decoder_revert_label, optionTheory.THE_DEF];

Triviality trial_push_one:
  word_of_bytes F (0w:bytes32) [1w] = 1w
Proof
  simp[byteTheory.word_of_bytes_def, byteTheory.set_byte_def,
       byteTheory.byte_index_def, byteTheory.word_slice_alt_def] >>
  blastLib.BBLAST_TAC
QED

val trial_asm_ops =
  [asm_step_asmop, asm_step_op_def, asm_step_arith_def,
   asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
   asm_step_control_def, asm_step_extcall_def, asm_step_copy_def,
   asm_step_context_def, asm_step_def, asm_next_def, asm_push_val_def,
   asm_dup_def, asm_unop_def, asm_binop_def, asm_jumpi_def, dup_table_def,
   asm_mload_def, asm_exec_create_def, asm_consume_create_outcome_def,
   asm_create_request_def, computed_precompile_def, take_outcome_def,
   adopt_outcome_def, asm_revert_op_def, LET_THM, GREATER_DEF,
   EVAL ``ALOOKUP dup_table "DUP3"``,
   EVAL ``ALOOKUP dup_table "DUP1"``,
   wordsLib.SIZES_CONV ``dimindex (:256)``,
   EVAL ``word_of_bytes F (0w:bytes32) []``,
   trial_push_one, DECIDE ``!n:num. 2 < SUC (SUC (SUC n))``];

fun trial_step n =
  PURE_REWRITE_TAC [numLib.num_CONV (numSyntax.term_of_int n)] >>
  ASM_SIMP_TAC (srw_ss()) ([Once asm_steps_def, Once create_safe_prefix_suc,
    create_safe_def,
    trial_decoder_suffix_def, trial_decoder_revert_label, trial_decoder_revert_pc,
    record_request_def, dimword_def] @ trial_asm_ops);

Theorem trial_scheduled_decoder_reverts:
  a.as_pc = 0 /\ a.as_stack = 64w::stk /\ ~a.as_call_ctx.cc_static /\
  a.as_outcomes = oc::rest /\ LENGTH oc.co_returnData = 1 ==>
  ?u. asm_steps trial_decoder_labels trial_decoder_pc
        trial_decoder_suffix 18 a = AsmRevert u /\
      u.as_requests = a.as_requests ++ [asm_create_request a 0w 0 0 NONE] /\
      u.as_returndata = [] /\ u.as_outcomes = rest
Proof
  strip_tac >>
  trial_step 18 >>
  trial_step 17 >>
  trial_step 16 >>
  trial_step 15 >>
  trial_step 14 >>
  trial_step 13 >>
  trial_step 12 >>
  trial_step 11 >>
  trial_step 10 >>
  trial_step 9 >>
  trial_step 8 >>
  trial_step 7 >>
  trial_step 6 >>
  trial_step 5 >>
  trial_step 4 >>
  trial_step 3 >>
  trial_step 2 >>
  trial_step 1 >>
  simp[asm_create_request_def]
QED

Theorem trial_scheduled_decoder_clipped_fault:
  a.as_pc = 0 /\ a.as_stack = 64w::stk /\ ~a.as_call_ctx.cc_static /\
  a.as_outcomes = [] ==>
  ?u. asm_steps trial_decoder_labels trial_decoder_pc
        trial_decoder_suffix 5 a = AsmFault u /\
      u.as_requests = a.as_requests /\ u.as_returndata = [] /\
      create_safe_prefix trial_decoder_labels trial_decoder_pc
        trial_decoder_suffix 5 a
Proof
  strip_tac >>
  trial_step 5 >> trial_step 4 >> trial_step 3 >> trial_step 2 >> trial_step 1
QED

(* Use the finalised program's concrete certificate and CREATE size rows
   directly as the input to the frame gas bound. *)
Theorem trial_certificate_gas_surplus:
  !n D. ?g. !prog data e a g' s op r t.
    g <= g' /\ g' <= frame_gas_left e /\ wf_state e /\
    asm_frame_prog_ok prog /\ asm_frame_rel prog data e a e /\
    create_safe_prefix (SND (compute_label_offsets prog))
      (build_offset_to_pc prog) prog n a /\
    (?u. asm_steps (SND (compute_label_offsets prog))
          (build_offset_to_pc prog) prog n a = AsmFault u \/
         asm_steps (SND (compute_label_offsets prog))
          (build_offset_to_pc prog) prog n a = AsmRevert u) /\
    frame_inst_at e s op /\ step_inst op s = (r,t) /\
    LENGTH t.contexts = LENGTH s.contexts ==>
    r <> INR (SOME OutOfGas) /\ D <= frame_gas_left t
Proof
  rpt gen_tac >>
  qspecl_then [`2 * dimword (:256)`, `SUC n`, `D`]
    (qx_choose_then `g` assume_tac) asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> strip_tac >>
  `g <= frame_gas_left e` by decide_tac >>
  `asm_run_bounded (SND (compute_label_offsets prog))
      (build_offset_to_pc prog) prog (2 * dimword (:256)) (SUC n) a` by
    (irule create_safe_prefix_run_bounded >> metis_tac[]) >>
  first_x_assum
    (qspecl_then [`prog`, `data`, `e`, `a`, `e`, `s`, `op`, `r`, `t`] mp_tac) >>
  simp[]
QED

Theorem trial_revert_certificate_frame:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data e a e /\
  run_call e = SOME (r,final) /\ ~frame_resource_starved e r final /\
  asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog n a = AsmRevert u ==>
  exception_outcome_rel (AssertException reason) e r final
Proof
  strip_tac >>
  qspecl_then [`n`, `prog`, `data`, `e`, `a`, `e`, `r`, `final`] mp_tac
    asm_frame_run >>
  simp[] >> strip_tac >>
  gvs[exception_outcome_rel_def] >>
  `frame_raises e Reverted` by
    (irule frame_inst_raises_frame_raises >>
     simp[vfmExecutionTheory.vfm_abort_def] >> metis_tac[]) >>
  metis_tac[]
QED


Theorem trial_scheduled_decoder_frame_reverted:
  a.as_pc = 0 /\ a.as_stack = 64w::stk /\ ~a.as_call_ctx.cc_static /\
  a.as_outcomes = oc::rest /\ LENGTH oc.co_returnData = 1 /\
  asm_frame_prog_ok trial_decoder_suffix /\
  asm_frame_rel trial_decoder_suffix data e a e /\
  run_call e = SOME (r,final) /\ ~frame_resource_starved e r final ==>
  exception_outcome_rel (AssertException reason) e r final
Proof
  strip_tac >> drule_all trial_scheduled_decoder_reverts >> strip_tac >>
  fs[trial_decoder_labels_def, trial_decoder_pc_def] >>
  metis_tac[trial_revert_certificate_frame]
QED

(* Trial alternative to the optimised request-step witness in
   call_guard_gas_link_stmt. The ordinary witness is still a separate arm. *)
Definition trial_call_guard_gas_link_opt_request_def:
  trial_call_guard_gas_link_opt_request D k pre s e prog a n <=>
    s.vs_outcomes = DROP k (MAP SND (call_trace e)) /\
    ((LENGTH (call_requests e) <= k /\
      ?u. (asm_steps (SND (compute_label_offsets prog))
             (build_offset_to_pc prog) prog n a = AsmFault u \/
           asm_steps (SND (compute_label_offsets prog))
             (build_offset_to_pc prog) prog n a = AsmRevert u) /\
          u.as_requests = call_requests e) \/
     (k < LENGTH (call_requests e) /\
      ?u. asm_steps (SND (compute_label_offsets prog))
            (build_offset_to_pc prog) prog n a = AsmOK u /\
          LENGTH u.as_requests = SUC k /\
          u.as_requests = TAKE (SUC k) (call_requests e) /\
          request_agree_except D (EL k pre) (EL k u.as_requests)))
End

Theorem trial_clipped_certificate_gas:
  !n reserve. ?g. !D k pre src e prog a data g'.
    g <= g' /\ g' <= frame_gas_left e /\ wf_state e /\
    ~a.as_call_ctx.cc_static /\ src.vs_outcomes = [] /\
    asm_frame_prog_ok prog /\ asm_frame_rel prog data e a e /\
    trial_call_guard_gas_link_opt_request D k pre src e prog a n /\
    create_safe_prefix (SND (compute_label_offsets prog))
      (build_offset_to_pc prog) prog n a ==>
    ~(?op. frame_inst_raises e OutOfGas op) /\
    (!s op r t. frame_inst_at e s op /\ step_inst op s = (r,t) /\
                LENGTH t.contexts = LENGTH s.contexts ==>
                reserve <= frame_gas_left t)
Proof
  rpt gen_tac >>
  qspecl_then [`n`, `reserve`] (qx_choose_then `g` assume_tac)
    trial_certificate_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> strip_tac >>
  `LENGTH (call_requests e) <= k` by
    fs[trial_call_guard_gas_link_opt_request_def, call_requests_def] >>
  `?u. asm_steps (SND (compute_label_offsets prog))
          (build_offset_to_pc prog) prog n a = AsmFault u \/
       asm_steps (SND (compute_label_offsets prog))
          (build_offset_to_pc prog) prog n a = AsmRevert u` by
    fs[trial_call_guard_gas_link_opt_request_def] >>
  first_x_assum
    (qspecl_then [`prog`, `data`, `e`, `a`, `g'`] mp_tac) >>
  simp[] >> strip_tac >>
  (conj_tac
   >- (simp[frame_inst_raises_def] >> rpt strip_tac >>
       `LENGTH s.contexts = LENGTH e.contexts` by fs[frame_inst_at_step] >>
       first_x_assum
         (qspecl_then [`s`, `op`, `INR (SOME OutOfGas)`, `s'`] mp_tac) >>
       simp[]) >>
   rpt strip_tac >>
   first_x_assum (qspecl_then [`s`, `op`, `r`, `t`] mp_tac) >> simp[])
QED
