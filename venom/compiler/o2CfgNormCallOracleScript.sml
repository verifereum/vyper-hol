(* Proof-only factorization of one block of execution at the INVOKE boundary. *)
Theory o2CfgNormCallOracle
Ancestors
  o2DataLayout o1PassLift venomExecSemantics venomExecProps venomInst venomState
  stateFrame finite_map opcodeClass venomInstProofs1 list arithmetic o1FrameLockstep
  passSimulationDefs
Libs
  stepInstBaseLib

(* NONE records an undefined argument: the real interpreter still checks
   function lookup first, so exact replay must preserve that error priority. *)
Definition o2_real_oracle_def:
  o2_real_oracle C labels fuel name args frame =
    case lookup_function name C.ctx_functions of
      NONE => Error "invoke: function not found"
    | SOME fn =>
        case args of
          NONE => Error "invoke: undefined argument"
        | SOME vs =>
            case setup_callee fn vs (frame with vs_labels := labels) of
              NONE => Error "invoke: empty function"
            | SOME s => run_blocks fuel C fn s
End

Definition o2_oracle_step_def:
  o2_oracle_step K inst s =
    if inst.inst_opcode <> INVOKE then step_inst_base inst s
    else
      case decode_invoke inst of
        NONE => Error "invoke: bad operand format"
      | SOME (name,ops) =>
          let args = eval_operands ops s;
              r = K name args (execution_frame (s with vs_labels := FEMPTY))
          in case args of
               NONE => (case r of Error e => Error e
                                 | _ => Error "invoke: undefined argument")
             | SOME _ => invoke_result inst.inst_outputs s
                           (result_with_labels s.vs_labels r)
End

Definition o2_oracle_exec_def:
  o2_oracle_exec K bb s =
    case get_instruction bb s.vs_inst_idx of
      NONE => Error "block not terminated"
    | SOME inst =>
        case o2_oracle_step K inst s of
          OK t =>
            if is_terminator inst.inst_opcode then
              if t.vs_halted then Halt t else OK t
            else o2_oracle_exec K bb (t with vs_inst_idx := SUC s.vs_inst_idx)
        | Halt t => Halt t
        | IntRet v t => IntRet v t
        | Abort a t => Abort a t
        | Error e => Error e
Termination
  WF_REL_TAC `measure (\(K,bb,s). LENGTH bb.bb_instructions - s.vs_inst_idx)` >>
  gvs[get_instruction_def, AllCaseEqs()]
End

Definition o2_oracle_block_def:
  o2_oracle_block K bb s =
    case eval_phis s bb.bb_instructions of
      OK t => o2_oracle_exec K bb
                (t with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    | Error e => Error e
End

Definition o2_iter_exit_def:
  o2_iter_exit (OK t) = (if t.vs_halted then Halt t else OK t) /\
  o2_iter_exit (Halt t) = Halt t /\
  o2_iter_exit (IntRet v t) = IntRet v t /\
  o2_iter_exit (Abort a t) = Abort a t /\
  o2_iter_exit (Error e) = Error e
End

Definition o2_oracle_iter_def:
  o2_oracle_iter K fn s =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => Error "block not found"
    | SOME bb => o2_iter_exit (o2_oracle_block K bb s)
End

(* At least one successful iteration. Stop on the first later cut or on a
   terminal result; do not constrain the starting label (for suffixes). *)
Definition o2_cut_chunk_def:
  (o2_cut_chunk K fn cuts 0 s r <=> F) /\
  (o2_cut_chunk K fn cuts (SUC n) s r <=>
     (case o2_oracle_iter K fn s of
        OK t => if MEM t.vs_current_bb cuts then n = 0 /\ r = OK t
                else o2_cut_chunk K fn cuts n t r
      | Error e => F
      | z => n = 0 /\ r = z))
End

Definition o2_cut_result_rel_def:
  o2_cut_result_rel R r t <=>
    case (r,t) of
      (OK s, OK u) => R s u
    | _ => frame_result_rel (result_with_labels FEMPTY r)
                            (result_with_labels FEMPTY t)
End

Definition o2_chunk_sim_def:
  o2_chunk_sim B R f g <=>
    !K s t. R s t ==>
      (terminates (o2_oracle_iter K f s) ==>
        ?n r. n <= B /\ o2_cut_chunk K g (fn_labels f) n t r /\
              o2_cut_result_rel R (o2_oracle_iter K f s) r) /\
      (!n r. o2_cut_chunk K g (fn_labels f) n t r ==>
             o2_cut_result_rel R (o2_oracle_iter K f s) r)
End

Theorem o2_labels_update_eq[simp]:
  ((s:venom_state) with vs_labels := labels) = s <=> labels = s.vs_labels
Proof
  simp[Once venom_state_component_equality]
QED

Theorem o2_step_base_labels[local]:
  result_with_labels s.vs_labels (step_inst_base inst s) = step_inst_base inst s
Proof
  Cases_on `step_inst_base inst s` >> simp[result_with_labels_def] >-
    (`step_inst 0 ARB inst s = OK v` by
       (simp[Once step_inst_def] >> Cases_on `inst.inst_opcode = INVOKE` >>
        gvs[] >> stepInstBaseLib.with_opcode_clause gvs) >>
     drule step_inst_preserves_labels_always >> simp[]) >-
    (drule step_inst_base_halt_opcodes >> strip_tac >>
     qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     stepInstBaseLib.with_opcode_clause simp >>
     simp[halt_state_def, set_returndata_def, AllCaseEqs()] >>
     strip_tac >> gvs[]) >-
    (drule step_inst_base_abort_opcodes >> strip_tac >> gvs[] >>
     qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     stepInstBaseLib.with_opcode_clause simp >>
     simp[halt_state_def, revert_state_def, set_returndata_def, AllCaseEqs(),
          exec_create_abort_iff, exec_ext_call_abort_iff,
          exec_delegatecall_abort_iff] >>
     rpt strip_tac >>
     gvs[exec_write2_def, AllCaseEqs(), halt_state_def, revert_state_def,
         set_returndata_def]) >>
  drule step_inst_base_intret_opcodes >> strip_tac >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  stepInstBaseLib.with_opcode_clause simp >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `(\(ptrs, cursor, z). _) _ = _` mp_tac >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule pack_dret_dynamic_preserves_non_memory >> simp[]
QED

Theorem o2_setup_callee_labels:
  setup_callee fn args s = SOME t ==> t.vs_labels = s.vs_labels
Proof
  simp[setup_callee_def, AllCaseEqs()] >> strip_tac >> gvs[]
QED

Theorem o2_invoke_result_labels[local]:
  result_with_labels s.vs_labels r = r ==>
  result_with_labels s.vs_labels (invoke_result outs s r) =
  invoke_result outs s r
Proof
  Cases_on `r` >> simp[invoke_result_def, result_with_labels_def] >>
  CASE_TAC >> simp[result_with_labels_def] >>
  drule o1FrameLockstepTheory.bind_outputs_labels >>
  simp[o1FrameLockstepTheory.return_state_labels]
QED

Theorem o2_run_defs_labels[local]:
  (!fuel C inst s.
    result_with_labels s.vs_labels (step_inst fuel C inst s) =
    step_inst fuel C inst s) /\
  (!fuel C bb s.
    result_with_labels s.vs_labels (exec_block fuel C bb s) =
    exec_block fuel C bb s) /\
  (!fuel C fn s.
    result_with_labels s.vs_labels (run_blocks fuel C fn s) =
    run_blocks fuel C fn s)
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "body"
  >> suspend "run"
QED

Resume o2_run_defs_labels[step]:
  rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE` >-
    (CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [step_inst_def])) >>
     Cases_on `decode_invoke inst` >> simp[result_with_labels_def] >>
     rename1 `decode_invoke inst = SOME d` >> PairCases_on `d` >>
     Cases_on `lookup_function d0 C.ctx_functions` >> simp[result_with_labels_def] >>
     Cases_on `eval_operands d1 s` >> simp[result_with_labels_def] >>
     rename1 `lookup_function d0 C.ctx_functions = SOME f` >>
     rename1 `eval_operands d1 s = SOME args` >>
     Cases_on `setup_callee f args s` >> simp[result_with_labels_def] >>
     rename1 `setup_callee f args s = SOME cs` >>
     pure_rewrite_tac[GSYM invoke_result_def] >>
     irule o2_invoke_result_labels >>
     `cs.vs_labels = s.vs_labels` by metis_tac[o2_setup_callee_labels] >>
     metis_tac[]) >>
  simp[step_inst_non_invoke, o2_step_base_labels]
QED

Resume o2_run_defs_labels[body]:
  rpt gen_tac >> strip_tac >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[result_with_labels_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `result_with_labels s.vs_labels (step_inst fuel C inst s) =
   step_inst fuel C inst s` by metis_tac[] >>
  Cases_on `step_inst fuel C inst s` >> gvs[result_with_labels_def] >>
  rename1 `step_inst fuel C inst s = OK t` >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >-
    (Cases_on `t.vs_halted` >> simp[result_with_labels_def]) >>
  first_x_assum (mp_tac o Q.SPECL [`inst`,`t`]) >> simp[]
QED

Resume o2_run_defs_labels[run]:
  rpt gen_tac >> strip_tac >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
  Cases_on `fuel` >> simp[result_with_labels_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[result_with_labels_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[result_with_labels_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  `sp.vs_labels = s.vs_labels` by metis_tac[eval_phis_preserves_labels] >>
  qmatch_goalsub_abbrev_tac `exec_block n C bb ps` >>
  `result_with_labels s.vs_labels (exec_block n C bb ps) = exec_block n C bb ps` by
    (qpat_x_assum `!k b p. _` (mp_tac o Q.SPECL [`n`,`bb`,`sp`]) >> simp[Abbr `ps`]) >>
  Cases_on `exec_block n C bb ps` >> gvs[result_with_labels_def] >>
  rename1 `exec_block n C bb ps = OK t` >>
  Cases_on `t.vs_halted` >> simp[result_with_labels_def] >>
  first_x_assum (mp_tac o Q.SPECL [`n`,`bb`,`sp`,`t`]) >> simp[Abbr `ps`]
QED

Finalise o2_run_defs_labels

Theorem o2_run_blocks_labels:
  result_with_labels s.vs_labels (run_blocks fuel C fn s) = run_blocks fuel C fn s
Proof
  simp[o2_run_defs_labels]
QED

Theorem o2_setup_callee_frame:
  setup_callee fn args ((execution_frame (s with vs_labels := FEMPTY))
                        with vs_labels := labels) =
  setup_callee fn args (s with vs_labels := labels)
Proof
  simp[setup_callee_def, execution_frame_def]
QED

Theorem o2_oracle_step_replay:
  o2_oracle_step (o2_real_oracle C s.vs_labels fuel) inst s =
  step_inst fuel C inst s
Proof
  Cases_on `inst.inst_opcode = INVOKE` >>
  simp[o2_oracle_step_def, Once step_inst_def] >>
  Cases_on `decode_invoke inst` >> simp[] >>
  rename1 `decode_invoke inst = SOME d` >> PairCases_on `d` >>
  simp[o2_real_oracle_def, o2_setup_callee_frame] >>
  Cases_on `lookup_function d0 C.ctx_functions` >>
  Cases_on `eval_operands d1 s` >> simp[invoke_result_def, result_with_labels_def] >>
  rename1 `lookup_function d0 C.ctx_functions = SOME f` >>
  rename1 `eval_operands d1 s = SOME args` >>
  Cases_on `setup_callee f args s` >> simp[result_with_labels_def] >>
  rename1 `setup_callee f args s = SOME cs` >>
  `cs.vs_labels = s.vs_labels` by metis_tac[o2_setup_callee_labels] >>
  `result_with_labels s.vs_labels (run_blocks fuel C f cs) =
   run_blocks fuel C f cs` by metis_tac[o2_run_blocks_labels] >> simp[]
QED

Theorem o2_oracle_exec_replay:
  !K bb s. K = o2_real_oracle C labels fuel /\ s.vs_labels = labels ==>
           o2_oracle_exec K bb s = exec_block fuel C bb s
Proof
  ho_match_mp_tac o2_oracle_exec_ind >> rpt gen_tac >> strip_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (SUBST_ALL_TAC o SYM)) >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [o2_oracle_exec_def])) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  simp[o2_oracle_step_replay] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction _ _ = SOME inst` >>
  Cases_on `step_inst fuel C inst s` >> simp[] >>
  rename1 `step_inst _ _ _ _ = OK t` >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  `t.vs_labels = s.vs_labels` by metis_tac[step_inst_preserves_labels_always] >>
  first_x_assum (mp_tac o Q.SPECL [`inst`,`t`]) >> simp[o2_oracle_step_replay]
QED

Theorem o2_oracle_block_replay:
  o2_oracle_block (o2_real_oracle C s.vs_labels fuel) bb s =
  run_block fuel C bb s
Proof
  simp[o2_oracle_block_def, run_block_def] >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[] >> irule o2_oracle_exec_replay >> qexists_tac `s.vs_labels` >>
  drule eval_phis_preserves_labels >> simp[]
QED

Theorem o2_oracle_iter_replay:
  o2_oracle_iter (o2_real_oracle C s.vs_labels fuel) fn s =
  case lookup_block s.vs_current_bb fn.fn_blocks of
    NONE => Error "block not found"
  | SOME bb => o2_iter_exit (run_block fuel C bb s)
Proof
  simp[o2_oracle_iter_def, o2_oracle_block_replay]
QED

Theorem o2_oracle_iter_run_blocks:
  run_blocks (SUC fuel) C fn s =
  case o2_oracle_iter (o2_real_oracle C s.vs_labels fuel) fn s of
    OK t => run_blocks fuel C fn t
  | r => r
Proof
  simp[run_blocks_unfold, o2_oracle_iter_replay] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `_ = SOME bb` >>
  Cases_on `run_block fuel C bb s` >> simp[o2_iter_exit_def] >> CASE_TAC >> simp[]
QED

Theorem o2_oracle_iter_continue:
  !oracle fn s t. o2_oracle_iter oracle fn s = OK t ==> ~t.vs_halted
Proof
  rpt gen_tac >> simp[o2_oracle_iter_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `_ = SOME bb` >> Cases_on `o2_oracle_block oracle bb s` >>
  simp[o2_iter_exit_def, AllCaseEqs()] >> strip_tac >> gvs[]
QED

Theorem o2_oracle_iter_replay_labels:
  result_with_labels s.vs_labels
      (o2_oracle_iter (o2_real_oracle C s.vs_labels fuel) fn s) =
  o2_oracle_iter (o2_real_oracle C s.vs_labels fuel) fn s
Proof
  simp[o2_oracle_iter_replay] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[result_with_labels_def] >>
  rename1 `_ = SOME bb` >> simp[run_block_def] >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[o2_iter_exit_def, result_with_labels_def] >>
  rename1 `eval_phis _ _ = OK sp` >>
  `sp.vs_labels = s.vs_labels` by metis_tac[eval_phis_preserves_labels] >>
  qmatch_goalsub_abbrev_tac `exec_block fuel C bb ps` >>
  `ps.vs_labels = s.vs_labels` by simp[Abbr `ps`] >>
  `result_with_labels s.vs_labels (exec_block fuel C bb ps) = exec_block fuel C bb ps`
    by metis_tac[o2_run_defs_labels] >>
  Cases_on `exec_block fuel C bb ps` >> gvs[o2_iter_exit_def,result_with_labels_def] >>
  CASE_TAC >> simp[result_with_labels_def]
QED

Theorem o2_oracle_exec_no_invoke:
  !K bb s. EVERY (\i. i.inst_opcode <> INVOKE) bb.bb_instructions ==>
           o2_oracle_exec K bb s = o2_oracle_exec L bb s
Proof
  ho_match_mp_tac o2_oracle_exec_ind >> rpt gen_tac >> rpt strip_tac >>
  CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [o2_oracle_exec_def])) >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction _ _ = SOME inst` >>
  `inst.inst_opcode <> INVOKE` by
    (gvs[get_instruction_def, AllCaseEqs(), EVERY_EL] >> metis_tac[]) >>
  simp[o2_oracle_step_def] >> Cases_on `step_inst_base inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  first_x_assum irule >> simp[o2_oracle_step_def]
QED

Theorem o2_oracle_iter_no_invoke:
  !K L fn s.
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
          EVERY (\i. i.inst_opcode <> INVOKE) bb.bb_instructions) ==>
    o2_oracle_iter K fn s = o2_oracle_iter L fn s
Proof
  rpt gen_tac >> simp[o2_oracle_iter_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `_ = SOME bb` >> strip_tac >>
  simp[o2_oracle_block_def] >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  AP_TERM_TAC >> irule o2_oracle_exec_no_invoke >> simp[]
QED

(* Only terminal callee outcomes are used by a successful INVOKE. *)
Definition o2_oracle_agree_def:
  o2_oracle_agree oracle other <=>
    !name args frame.
      frame_result_rel (oracle name (SOME args) frame)
                       (oracle name (SOME args) frame) ==>
      frame_result_rel
        (result_with_labels FEMPTY (oracle name (SOME args) frame))
        (result_with_labels FEMPTY (other name (SOME args) frame))
End

Theorem o2_frame_result_labels:
  frame_result_rel (result_with_labels FEMPTY r) (result_with_labels FEMPTY t) ==>
  frame_result_rel (result_with_labels labels r) (result_with_labels labels t)
Proof
  `!s. (execution_frame (s with vs_labels := FEMPTY)) with vs_labels := labels =
       execution_frame (s with vs_labels := labels)` by
    simp[execution_frame_def] >>
  `!s u. execution_frame (s with vs_labels := FEMPTY) =
         execution_frame (u with vs_labels := FEMPTY) ==>
         execution_frame (s with vs_labels := labels) =
         execution_frame (u with vs_labels := labels)` by
    (rpt gen_tac >>
     disch_then (mp_tac o Q.AP_TERM `\s:venom_state. s with vs_labels := labels`) >>
     simp[]) >>
  Cases_on `r` >> Cases_on `t` >>
  simp[frame_result_rel_def, result_with_labels_def] >> metis_tac[]
QED

Theorem o2_oracle_step_success:
  o2_oracle_agree oracle other /\ terminates (o2_oracle_step oracle inst s) ==>
  step_result_rel (o2_oracle_step oracle inst s) (o2_oracle_step other inst s)
Proof
  simp[o2_oracle_step_def] >> Cases_on `inst.inst_opcode = INVOKE` >> simp[] >-
    (Cases_on `decode_invoke inst` >> simp[terminates_def] >>
     rename1 `decode_invoke _ = SOME d` >> PairCases_on `d` >>
     Cases_on `eval_operands d1 s` >> simp[terminates_def] >-
       (Cases_on `oracle d0 NONE (execution_frame (s with vs_labels := FEMPTY))` >>
        simp[terminates_def]) >>
     strip_tac >>
     qmatch_asmsub_abbrev_tac `oracle d0 (SOME args) frame` >>
     `frame_result_rel (oracle d0 (SOME args) frame)
                       (oracle d0 (SOME args) frame)` by
       (Cases_on `oracle d0 (SOME args) frame` >>
        gvs[invoke_result_def, result_with_labels_def, terminates_def,
            frame_result_rel_def]) >>
     fs[o2_oracle_agree_def] >>
     first_x_assum (mp_tac o Q.SPECL [`d0`,`args`,`frame`]) >> simp[] >>
     strip_tac >> irule frame_result_rel_invoke >>
     simp[terminates_def] >> irule o2_frame_result_labels >> simp[]) >>
  Cases_on `step_inst_base inst s` >>
  simp[step_result_rel_def, frame_result_rel_def, terminates_def]
QED

Definition o2_exec_dispatch_def:
  o2_exec_dispatch term next (OK t) =
    (if term then if t.vs_halted then Halt t else OK t else next t) /\
  o2_exec_dispatch term next (Halt t) = Halt t /\
  o2_exec_dispatch term next (Abort a t) = Abort a t /\
  o2_exec_dispatch term next (IntRet v t) = IntRet v t /\
  o2_exec_dispatch term next (Error e) = Error e
End

Theorem o2_exec_dispatch_index[local]:
  (case r of
     OK t => if is_terminator inst.inst_opcode then if t.vs_halted then Halt t else OK t
             else o2_oracle_exec oracle bb (t with vs_inst_idx := SUC idx)
   | Halt t => Halt t | IntRet v t => IntRet v t
   | Abort a t => Abort a t | Error e => Error e) =
  o2_exec_dispatch (is_terminator inst.inst_opcode)
    (\t. o2_oracle_exec oracle bb (t with vs_inst_idx := SUC idx)) r
Proof
  Cases_on `r` >> simp[o2_exec_dispatch_def]
QED

Theorem o2_exec_dispatch_rel[local]:
  step_result_rel r t /\
  (!s. r = OK s /\ ~term /\ terminates (f s) ==> step_result_rel (f s) (g s)) /\
  terminates (o2_exec_dispatch term f r) ==>
  step_result_rel (o2_exec_dispatch term f r) (o2_exec_dispatch term g t)
Proof
  Cases_on `r` >> Cases_on `t` >> strip_tac >>
  simp[o2_exec_dispatch_def] >>
  qpat_assum `step_result_rel _ _`
    (mp_tac o SIMP_RULE bool_ss [step_result_rel_def, frame_result_rel_def,
      pairTheory.pair_case_def, exec_result_case_def]) >>
  strip_tac >> gvs[] >>
  Cases_on `term` >> gvs[o2_exec_dispatch_def] >>
  Cases_on `v.vs_halted` >> simp[step_result_rel_def, frame_result_rel_def]
QED

Theorem o2_exec_dispatch_step_terminates[local]:
  terminates (o2_exec_dispatch term f r) ==> terminates r
Proof
  Cases_on `r` >> simp[o2_exec_dispatch_def, terminates_def]
QED

Theorem o2_oracle_exec_success:
  !oracle bb s. o2_oracle_agree oracle other ==>
    terminates (o2_oracle_exec oracle bb s) ==>
    step_result_rel (o2_oracle_exec oracle bb s) (o2_oracle_exec other bb s)
Proof
  ho_match_mp_tac o2_oracle_exec_ind >> rpt gen_tac >> ntac 2 strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [o2_oracle_exec_def])) >>
  CONV_TAC (RAND_CONV (BINOP_CONV (ONCE_REWRITE_CONV [o2_oracle_exec_def]))) >>
  Cases_on `get_instruction bb s.vs_inst_idx` >- simp[terminates_def] >>
  rename1 `get_instruction _ _ = SOME inst` >>
  simp[o2_exec_dispatch_index] >> strip_tac >>
  irule o2_exec_dispatch_rel >> simp[] >>
  irule o2_oracle_step_success >> simp[] >> metis_tac[o2_exec_dispatch_step_terminates]
QED

Theorem o2_oracle_block_success:
  o2_oracle_agree oracle other /\ terminates (o2_oracle_block oracle bb s) ==>
  step_result_rel (o2_oracle_block oracle bb s) (o2_oracle_block other bb s)
Proof
  simp[o2_oracle_block_def] >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[terminates_def] >> metis_tac[o2_oracle_exec_success, terminates_def]
QED

Theorem o2_iter_exit_success[local]:
  step_result_rel r r' ==> step_result_rel (o2_iter_exit r) (o2_iter_exit r')
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[step_result_rel_def, frame_result_rel_def, o2_iter_exit_def] >>
  strip_tac >> gvs[] >> CASE_TAC >> simp[step_result_rel_def, frame_result_rel_def]
QED

Theorem o2_iter_exit_terminates[simp]:
  terminates (o2_iter_exit r) <=> terminates r
Proof
  Cases_on `r` >> simp[o2_iter_exit_def, terminates_def] >> CASE_TAC >> simp[]
QED

Theorem o2_oracle_iter_success:
  o2_oracle_agree oracle other /\ terminates (o2_oracle_iter oracle fn s) ==>
  step_result_rel (o2_oracle_iter oracle fn s) (o2_oracle_iter other fn s)
Proof
  simp[o2_oracle_iter_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >- simp[terminates_def] >>
  simp[] >> strip_tac >> irule o2_iter_exit_success >>
  irule o2_oracle_block_success >> simp[]
QED

Theorem o2_oracle_iter_success_replay:
  o2_oracle_agree oracle (o2_real_oracle C s.vs_labels fuel) /\
  terminates (o2_oracle_iter oracle fn s) ==>
  step_result_rel (o2_oracle_iter oracle fn s)
    (case lookup_block s.vs_current_bb fn.fn_blocks of
       NONE => Error "block not found"
     | SOME bb => o2_iter_exit (run_block fuel C bb s))
Proof
  simp[GSYM o2_oracle_iter_replay, o2_oracle_iter_success]
QED

Theorem o2_frame_result_with_labels:
  frame_result_rel r t ==>
  frame_result_rel (result_with_labels labels r) (result_with_labels labels t)
Proof
  Cases_on `r` >> Cases_on `t` >>
  simp[frame_result_rel_def, result_with_labels_def, execution_frame_def,
       venom_state_component_equality] >> metis_tac[]
QED

Theorem o2_cut_result_rel_step:
  step_result_rel r t ==> o2_cut_result_rel (=) r t
Proof
  Cases_on `r` >> Cases_on `t` >>
  simp[step_result_rel_def, o2_cut_result_rel_def, frame_result_rel_def,
       result_with_labels_def, execution_frame_def, venom_state_component_equality]
QED

Theorem o2_cut_result_rel_terminates:
  o2_cut_result_rel R r t ==> terminates r /\ terminates t
Proof
  Cases_on `r` >> Cases_on `t` >>
  simp[o2_cut_result_rel_def, result_with_labels_def, frame_result_rel_def, terminates_def]
QED

Theorem o2_cut_result_rel_OK[simp]:
  (o2_cut_result_rel R (OK s) t <=> ?u. t = OK u /\ R s u) /\
  (o2_cut_result_rel R r (OK z) <=> ?u. r = OK u /\ R u z)
Proof
  Cases_on `r` >> Cases_on `t` >>
  simp[o2_cut_result_rel_def, result_with_labels_def, frame_result_rel_def]
QED

Theorem o2_cut_result_rel_terminal:
  (!s. r <> OK s) ==>
  (o2_cut_result_rel R r t <=>
    frame_result_rel (result_with_labels FEMPTY r) (result_with_labels FEMPTY t))
Proof
  Cases_on `r` >> simp[o2_cut_result_rel_def] >> Cases_on `t` >> simp[]
QED

Theorem o2_cut_chunk_complete:
  !n oracle fn cuts s r.
    o2_cut_chunk oracle fn cuts n s r ==>
    0 < n /\ terminates r /\ (!t. r = OK t ==> MEM t.vs_current_bb cuts)
Proof
  Induct >> simp[o2_cut_chunk_def] >> rpt gen_tac >>
  Cases_on `o2_oracle_iter oracle fn s` >> simp[terminates_def] >>
  IF_CASES_TAC >> simp[terminates_def] >> metis_tac[terminates_def]
QED

Theorem o2_cut_chunk_deterministic:
  !n oracle fn cuts s r m t.
    o2_cut_chunk oracle fn cuts n s r /\ o2_cut_chunk oracle fn cuts m s t ==>
    n = m /\ r = t
Proof
  Induct >> simp[o2_cut_chunk_def] >> rpt gen_tac >> Cases_on `m` >>
  simp[o2_cut_chunk_def] >> Cases_on `o2_oracle_iter oracle fn s` >> simp[] >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem o2_cut_chunk_one:
  o2_cut_chunk oracle fn cuts 1 s r <=>
  o2_oracle_iter oracle fn s = r /\ terminates r /\
  (!t. r = OK t ==> MEM t.vs_current_bb cuts)
Proof
  pure_once_rewrite_tac[arithmeticTheory.ONE] >>
  pure_once_rewrite_tac[o2_cut_chunk_def] >>
  Cases_on `o2_oracle_iter oracle fn s` >>
  simp[o2_cut_chunk_def, AllCaseEqs(), terminates_def] >> Cases_on `r` >>
  simp[terminates_def] >> metis_tac[]
QED

(* Remove the last cut of a prefix by continuing towards a smaller cut set. *)
Theorem o2_cut_chunk_join:
  !n oracle fn large small s u m r.
    (!l. MEM l small ==> MEM l large) /\
    o2_cut_chunk oracle fn large n s (OK u) /\ ~MEM u.vs_current_bb small /\
    o2_cut_chunk oracle fn small m u r ==>
    o2_cut_chunk oracle fn small (n + m) s r
Proof
  Induct >> simp[o2_cut_chunk_def, ADD_CLAUSES] >> rpt gen_tac >>
  Cases_on `o2_oracle_iter oracle fn s` >> simp[] >>
  Cases_on `MEM v.vs_current_bb large` >> simp[] >> rpt strip_tac >> gvs[] >>
  `~MEM v.vs_current_bb small` by metis_tac[] >> simp[] >> metis_tac[]
QED

(* The first large cut either finishes the small-cut chunk or leaves its
   unique small-cut suffix.  Neither cut set constrains the start label. *)
Theorem o2_cut_chunk_split:
  !n oracle fn small large s r.
    (!l. MEM l small ==> MEM l large) /\ o2_cut_chunk oracle fn small n s r ==>
    ?k q. o2_cut_chunk oracle fn large k s q /\
          ((k = n /\ q = r) \/
           ?u m. q = OK u /\ ~MEM u.vs_current_bb small /\
                 n = k + m /\ o2_cut_chunk oracle fn small m u r)
Proof
  Induct >> simp[o2_cut_chunk_def] >> rpt gen_tac >>
  Cases_on `o2_oracle_iter oracle fn s` >> simp[] >-
    (Cases_on `MEM v.vs_current_bb small` >> simp[] >-
       (rpt strip_tac >> gvs[] >> qexists_tac `1` >> qexists_tac `OK v` >>
        simp[o2_cut_chunk_one, terminates_def]) >>
     Cases_on `MEM v.vs_current_bb large` >> simp[] >-
       (strip_tac >> qexists_tac `1` >> qexists_tac `OK v` >>
        simp[o2_cut_chunk_one, terminates_def] >>
        disj2_tac >> qexists_tac `n` >> simp[]) >>
     strip_tac >> first_x_assum (qspecl_then [`oracle`,`fn`,`small`,`large`,`v`,`r`] mp_tac) >>
     simp[] >> strip_tac >> qexists_tac `SUC k` >> qexists_tac `q` >>
     gvs[o2_cut_chunk_def, ADD_CLAUSES] >> metis_tac[]) >>
  strip_tac >> qexists_tac `1` >> qexists_tac `r` >> gvs[o2_cut_chunk_one, terminates_def]
QED

Theorem o2_cut_chunk_narrow:
  !n oracle fn small large s r.
    (!l. MEM l small ==> MEM l large) /\ o2_cut_chunk oracle fn large n s r /\
    (!t. r = OK t ==> MEM t.vs_current_bb small) ==>
    o2_cut_chunk oracle fn small n s r
Proof
  Induct >> simp[o2_cut_chunk_def] >> rpt gen_tac >>
  Cases_on `o2_oracle_iter oracle fn s` >> simp[] >>
  Cases_on `MEM v.vs_current_bb large` >> gvs[] >> rpt strip_tac >> gvs[] >>
  `~MEM v.vs_current_bb small` by metis_tac[] >> simp[] >> metis_tac[]
QED

(* Two instructions of a forwarding block: neither can observe the callee
   oracle, and the continuation reaches the named destination. *)
Theorem o2_oracle_assign_jmp[local]:
  bb.bb_instructions = [mk_inst i ASSIGN [Lit w] [out];
                        mk_inst j JMP [Label dest] []] /\ ~s.vs_halted ==>
  o2_oracle_block oracle bb s =
  OK (jump_to dest ((update_var out w s) with vs_inst_idx := 1))
Proof
  strip_tac >> simp[o2_oracle_block_def, eval_phis_def, phi_prefix_length_def,
                    mk_inst_def] >>
  simp[Once o2_oracle_exec_def, get_instruction_def, o2_oracle_step_def,
       mk_inst_def, is_terminator_def] >>
  CONV_TAC (DEPTH_CONV stepInstBaseLib.STEP_INST_BASE_OPCODE_SIMP_CONV) >>
  simp[eval_operand_def] >>
  simp[Once o2_oracle_exec_def, get_instruction_def, o2_oracle_step_def,
       mk_inst_def, is_terminator_def] >>
  CONV_TAC (DEPTH_CONV stepInstBaseLib.STEP_INST_BASE_OPCODE_SIMP_CONV) >>
  simp[jump_to_def, update_var_def, venom_state_component_equality]
QED
