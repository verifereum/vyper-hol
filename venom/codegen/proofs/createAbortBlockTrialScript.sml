(* A scheduled suffix with a proxy CREATE before an oversized raw CREATE. *)
Theory createAbortBlockTrial
Ancestors
  dftDefs stackPlanGen planExec asmOpSim staticAbortDefs
  regularMemorySim memoryReadRel strongPrefixSim codegenRel asmSem asmIR
  venomExecSemantics venomCallOracleDefs venomInst venomState extCallOracle
  vfmConstants finite_map words list rich_list arithmetic
Libs
  wordsLib

Definition proxy_create_def:
  proxy_create = mk_inst 0 CREATE [Lit 0w; Var "proxy_buf"; Lit 54w] ["proxy"]
End

Definition raw_create_inst_def:
  raw_create_inst = mk_inst 1 CREATE
    [Var "proxy"; Var "raw_buf"; Var "raw_size"] ["raw_result"]
End

Definition hoisted_load_def:
  hoisted_load = mk_inst 2 MLOAD [Var "load_ptr"] ["loaded"]
End

Definition return_inst_def:
  return_inst = mk_inst 3 RETURN [Var "raw_result"; Var "loaded"] []
End

Definition original_suffix_def:
  original_suffix = [proxy_create; raw_create_inst; hoisted_load; return_inst]
End

Definition scheduled_suffix_def:
  scheduled_suffix = [hoisted_load; proxy_create; raw_create_inst; return_inst]
End

(* The trial supplies the effect graph for the suffix after the initcode
   stores, using the upstream CREATE memory effect. *)
Theorem create_trial_schedule:
  schedule_from_entries original_suffix [] (FEMPTY |+ (1,[proxy_create]))
    (build_offspring_map original_suffix [])
    (entry_instructions original_suffix [] (FEMPTY |+ (1,[proxy_create]))) =
    scheduled_suffix
Proof
  EVAL_TAC
QED

(* The emitter's opcode bodies, before operand preparation and shuffles. *)
Theorem create_trial_emit:
  FLAT (MAP (\inst. execute_plan fmp (FST (generate_emit_ops inst 0 ps)))
    scheduled_suffix) = MAP AsmOp ["MLOAD"; "CREATE"; "CREATE"; "RETURN"]
Proof
  simp[scheduled_suffix_def, hoisted_load_def, proxy_create_def,
       raw_create_inst_def, return_inst_def, mk_inst_def, generate_emit_ops_def,
       venom_to_evm_name_def, execute_plan_def, exec_stack_op_def]
QED

(* The oversized arm of the wider prefix, specialized to this block. *)
Definition create_trial_abort_at_def:
  create_trial_abort_at bb s <=>
    bb.bb_instructions = scheduled_suffix /\
    s.vs_current_bb = bb.bb_label /\ s.vs_inst_idx <= 2 /\
    ?size. eval_operand (Var "raw_size") s = SOME size /\
      w2n size > 2 * max_code_size
End

Theorem create_trial_prefix_contains_proxy:
  create_trial_abort_at bb s /\ s.vs_inst_idx = 1 /\
  ~s.vs_call_ctx.cc_static ==>
  get_instruction bb s.vs_inst_idx = SOME proxy_create /\
  ~static_abort_at bb s.vs_inst_idx
Proof
  strip_tac >> fs[create_trial_abort_at_def] >>
  conj_tac >- fs[get_instruction_def, scheduled_suffix_def] >>
  pure_rewrite_tac[static_abort_at_def] >>
  disch_then (qx_choose_then `last` (strip_assume_tac o
    REWRITE_RULE [static_abort_pair_def])) >>
  qpat_assum `bb.bb_instructions = _` (fn th => fs[th, scheduled_suffix_def]) >>
  `last = 1 \/ last = 2 \/ last = 3` by decide_tac >>
  gvs[proxy_create_def, raw_create_inst_def, return_inst_def, mk_inst_def]
QED

(* The mixed certificate's Shape at an untagged straight row, extended
   with the oversized size word and the clean spill bytes. *)
Definition create_trial_shape_def:
  create_trial_shape pc height cc req slot rawsz spill_start spill_end spill_byte t <=>
    t.as_pc = pc /\ LENGTH t.as_stack = height /\
    t.as_call_ctx = cc /\ t.as_requests = req /\
    slot < height /\ EL slot t.as_stack = rawsz /\
    w2n rawsz > 2 * max_code_size /\
    (!i. spill_start <= i /\ i < spill_end ==>
         read_byte i t.as_memory = spill_byte i)
End

Triviality asm_step_create:
  asm_step lo otp (AsmOp "CREATE") s = asm_exec_create s
Proof
  simp[asm_step_asmop, asm_step_op_def, asm_step_arith_def] >>
  simp[asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_step_extcall_def]
QED

Theorem create_trial_load_keeps_bytes:
  asm_step lo otp (AsmOp "MLOAD") s = AsmOK t ==>
  (!i. read_byte i t.as_memory = read_byte i s.as_memory) /\
  t.as_requests = s.as_requests /\ t.as_outcomes = s.as_outcomes
Proof
  Cases_on `s.as_stack` >>
  simp[asm_step_asmop, asm_step_op_mload, asm_mload_def] >>
  strip_tac >> gvs[asm_next_def, read_byte_expand]
QED

Theorem create_trial_proxy_request:
  t.as_accounts = s.vs_accounts /\ t.as_transient = s.vs_transient /\
  (!i. i < 54 ==> read_byte (w2n off + i) t.as_memory =
                   read_byte (w2n off + i) s.vs_memory) ==>
  asm_create_request t 0w (w2n off) 54 NONE =
  venom_create_request s 0w off 54w NONE
Proof
  strip_tac >>
  `w2n (54w:bytes32) = 54` by simp[dimword_def, venomLayoutTheory.dimindex_256] >>
  `TAKE 54 (DROP (w2n off) (asm_expand_memory (w2n off + 54) t.as_memory)) =
   read_memory (w2n off) 54 s` by
    (simp_tac pure_ss [expanded_slice_padded_range, LESS_EQ_REFL,
       read_memory_def, venom_returndata_read_byte] >>
     irule GENLIST_CONG >> simp[ADD_COMM]) >>
  asm_simp_tac bool_ss [asm_create_request_def, venom_create_request_def, LET_THM]
QED

Theorem create_trial_proxy_step:
  t.as_stack = 0w::off::54w::stk /\ ~t.as_call_ctx.cc_static /\
  t.as_outcomes = oc::rest ==>
  ?u. asm_step lo otp (AsmOp "CREATE") t = AsmOK u /\
      u.as_pc = SUC t.as_pc /\
      u.as_requests = t.as_requests ++ [asm_create_request t 0w (w2n off) 54 NONE] /\
      u.as_outcomes = rest /\
      u.as_stack = (if oc.co_success then w2w oc.co_created else 0w)::stk /\
      (!i. read_byte i u.as_memory = read_byte i t.as_memory) /\
      u.as_accounts = oc.co_accounts /\ u.as_transient = oc.co_tStorage /\
      u.as_returndata = oc.co_returnData /\
      u.as_logs = (if oc.co_success then t.as_logs ++ oc.co_logs else t.as_logs) /\
      u.as_pending_deletions = (if oc.co_success then
        oc.co_toDelete ++ t.as_pending_deletions else t.as_pending_deletions)
Proof
  simp[asm_step_create, asm_exec_create_def, asm_consume_create_outcome_def,
       take_outcome_def, asm_create_request_def, max_code_size_def,
       computed_precompile_def] >>
  strip_tac >>
  simp[asm_next_def, record_request_def, adopt_outcome_def,
       adopt_outcome_deletions_def, asm_call_memory_def, read_byte_expand]
QED

Theorem create_trial_proxy_venom_step:
  s.vs_outcomes = oc::rest /\
  exec_create proxy_create s 0w off 54w NONE = OK u ==>
  u.vs_requests = s.vs_requests ++ [venom_create_request s 0w off 54w NONE] /\
  u.vs_outcomes = rest
Proof
  simp[proxy_create_def, mk_inst_def, exec_create_def, max_code_size_def,
       take_outcome_def, computed_precompile_def, venom_create_request_def] >>
  strip_tac >> gvs[update_var_def, record_request_def]
QED

Theorem create_trial_size_clause_drops_outcome:
  create_trial_shape pc height cc req slot rawsz spill_start spill_end spill_byte t /\
  t.as_stack = 0w::off::54w::stk /\ ~t.as_call_ctx.cc_static ==>
  create_trial_shape pc height cc req slot rawsz spill_start spill_end spill_byte
    (t with as_outcomes := []) /\
  asm_step lo otp (AsmOp "CREATE") (t with as_outcomes := []) =
    AsmFault (t with <| as_outcomes := []; as_returndata := [];
      as_memory := asm_call_memory (w2n off) 54 0 0 t.as_memory |>)
Proof
  simp[create_trial_shape_def, asm_step_create, asm_exec_create_def,
       asm_consume_create_outcome_def, max_code_size_def] >>
  strip_tac >> gvs[]
QED

Theorem create_trial_proxy_breaks_fixed_history:
  create_trial_shape pc height cc req slot rawsz spill_start spill_end spill_byte t /\
  t.as_stack = 0w::off::54w::stk /\ ~t.as_call_ctx.cc_static /\
  t.as_outcomes = oc::rest ==>
  ?u. asm_step lo otp (AsmOp "CREATE") t = AsmOK u /\
      !pc' height' slot'.
        ~create_trial_shape pc' height' cc req slot' rawsz
           spill_start spill_end spill_byte u
Proof
  strip_tac >> drule_all create_trial_proxy_step >>
  disch_then (qspecl_then [`otp`, `lo`] strip_assume_tac) >>
  qexists_tac `u` >> simp[create_trial_shape_def] >>
  fs[create_trial_shape_def, GSYM record_request_def, record_request_changed]
QED

Theorem create_trial_raw_step:
  t.as_stack = value::offset::rawsz::stk /\ w2n rawsz > 2 * max_code_size ==>
  asm_step lo otp (AsmOp "CREATE") t = AsmFault (t with as_returndata := []) /\
  exec_create raw_create_inst s value offset rawsz NONE =
    Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  simp[asm_step_create, asm_exec_create_def, raw_create_inst_def, mk_inst_def,
       exec_create_def]
QED

Theorem create_trial_crossing_changes_history:
  s.vs_outcomes = oc::rest /\
  exec_create proxy_create s 0w off 54w NONE = OK s1 /\
  exec_create raw_create_inst s1 value offset rawsz NONE = Abort ExHalt_abort s' ==>
  s1.vs_requests = s'.vs_requests /\ s1.vs_requests <> s.vs_requests
Proof
  strip_tac >> drule_all create_trial_proxy_venom_step >> strip_tac >>
  gvs[exec_create_abort_iff, halt_state_def, set_returndata_def,
      GSYM record_request_def, record_request_changed]
QED
