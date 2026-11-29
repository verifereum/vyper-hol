(* Trial Q3: the value and env columns through the stack peephole.

   In the row walk the peephole rewrites windows of DUP, SWAP, POP and a
   commutative operation; each of those changes only the stack and the pc,
   so env, which never reads either, is the same before and after
   (cert_env_peep_ops).  At a terminal the optimizer is checked against
   asm_refines, whose sym_result_rel compares final states with the pc,
   memory and code erased: the world part of env goes through by equality
   (cert_env_world_obs), its memory and spill part is not observed there.
   On the trial block the peephole changes nothing (cert_seg_peephole), so
   every row's columns are kept as they are.

   TOP-LEVEL: cert_seg_peephole, cert_env_peep_ops, cert_env_world_obs. *)
Theory createAbortCertTrialPeep
Ancestors
  createAbortCertTrialRows createAbortCertTrialCols asmOptimizer asmSymSem
  stackOpAsmSim asmOpSim planExec asmSem asmIR codegenRel venomState list
Libs
  wordsLib

(* ===== The trial block ===== *)

Theorem cert_seg_peephole:
  stack_peephole_opts cert_seg = SOME (cert_seg, F)
Proof
  simp[cert_seg_def] >> EVAL_TAC
QED

(* ===== env through the rules' instructions ===== *)

Theorem cert_env_asm_next_stack:
  cert_env lo ps vs (asm_next (t with as_stack := s)) = cert_env lo ps vs t
Proof
  simp[asm_next_def, cert_env_def]
QED

Theorem cert_env_peep_ops:
  (0 < n /\ n <= 16 /\ n < LENGTH t.as_stack /\
   asm_step lo otp (AsmOp (swap_name n)) t = AsmOK u ==>
   cert_env lo' ps vs u = cert_env lo' ps vs t) /\
  (n < 16 /\ n < LENGTH t.as_stack /\
   asm_step lo otp (AsmOp (dup_name (n + 1))) t = AsmOK u ==>
   cert_env lo' ps vs u = cert_env lo' ps vs t) /\
  (asm_step lo otp (AsmOp "POP") t = AsmOK u ==>
   cert_env lo' ps vs u = cert_env lo' ps vs t) /\
  (MEM name ["ADD"; "MUL"; "EQ"; "AND"; "OR"; "XOR"] /\
   asm_step lo otp (AsmOp name) t = AsmOK u ==>
   cert_env lo' ps vs u = cert_env lo' ps vs t)
Proof
  rpt conj_tac >> strip_tac
  >- (drule_all asm_step_swap_ok >> rw[] >> gvs[cert_env_asm_next_stack])
  >- (drule_all asm_step_dup_ok >> rw[] >> gvs[cert_env_asm_next_stack])
  >- (Cases_on `t.as_stack = []`
      >- gvs[asm_step_asmop, asm_step_op_def, asm_step_arith_def,
             asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
             asm_pop_def] >>
      drule_then (qspecl_then [`lo`,`otp`] strip_assume_tac) asm_step_pop_ok >>
      gvs[cert_env_asm_next_stack])
  >> gvs[asm_step_asmop, asm_step_op_def, asm_step_arith_def,
         asm_step_compare_def, asm_step_bitwise_def, asm_binop_def,
         AllCaseEqs(), cert_env_asm_next_stack]
QED

(* ===== env's world part through asm_refines ===== *)

(* env without memory, the spill slots and code: what sym_obs keeps. *)
Definition cert_env_world_def:
  cert_env_world vs (t:asm_state) <=>
    t.as_accounts = vs.vs_accounts /\ t.as_transient = vs.vs_transient /\
    t.as_returndata = vs.vs_returndata /\ t.as_logs = vs.vs_logs /\
    t.as_outcomes = vs.vs_outcomes /\
    t.as_gas_readings = vs.vs_gas_readings /\
    t.as_requests = vs.vs_requests /\
    t.as_pending_deletions = vs.vs_pending_deletions /\
    t.as_call_ctx = vs.vs_call_ctx /\ t.as_tx_ctx = vs.vs_tx_ctx /\
    t.as_block_ctx = vs.vs_block_ctx /\
    t.as_prev_hashes = vs.vs_prev_hashes
End

Theorem cert_env_world_part:
  cert_env lo ps vs t ==> cert_env_world vs t
Proof
  simp[cert_env_def, cert_env_world_def]
QED

Theorem cert_env_world_obs:
  sym_obs a = sym_obs b ==>
  (cert_env_world vs a.sym_base <=> cert_env_world vs b.sym_base)
Proof
  rw[sym_obs_def, asm_state_component_equality, cert_env_world_def] >>
  metis_tac[]
QED
