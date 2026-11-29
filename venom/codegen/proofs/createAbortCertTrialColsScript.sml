(* Trial Q3: the abort certificate's value columns.

   A row carries a word predicate per stack slot (val_col) and one predicate
   on the rest of the assembly state (env).  Both are read off a plan state
   and the pre-DFT Venom state: they are venom_asm_rel split into its stack
   part and the rest.  A slot or spill of a variable that depends on a
   hoisted read is a dead_stack_marker in the row's plan stack, so its
   column says nothing.

   TOP-LEVEL: venom_asm_rel_cols, cert_env_world_only, shape_v, flow_v,
   and one row lemma per assembly instruction the generated code uses. *)
Theory createAbortCertTrialCols
Ancestors
  asmSymSem stackPlanGen stackOpAsmSim createAbortBlockTrial
  createAbortCertTrialRequest regularCallEmitSim emitSim spillSim stackOpSim
  strongPrefixSim asmOpSim codegenRel stackModel stackPlanTypes asmSem asmIR
  venomState finite_map list rich_list arithmetic words

(* ===== The two columns ===== *)

Definition cert_val_col_def:
  cert_val_col lo vs stk k (w:bytes32) <=>
    EL k (REVERSE stk) = dead_stack_marker \/
    operand_val vs lo (EL k (REVERSE stk)) = SOME w
End

Definition cert_env_def:
  cert_env lo ps vs (t:asm_state) <=>
    plan_spill_rel lo vs ps.ps_spilled t.as_memory /\
    memory_rel ps.ps_alloc vs.vs_memory t.as_memory /\
    t.as_accounts = vs.vs_accounts /\ t.as_transient = vs.vs_transient /\
    t.as_returndata = vs.vs_returndata /\ t.as_logs = vs.vs_logs /\
    t.as_outcomes = vs.vs_outcomes /\
    t.as_gas_readings = vs.vs_gas_readings /\
    t.as_requests = vs.vs_requests /\
    t.as_pending_deletions = vs.vs_pending_deletions /\
    t.as_call_ctx = vs.vs_call_ctx /\ t.as_tx_ctx = vs.vs_tx_ctx /\
    t.as_block_ctx = vs.vs_block_ctx /\ t.as_code = vs.vs_code /\
    t.as_prev_hashes = vs.vs_prev_hashes
End

(* The relation is exactly a slot predicate per stack slot plus env. *)
Theorem venom_asm_rel_cols:
  venom_asm_rel lo ps vs t <=>
    LENGTH t.as_stack = LENGTH ps.ps_stack /\
    (!k. k < LENGTH ps.ps_stack ==>
         cert_val_col lo vs ps.ps_stack k (EL k t.as_stack)) /\
    cert_env lo ps vs t
Proof
  simp[venom_asm_rel_def, plan_stack_rel_def, cert_val_col_def,
       cert_env_def, LET_THM] >>
  eq_tac >> rw[] >> gvs[]
QED

(* env never reads the stack or the pc. *)
Theorem cert_env_world_only:
  cert_env lo ps vs (t with <| as_stack := stk; as_pc := n |>) =
  cert_env lo ps vs t
Proof
  simp[cert_env_def]
QED

Theorem venom_asm_rel_pc:
  venom_asm_rel lo ps vs (t with as_pc := n) = venom_asm_rel lo ps vs t
Proof
  simp[venom_asm_rel_def]
QED

(* ===== Generalised Shape and Flow =====
   Shape's boolean column becomes val_col, and t.as_requests = req becomes
   env.  Flow's new-slot fact (bnew) and the env step are stated over the
   states a row admits; an inherited slot's predicate implies the new one. *)

Definition shape_v_def:
  shape_v p cc pc height need tag val_col env (i:num#num) (t:asm_state) <=>
    t.as_pc = pc i /\ LENGTH t.as_stack = height i /\
    t.as_call_ctx = cc /\ env i t /\
    (need i ==> t.as_call_ctx.cc_static) /\
    (!k l origin. tag i k = SOME(l,origin) ==>
       k < height i /\ origin < LENGTH p /\
       (EL origin p = AsmPushLabel l \/
        (?d. EL origin p = AsmPushOfst l d) \/ EL origin p = AsmDataLabel l) /\
       ?off dest. FLOOKUP (SND(compute_label_offsets p)) l = SOME off /\
         off < dimword(:256) /\ FLOOKUP (build_offset_to_pc p) off = SOME dest /\
         EL k t.as_stack = (n2w off:bytes32)) /\
    (!k. k < height i ==> val_col i k (EL k t.as_stack))
End

(* The states a row admits, as far as its columns go. *)
Definition cert_admits_def:
  cert_admits hi vc ev (t:asm_state) <=>
    LENGTH t.as_stack = hi /\ (!k. k < hi ==> vc k (EL k t.as_stack)) /\ ev t
End

Definition flow_v_def:
  flow_v p pc height (tag:(num#num)->num->(string#num)option) val_col env
         (x:num#num) (y:num#num) <=>
  let hi = height x in
  let hj = height y in
  let ins = EL (pc x) p in
  let lo = SND (compute_label_offsets p) in
  let otp = build_offset_to_pc p in
  let pre = cert_admits hi (val_col x) (env x) in
  let fresh_ok = (\k. !t u. pre t /\ asm_step lo otp ins t = AsmOK u ==>
                            val_col y k (EL k u.as_stack)) in
  let inherit = (\(src:num -> num option)
      (fresh:num -> (string#num)option) (newk:num -> bool).
    (!k l origin. tag y k = SOME(l,origin) ==>
       k < hj /\ (fresh k = SOME(l,origin) \/
       ?a. src k = SOME a /\ a < hi /\ tag x a = SOME(l,origin))) /\
    (!k. k < hj ==>
       (newk k /\ fresh_ok k) \/
       ?a. src k = SOME a /\ a < hi /\ !w. val_col x a w ==> val_col y k w) /\
    (!t u. pre t /\ asm_step lo otp ins t = AsmOK u ==> env y u)) in
  case ins of
    AsmLabel l => hj = hi /\ inherit (\k. SOME k) (\k. NONE) (\k. F)
  | AsmPush bs =>
      hj = hi+1 /\ inherit (\k. if k=0 then NONE else SOME(k-1)) (\k. NONE)
                     (\k. k=0)
  | AsmPushLabel l =>
      hj = hi+1 /\
      inherit (\k. if k=0 then NONE else SOME(k-1))
        (\k. if k=0 then SOME(l,pc x) else NONE) (\k. k=0)
  | AsmPushOfst l d =>
      hj = hi+1 /\
      inherit (\k. if k=0 then NONE else SOME(k-1))
        (\k. if k=0 /\ d=0 then SOME(l,pc x) else NONE) (\k. k=0)
  | AsmOp name =>
      (case ALOOKUP dup_table name of
         SOME n =>
           n < hi /\ hj = hi+1 /\
           inherit (\k. SOME(if k=0 then n else k-1)) (\k. NONE) (\k. F)
       | NONE =>
         case ALOOKUP swap_table name of
           SOME n =>
             0 < n /\ n < hi /\ hj = hi /\
             inherit (\k. SOME(if k=0 then n else if k=n then 0 else k))
               (\k. NONE) (\k. F)
         | NONE =>
           let a = asm_op_arity name in
           let m = hj + a - hi in
           a <= hi /\ hj = m+(hi-a) /\
           ((name="JUMP" \/ name="JUMPI") ==> m=0) /\
           inherit (\k. if k<m then NONE else SOME(k-m+a)) (\k. NONE)
             (\k. k<m))
  | _ => F
End

(* ===== Row lemmas: one assembly instruction, columns in and out ===== *)

(* An instruction that changes only the stack (and the pc). *)
Theorem cert_row_stack:
  venom_asm_rel lo ps vs t /\ plan_stack_rel lo vs stk s ==>
  venom_asm_rel lo (ps with ps_stack := stk) vs
    (asm_next (t with as_stack := s))
Proof
  rw[venom_asm_rel_def, asm_next_def] >> fs[]
QED

Theorem cert_row_push:
  venom_asm_rel lo ps vs t /\ asm_step lo' otp (AsmPush bs) t = AsmOK u ==>
  venom_asm_rel lo (ps with ps_stack :=
      SNOC (Lit (word_of_bytes F 0w (REVERSE bs))) ps.ps_stack) vs u
Proof
  rw[asm_step_def] >> irule cert_row_stack >> simp[] >>
  irule plan_stack_rel_push >> fs[venom_asm_rel_def, operand_val_def]
QED

(* A pushed word the row does not track (a label, a hoisted value). *)
Theorem cert_row_push_dead:
  venom_asm_rel lo ps vs t ==>
  venom_asm_rel lo (ps with ps_stack := SNOC dead_stack_marker ps.ps_stack) vs
    (asm_next (t with as_stack := w :: t.as_stack))
Proof
  strip_tac >> irule cert_row_stack >> simp[] >>
  irule plan_stack_rel_push >> fs[venom_asm_rel_def]
QED

Theorem cert_row_push_label:
  venom_asm_rel lo ps vs t /\ asm_step lo' otp (AsmPushLabel l) t = AsmOK u ==>
  venom_asm_rel lo (ps with ps_stack := SNOC dead_stack_marker ps.ps_stack) vs u
Proof
  rw[asm_step_def, AllCaseEqs()] >> simp[cert_row_push_dead]
QED

(* An operation that pops a words and pushes one the row does not track. *)
Theorem cert_row_op_dead:
  venom_asm_rel lo ps vs t /\ a <= LENGTH ps.ps_stack ==>
  venom_asm_rel lo
    (ps with ps_stack :=
       SNOC dead_stack_marker (TAKE (LENGTH ps.ps_stack - a) ps.ps_stack)) vs
    (asm_next (t with as_stack := w :: DROP a t.as_stack))
Proof
  strip_tac >> irule cert_row_stack >> simp[] >>
  irule plan_stack_rel_push >> simp[] >>
  irule plan_stack_rel_pop >> fs[venom_asm_rel_def]
QED

Theorem cert_row_pop:
  venom_asm_rel lo ps vs t /\ asm_step lo' otp (AsmOp "POP") t = AsmOK u ==>
  venom_asm_rel lo
    (ps with ps_stack := TAKE (LENGTH ps.ps_stack - 1) ps.ps_stack) vs u
Proof
  rw[asm_step_asmop, asm_step_op_def, asm_step_arith_def, asm_step_compare_def,
     asm_step_bitwise_def, asm_step_memory_def, asm_pop_def, AllCaseEqs()] >>
  irule cert_row_stack >> simp[] >>
  `1 <= LENGTH ps.ps_stack` by
    (fs[venom_asm_rel_def] >> imp_res_tac plan_stack_rel_length >> fs[]) >>
  fs[venom_asm_rel_def] >>
  drule_then (qspec_then `1` mp_tac) plan_stack_rel_pop >> simp[]
QED

Theorem cert_row_swap:
  venom_asm_rel lo ps vs t /\ 0 < n /\ n <= 16 /\ n < LENGTH ps.ps_stack /\
  asm_step lo' otp (AsmOp (swap_name n)) t = AsmOK u ==>
  venom_asm_rel lo (ps with ps_stack := stack_swap n ps.ps_stack) vs u
Proof
  strip_tac >>
  `LENGTH t.as_stack = LENGTH ps.ps_stack` by
    (fs[venom_asm_rel_def] >> imp_res_tac plan_stack_rel_length >> fs[]) >>
  `n < LENGTH t.as_stack` by simp[] >>
  drule_all_then assume_tac asm_step_swap_ok >> gvs[] >>
  irule cert_row_stack >> simp[] >>
  `LUPDATE (HD t.as_stack) n (LUPDATE (EL n t.as_stack) 0 t.as_stack) =
   LUPDATE (EL n t.as_stack) 0 (LUPDATE (HD t.as_stack) n t.as_stack)` by
    (rw[LIST_EQ_REWRITE, EL_LUPDATE] >> rw[] >> fs[]) >>
  pop_assum SUBST1_TAC >>
  irule plan_stack_rel_swap >> fs[venom_asm_rel_def]
QED

(* JUMPI: both exits leave the same two words popped. *)
Theorem cert_row_jumpi:
  venom_asm_rel lo ps vs t /\ 2 <= LENGTH ps.ps_stack /\
  asm_step lo' otp (AsmOp "JUMPI") t = AsmOK u ==>
  venom_asm_rel lo
    (ps with ps_stack := TAKE (LENGTH ps.ps_stack - 2) ps.ps_stack) vs u
Proof
  rw[asm_step_jumpi, asm_jumpi_def, AllCaseEqs()] >>
  fs[venom_asm_rel_def, asm_next_def] >>
  drule_then (qspec_then `2` mp_tac) plan_stack_rel_pop >> simp[]
QED

(* SORestore's MLOAD: the slot under the pc holds the spill offset, and env
   says what the spill slot holds, so the restored operand is tracked. *)
Theorem cert_row_restore:
  venom_asm_rel lo (ps with ps_stack := SNOC (Lit (n2w off)) ps.ps_stack) vs t /\
  off < dimword(:256) /\ FLOOKUP ps.ps_spilled op = SOME off /\
  asm_step lo' otp (AsmOp "MLOAD") t = AsmOK u ==>
  venom_asm_rel lo (ps with <| ps_stack := SNOC op ps.ps_stack;
                               ps_spilled := ps.ps_spilled \\ op |>) vs u
Proof
  rw[asm_step_asmop, asm_step_op_mload, asm_mload_def, AllCaseEqs()] >>
  fs[venom_asm_rel_def] >>
  qpat_x_assum `plan_stack_rel _ _ (SNOC _ _) _` mp_tac >>
  Cases_on `t.as_stack` >> gvs[] >>
  simp[plan_stack_rel_def, LET_THM, REVERSE_SNOC] >> strip_tac >>
  `operand_val vs lo (Lit (n2w off)) = SOME h` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[dead_stack_marker_def]) >>
  gvs[operand_val_def] >>
  `op = dead_stack_marker \/
   operand_val vs lo op = SOME
     (word_of_bytes T 0w (TAKE 32 (DROP off t.as_memory)))` by
    (fs[plan_spill_rel_def] >> res_tac >> simp[]) >>
  pop_assum strip_assume_tac >>
  simp[asm_next_def, plan_stack_rel_def, LET_THM, REVERSE_SNOC] >>
  (rpt conj_tac
   >- (rpt strip_tac >> Cases_on `i` >> gvs[word_of_bytes_take_drop_expand] >>
       first_x_assum (qspec_then `SUC n` mp_tac) >> simp[])
   >- (irule plan_spill_rel_remove_entry >> irule plan_spill_rel_expand >>
       simp[])
   >- (match_mp_tac memory_rel_expand >> simp[]))
QED

(* A hoisted MLOAD: any address, spill region included; its word is not
   tracked, and memory only grows. *)
Theorem cert_row_mload_dead:
  venom_asm_rel lo ps vs t /\ 1 <= LENGTH ps.ps_stack /\
  asm_step lo' otp (AsmOp "MLOAD") t = AsmOK u ==>
  venom_asm_rel lo
    (ps with ps_stack :=
       SNOC dead_stack_marker (TAKE (LENGTH ps.ps_stack - 1) ps.ps_stack)) vs u
Proof
  rw[asm_step_asmop, asm_step_op_mload, asm_mload_def, AllCaseEqs()] >>
  fs[venom_asm_rel_def, asm_next_def] >> rpt conj_tac
  >- (irule plan_stack_rel_push >> simp[] >>
      drule_then (qspec_then `1` mp_tac) plan_stack_rel_pop >> simp[])
  >- (irule plan_spill_rel_expand >> simp[])
  >- (match_mp_tac memory_rel_expand >> simp[])
QED

Triviality asm_step_create_op:
  asm_step lo otp (AsmOp "CREATE") s = asm_exec_create s
Proof
  simp[asm_step_asmop, asm_step_op_def, asm_step_arith_def] >>
  simp[asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_step_extcall_def]
QED

(* The first CREATE: its operand words and initcode window come from the
   columns, so the request it records is the pre-DFT run's request k, and
   the row after it carries the pre-DFT state after that CREATE. *)
Theorem cert_row_create:
  venom_asm_rel lo ps vs t /\ plan_slots_bounded sb ps /\
  t.as_stack = value :: off :: sz :: stk /\
  (w2n sz = 0 \/ w2n off + w2n sz <= ps.ps_alloc.sa_spill_base \/
   ps.ps_alloc.sa_next_offset <= w2n off) /\
  inst.inst_outputs = [out] /\
  EVERY (\op. case op of Var x => x <> out | _ => T) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==> case op of Var x => x <> out | _ => T) /\
  ~vs.vs_call_ctx.cc_static /\
  exec_create inst vs value off sz NONE = OK vs' /\
  asm_step lo' otp (AsmOp "CREATE") t = AsmOK u ==>
  venom_asm_rel lo
    (ps with ps_stack := stack_push (Var out) (stack_pop 3 ps.ps_stack)) vs' u /\
  u.as_requests = vs'.vs_requests /\ u.as_outcomes = vs'.vs_outcomes
Proof
  strip_tac >>
  mp_tac (Q.INST [`salt_opt` |-> `NONE:bytes32 option`, `st` |-> `t`]
            create_emit_venom_asm_rel) >>
  impl_tac >- (ASM_REWRITE_TAC[] >> simp[]) >> strip_tac >>
  gvs[asm_step_create_op] >> fs[venom_asm_rel_def]
QED

(* The faulting CREATE: once the size slot's word is over the limit, the
   step faults and records nothing. *)
Theorem cert_row_create_oversize:
  t.as_stack = value :: off :: sz :: stk /\ w2n sz > 2 * max_code_size ==>
  asm_step lo otp (AsmOp "CREATE") t = AsmFault (t with as_returndata := [])
Proof
  simp[create_trial_raw_step]
QED
