(*
 * A straight prefix ending at a failing ASSERT, for every value its state
 * reads return.
 *
 * in_decode_abort_prefix uses a pure suffix ending at a failing ASSERT.
 * At a memory read the suffix must be anchored and fail for every value
 * substituted for the read's result.
 *)
Theory decodeAbortDefs
Ancestors
  venomEffects venomExecSemantics venomInst venomState list
  rich_list[qualified]

Definition decode_fault_at_def:
  decode_fault_at inst s <=>
    inst.inst_opcode = ASSERT /\
    ?c. inst.inst_operands = [c] /\ eval_operand c s = SOME 0w
End

(* The opcodes whose step computes its outputs from its operands alone:
   exec_pure1/2/3, ASSIGN, OFFSET and BUMP. *)
Definition operand_only_opcode_def:
  operand_only_opcode op <=>
    MEM op [ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
            EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
            SIGNEXTEND; BYTE; ASSIGN; OFFSET; BUMP]
End

Definition pure_decode_opcode_def:
  pure_decode_opcode op <=> operand_only_opcode op /\ op <> BUMP
End

Theorem decode_window_opcode_facts:
  pure_decode_opcode op \/ MEM op [MLOAD; ILOAD; SHA3; ASSERT] ==>
  ~is_terminator op /\ ~is_pseudo op /\ op <> PHI /\ op <> INVOKE /\
  op <> GAS /\ op <> NOP /\ op <> ALLOCA
Proof
  Cases_on `op` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def,
       is_terminator_def, is_pseudo_def]
QED

Theorem read_window_opcode_facts:
  pure_decode_opcode op \/ MEM op [MLOAD; ILOAD; SHA3; ASSERT; NOP] ==>
  ~is_terminator op /\ ~is_pseudo op /\ op <> PHI /\ op <> INVOKE /\
  op <> GAS /\ op <> ALLOCA
Proof
  Cases_on `op = NOP` >> simp[is_terminator_def, is_pseudo_def] >>
  metis_tac[decode_window_opcode_facts, MEM]
QED

Theorem decode_window_step_vars:
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   inst.inst_opcode = NOP) /\
  step_inst_base inst s = OK t ==>
  t = s with vs_vars := t.vs_vars
Proof
  strip_tac >> gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read1_def, AllCaseEqs(), LET_THM, update_var_def]
QED

Definition pure_decode_run_def:
  (pure_decode_run [] s <=> F) /\
  (pure_decode_run (inst::rest) s <=>
     decode_fault_at inst s \/
     (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
      (inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
     ?s'. step_inst_base inst s = OK s' /\
          pure_decode_run rest (s' with vs_inst_idx := SUC s.vs_inst_idx))
End

Theorem pure_decode_run_append:
  !xs s. pure_decode_run xs s ==> !ys. pure_decode_run (xs ++ ys) s
Proof
  Induct >> simp[pure_decode_run_def] >> metis_tac[]
QED

Theorem pure_decode_take_prefix:
  !xs n s. pure_decode_run (TAKE n xs) s ==> pure_decode_run xs s
Proof
  rpt gen_tac >> strip_tac >> drule pure_decode_run_append >>
  disch_then (qspec_then `DROP n xs` mp_tac) >> simp[TAKE_DROP]
QED

Theorem pure_decode_run_first_fault_prefix:
  !xs s. pure_decode_run xs s ==>
  ?i states. i < LENGTH xs /\ states 0 = s /\
    (!j. j < i ==>
      (pure_decode_opcode (EL j xs).inst_opcode \/ (EL j xs).inst_opcode = ASSERT \/
       ((EL j xs).inst_opcode = NOP /\
        (EL j xs).inst_operands = [] /\ (EL j xs).inst_outputs = [])) /\
      ?u. step_inst_base (EL j xs) (states j) = OK u /\
          states (SUC j) = (u with vs_inst_idx := SUC (states j).vs_inst_idx)) /\
    decode_fault_at (EL i xs) (states i) /\
    pure_decode_run (TAKE (SUC i) xs) s
Proof
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac
  >- (qexistsl_tac [`0`, `K s`] >> simp[pure_decode_run_def]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexistsl_tac [`SUC i`, `\j. if j = 0 then s else states (PRE j)`] >>
  simp[pure_decode_run_def] >> gen_tac >> Cases_on `j` >> simp[] >>
  metis_tac[]
QED

Theorem pure_decode_run_requires_assert:
  !xs s. pure_decode_run xs s ==> ?i. MEM i xs /\ i.inst_opcode = ASSERT
Proof
  rpt strip_tac >> drule_then strip_assume_tac pure_decode_run_first_fault_prefix >>
  qexists_tac `EL i xs` >> simp[decode_fault_at_def] >> metis_tac[MEM_EL, decode_fault_at_def]
QED

Theorem pure_decode_run_rel_transport:
  (!i is js s t. R (i::is) js s t /\ decode_fault_at i s ==>
    ?j jt. js = j::jt /\ decode_fault_at j t) /\
  (!i is js s t u. R (i::is) js s t /\
      (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])) /\
      step_inst_base i s = OK u ==>
    ?j jt v. js = j::jt /\ (pure_decode_opcode j.inst_opcode \/ j.inst_opcode = ASSERT \/
       (j.inst_opcode = NOP /\ j.inst_operands = [] /\ j.inst_outputs = [])) /\
      step_inst_base j t = OK v /\
      R is jt (u with vs_inst_idx := SUC s.vs_inst_idx)
        (v with vs_inst_idx := SUC t.vs_inst_idx)) ==>
  !xs ys s t. pure_decode_run xs s /\ R xs ys s t ==> pure_decode_run ys t
Proof
  strip_tac >> Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >> rename1 `pure_decode_run (i::is) s` >>
  qpat_x_assum `pure_decode_run (_::_) s` mp_tac >>
  PURE_ONCE_REWRITE_TAC [pure_decode_run_def] >>
  disch_then DISJ_CASES_TAC
  >- (`?j jt. ys = j::jt /\ decode_fault_at j t` by metis_tac[] >>
      simp[pure_decode_run_def]) >>
  qpat_x_assum `_ /\ ?u. step_inst_base _ _ = OK u /\ _`
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `u` strip_assume_tac)) >>
  `?j jt v. ys = j::jt /\ (pure_decode_opcode j.inst_opcode \/ j.inst_opcode = ASSERT \/
     (j.inst_opcode = NOP /\ j.inst_operands = [] /\ j.inst_outputs = [])) /\
     step_inst_base j t = OK v /\ R is jt (u with vs_inst_idx := SUC s.vs_inst_idx)
       (v with vs_inst_idx := SUC t.vs_inst_idx)` by metis_tac[] >>
  qpat_assum `ys = _::_` (fn th => REWRITE_TAC [th, Once pure_decode_run_def]) >>
  metis_tac[]
QED

Theorem pure_decode_run_state_transport:
  (!inst s t. R s t /\ decode_fault_at inst s ==> decode_fault_at inst t) /\
  (!inst s t u. (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
       (inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
      R s t /\ step_inst_base inst s = OK u ==>
      ?v. step_inst_base inst t = OK v /\
          R (u with vs_inst_idx := SUC s.vs_inst_idx)
            (v with vs_inst_idx := SUC t.vs_inst_idx)) ==>
  !xs s t. pure_decode_run xs s /\ R s t ==> pure_decode_run xs t
Proof
  strip_tac >>
  mp_tac (Q.SPEC `\xs ys s t. ys = xs /\ R s t` (Q.GEN `R` pure_decode_run_rel_transport)) >>
  simp_tac (srw_ss()) [] >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_assum `!inst s t u. _` (qspecl_then [`i`, `s`, `t`, `u`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Definition writes_between_def:
  writes_between insts v lo hi <=>
    ?i. lo <= i /\ i < hi /\ i < LENGTH insts /\
        MEM v (EL i insts).inst_outputs
End

Definition pure_dda_step_def:
  pure_dda_step insts i j <=>
    j < i /\ i < LENGTH insts /\
    pure_decode_opcode (EL j insts).inst_opcode /\
    ?v. MEM v (EL j insts).inst_outputs /\
        MEM (Var v) (EL i insts).inst_operands /\
        ~writes_between insts v (SUC j) i
End

Inductive anchored_before:
[~use:]
  (!insts k p v u j.
     u <= j /\ j <= k /\
     (j = k \/ (EL j insts).inst_opcode = ASSERT) /\
     RTC (pure_dda_step insts) j u /\
     MEM (Var v) (EL u insts).inst_operands /\
     ~writes_between insts v (MIN u p) (MAX u p) ==>
     anchored_before insts k p v)
[~pure:]
  (!insts k p v d.
     d < MIN k p /\ pure_decode_opcode (EL d insts).inst_opcode /\
     MEM v (EL d insts).inst_outputs /\
     ~writes_between insts v (SUC d) p /\
     (!w. MEM (Var w) (EL d insts).inst_operands ==>
          anchored_before insts k d w) ==>
     anchored_before insts k p v)
End

Definition read_window_anchored_def:
  read_window_anchored insts k m <=>
    k < m /\ m < LENGTH insts /\
    MEM (EL k insts).inst_opcode [MLOAD; ILOAD; SHA3] /\
    (EL m insts).inst_opcode = ASSERT /\
    !p. k < p /\ p <= m ==>
        (pure_decode_opcode (EL p insts).inst_opcode \/
         (EL p insts).inst_opcode = ASSERT \/
         ((EL p insts).inst_opcode = NOP /\
          (EL p insts).inst_operands = [] /\ (EL p insts).inst_outputs = [])) /\
        !v. MEM (Var v) (EL p insts).inst_operands ==>
            (?i. k <= i /\ i < p /\ MEM v (EL i insts).inst_outputs) \/
            anchored_before insts k p v
End

Definition decode_abort_prefix_at_def:
  decode_abort_prefix_at bb (s:venom_state) <=>
    if s.vs_inst_idx < LENGTH bb.bb_instructions /\
       MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
    then
      ?m s' out.
        read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
        step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK s' /\
        (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
        !v. pure_decode_run
              (TAKE (m - s.vs_inst_idx)
                 (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
              (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
    else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s
End

Definition in_decode_abort_prefix_def:
  in_decode_abort_prefix (fn:ir_function) (s:venom_state) <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         decode_abort_prefix_at bb s
End

(* inst is the memory read at s's position in the block s runs, and that
   block's decode-abort prefix starts there. *)
Definition decode_read_at_def:
  decode_read_at (fn:ir_function) inst (s:venom_state) <=>
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         get_instruction bb s.vs_inst_idx = SOME inst /\
         decode_abort_prefix_at bb s
End

Theorem decode_read_step_result:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?w. t = update_var out w s
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem pure_decode_run_abort_prefix_at:
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  decode_abort_prefix_at bb s
Proof
  simp[decode_abort_prefix_at_def] >> strip_tac >> strip_tac >>
  qpat_x_assum `pure_decode_run _ _` mp_tac >>
  simp[Once rich_listTheory.DROP_CONS_EL, Once pure_decode_run_def,
       decode_fault_at_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[]
QED

Theorem decode_abort_prefix_at_state_map:
  (!s. (move s).vs_inst_idx = s.vs_inst_idx) /\
  (!s n. move (s with vs_inst_idx := n) = (move s with vs_inst_idx := n)) /\
  (!s out w. move (update_var out w s) = update_var out w (move s)) /\
  (!inst s. decode_fault_at inst s ==> decode_fault_at inst (move s)) /\
  (!inst s u. (pure_decode_opcode inst.inst_opcode \/
       MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
       step_inst_base inst s = OK u ==>
       step_inst_base inst (move s) = OK (move u)) ==>
  !bb s. decode_abort_prefix_at bb s ==> decode_abort_prefix_at bb (move s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!xs s. pure_decode_run xs s ==> pure_decode_run xs (move s)` by
    (mp_tac (BETA_RULE (Q.INST [`R` |-> `\u v. v = move u`]
        pure_decode_run_state_transport)) >>
     impl_tac
     >- (conj_tac >- simp[] >>
         rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
         qexists_tac `move u` >>
         Cases_on `inst.inst_opcode = NOP`
         >- gvs[step_inst_base_opcode_eqs] >>
         fs[MEM] >> metis_tac[]) >>
     simp[]) >>
  rpt gen_tac >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (fs[MEM] >>
      simp[decode_abort_prefix_at_def] >>
      strip_tac >>
      qexistsl_tac [`m`, `move s'`, `out`] >>
      simp[] >> metis_tac[]) >>
  fs[MEM] >> simp[decode_abort_prefix_at_def]
QED

Theorem decode_abort_prefix_requires_assert:
  decode_abort_prefix_at bb s ==>
  ?i. MEM i (DROP s.vs_inst_idx bb.bb_instructions) /\ i.inst_opcode = ASSERT
Proof
  simp[decode_abort_prefix_at_def] >> IF_CASES_TAC >>
  strip_tac
  >- (fs[read_window_anchored_def] >>
      qexists_tac `EL m bb.bb_instructions` >>
      `m - s.vs_inst_idx < LENGTH bb.bb_instructions - s.vs_inst_idx` by decide_tac >>
      `(m - s.vs_inst_idx) + s.vs_inst_idx = m` by decide_tac >>
      simp[MEM_EL] >> qexists_tac `m - s.vs_inst_idx` >> simp[rich_listTheory.EL_DROP]) >>
  metis_tac[pure_decode_run_requires_assert]
QED

Theorem decode_read_at_opcode:
  decode_read_at fn inst s ==> MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]
Proof
  simp[decode_read_at_def]
QED

Theorem decode_read_at_lookup:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  (decode_read_at fn inst s <=>
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ decode_abort_prefix_at bb s)
Proof
  simp[decode_read_at_def]
QED

Theorem decode_read_at_window:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  (decode_read_at fn inst s <=>
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ?m u out. read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
      step_inst_base inst s = OK u /\ inst.inst_outputs = [out] /\
      !v. pure_decode_run
            (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
            (update_var out v u with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = inst` by gvs[get_instruction_def] >>
  drule_all decode_read_at_lookup >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` >>
  fs[decode_abort_prefix_at_def]
QED

Theorem decode_abort_prefix_nonread:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  (decode_abort_prefix_at bb s <=> pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s)
Proof
  simp[get_instruction_def, decode_abort_prefix_at_def] >>
  strip_tac >> gvs[]
QED
