(* Trial (Q4): the rows package and the peephole certificate mode over the
   value columns, with a CREATE dispatch, and one rewriting peephole window
   carrying the columns.

   The package and mode are stated, not proved: each statement is a
   definition of a proposition (package_v_stmt, mode_v_stmt) so it is
   type-checked without a cheat.  Their shape follows
   pending_rows_rooted_package and stack_peephole_abort_certificate_mode:
   Shape becomes shape_v (val_col and env in place of the boolean column
   and the fixed request list), Flow becomes flow_v, and Rows gains a
   CREATE case: stop when every word slot 2 admits is an oversize initcode
   length, else fall through with the address on top.

   Proved: the SWAP1-then-commutative window, which the peephole rewrites
   to the operation alone (cert_comm_window_rewrites), keeps the exit row's
   columns (cert_comm_window). *)
Theory createAbortCertTrialPackage
Ancestors
  createAbortCertTrialCols staticAbortOptStack staticAbortStraight
  stackOpAsmSim planExec asmOptimizer asmSymSem asmSem asmIR list words

(* ===== Rows with a CREATE dispatch ===== *)

Definition cert_target_def:
  cert_target p (pc:(num#num)->num) (tag:(num#num)->num->(string#num)option)
              x y <=>
    ?l origin off. tag x 0 = SOME(l,origin) /\
      FLOOKUP (SND(compute_label_offsets p)) l = SOME off /\
      off < dimword(:256) /\ FLOOKUP (build_offset_to_pc p) off = SOME(pc y)
End

Definition cert_dispatch_def:
  cert_dispatch p (cc:call_context) pc (height:(num#num)->num) tag
                (val_col:(num#num)->num->bytes32->bool) x
                (R:(num#num)->bool) <=>
    let h = height x in
    let fall = (\y. pc y = pc x + 1) in
    let arm = (\P n. ?y. R y /\ P y /\ height y = n) in
    let legal = (\P n. !y. R y ==> P y /\ height y = n) in
    let next = (\n. arm fall n /\ legal fall n) in
    let untagged = (\a. !k. k < a ==> tag x k = NONE) in
    let stop = (\a. a <= h /\ untagged a /\ !y. ~R y) in
    let lo = SND (compute_label_offsets p) in
    case EL (pc x) p of
      AsmLabel l => next h
    | AsmPush bs => next (h+1)
    | AsmPushLabel l => IS_SOME (FLOOKUP lo l) /\ next (h+1)
    | AsmPushOfst l d => IS_SOME (FLOOKUP lo l) /\ next (h+1)
    | AsmOp name =>
        if name = "INVALID" then stop 0
        else if name = "REVERT" then stop 2
        else if MEM name ["SSTORE";"TSTORE";"LOG0";"LOG1";"LOG2";"LOG3";"LOG4"]
          then cc.cc_static /\ stop (asm_op_arity name)
        else if name = "CREATE" then
          untagged 3 /\
          (((!w. val_col x 2 w ==> 2 * max_code_size < w2n w) /\ stop 3) \/
           (3 <= h /\ next (h - 2)))
        else
          (case ALOOKUP dup_table name of
             SOME n => n < h /\ next (h+1)
           | NONE => case ALOOKUP swap_table name of
               SOME n => 0 < n /\ n < h /\ next h
             | NONE =>
               if name = "JUMP" then
                 1 <= h /\ arm (cert_target p pc tag x) (h-1) /\
                 legal (cert_target p pc tag x) (h-1)
               else if name = "JUMPI" then
                 2 <= h /\ tag x 1 = NONE /\ arm fall (h-2) /\
                 arm (cert_target p pc tag x) (h-2) /\
                 legal (\y. fall y \/ cert_target p pc tag x y) (h-2)
               else
                 ?m. static_abort_straight name m /\ asm_op_arity name <= h /\
                     untagged (asm_op_arity name) /\
                     next (h - asm_op_arity name + m))
    | _ => F
End

Definition rows_v_def:
  rows_v p cc (V:(num#num)->bool) (rank:(num#num)->num) pc height need tag
         val_col env edge <=>
    (!x. x IN V ==>
       (need x ==> cc.cc_static) /\
       (!k l origin. tag x k = SOME(l,origin) ==>
          k < height x /\ origin < LENGTH p /\
          (EL origin p = AsmPushLabel l \/ EL origin p = AsmPushOfst l 0) /\
          ?off dest. FLOOKUP (SND(compute_label_offsets p)) l = SOME off /\
            off < dimword(:256) /\ FLOOKUP (build_offset_to_pc p) off = SOME dest)) /\
    (!x y. edge x y ==> x IN V /\ y IN V /\ rank y < rank x /\
       flow_v p pc height tag val_col env x y) /\
    (!x. x IN V ==>
       pc x < LENGTH p /\ cert_dispatch p cc pc height tag val_col x (edge x))
End

Definition cert_edge_ok_def:
  cert_edge_ok p pc height tag val_col env x y <=>
    flow_v p pc height tag val_col env x y /\
    (if EL (pc x) p = AsmOp "JUMP" then cert_target p pc tag x y
     else if EL (pc x) p = AsmOp "JUMPI" then
       pc y = pc x + 1 \/ cert_target p pc tag x y
     else pc y = pc x + 1)
End

(* An abort keeps the requests of the state it aborts from; env pins those
   to the pre-DFT run's, creates included. *)
Definition open_v_def:
  open_v p cc (V:(num#num)->bool) X (rank:(num#num)->num) pc height need tag
         val_col env edge <=>
    let S = shape_v p cc pc height need tag val_col env in
    let lo = SND (compute_label_offsets p) in
    let otp = build_offset_to_pc p in
    FINITE V /\ X SUBSET V /\
    (!x. x IN V ==> ?t. S x t) /\
    (!x. x IN V DIFF X ==> pc x < LENGTH p) /\
    (!x y. edge x y ==> x IN V DIFF X /\ y IN V /\ rank y < rank x /\
       cert_edge_ok p pc height tag val_col env x y) /\
    (!x t. x IN V DIFF X /\ S x t ==>
       (?u. (asm_steps lo otp p 1 t = AsmRevert u \/
             asm_steps lo otp p 1 t = AsmFault u) /\
            u.as_requests = t.as_requests) \/
       (?y u. edge x y /\ asm_steps lo otp p 1 t = AsmOK u /\ S y u))
End

Definition cert_reach_def:
  cert_reach (edge:(num#num)->(num#num)->bool) e x <=>
    ?n (path:num->num#num).
      path 0 = e /\ path n = x /\ !k. k < n ==> edge (path k) (path (SUC k))
End

(* ===== The two statements ===== *)

Definition package_v_stmt_def:
  package_v_stmt <=>
    !q (u:sym_state) (t:asm_state) V e rank pc height need tag val_col env
     edge.
      FINITE V /\ e IN V /\
      rows_v q t.as_call_ctx V rank pc height need tag val_col env edge /\
      (!x y. edge x y ==> cert_edge_ok q pc height tag val_col env x y) /\
      shape_v q t.as_call_ctx pc height need tag val_col env e t /\
      (!k l origin. tag e k = SOME(l,origin) ==>
         k < LENGTH u.sym_stack /\ EL k u.sym_stack = Lab l 0) ==>
      let live = {x | x IN V /\ cert_reach edge e x} in
      let ledge = (\x y. x IN live /\ edge x y) in
      e IN live /\ (!x. x IN live ==> cert_reach ledge e x) /\
      rows_v q t.as_call_ctx live rank pc height need tag val_col env ledge /\
      open_v q t.as_call_ctx live {} rank pc height need tag val_col env ledge
End

Definition mode_v_stmt_def:
  mode_v_stmt allow_own <=>
    !orig s data req_bound.
      let entry = (\p.
        s.as_pc = 0 /\ s.as_code = assemble orig ++ data /\
        asm_static_wf orig /\ asm_static_wf p /\
        FILTER is_data_inst p = FILTER is_data_inst orig) in
      let lo = (\p. if allow_own then lo_reloc p orig
                    else SND (compute_label_offsets p)) in
      let s0 = (\p. if allow_own then s
                    else s with as_code := assemble p ++ data) in
      let pending = (\p.
        ?j t u V e rank pc height need tag val_col env edge.
          asm_steps (lo p) (build_offset_to_pc p) p j (s0 p) = AsmOK t /\
          sym_steps_mode allow_own p (asm_data_env orig (assemble orig ++ data))
            s.as_code j (sym_init s) = SymOK u /\
          (if allow_own then
             asm_sym_rel_own (lo_reloc p orig) p (asm_data_env orig s.as_code)
               s.as_code
           else asm_sym_rel p (asm_data_env p (assemble p ++ data))) t u /\
          t.as_pc = u.sym_base.as_pc /\ LENGTH t.as_stack = LENGTH u.sym_stack /\
          t.as_call_ctx = u.sym_base.as_call_ctx /\
          t.as_requests = u.sym_base.as_requests /\
          t.as_requests <<= req_bound /\
          rows_v p t.as_call_ctx V rank pc height need tag val_col env edge /\
          open_v p t.as_call_ctx V {} rank pc height need tag val_col env edge /\
          e IN V /\ (!x. x IN V ==> cert_reach edge e x) /\
          shape_v p t.as_call_ctx pc height need tag val_col env e t /\
          (!k l origin. tag e k = SOME(l,origin) ==>
             k < LENGTH u.sym_stack /\ EL k u.sym_stack = Lab l 0)) in
      let terminal = (\p.
        ?n out.
          (asm_steps (lo p) (build_offset_to_pc p) p n (s0 p) = AsmRevert out \/
           asm_steps (lo p) (build_offset_to_pc p) p n (s0 p) = AsmFault out) /\
          sym_terminal (sym_steps_mode allow_own p
            (asm_data_env orig (assemble orig ++ data)) s.as_code n
            (sym_init s)) /\
          out.as_requests <<= req_bound) in
      !p q ch.
        entry p /\ (terminal p \/ pending p) /\
        stack_peephole_opts p = SOME (q,ch) ==>
        entry q /\ (terminal q \/ pending q)
End

(* ===== One rewriting window: SWAP1 then a commutative operation ===== *)

(* The window on the trial's create-2 value (xor, then the create). *)
Theorem cert_comm_window_rewrites:
  stack_peephole_opts [AsmOp "SWAP1"; AsmOp "XOR"; AsmOp "CREATE"] =
  SOME ([AsmOp "XOR"; AsmOp "CREATE"], T)
Proof
  EVAL_TAC
QED

Theorem cert_comm_binop:
  MEM name ["ADD";"MUL";"EQ";"AND";"OR";"XOR"] ==>
  ALOOKUP dup_table name = NONE /\ ALOOKUP swap_table name = NONE /\
  asm_op_arity name = 2 /\
  ?f. (!lo otp t. asm_step lo otp (AsmOp name) t = asm_binop f t) /\
      (!a b. f a b = f b a)
Proof
  simp[] >> strip_tac >> gvs[] >>
  CONV_TAC (computeLib.RESTR_EVAL_CONV [``asm_binop``]) >>
  FIRST [qexists `word_add` >> simp[wordsTheory.WORD_ADD_COMM] >> NO_TAC,
         qexists `word_mul` >> simp[wordsTheory.WORD_MULT_COMM] >> NO_TAC,
         qexists `word_and` >> simp[wordsTheory.WORD_AND_COMM] >> NO_TAC,
         qexists `word_or` >> simp[wordsTheory.WORD_OR_COMM] >> NO_TAC,
         qexists `word_xor` >> simp[wordsTheory.WORD_XOR_COMM] >> NO_TAC,
         qexists `\x y. b2w (x=y)` >> simp[] >>
         rpt gen_tac >> AP_TERM_TAC >> MATCH_ACCEPT_TAC EQ_SYM_EQ]
QED

Theorem cert_flow_swap1_height:
  flow_v p pc height tag val_col env x y /\ EL (pc x) p = AsmOp "SWAP1" ==>
  1 < height x /\ height y = height x
Proof
  `ALOOKUP dup_table "SWAP1" = NONE /\ ALOOKUP swap_table "SWAP1" = SOME 1`
    by EVAL_TAC >>
  strip_tac >> qpat_x_assum `flow_v _ _ _ _ _ _ _ _` mp_tac >>
  simp[flow_v_def, LET_THM]
QED

(* The SWAP1 edge: every inherited column comes from the swapped slot. *)
Theorem cert_flow_swap1:
  flow_v p pc height tag val_col env x y /\ EL (pc x) p = AsmOp "SWAP1" /\
  cert_admits (height x) (val_col x) (env x) t /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp "SWAP1") t = AsmOK u ==>
  cert_admits (height y) (val_col y) (env y) u
Proof
  strip_tac >>
  `ALOOKUP dup_table "SWAP1" = NONE /\ ALOOKUP swap_table "SWAP1" = SOME 1`
    by EVAL_TAC >>
  qpat_x_assum `flow_v _ _ _ _ _ _ _ _` mp_tac >>
  simp[flow_v_def, LET_THM] >> strip_tac >>
  `1 < LENGTH t.as_stack` by fs[cert_admits_def] >>
  `u = asm_next (t with as_stack :=
         LUPDATE (HD t.as_stack) 1 (LUPDATE (EL 1 t.as_stack) 0 t.as_stack))`
    by (qspecl_then [`SND (compute_label_offsets p)`, `build_offset_to_pc p`,
                     `1`, `t`] mp_tac asm_step_swap_ok >>
        `swap_name 1 = "SWAP1"` by EVAL_TAC >> simp[] >> fs[]) >>
  fs[cert_admits_def] >>
  `val_col x 0 (HD t.as_stack)` by
    (`0 < height x` by simp[] >>
     Cases_on `t.as_stack` >> fs[] >> res_tac >> fs[]) >>
  rw[asm_next_def] >>
  TRY (qpat_x_assum `!t' u'. _ /\ asm_step _ _ _ t' = AsmOK u' ==> _`
         (qspec_then `t` mp_tac) >> fs[asm_next_def] >> NO_TAC) >>
  qpat_x_assum `!k. _ ==> _ < height x /\ _` (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >> first_x_assum irule >> rw[EL_LUPDATE] >>
  TRY (gvs[] >> NO_TAC) >>
  qpat_assum `!k. k < height x ==> val_col x k _` irule >> simp[]
QED

(* A commutative operation's edge: slot 0 is fresh, the rest inherited. *)
Theorem cert_flow_comm:
  flow_v p pc height tag val_col env x y /\ EL (pc x) p = AsmOp name /\
  MEM name ["ADD";"MUL";"EQ";"AND";"OR";"XOR"] /\
  height y + 1 = height x /\
  cert_admits (height x) (val_col x) (env x) t /\
  asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
    (AsmOp name) t = AsmOK u ==>
  cert_admits (height y) (val_col y) (env y) u
Proof
  strip_tac >> drule cert_comm_binop >> strip_tac >>
  qpat_x_assum `MEM _ _` kall_tac >>
  qpat_x_assum `flow_v _ _ _ _ _ _ _ _` mp_tac >>
  simp[flow_v_def, LET_THM] >> strip_tac >>
  `?a b stk. t.as_stack = a :: b :: stk` by
    (fs[cert_admits_def] >> Cases_on `t.as_stack` >> fs[] >>
     Cases_on `t'` >> fs[]) >>
  `u = asm_next (t with as_stack := f a b :: stk)` by
    gvs[asm_binop_def] >>
  fs[cert_admits_def] >> rpt strip_tac
  >- gvs[asm_next_def]
  >- (first_x_assum drule >> rw[] >> gvs[asm_next_def] >>
      Cases_on `k` >> fs[]
      >- (qpat_x_assum `!t' u'. _ ==> val_col y 0 _`
            (qspecl_then [`t`, `t with <|as_stack := f a b::stk;
                                         as_pc := t.as_pc + 1|>`] mp_tac) >>
          simp[]) >>
      `height x + SUC n - height y = SUC (SUC n)` by simp[] >>
      fs[] >>
      qpat_x_assum `!w. _ ==> val_col y _ w` irule >>
      qpat_x_assum `!k. k < height x ==> _` (qspec_then `SUC (SUC n)` mp_tac) >>
      simp[])
  >- (first_x_assum irule >> qexists `t` >> simp[])
QED

(* KEY LEMMA (trial): the rewritten window keeps the exit row's columns.
   The original code walks x -SWAP1-> m0 -name-> z; the peephole deletes
   the SWAP1, so the new edge runs the operation straight from x's states.
   It lands in z's columns because the operation commutes and env reads
   neither the stack nor the pc. *)
Theorem cert_comm_window:
  flow_v p pc height tag val_col env x m0 /\ EL (pc x) p = AsmOp "SWAP1" /\
  flow_v p pc height tag val_col env m0 z /\ EL (pc m0) p = AsmOp name /\
  MEM name ["ADD";"MUL";"EQ";"AND";"OR";"XOR"] /\
  height z + 1 = height m0 /\
  (!s n. env z (s with as_pc := n) <=> env z s) /\
  cert_admits (height x) (val_col x) (env x) t /\
  asm_step lo' otp' (AsmOp name) t = AsmOK u ==>
  cert_admits (height z) (val_col z) (env z) u
Proof
  strip_tac >> drule_all cert_flow_swap1_height >> strip_tac >>
  drule cert_comm_binop >> strip_tac >>
  `?a b stk. t.as_stack = a :: b :: stk` by
    (fs[cert_admits_def] >> Cases_on `t.as_stack` >> fs[] >>
     Cases_on `t'` >> fs[]) >>
  qabbrev_tac `t1 = asm_next (t with as_stack := b :: a :: stk)` >>
  `asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
     (AsmOp "SWAP1") t = AsmOK t1` by
    (qspecl_then [`SND (compute_label_offsets p)`, `build_offset_to_pc p`,
                  `1`, `t`] mp_tac asm_step_swap_ok >>
     `swap_name 1 = "SWAP1"` by EVAL_TAC >>
     simp[Abbr `t1`, asm_next_def] >>
     rw[asm_state_component_equality] >> EVAL_TAC) >>
  `cert_admits (height m0) (val_col m0) (env m0) t1` by
    metis_tac[cert_flow_swap1] >>
  `asm_step (SND (compute_label_offsets p)) (build_offset_to_pc p)
     (AsmOp name) t1 = AsmOK (asm_next (t1 with as_stack := f b a :: stk))` by
    simp[asm_binop_def, Abbr `t1`, asm_next_def] >>
  drule_all cert_flow_comm >> strip_tac >>
  `u = asm_next (t with as_stack := f a b :: stk)` by gvs[asm_binop_def] >>
  qpat_x_assum `cert_admits _ _ (env z) _` mp_tac >>
  simp[cert_admits_def] >> strip_tac >>
  `asm_next (t with as_stack := f a b :: stk) =
   asm_next (t1 with as_stack := f a b :: stk) with as_pc := t.as_pc + 1` by
    simp[Abbr `t1`, asm_next_def, asm_state_component_equality] >>
  pop_assum SUBST1_TAC >> simp[]
QED
