(* Trial Q3: the rows of the two-create block's code, from the hoisted read
   to the faulting CREATE, with raw_size restored from its spill slot.

   Row k is a plan stack over the pre-DFT state: vs0 (after the parameters)
   up to the first CREATE, vs1 (after it) from there on.  A slot that holds
   a hoisted read or a value computed from one (loaded, ok, its ISZERO, the
   pushed revert label) is a dead_stack_marker.  The columns of row k are
   venom_asm_rel's projections (venom_asm_rel_cols): val_col reads the plan
   stack, env holds the spill slot, memory and the world.

   TOP-LEVEL: cert_seg_plan (the code is the generated plan's assembly),
   cert_row_flow (each edge but the creates keeps the columns),
   cert_row_guard (both JUMPI exits), cert_row_request (the first CREATE
   records the pre-DFT run's request), cert_row_oversize (the second CREATE
   faults with the same requests). *)
Theory createAbortCertTrialRows
Ancestors
  createAbortCertTrialCols createAbortCertTrialPlan createAbortBlockTrial
  stackOpAsmSim stackOpSim strongPrefixSim planSpillBounds asmOpSim stackModel stackPlanGen stackPlanTypes codegenRel planExec
  asmSem asmIR venomState venomInst finite_map list
Libs
  wordsLib

(* ===== The code ===== *)

Definition cert_seg_def:
  cert_seg =
    [AsmOp "MLOAD"; AsmOp "SWAP3"; AsmOp "SWAP1"; AsmOp "SWAP3"; AsmOp "GT";
     AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"; AsmPush [54w];
     AsmPush []; AsmOp "SWAP1"; AsmOp "SWAP2"; AsmOp "SWAP3"; AsmOp "SWAP1";
     AsmOp "CREATE"; AsmPush [4w; 1024w]; AsmOp "MLOAD"; AsmOp "SWAP2";
     AsmOp "SWAP1"; AsmOp "CREATE"]
End

Theorem cert_seg_plan:
  execute_plan fmp cert_prefix_ops = cert_seg
Proof
  simp[cert_prefix_asm, cert_seg_def]
QED

(* ===== The rows ===== *)

Overload D = ``dead_stack_marker``

Definition cert_row_stacks_def:
  cert_row_stacks : operand list list =
    [[Var "bound"; Var "raw_buf"; Var "proxy_buf"; Var "load_ptr"]; (* 0 *)
     [Var "bound"; Var "raw_buf"; Var "proxy_buf"; D];
     [D; Var "raw_buf"; Var "proxy_buf"; Var "bound"];
     [D; Var "raw_buf"; Var "bound"; Var "proxy_buf"];
     [Var "proxy_buf"; Var "raw_buf"; Var "bound"; D];
     [Var "proxy_buf"; Var "raw_buf"; D];                           (* 5 *)
     [Var "proxy_buf"; Var "raw_buf"; D];
     [Var "proxy_buf"; Var "raw_buf"; D; D];
     [Var "proxy_buf"; Var "raw_buf"];
     [Var "proxy_buf"; Var "raw_buf"; Lit 54w];
     [Var "proxy_buf"; Var "raw_buf"; Lit 54w; Lit 0w];             (* 10 *)
     [Var "proxy_buf"; Var "raw_buf"; Lit 0w; Lit 54w];
     [Var "proxy_buf"; Lit 54w; Lit 0w; Var "raw_buf"];
     [Var "raw_buf"; Lit 54w; Lit 0w; Var "proxy_buf"];
     [Var "raw_buf"; Lit 54w; Var "proxy_buf"; Lit 0w];
     [Var "raw_buf"; Var "proxy"];                                  (* 15 *)
     [Var "raw_buf"; Var "proxy"; Lit 1024w];
     [Var "raw_buf"; Var "proxy"; Var "raw_size"];
     [Var "raw_size"; Var "proxy"; Var "raw_buf"];
     [Var "raw_size"; Var "raw_buf"; Var "proxy"]]                  (* 19 *)
End

(* raw_size sits in its slot until the restore's MLOAD (code index 16). *)
Definition cert_row_ps_def:
  cert_row_ps k =
    cert_ps with <| ps_stack := EL k cert_row_stacks;
                    ps_spilled := if k <= 16 then cert_ps.ps_spilled
                                  else FEMPTY |>
End

(* ===== Row lemmas in the shapes the code needs ===== *)

Theorem cert_row_binop_dead:
  venom_asm_rel lo ps vs t /\ 2 <= LENGTH ps.ps_stack /\
  asm_binop f t = AsmOK u ==>
  venom_asm_rel lo
    (ps with ps_stack :=
       SNOC D (TAKE (LENGTH ps.ps_stack - 2) ps.ps_stack)) vs u
Proof
  rw[asm_binop_def, AllCaseEqs()] >>
  irule cert_row_stack >> simp[] >>
  irule plan_stack_rel_push >> simp[] >>
  `stk = DROP 2 t.as_stack` by simp[] >> pop_assum SUBST1_TAC >>
  irule plan_stack_rel_pop >> fs[venom_asm_rel_def]
QED

Theorem cert_row_unop_dead:
  venom_asm_rel lo ps vs t /\ 1 <= LENGTH ps.ps_stack /\
  asm_unop f t = AsmOK u ==>
  venom_asm_rel lo
    (ps with ps_stack :=
       SNOC D (TAKE (LENGTH ps.ps_stack - 1) ps.ps_stack)) vs u
Proof
  rw[asm_unop_def, AllCaseEqs()] >>
  irule cert_row_stack >> simp[] >>
  irule plan_stack_rel_push >> simp[] >>
  `stk = DROP 1 t.as_stack` by simp[] >> pop_assum SUBST1_TAC >>
  irule plan_stack_rel_pop >> fs[venom_asm_rel_def]
QED

Theorem asm_step_gt_binop[local]:
  ?f. asm_step lo otp (AsmOp "GT") t = asm_binop f t
Proof
  simp[asm_step_asmop, asm_step_op_def, asm_step_arith_def,
       asm_step_compare_def] >> metis_tac[]
QED

Theorem cert_push_bytes[local]:
  !n bs. bs = encode_num_bytes n /\ n < dimword(:256) ==>
         word_of_bytes F 0w (REVERSE bs) = (n2w n:bytes32)
Proof
  rw[] >> mp_tac (Q.INST [`v` |-> `n2w n`] push_encode_roundtrip) >> simp[]
QED

Theorem cert_push_54[local]:
  word_of_bytes F 0w (REVERSE [54w]) = (54w:bytes32)
Proof
  irule cert_push_bytes >> EVAL_TAC
QED

Theorem cert_push_0[local]:
  word_of_bytes F 0w (REVERSE []) = (0w:bytes32)
Proof
  EVAL_TAC
QED

Theorem cert_push_1024[local]:
  word_of_bytes F 0w (REVERSE [4w; 1024w]) = (1024w:bytes32)
Proof
  irule cert_push_bytes >> EVAL_TAC
QED

Theorem cert_row_swap_n[local]:
  (venom_asm_rel lo ps vs t /\ 1 < LENGTH ps.ps_stack /\
   asm_step lo' otp (AsmOp "SWAP1") t = AsmOK u ==>
   venom_asm_rel lo (ps with ps_stack := stack_swap 1 ps.ps_stack) vs u) /\
  (venom_asm_rel lo ps vs t /\ 2 < LENGTH ps.ps_stack /\
   asm_step lo' otp (AsmOp "SWAP2") t = AsmOK u ==>
   venom_asm_rel lo (ps with ps_stack := stack_swap 2 ps.ps_stack) vs u) /\
  (venom_asm_rel lo ps vs t /\ 3 < LENGTH ps.ps_stack /\
   asm_step lo' otp (AsmOp "SWAP3") t = AsmOK u ==>
   venom_asm_rel lo (ps with ps_stack := stack_swap 3 ps.ps_stack) vs u)
Proof
  rpt conj_tac >> strip_tac >> irule cert_row_swap >>
  simp[swap_name_def] >> metis_tac[]
QED

(* ===== Flow: each edge but the two creates keeps the columns ===== *)

(* A row lemma whose premises are the relation, a side condition on the plan
   stack's length, and the step. *)
fun side_rule th =
  drule_then (mp_tac o SIMP_RULE (srw_ss()) []) th >>
  disch_then drule >> strip_tac

val row_tac =
  gvs[cert_row_ps_def, cert_row_stacks_def, cert_seg_def] >>
  FIRST [
    drule_all cert_row_push >> strip_tac,
    drule_all cert_row_push_label >> strip_tac,
    side_rule cert_row_mload_dead,
    side_rule cert_row_jumpi,
    side_rule (CONJUNCT1 cert_row_swap_n),
    side_rule (CONJUNCT1 (CONJUNCT2 cert_row_swap_n)),
    side_rule (CONJUNCT2 (CONJUNCT2 cert_row_swap_n))] >>
  gvs[stack_swap_def, LUPDATE_compute, cert_push_54, cert_push_0, cert_push_1024]

Theorem cert_row_flow:
  k < 19 /\ k <> 14 /\
  venom_asm_rel lo (cert_row_ps k) vs t /\
  asm_step lo' otp (EL k cert_seg) t = AsmOK u ==>
  venom_asm_rel lo (cert_row_ps (k + 1)) vs u
Proof
  strip_tac >>
  `MEM k (COUNT_LIST 19)` by simp[rich_listTheory.MEM_COUNT_LIST] >>
  pop_assum (strip_assume_tac o EVAL_RULE) >> gvs[]
  >~ [`EL 4 cert_seg`]
  >- (strip_assume_tac (Q.INST [`lo` |-> `lo'`] asm_step_gt_binop) >>
      gvs[cert_row_ps_def, cert_row_stacks_def, cert_seg_def] >>
      side_rule cert_row_binop_dead >> gvs[])
  >~ [`EL 5 cert_seg`]
  >- (gvs[cert_row_ps_def, cert_row_stacks_def, cert_seg_def,
          asm_step_iszero] >>
      side_rule cert_row_unop_dead >> gvs[])
  >~ [`EL 16 cert_seg`]
  >- (gvs[cert_row_ps_def, cert_row_stacks_def, cert_seg_def] >>
      qspecl_then [`lo`,`cert_ps with ps_stack :=
                       [Var "raw_buf"; Var "proxy"]`,`vs`,`t`,`1024`,
                   `Var "raw_size"`,`lo'`,`otp`,`u`] mp_tac
        (Q.GENL [`lo`,`ps`,`vs`,`t`,`off`,`op`,`lo'`,`otp`,`u`]
           cert_row_restore) >>
      simp[cert_ps_def, cert_spill_off_def, FLOOKUP_UPDATE,
           DOMSUB_FUPDATE] >>
      impl_tac >- fs[cert_ps_def, cert_spill_off_def] >> simp[])
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >- row_tac
  >> row_tac
QED

(* ===== The guard: both JUMPI exits land on the same row ===== *)

Theorem cert_row_guard:
  venom_asm_rel lo (cert_row_ps 7) vs t /\
  asm_step lo' otp (AsmOp "JUMPI") t = AsmOK u ==>
  venom_asm_rel lo (cert_row_ps 8) vs u /\
  (u.as_pc = t.as_pc + 1 \/
   ?dest. FLOOKUP otp (w2n (HD t.as_stack)) = SOME dest /\ u.as_pc = dest)
Proof
  strip_tac >> conj_tac
  >- (gvs[cert_row_ps_def, cert_row_stacks_def] >>
      side_rule cert_row_jumpi >> gvs[])
  >> gvs[asm_step_jumpi, asm_jumpi_def, AllCaseEqs(), asm_next_def]
QED

(* ===== Reading a slot's word off the columns ===== *)

Theorem cert_rel_el:
  venom_asm_rel lo ps vs t /\ k < LENGTH ps.ps_stack /\
  EL k (REVERSE ps.ps_stack) <> D /\
  operand_val vs lo (EL k (REVERSE ps.ps_stack)) = SOME w ==>
  k < LENGTH t.as_stack /\ EL k t.as_stack = w
Proof
  rw[venom_asm_rel_cols, cert_val_col_def] >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[]
QED

Theorem cert_rel_el_rev:
  !lo ps vs t s k w.
    venom_asm_rel lo ps vs t /\ REVERSE ps.ps_stack = s /\ k < LENGTH s /\
    EL k s <> D /\ operand_val vs lo (EL k s) = SOME w ==>
    EL k t.as_stack = w
Proof
  metis_tac[cert_rel_el, LENGTH_REVERSE]
QED

Theorem cert_row_rev14[local]:
  REVERSE (cert_row_ps 14).ps_stack =
    [Lit 0w; Var "proxy_buf"; Lit 54w; Var "raw_buf"]
Proof
  simp[cert_row_ps_def, cert_row_stacks_def]
QED

Theorem cert_row_rev19[local]:
  REVERSE (cert_row_ps 19).ps_stack =
    [Var "proxy"; Var "raw_buf"; Var "raw_size"]
Proof
  simp[cert_row_ps_def, cert_row_stacks_def]
QED

Theorem cert_row_len[local]:
  LENGTH (cert_row_ps 14).ps_stack = 4 /\ LENGTH (cert_row_ps 19).ps_stack = 3
Proof
  simp[cert_row_ps_def, cert_row_stacks_def]
QED

Theorem cert_list_shape[local]:
  (LENGTH l = 4 /\ EL 0 l = a /\ EL 1 l = b /\ EL 2 l = c ==>
   l = [a; b; c; EL 3 l]) /\
  (LENGTH l = 3 /\ EL 2 l = c ==> l = [EL 0 l; EL 1 l; c])
Proof
  rw[LIST_EQ_REWRITE] >>
  `x = 0 \/ x = 1 \/ x = 2 \/ x = 3` by decide_tac >> gvs[]
QED

Theorem cert_row14_slots[local]:
  venom_asm_rel lo (cert_row_ps 14) vs t /\
  FLOOKUP vs.vs_vars "proxy_buf" = SOME pb ==>
  EL 0 t.as_stack = 0w /\ EL 1 t.as_stack = pb /\ EL 2 t.as_stack = 54w
Proof
  strip_tac >>
  qpat_x_assum `venom_asm_rel _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [venom_asm_rel_cols, cert_row_len]) >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_x_assum (qspec_then `2` mp_tac) >>
  rw[cert_val_col_def, cert_row_rev14, operand_val_def, dead_stack_marker_def] >>
  gvs[]
QED

Theorem cert_row19_slot[local]:
  venom_asm_rel lo (cert_row_ps 19) vs t /\
  FLOOKUP vs.vs_vars "raw_size" = SOME rs ==> EL 2 t.as_stack = rs
Proof
  strip_tac >>
  qpat_x_assum `venom_asm_rel _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [venom_asm_rel_cols, cert_row_len]) >>
  first_x_assum (qspec_then `2` mp_tac) >>
  rw[cert_val_col_def, cert_row_rev19, operand_val_def, dead_stack_marker_def] >>
  gvs[]
QED

(* ===== The first CREATE: request k from the columns ===== *)

(* The window the first CREATE reads, proxy_buf .. proxy_buf+54, lies
   outside the spill region: a codegen fact about the buffer, not an
   agreement assumption. *)
Theorem cert_row_request:
  venom_asm_rel lo (cert_row_ps 14) vs0 t /\
  lookup_var "proxy_buf" vs0 = SOME pb /\
  (w2n pb + 54 <= 1024 \/ 1056 <= w2n pb) /\
  ~vs0.vs_call_ctx.cc_static /\
  exec_create proxy_create vs0 0w pb 54w NONE = OK vs1 /\
  asm_step lo' otp (AsmOp "CREATE") t = AsmOK u ==>
  venom_asm_rel lo (cert_row_ps 15) vs1 u /\
  u.as_requests = vs1.vs_requests /\ u.as_outcomes = vs1.vs_outcomes
Proof
  strip_tac >>
  `LENGTH t.as_stack = 4` by
    (fs[venom_asm_rel_cols, cert_row_ps_def, cert_row_stacks_def]) >>
  qpat_assum `lookup_var _ _ = _` (assume_tac o REWRITE_RULE [lookup_var_def]) >>
  `EL 0 t.as_stack = 0w /\ EL 1 t.as_stack = pb /\ EL 2 t.as_stack = 54w` by
    (irule cert_row14_slots >> metis_tac[]) >>
  `?rb. t.as_stack = [0w; pb; 54w; rb]` by
    (qexists_tac `EL 3 t.as_stack` >> metis_tac[cert_list_shape]) >>
  qspecl_then [`lo`,`cert_row_ps 14`,`vs0`,`t`,`1024`,`0w`,`pb`,`54w`,`[rb]`,
               `proxy_create`,`"proxy"`,`vs1`,`lo'`,`otp`,`u`] mp_tac
    (Q.GENL [`lo`,`ps`,`vs`,`t`,`sb`,`value`,`off`,`sz`,`stk`,`inst`,`out`,
             `vs'`,`lo'`,`otp`,`u`] cert_row_create) >>
  impl_tac
  >- (simp[cert_row_ps_def, cert_row_stacks_def, cert_ps_def, cert_alloc_def,
           cert_spill_off_def, plan_slots_bounded_def, FLOOKUP_UPDATE,
           proxy_create_def, mk_inst_def] >>
      EVAL_TAC >> rw[] >> fs[]) >>
  strip_tac >> simp[] >>
  TRY (fn (asl,w) =>
    let val th = ASSUME (first (can (find_term (same_const ``stack_push``))) asl)
        val ps = rand (rator (rator (concl th)))
        val eq = EQT_ELIM (EVAL (mk_eq (ps, ``cert_row_ps 15``)))
    in ACCEPT_TAC (REWRITE_RULE [eq] th) (asl,w) end) >>
  simp[cert_row_ps_def, cert_row_stacks_def, cert_ps_def, cert_alloc_def,
       cert_spill_off_def, plan_slots_bounded_def, FLOOKUP_UPDATE,
       proxy_create_def, mk_inst_def] >>
  EVAL_TAC >> rw[] >> fs[]
QED

(* ===== The second CREATE: the oversized size faults ===== *)

Theorem cert_row_oversize:
  venom_asm_rel lo (cert_row_ps 19) vs1 t /\
  lookup_var "raw_size" vs1 = SOME rs /\ w2n rs > 2 * max_code_size ==>
  asm_step lo' otp (AsmOp "CREATE") t = AsmFault (t with as_returndata := []) /\
  t.as_requests = vs1.vs_requests
Proof
  strip_tac >>
  `LENGTH t.as_stack = 3` by
    (fs[venom_asm_rel_cols, cert_row_ps_def, cert_row_stacks_def]) >>
  qpat_assum `lookup_var _ _ = _` (assume_tac o REWRITE_RULE [lookup_var_def]) >>
  `EL 2 t.as_stack = rs` by (irule cert_row19_slot >> metis_tac[]) >>
  conj_tac >- (
    `t.as_stack = [EL 0 t.as_stack; EL 1 t.as_stack; rs]` by
      metis_tac[cert_list_shape] >>
    metis_tac[cert_row_create_oversize]) >>
  fs[venom_asm_rel_def]
QED
