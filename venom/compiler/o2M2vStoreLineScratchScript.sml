(* Scratch: Mem2Var's store line on the O2 walk rows 0..8, the reader's
   store premise in the every-path form, and how the two meet at row 8.
   Statements only. *)
Theory o2M2vStoreLineScratch
Ancestors
  pair list arithmetic venomInst mem2varDefs sccpDefs memLocDefs venomWf callLayoutDefs
  invokeCopyFwdCommonDefs readonlyMemoryArgsDefs
  mem2varReach dfgAnalysisProps venomFnInstsProofs venomWfProps
  venomExecProofs lowerDloadDescriptorObservation

(* ===== The store line ===== *)

(* inst sits at point (k,i) of path (block EL k path, index i), strictly
   before index j of the path's last block. *)
Definition fn_path_inst_before_def:
  fn_path_inst_before fn path j (k,i) inst <=>
    k < LENGTH path /\ (k = LENGTH path - 1 ==> i < j) /\
    ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = EL k path /\
         i < LENGTH bb.bb_instructions /\ EL i bb.bb_instructions = inst
End

(* M: the variables an address from allocation output ao can flow through
   at row k.  ASSIGN and every PHI input; up to row 4 also an
   SCCP-foldable instruction reading a member, where ADD and SUB need a
   literal operand. *)
Inductive m2v_addr_member:
[~root:]
  m2v_addr_member (k : num) fn ao ao
[~assign:]
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  m2v_addr_member k fn ao u ==>
  m2v_addr_member k fn ao v
[~phi:]
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\
  m2v_addr_member k fn ao u ==>
  m2v_addr_member k fn ao v
[~fold:]
  k <= 4 /\ MEM i (fn_insts fn) /\ is_sccp_foldable i.inst_opcode /\
  MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
   ?w. MEM (Lit w) i.inst_operands) /\
  m2v_addr_member k fn ao u ==>
  m2v_addr_member k fn ao v
End

(* W: singly defined variables holding ao's value at row k.  ao itself,
   singly defined ASSIGN copies, and up to row 4 zero-offset ADD/SUB
   copies. *)
Inductive m2v_write_member:
[~root:]
  LENGTH (FILTER (\d. MEM ao d.inst_outputs) (fn_insts fn)) = 1 ==>
  m2v_write_member (k : num) fn ao ao
[~assign:]
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  m2v_write_member k fn ao u ==>
  m2v_write_member k fn ao v
[~offset:]
  k <= 4 /\ MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  (i.inst_opcode = ADD /\
   (i.inst_operands = [Var u; Lit 0w] \/ i.inst_operands = [Lit 0w; Var u]) \/
   i.inst_opcode = SUB /\ i.inst_operands = [Var u; Lit 0w]) /\
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  m2v_write_member k fn ao u ==>
  m2v_write_member k fn ao v
End

(* branch_forces tl fn u v w: the landed SCCP evaluation, started from an
   executable empty lattice (every variable CL_Top), run through a tail of
   u ending in JMP [Label v], across the edge u -> v (sccp_edge_transfer:
   v's PHIs from u's values, targets reset), then through v, leaves exactly
   the target w; v ends in a JNZ.  With u = v the run is a tail of v alone
   and v's PHIs stay CL_Top.  With tl = F both tails are the whole blocks
   (the walk form).  With tl = T (the pre-walk form) a tail may be a proper
   suffix, and both tails hold no INVOKE; at u <> v the run still covers
   the whole of v.  Every step is sccp_transfer_inst / sccp_edge_transfer
   (sccpDefs:178, :261): no second evaluator. *)
Definition branch_forces_def:
  branch_forces tl fn u v w <=>
    let run = FOLDL (\lat i. sccp_transfer_inst fn i lat) in
    let start = sccp_bottom with sl_executable := T in
    ?vb vpre vtl.
      lookup_block v fn.fn_blocks = SOME vb /\
      vb.bb_instructions = vpre ++ vtl /\ vtl <> [] /\
      (LAST vtl).inst_opcode = JNZ /\
      (if tl then EVERY (\i. i.inst_opcode <> INVOKE) vtl else vpre = []) /\
      if u = v then FDOM (run start vtl).sl_targets = {w}
      else
        vpre = [] /\
        ?ub upre utl.
          lookup_block u fn.fn_blocks = SOME ub /\
          ub.bb_instructions = upre ++ utl /\ utl <> [] /\
          (LAST utl).inst_opcode = JMP /\
          (LAST utl).inst_operands = [Label v] /\
          (if tl then EVERY (\i. i.inst_opcode <> INVOKE) utl
           else upre = []) /\
          FDOM (run (sccp_edge_transfer fn u v (run start utl))
                    vb.bb_instructions).sl_targets = {w}
End

(* The repair's disjunct, stated once for the caller line and the callee
   fact.  For allocation output ao at row k and an entry path: some block
   w_bb holds an ADD with an operand in W.  Rows 0 to 5: both operands are
   variables, and w_bb lies on the path or is forced from a block v before
   the path's last one, with u = v or u the block before v on the path.
   Rows 6 to 8: w_bb is reachable, and the other operand is unconstrained
   (SCCP at 5 -> 6 may turn it into a literal).

   jo = NONE is the walk form (rows 0 to 8).  jo = SOME j is the pre-walk
   form, j the read's index in the path's last block, and it adds three
   things at rows 0 to 5: on the path, if w_bb occurs only last, no INVOKE
   lies from the read up to an ADD after it; when forced, no INVOKE lies
   before the ADD in w_bb; and branch_forces takes INVOKE-free tails. *)
Definition m2v_add_witness_def:
  m2v_add_witness k fn ao path jo <=>
    ?w_bb i x y m.
      MEM w_bb fn.fn_blocks /\ MEM i w_bb.bb_instructions /\
      i.inst_opcode = ADD /\ i.inst_operands = [x; y] /\
      (x = Var m \/ y = Var m) /\ m2v_write_member k fn ao m /\
      if k <= 5 then
        (?a b. x = Var a /\ y = Var b) /\
        (MEM w_bb.bb_label path /\
         (!j. jo = SOME j /\ ~MEM w_bb.bb_label (FRONT path) ==>
              !idx. idx < LENGTH w_bb.bb_instructions /\
                    EL idx w_bb.bb_instructions = i /\ j < idx ==>
                    EVERY (\l. l.inst_opcode <> INVOKE)
                      (TAKE (idx - j) (DROP j w_bb.bb_instructions))) \/
         (IS_SOME jo ==>
          ?pre post. w_bb.bb_instructions = pre ++ [i] ++ post /\
                     EVERY (\l. l.inst_opcode <> INVOKE) pre) /\
         ?n. n < LENGTH path - 1 /\
             (branch_forces (IS_SOME jo) fn (EL n path) (EL n path)
                w_bb.bb_label \/
              0 < n /\
              branch_forces (IS_SOME jo) fn (EL (n - 1) path) (EL n path)
                w_bb.bb_label))
      else fn_reachable fn w_bb.bb_label
End

(* A write the line counts for allocation output ao at row k: a memory write
   whose destination is in W, or an INVOKE with an operand in W. *)
Definition m2v_line_write_def:
  m2v_line_write k fn ao i <=>
    (?ops w. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w /\
             m2v_write_member k fn ao w) \/
    (i.inst_opcode = INVOKE /\
     ?w. MEM (Var w) i.inst_operands /\ m2v_write_member k fn ao w)
End

(* The line at row k: for each literal-32 ALLOCA a with output ao, if some
   MSTORE has its address in M, then every MLOAD or RETURN addressed
   through M has, on every entry path whose part before the read holds a,
   a counted write (m2v_line_write) before the read, or the path has the
   ADD witness (m2v_add_witness). *)
Definition m2v_store_line_def:
  m2v_store_line k fn <=>
    !a ao.
      MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
      a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
      (?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
                st.inst_operands = [Var v; x] /\ m2v_addr_member k fn ao v) ==>
      !bb j v rest path.
        MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
        ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
         (EL j bb.bb_instructions).inst_opcode = RETURN) /\
        (EL j bb.bb_instructions).inst_operands = Var v :: rest /\
        m2v_addr_member k fn ao v /\
        is_fn_path fn path /\ path <> [] /\
        (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
        LAST path = bb.bb_label /\
        (?p. fn_path_inst_before fn path j p a) ==>
        (?q w_inst.
           fn_path_inst_before fn path j q w_inst /\
           m2v_line_write k fn ao w_inst) \/
        m2v_add_witness k fn ao path NONE
End

(* ===== Before the walk: context form ===== *)

(* Pre-walk context form of the Mem2Var store line: the guard's new class.
   An INVOKE operand in M (allocation output ao, row index k; the pre-walk
   form uses k = 0) at a position the callee may write that is not the
   return-buffer position.  C is the unit's context at the position where
   the form is read; fn is one of C.ctx_functions.

   "May write" is a write set W, callee name to argument indices, as in
   inline_ptr_ok: no callee name, or pos - 1 IN W nm.  At the W of
   m2v_store_line_pre_walk this is not icf_is_readonly_op
   (readonly_mem_analyze C) i pos, which both forwarding passes read.
   "Return-buffer position" is pos = 1 under
   icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i.  Together
   this is ircf_invoke_op_may_write (internalReturnCopyFwdDefs:41) with its
   return-buffer arm removed.  pos counts all operands (0 = callee label),
   as icf_is_readonly_op does. *)
Definition m2v_mutable_arg_guard_def:
  m2v_mutable_arg_guard W C k fn ao <=>
    ?i pos v.
      MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      0 < pos /\ pos < LENGTH i.inst_operands /\
      EL pos i.inst_operands = Var v /\ m2v_addr_member k fn ao v /\
      (!nm. icf_get_callee_name i = SOME nm ==> pos - 1 IN W nm) /\
      ~(pos = 1 /\
        icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i)
End

(* Pre-walk reads through M, in context C: MLOAD and RETURN by address; an
   INVOKE operand at any position but the return-buffer one; an MCOPY's
   source; any DRET operand. *)
Definition m2v_ctx_read_def:
  m2v_ctx_read C fn ao i <=>
    ((i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN) /\
     ?v rest. i.inst_operands = Var v :: rest /\ m2v_addr_member 0 fn ao v) \/
    (i.inst_opcode = INVOKE /\
     ?pos v. 0 < pos /\ pos < LENGTH i.inst_operands /\
             EL pos i.inst_operands = Var v /\ m2v_addr_member 0 fn ao v /\
             ~(pos = 1 /\
               icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i)) \/
    (i.inst_opcode = MCOPY /\
     ?d v sz. i.inst_operands = [d; Var v; sz] /\ m2v_addr_member 0 fn ao v) \/
    (i.inst_opcode = DRET /\
     ?v. MEM (Var v) i.inst_operands /\ m2v_addr_member 0 fn ao v)
End

(* Pre-walk counted writes: a memory write into W, or W at the
   return-buffer position of an INVOKE whose callee has one. *)
Definition m2v_ctx_write_def:
  m2v_ctx_write C fn ao i <=>
    (?ops w. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w /\
             m2v_write_member 0 fn ao w) \/
    (i.inst_opcode = INVOKE /\ 1 < LENGTH i.inst_operands /\
     icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i /\
     ?w. EL 1 i.inst_operands = Var w /\ m2v_write_member 0 fn ao w)
End

(* The pre-walk guard for allocation output ao in function fn of context
   C: an MSTORE through M, M at a return-buffer position, or the
   mutable-argument class (working form, unsigned). *)
Definition m2v_ctx_guard_def:
  m2v_ctx_guard W C fn ao <=>
    (?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
              st.inst_operands = [Var v; x] /\ m2v_addr_member 0 fn ao v) \/
    (?i v. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
           1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
           m2v_addr_member 0 fn ao v /\
           icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i) \/
    m2v_mutable_arg_guard W C 0 fn ao
End

(* The line before the walk, function fn of context C: under the guard,
   the conclusion as at rows 0 to 5, with the pre-walk reads and writes. *)
Definition m2v_store_line_ctx_def:
  m2v_store_line_ctx W C fn <=>
    !a ao.
      MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
      a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
      m2v_ctx_guard W C fn ao ==>
      !bb j path.
        MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
        m2v_ctx_read C fn ao (EL j bb.bb_instructions) /\
        is_fn_path fn path /\ path <> [] /\
        (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
        LAST path = bb.bb_label /\
        (?p. fn_path_inst_before fn path j p a) ==>
        (?q w_inst.
           fn_path_inst_before fn path j q w_inst /\
           m2v_ctx_write C fn ao w_inst) \/
        m2v_add_witness 0 fn ao path (SOME j)
End

(* Callee fact: in a function with a memory return buffer p (its first user
   parameter), every RET and RETFMP has a counted write into p's W before it
   on every entry path, or the path has the ADD witness. *)
Definition m2v_callee_ret_line_def:
  m2v_callee_ret_line C g p <=>
    !bb j path.
      MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
      ((EL j bb.bb_instructions).inst_opcode = RET \/
       (EL j bb.bb_instructions).inst_opcode = RETFMP) /\
      is_fn_path g path /\ path <> [] /\
      (?e. fn_entry_label g = SOME e /\ HD path = e) /\
      LAST path = bb.bb_label ==>
      (?q w. fn_path_inst_before g path j q w /\ m2v_ctx_write C g p w) \/
      m2v_add_witness 0 g p path (SOME j)
End

Definition m2v_ret_buf_uses_def:
  m2v_ret_buf_uses C g p <=>
    !i u.
      MEM i (fn_insts g) /\ MEM (Var u) i.inst_operands /\
      u IN pointer_derived_vars g {p} ==>
      (?ops w.
         mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w /\
         FILTER (\op. ?x. op = Var x /\ x IN pointer_derived_vars g {p})
           i.inst_operands = [Var w]) \/
      (i.inst_opcode = INVOKE /\
       icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i /\
       EVERY (\op. !x. op = Var x ==> x NOTIN pointer_derived_vars g {p})
         (DROP 2 i.inst_operands)) \/
      is_pointer_preserving_op i.inst_opcode
End

(* The pre-walk form on a context: every function satisfies the line, and a
   callee satisfies the callee fact wherever an INVOKE passes it, as return
   buffer, an allocation the line guards there (the guard's return-buffer
   disjunct, on a literal-32 ALLOCA), which is where the size is visible. *)
Definition m2v_store_line_pre_walk_at_def:
  m2v_store_line_pre_walk_at W C <=>
    EVERY (m2v_store_line_ctx W C) C.ctx_functions /\
    !fn a ao i v g.
      MEM fn C.ctx_functions /\ MEM a (fn_insts fn) /\
      a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
      a.inst_operands = [Lit (32w : bytes32)] /\
      MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
      m2v_addr_member 0 fn ao v /\
      icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i /\
      MEM g C.ctx_functions /\ HD i.inst_operands = Label g.fn_name ==>
      ?p. fn_user_param_insts g <> [] /\
          (HD (fn_user_param_insts g)).inst_outputs = [p] /\
          m2v_callee_ret_line C g p /\
          m2v_ret_buf_uses C g p
End

(* The form at the readonly analysis of the context itself: W holds exactly
   the positions the analysis does not mark readonly. *)
Definition m2v_store_line_pre_walk_def:
  m2v_store_line_pre_walk C <=>
    m2v_store_line_pre_walk_at
      (\nm. {k | ~rma_is_readonly (readonly_mem_analyze C) nm k}) C
End

(* No MCOPY anywhere in fn writes into an allocation that an INVOKE of fn
   passes as its return buffer: the INVOKE passes the return-buffer test of
   m2v_ctx_guard's second disjunct at C. *)
Definition m2v_no_ret_buf_copy_def:
  m2v_no_ret_buf_copy C fn <=>
    !a ao i v c d rest.
      MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
      MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
      m2v_addr_member 0 fn ao v /\
      icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i /\
      MEM c (fn_insts fn) /\ c.inst_opcode = MCOPY /\
      c.inst_operands = Var d :: rest ==>
      ~m2v_addr_member 0 fn ao d
End

(* ===== Return-size line, R1 ===== *)

(* m2v_addr_at k fn ao v off: v holds ao's address plus net literal offset
   off.  ASSIGN keeps the offset, any PHI input gives the output at its
   offset, and up to row 4 an ADD or SUB with a literal moves it. *)
Inductive m2v_addr_at:
[~root:]
  m2v_addr_at (k : num) fn ao ao (0w : bytes32)
[~assign:]
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  m2v_addr_at k fn ao u off ==>
  m2v_addr_at k fn ao v off
[~phi:]
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\
  m2v_addr_at k fn ao u off ==>
  m2v_addr_at k fn ao v off
[~add:]
  k <= 4 /\ MEM i (fn_insts fn) /\ i.inst_opcode = ADD /\
  (i.inst_operands = [Var u; Lit c] \/ i.inst_operands = [Lit c; Var u]) /\
  i.inst_outputs = [v] /\ m2v_addr_at k fn ao u off ==>
  m2v_addr_at k fn ao v (off + c)
[~sub:]
  k <= 4 /\ MEM i (fn_insts fn) /\ i.inst_opcode = SUB /\
  i.inst_operands = [Var u; Lit c] /\ i.inst_outputs = [v] /\
  m2v_addr_at k fn ao u off ==>
  m2v_addr_at k fn ao v (off - c)
[~fold:]
  k <= 4 /\ MEM i (fn_insts fn) /\ is_sccp_foldable i.inst_opcode /\
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\
  MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\
  m2v_addr_at k fn ao u off ==> m2v_addr_at k fn ao v off'
End

(* Every RETURN whose address is ao's at net offset 0 returns at most 32
   literal bytes. *)
Definition m2v_return_size_line_def:
  m2v_return_size_line k fn <=>
    !a ao inst v rest.
      MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
      a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
      MEM inst (fn_insts fn) /\ inst.inst_opcode = RETURN /\
      inst.inst_operands = Var v :: rest /\ m2v_addr_at k fn ao v 0w ==>
      ?n. rest = [Lit n] /\ w2n n <= 32
End

(* ===== Statements ===== *)

Triviality m2v_link_write_member:
  m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) ==>
  !v. m2v_write_member 8 fn ao v ==> v = ao
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >>
  `m2v_is_pointer_use ao i` by (irule m2v_root_use >> simp[] >> metis_tac[]) >>
  gvs[m2v_is_pointer_use_def]
QED

Triviality m2v_link_line_write:
  m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) /\
  MEM i (fn_insts fn) /\ m2v_line_write 8 fn ao i ==>
  i.inst_opcode = MSTORE /\ MEM (Var ao) i.inst_operands
Proof
  rw[m2v_line_write_def] >>
  `w = ao` by metis_tac[m2v_link_write_member] >> gvs[] >>
  `MEM (Var ao) i.inst_operands` by metis_tac[ld_descriptor_offset_operand] >>
  `m2v_is_pointer_use ao i` by metis_tac[m2v_root_use] >>
  fs[m2v_is_pointer_use_def] >>
  gvs[mem_write_ops_def]
QED

Triviality m2v_link_use_address:
  fn_inst_wf fn /\
  m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) /\
  MEM i (fn_insts fn) /\ MEM (Var ao) i.inst_operands ==>
  ?rest. i.inst_operands = Var ao :: rest
Proof
  strip_tac >>
  `m2v_is_pointer_use ao i` by metis_tac[m2v_root_use] >>
  Cases_on `i.inst_opcode = MLOAD`
  >- (`inst_wf i` by
        (fs[fn_inst_wf_compute, EVERY_MEM] >> metis_tac[fn_insts_mem_block]) >>
      fs[inst_wf_def,LENGTH_EQ_NUM_compute] >> gvs[]) >>
  fs[m2v_is_pointer_use_def] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[]
QED

Triviality m2v_link_guard:
  m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) ==>
  ?st x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
         st.inst_operands = [Var ao; x]
Proof
  strip_tac >>
  `?st. MEM st (dfg_get_uses (dfg_build_function fn) ao) /\
        st.inst_opcode = MSTORE` by (gvs[m2v_can_promote_alloca_def,EXISTS_MEM] >> metis_tac[]) >>
  `MEM st (fn_insts fn) /\ MEM (Var ao) st.inst_operands` by
    metis_tac[dfg_build_function_uses_sound,MEM_operand_vars_eq_Var] >>
  `m2v_is_pointer_use ao st` by metis_tac[m2v_root_use] >>
  fs[m2v_is_pointer_use_def] >>
  Cases_on `st.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[] >> metis_tac[]
QED

Triviality m2v_link_alloc_path:
  ssa_form fn /\ MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\
  a.inst_outputs = [ao] /\
  MEM bb fn.fn_blocks /\ MEM load bb.bb_instructions /\
  def_on_all_paths fn bb (SOME load) ao /\
  is_fn_path fn path /\ path <> [] /\
  (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
  LAST path = bb.bb_label ==>
  ?j p. j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = load /\
        fn_path_inst_before fn path j p a
Proof
  strip_tac >>
  qpat_x_assum `def_on_all_paths _ _ _ _` (mp_tac o REWRITE_RULE[def_on_all_paths_def]) >>
  disch_then (qspec_then `path` mp_tac) >> simp[] >>
  strip_tac
  >- (`def_inst = a` by metis_tac[ssa_form_output_unique,MEM] >>
      gvs[] >>
      `?j. j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = load` by metis_tac[MEM_EL] >>
      `?i. i < LENGTH def_bb.bb_instructions /\ EL i def_bb.bb_instructions = a` by metis_tac[MEM_EL] >>
      qexistsl_tac [`j`,`(k,i)`] >>
      simp[fn_path_inst_before_def] >> metis_tac[]) >>
  `EL i bb.bb_instructions = a` by metis_tac[ssa_form_output_unique,EL_MEM,MEM] >>
  qexistsl_tac [`j`,`(LENGTH path - 1,i)`] >>
  simp[fn_path_inst_before_def] >>
  `LAST path = EL (LENGTH path - 1) path` by metis_tac[LAST_EL,PRE_SUB1] >>
  `0 < LENGTH path` by (Cases_on `path` >> fs[]) >>
  metis_tac[]
QED

Triviality m2v_link_write_path:
  wf_function fn /\
  m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) /\
  MEM bb fn.fn_blocks /\ path <> [] /\ LAST path = bb.bb_label /\
  j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = load /\
  fn_path_inst_before fn path j (k,i) w /\ m2v_line_write 8 fn ao w ==>
  (?k wb wi. k < LENGTH path - 1 /\ MEM wb fn.fn_blocks /\
     wb.bb_label = EL k path /\ MEM wi wb.bb_instructions /\
     wi.inst_opcode = MSTORE /\ MEM (Var ao) wi.inst_operands) \/
  (?i. i < LENGTH bb.bb_instructions /\
     (EL i bb.bb_instructions).inst_opcode = MSTORE /\
     MEM (Var ao) (EL i bb.bb_instructions).inst_operands /\
     ?j. i < j /\ j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = load)
Proof
  strip_tac >>
  qpat_x_assum `fn_path_inst_before _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[fn_path_inst_before_def]) >>
  `MEM w (fn_insts fn)` by metis_tac[MEM_fn_insts,EL_MEM] >>
  drule_all m2v_link_line_write >> strip_tac >>
  Cases_on `k < LENGTH path - 1` >- metis_tac[EL_MEM] >>
  `k = LENGTH path - 1` by decide_tac >>
  `LAST path = EL k path` by metis_tac[LAST_EL,PRE_SUB1] >>
  `bb' = bb` by metis_tac[same_label_same_block] >>
  gvs[] >> disj2_tac >> qexists_tac `i` >> simp[] >>
  qexists_tac `j` >> simp[]
QED

(* At Mem2Var's input the line gives the reader's premise.  Each hypothesis
   holds at row 8: wf_function and fn_inst_wf by the step contract's shape,
   wf_ssa by the row. *)
Theorem m2v_store_line_promotable_wf:
  !fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
       m2v_store_line 8 fn ==>
       m2v_promotable_wf fn
Proof
  rpt strip_tac >> rw[m2v_promotable_wf_def] >>
  rename1 `a.inst_outputs = [ao]` >>
  `?ab. MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions` by metis_tac[fn_insts_mem_block] >>
  drule_all m2v_link_guard >> strip_tac >>
  simp[m2v_stores_dominate_loads_def,writes_on_all_paths_def] >>
  map_every qx_gen_tac [`bb`,`load_inst`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `MEM load_inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  drule_all m2v_link_use_address >> strip_tac >>
  `fn_defs_reach_uses fn` by metis_tac[wf_ssa_defs_reach_uses] >>
  `load_inst.inst_opcode <> PHI` by (fs[] >> metis_tac[]) >>
  `def_on_all_paths fn bb (SOME load_inst) ao` by
    (qpat_x_assum `fn_defs_reach_uses _` (mp_tac o REWRITE_RULE[fn_defs_reach_uses_def]) >>
     disch_then (qspecl_then [`bb`,`load_inst`] mp_tac) >> simp[]) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  mp_tac (Q.INST [`load` |-> `load_inst`] m2v_link_alloc_path) >> simp[] >> strip_tac >>
  `m2v_addr_member 8 fn ao ao` by simp[m2v_addr_member_rules] >>
  qpat_x_assum `m2v_store_line 8 fn` (mp_tac o REWRITE_RULE[m2v_store_line_def]) >>
  disch_then (qspecl_then [`a`,`ao`] mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >>
  disch_then (qspecl_then [`bb`,`j`,`ao`,`rest`,`path`] mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >>
  strip_tac
  >- (Cases_on `q` >> rename1 `fn_path_inst_before fn path j (wk,wi) w_inst` >>
      mp_tac (Q.INST [`load` |-> `load_inst`, `k` |-> `wk`, `i` |-> `wi`,
                      `w` |-> `w_inst`] m2v_link_write_path) >> simp[CONJ_ASSOC]) >>
  fs[m2v_add_witness_def] >>
  `m = ao` by metis_tac[m2v_link_write_member] >> gvs[] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `MEM (Var ao) i.inst_operands` by gvs[] >>
  `m2v_is_pointer_use ao i` by metis_tac[m2v_root_use] >>
  gvs[m2v_is_pointer_use_def]
QED
