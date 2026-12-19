(* Scratch: Mem2Var's store line on the O2 walk rows 0..8, the reader's
   store premise in the every-path form, and how the two meet at row 8.
   Statements only. *)
Theory o2M2vStoreLineScratch
Ancestors
  pair mem2varDefs sccpDefs memLocDefs venomWf

(* ===== The reader's premise in the every-path form ===== *)

(* def_on_all_paths with "an instruction whose outputs hold v" replaced by
   a predicate on instructions. *)
Definition writes_on_all_paths_def:
  writes_on_all_paths P fn bb use_inst_opt <=>
    !path.
      is_fn_path fn path /\ path <> [] /\
      (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
      LAST path = bb.bb_label ==>
      (?k w_bb w_inst.
         k < LENGTH path - 1 /\
         MEM w_bb fn.fn_blocks /\ w_bb.bb_label = EL k path /\
         MEM w_inst w_bb.bb_instructions /\
         P w_inst) \/
      (?i. i < LENGTH bb.bb_instructions /\
           P (EL i bb.bb_instructions) /\
           case use_inst_opt of
             NONE => T
           | SOME use_inst =>
               ?j. i < j /\ j < LENGTH bb.bb_instructions /\
                   EL j bb.bb_instructions = use_inst)
End

(* m2v_stores_dominate_loads and m2v_promotable_wf with the dominating
   store replaced by a store on every path; on main they keep the old
   names. *)
Definition m2v_stores_dominate_loads_paths_def:
  m2v_stores_dominate_loads_paths fn alloca_out <=>
    !bb load_inst.
      MEM bb fn.fn_blocks /\
      MEM load_inst bb.bb_instructions /\
      (load_inst.inst_opcode = MLOAD \/ load_inst.inst_opcode = RETURN) /\
      MEM (Var alloca_out) load_inst.inst_operands ==>
      writes_on_all_paths
        (\st. st.inst_opcode = MSTORE /\ MEM (Var alloca_out) st.inst_operands)
        fn bb (SOME load_inst)
End

Definition m2v_promotable_wf_paths_def:
  m2v_promotable_wf_paths fn <=>
    let dfg = dfg_build_function fn in
    !inst alloca_out.
      MEM inst (fn_insts fn) /\
      inst.inst_opcode = ALLOCA /\
      inst.inst_outputs = [alloca_out] /\
      inst.inst_operands = [Lit (32w : bytes32)] /\
      m2v_can_promote_alloca alloca_out (dfg_get_uses dfg alloca_out) ==>
      m2v_stores_dominate_loads_paths fn alloca_out
End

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
  m2v_addr_member k fn ao ao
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
  m2v_write_member k fn ao ao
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

(* The line at row k: for each literal-32 ALLOCA a with output ao, if some
   MSTORE has its address in M, then every MLOAD or RETURN addressed
   through M has, on every entry path whose part before the read holds a,
   a memory write with destination in W before the read. *)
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
        ?q w_inst ops w.
          fn_path_inst_before fn path j q w_inst /\
          mem_write_ops w_inst = SOME ops /\ ops.iao_ofst = Var w /\
          m2v_write_member k fn ao w
End

(* The same line with the write after every occurrence of a before the
   read, i.e. after the latest one. *)
Definition m2v_store_line_latest_def:
  m2v_store_line_latest k fn <=>
    !a ao.
      MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
      a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
      (?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
                st.inst_operands = [Var v; x] /\ m2v_addr_member k fn ao v) ==>
      !bb j v rest path p.
        MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
        ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
         (EL j bb.bb_instructions).inst_opcode = RETURN) /\
        (EL j bb.bb_instructions).inst_operands = Var v :: rest /\
        m2v_addr_member k fn ao v /\
        is_fn_path fn path /\ path <> [] /\
        (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
        LAST path = bb.bb_label /\
        fn_path_inst_before fn path j p a ==>
        ?q w_inst ops w.
          fn_path_inst_before fn path j q w_inst /\ ($< LEX $<) p q /\
          mem_write_ops w_inst = SOME ops /\ ops.iao_ofst = Var w /\
          m2v_write_member k fn ao w
End

(* ===== Statements ===== *)

(* At Mem2Var's input the line gives the reader's premise.  Each hypothesis
   holds at row 8: wf_function and fn_inst_wf by the step contract's shape,
   wf_ssa by the row. *)
Theorem m2v_store_line_promotable_wf_paths:
  !fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
       m2v_store_line 8 fn ==>
       m2v_promotable_wf_paths fn
Proof
  cheat (* statement only *)
QED

(* The two readings agree wherever every use is written on every path
   before it, which every row 0..8 gives. *)
Theorem m2v_store_line_latest_iff:
  !k fn. wf_function fn /\ fn_defs_reach_uses fn ==>
         (m2v_store_line_latest k fn <=> m2v_store_line k fn)
Proof
  cheat (* statement only *)
QED
