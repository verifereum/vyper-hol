(*
 * Scratch statements: three folded names of the restore discipline as facts
 * at the positions of one function.
 *
 * A carry concludes a name for its output function by the right-to-left half
 * and reads it off its source by the left-to-right half, so it unfolds neither.
 * The interior and unwritten edge retain their original names.
 *)
Theory o2RestoreInterfaceScratch
Ancestors
  functionInlinerRestoreContract pointerConfinedDefs venomWf venomInst
  venomState venomFnInstsProofs list pred_set relation

(* Every instruction that reads the opening's output, or a pointer derived from
   it, is the closing one or lies in the window. *)
Theorem inl_restore_confined_at_positions:
  inl_restore_confined fn opening a mids closing r <=>
  ?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
      !b k w.
        MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
        w IN pointer_derived_vars fn {v} /\
        MEM (Var w) (EL k b.bb_instructions).inst_operands ==>
        EL k b.bb_instructions = EL r closing.bb_instructions \/
        MEM (EL k b.bb_instructions)
          (inl_restore_interior opening a mids closing r)
Proof
  `!i. MEM i (fn_insts fn) <=>
    ?b k. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
          i = EL k b.bb_instructions` by
    metis_tac[MEM_fn_insts, fn_insts_mem_block, MEM_EL, EL_MEM] >>
  simp[inl_restore_confined_def, PULL_EXISTS] >> metis_tac[]
QED

(* No position reached from the closing one along unwritten edges of a root
   reads that root. *)
Theorem inl_restore_redefined_before_use_at_positions:
  inl_restore_redefined_before_use fn closing r roots <=>
  !w lbl k b.
    w IN roots /\
    RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,k) /\
    lookup_block lbl fn.fn_blocks = SOME b /\ k < LENGTH b.bb_instructions ==>
    ~MEM (Var w) (EL k b.bb_instructions).inst_operands
Proof
  simp[inl_restore_redefined_before_use_def, get_instruction_def, AllCaseEqs()]
QED

(* A path that does not write w either does not write u, or reaches, still
   without writing w, a position whose instruction outputs u.  STATED, NOT
   PROVED. *)
Theorem inl_restore_unwritten_edge_at_positions:
  RTC (inl_restore_unwritten_edge fn w) start last ==>
  RTC (inl_restore_unwritten_edge fn u) start last \/
  ?lbl k b.
    RTC (inl_restore_unwritten_edge fn w) start (lbl,k) /\
    lookup_block lbl fn.fn_blocks = SOME b /\ k < LENGTH b.bb_instructions /\
    MEM u (EL k b.bb_instructions).inst_outputs
Proof
  cheat
QED

(* link u x: whatever outputs u reads x.  On a path from the restore that does
   not write w, no position reads a name from which links lead to w: by
   induction along the links from w, the name's own fact holds where the path
   does not write it, and where it does, the writer reads the next name.
   STATED, NOT PROVED. *)
Theorem inl_restore_links_redefined_before_use:
  inl_restore_redefined_before_use fn closing r D /\
  (!u x i. link u x /\ MEM i (fn_insts fn) /\ MEM u i.inst_outputs ==>
           MEM (Var x) i.inst_operands) /\
  (!u x. link u x /\ x IN D ==> u IN D) /\
  RTC link u w /\ w IN D /\
  RTC (inl_restore_unwritten_edge fn w) (closing.bb_label,SUC r) (lbl,k) /\
  lookup_block lbl fn.fn_blocks = SOME b /\ k < LENGTH b.bb_instructions ==>
  ~MEM (Var u) (EL k b.bb_instructions).inst_operands
Proof
  cheat
QED
