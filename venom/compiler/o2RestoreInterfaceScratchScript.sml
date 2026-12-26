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
  functionInlinerRestoreContract extendRestoreGeometry pointerConfinedDefs venomWf venomInst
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
   without writing w, a position whose instruction outputs u. *)
Theorem inl_restore_unwritten_edge_at_positions:
  RTC (inl_restore_unwritten_edge fn w) start last ==>
  RTC (inl_restore_unwritten_edge fn u) start last \/
  ?lbl k b.
    RTC (inl_restore_unwritten_edge fn w) start (lbl,k) /\
    lookup_block lbl fn.fn_blocks = SOME b /\ k < LENGTH b.bb_instructions /\
    MEM u (EL k b.bb_instructions).inst_outputs
Proof
  `!p q. inl_restore_unwritten_edge fn w p q ==>
    inl_restore_unwritten_edge fn u p q \/
    ?b. lookup_block (FST p) fn.fn_blocks = SOME b /\
        SND p < LENGTH b.bb_instructions /\
        MEM u (EL (SND p) b.bb_instructions).inst_outputs` by
    (Cases >> gen_tac >>
     ONCE_REWRITE_TAC[inl_restore_unwritten_edge_def] >>
     simp[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  mp_tac (Q.ISPECL [`inl_restore_unwritten_edge fn w`,
    `\p. RTC (inl_restore_unwritten_edge fn u) p last \/
      ?lbl k b. RTC (inl_restore_unwritten_edge fn w) p (lbl,k) /\
        lookup_block lbl fn.fn_blocks = SOME b /\
        k < LENGTH b.bb_instructions /\
        MEM u (EL k b.bb_instructions).inst_outputs`, `last:string # num`] RTC_ALT_INDUCT) >>
  BETA_TAC >> impl_tac >-
    (conj_tac >- metis_tac[RTC_REFL] >>
     Cases >> gen_tac >> strip_tac
     >- (first_x_assum drule >> simp[] >> metis_tac[RTC_RULES])
     >> metis_tac[RTC_RULES]) >>
  metis_tac[]
QED

(* link u x: whatever outputs u reads x.  On a path from the restore that does
   not write w, no position reads a name from which links lead to w: by
   induction along the links from w, the name's own fact holds where the path
   does not write it, and where it does, the writer reads the next name. *)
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
  strip_tac >>
  mp_tac (Q.ISPECL [`link:string -> string -> bool`,
    `\x. x IN D /\
      !l n block. RTC (inl_restore_unwritten_edge fn w)
        (closing.bb_label,SUC r) (l,n) /\
        lookup_block l fn.fn_blocks = SOME block /\ n < LENGTH block.bb_instructions ==>
        ~MEM (Var x) (EL n block.bb_instructions).inst_operands`,
    `w:string`] RTC_ALT_INDUCT) >>
  BETA_TAC >> impl_tac
  >- (conj_tac
      >- metis_tac[inl_restore_redefined_before_use_at_positions] >>
      rpt gen_tac >> strip_tac >> conj_tac >- metis_tac[] >>
      rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`u` |-> `x:string`, `w` |-> `w:string`, `fn` |-> `fn:ir_function`,
        `start` |-> `(closing.bb_label,SUC r)`, `last` |-> `(l,n)`]
        inl_restore_unwritten_edge_at_positions) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
      >- metis_tac[inl_restore_redefined_before_use_at_positions] >>
      rename1 `MEM x (EL n' writer.bb_instructions).inst_outputs` >>
      `MEM (EL n' writer.bb_instructions) (fn_insts fn)` by
        metis_tac[MEM_fn_insts, EL_MEM, venomExecProofsTheory.lookup_block_MEM] >>
      metis_tac[]) >>
  disch_then (qspec_then `u` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem restore_inside_at_rank:
  (oa = oc <=> ta = tc) /\ (ob = oa <=> tb = ta) /\
  (ob = oc <=> tb = tc) /\ (MEM ob om <=> MEM tb tm) /\
  (ob = oa ==> (a < i <=> a' < j)) /\
  (ob = oc ==> (i < r <=> j < r')) ==>
  (inl_restore_inside oa a om oc r ob i <=> inl_restore_inside ta a' tm tc r' tb j)
Proof
  rw[inl_restore_inside_def] >> metis_tac[]
QED
