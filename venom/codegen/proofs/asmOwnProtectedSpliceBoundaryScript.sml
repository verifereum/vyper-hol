(* Normalize a successful outside-splice step without unfolding relocated states. *)
Theory asmOwnProtectedSpliceBoundary
Ancestors
  asmOwnSpliceStep asmOptOwnPruneUnreachable asmSplice asmSymPc asmSymSem
  asmSymOwnCode asmSem asmWf list arithmetic

Theorem splice_steps_own_one_outside:
  !pre pat repl post env own u a.
    asm_splice_ok pat repl /\
    (!l. MEM (AsmLabel l) pat ==>
         ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
    sym_state_labels_in (asm_label_refs (pre ++ pat ++ post)) u /\
    (u.sym_base.as_pc < LENGTH pre \/
     LENGTH pre + LENGTH pat <= u.sym_base.as_pc) /\
    u.sym_base.as_pc < LENGTH (pre ++ pat ++ post) /\
    sym_step_own (pre ++ pat ++ post) env own
      (EL u.sym_base.as_pc (pre ++ pat ++ post)) u = SymOK a ==>
    sym_steps_own (pre ++ repl ++ post) env own 1
      (sym_with_pc
        (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
          u.sym_base.as_pc) u) =
      SymOK (sym_with_pc
        (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl)
          a.sym_base.as_pc) a)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `pat <> []` by fs[asm_splice_ok_def] >>
  `splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) u.sym_base.as_pc <
     LENGTH (pre ++ repl ++ post) /\
   EL (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) u.sym_base.as_pc)
      (pre ++ repl ++ post) = EL u.sym_base.as_pc (pre ++ pat ++ post)`
    by (irule splice_fetch >> asm_rewrite_tac[]) >>
  `!pc s. (sym_with_pc pc s).sym_base.as_pc = pc` by simp[sym_with_pc_def] >>
  `~(splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) u.sym_base.as_pc >=
      LENGTH (pre ++ repl ++ post))` by metis_tac[NOT_LESS, GREATER_EQ] >>
  PURE_REWRITE_TAC[sym_steps_own_one] >>
  PURE_ASM_REWRITE_TAC[COND_CLAUSES] >>
  metis_tac[splice_inst_step_own_ok]
QED
