(* Normalize a successful outside-splice step without unfolding relocated states. *)
Theory asmOwnProtectedSpliceBoundary
Ancestors
  asmSpliceOwn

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
  metis_tac[splice_steps_own_outside_ok]
QED
