(* Transport the selected load update, not its residual execution. *)
Theory asmOwnDecodeReadSplice
Ancestors
  asmOwnDecodeReadValue asmSplice asmSymPc asmSem arithmetic list

Theorem own_decode_read_result_splice:
  pat <> [] /\ ss.sym_base.as_pc < LENGTH (pre ++ pat ++ post : asm_inst list) /\
  (ss.sym_base.as_pc < LENGTH pre \/ LENGTH pre + LENGTH pat <= ss.sym_base.as_pc) ==>
  splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) ss.sym_base.as_pc <
    LENGTH (pre ++ repl ++ post) /\
  EL (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) ss.sym_base.as_pc)
    (pre ++ repl ++ post) = EL ss.sym_base.as_pc (pre ++ pat ++ post) /\
  splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) (SUC ss.sym_base.as_pc) =
    SUC (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) ss.sym_base.as_pc) /\
  (!off read_size w. own_decode_read_result off read_size w
    (sym_with_pc (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) ss.sym_base.as_pc) ss) =
    sym_with_pc (splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) (SUC ss.sym_base.as_pc))
      (own_decode_read_result off read_size w ss))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all splice_fetch >> disch_then (qspec_then `repl:asm_inst list` strip_assume_tac) >>
  `0 < LENGTH pat` by (Cases_on `pat` >> fs[]) >>
  drule_all splice_pc_next >> disch_then (qspec_then `LENGTH (repl:asm_inst list)` strip_assume_tac) >>
  simp[ADD1] >> rpt gen_tac >> Cases_on `read_size` >>
  simp[own_decode_read_result_def, own_decode_read_value_def, sym_with_pc_def, asm_next_def, ADD1]
QED
