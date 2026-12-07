(* Transport the selected load update, not its residual execution. *)
Theory asmOwnDecodeReadSplice
Ancestors
  asmOwnDecodeReadValue asmSplice asmSymPc asmSem arithmetic list

Theorem own_decode_read_result_splice:
  let p:asm_inst list = pre ++ pat ++ post in
  let q = pre ++ repl ++ post in
  let relpc = splice_pc (LENGTH pre) (LENGTH pat) (LENGTH repl) in
  let j = ss.sym_base.as_pc in
    pat <> [] /\ j < LENGTH p /\
    (j < LENGTH pre \/ LENGTH pre + LENGTH pat <= j) ==>
    relpc j < LENGTH q /\ EL (relpc j) q = EL j p /\
    relpc (SUC j) = SUC (relpc j) /\
    (!off read_size w. own_decode_read_result off read_size w (sym_with_pc (relpc j) ss) =
             sym_with_pc (relpc (SUC j)) (own_decode_read_result off read_size w ss))
Proof
  simp_tac bool_ss [LET_THM] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all splice_fetch >> disch_then (qspec_then `repl:asm_inst list` strip_assume_tac) >>
  `0 < LENGTH pat` by (Cases_on `pat` >> fs[]) >>
  drule_all splice_pc_next >> disch_then (qspec_then `LENGTH (repl:asm_inst list)` strip_assume_tac) >>
  simp[ADD1] >> rpt gen_tac >> Cases_on `read_size` >>
  simp[own_decode_read_result_def, own_decode_read_value_def, sym_with_pc_def, asm_next_def, ADD1]
QED
