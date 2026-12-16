Theory decodeReadEmitted
Ancestors
  asmOwnDecodeReadReify asmOwnDecodeReadValue asmOpSim asmSem codegenRel emitSim strongPrefixSim spillSim keccak
  stackModel venomState venomInst finite_map list

Theorem decode_read_emitted:
  venom_asm_rel lo arranged view mid /\
  ((name = "MLOAD" /\ n = 1) \/ (name = "SHA3" /\ n = 2)) /\
  n <= LENGTH mid.as_stack /\ n <= LENGTH arranged.ps_stack /\
  EVERY (\op. case op of Var x => x <> out | _ => T) arranged.ps_stack /\
  (!op. op IN FDOM arranged.ps_spilled ==> case op of Var x => x <> out | _ => T) ==>
  ?w loaded.
    asm_step_op o2pc name mid = AsmOK loaded /\
    loaded.as_pc = mid.as_pc + 1 /\
    venom_asm_rel lo
      (arranged with ps_stack := stack_push (Var out) (stack_pop n arranged.ps_stack))
      (update_var out w view) loaded
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?len w. asm_step_op o2pc name mid = AsmOK
      (asm_next (mid with <|as_memory := asm_expand_memory len mid.as_memory;
                          as_stack := w :: DROP n mid.as_stack|>))` by
    (qpat_x_assum `(name = _ /\ _) \/ _` strip_assume_tac >> gvs[] >>
     Cases_on `mid.as_stack` >> gvs[]
     >- (rename1 `mid.as_stack = off :: tail` >>
         mp_tac (Q.INST [`b` |-> `mid`, `read_size` |-> `NONE:bytes32 option`,
           `rest` |-> `tail`, `otp` |-> `o2pc`] own_decode_read_step) >>
         simp[own_decode_read_opcode_def, own_decode_read_args_def, asm_step_asmop] >>
         metis_tac[]) >>
     rename1 `mid.as_stack = off :: tail` >> Cases_on `tail` >> gvs[] >>
     rename1 `mid.as_stack = off :: sz :: rest` >>
     mp_tac (Q.INST [`b` |-> `mid`, `read_size` |-> `SOME (sz:bytes32)`,
       `otp` |-> `o2pc`] own_decode_read_step) >>
     simp[own_decode_read_opcode_def, own_decode_read_args_def, asm_step_asmop] >>
     metis_tac[]) >>
  qabbrev_tac `expanded = mid with as_memory := asm_expand_memory len mid.as_memory` >>
  `venom_asm_rel lo arranged view expanded` by
    (fs[Abbr `expanded`, venom_asm_rel_def] >>
     simp[plan_spill_rel_expand, strongPrefixSimTheory.memory_rel_expand]) >>
  qexistsl_tac [`w`, `asm_next (expanded with as_stack := w :: DROP n expanded.as_stack)`] >>
  conj_tac >- simp[Abbr `expanded`, asm_state_component_equality] >>
  conj_tac >- simp[Abbr `expanded`, asm_next_def] >>
  irule emit_output_venom_asm_rel >> simp[]
QED
