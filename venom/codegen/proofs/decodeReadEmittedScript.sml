Theory decodeReadEmitted
Ancestors
  asmOpSim asmSem codegenRel emitSim strongPrefixSim spillSim keccak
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
         qexists_tac `w2n off + 32` >>
         simp[asm_step_op_mload, asm_mload_def, asm_next_def,
              asm_state_component_equality]) >>
     rename1 `mid.as_stack = off :: tail` >> Cases_on `tail` >> gvs[] >>
     rename1 `mid.as_stack = off :: sz :: rest` >>
     qexists_tac `if sz = 0w then 0 else w2n off + w2n sz` >>
     simp[asm_step_op_def, asm_step_arith_def,
          asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
          asm_step_control_def, asm_step_extcall_def, asm_step_copy_def,
          asm_step_context_def, asm_sha3_def] >>
     Cases_on `sz = 0w` >>
     simp[asm_expand_memory_def, asm_next_def, asm_state_component_equality]) >>
  qabbrev_tac `expanded = mid with as_memory := asm_expand_memory len mid.as_memory` >>
  `venom_asm_rel lo arranged view expanded` by
    (fs[Abbr `expanded`, venom_asm_rel_def] >>
     simp[plan_spill_rel_expand, strongPrefixSimTheory.memory_rel_expand]) >>
  qexistsl_tac [`w`, `asm_next (expanded with as_stack := w :: DROP n expanded.as_stack)`] >>
  conj_tac >- simp[Abbr `expanded`, asm_state_component_equality] >>
  conj_tac >- simp[Abbr `expanded`, asm_next_def] >>
  irule emit_output_venom_asm_rel >> simp[]
QED
