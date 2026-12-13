(* Replace a generated read result without changing live spill bytes. *)
Theory decodeReadEmittedOwn
Ancestors
  asmOwnDecodeReadReify asmOwnDecodeReadValue asmSymForwardOwn
  symEmitSim emitSim strongPrefixSim spillSim codegenSymRel
  asmSymBridge asmSymSem asmSem asmOpSim asmIR codegenRel stackModel stackPlanGen
  finite_map list rich_list arithmetic

Theorem decode_read_emitted_own:
  sym_frame_inv_own lo p env own ctx cpl fn ret srest labs arranged
    (mid with as_stack := mid.as_stack ++ rest) smid /\
  mid.as_pc < LENGTH p /\ EL mid.as_pc p = own_decode_read_opcode read_size /\
  mid.as_stack = own_decode_read_args off read_size ++ stk /\
  LENGTH (own_decode_read_args off read_size) <= LENGTH arranged.ps_stack /\
  EVERY (\op. case op of Var x => x <> out | _ => T) arranged.ps_stack /\
  (!op. op IN FDOM arranged.ps_spilled ==> case op of Var x => x <> out | _ => T) /\
  (!w. op_kind_ok fn ret (Var out) (Val w)) /\
  venom_asm_rel lo arranged view mid /\
  emitted = arranged with ps_stack := stack_push (Var out)
    (stack_pop (LENGTH (own_decode_read_args off read_size)) arranged.ps_stack) ==>
  !w. ?patched.
    patched.as_pc = mid.as_pc + 1 /\
    sym_frame_inv_own lo p env own ctx cpl fn ret srest labs emitted
      (patched with as_stack := patched.as_stack ++ rest)
      (own_decode_read_result off read_size w smid) /\
    venom_asm_rel lo emitted (update_var out w view) patched
Proof
  strip_tac >> gen_tac >>
  qabbrev_tac `n = LENGTH (own_decode_read_args off read_size)` >>
  qabbrev_tac `mem = case read_size of
    NONE => asm_expand_memory (w2n off + 32) mid.as_memory
  | SOME sz => if sz = 0w then mid.as_memory
               else asm_expand_memory (w2n off + w2n sz) mid.as_memory` >>
  qabbrev_tac `expanded = mid with as_memory := mem` >>
  qabbrev_tac `patched = asm_next (expanded with as_stack := w :: stk)` >>
  `asm_sym_rel_own lo p env own (mid with as_stack := mid.as_stack ++ rest) smid` by
    fs[sym_frame_inv_own_def] >>
  `venom_asm_rel lo arranged view expanded` by
    (Cases_on `read_size` >>
     gvs[Abbr `expanded`, Abbr `mem`, venom_asm_rel_def, plan_spill_rel_expand,
         strongPrefixSimTheory.memory_rel_expand] >>
     Cases_on `x = 0w` >>
     gvs[plan_spill_rel_expand, strongPrefixSimTheory.memory_rel_expand]) >>
  `DROP n expanded.as_stack = stk` by
    (qpat_assum `mid.as_stack = _` (fn th =>
      simp[NoAsms, Abbr `expanded`, Abbr `n`, th, DROP_LENGTH_APPEND])) >>
  `venom_asm_rel lo emitted (update_var out w view) patched` by
    (simp_tac bool_ss [Abbr `patched`] >>
     qpat_assum `DROP n expanded.as_stack = stk` (pure_rewrite_tac o single o SYM) >>
     qpat_assum `emitted = _` SUBST1_TAC >>
     irule emit_output_venom_asm_rel >> simp[]) >>
  qabbrev_tac `full = mid with as_stack := mid.as_stack ++ rest` >>
  `full.as_stack = own_decode_read_args off read_size ++ (stk ++ rest) /\
    full.as_pc = mid.as_pc` by simp[Abbr `full`] >>
  `?loaded. asm_steps lo (build_offset_to_pc p) p 1 full = AsmOK loaded /\
     !x. asm_sym_rel_own lo p env own (loaded with as_stack := x :: (stk ++ rest))
           (own_decode_read_result off read_size x smid)` by
    (drule_at (Pat `asm_sym_rel_own _ _ _ _ full _`)
        own_decode_read_result_reify_arbitrary >>
     disch_then (qspecl_then [`stk ++ rest`, `read_size`, `off`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `loaded with as_stack := w :: (stk ++ rest) =
    patched with as_stack := patched.as_stack ++ rest` by
    (Cases_on `read_size` >>
     qpat_assum `EL mid.as_pc p = _` (fn fetch =>
      qpat_assum `full.as_stack = _` (fn stack =>
        qpat_assum `full.as_pc = _` (fn pc =>
          qpat_assum `mid.as_pc < LENGTH p` (fn bound =>
            qpat_x_assum `asm_steps _ _ _ 1 full = AsmOK loaded` (fn run =>
              mp_tac (REWRITE_RULE [arithmeticTheory.ONE, asm_steps_def] run) >>
              simp[NoAsms, fetch, stack, pc, bound,
          own_decode_read_opcode_def, own_decode_read_args_def,
          asm_step_asmop, asm_step_op_mload, asm_mload_def, asm_step_op_def,
          asm_step_arith_def, asm_step_compare_def, asm_step_bitwise_def,
          asm_step_memory_def, asm_step_control_def, asm_step_extcall_def,
          asm_step_copy_def, asm_step_context_def, asm_sha3_def]))))) >>
     disch_then (pure_rewrite_tac o single o SYM) >>
     simp[NoAsms, Abbr `patched`, Abbr `expanded`, Abbr `mem`, Abbr `full`,
          asm_next_def, asm_state_component_equality]) >>
  qexists_tac `patched` >>
  conj_tac >- simp[NoAsms, Abbr `patched`, Abbr `expanded`, asm_next_def] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `post = own_decode_read_result off read_size w smid` >>
  `post.sym_stack = Val w :: DROP n smid.sym_stack /\ post.sym_mem_labels = smid.sym_mem_labels` by
    (Cases_on `read_size` >>
     simp[Abbr `post`, Abbr `n`, own_decode_read_result_def,
          own_decode_read_args_def, own_decode_read_value_def] >>
     Cases_on `smid.sym_stack` >> simp[]) >>
  qpat_assum `!x. asm_sym_rel_own _ _ _ _ _ _` (qspec_then `w` assume_tac) >>
  qpat_assum `sym_frame_inv_own _ _ _ _ _ _ _ _ _ _ arranged _ _`
    (strip_assume_tac o REWRITE_RULE [sym_frame_inv_own_def]) >>
  simp[sym_frame_inv_own_def] >>
  conj_tac >-
    (qpat_assum `loaded with as_stack := _ = _` (pure_rewrite_tac o single o SYM) >>
     simp[Abbr `post`]) >>
  irule sym_emit_kinds_numeric_result >>
  qexistsl_tac [`n`, `[Var out]`, `arranged`, `smid`, `[w]`] >>
  simp[stack_push_def, REVERSE_SNOC, stack_pop_def, DROP_REVERSE, BUTLASTN_TAKE_UNCOND]
QED
