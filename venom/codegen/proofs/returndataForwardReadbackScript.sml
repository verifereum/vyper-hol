Theory returndataForwardReadback
Ancestors contextCodegenRel contextCodegenRelProps venomExecSemantics
  venomMemProps venomState venomInst instIdxIndep finite_map words list rich_list

Theorem assign_step_resolve[local]:
  i.inst_opcode = ASSIGN /\ step_inst k C i s = OK t ==>
  LENGTH i.inst_outputs = 1 /\ LENGTH i.inst_operands = 1 /\
  t.vs_memory = s.vs_memory /\ t.vs_requests = s.vs_requests /\
  !p. eval_operand p t = eval_operand (resolve_block_assigns [i] p) s
Proof
  strip_tac >> qpat_x_assum `step_inst k C i s = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[update_var_def] >>
  Cases >> simp[resolve_block_assigns_def, eval_operand_def, lookup_var_def,
                FLOOKUP_UPDATE] >>
  rw[] >> gvs[eval_operand_def, lookup_var_def]
QED

Theorem assign_revert_suffix:
  !mid s. DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
  EVERY (\i. i.inst_opcode = ASSIGN) mid /\ rev.inst_opcode = REVERT /\
  exec_block k C bb s = Abort reason se ==>
  EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
             LENGTH i.inst_operands = 1) mid /\
  ?u. step_inst k C rev u = Abort reason se /\ u.vs_memory = s.vs_memory /\
      u.vs_requests = s.vs_requests /\
      !p. eval_operand p u = eval_operand (resolve_block_assigns (REVERSE mid) p) s
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> fs[DROP_LENGTH_TOO_LONG]) >>
  `get_instruction bb s.vs_inst_idx = SOME (HD (DROP s.vs_inst_idx bb.bb_instructions)) /\
   DROP (SUC s.vs_inst_idx) bb.bb_instructions = TL (DROP s.vs_inst_idx bb.bb_instructions)` by
    (drule rich_listTheory.DROP_BY_DROP_SUC >> gvs[get_instruction_def]) >> fs[]
  >- (qexists_tac `s` >> simp[contextCodegenRelTheory.resolve_block_assigns_def] >>
      qpat_x_assum `exec_block k C bb s = _` mp_tac >>
      simp[Once venomExecSemanticsTheory.exec_block_def, is_terminator_def, AllCaseEqs()]) >>
  qpat_x_assum `exec_block k C bb s = _` mp_tac >>
  simp[Once venomExecSemanticsTheory.exec_block_def, is_terminator_def, AllCaseEqs()] >> strip_tac
  >- (rename1 `step_inst k C _ s = OK stepped` >>
      drule_all assign_step_resolve >> strip_tac >>
      qpat_x_assum `!s. _` (qspec_then `stepped with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `u` >>
      simp[contextCodegenRelPropsTheory.resolve_block_assigns_copy_append,
           rich_listTheory.EVERY_REVERSE, instIdxIndepTheory.eval_op_inst_idx]) >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke, venomExecSemanticsTheory.step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Theorem exec_block_returndatacopy_revert_head:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = RETURNDATACOPY /\ inst.inst_operands = [dst;src;sz] /\
  exec_block fuel C bb s = Abort Revert_abort u ==>
  ?d r n. eval_operand dst s = SOME d /\ eval_operand src s = SOME r /\
          eval_operand sz s = SOME n /\ w2n r + w2n n <= LENGTH s.vs_returndata /\
          exec_block fuel C bb
            ((write_memory_with_expansion (w2n d)
                (TAKE (w2n n) (DROP (w2n r) s.vs_returndata)) s)
              with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort u
Proof
  strip_tac >> qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def, step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs(), is_terminator_def] >> strip_tac >> gvs[] >>
  metis_tac[arithmeticTheory.NOT_LESS]
QED

Theorem exec_block_returndatacopy_assign_revert:
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [dst;src;sz] /\
  DROP (SUC s.vs_inst_idx) bb.bb_instructions = mid ++ rev::tail /\
  EVERY (\i. i.inst_opcode = ASSIGN) mid /\
  rev.inst_opcode = REVERT /\ rev.inst_operands = [ptr_op;len] /\
  eval_operand dst s = eval_operand (resolve_block_assigns (REVERSE mid) ptr_op) s /\
  eval_operand sz s = eval_operand (resolve_block_assigns (REVERSE mid) len) s /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?off n. eval_operand src s = SOME off /\ eval_operand sz s = SOME n /\
    se.vs_returndata = TAKE (w2n n) (DROP (w2n off) s.vs_returndata)
Proof
  strip_tac >> drule_all exec_block_returndatacopy_revert_head >> strip_tac >>
  qabbrev_tac `bs = TAKE (w2n n) (DROP (w2n r) s.vs_returndata)` >>
  qabbrev_tac `copy_state = write_memory_with_expansion (w2n d) bs s` >>
  qspecl_then [`mid`, `copy_state with vs_inst_idx := SUC s.vs_inst_idx`]
    mp_tac (Q.INST [`rev` |-> `rev`, `tail` |-> `tail`,
                    `reason` |-> `Revert_abort`] assign_revert_suffix) >>
  simp[instIdxIndepTheory.eval_op_inst_idx] >> strip_tac >>
  `eval_operand ptr_op u = SOME d /\ eval_operand len u = SOME n` by
    (conj_tac
     >- (qpat_assum `!p. eval_operand p u = _` (qspec_then `ptr_op` mp_tac) >>
         simp[Abbr `copy_state`] >> metis_tac[]) >>
     qpat_assum `!p. eval_operand p u = _` (qspec_then `len` mp_tac) >>
     simp[Abbr `copy_state`] >> metis_tac[]) >>
  `LENGTH bs = w2n n` by
    (simp[Abbr `bs`, LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
  `read_memory (w2n d) (w2n n) u = bs` by
    (`w2n n <= LENGTH (DROP (w2n d) copy_state.vs_memory)` by
       (simp[Abbr `copy_state`, LENGTH_DROP, LENGTH_write_memory_with_expansion,
             arithmeticTheory.MAX_DEF]) >>
     simp[read_memory_def] >>
     qpat_assum `u.vs_memory = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[TAKE_APPEND1] >>
     qspecl_then [`w2n d`, `bs`, `s`] mp_tac write_memory_with_expansion_read_self >>
     simp[Abbr `copy_state`]) >>
  qpat_x_assum `step_inst k C rev u = _` mp_tac >>
  qpat_x_assum `!p. eval_operand p u = _` kall_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, GSYM read_memory_def,
       revert_state_def, set_returndata_def] >>
  strip_tac >> gvs[Abbr `bs`]
QED
