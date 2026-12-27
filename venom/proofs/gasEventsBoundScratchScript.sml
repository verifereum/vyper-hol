(* Scratch statement: the GAS events of a run at a fixed fuel are bounded over
   all start states. *)
Theory gasEventsBoundScratch
Ancestors
  gasEvents venomExecSemantics venomInst venomState venomExecProofs list rich_list arithmetic

Triviality gas_events_uniform_bounds:
  !fuel ctx. ?root_bound step_bound.
    (!fn s. LENGTH (gas_events_blocks fuel ctx fn s) <= root_bound fn) /\
    (!owner inst s. LENGTH (gas_events_step fuel ctx owner inst s) <= step_bound) /\
    (!owner bb s. LENGTH (gas_events_block fuel ctx owner bb s) <=
                  step_bound * (LENGTH bb.bb_instructions - s.vs_inst_idx))
Proof
  completeInduct_on `fuel` >> gen_tac >>
  `?root_bound. !fn s. LENGTH (gas_events_blocks fuel ctx fn s) <= root_bound fn` by
    (Cases_on `fuel` >- (qexists_tac `K 0` >> simp[gas_events_blocks_def]) >>
     qpat_x_assum `!m. m < SUC n ==> _` (qspec_then `n` mp_tac) >>
     simp[] >> disch_then (qspecl_then [`ctx`] strip_assume_tac) >>
     rename1 `LENGTH (gas_events_blocks n ctx _ _) <= roots _` >>
     rename1 `LENGTH (gas_events_step n ctx _ _ _) <= steps` >>
     qexists_tac `\fn. steps * MAX_LIST (MAP (\bb. LENGTH bb.bb_instructions) fn.fn_blocks) + roots fn` >>
     rpt gen_tac >> simp[Once gas_events_blocks_def, Excl "exec_block_def"] >>
     Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
     rename1 `lookup_block _ _ = SOME bb` >>
     drule venomExecProofsTheory.lookup_block_MEM >> strip_tac >>
     `LENGTH bb.bb_instructions <= MAX_LIST (MAP (\bb. LENGTH bb.bb_instructions) fn.fn_blocks)` by
       (irule rich_listTheory.MAX_LIST_PROPERTY >> simp[listTheory.MEM_MAP] >>
        qexists_tac `bb` >> simp[]) >>
     Cases_on `eval_phis s bb.bb_instructions` >> simp[Excl "exec_block_def"] >>
     rename1 `eval_phis _ _ = OK p` >>
     qabbrev_tac `start = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
     `LENGTH (gas_events_block n ctx fn.fn_name bb start) <=
        steps * MAX_LIST (MAP (\bb. LENGTH bb.bb_instructions) fn.fn_blocks)` by
       (irule LESS_EQ_TRANS >>
        qexists_tac `steps * (LENGTH bb.bb_instructions - start.vs_inst_idx)` >>
        conj_tac >- (qpat_assum `!owner bb s. LENGTH (gas_events_block n ctx owner bb s) <= _`
          (qspecl_then [`fn.fn_name`,`bb`,`start`] ACCEPT_TAC)) >>
        simp[LE_MULT_LCANCEL] >> decide_tac) >>
     Cases_on `exec_block n ctx bb start` >> simp[Excl "exec_block_def"] >>
     rename1 `exec_block _ _ _ _ = OK z` >>
     Cases_on `z.vs_halted` >> simp[] >>
     irule LESS_EQ_LESS_EQ_MONO >> simp[]) >>
  rename1 `LENGTH (gas_events_blocks fuel ctx _ _) <= roots _` >>
  qabbrev_tac `steps = MAX 1 (MAX_LIST (MAP roots ctx.ctx_functions))` >>
  `!owner inst s. LENGTH (gas_events_step fuel ctx owner inst s) <= steps` by
    (rpt gen_tac >> simp[Once gas_events_step_def] >>
     Cases_on `inst.inst_opcode = GAS` >- simp[Abbr `steps`] >>
     Cases_on `inst.inst_opcode = INVOKE` >> simp[] >>
     Cases_on `decode_invoke inst` >> simp[] >>
     rename1 `decode_invoke inst = SOME call` >>
     PairCases_on `call` >> fs[] >>
     Cases_on `lookup_function call0 ctx.ctx_functions` >> simp[] >>
     rename1 `lookup_function _ _ = SOME callee` >>
     `MEM callee ctx.ctx_functions` by
       metis_tac[lookup_function_MEM] >>
     Cases_on `eval_operands call1 s` >> simp[] >>
     rename1 `eval_operands _ _ = SOME args` >>
     Cases_on `setup_callee callee args s` >> simp[] >>
     rename1 `setup_callee _ _ _ = SOME child` >>
     irule LESS_EQ_TRANS >> qexists_tac `roots callee` >>
     conj_tac >- (qpat_assum `!fn s. LENGTH (gas_events_blocks fuel ctx fn s) <= _`
       (qspecl_then [`callee`,`child`] ACCEPT_TAC)) >>
     `roots callee <= MAX_LIST (MAP roots ctx.ctx_functions)` by
       (irule rich_listTheory.MAX_LIST_PROPERTY >> simp[listTheory.MEM_MAP] >>
        qexists_tac `callee` >> simp[]) >>
     fs[Abbr `steps`]) >>
  `!owner bb k s. k = LENGTH bb.bb_instructions - s.vs_inst_idx ==>
      LENGTH (gas_events_block fuel ctx owner bb s) <= steps * k` by
    (gen_tac >> gen_tac >> completeInduct_on `k` >> rpt strip_tac >>
     simp[Once gas_events_block_def] >>
     Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
     rename1 `get_instruction _ _ = SOME inst` >>
     `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def] >>
     `LENGTH bb.bb_instructions - s.vs_inst_idx =
       SUC (LENGTH bb.bb_instructions - SUC s.vs_inst_idx)` by decide_tac >>
     `!t. LENGTH (gas_events_block fuel ctx owner bb (t with vs_inst_idx := SUC s.vs_inst_idx)) <=
          steps * (LENGTH bb.bb_instructions - SUC s.vs_inst_idx)` by
       (gen_tac >> first_x_assum irule >> simp[] >> decide_tac) >>
     `LENGTH (case step_inst fuel ctx inst s of
        OK t => if is_terminator inst.inst_opcode then []
                else gas_events_block fuel ctx owner bb (t with vs_inst_idx := SUC s.vs_inst_idx)
      | _ => []) <= steps * (LENGTH bb.bb_instructions - SUC s.vs_inst_idx)` by
       (Cases_on `step_inst fuel ctx inst s` >> simp[] >>
        Cases_on `is_terminator inst.inst_opcode` >> simp[]) >>
     qpat_assum `LENGTH bb.bb_instructions - s.vs_inst_idx = SUC _` (fn th => PURE_REWRITE_TAC [th]) >>
     PURE_REWRITE_TAC [MULT_SUC] >>
     irule LESS_EQ_LESS_EQ_MONO >> simp[]) >>
  qexistsl [`roots`,`steps`] >> simp[] >>
  rpt gen_tac >> first_x_assum irule >> simp[]
QED

Theorem gas_events_blocks_bounded:
  !fuel ctx fn. ?n. !s. LENGTH (gas_events_blocks fuel ctx fn s) <= n
Proof
  rpt gen_tac >> qspecl_then [`fuel`,`ctx`] strip_assume_tac gas_events_uniform_bounds >>
  qexists_tac `root_bound fn` >> simp[]
QED
