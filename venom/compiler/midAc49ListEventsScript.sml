Theory midAc49ListEvents
Ancestors
  gasEvents passSharedProps runInstsProps analysisSimDefs instIdxIndep stateEquiv
  venomExecSemantics venomExecProofs venomState venomInst list rich_list arithmetic

Theorem gas_events_step_index_irrelevant:
  gas_events_step fuel C owner i (s with vs_inst_idx := k) =
  gas_events_step fuel C owner i s
Proof
  simp[gas_events_step_def, setup_callee_def, eval_ops_inst_idx]
QED

Theorem gas_events_block_drop_cursor:
  !xs bb s j bt.
    DROP s.vs_inst_idx bb.bb_instructions = xs /\
    DROP j bt.bb_instructions = xs ==>
    gas_events_block fuel C owner bb s =
    gas_events_block fuel C owner bt (s with vs_inst_idx := j)
Proof
  Induct >> rpt strip_tac
  >- (fs[DROP_EQ_NIL] >> once_rewrite_tac[gas_events_block_def] >>
      simp[get_instruction_def]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   j < LENGTH bt.bb_instructions` by
    (qpat_assum `DROP _ bb.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     qpat_assum `DROP _ bt.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  `get_instruction bb s.vs_inst_idx = SOME h /\
    get_instruction bt j = SOME h /\
    DROP (SUC s.vs_inst_idx) bb.bb_instructions = xs /\
    DROP (SUC j) bt.bb_instructions = xs` by
    gvs[DROP_CONS_EL,get_instruction_def] >>
  once_rewrite_tac[gas_events_block_def] >>
  simp[gas_events_step_index_irrelevant] >>
  Cases_on `is_terminator h.inst_opcode`
  >- (Cases_on `step_inst fuel C h s` >>
      Cases_on `step_inst fuel C h (s with vs_inst_idx := j)` >> simp[]) >>
  qspecl_then [`fuel`,`C`,`h`,`s`,`j`] mp_tac step_inst_non_term_idx >>
  simp[] >>
  Cases_on `step_inst fuel C h s` >> simp[] >>
  Cases_on `step_inst fuel C h (s with vs_inst_idx := j)` >>
  simp[result_equiv_def,lift_result_def] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`bb`,`v with vs_inst_idx := SUC s.vs_inst_idx`,`SUC j`,`bt`] mp_tac) >>
  simp[]
QED

Theorem gas_events_block_cons:
  gas_events_block fuel C owner (bb with bb_instructions := h::xs)
    (s with vs_inst_idx := 0) =
  gas_events_step fuel C owner h s ++
    (case step_inst fuel C h s of
       OK u => if is_terminator h.inst_opcode then [] else
         gas_events_block fuel C owner (bb with bb_instructions := xs)
           (u with vs_inst_idx := 0)
     | _ => [])
Proof
  CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >>
  simp[get_instruction_def,gas_events_step_index_irrelevant] >>
  Cases_on `is_terminator h.inst_opcode`
  >- (Cases_on `step_inst fuel C h s` >>
      Cases_on `step_inst fuel C h (s with vs_inst_idx := 0)` >> simp[]) >>
  qspecl_then [`fuel`,`C`,`h`,`s`,`0`] mp_tac step_inst_non_term_idx >>
  simp[] >>
  Cases_on `step_inst fuel C h s` >> simp[] >>
  Cases_on `step_inst fuel C h (s with vs_inst_idx := 0)` >>
  simp[result_equiv_def,lift_result_def] >> rpt strip_tac >>
  qspecl_then [`xs`,`bb with bb_instructions := h::xs`,
    `v with vs_inst_idx := 1`,`0`,`bb with bb_instructions := xs`] mp_tac
    gas_events_block_drop_cursor >>
  simp[]
QED

Theorem gas_events_block_no_instructions:
  gas_events_block fuel C owner (bb with bb_instructions := []) s = []
Proof
  simp[Once gas_events_block_def,get_instruction_def]
QED

Theorem gas_events_block_append_ok:
  !xs ys s u.
    EVERY (\i. ~is_terminator i.inst_opcode) xs /\
    run_insts fuel C xs s = OK u ==>
    gas_events_block fuel C owner (bb with bb_instructions := xs ++ ys)
      (s with vs_inst_idx := 0) =
    gas_events_block fuel C owner (bb with bb_instructions := xs)
      (s with vs_inst_idx := 0) ++
    gas_events_block fuel C owner (bb with bb_instructions := ys)
      (u with vs_inst_idx := 0)
Proof
  Induct >- simp[run_insts_def,gas_events_block_no_instructions] >>
  rpt strip_tac >>
  fs[run_insts_def,AllCaseEqs()] >>
  rename1 `step_inst fuel C h s = OK v` >>
  simp[gas_events_block_cons,APPEND_ASSOC] >>
  first_x_assum irule >> simp[]
QED
