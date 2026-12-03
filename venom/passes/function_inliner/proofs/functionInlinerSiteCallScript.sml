Theory functionInlinerSiteCall
Ancestors
  functionInlinerSiteRel o1LowerDloadStackFrontier allocaFrontierBound
  ptrDiscipline venomMemProofs venomExecSemantics venomInstProofs1 venomInst
  venomState dftCommutation venomExecProofs instIdxIndep finite_map pred_set
  list rich_list

Definition inl_alloca_bytes_def:
  inl_alloca_bytes (cache : num |-> num # num) =
    SIGMA (\id. SND (cache ' id)) (FDOM cache)
End

Triviality inl_alloca_bytes_fresh:
  id NOTIN FDOM cache ==>
  inl_alloca_bytes (cache |+ (id,(b,z))) = z + inl_alloca_bytes cache
Proof
  simp[inl_alloca_bytes_def, FDOM_FUPDATE, SUM_IMAGE_INSERT] >>
  strip_tac >>
  `SIGMA (\k. SND ((cache |+ (id,b,z)) ' k)) (FDOM cache) =
   SIGMA (\k. SND (cache ' k)) (FDOM cache)` suffices_by simp[] >>
  irule SUM_IMAGE_CONG >> rw[FAPPLY_FUPDATE_THM] >> metis_tac[]
QED

Definition inl_stack_frontier_def:
  (inl_stack_frontier start [] (s:venom_state) <=>
     s.vs_alloca_next = start + inl_alloca_bytes s.vs_allocas) /\
  (inl_stack_frontier start (f::stk) s <=>
     s.vs_alloca_next = f.cf_state.vs_alloca_next + inl_alloca_bytes s.vs_allocas /\
     inl_stack_frontier start stk f.cf_state)
End

Triviality inl_stack_frontier_fields:
  inl_stack_frontier start stk s /\
  s'.vs_alloca_next = s.vs_alloca_next /\ s'.vs_allocas = s.vs_allocas ==>
  inl_stack_frontier start stk s'
Proof
  Cases_on `stk` >> simp[inl_stack_frontier_def]
QED

Triviality inl_stack_frontier_step:
  inl_stack_frontier start stk s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = OK s' ==>
  inl_stack_frontier start stk s'
Proof
  strip_tac >> gvs[step_inst_non_invoke] >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (gvs[step_inst_base_opcode_eqs, exec_alloca_def, AllCaseEqs(),
          update_var_def] >>
      fs[FLOOKUP_DEF] >>
      Cases_on `stk` >>
      gvs[inl_stack_frontier_def, inl_alloca_bytes_fresh] >> decide_tac) >>
  irule inl_stack_frontier_fields >> qexists_tac `s` >>
  metis_tac[step_inst_base_preserves_alloca_fields]
QED

Theorem inl_reachable_stack_frontier:
  !vs C stk PG G tn fn inst s.
    frame_reachable vs C stk PG G tn fn inst s ==>
    vs.vs_allocas = FEMPTY ==> inl_stack_frontier vs.vs_alloca_next stk s
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> drule enters_block_alloca_fields >> strip_tac >>
      simp[inl_stack_frontier_def, inl_alloca_bytes_def, SUM_IMAGE_EMPTY])
  >- (rpt strip_tac >> gs[] >>
      drule_all inl_stack_frontier_step >> strip_tac >>
      irule inl_stack_frontier_fields >> qexists_tac `s'` >> simp[])
  >- (rpt strip_tac >> gs[] >>
      `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      drule_all inl_stack_frontier_step >> strip_tac >>
      drule enters_block_alloca_fields >> strip_tac >>
      irule inl_stack_frontier_fields >> qexists_tac `s'` >> simp[])
  >- (rpt strip_tac >> drule enters_block_alloca_fields >> strip_tac >>
      gvs[setup_callee_def, AllCaseEqs(), inl_stack_frontier_def,
          inl_alloca_bytes_def, SUM_IMAGE_EMPTY]) >>
  rpt strip_tac >> gs[] >>
  `s'.vs_alloca_next = f.cf_state.vs_alloca_next` by
    metis_tac[ld_return_frontier] >>
  `s'.vs_allocas = f.cf_state.vs_allocas` by
    (qspec_then `\s. s.vs_allocas` mp_tac bind_outputs_preserves >>
     simp[update_var_def] >> disch_then drule >>
     simp[merge_callee_state_def]) >>
  irule inl_stack_frontier_fields >>
  qexists_tac `f.cf_state` >> gvs[inl_stack_frontier_def]
QED

Theorem inl_frontier_return:
  inl_frontier [callee;caller] callee.if_state t /\
  callee.if_state.vs_alloca_next =
    caller.if_state.vs_alloca_next + inl_alloca_bytes callee.if_state.vs_allocas /\
  INJ callee.if_alloca_id (FDOM callee.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE callee.if_alloca_id (FDOM callee.if_state.vs_allocas))
           (inl_paid_allocas [caller]) /\
  (!id b z. FLOOKUP callee.if_state.vs_allocas id = SOME (b,z) ==>
    ?c. FLOOKUP t.vs_allocas (callee.if_alloca_id id) = SOME (c,z)) /\
  s.vs_allocas = caller.if_state.vs_allocas /\
  s.vs_alloca_next = caller.if_state.vs_alloca_next ==>
  inl_frontier [caller with if_state := s] s t
Proof
  strip_tac >>
  `!id. id IN FDOM callee.if_state.vs_allocas ==>
     callee.if_alloca_id id IN FDOM t.vs_allocas /\
     SND (t.vs_allocas ' (callee.if_alloca_id id)) =
     SND (callee.if_state.vs_allocas ' id)` by
    (rpt strip_tac >> first_x_assum (qspecl_then
       [`id`, `FST (callee.if_state.vs_allocas ' id)`,
        `SND (callee.if_state.vs_allocas ' id)`] mp_tac) >>
     simp[FLOOKUP_DEF, AllCaseEqs(), pairTheory.PAIR] >> strip_tac >> gvs[]) >>
  qabbrev_tac `clones = IMAGE callee.if_alloca_id (FDOM callee.if_state.vs_allocas)` >>
  qabbrev_tac `unpaid = FDOM t.vs_allocas DIFF inl_paid_allocas [callee;caller]` >>
  `clones SUBSET FDOM t.vs_allocas` by
    (simp[Abbr`clones`, SUBSET_DEF, IN_IMAGE] >> metis_tac[]) >>
  `FINITE clones /\ FINITE unpaid` by simp[Abbr`clones`, Abbr`unpaid`] >>
  `DISJOINT unpaid clones` by
    (qunabbrev_tac `unpaid` >> simp[Once inl_paid_allocas_cons] >>
     qunabbrev_tac `clones` >> SET_TAC[]) >>
  `FDOM t.vs_allocas DIFF inl_paid_allocas [caller] = unpaid UNION clones` by
    (`inl_paid_allocas [callee;caller] = clones UNION inl_paid_allocas [caller]` by
       simp[Once inl_paid_allocas_cons, Abbr`clones`] >>
     qunabbrev_tac `unpaid` >>
     gs[EXTENSION, DISJOINT_ALT, SUBSET_DEF] >>
     gen_tac >> Cases_on `x IN clones` >> gvs[] >> metis_tac[]) >>
  `SIGMA (\id. SND (t.vs_allocas ' id)) clones =
   inl_alloca_bytes callee.if_state.vs_allocas` by
    (simp[Abbr`clones`, SUM_IMAGE_INJ_o, inl_alloca_bytes_def, combinTheory.o_DEF] >>
     irule SUM_IMAGE_CONG >> simp[]) >>
  `inl_paid_allocas [caller with if_state := s] = inl_paid_allocas [caller]` by
    simp[inl_paid_allocas_cons] >>
  gs[inl_frontier_def, SUM_IMAGE_DISJOINT] >> decide_tac
QED

Theorem inl_invoke_entry:
  inl_R lo D tn sites dyn clone_ids [caller] t /\ ~t.vs_halted /\
  setup_callee fn args caller.if_state = SOME s /\
  jmp.inst_opcode = JMP /\ jmp.inst_operands = [Label entry] ==>
  step_inst_base jmp t = OK (jump_to entry t) /\
  inl_R lo D tn sites dyn clone_ids
    [<| if_fn := fn; if_state := s; if_owner := owner; if_var := rename;
        if_alloca_id := alloc_id; if_occ := FEMPTY; if_prov := FEMPTY;
        if_tvar := FEMPTY |>; caller] (jump_to entry t)
Proof
  strip_tac >>
  `s.vs_allocas = FEMPTY /\ s.vs_vars = FEMPTY` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  `inl_paid_allocas
     [<| if_fn := fn; if_state := s; if_owner := owner; if_var := rename;
         if_alloca_id := alloc_id; if_occ := FEMPTY; if_prov := FEMPTY;
         if_tvar := FEMPTY |>; caller] = inl_paid_allocas [caller]` by
    simp[Once inl_paid_allocas_cons] >>
  gvs[inl_R_def, step_inst_base_def, inl_frontier_def, inl_vars_agree_def,
      lookup_var_def, jump_to_def, setup_callee_def, AllCaseEqs(),
      o1LowerDloadSharedTheory.ld_shared_agree_def]
QED

Triviality inl_get_instruction_at_suffix:
  DROP n bb.bb_instructions = i::suffix ==>
  get_instruction bb n = SOME i
Proof
  strip_tac >>
  `n < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >>
     `DROP n bb.bb_instructions = []` by simp[arithmeticTheory.GREATER_EQ] >>
     gvs[]) >>
  drule HD_DROP >> simp[get_instruction_def]
QED

Theorem inl_exec_return_assigns:
  !copy ops outs vals t t' bb.
    LENGTH ops = LENGTH outs /\
    LIST_REL (\i (op,v).
      i.inst_opcode = ASSIGN /\ i.inst_operands = [op] /\ i.inst_outputs = [v])
      copy (ZIP (ops,outs)) /\
    (!v. MEM v outs ==> ~MEM (Var v) ops) /\
    eval_operands ops t = SOME vals /\ bind_outputs outs vals t = SOME t' /\
    DROP t.vs_inst_idx bb.bb_instructions = copy ++ [jmp] /\
    jmp.inst_opcode = JMP /\ jmp.inst_operands = [Label ret] /\ ~t.vs_halted ==>
    exec_block fuel C bb t = OK (jump_to ret t')
Proof
  Induct
  >- (Cases >> Cases >> simp[bind_outputs_def] >>
      rpt strip_tac >> gvs[eval_operands_def, bind_outputs_def] >>
      `get_instruction bb t.vs_inst_idx = SOME jmp` by
        metis_tac[inl_get_instruction_at_suffix] >>
      simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_def,
           jump_to_def, is_terminator_def]) >>
  rpt gen_tac >> Cases_on `ops` >> Cases_on `outs` >> simp[] >>
  rpt strip_tac >> gvs[eval_operands_def, AllCaseEqs()] >>
  rename1 `eval_operand arg start = SOME word` >>
  rename1 `eval_operands operands start = SOME values` >>
  rename1 `i.inst_outputs = [dest]` >>
  rename1 `LENGTH operands = LENGTH destinations` >>
  rename1 `exec_block _ _ _ _ = OK (jump_to _ st_final)` >>
  rename1 `DROP start.vs_inst_idx bb.bb_instructions = i::(rest ++ [jmp])` >>
  `get_instruction bb start.vs_inst_idx = SOME i` by
    metis_tac[inl_get_instruction_at_suffix, APPEND] >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       is_terminator_def] >>
  `!v. MEM (Var v) operands ==> dest <> v` by metis_tac[] >>
  `eval_operands operands (update_var dest word start) = SOME values` by
    simp[eval_operands_update_var] >>
  `bind_outputs destinations values (update_var dest word start) = SOME st_final` by
    gvs[bind_outputs_def] >>
  `DROP (SUC start.vs_inst_idx) bb.bb_instructions = rest ++ [jmp]` by
    (qpat_x_assum `DROP start.vs_inst_idx _ = _`
       (mp_tac o AP_TERM ``DROP 1 : instruction list -> instruction list``) >>
     simp[DROP_DROP_T, arithmeticTheory.ADD1]) >>
  first_x_assum (qspecl_then [`operands`,`destinations`,`values`,
    `update_var dest word start with vs_inst_idx := SUC start.vs_inst_idx`,
    `st_final with vs_inst_idx := SUC start.vs_inst_idx`,`bb`] mp_tac) >>
  simp[eval_ops_inst_idx, bind_outputs_idx, jump_to_def, update_var_def]
QED
