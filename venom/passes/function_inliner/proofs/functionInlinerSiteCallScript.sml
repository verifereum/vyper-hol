Theory functionInlinerSiteCall
Ancestors
  venomInstructionLookup
  functionInlinerSiteRel o1LowerDloadStackFrontier allocaFrontierBound
  ptrDiscipline venomMemProofs venomExecSemantics venomInstProofs1 venomInst
  venomState dftCommutation venomExecProofs instIdxIndep finite_map pred_set
  functionInlinerDefs functionInlinerSiteLayout venomOperandProps tailMergeStep
  functionInlinerSiteStep logEmitSim o1LowerDloadJointRestore o1LowerDloadShared
  indexedLists list rich_list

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
    frame_reachable F vs C stk PG G tn fn inst s ==>
    vs.vs_allocas = FEMPTY ==> inl_stack_frontier vs.vs_alloca_next stk s
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> drule enters_block_alloca_fields >> strip_tac >>
      simp[inl_stack_frontier_def, inl_alloca_bytes_def, SUM_IMAGE_EMPTY])
  >- (rpt strip_tac >> gs[] >>
      drule_all inl_stack_frontier_step >> strip_tac >>
      irule inl_stack_frontier_fields >> qexists_tac `s'` >> simp[])
  >- (rpt strip_tac >> gs[] >>
      `inst.inst_opcode <> INVOKE` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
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

Theorem inl_retained_invoke_entry:
  inl_R lo D tn sites dyn clone_ids (caller::fs) t /\
  setup_callee fn args caller.if_state = SOME s /\ ~NULL tfn.fn_blocks ==>
  ?u. setup_callee tfn targs t = SOME u /\
      inl_R lo D tn sites dyn child_clone_ids
        [<|if_fn := fn; if_state := s; if_owner := owner; if_var := I;
           if_alloca_id := alloc_id; if_occ := FEMPTY; if_prov := FEMPTY;
           if_tvar := FEMPTY|>] u
Proof
  strip_tac >>
  drule inl_R_alloca_next >> strip_tac >>
  gvs[setup_callee_def, AllCaseEqs(), inl_R_def, LET_THM,
      inl_paid_allocas_cons, inl_frontier_def, SUM_IMAGE_EMPTY,
      inl_vars_agree_def, lookup_var_def, ld_shared_agree_def]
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
        metis_tac[get_instruction_drop] >>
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
    metis_tac[get_instruction_drop, APPEND] >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       is_terminator_def] >>
  `!v. MEM (Var v) operands ==> dest <> v` by metis_tac[] >>
  `eval_operands operands (update_var dest word start) = SOME values` by
    simp[eval_operands_update_var] >>
  `bind_outputs destinations values (update_var dest word start) = SOME st_final` by
    gvs[bind_outputs_def] >>
  `DROP (SUC start.vs_inst_idx) bb.bb_instructions = rest ++ [jmp]` by
    metis_tac[get_instruction_drop] >>
  first_x_assum (qspecl_then [`operands`,`destinations`,`values`,
    `update_var dest word start with vs_inst_idx := SUC start.vs_inst_idx`,
    `st_final with vs_inst_idx := SUC start.vs_inst_idx`,`bb`] mp_tac) >>
  simp[eval_ops_inst_idx, bind_outputs_idx, jump_to_def, update_var_def]
QED

Theorem inl_exec_return_rewrite:
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) /\
  inst.inst_operands = ops ++ [pc] /\
  EVERY (\op. ~is_label_op op) ops /\
  LENGTH ops = LENGTH outs /\
  (!v. MEM v outs ==> ~MEM (Var v) ops) /\
  eval_operands ops t = SOME vals /\ bind_outputs outs vals t = SOME t' /\
  MAP inline_inst_fields (DROP t.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst args outs ret inst idx)) /\
  ~t.vs_halted ==>
  exec_block fuel C bb t = OK (jump_to ret t')
Proof
  strip_tac >>
  `FILTER (\op. ~is_label_op op) ops = ops` by simp[FILTER_EQ_ID] >>
  qabbrev_tac `copies = MAPi (\i rv.
    <| inst_id := 0; inst_opcode := ASSIGN; inst_operands := [rv];
       inst_outputs := [EL i outs];
       inst_error_msg := NONE; inst_alloc_pin := NONE |>) ops` >>
  `MAP inline_inst_fields (DROP t.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields copies ++ [(JMP,[Label ret],[],inst.inst_error_msg)]` by
    gvs[Abbr`copies`, rewrite_inline_inst_def, is_param_opcode_def,
        TAKE_APPEND, TAKE_LENGTH_TOO_LONG, FILTER_EQ_ID, inline_inst_fields_def] >>
  qpat_x_assum `MAP inline_inst_fields (DROP _ _) = _ ++ [_]`
    (strip_assume_tac o REWRITE_RULE [MAP_EQ_APPEND]) >>
  qpat_x_assum `[_] = MAP inline_inst_fields _` (mp_tac o GSYM) >>
  simp[MAP_EQ_CONS, inline_inst_fields_def] >>
  disch_then (qx_choose_then `jmp` strip_assume_tac) >>
  rename1 `MAP inline_inst_fields copies = MAP inline_inst_fields copy` >>
  `LENGTH copy = LENGTH ops` by
    (qpat_x_assum `MAP inline_inst_fields copies = MAP inline_inst_fields copy`
       (mp_tac o AP_TERM ``LENGTH : (opcode # operand list # string list # string option) list -> num``) >>
     simp[Abbr`copies`]) >>
  `!n. n < LENGTH ops ==> inline_inst_fields (EL n copy) =
      (ASSIGN, [EL n ops], [EL n outs], NONE)` by
    (rpt strip_tac >>
     qpat_x_assum `MAP inline_inst_fields copies = MAP inline_inst_fields copy`
       (mp_tac o Q.AP_TERM `EL n`) >>
     simp[Abbr`copies`, EL_MAP, EL_MAPi, inline_inst_fields_def]) >>
  irule inl_exec_return_assigns >> simp[] >>
  qexistsl_tac [`ops`, `outs`, `vals`] >>
  simp[LIST_REL_EL_EQN, EL_ZIP] >>
  fs[inline_inst_fields_def]
QED

Theorem inl_ret_values:
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) /\
  inst.inst_operands = ops ++ [pc] /\
  step_inst_base inst s = IntRet ret s' ==>
  eval_operands ops s = SOME ret.iret_values /\ s' = s /\
  ret.iret_adopt_fmp =
    (if inst.inst_opcode = RET then NONE else SOME s.vs_fmp)
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, eval_operands_append, eval_operands_def,
      AllCaseEqs()] >>
  qpat_x_assum `_ ++ [_] = _::_` (fn th => once_rewrite_tac[GSYM th]) >>
  simp[FRONT_APPEND]
QED

Theorem inl_retained_ret_step:
  inl_vars_agree sites dyn f t /\ f.if_var = I /\
  f.if_state.vs_labels = t.vs_labels /\
  inst.inst_opcode = RET /\ inst.inst_operands = ops ++ [pc] /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
  eval_operand pc t = SOME token /\
  step_inst_base inst f.if_state = IntRet ret send ==>
  step_inst_base inst t = IntRet ret t /\
  ret.iret_adopt_fmp = NONE /\ send = f.if_state
Proof
  strip_tac >>
  mp_tac (Q.INST [`s` |-> `f.if_state`, `s'` |-> `send`]
    (SPEC_ALL inl_ret_values)) >>
  simp[] >> strip_tac >>
  `clone_operand "" [] = (I : operand -> operand)` by
    (simp[FUN_EQ_THM] >> Cases >> simp[clone_operand_def]) >>
  `STRCAT "" = (I : string -> string)` by simp[FUN_EQ_THM] >>
  `eval_operands ops t = SOME ret.iret_values` by
    (mp_tac (Q.INST [`prefix` |-> `""`, `labels` |-> `[]:string list`,
                    `xs` |-> `ret.iret_values`] (SPEC_ALL inl_eval_cloned_operands)) >>
     simp[]) >>
  Cases_on `ret` >> Cases_on `l` >>
  gvs[step_inst_base_opcode_eqs, eval_operands_append, eval_operands_def,
      internal_return_component_equality] >>
  qmatch_goalsub_abbrev_tac `FRONT whole` >>
  `whole = (h::t') ++ [token]` by simp[Abbr`whole`] >>
  PURE_ONCE_REWRITE_TAC [ASSUME ``whole = (h::t') ++ [token:bytes32]``] >>
  PURE_ONCE_REWRITE_TAC [FRONT_APPEND] >> REWRITE_TAC [FRONT_DEF, APPEND_NIL]
QED

Triviality inl_bind_outputs_fmp:
  bind_outputs outs vals s = SOME t ==> t.vs_fmp = s.vs_fmp
Proof
  strip_tac >> drule ld_bind_outputs_vars_only >>
  disch_then (mp_tac o Q.AP_TERM `\s. s.vs_fmp`) >> simp[]
QED

Theorem inl_vars_agree_mapped_return:
  inl_vars_agree sites dyn caller t /\ INJ caller.if_var UNIV UNIV /\
  ALL_DISTINCT outs /\
  bind_outputs outs vals
    (adopt_return_fmp ret (merge_callee_state caller.if_state callee)) = SOME s' /\
  bind_outputs (MAP caller.if_var outs) vals t = SOME t' ==>
  inl_vars_agree sites dyn
    (caller with <| if_state := s';
       if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
       if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
       if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs)) |>) t'
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP caller.if_var outs)` by
    (irule ALL_DISTINCT_MAP_INJ >> fs[INJ_DEF, EVERY_MEM]) >>
  `t'.vs_fmp = t.vs_fmp` by metis_tac[inl_bind_outputs_fmp] >>
  simp[inl_vars_agree_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `MEM v outs`
  >- (fs[MEM_EL] >>
      `lookup_var (EL n outs) s' = SOME (EL n vals) /\
       lookup_var (caller.if_var (EL n outs)) t' = SOME (EL n vals)` by
        (conj_tac >- metis_tac[bind_outputs_lookup_position] >>
         mp_tac (Q.SPECL [`MAP caller.if_var outs`, `vals`, `t`, `t'`, `n`]
           bind_outputs_lookup_position) >> simp[EL_MAP]) >>
      gvs[FLOOKUP_DRESTRICT, op_taint_def, inl_value_agree_bounded_def, inl_value_agree_def, EL_MEM,
          word_agree_except_def]) >>
  `~MEM (caller.if_var v) (MAP caller.if_var outs)` by
    (fs[MEM_MAP, INJ_DEF] >> metis_tac[]) >>
  `lookup_var v s' = lookup_var v (adopt_return_fmp ret
      (merge_callee_state caller.if_state callee)) /\
   lookup_var (caller.if_var v) t' = lookup_var (caller.if_var v) t` by
    metis_tac[bind_outputs_lookup_outside] >>
  `lookup_var v (adopt_return_fmp ret
      (merge_callee_state caller.if_state callee)) =
    lookup_var v caller.if_state` by
    (Cases_on `ret.iret_adopt_fmp` >>
     simp[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def]) >>
  fs[inl_vars_agree_def, FLOOKUP_DRESTRICT, op_taint_def] >>
  res_tac >> metis_tac[]
QED

Theorem inl_vars_agree_return:
  inl_vars_agree sites dyn caller t /\ caller.if_var = I /\
  ALL_DISTINCT outs /\
  bind_outputs outs vals
    (adopt_return_fmp ret (merge_callee_state caller.if_state callee)) = SOME s' /\
  bind_outputs outs vals t = SOME t' ==>
  inl_vars_agree sites dyn
    (caller with <| if_state := s';
       if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
       if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
       if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs)) |>) t'
Proof
  strip_tac >> irule inl_vars_agree_mapped_return >> simp[INJ_DEF] >>
  qexistsl_tac [`callee`, `ret`, `t`, `vals`] >>
  simp[]
QED

Theorem inl_retained_return:
  inl_R lo D before sites dyn clone_ids (caller::fs) t /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory u.vs_memory /\
  ld_shared_agree D caller.if_state.vs_call_ctx.cc_address tn s u /\
  s.vs_returndata = u.vs_returndata /\
  ALL_DISTINCT outs /\ INJ caller.if_var UNIV UNIV /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> caller.if_var v) /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (merge_callee_state caller.if_state s) =
    SOME s' ==>
  ?t'. bind_outputs (MAP caller.if_var outs) ret.iret_values (merge_callee_state t u) =
         SOME t' /\
       inl_R lo D tn sites dyn clone_ids
         ((caller with <|if_state := s';
           if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
           if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
           if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs))|>)::fs) t'
Proof
  strip_tac >>
  `LENGTH outs = LENGTH ret.iret_values` by
    (Cases_on `LENGTH outs = LENGTH ret.iret_values` >> fs[bind_outputs_def]) >>
  `?t'. bind_outputs (MAP caller.if_var outs) ret.iret_values
          (merge_callee_state t u) = SOME t'` by simp[bind_outputs_def] >>
  qexists_tac `t'` >> asm_rewrite_tac[] >>
  `t'.vs_fmp = t.vs_fmp` by
    (drule inl_bind_outputs_fmp >> simp[merge_callee_state_def]) >>
  qpat_x_assum `inl_R _ _ _ _ _ _ (caller::fs) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `inl_vars_agree sites dyn caller (merge_callee_state t u)` by
    fs[inl_vars_agree_def, lookup_var_def, merge_callee_state_def] >>
  qabbrev_tac `caller' = caller with <|if_state := s';
     if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
     if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
     if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs))|>` >>
  `inl_vars_agree sites dyn caller' t'` by
    (qunabbrev_tac `caller'` >> irule inl_vars_agree_mapped_return >> simp[] >>
     qexistsl_tac [`s`, `ret`, `merge_callee_state t u`, `ret.iret_values`] >>
     simp[adopt_return_fmp_def]) >>
  `EVERY (\g. inl_vars_agree sites dyn g t') fs` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     qpat_assum `EVERY _ fs`
       (drule_then (strip_assume_tac o BETA_RULE) o REWRITE_RULE [EVERY_MEM]) >>
     simp[inl_vars_agree_def] >> rpt strip_tac >>
     `v IN FDOM g.if_state.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF, AllCaseEqs()] >>
     `~MEM (g.if_var v) (MAP caller.if_var outs)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     `lookup_var (g.if_var v) t' = lookup_var (g.if_var v) t` by
       (drule_all bind_outputs_lookup_outside >>
        simp[lookup_var_def, merge_callee_state_def]) >>
     fs[inl_vars_agree_def] >> metis_tac[]) >>
  `s' = merge_callee_state caller.if_state s with vs_vars := s'.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  `t' = merge_callee_state t u with vs_vars := t'.vs_vars` by
    metis_tac[ld_bind_outputs_vars_only] >>
  simp[Abbr`caller'`, inl_R_def, LET_THM] >>
  qpat_assum `s' = _` (fn se => qpat_assum `t' = _` (fn te =>
    PURE_ONCE_REWRITE_TAC [se,te])) >>
  gvs[inl_paid_allocas_cons, inl_frontier_def, EVERY_MEM,
      ld_shared_agree_def, merge_callee_state_def, inl_vars_agree_def, lookup_var_def] >>
  metis_tac[]
QED

Theorem inl_return_restore:
  inl_R lo D tn sites dyn clone_ids [callee;caller] t /\
  caller.if_var = I /\ ~caller.if_state.vs_halted /\ ~t.vs_halted /\
  w2n caller.if_state.vs_fmp <= w2n t.vs_fmp /\
  (ret.iret_adopt_fmp = NONE \/ ret.iret_adopt_fmp = SOME callee.if_state.vs_fmp) /\
  caller.if_state.vs_initial_fmp = callee.if_state.vs_initial_fmp /\
  caller.if_state.vs_call_ctx = callee.if_state.vs_call_ctx /\
  caller.if_state.vs_tx_ctx = callee.if_state.vs_tx_ctx /\
  caller.if_state.vs_block_ctx = callee.if_state.vs_block_ctx /\
  caller.if_state.vs_data_section = callee.if_state.vs_data_section /\
  caller.if_state.vs_labels = callee.if_state.vs_labels /\
  caller.if_state.vs_code = callee.if_state.vs_code /\
  caller.if_state.vs_prev_hashes = callee.if_state.vs_prev_hashes /\
  callee.if_state.vs_alloca_next =
    caller.if_state.vs_alloca_next + inl_alloca_bytes callee.if_state.vs_allocas /\
  INJ callee.if_alloca_id (FDOM callee.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE callee.if_alloca_id (FDOM callee.if_state.vs_allocas))
           (inl_paid_allocas [caller]) /\
  IMAGE callee.if_alloca_id (FDOM callee.if_state.vs_allocas) SUBSET clone_ids /\
  ALL_DISTINCT outs /\
  bind_outputs outs vals
    (adopt_return_fmp ret (merge_callee_state caller.if_state callee.if_state)) = SOME s' /\
  bind_outputs outs vals t = SOME t' ==>
  inl_R lo D tn sites dyn clone_ids
    [caller with <| if_state := s';
       if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
       if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
       if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs)) |>] (jump_to dest t')
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `inl_vars_agree sites dyn
      (caller with <| if_state := s';
         if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
         if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
         if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs)) |>) t'` by
    (irule inl_vars_agree_return >> simp[] >>
     qexistsl_tac [`callee.if_state`, `ret`, `t`, `vals`] >> simp[]) >>
  `s' = (adopt_return_fmp ret (merge_callee_state caller.if_state callee.if_state))
    with vs_vars := s'.vs_vars` by (irule ld_bind_outputs_vars_only >> goal_assum drule) >>
  `t' = t with vs_vars := t'.vs_vars` by (irule ld_bind_outputs_vars_only >> goal_assum drule) >>
  `s'.vs_allocas = caller.if_state.vs_allocas /\
   s'.vs_alloca_next = caller.if_state.vs_alloca_next` by
    (qpat_assum `s' = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])) >>
                                    CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `inl_frontier [caller with if_state := s'] s' t` by
    (irule inl_frontier_return >> simp[] >> qexists_tac `callee` >> simp[] >>
     rpt strip_tac >>
     qpat_assum `!aid b z. FLOOKUP callee.if_state.vs_allocas aid = _ ==> _`
       (qspecl_then [`id`, `b`, `z`] mp_tac) >>
     impl_tac >- (asm_rewrite_tac []) >> strip_tac >>
     qexists_tac `c` >> asm_rewrite_tac []) >>
  `FDOM t.vs_allocas DIFF inl_paid_allocas [caller] SUBSET clone_ids` by
    (qpat_assum `FDOM t.vs_allocas DIFF inl_paid_allocas [callee;caller] SUBSET _`
       (mp_tac o REWRITE_RULE [Once inl_paid_allocas_cons]) >>
     qpat_assum `IMAGE callee.if_alloca_id _ SUBSET clone_ids` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> SET_TAC[]) >>
  qpat_x_assum `ret.iret_adopt_fmp = NONE \/ _` (DISJ_CASES_THEN assume_tac) >>
  gvs[inl_R_def, LET_THM, inl_frontier_def, inl_paid_allocas_cons,
      inl_vars_agree_def, lookup_var_def, adopt_return_fmp_def,
      merge_callee_state_def, jump_to_def, ld_shared_agree_def] >>
  qpat_assum `s' = _` (fn se => qpat_assum `t' = _` (fn te =>
    PURE_ONCE_REWRITE_TAC [se,te])) >> simp[]
QED

Theorem inl_clone_operands_nonlabel:
  EVERY (\op. ~is_label_op op) ops ==>
  EVERY (\op. ~is_label_op op) (MAP (clone_operand p labs) ops)
Proof
  simp[EVERY_MAP, EVERY_MEM] >> strip_tac >>
  Cases >> simp[is_label_op_def, clone_operand_def] >> metis_tac[is_label_op_def]
QED

Theorem inl_return_step:
  inl_R lo D tn sites dyn clone_ids [callee;caller] t /\
  callee.if_var = STRCAT prefix /\ caller.if_var = I /\ ~t.vs_halted /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) /\
  inst.inst_operands = ops ++ [pc] /\
  EVERY (\op. ~is_label_op op) ops /\
  (!v. MEM (Var v) ops ==> ~retpc_var callee.if_fn v /\
    FLOOKUP callee.if_occ v = NONE /\ FLOOKUP callee.if_prov v = NONE /\
    op_taint (entry_taint with t_var := callee.if_tvar) (Var v) = {}) /\
  step_inst_base inst callee.if_state = IntRet result s /\
  ALL_DISTINCT outs /\
  (!v. MEM v outs ==> ~MEM (Var v) (MAP (clone_operand prefix labels) ops)) /\
  bind_outputs outs result.iret_values
    (adopt_return_fmp result (merge_callee_state caller.if_state s)) = SOME s' /\
  MAP inline_inst_fields (DROP t.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields
      (FST (rewrite_inline_inst args outs dest (clone_instruction prefix labels inst) idx)) ==>
  ?t'. bind_outputs outs result.iret_values t = SOME t' /\
    exec_block fuel C bb t = OK (jump_to dest t') /\
    inl_vars_agree sites dyn
      (caller with <| if_state := s';
         if_occ := DRESTRICT caller.if_occ (COMPL (set outs));
         if_prov := DRESTRICT caller.if_prov (COMPL (set outs));
         if_tvar := DRESTRICT caller.if_tvar (COMPL (set outs)) |>) t'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST [`s` |-> `callee.if_state`, `s'` |-> `s`, `ret` |-> `result`]
    (SPEC_ALL inl_ret_values)) >>
  impl_tac >- (asm_rewrite_tac []) >>
  strip_tac >>
  qpat_x_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `!l. MEM (Label l) ops ==> ~MEM l labels` by
    (rpt strip_tac >>
     qpat_assum `EVERY (\op. ~is_label_op op) ops`
       (mp_tac o Q.SPEC `Label l` o REWRITE_RULE [EVERY_MEM]) >>
     simp[is_label_op_def]) >>
  `eval_operands (MAP (clone_operand prefix labels) ops) t = SOME result.iret_values`
    by (irule inl_eval_cloned_operands >> simp[] >>
        qexistsl_tac [`dyn`, `callee`, `sites`] >> simp[]) >>
  `LENGTH ops = LENGTH result.iret_values` by (drule eval_operands_length >> simp[]) >>
  `LENGTH outs = LENGTH result.iret_values` by
    (Cases_on `LENGTH outs = LENGTH result.iret_values` >>
     fs[bind_outputs_def]) >>
  `EVERY (\op. ~is_label_op op) (MAP (clone_operand prefix labels) ops)` by
    metis_tac[inl_clone_operands_nonlabel] >>
  `?t'. bind_outputs outs result.iret_values t = SOME t'` by simp[bind_outputs_def] >>
  qexists_tac `t'` >> asm_rewrite_tac [] >> conj_tac
  >- (mp_tac (Q.INST [`ret` |-> `dest`,
        `inst` |-> `clone_instruction prefix labels inst`,
        `ops` |-> `MAP (clone_operand prefix labels) ops`,
        `pc` |-> `clone_operand prefix labels pc`,
        `vals` |-> `result.iret_values`]
        (SPEC_ALL inl_exec_return_rewrite)) >>
      simp[clone_instruction_def]) >>
  drule_all inl_vars_agree_return >> simp[]
QED
