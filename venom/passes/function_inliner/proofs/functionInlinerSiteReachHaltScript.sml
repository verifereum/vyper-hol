Theory functionInlinerSiteReachHalt
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep o1LowerDloadHaltResult
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard
  o1LowerDloadRangeTransport o1LowerDloadShared opcodeClass venomExecSemantics
  ptrDiscipline venomState venomInst pred_set list words arithmetic frameRelocationDemand

Theorem inl_reach_halt_return[local]:
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\ s.vs_call_ctx = t.vs_call_ctx /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  i.inst_opcode = RETURN /\ j.inst_opcode = RETURN /\
  i.inst_operands = [a;n] /\ j.inst_operands = [b;n'] /\
  eval_operand a s = SOME x /\ eval_operand b t = SOME y /\
  eval_operand n s = SOME z /\ eval_operand n' t = SOME z /\
  (!k. k < w2n z /\ w2n x+k NOTIN tn.t_mem ==>
       inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)) /\
  (!k. k < w2n z /\ w2n y+k IN tt.t_mem ==> w2n x+k IN tn.t_mem) /\
  step_inst_base j t = Halt th ==>
  ?sh. step_inst_base i s = Halt sh /\
       sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
       ld_shared_agree D sh.vs_call_ctx.cc_address tn sh th /\
       LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
       (!k. k < LENGTH sh.vs_returndata /\ k NOTIN ret_taint tn i s ==>
            EL k sh.vs_returndata = EL k th.vs_returndata) /\
       ret_taint tt j t SUBSET ret_taint tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `th = halt_state (set_returndata (read_memory (w2n y) (w2n z) t) t)` by
    (qpat_x_assum `step_inst_base j t = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, read_memory_def, LET_THM] >> metis_tac[]) >>
  qexists_tac `halt_state (set_returndata (read_memory (w2n x) (w2n z) s) s)` >>
  simp[step_inst_base_opcode_eqs, GSYM read_memory_def, halt_state_def,
       set_returndata_def, ld_read_memory_length, ret_taint_def, SUBSET_DEF] >>
  conj_tac >- fs[ld_shared_agree_def] >>
  conj_tac >- (rpt strip_tac >> simp[ld_read_memory_element] >>
    fs[inl_site_memory_demand, demand_agree_def] >> metis_tac[]) >>
  metis_tac[ADD_COMM]
QED

Theorem inl_reach_selfdestruct_operands[local]:
  i.inst_opcode = SELFDESTRUCT /\ j.inst_opcode = SELFDESTRUCT /\
  s.vs_call_ctx = t.vs_call_ctx /\
  eval_operands i.inst_operands s = eval_operands j.inst_operands t /\
  step_inst_base j t = Halt th /\ ld_shared_agree D s.vs_call_ctx.cc_address tn s t ==>
  ?sh. step_inst_base i s = Halt sh /\
       sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
       ld_shared_agree D sh.vs_call_ctx.cc_address tn sh th /\
       sh.vs_returndata = [] /\ th.vs_returndata = []
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?addr_op addr. ~t.vs_call_ctx.cc_static /\ j.inst_operands = [addr_op] /\
                eval_operand addr_op t = SOME addr` by
    (qpat_x_assum `step_inst_base j t = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> strip_tac >>
     gvs[eval_operands_def] >> metis_tac[]) >>
  `~s.vs_call_ctx.cc_static /\ eval_operands i.inst_operands s = SOME [addr]` by
    fs[eval_operands_def] >>
  `?u. i.inst_operands = [u] /\ eval_operand u s = SOME addr` by
    (Cases_on `i.inst_operands` >> fs[eval_operands_def, AllCaseEqs()] >>
     rename1 `eval_operands us s = SOME []` >> Cases_on `us` >>
     fs[eval_operands_def, AllCaseEqs()]) >>
  qabbrev_tac `k = i with inst_operands := [Lit addr]` >>
  `step_inst_base i s = step_inst_base k s /\
   step_inst_base j t = step_inst_base k t /\ k.inst_opcode = SELFDESTRUCT /\
   (!op. MEM op k.inst_operands ==> eval_operand op s = eval_operand op t)` by
    (qpat_x_assum `step_inst_base j t = Halt th` kall_tac >>
     simp[Abbr`k`, step_inst_base_opcode_eqs, eval_operand_def]) >>
  `?sh. step_inst 0 C k s = Halt sh` by
    simp[Abbr`k`, step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def] >>
  drule_all ld_shared_selfdestruct_step >>
  disch_then (qspec_then `C` strip_assume_tac) >>
  `t1 = th /\ step_inst_base i s = Halt sh` by
    gvs[step_inst_non_invoke] >>
  `sh.vs_call_ctx = s.vs_call_ctx /\ th.vs_call_ctx = t.vs_call_ctx` by
    (qpat_x_assum `step_inst_base i s = Halt sh` mp_tac >>
     qpat_x_assum `step_inst_base j t = Halt th` mp_tac >>
     qpat_x_assum `step_inst_base i s = step_inst_base k s` kall_tac >>
     qpat_x_assum `step_inst_base j t = step_inst_base k t` kall_tac >>
     simp[step_inst_base_opcode_eqs, halt_state_def, set_returndata_def] >>
     rpt strip_tac >> gvs[]) >>
  qexists_tac `sh` >> gvs[] >>
  gvs[ld_shared_agree_def, step_taint_def, LET_THM, store_taint_def,
      adopt_reset_def, imm_taint_def, Abbr`k`]
QED

Theorem inl_reach_halt_observation:
  inl_reach_shared_taint tn tt /\
  s.vs_call_ctx = t.vs_call_ctx /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  s.vs_returndata = t.vs_returndata /\
  i.inst_opcode = j.inst_opcode /\ step_inst_base j t = Halt th /\
  (j.inst_opcode = RETURN ==>
   ?a n b n' x y z.
     i.inst_operands = [a;n] /\ j.inst_operands = [b;n'] /\
     eval_operand a s = SOME x /\ eval_operand b t = SOME y /\
     eval_operand n s = SOME z /\ eval_operand n' t = SOME z /\
     (!k. k < w2n z /\ w2n x+k NOTIN tn.t_mem ==>
          inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)) /\
     (!k. k < w2n z /\ w2n y+k IN tt.t_mem ==> w2n x+k IN tn.t_mem)) /\
  (j.inst_opcode = SELFDESTRUCT ==>
    eval_operands i.inst_operands s = eval_operands j.inst_operands t) ==>
  ?sh. step_inst_base i s = Halt sh /\
    sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address (step_taint i s sh tn) sh th /\
    LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN ret_taint tn i s ==>
         EL k sh.vs_returndata = EL k th.vs_returndata) /\
    inl_reach_shared_taint (step_taint i s sh tn) (step_taint j t th tt) /\
    ret_taint tt j t SUBSET ret_taint tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule step_inst_base_halt_opcodes >> disch_then assume_tac >>
  `?sh. step_inst_base i s = Halt sh /\
    sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tn sh th /\
    LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN ret_taint tn i s ==>
         EL k sh.vs_returndata = EL k th.vs_returndata) /\
    ret_taint tt j t SUBSET ret_taint tn i s` by
    (Cases_on `j.inst_opcode = RETURN`
     >- (qpat_x_assum `j.inst_opcode = RETURN ==> _` mp_tac >>
         simp[] >> strip_tac >> irule inl_reach_halt_return >>
         simp[] >> metis_tac[ADD_COMM]) >>
     Cases_on `j.inst_opcode = SELFDESTRUCT`
     >- (fs[] >> drule_all inl_reach_selfdestruct_operands >>
         strip_tac >> qexists_tac `sh` >> simp[ret_taint_def]) >>
     `j.inst_opcode = STOP \/ j.inst_opcode = SINK` by metis_tac[] >>
     qpat_x_assum `step_inst_base j t = _` mp_tac >>
     Cases_on `j.inst_opcode = STOP` >>
     gvs[step_inst_base_opcode_eqs] >> strip_tac >>
     gvs[halt_state_def, ret_taint_def, ld_shared_agree_def]) >>
  qexists_tac `sh` >> simp[] >>
  qpat_x_assum `j.inst_opcode = STOP \/ _` strip_assume_tac >>
  gvs[ld_shared_agree_def, inl_reach_shared_taint_def, step_taint_def,
      LET_THM, store_taint_def, adopt_reset_def, imm_taint_def]
QED

Theorem inl_reach_halt_project:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  s.rc_inst.inst_opcode = t.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode <> INVOKE /\
  step_inst fuel C' t.rc_inst t.rc_state = Halt th /\
  (t.rc_inst.inst_opcode = RETURN ==>
   ?a n b n' x y z.
     s.rc_inst.inst_operands = [a;n] /\ t.rc_inst.inst_operands = [b;n'] /\
     eval_operand a s.rc_state = SOME x /\ eval_operand b t.rc_state = SOME y /\
     eval_operand n s.rc_state = SOME z /\ eval_operand n' t.rc_state = SOME z /\
     (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
          inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem (w2n x+k) (w2n y+k)) /\
     (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)) /\
  (t.rc_inst.inst_opcode = SELFDESTRUCT ==>
     eval_operands s.rc_inst.inst_operands s.rc_state =
     eval_operands t.rc_inst.inst_operands t.rc_state) ==>
  ?sh tn R. inliner_guarded_final_taint vs C sh tn R /\
    sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tn sh th /\
    LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k th.vs_returndata) /\
    inl_reach_shared_taint tn (step_taint t.rc_inst t.rc_state th t.rc_taint) /\
    ret_taint t.rc_taint t.rc_inst t.rc_state SUBSET R
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
     s.rc_fn s.rc_inst s.rc_state /\ inl_reach_active s /\
   inl_reach_shared_taint s.rc_taint t.rc_taint /\
   s.rc_state.vs_call_ctx = t.rc_state.vs_call_ctx /\
   ld_shared_agree D s.rc_state.vs_call_ctx.cc_address s.rc_taint s.rc_state t.rc_state /\
   inl_site_memory_agree w.rw_sites w.rw_dyn lo s.rc_taint.t_mem
     s.rc_state.vs_memory t.rc_state.vs_memory /\
   s.rc_state.vs_returndata = t.rc_state.vs_returndata` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_R_def, LET_THM] >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `step_inst fuel C' t.rc_inst t.rc_state = _` mp_tac >>
  simp[step_inst_non_invoke] >> disch_tac >>
  drule_all inl_reach_halt_observation >> strip_tac >>
  qexistsl_tac [`sh`, `step_taint s.rc_inst s.rc_state sh s.rc_taint`,
    `ret_taint s.rc_taint s.rc_inst s.rc_state`] >>
  simp[inliner_guarded_final_taint_def] >>
  gvs[inl_reach_guarded_def, inl_reach_active_def] >>
  qexistsl_tac [`s.rc_stack`, `s.rc_params`, `s.rc_prov`, `s.rc_taint`,
    `s.rc_fn`, `s.rc_inst`, `s.rc_state`, `0`] >> simp[step_inst_non_invoke]
QED
