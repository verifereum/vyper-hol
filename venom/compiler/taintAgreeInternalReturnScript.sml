Theory taintAgreeInternalReturn
Ancestors
  taintAgree o1LowerDloadJointRestore[qualified] ptrDiscipline
  venomExecSemantics venomState finite_map words pred_set list

Theorem taint_agree_resume_from_callee:
  taint_agree dyn D X0 saved a b /\
  taint_agree dyn D X tn se te /\
  a.vs_initial_fmp = se.vs_initial_fmp /\
  a.vs_alloca_next <= se.vs_alloca_next /\
  a.vs_call_ctx.cc_address = se.vs_call_ctx.cc_address /\
  (!i. i NOTIN Y /\ i NOTIN tn.t_mem /\
       (i < a.vs_alloca_next \/ (dyn /\ w2n a.vs_initial_fmp <= i)) ==>
       i NOTIN X) /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state a se)) = SOME sa ==>
  ?tb. bind_outputs outs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state b te)) = SOME tb /\
       taint_agree dyn D Y
         (tn with t_var := DRESTRICT saved.t_var (COMPL (set outs))) sa tb /\
       sa.vs_fmp = (case ret.iret_adopt_fmp of NONE => a.vs_fmp | SOME p => p) /\
       tb.vs_fmp = sa.vs_fmp
Proof
  strip_tac >>
  `!i. i NOTIN Y /\ i NOTIN tn.t_mem /\
       (i < a.vs_alloca_next \/ (dyn /\ w2n a.vs_initial_fmp <= i)) ==>
       read_byte i se.vs_memory = read_byte i te.vs_memory` by
     (rpt strip_tac >> qpat_x_assum `taint_agree _ _ X _ _ _` mp_tac >>
      simp[taint_agree_def] >> rpt strip_tac >>
      first_x_assum irule >> gvs[] >> decide_tac) >>
  drule_all taint_agree_resume_caller >> simp[] >> strip_tac >>
  qexists_tac `t'` >> simp[] >>
  imp_res_tac o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only >>
  Cases_on `ret.iret_adopt_fmp` >>
  gvs[adopt_return_fmp_def, merge_callee_state_def,
      taint_agree_def, venom_state_component_equality]
QED

Triviality return_op_transport:
  taint_agree dyn D X tn s t /\ taint_ok fn tn inst s /\
  step_inst_base inst s = IntRet ret se /\
  MEM inst.inst_opcode [RET; RETFMP] ==>
  step_inst_base inst t = IntRet ret t /\ se = s /\
  (case inst.inst_opcode of
     RET => ret.iret_adopt_fmp = NONE
   | RETFMP => ret.iret_adopt_fmp = SOME s.vs_fmp
   | _ => F)
Proof
  strip_tac >>
  `eval_operands inst.inst_operands s = eval_operands inst.inst_operands t` by
    (irule taint_agree_operands_clean >>
     gvs[EVERY_MEM, taint_ok_def] >> metis_tac[]) >>
  `s.vs_fmp = t.vs_fmp` by gvs[taint_agree_def, venom_state_component_equality] >>
  gvs[] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  Cases_on `ys` >> gvs[]
QED

Theorem taint_agree_internal_return:
  taint_agree dyn D X tn s t /\
  taint_ok fn tn inst s /\
  step_inst_base inst s = IntRet ret se /\
  MEM inst.inst_opcode [RET; RETFMP] /\ un = tn ==>
  ?te. step_inst_base inst t = IntRet ret te /\
       taint_agree dyn D X un se te /\
       (case inst.inst_opcode of
          RET => ret.iret_adopt_fmp = NONE
        | RETFMP => ret.iret_adopt_fmp = SOME s.vs_fmp
        | _ => F) /\
       !a b saved Y outs sa.
         taint_agree dyn D Y saved a b /\
         a.vs_initial_fmp = se.vs_initial_fmp /\
         a.vs_alloca_next <= se.vs_alloca_next /\
         a.vs_call_ctx.cc_address = se.vs_call_ctx.cc_address /\
         (!i. i NOTIN Y /\ i NOTIN un.t_mem /\
              (i < a.vs_alloca_next \/ (dyn /\ w2n a.vs_initial_fmp <= i)) ==>
              i NOTIN X) /\
         bind_outputs outs ret.iret_values
           (adopt_return_fmp ret (merge_callee_state a se)) = SOME sa ==>
         ?tb. bind_outputs outs ret.iret_values
                (adopt_return_fmp ret (merge_callee_state b te)) = SOME tb /\
              taint_agree dyn D Y
                (un with t_var := DRESTRICT saved.t_var (COMPL (set outs))) sa tb /\
              sa.vs_fmp = (case ret.iret_adopt_fmp of NONE => a.vs_fmp | SOME p => p) /\
              tb.vs_fmp = sa.vs_fmp

Proof
  strip_tac >> drule_all return_op_transport >> strip_tac >>
  qexists_tac `t` >> gvs[] >>
  rpt strip_tac >> drule_all taint_agree_resume_from_callee >> simp[]
QED
