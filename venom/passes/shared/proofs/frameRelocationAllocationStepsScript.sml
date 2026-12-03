Theory frameRelocationAllocationSteps
Ancestors frameRelocationLocal frameRelocationDemand frameRelocationValues
  frameRelocationOpaque venomState venomExecSemantics venomInst finite_map words

Theorem local_rel_field_frame:
  local_rel P ptr B R Obs s t /\
  s'.vs_vars = s.vs_vars /\ t'.vs_vars = t.vs_vars /\
  s'.vs_memory = s.vs_memory /\ t'.vs_memory = t.vs_memory /\
  (!a b. next a b ==> R a b) /\ Obs' s' t' ==>
  local_rel P ptr B next Obs' s' t'
Proof
  simp[local_rel_def, variable_domains_def, variables_agree_on_def,
       local_values_def, lookup_var_def, demand_agree_def] >> metis_tac[]
QED

Theorem local_rel_alloca_assign_step:
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit sz] /\
  inst.inst_outputs = [v] /\
  target.inst_opcode = ASSIGN /\ target.inst_operands = [Lit addr] /\
  target.inst_outputs = [v] /\
  ((?oldsz. FLOOKUP s.vs_allocas inst.inst_id = SOME (b,oldsz) /\ s0 = s) \/
   (FLOOKUP s.vs_allocas inst.inst_id = NONE /\ b = s.vs_alloca_next /\
    s0 = s with <|vs_allocas := s.vs_allocas |+ (inst.inst_id,(b,w2n sz));
                 vs_alloca_next := b + w2n sz|>)) /\
  local_rel P ptr B R Obs s t /\
  (!a c. next a c ==> R a c) /\
  (!u. u <> v ==> (P' u ==> P u) /\
    (!x y. ptr u x y ==> ptr' u x y) /\
    (!x y. B u x y ==> B' u x y)) /\
  (P' v ==> n2w b = addr) /\ ptr' v (n2w b) addr /\ B' v (n2w b) addr /\
  Obs (update_var v (n2w b) s0) (update_var v addr t) ==>
  ?s' t'. step_inst_base inst s = OK s' /\ step_inst_base target t = OK t' /\
    local_rel P' ptr' B' next Obs s' t'
Proof
  rpt gen_tac >> disch_tac >>
  `s0.vs_vars = s.vs_vars /\ s0.vs_memory = s.vs_memory` by
    (fs[] >> gvs[]) >>
  `local_rel P ptr B R (\s t. T) s0 t` by
    (irule local_rel_field_frame >> simp[] >>
     qexistsl_tac [`Obs`, `R`, `s`, `t`] >> fs[]) >>
  `local_rel P' ptr' B' R (\s t. T)
     (update_var v (n2w b) s0) (update_var v addr t)` by
    (irule local_rel_update >> gns[] >>
     qexistsl_tac [`B`, `P`, `ptr`] >> gns[]) >>
  qexistsl_tac [`update_var v (n2w b) s0`, `update_var v addr t`] >>
  conj_tac >- (fs[] >> gvs[step_inst_base_def, exec_alloca_def]) >>
  conj_tac >- gns[step_inst_base_def, eval_operand_def] >>
  irule local_rel_field_frame >> simp[] >>
  goal_assum (drule_at Any) >> fs[]
QED

Theorem local_rel_alloca_alloca_step:
  inst.inst_opcode = ALLOCA /\ inst.inst_operands = [Lit sz] /\
  inst.inst_outputs = [v] /\
  target.inst_opcode = ALLOCA /\ target.inst_operands = [Lit sz] /\
  target.inst_outputs = [v] /\
  x = n2w (case FLOOKUP s.vs_allocas inst.inst_id of
             NONE => s.vs_alloca_next | SOME (b,_) => b) /\
  y = n2w (case FLOOKUP t.vs_allocas target.inst_id of
             NONE => t.vs_alloca_next | SOME (c,_) => c) /\
  local_rel P ptr B R Obs s t /\
  (!a c. next a c ==> R a c) /\
  (!u. u <> v ==> (P' u ==> P u) /\
    (!a b. ptr u a b ==> ptr' u a b) /\
    (!a b. B u a b ==> B' u a b)) /\
  (P' v ==> x = y) /\ ptr' v x y /\ B' v x y ==>
  ?s' t'. step_inst_base inst s = OK s' /\
    step_inst_base target t = OK t' /\
    (Obs' s' t' ==> local_rel P' ptr' B' next Obs' s' t')
Proof
  strip_tac >>
  qabbrev_tac
    `s0 = case FLOOKUP s.vs_allocas inst.inst_id of
       NONE => s with <|vs_allocas := s.vs_allocas |+
                            (inst.inst_id,(s.vs_alloca_next,w2n sz));
                        vs_alloca_next := s.vs_alloca_next + w2n sz|>
     | SOME _ => s` >>
  qabbrev_tac
    `t0 = case FLOOKUP t.vs_allocas target.inst_id of
       NONE => t with <|vs_allocas := t.vs_allocas |+
                            (target.inst_id,(t.vs_alloca_next,w2n sz));
                        vs_alloca_next := t.vs_alloca_next + w2n sz|>
     | SOME _ => t` >>
  qexistsl_tac [`update_var v x s0`, `update_var v y t0`] >>
  conj_tac
  >- (Cases_on `FLOOKUP s.vs_allocas inst.inst_id`
      >- gvs[Abbr`s0`, step_inst_base_def, exec_alloca_def] >>
      rename1 `FLOOKUP s.vs_allocas inst.inst_id = SOME cached` >>
      PairCases_on `cached` >>
      gvs[Abbr`s0`, step_inst_base_def, exec_alloca_def]) >>
  conj_tac
  >- (Cases_on `FLOOKUP t.vs_allocas target.inst_id`
      >- gvs[Abbr`t0`, step_inst_base_def, exec_alloca_def] >>
      rename1 `FLOOKUP t.vs_allocas target.inst_id = SOME cached` >>
      PairCases_on `cached` >>
      gvs[Abbr`t0`, step_inst_base_def, exec_alloca_def]) >>
  strip_tac >>
  `s0.vs_vars = s.vs_vars /\ t0.vs_vars = t.vs_vars /\
   s0.vs_memory = s.vs_memory /\ t0.vs_memory = t.vs_memory` by
    (simp[Abbr`s0`, Abbr`t0`] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  `local_rel P ptr B next (\s t. T) s0 t0` by
    (irule local_rel_field_frame >> simp[] >>
     qexistsl_tac [`Obs`, `R`, `s`, `t`] >> simp[]) >>
  `local_rel P' ptr' B' next (\s t. T) (update_var v x s0) (update_var v y t0)` by
    (irule local_rel_update >> simp[] >>
     qexistsl_tac [`B`, `P`, `ptr`] >> simp[]) >>
  gvs[local_rel_def]
QED
