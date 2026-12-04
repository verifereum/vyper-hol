Theory functionInlinerSiteReplayAdvanceExternal
Ancestors
  functionInlinerSiteReplayAdvanceObserve functionInlinerSiteReplayAdvanceMemoryArgs
  functionInlinerSiteReplayAdvanceRanges functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence ptrDiscipline contextCodegenRel codegenRel memLocDefs
  venomWf venomInst venomExecSemantics venomState venomOperandProps finite_map list pred_set arithmetic
  algebraicOptMainCallProofs[qualified]

Theorem inl_advance_external_shape[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ inst_wf i /\ step_inst_base i s = OK sp ==>
  ?pre xs a b d c p n r z v io jo.
    i.inst_operands = pre ++ [a;b;d;c] /\ i.inst_outputs = [v] /\
    eval_operands pre s = SOME xs /\ eval_operand a s = SOME p /\ eval_operand b s = SOME n /\
    eval_operand d s = SOME r /\ eval_operand c s = SOME z /\
    ((i.inst_opcode = CALL /\ (?gas addr value. xs = [gas;addr;value])) \/
     (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\ (?gas addr. xs = [gas;addr]))) /\
    mem_read_ops i = SOME io /\ io.iao_ofst = a /\ mem_write_ops i = SOME jo /\ jo.iao_ofst = d /\
    MEM (w2n p,w2n n) (source_memory_read_ranges i s) /\ MEM (w2n r,w2n z) (source_memory_write_ranges i s)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = CALL`
  >- (`?g h w a b d c v. i.inst_operands = [g;h;w;a;b;d;c] /\ i.inst_outputs = [v]` by
        (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
      `?gas addr value p n r z. eval_operand g s = SOME gas /\ eval_operand h s = SOME addr /\
        eval_operand w s = SOME value /\ eval_operand a s = SOME p /\ eval_operand b s = SOME n /\
        eval_operand d s = SOME r /\ eval_operand c s = SOME z` by
        (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      map_every qexists [`[g;h;w]`, `[gas;addr;value]`, `a`, `b`, `d`, `c`, `p`, `n`, `r`, `z`, `v`] >>
      simp[mem_read_ops_def, mem_write_ops_def, eval_operands_def, source_memory_read_ranges_def,
           source_memory_write_ranges_def, memory_range_of_operands_def]) >>
  `i.inst_opcode = STATICCALL \/ i.inst_opcode = DELEGATECALL` by fs[] >>

  `?g h a b d c v. i.inst_operands = [g;h;a;b;d;c] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `?gas addr p n r z. eval_operand g s = SOME gas /\ eval_operand h s = SOME addr /\
    eval_operand a s = SOME p /\ eval_operand b s = SOME n /\
    eval_operand d s = SOME r /\ eval_operand c s = SOME z` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  map_every qexists [`[g;h]`, `[gas;addr]`, `a`, `b`, `d`, `c`, `p`, `n`, `r`, `z`, `v`] >>
  simp[mem_read_ops_def, mem_write_ops_def, eval_operands_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, memory_range_of_operands_def]
QED

Theorem inl_advance_external_scalar_slots[local]:
  i.inst_operands = pre ++ [a;b;d;c] /\
  mem_read_ops i = SOME io /\ io.iao_ofst = a /\ mem_write_ops i = SOME jo /\ jo.iao_ofst = d ==>
  (!op. MEM op (pre ++ [b;c]) ==> MEM op i.inst_operands) /\
  (!op ko. MEM op (pre ++ [b;c]) /\ FILTER ($= op) i.inst_operands = [op] /\
       (mem_read_ops i = SOME ko \/ mem_write_ops i = SOME ko) ==> ko.iao_ofst <> op)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >> conj_tac
  >- (simp[MEM_APPEND] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `mem_read_ops i = SOME ko \/ _` mp_tac >> simp[] >> strip_tac
  >- (`op <> a` suffices_by metis_tac[] >> irule inl_advance_operand_elsewhere >>
      map_every qexists [`[b;d;c]`, `pre`] >> simp[MEM_APPEND] >> metis_tac[MEM_APPEND, MEM]) >>
  `op <> d` suffices_by metis_tac[] >> irule inl_advance_operand_elsewhere >>
  map_every qexists [`[c]`, `pre ++ [a;b]`] >>
  qpat_x_assum `FILTER _ _ = [op]` mp_tac >>
  simp[GSYM APPEND_ASSOC, MEM_APPEND] >> metis_tac[MEM_APPEND, MEM]
QED

Theorem inl_advance_external_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  inl_effect_request_scope D tn f.if_state (OK sp) /\ step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_external_shape >>
  disch_then (REPEAT_TCL CHOOSE_THEN (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  `MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\
   MEM a i.inst_operands /\ MEM d i.inst_operands /\ ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by
    (simp[MEM_APPEND] >> fs[]) >>
  drule_all inl_advance_observed_read_argument >> strip_tac >>
  `op_taint tn d = {}` by (drule_all inl_advance_observed_clean >> metis_tac[]) >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `T`] inl_advance_address_argument)) >> strip_tac >>
  rename1 `eval_operand (inl_map_operand f.if_var a) t = SOME p'` >>
  rename1 `eval_operand (inl_map_operand f.if_var d) t = SOME r'` >>
  `!op x. MEM op (pre ++ [b;c]) /\ eval_operand op f.if_state = SOME x ==>
    eval_operand (inl_map_operand f.if_var op) t = SOME x` by
    (drule_all inl_advance_external_scalar_slots >> strip_tac >>
     rpt strip_tac >> drule_all inl_advance_observed_scalar_arguments >> simp[]) >>
  `eval_operands (MAP (inl_map_operand f.if_var) pre) t = SOME xs` by
    (irule algebraicOptMainCallProofsTheory.ao_main_eval_operands_map >> simp[] >> metis_tac[MEM_APPEND]) >>
  `eval_operand (inl_map_operand f.if_var b) t = SOME n' /\
   eval_operand (inl_map_operand f.if_var c) t = SOME z` by
    metis_tac[MEM_APPEND, MEM] >>
  `eval_operands i.inst_operands f.if_state = SOME (xs ++ [p;n';r;z]) /\
   eval_operands j.inst_operands t = SOME (xs ++ [p';n';r';z])` by
    fs[inl_operands_mapped_def, MAP_APPEND, eval_operands_append, eval_operands_def] >>
  `!k. k < w2n z ==> inl_memory_demand sites dyn lo {} (w2n r+k) (w2n r'+k)` by
    (rpt strip_tac >> metis_tac[NOT_IN_EMPTY]) >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
     (a = a' <=> b = b')` by metis_tac[inl_advance_memory_injective] >>
  qpat_x_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >>
  irule inl_external_call_step >> simp[] >> ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[]
QED
