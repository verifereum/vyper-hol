Theory createHaltRun
Ancestors
  createHaltDefs venomExecSemantics venomEffects venomInst venomState venomWf
  venomExecProofs venomInstProofs1 finite_map list

Triviality halt_fetch_bound:
  get_instruction bb s.vs_inst_idx = SOME i ==>
  s.vs_inst_idx < LENGTH bb.bb_instructions
Proof
  simp[get_instruction_def, AllCaseEqs()]
QED

Triviality halt_step_ok:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) ==>
  ?v. step_inst_base i s = OK v /\ ~is_terminator i.inst_opcode /\
      u = next_inst v
Proof
  strip_tac >> gvs[block_step_def, AllCaseEqs()]
QED

Triviality halt_step_fields:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) ==>
  u.vs_current_bb = s.vs_current_bb /\ u.vs_initial_fmp = s.vs_initial_fmp /\
  u.vs_inst_idx = SUC s.vs_inst_idx
Proof
  strip_tac >>
  drule block_step_increments_idx >> strip_tac >>
  drule_all halt_step_ok >> strip_tac >>
  drule_all step_inst_base_preserves_all >> simp[next_inst_def]
QED

Triviality halt_step_read_output:
  EVERY inst_wf bb.bb_instructions /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  block_step bb s = (OK u,F) /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
  Eff_MEMORY IN read_effects i.inst_opcode /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\ i.inst_outputs = [out] ==>
  ?w. update_var out w u = u
Proof
  strip_tac >>
  `inst_wf i` by
    (gvs[get_instruction_def, AllCaseEqs(), listTheory.EVERY_EL]) >>
  drule_all halt_step_ok >> strip_tac >>
  Cases_on `i.inst_opcode` >>
  gvs[read_effects_def, write_effects_def, empty_effects_def,
      all_effects_def, inst_wf_def, is_terminator_def] >>
  gvs[step_inst_base_opcode_eqs, exec_read0_def, exec_read1_def,
      AllCaseEqs()] >>
  simp[next_inst_def, update_var_def] >>
  metis_tac[FUPDATE_EQ]
QED

Triviality halt_taint_subset:
  smaller SUBSET larger /\
  (?x. MEM (Var x) i.inst_operands /\ x IN smaller) ==>
  ?x. MEM (Var x) i.inst_operands /\ x IN larger
Proof
  simp[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Triviality halt_taint_outputs_subset:
  smaller SUBSET larger ==>
  (if ?x. MEM (Var x) i.inst_operands /\ x IN smaller then
     smaller UNION set i.inst_outputs else smaller) SUBSET
  (if ?x. MEM (Var x) i.inst_operands /\ x IN larger then
     larger UNION set i.inst_outputs else larger)
Proof
  strip_tac >> IF_CASES_TAC >> IF_CASES_TAC >>
  fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem create_halt_run_mono:
  EVERY inst_wf bb.bb_instructions /\
  (!i u. u.vs_current_bb = s.vs_current_bb /\
         u.vs_initial_fmp = s.vs_initial_fmp /\
         get_instruction bb u.vs_inst_idx = SOME i /\
         ~MEM i.inst_opcode [RETURNDATACOPY; REVERT] /\ M1 fn i u ==> M2 fn i u) /\
  tv2 SUBSET tv1 /\ create_halt_run M1 fn bb j tv1 s ==>
  create_halt_run M2 fn bb j tv2 s
Proof
  map_every qid_spec_tac [`tv2`, `tv1`] >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >-
    (qpat_x_assum `create_halt_run M1 _ _ _ _ s`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule halt_fetch_bound >> strip_tac >>
  `!v ts tt.
     v.vs_inst_idx = SUC s.vs_inst_idx /\
     v.vs_current_bb = s.vs_current_bb /\ v.vs_initial_fmp = s.vs_initial_fmp /\
     tt SUBSET ts /\ create_halt_run M1 fn bb j ts v ==>
     create_halt_run M2 fn bb j tt v` by
    (qx_gen_tac `post` >> rpt gen_tac >> strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `post.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `post` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`ts`, `tt`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  `(?x. MEM (Var x) i.inst_operands /\ x IN tv2) ==>
   (?x. MEM (Var x) i.inst_operands /\ x IN tv1)` by
    metis_tac[halt_taint_subset] >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  qpat_x_assum `create_halt_run M1 _ _ _ _ s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  simp[] >>
  Cases_on `s.vs_inst_idx = j` >-
    (strip_tac >> gvs[MEM] >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >-
    (gvs[] >> Cases_on `block_step bb s` >>
     rename1 `block_step bb s = (res,finished)` >> Cases_on `res` >>
     simp[] >> strip_tac >>
     qpat_x_assum `!v ts tt. _`
       (qspecl_then [`next_inst s`, `tv1`, `tv2`] mp_tac) >>
     simp[next_inst_def, arithmeticTheory.ADD1]) >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >> fs[] >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_all halt_step_fields >> strip_tac >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >-
    (strip_tac >> gvs[MEM] >> metis_tac[]) >>
  fs[MEM] >> strip_tac >>
  `~MEM i.inst_opcode [RETURNDATACOPY; REVERT]` by
    (drule_all halt_step_ok >> strip_tac >>
     simp[MEM] >> conj_tac >> CCONTR_TAC >>
     gvs[write_effects_def, is_terminator_def]) >>
  `M1 fn i s ==> M2 fn i s` by
    (qpat_assum `!i u. _ ==> M2 fn i u` (qspecl_then [`i`, `s`] mp_tac) >>
     fs[MEM]) >>
  conj_tac >- metis_tac[] >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M1 fn i s` >> fs[] >-
    (Cases_on `i.inst_outputs` >> fs[] >>
     rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
     Cases_on `M2 fn i s` >> fs[]
     >- (drule_all halt_step_read_output >> strip_tac >>
         qpat_x_assum `!w. create_halt_run M1 _ _ _ _ _`
           (qspec_then `w` mp_tac) >> simp[] >> strip_tac >>
         first_x_assum irule >> simp[] >> qexists_tac `out INSERT tv1` >>
         simp[] >> IF_CASES_TAC >>
         simp[pred_setTheory.SUBSET_DEF] >>
         fs[pred_setTheory.SUBSET_DEF]) >>
     qx_gen_tac `word` >>
     qpat_x_assum `!v ts tt. _`
       (qspecl_then [`update_var out word u`, `out INSERT tv1`, `out INSERT tv2`] mp_tac) >>
     simp[update_var_def, pred_setTheory.INSERT_SUBSET] >>
     fs[pred_setTheory.SUBSET_DEF]) >>
  `~(Eff_MEMORY IN read_effects i.inst_opcode /\ ~M2 fn i s)` by
    metis_tac[] >>
  simp[] >> first_x_assum irule >> simp[] >>
  qexists_tac `if ?x. MEM (Var x) i.inst_operands /\ x IN tv1 then
                  tv1 UNION set i.inst_outputs else tv1` >>
  fs[halt_taint_outputs_subset]
QED

Theorem create_halt_exempt_static:
  s.vs_call_ctx.cc_static ==> ~create_halt_exempt M fn s
Proof
  simp[create_halt_exempt_def]
QED
