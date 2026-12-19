Theory createHaltRun
Ancestors
  createHaltDefs venomExecSemantics venomEffects venomInst venomState venomWf
  venomExecProofs venomInstProofs1 finite_map list arithmetic rich_list
  requestCutOracleReplay oracleExecProps instIdxIndep venomCallOracleDefs varsExt
  venomFnInstsProofs

Triviality halt_fetch_bound:
  get_instruction bb s.vs_inst_idx = SOME i ==>
  s.vs_inst_idx < LENGTH bb.bb_instructions
Proof
  simp[get_instruction_def, AllCaseEqs()]
QED

Theorem halt_step_ok:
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

Theorem halt_step_read_output:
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

Theorem create_halt_run_mono_at_step:
  EVERY inst_wf bb.bb_instructions /\
  (!i u. u.vs_current_bb = s.vs_current_bb /\
         u.vs_initial_fmp = s.vs_initial_fmp /\
         get_instruction bb u.vs_inst_idx = SOME i /\
         ~MEM i.inst_opcode [RETURNDATACOPY; REVERT] /\
         (u.vs_inst_idx = j \/ ?v. block_step bb u = (OK v,F)) /\
         M1 fn i u ==> M2 fn i u) /\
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
     simp[] >> disch_then irule >> qx_genl_tac [`inst`, `u`] >> strip_tac >>
     qpat_assum `!i u. _ ==> M2 fn i u` (qspecl_then [`inst`, `u`] mp_tac) >>
     fs[MEM] >> metis_tac[]) >>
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

Theorem create_halt_run_mono:
  EVERY inst_wf bb.bb_instructions /\
  (!i u. u.vs_current_bb = s.vs_current_bb /\
         u.vs_initial_fmp = s.vs_initial_fmp /\
         get_instruction bb u.vs_inst_idx = SOME i /\
         ~MEM i.inst_opcode [RETURNDATACOPY; REVERT] /\ M1 fn i u ==> M2 fn i u) /\
  tv2 SUBSET tv1 /\ create_halt_run M1 fn bb j tv1 s ==>
  create_halt_run M2 fn bb j tv2 s
Proof
  strip_tac >> irule create_halt_run_mono_at_step >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`M1`, `tv1`] >> simp[] >> metis_tac[]
QED

Theorem create_halt_run_create_at_end:
  !tv s. create_halt_run M fn bb j tv s ==>
    ?t i. t.vs_inst_idx = j /\ get_instruction bb j = SOME i /\
            MEM i.inst_opcode [CREATE; CREATE2] /\ M fn i t
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  qpat_x_assum `create_halt_run M _ _ _ _ s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule halt_fetch_bound >> strip_tac >>
  Cases_on `s.vs_inst_idx = j` >- (strip_tac >> metis_tac[]) >>
  `!u ts. u.vs_inst_idx = SUC s.vs_inst_idx /\
          create_halt_run M fn bb j ts u ==>
          ?t i. t.vs_inst_idx = j /\ get_instruction bb j = SOME i /\
            MEM i.inst_opcode [CREATE; CREATE2] /\ M fn i t` by
    (rpt strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `u.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `u` mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >-
    (fs[MEM] >> Cases_on `block_step bb s` >>
     rename1 `block_step bb s = (res,finished)` >> Cases_on `res` >>
     simp[] >> strip_tac >>
     first_x_assum (qspecl_then [`next_inst s`, `tv`] mp_tac) >>
     simp[next_inst_def, arithmeticTheory.ADD1]) >>
  fs[MEM] >> Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >> simp[] >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_then assume_tac block_step_increments_idx >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >-
    (fs[MEM] >> strip_tac >> metis_tac[]) >>
  fs[MEM] >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> fs[] >-
    (Cases_on `i.inst_outputs` >> fs[] >>
     rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
     first_x_assum (qspecl_then [`update_var out 0w u`, `out INSERT tv`] mp_tac) >>
     simp[update_var_inst_idx]) >>
  metis_tac[]
QED

Theorem create_halt_exempt_has_create:
  !M fn s. create_halt_exempt M fn s ==>
    ?i. MEM i (fn_insts fn) /\ MEM i.inst_opcode [CREATE; CREATE2]
Proof
  rpt gen_tac >> simp[create_halt_exempt_def] >> strip_tac >>
  drule_then strip_assume_tac create_halt_run_create_at_end >>
  drule_then assume_tac lookup_block_MEM >>
  qexists_tac `i` >> conj_tac >-
    (irule MEM_fn_insts >> qexists_tac `bb` >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  fs[MEM]
QED

Theorem create_halt_exempt_mono:
  !M1 M2 fn s.
    (!bb. MEM bb fn.fn_blocks ==> EVERY inst_wf bb.bb_instructions) /\
    (!f i u. M1 f i u ==> M2 f i u) /\ create_halt_exempt M1 fn s ==>
    create_halt_exempt M2 fn s
Proof
  rpt gen_tac >> simp[create_halt_exempt_def] >> strip_tac >>
  qexistsl_tac [`bb`, `j`] >> asm_rewrite_tac[] >>
  irule create_halt_run_mono >> conj_tac >- metis_tac[lookup_block_MEM] >>
  qexistsl_tac [`M1`, `{}`] >>
  simp[] >> metis_tac[]
QED

Theorem create_halt_exempt_static:
  s.vs_call_ctx.cc_static ==> ~create_halt_exempt M fn s
Proof
  simp[create_halt_exempt_def]
QED

Triviality halt_create_clip_abort:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\
  step_inst_base i s = Abort ExHalt_abort u ==>
  ?v. step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) =
      Abort ExHalt_abort v
Proof
  strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  gvs[exec_create_abort_iff] >> metis_tac[]
QED

Triviality halt_create_clip_empty:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\
  step_inst_base i s = OK u ==>
  ?v. step_inst_base i (s with vs_outcomes := []) = Abort ExHalt_abort v
Proof
  strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  gvs[exec_create_def, AllCaseEqs()]
QED

Theorem halt_create_clip_ok:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\
  step_inst_base i s = OK u ==>
  step_inst_base i (s with vs_outcomes := TAKE (SUC n) s.vs_outcomes) =
  OK (u with vs_outcomes := TAKE n u.vs_outcomes)
Proof
  strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  qpat_x_assum `exec_create _ _ _ _ _ _ = _` mp_tac >>
  Cases_on `s.vs_outcomes` >>
  gvs[exec_create_def, AllCaseEqs(), extCallOracleTheory.take_outcome_def,
      extCallOracleTheory.computed_precompile_def, venom_create_request_def] >>
  gvs[update_var_def, read_memory_def] >> strip_tac >> gvs[]
QED

Theorem halt_plain_clip_ok:
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 /\
  step_inst_base i s = OK u ==>
  step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes) =
  OK (u with vs_outcomes := TAKE n u.vs_outcomes)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
   i.inst_opcode <> INVOKE` by
    (simp[] >> rpt strip_tac >> gvs[write_effects_def, all_effects_def]) >>
  `u.vs_outcomes = s.vs_outcomes` by
    (fs[] >> metis_tac[step_inst_base_oracle]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `os` |-> `TAKE n s.vs_outcomes`,
      `tail` |-> `DROP n s.vs_outcomes`, `fuel` |-> `0`, `C` |-> `ARB`]
      step_inst_noninvoke_outcome_prefix) >>
  simp[TAKE_DROP, step_inst_non_invoke] >>
  Cases_on `step_inst_base i (s with vs_outcomes := TAKE n s.vs_outcomes)` >>
  simp[exec_result_map_def] >> strip_tac >> gvs[] >>
  fs[venom_state_component_equality] >>
  metis_tac[TAKE_DROP, APPEND_11]
QED

Overload halt_create_at[local] =
  ``\bb m. ?i. get_instruction bb m = SOME i /\
                 (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2)``

Overload halt_clip_pos[local] =
  ``\bb j idx n. HD (DROP n (FILTER (halt_create_at bb)
                 (GENLIST (\d. d + idx) (j - idx))) ++ [j])``

Triviality halt_clip_pos_step:
  idx < j ==>
  halt_clip_pos bb j idx n =
  if halt_create_at bb idx then
    if n = 0 then idx else halt_clip_pos bb j (SUC idx) (PRE n)
  else halt_clip_pos bb j (SUC idx) n
Proof
  strip_tac >>
  `j - idx = SUC (j - SUC idx)` by decide_tac >>
  simp[GENLIST_CONS, combinTheory.o_DEF, ADD_CLAUSES] >>
  IF_CASES_TAC >> Cases_on `n` >> simp[DROP_def] >>
  rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[FUN_EQ_THM] >> decide_tac
QED

Triviality halt_clip_pos_lower:
  idx <= j ==> idx <= halt_clip_pos bb j idx n
Proof
  strip_tac >>
  Cases_on `DROP n (FILTER (halt_create_at bb) (GENLIST (\d. d + idx) (j - idx)))` >>
  simp[] >>
  rename1 `DROP n _ = m::rest` >>
  `MEM m (DROP n (FILTER (halt_create_at bb)
                          (GENLIST (\d. d + idx) (j - idx))))` by simp[] >>
  drule MEM_DROP_IMP >> simp[MEM_FILTER, MEM_GENLIST] >>
  strip_tac >> decide_tac
QED

Triviality halt_assert_clip:
  get_instruction bb s.vs_inst_idx = SOME i /\
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) ==>
  ((?e b. block_step bb (s with vs_outcomes := os) = (Error e,b)) <=>
   (?e b. block_step bb s = (Error e,b)))
Proof
  strip_tac >> gvs[block_step_def, step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Theorem create_halt_run_index_le:
  !tv s. create_halt_run M fn bb j tv s ==> s.vs_inst_idx <= j
Proof
  rpt gen_tac >> qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  qpat_x_assum `create_halt_run M _ _ _ _ s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule halt_fetch_bound >> strip_tac >>
  Cases_on `s.vs_inst_idx = j` >> simp[] >>
  `!post ts.
    post.vs_inst_idx = SUC s.vs_inst_idx /\
    create_halt_run M fn bb j ts post ==> s.vs_inst_idx <= j` by
    (qx_gen_tac `post` >> gen_tac >> strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `post.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `post` mp_tac) >>
     simp[] >> disch_then (qspec_then `ts` mp_tac) >>
     simp[] >> decide_tac) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  `(next_inst s).vs_inst_idx = SUC s.vs_inst_idx` by simp[next_inst_def, ADD1] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >> simp[] >>
  rpt (COND_CASES_TAC >> fs[]) >>
  simp[AllCaseEqs()] >> rpt strip_tac >> fs[AllCaseEqs()] >> rpt strip_tac >>
  qpat_assum `!post ts. _` irule >>
  imp_res_tac block_step_increments_idx >>
  let
    fun witnesses th =
      case rev (snd (strip_comb (concl th))) of
        post::ts::_::_::_::_::[] =>
          if same_const (fst (strip_comb (concl th))) ``create_halt_run`` then
            EXISTS_TAC post >> EXISTS_TAC ts >> simp[update_var_inst_idx]
          else NO_TAC
      | _ => NO_TAC
  in
    FIRST_ASSUM witnesses ORELSE
    (Cases_on `i.inst_outputs` >> fs[] >>
     rename1 `i.inst_outputs = out::rest` >> Cases_on `rest` >> fs[] >>
     qpat_assum `!w. create_halt_run _ _ _ _ _ _`
       (witnesses o Q.SPEC `ARB`))
  end
QED

Triviality halt_clip_pos_after:
  idx < j /\ (~halt_create_at bb idx \/ n <> 0) ==>
  idx < halt_clip_pos bb j idx n
Proof
  strip_tac >>
  `SUC idx <= j` by decide_tac >>
  gvs[halt_clip_pos_step] >>
  metis_tac[halt_clip_pos_lower, DECIDE ``SUC x <= y ==> x < y``]
QED

Overload halt_clip_state[local] =
  ``\n s. s with vs_outcomes := TAKE n s.vs_outcomes``

Theorem halt_assert_run:
  get_instruction bb s.vs_inst_idx = SOME i /\ s.vs_inst_idx <> j /\
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) ==>
  (create_halt_run M fn bb j tv s <=>
   ~(?e b. block_step bb s = (Error e,b)) /\
   create_halt_run M fn bb j tv (next_inst s))
Proof
  strip_tac >> simp[Once create_halt_run_def] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> simp[]
QED

(* When a walk varies a read output, choose its value from a state that
   extends both runs. This also covers an output absent from one run. *)
Triviality halt_create_vars_ext:
  s.vs_vars SUBMAP V /\ MEM i.inst_opcode [CREATE; CREATE2] ==>
  vars_ext_result (step_inst_base i s)
    (step_inst_base i (s with vs_vars := V))
Proof
  strip_tac >> fs[] >>
  Cases_on `step_inst_base i s` >>
  simp[vars_ext_result_def] >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  imp_res_tac eval_operand_vars_ext >>
  imp_res_tac eval_operands_vars_ext >>
  gvs[eval_operands_def, exec_create_def, AllCaseEqs(), vars_ext_result_def,
      vars_ext_def, update_var_def, SUBMAP_FUPDATE_both, halt_state_def,
      set_returndata_def, venom_create_request_def, read_memory_def] >>
  gvs[optionTheory.IS_SOME_EQ_NOT_NONE, venom_state_fupdcanon, SUBMAP_FUPDATE_both]
QED

Triviality halt_other_no_external:
  Eff_MEMORY NOTIN write_effects opc /\ opc <> CREATE /\ opc <> CREATE2 ==>
  opc <> INVOKE /\ ~is_ext_call_op opc
Proof
  Cases_on `opc` >> simp[write_effects_def, all_effects_def, is_ext_call_op_def]
QED

Triviality halt_block_step_ext:
  vars_ext s v /\ get_instruction bb s.vs_inst_idx = SOME i /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (block_step bb s = (OK u,F) \/
   MEM i.inst_opcode [CREATE; CREATE2] /\ block_step bb s = (Abort a u,T)) ==>
  ?w. vars_ext u w /\
      (block_step bb s = (OK u,F) ==> block_step bb v = (OK w,F)) /\
      (block_step bb s = (Abort a u,T) ==> block_step bb v = (Abort a w,T))
Proof
  rw[vars_ext_def] >>
  gvs[block_step_def, AllCaseEqs()] >>
  rename1 `s.vs_vars SUBMAP V` >>
  `vars_ext_result (step_inst_base i s)
      (step_inst_base i (s with vs_vars := V))` by
    (Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
     >- (irule halt_create_vars_ext >> simp[]) >>
     `i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2` by fs[] >>
     `~is_terminator i.inst_opcode` by fs[] >>
     drule_all halt_other_no_external >> strip_tac >>
     irule step_inst_base_vars_ext >> simp[]) >>
  gvs[vars_ext_result_def, vars_ext_def] >>
  qpat_assum `w = u with vs_vars := w.vs_vars` (mp_tac o AP_TERM ``next_inst``) >>
  simp[next_inst_def, venom_state_fupdcanon]
QED

Triviality halt_vars_ext_next:
  vars_ext s v ==> vars_ext (next_inst s) (next_inst v)
Proof
  rw[vars_ext_def] >>
  qpat_assum `v = s with vs_vars := v.vs_vars` (mp_tac o AP_TERM ``next_inst``) >>
  simp[next_inst_def, venom_state_fupdcanon]
QED

Triviality halt_vars_ext_fill:
  ?w. vars_ext v w /\ (!out. i.inst_outputs = [out] ==> ?a. lookup_var out w = SOME a)
Proof
  Cases_on `i.inst_outputs` >- (qexists_tac `v` >> simp[vars_ext_def]) >>
  rename1 `i.inst_outputs = out::outs` >>
  Cases_on `outs` >> simp[]
  >- (Cases_on `lookup_var out v` >> fs[]
      >- (qexists_tac `update_var out 0w v` >>
          fs[vars_ext_def, update_var_def, lookup_var_def,
             SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_UPDATE]) >>
      qexists_tac `v` >> simp[vars_ext_def]) >>
  qexists_tac `v` >>
  simp[vars_ext_def, update_var_def, lookup_var_def,
       SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_UPDATE]
QED

Triviality halt_vars_ext_write:
  vars_ext s v /\ lookup_var out v = SOME a ==> vars_ext (update_var out a s) v
Proof
  rw[vars_ext_def, lookup_var_def, update_var_def] >>
  fs[SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >>
  rw[] >> res_tac >> simp[]
QED

Triviality halt_vars_ext_trans:
  vars_ext s u /\ vars_ext u v ==> vars_ext s v
Proof
  rw[vars_ext_def] >- metis_tac[SUBMAP_TRANS] >>
  qpat_assum `u = _` (mp_tac o AP_TERM ``\z:venom_state. z with vs_vars := v.vs_vars``) >>
  simp[] >> metis_tac[]
QED

Triviality halt_run_step:
  create_halt_run M fn bb j tv s /\
  get_instruction bb s.vs_inst_idx = SOME i /\ s.vs_inst_idx <> j /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] ==>
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  ?u. block_step bb s = (OK u,F)
Proof
  strip_tac >>
  qpat_x_assum `create_halt_run _ _ _ _ _ _` mp_tac >>
  simp[Once create_halt_run_def] >>
  Cases_on `block_step bb s` >>
  rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >>
  rw[] >> gvs[write_effects_def, all_effects_def]
QED

Triviality halt_run_step_extend:
  create_halt_run M fn bb j tv s /\
  get_instruction bb s.vs_inst_idx = SOME i /\ s.vs_inst_idx <> j /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  block_step bb s = (OK u,F) /\ vars_ext u v /\
  (!out. i.inst_outputs = [out] ==> ?a. lookup_var out v = SOME a) ==>
  ?ts w. vars_ext w v /\ create_halt_run M fn bb j ts w
Proof
  strip_tac >>
  qpat_x_assum `create_halt_run _ _ _ _ _ _` mp_tac >>
  simp[Once create_halt_run_def] >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2`
  >- (fs[] >> metis_tac[]) >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s`
  >- (fs[] >> strip_tac >> Cases_on `i.inst_outputs` >> fs[] >>
      rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
      metis_tac[halt_vars_ext_write]) >>
  fs[] >> metis_tac[]
QED

Triviality halt_vars_ext_idx:
  vars_ext s v ==> s.vs_inst_idx = v.vs_inst_idx
Proof
  rw[vars_ext_def] >>
  qpat_assum `v = _` (mp_tac o AP_TERM ``venom_state_vs_inst_idx``) >> simp[]
QED

Triviality halt_run_endpoint:
  create_halt_run M fn bb s.vs_inst_idx tv s /\
  get_instruction bb s.vs_inst_idx = SOME i ==>
  MEM i.inst_opcode [CREATE; CREATE2] /\
  ?u. block_step bb s = (Abort ExHalt_abort u,T)
Proof
  strip_tac >>
  qpat_x_assum `create_halt_run _ _ _ _ _ _` mp_tac >>
  simp[Once create_halt_run_def]
QED

Triviality halt_run_same_endpoint:
  vars_ext s1 v /\ vars_ext s2 v /\ s1.vs_inst_idx = j1 /\
  get_instruction bb s1.vs_inst_idx = SOME i /\
  create_halt_run M1 fn bb j1 tv1 s1 /\ create_halt_run M2 fn bb j2 tv2 s2 ==>
  j1 = j2
Proof
  strip_tac >> CCONTR_TAC >>
  `s2.vs_inst_idx = s1.vs_inst_idx` by metis_tac[halt_vars_ext_idx] >>
  `MEM i.inst_opcode [CREATE; CREATE2] /\
    ?u. block_step bb s1 = (Abort ExHalt_abort u,T)` by
    metis_tac[halt_run_endpoint] >>
  `Eff_MEMORY NOTIN write_effects i.inst_opcode /\
    ?w. block_step bb s2 = (OK w,F)` by
    (irule halt_run_step >> fs[] >> metis_tac[]) >>
  `Eff_MEMORY NOTIN write_effects i.inst_opcode` by first_assum ACCEPT_TAC >>
  `?post. block_step bb v = (Abort ExHalt_abort post,T)` by
    (mp_tac (Q.INST [`s` |-> `s1`, `a` |-> `ExHalt_abort`] halt_block_step_ext) >>
     simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`s` |-> `s2`, `u` |-> `w`, `a` |-> `ExHalt_abort`]
    halt_block_step_ext) >>
  gvs[]
QED

Triviality halt_run_shared_successor:
  create_halt_run M fn bb j tv s /\ vars_ext s v /\
  get_instruction bb v.vs_inst_idx = SOME i /\ v.vs_inst_idx <> j /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  vars_ext v' w /\ block_step bb v = (OK v',F) /\
  (!out. i.inst_outputs = [out] ==> ?a. lookup_var out w = SOME a) ==>
  ?ts u. vars_ext u w /\ create_halt_run M fn bb j ts u
Proof
  strip_tac >>
  `s.vs_inst_idx = v.vs_inst_idx` by metis_tac[halt_vars_ext_idx] >>
  `get_instruction bb s.vs_inst_idx = SOME i /\ s.vs_inst_idx <> j` by simp[] >>
  drule_all halt_run_step >> strip_tac >>
  `vars_ext u v'` by
    (mp_tac (Q.INST [`a` |-> `ExHalt_abort`] halt_block_step_ext) >>
     simp[] >> metis_tac[]) >>
  `vars_ext u w` by metis_tac[halt_vars_ext_trans] >>
  metis_tac[halt_run_step_extend]
QED

Triviality halt_run_shared_end:
  vars_ext s1 v /\ vars_ext s2 v /\
  create_halt_run M1 fn bb j1 tv1 s1 /\ create_halt_run M2 fn bb j2 tv2 s2 ==>
  j1 = j2
Proof
  map_every qid_spec_tac [`tv2`, `tv1`, `s2`, `s1`] >>
  measureInduct_on `LENGTH bb.bb_instructions - v.vs_inst_idx` >>
  rpt strip_tac >>
  `s1.vs_inst_idx = v.vs_inst_idx /\ s2.vs_inst_idx = v.vs_inst_idx` by
    metis_tac[halt_vars_ext_idx] >>
  Cases_on `get_instruction bb v.vs_inst_idx`
  >- (qpat_x_assum `create_halt_run M1 _ _ _ _ _` mp_tac >>
      simp[Once create_halt_run_def]) >>
  rename1 `get_instruction bb v.vs_inst_idx = SOME i` >>
  `v.vs_inst_idx < LENGTH bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  Cases_on `v.vs_inst_idx = j1`
  >- metis_tac[halt_run_same_endpoint] >>
  Cases_on `v.vs_inst_idx = j2`
  >- metis_tac[halt_run_same_endpoint] >>
  `!w u1 u2 ts1 ts2.
     w.vs_inst_idx = SUC v.vs_inst_idx /\ vars_ext u1 w /\ vars_ext u2 w /\
     create_halt_run M1 fn bb j1 ts1 u1 /\ create_halt_run M2 fn bb j2 ts2 u2 ==>
     j1 = j2` by
    (rpt strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `w.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `w` mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (qpat_x_assum `!w u1 u2 ts1 ts2. _`
        (qspec_then `next_inst v` irule) >>
      `(next_inst v).vs_inst_idx = SUC v.vs_inst_idx` by simp[next_inst_def, ADD1] >>
      simp[] >> conj_tac
      >- (qexistsl_tac [`tv1`, `next_inst s1`] >> simp[halt_vars_ext_next] >>
          metis_tac[halt_assert_run, MEM]) >>
      qexistsl_tac [`tv2`, `next_inst s2`] >> simp[halt_vars_ext_next] >>
      metis_tac[halt_assert_run, MEM]) >>
  `Eff_MEMORY NOTIN write_effects i.inst_opcode /\
    ?u. block_step bb s1 = (OK u,F)` by metis_tac[halt_run_step] >>
  `?v'. block_step bb v = (OK v',F)` by
    (mp_tac (Q.INST [`s` |-> `s1`, `a` |-> `ExHalt_abort`]
       halt_block_step_ext) >> simp[] >> metis_tac[]) >>
  rename1 `block_step bb v = (OK post,F)` >>
  strip_assume_tac (Q.INST [`v` |-> `post`] halt_vars_ext_fill) >>
  `w.vs_inst_idx = SUC v.vs_inst_idx` by
    metis_tac[block_step_increments_idx, halt_vars_ext_idx] >>
  mp_tac (Q.INST [`M` |-> `M1`, `s` |-> `s1`, `j` |-> `j1`,
                  `tv` |-> `tv1`, `v'` |-> `post`] halt_run_shared_successor) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`M` |-> `M2`, `s` |-> `s2`, `j` |-> `j2`,
                  `tv` |-> `tv2`, `v'` |-> `post`] halt_run_shared_successor) >>
  simp[] >> strip_tac >>
  metis_tac[]
QED

Theorem create_halt_run_end_unique:
  !M1 M2 fn bb j1 j2 tv1 tv2 s.
    create_halt_run M1 fn bb j1 tv1 s /\ create_halt_run M2 fn bb j2 tv2 s ==> j1 = j2
Proof
  rpt strip_tac >>
  `vars_ext s s` by simp[vars_ext_def] >>
  metis_tac[halt_run_shared_end]
QED

Triviality halt_block_plain_clip:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 ==>
  block_step bb (halt_clip_state n s) = (OK (halt_clip_state n u),F)
Proof
  strip_tac >> drule_all halt_step_ok >> strip_tac >>
  drule_all halt_plain_clip_ok >>
  gvs[block_step_def, next_inst_def]
QED

Theorem halt_next_clip:
  next_inst (halt_clip_state n s) = halt_clip_state n (next_inst s)
Proof
  simp[next_inst_def, venom_state_component_equality]
QED

Theorem clip_update:
  update_var v w (halt_clip_state n s) = halt_clip_state n (update_var v w s)
Proof
  simp[update_var_def, venom_state_component_equality]
QED

Triviality halt_run_clip:
  (!fn i u os. M fn i (u with vs_outcomes := os) <=> M fn i u) ==>
  !s tv n. create_halt_run M fn bb j tv s ==>
  create_halt_run M fn bb (halt_clip_pos bb j s.vs_inst_idx n) tv
    (halt_clip_state n s)
Proof
  strip_tac >> gen_tac >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  drule create_halt_run_index_le >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >-
    (qpat_x_assum `create_halt_run M _ _ _ _ s`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule halt_fetch_bound >> strip_tac >>
  `!post ts k. post.vs_inst_idx = SUC s.vs_inst_idx /\
     create_halt_run M fn bb j ts post ==>
     create_halt_run M fn bb (halt_clip_pos bb j (SUC s.vs_inst_idx) k) ts
       (halt_clip_state k post)` by
    (qx_gen_tac `post` >> rpt gen_tac >> strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `post.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `post` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`ts`, `k`] mp_tac) >> simp[]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  Cases_on `s.vs_inst_idx = j` >-
    (qpat_x_assum `create_halt_run M _ _ _ _ s`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
     simp[] >> strip_tac >> simp[Once create_halt_run_def] >>
     gvs[block_step_def, AllCaseEqs()] >>
     irule halt_create_clip_abort >> metis_tac[]) >>
  `s.vs_inst_idx < j` by decide_tac >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE` >-
    (`~halt_create_at bb s.vs_inst_idx` by gvs[] >>
     `s.vs_inst_idx < halt_clip_pos bb j s.vs_inst_idx n` by
       metis_tac[halt_clip_pos_after] >>
     `~(?e b. block_step bb s = (Error e,b)) /\
      create_halt_run M fn bb j tv (next_inst s)` by
       (drule_all halt_assert_run >>
        disch_then (qspecl_then [`tv`, `fn`, `M`] (fn th => fs[th]))) >>
     mp_tac (Q.INST [`s` |-> `halt_clip_state n s`,
                       `j` |-> `halt_clip_pos bb j s.vs_inst_idx n`,
                       `bb` |-> `bb`, `i` |-> `i`, `tv` |-> `tv`,
                       `M` |-> `M`, `fn` |-> `fn`] halt_assert_run) >>
     simp[DECIDE ``x:num < y ==> x <> y``] >>
     disch_then (fn th => REWRITE_TAC [th]) >>
     conj_tac >-
       (mp_tac (Q.INST [`os` |-> `TAKE n s.vs_outcomes`]
          halt_assert_clip) >> simp[]) >>
     qpat_assum `!post ts k. _` (qspecl_then [`next_inst s`, `tv`, `n`] mp_tac) >>
     impl_tac >- simp[next_inst_def, ADD1] >>
     simp[halt_clip_pos_step, halt_next_clip]) >>
  qpat_x_assum `create_halt_run M _ _ _ _ s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  simp[] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >> fs[] >> strip_tac >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_all block_step_increments_idx >> strip_tac >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` >-
    (fs[] >> `halt_create_at bb s.vs_inst_idx` by simp[] >>
     drule_all halt_step_ok >> strip_tac >> gvs[] >> (Cases_on `n`
     >- (`?z. step_inst_base i (s with vs_outcomes := []) =
               Abort ExHalt_abort z` by (irule halt_create_clip_empty >> metis_tac[]) >>
         simp[halt_clip_pos_step, Once create_halt_run_def, block_step_def]) >>
     `s.vs_inst_idx < halt_clip_pos bb j s.vs_inst_idx (SUC n')` by
       (irule halt_clip_pos_after >> simp[]) >>
     rename1 `step_inst_base i s = OK raw` >>
     `step_inst_base i (halt_clip_state (SUC n') s) =
         OK (halt_clip_state n' raw)` by
       (irule halt_create_clip_ok >> simp[]) >>
     simp[Once create_halt_run_def, block_step_def,
          DECIDE ``x:num < y ==> x <> y``] >>
     qpat_x_assum `!post ts k. _` (qspecl_then [`next_inst raw`, `tv`, `n'`] mp_tac) >>
     fs[halt_clip_pos_step, halt_next_clip, next_inst_def])) >>
  fs[] >>
  `~halt_create_at bb s.vs_inst_idx` by simp[] >>
  `s.vs_inst_idx < halt_clip_pos bb j s.vs_inst_idx n` by
    metis_tac[halt_clip_pos_after] >>
  drule_all halt_block_plain_clip >> disch_then (qspec_then `n` assume_tac) >>
  simp[Once create_halt_run_def] >>
  fs[halt_clip_pos_step] >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> fs[]
  >- (Cases_on `i.inst_outputs` >> fs[] >>
      rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
      qx_gen_tac `word` >>
      `update_var out word (halt_clip_state n u) =
       halt_clip_state n (update_var out word u)` by
        simp[clip_update] >>
      qpat_x_assum `!post ts k. _`
        (qspecl_then [`update_var out word u`, `out INSERT tv`, `n`] mp_tac) >>
      impl_tac >- simp[update_var_inst_idx] >> simp[update_var_def]) >>
  qpat_assum `!post ts k. _` (qspec_then `u` irule) >> simp[] >>
  qpat_x_assum `if Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s then _ else _`
    mp_tac >> simp[]
QED

Theorem create_halt_exempt_clip:
  (!fn i u os. M fn i (u with vs_outcomes := os) <=> M fn i u) /\
  create_halt_exempt M fn s ==>
  create_halt_exempt M fn (s with vs_outcomes := TAKE n s.vs_outcomes)
Proof
  simp[create_halt_exempt_def] >> rpt strip_tac >>
  qexistsl_tac [`bb`, `halt_clip_pos bb j s.vs_inst_idx n`] >>
  simp[] >> metis_tac[halt_run_clip]
QED

Theorem halt_exec_block_step:
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode <> INVOKE ==>
  exec_block fuel ctx bb s =
    case block_step bb s of
      (OK u,b) => if b then (if u.vs_halted then Halt u else OK u)
                  else exec_block fuel ctx bb u
    | (Halt u,_) => Halt u
    | (Abort a u,_) => Abort a u
    | (Error e,_) => Error e
    | (IntRet vals u,_) => IntRet vals u
Proof
  strip_tac >>
  simp[Once exec_block_def, Once step_inst_def, block_step_def] >>
  Cases_on `step_inst_base i s` >> simp[] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  drule step_inst_base_preserves_inst_idx >>
  simp[next_inst_def, ADD1]
QED

Theorem halt_assert_step:
  get_instruction bb s.vs_inst_idx = SOME i /\
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\
  ~(?e b. block_step bb s = (Error e,b)) ==>
  block_step bb s = (OK (next_inst s),F) \/
  ?a u. block_step bb s = (Abort a u,T)
Proof
  rpt strip_tac >>
  gvs[block_step_def, step_inst_base_opcode_eqs, is_terminator_def,
      AllCaseEqs()] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  rename1 `i.inst_operands = arg::rest` >> Cases_on `rest` >> gvs[] >>
  Cases_on `eval_operand arg s` >> gvs[] >>
  Cases_on `x = 0w` >> gvs[]
QED

Triviality halt_run_exec_block_abort:
  EVERY inst_wf bb.bb_instructions /\ create_halt_run M fn bb j tv s ==>
  ?a u. exec_block fuel ctx bb s = Abort a u
Proof
  qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >-
    (qpat_x_assum `create_halt_run M _ _ _ _ s`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule halt_fetch_bound >> strip_tac >>
  `!post ts. post.vs_inst_idx = SUC s.vs_inst_idx /\
     create_halt_run M fn bb j ts post ==>
     ?a u. exec_block fuel ctx bb post = Abort a u` by
    (qx_gen_tac `post` >> gen_tac >> strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `post.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `post` mp_tac) >> simp[] >>
     disch_then (qspec_then `ts` mp_tac) >> simp[]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  Cases_on `s.vs_inst_idx = j` >-
    (qpat_x_assum `create_halt_run M _ _ _ _ s`
       (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
     simp[] >> rpt strip_tac >> gvs[] >>
     `i.inst_opcode <> INVOKE` by simp[] >>
     drule_all halt_exec_block_step >> simp[]) >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE` >-
    (`~(?e b. block_step bb s = (Error e,b)) /\
      create_halt_run M fn bb j tv (next_inst s)` by
       (drule_all halt_assert_run >>
        disch_then (qspecl_then [`tv`, `fn`, `M`] (fn th => fs[th]))) >>
     drule_all halt_assert_step >> strip_tac >>
     `i.inst_opcode <> INVOKE` by
       (qpat_x_assum `i.inst_opcode = ASSERT \/ _` mp_tac >> strip_tac >> simp[]) >>
     drule_all halt_exec_block_step >> simp[] >>
     qpat_assum `!post ts. _` (qspecl_then [`next_inst s`,`tv`] mp_tac) >>
     simp[next_inst_def, ADD1]) >>
  qpat_x_assum `create_halt_run M _ _ _ _ s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >> simp[] >> strip_tac >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_all block_step_increments_idx >> strip_tac >>
  `i.inst_opcode <> INVOKE` by
    (drule_all halt_step_ok >> strip_tac >>
     drule step_inst_base_OK_not_INVOKE >> simp[]) >>
  `exec_block fuel ctx bb s = exec_block fuel ctx bb u` by
    (drule_all halt_exec_block_step >> simp[]) >>
  simp[] >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` >-
    (fs[] >> qpat_assum `!post ts. _` (qspecl_then [`u`,`tv`] mp_tac) >> simp[]) >>
  fs[] >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> fs[] >-
    (Cases_on `i.inst_outputs` >> fs[] >>
     rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
     drule_all halt_step_read_output >> strip_tac >>
     qpat_x_assum `!w. create_halt_run M _ _ _ _ _` (qspec_then `w` assume_tac) >>
     qpat_x_assum `!post ts. _` (qspecl_then [`u`,`out INSERT tv`] mp_tac) >>
     gvs[]) >>
  qpat_assum `!post ts. _`
    (qspecl_then [`u`,`if ?x. MEM (Var x) i.inst_operands /\ x IN tv
                          then tv UNION set i.inst_outputs else tv`] mp_tac) >>
  simp[] >>
  qpat_x_assum `if Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s then _ else _`
    mp_tac >> simp[]
QED

Theorem create_halt_exempt_exec_block_abort:
  create_halt_exempt M fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions ==>
  ?a u. exec_block fuel ctx bb s = Abort a u
Proof
  rw[create_halt_exempt_def] >> gvs[] >>
  drule_all halt_run_exec_block_abort >> simp[]
QED

Theorem create_halt_exempt_no_memory_write:
  create_halt_exempt M fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  Eff_MEMORY NOTIN write_effects inst.inst_opcode
Proof
  rw[create_halt_exempt_def] >> gvs[] >>
  qpat_x_assum `create_halt_run M _ _ _ _ _` mp_tac >>
  simp[Once create_halt_run_def] >>
  Cases_on `inst.inst_opcode` >>
  simp[write_effects_def, all_effects_def, empty_effects_def]
QED
