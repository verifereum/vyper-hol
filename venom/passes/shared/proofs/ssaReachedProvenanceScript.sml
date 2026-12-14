Theory ssaReachedProvenance
Ancestors
  ptrDiscipline ssaBoundaryState ssaAvailablePred ssaAvailabilityOrder venomWfProps
  contextCodegenRel venomWf venomInst venomState venomFnInstsProofs
  venomExecProofs venomInstProofs o1FrameLockstep frameCfgBoundary
  frameReachableAssignAlias frameHistoryCfg
  dfgAnalysisProps loadElimNormalizeAvailability list rich_list arithmetic finite_map

Theorem first_prov_cong_operands:
  (!v. MEM (Var v) ops ==> FLOOKUP G' v = FLOOKUP G v) ==>
  first_prov G' ops = first_prov G ops
Proof
  Induct_on `ops` >> simp[first_prov_def] >>
  Cases_on `h` >> simp[op_prov_def] >> metis_tac[]
QED

Theorem boundary_available_at:
  wf_function fn /\ MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  n < LENGTH bb.bb_instructions ==>
  ((!P. boundary_pred fn bb n P ==> P v) <=>
    def_available_at fn bb (SOME (EL n bb.bb_instructions)) v)
Proof
  strip_tac >> simp[boundary_pred_available_iff, def_available_at_def] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  eq_tac >> strip_tac
  >- (qexistsl_tac [`db`,`di`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`bb`,`EL j bb.bb_instructions`] >>
      simp[EL_MEM] >> conj_tac
      >- metis_tac[fn_dominates_def, LAST_MEM] >>
      qexistsl_tac [`j`,`n`] >> simp[])
  >> Cases_on `def_bb = bb` >> gvs[]
  >- (disj2_tac >> `i < LENGTH bb.bb_instructions` by decide_tac >>
      `j = n` by metis_tac[inst_ids_el_eq] >> gvs[] >> qexists_tac `i` >> simp[] >> decide_tac) >>
  metis_tac[same_label_same_block]
QED

Triviality boundary_pred_prov_frame:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ n <= LENGTH bb.bb_instructions /\
  (!v. (!P. boundary_pred fn bb n P ==> P v) ==> FLOOKUP G' v = FLOOKUP G v) /\
  boundary_pred fn bb n (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G v = first_prov G di.inst_operands) ==>
  boundary_pred fn bb n (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G' v = first_prov G' di.inst_operands)
Proof
  strip_tac >> simp[boundary_pred_def, dom_pred_def, prefix_pred_def] >>
  conj_tac >> rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `!P. boundary_pred fn bb n P ==> P v` by
    (simp[boundary_pred_available_iff] >> metis_tac[]) >>
  `FLOOKUP G' v = FLOOKUP G v` by metis_tac[] >>
  rename1 `MEM writer (fn_insts fn)` >>
  `first_prov G' writer.inst_operands = first_prov G writer.inst_operands` by
    (irule first_prov_cong_operands >> rpt strip_tac >>
     `writer.inst_opcode <> PHI` by fs[] >>
     metis_tac[boundary_pred_definition_input_available]) >>
  qpat_x_assum `!P. boundary_pred fn bb n P ==> P v`
    (qspec_then `\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
      (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
      FLOOKUP G v = first_prov G di.inst_operands` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality boundary_pred_prov_advance:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\
  (!v. ~MEM v i.inst_outputs ==> FLOOKUP G' v = FLOOKUP G v) /\
  (!v. MEM v i.inst_outputs /\ (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD) ==>
     FLOOKUP G' v = first_prov G' i.inst_operands) /\
  boundary_pred fn bb n (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G v = first_prov G di.inst_operands) ==>
  boundary_pred fn bb (SUC n) (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G' v = first_prov G' di.inst_operands)
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by simp[EL_MEM] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `boundary_pred fn bb n (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G' v = first_prov G' di.inst_operands)` by
    (irule boundary_pred_prov_frame >>
     `n <= LENGTH bb.bb_instructions` by decide_tac >>
     simp[] >> qexists_tac `G` >> simp[] >> rpt strip_tac >>
     `def_available_at fn bb (SOME i) v` by
       metis_tac[boundary_available_at] >>
     metis_tac[def_output_not_available_at_own_inst]) >>
  gvs[boundary_pred_def] >>
  irule prefix_pred_suc >> simp[] >>
  gen_tac >> disch_tac >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `di = EL n bb.bb_instructions` by
    metis_tac[fn_insts_mem_block, ssa_form_output_unique] >>
  gvs[] >> metis_tac[]
QED

Triviality phis_prov_untouched:
  !xs. (!di. MEM di xs /\ di.inst_opcode = PHI ==> ~MEM v di.inst_outputs) ==>
  FLOOKUP (phis_prov prev G xs) v = FLOOKUP G v
Proof
  Induct >> simp[phis_prov_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> gvs[FLOOKUP_set_prov]
QED

Triviality boundary_pred_prov_enter:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  fn_reachable fn bb.bb_label /\
  (!v. (!di. MEM di bb.bb_instructions ==> ~MEM v di.inst_outputs) ==>
    FLOOKUP G' v = FLOOKUP G v) /\
  dom_pred fn bb.bb_label (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G v = first_prov G di.inst_operands) ==>
  boundary_pred fn bb (phi_prefix_length bb.bb_instructions)
   (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G' v = first_prov G' di.inst_operands)
Proof
  strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `boundary_pred fn bb 0 (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
     (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
     FLOOKUP G' v = first_prov G' di.inst_operands)` by
    (irule boundary_pred_prov_frame >> simp[] >>
     qexists_tac `G` >> simp[boundary_pred_def, boundary_pred_available_iff] >>
     rpt strip_tac >>
     `db <> bb` by (strip_tac >> gvs[]) >>
     metis_tac[ssa_unique_output_block]) >>
  fs[boundary_pred_def, prefix_pred_def] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `di = EL j bb.bb_instructions` by
    metis_tac[fn_insts_mem_block, EL_MEM, ssa_form_output_unique] >>
  `(EL j bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[phi_prefix_length_el_phi] >>
  gvs[]
QED

Triviality step_prov_write_arith:
  wf_function fn /\ wf_ssa fn /\ inst_wf i /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v i.inst_outputs /\
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD) ==>
  FLOOKUP (step_prov PG G i s') v =
    first_prov (step_prov PG G i s') i.inst_operands
Proof
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `!u. MEM (Var u) i.inst_operands ==> ~MEM u i.inst_outputs` by
    (rpt strip_tac >> `i.inst_opcode <> PHI` by fs[] >>
     fs[wf_ssa_def] >>
     metis_tac[wf_ssa_def, ssa_non_phi_operand_available,
               def_output_not_available_at_own_inst]) >>
  `first_prov (step_prov PG G i s') i.inst_operands = first_prov G i.inst_operands` by
    (irule first_prov_cong_operands >> simp[step_prov_def, FLOOKUP_set_prov]) >>
  `i.inst_outputs = [v]` by
    (Cases_on `i.inst_outputs` >> gvs[] >>
     Cases_on `t` >> gvs[inst_wf_def]) >>
  simp[] >> rpt strip_tac >>
  Cases_on `i.inst_opcode = ADD` >> fs[step_prov_def, out_prov_def, FLOOKUP_set_prov]
QED

Triviality fn_boundary_prov_advance:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_reachable fn s.vs_current_bb /\
  active_inst fn i s /\ s'.vs_current_bb = s.vs_current_bb /\
  (!v. ~MEM v i.inst_outputs ==> FLOOKUP G' v = FLOOKUP G v) /\
  (!bb v. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v i.inst_outputs /\
    (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD) ==>
    FLOOKUP G' v = first_prov G' i.inst_operands) /\
  fn_boundary fn (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G v = first_prov G di.inst_operands) s ==>
  fn_boundary fn (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G' v = first_prov G' di.inst_operands)
    (s' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[fn_boundary_def, active_inst_def] >> rpt strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME dst` >>
  `dst = bb` by metis_tac[lookup_block_MEM, lookup_block_label, same_label_same_block] >>
  gvs[] >> irule boundary_pred_prov_advance >> simp[] >>
  qexists_tac `G` >> simp[] >> metis_tac[EL_MEM]
QED

Triviality fn_boundary_prov_initial:
  fn_entry_label fn = SOME s.vs_current_bb /\
  enters_block fn s s1 ==>
  fn_reachable fn s1.vs_current_bb /\
  fn_boundary fn (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP FEMPTY v = first_prov FEMPTY di.inst_operands) s1
Proof
  strip_tac >>
  `!op. op_prov FEMPTY op = NONE` by (Cases >> simp[op_prov_def]) >>
  `!ops. first_prov FEMPTY ops = NONE` by (Induct >> simp[first_prov_def]) >>
  simp[fn_boundary_def, boundary_pred_def, dom_pred_def, prefix_pred_def] >>
  drule enters_block_control_labels >> strip_tac >>
  fs[fn_reachable_def, is_fn_path_def] >>
  qexists_tac `[s.vs_current_bb]` >> simp[is_fn_path_def]
QED

Triviality fn_boundary_prov_jump:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_reachable fn s.vs_current_bb /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\
  fn_cfg_edge fn s.vs_current_bb s1.vs_current_bb /\ enters_block fn s' s1 /\
  fn_boundary fn (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G v = first_prov G di.inst_operands) s ==>
  fn_boundary fn (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP (entry_prov fn s' G) v = first_prov (entry_prov fn s' G) di.inst_operands) s1
Proof
  simp[fn_boundary_def, active_inst_def] >>
  rpt strip_tac >>
  rename1 `lookup_block s1.vs_current_bb fn.fn_blocks = SOME dst` >>
  `MEM dst fn.fn_blocks /\ dst.bb_label = s1.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  `s1.vs_inst_idx = phi_prefix_length dst.bb_instructions` by
    metis_tac[frame_alias_entry_index] >>
  `fn_reachable fn dst.bb_label` by metis_tac[fn_reachable_step] >>
  `s'.vs_current_bb = s1.vs_current_bb` by
    metis_tac[enters_block_control_labels] >>
  simp[] >> irule boundary_pred_prov_enter >>
  simp[] >> qexists_tac `G` >>
  conj_tac
  >- (simp[entry_prov_def] >> rpt strip_tac >>
      irule phis_prov_untouched >> simp[]) >>
  irule boundary_pred_exit >> simp[] >>
  qexistsl_tac [`bb`,`s.vs_inst_idx`] >> simp[] >>
  metis_tac[wf_function_def]
QED

Theorem frame_reachable_ssa_provenance:
  !vs0 ctx stk PG G tn fn i s.
    frame_reachable vs0 ctx stk PG G tn fn i s ==>
    EVERY (\f. wf_function f /\ wf_ssa f /\ fn_inst_wf f) ctx.ctx_functions ==>
    MEM fn ctx.ctx_functions /\ active_inst fn i s /\ fn_reachable fn s.vs_current_bb /\
    fn_boundary fn (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
      (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
      FLOOKUP G v = first_prov G di.inst_operands) s /\
    EVERY (\fr. MEM fr.cf_fn ctx.ctx_functions /\
      active_inst fr.cf_fn fr.cf_inst fr.cf_state /\ fr.cf_inst.inst_opcode = INVOKE /\
      fn_reachable fr.cf_fn fr.cf_state.vs_current_bb /\
      fn_boundary fr.cf_fn
        (\v. !di. MEM di (fn_insts fr.cf_fn) /\ MEM v di.inst_outputs /\
          (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
          FLOOKUP fr.cf_prov v = first_prov fr.cf_prov di.inst_operands) fr.cf_state) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (strip_tac >> drule lookup_function_MEM >> strip_tac >>
      simp[] >>
      mp_tac (Q.INST [`s` |-> `vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`,
                      `s1` |-> `s`] fn_boundary_prov_initial) >> simp[])
  >- (strip_tac >> res_tac >>
      `MEM fn ctx.ctx_functions /\ wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn` by
        (fs[EVERY_MEM] >> metis_tac[]) >>
      drule_all step_preserves_control_flow >> strip_tac >> simp[] >>
      irule fn_boundary_prov_advance >> simp[] >>
      qexistsl_tac [`G`,`i`] >> simp[] >>
      conj_tac
      >- (rpt strip_tac >> `inst_wf i` by metis_tac[fn_inst_wf_def] >>
          irule step_prov_write_arith >> simp[] >> metis_tac[]) >>
      simp[step_prov_def, FLOOKUP_set_prov])
  >- (strip_tac >> res_tac >>
      `MEM fn ctx.ctx_functions /\ wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn` by
        (fs[EVERY_MEM] >> metis_tac[]) >>
      drule_all active_terminator_cfg_transition >> strip_tac >>
      rename1 `enters_block fn s' s1` >>
      `fn_reachable fn s1.vs_current_bb` by metis_tac[fn_reachable_step] >>
      simp[] >> metis_tac[fn_boundary_prov_jump])
  >- (strip_tac >> res_tac >>
      drule lookup_function_MEM >> strip_tac >> simp[] >>
      rename1 `enters_block callee cs dest` >>
      `fn_entry_label callee = SOME cs.vs_current_bb` by
        metis_tac[setup_enters_block_entry, enters_block_control_labels] >>
      drule_all fn_boundary_prov_initial >> simp[]) >>
  strip_tac >> res_tac >> fs[] >>
  `wf_function f.cf_fn /\ wf_ssa f.cf_fn /\ fn_inst_wf f.cf_fn` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  drule return_binding_current_bb >> strip_tac >> simp[] >>
  irule fn_boundary_prov_advance >> simp[] >>
  qexistsl_tac [`f.cf_prov`,`f.cf_inst`] >> simp[FLOOKUP_DRESTRICT]
QED

Theorem first_prov_lit:
  first_prov G [op] = op_prov G op /\
  first_prov G [Lit w;op] = op_prov G op /\
  first_prov G [op;Lit w] = op_prov G op
Proof
  simp[first_prov_def, op_prov_def] >>
  Cases_on `op` >> simp[] >> CASE_TAC >> simp[]
QED

Theorem available_producer_provenance:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  fn_reachable fn bb.bb_label /\ n < LENGTH bb.bb_instructions /\
  boundary_pred fn bb n (\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
    (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
    FLOOKUP G v = first_prov G di.inst_operands) /\
  dfg_get_def (dfg_build_function fn) v = SOME prod /\
  def_available_at fn bb (SOME (EL n bb.bb_instructions)) v /\
  (prod.inst_opcode = ASSIGN \/ prod.inst_opcode = ADD) ==>
  op_prov G (Var v) = first_prov G prod.inst_operands /\
  (!u. MEM (Var u) prod.inst_operands ==>
       def_available_at fn bb (SOME (EL n bb.bb_instructions)) u)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule dfg_build_function_correct >> strip_tac >>
  conj_tac
  >- (`!P. boundary_pred fn bb n P ==> P v` by metis_tac[boundary_available_at] >>
      pop_assum (qspec_then `\v. !di. MEM di (fn_insts fn) /\ MEM v di.inst_outputs /\
        (di.inst_opcode = ASSIGN \/ di.inst_opcode = ADD) ==>
        FLOOKUP G v = first_prov G di.inst_operands` mp_tac) >>
      simp[op_prov_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `prod.inst_opcode <> PHI` by fs[] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  drule fn_insts_mem_block >> strip_tac >>
  metis_tac[le_available_via_definition, ssa_non_phi_operand_available]
QED
