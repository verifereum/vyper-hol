Theory loadElimPaddedCalls
Ancestors
  loadElimPaddedNoncall loadElimPaddedSimHelpers loadElimMemoryRel
  loadElimPhiTransport venomExecSemantics venomState stateFrame stateEquiv
  instIdxIndep analysisSimProofsBase o1PassLift venomExecProofs list finite_map pred_set

Theorem le_padded_setup_total:
  padded_exec_equiv V s t /\ setup_callee fn args s = SOME c ==>
  ?d. setup_callee fn args t = SOME d /\ le_padded_control {} c d
Proof
  strip_tac >>
  `~NULL fn.fn_blocks` by gvs[setup_callee_def] >>
  simp[setup_callee_def, le_padded_control_def] >>
  conj_tac
  >- (irule padded_exec_equiv_setup_callee >>
      goal_assum (drule_at Any) >>
      qexistsl [`t`, `V`] >> simp[setup_callee_def]) >>
  gvs[setup_callee_def, le_padded_control_def]
QED

Theorem le_padded_bind_total:
  le_padded_control V s t /\ bind_outputs outs vals s = SOME u ==>
  ?v. bind_outputs outs vals t = SOME v /\ le_padded_control V u v
Proof
  strip_tac >>
  `LENGTH outs = LENGTH vals` by gvs[bind_outputs_def] >>
  gvs[bind_outputs_def] >>
  pop_assum kall_tac >>
  qpat_x_assum `le_padded_control V s t` mp_tac >>
  qid_spec_tac `t` >> qid_spec_tac `s` >>
  qspec_tac (`ZIP (outs,vals)`, `pairs`) >>
  Induct >- simp[] >>
  Cases_on `h` >> simp[] >>
  rpt strip_tac >> first_x_assum irule >>
  irule le_padded_control_update_var >> simp[]
QED

Theorem le_padded_control_idx:
  le_padded_control V s t ==>
  le_padded_control V (s with vs_inst_idx := n) (t with vs_inst_idx := n)
Proof
  simp[le_padded_control_def, padded_exec_equiv_def, lookup_var_def,
       read_memory_def, execution_frame_def]
QED

Theorem le_padded_phis_total:
  le_padded_control {} s t /\ eval_phis s js = OK u ==>
  ?v. eval_phis t js = OK v /\ le_padded_control {} u v
Proof
  strip_tac >> irule le_eval_phis_transport >>
  conj_tac >- simp[le_padded_control_update_var] >>
  qexists_tac `s` >> simp[] >> rpt strip_tac >>
  irule le_eval_one_phi_agreement >>
  gvs[le_padded_control_def, padded_exec_equiv_def,
      execution_frame_def, venom_state_component_equality]
QED


Theorem le_padded_return_control:
  le_padded_control V s t /\ padded_exec_equiv callee_vars c d ==>
  le_padded_control V
    (adopt_return_fmp ir (merge_callee_state s c))
    (adopt_return_fmp ir (merge_callee_state t d))
Proof
  strip_tac >> rewrite_tac[le_padded_control_def] >> conj_tac
  >- (irule padded_exec_equiv_adopt_return >>
      irule padded_exec_equiv_merge_callee >>
      gvs[le_padded_control_def] >> metis_tac[]) >>
  Cases_on `ir.iret_adopt_fmp` >>
  gvs[adopt_return_fmp_def, merge_callee_state_def, le_padded_control_def]
QED

Theorem le_padded_full_weaken:
  padded_exec_equiv {} s t ==> padded_exec_equiv V s t
Proof
  simp[padded_exec_equiv_def]
QED

Theorem le_padded_invoke_return_between:
  le_padded_control V s t /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME gn /\
  eval_operands ops s = SOME args /\ eval_operands ops t = SOME args /\
  setup_callee fn args s = SOME c /\ setup_callee gn args t = SOME d /\
  lift_result (padded_exec_equiv term_vars) (padded_exec_equiv term_vars) (padded_exec_equiv term_vars)
     (run_blocks fuel C fn c) (run_blocks fuel C' gn d) ==>
  lift_result (le_padded_control V) (padded_exec_equiv (V UNION term_vars))
    (padded_exec_equiv (V UNION term_vars))
    (step_inst fuel C i s) (step_inst fuel C' i t)
Proof
  strip_tac >> simp[step_inst_def] >>
  Cases_on `run_blocks fuel C fn c` >>
  Cases_on `run_blocks fuel C' gn d` >>
  gvs[lift_result_def]
  >- (fs[padded_exec_equiv_def] >> metis_tac[])
  >- (fs[padded_exec_equiv_def] >> metis_tac[]) >>
  qmatch_goalsub_rename_tac `bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s cs))` >>
  rename1 `padded_exec_equiv term_vars cs ct` >>
  Cases_on `bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s cs))` >>
  simp[lift_result_def]
  >- gvs[bind_outputs_def, lift_result_def, AllCaseEqs()] >>
  `le_padded_control V (adopt_return_fmp ret (merge_callee_state s cs))
    (adopt_return_fmp ret (merge_callee_state t ct))` by
      (irule le_padded_return_control >> metis_tac[]) >>
  drule_all le_padded_bind_total >> strip_tac >> simp[lift_result_def]
QED

Theorem le_padded_invoke_return:
  le_padded_control V s t /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
  lookup_function name C.ctx_functions = SOME fn /\
  eval_operands ops s = SOME args /\ eval_operands ops t = SOME args /\
  setup_callee fn args s = SOME c /\ setup_callee fn args t = SOME d /\
  ((?e. run_blocks fuel C fn c = Error e) \/
   lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
     (run_blocks fuel C fn c) (run_blocks fuel C fn d)) ==>
  (?e. step_inst fuel C i s = Error e) \/
  lift_result (le_padded_control V) (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i s) (step_inst fuel C i t)
Proof
  strip_tac
  >- (disj1_tac >> simp[step_inst_def]) >>
  disj2_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`term_vars` |-> `{}:string set`] le_padded_invoke_return_between)) >>
  simp[] >>
  Cases_on `run_blocks fuel C fn c` >> Cases_on `run_blocks fuel C fn d` >>
  fs[lift_result_def,le_padded_control_def]
QED

Triviality le_padded_invoke_step_between_at_index:
  le_padded_control V s t /\ i.inst_opcode = INVOKE /\
  (!name ops. decode_invoke i = SOME (name,ops) ==>
    eval_operands ops s = eval_operands ops t) /\
  (!name. lookup_function name C.ctx_functions = NONE ==>
    lookup_function name C'.ctx_functions = NONE) /\
  (!name ops f. decode_invoke i = SOME (name,ops) /\
    lookup_function name C.ctx_functions = SOME f ==>
    ?g. lookup_function name C'.ctx_functions = SOME g /\
        fn_entry_label f = fn_entry_label g /\
        !args c d. eval_operands ops s = SOME args /\
          setup_callee f args s = SOME c /\ setup_callee g args t = SOME d /\
          le_padded_control {} c d ==>
          lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
            (padded_exec_equiv UNIV)
            (run_blocks fuel C f c) (run_blocks fuel C' g d)) ==>
  lift_result (le_padded_control V) (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
    (step_inst fuel C i s) (step_inst fuel C' i t)
Proof
  strip_tac >> Cases_on `decode_invoke i` >- simp[step_inst_def,lift_result_def] >>
  rename1 `decode_invoke i = SOME x` >> PairCases_on `x` >>
  Cases_on `lookup_function x0 C.ctx_functions`
  >- (res_tac >> simp[step_inst_def,lift_result_def]) >>
  rename1 `lookup_function x0 C.ctx_functions = SOME f` >>
  qpat_x_assum `!name ops f. _` (qspecl_then [`x0`, `x1`, `f`] mp_tac) >>
  simp[] >> strip_tac >>
  `setup_callee f = setup_callee g` by
    (simp[FUN_EQ_THM] >> metis_tac[setup_callee_entry_label]) >>
  `eval_operands x1 s = eval_operands x1 t` by metis_tac[] >>
  Cases_on `eval_operands x1 s` >- fs[step_inst_def,lift_result_def] >>
  rename1 `eval_operands x1 s = SOME args` >>
  qpat_x_assum `SOME args = eval_operands x1 t` (assume_tac o GSYM) >>
  Cases_on `setup_callee f args s`
  >- (`setup_callee g args t = NONE` by
        (qpat_assum `setup_callee f = setup_callee g` (once_rewrite_tac o single o GSYM) >>
         fs[setup_callee_def,AllCaseEqs()]) >>
      qpat_x_assum `setup_callee f = setup_callee g` kall_tac >>
      fs[step_inst_def,lift_result_def]) >>
  rename1 `setup_callee f args s = SOME c` >>
  `padded_exec_equiv V s t` by fs[le_padded_control_def] >>
  drule_all le_padded_setup_total >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`term_vars` |-> `UNIV:string set`] le_padded_invoke_return_between)) >>
  goal_assum (drule_at Any) >> simp[] >> qexistsl [`c`,`d`] >> metis_tac[]
QED

Theorem le_padded_same_program_mutual:
  (!fuel C i s. !t.
    le_padded_control {} s t /\ i.inst_opcode <> MEMTOP /\
    EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
    (?e. step_inst fuel C i s = Error e) \/
    lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
      (step_inst fuel C i s) (step_inst fuel C i t)) /\
  (!fuel C bb s. !t.
    le_padded_control {} s t /\ EVERY (\j. j.inst_opcode <> MEMTOP) bb.bb_instructions /\
    EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
    (?e. exec_block fuel C bb s = Error e) \/
    lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
      (exec_block fuel C bb s) (exec_block fuel C bb t)) /\
  (!fuel C fn s. !t.
    le_padded_control {} s t /\ EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts fn) /\
    EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
    (?e. run_blocks fuel C fn s = Error e) \/
    lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
      (run_blocks fuel C fn s) (run_blocks fuel C fn t))
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume le_padded_same_program_mutual[step]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
      Cases_on `i.inst_opcode = INVOKE`
      >- (Cases_on `decode_invoke i` >- simp[step_inst_def] >>
          PairCases_on `x` >>
          Cases_on `lookup_function x0 C.ctx_functions` >- simp[step_inst_def] >>
          Cases_on `eval_operands x1 s` >- simp[step_inst_def] >>
          Cases_on `setup_callee x x' s` >- simp[step_inst_def] >>
          `padded_exec_equiv {} s t` by gvs[le_padded_control_def] >>
          `eval_operands x1 s = eval_operands x1 t` by
            (irule le_padded_operands_agreement >>
             gvs[padded_exec_equiv_def]) >>
          drule_all le_padded_setup_total >> strip_tac >>
          irule le_padded_invoke_return >>
          goal_assum (drule_at Any) >> simp[] >>
          qexistsl [`x'`, `x''`, `d`] >>
          `eval_operands x1 t = SOME x'` by metis_tac[] >> simp[] >>
          first_x_assum irule >> simp[] >>
          drule venomInstTheory.lookup_function_MEM >> strip_tac >>
          qpat_x_assum `EVERY _ C.ctx_functions` mp_tac >>
          simp[EVERY_MEM] >> disch_then drule >> simp[]) >>
      disj2_tac >> simp[step_inst_def] >> irule le_padded_noncall_step >>
      gvs[le_padded_control_def, padded_exec_equiv_def]
QED

Resume le_padded_same_program_mutual[block]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
      `s.vs_inst_idx = t.vs_inst_idx` by gvs[le_padded_control_def] >>
      Cases_on `get_instruction bb s.vs_inst_idx`
      >- simp[Once exec_block_def] >>
      `x.inst_opcode <> MEMTOP` by
        (gvs[venomInstTheory.get_instruction_def, EVERY_EL] >> metis_tac[]) >>
      qpat_x_assum `!i. _` (qspec_then `x` mp_tac) >> simp[] >>
      disch_then (qspec_then `t` mp_tac) >> simp[] >>
      Cases_on `step_inst fuel C x s` >>
      Cases_on `step_inst fuel C x t` >>
      gvs[lift_result_def]
      >- (strip_tac >>
          `exec_block fuel C bb s =
             if is_terminator x.inst_opcode then
               if v.vs_halted then Halt v else OK v
             else exec_block fuel C bb (v with vs_inst_idx := SUC t.vs_inst_idx)` by
            (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
          `exec_block fuel C bb t =
             if is_terminator x.inst_opcode then
               if v'.vs_halted then Halt v' else OK v'
             else exec_block fuel C bb (v' with vs_inst_idx := SUC t.vs_inst_idx)` by
            (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
          Cases_on `is_terminator x.inst_opcode`
          >- (simp[Once exec_block_def] >>
              `v.vs_halted = v'.vs_halted` by
                gvs[le_padded_control_def, padded_exec_equiv_def,
                    execution_frame_def, venom_state_component_equality] >>
              Cases_on `v'.vs_halted` >>
              gvs[lift_result_def, le_padded_control_def]) >>
          simp[] >> first_x_assum irule >>
          simp[le_padded_control_idx]) >>
      rpt strip_tac >> once_rewrite_tac[exec_block_def] >>
      simp[lift_result_def]
QED

Resume le_padded_same_program_mutual[run]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by gvs[le_padded_control_def] >>
  Cases_on `fuel` >- simp[Once run_blocks_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once run_blocks_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `EVERY (\j. j.inst_opcode <> MEMTOP) bb.bb_instructions` by
    (gvs[EVERY_MEM] >> metis_tac[fragExecTheory.lookup_block_fn_insts]) >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- (drule_all le_padded_phis_total >> strip_tac >>
      qpat_x_assum `!fuel' bb' s_phi. _` mp_tac >>
      simp[] >> disch_then (qspec_then
        `v with vs_inst_idx := phi_prefix_length bb.bb_instructions` mp_tac) >>
      simp[le_padded_control_idx] >>
      Cases_on `exec_block n C bb
        (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
      Cases_on `exec_block n C bb
        (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
      gvs[lift_result_def]
      >- (strip_tac >>
          `run_blocks (SUC n) C fn s =
            if v'.vs_halted then Halt v' else run_blocks n C fn v'` by
            (CONV_TAC (LAND_CONV (REWR_CONV run_blocks_def)) >> simp[]) >>
          `run_blocks (SUC n) C fn t =
            if v''.vs_halted then Halt v'' else run_blocks n C fn v''` by
            (CONV_TAC (LAND_CONV (REWR_CONV run_blocks_def)) >> simp[]) >>
          `v'.vs_halted = v''.vs_halted` by
            gvs[le_padded_control_def, padded_exec_equiv_def,
                execution_frame_def, venom_state_component_equality] >>
          Cases_on `v''.vs_halted`
          >- gvs[lift_result_def, le_padded_control_def] >>
          simp[] >> first_x_assum irule >> simp[]) >>
      rpt strip_tac >> once_rewrite_tac[run_blocks_def] >> simp[lift_result_def]) >>
  simp[Once run_blocks_def]
QED

Finalise le_padded_same_program_mutual

Theorem le_padded_run_blocks:
  le_padded_control {} s t /\
  EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (?e. run_blocks fuel C fn s = Error e) \/
  lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
    (run_blocks fuel C fn s) (run_blocks fuel C fn t)
Proof
  metis_tac[le_padded_same_program_mutual]
QED

Theorem le_padded_invoke_step:
  le_padded_control V s t /\ i.inst_opcode = INVOKE /\
  (!name ops. decode_invoke i = SOME (name,ops) ==>
    eval_operands ops s = eval_operands ops t) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (?e. step_inst fuel C i s = Error e) \/
  lift_result (le_padded_control V) (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i s) (step_inst fuel C i t)
Proof
  strip_tac >>
  Cases_on `decode_invoke i` >- simp[step_inst_def] >>
  PairCases_on `x` >>
  Cases_on `lookup_function x0 C.ctx_functions` >- simp[step_inst_def] >>
  Cases_on `eval_operands x1 s` >- simp[step_inst_def] >>
  Cases_on `setup_callee x x' s` >- simp[step_inst_def] >>
  `padded_exec_equiv V s t` by gvs[le_padded_control_def] >>
  `eval_operands x1 t = SOME x'` by metis_tac[] >>
  drule_all le_padded_setup_total >> strip_tac >>
  irule le_padded_invoke_return >> goal_assum (drule_at Any) >> simp[] >>
  irule le_padded_run_blocks >> simp[] >>
  drule venomInstTheory.lookup_function_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ C.ctx_functions` mp_tac >>
  simp[EVERY_MEM] >> disch_then drule >> simp[]
QED

(* Full instruction boundary at equal control indices, including INVOKE. *)
Theorem le_padded_source_step:
  le_padded_control V s t /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v s = lookup_var v t) /\
  i.inst_opcode <> MEMTOP /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (?e. step_inst fuel C i s = Error e) \/
  lift_result (le_padded_control V) (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i s) (step_inst fuel C i t)
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (`!name ops. decode_invoke i = SOME (name,ops) ==>
        eval_operands ops s = eval_operands ops t` by
        (rpt strip_tac >> irule le_padded_operands_agreement >>
         (reverse conj_tac >-
           (qexists_tac `V` >> fs[le_padded_control_def])) >>
         rpt strip_tac >> first_x_assum irule >>
         gvs[decode_invoke_def, AllCaseEqs()] >> simp[]) >>
      irule le_padded_invoke_step >> simp[]) >>
  disj2_tac >> simp[step_inst_def] >>
  irule le_padded_noncall_step >> simp[]
QED

Theorem le_step_result_normalize_idx:
  exec_result_map (\u. u with vs_inst_idx := 0)
    (step_inst fuel C i (s with vs_inst_idx := n)) =
  exec_result_map (\u. u with vs_inst_idx := 0) (step_inst fuel C i s)
Proof
  Cases_on `i.inst_opcode = INVOKE`
  >- (simp[invoke_step_inst_idx_OK_only] >>
      Cases_on `step_inst fuel C i s` >> simp[exec_result_map_def]) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (simp[step_inst_def, terminator_step_inst_base_idx_norm0]) >>
  simp[step_inst_idx_indep] >>
  Cases_on `step_inst fuel C i s` >> simp[exec_result_map_def]
QED

Theorem le_padded_lift_normalize_idx:
  lift_result
    (\s t. le_padded_control V (s with vs_inst_idx := 0) (t with vs_inst_idx := 0))
    (padded_exec_equiv term_vars) (padded_exec_equiv abort_vars)
    (exec_result_map (\s. s with vs_inst_idx := 0) r)
    (exec_result_map (\s. s with vs_inst_idx := 0) q) =
  lift_result
    (\s t. le_padded_control V (s with vs_inst_idx := 0) (t with vs_inst_idx := 0))
    (padded_exec_equiv term_vars) (padded_exec_equiv abort_vars) r q
Proof
  Cases_on `r` >> Cases_on `q` >>
  simp[lift_result_def, exec_result_map_def, padded_exec_equiv_def,
       lookup_var_def, read_memory_def, execution_frame_def]
QED

Theorem le_padded_invoke_step_between:
  le_padded_control V (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  i.inst_opcode = INVOKE /\
  (!name ops. decode_invoke i = SOME (name,ops) ==>
    eval_operands ops s = eval_operands ops t) /\
  (!name. lookup_function name C.ctx_functions = NONE ==>
    lookup_function name C'.ctx_functions = NONE) /\
  (!name ops f. decode_invoke i = SOME (name,ops) /\
    lookup_function name C.ctx_functions = SOME f ==>
    ?g. lookup_function name C'.ctx_functions = SOME g /\
        fn_entry_label f = fn_entry_label g /\
        !args c d. eval_operands ops s = SOME args /\
          setup_callee f args s = SOME c /\ setup_callee g args t = SOME d /\
          le_padded_control {} c d ==>
          lift_result (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
            (padded_exec_equiv UNIV)
            (run_blocks fuel C f c) (run_blocks fuel C' g d)) ==>
  lift_result (\u v. le_padded_control V (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv UNIV) (padded_exec_equiv UNIV)
    (step_inst fuel C i s) (step_inst fuel C' i t)
Proof
  strip_tac >>
  `!f args z. setup_callee f args (z with vs_inst_idx := 0) = setup_callee f args z` by
    simp[setup_callee_def] >>
  mp_tac (Q.INST [`s` |-> `s with vs_inst_idx := 0`,
    `t` |-> `t with vs_inst_idx := 0`] le_padded_invoke_step_between_at_index) >>
  impl_tac >- (simp[eval_ops_inst_idx] >> metis_tac[]) >>
  `!r q. lift_result (le_padded_control V) (padded_exec_equiv UNIV) (padded_exec_equiv UNIV) r q ==>
    lift_result (\u v. le_padded_control V (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
      (padded_exec_equiv UNIV) (padded_exec_equiv UNIV) r q` by
    (Cases >> Cases >> simp[lift_result_def,le_padded_control_idx]) >>
  disch_then (fn th => qpat_x_assum `!r q. _` (mp_tac o (fn rule => MATCH_MP rule th))) >>
  once_rewrite_tac[GSYM le_padded_lift_normalize_idx] >>
  simp[le_step_result_normalize_idx]
QED

Theorem le_step_error_normalize_idx:
  (step_inst fuel C i (s with vs_inst_idx := n) = Error e) =
  (step_inst fuel C i s = Error e)
Proof
  mp_tac le_step_result_normalize_idx >>
  Cases_on `step_inst fuel C i (s with vs_inst_idx := n)` >>
  Cases_on `step_inst fuel C i s` >> simp[exec_result_map_def]
QED

Theorem le_padded_source_step_normalized:
  le_padded_control V (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v s = lookup_var v t) /\
  i.inst_opcode <> MEMTOP /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (?e. step_inst fuel C i s = Error e) \/
  lift_result
    (\u v. le_padded_control V (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i s) (step_inst fuel C i t)
Proof
  strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==>
    lookup_var v (s with vs_inst_idx := 0) =
    lookup_var v (t with vs_inst_idx := 0)` by fs[lookup_var_def] >>
  `lift_result
    (\u v. le_padded_control V (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i (s with vs_inst_idx := 0))
    (step_inst fuel C i (t with vs_inst_idx := 0)) =
   lift_result
    (\u v. le_padded_control V (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i s) (step_inst fuel C i t)` by
    (once_rewrite_tac[GSYM le_padded_lift_normalize_idx] >>
     pure_rewrite_tac[le_step_result_normalize_idx] >>
     simp[le_padded_lift_normalize_idx]) >>
  drule_all le_padded_source_step >>
  disch_then (qspec_then `fuel` mp_tac) >>
  simp[le_step_error_normalize_idx] >> strip_tac >- simp[] >>
  disj2_tac >> first_x_assum (SUBST1_TAC o GSYM) >>
  Cases_on `step_inst fuel C i (s with vs_inst_idx := 0)` >>
  Cases_on `step_inst fuel C i (t with vs_inst_idx := 0)` >>
  fs[lift_result_def] >> metis_tac[le_padded_control_idx]
QED

Theorem le_padded_same_step_normalized:
  le_padded_control V (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v s = lookup_var v t) /\
  i.inst_opcode <> MEMTOP /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  lift_result
    (\u v. le_padded_control V (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv V) (padded_exec_equiv V)
    (step_inst fuel C i s) (step_inst fuel C i t)
Proof
  strip_tac >>
  drule_all le_padded_source_step_normalized >>
  disch_then (qspec_then `fuel` strip_assume_tac)
  >- (`le_padded_control V (t with vs_inst_idx := 0) (s with vs_inst_idx := 0)` by
        fs[le_padded_control_def, padded_exec_equiv_sym] >>
      `!v. MEM (Var v) i.inst_operands ==> lookup_var v t = lookup_var v s` by
        metis_tac[] >>
      mp_tac (Q.INST [`s` |-> `t`, `t` |-> `s`] le_padded_source_step_normalized) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_assum `step_inst fuel C i s = Error e`
        (fn th => pure_rewrite_tac [th]) >>
      Cases_on `step_inst fuel C i t` >> REWRITE_TAC [lift_result_def] >>
      simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem le_padded_control_normalized:
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) <=>
    padded_exec_equiv G s t /\ s.vs_current_bb = t.vs_current_bb /\
    s.vs_prev_bb = t.vs_prev_bb
Proof
  simp[le_padded_control_def, padded_exec_equiv_def, lookup_var_def,
       read_memory_def, execution_frame_def]
QED
