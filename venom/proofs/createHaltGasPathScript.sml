Theory createHaltGasPath
Ancestors
  venomExecProofs venomExecSemantics venomState venomCallOracleDefs gasOracleReplay
  stateEquiv instIdxIndep gasCount venomInst venomEffects list rich_list relation
  pair option words arithmetic createHaltDefs createHaltRunPin

Theorem block_step_continue_inst_idx:
  block_step bb a = (OK u, F) ==> u.vs_inst_idx = a.vs_inst_idx + 1
Proof
  rewrite_tac[GSYM ADD1] >> MATCH_ACCEPT_TAC block_step_increments_idx
QED

Overload result_error[local] =
  ``\(r:exec_result). case r of Error e => SOME e | _ => NONE``

val error_case_ss = pure_ss ++ boolSimps.BOOL_ss ++ rewrites
  [list_case_def, pair_case_thm, pairTheory.UNCURRY, pairTheory.FST,
   pairTheory.SND, option_case_def, operand_case_def, exec_result_case_def,
   venom_state_accfupds, combinTheory.K_THM, combinTheory.o_DEF, LET_THM,
   gas_eval_operand, gas_eval_operands];

val error_projection_rewrites =
  map (BETA_RULE o ISPEC ``result_error``)
    (COND_RAND :: map TypeBase.case_rand_of [``:'a list``, ``:'a option``, ``:'a # 'b``, ``:operand``]);

fun error_cases facts =
  asm_simp_tac (error_case_ss ++ rewrites (error_projection_rewrites @ facts)) [];

Triviality primitive_result_error:
  (!f inst s gs. result_error (exec_pure1 f inst (s with vs_gas_readings := gs)) =
    result_error (exec_pure1 f inst s)) /\
  (!f inst s gs. result_error (exec_pure2 f inst (s with vs_gas_readings := gs)) =
    result_error (exec_pure2 f inst s)) /\
  (!f inst s gs. result_error (exec_pure3 f inst (s with vs_gas_readings := gs)) =
    result_error (exec_pure3 f inst s)) /\
  (!f inst s gs. result_error (exec_read0 f inst (s with vs_gas_readings := gs)) =
    result_error (exec_read0 f inst s)) /\
  (!f g inst s gs. result_error (exec_read1 f inst (s with vs_gas_readings := gs)) =
    result_error (exec_read1 g inst s)) /\
  (!f inst s gs. result_error (exec_write2 f inst (s with vs_gas_readings := gs)) =
    result_error (exec_write2 f inst s))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >>
  error_cases [exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read0_def,
               exec_read1_def, exec_write2_def]
QED

val base_opcode_clauses =
  map (fn th => (rhs (fst (dest_imp (snd (strip_forall (concl th))))), th))
    (CONJUNCTS step_inst_base_opcode_eqs);

fun rewrite_base_opcode th =
  let val (_, clause) = valOf (List.find (fn (op_term, _) =>
          aconv op_term (rhs (concl th))) base_opcode_clauses)
  in PURE_ONCE_REWRITE_TAC [MATCH_MP clause th] end;

Triviality non_gas_result_error:
  inst.inst_opcode <> GAS ==>
  result_error (step_inst_base inst (s with vs_gas_readings := gs)) =
  result_error (step_inst_base inst s)
Proof
  BETA_TAC >> strip_tac >> Cases_on `inst.inst_opcode` >> gvs[] >>
  qpat_assum `inst.inst_opcode = _` rewrite_base_opcode >>
  error_cases (CONJUNCTS (BETA_RULE primitive_result_error) @
    [exec_ext_call_def, exec_delegatecall_def, exec_create_def, exec_alloca_def])
QED

Triviality base_step_gas_append:
  (inst.inst_opcode = GAS ==> s.vs_gas_readings <> []) ==>
  step_inst_base inst (s with vs_gas_readings := s.vs_gas_readings ++ pad) =
  exec_result_map (\u. u with vs_gas_readings := u.vs_gas_readings ++ pad)
    (step_inst_base inst s)
Proof
  strip_tac >> Cases_on `inst.inst_opcode = GAS`
  >- (qpat_assum `inst.inst_opcode = GAS` rewrite_base_opcode >>
      Cases_on `s.vs_gas_readings` >> fs[exec_gas_def] >>
      Cases_on `inst.inst_outputs` >> simp[exec_result_map_def] >>
      rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >>
      simp[exec_result_map_def, update_var_def, venom_state_fupdcanon, venom_state_fupdfupds]) >>
  mp_tac gas_base_non_gas >>
  impl_tac >- first_assum ACCEPT_TAC >>
  rewrite_tac[gas_replay_at_def, gas_prefix_zero, APPEND, DROP_0] >>
  disch_then (qspec_then `s.vs_gas_readings ++ pad` mp_tac) >>
  mp_tac (Q.INST [`gs` |-> `s.vs_gas_readings ++ pad`] non_gas_result_error) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  BETA_TAC >>
  Cases_on `step_inst_base inst s` >>
  Cases_on `step_inst_base inst (s with vs_gas_readings := s.vs_gas_readings ++ pad)` >>
  simp[lift_result_def, exec_result_map_def] >> metis_tac[]
QED

Theorem block_step_gas_readings_append:
  (!i. get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode = GAS ==>
       s.vs_gas_readings <> []) ==>
  block_step bb (s with vs_gas_readings := s.vs_gas_readings ++ pad) =
  case block_step bb s of
    (OK u, b) => (OK (u with vs_gas_readings := u.vs_gas_readings ++ pad), b)
  | (Halt u, b) => (Halt (u with vs_gas_readings := u.vs_gas_readings ++ pad), b)
  | (Abort a u, b) => (Abort a (u with vs_gas_readings := u.vs_gas_readings ++ pad), b)
  | (IntRet v u, b) => (IntRet v (u with vs_gas_readings := u.vs_gas_readings ++ pad), b)
  | (Error e, b) => (Error e, b)
Proof
  strip_tac >> simp[block_step_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `i.inst_opcode = GAS ==> s.vs_gas_readings <> []` by metis_tac[] >>
  drule_then (fn th => PURE_REWRITE_TAC[th]) base_step_gas_append >>
  Cases_on `step_inst_base i s` >> simp[exec_result_map_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[next_inst_def, venom_state_fupdcanon]
QED

Triviality block_step_continue_gas:
  get_instruction bb s.vs_inst_idx = SOME i /\ block_step bb s = (OK u,F) ==>
  u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings
Proof
  simp[block_step_def] >> strip_tac >>
  Cases_on `step_inst_base i s` >> fs[] >>
  Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
  mp_tac (Q.INST [`inst` |-> `i`] gas_count_base) >>
  simp[gas_count_suffix_def, next_inst_def]
QED

Overload gas_count_between[local] =
  ``\bb s j. LENGTH (FILTER (\i. i.inst_opcode = GAS)
               (TAKE (j - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions)))``

Triviality gas_count_advance:
  get_instruction bb s.vs_inst_idx = SOME i /\
  u.vs_inst_idx = s.vs_inst_idx + 1 /\ s.vs_inst_idx < j ==>
  gas_count_between bb s j =
  gas_count_between bb u j + (if i.inst_opcode = GAS then 1 else 0)
Proof
  strip_tac >> BETA_TAC >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP u.vs_inst_idx bb.bb_instructions` by
    (qpat_x_assum `get_instruction _ _ = _` mp_tac >>
     simp[get_instruction_def, AllCaseEqs(), DROP_CONS_EL, ADD1]) >>
  `j - s.vs_inst_idx = SUC (j - u.vs_inst_idx)` by decide_tac >>
  qpat_assum `j - s.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC[th]) >>
  qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC[th]) >>
  Cases_on `i.inst_opcode = GAS` >> pop_assum (fn th => simp_tac (srw_ss()) [th, ADD1])
QED

Theorem window_path_gas_count:
  RTC (\a b.
        (?i u. get_instruction bb a.vs_inst_idx = SOME i /\
          ((MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
            (!e c. block_step bb a <> (Error e,c)) /\ b = next_inst a) \/
           (~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
            block_step bb a = (OK u,F) /\
            (b = u \/
             ?out w. Eff_MEMORY IN read_effects i.inst_opcode /\ ~(M : ir_function -> instruction -> venom_state -> bool) fn i a /\
                     i.inst_outputs = [out] /\ b = update_var out w u)))) /\
        !i. get_instruction bb a.vs_inst_idx = SOME i /\ i.inst_opcode = GAS ==>
            a.vs_gas_readings <> []) s u ==>
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (u.vs_inst_idx - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions))) <=
  LENGTH s.vs_gas_readings
Proof
  qho_match_abbrev_tac `RTC path s u ==> _` >>
  `!a b. RTC path a b ==>
    a.vs_inst_idx <= b.vs_inst_idx /\ gas_count_between bb a b.vs_inst_idx <= LENGTH a.vs_gas_readings`
    suffices_by (disch_then (qspecl_then [`s`,`u`] mp_tac) >> BETA_TAC >> metis_tac[]) >>
  ho_match_mp_tac RTC_INDUCT >> BETA_TAC >> conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  rename1 `path x y` >> rename1 `y.vs_inst_idx <= z.vs_inst_idx` >>
  `?i. get_instruction bb x.vs_inst_idx = SOME i /\
       y.vs_inst_idx = x.vs_inst_idx + 1 /\
       (i.inst_opcode = GAS ==> x.vs_gas_readings <> []) /\
       y.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) x.vs_gas_readings` by
    (qpat_x_assum `path x y` mp_tac >> simp[Abbr `path`] >>
     disch_then (CONJUNCTS_THEN2 (qx_choosel_then [`i`,`u`] strip_assume_tac) assume_tac) >>
     qexists_tac `i` >>
     fs[MEM, next_inst_def, ADD1, update_var_inst_idx] >>
     (conj_tac >- metis_tac[block_step_continue_inst_idx]) >>
     metis_tac[block_step_continue_gas]) >>
  conj_tac >- decide_tac >>
  `x.vs_inst_idx < z.vs_inst_idx` by decide_tac >>
  drule_all gas_count_advance >> BETA_TAC >> disch_then SUBST1_TAC >>
  Cases_on `i.inst_opcode = GAS` >> fs[LENGTH_DROP]
  >- (`0 < LENGTH x.vs_gas_readings` by (Cases_on `x.vs_gas_readings` >> fs[]) >> decide_tac) >>
  decide_tac
QED

Overload append_readings[local] =
  ``\pad (s:venom_state). s with vs_gas_readings := s.vs_gas_readings ++ pad``

Theorem create_halt_run_unpad:
  (!f i u. (M : ir_function -> instruction -> venom_state -> bool) f i
     (u with vs_gas_readings := u.vs_gas_readings ++ pad) <=> M f i u) /\
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (j - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions))) <=
    LENGTH s.vs_gas_readings /\
  create_halt_run M fn bb j tv (s with vs_gas_readings := s.vs_gas_readings ++ pad) ==>
  create_halt_run M fn bb j tv s
Proof
  qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  `s.vs_inst_idx <= j` by
    (drule_then (mp_tac o SIMP_RULE (srw_ss()) []) createHaltRunTheory.create_halt_run_index_le >> simp[]) >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qpat_x_assum `create_halt_run M _ _ _ _ _`
        (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `i.inst_opcode = GAS ==> s.vs_gas_readings <> []` by
    (strip_tac >> strip_tac >>
     Cases_on `s.vs_inst_idx = j`
     >- (qpat_x_assum `create_halt_run M _ _ _ _ _`
           (mp_tac o ONCE_REWRITE_RULE[create_halt_run_def]) >> gvs[]) >>
     `s.vs_inst_idx < j` by decide_tac >>
     mp_tac (Q.INST [`u` |-> `next_inst s`] gas_count_advance) >>
     BETA_TAC >> simp[next_inst_def, ADD1] >>
     qpat_x_assum `LENGTH (FILTER _ (TAKE _ _)) <= _` mp_tac >>
     PURE_REWRITE_TAC [ASSUME ``s.vs_gas_readings = []``, LENGTH] >> decide_tac) >>
  `!u ts. u.vs_inst_idx = s.vs_inst_idx + 1 /\
     u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
     s.vs_inst_idx < j /\ create_halt_run M fn bb j ts (append_readings pad u) ==>
     create_halt_run M fn bb j ts u` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!y:num. _` (qspec_then `u.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `u` mp_tac) >>
     impl_tac >- REFL_TAC >>
     disch_then (qspec_then `ts` mp_tac) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         drule_all gas_count_advance >> BETA_TAC >>
         qpat_x_assum `LENGTH (FILTER _ (TAKE (j - s.vs_inst_idx) _)) <= _` mp_tac >>
         Cases_on `i.inst_opcode = GAS` >> fs[LENGTH_DROP] >> decide_tac) >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  `!z. M fn i (append_readings pad z) <=> M fn i z` by metis_tac[] >>
  `block_step bb (append_readings pad s) =
    case block_step bb s of
      (OK u,b) => (OK (append_readings pad u),b)
    | (Halt u,b) => (Halt (append_readings pad u),b)
    | (Abort a u,b) => (Abort a (append_readings pad u),b)
    | (IntRet ret u,b) => (IntRet ret (append_readings pad u),b)
    | (Error e,b) => (Error e,b)` by
    (BETA_TAC >> irule block_step_gas_readings_append >> simp[]) >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  qpat_x_assum `create_halt_run M _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE[create_halt_run_def]) >>
  BETA_TAC >> simp[] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,done)` >>
  Cases_on `res` >>
  simp_tac bool_ss [pair_case_thm, exec_result_case_def, exec_result_distinct] >>
  Cases_on `s.vs_inst_idx = j` >> simp[] >>
  `s.vs_inst_idx < j` by decide_tac >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE` >> fs[]
  >>~- ([`create_halt_run M fn bb j tv (next_inst s)`],
    strip_tac >>
    qpat_assum `!u ts. _` (qspecl_then [`next_inst s`,`tv`] mp_tac) >>
    fs[next_inst_def, venom_state_fupdcanon, MEM, ADD1]) >>
  rename1 `block_step bb s = (OK u,done)` >>
  Cases_on `done` >> simp[] >>
  drule_then assume_tac block_step_continue_inst_idx >>
  drule_all_then assume_tac block_step_continue_gas >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2`
  >- (simp[] >> rpt strip_tac >> metis_tac[]) >>
  simp[] >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> simp[]
  >- (Cases_on `i.inst_outputs` >> simp[] >>
      rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> simp[] >>
      rpt strip_tac >>
      qpat_assum `!u ts. _` (qspecl_then [`update_var out w u`,`out INSERT tv`] mp_tac) >>
      fs[update_var_def, venom_state_fupdcanon]) >>
  rpt strip_tac >> metis_tac[]
QED
