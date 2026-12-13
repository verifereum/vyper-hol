(* Primitive CFG-split execution: operand agreement is distinct from
   agreement on addresses used for dynamic control. *)
Theory o2CfgNormPrimitive
Ancestors
  o2CfgNormShape o2CfgNormCallOracle o2DataLayout o1PassLift cfgNormSupplySim cfgNormDjump
  cfgTransform venomExecSemantics venomExecProps venomInstProps venomState
  passSimulationDefs opcodeClass simplifyCfgReferences
  venomInst venomWf venomCallOracleDefs stateFrame stateEquiv
  finite_map list rich_list pair option
Libs
  stepInstBaseLib

Theorem o2_eval_operand_agree:
  supply_state_agree fn s (t with vs_labels := s.vs_labels) /\
  (!v. op = Var v ==> MEM v (irSupply$fn_ir_vars fn)) /\
  (!l. op = Label l ==> FLOOKUP s.vs_labels l = FLOOKUP t.vs_labels l) ==>
  eval_operand op s = eval_operand op t
Proof
  Cases_on `op` >> simp[eval_operand_def] >> rpt strip_tac >>
  drule_all supply_state_agree_lookup >> simp[lookup_var_def]
QED

Theorem o2_plain_value_operands[local]:
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP ==>
  inst_value_operands i = i.inst_operands
Proof
  Cases_on `i.inst_opcode` >> simp[inst_value_operands_def]
QED

Theorem o2_subst_label_list_fixed[local]:
  !ops. ~MEM (Label old) ops ==> MAP (subst_label_op old new) ops = ops
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[subst_label_op_def]
QED

Theorem o2_plain_inst_image:
  supply_inst_image pred old new repls i j /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP /\
  ~MEM (Label old) (inst_value_operands i) ==> j = i
Proof
  strip_tac >> drule_all o2_plain_value_operands >> strip_tac >>
  gvs[supply_inst_image_def, subst_label_inst_def, o2_subst_label_list_fixed]
QED

Theorem o2_pack_dret_labels[local]:
  !pairs cursor s m.
    pack_dret_dynamic cursor pairs (s with vs_labels := m) =
    (let (ps,c,t) = pack_dret_dynamic cursor pairs s in
       (ps,c,t with vs_labels := m))
Proof
  Induct >> simp[pack_dret_dynamic_def] >>
  qx_gen_tac `p` >> PairCases_on `p` >> rpt gen_tac >>
  simp[Once pack_dret_dynamic_def, SimpLHS] >>
  `!dst src sz z. mcopy dst src sz (z with vs_labels := m) =
                   mcopy dst src sz z with vs_labels := m` by
    simp[mcopy_def, write_memory_with_expansion_def] >>
  simp[] >> simp[Once pack_dret_dynamic_def, SimpRHS] >>
  qmatch_goalsub_rename_tac `pack_dret_dynamic next pairs z` >>
  Cases_on `pack_dret_dynamic next pairs z` >>
  rename1 `pack_dret_dynamic next pairs z = (ps,r)` >>
  PairCases_on `r` >> simp[]
QED

val o2_case_ss = pure_ss ++ boolSimps.BOOL_ss ++ rewrites
  [venom_state_accfupds, venom_state_fupdcanon, venom_state_fupdfupds,
   list_case_def, pair_case_thm, option_case_def, operand_case_def, LET_THM,
   FST, SND, pairTheory.UNCURRY, MEM, DISJ_IMP_THM, FORALL_AND_THM,
   combinTheory.K_THM, result_with_labels_def];

val o2_effect_ss = o2_case_ss ++ rewrites
  [update_var_def, write_memory_with_expansion_def, halt_state_def,
   revert_state_def, set_returndata_def, mstore_def, mstore8_def, istore_def,
   sstore_def, tstore_def, mcopy_def, mload_def, sload_def, tload_def,
   read_memory_def, contract_storage_def, contract_transient_def];

fun o2_cases_tac ss =
  asm_simp_tac ss [] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> full_simp_tac ss [] >> asm_simp_tac ss []);

val o2_simple_ss = o2_effect_ss ++ rewrites
  [exec_pure1_def, exec_pure2_def, exec_pure3_def,
   exec_read0_def, exec_gas_def, exec_read1_def, exec_write2_def,
   exec_alloca_def];

val o2_external_ss = o2_effect_ss ++ rewrites
  [exec_ext_call_def, exec_delegatecall_def, exec_create_def,
   venom_call_request_def, consume_call_outcome_eq,
   venom_create_request_def, consume_create_outcome_eq];

val o2_eval_agree_assumption =
  `eval_operands i.inst_operands (s with vs_labels := m) =
     eval_operands i.inst_operands s` by (irule eval_operands_agree >> simp[]);

Theorem o2_log_eval_labels[local]:
  2 <= LENGTH xs /\
  (!op. MEM op xs ==> eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  eval_operand (EL 0 (REVERSE xs)) (s with vs_labels := m) =
    eval_operand (EL 0 (REVERSE xs)) s /\
  eval_operand (EL 1 (REVERSE xs)) (s with vs_labels := m) =
    eval_operand (EL 1 (REVERSE xs)) s /\
  eval_operands (DROP 2 (REVERSE xs)) (s with vs_labels := m) =
    eval_operands (DROP 2 (REVERSE xs)) s
Proof
  strip_tac >>
  `!op. MEM op (REVERSE xs) ==>
     eval_operand op (s with vs_labels := m) = eval_operand op s` by simp[] >>
  rpt conj_tac
  >- (first_x_assum irule >> irule EL_MEM >> simp[])
  >- (first_x_assum irule >> irule EL_MEM >> simp[]) >>
  irule eval_operands_agree >> metis_tac[MEM_DROP_IMP]
QED

Theorem o2_exec_pure2_labels[local]:
  (!op. MEM op i.inst_operands ==>
        eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  exec_pure2 f i (s with vs_labels := m) =
  result_with_labels m (exec_pure2 f i s)
Proof
  strip_tac >> o2_cases_tac o2_simple_ss
QED

Theorem o2_exec_pure1_labels[local]:
  (!op. MEM op i.inst_operands ==>
        eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  exec_pure1 f i (s with vs_labels := m) = result_with_labels m (exec_pure1 f i s)
Proof
  strip_tac >> o2_cases_tac o2_simple_ss
QED

Theorem o2_exec_pure3_labels[local]:
  (!op. MEM op i.inst_operands ==>
        eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  exec_pure3 f i (s with vs_labels := m) = result_with_labels m (exec_pure3 f i s)
Proof
  strip_tac >> o2_cases_tac o2_simple_ss
QED

Theorem o2_exec_read0_labels[local]:
  f (s with vs_labels := m) = f s ==>
  exec_read0 f i (s with vs_labels := m) = result_with_labels m (exec_read0 f i s)
Proof
  strip_tac >> o2_cases_tac o2_simple_ss
QED

Theorem o2_exec_read1_labels[local]:
  (!x. f x (s with vs_labels := m) = f x s) /\
  (!op. MEM op i.inst_operands ==>
        eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  exec_read1 f i (s with vs_labels := m) = result_with_labels m (exec_read1 f i s)
Proof
  strip_tac >> o2_cases_tac o2_simple_ss
QED

Theorem o2_exec_write2_labels[local]:
  (!x y. f x y (s with vs_labels := m) = f x y s with vs_labels := m) /\
  (!op. MEM op i.inst_operands ==>
        eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  exec_write2 f i (s with vs_labels := m) = result_with_labels m (exec_write2 f i s)
Proof
  strip_tac >> o2_cases_tac o2_simple_ss
QED

val o2_effect_case = o2_cases_tac o2_case_ss >> asm_simp_tac o2_effect_ss [];

val o2_static_case =
  Cases_on `s.vs_call_ctx.cc_static /\ IS_SOME (eval_operands i.inst_operands s)` >>
  asm_simp_tac o2_effect_ss [];

fun o2_exec_tac (goal as (_,w)) = let
  val head = fst (strip_comb (lhs w))
  val rules =
    [(``exec_pure1``, o2_exec_pure1_labels),
     (``exec_pure2``, o2_exec_pure2_labels),
     (``exec_pure3``, o2_exec_pure3_labels),
     (``exec_read0``, o2_exec_read0_labels),
     (``exec_read1``, o2_exec_read1_labels),
     (``exec_write2``, o2_exec_write2_labels)]
  in
    case List.find (fn (c,_) => same_const c head) rules of
      SOME (_,th) => (irule th >> rpt strip_tac >> asm_simp_tac o2_effect_ss []) goal
    | NONE => ALL_TAC goal
  end;

Theorem o2_step_map_labels[local]:
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP /\
  (!op. MEM op i.inst_operands ==>
        eval_operand op (s with vs_labels := m) = eval_operand op s) ==>
  step_inst_base i (s with vs_labels := m) =
  result_with_labels m (step_inst_base i s)
Proof
  strip_tac >> o2_eval_agree_assumption >>
  Cases_on `i.inst_opcode` >> gvs[] >>
  qpat_assum `i.inst_opcode = _`
    (fn eq => PURE_ONCE_REWRITE_TAC
      [MATCH_MP (stepInstBaseLib.opcode_clause (rhs (concl eq))) eq]) >>
  o2_exec_tac >> asm_simp_tac o2_case_ss []
  >- o2_effect_case (* MCOPY *)
  >- (o2_static_case >> o2_exec_tac) (* SSTORE *)
  >- (o2_static_case >> o2_exec_tac) (* TSTORE *)
  >- o2_effect_case (* ISTORE *)
  >- o2_effect_case (* RET *)
  >- o2_effect_case (* RETURN *)
  >- o2_effect_case (* REVERT *)
  >- asm_simp_tac o2_effect_ss [] (* STOP *)
  >- asm_simp_tac o2_effect_ss [] (* SINK *)
  >- o2_effect_case (* PARAM *)
  >- o2_effect_case (* ASSIGN *)
  >- o2_cases_tac o2_simple_ss (* ALLOCA *)
  >- o2_effect_case (* DALLOCA *)
  >- (o2_cases_tac o2_case_ss >>
      rename1 `pair_dret_words _ = SOME pairs` >>
      simp[o2_pack_dret_labels, result_with_labels_def] >>
      Cases_on `pack_dret_dynamic s.vs_call_entry_fmp pairs s` >>
      rename1 `pack_dret_dynamic _ _ _ = (_,post)` >>
      PairCases_on `post` >> simp[]) (* DRET *)
  >- o2_effect_case (* GETFMP *)
  >- o2_effect_case (* SETFMP *)
  >- o2_effect_case (* RETFMP *)
  >- o2_effect_case (* INITIAL_FMP *)
  >- o2_effect_case (* BUMP *)
  >- o2_effect_case (* FMP_PARAM *)
  >- o2_effect_case (* RETPC_PARAM *)
  >- o2_effect_case (* CALLDATACOPY *)
  >- o2_cases_tac o2_simple_ss (* GAS *)
  >- o2_effect_case (* CODECOPY *)
  >- o2_effect_case (* EXTCODECOPY *)
  >- o2_effect_case (* RETURNDATACOPY *)
  >- o2_effect_case (* SHA3 *)
  >- (o2_cases_tac o2_case_ss >> o2_cases_tac o2_external_ss) (* CALL *)
  >- (o2_cases_tac o2_case_ss >> o2_cases_tac o2_external_ss) (* STATICCALL *)
  >- (o2_cases_tac o2_case_ss >> o2_cases_tac o2_external_ss) (* DELEGATECALL *)
  >- (o2_cases_tac o2_case_ss >> o2_cases_tac o2_external_ss) (* CREATE *)
  >- (o2_cases_tac o2_case_ss >> o2_cases_tac o2_external_ss) (* CREATE2 *)
  >- (o2_static_case >>
      namedCases_on `i.inst_operands` ["", "head rest"] >>
      asm_simp_tac o2_case_ss [] >>
      Cases_on `head` >> asm_simp_tac o2_case_ss [] >>
      rename1 `i.inst_operands = Lit tc :: rest` >>
      Cases_on `LENGTH rest = w2n tc + 2` >> asm_simp_tac o2_case_ss [] >>
      `2 <= LENGTH rest` by decide_tac >>
      `!op. MEM op rest ==>
         eval_operand op (s with vs_labels := m) = eval_operand op s` by simp[] >>
      drule_all o2_log_eval_labels >> strip_tac >> o2_effect_case) (* LOG *)
  >- o2_effect_case (* SELFDESTRUCT *)
  >- asm_simp_tac o2_effect_ss [] (* INVALID *)
  >- o2_effect_case (* ASSERT *)
  >- o2_effect_case (* ASSERT_UNREACHABLE *) >>
  o2_effect_case (* DLOADBYTES *)
QED

Theorem o2_step_base_same_map[local]:
  supply_state_agree fn s t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars fn)) ==>
  lift_result (supply_state_agree fn) (supply_state_agree fn) (supply_state_agree fn)
    (step_inst_base i s) (step_inst_base i t)
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- (drule_all supply_step_terminator >>
      disch_then (qspecl_then [`0`,`ARB`] mp_tac) >>
      simp[step_inst_non_invoke] >>
      Cases_on `step_inst_base i s` >> Cases_on `step_inst_base i t` >>
      simp[lift_result_def]) >>
  drule_all supply_step_nonterm >>
  disch_then (qspecl_then [`0`,`ARB`] mp_tac) >>
  simp[step_inst_non_invoke] >>
  Cases_on `step_inst_base i s` >> Cases_on `step_inst_base i t` >>
  simp[lift_result_def]
QED

Theorem o2_frame_labels[local]:
  execution_frame (s with vs_labels := m) = execution_frame s with vs_labels := m
Proof
  simp[execution_frame_def]
QED

Theorem o2_same_map_result_agree[local]:
  supply_state_agree fn u v ==>
  supply_state_agree fn u (v with vs_labels := u.vs_labels) /\
  execution_frame (v with vs_labels := m) = execution_frame (u with vs_labels := m)
Proof
  simp[supply_state_agree_def, o2_frame_labels, lookup_var_def] >> strip_tac >>
  qpat_assum `execution_frame u = execution_frame v`
    (mp_tac o AP_TERM ``venom_state_vs_labels``) >>
  simp[execution_frame_def] >> strip_tac >> simp[]
QED

Theorem o2_step_base_plain_ok[local]:
  i.inst_opcode <> INVOKE /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP /\
  step_inst_base i s = OK u ==>
  ~is_terminator i.inst_opcode /\
  u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = s.vs_inst_idx /\
  u.vs_prev_bb = s.vs_prev_bb /\ u.vs_labels = s.vs_labels /\
  u.vs_halted = s.vs_halted
Proof
  strip_tac >> `~is_terminator i.inst_opcode` by
    metis_tac[supply_nonjump_terminator_not_ok] >>
  `step_inst 0 ARB i s = OK u` by simp[step_inst_non_invoke] >>
  metis_tac[step_preserves_control_flow, step_preserves_labels, step_preserves_halted]
QED

(* The identical ordinary instruction is obtained at a split with
   o2_plain_inst_image. Errors themselves are deliberately not compared. *)
Theorem o2_relabel_base_step:
  supply_state_agree fn s (t with vs_labels := s.vs_labels) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars fn)) /\
  (!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t) ==>
  (terminates (step_inst_base i s) \/ terminates (step_inst_base i t)) ==>
  o2_cut_result_rel
    (\u v. supply_state_agree fn u (v with vs_labels := u.vs_labels) /\
           u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb /\
           u.vs_inst_idx = s.vs_inst_idx /\ v.vs_inst_idx = t.vs_inst_idx /\
           u.vs_prev_bb = s.vs_prev_bb /\ v.vs_prev_bb = t.vs_prev_bb /\
           u.vs_labels = s.vs_labels /\ v.vs_labels = t.vs_labels /\
           u.vs_halted = s.vs_halted /\ v.vs_halted = t.vs_halted /\
           ~is_terminator i.inst_opcode)
    (step_inst_base i s) (step_inst_base i t)
Proof
  strip_tac >> qabbrev_tac `p = t with vs_labels := s.vs_labels` >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op p` by
    (rpt strip_tac >> irule o2_eval_operand_agree >>
     simp[Abbr `p`] >> metis_tac[]) >>
  `step_inst_base i t = result_with_labels t.vs_labels (step_inst_base i p)` by
    (`t = p with vs_labels := t.vs_labels` by simp[Abbr `p`] >>
     `!op. MEM op i.inst_operands ==>
        eval_operand op (p with vs_labels := t.vs_labels) = eval_operand op p` by
       (rpt strip_tac >> simp[Abbr `p`] >> metis_tac[]) >>
     drule_all o2_step_map_labels >> simp[Abbr `p`]) >>
  `lift_result (supply_state_agree fn) (supply_state_agree fn) (supply_state_agree fn)
    (step_inst_base i s) (step_inst_base i p)` by
    (irule o2_step_base_same_map >> simp[Abbr `p`]) >>
  Cases_on `step_inst_base i s` >> Cases_on `step_inst_base i p` >>
  fs[terminates_def, lift_result_def, o2_cut_result_rel_def, frame_result_rel_def,
     result_with_labels_def]
  >- (imp_res_tac o2_step_base_plain_ok >>
      fs[Abbr `p`] >> metis_tac[o2_same_map_result_agree]) >>
  fs[supply_state_agree_def, execution_frame_def, venom_state_component_equality]
QED

(* These operand shapes keep target names out of operand evaluation. The
   address premise for DJMP is imposed only on its listed targets. *)
Definition o2_jump_operands_def:
  o2_jump_operands move i j s t <=>
    j.inst_opcode = i.inst_opcode /\
    ((i.inst_opcode = JMP /\
      ?l. i.inst_operands = [Label l] /\ j.inst_operands = [Label (move l)]) \/
     (i.inst_opcode = JNZ /\
      ?c d a b. i.inst_operands = [c; Label a; Label b] /\
           j.inst_operands = [d; Label (move a); Label (move b)] /\
           eval_operand c s = eval_operand d t) \/
     (i.inst_opcode = DJMP /\
      ?c d ls. i.inst_operands = c :: MAP Label ls /\
           j.inst_operands = d :: MAP Label (MAP move ls) /\
           eval_operand c s = eval_operand d t /\
           (!l. MEM l ls ==>
             ?a. resolve_label_addr s.vs_labels a = SOME l /\
                 resolve_label_addr t.vs_labels a = SOME (move l))))
End

Theorem o2_djmp_succeeds[local]:
  i.inst_opcode = DJMP /\ terminates (step_inst_base i s) ==>
  ?u. step_inst_base i s = OK u
Proof
  strip_tac >> Cases_on `step_inst_base i s` >> fs[terminates_def]
  >- (drule step_inst_base_halt_opcodes >> simp[])
  >- (drule step_inst_base_abort_opcodes >> simp[]) >>
  drule step_inst_base_intret_opcodes >> simp[]
QED

Theorem o2_jump_operands_step[local]:
  o2_jump_operands move i j s t ==>
  (terminates (step_inst_base i s) \/ terminates (step_inst_base j t)) ==>
  ?l. MEM (Label l) i.inst_operands /\
      step_inst_base i s = OK (jump_to l s) /\
      step_inst_base j t = OK (jump_to (move l) t)
Proof
  simp[o2_jump_operands_def] >> strip_tac >> gvs[]
  >- simp[stepInstBaseLib.opcode_clause ``JMP``]
  >- (simp[stepInstBaseLib.opcode_clause ``JNZ``] >>
      Cases_on `eval_operand d t` >> simp[terminates_def] >>
      rename1 `eval_operand d t = SOME w` >>
      Cases_on `w = 0w` >> simp[] >> metis_tac[]) >>
  disch_tac >>
  `?l. MEM l ls /\ step_inst_base i s = OK (jump_to l s) /\
                  step_inst_base j t = OK (jump_to (move l) t)` suffices_by
    (strip_tac >> qexists_tac `l` >> simp[MEM_MAP]) >>
  irule step_inst_base_djmp_relabel >>
  simp[] >> metis_tac[o2_djmp_succeeds]
QED

Theorem o2_relabel_jump_step:
  supply_state_agree fn s (t with vs_labels := s.vs_labels) /\
  s.vs_current_bb = t.vs_current_bb /\ o2_jump_operands move i j s t ==>
  (terminates (step_inst_base i s) \/ terminates (step_inst_base j t)) ==>
  ?l u v. MEM (Label l) i.inst_operands /\
          step_inst_base i s = OK u /\ step_inst_base j t = OK v /\
          u = jump_to l s /\ v = jump_to (move l) t /\
          u.vs_current_bb = l /\ v.vs_current_bb = move l /\
          u.vs_prev_bb = SOME s.vs_current_bb /\
          v.vs_prev_bb = u.vs_prev_bb /\
          u.vs_inst_idx = 0 /\ v.vs_inst_idx = 0 /\
          u.vs_labels = s.vs_labels /\ v.vs_labels = t.vs_labels /\
          u.vs_halted = s.vs_halted /\ v.vs_halted = t.vs_halted /\
          supply_state_agree fn u (v with vs_labels := u.vs_labels)
Proof
  strip_tac >> drule o2_jump_operands_step >> strip_tac >>
  disch_tac >> first_x_assum (drule_then strip_assume_tac) >>
  qexistsl_tac [`l`, `jump_to l s`, `jump_to (move l) t`] >>
  fs[jump_to_def, supply_state_agree_def, execution_frame_def, lookup_var_def]
QED

Theorem o2_labels_operand_list[local]:
  !ops. EVERY (\op. IS_SOME (get_label op)) ops ==> ?ls. ops = MAP Label ls
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `h` >> simp[get_label_def] >>
  strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  rename1 `ops = MAP Label ls` >> qexists_tac `s::ls` >> simp[]
QED

Theorem o2_subst_label_lbl[local]:
  subst_label_op old new (Label l) = Label (if l = old then new else l)
Proof
  Cases_on `l = old` >> simp[subst_label_op_def]
QED

Theorem o2_jump_inst_alignment:
  inst_wf i /\ MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  j = (if redirect then subst_label_inst old new i else i) /\
  ~MEM (Label old) (inst_value_operands i) /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) /\
  (i.inst_opcode = DJMP ==>
    !l. MEM (Label l) (TL i.inst_operands) ==>
      ?a. resolve_label_addr s.vs_labels a = SOME l /\
          resolve_label_addr t.vs_labels a = SOME
            (if redirect /\ l = old then new else l)) ==>
  o2_jump_operands (\l. if redirect /\ l = old then new else l) i j s t
Proof
  simp[MEM] >> strip_tac >> gvs[inst_wf_def, inst_value_operands_def]
  >- (Cases_on `redirect` >> simp[o2_jump_operands_def, subst_label_inst_def,
                                  o2_subst_label_lbl])
  >- (`subst_label_op old new c = c` by
        (Cases_on `c` >> gvs[subst_label_op_def]) >>
      Cases_on `redirect` >> simp[o2_jump_operands_def, subst_label_inst_def,
                                  o2_subst_label_lbl]) >>
  drule o2_labels_operand_list >> strip_tac >>
  `subst_label_op old new sel = sel` by
    (Cases_on `sel` >> gvs[subst_label_op_def]) >>
  `!l. MEM l ls ==> MEM (Label l) label_ops` by simp[MEM_MAP] >>
  Cases_on `redirect` >>
  simp[o2_jump_operands_def, subst_label_inst_def, MAP_MAP_o, combinTheory.o_DEF,
       o2_subst_label_lbl, MAP_ID] >> metis_tac[]
QED

Overload o2_djmp_preds[local] = ``\fn l.
  set (MAP (\bb. bb.bb_label) (FILTER bb_ends_in_djmp (block_preds fn l)))``

Theorem o2_djmp_list_predecessor[local]:
  wf_function f /\ MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode = DJMP /\ MEM (Label l) i.inst_operands ==>
  bb_ends_in_djmp bb /\ bb.bb_label IN o2_djmp_preds f l
Proof
  strip_tac >> `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  drule_all simplifyCfgStructTheory.bb_well_formed_terminator_last >> strip_tac >>
  `bb_ends_in_djmp bb` by fs[cfgNormDefsTheory.bb_ends_in_djmp_def, bb_well_formed_def] >>
  drule_all bb_terminator_label_successor >> strip_tac >>
  simp[MEM_MAP, MEM_FILTER, block_preds_def] >> metis_tac[]
QED

(* Even though the map move is global to the function, a different DJMP
   predecessor never lists the moved target. The singleton guard supplies
   precisely that link between the layout move and this block's edge move. *)
Theorem o2_split_jump_operands:
  o2_cfg_split_edge P (sr,f) s.vs_labels e (tr,g) t.vs_labels /\
  MEM bb f.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  i = EL k bb.bb_instructions /\
  j = EL k (supply_block_image e.ocs_pred e.ocs_target e.ocs_forward e.ocs_repls bb).bb_instructions /\
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  (!op. MEM op (inst_value_operands i) ==> eval_operand op s = eval_operand op t) ==>
  o2_jump_operands
    (\l. if bb.bb_label = e.ocs_pred.bb_label /\ l = e.ocs_target.bb_label
         then e.ocs_forward.bb_label else l) i j s t
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  `is_terminator i.inst_opcode /\ i.inst_opcode <> PHI` by
    fs[is_terminator_def, MEM] >>
  `j = (if bb.bb_label = e.ocs_pred.bb_label then
          subst_label_inst e.ocs_target.bb_label e.ocs_forward.bb_label i else i)` by
    metis_tac[supply_block_image_body_index] >>
  qpat_x_assum `i = EL k _` kall_tac >>
  qpat_x_assum `j = EL k _` kall_tac >>
  fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >>
  `wf_function f /\ fn_inst_wf f` by fs[supply_norm_inv_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `~MEM (Label e.ocs_target.bb_label) (inst_value_operands i)` by
    (`MEM i (fn_insts f)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
     `MEM e.ocs_target.bb_label (fn_labels f)` by
       (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     fs[o2_cfg_reads_def] >> metis_tac[]) >>
  irule o2_jump_inst_alignment >> fs[] >> rpt strip_tac >>
  `MEM (Label l) i.inst_operands` by gvs[inst_wf_def] >>
  drule_all o2_djmp_list_predecessor >> strip_tac >>
  `l IN o2_cfg_djmp_targets f` by (simp[o2_cfg_djmp_targets_def] >> metis_tac[]) >>
  fs[o2_cfg_maps_def] >> first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `a` >> simp[] >>
  `bb.bb_label = e.ocs_pred.bb_label ==> bb = e.ocs_pred` by
    (fs[wf_function_def, fn_labels_def] >> metis_tac[MEM_lookup_block, SOME_11]) >>
  Cases_on `l = e.ocs_target.bb_label` >>
  Cases_on `bb.bb_label = e.ocs_pred.bb_label` >>
  Cases_on `bb_ends_in_djmp e.ocs_pred` >>
  gvs[o2_cfg_split_relabels_def, relabel_label_def]
QED
