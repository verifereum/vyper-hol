Theory decodeReachabilityTrial
Ancestors
  ptrDiscipline decodeAbortDefs venomInst venomState venomExecSemantics
  contextCodegenRel list arithmetic

Theorem pure_decode_run_append[local]:
  !code st tail. pure_decode_run code st ==> pure_decode_run (code ++ tail) st
Proof
  Induct >> simp[Once pure_decode_run_def] >>
  rpt gen_tac >> simp[Once pure_decode_run_def] >>
  simp[Once pure_decode_run_def] >> metis_tac[]
QED

Theorem pure_decode_head[local]:
  pure_decode_run (inst::rest) s ==>
  pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT
Proof
  simp[Once pure_decode_run_def, decode_fault_at_def] >> metis_tac[]
QED

val pure_opcode_rules = [pure_decode_opcode_def, operand_only_opcode_def];

Theorem pure_run_is_prefix[local]:
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  decode_abort_prefix_at bb s
Proof
  strip_tac >>
  simp[decode_abort_prefix_at_def] >>
  CCONTR_TAC >> gvs[] >>
  drule rich_listTheory.DROP_EL_CONS >> strip_tac >>
  gvs[] >> drule pure_decode_head >> simp pure_opcode_rules >> metis_tac[]
QED

Theorem decode_fault_step[local]:
  decode_fault_at inst s ==>
  step_inst_base inst s =
    Abort Revert_abort (revert_state (set_returndata [] s))
Proof
  rw[decode_fault_at_def, step_inst_base_def] >> gvs[]
QED

Theorem decode_op_control[local]:
  pure_decode_opcode op \/ MEM op [ASSERT; MLOAD; ILOAD; SHA3] ==>
  ~is_terminator op /\ op <> INVOKE
Proof
  Cases_on `op` >> simp (is_terminator_def::pure_opcode_rules)
QED

val base_step_rules = CONJUNCTS step_inst_base_opcode_eqs;

fun rewrite_base_step opcode_eq =
  let
    val opcode = rhs (concl opcode_eq)
    val rule = valOf (List.find
      (fn thm => aconv (rand (lhand (concl (SPEC_ALL thm)))) opcode)
      base_step_rules)
  in
    PURE_ONCE_REWRITE_TAC [MATCH_MP rule opcode_eq]
  end;

Theorem decode_pure_ok_block[local]:
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  step_inst_base inst s = OK t ==>
  t.vs_current_bb = s.vs_current_bb
Proof
  Cases_on `inst.inst_opcode` >> fs pure_opcode_rules >>
  qpat_assum `inst.inst_opcode = _` rewrite_base_step >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def, update_var_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
QED

Theorem decode_read_ok_binding[local]:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  step_inst_base inst s = OK t ==>
  t.vs_current_bb = s.vs_current_bb /\ ?v. update_var out v t = t
Proof
  simp[] >> strip_tac >> gvs[] >>
  qpat_x_assum `step_inst_base inst s = OK t` mp_tac >>
  qpat_assum `inst.inst_opcode = _` rewrite_base_step >>
  gvs[exec_read1_def, update_var_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[finite_mapTheory.FUPDATE_EQ]
QED

Theorem decode_read_next[local]:
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = inst /\ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  decode_abort_prefix_at bb s ==>
  ?t. step_inst_base inst s = OK t /\ t.vs_current_bb = s.vs_current_bb /\
      decode_abort_prefix_at bb (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `?m stepped out.
      step_inst_base inst s = OK stepped /\ inst.inst_outputs = [out] /\
      !v. pure_decode_run
            (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
            (update_var out v stepped with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_x_assum `decode_abort_prefix_at _ _` mp_tac >>
     fs[decode_abort_prefix_at_def] >> metis_tac[]) >>
  drule_all decode_read_ok_binding >> strip_tac >>
  qpat_x_assum `!v. pure_decode_run _ _` (qspec_then `v` assume_tac) >>
  rename1 `step_inst_base inst s = OK stepped` >>
  `pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (stepped with vs_inst_idx := SUC s.vs_inst_idx)` by
    (fs[] >> metis_tac[pure_decode_run_append, listTheory.TAKE_DROP]) >>
  qexists_tac `stepped` >> simp[] >>
  irule pure_run_is_prefix >> simp[]
QED

Theorem decode_pure_next[local]:
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = inst /\ ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  decode_abort_prefix_at bb s ==>
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (decode_fault_at inst s \/
   ?t. step_inst_base inst s = OK t /\ t.vs_current_bb = s.vs_current_bb /\
       decode_abort_prefix_at bb (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  drule rich_listTheory.DROP_EL_CONS >> strip_tac >>
  `pure_decode_run (inst::DROP (s.vs_inst_idx + 1) bb.bb_instructions) s` by
    (qpat_x_assum `decode_abort_prefix_at _ _` mp_tac >>
     fs[decode_abort_prefix_at_def]) >>
  conj_tac >- metis_tac[pure_decode_head] >>
  qpat_x_assum `pure_decode_run (_::_) _` mp_tac >>
  simp[Once pure_decode_run_def] >> strip_tac >> simp[] >>
  disj2_tac >>
  (conj_tac >- metis_tac[decode_pure_ok_block] >>
   irule pure_run_is_prefix >> fs[ADD1])
QED

Definition unique_decode_prefix_def[local]:
  unique_decode_prefix fn s <=>
    in_decode_abort_prefix fn s /\
    !bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
         lookup_block s.vs_current_bb fn.fn_blocks = SOME bb
End

Theorem decode_stop_unique_prefix[local]:
  decode_stop G tn fn s ==> unique_decode_prefix fn s
Proof
  simp[decode_stop_def, unique_decode_prefix_def]
QED

Theorem decode_prefix_control[local]:
  active_inst fn inst s /\ unique_decode_prefix fn s ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  (!fuel ctx ret t. step_inst fuel ctx inst s <> IntRet ret t) /\
  (!fuel ctx t. step_inst fuel ctx inst s = OK t ==>
    t.vs_current_bb = s.vs_current_bb /\
    unique_decode_prefix fn (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  qpat_x_assum `unique_decode_prefix _ _`
    (strip_assume_tac o REWRITE_RULE [unique_decode_prefix_def]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst /\ decode_abort_prefix_at bb s` by
    (fs[active_inst_def, in_decode_abort_prefix_def] >>
     first_x_assum drule_all >> simp[] >> strip_tac >> gvs[]) >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (drule_all decode_read_next >> strip_tac >>
      `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
        (irule decode_op_control >> fs[]) >>
      simp[step_inst_non_invoke, unique_decode_prefix_def, in_decode_abort_prefix_def] >>
      metis_tac[optionTheory.SOME_11]) >>
  drule_all decode_pure_next >> strip_tac >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    (irule decode_op_control >> fs[]) >>
  gvs[step_inst_non_invoke, unique_decode_prefix_def, in_decode_abort_prefix_def] >>
  imp_res_tac decode_fault_step >> simp[] >> metis_tac[optionTheory.SOME_11]
QED

val [while_entry, while_next, while_block, while_call, while_ret] =
  map (BETA_RULE o Q.SPEC `\G tn fn (inst:instruction) s. ~decode_stop G tn fn s`)
    (CONJUNCTS frame_reachable_while_rules);

Theorem reachable_while_outside_unique_prefix[local]:
  !vs ctx stk PG G tn fn inst s.
    frame_reachable vs ctx stk PG G tn fn inst s ==>
    ~unique_decode_prefix fn s ==>
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs ctx stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt strip_tac
  >- metis_tac[while_entry]
  >- metis_tac[while_next, decode_prefix_control, decode_stop_unique_prefix]
  >- metis_tac[while_block, decode_prefix_control, decode_stop_unique_prefix]
  >- metis_tac[while_call, decode_prefix_control, decode_stop_unique_prefix]
  >> metis_tac[while_ret, decode_prefix_control, decode_stop_unique_prefix]
QED

Theorem frame_reachable_before_decode_stop:
  !vs ctx stk PG G tn fn inst s.
    frame_reachable vs ctx stk PG G tn fn inst s ==>
    ~in_decode_abort_prefix fn s ==>
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs ctx stk PG G tn fn inst s
Proof
  metis_tac[reachable_while_outside_unique_prefix, unique_decode_prefix_def]
QED
