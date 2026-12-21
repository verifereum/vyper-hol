(* Transporting ptrSafeRun's check and fragGasPathPtr's counted paths to a
 * higher lower bound: access_ok lo0 implies access_ok lo for lo0 <= lo,
 * and the remaining lo-dependent conjunct, allocas_from lo, holds along
 * any run that starts with every ALLOCA site and the frontier at or above
 * lo, since new sites are placed at the frontier, which never drops below
 * where it started.  With the check's monotonicity in the dead bytes, a
 * runtime path checked at (D0, 0) is a path at (D, lo).
 *
 * TOP-LEVEL:
 *   ptr_inst_ok_dead_mono, ptr_safe_dead_mono, ptr_safe_run_dead_mono --
 *     ptrSafeRun's check is monotone in the dead bytes
 *   ptr_inst_ok_lower_bound_transport -- one instruction
 *   step_inst_allocas_from, eval_phis_allocas_from, setup_callee_allocas_from
 *     -- allocas_from lo /\ lo <= frontier is kept by the runner's steps
 *   ptr_safe_lower_bound_transport, ptr_safe_run_lower_bound_transport --
 *     the check along a run
 *   gas_path_ptr_lower_bound_transport, gas_path_ptr_zero_to_lo -- counted
 *     paths
 *   gas_path_ptr_from_no_dead -- a path checked with nothing dead holds
 *     under every dead mask
 *)
Theory ptrSafetyTransport
Ancestors
  fragGasPathPtr allocaFrontierBound venomMemProps
  venomExecProofs venomExecSemantics ptrSafeRun ptrDiscipline venomState
  finite_map arithmetic

Theorem ptr_inst_ok_dead_mono:
  !D D' lo fuel ctx fn G tn inst s.
    ptr_inst_ok D lo fuel ctx fn G tn inst s /\
    (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
    (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
    (!i. D.d_imm i SUBSET D'.d_imm i) /\
    (!r. D.d_ret r SUBSET D'.d_ret r) ==>
    ptr_inst_ok D' lo fuel ctx fn G tn inst s
Proof
  rw[ptr_inst_ok_def] >> metis_tac[pred_setTheory.SUBSET_TRANS]
QED

Theorem ptr_safe_dead_mono:
  (!D lo fuel ctx fn PG G tn inst s D'.
     ptr_safe_step retaint D lo fuel ctx fn PG G tn inst s /\
     (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
     (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
     (!i. D.d_imm i SUBSET D'.d_imm i) /\
     (!r. D.d_ret r SUBSET D'.d_ret r) ==>
     ptr_safe_step retaint D' lo fuel ctx fn PG G tn inst s) /\
  (!D lo fuel ctx fn PG G tn bb s D'.
     ptr_safe_block retaint D lo fuel ctx fn PG G tn bb s /\
     (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
     (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
     (!i. D.d_imm i SUBSET D'.d_imm i) /\
     (!r. D.d_ret r SUBSET D'.d_ret r) ==>
     ptr_safe_block retaint D' lo fuel ctx fn PG G tn bb s) /\
  (!D lo fuel ctx fn PG G tn s D'.
     ptr_safe_blocks retaint D lo fuel ctx fn PG G tn s /\
     (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
     (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
     (!i. D.d_imm i SUBSET D'.d_imm i) /\
     (!r. D.d_ret r SUBSET D'.d_ret r) ==>
     ptr_safe_blocks retaint D' lo fuel ctx fn PG G tn s)
Proof
  qspec_tac (`retaint`, `retaint`) >> CONV_TAC (TOP_DEPTH_CONV FORALL_AND_CONV) >>
  ho_match_mp_tac ptr_safe_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >>
      ONCE_REWRITE_TAC [ptr_safe_step_def] >> strip_tac >>
      conj_tac >- (irule ptr_inst_ok_dead_mono >> metis_tac[]) >>
      Cases_on `inst.inst_opcode = INVOKE` >> gvs[] >>
      BasicProvers.every_case_tac >> gvs[] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `ptr_safe_block retaint _ _ _ _ _ _ _ _ _ _` mp_tac >>
      ONCE_REWRITE_TAC [ptr_safe_block_def] >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
      Cases_on `step_inst fuel ctx inst s` >> simp[] >>
      Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
      rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `ptr_safe_blocks retaint _ _ _ _ _ _ _ _ _` mp_tac >>
  ONCE_REWRITE_TAC [ptr_safe_blocks_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem ptr_safe_run_dead_mono:
  !D D' lo fuel ctx fn PG G tn s.
    ptr_safe_run F D lo fuel ctx fn PG G tn s /\
    (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
    (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
    (!i. D.d_imm i SUBSET D'.d_imm i) /\
    (!r. D.d_ret r SUBSET D'.d_ret r) ==>
    ptr_safe_run F D' lo fuel ctx fn PG G tn s
Proof
  rw[ptr_safe_run_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  metis_tac[ptr_safe_dead_mono]
QED

Theorem ptr_inst_ok_lower_bound_transport:
  lo0 <= lo /\ allocas_from lo s /\
  ptr_inst_ok D lo0 fuel ctx fn G tn inst s ==>
  ptr_inst_ok D lo fuel ctx fn G tn inst s
Proof
  pure_rewrite_tac [ptr_inst_ok_def] >> strip_tac >>
  `access_ok lo G fn inst s` by
    (qpat_x_assum `access_ok lo0 _ _ _ _` mp_tac >>
     qpat_x_assum `lo0 <= lo` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[access_ok_def] >> rpt strip_tac >>
     gvs[] >> metis_tac[LESS_EQ_LESS_TRANS]) >>
  asm_rewrite_tac[]
QED

(* ===== allocas_from lo along the runner ===== *)

Theorem exec_alloca_allocas_from[local]:
  exec_alloca inst s sz = OK s' /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  allocas_from lo s' /\ lo <= s'.vs_alloca_next
Proof
  rw[exec_alloca_def, AllCaseEqs(), update_var_def, allocas_from_def] >>
  gvs[AllCaseEqs()] >> qpat_x_assum `FLOOKUP _ aid = _` mp_tac >>
  simp[FLOOKUP_UPDATE] >> rw[] >> metis_tac[]
QED

Theorem step_inst_allocas_from:
  step_inst fuel ctx inst s = OK s' /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  allocas_from lo s' /\ lo <= s'.vs_alloca_next
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (drule_all step_inst_invoke_alloca_fields >> strip_tac >>
      gvs[allocas_from_def] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (`step_inst_base inst s = OK s'` by metis_tac[step_inst_non_invoke] >>
      qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
      simp[step_inst_base_def] >>
      Cases_on `inst.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >> Cases_on `h` >> simp[] >>
      metis_tac[exec_alloca_allocas_from]) >>
  `~is_alloca_op inst.inst_opcode` by
    (Cases_on `inst.inst_opcode` >> gvs[venomInstTheory.is_alloca_op_def]) >>
  `s'.vs_allocas = s.vs_allocas` by
    metis_tac[step_inst_non_alloca_preserves_allocas] >>
  `step_inst_base inst s = OK s'` by metis_tac[step_inst_non_invoke] >>
  `s'.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[step_inst_base_preserves_alloca_next] >>
  gvs[allocas_from_def] >> metis_tac[]
QED

Theorem eval_phis_allocas_from:
  eval_phis s insts = OK s' /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  allocas_from lo s' /\ lo <= s'.vs_alloca_next
Proof
  strip_tac >> drule eval_phis_preserves_alloca_fields >> strip_tac >>
  gvs[allocas_from_def] >> metis_tac[]
QED

Theorem setup_callee_allocas_from:
  setup_callee callee args s = SOME cs /\ lo <= s.vs_alloca_next ==>
  allocas_from lo cs /\ lo <= cs.vs_alloca_next
Proof
  rw[setup_callee_def, allocas_from_def] >> gvs[]
QED

(* ===== The check along a run ===== *)

Theorem ptr_safe_lower_bound_transport:
  (!D lo0 fuel ctx fn PG G tn inst s lo.
     ptr_safe_step F D lo0 fuel ctx fn PG G tn inst s /\ lo0 <= lo /\
     allocas_from lo s /\ lo <= s.vs_alloca_next ==>
     ptr_safe_step F D lo fuel ctx fn PG G tn inst s) /\
  (!D lo0 fuel ctx fn PG G tn bb s lo.
     ptr_safe_block F D lo0 fuel ctx fn PG G tn bb s /\ lo0 <= lo /\
     allocas_from lo s /\ lo <= s.vs_alloca_next ==>
     ptr_safe_block F D lo fuel ctx fn PG G tn bb s) /\
  (!D lo0 fuel ctx fn PG G tn s lo.
     ptr_safe_blocks F D lo0 fuel ctx fn PG G tn s /\ lo0 <= lo /\
     allocas_from lo s /\ lo <= s.vs_alloca_next ==>
     ptr_safe_blocks F D lo fuel ctx fn PG G tn s)
Proof
  qabbrev_tac `retaint = F` >>
  qpat_x_assum `Abbrev (retaint = F)` kall_tac >>
  qspec_tac (`retaint`, `retaint`) >> CONV_TAC (TOP_DEPTH_CONV FORALL_AND_CONV) >>
  ho_match_mp_tac ptr_safe_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >>
      ONCE_REWRITE_TAC [ptr_safe_step_def] >> strip_tac >>
      conj_tac >- metis_tac[ptr_inst_ok_lower_bound_transport] >>
      Cases_on `inst.inst_opcode = INVOKE` >> gvs[] >>
      BasicProvers.every_case_tac >> gvs[] >>
      metis_tac[setup_callee_allocas_from])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `ptr_safe_block retaint _ _ _ _ _ _ _ _ _ _` mp_tac >>
      ONCE_REWRITE_TAC [ptr_safe_block_def] >>
      Cases_on `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
                decode_stop G tn fn s` >> simp[] >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
      Cases_on `step_inst fuel ctx inst s` >> simp[]
      >~ [`step_inst fuel ctx inst s = OK _`]
      >- (rename1 `step_inst fuel ctx inst s = OK u` >>
          `allocas_from lo u /\ lo <= u.vs_alloca_next` by
            metis_tac[step_inst_allocas_from] >>
          Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
          rpt strip_tac >> gvs[allocas_from_def] >> metis_tac[]) >>
      metis_tac[])
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `ptr_safe_blocks retaint _ _ _ _ _ _ _ _ _` mp_tac >>
  ONCE_REWRITE_TAC [ptr_safe_blocks_def] >>
  BasicProvers.every_case_tac >> gvs[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  drule_all eval_phis_allocas_from >> strip_tac >>
  gvs[allocas_from_def] >> metis_tac[]
QED

Theorem ptr_safe_run_lower_bound_transport:
  ptr_safe_run F D lo0 fuel ctx fn PG G tn s /\ lo0 <= lo /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  ptr_safe_run F D lo fuel ctx fn PG G tn s
Proof
  rw[ptr_safe_run_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  metis_tac[ptr_safe_lower_bound_transport]
QED

(* ===== Counted paths ===== *)

Theorem gas_path_ptr_edge_allocas_from[local]:
  gas_path_ptr_edge retaint D lo ctx fn PG G tn s n G' tn' (OK t) /\
  allocas_from lower s /\ lower <= s.vs_alloca_next ==>
  allocas_from lower t /\ lower <= t.vs_alloca_next
Proof
  rw[gas_path_ptr_edge_def] >> gvs[fragExecTheory.exit_result_def] >>
  imp_res_tac step_inst_allocas_from >>
  imp_res_tac eval_phis_allocas_from >>
  gvs[allocas_from_def] >> metis_tac[]
QED

Theorem gas_path_ptr_edge_lower_bound_transport:
  gas_path_ptr_edge F D lo0 ctx fn PG G tn s n G' tn' r /\ lo0 <= lo /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  gas_path_ptr_edge F D lo ctx fn PG G tn s n G' tn' r /\
  !t. r = OK t ==> allocas_from lo t /\ lo <= t.vs_alloca_next
Proof
  strip_tac >> conj_tac
  >- (qpat_x_assum `gas_path_ptr_edge F _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[gas_path_ptr_edge_def] >> metis_tac[ptr_safe_lower_bound_transport]) >>
  rpt strip_tac >> gvs[] >> metis_tac[gas_path_ptr_edge_allocas_from]
QED

Theorem gas_path_ptr_lower_bound_transport:
  !D lo0 ctx fn PG G tn s n G' tn' r.
    gas_path_ptr F D lo0 ctx fn PG G tn s n G' tn' r ==>
    !lo. lo0 <= lo /\ allocas_from lo s /\ lo <= s.vs_alloca_next ==>
         gas_path_ptr F D lo ctx fn PG G tn s n G' tn' r
Proof
  ho_match_mp_tac gas_path_ptr_ind >> rpt conj_tac
  >- simp[gas_path_ptr_rules]
  >- (rpt strip_tac >>
      drule_all gas_path_ptr_edge_lower_bound_transport >> strip_tac >>
      irule (cj 2 gas_path_ptr_rules) >> metis_tac[])
  >- (rpt strip_tac >>
      drule_all gas_path_ptr_edge_lower_bound_transport >> strip_tac >>
      metis_tac[cj 3 gas_path_ptr_rules]) >>
  rpt strip_tac >> irule (cj 4 gas_path_ptr_rules) >> simp[] >> metis_tac[]
QED

Theorem gas_path_ptr_edge_dead_mono:
  gas_path_ptr_edge retaint D lo ctx fn PG G tn s n G' tn' r /\
  (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
  (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
  (!i. D.d_imm i SUBSET D'.d_imm i) /\
  (!r. D.d_ret r SUBSET D'.d_ret r) ==>
  gas_path_ptr_edge retaint D' lo ctx fn PG G tn s n G' tn' r
Proof
  rewrite_tac[gas_path_ptr_edge_def] >> strip_tac >> simp[] >>
  qexists_tac `fuel` >> gvs[] >>
  metis_tac[ptr_safe_dead_mono]
QED

Theorem gas_path_ptr_dead_mono:
  !D lo ctx fn PG G tn s n G' tn' r.
    gas_path_ptr F D lo ctx fn PG G tn s n G' tn' r ==>
    !D'. (!a st. D.d_stor a st SUBSET D'.d_stor a st) /\
         (!a st. D.d_trans a st SUBSET D'.d_trans a st) /\
         (!i. D.d_imm i SUBSET D'.d_imm i) /\
         (!r. D.d_ret r SUBSET D'.d_ret r) ==>
         gas_path_ptr F D' lo ctx fn PG G tn s n G' tn' r
Proof
  ho_match_mp_tac gas_path_ptr_ind >> rpt conj_tac
  >- simp[gas_path_ptr_rules]
  >- (rpt strip_tac >>
      drule_all gas_path_ptr_edge_dead_mono >> strip_tac >>
      irule (cj 2 gas_path_ptr_rules) >> metis_tac[])
  >- (rpt strip_tac >>
      drule_all gas_path_ptr_edge_dead_mono >> strip_tac >>
      metis_tac[cj 3 gas_path_ptr_rules]) >>
  rpt strip_tac >> irule (cj 4 gas_path_ptr_rules) >> simp[] >> metis_tac[]
QED

(* A path checked with nothing dead is a path under every dead mask, with
   the same ghost and result. *)
Theorem gas_path_ptr_from_no_dead:
  gas_path_ptr F <| d_stor := K (K {}); d_trans := K (K {});
                  d_imm := K {}; d_ret := K {} |>
    lo ctx fn PG G tn s n G' tn' r ==>
  gas_path_ptr F D lo ctx fn PG G tn s n G' tn' r
Proof
  strip_tac >> drule gas_path_ptr_dead_mono >> simp[]
QED

(* A runtime path, checked at (D0, 0), is a path at (D, lo) when D holds
   D0's dead bytes and every ALLOCA site, and the frontier, is at or above
   lo where it starts. *)
Theorem gas_path_ptr_zero_to_lo:
  gas_path_ptr F D0 0 ctx fn PG G tn s n G' tn' r /\
  (!a st. D0.d_stor a st SUBSET D.d_stor a st) /\
  (!a st. D0.d_trans a st SUBSET D.d_trans a st) /\
  (!i. D0.d_imm i SUBSET D.d_imm i) /\
  (!r. D0.d_ret r SUBSET D.d_ret r) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  gas_path_ptr F D lo ctx fn PG G tn s n G' tn' r
Proof
  strip_tac >>
  drule gas_path_ptr_dead_mono >> disch_then (qspec_then `D` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  drule gas_path_ptr_lower_bound_transport >> simp[]
QED

(* Allocation transport uses the instructions on the path. Its floor is
   independent of the floor used to check pointer safety. *)
Theorem gas_path_ptr_allocas_from:
  !D lo ctx fn PG G tn s marks H u r.
    gas_path_ptr retaint D lo ctx fn PG G tn s marks H u r ==>
    !lower t. r = OK t /\ allocas_from lower s /\
      lower <= s.vs_alloca_next ==>
      allocas_from lower t /\ lower <= t.vs_alloca_next
Proof
  ho_match_mp_tac gas_path_ptr_ind >> rpt conj_tac
  >- (rpt strip_tac >> gvs[])
  >- (rpt strip_tac >> drule_all gas_path_ptr_edge_allocas_from >>
      strip_tac >> metis_tac[]) >>
  rpt strip_tac >> gvs[fragExecTheory.exit_result_def]
QED

Theorem member_path_allocas_from:
  !D lo ctx fn PG G tn s marks H u r.
    gas_path_ptr F D lo ctx fn PG G tn s marks H u r ==>
    !lower t. r = OK t /\ allocas_from lower s /\
      lower <= s.vs_alloca_next /\ lo <= lower ==>
      allocas_from lower t /\ lower <= t.vs_alloca_next
Proof
  metis_tac[gas_path_ptr_allocas_from]
QED
