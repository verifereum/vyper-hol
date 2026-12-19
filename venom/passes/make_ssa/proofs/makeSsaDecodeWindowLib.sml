structure makeSsaDecodeWindowLib = struct
open HolKernel boolLib bossLib
open simpLib
open listTheory rich_listTheory venomInstTheory
open decodeAbortDefsTheory readWindowTransportTheory makeSsaPresortRfTheory
open makeSsaCurrentLockstepTheory makeSsaCurrentWfSsaTheory
open makeSsaCurrentSourceCutsTheory stateFrameTheory o1FrameLockstepTheory

fun decode_window_tac phase_certificate decode_slot live_window =
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `decode_read_at fn inst u` (strip_assume_tac o REWRITE_RULE [decode_read_at_def]) >>
  drule_all current_lockstep_rel_boundary >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  `u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\ vars_rel sg u t` by
    fs[state_rel_def, execution_frame_def] >>
  qpat_assum `current_lockstep_rel _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE[current_lockstep_rel_def]) >>
  `old = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `old = bb` SUBST_ALL_TAC >>
  rename1 `A u.vs_current_bb = current_block_annotations bb inserted` >>
  `current_structural_certificate s fn fn' s' A H events` by
    (simp[current_wf_precleanup_certificate_stages] >>
     qexists_tac `renamed` >> fs[current_wf_phi_context_def]) >>
  drule_all make_ssa_presort_rf_certificate >> strip_tac >>
  drule phase_certificate >>
  disch_then (qx_choosel_then [`front`, `a`, `names`] strip_assume_tac) >>
  `LENGTH (inserted:instruction list) = d` by decide_tac >>
  qabbrev_tac `xs = front ++ bb.bb_instructions` >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions /\ EL u.vs_inst_idx bb.bb_instructions = inst` by
    fs[get_instruction_def] >>
  `LENGTH xs = LENGTH bb'.bb_instructions /\ t.vs_inst_idx < LENGTH xs /\
    EL t.vs_inst_idx xs = inst` by simp[Abbr `xs`, EL_APPEND_EQN] >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by simp[] >>
  `inst.inst_opcode <> PHI` by fs[MEM] >>
  `a <= t.vs_inst_idx` by
    (CCONTR_TAC >> `t.vs_inst_idx < a` by decide_tac >> metis_tac[]) >>
  drule_all (Q.INST [`s` |-> `u`] decode_read_at_window) >>
  disch_then (fn th => qpat_x_assum `decode_read_at fn inst u`
    (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`m`,`u1`,`out`] strip_assume_tac) o
      REWRITE_RULE [th])) >>
  `read_window_anchored xs t.vs_inst_idx (d + m)` by
    (simp[Abbr `xs`] >> metis_tac[prepend_read_window_anchored]) >>
  `!j v. t.vs_inst_idx <= j /\ j < LENGTH xs /\ MEM (Var v) (EL j xs).inst_operands /\
    ~writes_between xs v t.vs_inst_idx j ==>
    lookup_var v u = lookup_var (names t.vs_inst_idx v) t` by
    (rpt gen_tac >> strip_tac >>
     `FLOOKUP sg (names t.vs_inst_idx v) = SOME v` by
       (mp_tac (Q.INST [`l` |-> `u.vs_current_bb`, `cut` |-> `u.vs_inst_idx`,
           `k` |-> `t.vs_inst_idx`, `j` |-> `j`, `pre` |-> `front`,
           `names` |-> `names`, `v` |-> `v`]
         decode_slot) >>
        impl_tac
        >- simp[Abbr `xs`] >>
        asm_rewrite_tac[]) >>
     metis_tac[vars_rel_def]) >>
  `DROP (SUC t.vs_inst_idx) xs = DROP (SUC u.vs_inst_idx) bb.bb_instructions` by
    (simp[Abbr `xs`, DROP_APPEND2] >> AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  `d + m - t.vs_inst_idx = m - u.vs_inst_idx` by decide_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule current_phi_context_output_distinct >> simp[]) >>
  `EL t.vs_inst_idx bb'.bb_instructions = inst'` by
    metis_tac[active_inst_at_lookup] >>
  `inst'.inst_opcode = inst.inst_opcode` by fs[inst_pair_def] >>
  mp_tac (Q.INST [`xs` |-> `xs`, `ys` |-> `bb'.bb_instructions`,
    `k` |-> `t.vs_inst_idx`, `a` |-> `a`, `names` |-> `names`,
    `V` |-> `V`, `u` |-> `u`, `t` |-> `t`] live_window) >>
  impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qpat_assum `EL t.vs_inst_idx xs = inst` (fn th => REWRITE_TAC [th]) >>
      qpat_assum `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
        (fn th => REWRITE_TAC [th]) >>
      qexistsl_tac [`d + m`, `u1`, `out`] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qpat_assum `d + m - t.vs_inst_idx = m - u.vs_inst_idx`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `DROP (SUC t.vs_inst_idx) xs = DROP (SUC u.vs_inst_idx) bb.bb_instructions`
        (fn th => REWRITE_TAC [th]) >>
      first_assum ACCEPT_TAC) >>
  `get_instruction bb' t.vs_inst_idx = SOME inst'` by simp[get_instruction_def] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `MEM inst'.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  drule_all_then (fn th => pure_rewrite_tac [th]) (Q.INST [`s` |-> `t`, `fn` |-> `fn'`,
    `inst` |-> `inst'`, `bb` |-> `bb'`] decode_read_at_window) >>
  qpat_assum `EL t.vs_inst_idx bb'.bb_instructions = inst'` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `MEM inst'.inst_opcode [MLOAD; ILOAD; SHA3]` (fn th => REWRITE_TAC [th])

end
