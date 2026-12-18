(*
 * Scratch only (O2 dead-store member, not for landing).
 *
 * step_taint is monotone in its taint argument, arm by arm: with the same
 * instruction and the same pair of states, less taint before the step gives
 * less taint after it, in every field.  The pair at 29 keeps the target's
 * taint below the source's; this carries that across a kept instruction.
 * The pair's free set F is not handled here: that a kept step reads no
 * byte of F is a separate owed lemma.
 *)
Theory o2DseStepTaintMonoScratch
Ancestors
  ptrDiscipline pred_set finite_map

Overload taint_below = ``taint_le $SUBSET``

Theorem taint_le_simp[local,simp] = taint_le_def

Overload vars_below =
  ``\tv' tv.
      !v. (case FLOOKUP tv' v of SOME (m:num set) => m | NONE => {}) SUBSET
          (case FLOOKUP tv v of SOME m => m | NONE => {})``

Theorem op_taint_mono:
  (!v. op_taint tn' (Var v) SUBSET op_taint tn (Var v)) ==>
  op_taint tn' op SUBSET op_taint tn op
Proof
  strip_tac >> Cases_on `op` >> gvs[op_taint_def]
QED

Theorem mem_word_taint_mono:
  M' SUBSET M ==> mem_word_taint M' off SUBSET mem_word_taint M off
Proof
  rw[mem_word_taint_def, SUBSET_DEF]
QED

Theorem key_taint_mono:
  X' SUBSET X ==> key_taint X' key SUBSET key_taint X key
Proof
  rw[key_taint_def, SUBSET_DEF]
QED

Theorem shift_taint_mono:
  m' SUBSET m ==> shift_taint opc k m' SUBSET shift_taint opc k m
Proof
  rw[shift_taint_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem out_taint_mono:
  taint_below tn' tn ==> out_taint tn' inst s SUBSET out_taint tn inst s
Proof
  strip_tac >> simp[out_taint_def] >> rpt CASE_TAC >> rw[] >>
  gvs[op_taint_mono, mem_word_taint_mono, key_taint_mono, shift_taint_mono,
      SUBSET_DEF] >> metis_tac[op_taint_mono, SUBSET_DEF]
QED

Theorem written_taint_mono:
  taint_below tn' tn ==>
  written_taint tn' inst s SUBSET written_taint tn inst s
Proof
  strip_tac >> simp[written_taint_def] >> rpt CASE_TAC >> rw[SUBSET_DEF] >>
  fs[taint_le_def] >> metis_tac[op_taint_mono, SUBSET_DEF]
QED

Theorem mem_taint_mono:
  taint_below tn' tn ==>
  mem_taint tn' inst s s' SUBSET mem_taint tn inst s s'
Proof
  strip_tac >>
  `written_taint tn' inst s SUBSET written_taint tn inst s` by
    simp[written_taint_mono] >>
  gvs[mem_taint_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem set_var_taint_mono:
  vars_below tv' tv /\ m' SUBSET m ==>
  vars_below (set_var_taint tv' outs m') (set_var_taint tv outs m)
Proof
  rpt strip_tac >> Cases_on `outs` >> TRY (Cases_on `t`) >>
  simp[set_var_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  rpt IF_CASES_TAC >> simp[]
QED

Theorem key_update_mono:
  X' SUBSET X /\ m' SUBSET m ==>
  key_update X' key m' SUBSET key_update X key m
Proof
  rw[key_update_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem store_taint_mono:
  taint_below tn' tn /\ X' SUBSET X ==>
  store_taint opc tn' inst s X' SUBSET store_taint opc tn inst s X
Proof
  rw[store_taint_def] >> rpt CASE_TAC >> gvs[] >> irule key_update_mono >>
  gvs[op_taint_mono]
QED

Theorem imm_taint_mono:
  taint_below tn' tn ==> imm_taint tn' inst s SUBSET imm_taint tn inst s
Proof
  rw[imm_taint_def] >> rpt CASE_TAC >> gvs[] >> irule key_update_mono >>
  gvs[op_taint_mono]
QED

Theorem adopt_reset_mono:
  X' SUBSET X ==> adopt_reset inst adopted X' SUBSET adopt_reset inst adopted X
Proof
  rw[adopt_reset_def]
QED

Theorem step_taint_mono:
  taint_below tn' tn ==>
  taint_below (step_taint inst s s' tn') (step_taint inst s s' tn)
Proof
  strip_tac >> simp[step_taint_def] >> rpt conj_tac
  >- simp[mem_taint_mono]
  >- (gen_tac >>
      `out_taint tn' inst s SUBSET out_taint tn inst s` by simp[out_taint_mono] >>
      `vars_below tn'.t_var tn.t_var` by (rpt strip_tac >> gvs[op_taint_def]) >>
      drule_all set_var_taint_mono >> simp[op_taint_def])
  >- (irule adopt_reset_mono >> irule store_taint_mono >> fs[taint_le_def])
  >- (irule adopt_reset_mono >> irule store_taint_mono >> fs[taint_le_def])
  >> simp[imm_taint_mono]
QED

Theorem phis_taint_mono:
  !insts. taint_below T0' T0 ==>
          vars_below (phis_taint prev T0' insts) (phis_taint prev T0 insts)
Proof
  Induct >> rw[phis_taint_def]
  >- gvs[op_taint_def]
  >- gvs[op_taint_def] >>
  `phi_taint prev T0' h SUBSET phi_taint prev T0 h` by
    (simp[phi_taint_def] >> rpt CASE_TAC >> gvs[op_taint_mono]) >>
  `vars_below (phis_taint prev T0' insts) (phis_taint prev T0 insts)` by
    (first_x_assum irule >> simp[]) >>
  drule_all set_var_taint_mono >> simp[]
QED

Theorem entry_taint_vars_mono:
  taint_below tn' tn ==>
  taint_below (entry_taint_vars fn s tn') (entry_taint_vars fn s tn)
Proof
  strip_tac >> simp[entry_taint_vars_def] >> CASE_TAC >> simp[] >>
  `vars_below (phis_taint s.vs_prev_bb tn' x.bb_instructions)
              (phis_taint s.vs_prev_bb tn x.bb_instructions)` by
    (irule phis_taint_mono >> simp[]) >>
  gvs[op_taint_def]
QED
