(*
 * Range Analysis — Proofs
 *
 * Range analysis soundness, re-exported by variableRangeAnalysisScript.sml.
 *)

Theory rangeAnalysisProofs
Ancestors
  rangeAnalysisDefs rangeEvalDefs rangeEvalProofs rangeSignExtendProofs valueRangeDefs valueRangeProofs
  venomExecSemantics venomExecProofs venomExecProps venomState venomInst venomInstProps venomWf dfAnalyzeWidenDefs
  cfgAnalysisProps rangeIterationProofs venomWfProps
  dfgAnalysisProps dfgCorrectnessProof dfgSoundDefs cfgHelpers

(* ===== rs_write helper ===== *)

(* Key helper: rs_write preserves in_range_state when the new range
   covers the variable's concrete value. Used by most transfer proofs. *)
Theorem rs_write_preserves_in_range_state[local]:
  ∀rs env v new_r.
    in_range_state rs env ∧
    (∀w. FLOOKUP env v = SOME w ⇒ in_range new_r w) ⇒
    in_range_state (rs_write rs v new_r) env
Proof
  rw[in_range_state_def, rs_write_def] >>
  fs[finite_mapTheory.DOMSUB_FLOOKUP_THM,
     finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `v' = v` >> fs[] >> res_tac
QED

(* If in_range_state holds and we look up a variable, its range contains
   the concrete value. Bridges rs_lookup and in_range_state. *)
Theorem rs_lookup_in_range:
  ∀rs env v w.
    in_range_state rs env ∧ FLOOKUP env v = SOME w ⇒
    in_range (rs_lookup rs v) w
Proof
  rw[in_range_state_def, rs_lookup_def] >>
  Cases_on `FLOOKUP rs v` >> simp[in_range_top] >> res_tac
QED

(* ===== Lattice ===== *)

Theorem range_widen_states_sound:
  ∀old_st new_st env.
    in_range_state new_st env ⇒
    in_range_state (range_widen_states old_st new_st) env
Proof
  rw[in_range_state_def, range_widen_states_def] >>
  rpt strip_tac >>
  `FINITE (FDOM new_st)` by simp[finite_mapTheory.FDOM_FINITE] >>
  fs[finite_mapTheory.FLOOKUP_FUN_FMAP] >>
  Cases_on `v ∈ FDOM new_st` >> fs[] >>
  `∃r2. FLOOKUP new_st v = SOME r2` by fs[finite_mapTheory.FLOOKUP_DEF] >>
  irule in_range_monotone >>
  qexists_tac `r2` >> conj_tac
  >- (res_tac >> simp[rs_lookup_def])
  >> gvs[rs_lookup_def, vr_widen_upper_new]
QED

(* ===== Branch refinement ===== *)

Theorem range_apply_iszero_sound:
  ∀target is_true rs env.
    in_range_state rs env ∧
    (∀w. FLOOKUP env target = SOME w ⇒
         (is_true ⇒ w = 0w) ∧ (¬is_true ⇒ w ≠ 0w)) ⇒
    in_range_state (range_apply_iszero target is_true rs) env
Proof
  rpt strip_tac >>
  simp[range_apply_iszero_def] >>
  Cases_on `is_true` >> simp[]
  >- (
    irule rs_write_preserves_in_range_state >> simp[] >>
    rpt strip_tac >> res_tac >> simp[in_range_constant, integer_wordTheory.word_0_w2i]) >>
  Cases_on `rs_lookup rs target` >>
  simp[vr_is_top_def, vr_is_bottom_def, vr_lo_def, vr_hi_def, LET_THM] >>
  rpt IF_CASES_TAC >> simp[] >>
  irule rs_write_preserves_in_range_state >> simp[] >>
  rpt strip_tac >>
  `in_range (rs_lookup rs target) w` by metis_tac[rs_lookup_in_range] >>
  `w ≠ 0w` by metis_tac[] >>
  fs[]
  >- (
    irule in_range_clamp_intro >> simp[] >>
    `i0 ≤ INT256_MAX` by
      simp[INT256_MAX_def, integer_wordTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
           fcpLib.INDEX_CONV ``dimindex(:256)``] >>
    `i ≤ w2i w ∧ w2i w ≤ i0` by metis_tac[in_range_signed_bounds] >>
    `w2i w ≠ 0` by simp[integer_wordTheory.w2i_eq_0] >>
    gvs[] >> intLib.ARITH_TAC) >>
  irule in_range_intersect_intro >> simp[] >>
  `(&w2n w : int) ≥ 1` by
    (simp[integerTheory.int_ge] >>
     `w2n w ≠ 0` by simp[wordsTheory.w2n_eq_0] >> DECIDE_TAC) >>
  `&w2n w ≤ UINT256_MAX_int` by metis_tac[word_readings_256] >>
  `¬(1 > UINT256_MAX_int)` by intLib.ARITH_TAC >>
  gvs[vr_iv_def] >>
  irule in_range_unsigned_intro >> fs[integerTheory.int_ge]
QED

Theorem range_apply_eq_sound:
  ∀lhs rhs is_true rs env.
    in_range_state rs env ∧
    (is_true ⇒
      (∀v. (lhs = Var v ∨ rhs = Var v) ⇒ ∃w. FLOOKUP env v = SOME w) ∧
      (∀v w. (lhs = Var v ∧ rhs = Lit w ∨
              rhs = Var v ∧ lhs = Lit w) ⇒
             ∀w'. FLOOKUP env v = SOME w' ⇒ w' = w) ∧
      (∀v1 v2 w1 w2.
        lhs = Var v1 ∧ rhs = Var v2 ∧
        FLOOKUP env v1 = SOME w1 ∧ FLOOKUP env v2 = SOME w2 ⇒
        w1 = w2)) ⇒
    in_range_state (range_apply_eq lhs rhs is_true rs) env
Proof
  rpt strip_tac >> simp[range_apply_eq_def] >>
  Cases_on `is_true` >> simp[] >> fs[] >>
  Cases_on `lhs` >> Cases_on `rhs` >> simp[] >>
  TRY (irule rs_write_preserves_in_range_state >> simp[] >>
       rpt strip_tac >> res_tac >> fs[in_range_constant] >> NO_TAC) >>
  (* Var-Var: both have values in env, and they're equal *)
  `∃ws. FLOOKUP env s = SOME ws` by
    (first_x_assum (qspec_then `s` mp_tac) >> simp[]) >>
  `∃ws'. FLOOKUP env s' = SOME ws'` by
    (first_x_assum (qspec_then `s'` mp_tac) >> simp[]) >>
  `ws = ws'` by
    (first_x_assum (qspecl_then [`s`, `s'`, `ws`, `ws'`] mp_tac) >> simp[]) >>
  gvs[] >>
  `in_range (rs_lookup rs s) ws` by
    (mp_tac (Q.SPECL [`rs`, `env`, `s`, `ws`] rs_lookup_in_range) >> simp[]) >>
  `in_range (rs_lookup rs s') ws` by
    (mp_tac (Q.SPECL [`rs`, `env`, `s'`, `ws`] rs_lookup_in_range) >> simp[]) >>
  `in_range (vr_intersect (rs_lookup rs s) (rs_lookup rs s')) ws` by
    (irule in_range_intersect_intro >> simp[]) >>
  irule rs_write_preserves_in_range_state >> simp[] >>
  irule rs_write_preserves_in_range_state >> simp[]
QED

(* A clamp retains any value whose chosen word reading meets the bounds. *)
Triviality rs_write_clamp_sound:
  ∀rs env var lo hi.
    in_range_state rs env ∧
    (∀w. FLOOKUP env var = SOME w ⇒
         (lo ≤ w2i w ∧ w2i w ≤ hi) ∨
         (lo ≤ &w2n w ∧ &w2n w ≤ hi)) ⇒
    in_range_state
      (rs_write rs var (vr_clamp (rs_lookup rs var) (SOME lo) (SOME hi))) env
Proof
  rpt strip_tac >>
  irule rs_write_preserves_in_range_state >> simp[] >>
  rpt strip_tac >>
  `in_range (rs_lookup rs var) w` by metis_tac[rs_lookup_in_range] >>
  `INT256_MIN ≤ w2i w ∧ w2i w ≤ UINT256_MAX_int ∧
    INT256_MIN ≤ &w2n w ∧ &w2n w ≤ UINT256_MAX_int` by
    (mp_tac (Q.SPEC `w` word_readings_256) >>
     rpt strip_tac >> intLib.ARITH_TAC) >>
  simp[vr_clamp_def] >> irule in_range_intersect_intro >> simp[] >>
  qpat_x_assum `∀w. FLOOKUP env var = SOME w ⇒ _` drule >>
  strip_tac
  >- (
    `int_max INT256_MIN lo ≤ w2i w ∧ w2i w ≤ int_min UINT256_MAX_int hi` by
      (simp[integerTheory.INT_MIN, integerTheory.INT_MAX] >> intLib.ARITH_TAC) >>
    `¬(int_max INT256_MIN lo > int_min UINT256_MAX_int hi)` by intLib.ARITH_TAC >>
    simp[vr_iv_def] >> irule in_range_signed_intro >> simp[]) >>
  `int_max INT256_MIN lo ≤ &w2n w ∧ &w2n w ≤ int_min UINT256_MAX_int hi` by
    (simp[integerTheory.INT_MIN, integerTheory.INT_MAX] >> intLib.ARITH_TAC) >>
  `¬(int_max INT256_MIN lo > int_min UINT256_MAX_int hi)` by intLib.ARITH_TAC >>
  simp[vr_iv_def] >> irule in_range_unsigned_intro >> simp[]
QED

Triviality range_narrow_reading_sound:
  ∀rs env var bound op is_true min_bound max_bound left_side.
    in_range_state rs env ∧
    (∀w. FLOOKUP env var = SOME w ⇒
      ∃n. (n = w2i w ∨ n = &w2n w) ∧ min_bound ≤ n ∧ n ≤ max_bound ∧
          (is_true ⇔ if op = LT ∨ op = SLT then
             (if left_side then n < bound else bound < n)
           else if left_side then bound < n else n < bound)) ⇒
    in_range_state
      (range_narrow_var rs var bound op is_true min_bound max_bound left_side) env
Proof
  rpt strip_tac >> simp[range_narrow_var_def, LET_THM] >>
  rpt IF_CASES_TAC >> irule rs_write_clamp_sound >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `∀w. FLOOKUP env var = SOME w ⇒ _` drule >>
  rpt strip_tac >> gvs[] >> intLib.ARITH_TAC
QED

Theorem range_apply_compare_sound:
  ∀op lhs rhs is_true rs env.
    in_range_state rs env ∧
    (op = LT ∨ op = GT ∨ op = SLT ∨ op = SGT) ∧
    (∀v w w'.
      lhs = Var v ∧ rhs = Lit w ∧ FLOOKUP env v = SOME w' ⇒
      (is_true ⇔
        if op = LT then w2n w' < w2n w
        else if op = GT then w2n w' > w2n w
        else if op = SLT then w2i w' < w2i w
        else w2i w' > w2i w)) ∧
    (∀v w w'.
      lhs = Lit w ∧ rhs = Var v ∧ FLOOKUP env v = SOME w' ⇒
      (is_true ⇔
        if op = LT then w2n w < w2n w'
        else if op = GT then w2n w > w2n w'
        else if op = SLT then w2i w < w2i w'
        else w2i w > w2i w')) ⇒
    in_range_state (range_apply_compare op lhs rhs is_true rs) env
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `lhs` >> Cases_on `rhs` >>
  gvs[range_apply_compare_def, LET_THM] >>
  rpt IF_CASES_TAC >> simp[] >>
  irule range_narrow_reading_sound >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `∀w'. FLOOKUP env _ = SOME w' ⇒ _` drule >>
  strip_tac >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  strip_tac >>
  FIRST [
    qexists_tac `w2i w` >> gvs[arithmeticTheory.GREATER_DEF, integerTheory.int_gt] >> NO_TAC,
    qexists_tac `&w2n w` >> gvs[arithmeticTheory.GREATER_DEF, integerTheory.int_gt]]
QED

(* ===== range_sound wrapper ===== *)

(* range_sound wraps in_range_state for the df_analysis framework.
   NONE = unprocessed/unreachable → vacuously sound.
   SOME rs = range constraints that s.vs_vars must satisfy. *)
Definition range_sound_def:
  range_sound (rs_opt : (string, value_range) fmap option) s ⇔
    case rs_opt of
      NONE => T
    | SOME rs => in_range_state rs s.vs_vars
End

Theorem range_join_two_sound_l:
  ∀s1 s2 env.
    in_range_state s1 env ⇒
    in_range_state (range_join_two s1 s2) env
Proof
  rw[in_range_state_def, range_join_two_def] >>
  `FINITE (FDOM s1 ∩ FDOM s2)` by
    simp[pred_setTheory.FINITE_INTER, finite_mapTheory.FDOM_FINITE] >>
  fs[finite_mapTheory.FLOOKUP_FUN_FMAP] >>
  `v ∈ FDOM s1 ∩ FDOM s2` by
    fs[finite_mapTheory.FLOOKUP_DEF, pred_setTheory.IN_INTER] >>
  fs[pred_setTheory.IN_INTER] >>
  `∃r1. FLOOKUP s1 v = SOME r1` by
    fs[finite_mapTheory.FLOOKUP_DEF] >>
  gvs[rs_lookup_def] >>
  irule in_range_union_l >> res_tac
QED

Theorem range_sound_bottom:
  ∀s. range_sound NONE s
Proof
  simp[range_sound_def]
QED

Theorem range_sound_fempty:
  ∀s. range_sound (SOME FEMPTY) s
Proof
  simp[range_sound_def, in_range_state_def, finite_mapTheory.FLOOKUP_DEF]
QED

(* ===== Edge transfer ===== *)

(* ===== Transfer function soundness ===== *)

Triviality range_outputs_lookup:
  ∀outs r rs v.
    FLOOKUP (FOLDL (λacc out. rs_write acc out r) rs outs) v =
      if MEM v outs then (if vr_is_top r then NONE else SOME r)
      else FLOOKUP rs v
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `MEM v outs` >> simp[rs_write_def,
    finite_mapTheory.DOMSUB_FLOOKUP_THM, finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `h = v` >> simp[] >> Cases_on `vr_is_top r` >>
  simp[finite_mapTheory.DOMSUB_FLOOKUP_THM, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem range_evaluate_inst_sound[local]:
  ∀dfg inst rs env env'.
    in_range_state rs env ∧
    (∀v. ¬MEM v inst.inst_outputs ⇒ FLOOKUP env' v = FLOOKUP env v) ∧
    (inst.inst_opcode = PHI ⇒ ∀v. MEM v inst.inst_outputs ⇒ v ∉ FDOM rs) ∧
    (inst.inst_opcode ≠ PHI ⇒ ∀out. MEM out inst.inst_outputs ⇒
      ∀w. FLOOKUP env' out = SOME w ⇒ in_range (range_inst_range rs inst) w) ⇒
    in_range_state (range_evaluate_inst dfg inst rs) env'
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >> simp[range_evaluate_inst_def] >>
  Cases_on `inst.inst_outputs = []` >>
  fs[in_range_state_def, range_outputs_lookup] >> rpt strip_tac >>
  Cases_on `MEM v inst.inst_outputs` >>
  gvs[finite_mapTheory.FLOOKUP_DEF, AllCaseEqs()] >> metis_tac[]
QED

Definition range_fold_result_def:
  range_fold_result fn st lbl =
    df_fold_block Forward
      (range_transfer_opt (dfg_build_function fn, fn.fn_blocks))
      lbl
      (case lookup_block lbl fn.fn_blocks of
         NONE => [] | SOME bb => bb.bb_instructions)
      (df_widen_entry NONE st lbl)
End

(* ===== PHI-prefix range soundness ===== *)

(* Intra-block transfer: df_widen_at at SUC idx = transfer applied to idx. *)
Theorem range_intra_transfer:
  !fn lbl bb idx.
    wf_function fn /\
    MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    lookup_block lbl fn.fn_blocks = SOME bb /\
    SUC idx <= LENGTH bb.bb_instructions /\
    (EL idx bb.bb_instructions).inst_opcode <> PHI ==>
    df_widen_at NONE (range_analyze fn) lbl (SUC idx) = SOME FEMPTY \/
    df_widen_at NONE (range_analyze fn) lbl (SUC idx) =
    range_transfer_opt (dfg_build_function fn, fn.fn_blocks)
      (EL idx bb.bb_instructions)
      (df_widen_at NONE (range_analyze fn) lbl idx)
Proof
  rpt strip_tac >> drule_all range_fixpoint >> simp[]
QED

Triviality phi_union_preserves:
  ∀(pairs : (string # string) list) acc f w. in_range acc w ⇒
    in_range (FOLDL (λa p. vr_union a (f p)) acc pairs) w
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[in_range_union_l]
QED

Triviality phi_union_sound:
  ∀(pairs : (string # string) list) acc f pair w.
    MEM pair pairs ∧ in_range (f pair) w ⇒
    in_range (FOLDL (λa p. vr_union a (f p)) acc pairs) w
Proof
  Induct >> simp[] >> rpt strip_tac
  >- (irule phi_union_preserves >> metis_tac[in_range_union_r]) >>
  first_x_assum irule >> metis_tac[]
QED

Triviality range_phi_value_sound:
  ∀dfg bbs st succ inst s out w.
    phi_well_formed inst.inst_operands ∧
    eval_one_phi s inst = SOME (out,w) ∧
    (∀p. s.vs_prev_bb = SOME p ⇒
      in_range_state (range_edge_state dfg bbs st p succ) s.vs_vars) ⇒
    in_range (range_phi_range dfg bbs st succ inst) w
Proof
  rpt gen_tac >> strip_tac >>
  fs[eval_one_phi_def, AllCaseEqs()] >>
  rename1 `resolve_phi pred inst.inst_operands = SOME op` >>
  `∃v. op = Var v` by metis_tac[resolve_phi_well_formed] >>
  gvs[eval_operand_def, lookup_var_def] >>
  `MEM (pred,v) (phi_pairs inst.inst_operands)` by
    metis_tac[resolve_phi_pair] >>
  `in_range (rs_lookup (range_edge_state dfg bbs st pred succ) v) w` by
    (irule rs_lookup_in_range >> qexists_tac `s.vs_vars` >> simp[]) >>
  simp[range_phi_range_def] >> IF_CASES_TAC >> simp[in_range_top] >>
  mp_tac (Q.SPECL [`phi_pairs inst.inst_operands`, `VR_Bottom`,
     `λ(l,v). rs_lookup (range_edge_state dfg bbs st l succ) v`,
     `(pred,v)`, `w`] phi_union_sound) >>
  simp[pairTheory.ELIM_UNCURRY]
QED

Triviality rs_write_commutes:
  ∀rs a b r1 r2.
    a ≠ b ⇒ rs_write (rs_write rs a r1) b r2 =
            rs_write (rs_write rs b r2) a r1
Proof
  rw[finite_mapTheory.fmap_eq_flookup, rs_write_def] >>
  Cases_on `vr_is_top r1` >> Cases_on `vr_is_top r2` >>
  simp[finite_mapTheory.DOMSUB_FLOOKUP_THM, finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `x = a` >> Cases_on `x = b` >> gvs[]
QED

Triviality range_phi_writes_commutes:
  ∀insts dfg bbs st succ rs out v.
    ¬MEM out (FLAT (MAP (λi. i.inst_outputs) insts)) ⇒
    range_phi_writes dfg bbs st succ insts (rs_write rs out v) =
    rs_write (range_phi_writes dfg bbs st succ insts rs) out v
Proof
  Induct >> simp[range_phi_writes_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[range_phi_writes_def] >>
  Cases_on `h.inst_outputs` >> simp[] >>
  Cases_on `t` >> gvs[] >>
  mp_tac (Q.SPECL [`rs`, `out`, `h'`, `v`,
    `range_phi_range dfg bbs st succ h`] rs_write_commutes) >>
  impl_tac >- simp[] >>
  disch_then SUBST1_TAC >> simp[]
QED

Triviality range_phi_write_sound:
  ∀rs env out r w.
    in_range_state rs env ∧ in_range r w ⇒
    in_range_state (rs_write rs out r) (env |+ (out,w))
Proof
  rw[in_range_state_def, rs_write_def,
     finite_mapTheory.DOMSUB_FLOOKUP_THM, finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `v = out` >> gvs[] >> metis_tac[]
QED

Triviality range_phi_writes_sound:
  ∀insts dfg bbs st succ rs s s'.
    EVERY inst_wf insts ∧
    (∀v. LENGTH (FILTER (λi. MEM v i.inst_outputs) insts) ≤ 1) ∧
    in_range_state rs s.vs_vars ∧
    (∀p. s.vs_prev_bb = SOME p ⇒
       in_range_state (range_edge_state dfg bbs st p succ) s.vs_vars) ∧
    eval_phis s insts = OK s' ⇒
    in_range_state (range_phi_writes dfg bbs st succ insts rs) s'.vs_vars
Proof
  Induct >> simp[range_phi_writes_def, eval_phis_def] >> rpt strip_tac >>
  `∀v. LENGTH (FILTER (λi. MEM v i.inst_outputs) insts) ≤ 1` by
    (rpt strip_tac >>
     qpat_x_assum `∀v. LENGTH (if _ then _ else _) ≤ 1` (qspec_then `v` mp_tac) >>
     Cases_on `MEM v h.inst_outputs` >> simp[]) >>
  Cases_on `h.inst_opcode = PHI` >> gvs[eval_phis_def, range_phi_writes_def] >>
  gvs[AllCaseEqs()] >>
  rename1 `eval_one_phi s h = SOME (out,w)` >>
  rename1 `eval_phis s insts = OK tail` >>
  `in_range_state (range_phi_writes dfg bbs st succ insts rs) tail.vs_vars` by
    (first_x_assum irule >> simp[] >> qexists_tac `s` >> simp[]) >>
  `h.inst_outputs = [out]` by
    (fs[eval_one_phi_def, AllCaseEqs()]) >>
  `phi_well_formed h.inst_operands` by gvs[inst_wf_def] >>
  `in_range (range_phi_range dfg bbs st succ h) w` by
    (irule range_phi_value_sound >> metis_tac[]) >>
  `FILTER (λi. MEM out i.inst_outputs) insts = []` by
    (qpat_x_assum `∀v. LENGTH (if _ then _ else _) ≤ 1`
        (qspec_then `out` mp_tac) >>
     Cases_on `FILTER (λi. MEM out i.inst_outputs) insts` >> simp[]) >>
  `¬MEM out (FLAT (MAP (λi. i.inst_outputs) insts))` by
    (CCONTR_TAC >> gvs[listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
     rename1 `MEM i insts` >>
     `MEM i (FILTER (λj. MEM out j.inst_outputs) insts)` by simp[listTheory.MEM_FILTER] >>
     pop_assum mp_tac >> PURE_ASM_REWRITE_TAC[] >> simp[]) >>
  gvs[update_var_def] >>
  asm_simp_tac std_ss [range_phi_writes_commutes] >>
  irule range_phi_write_sound >> simp[]
QED

Theorem eval_phis_range_sound:
  !fn bb s s_phi.
    wf_function fn /\
    MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    EVERY inst_wf bb.bb_instructions /\
    (∀v. LENGTH (FILTER (λi. MEM v i.inst_outputs) bb.bb_instructions) ≤ 1) /\
    eval_phis s bb.bb_instructions = OK s_phi /\
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label 0) s /\
    (∀p. s.vs_prev_bb = SOME p ⇒
       MEM p (cfg_preds_of (cfg_analyze fn) bb.bb_label) ∧
       in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
          (range_analyze fn) p bb.bb_label) s.vs_vars) ==>
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label
                  (phi_prefix_length bb.bb_instructions))
      (s_phi with vs_inst_idx := 0)
Proof
  rpt strip_tac >> mp_tac (Q.SPECL [`fn`, `bb.bb_label`, `bb`] range_fixpoint) >>
  simp[] >> strip_tac
  >- (mp_tac (Q.SPECL [`fn`, `bb`] range_unknown_block) >>
      impl_tac >- metis_tac[lookup_block_MEM] >>
      strip_tac >>
      `phi_prefix_length bb.bb_instructions ≤ LENGTH bb.bb_instructions` by
        simp[phi_prefix_length_le] >>
      gvs[range_sound_fempty]) >>
  gvs[range_sound_def] >>
  irule range_phi_writes_sound >> simp[] >> qexists_tac `s` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `∀p. s.vs_prev_bb = SOME p ⇒ _` drule >>
  strip_tac >>
  qpat_x_assum `∀p. MEM p _ ⇒ df_widen_boundary _ _ p = _` drule >>
  strip_tac >> fs[range_edge_state_def]
QED

(* ===== in_range_state monotonicity ===== *)

(* join_two is sound from right argument alone *)
Theorem range_join_two_sound_r:
  ∀s1 s2 env.
    in_range_state s2 env ⇒
    in_range_state (range_join_two s1 s2) env
Proof
  rw[in_range_state_def, range_join_two_def] >>
  `FINITE (FDOM s1 ∩ FDOM s2)` by
    simp[pred_setTheory.FINITE_INTER, finite_mapTheory.FDOM_FINITE] >>
  fs[finite_mapTheory.FLOOKUP_FUN_FMAP] >>
  (* Goal: in_range (vr_union (rs_lookup s1 v) (rs_lookup s2 v)) w *)
  `∃r2. FLOOKUP s2 v = SOME r2 ∧ in_range r2 w` by
    (fs[finite_mapTheory.FLOOKUP_DEF] >> res_tac >> metis_tac[]) >>
  `rs_lookup s2 v = r2` by
    simp[rs_lookup_def, finite_mapTheory.FLOOKUP_DEF] >>
  gvs[] >> irule in_range_union_r >> simp[]
QED

(* normalize preserves soundness *)
Theorem range_normalize_sound:
  ∀rs env.
    in_range_state rs env ⇒
    in_range_state (range_normalize rs) env
Proof
  rw[in_range_state_def, range_normalize_def,
     finite_mapTheory.FLOOKUP_DRESTRICT] >>
  res_tac
QED

(*
 * COUNTEREXAMPLE (range_analyze_block_sound without vs_inst_idx = 0):
 *
 * The original statement is universally quantified over s without
 * constraining s.vs_inst_idx.  It is FALSE when vs_inst_idx > 0:
 *
 *   Block bb = [x := Lit 1w, JMP lbl], entry block with no predecessors.
 *   Analysis: entry_state = FEMPTY, exit_state = {x : VR_Range 1 1}.
 *   State s with vs_inst_idx = 1, vs_vars = {x : 3w}.
 *     • in_range_state FEMPTY {x:3w} = T  (FEMPTY has no constraints)
 *     • exec_block skips instruction 0, executes JMP → OK s'
 *     • s'.vs_vars = {x:3w} (JMP preserves vars)
 *     • in_range_state {x:[1,1]} {x:3w} = F  (3 ∉ [1,1])
 *
 * FIX: added s.vs_inst_idx = 0 hypothesis.  All consumers call exec_block
 * after jump_to which sets vs_inst_idx := 0, so no downstream breakage.
 *)

(* Terminators returning OK preserve vs_vars (JMP/JNZ/DJMP use jump_to). *)
Triviality step_terminator_preserves_vs_vars[local]:
  ∀fuel ctx inst s s'.
    step_inst fuel ctx inst s = OK s' ∧
    is_terminator inst.inst_opcode ⇒
    s'.vs_vars = s.vs_vars
Proof
  rpt strip_tac >>
  rw[finite_mapTheory.FLOOKUP_EXT, FUN_EQ_THM] >>
  drule_all venomExecPropsTheory.step_terminator_preserves_vars >>
  disch_then (qspec_then `x` mp_tac) >>
  simp[lookup_var_def]
QED
Triviality step_range_sound[local]:
  ∀fuel ctx inst s s' rs dfg.
    step_inst fuel ctx inst s = OK s' ∧
    in_range_state rs s.vs_vars ∧
    (∀out. MEM out inst.inst_outputs ⇒
      ∀w. FLOOKUP s'.vs_vars out = SOME w ⇒ in_range (range_inst_range rs inst) w) ⇒
    in_range_state (range_evaluate_inst dfg inst rs) s'.vs_vars
Proof
  rpt gen_tac >> strip_tac >>
  `inst.inst_opcode ≠ PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  match_mp_tac range_evaluate_inst_sound >>
  qexists_tac `s.vs_vars` >> simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `is_terminator inst.inst_opcode`
      >- metis_tac[step_terminator_preserves_vs_vars] >>
      metis_tac[step_preserves_non_output_vars, lookup_var_def]) >>
  metis_tac[]
QED

(* range_transfer_opt always returns SOME *)
Theorem range_transfer_opt_some:
  ∀ctx inst acc. ∃rs. range_transfer_opt ctx inst acc = SOME rs
Proof
  rpt gen_tac >> Cases_on `acc` >>
  simp[range_transfer_opt_def]
QED

(* operand_range is sound for any successfully-evaluated operand *)
Theorem operand_range_sound:
  ∀rs s op w.
    in_range_state rs s.vs_vars ∧
    eval_operand op s = SOME w ⇒
    in_range (operand_range rs op) w
Proof
  rpt gen_tac >> Cases_on `op` >>
  simp[operand_range_def, eval_operand_def, lookup_var_def] >> rpt strip_tac
  >- (gvs[] >> simp[in_range_constant])
  >- (irule rs_lookup_in_range >> qexists_tac `s.vs_vars` >> fs[])
  >> simp[in_range_top]
QED

(* Equivalence between range_get_range and operand_range *)
Theorem range_get_range_eq_v:
  !ra lbl idx op.
    range_get_range ra lbl idx op =
    operand_range (range_at_inst ra lbl idx) op
Proof
  Cases_on `op` >> simp[range_get_range_def, operand_range_def]
QED

(* Specialized compare soundness (case expression doesn't reduce for irule) *)
val eval_range_compare_lt = Q.SPEC `LT` eval_range_compare_sound
  |> SIMP_RULE (srw_ss()) [];
val eval_range_compare_gt = Q.SPEC `GT` eval_range_compare_sound
  |> SIMP_RULE (srw_ss()) [];
val eval_range_compare_slt = Q.SPEC `SLT` eval_range_compare_sound
  |> SIMP_RULE (srw_ss()) [];
val eval_range_compare_sgt = Q.SPEC `SGT` eval_range_compare_sound
  |> SIMP_RULE (srw_ss()) [];

(* Pre-compose soundness theorems with GSYM wrapper-function defs so
   irule can match directly against exec_pure2 output (e.g. safe_div,
   evm_byte) without unfolding definitions in the goal. *)
val eval_range_div_composed = eval_range_div_sound
  |> REWRITE_RULE[GSYM venomExecSemanticsTheory.safe_div_def];
val eval_range_mod_composed = eval_range_mod_sound
  |> REWRITE_RULE[GSYM venomExecSemanticsTheory.safe_mod_def];
val eval_range_sdiv_composed = eval_range_sdiv_sound
  |> REWRITE_RULE[GSYM venomExecSemanticsTheory.safe_sdiv_def];
val eval_range_smod_composed = eval_range_smod_sound
  |> REWRITE_RULE[GSYM venomExecSemanticsTheory.safe_smod_def];
val eval_range_byte_composed = eval_range_byte_sound
  |> REWRITE_RULE[GSYM venomExecSemanticsTheory.evm_byte_def];

Triviality range_xor_sound:
  ∀rs op1 op2 s w1 w2.
    in_range_state rs s.vs_vars ∧
    eval_operand op1 s = SOME w1 ∧ eval_operand op2 s = SOME w2 ⇒
    in_range
      (if (case op1 of Var _ => op1 = op2 | _ => F)
       then if vr_is_bottom (operand_range rs op1) then VR_Bottom else vr_constant 0
       else eval_range_xor (operand_range rs op1) (operand_range rs op2))
      (word_xor w1 w2)
Proof
  rpt strip_tac >>
  imp_res_tac operand_range_sound >>
  IF_CASES_TAC
  >- (Cases_on `op1` >> gvs[] >>
      rename1 `eval_operand (Var x) s = SOME w1` >>
      `¬vr_is_bottom (operand_range rs (Var x))` by
        (Cases_on `operand_range rs (Var x)` >> gvs[vr_is_bottom_def, in_range_bottom]) >>
      gvs[wordsTheory.WORD_XOR_CLAUSES, in_range_constant,
          integer_wordTheory.word_0_w2i]) >>
  metis_tac[eval_range_xor_sound]
QED

(* Efficiently unfold step_inst_base when opcode is known.
   Uses SIMP_RULE with both step_inst_base_def and opc equation
   to reduce to exec_pure2/exec_pure1/etc in ~0.27s per opcode. *)
val step_base_unfold_tac =
  qpat_x_assum `inst.inst_opcode = _`
    (fn opc_th =>
      qpat_x_assum `step_inst_base _ _ = OK _`
        (fn base_th =>
          let val th = SIMP_RULE (srw_ss()) [step_inst_base_def, opc_th] base_th
          in ASSUME_TAC opc_th >> ASSUME_TAC th end));

(* bool_to_word b = if b then 1w else 0w — needed because step_inst_base
   uses bool_to_word but soundness theorems use if-then-else *)
val bool_to_word_if = prove(
  ``bool_to_word b = if b then (1w:256 word) else 0w``,
  Cases_on `b` >> simp[venomExecSemanticsTheory.bool_to_word_def]);

fun exec_pure2_range_tac th =
  step_base_unfold_tac
  >> imp_res_tac exec_pure2_output
  >> imp_res_tac operand_range_sound
  >> gvs[finite_mapTheory.FLOOKUP_UPDATE, bool_to_word_if,
         integer_wordTheory.WORD_LTi, integer_wordTheory.WORD_GTi]
  >> simp[range_inst_range_def, eval_range_def]
  >> irule th >> rpt conj_tac >> gvs[];

fun exec_pure1_range_tac th =
  step_base_unfold_tac
  >> imp_res_tac exec_pure1_output
  >> imp_res_tac operand_range_sound
  >> gvs[finite_mapTheory.FLOOKUP_UPDATE, bool_to_word_if]
  >> simp[range_inst_range_def, eval_range_def]
  >> irule th >> gvs[];

val assign_range_tac =
  step_base_unfold_tac
  >> BasicProvers.every_case_tac >> fs[]
  >> imp_res_tac operand_range_sound
  >> gvs[update_var_def, finite_mapTheory.FLOOKUP_UPDATE]
  >> simp[range_inst_range_def]
  >> gvs[];

(* Rewrite: case l of [] => c | _::_ => c  ==>  c
   Can't be stated as a HOL quotation (parser reduces it). Built at SML level. *)
val list_case_const_vr = prove(
  mk_forall(mk_var("l", ``:'a list``),
    mk_eq(
      list_mk_comb(Term.inst [beta |-> ``:value_range``] ``list_CASE``,
        [mk_var("l", ``:'a list``), mk_var("c", ``:value_range``),
         mk_abs(mk_var("h",alpha), mk_abs(mk_var("t",``:'a list``),
           mk_var("c",``:value_range``)))]),
      mk_var("c", ``:value_range``))),
  Cases_on `l` >> simp[]);

val range_non_invoke_base_tac =
  `step_inst_base inst s = OK r` by fs[step_inst_non_invoke] >>
  rpt strip_tac;

Triviality step_eval_range_sound[local]:
  ∀fuel ctx inst s r rs.
    step_inst fuel ctx inst s = OK r ∧
    MEM out inst.inst_outputs ∧
    in_range_state rs s.vs_vars ⇒
    ∀w. FLOOKUP r.vs_vars out = SOME w ⇒ in_range (range_inst_range rs inst) w
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `range_inst_range rs inst = VR_Top`
  >- simp[in_range_top] >>
  Cases_on `inst.inst_opcode` >>
  fs[range_inst_range_def, eval_range_def, list_case_const_vr, in_range_top]  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_add_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_sub_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_mul_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_div_composed)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_sdiv_composed)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_mod_composed)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_smod_composed)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_eq_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_compare_lt)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_compare_gt)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_compare_slt)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_compare_sgt)
  >- (range_non_invoke_base_tac >> exec_pure1_range_tac eval_range_iszero_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_and_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_or_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac range_xor_sound >>
      qexists_tac `s` >> simp[])
  >- (range_non_invoke_base_tac >> exec_pure1_range_tac eval_range_not_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_shl_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_shr_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_sar_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_signextend_sound)
  >- (range_non_invoke_base_tac >> exec_pure2_range_tac eval_range_byte_composed)
  >> (range_non_invoke_base_tac >> assign_range_tac)
QED

(* Per-instruction soundness: wraps step_range_sound + step_eval_range_sound
   for all output structures. Avoids nested >- in main theorem. *)
Theorem per_inst_range_sound:
  ∀fn fuel ctx inst rs_val s_pre s_post.
    step_inst fuel ctx inst s_pre = OK s_post ∧
    in_range_state rs_val s_pre.vs_vars ⇒
    in_range_state (range_evaluate_inst (dfg_build_function fn) inst rs_val)
                   s_post.vs_vars
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac (INST_TYPE [alpha |-> ``:dfg_analysis``] step_range_sound) >>
  qexistsl_tac [`fuel`, `ctx`, `s_pre`] >> simp[] >>
  rpt strip_tac >>
  drule_all step_eval_range_sound >> simp[]
QED

Theorem range_get_range_sound:
  ∀ra lbl idx op w env.
    in_range_state (range_at_inst ra lbl idx) env ∧
    (∀v. op = Var v ⇒ FLOOKUP env v = SOME w) ∧
    (∀v. op = Lit v ⇒ w = v) ⇒
    in_range (range_get_range ra lbl idx op) w
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `op` >>
  simp[range_get_range_def, in_range_top, in_range_constant,
       rs_lookup_def] >>
  TRY (CASE_TAC >> simp[in_range_top]) >>
  fs[in_range_state_def] >> res_tac
QED

(* ===== Successor entry soundness infrastructure ===== *)

Triviality range_fold_join_sound:
  ∀states acc env.
    in_range_state acc env ⇒ in_range_state (FOLDL range_join_two acc states) env
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[range_join_two_sound_l]
QED

Triviality range_fold_join_member_sound:
  ∀states acc env rs.
    MEM rs states ∧ in_range_state rs env ⇒
    in_range_state (FOLDL range_join_two acc states) env
Proof
  Induct >> simp[] >> rpt strip_tac
  >- (irule range_fold_join_sound >> metis_tac[range_join_two_sound_r]) >>
  first_x_assum irule >> metis_tac[]
QED

Theorem range_join_states_sound:
  ∀states rs env.
    MEM rs states ∧ in_range_state rs env ⇒
    in_range_state (range_join_states states) env
Proof
  Cases >> simp[range_join_states_def] >> rpt strip_tac >>
  irule range_normalize_sound
  >- (irule range_fold_join_sound >> gvs[]) >>
  irule range_fold_join_member_sound >> metis_tac[]
QED

(* ===== range_apply_condition_sound ===== *)

Triviality dfg_eq_literal_constraints[local]:
  !env lhs rhs.
    (!u wu wl. lhs = Var u /\ rhs = Lit wl /\
               FLOOKUP env u = SOME wu ==> wu = wl) /\
    (!u wu wl. rhs = Var u /\ lhs = Lit wl /\
               FLOOKUP env u = SOME wu ==> wu = wl) ==>
    !v literal. (lhs = Var v /\ rhs = Lit literal \/
                 rhs = Var v /\ lhs = Lit literal) ==>
      !actual. FLOOKUP env v = SOME actual ==> actual = literal
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[]
QED

(* Soundness of range_apply_condition: if the DFG accurately reflects
   the execution state, and the condition operand's truth value matches
   is_true, then applying the condition refinement preserves in_range_state. *)
Theorem range_apply_condition_sound:
  !fuel dfg op is_true rs env.
    in_range_state rs env /\
    dfg_sound dfg env /\
    (!v. op = Var v ==> ?w. FLOOKUP env v = SOME w /\
                             (is_true = (w <> 0w))) ==>
    in_range_state (range_apply_condition dfg fuel op is_true rs) env
Proof
  Induct >> simp[range_apply_condition_def]
  \\ rpt strip_tac
  \\ Cases_on `op` >> simp[range_apply_condition_def]
  \\ gvs[]
  \\ Cases_on `dfg_get_def dfg s` >> simp[]
  \\ `dfg_entry_base_sound env s x` by metis_tac[dfg_sound_def, FDOM_FLOOKUP]
  \\ IF_CASES_TAC >> gvs[]
  (* ASSIGN *)
  >- (Cases_on `x.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >>
      first_x_assum irule >> rpt conj_tac
      >- (rpt strip_tac >> Cases_on `h` >> gvs[] >>
          gvs[dfg_entry_base_sound_def] >> qexists_tac `w` >> gvs[])
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC)
  \\ IF_CASES_TAC >> gvs[]
  (* ISZERO *)
  >- (Cases_on `x.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >>
      Cases_on `h` >> simp[] >>
      irule range_apply_iszero_sound >> simp[] >>
      rpt strip_tac >>
      qpat_x_assum `dfg_entry_base_sound _ _ _` (mp_tac o el 2 o
        CONJUNCTS o PURE_REWRITE_RULE [dfg_entry_base_sound_def]) >>
      simp[] >> disch_then drule >> simp[])
  \\ IF_CASES_TAC >> gvs[]
  (* EQ *)
  >- (Cases_on `x.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >>
      Cases_on `t'` >> simp[] >>
      irule range_apply_eq_sound >> simp[] >>
      strip_tac >>
      qpat_x_assum `dfg_entry_base_sound _ _ _` (mp_tac o el 3 o
        CONJUNCTS o PURE_REWRITE_RULE [dfg_entry_base_sound_def]) >>
      simp[] >> strip_tac >>
      rpt conj_tac
      >- (rpt strip_tac >> gvs[] >> res_tac >> gvs[])
      >- (qspecl_then [`env`, `h`, `h'`] mp_tac
            dfg_eq_literal_constraints >>
          impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
          simp[]))
  \\ IF_CASES_TAC
  (* COMPARE: LT/GT/SLT/SGT *)
  >- (gvs[] >>
      Cases_on `x.inst_operands` >> simp[] >>
      Cases_on `t` >> simp[] >>
      Cases_on `t'` >> simp[] >>
      irule range_apply_compare_sound >> simp[] >>
      (rpt conj_tac >> rpt strip_tac >>
       qpat_x_assum `dfg_entry_base_sound _ _ _` (mp_tac o el 4 o
         CONJUNCTS o PURE_REWRITE_RULE [dfg_entry_base_sound_def]) >>
       simp[] >> disch_then drule >> simp[]))
  (* Default: identity *)
  \\ simp[]
QED

(* range_branch_refine preserves in_range_state soundness when dfg_sound holds.
   The JNZ condition truth value must match the branch direction. *)
Theorem range_branch_refine_sound:
  !dfg bbs pred succ rs env.
    in_range_state rs env /\
    dfg_sound dfg env /\
    (* JNZ condition matches the branch direction *)
    (!bb cond_op true_lbl false_lbl.
       lookup_block pred bbs = SOME bb /\
       bb.bb_instructions <> [] /\
       (LAST bb.bb_instructions).inst_opcode = JNZ /\
       (LAST bb.bb_instructions).inst_operands =
         [cond_op; Label true_lbl; Label false_lbl] ==>
       (!v. cond_op = Var v ==>
            ?w. FLOOKUP env v = SOME w /\
                ((succ = true_lbl) ==> w <> 0w) /\
                ((succ = false_lbl) ==> w = 0w))) ==>
    in_range_state (range_branch_refine dfg bbs pred succ rs) env
Proof
  rpt strip_tac >>
  simp[range_branch_refine_def] >>
  Cases_on `lookup_block pred bbs` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `x.bb_instructions <> []` by fs[listTheory.NULL_EQ] >>
  Cases_on `(LAST x.bb_instructions).inst_opcode = JNZ` >> simp[] >>
  Cases_on `(LAST x.bb_instructions).inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >>
  Cases_on `t'` >> simp[] >>
  Cases_on `h'` >> simp[] >>
  Cases_on `h''` >> simp[] >>
  Cases_on `t` >> simp[] >>
  (* Instantiate the JNZ hypothesis *)
  first_x_assum (qspecl_then [`x`, `h`, `s`, `s'`] mp_tac) >>
  simp[] >> strip_tac >>
  IF_CASES_TAC >> gvs[]
  >- ((* true branch: s = succ *)
      irule range_apply_condition_sound >> simp[] >>
      rpt strip_tac >> res_tac >> qexists_tac `w` >> gvs[])
  >>
  IF_CASES_TAC >> gvs[]
  >- ((* false branch: s' = succ *)
      irule range_apply_condition_sound >> simp[] >>
      rpt strip_tac >> res_tac >> qexists_tac `w` >> gvs[])
QED
