(*
 * Base Pointer Analysis — Convergence
 *
 * bp_analyze iterates bp_one_pass from FEMPTY with df_iterate (WHILE).
 * Each transfer joins its pointer candidates with those already recorded
 * for the output. Each changing pass strictly increases a bounded rank.
 * The orbit lemmas establish finite convergence from FEMPTY without SSA.
 *
 * Under ssa_form, the theorems below show:
 *   bp_analyze_terminates — finitely many passes reach bp_analyze,
 *                           which is a fixpoint
 *   bp_analyze_fixpoint   — one more pass leaves bp_analyze unchanged
 *   bp_analyze_invariant  — a property of FEMPTY preserved by every pass
 *                           holds of bp_analyze
 *)

Theory basePtrConvergence
Ancestors
  basePtrConvergenceOrbit basePtrDefs dfIterateDefs dfIterateProofs venomWf venomInst
  finite_map list arithmetic

Theorem bp_analyze_terminates:
  !cfg fn.
    ssa_form fn ==>
    ?n. bp_analyze cfg fn =
          FUNPOW (\r. SND (bp_one_pass fn cfg.cfg_dfs_pre r)) n FEMPTY /\
        SND (bp_one_pass fn cfg.cfg_dfs_pre (bp_analyze cfg fn)) =
          bp_analyze cfg fn
Proof
  rpt strip_tac >> simp[bp_analyze_def] >>
  metis_tac[bp_pass_iterate_orbit, bp_pass_iterate_fixpoint]
QED

Theorem bp_analyze_fixpoint:
  !cfg fn.
    ssa_form fn ==>
    SND (bp_one_pass fn cfg.cfg_dfs_pre (bp_analyze cfg fn)) =
      bp_analyze cfg fn
Proof
  metis_tac[bp_analyze_terminates]
QED

Theorem bp_analyze_invariant_general:
  !cfg fn P.
    P FEMPTY /\
    (!r. P r ==> P (SND (bp_one_pass fn cfg.cfg_dfs_pre r))) ==>
    P (bp_analyze cfg fn)
Proof
  rpt strip_tac >>
  `?n. bp_analyze cfg fn =
      FUNPOW (\r. SND (bp_one_pass fn cfg.cfg_dfs_pre r)) n FEMPTY` by
    (simp[bp_analyze_def] >> metis_tac[bp_pass_iterate_orbit]) >>
  `!n. P (FUNPOW (\r. SND (bp_one_pass fn cfg.cfg_dfs_pre r)) n FEMPTY)` by
    (Induct >> simp[FUNPOW_SUC]) >>
  metis_tac[]
QED

Theorem bp_analyze_invariant:
  !cfg fn P.
    ssa_form fn /\ P FEMPTY /\
    (!r. P r ==> P (SND (bp_one_pass fn cfg.cfg_dfs_pre r))) ==>
    P (bp_analyze cfg fn)
Proof
  metis_tac[bp_analyze_invariant_general]
QED

Theorem bp_analyze_map_wf:
  bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn))
    (bp_analyze cfg fn)
Proof
  irule bp_analyze_invariant_general >> simp[bp_one_pass_inv]
QED
