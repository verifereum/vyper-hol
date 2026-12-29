(*
 * Remove Unused — OWHILE iteration correctness under wf_ssa.
 *
 * Depends on removeUnusedStructProofs for rusp_preserves_all and
 * removeUnusedSsaProofs for nop_output_not_used_as_operand.
 *
 * Key theorems reconstruct source GAS oracles through finite OWHILE
 * iteration, preserving nonzero budgets and low-fuel Error reflection.
 *)

Theory removeUnusedFnProofs
Ancestors
  removeUnusedStructProofs removeUnusedGasProofs
  removeUnusedSsaProofs
  removeUnusedProofs removeUnusedDefs
  passSimulationDefs passSimulationProps analysisSimProps
  livenessProofs livenessDefs
  dfAnalyzeDefs dfAnalyzeProps dfHelperProps
  venomInstProps venomWf venomExecProps venomWfProps passTransform
  stateEquiv stateEquivProps stateEquivProofs
  execEquivProps cfgTransformProps cfgDefs
  passSharedDefs passSharedProps
  venomInst venomState venomExecSemantics
  indexedLists cfgAnalysisProps pointerConfinedDefs
  worklistDefs
  list rich_list combin

(* ===== Self-contained OWHILE correctness under SSA ===== *)

(* Abbreviations for readability *)
val G_def = ``\g:ir_function. remove_unused_single_pass_with preserve g <> g``;
val f_def = ``remove_unused_single_pass_with preserve``;

(* OWHILE iteration preserves wf, SSA, entry label; fn_all_outputs only shrinks *)
Theorem owhile_preserves_bundle:
  !x y.
    OWHILE ^G_def ^f_def x = SOME y ==>
    wf_function x /\ fn_inst_wf x /\ wf_ssa x /\
    ssa_form x /\ nop_outputs_empty x ==>
    wf_function y /\ fn_inst_wf y /\ wf_ssa y /\
    ssa_form y /\ nop_outputs_empty y /\
    fn_all_outputs y SUBSET fn_all_outputs x /\
    fn_entry_label y = fn_entry_label x
Proof
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  simp_tac std_ss [BETA_THM] >>
  rpt conj_tac
  >- (rpt strip_tac >> simp[pred_setTheory.SUBSET_REFL])
  >> rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  (* IH: bundle(f(x)) ==> bundle(y) /\ outputs(y) <= outputs(f(x)) *)
  (* Need: bundle(y) /\ outputs(y) <= outputs(x) *)
  `wf_function (remove_unused_single_pass_with preserve x) /\
   fn_inst_wf (remove_unused_single_pass_with preserve x) /\
   wf_ssa (remove_unused_single_pass_with preserve x) /\
   ssa_form (remove_unused_single_pass_with preserve x) /\
   nop_outputs_empty (remove_unused_single_pass_with preserve x)` by
    metis_tac[rusp_preserves_all] >>
  fs[] >>
  metis_tac[removeUnusedProofsTheory.rusp_all_outputs_subset,
            pred_setTheory.SUBSET_TRANS, rusp_preserves_entry_label]
QED


(* nop_outputs of a function in the OWHILE chain is a subset of the eliminated variable set *)
Theorem nop_outputs_subset_elim[local]:
  !fn x result.
    remove_unused_single_pass_with preserve x <> x ==>
    OWHILE ^G_def ^f_def x = SOME result ==>
    wf_function x /\ fn_inst_wf x /\ wf_ssa x /\
    ssa_form x /\ nop_outputs_empty x ==>
    fn_all_outputs x SUBSET fn_all_outputs fn ==>
    single_pass_nop_outputs preserve x SUBSET
      (fn_all_outputs fn DIFF fn_all_outputs result)
Proof
  rpt strip_tac >>
  simp[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_DIFF] >>
  rpt strip_tac >| [
  (* x' IN fn_all_outputs fn: nop_outputs x <= fn_all_outputs x <= fn_all_outputs fn *)
  imp_res_tac (SRULE [pred_setTheory.SUBSET_DEF]
    removeUnusedProofsTheory.nop_outputs_subset_all_outputs) >>
  metis_tac[pred_setTheory.SUBSET_DEF],
  (* x' NOTIN fn_all_outputs result *)
    (* Step 1: nop_outputs x are not in fn_all_outputs(rusp x) *)
    `x' NOTIN fn_all_outputs (remove_unused_single_pass_with preserve x)` by
      metis_tac[removeUnusedProofsTheory.nop_outputs_not_in_rusp] >>
    (* Step 2: OWHILE tail gives result from rusp x *)
    `OWHILE ^G_def ^f_def (remove_unused_single_pass_with preserve x) =
       SOME result` by (
      qpat_x_assum `OWHILE _ _ x = SOME result` mp_tac >>
      simp_tac std_ss [Once WhileTheory.OWHILE_THM, BETA_THM] >>
      simp[]) >>
    (* Step 3: bundle preserved for rusp x *)
    `wf_function (remove_unused_single_pass_with preserve x) /\
     fn_inst_wf (remove_unused_single_pass_with preserve x) /\
     wf_ssa (remove_unused_single_pass_with preserve x) /\
     ssa_form (remove_unused_single_pass_with preserve x) /\
     nop_outputs_empty (remove_unused_single_pass_with preserve x)` by
      metis_tac[rusp_preserves_all] >>
    (* Step 4: fn_all_outputs result <= fn_all_outputs(rusp x) by owhile_preserves_bundle *)
    `fn_all_outputs result SUBSET fn_all_outputs (remove_unused_single_pass_with preserve x)` by
      metis_tac[owhile_preserves_bundle] >>
    (* Step 5: x' not in result outputs *)
    metis_tac[pred_setTheory.SUBSET_DEF]
  ]
QED


Theorem remove_unused_owhile_reachable_ind[local]:
  !G f P.
    (!x. ~G x ==> P x x) /\
    (!x y. G x /\ OWHILE G f (f x) = SOME y /\ P (f x) y ==> P x y) ==>
    !x y. OWHILE G f x = SOME y ==> P x y
Proof
  rpt gen_tac >> strip_tac >>
  `!x y. OWHILE G f x = SOME y ==>
    OWHILE G f x = SOME y /\ P x y` by
    (ho_match_mp_tac WhileTheory.OWHILE_IND >> conj_tac >>
     rpt strip_tac >> simp[Once WhileTheory.OWHILE_THM] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem remove_unused_owhile_permanent_error_reconstruction_with:
  !x y. OWHILE ^G_def ^f_def x = SOME y ==>
    !ctx s.
      preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
      wf_function x /\ fn_inst_wf x /\ wf_ssa x /\ ssa_form x /\
      nop_outputs_empty x /\
      s.vs_inst_idx = 0 /\
      (!fuel. ?e. run_blocks fuel ctx y s = Error e) ==>
      ?gs:(256 word) list.
        LENGTH (FILTER (\w. w <> 0w) gs) <=
          LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
        !fuel. ?e. run_blocks fuel ctx x (s with vs_gas_readings := gs) = Error e
Proof
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  simp_tac std_ss [BETA_THM] >> conj_tac
  >- (rpt strip_tac >> qexists_tac `s.vs_gas_readings` >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function (remove_unused_single_pass_with preserve x) /\
   fn_inst_wf (remove_unused_single_pass_with preserve x) /\
   wf_ssa (remove_unused_single_pass_with preserve x) /\
   ssa_form (remove_unused_single_pass_with preserve x) /\
   nop_outputs_empty (remove_unused_single_pass_with preserve x)` by
    metis_tac[rusp_preserves_all] >>
  `?hs:(256 word) list.
     LENGTH (FILTER (\w. w <> 0w) hs) <=
       LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
     !fuel. ?e. run_blocks fuel ctx (remove_unused_single_pass_with preserve x)
       (s with vs_gas_readings := hs) = Error e` by metis_tac[] >>
  `?gs:(256 word) list.
     LENGTH (FILTER (\w. w <> 0w) gs) <= LENGTH (FILTER (\w. w <> 0w) hs) /\
     !fuel. ?e. run_blocks fuel ctx x (s with vs_gas_readings := gs) = Error e` by
    (qspecl_then [`ctx`, `x`, `s`, `s with vs_gas_readings := hs`] mp_tac
       remove_unused_single_pass_permanent_error_reconstruction >>
     simp[stateEquivPropsTheory.state_equiv_refl]) >>
  qexists_tac `gs` >> simp[] >> decide_tac
QED

Theorem remove_unused_owhile_finite_reconstruction:
  !x y. OWHILE ^G_def ^f_def x = SOME y ==>
    !N ctx s.
      preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
      wf_function x /\ fn_inst_wf x /\ wf_ssa x /\ ssa_form x /\
      nop_outputs_empty x /\
      s.vs_inst_idx = 0 /\ ~(?e. run_blocks N ctx y s = Error e) ==>
      ?gs:(256 word) list.
        LENGTH (FILTER (\w. w <> 0w) gs) <=
          LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
        ((!fuel. ?e. run_blocks fuel ctx x (s with vs_gas_readings := gs) = Error e) \/
         lift_result (state_equiv (fn_all_outputs x DIFF fn_all_outputs y))
           (execution_equiv (fn_all_outputs x DIFF fn_all_outputs y))
           (execution_equiv (fn_all_outputs x DIFF fn_all_outputs y))
           (run_blocks N ctx x (s with vs_gas_readings := gs))
           (run_blocks N ctx y s)) /\
        (!k. k <= N /\ (?e. run_blocks k ctx y s = Error e) ==>
          ?e. run_blocks k ctx x (s with vs_gas_readings := gs) = Error e)
Proof
  ho_match_mp_tac remove_unused_owhile_reachable_ind >>
  simp_tac std_ss [BETA_THM] >> conj_tac
  >- (rpt strip_tac >> qexists_tac `s.vs_gas_readings` >>
      simp[removeUnusedProofsTheory.lift_result_refl_state_equiv]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function (remove_unused_single_pass_with preserve x) /\
   fn_inst_wf (remove_unused_single_pass_with preserve x) /\
   wf_ssa (remove_unused_single_pass_with preserve x) /\
   ssa_form (remove_unused_single_pass_with preserve x) /\
   nop_outputs_empty (remove_unused_single_pass_with preserve x)` by
    metis_tac[rusp_preserves_all] >>
  suspend "step"
QED

Resume remove_unused_owhile_finite_reconstruction[step]:
  `OWHILE ^G_def ^f_def x = SOME y` by
    (simp[Once WhileTheory.OWHILE_THM] >> first_assum ACCEPT_TAC) >>
  `single_pass_nop_outputs preserve x SUBSET (fn_all_outputs x DIFF fn_all_outputs y)` by
    (irule nop_outputs_subset_elim >> simp[]) >>
  `fn_all_outputs (remove_unused_single_pass_with preserve x) DIFF fn_all_outputs y SUBSET
      (fn_all_outputs x DIFF fn_all_outputs y)` by
    (mp_tac (Q.SPEC `x` removeUnusedProofsTheory.rusp_all_outputs_subset) >>
     pred_setLib.SET_TAC[]) >>
  qpat_x_assum `!N ctx s. _` (qspecl_then [`N`, `ctx`, `s`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `hs` strip_assume_tac)
  >- (qspecl_then [`ctx`, `x`, `s`, `s with vs_gas_readings := hs`] mp_tac
        remove_unused_single_pass_permanent_error_reconstruction >>
      simp[stateEquivPropsTheory.state_equiv_refl] >>
      disch_then (qx_choose_then `gs` strip_assume_tac) >>
      qexists_tac `gs` >> simp[] >> decide_tac) >>
  qpat_x_assum `remove_unused_single_pass_with preserve x <> x` kall_tac >>
  qpat_x_assum `OWHILE _ _ x = SOME y` kall_tac >>
  qpat_x_assum `OWHILE _ _ (remove_unused_single_pass_with preserve x) = SOME y` kall_tac >>
  qpat_x_assum `wf_function (remove_unused_single_pass_with preserve x)` kall_tac >>
  qpat_x_assum `fn_inst_wf (remove_unused_single_pass_with preserve x)` kall_tac >>
  qpat_x_assum `wf_ssa (remove_unused_single_pass_with preserve x)` kall_tac >>
  qpat_x_assum `ssa_form (remove_unused_single_pass_with preserve x)` kall_tac >>
  qpat_x_assum `nop_outputs_empty (remove_unused_single_pass_with preserve x)` kall_tac >>
  suspend "tail"
QED

Resume remove_unused_owhile_finite_reconstruction[tail]:
  `~(?e. run_blocks N ctx (remove_unused_single_pass_with preserve x)
       (s with vs_gas_readings := hs) = Error e)` by
    (Cases_on `run_blocks N ctx (remove_unused_single_pass_with preserve x)
       (s with vs_gas_readings := hs)` >>
     Cases_on `run_blocks N ctx y s` >> gvs[lift_result_def]) >>
  gvs[] >>
  qspecl_then [`N`, `ctx`, `x`, `s`, `s with vs_gas_readings := hs`] mp_tac
    remove_unused_single_pass_finite_reconstruction >>
  simp[stateEquivPropsTheory.state_equiv_refl] >>
  disch_then (qx_choose_then `gs` strip_assume_tac)
  >- (qexists_tac `gs` >> simp[] >> decide_tac) >>
  qexists_tac `gs` >> conj_tac >- decide_tac >>
  reverse conj_tac >- metis_tac[] >>
  disj2_tac >>
  irule passSimulationProofsTheory.lift_result_trans_proof >>
  conj_tac >- metis_tac[stateEquivPropsTheory.execution_equiv_trans] >>
  conj_tac >- metis_tac[stateEquivPropsTheory.state_equiv_trans] >>
  conj_tac >- metis_tac[stateEquivPropsTheory.execution_equiv_trans] >>
  qexists_tac `run_blocks N ctx (remove_unused_single_pass_with preserve x)
    (s with vs_gas_readings := hs)` >> conj_tac >>
  irule removeUnusedProofsTheory.lift_result_weaken_vars >>
  goal_assum (drule_at Any) >> simp[]
QED

Finalise remove_unused_owhile_finite_reconstruction


val erased = ``\inst fn. function_map_transform
  (block_map_transform (\i. if i = inst then mk_nop_inst inst else i)) fn``;
val out_mem = ``\v fn. ?i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs``;

Triviality output_member:
  v IN fn_all_outputs fn <=> ^out_mem v fn
Proof
  simp[fn_all_outputs_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality erased_clean_members:
  MEM i (fn_insts (clear_nops_function (^erased inst fn))) <=>
  i.inst_opcode <> NOP /\ i <> inst /\ MEM i (fn_insts fn)
Proof
  simp[BETA_RULE remove_unused_clear_replacement, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]
QED

Triviality erasure_gas_setup:
  remove_unused_inst_with preserve (fn_used_vars raw) inst <> inst /\
  wf_function fn /\ ssa_form fn /\
  fn = clear_nops_function raw /\ fn' = clear_nops_function (^erased inst raw) ==>
  fn_all_outputs fn' SUBSET fn_all_outputs fn /\
  (?lr. (!lbl. lookup_block lbl fn'.fn_blocks =
       OPTION_MAP (\bb. clear_nops_block (remove_unused_block_with preserve lr bb))
         (lookup_block lbl fn.fn_blocks)) /\
       (!bb. MEM bb fn.fn_blocks ==>
         block_nop_outputs preserve lr bb SUBSET (fn_all_outputs fn DIFF fn_all_outputs fn'))) /\
  (!bb i v. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
     MEM (Var v) i.inst_operands ==> v NOTIN (fn_all_outputs fn DIFF fn_all_outputs fn'))
Proof
  BETA_TAC >> strip_tac >>
  `fn' = clear_nops_function (^erased inst fn)` by
    metis_tac[BETA_RULE remove_unused_clear_replacement_commutes] >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!i. MEM i (fn_insts fn') <=> i.inst_opcode <> NOP /\ i <> inst /\ MEM i (fn_insts fn)` by
    metis_tac[BETA_RULE erased_clean_members] >>
  `~preserve inst.inst_opcode /\ is_removable inst /\
   EVERY (\v. ~MEM v (fn_used_vars raw)) inst.inst_outputs` by
    (qpat_x_assum `remove_unused_inst_with _ _ _ <> _` mp_tac >>
     rw[remove_unused_inst_with_def] >> gvs[]) >>
  `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> NOP /\ MEM i (fn_insts raw)` by
    (simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, clear_nops_function_def, clear_nops_block_def,
          MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  `!v. v IN fn_all_outputs fn DIFF fn_all_outputs fn' <=> MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs` by
    (simp_tac (srw_ss()) [pred_setTheory.IN_DIFF, BETA_RULE output_member] >> gen_tac >> eq_tac >> rpt strip_tac
     >- metis_tac[] >- metis_tac[] >>
     Cases_on `MEM i (fn_insts fn')` >> simp[] >> Cases_on `MEM v i.inst_outputs` >> simp[] >>
     metis_tac[ssa_form_output_unique, venomFnInstsProofsTheory.fn_insts_mem_block]) >>
  conj_tac >- (simp[pred_setTheory.SUBSET_DEF, BETA_RULE output_member] >> metis_tac[]) >>
  reverse conj_tac
  >- (rpt strip_tac >> fs[MEM_fn_used_vars, EVERY_MEM] >>
      metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  drule_all (BETA_RULE remove_unused_replace_as_round) >> strip_tac >>
  qexists_tac `lr` >> conj_tac
  >- (rpt gen_tac >>
      qpat_assum `fn' = clear_nops_function (function_map_transform _ fn)` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      simp_tac (srw_ss()) [clear_nops_function_def, function_map_transform_def, MAP_MAP_o,
           combinTheory.o_DEF, passSimulationProofsTheory.lookup_block_map_proof,
           clear_nops_block_def, block_map_transform_def] >>
      Cases_on `lookup_block lbl fn.fn_blocks` >> simp_tac (srw_ss()) [] >>
      `MEM x fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
      qpat_x_assum `!bb. MEM bb _ ==> remove_unused_block_with _ _ _ = _` drule >>
      simp_tac (srw_ss()) [clear_nops_block_def, block_map_transform_def]) >>
  simp[pred_setTheory.SUBSET_DEF] >> rpt strip_tac >>
  metis_tac[BETA_RULE remove_unused_round_outputs, venomFnInstsProofsTheory.MEM_fn_insts]
QED

val budget = ``\(gs:256 word list) (hs:256 word list).
  LENGTH (FILTER (\w. w <> 0w) gs) <= LENGTH (FILTER (\w. w <> 0w) hs)``;
val errors = ``\n ctx fn s. ?e. run_blocks n ctx fn s = Error e``;
val replay_ok = ``\ctx n fn dst s (gs:256 word list).
  lift_result (state_equiv (fn_all_outputs fn DIFF fn_all_outputs dst))
    (execution_equiv (fn_all_outputs fn DIFF fn_all_outputs dst))
    (execution_equiv (fn_all_outputs fn DIFF fn_all_outputs dst))
    (run_blocks n ctx fn (s with vs_gas_readings := gs)) (run_blocks n ctx dst s)``;
val replay_error = ``\ctx fn dst. !n s. s.vs_inst_idx = 0 /\ ^errors n ctx dst s ==>
  ?gs. ^budget gs s.vs_gas_readings /\ ^errors n ctx fn (s with vs_gas_readings := gs)``;
val replay_finite = ``\ctx fn dst. !n s. s.vs_inst_idx = 0 /\ ~(^errors n ctx dst s) ==>
  ?gs. ^budget gs s.vs_gas_readings /\
    ((!fuel. ^errors fuel ctx fn (s with vs_gas_readings := gs)) \/ ^replay_ok ctx n fn dst s gs) /\
    (!k. k <= n /\ ^errors k ctx dst s ==> ^errors k ctx fn (s with vs_gas_readings := gs))``;

Triviality replay_permanent:
  ^replay_error ctx fn dst /\ s.vs_inst_idx = 0 /\ (!n. ^errors n ctx dst s) ==>
  ?gs. ^budget gs s.vs_gas_readings /\ !n. ^errors n ctx fn (s with vs_gas_readings := gs)
Proof
  BETA_TAC >> strip_tac >> ho_match_mp_tac remove_unused_sparse_oracle_compactness >> conj_tac
  >- (gen_tac >> first_x_assum (qspecl_then [`n`, `s`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `gs` strip_assume_tac) >> qexists_tac `gs` >> simp[] >>
      metis_tac[remove_unused_run_blocks_error_downward]) >>
  simp[remove_unused_gas_error_finite_dependence]
QED

Triviality erase_replays:
  preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
  remove_unused_inst_with preserve (fn_used_vars raw) inst <> inst /\
  wf_function fn /\ ssa_form fn /\
  fn = clear_nops_function raw /\ dst = clear_nops_function (^erased inst raw) ==>
  fn_all_outputs dst SUBSET fn_all_outputs fn /\
  ^replay_error ctx fn dst /\ ^replay_finite ctx fn dst
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE erasure_gas_setup) >> strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==>
    (!i j. i < j /\ j < LENGTH bb.bb_instructions /\
       (EL j bb.bb_instructions).inst_opcode = PHI ==> (EL i bb.bb_instructions).inst_opcode = PHI) /\
    block_nop_outputs preserve lr bb SUBSET (fn_all_outputs fn DIFF fn_all_outputs dst)` by
    metis_tac[remove_unused_wf_phi_prefix] >>
  rpt conj_tac >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >>
      mp_tac (Q.SPECL [`n`, `ctx`, `lr`, `fn_all_outputs fn DIFF fn_all_outputs dst`,
                        `fn`, `dst`, `s`, `s`] remove_unused_run_blocks_error_reconstruction) >>
      simp_tac (srw_ss()) [state_equiv_refl] >> impl_tac >- metis_tac[pred_setTheory.IN_DIFF] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `m = gas_count_blocks n ctx dst s` >>
  `gas_replay_at m (run_blocks n ctx dst) s` by
    metis_tac[remove_unused_blocks_successful_replay_count, markerTheory.Abbrev_def] >>
  mp_tac (Q.SPECL [`n`, `ctx`, `lr`, `fn_all_outputs fn DIFF fn_all_outputs dst`,
                   `fn`, `dst`, `s`, `s`, `m`] remove_unused_run_blocks_prefix_reconstruction_aligned) >>
  simp_tac (srw_ss()) [state_equiv_refl] >> impl_tac >- metis_tac[pred_setTheory.IN_DIFF] >>
  disch_then (qx_choose_then `p` strip_assume_tac) >>
  qexists_tac `p ++ DROP m s.vs_gas_readings` >> rpt conj_tac
  >- (mp_tac (Q.SPECL [`m`, `s.vs_gas_readings`] remove_unused_actual_oracle_nonzero) >>
      simp[FILTER_APPEND] >> decide_tac)
  >- (drule remove_unused_blocks_actual_oracle_replay >>
      disch_then (fn th => simp_tac (srw_ss()) [GSYM th]) >>
      fs[Abbr `m`] >> metis_tac[]) >>
  rpt strip_tac >> drule_all remove_unused_blocks_actual_oracle_error >>
  fs[Abbr `m`] >> metis_tac[]
QED

Triviality replay_trans:
  fn_all_outputs dst SUBSET fn_all_outputs mid /\ fn_all_outputs mid SUBSET fn_all_outputs fn /\
  ^replay_error ctx fn mid /\ ^replay_error ctx mid dst /\
  ^replay_finite ctx fn mid /\ ^replay_finite ctx mid dst ==>
  ^replay_error ctx fn dst /\ ^replay_finite ctx fn dst
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!n s. _ /\ (?e. run_blocks n ctx dst s = _) ==> _`
        (qspecl_then [`n`, `s`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `hs` strip_assume_tac) >>
      qpat_x_assum `!n s. _ /\ (?e. run_blocks n ctx mid s = _) ==> _`
        (qspecl_then [`n`, `s with vs_gas_readings := hs`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `gs` strip_assume_tac) >> qexists_tac `gs` >> simp[] >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n s. _ /\ ~(?e. run_blocks n ctx dst s = _) ==> _`
    (qspecl_then [`n`, `s`] mp_tac) >> impl_tac >- metis_tac[] >>
  disch_then (qx_choose_then `hs` strip_assume_tac)
  >- (mp_tac (BETA_RULE (Q.INST [`dst` |-> `mid`, `s` |-> `s with vs_gas_readings := hs`] replay_permanent)) >>
      simp[] >> disch_then (qx_choose_then `gs` strip_assume_tac) >>
      qexists_tac `gs` >> rpt conj_tac >- decide_tac >> metis_tac[]) >>
  qpat_x_assum `!n s. _ /\ ~(?e. run_blocks n ctx mid s = _) ==> _`
    (qspecl_then [`n`, `s with vs_gas_readings := hs`] mp_tac) >> simp_tac (srw_ss()) [] >>
  impl_tac
  >- (Cases_on `run_blocks n ctx mid (s with vs_gas_readings := hs)` >>
      Cases_on `run_blocks n ctx dst s` >> fs[lift_result_def]) >>
  disch_then (qx_choose_then `gs` strip_assume_tac)
  >- (qexists_tac `gs` >> rpt conj_tac >- decide_tac >> metis_tac[]) >>
  qexists_tac `gs`  >> rpt conj_tac >- decide_tac
  >- (disj2_tac >>
      fs[GSYM result_equiv_is_lift_result] >>
      `fn_all_outputs fn DIFF fn_all_outputs mid SUBSET fn_all_outputs fn DIFF fn_all_outputs dst /\
       fn_all_outputs mid DIFF fn_all_outputs dst SUBSET fn_all_outputs fn DIFF fn_all_outputs dst` by
        (fs[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_DIFF] >> metis_tac[]) >>
      metis_tac[result_equiv_trans, result_equiv_subset]) >>
  metis_tac[]
QED

Triviality worklist_replays_clean:
  preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP ==>
  !raw work. wf_function (clear_nops_function raw) /\
             fn_inst_wf (clear_nops_function raw) /\ wf_ssa (clear_nops_function raw) ==>
    fn_all_outputs (clear_nops_function (remove_unused_iterate_with preserve raw work)) SUBSET
      fn_all_outputs (clear_nops_function raw) /\
    ^replay_error ctx (clear_nops_function raw) (clear_nops_function (remove_unused_iterate_with preserve raw work)) /\
    ^replay_finite ctx (clear_nops_function raw) (clear_nops_function (remove_unused_iterate_with preserve raw work))
Proof
  BETA_TAC >> strip_tac >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`R` |-> `\x y.
    wf_function (clear_nops_function x) /\ fn_inst_wf (clear_nops_function x) /\ wf_ssa (clear_nops_function x) ==>
    fn_all_outputs (clear_nops_function y) SUBSET fn_all_outputs (clear_nops_function x) /\
    ^replay_error ctx (clear_nops_function x) (clear_nops_function y) /\
    ^replay_finite ctx (clear_nops_function x) (clear_nops_function y)`]
      remove_unused_iterate_with_invariant)) >> conj_tac
  >- (simp[pred_setTheory.SUBSET_REFL] >> rpt strip_tac >>
      qexists_tac `s.vs_gas_readings` >> simp[lift_result_refl_state_equiv]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qabbrev_tac `mid = clear_nops_function (^erased inst fn)` >>
  RULE_ASSUM_TAC BETA_RULE >>
  `wf_function mid /\ fn_inst_wf mid /\ wf_ssa mid` by
    (mp_tac (BETA_RULE (Q.INST [`clean` |-> `clear_nops_function fn`, `clean'` |-> `mid`]
       remove_unused_clean_step_structure)) >> simp[Abbr `mid`]) >>
  qpat_x_assum `wf_function (clear_nops_function (function_map_transform _ _)) /\ _ ==> _` mp_tac >>
  qpat_assum `Abbrev (mid = _)` (fn th =>
    PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`raw` |-> `fn`, `fn` |-> `clear_nops_function fn`, `dst` |-> `mid`]
    erase_replays)) >>
  impl_tac >- fs[wf_ssa_def, Abbr `mid`] >> strip_tac >>
  `fn_all_outputs (clear_nops_function result) SUBSET fn_all_outputs (clear_nops_function fn)` by
    metis_tac[pred_setTheory.SUBSET_TRANS] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`mid` |-> `mid`] replay_trans)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality cleanup_replays:
  wf_function fn /\ nop_outputs_empty fn ==>
  fn_all_outputs (clear_nops_function fn) = fn_all_outputs fn /\
  ^replay_error ctx fn (clear_nops_function fn) /\ ^replay_finite ctx fn (clear_nops_function fn)
Proof
  BETA_TAC >> strip_tac >>
  `fn_all_outputs (clear_nops_function fn) = fn_all_outputs fn` by
    (simp_tac (srw_ss()) [pred_setTheory.EXTENSION, BETA_RULE output_member,
       fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, clear_nops_function_def,
       clear_nops_block_def, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     fs[nop_outputs_empty_def] >> metis_tac[MEM]) >>
  `!n s. s.vs_inst_idx = 0 ==> (^errors n ctx fn s <=> ^errors n ctx (clear_nops_function fn) s)` by
    (BETA_TAC >> rpt strip_tac >>
     qspecl_then [`n`, `ctx`, `fn`, `s`] mp_tac clear_nops_function_correct >>
     Cases_on `run_blocks n ctx fn s` >> Cases_on `run_blocks n ctx (clear_nops_function fn) s` >>
     simp[result_equiv_def]) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> qexists_tac `s.vs_gas_readings` >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> qexists_tac `s.vs_gas_readings` >> simp[] >>
  qspecl_then [`n`, `ctx`, `fn`, `s`] mp_tac clear_nops_function_correct >>
  simp[result_equiv_is_lift_result] >> metis_tac[]
QED

Triviality worklist_replays:
  preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ nop_outputs_empty fn ==>
  ^replay_error ctx fn (remove_unused_function_with preserve fn) /\
  ^replay_finite ctx fn (remove_unused_function_with preserve fn)
Proof
  BETA_TAC >> strip_tac >>
  `wf_function (clear_nops_function fn) /\ fn_inst_wf (clear_nops_function fn) /\
   wf_ssa (clear_nops_function fn)` by
    metis_tac[clear_nops_function_preserves_wf, remove_unused_cleanup_wf_ssa] >>
  drule_all (BETA_RULE worklist_replays_clean) >>
  disch_then (qspecl_then [`ctx`, `REVERSE (FILTER (\i. i.inst_outputs <> []) (fn_insts fn))`] mp_tac) >>
  simp[GSYM remove_unused_function_with_def] >> strip_tac >>
  drule_all (BETA_RULE cleanup_replays) >> disch_then (qspec_then `ctx` strip_assume_tac) >>
  mp_tac (BETA_RULE (Q.INST [`mid` |-> `clear_nops_function fn`,
    `dst` |-> `remove_unused_function_with preserve fn`, `fn` |-> `fn`, `ctx` |-> `ctx`] replay_trans)) >>
  simp[pred_setTheory.SUBSET_REFL]
QED

Theorem remove_unused_function_permanent_error_reconstruction_with:
  !ctx fn s.
    preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ssa_form fn /\
    nop_outputs_empty fn /\
    s.vs_inst_idx = 0 /\
    (!fuel. ?e. run_blocks fuel ctx (remove_unused_function_with preserve fn) s = Error e) ==>
    ?gs:(256 word) list.
      LENGTH (FILTER (\w. w <> 0w) gs) <=
        LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
      !fuel. ?e. run_blocks fuel ctx fn (s with vs_gas_readings := gs) = Error e
Proof
  rpt strip_tac >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`dst` |-> `remove_unused_function_with preserve fn`] replay_permanent)) >>
  simp[] >>
  metis_tac[BETA_RULE worklist_replays]
QED

Theorem remove_unused_function_finite_reconstruction:
  !N ctx fn s.
    preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ssa_form fn /\
    nop_outputs_empty fn /\
    s.vs_inst_idx = 0 /\
    ~(?e. run_blocks N ctx (remove_unused_function_with preserve fn) s = Error e) ==>
    ?gs:(256 word) list.
      LENGTH (FILTER (\w. w <> 0w) gs) <=
        LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
      ((!fuel. ?e. run_blocks fuel ctx fn (s with vs_gas_readings := gs) = Error e) \/
       lift_result (state_equiv (remove_unused_eliminated_vars_with preserve fn))
         (execution_equiv (remove_unused_eliminated_vars_with preserve fn))
         (execution_equiv (remove_unused_eliminated_vars_with preserve fn))
         (run_blocks N ctx fn (s with vs_gas_readings := gs))
         (run_blocks N ctx (remove_unused_function_with preserve fn) s)) /\
      (!k. k <= N /\ (?e. run_blocks k ctx (remove_unused_function_with preserve fn) s = Error e) ==>
        ?e. run_blocks k ctx fn (s with vs_gas_readings := gs) = Error e)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`] worklist_replays)) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!n s. _ /\ ~(?e. _ = _) ==> _` (qspecl_then [`N`, `s`] mp_tac) >>
  impl_tac >- metis_tac[] >> simp[remove_unused_eliminated_vars_with_def]
QED

Theorem remove_unused_owhile_error_reconstruction_with:
  !x y. OWHILE ^G_def ^f_def x = SOME y ==>
    !N ctx s.
      preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
      wf_function x /\ fn_inst_wf x /\ wf_ssa x /\ ssa_form x /\
      nop_outputs_empty x /\
      s.vs_inst_idx = 0 /\
      (?e. run_blocks N ctx y s = Error e) ==>
      ?gs:(256 word) list.
        LENGTH (FILTER (\w. w <> 0w) gs) <=
          LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
        ?e. run_blocks N ctx x (s with vs_gas_readings := gs) = Error e
Proof
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  simp_tac std_ss [BETA_THM] >> conj_tac
  >- (rpt strip_tac >> qexists_tac `s.vs_gas_readings` >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_function (remove_unused_single_pass_with preserve x) /\
   fn_inst_wf (remove_unused_single_pass_with preserve x) /\
   wf_ssa (remove_unused_single_pass_with preserve x) /\
   ssa_form (remove_unused_single_pass_with preserve x) /\
   nop_outputs_empty (remove_unused_single_pass_with preserve x)` by
    metis_tac[rusp_preserves_all] >>
  `?hs:(256 word) list.
     LENGTH (FILTER (\w. w <> 0w) hs) <=
       LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
     ?e. run_blocks N ctx (remove_unused_single_pass_with preserve x)
       (s with vs_gas_readings := hs) = Error e` by metis_tac[] >>
  `?gs:(256 word) list.
     LENGTH (FILTER (\w. w <> 0w) gs) <= LENGTH (FILTER (\w. w <> 0w) hs) /\
     ?e. run_blocks N ctx x (s with vs_gas_readings := gs) = Error e` by
    (qspecl_then [`N`, `ctx`, `x`, `s`, `s with vs_gas_readings := hs`]
       mp_tac remove_unused_single_pass_error_reconstruction >>
     simp[stateEquivPropsTheory.state_equiv_refl]) >>
  qexists_tac `gs` >> conj_tac >- decide_tac >> metis_tac[]
QED

Theorem remove_unused_function_error_reconstruction_with:
  !N ctx fn s.
    preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ssa_form fn /\
    nop_outputs_empty fn /\
    s.vs_inst_idx = 0 /\
    (?e. run_blocks N ctx (remove_unused_function_with preserve fn) s = Error e) ==>
    ?gs:(256 word) list.
      LENGTH (FILTER (\w. w <> 0w) gs) <=
        LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
      ?e. run_blocks N ctx fn (s with vs_gas_readings := gs) = Error e
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`] worklist_replays)) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!n s. _ /\ (?e. _ = _) ==> _` (qspecl_then [`N`, `s`] mp_tac) >> simp[]
QED

Theorem remove_unused_function_bounded_error_reconstruction_with:
  !N ctx fn s.
    preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ssa_form fn /\
    nop_outputs_empty fn /\
    s.vs_inst_idx = 0 /\
    (?e. run_blocks N ctx (remove_unused_function_with preserve fn) s = Error e) ==>
    ?gs:(256 word) list.
      LENGTH (FILTER (\w. w <> 0w) gs) <=
        LENGTH (FILTER (\w. w <> 0w) s.vs_gas_readings) /\
      !k. k <= N ==> ?e. run_blocks k ctx fn (s with vs_gas_readings := gs) = Error e
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`N`, `ctx`, `fn`, `s`] mp_tac
    remove_unused_function_error_reconstruction_with >> simp[] >>
  disch_then (qx_choose_then `gs` strip_assume_tac) >>
  qexists_tac `gs` >> simp[] >> rpt strip_tac >>
  irule remove_unused_run_blocks_error_downward >>
  qexists_tac `N` >> simp[]
QED

Theorem remove_unused_owhile_permanent_error_reconstruction =
  SIMP_RULE (srw_ss()) [remove_unused_keep_alloca_op_def,
                       remove_unused_must_preserve_op_def]
    (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`]
      remove_unused_owhile_permanent_error_reconstruction_with)

Theorem remove_unused_function_permanent_error_reconstruction =
  SIMP_RULE (srw_ss()) [remove_unused_keep_alloca_op_def,
                       remove_unused_must_preserve_op_def]
    (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`]
      remove_unused_function_permanent_error_reconstruction_with)

Theorem remove_unused_owhile_error_reconstruction =
  SIMP_RULE (srw_ss()) [remove_unused_keep_alloca_op_def,
                       remove_unused_must_preserve_op_def]
    (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`]
      remove_unused_owhile_error_reconstruction_with)

Theorem remove_unused_function_error_reconstruction =
  SIMP_RULE (srw_ss()) [remove_unused_keep_alloca_op_def,
                       remove_unused_must_preserve_op_def]
    (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`]
      remove_unused_function_error_reconstruction_with)

Theorem remove_unused_function_bounded_error_reconstruction =
  SIMP_RULE (srw_ss()) [remove_unused_keep_alloca_op_def,
                       remove_unused_must_preserve_op_def]
    (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`]
      remove_unused_function_bounded_error_reconstruction_with)

Theorem remove_unused_function_with_cong:
  !p1 p2 fn.
    EVERY (\i. p1 i.inst_opcode = p2 i.inst_opcode) (fn_insts fn) ==>
    remove_unused_function_with p1 fn = remove_unused_function_with p2 fn
Proof
  rpt strip_tac >>
  rename1 `EVERY _ (fn_insts source)` >>
  qabbrev_tac `agree = \i. p1 i.inst_opcode = p2 i.inst_opcode` >>
  `!p fn work. p = p1 /\ EVERY agree work /\
     EVERY (\i. inst_uses i <> [] ==> agree i) (fn_insts fn) ==>
     remove_unused_iterate_with p fn work = remove_unused_iterate_with p2 fn work` by
    (ho_match_mp_tac remove_unused_iterate_with_ind >> conj_tac
     >- simp[remove_unused_iterate_with_def] >>
     rpt gen_tac >> strip_tac >> simp[] >> strip_tac >>
     rename1 `EVERY (\i. inst_uses i <> [] ==> agree i) (fn_insts current)` >>
     `remove_unused_inst_with p1 (fn_used_vars current) inst =
      remove_unused_inst_with p2 (fn_used_vars current) inst` by
       fs[remove_unused_inst_with_def, Abbr `agree`] >>
     simp[Once remove_unused_iterate_with_def, Once (Q.INST [`preserve` |-> `p2`] remove_unused_iterate_with_def)] >>
     Cases_on `remove_unused_inst_with p2 (fn_used_vars current) inst = inst` >> gvs[] >>
     `remove_unused_inst_with p2 (fn_used_vars current) inst = mk_nop_inst inst` by
       metis_tac[remove_unused_inst_cases] >>
     gvs[] >>
     `EVERY (\i. inst_uses i <> [] ==> agree i)
        (fn_insts (^erased inst current))` by
       (simp[fn_insts_map_transform, EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS, combinTheory.o_DEF] >>
        rpt strip_tac >> rename1 `MEM i (fn_insts current)` >> Cases_on `i = inst` >> gvs[mk_nop_inst_def, inst_uses_def, operand_vars_def, EVERY_MEM] >> metis_tac[]) >>
     RULE_ASSUM_TAC BETA_RULE >>
     `!vs w. EVERY agree w ==>
       EVERY agree (FOLDL (\w v. REVERSE (FILTER (\i. MEM v (inst_uses i) /\ ~MEM i w)
                                  (fn_insts (^erased inst current))) ++ w) w vs)` by
       (BETA_TAC >> Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
        simp[EVERY_APPEND, EVERY_REVERSE, EVERY_MEM, MEM_FILTER] >>
        fs[EVERY_MEM] >> metis_tac[MEM]) >>
     RULE_ASSUM_TAC BETA_RULE >> first_x_assum irule >> simp[]) >>
  simp[remove_unused_function_with_def] >> AP_TERM_TAC >>
  first_x_assum irule >> fs[EVERY_REVERSE, EVERY_MEM, MEM_FILTER]

QED
