Theory frameContinuationReplay
Ancestors
  o2MiddleStretchDefs removeUnusedGasProofs gasCount gasOracleReplay
  ptrDiscipline frameReachableGasReplay decodeAbortDefs decodeStopReach
  stateEquiv passSimulationDefs venomExecSemantics venomWfProps fmpStageRel
  contextCodegenRel concretizeLayoutCutSafe ptrSafeRun analysisSimDefs
  decodeAbortBlock frameReadFreeReplay instIdxIndep dftGasRequestObservation runInstsProps
  dftGasToListReplay frameGasEvents
  venomExecProofs venomState venomInst list rich_list arithmetic

Theorem frame_prefix_readings:
  fmp_target_run k C fn.fn_name s n t /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  EVERY (\i. i.inst_opcode <> INVOKE)
    (TAKE n (DROP s.vs_inst_idx b.bb_instructions)) ==>
  t.vs_gas_readings =
    DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE n (DROP s.vs_inst_idx b.bb_instructions)))) s.vs_gas_readings
Proof
  simp[fmp_target_run_def] >> strip_tac >> gvs[] >>
  qsuff_tac `!xs s t. EVERY (\i. i.inst_opcode <> INVOKE) xs /\
    run_insts k C xs s = OK t ==>
    t.vs_gas_readings =
      DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS) xs)) s.vs_gas_readings`
  >- (disch_then irule >> simp[]) >>
  Induct >> simp[run_insts_def] >>
  qx_genl_tac [`h`, `s0`, `t0`] >> strip_tac >>
  Cases_on `step_inst k C h s0` >> gvs[] >>
  rename1 `run_insts k C xs u = OK t0` >>
  `u.vs_gas_readings = DROP (if h.inst_opcode = GAS then 1 else 0)
    s0.vs_gas_readings` by
    (mp_tac (Q.INST [`inst` |-> `h`, `s` |-> `s0`] gas_count_base) >>
     gvs[step_inst_non_invoke, gas_count_suffix_def]) >>
  qpat_x_assum `!x y. run_insts k C xs x = _ ==> _`
    (drule_then assume_tac) >>
  Cases_on `h.inst_opcode = GAS` >> fs[DROP_DROP_T, ADD1]
QED

Theorem frame_continuation_entry:
  enters_block fn s t ==>
  t.vs_current_bb = s.vs_current_bb /\ t.vs_gas_readings = s.vs_gas_readings /\
  ?b. lookup_block t.vs_current_bb fn.fn_blocks = SOME b /\
      !k C. run_blocks (SUC k) C fn s = block_run k C fn b t
Proof
  strip_tac >> drule enters_block_readings >>
  fs[enters_block_def] >> strip_tac >>
  imp_res_tac eval_phis_preserves_current_bb >> simp[] >>
  metis_tac[run_blocks_block_run]
QED

Theorem frame_continuation_enters:
  terminates (run_blocks k C fn s) ==>
  ?j t. k = SUC j /\ enters_block fn s t
Proof
  Cases_on `k` >- simp[Once run_blocks_def, terminates_def] >>
  simp[Once run_blocks_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[terminates_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` >>
  mp_tac (Q.SPECL [`s`, `b.bb_instructions`] eval_phis_ok_or_error_defs) >>
  rw[terminates_def, enters_block_def] >> gvs[] >> metis_tac[]
QED

Theorem step_inst_ok_empty_readings:
  s.vs_gas_readings = [] /\ step_inst k C i s = OK u ==>
  u.vs_gas_readings = []
Proof
  strip_tac >> mp_tac (Q.SPECL [`k`, `C`, `i`, `s`] (cj 1 gas_count_suffix)) >>
  simp[gas_count_suffix_def]
QED

Theorem frame_revert_suffix[local]:
  !d s.
    get_instruction b (s.vs_inst_idx + d) = SOME i /\
    i.inst_opcode = REVERT /\
    (!n j. n < d /\ get_instruction b (s.vs_inst_idx + n) = SOME j ==>
       MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]) ==>
    exec_block k C b s = exec_block 0 C b s /\
    ((?a u. exec_block k C b s = Abort a u) \/ (?e. exec_block k C b s = Error e))
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (fs[] >> ONCE_REWRITE_TAC [exec_block_def] >>
      asm_simp_tac (srw_ss()) [step_inst_non_invoke, step_inst_base_opcode_eqs] >>
      PURE_REWRITE_TAC [LET_THM] >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (ONCE_REWRITE_TAC [exec_block_def] >> simp[]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME j` >>
  `MEM j.inst_opcode [ASSIGN; RETURNDATACOPY]` by
    (first_x_assum (qspecl_then [`0`, `j`] mp_tac) >> simp[]) >>
  `~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE` by
    fs[is_terminator_def] >>
  ONCE_REWRITE_TAC [exec_block_def] >> simp[step_inst_non_invoke] >>
  Cases_on `step_inst_base j s` >> simp[]
  >- (first_x_assum irule >> fs[ADD_CLAUSES] >> rpt strip_tac >>
      first_x_assum (qspecl_then [`SUC n`, `j'`] mp_tac) >>
      simp[ADD_CLAUSES]) >>
  Cases_on `j.inst_opcode = ASSIGN` >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Theorem frame_abort_corridor:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\
  (!x y. revert_forward_pair b x y ==>
     ~(x < s.vs_inst_idx /\ s.vs_inst_idx <= y)) /\
  (decode_stop G tn fn s \/ in_revert_forward fn s) ==>
  i.inst_opcode <> INVOKE /\
  ((?a u. !k. exec_block k C b s = Abort a u) \/
   (!k. ~terminates (exec_block k C b s)))
Proof
  strip_tac
  >- (`i.inst_opcode <> INVOKE` by
        (strip_tac >> drule_all decode_stop_head_opcode >>
         simp[decodeAbortDefsTheory.pure_decode_opcode_def,
              decodeAbortDefsTheory.operand_only_opcode_def]) >>
      simp[] >>
      drule_all decode_stop_at_block >> strip_tac >>
      mp_tac (Q.INST [`fuel` |-> `0`, `ctx` |-> `C`, `bb` |-> `b`]
        decode_abort_prefix_exec_block) >>
      simp[] >> strip_tac >> disj1_tac >>
      qexistsl_tac [`Revert_abort`, `t`] >> gen_tac >>
      irule (cj 2 venomExecProofsTheory.fuel_mono) >> simp[] >> qexists_tac `0` >> simp[]) >>
  `?y. revert_forward_pair b s.vs_inst_idx y` by
    (qpat_x_assum `in_revert_forward fn s`
       (strip_assume_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
     gvs[]
     >- (qexists_tac `j` >> simp[]) >>
     `j < s.vs_inst_idx` by fs[revert_forward_pair_def] >>
     qpat_x_assum `!x y. revert_forward_pair _ _ _ ==> _`
       (qspecl_then [`j`, `s.vs_inst_idx`] mp_tac) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `!x y. revert_forward_pair _ _ _ ==> _` kall_tac >>
  qpat_x_assum `revert_forward_pair b s.vs_inst_idx _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  gvs[] >>
  `!k. exec_block k C b s = exec_block 0 C b s /\
    ((?a u. exec_block k C b s = Abort a u) \/ (?e. exec_block k C b s = Error e))` by
    (gen_tac >> irule frame_revert_suffix >>
     rename1 `get_instruction b y = SOME ri` >>
     qexistsl_tac [`y - s.vs_inst_idx`, `ri`] >>
     simp[] >> rpt strip_tac >> Cases_on `n` >> gvs[] >>
     rename1 `SUC d < y - s.vs_inst_idx` >>
     `s.vs_inst_idx < SUC d + s.vs_inst_idx /\
      SUC d + s.vs_inst_idx < y` by decide_tac >>
     metis_tac[]) >>
  pop_assum (fn th => assume_tac th >> assume_tac (Q.SPEC `0` th)) >>
  fs[terminates_def] >> metis_tac[]
QED

Theorem step_inst_ok_replay:
  step_inst N C i s = OK u /\ c = gas_count_step N C i s ==>
  !tail k.
    (terminates (step_inst k C i s) <=>
     terminates (step_inst k C i
       (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail))) /\
    (terminates (step_inst k C i s) ==>
     step_inst k C i
       (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail) =
     OK (u with vs_gas_readings := tail))
Proof
  strip_tac >> rpt gen_tac >>
  `!j. j <= N ==>
     (terminates (step_inst j C i s) <=>
      terminates (step_inst j C i
        (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail))) /\
     (terminates (step_inst j C i s) ==>
      step_inst j C i
        (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail) =
      OK (u with vs_gas_readings := tail))` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`N`, `C`, `i`, `s`, `j`,
       `gas_prefix c s.vs_gas_readings ++ tail`]
       remove_unused_step_successful_prefix_threshold) >>
     simp[remove_unused_gas_prefix_append] >>
     Cases_on `step_inst j C i s` >>
     Cases_on
       `step_inst j C i
          (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail)` >>
     gvs[terminates_def, lift_result_def, remove_unused_gas_prefix_append]) >>
  Cases_on `k <= N` >- simp[] >>
  `N <= k` by decide_tac >>
  `step_inst N C i
     (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail) =
     OK (u with vs_gas_readings := tail)` by
    (first_x_assum (qspec_then `N` mp_tac) >> simp[terminates_def]) >>
  imp_res_tac (cj 1 venomExecProofsTheory.fuel_mono) >>
  fs[terminates_def]
QED

Theorem frame_call_ok_replay:
  runs_rel Post (\k. step_inst k C i s) Target /\
  Target n = OK t /\
  (!r r'. Post r r' ==> ((?u. r = OK u) <=> (?v. r' = OK v))) /\
  (!u v tail. Post (OK u) (OK v) ==>
     ReplayPost tail (OK (u with vs_gas_readings := tail)) (OK v)) ==>
  ?pre.
    (!k u. step_inst k C i s = OK u ==>
       pre = gas_prefix (gas_count_step k C i s) s.vs_gas_readings) /\
    !tail.
      runs_rel (ReplayPost tail)
        (\k. step_inst k C i (s with vs_gas_readings := pre ++ tail)) Target /\
      (!k u. step_inst k C i (s with vs_gas_readings := pre ++ tail) = OK u ==>
             u.vs_gas_readings = tail)
Proof
  strip_tac >>
  `?N u. step_inst N C i s = OK u` by
    (qpat_x_assum `runs_rel _ _ _` mp_tac >>
     simp[runs_rel_def] >> strip_tac >>
     first_x_assum (qspec_then `n` mp_tac) >>
     simp[terminates_def] >> strip_tac >>
     rename1 `Post (step_inst N C i s) (OK t)` >>
     qpat_x_assum `!r r'. Post r r' ==> _`
       (qspecl_then [`step_inst N C i s`, `OK t`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `c = gas_count_step N C i s` >>
  `!k. terminates (step_inst k C i s) ==>
       step_inst k C i s = OK u /\ gas_count_step k C i s = c` by
    (rpt strip_tac >>
     `!e. step_inst k C i s <> Error e` by
       (Cases_on `step_inst k C i s` >> gvs[terminates_def]) >>
     `k <= N + k /\ N <= N + k` by decide_tac >>
     `step_inst (N + k) C i s = OK u` by
       (mp_tac (Q.SPECL [`N`, `N+k`, `C`, `i`, `s`, `OK u`]
          (cj 1 venomExecProofsTheory.fuel_mono)) >> simp[]) >>
     `step_inst (N + k) C i s = step_inst k C i s` by
       (mp_tac (Q.SPECL [`k`, `N+k`, `C`, `i`, `s`, `step_inst k C i s`]
          (cj 1 venomExecProofsTheory.fuel_mono)) >> simp[]) >>
     `gas_count_step N C i s = gas_count_step (N + k) C i s` by
       (mp_tac (Q.SPECL [`N`, `N+k`, `C`, `i`, `s`, `OK u`]
          (cj 1 gas_count_fuel_mono)) >> simp[]) >>
     `gas_count_step k C i s = gas_count_step (N + k) C i s` by
       (mp_tac (Q.SPECL [`k`, `N+k`, `C`, `i`, `s`, `step_inst k C i s`]
          (cj 1 gas_count_fuel_mono)) >> simp[]) >>
     fs[Abbr `c`]) >>
  qexists_tac `gas_prefix c s.vs_gas_readings` >> conj_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
      simp[terminates_def]) >>
  gen_tac >>
  mp_tac (Q.INST [`N` |-> `N`, `c` |-> `c`, `u` |-> `u`,
                  `C` |-> `C`, `i` |-> `i`, `s` |-> `s`] step_inst_ok_replay) >>
  impl_tac >- simp[Abbr `c`] >>
  disch_then (qspec_then `tail` assume_tac) >>
  `!k y. terminates (step_inst k C i s) /\ Post (step_inst k C i s) y ==>
    ReplayPost tail
      (step_inst k C i (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail))
      y` by
    (rpt strip_tac >>
     `step_inst k C i s = OK u` by metis_tac[] >>
     `?v. y = OK v` by metis_tac[] >>
     `step_inst k C i
        (s with vs_gas_readings := gas_prefix c s.vs_gas_readings ++ tail) =
      OK (u with vs_gas_readings := tail)` by metis_tac[] >>
     gvs[]) >>
  qpat_x_assum `runs_rel _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [runs_rel_def]) >>
  REWRITE_TAC[runs_rel_def] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt conj_tac
  >- (gen_tac >> strip_tac >>
      rename1 `terminates (step_inst k C i _)` >>
      `terminates (step_inst k C i s)` by metis_tac[] >>
      qpat_x_assum `!j. terminates (step_inst j C i s) ==> terminates (Target j) /\ _`
        (drule_then strip_assume_tac) >> simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `!k. terminates (Target k) ==> _`
        (drule_then strip_assume_tac) >>
      rename1 `Post (step_inst k C i s) _` >>
      qexists_tac `k` >> metis_tac[]) >>
  rpt strip_tac >>
  `terminates (step_inst k C i s)` by
    (qpat_x_assum `!j. (terminates (step_inst j C i s) <=> _) /\ _`
       (qspec_then `k` mp_tac) >> simp[terminates_def]) >>
  qpat_x_assum `!j. (terminates (step_inst j C i s) <=> _) /\ _`
    (qspec_then `k` mp_tac) >> simp[]
QED

Definition runs_rel_at_def:
  runs_rel_at k R First First' <=>
    (terminates (First k) ==> terminates (First' k) /\ R (First k) (First' k)) /\
    (terminates (First' k) ==> ?j. terminates (First j) /\ R (First j) (First' k))
End

Theorem runs_rel_all_fuels:
  runs_rel R First First' <=> !k. runs_rel_at k R First First'
Proof
  simp[runs_rel_def, runs_rel_at_def] >> metis_tac[]
QED

Theorem runs_rel_at_continue_ok:
  runs_rel_at k Link First First' /\
  (!r r'. Link r r' ==>
     (?u v. r = OK u /\ r' = OK v /\ runs_rel_at k Obs (Next u) (Next' v)) \/
     ((~?u. r = OK u) /\ (~?v. r' = OK v) /\ Obs r r')) /\
  (!k m. terminates (First k) /\ k <= m ==> First m = First k) /\
  (!u k m. terminates (Next u k) /\ k <= m ==> Next u m = Next u k) ==>
  runs_rel_at k Obs
    (\k. case First k of OK u => Next u k | r => r)
    (\k. case First' k of OK v => Next' v k | r => r)
Proof
  strip_tac >>
  qpat_x_assum `runs_rel_at k _ First First'`
    (strip_assume_tac o REWRITE_RULE [runs_rel_at_def]) >>
  simp[runs_rel_at_def] >> conj_tac
  >- (strip_tac >>
      rename1 `terminates (case First k of OK u => Next u k | r => r)` >>
      `terminates (First k)` by (Cases_on `First k` >> fs[terminates_def]) >>
      qpat_x_assum `terminates (First k) ==> _`
        (drule_then strip_assume_tac) >>
      qpat_x_assum `!r r'. Link r r' ==> _` (drule_then strip_assume_tac) >>
      gvs[runs_rel_at_def] >>
      Cases_on `First k` >> Cases_on `First' k` >> gvs[]) >>
  strip_tac >>
  rename1 `terminates (case First' k of OK v => Next' v k | r => r)` >>
  `terminates (First' k)` by (Cases_on `First' k` >> fs[terminates_def]) >>
  qpat_x_assum `terminates (First' k) ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `!r r'. Link r r' ==> _` (drule_then strip_assume_tac)
  >- (gvs[] >>
      qpat_x_assum `runs_rel_at _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [runs_rel_at_def]) >>
      qpat_x_assum `terminates (Next' v k) ==> _`
        (drule_then strip_assume_tac) >>
      rename1 `First a = OK u` >> rename1 `terminates (Next u b)` >>
      qexists_tac `a + b` >>
      `a <= a + b /\ b <= a + b` by decide_tac >>
      `terminates (First a)` by simp[terminates_def] >>
      `First (a + b) = OK u` by metis_tac[] >>
      `Next u (a + b) = Next u b` by metis_tac[] >>
      simp[]) >>
  rename1 `Link (First j) (First' k)` >>
  qexists_tac `j` >> Cases_on `First j` >> Cases_on `First' k` >> gvs[]
QED

Theorem block_run_invoke:
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode = INVOKE ==>
  block_run k C fn b s =
    case step_inst k C i s of
      OK u => block_run k C fn b (u with vs_inst_idx := SUC s.vs_inst_idx)
    | r => r
Proof
  strip_tac >> REWRITE_TAC[block_run_def] >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  simp[is_terminator_def] >> Cases_on `step_inst k C i s` >> simp[]
QED

Theorem runs_rel_at_fixed:
  (!j. L j = r) /\ (!j. R j = r') /\
  (terminates r <=> terminates r') /\ (terminates r ==> Obs r r') ==>
  runs_rel_at k Obs L R
Proof
  simp[runs_rel_at_def] >> metis_tac[]
QED

Theorem runs_rel_at_suc:
  runs_rel_at k Obs L R /\ (!j. L' (SUC j) = L j /\ R' (SUC j) = R j) ==>
  runs_rel_at (SUC k) Obs L' R'
Proof
  simp[runs_rel_at_def] >> strip_tac >> simp[] >>
  rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  rename1 `terminates (L j)` >> qexists_tac `SUC j` >> simp[]
QED

Theorem runs_rel_at_stopped_block:
  (!j. L j = r) /\ (!j. exec_block j C b s = r') /\ (!v. r' <> OK v) /\
  terminates r /\ terminates r' /\ Obs r r' ==>
  runs_rel_at k Obs L (\j. block_run j C fn b s)
Proof
  strip_tac >>
  `!j. block_run j C fn b s = r'` by
    (Cases_on `r'` >> fs[block_run_def]) >>
  irule runs_rel_at_fixed >> qexistsl_tac [`r`, `r'`] >> simp[]
QED

Theorem runs_rel_continue_ok[local]:
  runs_rel Link First First' /\
  (!r r'. Link r r' ==>
     (?u v. r = OK u /\ r' = OK v /\ runs_rel Obs (Next u) (Next' v)) \/
     ((~?u. r = OK u) /\ (~?v. r' = OK v) /\ Obs r r')) /\
  (!k m. terminates (First k) /\ k <= m ==> First m = First k) /\
  (!u k m. terminates (Next u k) /\ k <= m ==> Next u m = Next u k) ==>
  runs_rel Obs
    (\k. case First k of OK u => Next u k | r => r)
    (\k. case First' k of OK v => Next' v k | r => r)
Proof
  simp[runs_rel_all_fuels] >> rpt strip_tac >>
  irule runs_rel_at_continue_ok >> asm_simp_tac (srw_ss()) [] >>
  qexists_tac `Link` >> simp[] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

Theorem decode_stop_gas_readings:
  decode_stop G tn fn (s with vs_gas_readings := zs) <=> decode_stop G tn fn s
Proof
  `!t. decode_prefix_reloc_ok G tn fn t ==> in_decode_abort_prefix fn t` by
    (rpt strip_tac >>
     `?bb. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` by
       fs[decode_prefix_reloc_ok_def] >>
     drule_all decode_prefix_reloc_ok_abort_prefix >>
     simp[in_decode_abort_prefix_def] >> metis_tac[]) >>
  `!t. decode_stop G tn fn t <=>
     decode_prefix_reloc_ok G tn fn t /\
     !bb. MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb ==>
          lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` by
    (simp[decode_stop_def] >> metis_tac[]) >>
  simp[decode_prefix_reloc_ok_def, lookup_var_def]
QED

Theorem gas_prefix_append_zeros[local]:
  gas_prefix n (xs ++ REPLICATE m 0w) = gas_prefix n xs
Proof
  rw[remove_unused_gas_prefix_eq, EL_APPEND_EQN] >>
  Cases_on `i < LENGTH xs` >>
  simp[EL_APPEND_EQN, EL_REPLICATE] >>
  Cases_on `i < LENGTH xs + m` >> simp[EL_REPLICATE]
QED

Theorem reading_variant_stack_trans:
  LIST_REL (\f g. g = f with cf_state :=
    (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) a b /\
  LIST_REL (\f g. g = f with cf_state :=
    (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) b c ==>
  LIST_REL (\f g. g = f with cf_state :=
    (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) a c
Proof
  strip_tac >> irule EVERY2_trans >> conj_tac
  >- (rpt strip_tac >> fs[] >>
      qpat_assum `z = _`
        (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      qpat_assum `y = _`
        (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      simp[]) >>
  qexists_tac `b` >> simp[]
QED

Theorem frame_reachable_strip_reading_zeros:
  s.vs_gas_readings = [] /\
  LIST_REL (\f g. g = f with cf_state :=
    (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk stk' /\
  frame_reachable F (root with vs_gas_readings := p ++ REPLICATE m 0w)
    C stk' PG G tn fn i s ==>
  ?stk''. LIST_REL (\f g. g = f with cf_state :=
    (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk stk'' /\
    frame_reachable F (root with vs_gas_readings := p) C stk'' PG G tn fn i s
Proof
  strip_tac >> drule frame_reachable_gas_replay >> simp[] >> strip_tac >>
  rename1 `m + LENGTH p <= n` >>
  `DROP n p = []` by (fs[DROP_EQ_NIL] >> decide_tac) >>
  first_x_assum (qspec_then `p` mp_tac) >> simp[gas_prefix_append_zeros] >>
  `s with vs_gas_readings := [] = s` by simp[venom_state_component_equality] >>
  simp[] >>
  disch_then (qx_choose_then `stk''` strip_assume_tac) >>
  qexists_tac `stk''` >> simp[] >>
  drule_all reading_variant_stack_trans >> simp[]
QED

Theorem frame_reachable_while_replace_reading_tail:
  s.vs_gas_readings <> [] /\
  frame_reachable_while F Q (root with vs_gas_readings := p ++ s.vs_gas_readings)
    C stk PG G tn fn i s /\
  (!G tn fn i s zs. Q G tn fn i (s with vs_gas_readings := zs) <=> Q G tn fn i s) ==>
  ?stk'. LIST_REL (\f g. g = f with cf_state :=
    (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk stk' /\
    frame_reachable_while F Q (root with vs_gas_readings := p ++ tail)
      C stk' PG G tn fn i (s with vs_gas_readings := tail)
Proof
  strip_tac >> drule_all frame_reachable_while_gas_replay >> simp[] >>
  strip_tac >>
  `n = LENGTH p` by
    (qpat_assum `s.vs_gas_readings = DROP n _`
      (mp_tac o Q.AP_TERM `LENGTH : 256 word list -> num`) >>
     simp[LENGTH_DROP] >> strip_tac >>
     `0 < LENGTH s.vs_gas_readings` by (Cases_on `s.vs_gas_readings` >> fs[]) >>
     decide_tac) >>
  first_x_assum (qspec_then `p ++ tail` mp_tac) >>
  simp[gas_prefix_def, DROP_LENGTH_APPEND] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, TAKE_LENGTH_APPEND] >> simp[]
QED

Theorem frame_reachable_while_at_filling:
  (!zs. ?ss. LIST_REL (\f g. g = f with cf_state :=
           (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk ss /\
     frame_reachable_while F Q (root with vs_gas_readings := p ++ zs)
       C ss PG G tn fn i (s with vs_gas_readings := zs)) /\
  (gf = p ++ zs0 \/
   zs0 = [] /\ isPREFIX gf p /\ EVERY ($= 0w) (DROP (LENGTH gf) p)) /\
  (!G tn fn i s zs. Q G tn fn i (s with vs_gas_readings := zs) <=> Q G tn fn i s) ==>
  ?ss. LIST_REL (\f g. g = f with cf_state :=
         (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk ss /\
    frame_reachable_while F Q (root with vs_gas_readings := gf)
      C ss PG G tn fn i (s with vs_gas_readings := zs0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!zs. ?ss. _` (qspec_then `zs0` strip_assume_tac) >>
  Cases_on `gf = p ++ zs0` >- metis_tac[] >>
  `zs0 = [] /\ isPREFIX gf p /\ EVERY ($= 0w) (DROP (LENGTH gf) p)` by metis_tac[] >>
  `?m. p = gf ++ REPLICATE m 0w` by
    (qexists_tac `LENGTH (DROP (LENGTH gf) p)` >>
     fs[IS_PREFIX_APPEND] >> simp[LIST_EQ_REWRITE, EL_REPLICATE] >>
     qpat_x_assum `p = _` SUBST_ALL_TAC >> fs[EVERY_EL,DROP_LENGTH_APPEND]) >>

  qpat_x_assum `frame_reachable_while F Q _ C ss PG G tn fn i _` mp_tac >>
  simp[] >> strip_tac >>
  drule_all frame_reachable_while_gas_replay >> simp[] >> strip_tac >>
  `DROP n gf = []` by (fs[DROP_EQ_NIL] >> decide_tac) >>
  `gas_prefix n gf = gas_prefix n (gf ++ REPLICATE m 0w)` by simp[gas_prefix_append_zeros] >>
  qpat_assum `!ys. gas_prefix _ ys = _ ==> _`
    (qx_choose_then `ss1` strip_assume_tac o
     C MATCH_MP (ASSUME ``gas_prefix n gf = gas_prefix n (gf ++ REPLICATE m 0w)``) o Q.SPEC `gf`) >>
  qpat_assum `DROP n gf = []` SUBST_ALL_TAC >>
  qexists_tac `ss1` >> simp[] >>
  metis_tac[reading_variant_stack_trans]
QED

Theorem frame_reachable_at_filling:
  (!zs. ?ss. LIST_REL (\f g. g = f with cf_state :=
           (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk ss /\
     frame_reachable F (root with vs_gas_readings := p ++ zs)
       C ss PG G tn fn i (s with vs_gas_readings := zs)) /\
  (gf = p ++ zs0 \/
   zs0 = [] /\ isPREFIX gf p /\ EVERY ($= 0w) (DROP (LENGTH gf) p)) ==>
  ?ss. LIST_REL (\f g. g = f with cf_state :=
         (f.cf_state with vs_gas_readings := g.cf_state.vs_gas_readings)) stk ss /\
    frame_reachable F (root with vs_gas_readings := gf)
      C ss PG G tn fn i (s with vs_gas_readings := zs0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!zs. ?ss. _` (qspec_then `zs0` strip_assume_tac) >>
  Cases_on `gf = p ++ zs0` >- metis_tac[] >>
  `zs0 = [] /\ isPREFIX gf p /\ EVERY ($= 0w) (DROP (LENGTH gf) p)` by metis_tac[] >>
  `?m. p = gf ++ REPLICATE m 0w` by
    (qexists_tac `LENGTH (DROP (LENGTH gf) p)` >>
     fs[IS_PREFIX_APPEND] >> simp[LIST_EQ_REWRITE, EL_REPLICATE] >>
     qpat_x_assum `p = _` SUBST_ALL_TAC >> fs[EVERY_EL,DROP_LENGTH_APPEND]) >>
  irule frame_reachable_strip_reading_zeros >> simp[] >>
  qexistsl_tac [`m`,`ss`] >>
  fs[]
QED

Theorem frame_continue_target_prefix:
  fmp_target_run k C g.fn_name s n t /\
  lookup_function g.fn_name C.ctx_functions = SOME g /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
    (TAKE n (DROP s.vs_inst_idx b.bb_instructions)) ==>
  block_run k C g b s = block_run k C g b t
Proof
  rw[fmp_target_run_def, block_run_def] >> gvs[] >>
  `n <= LENGTH b.bb_instructions - s.vs_inst_idx` by decide_tac >>
  mp_tac (Q.SPECL [
    `TAKE n (DROP s.vs_inst_idx b.bb_instructions)`, `k`, `C`, `b`, `s`,
    `s.vs_inst_idx`, `t1`] exec_block_skip_prefix_non_invoke) >>
  simp[LENGTH_TAKE, LENGTH_DROP, EL_TAKE, EL_DROP,
       venom_state_component_equality, ADD_COMM]
QED

Theorem frame_index_step_decreases:
  get_instruction b s.vs_inst_idx = SOME i ==>
  LENGTH b.bb_instructions - SUC s.vs_inst_idx <
  LENGTH b.bb_instructions - s.vs_inst_idx
Proof
  rw[get_instruction_def, AllCaseEqs()] >> decide_tac
QED

Theorem runs_rel_at_mono:
  (!r r'. A r r' ==> B r r') /\
  runs_rel_at k A Lhs Rhs ==> runs_rel_at k B Lhs Rhs
Proof
  simp[runs_rel_at_def] >> metis_tac[]
QED

Theorem frame_exhausted_invoke:
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode = INVOKE /\
  get_instruction b' t.vs_inst_idx = SOME i' /\ i'.inst_opcode = INVOKE /\
  runs_rel_at k Link
    (\j. step_inst j C i (s with vs_gas_readings := rs))
    (\j. step_inst j C' i' t) /\
  (!r r'. Link r r' ==>
     (?u v. r = OK u /\ r' = OK v /\
            u.vs_gas_readings = [] /\ v.vs_gas_readings = []) \/
     ((~?u. r = OK u) /\ (~?v. r' = OK v) /\ Result (p ++ rs) r r')) /\
  (!u v. Link (OK u) (OK v) /\ u.vs_gas_readings = [] /\ v.vs_gas_readings = [] ==>
     ?m. runs_rel_at k (Result (p ++ rs ++ REPLICATE m 0w))
       (\j. block_run j C g b (u with vs_inst_idx := SUC s.vs_inst_idx))
       (\j. block_run j C' g' b' (v with vs_inst_idx := SUC t.vs_inst_idx))) /\
  (!m r r'. Result (p ++ rs ++ REPLICATE m 0w) r r' ==> Result (p ++ rs) r r') ==>
  runs_rel_at k (Result (p ++ rs))
    (\j. block_run j C g b (s with vs_gas_readings := rs))
    (\j. block_run j C' g' b' t)
Proof
  strip_tac >>
  mp_tac (Q.INST [
    `First` |-> `\j. step_inst j C i (s with vs_gas_readings := rs)`,
    `First'` |-> `\j. step_inst j C' i' t`,
    `Next` |-> `\u j. block_run j C g b (u with vs_inst_idx := SUC s.vs_inst_idx)`,
    `Next'` |-> `\v j. block_run j C' g' b' (v with vs_inst_idx := SUC t.vs_inst_idx)`,
    `Obs` |-> `(Result : 256 word list -> exec_result -> exec_result -> bool)
                (p ++ rs)`, `Link` |-> `Link`, `k` |-> `k`] runs_rel_at_continue_ok) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >>
          qpat_assum `!r r'. Link r r' ==> _` (drule_then strip_assume_tac)
          >- (gvs[] >> qpat_assum `!u v. Link (OK u) (OK v) /\ _ ==> _`
                (drule_all_then strip_assume_tac) >>
              irule runs_rel_at_mono >>
              qexists_tac `Result (p ++ rs ++ REPLICATE m 0w)` >>
              asm_rewrite_tac[]) >>
          fs[])
      >- (rpt strip_tac >> irule (cj 1 venomExecProofsTheory.fuel_mono) >>
          conj_tac
          >- (Cases_on `step_inst k' C i (s with vs_gas_readings := rs)` >>
              fs[terminates_def]) >>
          qexists_tac `k'` >> simp[]) >>
      rpt strip_tac >> irule block_run_fuel_mono >>
      conj_tac
      >- (Cases_on `block_run k' C g b (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
          fs[terminates_def]) >>
      simp[]) >>
  `!j. block_run j C g b (s with vs_gas_readings := rs) =
     case step_inst j C i (s with vs_gas_readings := rs) of
       OK u => block_run j C g b (u with vs_inst_idx := SUC s.vs_inst_idx)
     | r => r` by
    (gen_tac >> mp_tac (Q.INST [`k` |-> `j`, `fn` |-> `g`,
        `s` |-> `s with vs_gas_readings := rs`] block_run_invoke) >> simp[]) >>
  `!j. block_run j C' g' b' t =
     case step_inst j C' i' t of
       OK v => block_run j C' g' b' (v with vs_inst_idx := SUC t.vs_inst_idx)
     | r => r` by
    (gen_tac >> irule block_run_invoke >> simp[]) >>
  simp[runs_rel_at_def]
QED

Theorem run_insts_requests_prefix[local]:
  !xs s u.
    EVERY (\i. i.inst_opcode <> INVOKE) xs /\
    run_insts k C xs s = OK u ==>
    s.vs_requests <<= u.vs_requests
Proof
  Induct >> simp[run_insts_def] >> rpt gen_tac >>
  Cases_on `step_inst k C h s` >> simp[] >>
  rpt strip_tac >>
  drule_all step_inst_requests_prefix >>
  metis_tac[IS_PREFIX_TRANS]
QED

Theorem target_prefix_requests_eq:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME b /\
  fmp_target_run k C fn.fn_name t n v /\
  fmp_target_run k C fn.fn_name t m w /\
  EVERY (\i. i.inst_opcode <> INVOKE)
    (TAKE n (DROP t.vs_inst_idx b.bb_instructions)) /\
  EVERY (\i. i.inst_opcode <> INVOKE)
    (TAKE m (DROP t.vs_inst_idx b.bb_instructions)) /\
  LENGTH v.vs_requests = LENGTH w.vs_requests ==>
  v.vs_requests = w.vs_requests
Proof
  qsuff_tac `!xs n m t v w.
      n <= m /\
      run_insts k C (TAKE n xs) t = OK v /\
      run_insts k C (TAKE m xs) t = OK w /\
      EVERY (\i. i.inst_opcode <> INVOKE) (TAKE m xs) /\
      LENGTH v.vs_requests = LENGTH w.vs_requests ==>
      v.vs_requests = w.vs_requests`
  >- (simp[fmp_target_run_def] >> strip_tac >>
      rpt strip_tac >> gvs[] >>
      rpt (qpat_x_assum `_ = _ with vs_inst_idx := _` SUBST_ALL_TAC) >>
      simp[] >>
      Cases_on `n <= m` >>
      metis_tac[NOT_LESS_EQUAL, LESS_IMP_LESS_OR_EQ]) >>
  rpt gen_tac >> strip_tac >>
  `run_insts k C (DROP n (TAKE m xs)) v = OK w` by
    (mp_tac (Q.SPECL [`TAKE n (TAKE m xs)`, `DROP n (TAKE m xs)`, `k`, `C`, `t`]
       run_insts_append) >>
     simp[TAKE_TAKE_T]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE) (DROP n (TAKE m xs))` by
    simp[EVERY_DROP] >>
  drule_all run_insts_requests_prefix >>
  metis_tac[IS_PREFIX_LENGTH_ANTI, IS_PREFIX_REFL]
QED

Theorem run_insts_read_free[local]:
  !xs s u.
    EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS) xs /\
    run_insts k C xs s = OK u ==>
    run_insts k C xs (s with vs_gas_readings := zs) =
      OK (u with vs_gas_readings := zs)
Proof
  Induct >> simp[run_insts_def] >> rpt gen_tac >>
  Cases_on `step_inst k C h s` >> simp[] >>
  strip_tac >>
  `gas_count_step k C h s = 0` by simp[Once gas_count_step_def] >>
  mp_tac (Q.SPECL [`k`, `C`, `h`, `s`, `zs`] (cj 1 frame_read_free_replay)) >>
  simp[exec_result_map_def]
QED

Theorem fmp_target_run_read_free[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME b /\
  fmp_target_run k C fn.fn_name t n u /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS)
    (TAKE n (DROP t.vs_inst_idx b.bb_instructions)) ==>
  fmp_target_run k C fn.fn_name (t with vs_gas_readings := zs) n
    (u with vs_gas_readings := zs)
Proof
  simp[fmp_target_run_def] >> strip_tac >> gvs[] >>
  drule_all run_insts_read_free >>
  disch_then (qspec_then `zs` assume_tac) >>
  qexists_tac `t1 with vs_gas_readings := zs` >> simp[venom_state_component_equality]
QED

Theorem frame_continue_target_prefix_read_free:
  fmp_target_run k C g.fn_name s n t /\
  lookup_function g.fn_name C.ctx_functions = SOME g /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
    (TAKE n (DROP s.vs_inst_idx b.bb_instructions)) /\
  FILTER (\i. i.inst_opcode = GAS)
    (TAKE n (DROP s.vs_inst_idx b.bb_instructions)) = [] ==>
  block_run k C g b (s with vs_gas_readings := zs) =
  block_run k C g b (t with vs_gas_readings := zs)
Proof
  strip_tac >>
  irule frame_continue_target_prefix >>
  simp[] >> qexists_tac `n` >> simp[] >>
  irule fmp_target_run_read_free >> simp[] >>
  fs[EVERY_MEM, FILTER_EQ_NIL] >> metis_tac[]
QED

Theorem step_inst_ok_replay_empty_count[local]:
  step_inst n C i s = OK u /\ u.vs_gas_readings = s.vs_gas_readings /\
  s.vs_gas_readings <> [] ==>
  !k zs.
    (terminates (step_inst k C i s) <=>
     terminates (step_inst k C i (s with vs_gas_readings := zs))) /\
    (terminates (step_inst k C i s) ==>
     step_inst k C i (s with vs_gas_readings := zs) =
       OK (u with vs_gas_readings := zs))
Proof
  strip_tac >>
  `gas_count_step n C i s = 0` by
    (mp_tac (Q.SPECL [`n`, `C`, `i`, `s`] (cj 1 gas_count_suffix)) >>
     simp[gas_count_suffix_def] >>
     disch_then (mp_tac o Q.AP_TERM `LENGTH : 256 word list -> num`) >>
     simp[LENGTH_DROP] >>
     Cases_on `s.vs_gas_readings` >> fs[] >> decide_tac) >>
  mp_tac (Q.INST [`N` |-> `n`, `c` |-> `0`, `C` |-> `C`,
    `i` |-> `i`, `s` |-> `s`, `u` |-> `u`] step_inst_ok_replay) >>
  simp[gas_prefix_def] >> metis_tac[]
QED

Theorem frame_step_continue_replay:
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  get_instruction b s.vs_inst_idx = SOME i /\
  step_inst 0 C i s = OK u /\
  pre = gas_prefix (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings ==>
  !zs k. block_run k C g b (s with vs_gas_readings := pre ++ zs) =
    block_run k C g b (u with <|vs_gas_readings := zs; vs_inst_idx := SUC s.vs_inst_idx|>)
Proof
  strip_tac >> rpt gen_tac >>
  `!j. step_inst j C i s = OK u` by metis_tac[step_inst_non_invoke] >>
  `gas_count_step 0 C i s = if i.inst_opcode = GAS then 1 else 0` by
    simp[Once gas_count_step_def] >>
  mp_tac (Q.INST [`N` |-> `0`, `C` |-> `C`, `i` |-> `i`, `s` |-> `s`, `u` |-> `u`,
     `c` |-> `gas_count_step 0 C i s`] step_inst_ok_replay) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`zs`, `k`] strip_assume_tac) >>
  `terminates (step_inst k C i s)` by
    (qpat_assum `!j. step_inst j C i s = OK u`
       (fn th => simp_tac (srw_ss()) [th, terminates_def])) >>
  qpat_assum `terminates (step_inst k C i s) ==> _`
    (fn th => qpat_assum `terminates (step_inst k C i s)`
      (assume_tac o MATCH_MP th)) >>
  `step_inst k C i (s with vs_gas_readings := pre ++ zs) =
      OK (u with vs_gas_readings := zs)` by
    (qpat_assum `gas_count_step 0 C i s = _` (fn count =>
       qpat_assum `pre = gas_prefix _ _` (fn prefix =>
         qpat_assum `step_inst k C i (s with vs_gas_readings := gas_prefix _ _ ++ zs) = _`
           (ACCEPT_TAC o REWRITE_RULE [count, GSYM prefix])))) >>
  mp_tac (Q.SPECL [`k`, `C`, `g`, `b`, `s with vs_gas_readings := pre ++ zs`,
    `i`, `u with vs_gas_readings := zs`] block_run_step) >>
  simp[]
QED

Theorem frame_continuation_entry_at:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME b ==>
  run_blocks (SUC k) C fn s = block_run k C fn b t
Proof
  strip_tac >> drule_then strip_assume_tac frame_continuation_entry >> gvs[]
QED

Theorem frame_continue_entry_replay:
  (!k. exec_block k C b s = OK u) /\ ~u.vs_halted /\
  s.vs_gas_readings <> [] /\ u.vs_gas_readings = s.vs_gas_readings /\
  enters_block g u v /\ lookup_block v.vs_current_bb g.fn_blocks = SOME b1 ==>
  !zs. block_run 0 C g b (s with vs_gas_readings := zs) = Error "out of fuel" /\
       !k. block_run (SUC k) C g b (s with vs_gas_readings := zs) =
           block_run k C g b1 (v with vs_gas_readings := zs)
Proof
  strip_tac >> gen_tac >>
  `!k. gas_count_block k C b s = 0` by
    (gen_tac >> mp_tac (Q.SPECL [`k`, `C`, `b`, `s`] (cj 2 gas_count_suffix)) >>
     simp[gas_count_suffix_def] >>
     disch_then (mp_tac o Q.AP_TERM `LENGTH : 256 word list -> num`) >>
     simp[LENGTH_DROP] >>
     Cases_on `s.vs_gas_readings` >> fs[] >> decide_tac) >>
  `!k. exec_block k C b (s with vs_gas_readings := zs) = OK (u with vs_gas_readings := zs)` by
    simp[cj 2 frame_read_free_replay, exec_result_map_def] >>
  simp[block_run_def, run_blocks_zero_error] >>
  qpat_assum `enters_block g u v`
    (assume_tac o MATCH_MP (Q.INST [`ws` |-> `zs`] enters_block_gas_update)) >>
  qpat_assum `enters_block g (u with vs_gas_readings := zs) (v with vs_gas_readings := zs)`
    (strip_assume_tac o MATCH_MP frame_continuation_entry) >>
  gvs[block_run_def]
QED

Theorem runs_rel_suc:
  runs_rel Obs L R /\ (!j. L' (SUC j) = L j /\ R' (SUC j) = R j) /\
  ~terminates (L' 0) /\ ~terminates (R' 0) ==>
  runs_rel Obs L' R'
Proof
  simp[runs_rel_all_fuels] >> strip_tac >> Cases
  >- simp[runs_rel_at_def] >>
  irule runs_rel_at_suc >> metis_tac[]
QED

Theorem step_inst_terminates_unique:
  terminates (step_inst n C i s) /\ terminates (step_inst m C i s) ==>
  step_inst n C i s = step_inst m C i s
Proof
  strip_tac >>
  `!e. step_inst n C i s <> Error e` by
    (Cases_on `step_inst n C i s` >> fs[terminates_def]) >>
  `!e. step_inst m C i s <> Error e` by
    (Cases_on `step_inst m C i s` >> fs[terminates_def]) >>
  `step_inst (MAX n m) C i s = step_inst n C i s` by
    (irule (cj 1 venomExecProofsTheory.fuel_mono) >>
     simp[] >> qexists_tac `n` >> simp[]) >>
  `step_inst (MAX n m) C i s = step_inst m C i s` by
    (irule (cj 1 venomExecProofsTheory.fuel_mono) >>
     simp[] >> qexists_tac `m` >> simp[]) >>
  gvs[]
QED

Theorem runs_rel_invoke_continue:
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode = INVOKE /\
  get_instruction b' t.vs_inst_idx = SOME i' /\ i'.inst_opcode = INVOKE /\
  runs_rel Link (\k. step_inst k C i s) (\k. step_inst k C' i' t) /\
  (!r r'. Link r r' ==>
    (?u v. r = OK u /\ r' = OK v /\ runs_rel Obs
       (\k. block_run k C g b (u with vs_inst_idx := SUC s.vs_inst_idx))
       (\k. block_run k C' g' b' (v with vs_inst_idx := SUC t.vs_inst_idx))) \/
    ((~?u. r = OK u) /\ (~?v. r' = OK v) /\ Obs r r')) ==>
  runs_rel Obs (\k. block_run k C g b s) (\k. block_run k C' g' b' t)
Proof
  strip_tac >>
  mp_tac (Q.INST [
    `First` |-> `\k. step_inst k C i s`,
    `First'` |-> `\k. step_inst k C' i' t`,
    `Next` |-> `\u k. block_run k C g b (u with vs_inst_idx := SUC s.vs_inst_idx)`,
    `Next'` |-> `\v k. block_run k C' g' b' (v with vs_inst_idx := SUC t.vs_inst_idx)`,
    `Obs` |-> `Obs:exec_result -> exec_result -> bool`, `Link` |-> `Link`
    ] runs_rel_continue_ok) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (asm_rewrite_tac[] >> conj_tac
      >- (rpt strip_tac >> irule (cj 1 venomExecProofsTheory.fuel_mono) >>
          conj_tac >- (Cases_on `step_inst k C i s` >> fs[terminates_def]) >>
          qexists_tac `k` >> simp[]) >>
      rpt strip_tac >> irule block_run_fuel_mono >>
      conj_tac
      >- (Cases_on `block_run k C g b (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
          fs[terminates_def]) >>
      simp[]) >>
  `!k. block_run k C g b s =
      case step_inst k C i s of
        OK u => block_run k C g b (u with vs_inst_idx := SUC s.vs_inst_idx)
      | r => r` by simp[block_run_invoke] >>
  `!k. block_run k C' g' b' t =
      case step_inst k C' i' t of
        OK v => block_run k C' g' b' (v with vs_inst_idx := SUC t.vs_inst_idx)
      | r => r` by simp[block_run_invoke] >>
  asm_rewrite_tac[]
QED

Theorem frame_invoke_read_free_terminates:
  get_instruction b s.vs_inst_idx = SOME i /\ i.inst_opcode = INVOKE /\
  step_inst n C i s = OK u /\ u.vs_gas_readings = s.vs_gas_readings /\
  s.vs_gas_readings <> [] ==>
  !k. (terminates (block_run k C g b s) \/
       terminates (block_run k C g b (s with vs_gas_readings := []))) ==>
      (terminates (block_run k C g b (u with vs_inst_idx := SUC s.vs_inst_idx)) \/
       terminates (block_run k C g b
         (u with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := []|>)))
Proof
  strip_tac >> gen_tac >>
  drule_all_then (qspecl_then [`k`, `[]`] strip_assume_tac) step_inst_ok_replay_empty_count >>
  `block_run k C g b s =
     case step_inst k C i s of
       OK w => block_run k C g b (w with vs_inst_idx := SUC s.vs_inst_idx)
     | r => r` by
    (irule block_run_invoke >> asm_rewrite_tac[]) >>
  `block_run k C g b (s with vs_gas_readings := []) =
     case step_inst k C i (s with vs_gas_readings := []) of
       OK w => block_run k C g b (w with vs_inst_idx := SUC s.vs_inst_idx)
     | r => r` by
    (mp_tac (Q.INST [`fn` |-> `g`, `s` |-> `s with vs_gas_readings := []`] block_run_invoke) >>
     simp[]) >>
  `terminates (step_inst k C i s) ==> step_inst k C i s = OK u` by
    (strip_tac >>
     mp_tac (Q.INST [`n` |-> `k`, `m` |-> `n`] step_inst_terminates_unique) >>
     simp[terminates_def]) >>
  Cases_on `step_inst k C i s` >>
  Cases_on `step_inst k C i (s with vs_gas_readings := [])` >>
  gvs[terminates_def]
QED

Theorem runs_rel_strengthen:
  runs_rel A L R /\
  (!a b. terminates (L a) /\ terminates (R b) /\ A (L a) (R b) ==>
         B (L a) (R b)) ==>
  runs_rel B L R
Proof
  simp[runs_rel_def] >> metis_tac[]
QED

Theorem runs_rel_call_source_ok:
  runs_rel Post (\k. step_inst k C i s) Target /\ Target n = OK v /\
  (!r r'. Post r r' ==> ((?u. r = OK u) <=> (?w. r' = OK w))) ==>
  ?m u. step_inst m C i s = OK u
Proof
  simp[runs_rel_def] >> strip_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[terminates_def] >>
  metis_tac[]
QED

Theorem runs_rel_call_ok_pair:
  runs_rel Post (\k. step_inst k C i s) (\k. step_inst k C' i' t) /\
  step_inst m C i s = OK u /\ step_inst n C' i' t = OK v ==>
  Post (OK u) (OK v) /\
  runs_rel (\r r'. r = OK u /\ r' = OK v)
    (\k. step_inst k C i s) (\k. step_inst k C' i' t)
Proof
  strip_tac >>
  `terminates (step_inst m C i s) /\ terminates (step_inst n C' i' t)` by
    simp[terminates_def] >>
  `!k. terminates (step_inst k C i s) ==> step_inst k C i s = OK u` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`n` |-> `k`] step_inst_terminates_unique) >> simp[]) >>
  `!k. terminates (step_inst k C' i' t) ==> step_inst k C' i' t = OK v` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`n` |-> `k`, `m` |-> `n`, `C` |-> `C'`, `i` |-> `i'`, `s` |-> `t`]
       step_inst_terminates_unique) >> simp[]) >>
  conj_tac
  >- (qpat_assum `runs_rel Post _ _`
        (mp_tac o CONJUNCT1 o BETA_RULE o REWRITE_RULE [runs_rel_def]) >>
      disch_then (qspec_then `m` mp_tac) >> asm_rewrite_tac[] >>
      metis_tac[]) >>
  irule runs_rel_strengthen >> qexists_tac `Post` >> simp[]
QED
