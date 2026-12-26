(*
 * Scratch, statements only: the O2 stages before the n-th gas reading, for
 * the positions that keep the initial state.  Every Theorem whose proof is
 * `cheat` is a statement, not a result.
 *
 * Each text is read off the uncut one: the same code hypotheses, the entry
 * safety and the stale fact asked before the n-th reading, and one
 * conclusion, same_state_step.  RemoveUnused at 28, 33 and 36 is not here:
 * its one text is the two-filter driver of o2CutFilterScratch.  Nor is
 * ConcretizeMemLoc at 37: its one text is cml_cut_stage of
 * o2ConcretizeCutScratch.
 *)
Theory o2CutStageScratch
Ancestors
  o2ScfgVisitRunScratch decodeStopReach ptrSafeRun o1ContractSimplifyCfgSrcFrame
  contextCodegenRel venomWf
  o2CutFilterScratch o2GasTopConsumerScratch o2RunStagesScratch
  o2PrefixStageFold o2StretchStageFold o2ConcretizeCutScratch
  o2FmpCutFormScratch o2DseStale o2PtrRow o2PassContract o1PassContract
  o1PassLift gasEvents passSimulationDefs venomExecSemantics venomInst list
  midAc49EventPrefix frameFinitePrefix o1SafeUpto gasOracleReplay
  o2DynRootsDefs o2FmpLoweringHandoffDefs loadElimSites venomState
  o2PtrInPlaceScratch venomPassSchedule o2DsePair o2RunAssignElim
  o2ScfgVisitLegsScratch o2DseSkeletonGenScratch[qualified]

(* ===== Positions 37 to 56 ===== *)

fun beta tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm));

(* o2_stretch_stage before the n-th reading, over the per-function relation
   of fmp_handoff_cut.  The static invariant is the one of that text, whose
   run facts concretize_cut_static_row concludes.  As in o2_stretch_stage no
   site fact is asked: at LoadElimination's and CSE's inputs, 43 and 52, it
   comes inside from o2_late_ptr_row, on the visits before the cut only, by
   le44_cut_sites and cse53_cut_sites below. *)
local
  val (hyps, stretch) = dest_imp (concl (SPEC_ALL o2_stretch_stage))
  val (vars, body) = strip_forall stretch
  val (entry_hyps, rel) = dest_imp body
  val removed = hd (snd (strip_comb rel))
  val own = ``\e:string # num. FST e <> g /\ (del:string # num -> bool) e``
  val at_38 = snd (dest_imp (concl (SPEC_ALL fmp_handoff_cut)))
  val at_56 = subst
    [own |-> removed,
     ``stretch_ctx C form 38 g`` |-> ``stretch_ctx C form 56 g``,
     ``(form:num -> string -> ir_function) 38 g`` |->
     ``(form:num -> string -> ir_function) 56 g``] at_38
in
  val stretch_cut = mk_imp (hyps,
    list_mk_forall (vars, mk_imp (entry_hyps, beta at_56)))
end;

Theorem o2_stretch_cut_stage:
  ^stretch_cut
Proof
  cheat
QED

(* ===== The site facts of the stretch inside the cut ===== *)

(* The cut forms of the site premises of mid_le44_fixed_filling and
   mid_cse53_fixed_filling: the last premise of o2_stretch_lowered_row_cut at
   one position q, for an entry related at the cut.  The premises are
   o2_stretch_stage's, the pointer row at 38 among them. *)
val site_filling =
  let
    val (hyps, stretch) = dest_imp (concl (SPEC_ALL o2_stretch_stage))
    val entry_hyps = fst (dest_imp (snd (strip_forall stretch)))
    val sites = last (strip_conj (fst (dest_imp
                  (concl (SPEC_ALL o2_stretch_lowered_row_cut)))))
    val facts = snd (dest_imp (snd (strip_forall sites)))
  in fn q => mk_imp (mk_conj (hyps, entry_hyps),
                     beta (subst [``q:num`` |-> q] facts))
  end;

(* LoadElimination's input.  The row comes from 38 by o2_late_ptr_row_step at
   38 to 42. *)
Theorem le44_cut_sites:
  ^(site_filling ``43n``)
Proof
  cheat
QED

(* CSE's input.  The carry of the site facts from LoadElimination's input
   over 44 to 52 is a hypothesis with no supplier. *)
Theorem cse53_cut_sites:
  ^(let
      val (hyps, at_52) = dest_imp (site_filling ``52n``)
      val at_43 = snd (dest_imp (site_filling ``43n``))
    in mk_imp (mk_conj (hyps, mk_imp (at_43, at_52)), at_52) end)
Proof
  cheat
QED

(* ===== The step of a stage that keeps the state ===== *)

Definition same_state_step_def:
  same_state_step D n C C' vs <=>
    !lo. o2_safe_cut D lo n C vs ==>
         o2_safe_cut D lo n C' vs /\ runs_agree_upto D n C C' vs
End

(* ===== The generic step ===== *)

val same_readings =
  ``\(s:venom_state) (t:venom_state). s.vs_gas_readings = t.vs_gas_readings``;

(* o2_safe_cut's clauses at the output, and the two pull-back hypotheses of
   taint_within_upto_transport, at one initial state. *)
val safe_clauses =
  strip_conj (rhs (snd (strip_forall (concl o2_safe_cut_def))));
fun at_output tm =
  subst [``C:venom_context`` |-> ``C':venom_context``] tm;
val code_out = at_output (list_mk_conj (List.take (safe_clauses, 5)));
val mem_out = at_output (last safe_clauses);

fun no_beta tm = rhs (concl (QCONV (DEPTH_CONV BETA_CONV) tm));
val taint_pullbacks =
  let
    val hyps = strip_conj (fst (dest_imp
                 (concl (SPEC_ALL taint_within_upto_transport))))
    val _ = length hyps = 5 orelse raise Fail "taint transport changed"
  in
    no_beta (subst [``k:num`` |-> ``n:num``,
                    ``vs':venom_state`` |-> ``vs:venom_state``,
                    ``E:venom_state -> venom_state -> bool`` |-> same_readings]
      (list_mk_conj (List.take (List.drop (hyps, 2), 2))))
  end;

val at_frames = inst [alpha |-> ``:call_frame list``,
                       Type.beta |-> ``:(num # num) option list``];

fun pair_at (boundary, pulls) = ``
  ^(at_frames boundary) (gas_cut n vs) F lo vs C B /\
  ^pulls (gas_cut n vs) ^same_readings F vs vs C C' B``;

(* The pass-level hypothesis, asked where the input is safe before the cut.
   Per clause of the output's safety:
   - code_row_carry gives the code clauses;
   - the pointer clause is the driver of the named form at the pair;
   - taint_within_upto_transport gives the taint clause at the two pull-backs;
   - mem_row_carry_where, or its plain twin, gives the memory clause;
   - runs_agree_upto_of_whole gives the runs of a pass that needs no safety
     for them.
   The two driver forms do not imply each other: a plain pull-back may land on
   a stopped partner of a state that is not stopped. *)
fun step_of form = ``
  dead_wf D /\ (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  (!lo. o2_safe_cut D lo n C vs ==>
     ^code_out /\ ^mem_out /\ runs_agree_upto D n C C' vs /\
     ^taint_pullbacks /\ ?B. ^(pair_at form)) ==>
  same_state_step D n C C' vs``;

val where_form = (``boundary_run_ok_where``, ``pulls_back_where``);

Theorem same_state_step_where:
  ^(step_of where_form)
Proof
  cheat
QED

Theorem same_state_step_plain_where:
  ^(step_of (``boundary_union_ok_where``, ``pulls_back_plain_where``))
Proof
  cheat
QED

(* ===== The two ends of the step ===== *)

val uncut = subst [``retaint:bool`` |-> F]
  (snd (dest_imp (concl (SPEC_ALL scfg_run_stage))));
val uncut_runs = list_mk_conj
  (filter (not o same_const ``src_inv_of`` o fst o strip_comb)
     (strip_conj uncut));

(* At the whole-run index the step is the uncut stage. *)
Theorem runs_agree_upto_whole:
  runs_agree_upto D (SUC (LENGTH vs.vs_gas_readings)) C C' vs <=> ^uncut_runs
Proof
  `!r. ends_before (SUC (LENGTH vs.vs_gas_readings)) vs r <=> terminates r` by
    (Cases >> simp[ends_before_def, terminates_def]) >>
  simp[runs_agree_upto_def, ctx_sim_fuel_def]
QED

(* One way only: src_inv_of hides lo, so the uncut stage does not say that
   its output is safe at the input's lo. *)
Theorem same_state_step_whole:
  same_state_step D (SUC (LENGTH vs.vs_gas_readings)) C C' vs /\
  src_inv_of F o2_ptr_ok D C vs ==>
  ^uncut
Proof
  `!X. src_inv_of F o2_ptr_ok D X vs <=>
       ?p. o2_safe_cut D p (SUC (LENGTH vs.vs_gas_readings)) X vs` by
    (simp[src_inv_of_def, o2_safe_cut_def, ptr_run_where_def,
          taintAgreeReadWindowTheory.ptr_discipline_of_def,
          unitMemInvTheory.mem_inv_raw_reachable] >>
     gen_tac >> eq_tac >> strip_tac
     >- (rename1 `fixed_region_reserved lower X` >>
         qexists_tac `lower` >> simp[] >> rpt conj_tac >>
         metis_tac[taint_within_upto_whole]) >>
     simp[] >> rpt conj_tac >> metis_tac[taint_within_upto_all]) >>
  simp[same_state_step_def, runs_agree_upto_whole] >> metis_tac[]
QED

(* Within the readings the step is the cut step with nothing deleted.  The
   simulation clauses are not used: cut_step carries the safety and the
   events only. *)
Triviality gas_cut_prefix_variant:
  gas_variant vs vs' /\
  gas_prefix n vs.vs_gas_readings = gas_prefix n vs'.vs_gas_readings /\
  n <= LENGTH (gas_events_blocks fuel C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ==>
  ?k tail. gas_events_blocks k C fn
    (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) =
    TAKE n (gas_events_blocks fuel C fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ++ tail
Proof
  Cases_on `n = 0` >- simp[] >> strip_tac >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `finite_run_prefix C fn s (TAKE n (gas_events_blocks fuel C fn s))` by
    (irule gas_events_blocks_prefix >> fs[]) >>
  drule (cj 2 finite_prefix_gas_replay) >>
  disch_then (qspec_then `vs'.vs_gas_readings` mp_tac) >>
  `LENGTH (TAKE n (gas_events_blocks fuel C fn s)) = n` by simp[LENGTH_TAKE_EQ] >>
  impl_tac >- simp[Abbr `s`] >>
  `s with vs_gas_readings := vs'.vs_gas_readings =
    vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    fs[gas_variant_def, Abbr `s`, venom_state_component_equality] >>
  simp[] >> disch_then (mp_tac o MATCH_MP finite_run_prefix_realizable) >>
  disch_then (qx_choose_then `k` (qspec_then `k` mp_tac)) >> simp[] >>
  metis_tac[]
QED

Theorem same_state_step_cut:
  (!n vs. st_ok vs /\ n <= LENGTH vs.vs_gas_readings ==>
          same_state_step D n C C' vs) /\
  C'.ctx_entry = C.ctx_entry /\
  (!name fn lbl.
     C.ctx_entry = SOME name /\
     lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     ?fn' lbl'. lookup_function name C'.ctx_functions = SOME fn' /\
                fn_entry_label fn' = SOME lbl') ==>
  cut_step st_ok (\e. F) D lo C C'
Proof
  strip_tac >> simp[cut_step_def] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `es = gas_events_blocks fuel C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` >>
  `LENGTH (TAKE n es) = n` by simp[LENGTH_TAKE_EQ] >>
  `gas_prefix n vs.vs_gas_readings = gas_prefix n vs'.vs_gas_readings` by
    fs[gas_event_pad_no_deletions] >>
  `o2_safe_cut D lo n C vs'` by
    (qpat_assum `gas_variant vs vs'`
       (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [gas_variant_def] th]) >>
     irule o2_safe_cut_readings >> simp[]) >>
  `o2_safe_cut D lo n C' vs' /\ runs_agree_upto D n C C' vs'` by
    metis_tac[same_state_step_def] >>
  simp[] >>
  `?fn' lbl'. lookup_function name C'.ctx_functions = SOME fn' /\
              fn_entry_label fn' = SOME lbl'` by metis_tac[] >>
  `?k tail. gas_events_blocks k C fn
      (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) =
      TAKE n es ++ tail` by
    (qunabbrev_tac `es` >> metis_tac[gas_cut_prefix_variant]) >>
  `TAKE n (TAKE n es ++ tail) = TAKE n es` by
    metis_tac[TAKE_APPEND1, TAKE_LENGTH_ID, arithmeticTheory.LESS_EQ_REFL] >>
  qpat_x_assum `runs_agree_upto D n C C' vs'` mp_tac >>
  simp[runs_agree_upto_def] >> strip_tac >>
  qpat_x_assum `!j. ?p extra. gas_events_blocks p C' fn' _ = _`
    (qspec_then `k` mp_tac) >> simp[]
QED

(* The stale fact and the site facts at the whole-run index. *)
Triviality cut_roots_left:
  j < LENGTH visits ==> roots_at (visits ++ rest) j = roots_at visits j
Proof
  strip_tac >> simp[roots_at_def, EL_APPEND_EQN, TAKE_APPEND1]
QED

Triviality cut_demand_left:
  gen_demanded visits k g ==> gen_demanded (visits ++ rest) k g
Proof
  simp[gen_demanded_def] >> rpt strip_tac >>
  qexistsl_tac [`j`,`r`] >>
  simp[cut_roots_left, EL_APPEND_EQN] >> intLib.ARITH_TAC
QED

Triviality cut_dyn_sep_left:
  dyn_sep (visits ++ rest) ==> dyn_sep visits
Proof
  simp[dyn_sep_def] >> strip_tac >> gen_tac >> strip_tac >>
  `k < LENGTH (visits ++ rest)` by (simp[] >> intLib.ARITH_TAC) >>
  first_x_assum (qspec_then `k` mp_tac) >>
  simp[cut_roots_left, EL_APPEND_EQN] >> metis_tac[cut_demand_left]
QED

Theorem site_facts_upto_whole:
  (o2_stale_run_upto (SUC (LENGTH vs.vs_gas_readings)) C vs <=>
   o2_stale_run_ok C vs) /\
  (frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn fn inst u ==>
   (le_sites_upto (SUC (LENGTH vs.vs_gas_readings)) vs C fn u <=>
    le_sites_ok C fn u))
Proof
  simp[o2_stale_run_upto_def, o2_stale_run_ok_def] >> strip_tac >>
  simp[le_sites_upto_def, le_sites_ok_def] >>
  eq_tac
  >- (strip_tac >> gen_tac >> first_x_assum (qspecl_then [`fuel`,
        `frame_visits [] (trace_function fuel C fn u)`, `[]`] mp_tac) >>
      simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `frame_visits [] (trace_function fuel C fn u) = visits ++ rest` >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[EVERY_APPEND] >> strip_tac >>
  conj_tac >- metis_tac[cut_dyn_sep_left] >>
  rpt strip_tac >>
  `k < LENGTH (visits ++ rest)` by (simp[] >> intLib.ARITH_TAC) >>
  qpat_x_assum `!j. _ ==> le_static_sites_ok fn (visits ++ rest) j`
    (qspec_then `k` mp_tac) >>
  fs[le_static_sites_ok_def, cut_roots_left, EL_APPEND_EQN]
QED

(* ===== The stages ===== *)

(* The uncut stage's text before the n-th reading: its hypotheses at
   retaint = F without the entry safety, the stale fact cut. *)
fun is_safety h = same_const ``src_inv_of`` (fst (strip_comb h));

fun cut_hyps th =
  let
    val hyps = strip_conj (fst (dest_imp (concl (SPEC_ALL th))))
    val (safety, rest) = partition is_safety hyps
    fun arg k = List.nth (snd (strip_comb (hd safety)), k)
    val (D, C, vs) = (arg 2, arg 3, arg 4)
    val at_n = subst
      [``retaint:bool`` |-> F,
       ``o2_stale_run_ok ^C ^vs`` |-> ``o2_stale_run_upto n ^C ^vs``]
    fun trivial h = Lib.exists (aconv h) [T, ``24 <= (j:num) ==> ~F``]
  in ((D, C, vs), filter (not o trivial) (map at_n rest)) end;

fun output_of th =
  let
    val concls = strip_conj (snd (dest_imp (concl (SPEC_ALL th))))
    val sim = Lib.first (same_const ``ctx_sim_fuel`` o fst o strip_comb) concls
  in List.nth (snd (strip_comb sim), 3) end;

fun cut_stage th =
  let val ((D, C, vs), hyps) = cut_hyps th
  in mk_imp (list_mk_conj hyps,
             ``same_state_step ^D n ^C ^(output_of th) ^vs``) end;

(* ===== The passes with a filtered pull-back ===== *)

(* The stale fact at 28 and 33: o2_stale_run_upto_of_safe, its restore
   discipline there by o2_restore_discipline_fold. *)
Theorem dse_memory_cut_stage:
  ^(cut_stage dse_memory_run_stage)
Proof
  cheat
QED

Theorem dse_store_cut_stage:
  ^(cut_stage o2_prefix_dse_store)
Proof
  cheat
QED

(* le_sites_upto comes inside from le_sites_upto_of_safe, whose hypotheses
   are all here, as le_run_stage derives le_sites_ok. *)
Theorem le_cut_stage:
  ^(cut_stage le_run_stage)
Proof
  cheat
QED

Theorem m2v_cut_stage:
  ^(cut_stage m2v_run_stage)
Proof
  cheat
QED

Theorem lower_dload_cut_stage:
  ^(cut_stage lower_dload_run_stage)
Proof
  cheat
QED

Theorem cse_cut_stage:
  ^(cut_stage cse_run_stage)
Proof
  cheat
QED

(* ===== The syntactic passes ===== *)

Theorem prefix_first_cut_stage:
  ^(cut_stage o2_prefix_first)
Proof
  cheat
QED

Theorem scfg_cut_stage:
  ^(cut_stage scfg_run_stage)
Proof
  cheat
QED

Theorem sccp_cut_stage:
  ^(cut_stage sccp_run_stage)
Proof
  cheat
QED

Theorem make_ssa_cut_stage:
  ^(cut_stage make_ssa_run_stage)
Proof
  cheat
QED

Theorem phi_elim_cut_stage:
  ^(cut_stage phi_elim_run_stage)
Proof
  cheat
QED

(* AffineFolding, assembled from the generic step and the three carriers.
   The two texts before it are what no typed text gives: af_run_stage's
   own parts take src_inv_of at the input, which is not there before the
   cut. *)
val af_cut_hyps = list_mk_conj (snd (cut_hyps af_run_stage));

(* The pairing relation B of tm, taken to be ip_pair at the output. *)
fun ip_pair_for tm =
  let
    val b = first (fn v => fst (dest_var v) = "B") (free_vars tm)
    val pair = ``ip_pair C'``
  in
    b |-> inst (match_type (type_of pair) (type_of b)) pair
  end;
fun at_ip_pair tm = subst [ip_pair_for tm] tm;

(* af_stage_context_result and af_stage_prefix in the form the step asks:
   neither takes the entry safety. *)
Theorem af_stage_runs_whole:
  ^af_cut_hyps ==>
  runs_agree_upto D (SUC (LENGTH vs.vs_gas_readings)) C C' vs
Proof
  strip_tac >> rewrite_tac[runs_agree_upto_whole] >> rpt conj_tac
  >- (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
      drule_all af_stage_context_result >> strip_tac >>
      irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
      metis_tac[o1CtxShapePropsTheory.o1_ctx_shape_no_intret_at])
  >- (rpt strip_tac >>
      `terminates (run_context fuel C vs)` by simp[terminates_def] >>
      drule_all af_stage_context_result >>
      metis_tac[frame_result_rel_revert_payload]) >>
  mp_tac af_stage_prefix >> impl_tac >- asm_rewrite_tac[] >>
  disch_then ACCEPT_TAC
QED

(* af_ptr_state_ok_pair, af_stage_pulls_back, af_taint_observations and
   af_ip_mem_carry before the cut. *)
Theorem af_cut_pair:
  ^af_cut_hyps /\ o2_safe_cut D lo n C vs ==>
  ^(at_ip_pair (pair_at where_form)) /\
  ^taint_pullbacks /\
  !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    frame_reachable F vs C stk PG G tn fn i s /\ gas_cut n vs s /\
    ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
    (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t) /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)
Proof
  strip_tac >>
  `EVERY (\fn. wf_ssa fn) C.ctx_functions` by
    (fs[EVERY_MEM, o2FnRowCheckTheory.o2_fn_row_djmp_inv_def,
        o2FnRowCheckTheory.o2_fn_row_def, Excl "isPREFIX"] >> metis_tac[]) >>
  `boundary_run_ok_where (gas_cut n vs) F lo vs C (ip_pair C')` by
    (simp[boundary_run_ok_where_def] >> rpt gen_tac >> strip_tac >>
     gvs[ip_pair_def, o2PtrRunDriverTheory.alloc_bound_ok_def] >>
     disj1_tac >> irule af_ptr_state_ok_pair_upto >> metis_tac[]) >>
  drule_all af_stage_pulls_back_cut >> strip_tac >>
  drule_all af_taint_observations_cut >> strip_tac >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >> drule_all af_ip_mem_carry_cut >> simp[]
QED

Theorem af_cut_stage:
  ^(cut_stage af_run_stage)
Proof
  strip_tac >>
  `j < 36 /\ EL j o2_fn_passes = CFP_Simple VP_AffineFolding` by
    gvs[o2_fn_passes_def] >>
  `!P. EVERY (\fn. o2_ptr_ok P fn) C.ctx_functions ==>
       ?P'. EVERY (\fn. o2_ptr_ok P' fn /\ o2_ptr_ok P' (reachable_fn fn))
              C'.ctx_functions` by
    metis_tac[af_stage_static_o2_ptr_ok] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by metis_tac[af_no_new_dalloca] >>
  `ctx_dload_count C' <= ctx_dload_count C` by metis_tac[af_dload_count] >>
  irule same_state_step_where >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  gen_tac >> strip_tac >>
  mp_tac (Q.INST [`pass` |-> `CFP_Simple VP_AffineFolding`] code_row_carry) >>
  impl_tac
  >- (qpat_assum `o2_safe_cut D lo n C vs`
        (EVERY o map assume_tac o CONJUNCTS o REWRITE_RULE [o2_safe_cut_def]) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  mp_tac af_cut_pair >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  mp_tac (INST [ip_pair_for (concl mem_row_carry_where),
                ``E:venom_state -> venom_state -> bool`` |-> same_readings,
                ``k:num`` |-> ``n:num``, ``vs':venom_state`` |-> ``vs:venom_state``]
            mem_row_carry_where) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> BETA_TAC
      >- simp[gas_cut_def] >>
      metis_tac[]) >>
  strip_tac >>
  `runs_agree_upto D n C C' vs` by
    metis_tac[af_stage_runs_whole, runs_agree_upto_of_whole] >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem ao_cut_stage:
  ^(cut_stage ao_run_stage)
Proof
  cheat
QED

Theorem ae_cut_stage:
  ^(cut_stage ae_run_stage_same)
Proof
  cheat
QED

Theorem rta_cut_stage:
  ^(cut_stage rta_run_stage)
Proof
  cheat
QED

Theorem prefix_forwarding_cut_stage:
  ^(cut_stage o2_prefix_forwarding)
Proof
  cheat
QED

(* ===== The pair texts of the passes with a landed pairing relation ===== *)

(* af_cut_pair's conclusion at the pairing relation rel, from the hypotheses
   of th and the entry safety before the cut.  The three relations at the
   passes' whole-run driver statements: ip_pair (SCCP), ae_keep2_pair
   (AssignElimination) and scfg_run_frame (SimplifyCFG). *)
fun cut_pair th rel =
  let
    val body = snd (dest_imp (concl (SPEC_ALL af_cut_pair)))
    val ip = find_term
      (fn t => is_comb t andalso same_const (rator t) ``ip_pair``) body
    val at = inst (match_type (type_of rel) (type_of ip))
  in
    mk_imp (mk_conj (at (list_mk_conj (snd (cut_hyps th))),
                     ``o2_safe_cut D lo n C vs``),
            subst [ip |-> at rel] body)
  end;

Theorem sccp_cut_pair:
  ^(cut_pair sccp_run_stage ``ip_pair C'``)
Proof
  cheat
QED

Theorem ae_cut_pair:
  ^(cut_pair ae_run_stage_same ``ae_keep2_pair C'``)
Proof
  cheat
QED

(* One round of memory dead-store elimination, at the boundary of
   dse_one_round, whose B this is. *)
Theorem dse_round_cut_pair:
  ^(cut_pair dse_one_round
      (first (fn v => fst (dest_var v) = "B")
         (free_vars (concl (SPEC_ALL dse_one_round)))))
Proof
  cheat
QED

(* The positions are those of scfg_run_pulls_back. *)
Theorem scfg_cut_pair:
  MEM j [6; 12; 22:num] ==> ^(cut_pair scfg_run_stage ``scfg_run_frame``)
Proof
  cheat
QED

Theorem scfg_cut_boundary:
  ^(let val (rows, rest) = dest_imp (concl (SPEC_ALL scfg_cut_pair))
        val (hyps, pair) = dest_imp rest
    in mk_imp (rows, mk_imp (hyps, hd (strip_conj pair))) end)
Proof
  disch_then kall_tac >> disch_then (strip_assume_tac o CONJUNCT1) >>
  simp[boundary_run_ok_where_def, scfg_run_frame_def] >>
  rpt strip_tac
  >- metis_tac[scfg_run_pair_ptr_state_ok]
  >- (drule frame_reachable_while_unrestricted >> strip_tac >>
      drule frame_reachable_functions_member >> strip_tac >>
      drule scfg_frame_reachable_active >> strip_tac >>
      rename1 `active_inst g ins u` >>
      `fn_inst_wf g` by
        fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
      `inst_wf ins` by
        (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
      drule_all scfg_run_pair_fields >> simp[]) >>
  metis_tac[scfg_run_partner_ptr_state_alloc_bound]
QED

(* The relation is the one m2v_run_stage's proof runs over, read off
   m2v_stopped_pullback.  It names the function supply of the rewrite, which
   the stage does not: as in m2v_stage_dispatch some supply gives the
   pass's output. *)
val m2v_pull = rand (snd (dest_imp (concl
  (SPEC_ALL o2DseSkeletonGenScratchTheory.m2v_stopped_pullback))));

(* The first conjunct of m2v_cut_pair, from the hypotheses
   m2v_stage_dispatch_upto hands on.  It is here and not beside
   m2v_boundary_run because o2CutFilterScratch, which defines
   boundary_run_ok_where, imports that theory. *)
Theorem m2v_boundary_run_upto:
  ^(let
      val hyps = fst (dest_conj (fst (dest_imp (concl
        (SPEC_ALL o2DseSkeletonGenScratchTheory.m2v_boundary_run)))))
      val cut = subst [``src_inv_of F o2_ptr_ok D C vs`` |->
                       ``o2_safe_cut D lo n C vs``] hyps
    in mk_imp (cut, ``boundary_run_ok_where (gas_cut n vs) F lo vs C ^m2v_pull``) end)
Proof
  cheat
QED

Theorem m2v_cut_pair:
  ^(let val (hyps, pair) = dest_imp (beta (cut_pair m2v_run_stage m2v_pull))
    in mk_imp (hyps, mk_exists (``fsup:ir_function -> ir_supply``, pair)) end)
Proof
  cheat
QED
