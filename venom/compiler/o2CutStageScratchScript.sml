(*
 * Scratch, statements only: the O2 stages before the n-th gas reading, for
 * the positions that keep the initial state.  Every Theorem whose proof is
 * `cheat` is a statement, not a result.
 *
 * Each text is read off the uncut one: the same code hypotheses, the entry
 * safety and the stale fact asked before the n-th reading, and one
 * conclusion, same_state_step.  RemoveUnused at 28, 33 and 36 is not here:
 * its one text is the two-filter driver of o2CutFilterScratch.
 *)
Theory o2CutStageScratch
Ancestors
  o2CutFilterScratch o2GasTopConsumerScratch o2RunStagesScratch
  o2PrefixStageFold o2StretchStageFold o2ConcretizeCutScratch
  o2FmpCutFormScratch o2DseStale o2PtrRow o2PassContract o1PassContract
  o1PassLift gasEvents passSimulationDefs venomExecSemantics venomInst list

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

(* The run ends, and has read fewer than n times. *)
Definition ends_before_def:
  ends_before n vs r <=>
    case r of
      OK u => gas_cut n vs u
    | Halt u => gas_cut n vs u
    | Abort a u => gas_cut n vs u
    | IntRet v u => gas_cut n vs u
    | Error e => F
End

(* What a stage says of the two runs from one state.  A list of n or more
   readings decides the first n events only.  Past the end of the list every
   run is inside the cut, and all the events count. *)
Definition runs_agree_upto_def:
  runs_agree_upto D n C C' vs <=>
    (!fuel. ends_before n vs (run_context fuel C vs) ==>
       dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs)) /\
    (!fuel u.
       run_context fuel C vs = Abort Revert_abort u /\ gas_cut n vs u ==>
       ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
            u'.vs_returndata = u.vs_returndata) /\
    !name fn fn' lbl lbl' fuel evs.
      C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl /\
      lookup_function name C'.ctx_functions = SOME fn' /\
      fn_entry_label fn' = SOME lbl' /\
      gas_events_blocks fuel C fn
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                   vs_inst_idx := 0|>) = evs ==>
      ?fuel' extra.
        gas_events_blocks fuel' C' fn'
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl';
                     vs_inst_idx := 0|>) =
        (if n <= LENGTH vs.vs_gas_readings then TAKE n evs else evs) ++ extra
End

Definition same_state_step_def:
  same_state_step D n C C' vs <=>
    !lo. o2_safe_cut D lo n C vs ==>
         o2_safe_cut D lo n C' vs /\ runs_agree_upto D n C C' vs
End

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
  cheat
QED

(* One way only: src_inv_of hides lo, so the uncut stage does not say that
   its output is safe at the input's lo. *)
Theorem same_state_step_whole:
  same_state_step D (SUC (LENGTH vs.vs_gas_readings)) C C' vs /\
  src_inv_of F o2_ptr_ok D C vs ==>
  ^uncut
Proof
  cheat
QED

(* Within the readings the step is the cut step with nothing deleted.  The
   simulation clauses are not used: cut_step carries the safety and the
   events only. *)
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
  cheat
QED

(* The stale fact and the site facts at the whole-run index. *)
Theorem site_facts_upto_whole:
  (o2_stale_run_upto (SUC (LENGTH vs.vs_gas_readings)) C vs <=>
   o2_stale_run_ok C vs) /\
  (frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn fn inst u ==>
   (le_sites_upto (SUC (LENGTH vs.vs_gas_readings)) vs C fn u <=>
    le_sites_ok C fn u))
Proof
  cheat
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

(* The stale fact at 28 and 33 has no row that gives it: the restore
   discipline of o2_stale_run_upto_of_safe is a row at 16 and 25 only. *)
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

(* ConcretizeMemLoc, one text for the run before the n-th reading and for the
   whole run, at n = SUC (LENGTH vs.vs_gas_readings).  It concludes what
   input_cut in o2FmpCutFormScratch asks of the run, over
   fn_static_o2_ptr_ok, and not o1_static_inv.
   Suppliers at the whole run: o2_safe_cut_whole for the safety and
   runs_agree_upto_whole for the observations; the static end exists by
   concretize_stage_max_live_eom. *)
val cml_static = snd (dest_imp (concl (SPEC_ALL concretize_cut_static_row)));

Theorem cml_cut_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes))
    C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_djmp_inv 36) C.ctx_functions /\
  (?names. callee_first names C.ctx_functions) /\
  dead_wf D /\ o1_run_state_ok vs /\ o2_safe_cut D lo n C vs /\
  fmp_variant_room NONE C' vs ==>
  (?eom. max_live_eom C' = SOME eom /\ ^cml_static) /\
  runs_agree_upto D n C C' vs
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

Theorem af_cut_stage:
  ^(cut_stage af_run_stage)
Proof
  cheat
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
