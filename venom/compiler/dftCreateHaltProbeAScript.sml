Theory dftCreateHaltProbeA
Ancestors
  dftCreateHaltWindowProbe createHaltDefs dftGasOracleDefs dftGasAheadDefs dftGasInvFlexibleTrace dftGasSimLocalBoundary dftRunRel unitMemInv o1PassContract
  unitTransformDefs lowerDloadDefs contextCodegenRel codegenRel
  dftDefs dftScheduleOrder venomWf unitShapeDefs extCallOracle
  venomExecSemantics venomInstProofs1 venomInst venomState venomEffects finite_map words list
Libs
  smlTimeout wordsLib

(* Probe a: request bound 2, one request answered before the read, one
   clipped outcome left at it.  Source: three creates, then the read at
   address m1 * 0 = 0 (outside eom 0 and below fmp 128), then a consumer.
   DFT keeps the first create above the read and moves the other two below. *)

val z3 = ``[Lit 0w; Lit 0w; Lit 0w]``;

Definition pa_src_insts_def:
  pa_src_insts =
    [mk_inst 0 CREATE ^z3 ["m1"]; mk_inst 1 CREATE ^z3 ["m2"];
     mk_inst 2 CREATE ^z3 ["m3"]; mk_inst 3 MUL [Var "m1"; Lit 0w] ["z"];
     mk_inst 4 MLOAD [Var "z"] ["loaded"];
     mk_inst 5 CREATE [Var "m3"; Lit 0w; Var "loaded"] ["res"];
     mk_inst 6 STOP [] []]
End

Definition pa_tgt_insts_def:
  pa_tgt_insts =
    [EL 0 pa_src_insts; EL 3 pa_src_insts; EL 4 pa_src_insts;
     EL 1 pa_src_insts; EL 2 pa_src_insts; EL 5 pa_src_insts;
     EL 6 pa_src_insts]
End

Definition pa_fn_def:
  pa_fn insts = mk_raw_function "entry" [<|bb_label := "entry"; bb_instructions := insts|>]
End

Definition pa_ctx_def:
  pa_ctx insts = mk_venom_context [pa_fn insts] (SOME "entry")
End

Definition pa_oc_def:
  pa_oc = <|co_created := 0w; co_success := F; co_returnData := [];
            co_accounts := empty_accounts; co_tStorage := empty_transient_storage;
            co_logs := []; co_toDelete := []|>
End

Definition pa_initial_def:
  pa_initial = init_venom_state "entry" with
    <|vs_initial_fmp := 128w; vs_fmp := 128w; vs_call_entry_fmp := 128w;
      vs_labels := FEMPTY |+ ("code_end", 0w);
      vs_outcomes := [pa_oc; pa_oc; pa_oc]|>
End

Definition pa_run_def:
  (pa_run insts 0 = pa_initial) /\
  (pa_run insts (SUC n) =
     case step_inst_base (EL n insts) (pa_run insts n) of
       OK u => u with vs_inst_idx := SUC n
     | _ => pa_initial)
End

Definition pa_t_def:
  pa_t = pa_run pa_tgt_insts 2
End

(* ===== Source side ===== *)

Triviality pa_dft_schedule:
  dft_fn (pa_fn pa_src_insts) = pa_fn pa_tgt_insts
Proof
  EVAL_TAC
QED

Triviality pa_run_step:
  step_inst_base (EL n insts) (pa_run insts n) = OK u ==>
  pa_run insts (SUC n) = u with vs_inst_idx := SUC n
Proof
  simp[pa_run_def]
QED

fun nterm n = numSyntax.term_of_int n;
fun tev_with conv name tm =
  let val t0 = Time.now ()
      val th = smlTimeout.timeout 60.0 conv tm
        handle e => (print ("PA TIMEOUT " ^ name ^ "\n"); raise e)
  in print ("PA EVAL " ^ name ^ " " ^ Time.toString (Time.- (Time.now (), t0)) ^ "\n"); th end;
val tev = tev_with EVAL;

(* Source states by chaining one step at a time: evaluating pa_run n from
   scratch re-runs every create and grows exponentially. *)
fun chain_runs insts k =
  let
    fun go n prev acc =
      if n = k then rev acc
      else
        let
          val eq = SPECL [insts, nterm n] (CONJUNCT2 pa_run_def)
          val t0 = Time.now ()
          val th = smlTimeout.timeout 60.0 (CONV_RULE
                     (LAND_CONV (RAND_CONV reduceLib.SUC_CONV) THENC
                      RAND_CONV (REWRITE_CONV [prev] THENC EVAL))) eq
          val _ = print ("PA CHAIN " ^ Int.toString (n + 1) ^ " " ^
                         Time.toString (Time.- (Time.now (), t0)) ^ "\n")
        in go (n + 1) th (th :: acc) end
    val th0 = SPEC insts (CONJUNCT1 pa_run_def)
  in go 0 th0 [th0] end;

val pa_src_runs = chain_runs ``pa_src_insts`` 6;
val pa_src_els = List.tabulate (7, fn n => tev ("el" ^ Int.toString n) ``EL ^(nterm n) pa_src_insts``);
fun tevr name tm =
  let val t0 = Time.now ()
      val th = smlTimeout.timeout 60.0 (REWRITE_CONV pa_src_runs THENC EVAL) tm
        handle e => (print ("PA TIMEOUT " ^ name ^ "\n"); raise e)
  in print ("PA EVAL " ^ name ^ " " ^ Time.toString (Time.- (Time.now (), t0)) ^ "\n"); th end;
val pa_src_step5 =
  tevr "step5" ``step_inst_base (EL 5 pa_src_insts) (pa_run pa_src_insts 5)``;
val pa_src_facts = map (fn n =>
  tevr ("fact" ^ Int.toString n) ``LENGTH (pa_run pa_src_insts ^(nterm n)).vs_requests <= 2 ==>
         lowered_mem_fact 0 (pa_ctx pa_src_insts) (pa_fn pa_src_insts)
           (EL ^(nterm n) pa_src_insts) (pa_run pa_src_insts ^(nterm n))``)
  [0, 1, 2, 3, 4, 5];

Triviality pa_src_ops:
  !n. n < 6 ==>
      (EL n pa_src_insts).inst_opcode <> GAS /\
      (EL n pa_src_insts).inst_opcode <> INVOKE /\
      ~is_terminator (EL n pa_src_insts).inst_opcode
Proof
  rpt strip_tac >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5` by decide_tac >>
  gvs[] >> rpt (pop_assum mp_tac) >> EVAL_TAC
QED

Triviality pa_source_states:
  !orc vs ctx p d fn inst t.
    ev_reachable orc vs ctx p d fn inst t ==>
    vs = pa_initial /\ ctx = pa_ctx pa_src_insts ==>
    fn = pa_fn pa_src_insts /\
    ?n. n < 6 /\ inst = EL n pa_src_insts /\ t = pa_run pa_src_insts n /\
        t.vs_inst_idx = n
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[]
  >- (gvs[pa_ctx_def, mk_venom_context_def, lookup_function_def,
          pa_fn_def, mk_raw_function_def, fn_entry_label_def, entry_block_def,
          enters_block_def, active_inst_def, lookup_block_def, eval_phis_def,
          pa_initial_def, init_venom_state_def,
          phi_prefix_length_def, listTheory.FIND_thm, AllCaseEqs()] >>
      rpt (qpat_x_assum `_ = eval_phis _ _` (assume_tac o CONV_RULE (RAND_CONV EVAL))) >>
      `phi_prefix_length pa_src_insts = 0` by EVAL_TAC >> gvs[] >> EVAL_TAC)
  >- (drule_then strip_assume_tac pa_src_ops >>
      qabbrev_tac `n = t.vs_inst_idx` >>
      gvs[ev_step_ordinary, step_inst_non_invoke] >>
      `n <> 5` by (strip_tac >> gvs[pa_src_step5]) >>
      drule pa_run_step >> strip_tac >>
      gvs[] >>
      qpat_x_assum `active_inst _ inst' _` mp_tac >>
      simp[active_inst_def, pa_fn_def, mk_raw_function_def] >>
      `LENGTH pa_src_insts = 7` by EVAL_TAC >> simp[])
  >- (drule_then strip_assume_tac pa_src_ops >> gvs[])
  >- (drule_then strip_assume_tac pa_src_ops >> gvs[])
QED

Triviality pa_src_fact_at:
  !n. n < 6 ==>
      LENGTH (pa_run pa_src_insts n).vs_requests <= 2 ==>
      lowered_mem_fact 0 (pa_ctx pa_src_insts) (pa_fn pa_src_insts)
        (EL n pa_src_insts) (pa_run pa_src_insts n)
Proof
  gen_tac >> strip_tac >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5` by decide_tac >>
  pop_assum (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  FIRST (map (ACCEPT_TAC o EQT_ELIM) pa_src_facts)
QED

Triviality pa_source_facts:
  !p d fn inst t.
    ev_reachable (K 0w) pa_initial (pa_ctx pa_src_insts) p d fn inst t /\
    LENGTH t.vs_requests <= 2 ==>
    lowered_mem_fact 0 (pa_ctx pa_src_insts) fn inst t
Proof
  rpt strip_tac >> drule pa_source_states >> simp[] >> strip_tac >>
  qabbrev_tac `n = t.vs_inst_idx` >> qpat_x_assum `t = _` SUBST_ALL_TAC >>
  fs[] >> irule pa_src_fact_at >> fs[]
QED

Triviality pa_source_shape:
  o1_ctx_shape (pa_ctx pa_src_insts)
Proof
  `(!x. ~copy_phi_var GAS (pa_fn pa_src_insts) x) /\
   (!x. ~copy_phi_var RETPC_PARAM (pa_fn pa_src_insts) x)` by
    (conj_tac >> irule copy_phi_var_no_seed >>
     EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC) >>
  fs[Once o1_ctx_shape_def, pa_ctx_def, mk_venom_context_def,
     Once o1_fn_shape_def, fn_shape_ok_def, opaque_use_ok_def, retpc_shape_ok_def,
     gas_var_def, retpc_var_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def, reachable_inst_def] >> EVAL_TAC
QED

Triviality pa_source_ssa:
  wf_ssa (pa_fn pa_src_insts)
Proof
  `!path. path <> [] /\ HD path = "entry" ==> MEM "entry" path` by
    (Cases >> simp[]) >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_dominates_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[]
  >~ [`MEM "loaded" _`]
  >- (qexists_tac `EL 4 pa_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`4`, `5`] >> EVAL_TAC)
  >~ [`MEM "m3" _`]
  >- (qexists_tac `EL 2 pa_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`2`, `5`] >> EVAL_TAC)
  >~ [`MEM "z" _`]
  >- (qexists_tac `EL 3 pa_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`3`, `4`] >> EVAL_TAC)
  >~ [`MEM "m1" _`]
  >- (qexists_tac `EL 0 pa_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`0`, `3`] >> EVAL_TAC)
QED

Triviality pa_schedule_rel:
  dft_fn_rel (pa_fn pa_src_insts) (pa_fn pa_tgt_insts)
Proof
  `wf_function (pa_fn pa_src_insts) /\ fn_inst_wf (pa_fn pa_src_insts) /\
   fn_pseudos_prefix (pa_fn pa_src_insts)` by
    (EVAL_TAC >> simp[] >> EVAL_TAC >> rpt strip_tac >>
     `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
     gvs[] >> qpat_x_assum `is_pseudo _` mp_tac >> EVAL_TAC) >>
  mp_tac (Q.SPEC `pa_fn pa_src_insts` dftScheduleOrderTheory.dft_fn_block_rel) >>
  simp[pa_source_ssa, pa_dft_schedule] >> strip_tac >>
  asm_simp_tac bool_ss [dft_fn_rel_def, pa_source_ssa] >>
  EVAL_TAC >> rpt strip_tac >> gvs[dft_abort_kind_def] >> EVAL_TAC
QED

(* ===== Target side ===== *)

Triviality pa_target_reach0:
  ev_reachable (K 0w) pa_initial (pa_ctx pa_tgt_insts) [] 1 (pa_fn pa_tgt_insts)
    (EL 0 pa_tgt_insts) (pa_run pa_tgt_insts 0)
Proof
  irule ev_reachable_entry >>
  rpt conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC)
  >- (EVAL_TAC >> simp[])
  >- (qexists_tac `"entry"` >> conj_tac >- EVAL_TAC >>
      pure_rewrite_tac[enters_block_def] >>
      qexistsl_tac [`<|bb_label := "entry"; bb_instructions := pa_tgt_insts|>`,
                    `pa_initial`] >> EVAL_TAC)
QED

Triviality pa_target_next:
  !n. ev_reachable (K 0w) pa_initial (pa_ctx pa_tgt_insts) [] 1 (pa_fn pa_tgt_insts)
        (EL n pa_tgt_insts) (pa_run pa_tgt_insts n) /\
      (pa_run pa_tgt_insts n).vs_inst_idx = n /\
      (pa_run pa_tgt_insts n).vs_current_bb = "entry" /\
      ~is_terminator (EL n pa_tgt_insts).inst_opcode /\
      (EL n pa_tgt_insts).inst_opcode <> GAS /\
      (EL n pa_tgt_insts).inst_opcode <> INVOKE /\
      SUC n < LENGTH pa_tgt_insts /\
      (?u. step_inst_base (EL n pa_tgt_insts) (pa_run pa_tgt_insts n) = OK u) ==>
      ev_reachable (K 0w) pa_initial (pa_ctx pa_tgt_insts) [] 1 (pa_fn pa_tgt_insts)
        (EL (SUC n) pa_tgt_insts) (pa_run pa_tgt_insts (SUC n))
Proof
  rpt strip_tac >>
  `pa_run pa_tgt_insts (SUC n) =
     u with vs_inst_idx := SUC (pa_run pa_tgt_insts n).vs_inst_idx` by
    simp[pa_run_def] >>
  pop_assum SUBST1_TAC >>
  drule_all step_inst_base_preserves_all >> strip_tac >>
  irule ev_reachable_next >> conj_tac
  >- simp[active_inst_def, pa_fn_def, mk_raw_function_def] >>
  qexistsl_tac [`0`, `EL n pa_tgt_insts`] >>
  simp[ev_step_ordinary, step_inst_non_invoke, active_inst_def, pa_fn_def,
       mk_raw_function_def]
QED

(* EVAL leaves ?u. OK st = OK u as $? ($= st). *)
val eval_ex_tac =
  EVAL_TAC >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[];

fun pa_target_step n =
  CONV_RULE (RAND_CONV numLib.REDUCE_CONV) (SPEC (nterm n) pa_target_next);

Triviality pa_target_reach:
  ev_reachable (K 0w) pa_initial (pa_ctx pa_tgt_insts) [] 1 (pa_fn pa_tgt_insts)
    (EL 2 pa_tgt_insts) (pa_t with vs_gas_readings := pa_initial.vs_gas_readings)
Proof
  `pa_t with vs_gas_readings := pa_initial.vs_gas_readings = pa_run pa_tgt_insts 2` by
    EVAL_TAC >>
  pop_assum SUBST1_TAC >>
  irule (pa_target_step 1) >> rpt conj_tac
  >~ [`ev_reachable _ _ _ _ _ _ _ _`]
  >- (irule (pa_target_step 0) >> rpt conj_tac
      >~ [`ev_reachable _ _ _ _ _ _ _ _`] >- ACCEPT_TAC pa_target_reach0 >>
      eval_ex_tac) >>
  eval_ex_tac
QED

(* ===== The core lemma's instance ===== *)

val core_stmt = Term `
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  gas_ahead_agree orc p d fn' t /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t ==>
  create_halt_exempt (lowered_mem_fact eom C') fn'
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)`;

val core_a = subst
  [``C:venom_context`` |-> ``pa_ctx pa_src_insts``,
   ``C':venom_context`` |-> ``pa_ctx pa_tgt_insts``,
   ``s:venom_state`` |-> ``pa_initial``,
   ``orc:(num # num) list # num # num -> 256 word`` |-> ``K 0w : (num # num) list # num # num -> 256 word``,
   ``p:(num # num) list`` |-> ``[] : (num # num) list``, ``d:num`` |-> ``1n``,
   ``k:num`` |-> ``2n``, ``eom:num`` |-> ``0n``,
   ``fn':ir_function`` |-> ``pa_fn pa_tgt_insts``,
   ``inst:instruction`` |-> ``EL 2 pa_tgt_insts``,
   ``t:venom_state`` |-> ``pa_t``] core_stmt;

val (core_a_prems, core_a_concl) = dest_imp core_a;

Triviality pa_core_premises:
  ^core_a_prems
Proof
  `(pa_ctx pa_src_insts).ctx_functions = [pa_fn pa_src_insts] /\
   (pa_ctx pa_tgt_insts).ctx_functions = [pa_fn pa_tgt_insts]` by EVAL_TAC >>
  rpt conj_tac
  >~ [`lowered_mem_fact _ (pa_ctx pa_src_insts) _ _ _`] >- ACCEPT_TAC pa_source_facts
  >~ [`ev_reachable _ _ (pa_ctx pa_tgt_insts) _ _ _ _ _`] >- ACCEPT_TAC pa_target_reach
  >~ [`gas_ahead_agree _ _ _ _ _`]
  >- (simp[gas_ahead_agree_def] >> rpt strip_tac >>
       `lookup_block pa_t.vs_current_bb (pa_fn pa_tgt_insts).fn_blocks =
          SOME <|bb_label := "entry"; bb_instructions := pa_tgt_insts|> /\
        LENGTH pa_tgt_insts = 7` by EVAL_TAC >>
       gvs[] >>
       `m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6` by decide_tac >>
       gvs[] >> qpat_x_assum `_ = GAS` mp_tac >> EVAL_TAC)
  >~ [`o1_ctx_shape _`] >- ACCEPT_TAC pa_source_shape
  >~ [`code_layout_valid _`]
  >- simp[code_layout_valid_def, pa_initial_def, init_venom_state_def,
          FLOOKUP_UPDATE, dimword_def]
  >~ [`LIST_REL dft_fn_rel _ _`] >- simp[pa_schedule_rel]
  >~ [`LIST_REL _ _ _`] >- simp[pa_dft_schedule] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def] >> simp[dimword_def] >> EVAL_TAC
QED

(* EVAL leaves ?u. st = u eta-reduced. *)
Triviality ex_eq_self:
  !a:venom_state. $? ($= a)
Proof
  gen_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

(* EVAL leaves the revert-forwarding test of lowered_mem_fact undecided. *)
val tev_simp = tev_with (EVAL THENC SIMP_CONV (srw_ss()) [ex_eq_self]);

val pa_bb = ``<|bb_label := "entry"; bb_instructions := pa_tgt_insts|>``;
val pa_tclip = ``pa_t with vs_outcomes := TAKE (2 - LENGTH pa_t.vs_requests) pa_t.vs_outcomes``;
val pa_run_window = tev_simp "window"
  ``create_halt_run (lowered_mem_fact 0 (pa_ctx pa_tgt_insts)) (pa_fn pa_tgt_insts)
      ^pa_bb 4 {} ^pa_tclip``;
val _ = (print "PA RUN WINDOW: "; print_thm pa_run_window; print "\n");

Triviality pa_core_conclusion:
  ^core_a_concl
Proof
  simp[create_halt_exempt_def] >> conj_tac >- EVAL_TAC >>
  qexistsl_tac [`^pa_bb`, `4`] >> conj_tac >- EVAL_TAC >>
  ACCEPT_TAC (EQT_ELIM pa_run_window)
QED

(* ===== The helper's instance ===== *)

(* front = [c1; MUL], ws = [MLOAD; c2], c = c3, dirty = {"loaded"}. *)
val pa_kept = ``\i:instruction. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                                DISJOINT (set i.inst_outputs) {"loaded"}``;
val pa_ws = ``[EL 2 pa_tgt_insts; EL 3 pa_tgt_insts]``;
val window_a = subst
  [``kept:instruction -> bool`` |-> pa_kept,
   ``dirty:string -> bool`` |-> ``{"loaded"}``,
   ``fn:ir_function`` |-> ``pa_fn pa_tgt_insts``, ``bb:basic_block`` |-> pa_bb,
   ``front:instruction list`` |-> ``[EL 0 pa_tgt_insts; EL 1 pa_tgt_insts]``,
   ``ws:instruction list`` |-> pa_ws,
   ``c:instruction`` |-> ``EL 4 pa_tgt_insts``,
   ``back:instruction list`` |-> ``[EL 5 pa_tgt_insts; EL 6 pa_tgt_insts]``,
   ``j:num`` |-> ``4n``, ``s:venom_state`` |-> pa_tclip, ``r:venom_state`` |-> ``pa_t``,
   ``tv:string -> bool`` |-> ``{}:string -> bool``, ``n:num`` |-> ``1n``,
   ``orc:(num # num) list # num # num -> 256 word`` |-> ``K 0w : (num # num) list # num # num -> 256 word``,
   ``p:(num # num) list`` |-> ``[] : (num # num) list``, ``d:num`` |-> ``1n``,
   ``C:venom_context`` |-> ``pa_ctx pa_src_insts``,
   ``C':venom_context`` |-> ``pa_ctx pa_tgt_insts``, ``eom:num`` |-> ``0n``]
  (snd (strip_forall (lhs (concl create_halt_window_text))));
val (window_a_prems, window_a_concl) = dest_imp window_a;
val _ = if aconv window_a_concl (lhs (concl pa_run_window)) then ()
        else raise Fail "PA helper conclusion differs from the window run";

val pa_rc_step = EVAL ``step_inst_base (EL 3 pa_tgt_insts) pa_t``;
val pa_rc = rand (rhs (concl pa_rc_step));

Triviality pa_window_uses:
  !a i b v. ^pa_ws ++ [EL 4 pa_tgt_insts] = a ++ i :: b /\ MEM v (inst_uses i) ==>
            v IN FDOM (^pa_tclip).vs_vars
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ = _ ++ _` (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
  simp[] >> strip_tac >> gvs[] >> qpat_x_assum `MEM v _` mp_tac >>
  EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC
QED

Triviality pa_window_reads:
  !a i b ra. ^pa_ws = a ++ i :: b /\ ^pa_kept i /\
    Eff_MEMORY IN read_effects i.inst_opcode /\
    inv_ev_ftrace (K 0w) [] 1 (pa_ctx pa_src_insts) (FILTER ^pa_kept a) pa_t ra ==>
    lowered_mem_fact 0 (pa_ctx pa_tgt_insts) (pa_fn pa_tgt_insts) i
      (ra with vs_inst_idx := LENGTH [EL 0 pa_tgt_insts; EL 1 pa_tgt_insts] + LENGTH a)
Proof
  rpt gen_tac >> Cases_on `a` >> simp[]
  >- (strip_tac >> gvs[] >> rpt (pop_assum mp_tac) >> EVAL_TAC >> simp[]) >>
  Cases_on `t` >> simp[] >> strip_tac >> gvs[] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  CONV_TAC (LAND_CONV EVAL) >> strip_tac >> gvs[] >> EVAL_TAC
QED

Triviality pa_window_halt:
  ?rc. inv_ev_ftrace (K 0w) [] 1 (pa_ctx pa_src_insts) (FILTER ^pa_kept ^pa_ws) pa_t rc /\
       lowered_mem_fact 0 (pa_ctx pa_tgt_insts) (pa_fn pa_tgt_insts) (EL 4 pa_tgt_insts)
         (rc with vs_inst_idx := 4) /\
       ?u. step_inst_base (EL 4 pa_tgt_insts)
             (rc with vs_outcomes :=
                TAKE (1 - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ^pa_ws))
                     rc.vs_outcomes) = Abort ExHalt_abort u
Proof
  qexists_tac `^pa_rc with vs_inst_idx := 3` >>
  `FILTER ^pa_kept ^pa_ws = [EL 3 pa_tgt_insts]` by (EVAL_TAC >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[inv_ev_ftrace_def] >> conj_tac
  >- (qexistsl_tac [`0`, `^pa_rc`] >> EVAL_TAC) >>
  eval_ex_tac
QED

Triviality pa_window_premises:
  ^window_a_prems
Proof
  conj_tac >- simp[] >> rpt conj_tac
  >~ [`Abort ExHalt_abort _`] >- ACCEPT_TAC pa_window_halt
  >~ [`inv_ev_ftrace _ _ _ _ _ _ _`] >- ACCEPT_TAC pa_window_reads
  >~ [`FDOM _`] >- (rpt strip_tac >> disj1_tac >> metis_tac[pa_window_uses])
  >~ [`gas_ahead_agree _ _ _ _ _`]
  >- (simp[gas_ahead_agree_def] >> rpt strip_tac >>
      `lookup_block (^pa_tclip).vs_current_bb (pa_fn pa_tgt_insts).fn_blocks =
         SOME ^pa_bb /\ (^pa_tclip).vs_inst_idx = 2 /\ LENGTH pa_tgt_insts = 7` by EVAL_TAC >>
      gvs[] >>
      `m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6` by decide_tac >>
      gvs[] >> qpat_x_assum `_ = GAS` mp_tac >> EVAL_TAC) >>
  EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC >> simp[]
QED
