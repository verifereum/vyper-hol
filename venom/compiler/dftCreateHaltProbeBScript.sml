Theory dftCreateHaltProbeB
Ancestors
  dftCreateHaltWindowProbe createHaltDefs dftGasOracleDefs dftGasAheadDefs dftGasInvFlexibleTrace dftGasSimLocalBoundary dftRunRel unitMemInv o1PassContract
  unitTransformDefs lowerDloadDefs contextCodegenRel codegenRel
  dftDefs dftScheduleOrder venomWf unitShapeDefs extCallOracle
  venomExecSemantics venomInstProofs1 venomInst venomState venomEffects finite_map words list
Libs
  smlTimeout wordsLib

(* Probe b: a create that stops by size (100000 > 2 * max_code_size) with
   one outcome still available.  Source: the size create, then the read at
   64 (outside eom 0, below fmp 128), then a consumer.  DFT moves the read
   above the size create. *)

Definition pb_src_insts_def:
  pb_src_insts =
    [mk_inst 0 CREATE [Lit 0w; Lit 128w; Lit 100000w] ["m1"];
     mk_inst 1 MLOAD [Lit 64w] ["loaded"];
     mk_inst 2 CREATE [Var "m1"; Lit 0w; Var "loaded"] ["res"];
     mk_inst 3 STOP [] []]
End

Definition pb_tgt_insts_def:
  pb_tgt_insts =
    [EL 1 pb_src_insts; EL 0 pb_src_insts; EL 2 pb_src_insts; EL 3 pb_src_insts]
End

Definition pb_fn_def:
  pb_fn insts = mk_raw_function "entry" [<|bb_label := "entry"; bb_instructions := insts|>]
End

Definition pb_ctx_def:
  pb_ctx insts = mk_venom_context [pb_fn insts] (SOME "entry")
End

Definition pb_oc_def:
  pb_oc = <|co_created := 0w; co_success := F; co_returnData := [];
            co_accounts := empty_accounts; co_tStorage := empty_transient_storage;
            co_logs := []; co_toDelete := []|>
End

Definition pb_initial_def:
  pb_initial = init_venom_state "entry" with
    <|vs_initial_fmp := 128w; vs_fmp := 128w; vs_call_entry_fmp := 128w;
      vs_labels := FEMPTY |+ ("code_end", 0w);
      vs_outcomes := [pb_oc]|>
End

fun tev_with conv name tm =
  let val t0 = Time.now ()
      val th = smlTimeout.timeout 60.0 conv tm
        handle e => (print ("PB TIMEOUT " ^ name ^ "\n"); raise e)
  in print ("PB EVAL " ^ name ^ " " ^ Time.toString (Time.- (Time.now (), t0)) ^ "\n"); th end;

(* EVAL leaves ?u. st = u eta-reduced. *)
Triviality ex_eq_self:
  !a:venom_state. $? ($= a)
Proof
  gen_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

(* EVAL leaves the revert-forwarding test of lowered_mem_fact undecided. *)
val tev_simp = tev_with (EVAL THENC SIMP_CONV (srw_ss()) [ex_eq_self]);

val eval_ex_tac =
  EVAL_TAC >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[];

(* ===== Source side: only the entry state is reachable ===== *)

Triviality pb_dft_schedule:
  dft_fn (pb_fn pb_src_insts) = pb_fn pb_tgt_insts
Proof
  EVAL_TAC
QED

Triviality pb_src_op0:
  (EL 0 pb_src_insts).inst_opcode = CREATE /\ (HD pb_src_insts).inst_opcode = CREATE
Proof
  EVAL_TAC
QED

Triviality pb_src_step0:
  (!u. step_inst_base (EL 0 pb_src_insts) pb_initial <> OK u) /\
  (!u. step_inst_base (HD pb_src_insts) pb_initial <> OK u)
Proof
  EVAL_TAC >> simp[]
QED

Triviality pb_source_states:
  !orc vs ctx p d fn inst t.
    ev_reachable orc vs ctx p d fn inst t ==>
    vs = pb_initial /\ ctx = pb_ctx pb_src_insts ==>
    fn = pb_fn pb_src_insts /\ inst = EL 0 pb_src_insts /\ t = pb_initial
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[]
  >- (gvs[pb_ctx_def, mk_venom_context_def, lookup_function_def,
          pb_fn_def, mk_raw_function_def, fn_entry_label_def, entry_block_def,
          enters_block_def, active_inst_def, lookup_block_def, eval_phis_def,
          pb_initial_def, init_venom_state_def,
          phi_prefix_length_def, listTheory.FIND_thm, AllCaseEqs()] >>
      rpt (qpat_x_assum `_ = eval_phis _ _` (assume_tac o CONV_RULE (RAND_CONV EVAL))) >>
      `phi_prefix_length pb_src_insts = 0` by EVAL_TAC >> gvs[] >> EVAL_TAC) >>
  gvs[pb_src_op0, ev_step_ordinary, step_inst_non_invoke, pb_src_step0,
      is_terminator_def]
QED

val pb_src_fact0 = tev_simp "fact0"
  ``lowered_mem_fact 0 (pb_ctx pb_src_insts) (pb_fn pb_src_insts)
      (EL 0 pb_src_insts) pb_initial``;

Triviality pb_source_facts:
  !p d fn inst t.
    ev_reachable (K 0w) pb_initial (pb_ctx pb_src_insts) p d fn inst t /\
    LENGTH t.vs_requests <= 1 ==>
    lowered_mem_fact 0 (pb_ctx pb_src_insts) fn inst t
Proof
  rpt strip_tac >> drule pb_source_states >> impl_tac >- simp[] >>
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> ACCEPT_TAC (EQT_ELIM pb_src_fact0)
QED

Triviality pb_source_shape:
  o1_ctx_shape (pb_ctx pb_src_insts)
Proof
  `(!x. ~copy_phi_var GAS (pb_fn pb_src_insts) x) /\
   (!x. ~copy_phi_var RETPC_PARAM (pb_fn pb_src_insts) x)` by
    (conj_tac >> irule copy_phi_var_no_seed >>
     EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC) >>
  fs[Once o1_ctx_shape_def, pb_ctx_def, mk_venom_context_def,
     Once o1_fn_shape_def, fn_shape_ok_def, opaque_use_ok_def, retpc_shape_ok_def,
     gas_var_def, retpc_var_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def, reachable_inst_def] >> EVAL_TAC
QED

Triviality pb_source_ssa:
  wf_ssa (pb_fn pb_src_insts)
Proof
  `!path. path <> [] /\ HD path = "entry" ==> MEM "entry" path` by
    (Cases >> simp[]) >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_dominates_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[]
  >~ [`MEM "loaded" _`]
  >- (qexists_tac `EL 1 pb_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`1`, `2`] >> EVAL_TAC)
  >~ [`MEM "m1" _`]
  >- (qexists_tac `EL 0 pb_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`0`, `2`] >> EVAL_TAC)
QED

Triviality pb_schedule_rel:
  dft_fn_rel (pb_fn pb_src_insts) (pb_fn pb_tgt_insts)
Proof
  `wf_function (pb_fn pb_src_insts) /\ fn_inst_wf (pb_fn pb_src_insts) /\
   fn_pseudos_prefix (pb_fn pb_src_insts)` by
    (EVAL_TAC >> simp[] >> EVAL_TAC >> rpt strip_tac >>
     `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by decide_tac >>
     gvs[] >> qpat_x_assum `is_pseudo _` mp_tac >> EVAL_TAC) >>
  mp_tac (Q.SPEC `pb_fn pb_src_insts` dftScheduleOrderTheory.dft_fn_block_rel) >>
  simp[pb_source_ssa, pb_dft_schedule] >> strip_tac >>
  asm_simp_tac bool_ss [dft_fn_rel_def, pb_source_ssa] >>
  EVAL_TAC >> rpt strip_tac >> gvs[dft_abort_kind_def] >> EVAL_TAC
QED

(* ===== Target side: the read is the first instruction ===== *)

Triviality pb_target_reach:
  ev_reachable (K 0w) pb_initial (pb_ctx pb_tgt_insts) [] 1 (pb_fn pb_tgt_insts)
    (EL 0 pb_tgt_insts) (pb_initial with vs_gas_readings := pb_initial.vs_gas_readings)
Proof
  `pb_initial with vs_gas_readings := pb_initial.vs_gas_readings = pb_initial` by
    simp[venom_state_component_equality] >>
  pop_assum SUBST1_TAC >>
  irule ev_reachable_entry >>
  rpt conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC)
  >- (EVAL_TAC >> simp[])
  >- (qexists_tac `"entry"` >> conj_tac >- EVAL_TAC >>
      pure_rewrite_tac[enters_block_def] >>
      qexistsl_tac [`<|bb_label := "entry"; bb_instructions := pb_tgt_insts|>`,
                    `pb_initial`] >> EVAL_TAC)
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

val core_b = subst
  [``C:venom_context`` |-> ``pb_ctx pb_src_insts``,
   ``C':venom_context`` |-> ``pb_ctx pb_tgt_insts``,
   ``s:venom_state`` |-> ``pb_initial``,
   ``orc:(num # num) list # num # num -> 256 word`` |-> ``K 0w : (num # num) list # num # num -> 256 word``,
   ``p:(num # num) list`` |-> ``[] : (num # num) list``, ``d:num`` |-> ``1n``,
   ``k:num`` |-> ``1n``, ``eom:num`` |-> ``0n``,
   ``fn':ir_function`` |-> ``pb_fn pb_tgt_insts``,
   ``inst:instruction`` |-> ``EL 0 pb_tgt_insts``,
   ``t:venom_state`` |-> ``pb_initial``] core_stmt;

val (core_b_prems, core_b_concl) = dest_imp core_b;

val pb_bb = ``<|bb_label := "entry"; bb_instructions := pb_tgt_insts|>``;

fun pb_gas_tac st idx =
  simp[gas_ahead_agree_def] >> rpt strip_tac >>
  `lookup_block (^st).vs_current_bb (pb_fn pb_tgt_insts).fn_blocks = SOME ^pb_bb /\
   (^st).vs_inst_idx = ^idx /\ LENGTH pb_tgt_insts = 4` by EVAL_TAC >>
  gvs[] >>
  `m = 0 \/ m = 1 \/ m = 2 \/ m = 3` by decide_tac >>
  gvs[] >> qpat_x_assum `_ = GAS` mp_tac >> EVAL_TAC;

Triviality pb_core_premises:
  ^core_b_prems
Proof
  `(pb_ctx pb_src_insts).ctx_functions = [pb_fn pb_src_insts] /\
   (pb_ctx pb_tgt_insts).ctx_functions = [pb_fn pb_tgt_insts]` by EVAL_TAC >>
  rpt conj_tac
  >~ [`lowered_mem_fact _ (pb_ctx pb_src_insts) _ _ _`] >- ACCEPT_TAC pb_source_facts
  >~ [`ev_reachable _ _ (pb_ctx pb_tgt_insts) _ _ _ _ _`] >- ACCEPT_TAC pb_target_reach
  >~ [`gas_ahead_agree _ _ _ _ _`] >- pb_gas_tac ``pb_initial`` ``0n``
  >~ [`o1_ctx_shape _`] >- ACCEPT_TAC pb_source_shape
  >~ [`code_layout_valid _`]
  >- simp[code_layout_valid_def, pb_initial_def, init_venom_state_def,
          FLOOKUP_UPDATE, dimword_def]
  >~ [`LIST_REL dft_fn_rel _ _`] >- simp[pb_schedule_rel]
  >~ [`LIST_REL _ _ _`] >- simp[pb_dft_schedule] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def] >> simp[dimword_def] >> EVAL_TAC
QED

val pb_tclip = ``pb_initial with vs_outcomes := TAKE (1 - LENGTH pb_initial.vs_requests) pb_initial.vs_outcomes``;
val pb_run_window = tev_simp "window"
  ``create_halt_run (lowered_mem_fact 0 (pb_ctx pb_tgt_insts)) (pb_fn pb_tgt_insts)
      ^pb_bb 1 {} ^pb_tclip``;
val _ = (print "PB RUN WINDOW: "; print_thm pb_run_window; print "\n");

Triviality pb_core_conclusion:
  ^core_b_concl
Proof
  simp[create_halt_exempt_def] >> conj_tac >- EVAL_TAC >>
  qexistsl_tac [`^pb_bb`, `1`] >> conj_tac >- EVAL_TAC >>
  ACCEPT_TAC (EQT_ELIM pb_run_window)
QED

(* ===== The helper's instance ===== *)

(* front = [], ws = [MLOAD], c = the size create, dirty = {"loaded"}. *)
val pb_kept = ``\i:instruction. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                                DISJOINT (set i.inst_outputs) {"loaded"}``;
val pb_ws = ``[EL 0 pb_tgt_insts]``;
val window_b = subst
  [``kept:instruction -> bool`` |-> pb_kept,
   ``dirty:string -> bool`` |-> ``{"loaded"}``,
   ``fn:ir_function`` |-> ``pb_fn pb_tgt_insts``, ``bb:basic_block`` |-> pb_bb,
   ``front:instruction list`` |-> ``[] : instruction list``,
   ``ws:instruction list`` |-> pb_ws,
   ``c:instruction`` |-> ``EL 1 pb_tgt_insts``,
   ``back:instruction list`` |-> ``[EL 2 pb_tgt_insts; EL 3 pb_tgt_insts]``,
   ``j:num`` |-> ``1n``, ``s:venom_state`` |-> pb_tclip, ``r:venom_state`` |-> ``pb_initial``,
   ``tv:string -> bool`` |-> ``{}:string -> bool``, ``n:num`` |-> ``1n``,
   ``orc:(num # num) list # num # num -> 256 word`` |-> ``K 0w : (num # num) list # num # num -> 256 word``,
   ``p:(num # num) list`` |-> ``[] : (num # num) list``, ``d:num`` |-> ``1n``,
   ``C:venom_context`` |-> ``pb_ctx pb_src_insts``,
   ``C':venom_context`` |-> ``pb_ctx pb_tgt_insts``, ``eom:num`` |-> ``0n``]
  (snd (strip_forall (lhs (concl create_halt_window_text))));
val (window_b_prems, window_b_concl) = dest_imp window_b;
val _ = if aconv window_b_concl (lhs (concl pb_run_window)) then ()
        else raise Fail "PB helper conclusion differs from the window run";

Triviality pb_window_uses:
  !a i b v. ^pb_ws ++ [EL 1 pb_tgt_insts] = a ++ i :: b /\ MEM v (inst_uses i) ==> F
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ = _ ++ _` (mp_tac o AP_TERM ``MEM (i:instruction)``) >>
  simp[] >> rpt strip_tac >> gvs[] >> qpat_x_assum `MEM v _` mp_tac >> EVAL_TAC
QED

Triviality pb_window_reads:
  !a i b ra. ^pb_ws = a ++ i :: b /\ ^pb_kept i /\
    Eff_MEMORY IN read_effects i.inst_opcode /\
    inv_ev_ftrace (K 0w) [] 1 (pb_ctx pb_src_insts) (FILTER ^pb_kept a) pb_initial ra ==>
    lowered_mem_fact 0 (pb_ctx pb_tgt_insts) (pb_fn pb_tgt_insts) i
      (ra with vs_inst_idx := LENGTH ([] : instruction list) + LENGTH a)
Proof
  rpt gen_tac >> Cases_on `a` >> simp[] >>
  strip_tac >> gvs[] >> rpt (pop_assum mp_tac) >> EVAL_TAC >> simp[]
QED

Triviality pb_window_halt:
  ?rc. inv_ev_ftrace (K 0w) [] 1 (pb_ctx pb_src_insts) (FILTER ^pb_kept ^pb_ws) pb_initial rc /\
       lowered_mem_fact 0 (pb_ctx pb_tgt_insts) (pb_fn pb_tgt_insts) (EL 1 pb_tgt_insts)
         (rc with vs_inst_idx := 1) /\
       ?u. step_inst_base (EL 1 pb_tgt_insts)
             (rc with vs_outcomes :=
                TAKE (1 - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ^pb_ws))
                     rc.vs_outcomes) = Abort ExHalt_abort u
Proof
  qexists_tac `pb_initial` >>
  `FILTER ^pb_kept ^pb_ws = []` by (EVAL_TAC >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[inv_ev_ftrace_def] >> conj_tac
  >- (EVAL_TAC >> simp[]) >>
  eval_ex_tac
QED

Triviality pb_window_premises:
  ^window_b_prems
Proof
  conj_tac >- simp[] >> rpt conj_tac
  >~ [`Abort ExHalt_abort _`] >- ACCEPT_TAC pb_window_halt
  >~ [`inv_ev_ftrace _ _ _ _ _ _ _`] >- ACCEPT_TAC pb_window_reads
  >~ [`FDOM _`] >- metis_tac[pb_window_uses]
  >~ [`gas_ahead_agree _ _ _ _ _`] >- pb_gas_tac pb_tclip ``0n`` >>
  EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC >> simp[]
QED
