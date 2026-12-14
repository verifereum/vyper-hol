Theory dftCreateHaltProbeE1
Ancestors
  dftCreateHaltWindowProbe createHaltDefs dftGasOracleDefs dftGasAheadDefs dftGasInvFlexibleTrace dftGasSimLocalBoundary dftRunRel unitMemInv o1PassContract
  unitTransformDefs lowerDloadDefs contextCodegenRel codegenRel
  dftDefs dftScheduleOrder venomWf unitShapeDefs extCallOracle
  venomExecSemantics venomInstProofs1 venomInst venomState venomEffects finite_map words list
Libs
  smlTimeout wordsLib

(* Probe e1: an assert on the read's value between the read and the
   halting create; it fails when the read gives 0.  Request bound 0, no
   outcomes: the first create halts.  DFT moves the read and the assert
   above it. *)

Definition pe1_src_insts_def:
  pe1_src_insts =
    [mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["m1"];
     mk_inst 1 MLOAD [Lit 64w] ["loaded"];
     mk_inst 2 ASSERT [Var "loaded"] [];
     mk_inst 3 CREATE [Var "m1"; Lit 0w; Var "loaded"] ["res"];
     mk_inst 4 STOP [] []]
End

Definition pe1_tgt_insts_def:
  pe1_tgt_insts =
    [EL 1 pe1_src_insts; EL 2 pe1_src_insts; EL 0 pe1_src_insts; EL 3 pe1_src_insts;
     EL 4 pe1_src_insts]
End

Definition pe1_fn_def:
  pe1_fn insts = mk_raw_function "entry" [<|bb_label := "entry"; bb_instructions := insts|>]
End

Definition pe1_ctx_def:
  pe1_ctx insts = mk_venom_context [pe1_fn insts] (SOME "entry")
End

Definition pe1_initial_def:
  pe1_initial = init_venom_state "entry" with
    <|vs_initial_fmp := 128w; vs_fmp := 128w; vs_call_entry_fmp := 128w;
      vs_labels := FEMPTY |+ ("code_end", 0w);
      vs_outcomes := []|>
End

fun tev_with conv name tm =
  let val t0 = Time.now ()
      val th = smlTimeout.timeout 60.0 conv tm
        handle e => (print ("PE1 TIMEOUT " ^ name ^ "\n"); raise e)
  in print ("PE1 EVAL " ^ name ^ " " ^ Time.toString (Time.- (Time.now (), t0)) ^ "\n"); th end;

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

Triviality pe1_dft_schedule:
  dft_fn (pe1_fn pe1_src_insts) = pe1_fn pe1_tgt_insts
Proof
  EVAL_TAC
QED

Triviality pe1_src_op0:
  (EL 0 pe1_src_insts).inst_opcode = CREATE /\ (HD pe1_src_insts).inst_opcode = CREATE
Proof
  EVAL_TAC
QED

Triviality pe1_src_step0:
  (!u. step_inst_base (EL 0 pe1_src_insts) pe1_initial <> OK u) /\
  (!u. step_inst_base (HD pe1_src_insts) pe1_initial <> OK u)
Proof
  EVAL_TAC >> simp[]
QED

Triviality pe1_source_states:
  !orc vs ctx p d fn inst t.
    ev_reachable orc vs ctx p d fn inst t ==>
    vs = pe1_initial /\ ctx = pe1_ctx pe1_src_insts ==>
    fn = pe1_fn pe1_src_insts /\ inst = EL 0 pe1_src_insts /\ t = pe1_initial
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[]
  >- (gvs[pe1_ctx_def, mk_venom_context_def, lookup_function_def,
          pe1_fn_def, mk_raw_function_def, fn_entry_label_def, entry_block_def,
          enters_block_def, active_inst_def, lookup_block_def, eval_phis_def,
          pe1_initial_def, init_venom_state_def,
          phi_prefix_length_def, listTheory.FIND_thm, AllCaseEqs()] >>
      rpt (qpat_x_assum `_ = eval_phis _ _` (assume_tac o CONV_RULE (RAND_CONV EVAL))) >>
      `phi_prefix_length pe1_src_insts = 0` by EVAL_TAC >> gvs[] >> EVAL_TAC) >>
  gvs[pe1_src_op0, ev_step_ordinary, step_inst_non_invoke, pe1_src_step0,
      is_terminator_def]
QED

val pe1_src_fact0 = tev_simp "fact0"
  ``lowered_mem_fact 0 (pe1_ctx pe1_src_insts) (pe1_fn pe1_src_insts)
      (EL 0 pe1_src_insts) pe1_initial``;

Triviality pe1_source_facts:
  !p d fn inst t.
    ev_reachable (K 0w) pe1_initial (pe1_ctx pe1_src_insts) p d fn inst t /\
    LENGTH t.vs_requests <= 0 ==>
    lowered_mem_fact 0 (pe1_ctx pe1_src_insts) fn inst t
Proof
  rpt strip_tac >> drule pe1_source_states >> impl_tac >- simp[] >>
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> ACCEPT_TAC (EQT_ELIM pe1_src_fact0)
QED

Triviality pe1_source_shape:
  o1_ctx_shape (pe1_ctx pe1_src_insts)
Proof
  `(!x. ~copy_phi_var GAS (pe1_fn pe1_src_insts) x) /\
   (!x. ~copy_phi_var RETPC_PARAM (pe1_fn pe1_src_insts) x)` by
    (conj_tac >> irule copy_phi_var_no_seed >>
     EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC) >>
  fs[Once o1_ctx_shape_def, pe1_ctx_def, mk_venom_context_def,
     Once o1_fn_shape_def, fn_shape_ok_def, opaque_use_ok_def, retpc_shape_ok_def,
     gas_var_def, retpc_var_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def, reachable_inst_def] >> EVAL_TAC
QED

Triviality pe1_source_ssa:
  wf_ssa (pe1_fn pe1_src_insts)
Proof
  `!path. path <> [] /\ HD path = "entry" ==> MEM "entry" path` by
    (Cases >> simp[]) >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_dominates_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[]
  >~ [`MEM "loaded" _`]
  >- (qexists_tac `EL 1 pe1_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`1`, `2`] >> EVAL_TAC)
  >~ [`MEM "loaded" _`]
  >- (qexists_tac `EL 1 pe1_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`1`, `3`] >> EVAL_TAC)
  >~ [`MEM "m1" _`]
  >- (qexists_tac `EL 0 pe1_src_insts` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`0`, `3`] >> EVAL_TAC)
QED

Triviality pe1_schedule_rel:
  dft_fn_rel (pe1_fn pe1_src_insts) (pe1_fn pe1_tgt_insts)
Proof
  `wf_function (pe1_fn pe1_src_insts) /\ fn_inst_wf (pe1_fn pe1_src_insts) /\
   fn_pseudos_prefix (pe1_fn pe1_src_insts)` by
    (EVAL_TAC >> simp[] >> EVAL_TAC >> rpt strip_tac >>
     `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` by decide_tac >>
     gvs[] >> qpat_x_assum `is_pseudo _` mp_tac >> EVAL_TAC) >>
  mp_tac (Q.SPEC `pe1_fn pe1_src_insts` dftScheduleOrderTheory.dft_fn_block_rel) >>
  simp[pe1_source_ssa, pe1_dft_schedule] >> strip_tac >>
  asm_simp_tac bool_ss [dft_fn_rel_def, pe1_source_ssa] >>
  EVAL_TAC >> rpt strip_tac >> gvs[dft_abort_kind_def] >> EVAL_TAC
QED

(* ===== Target side: the read is the first instruction ===== *)

Triviality pe1_target_reach:
  ev_reachable (K 0w) pe1_initial (pe1_ctx pe1_tgt_insts) [] 1 (pe1_fn pe1_tgt_insts)
    (EL 0 pe1_tgt_insts) (pe1_initial with vs_gas_readings := pe1_initial.vs_gas_readings)
Proof
  `pe1_initial with vs_gas_readings := pe1_initial.vs_gas_readings = pe1_initial` by
    simp[venom_state_component_equality] >>
  pop_assum SUBST1_TAC >>
  irule ev_reachable_entry >>
  rpt conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC)
  >- (EVAL_TAC >> simp[])
  >- (qexists_tac `"entry"` >> conj_tac >- EVAL_TAC >>
      pure_rewrite_tac[enters_block_def] >>
      qexistsl_tac [`<|bb_label := "entry"; bb_instructions := pe1_tgt_insts|>`,
                    `pe1_initial`] >> EVAL_TAC)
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

val core_e1 = subst
  [``C:venom_context`` |-> ``pe1_ctx pe1_src_insts``,
   ``C':venom_context`` |-> ``pe1_ctx pe1_tgt_insts``,
   ``s:venom_state`` |-> ``pe1_initial``,
   ``orc:(num # num) list # num # num -> 256 word`` |-> ``K 0w : (num # num) list # num # num -> 256 word``,
   ``p:(num # num) list`` |-> ``[] : (num # num) list``, ``d:num`` |-> ``1n``,
   ``k:num`` |-> ``0n``, ``eom:num`` |-> ``0n``,
   ``fn':ir_function`` |-> ``pe1_fn pe1_tgt_insts``,
   ``inst:instruction`` |-> ``EL 0 pe1_tgt_insts``,
   ``t:venom_state`` |-> ``pe1_initial``] core_stmt;

val (core_e1_prems, core_e1_concl) = dest_imp core_e1;

val pe1_bb = ``<|bb_label := "entry"; bb_instructions := pe1_tgt_insts|>``;

fun pe1_gas_tac st idx =
  simp[gas_ahead_agree_def] >> rpt strip_tac >>
  `lookup_block (^st).vs_current_bb (pe1_fn pe1_tgt_insts).fn_blocks = SOME ^pe1_bb /\
   (^st).vs_inst_idx = ^idx /\ LENGTH pe1_tgt_insts = 5` by EVAL_TAC >>
  gvs[] >>
  `m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4` by decide_tac >>
  gvs[] >> qpat_x_assum `_ = GAS` mp_tac >> EVAL_TAC;

Triviality pe1_core_premises:
  ^core_e1_prems
Proof
  `(pe1_ctx pe1_src_insts).ctx_functions = [pe1_fn pe1_src_insts] /\
   (pe1_ctx pe1_tgt_insts).ctx_functions = [pe1_fn pe1_tgt_insts]` by EVAL_TAC >>
  rpt conj_tac
  >~ [`lowered_mem_fact _ (pe1_ctx pe1_src_insts) _ _ _`] >- ACCEPT_TAC pe1_source_facts
  >~ [`ev_reachable _ _ (pe1_ctx pe1_tgt_insts) _ _ _ _ _`] >- ACCEPT_TAC pe1_target_reach
  >~ [`gas_ahead_agree _ _ _ _ _`] >- pe1_gas_tac ``pe1_initial`` ``0n``
  >~ [`o1_ctx_shape _`] >- ACCEPT_TAC pe1_source_shape
  >~ [`code_layout_valid _`]
  >- simp[code_layout_valid_def, pe1_initial_def, init_venom_state_def,
          FLOOKUP_UPDATE, dimword_def]
  >~ [`LIST_REL dft_fn_rel _ _`] >- simp[pe1_schedule_rel]
  >~ [`LIST_REL _ _ _`] >- simp[pe1_dft_schedule] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def] >> simp[dimword_def] >> EVAL_TAC
QED

val pe1_tclip = ``pe1_initial with vs_outcomes := TAKE (0 - LENGTH pe1_initial.vs_requests) pe1_initial.vs_outcomes``;
(* The assert's outcome hangs on the read's value: split it, then run on. *)
val pe1_run_window = tev_with
  (EVAL THENC SIMP_CONV (srw_ss()) [COND_RAND, COND_RATOR, ex_eq_self] THENC
   EVAL THENC SIMP_CONV (srw_ss()) [ex_eq_self]) "window"
  ``create_halt_run (lowered_mem_fact 0 (pe1_ctx pe1_tgt_insts)) (pe1_fn pe1_tgt_insts)
      ^pe1_bb 2 {} ^pe1_tclip``;
val _ = (print "PE1 RUN WINDOW: "; print_thm pe1_run_window; print "\n");

Triviality pe1_core_conclusion:
  ^core_e1_concl
Proof
  REWRITE_TAC[create_halt_exempt_def] >> conj_tac >- EVAL_TAC >>
  qexistsl_tac [`^pe1_bb`, `2`] >> conj_tac >- EVAL_TAC >>
  ACCEPT_TAC (EQT_ELIM pe1_run_window)
QED

(* ===== The helper's instance ===== *)

(* front = [], ws = [MLOAD; ASSERT], c = the halting create,
   dirty = {"loaded"}. *)
val pe1_dirty = ``{"loaded"}``;
val pe1_kept = ``\i:instruction. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                                DISJOINT (set i.inst_outputs) ^pe1_dirty``;
val pe1_ws = ``[EL 0 pe1_tgt_insts; EL 1 pe1_tgt_insts]``;
val window_e1 = subst
  [``kept:instruction -> bool`` |-> pe1_kept,
   ``dirty:string -> bool`` |-> pe1_dirty,
   ``fn:ir_function`` |-> ``pe1_fn pe1_tgt_insts``, ``bb:basic_block`` |-> pe1_bb,
   ``front:instruction list`` |-> ``[] : instruction list``,
   ``ws:instruction list`` |-> pe1_ws,
   ``c:instruction`` |-> ``EL 2 pe1_tgt_insts``,
   ``back:instruction list`` |-> ``[EL 3 pe1_tgt_insts; EL 4 pe1_tgt_insts]``,
   ``j:num`` |-> ``2n``, ``s:venom_state`` |-> pe1_tclip, ``r:venom_state`` |-> ``pe1_initial``,
   ``tv:string -> bool`` |-> ``{}:string -> bool``, ``n:num`` |-> ``0n``,
   ``orc:(num # num) list # num # num -> 256 word`` |-> ``K 0w : (num # num) list # num # num -> 256 word``,
   ``p:(num # num) list`` |-> ``[] : (num # num) list``, ``d:num`` |-> ``1n``,
   ``C:venom_context`` |-> ``pe1_ctx pe1_src_insts``,
   ``C':venom_context`` |-> ``pe1_ctx pe1_tgt_insts``, ``eom:num`` |-> ``0n``]
  (snd (strip_forall (lhs (concl create_halt_window_text))));
val (window_e1_prems, window_e1_concl) = dest_imp window_e1;
val _ = if aconv window_e1_concl (lhs (concl pe1_run_window)) then ()
        else raise Fail "PE1 helper conclusion differs from the window run";

Triviality pe1_window_uses:
  !a i b v. ^pe1_ws ++ [EL 2 pe1_tgt_insts] = a ++ i :: b /\ MEM v (inst_uses i) ==>
            EXISTS (\x. MEM v x.inst_outputs) a
Proof
  rpt gen_tac >> strip_tac >> qpat_x_assum `_ = _ ++ _` (assume_tac o SYM) >>
  gvs[APPEND_EQ_CONS] >> qpat_x_assum `MEM v _` mp_tac >> EVAL_TAC >>
  rpt strip_tac >> gvs[] >> EVAL_TAC
QED

Triviality pe1_window_reads:
  !a i b ra. ^pe1_ws = a ++ i :: b /\ ^pe1_kept i /\
    Eff_MEMORY IN read_effects i.inst_opcode /\
    inv_ev_ftrace (K 0w) [] 1 (pe1_ctx pe1_src_insts) (FILTER ^pe1_kept a) pe1_initial ra ==>
    lowered_mem_fact 0 (pe1_ctx pe1_tgt_insts) (pe1_fn pe1_tgt_insts) i
      (ra with vs_inst_idx := LENGTH ([] : instruction list) + LENGTH a)
Proof
  rpt gen_tac >> strip_tac >> qpat_x_assum `_ = _ ++ _` (assume_tac o SYM) >>
  gvs[APPEND_EQ_CONS] >> rpt (pop_assum mp_tac) >> EVAL_TAC >> simp[]
QED

Triviality pe1_window_halt:
  ?rc. inv_ev_ftrace (K 0w) [] 1 (pe1_ctx pe1_src_insts) (FILTER ^pe1_kept ^pe1_ws) pe1_initial rc /\
       lowered_mem_fact 0 (pe1_ctx pe1_tgt_insts) (pe1_fn pe1_tgt_insts) (EL 2 pe1_tgt_insts)
         (rc with vs_inst_idx := 2) /\
       ?u. step_inst_base (EL 2 pe1_tgt_insts)
             (rc with vs_outcomes :=
                TAKE (0 - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ^pe1_ws))
                     rc.vs_outcomes) = Abort ExHalt_abort u
Proof
  qexists_tac `pe1_initial` >>
  `FILTER ^pe1_kept ^pe1_ws = []` by (EVAL_TAC >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[inv_ev_ftrace_def] >> conj_tac
  >- (EVAL_TAC >> simp[]) >>
  eval_ex_tac
QED

Triviality pe1_window_premises:
  ^window_e1_prems
Proof
  conj_tac >- simp[] >> rpt conj_tac
  >~ [`Abort ExHalt_abort _`] >- ACCEPT_TAC pe1_window_halt
  >~ [`inv_ev_ftrace _ _ _ _ _ _ _`] >- ACCEPT_TAC pe1_window_reads
  >~ [`FDOM _`] >- (rpt strip_tac >> disj2_tac >> metis_tac[pe1_window_uses])
  >~ [`gas_ahead_agree _ _ _ _ _`] >- pe1_gas_tac pe1_tclip ``0n`` >>
  EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC >> simp[]
QED
