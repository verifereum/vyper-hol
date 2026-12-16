Theory dftCreateHaltNonVacuity
Ancestors
  createHaltDefs dftGasOracleDefs dftGasAheadDefs dftRunRel unitMemInv o1PassContract
  unitTransformDefs lowerDloadDefs contextCodegenRel codegenRel
  dftDefs dftScheduleOrder venomWf unitShapeDefs
  venomExecSemantics venomInst venomState venomEffects finite_map words
  decodeAbortDefs list

Definition halt_read_def[local]:
  halt_read = mk_inst 0 MLOAD [Lit 64w] ["loaded"]
End

Definition halt_create_def[local]:
  halt_create = mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["made"]
End

Definition halt_consumer_def[local]:
  halt_consumer = mk_inst 2 CREATE [Var "made"; Lit 0w; Var "loaded"] ["result"]
End

Definition halt_bb_def[local]:
  halt_bb = <|bb_label := "entry";
              bb_instructions := [halt_read; halt_create; halt_consumer; mk_inst 3 STOP [] []]|>
End

Definition halt_fn_def[local]:
  halt_fn = mk_raw_function "entry" [halt_bb]
End

Definition halt_ctx_def[local]:
  halt_ctx = mk_venom_context [halt_fn] (SOME "entry")
End

Definition halt_initial_def[local]:
  halt_initial = init_venom_state "entry" with
    <|vs_initial_fmp := 128w; vs_fmp := 128w; vs_call_entry_fmp := 128w;
      vs_labels := FEMPTY |+ ("code_end", 0w)|>
End

Triviality halt_read_bad_fact:
  ~lowered_mem_fact 0 halt_ctx halt_fn halt_read halt_initial
Proof
  `~decode_read_at halt_fn halt_read halt_initial` by
    (`lookup_block halt_initial.vs_current_bb halt_fn.fn_blocks = SOME halt_bb /\
      get_instruction halt_bb halt_initial.vs_inst_idx = SOME halt_read` by EVAL_TAC >>
     drule_all_then (fn th => ONCE_REWRITE_TAC [th]) decode_read_at_window >>
     strip_tac >>
     qpat_x_assum `read_window_anchored _ _ _`
       (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
     `MEM ASSERT (MAP (\i. i.inst_opcode) halt_bb.bb_instructions)` by
       (simp[MEM_MAP] >> qexists_tac `EL m halt_bb.bb_instructions` >>
        simp[EL_MEM]) >>
     pop_assum mp_tac >> EVAL_TAC) >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def, in_revert_forward_def,
       revert_forward_at_def, revert_forward_pair_def] >>
  EVAL_TAC >> simp[dimword_def] >> EVAL_TAC
QED

Triviality halt_read_state:
  ?u. block_step halt_bb halt_initial = (OK u, F) /\
    !w. create_halt_run (lowered_mem_fact 0 halt_ctx) halt_fn halt_bb 1
          {"loaded"} (update_var "loaded" w u)
Proof
  CONV_TAC (BINDER_CONV (LAND_CONV EVAL)) >>
  simp[] >> gen_tac >>
  simp[Once create_halt_run_def] >>
  EVAL_TAC >> simp[dimword_def] >> EVAL_TAC >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

Triviality halt_read_exempt:
  create_halt_exempt (lowered_mem_fact 0 halt_ctx) halt_fn halt_initial
Proof
  simp[create_halt_exempt_def] >> conj_tac >- EVAL_TAC >>
  qexistsl_tac [`halt_bb`, `1`] >>
  conj_tac >- EVAL_TAC >>
  `get_instruction halt_bb halt_initial.vs_inst_idx = SOME halt_read /\
    halt_initial.vs_inst_idx = 0 /\ halt_read.inst_opcode = MLOAD /\
    halt_read.inst_operands = [Lit 64w] /\ halt_read.inst_outputs = ["loaded"] /\
    write_effects MLOAD = empty_effects /\ Eff_MEMORY IN read_effects MLOAD`
    by EVAL_TAC >>
  strip_assume_tac halt_read_state >>
  simp[Once create_halt_run_def, halt_read_bad_fact, empty_effects_def]
QED

Definition halt_src_fn_def[local]:
  halt_src_fn = mk_raw_function "entry"
    [halt_bb with bb_instructions :=
      [halt_create; halt_read; halt_consumer; mk_inst 3 STOP [] []]]
End

Definition halt_src_ctx_def[local]:
  halt_src_ctx = mk_venom_context [halt_src_fn] (SOME "entry")
End

Triviality halt_dft_schedule:
  dft_fn halt_src_fn = halt_fn
Proof
  EVAL_TAC
QED

Triviality halt_source_shape:
  o1_ctx_shape halt_src_ctx
Proof
  `(!x. ~copy_phi_var GAS halt_src_fn x) /\
   (!x. ~copy_phi_var RETPC_PARAM halt_src_fn x)` by
    (conj_tac >> irule copy_phi_var_no_seed >>
     EVAL_TAC >> rpt strip_tac >> gvs[] >> EVAL_TAC) >>
  fs[Once o1_ctx_shape_def, halt_src_ctx_def, mk_venom_context_def,
     Once o1_fn_shape_def, fn_shape_ok_def, opaque_use_ok_def, retpc_shape_ok_def,
     gas_var_def, retpc_var_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def, reachable_inst_def] >> EVAL_TAC
QED

Triviality halt_source_ssa:
  wf_ssa halt_src_fn
Proof
  `!path. path <> [] /\ HD path = "entry" ==> MEM "entry" path` by
    (Cases >> simp[]) >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_dominates_def] >>
  EVAL_TAC >> rpt strip_tac >> gvs[]
  >- (qexists_tac `halt_create` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`0`, `2`] >> EVAL_TAC)
  >- (qexists_tac `halt_read` >> EVAL_TAC >> simp[] >>
      qexistsl_tac [`1`, `2`] >> EVAL_TAC)
QED

Triviality halt_schedule_rel:
  dft_fn_rel halt_src_fn halt_fn
Proof
  `wf_function halt_src_fn /\ fn_inst_wf halt_src_fn /\
   fn_pseudos_prefix halt_src_fn` by
    (EVAL_TAC >> simp[] >> EVAL_TAC >> rpt strip_tac >>
     `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by decide_tac >>
     gvs[] >> qpat_x_assum `is_pseudo _` mp_tac >> EVAL_TAC) >>
  mp_tac (Q.SPEC `halt_src_fn` dftScheduleOrderTheory.dft_fn_block_rel) >>
  simp[halt_source_ssa, halt_dft_schedule] >> strip_tac >>
  asm_simp_tac bool_ss [dft_fn_rel_def, halt_source_ssa] >>
  EVAL_TAC >> rpt strip_tac >> gvs[dft_abort_kind_def] >> EVAL_TAC
QED

Triviality halt_source_entry_only:
  !orc vs ctx p d fn inst t.
    ev_reachable orc vs ctx p d fn inst t ==>
    vs = halt_initial /\ ctx = halt_src_ctx ==>
    fn = halt_src_fn /\ inst = halt_create /\ t = halt_initial
Proof
  ho_match_mp_tac ev_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >> gvs[]
  >- (gvs[halt_src_ctx_def, mk_venom_context_def, lookup_function_def,
          halt_src_fn_def, mk_raw_function_def, halt_bb_def, fn_entry_label_def, entry_block_def,
          enters_block_def, active_inst_def, lookup_block_def, eval_phis_def,
          halt_create_def, halt_read_def, halt_consumer_def, mk_inst_def,
          halt_initial_def, init_venom_state_def,
          phi_prefix_length_def, listTheory.FIND_thm, AllCaseEqs()] >>
      EVAL_TAC)
  >- (qpat_x_assum `ev_step _ _ _ _ _ _ _ = OK _` mp_tac >> EVAL_TAC)
  >- (qpat_x_assum `ev_step _ _ _ _ _ _ _ = OK _` mp_tac >> EVAL_TAC)
  >- (qpat_x_assum `_ = INVOKE` mp_tac >> EVAL_TAC)
QED

Triviality halt_source_all_facts:
  !p d fn inst t.
    ev_reachable (K 0w) halt_initial halt_src_ctx p d fn inst t ==>
    lowered_mem_fact 0 halt_src_ctx fn inst t
Proof
  rpt strip_tac >> drule halt_source_entry_only >> simp[] >>
  strip_tac >> simp[] >> EVAL_TAC >> simp[]
QED

Triviality halt_target_reach:
  ev_reachable (K 0w) halt_initial halt_ctx [] 1 halt_fn halt_read
    (halt_initial with vs_gas_readings := halt_initial.vs_gas_readings)
Proof
  irule ev_reachable_entry >>
  rpt conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC)
  >- (EVAL_TAC >> simp[])
  >- (qexists_tac `"entry"` >> conj_tac >- EVAL_TAC >>
      pure_rewrite_tac[enters_block_def] >>
      qexistsl_tac [`halt_bb`, `halt_initial`] >> EVAL_TAC)
QED

Triviality halt_gas_agree:
  gas_ahead_agree (K 0w) [] 1 halt_fn halt_initial
Proof
  simp[gas_ahead_agree_def] >> rpt strip_tac >>
  `lookup_block halt_initial.vs_current_bb halt_fn.fn_blocks = SOME halt_bb /\
    LENGTH halt_bb.bb_instructions = 4` by EVAL_TAC >>
  gvs[] >> `m = 0 \/ m = 1 \/ m = 2 \/ m = 3` by decide_tac >>
  gvs[] >> qpat_x_assum `_ = GAS` mp_tac >> EVAL_TAC
QED

Theorem dft_create_halt_non_vacuous:
  ?C C' s fn' bb inst.
    LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
    ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
    s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
    ~s.vs_call_ctx.cc_static /\
    (!p d fn inst t. ev_reachable (K 0w) s C p d fn inst t ==>
       lowered_mem_fact 0 C fn inst t) /\
    ev_reachable (K 0w) s C' [] 1 fn' inst
      (s with vs_gas_readings := s.vs_gas_readings) /\
    gas_ahead_agree (K 0w) [] 1 fn' s /\
    s.vs_requests = [] /\ s.vs_outcomes = [] /\
    lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    Eff_MEMORY IN read_effects inst.inst_opcode /\
    ~lowered_mem_fact 0 C' fn' inst s /\
    create_halt_exempt (lowered_mem_fact 0 C') fn' s
Proof
  qexistsl_tac [`halt_src_ctx`, `halt_ctx`, `halt_initial`, `halt_fn`, `halt_bb`, `halt_read`] >>
  simp[halt_source_shape, halt_source_all_facts, halt_target_reach,
       halt_gas_agree, halt_read_bad_fact, halt_read_exempt] >>
  `code_layout_valid halt_initial` by
    simp[code_layout_valid_def, halt_initial_def, init_venom_state_def,
         FLOOKUP_UPDATE, dimword_def] >>
  `halt_src_ctx.ctx_functions = [halt_src_fn] /\
   halt_ctx.ctx_functions = [halt_fn]` by EVAL_TAC >>
  simp[halt_dft_schedule, halt_schedule_rel] >>
  rpt conj_tac
  >~ [`ev_reachable (K 0w) halt_initial halt_src_ctx`]
  >- ACCEPT_TAC halt_source_all_facts >>
  EVAL_TAC >> rpt strip_tac >> gvs[fn_insts_blocks_def] >> simp[dimword_def] >> EVAL_TAC
QED
