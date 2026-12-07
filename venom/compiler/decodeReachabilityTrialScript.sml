Theory decodeReachabilityTrial
Ancestors
  ptrDiscipline decodeAbortDefs

Theorem frame_reachable_while_imp_frame_reachable:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while Q vs ctx stk PG G tn fn inst s ==>
    frame_reachable vs ctx stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >>
  rpt strip_tac
  >- metis_tac[frame_reachable_rules]
  >- metis_tac[frame_reachable_rules]
  >- metis_tac[frame_reachable_rules]
  >- metis_tac[frame_reachable_rules]
  >> metis_tac[frame_reachable_rules]
QED

Theorem lookup_block_on_distinct_labels[local]:
  !bbs lbl bb.
    ALL_DISTINCT (MAP (\b. b.bb_label) bbs) /\
    MEM bb bbs /\ bb.bb_label = lbl ==>
    lookup_block lbl bbs = SOME bb
Proof
  Induct >> simp[venomInstTheory.lookup_block_def, listTheory.FIND_thm] >>
  rpt strip_tac >>
  gvs[venomInstTheory.lookup_block_def, listTheory.MEM_MAP] >> metis_tac[]
QED

Theorem decode_prefix_head[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  in_decode_abort_prefix fn s ==>
  ?bb rest. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            DROP s.vs_inst_idx bb.bb_instructions = inst::rest /\
            decode_abort_run (inst::rest) s
Proof
  rw[contextCodegenRelTheory.active_inst_def, in_decode_abort_prefix_def,
     venomInstTheory.fn_labels_def] >>
  drule_all lookup_block_on_distinct_labels >> strip_tac >>
  gvs[] >> qexists_tac `DROP (s.vs_inst_idx + 1) bb.bb_instructions` >>
  metis_tac[rich_listTheory.DROP_EL_CONS]
QED

Theorem decode_fault_step[local]:
  decode_fault_at inst s ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  step_inst_base inst s =
    Abort Revert_abort (revert_state (set_returndata [] s))
Proof
  rw[decode_fault_at_def, venomInstTheory.is_terminator_def,
     venomExecSemanticsTheory.step_inst_base_def] >> gvs[]
QED

Theorem decode_prefix_noninvoke[local]:
  decode_prefix_opcode op ==> op <> INVOKE
Proof
  Cases_on `op = INVOKE` >>
  simp[decode_prefix_opcode_def, venomEffectsTheory.write_effects_def,
       venomEffectsTheory.all_effects_def]
QED

Theorem decode_prefix_head_control[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  in_decode_abort_prefix fn s ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  (!fuel ctx ret t. step_inst fuel ctx inst s <> IntRet ret t)
Proof
  strip_tac >> drule_all decode_prefix_head >> strip_tac >>
  qpat_x_assum `decode_abort_run (_::_) _` mp_tac >>
  simp[Once decode_abort_run_def] >> strip_tac
  >- (drule decode_fault_step >>
      simp[venomExecSemanticsTheory.step_inst_non_invoke]) >>
  imp_res_tac decode_prefix_noninvoke >>
  gvs[decode_prefix_opcode_def, venomExecSemanticsTheory.step_inst_non_invoke]
QED

val prefix_class_rules =
  [decode_prefix_opcode_def, venomInstTheory.is_terminator_def,
   venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def,
   venomInstTheory.is_alloca_op_def, venomInstTheory.is_raw_fmp_opcode_def,
   venomInstTheory.is_pseudo_def, venomEffectsTheory.empty_effects_def];

val base_step_rules =
  CONJUNCTS venomExecSemanticsTheory.step_inst_base_opcode_eqs;

fun base_step_rule opcode =
  valOf (List.find
    (fn rule => aconv (rand (lhand (concl (SPEC_ALL rule)))) opcode)
    base_step_rules);

fun rewrite_base_step opcode_eq =
  PURE_ONCE_REWRITE_TAC
    [MATCH_MP (base_step_rule (rhs (concl opcode_eq))) opcode_eq];

val prefix_step_rules =
  [venomExecSemanticsTheory.exec_pure1_def,
   venomExecSemanticsTheory.exec_pure2_def,
   venomExecSemanticsTheory.exec_pure3_def,
   venomExecSemanticsTheory.exec_read0_def,
   venomExecSemanticsTheory.exec_read1_def,
   venomExecSemanticsTheory.exec_gas_def,
   venomExecSemanticsTheory.exec_write2_def,
   venomStateTheory.update_var_def, venomStateTheory.sstore_def,
   venomStateTheory.tstore_def, AllCaseEqs()];

Theorem decode_prefix_ok_block[local]:
  decode_prefix_opcode inst.inst_opcode /\ step_inst_base inst s = OK t ==>
  t.vs_current_bb = s.vs_current_bb
Proof
  Cases_on `inst.inst_opcode` >> fs prefix_class_rules >>
  qpat_assum `inst.inst_opcode = _` rewrite_base_step >>
  gvs prefix_step_rules >> strip_tac >> gvs[]
QED

Theorem wf_singleton_output_opcode[local]:
  inst_wf inst /\ inst.inst_outputs = [out] ==>
  ~MEM inst.inst_opcode [SSTORE; TSTORE; ASSERT; ASSERT_UNREACHABLE; NOP]
Proof
  strip_tac >> CCONTR_TAC >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  gvs[venomWfTheory.inst_wf_def]
QED

Theorem decode_prefix_ok_output[local]:
  decode_prefix_opcode inst.inst_opcode /\
  ~operand_only_opcode inst.inst_opcode /\
  ~MEM inst.inst_opcode [SSTORE; TSTORE; ASSERT; ASSERT_UNREACHABLE; NOP] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?v. update_var out v t = t
Proof
  Cases_on `inst.inst_opcode` >> fs prefix_class_rules >>
  simp[operand_only_opcode_def] >>
  qpat_assum `inst.inst_opcode = _` rewrite_base_step >>
  gvs prefix_step_rules >> strip_tac >> gvs[] >>
  metis_tac[finite_mapTheory.FUPDATE_EQ]
QED

Theorem decode_prefix_next[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\ inst_wf inst /\
  step_inst fuel ctx inst s = OK t /\ in_decode_abort_prefix fn s ==>
  in_decode_abort_prefix fn (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all decode_prefix_head >> strip_tac >>
  qpat_x_assum `decode_abort_run (_::_) _` mp_tac >>
  simp[Once decode_abort_run_def] >>
  strip_tac
  >- (drule decode_fault_step >> strip_tac >>
      gvs[venomExecSemanticsTheory.step_inst_non_invoke]) >>
  imp_res_tac decode_prefix_noninvoke >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
  drule_all decode_prefix_ok_block >> strip_tac >>
  simp[in_decode_abort_prefix_def] >>
  `DROP (SUC s.vs_inst_idx) bb.bb_instructions = rest` by
    (qpat_x_assum `DROP _ _ = _::_`
       (mp_tac o AP_TERM ``DROP 1 : instruction list -> instruction list``) >>
     simp[GSYM rich_listTheory.DROP_SUC]) >>
  simp[] >>
  Cases_on `inst.inst_outputs = [] \/ operand_only_opcode inst.inst_opcode` >>
  gvs[] >>
  drule_all wf_singleton_output_opcode >> strip_tac >>
  drule_all decode_prefix_ok_output >> strip_tac >>
  metis_tac[]
QED

Theorem frame_reachable_members[local]:
  !vs ctx stk PG G tn fn inst s.
    frame_reachable vs ctx stk PG G tn fn inst s ==>
    MEM fn ctx.ctx_functions /\ EVERY (\d. MEM d.cf_fn ctx.ctx_functions) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[venomInstTheory.lookup_function_MEM]
QED

Theorem frame_reachable_shape[local]:
  EVERY (\f. ALL_DISTINCT (fn_labels f) /\ fn_inst_wf f) ctx.ctx_functions /\
  frame_reachable vs ctx stk PG G tn fn inst s /\ active_inst fn inst s ==>
  ALL_DISTINCT (fn_labels fn) /\ inst_wf inst
Proof
  strip_tac >> drule frame_reachable_members >> strip_tac >>
  qpat_x_assum `EVERY _ ctx.ctx_functions`
    (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  disch_then (qspec_then `fn` mp_tac) >>
  simp[venomWfTheory.fn_inst_wf_def] >>
  gvs[contextCodegenRelTheory.active_inst_def] >>
  metis_tac[listTheory.EL_MEM]
QED

val [while_entry, while_next, while_block, while_call, while_ret] =
  map (BETA_RULE o Q.SPEC `\G tn fn (inst:instruction) s. ~decode_stop G tn fn s`)
    (CONJUNCTS frame_reachable_while_rules);

Theorem frame_reachable_before_decode_stop:
  !vs ctx stk PG G tn fn inst s.
    frame_reachable vs ctx stk PG G tn fn inst s ==>
    EVERY (\f. ALL_DISTINCT (fn_labels f) /\ fn_inst_wf f) ctx.ctx_functions ==>
    ~in_decode_abort_prefix fn s ==>
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs ctx stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt strip_tac
  >- metis_tac[while_entry]
  >> drule_all frame_reachable_shape >> strip_tac
  >- (`~in_decode_abort_prefix fn s` by metis_tac[decode_prefix_next] >>
      metis_tac[while_next, decode_stop_def])
  >> `~in_decode_abort_prefix fn s` by metis_tac[decode_prefix_head_control]
  >| [metis_tac[while_block, decode_stop_def],
      metis_tac[while_call, decode_stop_def],
      metis_tac[while_ret, decode_stop_def]]
QED

Theorem stopped_entries_are_all_while_reachable[local]:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while Q vs ctx stk PG G tn fn inst s ==>
    (!name f lbl i t.
       ctx.ctx_entry = SOME name /\
       lookup_function name ctx.ctx_functions = SOME f /\
       fn_entry_label f = SOME lbl /\
       enters_block f
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                     vs_inst_idx := 0 |>) t /\ active_inst f i t ==>
       ~Q FEMPTY entry_taint f i t) ==>
    ~Q G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_while_ind >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

Theorem frame_reachable_for_excluded_decode_opcode:
  EVERY (\f. ALL_DISTINCT (fn_labels f) /\ fn_inst_wf f) ctx.ctx_functions /\
  frame_reachable vs ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~decode_prefix_opcode inst.inst_opcode /\ ~decode_fault_at inst s ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs ctx stk PG G tn fn inst s
Proof
  strip_tac >> drule_all frame_reachable_shape >> strip_tac >>
  `~in_decode_abort_prefix fn s` by
    (strip_tac >> drule_all decode_prefix_head >>
     simp[Once decode_abort_run_def]) >>
  metis_tac[frame_reachable_before_decode_stop]
QED

Theorem stopped_entries_exclude_nonprefix[local]:
  (!name f lbl i t.
     ctx.ctx_entry = SOME name /\
     lookup_function name ctx.ctx_functions = SOME f /\
     fn_entry_label f = SOME lbl /\
     enters_block f
       (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                   vs_inst_idx := 0 |>) t /\ active_inst f i t ==>
     decode_stop FEMPTY entry_taint f t) /\
  ~in_decode_abort_prefix fn s ==>
  ~frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs ctx stk PG G tn fn inst s
Proof
  strip_tac >> strip_tac >>
  drule stopped_entries_are_all_while_reachable >>
  simp[decode_stop_def] >> metis_tac[decode_stop_def]
QED

val fixture_insts =
  [venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def,
   venomInstTheory.mk_raw_function_def, venomInstTheory.mk_venom_context_def,
   venomInstTheory.lookup_block_def, venomInstTheory.lookup_function_def,
   venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
   contextCodegenRelTheory.enters_block_def, contextCodegenRelTheory.active_inst_def,
   venomExecSemanticsTheory.eval_phis_def,
   venomExecSemanticsTheory.phi_prefix_length_def, listTheory.FIND_thm];

val fixture_abort =
  [decode_abort_run_def, decode_fault_at_def, operand_only_opcode_def,
   venomExecSemanticsTheory.exec_pure2_def,
   venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
   venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_UPDATE,
   wordsTheory.WORD_MULT_CLAUSES] @
  map base_step_rule [``NOP``, ``MUL``, ``ASSERT``, ``STOP``];

Theorem reachable_after_entry_nop[local]:
  !vs ctx name f lbl i s0 next.
    ctx.ctx_entry = SOME name /\
    lookup_function name ctx.ctx_functions = SOME f /\
    fn_entry_label f = SOME lbl /\
    enters_block f
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                  vs_inst_idx := 0 |>) s0 /\
    active_inst f i s0 /\ i.inst_opcode = NOP /\
    active_inst f next (s0 with vs_inst_idx := SUC s0.vs_inst_idx) ==>
    frame_reachable vs ctx [] [] (step_prov [] FEMPTY i s0)
      (step_taint i s0 s0 entry_taint) f next
      (s0 with vs_inst_idx := SUC s0.vs_inst_idx)
Proof
  rpt strip_tac >>
  `frame_reachable vs ctx [] [] FEMPTY entry_taint f i s0` by
    metis_tac[hd (CONJUNCTS frame_reachable_rules)] >>
  `step_inst 0 ctx i s0 = OK s0` by
    simp[venomExecSemanticsTheory.step_inst_non_invoke, base_step_rule ``NOP``] >>
  match_mp_tac (Q.SPECL
    [`vs`, `ctx`, `[]`, `[]`, `FEMPTY`, `entry_taint`, `f`,
     `i`, `next`, `s0`, `s0`, `0`]
    (List.nth (CONJUNCTS frame_reachable_rules, 1))) >>
  simp[venomInstTheory.is_terminator_def]
QED

(* NOP accepts a spurious output. Quantifying that output supplies a value
   the actual step never binds. *)
Theorem decode_reachability_phantom_output:
  ?vs ctx stk PG G tn fn inst s.
    EVERY (\f. ALL_DISTINCT (fn_labels f)) ctx.ctx_functions /\
    frame_reachable vs ctx stk PG G tn fn inst s /\
    ~in_decode_abort_prefix fn s /\
    ~frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs ctx stk PG G tn fn inst s
Proof
  qabbrev_tac `phantom = mk_inst 0 NOP [] ["x"]` >>
  qabbrev_tac `multiply = mk_inst 1 MUL [Var "x"; Lit 0w] ["y"]` >>
  qabbrev_tac `fault = mk_inst 2 ASSERT [Var "y"] []` >>
  qabbrev_tac `halt = mk_inst 3 STOP [] []` >>
  qabbrev_tac `bb = <| bb_label := "e";
                      bb_instructions := [phantom; multiply; fault; halt] |>` >>
  qabbrev_tac `f = mk_raw_function "e" [bb]` >>
  qabbrev_tac `ctx = mk_venom_context [f] (SOME "e")` >>
  qabbrev_tac `vs = (ARB:venom_state) with vs_vars := FEMPTY` >>
  qabbrev_tac `s0 = vs with <| vs_prev_bb := NONE; vs_current_bb := "e";
                              vs_inst_idx := 0 |>` >>
  `~in_decode_abort_prefix f (s0 with vs_inst_idx := SUC s0.vs_inst_idx)` by
    (simp ([in_decode_abort_prefix_def, Abbr`f`, Abbr`bb`, Abbr`multiply`,
            Abbr`s0`, Abbr`vs`] @ fixture_insts) >>
     simp fixture_abort) >>
  qexistsl_tac [`vs`, `ctx`, `[]`, `[]`,
    `step_prov [] FEMPTY phantom s0`, `step_taint phantom s0 s0 entry_taint`,
    `f`, `multiply`, `s0 with vs_inst_idx := SUC s0.vs_inst_idx`] >>
  simp[] >> rpt conj_tac
  >- simp ([Abbr`ctx`, Abbr`f`, Abbr`bb`, venomInstTheory.fn_labels_def] @
           fixture_insts)
  >- (match_mp_tac (Q.SPECL
        [`vs`, `ctx`, `"e"`, `f`, `"e"`, `phantom`, `s0`, `multiply`]
        reachable_after_entry_nop) >>
      simp ([Abbr`ctx`, Abbr`s0`, Abbr`f`, Abbr`bb`, Abbr`phantom`] @
            fixture_insts))
  >> irule stopped_entries_exclude_nonprefix >> simp[] >>
  simp ([decode_stop_def, decode_prefix_reloc_ok_def, in_decode_abort_prefix_def,
         Abbr`ctx`, Abbr`f`, Abbr`bb`, Abbr`phantom`, Abbr`multiply`, Abbr`fault`] @
        fixture_insts) >>
  simp (Abbr`s0` :: fixture_abort @ prefix_class_rules)
QED

(* active_inst takes the NOP from the second block, but lookup_block sees
   the ASSERT in the first block. *)
Theorem decode_reachability_duplicate_label:
  ?vs ctx stk PG G tn fn inst s.
    EVERY fn_inst_wf ctx.ctx_functions /\
    frame_reachable vs ctx stk PG G tn fn inst s /\
    ~in_decode_abort_prefix fn s /\
    ~frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs ctx stk PG G tn fn inst s
Proof
  qabbrev_tac `fault = mk_inst 0 ASSERT [Lit 0w] []` >>
  qabbrev_tac `halt = mk_inst 1 STOP [] []` >>
  qabbrev_tac `nop = mk_inst 2 NOP [] []` >>
  qabbrev_tac `other_halt = mk_inst 3 STOP [] []` >>
  qabbrev_tac `first = <| bb_label := "e"; bb_instructions := [fault; halt] |>` >>
  qabbrev_tac `second = <| bb_label := "e"; bb_instructions := [nop; other_halt] |>` >>
  qabbrev_tac `f = mk_raw_function "e" [first; second]` >>
  qabbrev_tac `ctx = mk_venom_context [f] (SOME "e")` >>
  qabbrev_tac `s0 = vs with <| vs_prev_bb := NONE; vs_current_bb := "e";
                              vs_inst_idx := 0 |>` >>
  `~in_decode_abort_prefix f (s0 with vs_inst_idx := SUC s0.vs_inst_idx)` by
    (simp ([in_decode_abort_prefix_def, Abbr`f`, Abbr`first`, Abbr`halt`,
            Abbr`s0`] @ fixture_insts) >>
     simp (fixture_abort @ prefix_class_rules)) >>
  qexistsl_tac [`vs`, `ctx`, `[]`, `[]`,
    `step_prov [] FEMPTY nop s0`, `step_taint nop s0 s0 entry_taint`,
    `f`, `halt`, `s0 with vs_inst_idx := SUC s0.vs_inst_idx`] >>
  simp[] >> rpt conj_tac
  >- (simp ([Abbr`ctx`, Abbr`f`, Abbr`first`, Abbr`second`,
             Abbr`fault`, Abbr`halt`, Abbr`nop`, Abbr`other_halt`,
             venomWfTheory.fn_inst_wf_def] @ fixture_insts) >>
      rw[] >> gvs[venomWfTheory.inst_wf_def])
  >- (match_mp_tac (Q.SPECL
        [`vs`, `ctx`, `"e"`, `f`, `"e"`, `nop`, `s0`, `halt`]
        reachable_after_entry_nop) >>
      simp ([Abbr`ctx`, Abbr`f`, Abbr`first`, Abbr`second`,
             Abbr`fault`, Abbr`nop`, Abbr`s0`] @ fixture_insts) >>
      simp_tac (srw_ss() ++ DNF_ss) [])
  >> irule stopped_entries_exclude_nonprefix >> simp[] >>
  simp ([decode_stop_def, decode_prefix_reloc_ok_def, in_decode_abort_prefix_def,
         Abbr`ctx`, Abbr`f`, Abbr`first`, Abbr`fault`] @ fixture_insts) >>
  simp (Abbr`s0` :: fixture_abort)
QED
