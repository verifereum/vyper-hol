Theory lowerDloadPtrTerminalClosure
Ancestors
  lowerDloadPtrTerminal contextCodegenRel list lowerDloadPtrRawReachable venomInst
  ctxLookupAgree lowerDloadPtrAggregate lowerDloadPtrRel lowerDloadPtrCall ptrDiscipline venomState venomExecSemantics

Triviality decode_window_preserves_fmp:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  step_inst fuel C inst s = OK t ==>
  t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  Cases_on `inst.inst_opcode` >>
  simp[decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def, step_inst_non_invoke] >>
  rpt strip_tac >>
  drule venomInstProofs1Theory.step_inst_base_preserves_all >>
  simp[venomInstTheory.is_alloca_op_def, venomInstTheory.is_ext_call_op_def,
       is_terminator_def]
QED

Triviality frame_reachable_fmp_bound:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  (!stk PG G tn fn inst s.
     frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn inst s ==>
     w2n s.vs_initial_fmp <= w2n s.vs_fmp) ==>
  w2n s.vs_initial_fmp <= w2n s.vs_fmp
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- metis_tac[frame_reachable_while_entry]
  >- (rpt gen_tac >> strip_tac >>
      rename1 `step_inst fuel C inst s = OK post` >>
      Cases_on `pure_decode_opcode inst.inst_opcode \/
                MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]`
      >- (drule_all_then strip_assume_tac decode_window_preserves_fmp >>
          simp[] >> metis_tac[]) >>
      `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
       ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP`
        by fs[] >>
      drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
      strip_tac >>
      drule_all_then assume_tac
        (BETA_RULE (Q.SPEC `\G tn fn inst s. ~decode_stop G tn fn s`
                    frame_reachable_while_next)) >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
       ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
        (Cases_on `inst.inst_opcode` >>
         gvs[is_terminator_def, decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
      drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
      strip_tac >>
      drule_all_then assume_tac
        (BETA_RULE (Q.SPEC `\G tn fn inst s. ~decode_stop G tn fn s`
                    frame_reachable_while_block)) >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
       ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
        fs[decodeAbortDefsTheory.pure_decode_opcode_def,
           decodeAbortDefsTheory.operand_only_opcode_def] >>
      drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
      strip_tac >>
      drule_all_then assume_tac
        (BETA_RULE (Q.SPEC `\G tn fn inst s. ~decode_stop G tn fn s`
                    frame_reachable_while_call)) >>
      metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  rename1 `step_inst fuel C inst s = IntRet r post` >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
    (Cases_on `inst.inst_opcode = INVOKE`
     >- simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def] >>
     `step_inst_base inst s = IntRet r post` by fs[step_inst_non_invoke] >>
     drule opcodeClassTheory.step_inst_base_intret_opcodes >>
     strip_tac >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
  strip_tac >>
  drule_all_then assume_tac
    (BETA_RULE (Q.SPEC `\G tn fn inst s. ~decode_stop G tn fn s`
                frame_reachable_while_ret)) >>
  metis_tac[]
QED

(* In a program with DALLOCA, every target ALLOCA site of a boundary state
   lies below the initial free memory pointer: the target sites lie below
   the target frontier, which the memory match keeps below the floor, the
   source's initial free memory pointer. *)
Theorem dload_boundary_allocas_below_fmp:
  dload_boundary_core (dyn_floor C vs) lo fs V Ws PG PH G H tn un s t cs ds /\
  frame_reachable vs C cs PG G tn f i s /\ ptr_discipline lo C vs /\
  o1_ctx_shape C /\ ctx_has_dalloca C ==>
  allocas_below_fmp t
Proof
  strip_tac >>
  `w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    (drule frame_reachable_fmp_bound >>
     disch_then irule >> fs[ptr_discipline_def, allocas_below_fmp_def] >>
     metis_tac[]) >>
  `s.vs_initial_fmp = vs.vs_initial_fmp` by
    (`raw_reachable vs C f i s` by
       (irule lowerDloadPtrRawReachableTheory.frame_reachable_raw >>
        metis_tac[]) >>
     drule raw_reachable_initial_fmp >> simp[]) >>
  `t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp` by
    (drule dload_boundary_environment >>
     simp[dload_equal_environment_def, venom_state_component_equality]) >>
  `t.vs_alloca_next <= w2n t.vs_initial_fmp` by
    (`t.vs_alloca_next <= dyn_floor C vs` by
       (drule dload_boundary_memory >> simp[dload_memory_match_def]) >>
     gvs[dyn_floor_def]) >>
  `dload_live_layout lo s.vs_alloca_next t.vs_alloca_next fs` by
    (drule dload_boundary_layout >> simp[]) >>
  `dload_table_stack fs (s::MAP (\c. c.cf_state) cs)
     (t::MAP (\d. d.cf_state) ds)` by
    (drule dload_boundary_tables >> simp[]) >>
  `(EL 0 fs).dr_target = t.vs_allocas` by
    (fs[dload_table_stack_def] >>
     qpat_x_assum `!k. k < LENGTH fs ==> _` (qspec_then `0` mp_tac) >>
     simp[]) >>
  simp[allocas_below_fmp_def] >> conj_tac >- fs[] >>
  rpt strip_tac >>
  qpat_x_assum `dload_live_layout _ _ _ _` mp_tac >>
  simp[dload_live_layout_def] >> strip_tac >>
  qpat_x_assum `!k id b n. k < LENGTH fs /\
      FLOOKUP (EL k fs).dr_target id = SOME (b,n) ==> _`
    (qspecl_then [`0`,`aid`,`b`,`sz`] mp_tac) >>
  `0 < LENGTH fs` by gvs[dload_table_stack_def] >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

(* The terminal slice's steps (the RETURNDATACOPY that enters it and its
   ASSIGNs) leave the ALLOCA sites and both free memory pointers alone. *)
Theorem dload_terminal_step_below_fmp[local]:
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = RETURNDATACOPY) /\
  step_inst fuel C i t = OK t' /\ allocas_below_fmp t ==>
  allocas_below_fmp (t' with vs_inst_idx := n)
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs(),
      allocas_below_fmp_def, update_var_def, write_memory_with_expansion_def] >>
  metis_tac[]
QED

(* Canonical terminal disjunct. The indexed witness is kept here once so
   reachable-state consumers need not repeat its existential spine.
   Its one memory fact: the bytes the closing REVERT will read (its operands
   resolved back through the ASSIGNs still to run) are untainted. *)
Definition dload_terminal_mode_def:
  dload_terminal_mode lo P vs C ds H un g j t <=>
  ?cs PG G tn f s fs bb tb bs bt mid a b k.
    frame_reachable vs C cs PG G tn f (EL k mid) s /\ j = EL k mid /\
    MEM bb f.fn_blocks /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb g.fn_blocks = SOME tb /\
    s.vs_inst_idx = a+k /\ t.vs_inst_idx = b+k /\
    TAKE (LENGTH mid) (DROP a bb.bb_instructions) = mid /\
    TAKE (LENGTH mid) (DROP b tb.bb_instructions) = mid /\
    a+LENGTH mid <= LENGTH bb.bb_instructions /\
    b+LENGTH mid <= LENGTH tb.bb_instructions /\
    mid <> [] /\ EVERY (\i. i.inst_opcode = ASSIGN) (FRONT mid) /\
    (LAST mid).inst_opcode = REVERT /\ k < LENGTH mid /\
    lower_dload_block_supply bs bb = (tb,bt) /\
    set (fn_ir_vars f) SUBSET set bs.irs_used_vars /\
    (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
       v IN set (fn_ir_vars f)) /\
    (!h. h <= LENGTH mid ==> ?pre u.
       lower_dload_insts_supply bs (TAKE (a+h) bb.bb_instructions) = (pre,u) /\
       LENGTH pre = b+h) /\
    FDOM G SUBSET fn_pv P f /\ s.vs_labels = t.vs_labels /\
    (!v. v IN set (fn_ir_vars f) ==>
       (lookup_var v s = NONE <=> lookup_var v t = NONE)) /\
    dload_vars_match (dyn_floor C vs) fs (set (fn_ir_vars f) DIFF {v | retpc_var f v})
       G H tn un s t /\
    dload_live_layout lo s.vs_alloca_next t.vs_alloca_next fs /\
    dload_table_stack fs (s::MAP (\c. c.cf_state) cs)
                        (t::MAP (\c. c.cf_state) ds) /\
    (!po no. (LAST mid).inst_operands = [po; no] ==>
       DISJOINT (range_bytes (memory_range_of_operands
         (resolve_block_assigns (REVERSE (FRONT (DROP k mid))) po)
         (resolve_block_assigns (REVERSE (FRONT (DROP k mid))) no) t)) un.t_mem) /\
    (ctx_has_dalloca C ==> allocas_below_fmp t)
End

Theorem dload_terminal_mode_safety:
  o1_ctx_shape C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  dload_terminal_mode lo P vs C ds H un g j t ==>
  access_ok lo H g j t /\ taint_ok g un j t
Proof
  simp[dload_terminal_mode_def] >> rpt strip_tac >>
  drule_all dload_indexed_terminal_safety >> simp[]
QED

Theorem terminal_active_unique[local]:
  ALL_DISTINCT (fn_labels g) /\ active_inst g i t /\ active_inst g j t ==>
  i = j
Proof
  metis_tac[active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem dload_actual_copy_terminal_mode:
  o1_ctx_shape C /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  frame_reachable vs C cs PG G tn f i s /\
  dload_control_match q f g s t i [i] 0 /\ ir_supply_covers_fn q f /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks) /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [dst;off;sz] /\
  FDOM G SUBSET fn_pv P f /\
  dload_boundary_core (dyn_floor C vs) lo fs
    (set (fn_ir_vars f) DIFF {v | retpc_var f v}) Ws
    PG PH G H tn un s t cs ds /\
  (!v. v IN set (fn_ir_vars f) ==>
    (lookup_var v s = NONE <=> lookup_var v t = NONE)) /\
  in_revert_forward g t /\
  (!tb p q. lookup_block t.vs_current_bb g.fn_blocks = SOME tb /\
     same_after_assigns (REVERSE (TAKE t.vs_inst_idx tb.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  step_inst fuel Ct i t = OK t' ==>
  !jnext. active_inst g jnext (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
  dload_terminal_mode lo P vs C ds (step_prov PH H i t')
    (step_taint i t t' un) g jnext
    (t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `ctx_has_dalloca C ==>
   allocas_below_fmp (t' with vs_inst_idx := SUC t.vs_inst_idx)` by
    (strip_tac >> irule dload_terminal_step_below_fmp >>
     qexistsl [`Ct`,`fuel`,`i`,`t`] >> simp[] >>
     irule dload_boundary_allocas_below_fmp >> metis_tac[]) >>
  drule_all dload_actual_copy_terminal_entry >>
  disch_then (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  rpt strip_tac >>
  `jnext = HD mid` by
    (irule terminal_active_unique >>
     qexistsl [`g`,`t' with vs_inst_idx := SUC t.vs_inst_idx`] >>
     simp[fn_labels_def] >> metis_tac[]) >>
  gvs[] >>
  `t'.vs_current_bb = t.vs_current_bb` by
    (qpat_x_assum `step_inst _ _ i s = OK s'` kall_tac >>
     drule_at (Pat `step_inst`) external_copy_control_fields >> simp[]) >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME tb` by fs[] >>
  `get_instruction tb t.vs_inst_idx = SOME i` by
    (`active_inst g i t` by fs[dload_control_match_def] >>
     drule_all_then strip_assume_tac
       (SIMP_RULE (srw_ss()) [fn_labels_def] active_inst_block_lookup) >>
     gvs[]) >>
  `!po no. (LAST mid).inst_operands = [po;no] ==>
     DISJOINT (range_bytes (memory_range_of_operands
       (resolve_block_assigns (REVERSE (FRONT mid)) po)
       (resolve_block_assigns (REVERSE (FRONT mid)) no)
       (t' with vs_inst_idx := SUC t.vs_inst_idx))) (step_taint i t t' un).t_mem` by
    (match_mp_tac (Q.INST [`C` |-> `Ct`] dload_copy_slice_clean) >>
     simp[arithmeticTheory.ADD_COMM] >>
     rpt strip_tac >>
     qpat_assum `!tb p q. _ ==> eval_operand p t = eval_operand q t`
       (qspecl_then [`tb`,`p`,`q`] mp_tac) >> simp[]) >>
  rewrite_tac[dload_terminal_mode_def] >>
  qrefinel [`_`,`_`,`_`,`_`,`_`,`s' with vs_inst_idx := SUC s.vs_inst_idx`,
    `_`,`_`,`_`,`_`,`_`,`mid`,`_`,`_`,`0`] >>
  simp[EL] >>
  rpt (goal_assum (drule_at Any)) >> simp[] >>
  Cases_on `mid` >> gvs[]
QED

Theorem dload_terminal_mode_no_call:
  dload_terminal_mode lo P vs C ds H un g j t ==>
  j.inst_opcode <> INVOKE
Proof
  simp[dload_terminal_mode_def] >> rpt strip_tac >>
  drule_all dload_indexed_terminal_constructor_exclusions >> metis_tac[]
QED

Theorem dload_terminal_mode_no_return:
  dload_terminal_mode lo P vs C ds H un g j t ==>
  step_inst fuel Ct j t <> IntRet ret t'
Proof
  simp[dload_terminal_mode_def] >> rpt strip_tac >>
  drule_all dload_indexed_terminal_constructor_exclusions >> metis_tac[]
QED

Theorem dload_terminal_mode_no_block:
  dload_terminal_mode lo P vs C ds H un g j t /\
  is_terminator j.inst_opcode ==>
  step_inst fuel Ct j t <> OK t'
Proof
  simp[dload_terminal_mode_def] >> rpt strip_tac >>
  drule_all dload_indexed_terminal_constructor_exclusions >> strip_tac >>
  Cases_on `k+1 < LENGTH mid` >- metis_tac[] >>
  `k+1 = LENGTH mid` by decide_tac >> metis_tac[]
QED

(* One ASSIGN of a terminal slice keeps the closing REVERT's read range
   clean: it writes no memory, and the REVERT operands resolved back through
   the ASSIGNs still to run evaluate after it as they did before it. *)
Theorem dload_terminal_assign_revert_clean:
  (!po no. (LAST mid).inst_operands = [po; no] ==>
     DISJOINT (range_bytes (memory_range_of_operands
       (resolve_block_assigns (REVERSE (FRONT (DROP k mid))) po)
       (resolve_block_assigns (REVERSE (FRONT (DROP k mid))) no) t)) un.t_mem) /\
  step_inst fuel Ct (EL k mid) t = OK t' /\ (EL k mid).inst_opcode = ASSIGN /\
  k + 1 < LENGTH mid /\ EVERY (\i. i.inst_opcode = ASSIGN) (FRONT mid) /\
  TAKE (LENGTH mid) (DROP a bb.bb_instructions) = mid /\ MEM bb f.fn_blocks /\
  frame_reachable vs C cs PG G tn f i s /\ o1_ctx_shape C ==>
  !n po no. (LAST mid).inst_operands = [po; no] ==>
    DISJOINT (range_bytes (memory_range_of_operands
      (resolve_block_assigns (REVERSE (FRONT (DROP (k+1) mid))) po)
      (resolve_block_assigns (REVERSE (FRONT (DROP (k+1) mid))) no)
      (t' with vs_inst_idx := n))) (step_taint (EL k mid) t t' un).t_mem
Proof
  strip_tac >> `mid <> []` by (strip_tac >> fs[]) >>
  `DROP (k+1) mid <> []` by (simp[] >> decide_tac) >>
  `DROP k mid = EL k mid :: DROP (k+1) mid` by
    (irule (REWRITE_RULE [arithmeticTheory.ADD1] rich_listTheory.DROP_CONS_EL) >>
     decide_tac) >>
  (* Every remaining copy has the source instruction's well-formed shape. *)
  `EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
              LENGTH i.inst_operands = 1) (REVERSE (FRONT (DROP (k+1) mid)))` by
    (`MEM f C.ctx_functions` by (drule frame_reachable_raw_certificate >> simp[]) >>
     `fn_inst_wf f` by
       fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM, o1PassContractTheory.o1_fn_shape_def] >>
     `FRONT mid = TAKE (k+1) mid ++ FRONT (DROP (k+1) mid)` by
       (qspecl_then [`k+1`,`mid`] (mp_tac o AP_TERM ``FRONT:instruction list -> instruction list``)
          TAKE_DROP >> simp[rich_listTheory.FRONT_APPEND_NOT_NIL]) >>
     simp[rich_listTheory.EVERY_REVERSE, EVERY_MEM] >> qx_gen_tac `x` >> strip_tac >>
     `MEM x (FRONT mid)` by simp[MEM_APPEND] >>
     `x.inst_opcode = ASSIGN` by fs[EVERY_MEM] >>
     `MEM x mid` by metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL] >>
     `MEM x bb.bb_instructions` by
       metis_tac[rich_listTheory.MEM_DROP_IMP, rich_listTheory.MEM_TAKE] >>
     `inst_wf x` by
       (qpat_x_assum `fn_inst_wf f` mp_tac >> simp[venomWfTheory.fn_inst_wf_def] >>
        disch_then (qspecl_then [`bb`,`x`] mp_tac) >> simp[]) >>
     pop_assum mp_tac >> simp[venomWfTheory.inst_wf_def]) >>
  (* Peel off the executed ASSIGN at the back of the resolver's input. *)
  `!op. resolve_block_assigns (REVERSE (FRONT (DROP k mid))) op =
        resolve_block_assigns [EL k mid]
          (resolve_block_assigns (REVERSE (FRONT (DROP (k+1) mid))) op)` by
    (simp[FRONT_CONS_NOT_NIL, contextCodegenRelPropsTheory.resolve_block_assigns_copy_append]) >>
  qpat_assum `step_inst _ _ (EL k mid) t = OK t'` mp_tac >>
  simp[lowerDloadPtrOrdinaryTheory.assign_step_success] >> strip_tac >>
  `!op n. eval_operand op (t' with vs_inst_idx := n) =
        eval_operand (resolve_block_assigns [EL k mid] op) t` by
    (Cases >> simp[resolve_block_assigns_def, eval_operand_def, update_var_def,
                   lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
     IF_CASES_TAC >> simp[eval_operand_def, lookup_var_def]) >>
  `(step_taint (EL k mid) t t' un).t_mem = un.t_mem` by
    (simp[step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
          codegenRelTheory.source_memory_write_ranges_def, range_bytes_def,
          ptrDisciplineEmptyTaintTheory.new_site_bytes_unchanged, update_var_def]) >>
  rpt strip_tac >>
  qpat_x_assum `!po no. (LAST mid).inst_operands = [po;no] ==> DISJOINT _ un.t_mem`
    (qspecl_then [`po`,`no`] mp_tac) >>
  simp[memory_range_of_operands_def]
QED

Theorem dload_terminal_mode_next:
  o1_ctx_shape C /\ ALL_DISTINCT (fn_labels g) /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  dload_terminal_mode lo P vs C ds H un g j t /\
  step_inst fuel Ct j t = OK t' /\
  active_inst g jnext (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
  dload_terminal_mode lo P vs C ds (step_prov PH H j t')
    (step_taint j t t' un) g jnext
    (t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  simp[dload_terminal_mode_def] >> rpt strip_tac >>
  `k+1 < LENGTH mid` by
    (Cases_on `k+1 < LENGTH mid` >- simp[] >>
     `k+1 = LENGTH mid` by decide_tac >>
     drule_all dload_indexed_terminal_constructor_exclusions >> metis_tac[]) >>
  `(EL k mid).inst_opcode = ASSIGN` by
    (irule (cj 1 dload_terminal_slice_opcode) >> simp[] >> decide_tac) >>
  `ctx_has_dalloca C ==>
   allocas_below_fmp (t' with vs_inst_idx := SUC t.vs_inst_idx)` by
    (strip_tac >> irule dload_terminal_step_below_fmp >>
     qexistsl [`Ct`,`fuel`,`j`,`t`] >> gvs[]) >>
  gvs[] >> drule_all dload_terminal_assign_next >>
  disch_then (qspec_then `PH` mp_tac) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  `jnext = EL (k+1) mid` by
    (irule terminal_active_unique >>
     qexistsl [`g`,`t' with vs_inst_idx := SUC t.vs_inst_idx`] >>
     gvs[] >> metis_tac[]) >>
  gvs[] >>
  qrefinel [`_`,`_`,`_`,`_`,`_`,`s' with vs_inst_idx := SUC s.vs_inst_idx`,
    `_`,`_`,`_`,`_`,`mid`,`a`,`b`,`k+1`] >>
  simp[] >> rpt (goal_assum (drule_at Any)) >> simp[] >>
  rpt strip_tac >> drule_all_then irule dload_terminal_assign_revert_clean >>
  simp[]
QED
