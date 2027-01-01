(* Function replay through the local MemMerge phases. *)
Theory mmLocalPayloadExecutionProofs
Ancestors
  mmLocalZeroWindowProofs mmLocalSafeExecutionProofs
  mmLocalMem2MemProofs mmLocalReplayProofs mmLocalCaptureProofs
  mmLocalPayloadReplayProofs dftIndexedExec
  mmSupplyWfProofs mmSupplySsaProofs mmWfProofs mmDfgProofs mmLocalStructureProofs
  venomExecutionReplayProps venomTransformStructureProps venomInstProofs
  dftGasFromListTraceDefs mmTraceProofs mmScan mmCopy mmTransformSupply mmLocalPrefix
  venomInst venomWf cfgWf stateEquiv sorting list rich_list o1PassLift
Libs
  wordsLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Theorem mm_local_memzero_history_producer[local]:
  fn_inst_wf fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  is = bb.bb_instructions /\ dfg = dfg_build_function fn /\
  h <= n /\ n < LENGTH is /\
  LENGTH (H h).vs_call_ctx.cc_calldata < dimword (:256) /\
  (!q. h <= q /\ q < n ==>
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!v producer w.
    dfg_get_def dfg v = SOME producer /\
    producer.inst_opcode = CALLDATASIZE /\ lookup_var v (H h) = SOME w ==>
    w = n2w (LENGTH (H h).vs_call_ctx.cc_calldata)) ==>
  (!j. h <= j /\ j <= n ==>
    LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
  (!j dst v len. h <= j /\ j < n /\
    is_calldatasize_copy dfg (EL j is) /\
    (EL j is).inst_operands = [Lit dst; Var v; Lit len] ==>
    lookup_var v (H j) = SOME (n2w (LENGTH (H j).vs_call_ctx.cc_calldata)) /\
    LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
  ((wf_function fn /\ wf_ssa fn /\
    lookup_block (H n).vs_current_bb fn.fn_blocks = SOME bb /\
    (?entry es. fn_entry_state fn entry /\
      le_occ_prefix ctx fn entry es (EL n is) (H n))) ==>
    !dst v len. is_calldatasize_copy dfg (EL n is) /\
      (EL n is).inst_operands = [Lit dst; Var v; Lit len] ==>
      lookup_var v (H n) = SOME (n2w (LENGTH (H n).vs_call_ctx.cc_calldata)))
Proof
  strip_tac >>
  `!j. h <= j /\ j <= n ==>
    (H j).vs_call_ctx.cc_calldata = (H h).vs_call_ctx.cc_calldata /\
    (!v producer w.
      dfg_get_def (dfg_build_function fn) v = SOME producer /\
      producer.inst_opcode = CALLDATASIZE /\ lookup_var v (H j) = SOME w ==>
      w = n2w (LENGTH (H j).vs_call_ctx.cc_calldata))` by
    (rpt gen_tac >> strip_tac >>
     irule venomExecutionReplayPropsTheory.cds_history_value >> metis_tac[]) >>
  conj_tac >- metis_tac[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
  `j <= n` by decide_tac >>
  `LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)` by metis_tac[] >>
  simp[] >>
  `?u. step_inst fuel ctx (EL j is) (H j) = OK u` by metis_tac[] >>
  `(EL j is).inst_opcode = CALLDATACOPY /\
   ?producer. dfg_get_def dfg v = SOME producer /\
              producer.inst_opcode = CALLDATASIZE` by
    (gvs[is_calldatasize_copy_def, operand_var_def,
         operand_lit_val_def, AllCaseEqs()] >>
     Cases_on `dfg_get_def (dfg_build_function fn) v` >> gvs[]) >>
  `?w. lookup_var v (H j) = SOME w` by
    (Cases_on `lookup_var v (H j)` >> simp[] >>
     qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     asm_simp_tac (srw_ss())
       [venomExecSemanticsTheory.step_inst_def,
        venomExecSemanticsTheory.step_inst_base_opcode_eqs,
        venomStateTheory.eval_operand_def, AllCaseEqs()]) >>
  metis_tac[]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `(EL n is).inst_opcode = CALLDATACOPY /\
   ?producer. dfg_get_def dfg v = SOME producer /\
              producer.inst_opcode = CALLDATASIZE` by
    (gvs[is_calldatasize_copy_def, operand_var_def,
         operand_lit_val_def, AllCaseEqs()] >>
     Cases_on `dfg_get_def (dfg_build_function fn) v` >> gvs[]) >>
  `def_available_at fn bb (SOME (EL n is)) v` by
    (fs[wf_ssa_def, def_dominates_uses_def] >>
     `MEM (EL n is) bb.bb_instructions` by metis_tac[EL_MEM] >>
     qpat_assum `!bb inst. MEM bb _ /\ MEM inst _ ==> _`
       (qspecl_then [`bb`,`EL n is`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     asm_rewrite_tac[] >> simp[] >>
     disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  `?w. lookup_var v (H n) = SOME w` by
    (irule loadElimSitesTheory.le_occ_available_value >> metis_tac[]) >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Theorem mm_local_zero_trace_history_producer[local]:
  fn_inst_wf fn0 /\ ssa_form fn0 /\
  lookup_block s.vs_current_bb fn0.fn_blocks = SOME bb /\
  is = bb.bb_instructions /\ dfg = dfg_build_function fn0 /\
  h = phi_prefix_length is /\
  EVERY (\((p,d',id),f,i,t). p = [] ==>
    LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
    (fn_inst_wf f /\ ssa_form f ==>
      !v producer w.
        dfg_get_def (dfg_build_function f) v = SOME producer /\
        producer.inst_opcode = CALLDATASIZE /\ lookup_var v t = SOME w ==>
        w = n2w (LENGTH t.vs_call_ctx.cc_calldata)))
    (trace_blocks [] d (SUC fuel) ctx fn0 s) ==>
  !sp n H. eval_phis s is = OK sp /\
    h <= n /\ n < LENGTH is /\ H h = sp with vs_inst_idx := h /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==> static_mem_ok eom ctx fn0 (EL q is) (H q)) /\
    (is_terminator (EL n is).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb (sp with vs_inst_idx := h) =
      dft_exec_suffix fuel ctx [EL n is] (H n) ==>
    (!j. h <= j /\ j <= n ==>
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
    ((wf_function fn0 /\ wf_ssa fn0 /\
      lookup_block (H n).vs_current_bb fn0.fn_blocks = SOME bb /\
      (?entry es. fn_entry_state fn0 entry /\
      le_occ_prefix ctx fn0 entry es (EL n is) (H n))) ==>
      !dst v len. is_calldatasize_copy dfg (EL n is) /\
        (EL n is).inst_operands = [Lit dst; Var v; Lit len] ==>
        lookup_var v (H n) = SOME (n2w (LENGTH (H n).vs_call_ctx.cc_calldata))) /\
    (!j dst v len. h <= j /\ j < n /\
      is_calldatasize_copy dfg (EL j is) /\
      (EL j is).inst_operands = [Lit dst; Var v; Lit len] ==>
      lookup_var v (H j) = SOME (n2w (LENGTH (H j).vs_call_ctx.cc_calldata)) /\
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM bb fn0.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `h < LENGTH is` by decide_tac >>
  `eval_phis s bb.bb_instructions = OK sp` by metis_tac[] >>
  mp_tac (Q.INST [`p` |-> `[]`, `fn` |-> `fn0`]
    dftGasFromListTraceDefsTheory.trace_blocks_enter) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn th =>
    qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ _ _)`
      (mp_tac o REWRITE_RULE [th])) >>
  simp[EVERY_APPEND] >> strip_tac >>
  `get_instruction bb
     (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_inst_idx = SOME (EL h is)` by
    (gvs[venomInstTheory.get_instruction_def]) >>
  drule dftGasFromListTraceDefsTheory.trace_block_visit >>
  disch_then (fn th =>
    qpat_x_assum `EVERY _ (trace_block _ _ _ _ _ _ _)`
      (mp_tac o REWRITE_RULE [th])) >>
  simp[EVERY_APPEND] >> strip_tac >>
  `LENGTH (H h).vs_call_ctx.cc_calldata < dimword (:256) /\
   (!v producer w.
     dfg_get_def dfg v = SOME producer /\
     producer.inst_opcode = CALLDATASIZE /\ lookup_var v (H h) = SOME w ==>
     w = n2w (LENGTH (H h).vs_call_ctx.cc_calldata))` by
    (gvs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn0`] mm_local_memzero_history_producer) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> simp[]
QED

Theorem mm_local_root_trace_label[local]:
  !s. s.vs_current_bb = lbl ==>
    EVERY (\((p,d',id),f,i,t). p = [] ==> t.vs_current_bb = lbl)
      (trace_block [] d fuel ctx fn bb s)
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (PURE_ONCE_REWRITE_TAC [cj 2 trace_defs] >>
      asm_rewrite_tac[] >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `reachability_closed (\ctx fn inst s. T) ctx` by
    simp[contextCodegenRelTheory.reachability_closed_def,
         contextCodegenRelTheory.fn_entry_inv_def] >>
  mp_tac (Q.INST [`Inv` |-> `\ctx fn i s. T`,
    `P` |-> `\f i (t:venom_state). t.vs_current_bb = lbl`]
    venomExecutionReplayPropsTheory.trace_visit_root_every) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn th => REWRITE_TAC [BETA_RULE th]) >> simp[] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  rename1 `step_inst fuel ctx inst s = OK u` >>
  `u.vs_current_bb = lbl` by metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by gvs[venomInstTheory.get_instruction_def] >>
  simp[] >> disch_then irule >> simp[]
QED

Theorem mm_local_zero_unvisited_trace[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp /\
  s.vs_current_bb NOTIN L /\
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_blocks [] d (SUC fuel) ctx fn s) ==>
  EVERY (\((p,d',id),f,i,t). p = [] ==> static_mem_ok eom ctx f i t)
    (trace_block [] (SUC d) fuel ctx fn bb
      (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
Proof
  strip_tac >>
  drule_all trace_blocks_enter >>
  disch_then (fn th =>
    qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ _ _)`
      (mp_tac o REWRITE_RULE [th])) >>
  simp[EVERY_APPEND] >> strip_tac >>
  qspec_then `sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` mp_tac
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `d` |-> `SUC d`] mm_local_root_trace_label) >>
  impl_tac >- (simp[] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  fs[EVERY_MEM, pairTheory.FORALL_PROD, mm_mem_ok_def] >>
  metis_tac[]
QED

Theorem mm_local_zero_keeps_cds[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  transform_block_memzero_supply dfg supply bb = (bb',supply') /\
  MEM c bb.bb_instructions /\ c.inst_opcode = CALLDATASIZE ==>
  MEM c bb'.bb_instructions
Proof
  strip_tac >>
  `!g. MEM g (scan_block_memzero dfg bb).mz_flushed ==> ~MEM c.inst_id g.cg_inst_ids` by
    (rpt strip_tac >>
     `MEM c.inst_id (mm_local_group_ids (scan_block_memzero dfg bb).mz_flushed)` by
       (simp[mm_local_group_ids_def, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
     mp_tac (MATCH_MP PERM_MEM_EQ
       (Q.INST [`dfg` |-> `dfg`, `bb` |-> `bb`] mm_zero_scan_group_ids)) >>
     disch_then (qspec_then `c.inst_id` mp_tac) >>
     simp[MEM_MAP, MEM_FILTER] >>
     qx_gen_tac `other` >> strip_tac >>
     Cases_on `MEM other bb.bb_instructions` >> simp[] >>
     `other = c` by
       (irule (BETA_RULE (Q.ISPEC `\i:instruction. i.inst_id`
          mmWfProofsTheory.all_distinct_map_inv)) >>
        conj_tac >- metis_tac[] >> qexists_tac `bb.bb_instructions` >> simp[]) >>
     asm_rewrite_tac[is_zero_store_def, is_calldatasize_copy_def] >> simp[]) >>
  Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
  rename1 `memzero_group_edits _ = (ns,rs)` >>
  drule_all mm_memzero_group_edits_avoids >> strip_tac >>
  qpat_x_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
  simp[transform_block_memzero_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  drule mm_local_flat_map_supply_member >>
  disch_then (qspec_then `c` mp_tac) >>
  simp[apply_memzero_inst_supply_def]
QED

Theorem mm_local_zero_write_preserved[local]:
  wf_function fn0 /\ ssa_form fn0 /\ ssa_form fn' /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  transform_block_memzero_supply (dfg_build_function fn0) supply
    (EL index fn0.fn_blocks) = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  mm_zero_write fn0 i ==>
  mm_zero_write fn' i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`k` |-> `0`, `bb` |-> `EL index fn0.fn_blocks`,
    `sk` |-> `supply`] mm_local_prefix_dfg_frame) >>
  simp[NoAsms, mm_local_prefix_zero] >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  irule mm_zero_write_preserved >>
  asm_rewrite_tac[] >> qexists_tac `fn0` >> asm_rewrite_tac[] >>
  qx_gen_tac `c` >> strip_tac >>
  `LUPDATE (EL index fn0.fn_blocks) index fn0.fn_blocks = fn0.fn_blocks` by
    simp[LUPDATE_SAME] >>
  `MEM c (EL index fn0.fn_blocks).bb_instructions \/ MEM c rest` by
    (qpat_assum `!cc. PERM _ _` (qspec_then `EL index fn0.fn_blocks`
       (qspec_then `c` mp_tac o MATCH_MP PERM_MEM_EQ)) >>
     fs[fn_insts_def]) >>
  qpat_assum `!cc. PERM _ _` (qspec_then `bb'` (mp_tac o MATCH_MP PERM_MEM_EQ)) >>
  disch_then (qspec_then `c` (fn th => pure_rewrite_tac[th, MEM_APPEND])) >>
  Cases_on `MEM c rest` >> simp[] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions)` by
    metis_tac[EL_MEM, wf_function_def, venomFnInstsProofsTheory.fn_inst_ids_block_distinct] >>
  metis_tac[mm_local_zero_keeps_cds]
QED

Theorem mm_root_trace_mem_ok_mono:
  L SUBSET L' /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t) visits ==>
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L' eom ctx f i t) visits
Proof
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[mm_mem_ok_mono]
QED

Theorem mm_local_zero_function_correct:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  (EL index fn0.fn_blocks).bb_label NOTIN L /\
  transform_block_memzero_supply (dfg_build_function fn0) supply
    (EL index fn0.fn_blocks) = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn0 s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx fn0 s) /\
  ~(?err. run_function fuel ctx fn0 s = Error err) ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
    (run_function fuel ctx fn0 s) (run_function fuel ctx fn' s) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==>
      mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
    (trace_function fuel ctx fn' s)
Proof
  strip_tac >>
  qabbrev_tac `excluded = {v | ~MEM v supply.irs_used_vars}` >>
  qabbrev_tac `R = \a b. state_equiv excluded
    (a with vs_inst_idx := 0) (b with vs_inst_idx := 0)` >>
  qabbrev_tac `P = \((p,d,id),f,i,t):list_visit.
    p = [] ==>
      mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t` >>
  qabbrev_tac `Q = \((p,d,id),f,i,t):list_visit. p = [] ==>
    mm_mem_ok L eom ctx f i t /\
    LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
    (fn_inst_wf f /\ ssa_form f ==>
      !v producer w.
        dfg_get_def (dfg_build_function f) v = SOME producer /\
        producer.inst_opcode = CALLDATASIZE /\ lookup_var v t = SOME w ==>
        w = n2w (LENGTH t.vs_call_ctx.cc_calldata))` >>
  `EVERY Q (trace_function fuel ctx fn0 s)` by
    (fs[Abbr `Q`, EVERY_MEM, pairTheory.FORALL_PROD] >>
     rpt strip_tac >> gvs[] >>
     drule_all venomExecutionReplayPropsTheory.cds_trace >> strip_tac >> simp[] >> metis_tac[]) >>
  `wf_ssa fn' /\ fn_entry_label fn' = fn_entry_label fn0` by
    (mp_tac (Q.INST [`k` |-> `0`, `bb` |-> `EL index fn0.fn_blocks`,
       `phase_dfg` |-> `dfg_build_function fn0`,
       `sk` |-> `supply`, `sk'` |-> `supply'`] mm_local_phase_structure) >>
     simp[mm_local_prefix_zero, mm_local_phase_def, mm_local_prefix_dfg_def,
          mm_local_prefix_state_def, LUPDATE_SAME] >>
     metis_tac[mm_dfg_build_matches, wf_ssa_def]) >>
  `bb'.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mmSupplyWfProofsTheory.transform_block_memzero_supply_label] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn0.fn_blocks)` by
    fs[wf_function_def, venomInstTheory.fn_labels_def] >>
  `!lbl. lookup_block lbl fn'.fn_blocks =
    if lbl = bb'.bb_label then SOME bb' else lookup_block lbl fn0.fn_blocks` by
    (gen_tac >>
     qspecl_then [`fn0.fn_blocks`,`index`,`bb'`,`lbl`] mp_tac
       venomTransformStructurePropsTheory.lookup_block_lupdate >> simp[]) >>
  `!n d a b. R a b /\ EVERY Q (trace_blocks [] d n ctx fn0 a) /\
    ~(?err. run_blocks n ctx fn0 a = Error err) ==>
    lift_result R (execution_equiv excluded) revert_equiv
      (run_blocks n ctx fn0 a) (run_blocks n ctx fn' b) /\
    EVERY P (trace_blocks [] d n ctx fn' b)` by
    (mp_tac (PURE_REWRITE_RULE [boolTheory.NOT_CLAUSES, boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] (Q.INST [`G` |-> `T`, `fn` |-> `fn0`, `Rt` |-> `execution_equiv excluded`,
       `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.blocks_pair)) >>
     (impl_tac >- (conj_tac
     >- (simp[Abbr `R`, state_equiv_def, execution_equiv_def,
           stateFrameTheory.execution_frame_def, venomStateTheory.lookup_var_def]) >>
     map_every qx_gen_tac [`fuel1`,`d`,`a`,`b`,`bb`] >> strip_tac >>
     `a.vs_current_bb = b.vs_current_bb` by
       fs[Abbr `R`, state_equiv_def] >>
     `MEM bb fn0.fn_blocks /\ bb.bb_label = a.vs_current_bb` by
       metis_tac[venomExecProofsTheory.lookup_block_MEM,
         venomExecProofsTheory.lookup_block_label] >>
     `!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
       v NOTIN excluded` by
       (simp[Abbr `excluded`] >> metis_tac[venomTransformStructurePropsTheory.supply_operand]) >>
     `EVERY (\((p,d',id),f,i,t). p=[] ==> mm_mem_ok L eom ctx f i t)
       (trace_blocks [] d (SUC fuel1) ctx fn0 a)` by
       (fs[Abbr `Q`, EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
     Cases_on `a.vs_current_bb = bb'.bb_label`
     >- (`lookup_block a.vs_current_bb fn0.fn_blocks =
            SOME (EL index fn0.fn_blocks)` by
           (irule venomExecProofsTheory.MEM_lookup_block >>
            simp[EL_MEM] >> metis_tac[]) >>
         `bb = EL index fn0.fn_blocks` by metis_tac[optionTheory.SOME_11] >>
         `b.vs_current_bb = bb'.bb_label` by metis_tac[] >>
         qexists_tac `bb'` >> conj_tac >- simp[] >>
         `!sp. eval_phis a bb.bb_instructions = OK sp ==>
           EVERY (\((p,d',id),f,i,t). p = [] ==> static_mem_ok eom ctx f i t)
             (trace_block [] (SUC d) fuel1 ctx fn0 bb
               (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))` by
           (rpt strip_tac >> irule mm_local_zero_unvisited_trace >>
            qexists_tac `L` >> asm_rewrite_tac[] >> metis_tac[]) >>
         `EVERY (\((p,d',id),f,i,t). p = [] ==>
           LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
           (fn_inst_wf f /\ ssa_form f ==>
             !v producer w. dfg_get_def (dfg_build_function f) v = SOME producer /\
               producer.inst_opcode = CALLDATASIZE /\ lookup_var v t = SOME w ==>
               w = n2w (LENGTH t.vs_call_ctx.cc_calldata)))
           (trace_blocks [] d (SUC fuel1) ctx fn0 a)` by
           (fs[Abbr `Q`, EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
         mp_tac (Q.INST [`s` |-> `a`, `fuel` |-> `fuel1`,
           `is` |-> `bb.bb_instructions`, `dfg` |-> `dfg_build_function fn0`,
           `h` |-> `phi_prefix_length bb.bb_instructions`]
           mm_local_zero_trace_history_producer) >>
         (impl_tac >- (fs[wf_ssa_def] >> simp[])) >>
         strip_tac >>
         mp_tac (Q.INST [`s` |-> `a`, `t0` |-> `b`, `fuel` |-> `fuel1`,
           `dfg` |-> `dfg_build_function fn0`, `is` |-> `bb.bb_instructions`,
           `gs` |-> `(scan_block_memzero (dfg_build_function fn0) bb).mz_flushed`,
           `L` |-> `L`, `h` |-> `phi_prefix_length bb.bb_instructions`]
           mm_local_zero_run_block_pair) >>
         (impl_tac >- (asm_rewrite_tac[] >>
           fs[Abbr `R`, Abbr `excluded`] >>
           rpt gen_tac >> strip_tac >>
           qpat_x_assum `bb = EL index fn0.fn_blocks` SUBST_ALL_TAC >>
           qpat_x_assum `!sp n H. eval_phis a _ = OK sp /\ _ ==> _`
             (qspecl_then [`sp`,`n`,`H`] mp_tac) >>
           impl_tac >- asm_rewrite_tac[] >>
           strip_tac >> asm_rewrite_tac[])) >>
         simp[Abbr `R`, Abbr `P`] >> strip_tac >>
         irule passSimulationProofsTheory.lift_result_mono_proof >>
         qexistsl [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
           `\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`,
           `execution_equiv excluded`] >>
         simp[revert_equiv_def]) >>
     `b.vs_current_bb <> bb'.bb_label` by metis_tac[] >>
     `lookup_block b.vs_current_bb fn'.fn_blocks = SOME bb` by
       (qpat_assum `!lbl. lookup_block lbl fn'.fn_blocks = _`
          (qspec_then `b.vs_current_bb` mp_tac) >> simp[] >> metis_tac[]) >>
     qexists_tac `bb` >> simp[] >>
     `EVERY P (trace_blocks [] d (SUC fuel1) ctx fn0 a)` by
       (simp[NoAsms, Abbr `P`] >> irule mm_root_trace_mem_ok_mono >>
        qexists_tac `L` >> asm_rewrite_tac[] >> simp[pred_setTheory.SUBSET_DEF]) >>
     `!i. mm_zero_write fn0 i ==> mm_zero_write fn' i` by
       (rpt strip_tac >> mp_tac mm_local_zero_write_preserved >>
        fs[wf_ssa_def]) >>
     mp_tac (Q.INST [`s` |-> `a`, `t` |-> `b`, `fuel` |-> `fuel1`, `fn` |-> `fn0`,
       `L` |-> `(EL index fn0.fn_blocks).bb_label INSERT L`]
       venomExecutionReplayPropsTheory.same_run_block_correct) >>
     (impl_tac >- (asm_rewrite_tac[] >> fs[Abbr `R`, Abbr `P`] >> metis_tac[])) >>
     simp[Abbr `R`, Abbr `P`])) >> simp[]) >>
  mp_tac (PURE_REWRITE_RULE [boolTheory.NOT_CLAUSES, boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] (Q.INST [`G` |-> `T`, `R0` |-> `R`, `fn` |-> `fn0`, `Rt` |-> `execution_equiv excluded`,
    `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.function_pair)) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    simp[Abbr `R`, state_equiv_def, execution_equiv_def,
      stateFrameTheory.execution_frame_def, venomStateTheory.lookup_var_def])) >>
  disch_then (qspecl_then [`fuel`,`s`,`s`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    simp[Abbr `R`, state_equiv_def, execution_equiv_def])) >>
  simp[Abbr `P`] >> metis_tac[venomExecutionReplayPropsTheory.function_forget_vars]
QED

Theorem mm_local_mode_function_correct:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] = SOME mode /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  fn_entry_state fn s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx fn s) /\
  ~(?err. run_function fuel ctx fn s = Error err) ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
    (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
  EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx fn' s)
Proof
  strip_tac >>
  `k <= 4` by decide_tac >>
  `fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn sk fn /\ fn_entry_label fn = fn_entry_label fn0` by
    metis_tac[mm_local_prefix_structure] >>
  `mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk')` by
    (qpat_assum `EL _ _ = SOME _` (fn eq => simp[NoAsms, eq, mm_local_phase_def]) >>
     first_assum ACCEPT_TAC) >>
  `fn_entry_label fn' = fn_entry_label fn0` by
    metis_tac[mm_local_phase_structure] >>
  `MEM (SOME mode) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])` by
    (`k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
  qabbrev_tac `is = bb.bb_instructions` >>
  qabbrev_tac `gs = (scan_block phase_dfg mode bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups is gs` >>
  qabbrev_tac `deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
    ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)}` >>
  qabbrev_tac `excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted}` >>
  qabbrev_tac `h = phi_prefix_length is` >>
  qabbrev_tac `R = \a b. state_equiv excluded
    (a with vs_inst_idx := 0) (b with vs_inst_idx := 0)` >>
  qabbrev_tac `P = \((p,d,id),f,i,t):list_visit.
    p = [] ==> mm_mem_ok L eom ctx f i t` >>
  mp_tac (Q.INST [`cc` |-> `bb'`] mm_local_copy_execution_chunks) >>
  (impl_tac >- simp[Abbr `is`, Abbr `gs`, Abbr `rs`, Abbr `deleted`, Abbr `excluded`]) >>
  disch_then (qx_choose_then `ns` (qx_choose_then `chunk` strip_assume_tac)) >>
  `!i. mm_zero_write fn i ==> mm_zero_write fn' i` by
    (rpt strip_tac >>
     qpat_assum `fn = _` (fn th => qpat_assum `mm_zero_write fn i`
       (assume_tac o REWRITE_RULE [th])) >>
     mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
       mm_local_copy_zero_write) >>
     simp[Abbr `is`, Abbr `gs`, Abbr `rs`]) >>
  `EVERY (\i. i.inst_opcode = PHI ==>
    !v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) bb.bb_instructions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `chunk i = [i]` by
       (mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
          mm_local_copy_chunk_other_opcode) >>
        (impl_tac >- (simp[Abbr `is`, Abbr `gs`, Abbr `rs`] >>
          Cases_on `mode` >> simp[mode_copy_opcode_def, mode_load_opcode_def])) >>
        simp[]) >>
     qpat_assum `!i v. _ /\ chunk i = [i] /\ _ ==> _` (qspecl_then [`i`,`v`] mp_tac) >>
     simp[Abbr `is`]) >>
  `!cb i v. MEM cb fn0.fn_blocks /\ cb.bb_label <> bb.bb_label /\
    MEM i cb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded` by
    (rpt gen_tac >> strip_tac >>
     `MEM v supply.irs_used_vars` by
       metis_tac[venomTransformStructurePropsTheory.supply_operand] >>
     `MEM v sk.irs_used_vars` by metis_tac[mm_local_prefix_used_vars_mono] >>
     `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
       metis_tac[mm_local_prefix_wf_last, wf_ssa_def] >>
     `~MEM i (EL index fn0.fn_blocks).bb_instructions` by
       (strip_tac >>
        mp_tac (Q.INST [`fn` |-> `fn0`, `a` |-> `cb`,
           `b` |-> `EL index fn0.fn_blocks`, `inst` |-> `i`]
          venomWfPropsTheory.wf_function_instruction_block) >>
        simp[EL_MEM] >> metis_tac[]) >>
     `MEM i (fn_insts fn0) /\ MEM v (venomInst$inst_uses i)` by
       metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,
         venomWfPropsTheory.operand_var_in_inst_uses] >>
     mp_tac (Q.INST [`cc` |-> `bb'`, `t` |-> `sk'`]
       mm_local_mode_demands_exclude_deleted) >>
     (impl_tac >- simp[Abbr `is`, Abbr `deleted`]) >> strip_tac >>
     `v NOTIN deleted` by
       (qpat_assum `!u v. MEM u (fn_insts _) /\ _ /\ _ ==> _`
         (qspecl_then [`i`,`v`] mp_tac) >> simp[]) >>
     simp[Abbr `excluded`]) >>
  `MEM bb fn.fn_blocks` by
    (simp[MEM_EL] >> qexists `index` >> simp[EL_LUPDATE]) >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) is)` by
    (simp[Abbr `is`] >> metis_tac[mm_local_prefix_wf_id_distinct]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP h is)` by
    (simp[Abbr `h`,Abbr `is`] >>
     irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >>
     qpat_x_assum `bb_well_formed bb` mp_tac >>
     pure_rewrite_tac[bb_well_formed_def] >> strip_tac >>
     first_assum MATCH_ACCEPT_TAC) >>
  `FLAT (MAP chunk (TAKE h is)) = TAKE h is` by
    (mp_tac (Q.INST [`chunk` |-> `chunk:instruction -> instruction list`]
       mm_local_copy_chunk_phi_prefix) >>
     simp[Abbr `h`, Abbr `is`, Abbr `gs`, Abbr `rs`]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP chunk (DROP h is)))` by
    (simp[EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qx_gen_tac `i` >> qx_gen_tac `q` >> rpt strip_tac >>
     `MEM q is` by (drule MEM_DROP_IMP >> simp[]) >>
     qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `q` (fn imp =>
       qpat_assum `MEM q is` (qx_choose_then `es` (qx_choose_then `es'` strip_assume_tac)
         o MATCH_MP imp))) >>
     `i = q` by
       (qspecl_then [`mode`, `ns`, `rs`, `es`, `q`, `chunk q`, `es'`, `i`] mp_tac
          apply_groups_inst_supply_phi_origin >> simp[]) >>
     qpat_x_assum `i = q` SUBST_ALL_TAC >>
     qpat_assum `EVERY _ (DROP h is)` (qspec_then `q` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  `bb'.bb_instructions = TAKE h is ++ FLAT (MAP chunk (DROP h is))` by
    (`FLAT (MAP chunk (TAKE h is ++ DROP h is)) = bb'.bb_instructions` by
       (pure_rewrite_tac[TAKE_DROP] >> simp[]) >>
     qpat_x_assum `FLAT (MAP chunk (_ ++ _)) = _`
       (mp_tac o REWRITE_RULE [MAP_APPEND, FLAT_APPEND]) >> simp[]) >>
  `phi_prefix_length bb'.bb_instructions = h /\
    (!z. eval_phis z bb'.bb_instructions = eval_phis z bb.bb_instructions)` by
    (`EVERY (\i. i.inst_opcode = PHI) (TAKE h is)` by
       simp[Abbr `h`, analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
     `phi_prefix_length (TAKE h is) = h` by
       (mp_tac (Q.SPECL [`TAKE h is`, `DROP h is`]
          dftIndexedExecTheory.dft_phi_prefix_append) >>
        simp[TAKE_DROP, Abbr `h`]) >>
     conj_tac >- simp[dftIndexedExecTheory.dft_phi_prefix_append] >>
     gen_tac >>
     qpat_assum `bb'.bb_instructions = TAKE h is ++ _` (fn th => REWRITE_TAC [th]) >>
     qspecl_then [`TAKE h is`, `DROP h is`, `z`] mp_tac
       dftIndexedExecTheory.dft_eval_phis_append >>
     pure_rewrite_tac[TAKE_DROP] >>
     fs[dftIndexedExecTheory.dft_eval_phis_append, Abbr `is`]) >>
  qpat_x_assum `bb'.bb_instructions = TAKE h is ++ _` kall_tac >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_wf_last,wf_ssa_def] >>
  `bb'.bb_label = bb.bb_label` by
    metis_tac[mmSupplyWfProofsTheory.transform_block_mode_supply_label] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn0.fn_blocks)` by
    fs[wf_function_def,venomInstTheory.fn_labels_def] >>
  `!lbl. lookup_block lbl fn.fn_blocks =
    if lbl = bb.bb_label then SOME bb else lookup_block lbl fn0.fn_blocks` by
    (gen_tac >> qspecl_then [`fn0.fn_blocks`,`index`,`bb`,`lbl`] mp_tac
       venomTransformStructurePropsTheory.lookup_block_lupdate >> simp[]) >>
  `!lbl. lookup_block lbl fn'.fn_blocks =
    if lbl = bb.bb_label then SOME bb' else lookup_block lbl fn0.fn_blocks` by
    (gen_tac >> qspecl_then [`fn0.fn_blocks`,`index`,`bb'`,`lbl`] mp_tac
       venomTransformStructurePropsTheory.lookup_block_lupdate >> simp[]) >>
  `!n d a b. R a b /\ EVERY P (trace_blocks [] d n ctx fn a) /\
    ~(?err. run_blocks n ctx fn a = Error err) ==>
    lift_result R (execution_equiv excluded) revert_equiv
      (run_blocks n ctx fn a) (run_blocks n ctx fn' b) /\
    EVERY P (trace_blocks [] d n ctx fn' b)` suffices_by
  (strip_tac >> mp_tac (PURE_REWRITE_RULE [boolTheory.NOT_CLAUSES, boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] (Q.INST [`G` |-> `T`, `R0` |-> `R`, `Q` |-> `P`,`Rt` |-> `execution_equiv excluded`,
    `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.function_pair)) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    simp[Abbr `R`,state_equiv_def,execution_equiv_def,
      stateFrameTheory.execution_frame_def,venomStateTheory.lookup_var_def])) >>
  disch_then (qspecl_then [`fuel`,`s`,`s`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >>
    simp[Abbr `R`,state_equiv_def,execution_equiv_def])) >>
  simp[Abbr `P`] >> metis_tac[venomExecutionReplayPropsTheory.function_forget_vars]) >>
    (mp_tac (PURE_REWRITE_RULE [boolTheory.NOT_CLAUSES, boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] (Q.INST [`G` |-> `T`, `Q` |-> `P`, `Rt` |-> `execution_equiv excluded`,
       `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.blocks_pair)) >>
     (impl_tac >- (conj_tac
     >- simp[Abbr `R`,state_equiv_def,execution_equiv_def,
          stateFrameTheory.execution_frame_def,venomStateTheory.lookup_var_def] >>
     map_every qx_gen_tac [`fuel1`,`d`,`a`,`b`,`cb`] >> strip_tac >>
     `a.vs_current_bb = b.vs_current_bb` by fs[Abbr `R`,state_equiv_def] >>
     `a.vs_current_bb = cb.bb_label` by
       metis_tac[venomExecProofsTheory.lookup_block_label] >>
     Cases_on `a.vs_current_bb <> bb.bb_label`
     >- (     `b.vs_current_bb <> bb.bb_label` by metis_tac[] >>
     `lookup_block a.vs_current_bb fn0.fn_blocks = SOME cb` by
       (qpat_x_assum `lookup_block a.vs_current_bb fn.fn_blocks = SOME cb` mp_tac >> simp[]) >>
     `MEM cb fn0.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
     `lookup_block b.vs_current_bb fn'.fn_blocks = SOME cb` by
       (qpat_assum `!lbl. lookup_block lbl fn'.fn_blocks = _`
         (qspec_then `b.vs_current_bb` mp_tac) >> simp[] >> metis_tac[]) >>
     qexists_tac `cb` >> simp[] >>
     mp_tac (Q.INST [`s` |-> `a`,`t` |-> `b`,`fuel` |-> `fuel1`,`bb` |-> `cb`, `L` |-> `L`]
       venomExecutionReplayPropsTheory.same_run_block_correct) >>
     (impl_tac >- (asm_rewrite_tac[] >> fs[Abbr `R`,Abbr `P`] >> metis_tac[])) >>
     simp[Abbr `R`,Abbr `P`]) >>
     `a.vs_current_bb = bb.bb_label` by fs[] >>
     `lookup_block a.vs_current_bb fn.fn_blocks = SOME bb` by
           (qpat_assum `!lbl. lookup_block lbl fn.fn_blocks = _`
             (fn th => pure_rewrite_tac[SPEC ``a.vs_current_bb`` th]) >>
            asm_rewrite_tac[]) >>
         `cb = bb` by metis_tac[optionTheory.SOME_11] >>
         qpat_x_assum `cb = bb` SUBST_ALL_TAC >>
         `b.vs_current_bb = bb.bb_label` by metis_tac[] >>
         qexists_tac `bb'` >> conj_tac
         >- (qpat_assum `!lbl. lookup_block lbl fn'.fn_blocks = _`
               (fn th => pure_rewrite_tac[SPEC ``b.vs_current_bb`` th]) >>
             qpat_assum `b.vs_current_bb = bb.bb_label`
               (fn th => rewrite_tac[th])) >>
         mp_tac (Q.INST [`s` |-> `a`, `t` |-> `b`, `fuel` |-> `fuel1`,
           `d` |-> `SUC d`, `Rt` |-> `execution_equiv excluded`,
           `Ra` |-> `revert_equiv`] venomExecutionReplayPropsTheory.run_block_pair) >>
         (impl_tac >- (conj_tac >- first_assum MATCH_ACCEPT_TAC >>
           qx_gen_tac `sp` >> strip_tac >>
           `?tp. eval_phis b bb.bb_instructions = OK tp /\
             state_equiv excluded (sp with vs_inst_idx := h) (tp with vs_inst_idx := h)` by
             (irule venomExecutionReplayPropsTheory.phi_entry_pair >> fs[Abbr `R`] >> metis_tac[]) >>
           qexists_tac `tp` >> conj_tac >- metis_tac[] >>
           `sp.vs_current_bb = bb.bb_label` by
             metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
           `EVERY (\((p,d',id),f,i,t). p=[] ==> mm_mem_ok L eom ctx f i t)
             (trace_block [] (SUC d) fuel1 ctx fn bb (sp with vs_inst_idx := h))` by
             (mp_tac (Q.INST [`p` |-> `[]`,`s` |-> `a`,`fuel` |-> `fuel1`]
               dftGasFromListTraceDefsTheory.trace_blocks_enter) >>
              (impl_tac >- asm_rewrite_tac[]) >>
              disch_then (fn th =>
                qpat_x_assum `EVERY P (trace_blocks _ _ _ _ _ _)`
                  (mp_tac o REWRITE_RULE [th])) >>
              simp[Abbr `P`,Abbr `h`,Abbr `is`,EVERY_APPEND]) >>
           `~(?err. exec_block fuel1 ctx bb (sp with vs_inst_idx := h) = Error err)` by
             (qpat_x_assum `~(?err. run_block fuel1 ctx bb a = Error err)` mp_tac >>
              simp[venomExecSemanticsTheory.run_block_def,Abbr `h`,Abbr `is`]) >>
           Cases_on `mode = Mem2Mem`
           >- (qpat_x_assum `mode = Mem2Mem` SUBST_ALL_TAC >>
               conj_tac
               >- (mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
                     `t0` |-> `tp with vs_inst_idx := h`, `fuel` |-> `fuel1`,
                     `d` |-> `SUC d`, `L` |-> `L`] mm_local_mem2mem_post_phi_result) >>
                   (impl_tac >- (simp[Abbr `is`, Abbr `deleted`, Abbr `excluded`, Abbr `h`] >>
                    qpat_assum `~(?err. exec_block fuel1 ctx bb _ = Error err)`
                      mp_tac >> simp[])) >>
                   simp[Abbr `R`] >> strip_tac >>
                   irule passSimulationProofsTheory.lift_result_mono_proof >>
                   qexistsl_tac [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
                     `\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`,
                     `execution_equiv excluded`] >> simp[revert_equiv_def]) >>
               mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
                 `t0` |-> `tp with vs_inst_idx := h`, `fuel` |-> `fuel1`,
                 `d` |-> `SUC d`, `L` |-> `L`] mm_local_mem2mem_post_phi_trace) >>
               (impl_tac >- (simp[Abbr `is`, Abbr `deleted`, Abbr `excluded`, Abbr `h`] >>
                    qpat_assum `~(?err. exec_block fuel1 ctx bb _ = Error err)`
                      mp_tac >> simp[])) >>
               simp[Abbr `P`]) >>
           `mode IN {CalldataMerge;DloadMerge}` by (Cases_on `mode` >> gvs[]) >>
           `!j u v. u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j /\
             v.vs_current_bb = bb.bb_label /\
             v.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE j is))) /\
             in_revert_forward fn u ==> in_revert_forward fn' v` by
             (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
              qpat_x_assum `fn = _` SUBST_ALL_TAC >>
              qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
              mp_tac (Q.INST [`n` |-> `j`, `pre` |-> `FLAT (MAP (chunk:instruction -> instruction list)
                (TAKE j bb.bb_instructions))`, `s` |-> `u:venom_state`, `t` |-> `v:venom_state`]
                mm_local_prefix_in_revert_forward) >>
              simp[Abbr `is`, Abbr `gs`, Abbr `rs`]) >>
           mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
             `t0` |-> `tp with vs_inst_idx := h`, `fuel` |-> `fuel1`,
             `d` |-> `SUC d`, `L` |-> `L`,
             `chunk` |-> `chunk:instruction -> instruction list`]
             mm_local_payload_post_phi_pair_if_forward) >>
           (impl_tac >-
             (`is = bb.bb_instructions /\ gs = (scan_block phase_dfg mode bb).ss_flushed /\
               rs = rep_map_of_groups is gs /\ h = phi_prefix_length is /\
               deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
                              ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)} /\
               excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted}` by
                simp[Abbr `is`, Abbr `gs`, Abbr `rs`, Abbr `h`, Abbr `deleted`, Abbr `excluded`] >>
              `(sp with vs_inst_idx := h).vs_inst_idx = h /\
               (sp with vs_inst_idx := h).vs_current_bb = bb.bb_label` by
                (simp[NoAsms] >> first_assum ACCEPT_TAC) >>
              asm_rewrite_tac[])) >>
           disch_then (mp_tac o CONJUNCT1) >> simp[Abbr `R`, Abbr `P`] >> metis_tac[])) >> simp[])) >> simp[])
QED
