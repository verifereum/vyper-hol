(*
 * Target-side facts for FmpLowering's block simulation (fmpStageBlockSim):
 * the lowered function's blocks are well formed with distinct labels, a
 * straight-line run of a block's non-final instructions is skipped by
 * exec_block, and a related INVOKE has a target instruction to run.
 *
 * TOP-LEVEL:
 *   fmp_stage_target_shape   - the lowered function is well formed
 *   exec_block_run_prefix    - exec_block skips a run of non-final insts
 *   fmp_target_run_exec_block - likewise for fmp_target_run
 *   fmp_stage_invoke_target  - a related INVOKE has a target instruction
 *   active_inst_unique       - at most one instruction is active
 *)
Theory fmpStageBlockSimCode
Ancestors
  o1LowerDloadOpaque ptrStaticDiscipline pointerConfinedDefs memLocDefs pred_set
  fmpStageOpBaseActual fmpStepStructural fmpStepLayout fmpLowerDefs
  fmpStageOpBase fmpStageControl fmpStageRel passSharedProps runInstsProps
  venomWf o1PassContract ptrDiscipline contextCodegenRel analysisSimDefs
  venomExecSemantics venomState venomInst finite_map list rich_list
  fmpLowerProps fmpLowerIndexedProps fmpStageControlWalk dftGasToListReachBoundary
  fmpRestoreEraseShape fmpStageFmpStepsInvokePosition
  fmpStageOpCode readWindowTransport

(* Why: the block simulation reads the target's next instruction off the
   lowered block (unique labels) and knows that only its last
   instruction is a terminator. *)
Theorem fmp_stage_target_shape:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ALL_DISTINCT (fn_labels fn') /\ EVERY bb_well_formed fn'.fn_blocks
Proof
  strip_tac >>
  drule_all fmp_stage_actual_witness >> strip_tac >>
  `o1_fn_shape C fn` by gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
  `wf_function fn /\ first_block_no_phi fn` by gvs[o1_fn_shape_def] >>
  `wf_function (strip_dalloca_restores fn) /\ first_block_no_phi (strip_dalloca_restores fn)` by
    simp[fmp_strip_wf_function, fmp_strip_first_block_no_phi] >>
  gvs[fmp_stage_lowered_def] >>
  `fmp_lower_function (strip_ctx_dalloca_restores ctx0) sp
     (strip_dalloca_restores fn) = SOME (fn',sp')` by
    simp[fmp_lower_function_def] >>
  drule_all fmp_lower_function_structure >>
  drule fmp_lower_function_preserves_labels >>
  gvs[wf_function_def, GSYM fn_labels_def]
QED

(* Why: the restores, DALLOCA's expansion and the root run straight-line
   (run_insts); when an instruction of the block follows them, none of
   them is the block's terminator, so exec_block runs them the same way. *)
Theorem exec_block_run_prefix_gen[local]:
  !n fuel ctx bb j s s1.
    bb_well_formed bb /\ j + n < LENGTH bb.bb_instructions /\
    run_insts fuel ctx (TAKE n (DROP j bb.bb_instructions)) s = OK s1 ==>
    exec_block fuel ctx bb (s with vs_inst_idx := j) =
    exec_block fuel ctx bb (s1 with vs_inst_idx := j + n)
Proof
  Induct >- simp[run_insts_def] >>
  rpt strip_tac >>
  `j < LENGTH bb.bb_instructions` by simp[] >>
  `DROP j bb.bb_instructions =
   EL j bb.bb_instructions :: DROP (SUC j) bb.bb_instructions` by
    (qspecl_then [`bb.bb_instructions`,`j`] mp_tac
       rich_listTheory.DROP_EL_CONS >>
     impl_tac >- simp[] >> simp[arithmeticTheory.ADD1]) >>
  gvs[run_insts_def, AllCaseEqs()] >>
  rename1 `step_inst _ _ _ s = OK s2` >>
  `~is_terminator (EL j bb.bb_instructions).inst_opcode` by
    (strip_tac >> gvs[bb_well_formed_def] >> res_tac >> simp[]) >>
  drule_then (qspecl_then [`fuel`,`ctx`,`s`,`j`] mp_tac)
    step_inst_non_term_idx >>
  simp[] >> strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  simp[get_instruction_def] >>
  first_x_assum (qspecl_then [`fuel`,`ctx`,`bb`,`SUC j`,`s2`,`s1`] mp_tac) >>
  simp[arithmeticTheory.ADD_CLAUSES]
QED

Theorem exec_block_run_prefix[local]:
  !n fuel ctx bb s s1.
    bb_well_formed bb /\ s.vs_inst_idx + n < LENGTH bb.bb_instructions /\
    run_insts fuel ctx (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s =
      OK s1 ==>
    exec_block fuel ctx bb s =
    exec_block fuel ctx bb (s1 with vs_inst_idx := s.vs_inst_idx + n)
Proof
  rpt strip_tac >>
  qspecl_then [`n`,`fuel`,`ctx`,`bb`,`s.vs_inst_idx`,`s`,`s1`] mp_tac
    exec_block_run_prefix_gen >>
  simp[]
QED

Theorem fmp_target_run_zero:
  fmp_target_run k C' name t 0 t' ==> t' = t
Proof
  rw[fmp_target_run_def, run_insts_def] >>
  simp[venom_state_component_equality]
QED

Theorem fmp_target_run_exec_block:
  fmp_target_run fuel C' name t n t1 /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_inst_idx + n < LENGTH bb'.bb_instructions ==>
  exec_block fuel C' bb' t = exec_block fuel C' bb' t1
Proof
  rw[fmp_target_run_def] >> gvs[] >>
  `!lbl bbs bb. lookup_block lbl bbs = SOME bb ==> MEM bb bbs` by
    (Induct_on `bbs` >> rw[lookup_block_def, FIND_thm] >>
     gvs[lookup_block_def] >> res_tac >> simp[]) >>
  `bb_well_formed bb'` by (res_tac >> gvs[EVERY_MEM]) >>
  `t.vs_inst_idx + n < LENGTH bb'.bb_instructions` by simp[] >>
  drule_all exec_block_run_prefix >> simp[]
QED

Theorem fmp_stage_invoke_target:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode = INVOKE /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ?inst'. active_inst fn' inst' t
Proof
  strip_tac >>
  `wf_function fn` by
    (drule_all fmp_stage_frame_facts >> simp[o1_fn_shape_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  `idx < LENGTH bb.bb_instructions /\ (EL idx bb.bb_instructions).inst_opcode = INVOKE` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `?infos ctx runner.
     fmp_stage_lowered infos ctx runner fn fn' /\ lbl = t.vs_current_bb /\
     t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx +
       (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0)` by
    (qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_stage_rel_def, fmp_frame_rel_def, Abbr `lbl`, Abbr `idx`] >>
     metis_tac[]) >>
  `?target. lookup_block lbl fn'.fn_blocks = SOME target /\
            t.vs_inst_idx < LENGTH target.bb_instructions` suffices_by
    (strip_tac >> qexists_tac `EL t.vs_inst_idx target.bb_instructions` >>
     simp[active_inst_def] >> qexists_tac `target` >>
     fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  drule_all fmp_stage_invoke_at >> strip_tac >>
  qexists_tac `bb'` >> gvs[]
QED

(* Why: an active instruction is the one at the state's block and index
   (active_inst_lookup_distinct); with distinct labels there is one. *)
Theorem active_inst_unique:
  ALL_DISTINCT (fn_labels f) /\ active_inst f i1 st /\ active_inst f i2 st ==>
  i1 = i2
Proof
  rpt strip_tac >> imp_res_tac dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> gvs[]
QED


Triviality fmp_decode_relocation:
  fmp_sites_ok sm fmp0 raw0 lo raw /\ fmp_env_rel sm fn live G tn.t_var s t ==>
  ?reloc. !v.
    (!b z. FLOOKUP G v = SOME (b,z) ==>
       reloc v <= b /\ (z = 0 ==> reloc v = b \/ reloc v < dimword (:256))) /\
    (!b z. FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
       reloc v = case FLOOKUP sm (b,z) of NONE => b | SOME (c,id) => c) /\
    (!x y. MEM v live /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} /\
       lookup_var v s = SOME x /\ lookup_var v t = SOME y ==>
       y = reloc_var_val G reloc v x)
Proof
  simp[reloc_var_val_def] >>
  strip_tac >> CONV_TAC (HO_REWR_CONV (GSYM SKOLEM_THM)) >> gen_tac >>
  `!x y. MEM v live /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} /\
      lookup_var v s = SOME x /\ lookup_var v t = SOME y ==>
      fmp_value_rel sm (FLOOKUP G v) {} x y` by
    (rpt strip_tac >> fs[lookup_var_def, fmp_env_rel_def] >>
     res_tac >> gvs[op_taint_def]) >>
  Cases_on `FLOOKUP G v`
  >- (qexists_tac `0` >>
      rpt strip_tac >> res_tac >>
      fs[fmp_value_rel_def] >>
      metis_tac[o1LowerDloadRelocationKernelTheory.ld_value_agree_clean]) >>
  rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
  Cases_on `site1 = 0` >> gvs[]
  >- (Cases_on `MEM v live /\ ~retpc_var fn v /\ op_taint tn (Var v) = {} /\
                IS_SOME (lookup_var v s) /\ IS_SOME (lookup_var v t)`
      >- (gvs[optionTheory.IS_SOME_EXISTS] >> res_tac >>
          gvs[fmp_value_rel_def] >>
          qexists_tac `w2n (n2w c : bytes32)` >>
          simp[wordsTheory.n2w_w2n, wordsTheory.w2n_lt] >>
          irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `c` >>
          simp[wordsTheory.w2n_n2w, arithmeticTheory.MOD_LESS_EQ]) >>
      qexists_tac `site0` >> simp[] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  Cases_on `FLOOKUP sm (site0,site1)`
  >- (simp[] >>
      rpt strip_tac >> res_tac >>
      fs[fmp_value_rel_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_pointer,
         FLOOKUP_fmp_ld_sites]) >>
  rename1 `FLOOKUP sm (site0,site1) = SOME mapped` >> PairCases_on `mapped` >>
  simp[] >>
  conj_tac >- metis_tac[fmp_sites_ok_def] >>
  rpt strip_tac >> res_tac >>
  gvs[fmp_value_rel_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_pointer,
      FLOOKUP_fmp_ld_sites]
QED

Triviality fmp_decode_relocated_state:
  fmp_sites_ok sm fmp0 raw0 lo raw /\ fmp_env_rel sm fn live G tn.t_var s t ==>
  ?reloc u.
    (u with vs_vars := t.vs_vars) = t /\
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
       (reloc v = b \/ reloc v + z < dimword (:256)) /\
       (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)) /\
    (!v w b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP G w = SOME (b,z) /\
       0 < z ==> reloc v = reloc w) /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v u = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v u)) /\
    !v x. MEM v live /\ lookup_var v u = SOME x ==> lookup_var v t = SOME x
Proof
  strip_tac >> drule_all fmp_decode_relocation >>
  disch_then (qx_choose_then `reloc` assume_tac) >>
  qexists_tac `reloc` >>
  qexists_tac `t with vs_vars := FUN_FMAP (\v.
    if MEM v live \/ retpc_var fn v \/ op_taint tn (Var v) <> {}
    then THE (lookup_var v t)
    else reloc_var_val G reloc v (THE (lookup_var v s))) (FDOM s.vs_vars)` >>
  simp[lookup_var_def, FLOOKUP_FUN_FMAP] >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `reloc v <= b /\ (z = 0 ==> reloc v = b \/ reloc v < dimword (:256))` by
        metis_tac[] >>
      conj_tac >-
        (Cases_on `z = 0` >> fs[] >>
         `0 < z` by decide_tac >>
         qpat_assum `!v. _ /\ _ /\ _`
           (mp_tac o Q.SPECL [`b`, `z`] o CONJUNCT1 o CONJUNCT2 o Q.SPEC `v`) >>
         Cases_on `FLOOKUP sm (b,z)` >> simp[] >>
         rename1 `FLOOKUP sm (b,z) = SOME pair` >> PairCases_on `pair` >>
         simp[] >> strip_tac >>
         `b + z <= w2n raw` by metis_tac[fmp_sites_ok_def] >>
         `w2n raw < dimword (:256)` by simp[wordsTheory.w2n_lt] >>
         decide_tac) >>
      decide_tac)
  >- metis_tac[]
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `FLOOKUP s.vs_vars v` >> fs[TO_FLOOKUP] >>
      Cases_on `MEM v live` >> simp[] >>
      `?y. FLOOKUP t.vs_vars v = SOME y` by metis_tac[fmp_env_rel_def] >>
      fs[lookup_var_def] >> metis_tac[]) >>
  simp[TO_FLOOKUP, optionTheory.IS_SOME_EQ_NOT_NONE] >>
  rpt strip_tac >> Cases_on `FLOOKUP s.vs_vars v` >> fs[] >>
  metis_tac[fmp_env_rel_def, optionTheory.THE_DEF]
QED

Triviality fmp_decode_step_values:
  inst_wf i /\
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  (!op x. MEM op i.inst_operands /\ eval_operand op u = SOME x ==>
     eval_operand op t = SOME x) /\
  u.vs_memory = t.vs_memory /\ step_inst_base i u = OK u1 ==>
  (i.inst_outputs = [] /\ u1 = u /\ step_inst_base i t = OK t) \/
  ?out result. i.inst_outputs = [out] /\ u1 = update_var out result u /\
    step_inst_base i t = OK (update_var out result t)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode` >>
  fs[decodeAbortDefsTheory.pure_decode_opcode_def,
     decodeAbortDefsTheory.operand_only_opcode_def] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def,
      exec_pure3_def, exec_read1_def, AllCaseEqs(), LET_THM,
      venomStateTheory.mload_def, venomStateTheory.read_memory_def] >>
  metis_tac[]
QED

Triviality fmp_decode_operand_values:
  u.vs_labels = t.vs_labels /\
  (!v x. MEM (Var v) i.inst_operands /\ lookup_var v u = SOME x ==>
     lookup_var v t = SOME x) ==>
  !op x. MEM op i.inst_operands /\ eval_operand op u = SOME x ==>
     eval_operand op t = SOME x
Proof
  strip_tac >> Cases >> simp[eval_operand_def] >> metis_tac[]
QED

Triviality fmp_decode_pure_suffix:
  !n k u t target_count.
    n <= target_count /\ k + n <= LENGTH xs /\
    (!i. k <= i /\ i < k + n ==>
      inst_wf (EL i xs) /\
      ((pure_decode_opcode (EL i xs).inst_opcode \/ (EL i xs).inst_opcode = ASSERT) ==>
        pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\ pos (SUC i) = SUC (pos i) /\
        (!v. MEM (Var v) (EL i xs).inst_operands ==> live i v) /\
        (!v. live (SUC i) v /\ ~MEM v (EL i xs).inst_outputs ==> live i v))) /\
    u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\
    (!v x. live k v /\ lookup_var v u = SOME x ==> lookup_var v t = SOME x) /\
    pure_decode_run (TAKE n (DROP k xs)) u ==>
    pure_decode_run (TAKE target_count (DROP (pos k) ys)) t
Proof
  Induct >- simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?m. target_count = SUC m /\ n <= m` by
    (qexists_tac `PRE target_count` >> decide_tac) >>
  qpat_x_assum `target_count = SUC m` SUBST_ALL_TAC >>
  `k < LENGTH xs /\ k < k + SUC n` by decide_tac >>
  `DROP k xs = EL k xs :: DROP (SUC k) xs` by
    simp[Once rich_listTheory.DROP_CONS_EL] >>
  qpat_x_assum `pure_decode_run _ u` mp_tac >>
  simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  disch_then (DISJ_CASES_THEN assume_tac)
  >- (`(EL k xs).inst_opcode = ASSERT` by
        fs[decodeAbortDefsTheory.decode_fault_at_def] >>
      `pos k < LENGTH ys /\ EL (pos k) ys = EL k xs /\
        (!v. MEM (Var v) (EL k xs).inst_operands ==> live k v)` by
        metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
      `!op x. MEM op (EL k xs).inst_operands /\ eval_operand op u = SOME x ==>
        eval_operand op t = SOME x` by metis_tac[fmp_decode_operand_values] >>
      `DROP (pos k) ys = EL k xs :: DROP (SUC (pos k)) ys` by
        simp[Once rich_listTheory.DROP_CONS_EL] >>
      simp[decodeAbortDefsTheory.pure_decode_run_def] >> disj1_tac >>
      fs[decodeAbortDefsTheory.decode_fault_at_def] >> metis_tac[MEM]) >>
  qpat_x_assum `_ /\ ?s'. step_inst_base _ _ = OK s' /\ _`
    (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `u1` (CONJUNCTS_THEN assume_tac))) >>
  `inst_wf (EL k xs) /\ pos k < LENGTH ys /\ EL (pos k) ys = EL k xs /\
    pos (SUC k) = SUC (pos k) /\
    (!v. MEM (Var v) (EL k xs).inst_operands ==> live k v) /\
    (!v. live (SUC k) v /\ ~MEM v (EL k xs).inst_outputs ==> live k v)` by
    metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  `DROP (pos k) ys = EL k xs :: DROP (SUC (pos k)) ys` by
    simp[Once rich_listTheory.DROP_CONS_EL] >>
  `!op x. MEM op (EL k xs).inst_operands /\ eval_operand op u = SOME x ==>
      eval_operand op t = SOME x` by metis_tac[fmp_decode_operand_values] >>
  rename1 `step_inst_base (EL k xs) u = OK u1` >>
  SUBGOAL_THEN ``?t1. step_inst_base (EL k xs) t = OK t1 /\
      ((EL k xs).inst_outputs = [] /\ u1 = u /\ t1 = t \/
       ?out result. (EL k xs).inst_outputs = [out] /\
          u1 = update_var out result u /\ t1 = update_var out result t)``
    (qx_choose_then `t1` (CONJUNCTS_THEN2 assume_tac assume_tac))
  >- (mp_tac (Q.INST [`i` |-> `EL k xs`] fmp_decode_step_values) >>
      impl_tac >- (simp[MEM] >> metis_tac[]) >> strip_tac
      >- (qexists_tac `t` >> simp[]) >>
      qexists_tac `update_var out result t` >> simp[] >>
      qexists_tac `result` >> simp[]) >>
  qsuff_tac `pure_decode_run (TAKE m (DROP (pos (SUC k)) ys))
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)`
  >- (qpat_x_assum `!k u t target_count. _ ==> pure_decode_run _ t` kall_tac >>
      qpat_x_assum `!i. k <= i /\ _ ==> _` kall_tac >>
      simp[decodeAbortDefsTheory.pure_decode_run_def] >> metis_tac[]) >>
  qpat_assum `!k u t target_count. _ ==> pure_decode_run _ t`
    (MATCH_MP_TAC o Q.SPECL [`SUC k`, `u1 with vs_inst_idx := SUC u.vs_inst_idx`,
                  `t1 with vs_inst_idx := SUC t.vs_inst_idx`, `m`]) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- decide_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!i. k <= i /\ _ ==> _` (MATCH_MP_TAC o Q.SPEC `i`) >>
      decide_tac)
  >- (qpat_x_assum `!k u t target_count. _ ==> pure_decode_run _ t` kall_tac >>
      qpat_x_assum `!i. k <= i /\ _ ==> _` kall_tac >>
      qpat_assum `_ /\ _ /\ _ \/ _` strip_assume_tac >> simp[update_var_def])
  >- (qpat_x_assum `!k u t target_count. _ ==> pure_decode_run _ t` kall_tac >>
      qpat_x_assum `!i. k <= i /\ _ ==> _` kall_tac >>
      qpat_assum `_ /\ _ /\ _ \/ _` strip_assume_tac >> simp[update_var_def])
  >- (qpat_x_assum `!k u t target_count. _ ==> pure_decode_run _ t` kall_tac >>
      qpat_x_assum `!i. k <= i /\ _ ==> _` kall_tac >>
      qpat_assum `_ /\ _ /\ _ \/ _` strip_assume_tac >>
      gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >> metis_tac[]) >>
  first_assum ACCEPT_TAC
QED

Triviality fmp_decode_after_root:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ i < LENGTH bb.bb_instructions /\
  ~MEM (EL i bb.bb_instructions).inst_opcode [PHI; PARAM; RETPC_PARAM; FMP_PARAM] /\
  fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <= i
Proof
  simp[fmp_stage_root_at_def, fmp_stage_roots_def, AllCaseEqs()] >>
  strip_tac >> Cases_on `fmp_stage_root infos ctx fn` >>
  fs[alistTheory.ALOOKUP_def] >>
  rename1 `fmp_stage_root infos ctx fn = SOME entry_root` >>
  PairCases_on `entry_root` >>
  Cases_on `fn_is_context_entry ctx fn` >> fs[alistTheory.ALOOKUP_def]
  >- (Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >>
      fs[alistTheory.ALOOKUP_def] >>
      drule alistTheory.ALOOKUP_MEM >> simp[MEM_MAP] >> strip_tac >>
      gvs[] >> Cases_on `lbl = entry_root0` >> fs[]
      >- metis_tac[fmp_stage_past_root, MEM] >>
      CCONTR_TAC >> `i < phi_prefix_length bb.bb_instructions` by decide_tac >>
      drule venomExecProofsTheory.phi_prefix_length_el_phi >> fs[MEM]) >>
  metis_tac[fmp_stage_past_root, MEM]
QED

Triviality fmp_decode_code_position:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\ bb_well_formed bb /\
  i < LENGTH bb.bb_instructions /\
  (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
   MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions ==>
  ~((lbl,i) IN FDOM (fmp_stage_plan infos ctx fn)) /\
  pos i < LENGTH bb'.bb_instructions /\
  EL (pos i) bb'.bb_instructions = EL i bb.bb_instructions /\
  pos (SUC i) = SUC (pos i)
Proof
  strip_tac >>
  `~((lbl,i) IN FDOM (fmp_stage_plan infos ctx fn))` by
    (strip_tac >> drule_all fmp_stage_plan_point >> strip_tac >>
     drule fmpStepReclaimTheory.fmp_reclaim_point_opcodes >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `(EL i bb.bb_instructions).inst_opcode <> DALLOCA /\
    (EL i bb.bb_instructions).inst_opcode <> INVOKE /\
    (EL i bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
    (EL i bb.bb_instructions).inst_opcode <> SETFMP /\
    ~MEM (EL i bb.bb_instructions).inst_opcode [PHI; PARAM; RETPC_PARAM; FMP_PARAM] /\
    pre_fmp_opcode (EL i bb.bb_instructions).inst_opcode` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def,
        fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  drule_all fmp_stage_kept_inst_at >> strip_tac >> gvs[] >>
  irule fmp_stage_tidx_suc >> simp[] >>
  rpt strip_tac >>
  mp_tac (Q.INST [`rl` |-> `lbl`, `rp` |-> `SUC i`] fmp_decode_after_root) >>
  simp[]
QED

Triviality fmp_decode_code_live:
  wf_function fn /\ make_ssa_input_ok fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode <> SETFMP /\
  live = (\j v. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    lbl (fmp_erased_index bb.bb_instructions j))) ==>
  (!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==> live i v) /\
  (!v. live (SUC i) v /\ ~MEM v (EL i bb.bb_instructions).inst_outputs ==> live i v)
Proof
  strip_tac >> simp[] >>
  conj_tac >- metis_tac[stage_operand_erased_live] >>
  rpt strip_tac >>
  `fn_reachable fn lbl` by
    (drule venomExecProofsTheory.lookup_block_MEM >> drule venomExecProofsTheory.lookup_block_label >>
     fs[make_ssa_input_ok_def, cfgWfTheory.all_reachable_def] >> metis_tac[]) >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  `MEM lbl (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (irule venomWfPropsTheory.fn_reachable_in_cfg_dfs_pre >> simp[] >>
     fs[fn_reachable_def, fmpRestoreEraseShapeTheory.fmp_strip_cfg]) >>
  drule_all fmpRestoreEraseShapeTheory.fmp_erased_index_insts >> strip_tac >>
  qspecl_then [`strip_dalloca_restores fn`, `lbl`,
    `bb with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions`,
    `fmp_erased_index bb.bb_instructions i`, `v`]
    mp_tac livenessProofsTheory.live_vars_at_propagate >>
  gvs[LET_THM, fmpRestoreErasePlanTheory.fmp_strip_lookup_block, inst_defs_def,
     fmpRestoreErasePlanTheory.fmp_erased_index_suc, GSYM arithmeticTheory.ADD1]
QED

Triviality fmp_decode_pure_code:
  wf_function fn /\ make_ssa_input_ok fn /\ fn_inst_wf fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions /\
  u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\
  (!v x. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
              lbl (fmp_erased_index bb.bb_instructions k)) /\
         lookup_var v u = SOME x ==> lookup_var v t = SOME x) /\
  n <= target_count /\ k + n <= LENGTH bb.bb_instructions /\
  pure_decode_run (TAKE n (DROP k bb.bb_instructions)) u ==>
  pure_decode_run (TAKE target_count (DROP (pos k) bb'.bb_instructions)) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule fmp_decode_pure_suffix >>
  qexistsl_tac [`\j v. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
             lbl (fmp_erased_index bb.bb_instructions j))`, `n`, `u`, `bb.bb_instructions`] >>
  simp[] >> gen_tac >> strip_tac >>
  `i < LENGTH bb.bb_instructions /\ MEM bb fn.fn_blocks` by
    (conj_tac >- decide_tac >> metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  `bb_well_formed bb /\ inst_wf (EL i bb.bb_instructions)` by
    (fs[wf_function_def, fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  simp[] >> disch_then assume_tac >>
  `(EL i bb.bb_instructions).inst_opcode <> SETFMP` by
    (spose_not_then assume_tac >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  mp_tac fmp_decode_code_position >> simp[] >>
  impl_tac >- metis_tac[] >> strip_tac >>
  mp_tac (Q.INST [`live` |-> `\j v. MEM v
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       lbl (fmp_erased_index bb.bb_instructions j))`] fmp_decode_code_live) >> simp[]
QED

Triviality fmp_decode_walk_writes:
  !xs k sp rs ys zs left sp'.
  fmp_lower_indexed infos ctx runner lbl k sp rs (xs ++ ys) =
    SOME (zs,left,sp') /\
  ALL_DISTINCT (MAP FST rs) /\
  (!j b. MEM ((lbl,j),b) rs <=> k <= j /\ FLOOKUP plan (lbl,j) = SOME b) /\
  EVERY (\i. pre_fmp_opcode i.inst_opcode /\ ~MEM v i.inst_outputs) xs /\
  MEM v sp.irs_used_vars /\ v <> runner ==>
  EVERY (\i. ~MEM v i.inst_outputs)
    (TAKE (SUM (GENLIST (\j. (if (lbl,k+j) IN FDOM plan then 1 else 0) +
                (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) (LENGTH xs))) zs)
Proof
  Induct >- simp[] >>
  rpt gen_tac >> simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons] >>
  strip_tac >> gvs[] >>
  drule_all fmp_control_select_plan >> strip_tac >>
  drule fmp_control_emit_length >> strip_tac >>
  drule fmp_control_inst_length >> strip_tac >>
  `MEM v s0.irs_used_vars /\ MEM v s1.irs_used_vars` by
    metis_tac[fmp_control_emit_vars_mono, fmp_control_inst_vars_mono] >>
  `EVERY (\i. ~MEM v i.inst_outputs) head` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     mp_tac (Q.INST [`s` |-> `s0`, `s'` |-> `s1`, `inst` |-> `h`, `out` |-> `head`]
       fmp_prefix_chunk_outputs) >> simp[] >> metis_tac[]) >>
  `EVERY (\i. ~MEM v i.inst_outputs) prefix` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule fmpStepRewriteOriginTheory.fmp_emit_restores_assign_origin >>
     disch_then drule >> strip_tac >> gvs[mk_inst_def]) >>
  `LENGTH (prefix ++ head) =
    (if (lbl,k) IN FDOM plan then 1 else 0) +
    (if h.inst_opcode = DALLOCA then 4 else 1)` by simp[] >>
  first_x_assum drule >> simp[] >>
  simp[Once GENLIST_CONS, combinTheory.o_DEF, arithmeticTheory.ADD_CLAUSES] >>
  qmatch_goalsub_abbrev_tac `TAKE width tail` >> disch_tac >>
  qmatch_goalsub_abbrev_tac `TAKE (after + first) (prefix ++ head ++ tail)` >>
  `after = width` by
    (simp[Abbr `after`, Abbr `width`, NoAsms] >> AP_TERM_TAC >>
     simp[GENLIST_FUN_EQ] >> rpt strip_tac >>
     `k + x = x + k` by decide_tac >>
     qpat_assum `k + x = x + k` (fn th => PURE_REWRITE_TAC [th]) >> decide_tac) >>
  `first = LENGTH (prefix ++ head)` by
    (simp[Abbr `first`, LENGTH_APPEND] >> decide_tac) >>
  `after + first = LENGTH (prefix ++ head) + width` by decide_tac >>
  qpat_assum `after + first = _` (fn th => PURE_REWRITE_TAC [th, APPEND_ASSOC]) >>
  simp[rich_listTheory.TAKE_APPEND2, EVERY_APPEND, NoAsms] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality fmp_decode_tidx_mono:
  !i j. i <= j ==> fmp_stage_tidx plan root lbl xs i <= fmp_stage_tidx plan root lbl xs j
Proof
  gen_tac >> Induct >> simp[] >> strip_tac >>
  `fmp_stage_tidx plan root lbl xs j <= fmp_stage_tidx plan root lbl xs (SUC j)` by
    (Cases_on `root` >- simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
     rename1 `fmp_stage_tidx plan (SOME p) lbl xs j <= _` >> PairCases_on `p` >>
     gvs[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >> rw[] >> fs[] >> decide_tac) >>
  Cases_on `i = SUC j` >> simp[] >>
  `i <= j` by decide_tac >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality fmp_decode_prefix_erased:
  lookup_block lbl fn.fn_blocks = SOME bb /\ split_fmp_entry fn = SOME layout /\
  n = (if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions) /\ n <= lo ==>
  n <= fmp_erased_index bb.bb_instructions lo
Proof
  strip_tac >>
  `?xs ys. bb.bb_instructions = xs ++ ys /\ LENGTH xs = n /\
           EVERY (\i. i.inst_opcode <> SETFMP) xs` by
    (Cases_on `fn_entry_label fn = SOME lbl`
     >- (Cases_on `layout` >> drule_all fmp_control_entry_prefix >> strip_tac >>
         rename1 `bb.bb_instructions = prefix ++ tail` >>
         `n = LENGTH prefix` by metis_tac[] >>
         qexistsl_tac [`prefix`, `tail`] >>
         asm_rewrite_tac[EVERY_MEM] >> rpt strip_tac >>
         fs[EVERY_MEM, is_param_opcode_iff] >> res_tac >>
         qpat_assum `e.inst_opcode = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
     qexistsl_tac [`TAKE n bb.bb_instructions`, `DROP n bb.bb_instructions`] >>
     fs[venomExecProofsTheory.phi_prefix_length_le, LENGTH_TAKE_EQ, EVERY_EL] >>
     rpt strip_tac >>
     `EL n' (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) =
      EL n' bb.bb_instructions` by simp[EL_TAKE] >>
     `(EL n' bb.bb_instructions).inst_opcode = PHI` by
       simp[venomExecProofsTheory.phi_prefix_length_el_phi] >> fs[]) >>
  qpat_x_assum `n = if _ then _ else _` kall_tac >>
  drule fmpRestoreErasePlanTheory.fmp_erased_index_kept_prefix >>
  disch_then (qspecl_then [`ys`, `lo`] mp_tac) >>
  qpat_assum `bb.bb_instructions = _` SUBST1_TAC >> simp[] >> decide_tac
QED

Triviality fmp_decode_lowered_drop:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\ lo <= LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= lo) /\
  (!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <= lo) ==>
  ?plan restores sp left sp'.
    analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn) = SOME plan /\
    ALL_DISTINCT (MAP FST restores) /\
    (!j b. MEM ((lbl,j),b) restores <=>
            fmp_erased_index bb.bb_instructions lo <= j /\ FLOOKUP plan (lbl,j) = SOME b) /\
    list_subset (fn_ir_vars fn) sp.irs_used_vars /\
    fmp_lower_indexed infos (strip_ctx_dalloca_restores ctx) runner lbl
      (fmp_erased_index bb.bb_instructions lo) sp restores
      (DROP (fmp_erased_index bb.bb_instructions lo)
        (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)) =
      SOME (DROP (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions lo)
               bb'.bb_instructions,left,sp')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  mp_tac (Q.INST [`idx` |-> `lo`] fmp_stage_tidx_code) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qpat_x_assum `lookup_block bb.bb_label fn'.fn_blocks = SOME _` mp_tac >> simp[] >>
  disch_then SUBST_ALL_TAC >>
  qexistsl_tac [`plan`, `restores`, `sp`, `leftover`, `sp'`] >> simp[] >>
  qpat_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = SOME _` (fn th => pure_rewrite_tac[th]) >>
  simp[GSYM markerTheory.Abbrev_def] >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- (Cases_on `fmp_stage_root infos ctx fn`
      >- gvs[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def] >>
      rename1 `fmp_stage_root _ _ _ = SOME pair` >> PairCases_on `pair` >>
      Cases_on `lbl = pair0` >>
      gvs[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
          alistTheory.ALOOKUP_def]) >>
  rename1 `lookup_block lbl fn'.fn_blocks = SOME target` >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by fs[fmp_stage_lowered_def] >>
  `wf_function (strip_dalloca_restores fn)` by
    (spose_not_then assume_tac >>
     qpat_x_assum `analyze_fmp_reclaims infos ectx efn = SOME plan` mp_tac >>
     qpat_assum `efn = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[fmpReclaimDefsTheory.analyze_fmp_reclaims_def]) >>
  `?layout. split_fmp_entry fn = SOME layout` by
    (qpat_assum `?info. _` (qx_choose_then `info` strip_assume_tac) >>
     drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
     disch_then (qspec_then `info` mp_tac) >> simp[] >> strip_tac >>
     drule_all fmpRestoreEraseEntryTheory.fmp_checked_split_raw_entry >> metis_tac[]) >>
  `IS_SOME (fn_entry_label fn)` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, lookup_block_def]) >>
  `(lbl = THE (fn_entry_label fn)) <=> fn_entry_label fn = SOME lbl` by
    (Cases_on `fn_entry_label fn` >> fs[] >> metis_tac[]) >>
  drule_all (Q.INST [`infos` |-> `infos`] fmp_control_source_root) >> strip_tac >>
  qabbrev_tac `cut = fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions lo` >>
  Cases_on `?info labels. FLOOKUP infos fn.fn_name = SOME info /\
    info.fi_needs_fmp /\ fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
    MEM lbl labels`
  >- (qpat_assum `?info labels. _` (qx_choosel_then [`info`, `labels`] strip_assume_tac) >>
      drule_all fmp_control_seeded_cut >> strip_tac >>
      qabbrev_tac `rp = if fn_entry_label fn = SOME lbl then
         LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
       else phi_prefix_length bb.bb_instructions` >>
      `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,rp)` by fs[Abbr `rp`] >>
      `n = rp` by fs[Abbr `rp`] >>
      `n <= lo` by metis_tac[] >>
      `n <= fmp_erased_index bb.bb_instructions lo` by
        (irule fmp_decode_prefix_erased >> simp[] >> metis_tac[]) >>
      `fmp_erased_index bb.bb_instructions lo <= cut` by
        simp[Abbr `cut`, fmpRestoreEraseTheory.fmp_erased_index_def, fmp_control_tidx_lower] >>
      `n <= LENGTH target.bb_instructions` by
        (qpat_assum `n = rp` SUBST1_TAC >>
         qpat_assum `(if _ then LENGTH (FILTER _ target.bb_instructions) else _) = rp`
           (SUBST1_TAC o SYM) >>
         IF_CASES_TAC >>
         simp[rich_listTheory.LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le, NoAsms]) >>
      `DROP cut (TAKE n target.bb_instructions ++ DROP (SUC n) target.bb_instructions) =
        DROP (SUC cut) target.bb_instructions` by
        (simp[rich_listTheory.DROP_APPEND2, LENGTH_TAKE_EQ, rich_listTheory.DROP_DROP_T] >>
         `cut + SUC rp - rp = SUC cut` by decide_tac >> PURE_ASM_REWRITE_TAC[] >> REFL_TAC) >>
      `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
        lbl bb.bb_instructions lo = SUC cut` by
        (qpat_assum `fmp_stage_root_at infos ctx fn lbl = SOME (lbl,rp)`
           (fn th => PURE_REWRITE_TAC [th]) >>
         `rp <= lo` by decide_tac >>
         simp[fmp_stage_tidx_def, Abbr `cut`, arithmeticTheory.ADD1]) >>
      `DROP cut (TAKE n target.bb_instructions ++ DROP (SUC n) target.bb_instructions) = code` by
        (qpat_x_assum `DROP _ xs = code` mp_tac >>
         simp[Abbr `cut`, IgnAsm `n = _`, IgnAsm `DROP cut _ = _`]) >>
      `DROP (SUC cut) target.bb_instructions = code` by metis_tac[] >>
      map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [th]))
        [`fmp_stage_tidx _ (fmp_stage_root_at _ _ _ _) _ _ _ = SUC cut`,
         `DROP (SUC cut) _ = code`] >>
      rpt conj_tac >> metis_tac[]) >>
  `fmp_stage_root_at infos ctx fn lbl = NONE` by (fs[] >> metis_tac[]) >>
  `xs = target.bb_instructions` by (fs[] >> metis_tac[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions lo = cut` by
    simp[Abbr `cut`] >>
  `DROP cut target.bb_instructions = code` by
    (qpat_x_assum `DROP _ xs = code` mp_tac >> simp[Abbr `cut`]) >>
  map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [th]))
    [`fmp_stage_root_at infos ctx fn lbl = NONE`,
     `fmp_stage_tidx _ NONE _ _ _ = cut`, `DROP cut _ = code`] >>
  rpt conj_tac >> metis_tac[]
QED

Triviality fmp_decode_erased_slice:
  lo <= hi /\ hi <= LENGTH xs /\
  ys = FILTER (\i. i.inst_opcode <> SETFMP) xs /\
  a = fmp_erased_index xs lo /\ b = fmp_erased_index xs hi ==>
  ?mid. mid = FILTER (\i. i.inst_opcode <> SETFMP) (TAKE (hi-lo) (DROP lo xs)) /\
        b = a + LENGTH mid /\
        DROP a ys = mid ++ DROP b ys
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `mid = FILTER (\i. i.inst_opcode <> SETFMP) (TAKE (hi-lo) (DROP lo xs))` >>
  qabbrev_tac `pre = FILTER (\i. i.inst_opcode <> SETFMP) (TAKE lo xs)` >>
  qabbrev_tac `post = FILTER (\i. i.inst_opcode <> SETFMP) (DROP hi xs)` >>
  `lo + (hi-lo) = hi` by decide_tac >>
  `TAKE hi xs = TAKE lo xs ++ TAKE (hi-lo) (DROP lo xs)` by metis_tac[TAKE_SUM] >>
  `a = LENGTH pre /\ b = LENGTH (pre ++ mid)` by
    (simp[Abbr `pre`, Abbr `mid`, fmpRestoreEraseTheory.fmp_erased_index_def] >>
     qpat_assum `TAKE hi xs = _` (fn th => PURE_REWRITE_TAC [th, FILTER_APPEND, LENGTH_APPEND]) >>
     REFL_TAC) >>
  `ys = (pre ++ mid) ++ post` by
    (simp[Abbr `pre`, Abbr `mid`, Abbr `post`] >>
     pure_rewrite_tac[GSYM FILTER_APPEND] >>
     qpat_assum `TAKE hi xs = _` (fn th => PURE_REWRITE_TAC [GSYM th, TAKE_DROP]) >> REFL_TAC) >>
  qexists_tac `mid` >>
  qpat_assum `ys = _` SUBST1_TAC >>
  qpat_assum `a = LENGTH pre` SUBST1_TAC >>
  qpat_assum `b = LENGTH (pre ++ mid)` SUBST1_TAC >>
  PURE_REWRITE_TAC [rich_listTheory.DROP_LENGTH_APPEND] >>
  ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  SIMP_TAC bool_ss [LENGTH_APPEND, rich_listTheory.DROP_LENGTH_APPEND]
QED

Triviality fmp_decode_interval_width:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn) = SOME plan /\
  lo <= hi /\ hi <= LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <= lo) /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions /\
  er = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions /\
  a = fmp_erased_index bb.bb_instructions lo /\ b = fmp_erased_index bb.bb_instructions hi /\
  b = a + LENGTH mid /\ DROP a er = mid ++ tail ==>
  pos hi = pos lo + SUM (GENLIST (\j. (if (lbl,a+j) IN FDOM plan then 1 else 0) +
            (if (EL j mid).inst_opcode = DALLOCA then 4 else 1)) (LENGTH mid))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lo <= LENGTH bb.bb_instructions` by decide_tac >>
  `!j. j <= LENGTH bb.bb_instructions ==>
     fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions j =
     SUM (GENLIST (\k. (if (lbl,k) IN FDOM plan then 1 else 0) +
               (if (EL k er).inst_opcode = DALLOCA then 4 else 1))
            (fmp_erased_index bb.bb_instructions j))` by
    (rpt strip_tac >> qpat_assum `er = _` SUBST1_TAC >>
     irule fmpRestoreErasePlanTheory.fmp_stage_tidx_erased_width >> simp[]) >>
  qabbrev_tac `root = fmp_stage_root_at infos ctx fn lbl` >>
  `!j. lo <= j /\ j <= LENGTH bb.bb_instructions ==>
     pos j = fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions j +
             (case root of NONE => 0 | SOME (rl,rp) => if lbl = rl then 1 else 0)` by
    (rpt strip_tac >> qpat_assum `pos = _` SUBST1_TAC >>
     simp[Abbr `root`, NoAsms] >>
     Cases_on `fmp_stage_root_at infos ctx fn lbl` >- simp[] >>
     rename1 `fmp_stage_root_at _ _ _ _ = SOME rp` >> PairCases_on `rp` >>
     `rp1 <= lo` by metis_tac[] >> `rp1 <= j` by decide_tac >>
     qpat_assum `rp1 <= j` (fn th => SIMP_TAC bool_ss
       [th, fmp_stage_tidx_def, LET_THM, optionTheory.option_case_def,
        pairTheory.pair_case_def, arithmeticTheory.ADD_0]) >>
     MATCH_ACCEPT_TAC arithmeticTheory.ADD_COMM) >>
  qabbrev_tac `width : num -> num = \k. (if (lbl,k) IN FDOM plan then 1 else 0) +
                    (if (EL k er).inst_opcode = DALLOCA then 4 else 1)` >>
  qabbrev_tac `seed : num = case root of NONE => 0 | SOME (rl,rp) => if lbl = rl then 1 else 0` >>
  `pos hi = SUM (GENLIST width b) + seed /\ pos lo = SUM (GENLIST width a) + seed` by
    (rpt conj_tac >| [qpat_assum `b = fmp_erased_index _ hi` SUBST1_TAC,
                      qpat_assum `a = fmp_erased_index _ lo` SUBST1_TAC] >>
     qpat_assum `!j. j <= _ ==> fmp_stage_tidx _ NONE _ _ j = _` mp_tac >>
     qpat_assum `!j. lo <= j /\ _ ==> pos j = _` mp_tac >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `b = LENGTH mid + a` by decide_tac >>
  `GENLIST (\j. width (j+a)) (LENGTH mid) =
   GENLIST (\j. (if (lbl,a+j) IN FDOM plan then 1 else 0) +
                 (if (EL j mid).inst_opcode = DALLOCA then 4 else 1)) (LENGTH mid)` by
    (SIMP_TAC bool_ss [GENLIST_FUN_EQ] >> rpt strip_tac >>
     rename1 `k < LENGTH mid` >>
     `k < LENGTH (DROP a er)` by
       (qpat_assum `DROP a er = _` (fn th => PURE_REWRITE_TAC [th, LENGTH_APPEND]) >> decide_tac) >>
     `k + a < LENGTH er` by
       (qpat_assum `k < LENGTH (DROP a er)` (mp_tac o REWRITE_RULE [LENGTH_DROP]) >> decide_tac) >>
     `EL (k + a) er = EL k mid` by
       (qpat_x_assum `DROP a er = _` (mp_tac o Q.AP_TERM `EL k`) >>
        qpat_assum `k + a < LENGTH er` (fn th =>
          qpat_assum `k < LENGTH mid` (fn th' => SIMP_TAC bool_ss [th, th', EL_APPEND1, EL_DROP]))) >>
     `a + k = k + a` by decide_tac >>
     map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]))
       [`Abbrev (width = _)`] >> BETA_TAC >>
     map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [th]))
       [`EL (k + a) er = _`, `a + k = k + a`] >> REFL_TAC) >>
  map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [th]))
    [`pos hi = _`, `pos lo = _`] >>
  qpat_assum `b = LENGTH mid + a` (fn th => PURE_REWRITE_TAC [th, GENLIST_APPEND, SUM_APPEND]) >>
  qpat_assum `GENLIST (\j. width (j+a)) _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
  decide_tac
QED

Triviality fmp_decode_interval_writes:
  fmp_stage_lowered infos ctx runner fn fn' /\ pre_fmp_syntax_ok fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  lo <= hi /\ hi < LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= lo) /\
  (!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <= lo) /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions /\
  MEM v (fn_ir_vars fn) /\ ~writes_between bb.bb_instructions v lo hi ==>
  ~writes_between bb'.bb_instructions v (pos lo) (pos hi)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
       (?info. FLOOKUP infos fn.fn_name = SOME info /\
               (info.fi_needs_fmp \/ info.fi_publishes_fmp))`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `EVERY (\i. i.inst_opcode <> SETFMP /\ i.inst_opcode <> DALLOCA) bb.bb_instructions` by
        (fs[no_raw_fmp_ops_def, fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM] >>
         rpt strip_tac >> qpat_x_assum `!i. _ ==> ~is_raw_fmp_opcode _` (qspec_then `i` mp_tac) >>
         simp[is_raw_fmp_opcode_def] >> metis_tac[]) >>
      `FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions = bb.bb_instructions` by
        (simp[FILTER_EQ_ID, EVERY_MEM] >> fs[EVERY_MEM]) >>
      `bb' = bb` by
        (qpat_x_assum `lookup_block lbl _ = SOME bb'` mp_tac >>
         simp[fmpRestoreErasePlanTheory.fmp_strip_lookup_block]) >>
      `!j. j <= LENGTH bb.bb_instructions ==> pos j = j` by
        (rpt strip_tac >> simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         irule fmp_control_tidx_unexpanded >> fs[EVERY_EL] >> rpt strip_tac >>
         `j' < LENGTH bb.bb_instructions` by decide_tac >> res_tac >> simp[]) >>
      `lo <= LENGTH bb.bb_instructions /\ hi <= LENGTH bb.bb_instructions` by decide_tac >>
      metis_tac[]) >>
  `lo <= LENGTH bb.bb_instructions /\ hi <= LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `fn.fn_fmp_signature = NONE /\ _` (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`lo` |-> `lo`] fmp_decode_lowered_drop) >> strip_tac >>
  qabbrev_tac `er = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  qabbrev_tac `a = fmp_erased_index bb.bb_instructions lo` >>
  qabbrev_tac `b = fmp_erased_index bb.bb_instructions hi` >>
  mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `ys` |-> `er`] fmp_decode_erased_slice) >>
  impl_tac >- simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
  `EVERY (\i. pre_fmp_opcode i.inst_opcode /\ ~MEM v i.inst_outputs) mid` by
    (qpat_assum `mid = _` SUBST1_TAC >>
     simp[EVERY_MEM, MEM_FILTER, MEM_EL, LENGTH_TAKE_EQ, LENGTH_DROP] >>
     rpt strip_tac >>
     `n < hi-lo /\ n < LENGTH (DROP lo bb.bb_instructions)` by
       (fs[LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
     `i = EL (n+lo) bb.bb_instructions /\ n+lo < hi /\ lo <= n+lo` by
       (simp[EL_TAKE, EL_DROP] >> decide_tac) >>
     `MEM i bb.bb_instructions` by
       (qpat_assum `i = EL (n+lo) bb.bb_instructions` SUBST1_TAC >> irule EL_MEM >> decide_tac) >>
     `MEM i (fn_insts fn)` by metis_tac[fn_insts_def, fn_insts_blocks_MEM]
     >~ [`pre_fmp_opcode i.inst_opcode`] >-
       (qpat_x_assum `pre_fmp_syntax_ok fn` (mp_tac o SIMP_RULE bool_ss
          [fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM]) >>
        disch_then (qspec_then `i` mp_tac) >> simp[IgnAsm `i = _`]) >>
     `n + lo < LENGTH bb.bb_instructions` by decide_tac >>
     qpat_x_assum `~writes_between _ _ _ _` (mp_tac o REWRITE_RULE
       [decodeAbortDefsTheory.writes_between_def]) >> metis_tac[EL_MEM]) >>
  `MEM v sp.irs_used_vars /\ v <> runner` by
    (fs[venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[fmpStageFmpStepsLiveTheory.fmp_stage_runner_fresh]) >>
  `pos hi = pos lo + SUM (GENLIST (\j. (if (lbl,a+j) IN FDOM plan then 1 else 0) +
              (if (EL j mid).inst_opcode = DALLOCA then 4 else 1)) (LENGTH mid))` by
    (irule fmp_decode_interval_width >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
     qexistsl_tac [`b`, `bb`, `ctx`, `er`, `fn`, `infos`, `DROP b er`] >>
     fs[GSYM markerTheory.Abbrev_def]) >>
  qpat_assum `pos = _` (fn th => qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _`
    (assume_tac o PURE_REWRITE_RULE [GSYM (Thm.AP_THM th ``lo:num``)])) >>
  qpat_assum `DROP a er = _` (fn th => qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _`
    (assume_tac o PURE_REWRITE_RULE [th])) >>
  drule fmp_decode_walk_writes >>
  disch_then (qspecl_then [`v`, `plan`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then assume_tac >>
  PURE_REWRITE_TAC [decodeAbortDefsTheory.writes_between_def] >>
  disch_then (qx_choose_then `i` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `EVERY _ (TAKE _ _)` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `i - pos lo` mp_tac) >>
  qabbrev_tac `width = SUM (GENLIST (\j. (if (lbl,a+j) IN FDOM plan then 1 else 0) +
                    (if (EL j mid).inst_opcode = DALLOCA then 4 else 1)) (LENGTH mid))` >>
  `i - pos lo < width /\ i - pos lo < LENGTH (DROP (pos lo) bb'.bb_instructions) /\
   (i - pos lo) + pos lo = i` by (simp[LENGTH_DROP, NoAsms] >> decide_tac) >>
  `i - pos lo < LENGTH (TAKE width (DROP (pos lo) bb'.bb_instructions))` by
    (simp[LENGTH_TAKE_EQ, NoAsms, arithmeticTheory.MIN_DEF] >> decide_tac) >>
  ASM_SIMP_TAC bool_ss [EL_TAKE, EL_DROP] >> metis_tac[]
QED

Triviality fmp_decode_read_anchors:
  fmp_stage_lowered infos ctx runner fn fn' /\ pre_fmp_syntax_ok fn /\ bb_well_formed bb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions /\
  read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored bb'.bb_instructions (pos k) (pos m) /\
  pos m = pos k + (m-k)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `ready = \i. i < LENGTH bb.bb_instructions /\
    (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
     MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` >>
  `!i. ready i ==> pos i < LENGTH bb'.bb_instructions /\
    EL (pos i) bb'.bb_instructions = EL i bb.bb_instructions /\ pos (SUC i) = SUC (pos i)` by
    (rpt gen_tac >> simp[Abbr `ready`, MEM] >> strip_tac >>
     mp_tac (Q.INST [`i` |-> `i`] fmp_decode_code_position) >>
     simp[MEM] >> metis_tac[]) >>
  `!i j. i <= j ==> pos i <= pos j` by simp[fmp_decode_tidx_mono] >>
  conj_tac
  >- (`!i j. ready i /\ ready j /\ i < j ==> pos i < pos j` by
        (rpt strip_tac >> `SUC i <= j` by decide_tac >>
         `pos (SUC i) <= pos j /\ pos (SUC i) = SUC (pos i)` by metis_tac[] >> decide_tac) >>
      `!i v. ready i /\ MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
             MEM v (fn_ir_vars fn)` by
        (rpt gen_tac >> simp[Abbr `ready`, fmpStepSupplyTheory.fn_ir_vars_member] >>
         rpt strip_tac >> qexistsl_tac [`bb`, `EL i bb.bb_instructions`] >>
         imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
         simp[EL_MEM, operand_var_in_inst_uses]) >>
      `!lo hi v. (?d. ready d /\ d <= lo) /\ ready hi /\ lo <= hi /\
                  MEM v (fn_ir_vars fn) /\ ~writes_between bb.bb_instructions v lo hi ==>
                  ~writes_between bb'.bb_instructions v (pos lo) (pos hi)` by
        (rpt gen_tac >> strip_tac >>
         `d < LENGTH bb.bb_instructions /\
          ~MEM (EL d bb.bb_instructions).inst_opcode [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
           (qpat_x_assum `ready d` mp_tac >> simp[Abbr `ready`, NoAsms] >>
            Cases_on `(EL d bb.bb_instructions).inst_opcode` >>
            qpat_assum `(EL d bb.bb_instructions).inst_opcode = _`
              (fn th => PURE_REWRITE_TAC [th]) >>
            simp[NoAsms, decodeAbortDefsTheory.pure_decode_opcode_def,
                 decodeAbortDefsTheory.operand_only_opcode_def]) >>
         `hi < LENGTH bb.bb_instructions` by fs[Abbr `ready`] >>
         `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= lo` by
           (rpt strip_tac >> `rp <= d` by
              metis_tac[fmp_stage_past_root, listTheory.MEM] >> decide_tac) >>
         `!rl rp. fmp_stage_root_at infos ctx fn lbl = SOME (rl,rp) ==> rp <= lo` by
           (rpt strip_tac >> `rp <= d` by metis_tac[fmp_decode_after_root] >> decide_tac) >>
         drule_all fmp_decode_interval_writes >> simp[IgnAsm `pos = _`]) >>
      irule readWindowTransportTheory.read_window_kept_intervals >>
      qexistsl_tac [`fn_ir_vars fn`, `ready`, `bb.bb_instructions`] >>
      qpat_assum `Abbrev (ready = _)`
        (fn th => FULL_SIMP_TAC bool_ss [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
      rpt conj_tac >> metis_tac[]) >>
  `k <= m` by fs[decodeAbortDefsTheory.read_window_anchored_def] >>
  `!d. d <= m-k ==> pos (k+d) = pos k + d` by
    (Induct >- simp[] >> strip_tac >>
     `d <= m-k /\ k <= k+d /\ k+d <= m` by decide_tac >>
     `ready (k+d)` by
       (drule_all (Q.INST [`i` |-> `k+d`] readWindowTransportTheory.read_window_opcodes) >>
        simp[Abbr `ready`, NoAsms]) >>
     `pos (SUC (k+d)) = SUC (pos (k+d))` by
       (qpat_assum `!i. _ ==> _ /\ _ /\ pos (SUC i) = _` (qspec_then `k+d` mp_tac) >>
        fs[Abbr `ready`, IgnAsm `pos = _`]) >>
     `k + SUC d = SUC (k+d)` by decide_tac >>
     pure_rewrite_tac[arithmeticTheory.ADD_CLAUSES] >> metis_tac[arithmeticTheory.ADD_CLAUSES]) >>
  `k + (m-k) = m` by decide_tac >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Triviality fmp_decode_replay_read:
  wf_function fn /\ make_ssa_input_ok fn /\ fn_inst_wf fn /\ pre_fmp_syntax_ok fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions /\
  u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\ t.vs_inst_idx = pos k /\
  (!v x. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
              lbl (fmp_erased_index bb.bb_instructions k)) /\
         lookup_var v u = SOME x ==> lookup_var v t = SOME x) /\
  read_window_anchored bb.bb_instructions k m /\
  step_inst_base (EL k bb.bb_instructions) u = OK u1 /\
  (EL k bb.bb_instructions).inst_outputs = [out] /\
  (!v. pure_decode_run (TAKE (m-k) (DROP (SUC k) bb.bb_instructions))
          (update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx)) ==>
  decode_abort_prefix_at bb' t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < m /\ m < LENGTH bb.bb_instructions /\
   MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    fs[decodeAbortDefsTheory.read_window_anchored_def] >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  `bb_well_formed bb /\ inst_wf (EL k bb.bb_instructions)` by
    (imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
     fs[wf_function_def, fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  drule_all fmp_decode_read_anchors >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `k`] fmp_decode_code_position) >>
  impl_tac >- (simp[MEM] >> fs[MEM]) >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`i` |-> `k`, `live` |->
    `\j v. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      lbl (fmp_erased_index bb.bb_instructions j))`] fmp_decode_code_live)) >>
  impl_tac >- (simp[] >> rpt strip_tac >> gvs[MEM]) >> strip_tac >>
  `!op x. MEM op (EL k bb.bb_instructions).inst_operands /\ eval_operand op u = SOME x ==>
          eval_operand op t = SOME x` by
    (mp_tac (Q.INST [`i` |-> `EL k bb.bb_instructions`, `u` |-> `u`, `t` |-> `t`]
       fmp_decode_operand_values) >>
     impl_tac >- metis_tac[] >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`i` |-> `EL k bb.bb_instructions`] fmp_decode_step_values) >>
  impl_tac >- (simp[MEM] >> fs[MEM]) >> strip_tac
  >- metis_tac[listTheory.NOT_CONS_NIL] >>
  `out' = out` by metis_tac[listTheory.CONS_11] >>
  qpat_x_assum `out' = out` SUBST_ALL_TAC >>
  `m-k = pos m - pos k` by decide_tac >>
  PURE_REWRITE_TAC [decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [th]))
    [`t.vs_inst_idx = pos k`, `EL (pos k) bb'.bb_instructions = _`] >>
  ASM_SIMP_TAC bool_ss [IgnAsm `pos = _`, IgnAsm `pos m = _`] >>
  qexistsl_tac [`pos m`, `update_var out result t`, `out`] >>
  qpat_assum `read_window_anchored bb'.bb_instructions _ _`
    (fn th => SIMP_TAC bool_ss [th]) >> gen_tac >>
  map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [GSYM th]))
    [`m-k = pos m - pos k`, `pos (SUC k) = SUC (pos k)`] >>
  qabbrev_tac `read_source = update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx` >>
  qabbrev_tac `read_target =
    update_var out v (update_var out result t) with vs_inst_idx := pos (SUC k)` >>
  irule (Q.INST [`k` |-> `SUC k`] fmp_decode_pure_code) >>
  qexistsl_tac [`bb`, `ctx`, `fn`, `fn'`, `infos`, `lbl`, `m-k`, `runner`, `read_source`] >>
  `SUC k + (m-k) <= LENGTH bb.bb_instructions` by decide_tac >>
  `pure_decode_run (TAKE (m-k) (DROP (SUC k) bb.bb_instructions)) read_source` by
    (qpat_assum `!v. pure_decode_run _ _` (qspec_then `v` mp_tac) >>
     simp[Abbr `read_source`, NoAsms]) >>
  simp[Abbr `read_source`, Abbr `read_target`, update_var_def, FUPDATE_EQ, IgnAsm `pos = _`,
       IgnAsm `pos m = _`, IgnAsm `m-k = _`] >>
  rpt strip_tac >> fs[lookup_var_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem fmp_stage_decode_prefix_structural:
  wf_function fn /\ make_ssa_input_ok fn /\ fn_inst_wf fn /\ pre_fmp_syntax_ok fn /\
  active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\ decode_stop G tn fn s ==>
  decode_abort_prefix_at bb' t /\ get_instruction bb' t.vs_inst_idx = SOME inst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ inst = EL s.vs_inst_idx bb.bb_instructions` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `bb_well_formed bb` by
    (drule venomExecProofsTheory.lookup_block_MEM >> fs[wf_function_def, EVERY_MEM]) >>
  Q.SUBGOAL_THEN `pure_decode_opcode inst.inst_opcode \/
                  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` assume_tac
  >- (drule decodeStopReachTheory.decode_frame_window >> simp[MEM] >> metis_tac[]) >>
  qpat_x_assum `fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn th =>
    qpat_x_assum `fmp_frame_rel sm fmp0 raw0 _ _ lo restored fn _ PG G tn.t_var s t`
      (strip_assume_tac o SIMP_RULE bool_ss [fmp_frame_rel_def, LET_THM, th,
                                            optionTheory.option_case_def])) >>
  rename1 `fmp_stage_lowered infos ctx runner fn lowered` >>
  `lowered = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `lowered = fn'` SUBST_ALL_TAC >>
  qabbrev_tac `k = s.vs_inst_idx` >>
  qabbrev_tac `lbl = s.vs_current_bb` >>
  qabbrev_tac `pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions` >>
  `lookup_block lbl fn'.fn_blocks = SOME bb'` by fs[Abbr `lbl`] >>
  `inst = EL k bb.bb_instructions` by simp[Abbr `k`] >>
  Q.SUBGOAL_THEN `pure_decode_opcode (EL k bb.bb_instructions).inst_opcode \/
                  MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` assume_tac
  >- (qpat_assum `inst = EL k bb.bb_instructions` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
     lbl bb.bb_instructions` by simp[Abbr `pos`] >>
  drule_all fmp_decode_code_position >> strip_tac >>
  `(s.vs_current_bb,s.vs_inst_idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
    (qpat_x_assum `(lbl,k) NOTIN FDOM _` mp_tac >>
     simp[Abbr `lbl`, Abbr `k`, NoAsms]) >>
  `t.vs_inst_idx = pos k` by
    (qpat_x_assum `t.vs_inst_idx = _` mp_tac >>
     simp[Abbr `pos`, Abbr `lbl`, Abbr `k`]) >>
  reverse conj_tac
  >- (PURE_REWRITE_TAC [get_instruction_def] >>
      map_every (fn q => qpat_assum q (fn th => SIMP_TAC bool_ss [th]))
        [`t.vs_inst_idx = pos k`, `pos k < LENGTH bb'.bb_instructions`,
         `EL (pos k) bb'.bb_instructions = _`, `inst = EL k bb.bb_instructions`]) >>
  qpat_assum `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp` (fn sites =>
    qpat_assum `fmp_env_rel sm fn _ G tn.t_var s t` (fn env =>
      mp_tac (MATCH_MP fmp_decode_relocated_state (CONJ sites env)))) >>
  disch_then (qx_choosel_then [`reloc`, `u`] strip_assume_tac) >>
  `u.vs_labels = t.vs_labels /\ u.vs_call_ctx = s.vs_call_ctx /\
   u.vs_returndata = s.vs_returndata /\ u.vs_code = s.vs_code /\
   u.vs_data_section = s.vs_data_section /\ u.vs_memory = t.vs_memory` by
    (qpat_assum `u with vs_vars := _ = t` (fn th =>
       map_every (fn field => mp_tac (SIMP_RULE (srw_ss()) [] (Q.AP_TERM field th)))
         [`venom_state_vs_labels`, `venom_state_vs_call_ctx`, `venom_state_vs_returndata`,
          `venom_state_vs_code`, `venom_state_vs_data_section`, `venom_state_vs_memory`]) >>
     metis_tac[]) >>
  qpat_x_assum `decode_stop G tn fn s` (strip_assume_tac o REWRITE_RULE [decode_stop_def]) >>
  qpat_x_assum `decode_prefix_reloc_ok G tn fn s`
    (qx_choose_then `raw_bb` strip_assume_tac o REWRITE_RULE [decode_prefix_reloc_ok_def]) >>
  `raw_bb = bb` by metis_tac[markerTheory.Abbrev_def, optionTheory.SOME_11] >>
  qpat_x_assum `raw_bb = bb` SUBST_ALL_TAC >>
  qpat_x_assum `!reloc t. _ ==> if _ then _ else _`
    (qspecl_then [`reloc`, `u`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  qpat_assum `Abbrev (k = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qpat_assum `MEM (EL k bb.bb_instructions).inst_opcode _` (fn opth =>
        qpat_assum `k < LENGTH bb.bb_instructions` (fn nth => SIMP_TAC bool_ss [opth,nth])) >>
      disch_then (qx_choosel_then [`m`, `u1`, `out`] strip_assume_tac) >>
      mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `bb` |-> `bb`, `bb'` |-> `bb'`,
        `lbl` |-> `lbl : string`, `pos` |-> `pos : num -> num`, `k` |-> `k`,
        `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `u` |-> `u`,
        `u1` |-> `u1`, `out` |-> `out`, `m` |-> `m`, `t` |-> `t`] fmp_decode_replay_read) >>
      impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_assum `~MEM (EL k bb.bb_instructions).inst_opcode _`
    (fn th => SIMP_TAC bool_ss [th]) >> disch_tac >>
  PURE_REWRITE_TAC [decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  map_every (fn q => qpat_assum q (fn th => SIMP_TAC bool_ss [th]))
    [`t.vs_inst_idx = pos k`, `EL (pos k) bb'.bb_instructions = _`,
     `~MEM (EL k bb.bb_instructions).inst_opcode _`] >>
  qabbrev_tac `n = LENGTH bb.bb_instructions - k` >>
  qabbrev_tac `target_count = n + LENGTH bb'.bb_instructions` >>
  `pure_decode_run (TAKE n (DROP k bb.bb_instructions)) u` by
    (qpat_assum `pure_decode_run (DROP k bb.bb_instructions) u` mp_tac >>
     simp[Abbr `n`, LENGTH_DROP, TAKE_LENGTH_TOO_LONG, NoAsms]) >>
  `k+n <= LENGTH bb.bb_instructions /\ n <= target_count` by
    (simp[Abbr `n`, Abbr `target_count`, NoAsms] >> decide_tac) >>
  `pure_decode_run (TAKE target_count (DROP (pos k) bb'.bb_instructions)) t` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `bb` |-> `bb`, `bb'` |-> `bb'`,
       `lbl` |-> `lbl : string`, `pos` |-> `pos : num -> num`, `k` |-> `k`,
       `n` |-> `n`, `target_count` |-> `target_count`,
       `infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`, `u` |-> `u`,
       `t` |-> `t`] fmp_decode_pure_code) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `pure_decode_run (TAKE target_count _) t` mp_tac >>
  `LENGTH (DROP (pos k) bb'.bb_instructions) <= target_count` by
    (simp[LENGTH_DROP, Abbr `target_count`, NoAsms] >> decide_tac) >>
  qpat_assum `LENGTH (DROP (pos k) bb'.bb_instructions) <= target_count` (fn th =>
    SIMP_TAC bool_ss [th, TAKE_LENGTH_TOO_LONG])
QED

Theorem fmp_stage_decode_prefix:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\ decode_stop G tn fn s ==>
  decode_abort_prefix_at bb' t /\ get_instruction bb' t.vs_inst_idx = SOME inst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_def] >>
  drule_all_then ACCEPT_TAC fmp_stage_decode_prefix_structural
QED
