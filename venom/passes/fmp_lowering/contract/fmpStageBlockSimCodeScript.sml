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
