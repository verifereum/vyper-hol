(*
 * FmpLowering's stage simulation at block level: the entry into a block
 * after a jump, and one source exec_block from a related point matched by
 * the target's block run.  The INVOKE case is the hypothesis
 * fmp_invoke_sim, which the runner induction (fmpStageRunner) discharges.
 *
 * TOP-LEVEL:
 *   fmp_stage_block_entry - a jump's block entry keeps the relation
 *   fmp_stage_block_sim   - one exec_block, from a point before its restores
 *)
Theory fmpStageBlockSim
Ancestors
  fmpStageBlockSimEntryShape fmpStageBlockSimEntryAssembly cfgHelpers fnFrameStepsPhi
  fmpStageOpSteps fmpStageFmpSteps fmpStageRetStep fmpStageBlockSimCode fmpStageControl
  fmpStageOpBase fmpStageRel ptrStaticDiscipline o1PassContract ptrDiscipline
  contextCodegenRel fmpReclaimDefs fmpAnalysisDefs passSimulationDefs
  venomExecProofs venomInstProofs venomStepProps venomWf venomExecSemantics
  venomState venomInst finite_map words list
  dftGasRequestObservation o1LowerDloadShared o1LowerDloadRequestForward
  concretizePtrObservationInterface passSharedFrame
  fmpStageOpFrame fmpStageOpSimPureCopy o1LowerDloadJointAssign
  fmpStageOpFrameForwardFetch fmpStageOpFrameForwardScalars
  frameViewFacts unitShapeDefs o1LowerDloadRelocationKernel opcodeClass
  livenessDefs pointerConfinedDefs
  dftGasToListReachBoundary returndataForwardReadback lowerDloadConfiguredOrigins
  frameReachableAssignAlias

Theorem fmp_stage_block_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  ?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 lo t1 ts
Proof
  strip_tac >>
  drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ first_block_no_preds fn /\ all_reachable fn` by
    fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  drule_all fmp_entry_jump_edge >> strip_tac >>
  drule_all fmp_entry_jump_dfs >> strip_tac >>
  rename1 `lookup_block sb.vs_current_bb fn.fn_blocks = SOME cb` >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     simp[enters_block_def, jump_to_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `?infos ctx runner. fmp_stage_lowered infos ctx runner fn fn'` by
    (fs[fmp_stage_rel_def, fmp_frame_rel_def] >> metis_tac[]) >>
  drule fmp_entry_block_phis >> disch_then (qspec_then `bb` mp_tac) >>
  impl_tac >- gvs[] >> strip_tac >>
  `EL sb.vs_inst_idx cb.bb_instructions = bi` by
    (irule active_inst_unique >> qexistsl_tac [`fn`, `sb`] >>
     fs[venomWfTheory.wf_function_def] >>
     irule contextCodegenRelPropsTheory.lookup_instruction_active >> qexists_tac `cb` >>
     simp[get_instruction_def] >> decide_tac) >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) cb.bb_label)` by
    (irule bb_succs_in_cfg_succs >>
     fs[venomWfTheory.wf_function_def]) >>
  irule fmp_entry_stage_from_geometry >>
  goal_assum (drule_at Any) >>
  simp[] >> rpt conj_tac
  >- (qexists_tac `bb'` >> gvs[] >> rpt conj_tac >>
      FIRST [rpt gen_tac >> strip_tac >> conj_tac
             >- metis_tac[fmp_entry_root_label] >>
             irule fmp_entry_phi_tidx >> simp[],
             metis_tac[phi_eval_collect]])
  >- metis_tac[] >>
  qexistsl_tac [`C`, `k`, `rpolicy`, `vs`, `vs'`] >> gvs[]
QED

(* ===== Glue: one exec_block, block-local facts ===== *)

Theorem fmp_stage_rel_cur[local]:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  t.vs_current_bb = s.vs_current_bb /\ t.vs_halted = s.vs_halted
Proof
  simp[fmp_stage_rel_def, fmp_frame_rel_def] >> strip_tac >> gvs[]
QED

Theorem exec_block_not_error_idx[local]:
  !kf ctx b st r. exec_block kf ctx b st = r /\ (!e. r <> Error e) ==>
  st.vs_inst_idx < LENGTH b.bb_instructions
Proof
  rpt gen_tac >> CCONTR_TAC >> gvs[] >>
  qpat_x_assum `!e. _` mp_tac >>
  gvs[Once exec_block_def, get_instruction_def]
QED

Theorem fmp_stage_result_not_error[local]:
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' ==>
  !e. r' <> Error e
Proof
  Cases_on `r` >> simp[fmp_stage_result_def, dead_result_rel_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `r'` >> gvs[]
QED

(* Source: a non-terminator's OK step continues the block. *)
(* Target: a step followed by the rest of the block, at one fuel. *)
Theorem exec_block_target_step[local]:
  bb_well_formed b /\ get_instruction b st.vs_inst_idx = SOME i /\
  step_inst k1 ctx i st = OK st1 /\ k1 <= kf /\
  exec_block kf ctx b (st1 with vs_inst_idx := SUC st.vs_inst_idx) = r /\
  (!e. r <> Error e) ==>
  exec_block kf ctx b st = r
Proof
  strip_tac >>
  drule_all exec_block_not_error_idx >> simp[] >> strip_tac >>
  `~is_terminator i.inst_opcode` by
    (strip_tac >> gvs[bb_well_formed_def, get_instruction_def] >>
     `st.vs_inst_idx = PRE (LENGTH b.bb_instructions)` by
       (first_x_assum irule >> gvs[]) >>
     Cases_on `b.bb_instructions` >> gvs[]) >>
  `step_inst kf ctx i st = OK st1` by
    (drule_then (qspec_then `kf` mp_tac)
       (CONJUNCT1 venomExecProofsTheory.fuel_mono) >> simp[]) >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
  asm_simp_tac (srw_ss()) []
QED

(* Target: a step that halts or aborts ends the block. *)
(* Target: a straight-line run of non-final instructions. *)
Theorem exec_block_target_run[local]:
  (!k. fmp_target_run k C' name t n t1) /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME b /\
  exec_block kf C' b t1 = r /\ (!e. r <> Error e) ==>
  exec_block kf C' b t = r
Proof
  strip_tac >>
  drule_all exec_block_not_error_idx >> strip_tac >>
  first_x_assum (qspec_then `kf` assume_tac) >>
  `t1.vs_inst_idx = t.vs_inst_idx + n` by gvs[fmp_target_run_def] >>
  drule fmp_target_run_exec_block >> simp[]
QED

Theorem fmp_ordinary_revert_read[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode = REVERT /\ ~in_revert_forward fn s /\
  inst.inst_operands = [off; sz] /\
  eval_operand off s = SOME x /\ eval_operand sz s = SOME l ==>
  ?y. eval_operand off t = SOME y /\ eval_operand sz t = SOME l /\
      read_memory (w2n y) (w2n l) t = read_memory (w2n x) (w2n l) s
Proof
  strip_tac >> drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `FDOM G SUBSET fn_pv P fn` by metis_tac[fmpStageOpBaseTheory.fmp_stage_prov_support] >>
  `ptr_use_ok P (fn_pv P fn) inst` by
    (fs[EVERY_MEM, ptrStaticDisciplineTheory.fn_static_ptr_ok_def] >>
     `ptr_use_static_ok P (fn_pv P fn) inst` by metis_tac[] >>
     fs[ptr_use_ok_def, ptrStaticDisciplineTheory.ptr_use_static_ok_def]) >>
  `op_prov G sz = NONE` by
    metis_tac[concretizePtrObservationInterfaceTheory.ptr_terminal_length_prov] >>
  `op_taint tn sz = {} /\ op_taint tn off = {}` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >>
     strip_tac >>
     conj_tac
     >- (qpat_x_assum `!op. _` (qspec_then `sz` mp_tac) >> simp[]) >>
     qpat_x_assum `!op. _` (qspec_then `off` mp_tac) >> simp[]) >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by
    gvs[unitShapeDefsTheory.retpc_use_ok_def] >>
  `MEM sz inst.inst_operands /\ MEM off inst.inst_operands` by simp[] >>
  `(!v. sz = Var v ==> ~retpc_var fn v) /\
   (!v. off = Var v ==> ~retpc_var fn v)` by
    metis_tac[fmpStageOpSimMemReadsTheory.fmp_mem_operand_non_retpc] >>
  `eval_operand sz t = SOME l` by
    (drule_all fmpStageOpSimMemSupportTheory.fmp_mem_operand_clean >> simp[]) >>
  `?ops. mem_read_ops inst = SOME ops /\ ops.iao_ofst = off` by
    simp[memLocDefsTheory.mem_read_ops_def] >>
  `MEM (w2n x,w2n l) (source_memory_read_ranges inst s)` by
    simp[contextCodegenRelTheory.source_memory_read_ranges_def,
         contextCodegenRelTheory.memory_range_of_operands_def] >>
  drule_all fmpStageOpSimMemSupportTheory.fmp_mem_read_operand_range >> strip_tac >>
  qexists_tac `y` >> simp[] >>
  irule LIST_EQ >> simp[o1LowerDloadRangeTransportTheory.ld_read_memory_length] >>
  rpt strip_tac >>
  `w2n x + x' NOTIN tn.t_mem` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >> strip_tac >>
     qpat_x_assum `!off len i. _` (qspecl_then [`w2n x`, `w2n l`, `w2n x+x'`] mp_tac) >>
     asm_simp_tac (srw_ss()) [arithmeticTheory.ADD_ASSOC] >> simp[]) >>
  sym_tac >> irule o1LowerDloadRangeTransportTheory.ld_memory_agree_slice_element >>
  simp[] >> qexistsl_tac [`eom`,`tn.t_mem`,`fmp_ld_sites sm`] >>
  gvs[fmp_stage_rel_def] >> metis_tac[]
QED

Theorem fmp_payload_operand_back[local]:
  step_inst k C i s = OK t /\ step_back_assign i p = SOME old ==>
  eval_operand p t = eval_operand old s
Proof
  strip_tac >> Cases_on `p` >> gvs[contextCodegenRelTheory.step_back_assign_def,
                                  eval_operand_def]
  >- (rename1 `lookup_var v t = _` >> Cases_on `MEM v i.inst_outputs` >>
      gvs[AllCaseEqs()]
      >- (fs[o1LowerDloadJointAssignTheory.ld_assign_success_iff] >>
          gvs[eval_operand_def, lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
      simp[eval_operand_def, lookup_var_def] >>
      metis_tac[fnAliasStepTheory.step_inst_ok_non_output_lookup]) >>
  metis_tac[venomExecPropsTheory.step_inst_preserves_labels_always]
QED

Theorem fmp_payload_alias_next[local]:
  get_instruction bb s.vs_inst_idx = SOME i /\ step_inst k C i s = OK t /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) ==>
  !p q. same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `TAKE (SUC s.vs_inst_idx) bb.bb_instructions =
   SNOC i (TAKE s.vs_inst_idx bb.bb_instructions)` by
    gvs[get_instruction_def, AllCaseEqs(), rich_listTheory.TAKE_SUC_BY_TAKE] >>
  simp[REVERSE_SNOC, instIdxIndepTheory.eval_op_inst_idx] >>
  rpt gen_tac >> Cases_on `p = q` >> simp[contextCodegenRelTheory.same_after_assigns_def] >>
  Cases_on `step_back_assign i p` >> Cases_on `step_back_assign i q` >>
  simp[] >> strip_tac >>
  drule_all fmp_payload_operand_back >> disch_then (fn th => simp[th]) >>
  metis_tac[fmp_payload_operand_back]
QED

Theorem fmp_payload_forward_slice[local]:
  revert_forward_pair bb s.vs_inst_idx j /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_operands = [dst;src;sz] /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?off len. eval_operand src s = SOME off /\ eval_operand sz s = SOME len /\
    se.vs_returndata = TAKE (w2n len) (DROP (w2n off) s.vs_returndata)
Proof
  strip_tac >> drule lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >>
  strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions = a::(mid ++ b::post) /\
   TAKE s.vs_inst_idx bb.bb_instructions = pre` by
    (simp[DROP_APPEND, rich_listTheory.TAKE_APPEND] >>
     `LENGTH pre - (LENGTH pre + SUC (LENGTH mid)) = 0` by decide_tac >> simp[]) >>
  `get_instruction bb s.vs_inst_idx = SOME a /\
   DROP (SUC s.vs_inst_idx) bb.bb_instructions = mid ++ b::post` by
    (`s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
     drule rich_listTheory.DROP_BY_DROP_SUC >> gvs[get_instruction_def]) >> gvs[] >>
  irule exec_block_returndatacopy_assign_revert >>
  rpt (goal_assum (drule_at Any)) >> simp[] >> metis_tac[]
QED

Theorem fmp_payload_forward_read[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETURNDATACOPY /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  exec_block k C bb s = Abort Revert_abort se /\
  exec_block k C' bb' t = Abort Revert_abort te ==>
  te.vs_returndata = se.vs_returndata
Proof
  strip_tac >>
  drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by
    (drule_all fmpStageOpFrameForwardFetchTheory.fmp_forward_fetch >>
     strip_tac >> gvs[] >> first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `?j'. revert_forward_pair bb' t.vs_inst_idx j'` by
    (qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [fmp_stage_rel_def]) >> strip_tac >> gvs[] >>
     qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [fmp_frame_rel_def]) >> strip_tac >> gvs[] >>
     drule_all fmpStageCoverMemTheory.fmp_stage_forward_lift >> strip_tac >> gvs[] >>
     metis_tac[]) >>
  `?dst src sz. inst.inst_operands = [dst;src;sz]` by
    (fs[contextCodegenRelTheory.revert_forward_pair_def] >> metis_tac[]) >>
  `in_revert_forward fn s` by
    (simp[contextCodegenRelTheory.in_revert_forward_def,
          contextCodegenRelTheory.revert_forward_at_def] >> metis_tac[]) >>
  drule_all fmpStageOpFrameForwardScalarsTheory.fmp_forward_copy_scalars >>
  strip_tac >>
  `s.vs_returndata = t.vs_returndata` by fs[fmp_stage_rel_def] >>
  drule_all (Q.INST [`C` |-> `C'`, `bb` |-> `bb'`, `s` |-> `t`, `se` |-> `te`]
    fmp_payload_forward_slice) >> strip_tac >>
  qpat_x_assum `exec_block k C' bb' t = _` kall_tac >>
  drule_all fmp_payload_forward_slice >> strip_tac >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem fmp_payload_alias_insts[local]:
  !xs s asms. run_insts k C xs s = OK t /\
    (!p q. same_after_assigns asms p q ==> eval_operand p s = eval_operand q s) ==>
    !p q. same_after_assigns (REVERSE xs ++ asms) p q ==>
          eval_operand p t = eval_operand q t
Proof
  Induct >- simp[analysisSimDefsTheory.run_insts_def] >>
  rpt gen_tac >> simp[analysisSimDefsTheory.run_insts_def, REVERSE_DEF] >>
  Cases_on `step_inst k C h s` >> simp[] >> strip_tac >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  qpat_x_assum `!s asms. _` (qspecl_then [`v`, `h::asms`] mp_tac) >>
  simp[] >> (impl_tac
    >- (rpt gen_tac >> Cases_on `p = q` >> simp[contextCodegenRelTheory.same_after_assigns_def] >>
        Cases_on `step_back_assign h p` >> Cases_on `step_back_assign h q` >>
        simp[] >> strip_tac >> metis_tac[fmp_payload_operand_back])) >>
  simp[]
QED

Theorem fmp_payload_alias_run[local]:
  fmp_target_run k C' name t n u /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) ==>
  !p q. same_after_assigns (REVERSE (TAKE u.vs_inst_idx bb'.bb_instructions)) p q ==>
    eval_operand p u = eval_operand q u
Proof
  strip_tac >> gvs[fmp_target_run_def] >>
  `TAKE (n + t.vs_inst_idx) bb'.bb_instructions =
   TAKE t.vs_inst_idx bb'.bb_instructions ++ TAKE n (DROP t.vs_inst_idx bb'.bb_instructions)` by
    (qspec_then `n` (fn th => pure_once_rewrite_tac[th]) arithmeticTheory.ADD_COMM >>
     simp[TAKE_SUM]) >>
  simp[REVERSE_APPEND, instIdxIndepTheory.eval_op_inst_idx] >>
  qspecl_then [`TAKE n (DROP t.vs_inst_idx bb'.bb_instructions)`, `t`,
              `REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)`]
    mp_tac (Q.INST [`C` |-> `C'`, `t` |-> `t1`] fmp_payload_alias_insts) >> simp[]
QED

Theorem fmp_payload_corridor_position[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) ==>
  (in_revert_forward fn s <=> ?j. revert_forward_pair bb s.vs_inst_idx j) /\
  (in_revert_forward fn s ==> inst.inst_opcode = RETURNDATACOPY)
Proof
  strip_tac >>
  `!p j. revert_forward_pair bb p j ==> p < j` by
    simp[contextCodegenRelTheory.revert_forward_pair_def] >>
  `!p. ~revert_forward_pair bb p s.vs_inst_idx` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  `in_revert_forward fn s <=> ?j. revert_forward_pair bb s.vs_inst_idx j` by
    simp[contextCodegenRelTheory.in_revert_forward_def,
         contextCodegenRelTheory.revert_forward_at_def] >>
  simp[] >>
  simp[contextCodegenRelTheory.revert_forward_pair_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem fmp_step_revert_payload[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> INVOKE /\ ~in_revert_forward fn s /\
  step_inst k C inst s = Abort Revert_abort se /\
  step_inst k C' inst t = Abort Revert_abort te ==>
  te.vs_returndata = se.vs_returndata
Proof
  strip_tac >> Cases_on `inst.inst_opcode = REVERT`
  >- (qpat_x_assum `step_inst k C inst s = _` mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
      strip_tac >> gvs[] >> drule_all fmp_ordinary_revert_read >> strip_tac >>
      qpat_x_assum `step_inst k C' inst t = _` mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs, GSYM read_memory_def,
           revert_state_def, set_returndata_def] >>
      strip_tac >> gvs[]) >>
  `~is_terminator inst.inst_opcode` by
    (drule step_inst_abort_opcodes >> rpt strip_tac >>
     gvs[is_terminator_def, step_inst_non_invoke,
         step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  `se.vs_returndata = [] /\ te.vs_returndata = []` by
    (conj_tac
     >- (irule step_inst_base_abort_returndata >>
         qexistsl_tac [`Revert_abort`, `inst`, `s`] >> gvs[step_inst_non_invoke]) >>
     irule step_inst_base_abort_returndata >>
     qexistsl_tac [`Revert_abort`, `inst`, `t`] >> gvs[step_inst_non_invoke]) >>
  simp[]
QED

Theorem fmp_forward_position_next[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ ~in_revert_forward fn s /\
  (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) ==>
  !p j. revert_forward_pair bb p j ==>
    ~(p < SUC s.vs_inst_idx /\ SUC s.vs_inst_idx <= j)
Proof
  rpt strip_tac >> Cases_on `p = s.vs_inst_idx`
  >- (gvs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  `p < s.vs_inst_idx /\ s.vs_inst_idx <= j` by decide_tac >> metis_tac[]
QED

Theorem dead_result_stage_result[local]:
  dead_result_rel D r r' /\
  (!se te. r = Abort Revert_abort se /\ r' = Abort Revert_abort te ==>
     te.vs_returndata = se.vs_returndata) /\
  (!a se a' te. r = Abort a se /\ r' = Abort a' te ==>
     LIST_REL (request_agree_except D) se.vs_requests te.vs_requests) ==>
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[fmp_stage_result_def, dead_result_rel_def] >> metis_tac[]
QED

Theorem fmp_step_abort_requests[local]:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> INVOKE /\
  step_inst k C inst s = Abort a se /\
  step_inst k' C' inst t = Abort a' te ==>
  LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  strip_tac >>
  `se.vs_requests = s.vs_requests /\ te.vs_requests = t.vs_requests` by
    metis_tac[dftGasRequestObservationTheory.step_inst_abort_requests] >>
  gvs[fmp_stage_rel_def, ld_shared_agree_def]
QED

Theorem fmp_forward_abort_requests[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETURNDATACOPY /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  exec_block k C bb s = Abort a se /\
  exec_block k C' bb' t = Abort a' te ==>
  LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  strip_tac >> drule_all fmpStageOpFrameForwardFetchTheory.fmp_forward_fetch >>
  strip_tac >> gvs[] >>
  `se.vs_requests = s.vs_requests` by
    (irule ld_forward_fetch_abort_requests >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `te.vs_requests = t.vs_requests` by
    (irule ld_forward_fetch_abort_requests >>
     goal_assum (drule_at Any) >> qexistsl_tac [`bb`, `j`, `s`] >>
     simp[arithmeticTheory.ADD_COMM]) >>
  gvs[fmp_stage_rel_def, ld_shared_agree_def]
QED

(* The source's next instruction after a non-terminator's OK step. *)
Theorem source_next_active[local]:
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode <> INVOKE /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~is_terminator inst.inst_opcode /\
  step_inst k C inst s = OK s1 /\ exec_block k C bb s = r /\ terminates r ==>
  ?i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
       frame_reachable vs C stk PG (step_prov PG G inst s1)
         (step_taint inst s s1 tn) fn i2
         (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
       exec_block k C bb (s1 with vs_inst_idx := SUC s.vs_inst_idx) = r /\
       s1.vs_current_bb = s.vs_current_bb /\ s1.vs_halted = s.vs_halted /\
       s.vs_inst_idx < LENGTH bb.bb_instructions
Proof
  strip_tac >>
  `exec_block k C bb (s1 with vs_inst_idx := SUC s.vs_inst_idx) = r` by
    metis_tac[blockSimHelpersTheory.exec_block_step] >>
  `!e. r <> Error e` by metis_tac[o1PassLiftTheory.terminates_not_error] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qspecl_then [`k`,`C`,`bb`,`s1 with vs_inst_idx := SUC s.vs_inst_idx`,
                  `r`] mp_tac exec_block_not_error_idx >> simp[]) >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
  drule venomStepPropsTheory.step_inst_ok_halted >> strip_tac >>
  `active_inst fn (EL (SUC s.vs_inst_idx) bb.bb_instructions)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
     qexists_tac `bb` >> simp[get_instruction_def]) >>
  qexists_tac `EL (SUC s.vs_inst_idx) bb.bb_instructions` >> simp[] >>
  irule frame_reachable_next >> simp[] >> metis_tac[]
QED

(* The induction step: the source goes on at the next index, and the
   target reaches the related state by a fuel-monotone prefix. *)
Theorem fmp_stage_block_succ[local]:
  !s1 t2.
  (!q. exec_block k C' bb' t2 = q /\ (!e. q <> Error e) ==>
       exec_block k C' bb' t = q) /\
  (?i2 G2 tn2 sm2 lo2.
     frame_reachable vs C stk PG G2 tn2 fn i2
       (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
     active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
     fmp_stage_rel D C' sm2 fmp0 raw0 eom F stk PG G2 tn2 fn
       (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo2 t2 ts) /\
  (!s2 t2 sm2 lo2 G2 tn2 i2 r2.
     LENGTH bb.bb_instructions - s2.vs_inst_idx <
       LENGTH bb.bb_instructions - s.vs_inst_idx /\
     frame_reachable vs C stk PG G2 tn2 fn i2 s2 /\ active_inst fn i2 s2 /\
     ~s2.vs_halted /\
     fmp_stage_rel D C' sm2 fmp0 raw0 eom F stk PG G2 tn2 fn s2 lo2 t2 ts /\
     lookup_block s2.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t2.vs_current_bb fn'.fn_blocks = SOME bb' /\
     (!p q. same_after_assigns (REVERSE (TAKE t2.vs_inst_idx bb'.bb_instructions)) p q ==>
        eval_operand p t2 = eval_operand q t2) /\
     (!p j. revert_forward_pair bb p j ==> ~(p < s2.vs_inst_idx /\ s2.vs_inst_idx <= j)) /\
     exec_block k C bb s2 = r2 /\ terminates r2 ==>
     ?q2. exec_block k C' bb' t2 = q2 /\
       fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r2 q2 /\
       (!se te. r2 = Abort Revert_abort se /\ q2 = Abort Revert_abort te ==>
          te.vs_returndata = se.vs_returndata)) /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  s1.vs_current_bb = s.vs_current_bb /\ ~s1.vs_halted /\
  exec_block k C bb (s1 with vs_inst_idx := SUC s.vs_inst_idx) = r /\
  terminates r /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!p q. same_after_assigns (REVERSE (TAKE t2.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t2 = eval_operand q t2) /\
  (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) /\ ~in_revert_forward fn s ==>
  ?q. exec_block k C' bb' t = q /\
       fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r q /\
       (!se te. r = Abort Revert_abort se /\ q = Abort Revert_abort te ==>
          te.vs_returndata = se.vs_returndata)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac fmp_forward_position_next >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  drule fmp_stage_rel_cur >> strip_tac >>
  qpat_assum `!s2 t2 sm2 lo2 G2 tn2 i2 r2. _` (qspecl_then [`s1 with vs_inst_idx := SUC s.vs_inst_idx`,
    `t2`, `sm2`, `lo2`, `G2`, `tn2`, `i2`, `r`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[] >> drule fmp_stage_result_not_error >> strip_tac >> gvs[]
QED

(* Source: a step that doesn't continue ends the block with its result. *)
(* exec_block_propagate's four non-OK cases under one hypothesis. *)
Theorem exec_block_source_stop[local]:
  get_instruction b st.vs_inst_idx = SOME i /\
  step_inst kf ctx i st = q /\ (!x. q <> OK x) ==>
  exec_block kf ctx b st = q
Proof
  rpt strip_tac >> Cases_on `q` >> gvs[] >>
  metis_tac[blockSimHelpersTheory.exec_block_propagate]
QED

(* Target: a dead step ends the block with its result. *)
Theorem exec_block_target_dead_rel[local]:
  get_instruction b st.vs_inst_idx = SOME i /\
  step_inst kf ctx i st = q /\ dead_result_rel D r q ==>
  exec_block kf ctx b st = q
Proof
  rpt strip_tac >> Cases_on `r` >> Cases_on `q` >>
  gvs[dead_result_rel_def, Once exec_block_def]
QED

Theorem ret_step_intret[local]:
  inst.inst_opcode = RET /\ step_inst k C inst s = q /\ terminates q ==>
  ?ir. q = IntRet ir s
Proof
  strip_tac >> gvs[step_inst_non_invoke, Once step_inst_base_def] >>
  gvs[AllCaseEqs(), terminates_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[terminates_def]
QED

Theorem jump_stage_result[local]:
  MEM inst.inst_opcode [JMP; JNZ; DJMP] /\ active_inst fn inst s /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst t /\ ~s.vs_halted /\
  step_inst k C inst s = OK (jump_to lbl s) /\
  step_inst k C' inst t = OK (jump_to lbl t) ==>
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts
    (OK (jump_to lbl s)) (OK (jump_to lbl t))
Proof
  strip_tac >> simp[fmp_stage_result_def] >>
  `t.vs_halted = s.vs_halted /\ t.vs_current_bb = s.vs_current_bb` by
    (drule fmp_stage_rel_cur >> gvs[fmp_stage_rel_def]) >>
  qexistsl_tac [`inst`, `s`, `G`, `tn`, `sm`, `lo`, `t`, `inst`, `k`] >>
  gvs[jump_to_def]
QED

Theorem ret_stage_result[local]:
  inst.inst_opcode = RET /\ active_inst fn inst s /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst t /\
  step_inst k C inst s = IntRet ir s /\ step_inst k C' inst t = IntRet jr t /\
  jr.iret_values = ir.iret_values /\
  ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE ==>
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts
    (IntRet ir s) (IntRet jr t)
Proof
  strip_tac >> simp[fmp_stage_result_def] >> metis_tac[]
QED

(* The facts every case of the block induction starts from. *)
Theorem block_step_facts[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block k C bb s = r /\ terminates r ==>
  ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn') /\
  EVERY bb_well_formed fn'.fn_blocks /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_halted = s.vs_halted /\
  terminates (step_inst k C inst s)
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by gvs[o1_fn_shape_def, wf_function_def] >>
  drule_all fmp_stage_target_shape >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >> gvs[]) >>
  drule fmp_stage_rel_cur >> strip_tac >>
  simp[] >>
  Cases_on `?s1. step_inst k C inst s = OK s1` >- gvs[terminates_def] >>
  `exec_block k C bb s = step_inst k C inst s` by
    (irule exec_block_source_stop >> gvs[] >> metis_tac[]) >>
  gvs[]
QED

Theorem target_run_block[local]:
  (!k. fmp_target_run k C' name t n t1) /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks ==>
  ?b. lookup_block t.vs_current_bb fn'.fn_blocks = SOME b /\ bb_well_formed b
Proof
  strip_tac >>
  first_x_assum (qspec_then `0` (strip_assume_tac o
    SIMP_RULE std_ss [fmp_target_run_def])) >>
  gvs[] >> imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
  gvs[EVERY_MEM]
QED

(* A dead target step after the restores ends the target block. *)
Theorem target_dead_run[local]:
  dead_result_rel D q r /\
  get_instruction b t1.vs_inst_idx = SOME i /\ step_inst kf C' i t1 = r /\
  (!k. fmp_target_run k C' name t n t1) /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME b ==>
  exec_block kf C' b t = r
Proof
  strip_tac >>
  `exec_block kf C' b t1 = r` by
    (irule exec_block_target_dead_rel >> metis_tac[]) >>
  `!e. r <> Error e` by
    (Cases_on `q` >> Cases_on `r` >> gvs[dead_result_rel_def]) >>
  metis_tac[exec_block_target_run]
QED

(* The terminator case of the block induction: it doesn't recurse. *)
Theorem fmp_stage_block_terminator[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block k C bb s = r /\ terminates r /\
  is_terminator inst.inst_opcode /\ ~in_revert_forward fn s ==>
  ?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    ?r'. exec_block k C' bb' t = r' /\
      fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' /\
      (!se te. r = Abort Revert_abort se /\ r' = Abort Revert_abort te ==>
         te.vs_returndata = se.vs_returndata)
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all block_step_facts >> strip_tac >>
  `?q. step_inst k C inst s = q` by simp[] >>
  `terminates q` by gvs[] >>
  drule_all fmp_stage_restore >>
  disch_then (qx_choosel_then [`n1`, `t1`, `lo1`] strip_assume_tac) >>
  imp_res_tac fmp_stage_rel_cur >>
  `active_inst fn' inst t1` by
    (irule fmp_stage_target_inst >> simp[] >>
     conj_tac >- (rpt strip_tac >> gvs[is_terminator_def]) >>
     metis_tac[]) >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
         bb_well_formed bb'` by metis_tac[target_run_block] >>
  qexists_tac `bb'` >> conj_tac >- first_assum ACCEPT_TAC >>
  `get_instruction bb' t1.vs_inst_idx = SOME inst` by
    (qspecl_then [`fn'`, `inst`, `t1`] mp_tac dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >>
     simp[] >> strip_tac >> gvs[]) >>
  Cases_on `MEM inst.inst_opcode [JMP; JNZ; DJMP]`
  >- (drule_all fmp_stage_jump_step >> strip_tac >>
      `inst' = inst` by metis_tac[active_inst_unique] >>
      gvs[] >>
      `exec_block k C bb s = OK (jump_to lbl s)` by
        (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         asm_simp_tac (srw_ss()) [jump_to_def]) >>
      `exec_block k C' bb' t1 = OK (jump_to lbl t1)` by
        (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         asm_simp_tac (srw_ss()) [jump_to_def]) >>
      `exec_block k C' bb' t = OK (jump_to lbl t1)` by
        (irule exec_block_target_run >> simp[] >> metis_tac[]) >>
      gvs[] >>
      simp[] >> irule jump_stage_result >> simp[] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = RET`
  >- (drule_all ret_step_intret >> strip_tac >> gvs[] >>
      qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ F _ _ _ _ _ _ _ _ _` kall_tac >>
      drule_all fmp_stage_ret_step >> strip_tac >> gvs[] >>
      `exec_block k C bb s = IntRet ir s` by
        (irule exec_block_source_stop >> simp[] >> metis_tac[]) >>
      `exec_block k C' bb' t1 = IntRet jr t1` by
        (irule exec_block_source_stop >> simp[] >> metis_tac[]) >>
      `exec_block k C' bb' t = IntRet jr t1` by
        (irule exec_block_target_run >> simp[] >> metis_tac[]) >>
      gvs[] >>
      simp[] >> irule ret_stage_result >> simp[] >> metis_tac[]) >>
  `~MEM inst.inst_opcode [JMP; JNZ; DJMP; RET]` by gvs[] >>
  drule_all fmp_stage_halt_step >>
  disch_then (qx_choosel_then [`inst'`, `k1`, `r'`] strip_assume_tac) >>
  `inst' = inst` by metis_tac[active_inst_unique] >>
  pop_assum SUBST_ALL_TAC >>
  `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
  `step_inst k C' inst t1 = r'` by metis_tac[step_inst_non_invoke] >>
  qpat_x_assum `step_inst k1 C' inst t1 = _` kall_tac >>
  reverse (Cases_on `?s1. q = OK s1`)
  >- (`exec_block k C bb s = q` by
        (irule exec_block_source_stop >> gvs[] >> metis_tac[]) >>
      `dead_result_rel D q r'` by (Cases_on `q` >> gvs[]) >>
      `exec_block k C' bb' t = r'` by metis_tac[target_dead_run] >>
      gvs[] >>
      `!se te. step_inst k C inst s = Abort Revert_abort se /\
               step_inst k C' inst t1 = Abort Revert_abort te ==>
         te.vs_returndata = se.vs_returndata` by
        (rpt strip_tac >>
         qpat_assum `fmp_stage_rel _ _ _ _ _ _ T _ _ _ _ _ s _ t1 _`
           (mp_then Any mp_tac fmp_step_revert_payload) >> simp[] >> metis_tac[]) >>
      simp[] >> irule dead_result_stage_result >> simp[] >>
      rpt strip_tac >> metis_tac[fmp_step_abort_requests]) >>
  gvs[] >> rename1 `step_inst k C' inst t1 = OK t3` >>
  `exec_block k C bb s = Halt s1` by
     (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         asm_simp_tac (srw_ss()) []) >>
  `exec_block k C' bb' t1 = Halt t3` by
     (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
         asm_simp_tac (srw_ss()) []) >>
  `exec_block k C' bb' t = Halt t3` by
    (irule exec_block_target_run >> simp[] >> metis_tac[]) >>
  gvs[fmp_stage_result_def]
QED

(* The INVOKE case of the block induction. *)
Theorem fmp_stage_block_invoke[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  (!ivk s2. fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k ivk s2) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block k C bb s = r /\ terminates r /\
  (!s2 t2 sm2 lo2 G2 tn2 i2 r2.
     LENGTH bb.bb_instructions - s2.vs_inst_idx <
       LENGTH bb.bb_instructions - s.vs_inst_idx /\
     frame_reachable vs C stk PG G2 tn2 fn i2 s2 /\ active_inst fn i2 s2 /\
     ~s2.vs_halted /\
     fmp_stage_rel D C' sm2 fmp0 raw0 eom F stk PG G2 tn2 fn s2 lo2 t2 ts /\
     lookup_block s2.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t2.vs_current_bb fn'.fn_blocks = SOME bb' /\
     (!p q. same_after_assigns (REVERSE (TAKE t2.vs_inst_idx bb'.bb_instructions)) p q ==>
        eval_operand p t2 = eval_operand q t2) /\
     (!p j. revert_forward_pair bb p j ==> ~(p < s2.vs_inst_idx /\ s2.vs_inst_idx <= j)) /\
     exec_block k C bb s2 = r2 /\ terminates r2 ==>
     ?q2. exec_block k C' bb' t2 = q2 /\
       fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r2 q2 /\
       (!se te. r2 = Abort Revert_abort se /\ q2 = Abort Revert_abort te ==>
          te.vs_returndata = se.vs_returndata)) /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) /\ ~in_revert_forward fn s /\
  (!stk PG G tn fn inv s sm lo t ts fn' inv' se te.
    frame_reachable vs C stk PG G tn fn inv s /\ active_inst fn inv s /\
    ~s.vs_halted /\ inv.inst_opcode = INVOKE /\
    fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' inv' t /\
    step_inst k C inv s = Abort Revert_abort se /\
    step_inst k C' inv' t = Abort Revert_abort te ==>
    te.vs_returndata = se.vs_returndata) /\
  inst.inst_opcode = INVOKE ==>
  ?r'. exec_block k C' bb' t = r' /\
    fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' /\
    (!se te. r = Abort Revert_abort se /\ r' = Abort Revert_abort te ==>
       te.vs_returndata = se.vs_returndata)
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all block_step_facts >> strip_tac >>
  `~is_terminator inst.inst_opcode` by gvs[is_terminator_def] >>
  `?q. step_inst k C inst s = q` by simp[] >>
  `terminates q` by gvs[] >>
  drule_all fmp_stage_restore >>
  disch_then (qx_choosel_then [`n1`, `t1`, `lo1`] strip_assume_tac) >>
  imp_res_tac fmp_stage_rel_cur >>
  drule_all fmp_stage_invoke_target >> strip_tac >>
  rename1 `active_inst fn' inv' t1` >>
  `bb_well_formed bb'` by
    (imp_res_tac venomExecProofsTheory.lookup_block_MEM >> gvs[EVERY_MEM]) >>
  `get_instruction bb' t1.vs_inst_idx = SOME inv'` by
    (qspecl_then [`fn'`, `inv'`, `t1`] mp_tac dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >>
     simp[] >> strip_tac >> gvs[]) >>
  `fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k inst s` by simp[] >>
  qpat_x_assum `fmp_invoke_sim _ _ _ _ _ _ _ _ _ inst s`
    (mp_tac o REWRITE_RULE [fmp_invoke_sim_def]) >>
  disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`,
    `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo1}`,
    `lo1`, `t1`, `ts`, `fn'`, `inv'`, `q`] mp_tac) >>
  impl_tac >- gvs[] >>
  disch_then (qx_choose_then `r'` strip_assume_tac) >>
  reverse (Cases_on `?s1. q = OK s1`)
  >- (`exec_block k C bb s = q` by
        (irule exec_block_source_stop >> gvs[] >> metis_tac[]) >>
      `dead_result_rel D q r'` by (Cases_on `q` >> gvs[]) >>
      `exec_block k C' bb' t = r'` by metis_tac[target_dead_run] >>
      `!se te. q = Abort Revert_abort se /\ r' = Abort Revert_abort te ==>
         te.vs_returndata = se.vs_returndata` by
        (rpt strip_tac >>
         qpat_assum `!stk PG G tn fn inv s sm lo t ts fn' inv' se te. _`
           (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`,
             `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo1}`,
             `lo1`, `t1`, `ts`, `fn'`, `inv'`, `se`, `te`] mp_tac) >>
         simp[] >> metis_tac[]) >>
      gvs[] >> irule dead_result_stage_result >> simp[] >>
      rpt strip_tac >> gvs[]) >>
  qpat_x_assum `?s1. q = OK s1` (qx_choose_then `s1` SUBST_ALL_TAC) >>
  qpat_x_assum `exec_result_CASE (OK s1) _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `r' = OK _` SUBST_ALL_TAC >>
  rename1 `step_inst k C' inv' t1 = OK t3` >>
  qspecl_then [`k`, `C`, `inst`, `s`, `s1`] mp_tac
    venomInstProofsTheory.step_preserves_control_flow >>
  impl_tac >- gvs[is_terminator_def] >> strip_tac >>
  qspecl_then [`k`, `C`, `inst`, `s`, `s1`] mp_tac
    venomStepPropsTheory.step_inst_ok_halted >>
  impl_tac >- gvs[] >> strip_tac >>
  `exec_block k C bb (s1 with vs_inst_idx := SUC s.vs_inst_idx) = r` by
    metis_tac[blockSimHelpersTheory.exec_block_step] >>
  qpat_assum `!m. fmp_target_run m _ _ t n1 t1` (qspec_then `k` assume_tac) >>
  mp_tac (Q.INST [`name` |-> `fn.fn_name`, `n` |-> `n1`, `u` |-> `t1`]
    fmp_payload_alias_run) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `C'`, `bb` |-> `bb'`, `i` |-> `inv'`,
     `s` |-> `t1`, `t` |-> `t3`] fmp_payload_alias_next) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`s1`, `t3 with vs_inst_idx := SUC t1.vs_inst_idx`] mp_tac fmp_stage_block_succ >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >>
          `exec_block k C' bb' t1 = q` by
            (irule exec_block_target_step >> simp[] >>
             metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
          irule exec_block_target_run >> simp[] >> metis_tac[]) >>
      conj_tac >- metis_tac[] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[get_instruction_def]) >>
  disch_then ACCEPT_TAC
QED

Theorem fmp_stage_block_sim_ind[local]:
  !m s t sm lo G tn inst r.
    m = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
    fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
    (!ivk s2. fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k ivk s2) /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    (!stk PG G tn fn inv s sm lo t ts fn' inv' se te.
      frame_reachable vs C stk PG G tn fn inv s /\ active_inst fn inv s /\
      ~s.vs_halted /\ inv.inst_opcode = INVOKE /\
      fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' inv' t /\
      step_inst k C inv s = Abort Revert_abort se /\
      step_inst k C' inv' t = Abort Revert_abort te ==>
      te.vs_returndata = se.vs_returndata) /\
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p t = eval_operand q t) /\
    (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) /\
    exec_block k C bb s = r /\ terminates r ==>
    ?r'. exec_block k C' bb' t = r' /\
      fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' /\
      (!se te. r = Abort Revert_abort se /\ r' = Abort Revert_abort te ==>
         te.vs_returndata = se.vs_returndata)
Proof
  completeInduct_on `m` >> rpt strip_tac >>
  qpat_x_assum `m = _` SUBST_ALL_TAC >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all block_step_facts >> strip_tac >>
  `!s2 t2 sm2 lo2 G2 tn2 i2 r2.
     LENGTH bb.bb_instructions - s2.vs_inst_idx <
       LENGTH bb.bb_instructions - s.vs_inst_idx /\
     frame_reachable vs C stk PG G2 tn2 fn i2 s2 /\ active_inst fn i2 s2 /\
     ~s2.vs_halted /\
     fmp_stage_rel D C' sm2 fmp0 raw0 eom F stk PG G2 tn2 fn s2 lo2 t2 ts /\
     lookup_block s2.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t2.vs_current_bb fn'.fn_blocks = SOME bb' /\
     (!p q. same_after_assigns (REVERSE (TAKE t2.vs_inst_idx bb'.bb_instructions)) p q ==>
        eval_operand p t2 = eval_operand q t2) /\
     (!p j. revert_forward_pair bb p j ==> ~(p < s2.vs_inst_idx /\ s2.vs_inst_idx <= j)) /\
     exec_block k C bb s2 = r2 /\ terminates r2 ==>
     ?q2. exec_block k C' bb' t2 = q2 /\
       fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r2 q2 /\
       (!se te. r2 = Abort Revert_abort se /\ q2 = Abort Revert_abort te ==>
          te.vs_returndata = se.vs_returndata)` by
    (rpt strip_tac >>
     qpat_x_assum `!m'. m' < _ ==> _`
       (qspec_then `LENGTH bb.bb_instructions - s2.vs_inst_idx` mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`s2`,`t2`,`sm2`,`lo2`,`G2`,`tn2`,`i2`,`r2`]
       mp_tac) >>
     impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  qpat_x_assum `!m'. m' < _ ==> _` kall_tac >>
  `?q. step_inst k C inst s = q` by simp[] >>
  `terminates q` by gvs[] >>
  mp_tac fmp_payload_corridor_position >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (`~in_revert_forward fn s` by (strip_tac >> gvs[is_terminator_def]) >>
      drule_all fmp_stage_block_terminator >> strip_tac >> gvs[]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`~in_revert_forward fn s` by (strip_tac >> gvs[]) >>
      drule_all fmp_stage_block_invoke >> disch_then ACCEPT_TAC) >>
  Cases_on `in_revert_forward fn s`
  >- (`inst.inst_opcode = RETURNDATACOPY` by simp[] >>
      drule_all fmp_stage_revert_forward >> strip_tac >> gvs[] >>
      `?j. revert_forward_pair bb s.vs_inst_idx j` by metis_tac[] >>
      `!se te. exec_block k C bb s = Abort Revert_abort se /\
               exec_block k C' bb' t = Abort Revert_abort te ==>
         te.vs_returndata = se.vs_returndata` by
        (rpt gen_tac >> disch_tac >>
         qpat_x_assum `exec_block k C bb s = _ /\ _` strip_assume_tac >>
         irule fmp_payload_forward_read >>
         goal_assum (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
         goal_assum (drule_at (Pat `fmp_stage_ctx _ _ _ _ _ _ _ _`)) >>
         goal_assum (drule_at (Pat `exec_block _ C _ _ = Abort _ _`)) >>
         simp[] >> rpt (goal_assum (drule_at Any)) >> simp[] >>
         rpt strip_tac >> irule frame_reachable_same_after_assigns_eval >>
         goal_assum (drule_at (Pat `same_after_assigns _ _ _`)) >>
         goal_assum (drule_at (Pat `frame_reachable _ _ _ _ _ _ _ _ _`)) >>
         imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
         fs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM]) >>
      simp[] >> irule dead_result_stage_result >> simp[] >>
      rpt strip_tac >> irule fmp_forward_abort_requests >>
      goal_assum (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
      goal_assum (drule_at (Pat `fmp_stage_ctx _ _ _ _ _ _ _ _`)) >>
      simp[] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = PHI`
  >- gvs[venomExecProofsTheory.step_inst_phi_error, terminates_def] >>
  Cases_on `inst.inst_opcode = RETPC_PARAM`
  >- (drule_all fmp_stage_retpc_step >>
      disch_then (qx_choosel_then [`s1`, `n1`, `t1`] strip_assume_tac) >>
      qpat_x_assum `q = OK _` SUBST_ALL_TAC >>
      drule_all source_next_active >> strip_tac >>
      `bb_well_formed bb'` by
        (imp_res_tac venomExecProofsTheory.lookup_block_MEM >> gvs[EVERY_MEM]) >>
      qpat_assum `!m. fmp_target_run m _ _ t _ t1` (qspec_then `k` assume_tac) >>
      mp_tac (Q.INST [`name` |-> `fn.fn_name`, `n` |-> `n1`, `u` |-> `t1`]
        fmp_payload_alias_run) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qspecl_then [`s1`, `t1`] mp_tac fmp_stage_block_succ >>
      impl_tac
      >- (conj_tac
          >- (rpt strip_tac >> irule exec_block_target_run >> simp[] >>
              metis_tac[]) >>
          conj_tac >- metis_tac[] >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[]) >>
      disch_then ACCEPT_TAC) >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (drule_all fmp_stage_restore >>
      disch_then (qx_choosel_then [`n1`, `t1`, `lo1`] strip_assume_tac) >>
      imp_res_tac fmp_stage_rel_cur >>
      drule_all fmp_stage_dalloca_step >>
      disch_then (qx_choosel_then [`s1`, `t3`] strip_assume_tac) >>
      qpat_x_assum `q = OK _` SUBST_ALL_TAC >>
      drule_all source_next_active >> strip_tac >>
      `bb_well_formed bb'` by
        (imp_res_tac venomExecProofsTheory.lookup_block_MEM >> gvs[EVERY_MEM]) >>
      qpat_assum `!m. fmp_target_run m _ _ t n1 t1` (qspec_then `k` assume_tac) >>
      mp_tac (Q.INST [`name` |-> `fn.fn_name`, `n` |-> `n1`, `u` |-> `t1`]
        fmp_payload_alias_run) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      `lookup_block t1.vs_current_bb fn'.fn_blocks = SOME bb'` by
        metis_tac[fmp_stage_rel_cur] >>
      qpat_assum `!m. fmp_target_run m _ _ t1 4 t3` (qspec_then `k` assume_tac) >>
      mp_tac (Q.INST [`name` |-> `fn.fn_name`, `t` |-> `t1`, `n` |-> `4`, `u` |-> `t3`]
        fmp_payload_alias_run) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qspecl_then [`s1`, `t3`] mp_tac fmp_stage_block_succ >>
      impl_tac
      >- (conj_tac
          >- (rpt strip_tac >>
              `exec_block k C' bb' t1 = q` by
                (irule exec_block_target_run >> simp[] >> metis_tac[]) >>
              irule exec_block_target_run >> simp[] >> metis_tac[]) >>
          conj_tac >- metis_tac[] >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[]) >>
      disch_then ACCEPT_TAC) >>
  (`~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI]` by simp[] >>
      drule_all fmp_stage_op_step >> strip_tac >>
      `active_inst fn' inst t` by
        (irule fmp_stage_target_inst >> simp[] >> metis_tac[]) >>
      `inst' = inst` by metis_tac[active_inst_unique] >>
      pop_assum SUBST_ALL_TAC >>
      `step_inst k C' inst t = r'` by metis_tac[step_inst_non_invoke] >>
      qpat_x_assum `step_inst k' C' inst t = _` kall_tac >>
      qspecl_then [`fn'`, `inst`, `t`] mp_tac dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >>
      simp[] >> strip_tac >>
      `bb_well_formed bb'` by
        (imp_res_tac venomExecProofsTheory.lookup_block_MEM >> gvs[EVERY_MEM]) >>
      reverse (Cases_on `?s1. q = OK s1`)
      >- (`exec_block k C bb s = q` by
            (irule exec_block_source_stop >> gvs[] >> metis_tac[]) >>
          `dead_result_rel D q r'` by (Cases_on `q` >> gvs[]) >>
          `exec_block k C' bb' t = r'` by
            (irule exec_block_target_dead_rel >> metis_tac[]) >>
          gvs[] >>
          `!se te. step_inst k C inst s = Abort Revert_abort se /\
                   step_inst k C' inst t = Abort Revert_abort te ==>
             te.vs_returndata = se.vs_returndata` by
            (rpt strip_tac >>
             qpat_assum `fmp_stage_rel _ _ _ _ _ _ F _ _ _ _ _ s _ t _`
               (mp_then Any mp_tac fmp_step_revert_payload) >> simp[] >> metis_tac[]) >>
          simp[] >> irule dead_result_stage_result >> simp[] >>
          rpt strip_tac >> metis_tac[fmp_step_abort_requests]) >>
      (* OK *)
      qpat_x_assum `?s1. q = OK s1` (qx_choose_then `s1` SUBST_ALL_TAC) >>
      qpat_x_assum `exec_result_CASE (OK s1) _ _ _ _ _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
      qpat_x_assum `r' = OK _` SUBST_ALL_TAC >>
      drule_all source_next_active >> strip_tac >>
      mp_tac (Q.INST [`C` |-> `C'`, `bb` |-> `bb'`, `i` |-> `inst`,
         `s` |-> `t`, `t` |-> `t1`] fmp_payload_alias_next) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qspecl_then [`s1`, `t1 with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac fmp_stage_block_succ >>
      impl_tac
      >- (conj_tac
          >- (rpt strip_tac >> irule exec_block_target_step >> simp[] >>
              metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
          conj_tac >- metis_tac[] >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[]) >>
      disch_then (qx_choose_then `qz` strip_assume_tac) >>
      gvs[])
QED

Theorem fmp_stage_block_sim:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  (!ivk s2. fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k ivk s2) /\
  (!stk PG G tn fn inv s sm lo t ts fn' inv' se te.
    frame_reachable vs C stk PG G tn fn inv s /\ active_inst fn inv s /\
    ~s.vs_halted /\ inv.inst_opcode = INVOKE /\
    fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' inv' t /\
    step_inst k C inv s = Abort Revert_abort se /\
    step_inst k C' inv' t = Abort Revert_abort te ==>
    te.vs_returndata = se.vs_returndata) /\
  enters_block fn s0 s /\ active_inst fn inst s /\ ~s.vs_halted /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ enters_block fn' t0 tp /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block tp.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_current_bb = tp.vs_current_bb /\
  (tp = t \/ ?n. fmp_target_run k C' fn.fn_name tp n t) /\
  exec_block k C bb s = r /\ terminates r ==>
  ?r'. exec_block k C' bb' t = r' /\
    fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' /\
    (!se te. r = Abort Revert_abort se /\ r' = Abort Revert_abort te ==>
       te.vs_returndata = se.vs_returndata)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!f a b blk. enters_block f a b /\ lookup_block b.vs_current_bb f.fn_blocks = SOME blk ==>
               b.vs_inst_idx = phi_prefix_length blk.bb_instructions` by
    (rpt gen_tac >> strip_tac >> drule frameCfgBoundaryTheory.enters_block_control_labels >> strip_tac >>
     qpat_x_assum `enters_block f a b` mp_tac >> simp[contextCodegenRelTheory.enters_block_def] >>
     disch_then (qx_choosel_then [`entry_bb`, `sp`] strip_assume_tac) >>
     `entry_bb = blk` by
       (qpat_assum `lookup_block b.vs_current_bb f.fn_blocks = SOME blk` mp_tac >>
        qpat_assum `b.vs_current_bb = a.vs_current_bb` (fn th => PURE_REWRITE_TAC [th]) >>
        qpat_assum `lookup_block a.vs_current_bb f.fn_blocks = SOME entry_bb`
          (fn th => pure_rewrite_tac[th, optionTheory.SOME_11]) >> disch_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `b = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  `s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
   tp.vs_inst_idx = phi_prefix_length bb'.bb_instructions` by
    (conj_tac >> first_assum irule >> rpt (goal_assum (drule_at Any))) >>
  `!xs p q. same_after_assigns (REVERSE (TAKE (phi_prefix_length xs) xs)) p q ==> p = q` by
    (rpt gen_tac >>
     `EVERY (\i. i.inst_opcode <> ASSIGN) (REVERSE (TAKE (phi_prefix_length xs) xs))` by
       (simp[rich_listTheory.EVERY_REVERSE, EVERY_MEM] >>
        qspec_then `xs` mp_tac analysisSimProofsBaseTheory.phi_prefix_all_phi >>
        simp[EVERY_MEM] >> strip_tac >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
     simp[simplifyCfgFrameRfTheory.scfg_same_after_nonassigns]) >>
  `!p q. same_after_assigns (REVERSE (TAKE tp.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p tp = eval_operand q tp` by metis_tac[] >>
  `!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p t = eval_operand q t` by
    (rpt gen_tac >> strip_tac >> Cases_on `tp = t` >- fs[] >> fs[] >>
     drule_all fmp_payload_alias_run >> simp[]) >>
  `!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)` by
    (rpt gen_tac >> strip_tac >> strip_tac >>
     `p < phi_prefix_length bb.bb_instructions` by fs[] >>
     drule venomExecProofsTheory.phi_prefix_length_el_phi >> strip_tac >>
     qpat_x_assum `revert_forward_pair _ _ _` mp_tac >>
     simp[contextCodegenRelTheory.revert_forward_pair_def, get_instruction_def]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  qspecl_then [`LENGTH bb.bb_instructions - s.vs_inst_idx`, `s`, `t`, `sm`,
               `lo`, `G`, `tn`, `inst`, `r`] mp_tac fmp_stage_block_sim_ind >>
  impl_tac >- (rpt conj_tac >- REFL_TAC >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
