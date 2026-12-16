(* A selected DLOAD and its users, rewritten throughout the function. *)
Theory mmDloadProofs
Ancestors
  venomFnInstsProofs mmTraceProofs
  mmWfProofs mmDfgProofs
  mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner passSharedDefs irSupply codegenReadyCompute dominatorProofs
  cfgNormBase venomWf stateEquiv dftBlockSim venomState venomInstProofs
  simplifyCfgMergeRuns singleUseExpansionSupplySim rangeAnalysisProofs
  passSharedProps o1FrameLockstep runInstsExecBlockProps instIdxIndep
  mmSupplySsaProofs venomInstructionLookup mmSupplyWalkWfProofs blockPrefixEquiv
  venomExecSemantics finite_map venomExecProofs rich_list
  removeUnusedProofs execEquivProps stateEquivProofs simplifyCfgFrameRf o1ContractCfgNorm
  venomWfProps fnFrameStepsRevertForward dfgAnalysisProps mmScan mmTransform list option localPtrsProps unitShapeDefs

(* The cached equality is used only where the producer is available.  In
   particular, mere presence of an old loop iteration's output is not a
   sufficient availability test. *)
Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Definition mm_dload_cached_def:
  mm_dload_cached src out s <=>
    ?off. eval_operand src s = SOME off /\
      lookup_var out s = SOME
        (word_of_bytes T (0w:bytes32)
          (TAKE 32 (DROP (w2n off) s.vs_data_section ++ REPLICATE 32 0w)))
End

Theorem mm_dload_cached_establish[local]:
  eval_operand src s = SOME off /\ src <> Var out ==>
  mm_dload_cached src out
    (update_var out
      (word_of_bytes T (0w:bytes32)
        (TAKE 32 (DROP (w2n off) s.vs_data_section ++ REPLICATE 32 0w))) s)
Proof
  Cases_on `src` >>
  simp[mm_dload_cached_def, eval_operand_def, update_var_def, lookup_var_def,
       FLOOKUP_UPDATE]
QED

Theorem mm_dload_cached_load[local]:
  i.inst_opcode = DLOAD /\ i.inst_operands = [src] /\
  i.inst_outputs = [out] /\ src <> Var out /\
  step_inst fuel ctx i s = OK t ==>
  mm_dload_cached src out t
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, exec_read1_def, AllCaseEqs()] >>
  irule mm_dload_cached_establish >> simp[]
QED

Theorem mm_dload_cached_step[local]:
  mm_dload_cached src out s /\
  step_inst fuel ctx i s = OK t /\ ~is_terminator i.inst_opcode /\
  ~MEM out i.inst_outputs /\
  (!v. src = Var v ==> ~MEM v i.inst_outputs) ==>
  mm_dload_cached src out t
Proof
  strip_tac >>
  `eval_operand src t = eval_operand src s` by
    metis_tac[eval_operand_step_pres] >>
  `eval_operand (Var out) t = eval_operand (Var out) s` by
    (irule eval_operand_step_pres >>
     qexistsl [`ctx`, `fuel`, `i`] >> simp[]) >>
  `t.vs_data_section = s.vs_data_section` by
    metis_tac[venomInstProofsTheory.step_preserves_data_section] >>
  gvs[mm_dload_cached_def, eval_operand_def]
QED

Definition mm_dload_ready_def:
  mm_dload_ready fn db (p:num) b (k:num) <=>
    fn_dominates fn db.bb_label b.bb_label /\ (db <> b \/ p < k)
End

Theorem mm_dload_ready_mono[local]:
  mm_dload_ready fn db p b k /\ k <= n ==>
  mm_dload_ready fn db p b n
Proof
  simp[mm_dload_ready_def] >> rpt strip_tac >> gvs[]
QED

Theorem mm_dload_ready_entry[local]:
  wf_function fn /\ MEM db fn.fn_blocks /\ MEM b fn.fn_blocks /\
  fn_entry_label fn = SOME b.bb_label ==>
  ~mm_dload_ready fn db p b 0
Proof
  strip_tac >> spose_not_then assume_tac >>
  gvs[mm_dload_ready_def, fn_dominates_def] >>
  `db.bb_label = b.bb_label` by
    (first_x_assum (qspec_then `[b.bb_label]` mp_tac) >>
     simp[is_fn_path_def]) >>
  metis_tac[same_label_same_block]
QED

Theorem mm_dload_ready_edge[local]:
  wf_function fn /\ MEM db fn.fn_blocks /\ MEM b fn.fn_blocks /\
  MEM c fn.fn_blocks /\ p < LENGTH db.bb_instructions /\
  fn_reachable fn b.bb_label /\ fn_cfg_edge fn b.bb_label c.bb_label /\
  mm_dload_ready fn db p c 0 ==>
  mm_dload_ready fn db p b (LENGTH b.bb_instructions)
Proof
  simp[mm_dload_ready_def] >> strip_tac >>
  `db.bb_label <> c.bb_label` by metis_tac[same_label_same_block] >>
  `fn_dominates fn db.bb_label b.bb_label` by
    metis_tac[fn_dominates_predecessor] >>
  Cases_on `db = b` >> gvs[]
QED

Theorem mm_dload_ready_use[local]:
  wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ MEM out (EL p db.bb_instructions).inst_outputs /\
  MEM b fn.fn_blocks /\ q < LENGTH b.bb_instructions /\
  (EL q b.bb_instructions).inst_opcode <> PHI /\
  MEM (Var out) (EL q b.bb_instructions).inst_operands ==>
  mm_dload_ready fn db p b q
Proof
  strip_tac >>
  `def_available_at fn b (SOME (EL q b.bb_instructions)) out` by
    (gvs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[EL_MEM]) >>
  gvs[def_available_at_def] >>
  `def_bb = db /\ def_inst = EL p db.bb_instructions` by
    (irule ssa_unique_output_block >> metis_tac[wf_ssa_def, EL_MEM]) >>
  gvs[mm_dload_ready_def] >> strip_tac >> gvs[] >>
  `fn_inst_ids_distinct fn` by gvs[wf_function_def] >>
  `i = p /\ j = q` by metis_tac[inst_ids_el_eq, arithmeticTheory.LESS_TRANS] >>
  gvs[]
QED

Theorem mm_dload_ready_output_not_written[local]:
  wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ MEM out (EL p db.bb_instructions).inst_outputs /\
  MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
  mm_dload_ready fn db p b k ==>
  ~MEM out (EL k b.bb_instructions).inst_outputs
Proof
  strip_tac >> strip_tac >>
  `db = b /\ EL p db.bb_instructions = EL k b.bb_instructions` by
    (irule ssa_unique_output_block >> metis_tac[wf_ssa_def, EL_MEM]) >>
  `p = k` by metis_tac[inst_ids_el_eq, wf_function_def] >>
  gvs[mm_dload_ready_def]
QED

Theorem mm_dload_ready_input_not_written[local]:
  wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL p db.bb_instructions).inst_operands /\
  MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
  mm_dload_ready fn db p b k ==>
  ~MEM v (EL k b.bb_instructions).inst_outputs
Proof
  strip_tac >> strip_tac >>
  `mm_dload_ready fn b k db p` by
    (irule mm_dload_ready_use >> metis_tac[]) >>
  qspec_then `fn` strip_assume_tac fn_dominates_strict_measure >>
  `db.bb_label = b.bb_label` by
    (spose_not_then assume_tac >>
     gvs[mm_dload_ready_def] >>
     `depth db.bb_label < depth b.bb_label /\
      depth b.bb_label < depth db.bb_label` by metis_tac[] >>
     decide_tac) >>
  `db = b` by metis_tac[same_label_same_block] >>
  gvs[mm_dload_ready_def]
QED

Theorem mm_dload_source_distinct[local]:
  wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode = DLOAD /\
  (EL p db.bb_instructions).inst_operands = [src] /\
  (EL p db.bb_instructions).inst_outputs = [out] ==>
  src <> Var out
Proof
  strip_tac >> strip_tac >>
  `mm_dload_ready fn db p db p` by
    (irule mm_dload_ready_use >> simp[]) >>
  gvs[mm_dload_ready_def]
QED

Theorem mm_dload_cached_advance[local]:
  wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\ MEM b fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ k < LENGTH b.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode = DLOAD /\
  (EL p db.bb_instructions).inst_operands = [src] /\
  (EL p db.bb_instructions).inst_outputs = [out] /\
  ~is_terminator (EL k b.bb_instructions).inst_opcode /\
  step_inst fuel ctx (EL k b.bb_instructions) s = OK t /\
  (mm_dload_ready fn db p b k ==> mm_dload_cached src out s) /\
  mm_dload_ready fn db p b (SUC k) ==>
  mm_dload_cached src out t
Proof
  strip_tac >> Cases_on `db = b /\ p = k`
  >- (gvs[] >>
      `src <> Var out` by metis_tac[mm_dload_source_distinct] >>
      drule_all mm_dload_cached_load >> simp[]) >>
  `mm_dload_ready fn db p b k` by
    (Cases_on `db = b` >> fs[mm_dload_ready_def]) >>
  `~MEM out (EL k b.bb_instructions).inst_outputs` by
    (irule mm_dload_ready_output_not_written >> metis_tac[MEM]) >>
  `!v. src = Var v ==> ~MEM v (EL k b.bb_instructions).inst_outputs` by
    (gen_tac >> disch_tac >> irule mm_dload_ready_input_not_written >>
     simp[] >> qexistsl [`db`, `fn`, `p`] >> simp[]) >>
  metis_tac[mm_dload_cached_step]
QED

Theorem mm_dload_cached_phis[local]:
  !insts s t.
  mm_dload_cached src out s /\ eval_phis s insts = OK t /\
  EVERY (\i. i.inst_opcode = PHI ==>
    ~MEM out i.inst_outputs /\ (!v. src = Var v ==> ~MEM v i.inst_outputs)) insts ==>
  mm_dload_cached src out t
Proof
  Induct >> simp[eval_phis_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> fs[eval_phis_def] >>
  gvs[AllCaseEqs()] >>
  rename1 `eval_phis s insts = OK tail` >>
  `mm_dload_cached src out tail` by metis_tac[] >>
  qpat_x_assum `eval_one_phi _ _ = _` mp_tac >>
  simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >>
  Cases_on `src` >>
  gvs[mm_dload_cached_def, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem mm_dload_cached_terminator[local]:
  mm_dload_cached src out s /\
  step_inst fuel ctx i s = OK t /\ is_terminator i.inst_opcode ==>
  mm_dload_cached src out t
Proof
  strip_tac >> drule_all scfg_terminator_jump >> strip_tac >>
  qpat_x_assum `t = _` SUBST1_TAC >>
  Cases_on `src` >>
  gvs[mm_dload_cached_def, eval_operand_def, lookup_var_def, jump_to_def]
QED

Theorem mm_dload_ready_phi_entry[local]:
  p < LENGTH db.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode <> PHI /\
  mm_dload_ready fn db p c (phi_prefix_length c.bb_instructions) ==>
  mm_dload_ready fn db p c 0
Proof
  strip_tac >> Cases_on `db = c` >> fs[mm_dload_ready_def] >>
  drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]
QED

Theorem mm_dload_cached_transfer[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  MEM db fn.fn_blocks /\ MEM b fn.fn_blocks /\ MEM c fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ k < LENGTH b.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode = DLOAD /\
  (EL p db.bb_instructions).inst_operands = [src] /\
  (EL p db.bb_instructions).inst_outputs = [out] /\
  fn_reachable fn b.bb_label /\ s.vs_current_bb = b.bb_label /\
  t.vs_current_bb = c.bb_label /\
  is_terminator (EL k b.bb_instructions).inst_opcode /\
  step_inst fuel ctx (EL k b.bb_instructions) s = OK t /\ ~t.vs_halted /\
  eval_phis t c.bb_instructions = OK sp /\
  (mm_dload_ready fn db p b k ==> mm_dload_cached src out s) /\
  mm_dload_ready fn db p c (phi_prefix_length c.bb_instructions) ==>
  mm_dload_cached src out sp
Proof
  strip_tac >>
  `fn_cfg_edge fn b.bb_label c.bb_label` by
    (`bb_well_formed b /\ EVERY inst_wf b.bb_instructions` by
       (fs[wf_function_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     metis_tac[sue_terminator_cfg_edge]) >>
  `mm_dload_ready fn db p c 0` by
    (mp_tac (Q.INST [`b` |-> `c`] mm_dload_ready_phi_entry) >> simp[]) >>
  `mm_dload_ready fn db p b (LENGTH b.bb_instructions)` by
    metis_tac[mm_dload_ready_edge] >>
  `mm_dload_ready fn db p b k` by
    (Cases_on `db = b` >> fs[mm_dload_ready_def] >>
     `p <> k` by (strip_tac >> gvs[venomInstTheory.is_terminator_def]) >>
     `k = PRE (LENGTH b.bb_instructions)` by
       metis_tac[wf_function_def, bb_well_formed_def] >> decide_tac) >>
  `mm_dload_cached src out t` by metis_tac[mm_dload_cached_terminator] >>
  irule mm_dload_cached_phis >> qexistsl [`c.bb_instructions`, `t`] >> simp[] >>
  simp[EVERY_EL] >> gen_tac >> strip_tac >> disch_tac >> conj_tac
  >- (irule mm_dload_ready_output_not_written >> simp[] >>
      qexistsl [`db`, `fn`, `p`] >> simp[] >>
      metis_tac[mm_dload_ready_mono, arithmeticTheory.ZERO_LESS_EQ]) >>
  gen_tac >> disch_tac >> irule mm_dload_ready_input_not_written >>
  simp[] >> qexistsl [`db`, `fn`, `p`] >> simp[] >>
  metis_tac[mm_dload_ready_mono, arithmeticTheory.ZERO_LESS_EQ]
QED

Inductive mm_dload_frame_reachable:
  (!b u sp.
    fn_entry_label fn = SOME b.bb_label /\ MEM b fn.fn_blocks /\
    u.vs_current_bb = b.bb_label /\ u.vs_inst_idx = 0 /\
    eval_phis u b.bb_instructions = OK sp ==>
    mm_dload_frame_reachable ctx fn b
      (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)) /\
  (!b s i fuel t.
    mm_dload_frame_reachable ctx fn b s /\
    get_instruction b s.vs_inst_idx = SOME i /\
    ~is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK t ==>
    mm_dload_frame_reachable ctx fn b
      (t with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (!b s i fuel t c sp.
    mm_dload_frame_reachable ctx fn b s /\
    get_instruction b s.vs_inst_idx = SOME i /\
    is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK t /\
    ~t.vs_halted /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME c /\
    eval_phis t c.bb_instructions = OK sp ==>
    mm_dload_frame_reachable ctx fn c
      (sp with vs_inst_idx := phi_prefix_length c.bb_instructions))
End

Theorem mm_dload_frame_reachable_location[local]:
  !ctx fn b s. mm_dload_frame_reachable ctx fn b s ==>
  fn_inst_wf fn /\ wf_function fn ==>
  MEM b fn.fn_blocks /\ s.vs_current_bb = b.bb_label /\
  fn_reachable fn b.bb_label
Proof
  ntac 2 gen_tac >> ho_match_mp_tac mm_dload_frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >>
      fs[fn_reachable_def] >>
      metis_tac[eval_phis_preserves_current_bb, relationTheory.RTC_REFL])
  >- (rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
      drule_all venomInstProofsTheory.step_preserves_control_flow >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
  `bb_well_formed b /\ EVERY inst_wf b.bb_instructions` by
    (fs[wf_function_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
  `fn_cfg_edge fn b.bb_label b'.bb_label` by
    metis_tac[sue_terminator_cfg_edge] >>
  metis_tac[eval_phis_preserves_current_bb, fn_reachable_step]
QED

Theorem mm_dload_cached_index[local,simp]:
  mm_dload_cached src out (s with vs_inst_idx := n) = mm_dload_cached src out s
Proof
  simp[mm_dload_cached_def, instIdxIndepTheory.eval_op_inst_idx, lookup_var_def]
QED

Theorem mm_dload_frame_reachable_cached[local]:
  !ctx fn b s. mm_dload_frame_reachable ctx fn b s ==>
  !db p src out.
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode = DLOAD /\
  (EL p db.bb_instructions).inst_operands = [src] /\
  (EL p db.bb_instructions).inst_outputs = [out] /\
  mm_dload_ready fn db p b s.vs_inst_idx ==>
  mm_dload_cached src out s
Proof
  ntac 2 gen_tac >> ho_match_mp_tac mm_dload_frame_reachable_strongind >>
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> simp[] >> strip_tac >>
      `(EL p db.bb_instructions).inst_opcode <> PHI` by simp[] >>
      `mm_dload_ready fn db p b 0` by metis_tac[mm_dload_ready_phi_entry] >>
      metis_tac[mm_dload_ready_entry])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> simp[] >> strip_tac >>
      `MEM b fn.fn_blocks` by metis_tac[mm_dload_frame_reachable_location] >>
      fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
      irule mm_dload_cached_advance >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp[] >> strip_tac >>
  `MEM b fn.fn_blocks /\ s.vs_current_bb = b.bb_label /\
   fn_reachable fn b.bb_label` by
    metis_tac[mm_dload_frame_reachable_location] >>
  drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
  fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
  irule mm_dload_cached_transfer >> simp[] >> metis_tac[]
QED

Theorem mm_dload_frame_reachable_use[local]:
  mm_dload_frame_reachable ctx fn b s /\
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\
  (EL p db.bb_instructions).inst_opcode = DLOAD /\
  (EL p db.bb_instructions).inst_operands = [src] /\
  (EL p db.bb_instructions).inst_outputs = [out] /\
  get_instruction b s.vs_inst_idx = SOME i /\
  i.inst_opcode <> PHI /\ MEM (Var out) i.inst_operands ==>
  mm_dload_cached src out s
Proof
  strip_tac >>
  `MEM b fn.fn_blocks` by metis_tac[mm_dload_frame_reachable_location] >>
  fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
  `mm_dload_ready fn db p b s.vs_inst_idx` by
    (irule mm_dload_ready_use >> simp[]) >>
  metis_tac[mm_dload_frame_reachable_cached]
QED

Theorem mm_dload_frame_block_exit[local]:
  !n s r.
  n = LENGTH b.bb_instructions - s.vs_inst_idx /\
  mm_dload_frame_reachable ctx fn b s /\
  exec_block fuel ctx b s = OK r ==>
  ?u i. mm_dload_frame_reachable ctx fn b u /\
    get_instruction b u.vs_inst_idx = SOME i /\
    is_terminator i.inst_opcode /\ step_inst fuel ctx i u = OK r
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def] >>
  Cases_on `get_instruction b s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  Cases_on `step_inst fuel ctx i s` >> simp[] >>
  rename1 `step_inst fuel ctx i s = OK t` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (Cases_on `t.vs_halted` >> simp[] >> strip_tac >>
      qexistsl [`s`, `i`] >> simp[]) >>
  strip_tac >>
  `mm_dload_frame_reachable ctx fn b (t with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[mm_dload_frame_reachable_rules] >>
  first_x_assum irule >> simp[] >>
  qexists `t with vs_inst_idx := SUC s.vs_inst_idx` >> simp[] >>
  fs[venomInstTheory.get_instruction_def, AllCaseEqs()]
QED

(* The block and blocks clauses supply the mutual induction hypothesis
   needed to exclude root-frame events from nested calls in the step clause. *)
Theorem mm_dload_frame_trace[local]:
  (!p d fuel ctx fn inst s.
    !e id f i t. ~MEM (([],e,id),f,i,t) (trace_step p d fuel ctx fn inst s)) /\
  (!p d fuel ctx fn bb s.
    (p = [] ==> mm_dload_frame_reachable ctx fn bb s) ==>
    !e id f i t. MEM (([],e,id),f,i,t) (trace_block p d fuel ctx fn bb s) ==>
      p = [] /\ f = fn /\
      ?b. mm_dload_frame_reachable ctx fn b t /\
          get_instruction b t.vs_inst_idx = SOME i) /\
  (!p d fuel ctx fn s.
    (!bb sp. p = [] /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      eval_phis s bb.bb_instructions = OK sp ==>
      mm_dload_frame_reachable ctx fn bb
        (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)) ==>
    !e id f i t. MEM (([],e,id),f,i,t) (trace_blocks p d fuel ctx fn s) ==>
      p = [] /\ f = fn /\
      ?b. mm_dload_frame_reachable ctx fn b t /\
          get_instruction b t.vs_inst_idx = SOME i)
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume mm_dload_frame_trace[step]:
  rpt gen_tac >> strip_tac >>
  simp[Once trace_defs] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> gvs[]
QED

Resume mm_dload_frame_trace[block]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >- (once_rewrite_tac[dftGasFromListTraceDefsTheory.trace_defs] >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  once_rewrite_tac[dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[MEM_APPEND] >> rpt gen_tac >> strip_tac
  >- (gvs[] >> metis_tac[]) >>
  Cases_on `step_inst fuel ctx inst s` >> gvs[] >>
  rename1 `step_inst fuel ctx inst s = OK out` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  first_x_assum irule >> simp[] >>
  metis_tac[mm_dload_frame_reachable_rules]
QED

Resume mm_dload_frame_trace[blocks]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  Cases_on `fuel` >- simp[] >>
  rename1 `trace_blocks p d (SUC k) ctx fn s` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (once_rewrite_tac[dftGasFromListTraceDefsTheory.trace_defs] >> simp[]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >>
  once_rewrite_tac[dftGasFromListTraceDefsTheory.trace_defs] >>
  qpat_assum `lookup_block _ _ = SOME bb` (fn th => simp[NoAsms, th]) >>
  qpat_assum `eval_phis _ _ = _` (fn th => simp[NoAsms, th, MEM_APPEND]) >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  rpt gen_tac >> strip_tac
  >- metis_tac[] >>
  Cases_on `exec_block k ctx bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  qpat_x_assum `MEM _ _` mp_tac >> simp[NoAsms] >> disch_tac >>
  rename1 `exec_block k ctx bb _ = OK out` >>
  Cases_on `out.vs_halted` >>
  qpat_x_assum `MEM _ _` mp_tac >>
  pop_assum (fn th => simp[NoAsms, th] >> assume_tac th) >> disch_tac >>
  qpat_x_assum `!fuel' bb sp s''. _` irule >>
  qexistsl [`bb`, `e`, `k`, `id`, `out`, `sp`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `mm_dload_frame_reachable ctx fn bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by metis_tac[] >>
  drule_at (Pat `exec_block _ _ _ _ = _`) mm_dload_frame_block_exit >>
  disch_then (qspecl_then [`fn`, `LENGTH bb.bb_instructions -
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_inst_idx`] mp_tac) >>
  simp[] >>
  strip_tac >> metis_tac[mm_dload_frame_reachable_rules]
QED

Finalise mm_dload_frame_trace[local]

Theorem mm_dload_pair_provenance[local]:
  !fn insts bb dp.
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  MEM dp (find_dload_pairs (dfg_build_function fn) insts) ==>
  ?ld st v.
    MEM ld bb.bb_instructions /\
    ld.inst_opcode = DLOAD /\ ld.inst_operands = [dp.dp_src] /\
    ld.inst_outputs = [v] /\ ld.inst_id = dp.dp_dload_id /\
    MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
    st.inst_operands = [dp.dp_dst; Var v] /\
    st.inst_id = dp.dp_mstore_id /\ dp.dp_dst <> Var v /\
    dfg_get_uses (dfg_build_function fn) v = [st] /\
    (!u. MEM u (fn_insts fn) /\ MEM (Var v) u.inst_operands ==> u = st)
Proof
  rpt gen_tac >> simp[find_dload_pairs_def, MEM_MAP, MEM_FILTER] >>
  strip_tac >>
  gvs[IS_SOME_EXISTS] >>
  gvs[find_dload_mstore_pair_def, AllCaseEqs()] >>
  rename1 `dfg_get_uses (dfg_build_function fn) v = [st]` >>
  `MEM st (fn_insts fn)` by
    metis_tac[dfg_build_function_uses_sound, MEM] >>
  rename1 `MEM ld insts` >>
  `MEM ld bb.bb_instructions` by metis_tac[] >>
  gvs[dload_store_destination_def, AllCaseEqs()] >>
  qexistsl [`ld`, `st`, `v`] >> simp[] >>
  rpt strip_tac >>
  `!ops. MEM (Var v) ops ==> MEM v (venomInst$operand_vars ops)` by
    (Induct >> simp[venomInstTheory.operand_vars_def] >>
     Cases_on `h` >> simp[venomInstTheory.operand_var_def] >> metis_tac[]) >>
  `MEM v (venomInst$operand_vars u.inst_operands)` by metis_tac[] >>
  drule_all dfg_build_function_uses_complete >> simp[]
QED

Theorem mm_dload_frame_store_cached[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  MEM dp (find_dload_pairs (dfg_build_function fn) insts) /\
  mm_dload_frame_reachable ctx fn b t /\
  get_instruction b t.vs_inst_idx = SOME i /\
  i.inst_id = dp.dp_mstore_id ==>
  ?v. i.inst_opcode = MSTORE /\ i.inst_operands = [dp.dp_dst; Var v] /\
      mm_dload_cached dp.dp_src v t
Proof
  strip_tac >> drule_all mm_dload_pair_provenance >> strip_tac >>
  `MEM b fn.fn_blocks` by metis_tac[mm_dload_frame_reachable_location] >>
  `MEM i (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists `b` >> simp[] >>
     fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_EL]) >>
  `i = st` by metis_tac[wf_function_def, fn_insts_id_unique] >>
  qexists `v` >> simp[] >>
  qpat_x_assum `MEM ld bb.bb_instructions` mp_tac >>
  simp[MEM_EL] >> strip_tac >>
  irule mm_dload_frame_reachable_use >> simp[] >>
  goal_assum (drule_at (Pat `mm_dload_frame_reachable _ _ _ _`)) >> simp[] >>
  metis_tac[]
QED

Theorem mm_dload_pair_operands_avoid[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  MEM a (find_dload_pairs (dfg_build_function fn) insts) /\
  MEM b (find_dload_pairs (dfg_build_function fn) insts) /\
  MEM ld bb.bb_instructions /\ ld.inst_id = a.dp_dload_id /\
  ld.inst_opcode = DLOAD /\ ld.inst_outputs = [v] /\
  ld.inst_operands = [a.dp_src] ==>
  b.dp_src <> Var v /\ b.dp_dst <> Var v
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`fn`, `insts`, `bb`, `a`] mm_dload_pair_provenance) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `store_a.inst_operands = [a.dp_dst; Var out_a]` >>
  rename1 `load_a.inst_outputs = [out_a]` >>
  mp_tac (Q.SPECL [`fn`, `insts`, `bb`, `b`] mm_dload_pair_provenance) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `store_b.inst_operands = [b.dp_dst; Var out_b]` >>
  rename1 `load_b.inst_outputs = [out_b]` >>
  `!i. MEM i bb.bb_instructions ==> MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `fn_inst_ids_distinct fn` by gvs[wf_function_def] >>
  `ld = load_a` by metis_tac[fn_insts_id_unique] >>
  `v = out_a` by metis_tac[CONS_11] >>
  conj_tac
  >- (strip_tac >>
      `load_b = store_a` by metis_tac[MEM] >> gvs[]) >>
  strip_tac >>
  `store_b = store_a` by metis_tac[MEM] >>
  `out_b = out_a` by metis_tac[CONS_11, venomStateTheory.operand_11] >>
  metis_tac[]
QED

Theorem mm_dload_transform_cases[local]:
  !pairs i.
  (transform_dload_inst pairs i = mk_nop_from i /\
     ?dp. MEM dp pairs /\ dp.dp_dload_id = i.inst_id) \/
  (transform_dload_inst pairs i = i /\
     (!dp. MEM dp pairs ==> dp.dp_dload_id <> i.inst_id /\
                                dp.dp_mstore_id <> i.inst_id)) \/
  (?dp. MEM dp pairs /\ dp.dp_mstore_id = i.inst_id /\
        transform_dload_inst pairs i =
          mk_dloadbytes_inst i dp.dp_src dp.dp_dst)
Proof
  rpt gen_tac >>
  Cases_on `EXISTS (\dp. dp.dp_dload_id = i.inst_id) pairs`
  >- (disj1_tac >> simp[transform_dload_inst_def] >>
      gvs[EXISTS_MEM] >> metis_tac[]) >>
  Cases_on `FIND (\dp. dp.dp_mstore_id = i.inst_id) pairs`
  >- (disj2_tac >> disj1_tac >> simp[transform_dload_inst_def] >>
      `!dp. MEM dp pairs ==> dp.dp_mstore_id <> i.inst_id` by
        (qpat_x_assum `FIND _ _ = NONE` mp_tac >>
         Induct_on `pairs` >> simp[FIND_thm] >>
         rpt strip_tac >> gvs[] >> metis_tac[]) >>
      gvs[EVERY_MEM, EXISTS_MEM] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >>
  drule_then assume_tac venomExecProofsTheory.FIND_MEM >>
  drule_then assume_tac venomExecProofsTheory.FIND_P >>
  qexists `x` >> simp[transform_dload_inst_def] >> gvs[]
QED

Theorem mm_dload_transform_no_removed_use[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM a pairs /\ MEM ld bb.bb_instructions /\
  ld.inst_id = a.dp_dload_id /\ ld.inst_opcode = DLOAD /\
  ld.inst_outputs = [v] /\ ld.inst_operands = [a.dp_src] /\
  MEM i (fn_insts fn) ==>
  ~MEM (Var v) (transform_dload_inst pairs i).inst_operands
Proof
  strip_tac >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- simp[mk_nop_from_def]
  >- (simp[] >> strip_tac >>
      `MEM a (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
      drule_all_then strip_assume_tac mm_dload_pair_provenance >>
      `!j. MEM j bb.bb_instructions ==> MEM j (fn_insts fn)` by
        metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
      `fn_inst_ids_distinct fn` by gvs[wf_function_def] >>
      `ld = ld'` by metis_tac[fn_insts_id_unique] >>
      `v = v'` by metis_tac[CONS_11] >>
      `i = st` by metis_tac[] >>
      metis_tac[]) >>
  `dp.dp_src <> Var v /\ dp.dp_dst <> Var v` by
    (irule mm_dload_pair_operands_avoid >> metis_tac[]) >>
  simp[mk_dloadbytes_inst_def] >> metis_tac[]
QED

Theorem mm_dload_transform_id_outputs[local]:
  (transform_dload_inst pairs i).inst_id = i.inst_id /\
  (!v. MEM v (transform_dload_inst pairs i).inst_outputs ==>
       MEM v i.inst_outputs)
Proof
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases >>
  simp[mk_nop_from_def, mk_dloadbytes_inst_def]
QED

Theorem mm_dload_function_entry[local]:
  fn_entry_label (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
  fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def, transform_block_dload_def]
QED

Theorem mm_dload_transform_control[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM i (fn_insts fn) ==>
  (is_terminator (transform_dload_inst pairs i).inst_opcode =
     is_terminator i.inst_opcode) /\
  (((transform_dload_inst pairs i).inst_opcode = PHI) = (i.inst_opcode = PHI)) /\
  ((is_terminator i.inst_opcode \/ i.inst_opcode = PHI) ==>
     transform_dload_inst pairs i = i)
Proof
  strip_tac >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- (`MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
      drule_all_then strip_assume_tac mm_dload_pair_provenance >>
      `MEM ld (fn_insts fn)` by
        metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
      `i = ld` by metis_tac[fn_insts_id_unique, wf_function_def] >>
      simp[mk_nop_from_def, venomInstTheory.is_terminator_def])
  >- simp[] >>
  `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
  drule_all_then strip_assume_tac mm_dload_pair_provenance >>
  `i = st` by metis_tac[fn_insts_id_unique, wf_function_def] >>
  simp[mk_dloadbytes_inst_def, venomInstTheory.is_terminator_def]
QED

Theorem mm_dload_operand_origin:
  MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM i (fn_insts fn) /\
  MEM op (transform_dload_inst pairs i).inst_operands ==>
  op = Lit 32w \/ MEM op i.inst_operands \/
  ?ld. MEM ld (fn_insts fn) /\ MEM op ld.inst_operands
Proof
  strip_tac >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- gvs[mk_nop_from_def]
  >- metis_tac[] >>
  gvs[mk_dloadbytes_inst_def] >>
  `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
  drule_all_then strip_assume_tac mm_dload_pair_provenance >>
  `MEM ld (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  metis_tac[MEM]
QED

Theorem mm_dload_function_vars[local]:
  MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  !v. MEM v (fn_ir_vars
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)) ==>
  MEM v (fn_ir_vars fn)
Proof
  strip_tac >>
  simp[fn_ir_vars_def, block_ir_vars_def, MEM_FLAT, MEM_MAP,
       transform_block_dload_def, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  rename1 `MEM i b.bb_instructions` >>
  `MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  gvs[inst_ir_vars_def, venomInstTheory.inst_uses_def,
      passSharedDefsTheory.MEM_operand_vars_eq_Var]
  >- metis_tac[mm_dload_transform_id_outputs] >>
  `MEM (Var v) i.inst_operands \/
   ?ld. MEM ld (fn_insts fn) /\ MEM (Var v) ld.inst_operands` by
    metis_tac[mm_dload_operand_origin, venomStateTheory.operand_distinct] >>
  gvs[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[]
QED

Theorem mm_dload_function_labels[local]:
  MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  !l. MEM l (fn_ir_labels
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)) ==>
  MEM l (fn_ir_labels fn)
Proof
  strip_tac >>
  simp[fn_ir_labels_def, block_ir_labels_def, inst_ir_labels_def,
       MEM_operand_ir_labels, MEM_FLAT, MEM_MAP,
       transform_block_dload_def, PULL_EXISTS] >>
  rpt strip_tac >> gvs[]
  >- metis_tac[] >>
  rename1 `MEM i b.bb_instructions` >>
  `MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `MEM (Label l) i.inst_operands \/
   ?ld. MEM ld (fn_insts fn) /\ MEM (Label l) ld.inst_operands` by
    metis_tac[mm_dload_operand_origin, venomStateTheory.operand_distinct] >>
  gvs[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[]
QED

Theorem mm_dload_function_ids[local]:
  fn_ir_inst_ids
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
  fn_ir_inst_ids fn
Proof
  simp[fn_ir_inst_ids_def, block_ir_inst_ids_def, transform_block_dload_def,
       MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[block_ir_inst_ids_def] >>
  irule MAP_CONG >> simp[mm_dload_transform_id_outputs]
QED

Theorem mm_dload_function_supply[local]:
  ir_supply_covers_fn supply fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  ir_supply_covers_fn supply
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
Proof
  simp[ir_supply_covers_fn_def, mm_dload_function_ids, list_subset_def, EVERY_MEM] >>
  metis_tac[mm_dload_function_vars, mm_dload_function_labels]
QED

Theorem mm_dload_function_cfg[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  fn_cfg_edge (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
  fn_cfg_edge fn
Proof
  strip_tac >> simp[FUN_EQ_THM, fn_cfg_edge_def, MEM_MAP] >>
  rpt gen_tac >>
  `!b. MEM b fn.fn_blocks ==>
    (transform_block_dload pairs b).bb_label = b.bb_label /\
    bb_succs (transform_block_dload pairs b) = bb_succs b` by
    (rpt strip_tac >- simp[transform_block_dload_def] >>
     gvs[] >> irule selected_dload_succs >> metis_tac[wf_function_def]) >>
  metis_tac[]
QED

Theorem mm_dload_function_path[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  !path. is_fn_path
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) path =
    is_fn_path fn path
Proof
  strip_tac >>
  `fn_cfg_edge (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
   fn_cfg_edge fn` by metis_tac[mm_dload_function_cfg] >>
  Induct >> simp[is_fn_path_def] >> Cases_on `path` >> gvs[is_fn_path_def]
QED

Theorem mm_dload_function_dominates[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  !d n. fn_dominates
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) d n =
    fn_dominates fn d n
Proof
  strip_tac >>
  `fn_cfg_edge (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
   fn_cfg_edge fn` by metis_tac[mm_dload_function_cfg] >>
  `!p. is_fn_path (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) p =
       is_fn_path fn p` by metis_tac[mm_dload_function_path] >>
  simp[fn_dominates_def, fn_reachable_def, mm_dload_function_entry]
QED

Theorem mm_dload_used_def_retained[local]:
  fn_inst_wf fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM d (fn_insts fn) /\ MEM v d.inst_outputs /\
  MEM i (fn_insts fn) /\ MEM (Var v) (transform_dload_inst pairs i).inst_operands ==>
  MEM v (transform_dload_inst pairs d).inst_outputs
Proof
  strip_tac >>
  qspecl_then [`pairs`, `d`] strip_assume_tac mm_dload_transform_cases
  >- (`MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
      drule_all_then strip_assume_tac mm_dload_pair_provenance >>
      `MEM ld (fn_insts fn)` by
        metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
      `d = ld` by metis_tac[fn_insts_id_unique, wf_function_def] >>
      `v = v'` by metis_tac[MEM] >>
      metis_tac[mm_dload_transform_no_removed_use])
  >- simp[] >>
  `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
  drule_all_then strip_assume_tac mm_dload_pair_provenance >>
  `d = st` by metis_tac[fn_insts_id_unique, wf_function_def] >>
  `inst_wf d` by
    (gvs[fn_inst_wf_def, venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  gvs[inst_wf_def]
QED

Theorem mm_dload_available_transport[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM b fn.fn_blocks /\ def_available_at fn b point v /\
  (!d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
       MEM v (transform_dload_inst pairs d).inst_outputs) ==>
  def_available_at
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
    (transform_block_dload pairs b) (OPTION_MAP (transform_dload_inst pairs) point) v
Proof
  strip_tac >>
  qpat_x_assum `def_available_at _ _ _ _` mp_tac >>
  simp[def_available_at_def] >> strip_tac >>
  qexistsl [`transform_block_dload pairs def_bb`, `transform_dload_inst pairs def_inst`] >>
  `MEM def_inst (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `fn_dominates
     (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
     def_bb.bb_label b.bb_label` by metis_tac[mm_dload_function_dominates] >>
  `transform_block_dload pairs def_bb = transform_block_dload pairs b ==> def_bb = b` by
    (strip_tac >>
     `def_bb.bb_label = b.bb_label` by
       (qpat_x_assum `transform_block_dload _ _ = _` mp_tac >>
        simp[transform_block_dload_def, venomInstTheory.basic_block_component_equality]) >>
     metis_tac[same_label_same_block]) >>
  simp[transform_block_dload_def, MEM_MAP] >>
  conj_tac >- metis_tac[transform_block_dload_def] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  strip_tac >> `def_bb = b` by metis_tac[transform_block_dload_def] >>
  Cases_on `point` >> gvs[] >>
  qexistsl [`i`, `j`] >> simp[EL_MAP] >> decide_tac
QED

Theorem mm_dload_available_ready[local]:
  wf_function fn /\ MEM db fn.fn_blocks /\ MEM b fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ q < LENGTH b.bb_instructions /\
  def_available_at fn db (SOME (EL p db.bb_instructions)) v /\
  mm_dload_ready fn db p b q ==>
  def_available_at fn b (SOME (EL q b.bb_instructions)) v
Proof
  simp[def_available_at_def, mm_dload_ready_def] >> strip_tac >>
  `fn_dominates fn def_bb.bb_label b.bb_label` by
    (gvs[fn_dominates_cfg_analyze] >> metis_tac[dominates_trans]) >>
  qexistsl [`def_bb`, `def_inst`] >> simp[] >> strip_tac >>
  `db = b` by
    (qspec_then `fn` strip_assume_tac fn_dominates_strict_measure >>
     `db.bb_label = b.bb_label` by
       (spose_not_then assume_tac >>
        `depth db.bb_label < depth b.bb_label /\ depth b.bb_label < depth db.bb_label` by
          metis_tac[] >> decide_tac) >>
     metis_tac[same_label_same_block]) >>
  gvs[] >>
  `p < LENGTH b.bb_instructions` by decide_tac >>
  `j = p` by metis_tac[inst_ids_el_eq, wf_function_def] >>
  qexistsl [`i`, `q`] >> simp[] >> decide_tac
QED

Theorem mm_dload_new_use_available[local]:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode <> PHI /\
  MEM (Var v) (transform_dload_inst pairs i).inst_operands ==>
  def_available_at fn b (SOME i) v
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `!b i v. MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\
     i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands ==>
     def_available_at fn b (SOME i) v` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- gvs[mk_nop_from_def]
  >- metis_tac[] >>
  `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
  drule_all_then strip_assume_tac mm_dload_pair_provenance >>
  `i = st` by metis_tac[fn_insts_id_unique, wf_function_def] >>
  gvs[mk_dloadbytes_inst_def] >>
  `def_available_at fn bb (SOME ld) v` by simp[MEM] >>
  `?p. p < LENGTH bb.bb_instructions /\ ld = EL p bb.bb_instructions` by metis_tac[MEM_EL] >>
  `?q. q < LENGTH b.bb_instructions /\ i = EL q b.bb_instructions` by metis_tac[MEM_EL] >>
  `mm_dload_ready fn bb p b q` by
    (irule mm_dload_ready_use >> simp[] >>
     qpat_x_assum `ld = EL p _` (fn th => rewrite_tac[GSYM th]) >>
     qpat_x_assum `i = EL q _` (fn th => rewrite_tac[GSYM th]) >> simp[]) >>
  metis_tac[mm_dload_available_ready]
QED

Theorem mm_dload_ordinary_available[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode <> PHI /\
  MEM (Var v) (transform_dload_inst pairs i).inst_operands ==>
  def_available_at
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
    (transform_block_dload pairs b) (SOME (transform_dload_inst pairs i)) v
Proof
  strip_tac >>
  `def_available_at fn b (SOME i) v` by metis_tac[mm_dload_new_use_available] >>
  `MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `!d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
       MEM v (transform_dload_inst pairs d).inst_outputs` by
    metis_tac[mm_dload_used_def_retained] >>
  drule_all mm_dload_available_transport >> simp[]
QED

Theorem mm_dload_phi_transport[local]:
  fn_inst_wf fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI /\
  phi_edge_uses_wf fn b i ==>
  phi_edge_uses_wf
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
    (transform_block_dload pairs b) (transform_dload_inst pairs i)
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `transform_dload_inst pairs i = i` by metis_tac[mm_dload_transform_control] >>
  `fn_cfg_edge (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) =
   fn_cfg_edge fn` by metis_tac[mm_dload_function_cfg] >>
  fs[phi_edge_uses_wf_def] >>
  rpt strip_tac >>
  `?pred_bb. MEM pred_bb fn.fn_blocks /\ pred_bb.bb_label = pred /\
    fn_cfg_edge fn pred b.bb_label /\ def_available_at fn pred_bb NONE v` by metis_tac[] >>
  `MEM (Var v) i.inst_operands` by metis_tac[phi_pairs_mem_var] >>
  `!d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
       MEM v (transform_dload_inst pairs d).inst_outputs` by
    metis_tac[mm_dload_used_def_retained] >>
  `def_available_at
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
    (transform_block_dload pairs pred_bb) NONE v` by
    (drule_all mm_dload_available_transport >> simp[]) >>
  qexists_tac `transform_block_dload pairs pred_bb` >>
  simp[transform_block_dload_def, MEM_MAP] >> metis_tac[transform_block_dload_def]
QED

Theorem mm_dload_function_ssa[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  wf_ssa (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
Proof
  strip_tac >> rewrite_tac[wf_ssa_def] >> conj_tac
  >- metis_tac[dload_function_ssa, wf_ssa_def] >>
  simp[def_dominates_uses_def, MEM_MAP] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM b fn.fn_blocks` >>
  qpat_x_assum `_ = transform_block_dload _ b` SUBST_ALL_TAC >>
  fs[transform_block_dload_def, MEM_MAP] >>
  rename1 `MEM i b.bb_instructions` >>
  `MEM i (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `((transform_dload_inst pairs i).inst_opcode = PHI) = (i.inst_opcode = PHI)` by
    metis_tac[mm_dload_transform_control] >>
  qpat_assum `pairs = _` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE[GSYM th]) >> pure_rewrite_tac[GSYM th] >> assume_tac th) >>
  Cases_on `i.inst_opcode = PHI` >> fs[]
  >- (`phi_edge_uses_wf fn b i` by metis_tac[wf_ssa_def, def_dominates_uses_def] >>
      drule_all mm_dload_phi_transport >> simp[transform_block_dload_def]) >>
  simp[] >> rpt strip_tac >>
  metis_tac[mm_dload_ordinary_available, transform_block_dload_def]
QED

Theorem mm_dload_store_step[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var v] /\
  mm_dload_cached src v s /\
  ~(?err. step_inst fuel ctx i s = Error err) ==>
  step_inst fuel ctx (mk_dloadbytes_inst i src dst) s =
    step_inst fuel ctx i s
Proof
  strip_tac >>
  gvs[mm_dload_cached_def] >>
  fs[mk_dloadbytes_inst_def, step_inst_non_invoke] >>
  fs[step_inst_base_def] >>
  gvs[exec_write2_def, eval_operand_def, AllCaseEqs()] >>
  Cases_on `eval_operand dst s` >> gvs[] >>
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  `32 MOD dimword (:256) = 32` by simp[wordsTheory.dimword_def] >>
  qspecl_then [`w2n off`, `w2n x`, `s`] mp_tac
    dload_mstore_eq_dloadbytes >> simp[]
QED

Theorem mm_dload_producer_step[local]:
  i.inst_opcode = DLOAD /\ step_inst fuel ctx i s = OK t /\
  state_equiv vars s u /\ set i.inst_outputs SUBSET vars ==>
  step_inst fuel ctx (mk_nop_from i) u = OK u /\ state_equiv vars t u
Proof
  strip_tac >> conj_tac
  >- simp[step_inst_non_invoke, step_inst_base_def, mk_nop_from_def] >>
  irule state_equiv_effect_free_compose >>
  goal_assum (drule_at Any) >>
  qexists `s` >> simp[] >>
  irule venomInstProofsTheory.step_effect_free_state_equiv >>
  simp[venomInstTheory.is_effect_free_op_def] >> metis_tac[]
QED

Theorem mm_dload_consumer_step[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var v] /\
  mm_dload_cached src v s /\ state_equiv vars s u /\
  (!x. src = Var x \/ dst = Var x ==> x NOTIN vars) /\
  ~(?err. step_inst fuel ctx i s = Error err) ==>
  result_equiv vars (step_inst fuel ctx i s)
    (step_inst fuel ctx (mk_dloadbytes_inst i src dst) u)
Proof
  strip_tac >>
  `step_inst fuel ctx (mk_dloadbytes_inst i src dst) s =
     step_inst fuel ctx i s` by (irule mm_dload_store_step >> simp[] >> metis_tac[]) >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >>
  irule execEquivPropsTheory.step_inst_result_equiv >>
  simp[mk_dloadbytes_inst_def] >> metis_tac[operand_distinct]
QED

Theorem mm_dload_store_ranges[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var v] /\
  mm_dload_cached src v s ==>
  inst_mem_ranges (mk_dloadbytes_inst i src dst) s = inst_mem_ranges i s
Proof
  strip_tac >>
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  gvs[mm_dload_cached_def, inst_mem_ranges_def,
      contextCodegenRelTheory.source_memory_read_ranges_def,
      codegenRelTheory.source_memory_write_ranges_def,
      codegenRelTheory.fixed_source_write_range_def,
      codegenRelTheory.sized_source_write_range_def,
      mk_dloadbytes_inst_def, eval_operand_def, wordsTheory.dimword_def] >>
  Cases_on `eval_operand dst s` >> simp[]
QED

Theorem mm_dload_step_back_image[local]:
  (!i. i.inst_opcode = ASSIGN ==> f i = i) /\
  (!i. set (f i).inst_outputs SUBSET set i.inst_outputs) /\
  step_back_assign i p = SOME q ==>
  step_back_assign (f i) p = SOME q
Proof
  strip_tac >> Cases_on `p` >>
  gvs[contextCodegenRelTheory.step_back_assign_def, AllCaseEqs()] >>
  Cases_on `i.inst_opcode = ASSIGN` >> gvs[] >>
  `~MEM s (f i).inst_outputs` by metis_tac[pred_setTheory.SUBSET_DEF] >> simp[]
QED

Theorem mm_dload_same_after_image[local]:
  (!i. i.inst_opcode = ASSIGN ==> f i = i) /\
  (!i. set (f i).inst_outputs SUBSET set i.inst_outputs) ==>
  !xs p q. same_after_assigns xs p q ==> same_after_assigns (MAP f xs) p q
Proof
  strip_tac >> Induct_on `xs` >>
  simp[contextCodegenRelTheory.same_after_assigns_def] >>
  rpt strip_tac >> Cases_on `p = q` >> gvs[] >>
  Cases_on `step_back_assign h p` >> gvs[] >>
  Cases_on `step_back_assign h q` >> gvs[] >>
  `step_back_assign (f h) p = SOME x` by metis_tac[mm_dload_step_back_image] >>
  `step_back_assign (f h) q = SOME x'` by metis_tac[mm_dload_step_back_image] >>
  simp[]
QED

Theorem mm_dload_revert_pair_image[local]:
  (!x. x.inst_opcode = ASSIGN ==> f x = x) /\
  (!x. set (f x).inst_outputs SUBSET set x.inst_outputs) /\
  (!x. (get_instruction bb i = SOME x \/ get_instruction bb j = SOME x) ==>
       f x = x) /\
  cb.bb_instructions = MAP f bb.bb_instructions /\ revert_forward_pair bb i j ==>
  revert_forward_pair cb i j
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair bb i j` mp_tac >>
  rewrite_tac[contextCodegenRelTheory.revert_forward_pair_def] >> strip_tac >>
  `!n. get_instruction cb n = OPTION_MAP f (get_instruction bb n)` by
    metis_tac[scfg_get_instruction_map] >>
  `!k. i < k /\ k < j ==> get_instruction cb k = get_instruction bb k` by
    (rpt strip_tac >> Cases_on `get_instruction bb k` >> simp[] >>
     `x.inst_opcode = ASSIGN` by metis_tac[] >> simp[]) >>
  `TAKE (j - SUC i) (DROP (SUC i) cb.bb_instructions) =
    TAKE (j - SUC i) (DROP (SUC i) bb.bb_instructions)` by
    (`j < LENGTH bb.bb_instructions` by fs[venomInstTheory.get_instruction_def] >>
     `j - SUC i <= LENGTH bb.bb_instructions - SUC i` by decide_tac >>
     irule LIST_EQ >> simp[LENGTH_TAKE_EQ, LENGTH_DROP] >> rpt strip_tac >>
     rename1 `n < _` >> gvs[LENGTH_TAKE_EQ, LENGTH_DROP] >>
     `i < SUC i + n /\ SUC i + n < j` by decide_tac >>
     `SUC i + n < LENGTH bb.bb_instructions` by decide_tac >>
     `EL (SUC i + n) cb.bb_instructions = EL (SUC i + n) bb.bb_instructions` by
       (first_x_assum (qspec_then `SUC i + n` mp_tac) >>
        simp[venomInstTheory.get_instruction_def, EL_MAP]) >>
     gvs[EL_TAKE, EL_DROP, EL_MAP, arithmeticTheory.ADD_COMM]) >>
  `f inst1 = inst1 /\ f inst2 = inst2` by metis_tac[] >>
  simp[GSYM MAP_TAKE, GSYM MAP_REVERSE] >> conj_tac
  >- (rpt strip_tac >> gvs[] >>
      `z.inst_opcode = ASSIGN` by metis_tac[] >> simp[]) >>
  rpt conj_tac >> irule mm_dload_same_after_image >> simp[]
QED

Theorem mm_dload_other_unchanged[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM i (fn_insts fn) /\ i.inst_opcode <> DLOAD /\ i.inst_opcode <> MSTORE ==>
  transform_dload_inst pairs i = i
Proof
  strip_tac >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- (`MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
      drule_all_then strip_assume_tac mm_dload_pair_provenance >>
      `MEM ld (fn_insts fn)` by
        metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
      `i = ld` by metis_tac[fn_insts_id_unique, wf_function_def] >> gvs[]) >>
  `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
  drule_all_then strip_assume_tac mm_dload_pair_provenance >>
  `i = st` by metis_tac[fn_insts_id_unique, wf_function_def] >> gvs[]
QED

Theorem mm_dload_block_revert_pair[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ MEM b fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  revert_forward_pair b i j ==>
  revert_forward_pair (transform_block_dload pairs b) i j
Proof
  strip_tac >> irule mm_dload_revert_pair_image >>
  qexists `b` >> qexists `\x. if MEM x (fn_insts fn) then transform_dload_inst pairs x else x` >>
  `!x. MEM x b.bb_instructions ==> MEM x (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  pure_rewrite_tac[BETA_THM] >> rpt conj_tac
  >- (rpt strip_tac >> BETA_TAC >> IF_CASES_TAC >> simp[] >>
      irule mm_dload_other_unchanged >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> BETA_TAC >> IF_CASES_TAC >> simp[] >>
      irule mm_dload_other_unchanged >>
      fs[contextCodegenRelTheory.revert_forward_pair_def] >> simp[] >> metis_tac[])
  >- (gen_tac >> BETA_TAC >> IF_CASES_TAC >> simp[pred_setTheory.SUBSET_DEF] >>
      metis_tac[mm_dload_transform_id_outputs]) >>
  simp[transform_block_dload_def, MAP_EQ_f]
QED

Theorem mm_dload_revert_forward[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  state_equiv vars s t /\ in_revert_forward fn s ==>
  in_revert_forward
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) t
Proof
  strip_tac >> fs[contextCodegenRelTheory.in_revert_forward_def] >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx` by
    gvs[state_equiv_def] >>
  qexists `transform_block_dload pairs bb'` >> conj_tac
  >- (mp_tac passSimulationPropsTheory.lookup_block_map >>
      disch_then (qspecl_then [`t.vs_current_bb`, `fn.fn_blocks`,
                              `transform_block_dload pairs`] mp_tac) >>
      simp[transform_block_dload_def] >> metis_tac[]) >>
  `MEM bb' fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  fs[contextCodegenRelTheory.revert_forward_at_def] >> qexists `j` >>
  metis_tac[mm_dload_block_revert_pair]
QED

Theorem mm_dload_unchanged_step[local]:
  state_equiv vars s t /\
  (!x. MEM (Var x) i.inst_operands ==> x NOTIN vars) ==>
  result_equiv vars (step_inst fuel ctx i s) (step_inst fuel ctx i t)
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (irule removeUnusedProofsTheory.step_inst_result_equiv_full >>
      simp[venomInstTheory.is_terminator_def]) >>
  irule execEquivPropsTheory.step_inst_result_equiv >> simp[]
QED

Theorem mm_dload_ranges_equiv[local]:
  state_equiv vars s t /\
  (!x. MEM (Var x) i.inst_operands ==> x NOTIN vars) ==>
  inst_mem_ranges i s = inst_mem_ranges i t
Proof
  strip_tac >> irule o1ContractCfgNormTheory.supply_inst_mem_ranges_cong >>
  reverse conj_tac >- gvs[state_equiv_def, execution_equiv_def] >>
  rpt strip_tac >> irule stateEquivProofsTheory.eval_operand_equiv >>
  qexists `vars` >> metis_tac[]
QED

Theorem mm_dload_removed_operand_avoid[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs} /\
  MEM i (fn_insts fn) ==>
  (!x. MEM (Var x) (transform_dload_inst pairs i).inst_operands ==> x NOTIN vars)
Proof
  strip_tac >> rpt strip_tac >>
  qpat_x_assum `vars = _` SUBST_ALL_TAC >>
  fs[pred_setTheory.IN_GSPEC_IFF] >>
  `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
  drule_all_then strip_assume_tac mm_dload_pair_provenance >>
  `MEM ld (fn_insts fn) /\ MEM ld' (fn_insts fn)` by
    metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
  `ld = ld'` by metis_tac[fn_insts_id_unique, wf_function_def] >>
  gvs[] >> metis_tac[mm_dload_transform_no_removed_use]
QED

Theorem mm_dload_static_mem_ok[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM i (fn_insts fn) /\ state_equiv vars s t /\
  (!x. MEM (Var x) (transform_dload_inst pairs i).inst_operands ==> x NOTIN vars) /\
  (!dp. MEM dp pairs /\ dp.dp_mstore_id = i.inst_id ==>
    ?v. i.inst_opcode = MSTORE /\ i.inst_operands = [dp.dp_dst; Var v] /\
        mm_dload_cached dp.dp_src v s) /\
  static_mem_ok eom ctx fn i s ==>
  static_mem_ok eom ctx
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
    (transform_dload_inst pairs i) t
Proof
  strip_tac >> qpat_x_assum `static_mem_ok _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[mmTraceProofsTheory.mm_static_mem_ok_def] >> strip_tac
  >- metis_tac[mm_dload_revert_forward] >>
  `inst_mem_ranges (transform_dload_inst pairs i) s =
   inst_mem_ranges (transform_dload_inst pairs i) t` by
    (irule mm_dload_ranges_equiv >> metis_tac[]) >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- simp[inst_mem_ranges_def, mk_nop_from_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
  >- fs[arithmeticTheory.ADD_COMM] >>
  `?v. i.inst_opcode = MSTORE /\ i.inst_operands = [dp.dp_dst; Var v] /\
       mm_dload_cached dp.dp_src v s` by metis_tac[] >>
  `inst_mem_ranges (mk_dloadbytes_inst i dp.dp_src dp.dp_dst) s =
   inst_mem_ranges i s` by (irule mm_dload_store_ranges >> metis_tac[]) >>
  fs[arithmeticTheory.ADD_COMM]
QED

Theorem mm_dload_zero_write[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  MEM i (fn_insts fn) /\ mm_zero_write fn i /\
  fn' = fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks ==>
  mm_zero_write fn' (transform_dload_inst pairs i)
Proof
  strip_tac >>
  `transform_dload_inst pairs i = i` by
    (qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases >> simp[]
     >- (`MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
         drule_all_then strip_assume_tac mm_dload_pair_provenance >>
         `MEM ld (fn_insts fn)` by
           metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
         `i = ld` by metis_tac[fn_insts_id_unique, wf_function_def] >>
         gvs[mm_zero_write_def, is_zero_store_def, is_calldatasize_copy_def]) >>
     `MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
     drule_all_then strip_assume_tac mm_dload_pair_provenance >>
     `i = st` by metis_tac[fn_insts_id_unique, wf_function_def] >>
     gvs[mm_zero_write_def, is_zero_store_def, is_calldatasize_copy_def,
         operand_lit_val_def]) >>
  qpat_assum `transform_dload_inst pairs i = i` (fn th =>
    pure_rewrite_tac[th, mm_zero_write_def]) >>
  qpat_x_assum `mm_zero_write fn i` (strip_assume_tac o REWRITE_RULE[mm_zero_write_def])
  >- simp[] >>
  `?dst src size v producer.
      i.inst_opcode = CALLDATACOPY /\ i.inst_operands = [dst; src; size] /\
      IS_SOME (operand_lit_val dst) /\ IS_SOME (operand_lit_val size) /\
      operand_var src = SOME v /\
      dfg_get_def (dfg_build_function fn) v = SOME producer /\
      producer.inst_opcode = CALLDATASIZE` by
    (qpat_x_assum `is_calldatasize_copy _ _` mp_tac >>
     simp[NoAsms, is_calldatasize_copy_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `wf_function fn' /\ wf_ssa fn'` by
    metis_tac[selected_dload_function_wf, mm_dload_function_ssa] >>
  `MEM producer (fn_insts fn) /\ MEM v producer.inst_outputs` by
    metis_tac[dfg_build_function_correct] >>
  `transform_dload_inst pairs producer = producer` by
    (irule mm_dload_other_unchanged >> simp[] >>
     qexistsl [`bb`, `fn`, `insts`] >> simp[]) >>
  `MEM producer (fn_insts fn')` by
    (qpat_x_assum `fn' = _` SUBST1_TAC >>
     fs[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
     simp[MEM_MAP, PULL_EXISTS, transform_block_dload_def] >> metis_tac[]) >>
  `dfg_get_def (dfg_build_function fn') v = SOME producer` by
    metis_tac[mm_dfg_build_matches, wf_ssa_def, mm_dfg_matches_defines] >>
  disj2_tac >> qpat_x_assum `fn' = _` kall_tac >> simp[is_calldatasize_copy_def]
QED

Theorem mm_dload_nonerror_load[local]:
  i.inst_opcode = DLOAD /\ i.inst_operands = [src] /\ i.inst_outputs = [v] /\
  ~(?e. step_inst fuel ctx i s = Error e) ==>
  ?u. step_inst fuel ctx i s = OK u
Proof
  strip_tac >>
  qpat_x_assum `~(?e. step_inst _ _ i s = _)` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def, AllCaseEqs()] >>
  Cases_on `eval_operand src s` >> simp[]
QED

Theorem mm_dload_step_equiv[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs} /\
  MEM i (fn_insts fn) /\ state_equiv vars s t /\
  (!dp. MEM dp pairs /\ dp.dp_mstore_id = i.inst_id ==>
    ?v. i.inst_opcode = MSTORE /\ i.inst_operands = [dp.dp_dst; Var v] /\
        mm_dload_cached dp.dp_src v s) /\
  ~(?err. step_inst fuel ctx i s = Error err) ==>
  result_equiv vars (step_inst fuel ctx i s)
    (step_inst fuel ctx (transform_dload_inst pairs i) t)
Proof
  strip_tac >>
  `!x. MEM (Var x) (transform_dload_inst pairs i).inst_operands ==> x NOTIN vars` by
    metis_tac[mm_dload_removed_operand_avoid] >>
  qspecl_then [`pairs`, `i`] strip_assume_tac mm_dload_transform_cases
  >- (`MEM dp (find_dload_pairs (dfg_build_function fn) insts)` by metis_tac[] >>
      drule_all_then strip_assume_tac mm_dload_pair_provenance >>
      `MEM ld (fn_insts fn)` by
        metis_tac[MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
      `i = ld` by metis_tac[fn_insts_id_unique, wf_function_def] >>
      `set i.inst_outputs SUBSET vars` by
        (simp[pred_setTheory.SUBSET_DEF] >> rpt strip_tac >>
         qpat_x_assum `vars = _` SUBST_ALL_TAC >>
         simp[pred_setTheory.IN_GSPEC_IFF] >> metis_tac[MEM]) >>
      `?z. step_inst fuel ctx i s = OK z` by
        metis_tac[mm_dload_nonerror_load] >>
      `step_inst fuel ctx (mk_nop_from i) t = OK t /\ state_equiv vars z t` by
        (irule mm_dload_producer_step >> metis_tac[]) >>
      metis_tac[result_equiv_def])
  >- gvs[mm_dload_unchanged_step] >>
  `?v. i.inst_opcode = MSTORE /\ i.inst_operands = [dp.dp_dst; Var v] /\
       mm_dload_cached dp.dp_src v s` by metis_tac[] >>
  qpat_assum `transform_dload_inst pairs i = _` (fn th => pure_rewrite_tac[th]) >>
  irule mm_dload_consumer_step >>
  qpat_x_assum `vars = _` kall_tac >>
  fs[mk_dloadbytes_inst_def] >> metis_tac[]
QED

Theorem mm_dload_reachable_inst[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs} /\
  mm_dload_frame_reachable ctx fn b s /\
  get_instruction b s.vs_inst_idx = SOME i /\ state_equiv vars s t ==>
  (~(?err. step_inst fuel ctx i s = Error err) ==>
    result_equiv vars (step_inst fuel ctx i s)
      (step_inst fuel ctx (transform_dload_inst pairs i) t)) /\
  (mm_mem_ok L eom ctx fn i s ==>
    mm_mem_ok L eom ctx
      (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
      (transform_dload_inst pairs i) t)
Proof
  strip_tac >>
  `MEM b fn.fn_blocks` by metis_tac[mm_dload_frame_reachable_location] >>
  `MEM i (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists `b` >> simp[] >>
     fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_EL]) >>
  `!dp. MEM dp pairs /\ dp.dp_mstore_id = i.inst_id ==>
    ?v. i.inst_opcode = MSTORE /\ i.inst_operands = [dp.dp_dst; Var v] /\
        mm_dload_cached dp.dp_src v s` by
    (rpt strip_tac >> irule mm_dload_frame_store_cached >> metis_tac[]) >>
  conj_tac >- metis_tac[mm_dload_step_equiv] >>
  `!x. MEM (Var x) (transform_dload_inst pairs i).inst_operands ==> x NOTIN vars` by
    metis_tac[mm_dload_removed_operand_avoid] >>
  disch_tac >> irule mm_mem_ok_transport >>
  qexistsl [`fn`, `i`, `s`] >> simp[] >> rpt conj_tac
  >- fs[state_equiv_def]
  >- (strip_tac >> metis_tac[mm_dload_zero_write]) >>
  strip_tac >> drule_all mm_dload_static_mem_ok >> simp[]
QED

Theorem mm_dload_phi_image[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts ==>
  !xs. EVERY (\i. MEM i (fn_insts fn)) xs ==>
    phi_prefix_length (MAP (transform_dload_inst pairs) xs) = phi_prefix_length xs /\
    eval_phis s (MAP (transform_dload_inst pairs) xs) = eval_phis s xs
Proof
  strip_tac >>
  qpat_assum `pairs = _` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE[GSYM th]) >> assume_tac th) >>
  Induct
  >- simp[phi_prefix_length_def, eval_phis_def] >>
  gen_tac >> pure_rewrite_tac[EVERY_DEF, MAP, BETA_THM] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `((transform_dload_inst pairs h).inst_opcode = PHI) = (h.inst_opcode = PHI)` by
    metis_tac[mm_dload_transform_control] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`transform_dload_inst pairs h = h` by metis_tac[mm_dload_transform_control] >>
      qpat_x_assum `pairs = _` kall_tac >>
      simp[phi_prefix_length_def, eval_phis_def]) >>
  qpat_x_assum `pairs = _` kall_tac >>
  simp[phi_prefix_length_def, eval_phis_def]
QED

Theorem mm_dload_phi_equiv[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs} /\
  EVERY (\i. MEM i (fn_insts fn)) xs /\
  state_equiv vars s t /\ eval_phis s xs = OK sp ==>
  ?tp. eval_phis t (MAP (transform_dload_inst pairs) xs) = OK tp /\
       state_equiv vars sp tp
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==> x NOTIN vars) xs` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM i xs` >>
     `MEM i (fn_insts fn)` by gvs[EVERY_MEM] >>
     `transform_dload_inst pairs i = i` by metis_tac[mm_dload_transform_control] >>
     metis_tac[mm_dload_removed_operand_avoid]) >>
  `eval_phis t (MAP (transform_dload_inst pairs) xs) = eval_phis t xs` by
    metis_tac[mm_dload_phi_image] >>
  metis_tac[venomExecProofsTheory.eval_phis_state_equiv]
QED

Theorem mm_dload_block_equiv[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs} ==>
  !n s t d. n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    mm_dload_frame_reachable ctx fn b s /\ state_equiv vars s t /\
    ~(?err. exec_block fuel ctx b s = Error err) /\
    EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_block [] d fuel ctx fn b s) ==>
    result_equiv vars (exec_block fuel ctx b s)
      (exec_block fuel ctx (transform_block_dload pairs b) t) /\
    EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_block [] d fuel ctx
        (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
        (transform_block_dload pairs b) t)
Proof
  strip_tac >> completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_equiv_def] >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (qpat_x_assum `~(?err. _)` mp_tac >> simp[Once exec_block_def]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  `get_instruction (transform_block_dload pairs b) t.vs_inst_idx =
     SOME (transform_dload_inst pairs i)` by
    gvs[venomInstTheory.get_instruction_def, transform_block_dload_def, EL_MAP, AllCaseEqs()] >>
  `~(?err. step_inst fuel ctx i s = Error err)` by
    (strip_tac >> qpat_x_assum `~(?err. exec_block _ _ _ _ = _)` mp_tac >>
     simp[Once exec_block_def]) >>
  `result_equiv vars (step_inst fuel ctx i s)
    (step_inst fuel ctx (transform_dload_inst pairs i) t) /\
   (mm_mem_ok L eom ctx fn i s ==>
     mm_mem_ok L eom ctx
       (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
       (transform_dload_inst pairs i) t)` by
    metis_tac[mm_dload_reachable_inst] >>
  suspend "steps"
QED

Resume mm_dload_block_equiv[steps]:
  `MEM i (fn_insts fn)` by
    (drule_all mm_dload_frame_reachable_location >> strip_tac >>
     fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
     metis_tac[MEM_EL, MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def]) >>
  `is_terminator (transform_dload_inst pairs i).inst_opcode = is_terminator i.inst_opcode` by
    metis_tac[mm_dload_transform_control] >>
  qpat_x_assum `pairs = _` kall_tac >>
  qpat_x_assum `vars = _` kall_tac >>
  qpat_x_assum `EVERY _ (trace_block _ _ _ _ _ _ _)` mp_tac >>
  simp[Once trace_defs, EVERY_APPEND] >> strip_tac >>
  `EVERY (\((p,k,id),f,j,u). p = [] ==> mm_mem_ok L eom ctx f j u)
    (trace_step [] d fuel ctx
      (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
      (transform_dload_inst pairs i) t)` by
    (simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD] >>
     rpt strip_tac >> Cases_on `p = []` >> gvs[] >>
     metis_tac[cj 1 mm_dload_frame_trace]) >>
  Cases_on `step_inst fuel ctx i s` >>
  Cases_on `step_inst fuel ctx (transform_dload_inst pairs i) t` >>
  fs[result_equiv_def] >>
  once_rewrite_tac[exec_block_def] >>
  once_rewrite_tac[trace_defs] >>
  simp[EVERY_APPEND, result_equiv_def] >>
  rename1 `step_inst fuel ctx i s = OK u` >>
  rename1 `step_inst fuel ctx (transform_dload_inst pairs i) t = OK w` >>
  Cases_on `is_terminator i.inst_opcode`
  >- (fs[state_equiv_def] >>
      `u.vs_halted = w.vs_halted` by fs[execution_equiv_def] >>
      Cases_on `u.vs_halted` >> gvs[result_equiv_def, state_equiv_def]) >>
  fs[] >>
  `mm_dload_frame_reachable ctx fn b (u with vs_inst_idx := SUC t.vs_inst_idx)` by
    metis_tac[mm_dload_frame_reachable_rules] >>
  `state_equiv vars (u with vs_inst_idx := SUC t.vs_inst_idx)
     (w with vs_inst_idx := SUC t.vs_inst_idx)` by
    metis_tac[execEquivProofsTheory.state_equiv_inst_idx] >>
  `~(?err. exec_block fuel ctx b (u with vs_inst_idx := SUC t.vs_inst_idx) = Error err)` by
    (qpat_x_assum `!err. exec_block _ _ _ _ <> _` mp_tac >>
     simp[Once exec_block_def]) >>
  first_x_assum irule >> simp[] >>
  gvs[venomInstTheory.get_instruction_def, AllCaseEqs()]
QED

Finalise mm_dload_block_equiv[local]

Theorem mm_dload_blocks_equiv[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs} ==>
  !fuel s t d.
    state_equiv vars s t /\
    (!b sp. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
      eval_phis s b.bb_instructions = OK sp ==>
      mm_dload_frame_reachable ctx fn b
        (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)) /\
    ~(?err. run_blocks fuel ctx fn s = Error err) /\
    EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_blocks [] d fuel ctx fn s) ==>
    result_equiv vars (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx
        (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) t) /\
    EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_blocks [] d fuel ctx
        (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) t)
Proof
  strip_tac >> Induct
  >- simp[run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (qpat_x_assum `~(?err. _)` mp_tac >> simp[Once run_blocks_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` >>
  `MEM b fn.fn_blocks` by metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `EVERY (\i. MEM i (fn_insts fn)) b.bb_instructions` by
    (simp[EVERY_MEM, venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  suspend "phis"
QED

Resume mm_dload_blocks_equiv[phis]:
  `?sp. eval_phis s b.bb_instructions = OK sp` by
    (mp_tac (Q.SPECL [`s`, `b.bb_instructions`] eval_phis_ok_or_error_defs) >>
     strip_tac >- metis_tac[] >>
     qpat_x_assum `~(?err. _)` mp_tac >> simp[Once run_blocks_def]) >>
  `?tp. eval_phis t (MAP (transform_dload_inst pairs) b.bb_instructions) = OK tp /\
    state_equiv vars sp tp` by metis_tac[mm_dload_phi_equiv] >>
  `phi_prefix_length (MAP (transform_dload_inst pairs) b.bb_instructions) =
    phi_prefix_length b.bb_instructions` by metis_tac[mm_dload_phi_image] >>
  `lookup_block t.vs_current_bb
    (MAP (transform_block_dload pairs) fn.fn_blocks) = SOME (transform_block_dload pairs b)` by
    (simp[passSimulationPropsTheory.lookup_block_map, transform_block_dload_def] >>
     gvs[]) >>
  qabbrev_tac `se = sp with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  qabbrev_tac `te = tp with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `mm_dload_frame_reachable ctx fn b se` by metis_tac[] >>
  `state_equiv vars se te` by
    (simp[Abbr `se`, Abbr `te`] >>
     metis_tac[execEquivProofsTheory.state_equiv_inst_idx]) >>
  `~(?err. exec_block fuel ctx b se = Error err)` by
    (qpat_x_assum `~(?err. run_blocks _ _ _ _ = _)` mp_tac >>
     simp[Once run_blocks_def, Abbr `se`] >>
     Cases_on `exec_block fuel ctx b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >> simp[]) >>
  `EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
    (trace_block [] (SUC d) fuel ctx fn b se)` by
    (qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ _ _)` mp_tac >>
     simp[Once trace_defs, EVERY_APPEND, Abbr `se`]) >>
  `result_equiv vars (exec_block fuel ctx b se)
      (exec_block fuel ctx (transform_block_dload pairs b) te) /\
    EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_block [] (SUC d) fuel ctx
        (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)
        (transform_block_dload pairs b) te)` by
    (irule mm_dload_block_equiv >> metis_tac[]) >>
  suspend "exits"
QED

Resume mm_dload_blocks_equiv[exits]:
  qpat_x_assum `pairs = _` kall_tac >>
  qpat_x_assum `vars = _` kall_tac >>
  qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ _ _)` mp_tac >>
  simp[Once trace_defs, EVERY_APPEND, Abbr `se`] >>
  strip_tac >>
  `eval_phis t (transform_block_dload pairs b).bb_instructions = OK tp /\
   phi_prefix_length (transform_block_dload pairs b).bb_instructions =
     phi_prefix_length b.bb_instructions` by simp[transform_block_dload_def] >>
  once_rewrite_tac[run_blocks_def] >>
  once_rewrite_tac[trace_defs] >>
  simp[Abbr `te`] >>
  Cases_on `exec_block fuel ctx b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >>
  Cases_on `exec_block fuel ctx (transform_block_dload pairs b)
    (tp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >>
  fs[result_equiv_def] >>
  rename1 `state_equiv vars u w` >>
  `u.vs_halted = w.vs_halted` by fs[state_equiv_def, execution_equiv_def] >>
  Cases_on `u.vs_halted` >- gvs[result_equiv_def, state_equiv_def] >>
  gvs[] >>
  `~(?err. run_blocks fuel ctx fn u = Error err)` by
    (qpat_x_assum `!err. run_blocks (SUC fuel) _ _ _ <> _` mp_tac >>
     simp[Once run_blocks_def]) >>
  first_x_assum irule >> simp[] >>
  conj_tac >- (
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `exec_block _ _ (transform_block_dload _ _) _ = _` kall_tac >>
  drule_at (Pat `exec_block _ _ _ _ = _`) mm_dload_frame_block_exit >>
  disch_then (qspecl_then [`fn`, `LENGTH b.bb_instructions -
    (sp with vs_inst_idx := phi_prefix_length b.bb_instructions).vs_inst_idx`] mp_tac) >>
  simp[] >> strip_tac >>
  metis_tac[mm_dload_frame_reachable_rules]) >> gvs[]
QED

Finalise mm_dload_blocks_equiv[local]

Theorem mm_dload_single_visit_correct[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  ir_supply_covers_fn supply fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i bb.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  fn' = fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\
  ir_supply_covers_fn supply fn' /\
  fn_entry_label fn' = fn_entry_label fn /\
  (!fuel ctx eom s.
    fn_entry_state fn s /\ eom < dimword (:256) /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn' s))
Proof
  strip_tac >> qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  `fn_inst_wf (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)` by
    metis_tac[dload_function_inst_wf] >>
  `wf_function (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)` by
    metis_tac[selected_dload_function_wf] >>
  `wf_ssa (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)` by
    metis_tac[mm_dload_function_ssa] >>
  `ir_supply_covers_fn supply
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks)` by
    metis_tac[mm_dload_function_supply] >>
  simp[mm_dload_function_entry] >> rpt gen_tac >> strip_tac >>
  suspend "execution"
QED

Resume mm_dload_single_visit_correct[execution]:
  qpat_assum `pairs = _` (fn th => pure_rewrite_tac[GSYM th]) >>
  `fn_entry_label fn = SOME s.vs_current_bb /\ s.vs_inst_idx = 0` by
    fs[o1PassLiftTheory.fn_entry_state_def] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    simp[venomStateTheory.venom_state_component_equality] >>
  qabbrev_tac `vars = {v | ?dp ld. MEM dp pairs /\ MEM ld bb.bb_instructions /\
    ld.inst_id = dp.dp_dload_id /\ MEM v ld.inst_outputs}` >>
  `result_equiv vars (run_function fuel ctx fn s)
    (run_function fuel ctx
      (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) s) /\
   EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_function fuel ctx
      (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) s)` by
    (simp[run_function_def, trace_function_def, mm_dload_function_entry] >>
     irule mm_dload_blocks_equiv >>
     conj_tac >-
       (rpt gen_tac >> strip_tac >>
        drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
        irule (cj 1 mm_dload_frame_reachable_rules) >>
        metis_tac[]) >>
     gvs[Abbr `vars`, run_function_def, trace_function_def,
       stateEquivProofsTheory.state_equiv_refl] >>
     qexists `bb` >> simp[] >> qexists `insts` >> simp[]) >>
  reverse conj_tac >- simp[] >>
  qpat_x_assum `result_equiv _ _ _` mp_tac >>
  Cases_on `run_function fuel ctx fn s` >>
  Cases_on `run_function fuel ctx
    (fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks) s` >>
  simp[result_equiv_def, lift_result_def, state_equiv_def, execution_equiv_def,
    revert_equiv_def]
QED

Finalise mm_dload_single_visit_correct[local]

Theorem mm_dload_multi_store_step[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var old] /\
  mm_dload_cached src old s /\ step_inst fuel ctx i s = OK t ==>
  step_inst fuel ctx (mk_dloadbytes_inst (i with inst_id := id) src dst) s = OK t /\
  ?v. lookup_var old t = SOME v /\
    step_inst fuel ctx
      (i with <|inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out]|>)
      t = OK (update_var out v t)
Proof
  strip_tac >> conj_tac
  >- (`step_inst fuel ctx (mk_dloadbytes_inst i src dst) s = OK t` by
        (`~(?err. step_inst fuel ctx i s = Error err)` by simp[] >>
         drule_all mm_dload_store_step >> simp[]) >>
      fs[mk_dloadbytes_inst_def, step_inst_non_invoke, step_inst_base_def]) >>
  qpat_x_assum `step_inst _ _ i _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, exec_write2_def] >>
  Cases_on `eval_operand dst s` >> Cases_on `eval_operand (Var old) s` >> simp[] >>
  strip_tac >> gvs[] >>
  rename1 `eval_operand dst s = SOME addr` >>
  rename1 `eval_operand (Var old) s = SOME v` >>
  `!op. eval_operand op (mstore (w2n addr) v s) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def, mstore_def, LET_THM]) >>
  qexists `v` >> simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def,
    venomMemPropsTheory.mload_mstore_same, GSYM eval_operand_def]
QED

Theorem mm_dload_find_first_use[local]:
  !xs. FIND (\i. MEM old (operand_vars i.inst_operands)) xs = SOME store ==>
  ?k. k < LENGTH xs /\ EL k xs = store /\
      MEM (Var old) store.inst_operands /\
      (!j. j < k ==> ~MEM (Var old) (EL j xs).inst_operands)
Proof
  pure_rewrite_tac[passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
  Induct >> simp[FIND_thm] >>
  gen_tac >> IF_CASES_TAC >> simp[]
  >- (strip_tac >> qexists `0` >> gvs[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexists `SUC k` >> simp[] >> Cases >> simp[]
QED

Theorem mm_dload_multi_ready_use[local]:
  wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ MEM old (EL p db.bb_instructions).inst_outputs /\
  k < LENGTH db.bb_instructions /\
  (!j. j < k ==> ~MEM (Var old) (EL j db.bb_instructions).inst_operands) /\
  MEM b fn.fn_blocks /\ q < LENGTH b.bb_instructions /\
  (EL q b.bb_instructions).inst_opcode <> PHI /\
  MEM (Var old) (EL q b.bb_instructions).inst_operands /\
  EL q b.bb_instructions <> EL k db.bb_instructions ==>
  mm_dload_ready fn db k b q
Proof
  strip_tac >>
  `mm_dload_ready fn db p b q` by metis_tac[mm_dload_ready_use] >>
  Cases_on `db = b` >> fs[mm_dload_ready_def] >>
  `~(q < k) /\ q <> k` by metis_tac[] >> decide_tac
QED

Theorem mm_dload_rename_operands_step[local]:
  inst_wf i /\ i.inst_opcode <> PHI /\
  (MEM (Var old) i.inst_operands ==> lookup_var old s = lookup_var out s) ==>
  step_inst fuel ctx
    (i with inst_operands := MAP (\op. if op = Var old then Var out else op)
                                  i.inst_operands) s =
  step_inst fuel ctx i s
Proof
  strip_tac >>
  Cases_on `MEM (Var old) i.inst_operands`
  >- (irule step_inst_operands_equiv >> simp[EL_MAP] >> rpt conj_tac
      >- (rpt strip_tac >> IF_CASES_TAC >> simp[eval_operand_def])
      >~ [`~is_alloca_op _`]
      >- (strip_tac >>
          `i.inst_opcode = ALLOCA` by
            (Cases_on `i.inst_opcode` >> fs[venomInstTheory.is_alloca_op_def]) >>
          gvs[inst_wf_def])
      >~ [`_ ==> parse_dret_shape _ = _`]
      >- (strip_tac >> Cases_on `i.inst_operands` >> simp[dretShapeDefsTheory.parse_dret_shape_def] >>
          Cases_on `h` >> simp[dretShapeDefsTheory.parse_dret_shape_def] >>
          IF_CASES_TAC >> simp[dretShapeDefsTheory.parse_dret_shape_def]) >>
      strip_tac >> gvs[inst_wf_def]) >>
  `MAP (\op. if op = Var old then Var out else op) i.inst_operands = i.inst_operands` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >>
     simp[MAP_EQ_f] >> metis_tac[]) >>
  simp[]
QED

Theorem mm_dload_renamed_step_equiv[local]:
  inst_wf i /\ i.inst_opcode <> PHI /\ old <> out /\
  ~MEM (Var out) i.inst_operands /\ state_equiv {old; out} s t /\
  (MEM (Var old) i.inst_operands ==> lookup_var old s = lookup_var out t) ==>
  result_equiv {old; out} (step_inst fuel ctx i s)
    (step_inst fuel ctx
      (i with inst_operands := MAP (\op. if op = Var old then Var out else op)
                                    i.inst_operands) t)
Proof
  strip_tac >>
  qabbrev_tac `shadow = s with vs_vars :=
    case lookup_var out t of
      NONE => DRESTRICT s.vs_vars (COMPL {out})
    | SOME v => s.vs_vars |+ (out,v)` >>
  `!v. lookup_var v shadow =
       if v = out then lookup_var out t else lookup_var v s` by
    (gen_tac >> Cases_on `lookup_var out t` >> Cases_on `v = out` >>
     simp[Abbr `shadow`, lookup_var_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  `state_frame shadow = state_frame s` by simp[Abbr `shadow`, stateFrameTheory.state_frame_def] >>
  `state_equiv {out} s shadow` by
    (simp_tac bool_ss [state_equiv_frame, pred_setTheory.IN_SING] >>
     conj_tac >- (rpt strip_tac >> asm_rewrite_tac[]) >> metis_tac[]) >>
  `state_equiv {old} shadow t` by
    (qpat_assum `state_equiv {old; out} s t` (strip_assume_tac o REWRITE_RULE[state_equiv_frame]) >>
     simp_tac bool_ss [state_equiv_frame, pred_setTheory.IN_SING] >>
     conj_tac >- (rpt strip_tac >> Cases_on `v = out` >> asm_simp_tac bool_ss
       [pred_setTheory.IN_INSERT, pred_setTheory.IN_SING]) >> metis_tac[]) >>
  qabbrev_tac `i' = i with inst_operands :=
    MAP (\op. if op = Var old then Var out else op) i.inst_operands` >>
  `result_equiv {out} (step_inst fuel ctx i s) (step_inst fuel ctx i shadow)` by
    (irule mm_dload_unchanged_step >> simp[] >> metis_tac[]) >>
  `result_equiv {old} (step_inst fuel ctx i' shadow) (step_inst fuel ctx i' t)` by
    (irule mm_dload_unchanged_step >> simp[Abbr `i'`, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> Cases_on `op = Var old` >> gvs[]) >>
  `step_inst fuel ctx i' shadow = step_inst fuel ctx i shadow` by
    (simp[Abbr `i'`] >> irule mm_dload_rename_operands_step >> simp[] >> metis_tac[]) >>
  irule stateEquivProofsTheory.result_equiv_trans >>
  qexists `step_inst fuel ctx i shadow` >>
  conj_tac >> irule stateEquivProofsTheory.result_equiv_subset
  >- (qexists `{out}` >> simp[pred_setTheory.SUBSET_DEF]) >>
  qexists `{old}` >> gvs[pred_setTheory.SUBSET_DEF]
QED

Theorem mm_dload_multi_store_pair[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var old] /\
  src <> Var old /\ dst <> Var old /\ src <> Var out /\ dst <> Var out /\
  mm_dload_cached src old s /\ state_equiv {old; out} s t /\
  step_inst fuel ctx i s = OK u /\
  reload = i with <|inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out]|> ==>
  ?v w. step_inst fuel ctx (mk_dloadbytes_inst (i with inst_id := id) src dst) t = OK v /\
        step_inst fuel ctx reload v = OK w /\
        state_equiv {old; out} u w /\ lookup_var old u = lookup_var out w
Proof
  strip_tac >> drule_all_then (qspecl_then [`out`, `id`] strip_assume_tac) mm_dload_multi_store_step >>
  qabbrev_tac `copy = mk_dloadbytes_inst (i with inst_id := id) src dst` >>
  `result_equiv {old; out} (step_inst fuel ctx copy s) (step_inst fuel ctx copy t)` by
    (irule mm_dload_unchanged_step >> simp[Abbr `copy`, mk_dloadbytes_inst_def] >>
     metis_tac[]) >>
  `?v. step_inst fuel ctx copy t = OK v /\ state_equiv {old; out} u v` by
    (qpat_x_assum `result_equiv _ _ _` mp_tac >>
     Cases_on `step_inst fuel ctx copy t` >> gvs[result_equiv_def]) >>
  pop_assum strip_assume_tac >>
  rename1 `step_inst fuel ctx copy t = OK copied` >>
  rename1 `lookup_var old u = SOME value` >>
  qexistsl [`copied`, `update_var out value copied`] >>
  `eval_operand dst copied = eval_operand dst u` by
    (irule stateEquivProofsTheory.eval_operand_equiv >>
     qexists `({old; out}:string set)` >>
     simp[] >> conj_tac >- metis_tac[] >>
     metis_tac[stateEquivProofsTheory.state_equiv_sym]) >>
  `copied.vs_memory = u.vs_memory` by
    fs[state_equiv_def, execution_equiv_def] >>
  `step_inst fuel ctx reload copied = OK (update_var out value copied)` by
    (qpat_x_assum `step_inst fuel ctx _ u = OK (update_var _ _ _)` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def, mload_def] >>
     Cases_on `eval_operand dst u` >> gvs[] >>
     disch_then (mp_tac o AP_TERM ``lookup_var out``) >>
     simp[blockPrefixEquivTheory.lookup_var_update_var_same]) >>
  simp[blockPrefixEquivTheory.lookup_var_update_var_same] >>
  irule blockPrefixEquivTheory.state_equiv_update_right >> simp[]
QED

Theorem mm_dload_multi_phi_pairs[local]:
  !ops. phi_well_formed ops ==>
    phi_pairs (MAP (\op. if op = Var old then Var out else op) ops) =
    MAP (\(lbl,v). (lbl,if v = old then out else v)) (phi_pairs ops)
Proof
  ho_match_mp_tac venomInstTheory.phi_pairs_ind >>
  simp[phi_well_formed_def, venomInstTheory.phi_pairs_def, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[venomInstTheory.phi_pairs_def]
QED

Theorem mm_dload_chunk_instruction[local]:
  k < LENGTH b.bb_instructions /\ j < LENGTH (rewrite (EL k b.bb_instructions)) /\
  b' = b with bb_instructions := FLAT (MAP rewrite b.bb_instructions) ==>
  get_instruction b' (LENGTH (FLAT (MAP rewrite (TAKE k b.bb_instructions))) + j) =
  SOME (EL j (rewrite (EL k b.bb_instructions)))
Proof
  strip_tac >>
  qpat_x_assum `b' = _` SUBST1_TAC >>
  simp_tac (srw_ss()) [venomInstTheory.get_instruction_def] >>
  qpat_assum `k < LENGTH b.bb_instructions` (fn bound =>
    let
      val split = Q.ISPEC `rewrite:instruction -> instruction list`
        (GEN_ALL (MATCH_MP mm_flat_projection_split bound))
    in once_rewrite_tac[split] end) >>
  simp[EL_APPEND_EQN]
QED

Theorem mm_dload_chunk_indices_order[local]:
  a < b /\ b < LENGTH xs /\ i < LENGTH (rewrite (EL a xs)) ==>
  LENGTH (FLAT (MAP rewrite (TAKE a xs))) + i < LENGTH (FLAT (MAP rewrite (TAKE b xs)))
Proof
  strip_tac >>
  `a < LENGTH (TAKE b xs)` by simp[LENGTH_TAKE_EQ] >>
  qpat_assum `a < LENGTH (TAKE b xs)` (mp_tac o GEN_ALL o MATCH_MP mm_flat_projection_split) >>
  disch_then (mp_tac o Q.ISPEC `rewrite:'a -> 'b list`) >>
  simp[EL_TAKE, TAKE_TAKE_MIN, arithmeticTheory.MIN_DEF] >> strip_tac >> simp[]
QED

Theorem mm_dload_mstore_bound[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var old] /\
  eval_operand dst s = SOME addr /\ lookup_var old s = SOME value /\
  mm_mem_ok L eom ctx fn i s ==>
  w2n addr + 32 <= eom
Proof
  strip_tac >>
  `~in_revert_forward fn s` by
    (simp[contextCodegenRelTheory.in_revert_forward_def,
          contextCodegenRelTheory.revert_forward_at_def] >>
     strip_tac >> gvs[contextCodegenRelTheory.revert_forward_pair_def]) >>
  `~mm_zero_write fn i` by
    simp[mm_zero_write_def, is_zero_store_def, is_calldatasize_copy_def, operand_lit_val_def] >>
  drule_all mm_mem_ok_nonzero >>
  simp[mmTraceProofsTheory.mm_static_mem_ok_def, inst_mem_ranges_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def, eval_operand_def, arithmeticTheory.ADD_COMM]
QED

Theorem mm_dload_step_back_avoids[local]:
  op <> Var old /\ ~MEM (Var old) i.inst_operands /\
  step_back_assign i op = SOME next ==> next <> Var old
Proof
  Cases_on `op` >> simp[contextCodegenRelTheory.step_back_assign_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  Cases_on `i.inst_operands` >> gvs[]
QED

Theorem mm_dload_same_after_no_use[local]:
  !xs p q. EVERY (\i. ~MEM (Var old) i.inst_operands /\
                       (MEM old i.inst_outputs ==> i.inst_opcode <> ASSIGN)) xs /\
    (p = Var old \/ q = Var old) /\ same_after_assigns xs p q ==> p = q
Proof
  Induct >- simp[contextCodegenRelTheory.same_after_assigns_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `p = q` >- simp[] >>
  `!x. step_back_assign h (Var old) = SOME x ==> x = Var old` by
    (fs[EVERY_DEF] >>
     simp[contextCodegenRelTheory.step_back_assign_def] >>
     IF_CASES_TAC >> gvs[]) >>
  `?p' q'. step_back_assign h p = SOME p' /\ step_back_assign h q = SOME q' /\
           same_after_assigns xs p' q'` by
    (qpat_x_assum `same_after_assigns (h::xs) p q` mp_tac >>
     simp[Once contextCodegenRelTheory.same_after_assigns_def] >>
     Cases_on `step_back_assign h p` >> Cases_on `step_back_assign h q` >> gvs[]) >>
  fs[EVERY_DEF] >>
  `p' = q'` by metis_tac[] >>
  metis_tac[mm_dload_step_back_avoids]
QED

Theorem mm_dload_rename_step_back[local]:
  r = (\op. if op = Var old then Var out else op) /\
  old <> out /\ p <> Var out /\ ~MEM out i.inst_outputs /\
  (MEM old i.inst_outputs ==> i.inst_opcode <> ASSIGN) /\
  step_back_assign i p = SOME q ==>
  step_back_assign (i with inst_operands := MAP r i.inst_operands) (r p) =
    SOME (r q)
Proof
  Cases_on `p` >> simp[contextCodegenRelTheory.step_back_assign_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `s = old`
  >- (gvs[] >> rpt IF_CASES_TAC >> gvs[]) >>
  rpt IF_CASES_TAC >> gvs[] >>
  Cases_on `i.inst_operands` >> gvs[] >> rpt IF_CASES_TAC >> gvs[]
QED

Theorem mm_dload_rename_resolve[local]:
  r = (\op. if op = Var old then Var out else op) ==>
  !xs p. p <> Var out /\
    EVERY (\i. ~MEM old i.inst_outputs /\ ~MEM out i.inst_outputs /\
                ~MEM (Var out) i.inst_operands) xs ==>
    resolve_block_assigns (MAP (\i. i with inst_operands := MAP r i.inst_operands) xs)
      (r p) = r (resolve_block_assigns xs p)
Proof
  strip_tac >> Induct >- simp[contextCodegenRelTheory.resolve_block_assigns_def] >>
  gen_tac >> strip_tac >> Cases_on `p` >>
  simp[contextCodegenRelTheory.resolve_block_assigns_def] >>
  fs[EVERY_DEF] >> Cases_on `s = old`
  >- (first_x_assum (qspec_then `Var old` mp_tac) >> gvs[]) >>
  Cases_on `MEM s h.inst_outputs` >> simp[]
  >- (Cases_on `h.inst_opcode = ASSIGN /\ h.inst_outputs = [s] /\
                LENGTH h.inst_operands = 1` >> simp[] >>
      Cases_on `h.inst_operands` >> gvs[] >>
      rename1 `~MEM (Var out) (arg::_)` >>
      first_x_assum (qspec_then `arg` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `Var s` mp_tac) >> simp[]
QED

Theorem mm_dload_step_back_empty[local]:
  i.inst_outputs = [] ==> step_back_assign i p = SOME p
Proof
  Cases_on `p` >> simp[contextCodegenRelTheory.step_back_assign_def]
QED

Theorem mm_dload_rename_prefix_match[local]:
  old <> out /\ lid <> sid ==>
  !xs p q. p <> Var out /\ q <> Var out /\
    EVERY (\i. ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands /\
      (MEM old i.inst_outputs ==> i.inst_id = lid) /\
      (i.inst_id = lid ==> i.inst_opcode = DLOAD) /\
      (i.inst_id = sid ==> i.inst_outputs = [])) xs /\
    (!newer i older. xs = newer ++ i::older /\ i.inst_id = sid ==>
      EVERY (\j. ~MEM (Var old) j.inst_operands) older) /\
    same_after_assigns xs p q ==>
    same_after_assigns
      (FLAT (MAP (REVERSE o mm_dload_multi_inst lid sid old src dst id out) xs))
      (if p = Var old then Var out else p)
      (if q = Var old then Var out else q)
Proof
  strip_tac >>
  qabbrev_tac `r = (\op. if op = Var old then Var out else op)` >>
  qabbrev_tac `f = mm_dload_multi_inst lid sid old src dst id out` >>
  Induct >- simp[contextCodegenRelTheory.same_after_assigns_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `p = q` >- simp[contextCodegenRelPropsTheory.same_after_assigns_refl] >>
  `?p' q'. step_back_assign h p = SOME p' /\ step_back_assign h q = SOME q' /\
           same_after_assigns xs p' q'` by
    (qpat_x_assum `same_after_assigns (h::xs) p q` mp_tac >>
     simp[Once contextCodegenRelTheory.same_after_assigns_def] >>
     Cases_on `step_back_assign h p` >> Cases_on `step_back_assign h q` >> simp[]) >>
  `!newer i older. xs = newer ++ i::older /\ i.inst_id = sid ==>
    EVERY (\j. ~MEM (Var old) j.inst_operands) older` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!newer i older. h::xs = _ /\ _ ==> _`
       (qspecl_then [`h::newer`,`i`,`older`] mp_tac) >> simp[]) >>
  fs[EVERY_DEF] >>
  `p' <> Var out /\ q' <> Var out` by metis_tac[mm_dload_step_back_avoids] >>
  `same_after_assigns (FLAT (MAP (REVERSE o f) xs)) (r p') (r q')` by
    (first_x_assum (qspecl_then [`p'`,`q'`] mp_tac) >> simp[Abbr `r`]) >>
  `r p = (if p = Var old then Var out else p) /\
    r q = (if q = Var old then Var out else q)` by simp[Abbr `r`] >>
  qpat_assum `r p = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `r q = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_x_assum `r p = _` kall_tac >> qpat_x_assum `r q = _` kall_tac >>
  simp_tac bool_ss [MAP, FLAT, combinTheory.o_THM] >>
  Cases_on `h.inst_id = lid`
  >- (`p' = p /\ q' = q` by
        (Cases_on `p` >> Cases_on `q` >>
         gvs[contextCodegenRelTheory.step_back_assign_def, AllCaseEqs()]) >>
      `f h = [mk_nop_from h]` by simp[Abbr `f`, Abbr `r`, mm_dload_multi_inst_def] >>
      `step_back_assign (mk_nop_from h) (r p) = SOME (r p) /\
        step_back_assign (mk_nop_from h) (r q) = SOME (r q)` by
        (simp[mm_dload_step_back_empty, mk_nop_from_def]) >>
      fs[] >> simp[Once contextCodegenRelTheory.same_after_assigns_def]) >>
  Cases_on `h.inst_id = sid`
  >- (`p' = p /\ q' = q` by
        (Cases_on `p` >> Cases_on `q` >>
         gvs[contextCodegenRelTheory.step_back_assign_def]) >>
      `EVERY (\j. ~MEM (Var old) j.inst_operands) xs` by
        (qpat_x_assum `!newer i older. h::xs = _ /\ _ ==> _`
           (qspecl_then [`[]`,`h`,`xs`] mp_tac) >> simp[]) >>
      `EVERY (\i. ~MEM (Var old) i.inst_operands /\
                    (MEM old i.inst_outputs ==> i.inst_opcode <> ASSIGN)) xs` by
        (gvs[EVERY_MEM] >> metis_tac[]) >>
      `p <> Var old /\ q <> Var old` by
        (fs[] >> metis_tac[mm_dload_same_after_no_use]) >>
      `r p = p /\ r q = q` by simp[Abbr `r`] >>
      `same_after_assigns (FLAT (MAP (REVERSE o f) xs)) p q` by
        (qpat_x_assum `same_after_assigns (FLAT _) (r p') (r q')` mp_tac >> simp[]) >>
      `f h = [mk_dloadbytes_inst (h with inst_id := id) src dst;
                    h with <|inst_opcode := MLOAD; inst_operands := [dst];
                             inst_outputs := [out]|>]` by simp[Abbr `f`, Abbr `r`, mm_dload_multi_inst_def] >>
      Cases_on `p` >> Cases_on `q` >>
      gvs[contextCodegenRelTheory.same_after_assigns_def,
          contextCodegenRelTheory.step_back_assign_def, mk_dloadbytes_inst_def]) >>
  `f h = [h with inst_operands := MAP r h.inst_operands]` by simp[Abbr `f`, Abbr `r`, mm_dload_multi_inst_def] >>
  `step_back_assign (h with inst_operands := MAP r h.inst_operands) (r p) =
      SOME (r p') /\
    step_back_assign (h with inst_operands := MAP r h.inst_operands) (r q) =
      SOME (r q')` by
    (conj_tac >> irule mm_dload_rename_step_back >> simp[Abbr `r`] >> metis_tac[]) >>
  simp[Once contextCodegenRelTheory.same_after_assigns_def]
QED

Theorem mm_dload_reverse_chunks[local]:
  !xs. REVERSE (FLAT (MAP f xs)) = FLAT (MAP (REVERSE o f) (REVERSE xs))
Proof
  Induct >> simp[REVERSE_APPEND, MAP_APPEND, FLAT_APPEND]
QED

Theorem mm_dload_revert_layout[local]:
  b.bb_instructions = pre ++ a :: gap ++ z :: rest /\
  EVERY (\i. i.inst_opcode = ASSIGN) gap /\
  a.inst_opcode = RETURNDATACOPY /\ a.inst_operands = [p; src; rds] /\
  z.inst_opcode = REVERT /\ z.inst_operands = [p'; rds'] /\
  same_after_assigns (REVERSE pre) src (Lit 0w) /\
  same_after_assigns (REVERSE pre) p (resolve_block_assigns (REVERSE gap) p') /\
  same_after_assigns (REVERSE pre) rds (resolve_block_assigns (REVERSE gap) rds') ==>
  revert_forward_pair b (LENGTH pre) (LENGTH pre + SUC (LENGTH gap))
Proof
  strip_tac >>
  simp[contextCodegenRelTheory.revert_forward_pair_def,
    venomInstTheory.get_instruction_def, EL_APPEND_EQN,
    TAKE_APPEND, DROP_APPEND, arithmeticTheory.ADD1] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `k - LENGTH pre = SUC (k - LENGTH pre - 1) /\
       k - LENGTH pre - 1 < LENGTH gap` by decide_tac >>
      gvs[EVERY_EL]) >>
  `LENGTH pre - (LENGTH gap + (LENGTH pre + 1)) = 0 /\
   LENGTH pre - (LENGTH pre + 1) = 0 /\
   LENGTH pre + 1 - (LENGTH gap + (LENGTH pre + 1)) = 0` by decide_tac >>
  `DROP (LENGTH pre + 1) pre = []` by simp[DROP_EQ_NIL] >> simp[]
QED

Theorem mm_dload_revert_split[local]:
  revert_forward_pair b i j ==>
  ?pre a gap z rest p src rds p' rds'.
    b.bb_instructions = pre ++ a :: gap ++ z :: rest /\
    i = LENGTH pre /\ j = LENGTH pre + SUC (LENGTH gap) /\
    EVERY (\x. x.inst_opcode = ASSIGN) gap /\
    a.inst_opcode = RETURNDATACOPY /\ a.inst_operands = [p; src; rds] /\
    z.inst_opcode = REVERT /\ z.inst_operands = [p'; rds'] /\
    same_after_assigns (REVERSE pre) src (Lit 0w) /\
    same_after_assigns (REVERSE pre) p (resolve_block_assigns (REVERSE gap) p') /\
    same_after_assigns (REVERSE pre) rds (resolve_block_assigns (REVERSE gap) rds')
Proof
  simp[contextCodegenRelTheory.revert_forward_pair_def,
       venomInstTheory.get_instruction_def] >>
  strip_tac >>
  qexistsl [`TAKE i b.bb_instructions`, `EL i b.bb_instructions`,
            `TAKE (j - SUC i) (DROP (SUC i) b.bb_instructions)`,
            `EL j b.bb_instructions`, `DROP (SUC j) b.bb_instructions`] >>
  simp[] >>
  `i < LENGTH b.bb_instructions /\ SUC i <= j /\
    SUC i + (j - SUC i) = j /\ SUC (i + j - SUC i) = j` by decide_tac >>
  `DROP (SUC i) b.bb_instructions =
    TAKE (j - SUC i) (DROP (SUC i) b.bb_instructions) ++
    EL j b.bb_instructions :: DROP (SUC j) b.bb_instructions` by
    (qspecl_then [`j - SUC i`,`DROP (SUC i) b.bb_instructions`] mp_tac
       TAKE_DROP_SUC >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
     simp[EL_DROP, DROP_DROP, arithmeticTheory.ADD_CLAUSES]) >>
  rpt conj_tac
  >- metis_tac[rich_listTheory.TAKE_DROP_SUC, GSYM APPEND_ASSOC, APPEND]
  >- (simp[EVERY_EL, LENGTH_TAKE_EQ, LENGTH_DROP, EL_TAKE, EL_DROP] >>
      rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem mm_dload_prefix_before_store[local]:
  (!a store z. xs = a ++ store::z /\ store.inst_id = sid ==>
      EVERY (\j. ~MEM (Var old) j.inst_operands) a) /\
  xs = pre ++ rest /\ REVERSE pre = newer ++ i::older /\ i.inst_id = sid ==>
  EVERY (\j. ~MEM (Var old) j.inst_operands) older
Proof
  strip_tac >>
  `pre = REVERSE older ++ i::REVERSE newer` by
    (irule (iffLR (Q.SPECL [`pre`,`REVERSE older ++ i::REVERSE newer`] REVERSE_11)) >>
     asm_simp_tac bool_ss [REVERSE_APPEND, REVERSE_DEF, REVERSE_REVERSE, GSYM APPEND_ASSOC, APPEND]) >>
  qpat_x_assum `!a store z. _`
    (qspecl_then [`REVERSE older`,`i`,`REVERSE newer ++ rest`] mp_tac) >>
  simp[EVERY_REVERSE, APPEND_ASSOC]
QED

Theorem mm_dload_revert_multi[local]:
  old <> out /\ lid <> sid /\
  EVERY (\i. ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands /\
    (MEM old i.inst_outputs ==> i.inst_id = lid) /\
    (i.inst_id = lid ==> i.inst_opcode = DLOAD) /\
    (i.inst_id = sid ==> i.inst_opcode = MSTORE /\ i.inst_outputs = []))
    b.bb_instructions /\
  (!pre store rest. b.bb_instructions = pre ++ store::rest /\ store.inst_id = sid ==>
      EVERY (\j. ~MEM (Var old) j.inst_operands) pre) /\
  f = mm_dload_multi_inst lid sid old src dst id out /\
  c.bb_instructions = FLAT (MAP f b.bb_instructions) /\ revert_forward_pair b i j ==>
  revert_forward_pair c
    (LENGTH (FLAT (MAP f (TAKE i b.bb_instructions))))
    (LENGTH (FLAT (MAP f (TAKE j b.bb_instructions))))
Proof
  strip_tac >>
  qpat_x_assum `f = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  drule_then strip_assume_tac mm_dload_revert_split >>
  rename1 `a.inst_opcode = RETURNDATACOPY` >>
  rename1 `a.inst_operands = [p; data; rds]` >>
  rename1 `z.inst_opcode = REVERT` >>
  rename1 `b.bb_instructions = pre ++ a :: gap ++ z :: rest` >>
  qabbrev_tac `r = \op. if op = Var old then Var out else op` >>
  qabbrev_tac `g = \i. i with inst_operands := MAP r i.inst_operands` >>
  `!x. MEM x (a :: gap ++ [z]) ==> f x = [g x] /\
    ~MEM old x.inst_outputs /\ ~MEM out x.inst_outputs /\ ~MEM (Var out) x.inst_operands` by
    (rpt gen_tac >> strip_tac >>
     `x.inst_opcode IN {RETURNDATACOPY; ASSIGN; REVERT}` by
       (qpat_assum `MEM x (a :: gap ++ [z])` mp_tac >>
        simp_tac bool_ss [MEM_APPEND, MEM, pred_setTheory.IN_INSERT,
                          pred_setTheory.NOT_IN_EMPTY] >>
        rpt strip_tac >> simp[] >>
        qpat_x_assum `EVERY _ gap` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        disch_then (qspec_then `x` mp_tac) >> simp[]) >>
     `MEM x b.bb_instructions` by fs[] >>
     qpat_x_assum `EVERY _ b.bb_instructions` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (drule_then strip_assume_tac) >>
     `x.inst_id <> lid /\ x.inst_id <> sid` by
       (gs[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >> metis_tac[]) >>
     simp[Abbr `f`, Abbr `g`, Abbr `r`, mm_dload_multi_inst_def] >> metis_tac[]) >>
  `FLAT (MAP f gap) = MAP g gap` by
    (`!x. MEM x gap ==> f x = [g x]` by metis_tac[MEM, MEM_APPEND] >>
     `MAP f gap = MAP (\x. [g x]) gap` by (irule MAP_CONG >> simp[]) >>
     qpat_x_assum `MAP _ gap = _` (fn th => REWRITE_TAC [th]) >>
     POP_ASSUM_LIST (K ALL_TAC) >> Induct_on `gap` >> simp[]) >>
  `f a = [g a] /\ f z = [g z]` by metis_tac[MEM, MEM_APPEND] >>
  qabbrev_tac `image_pre = FLAT (MAP f pre)` >>
  `c.bb_instructions = image_pre ++ g a :: MAP g gap ++ g z :: FLAT (MAP f rest)` by
    simp[Abbr `image_pre`, MAP_APPEND, FLAT_APPEND] >>
  `TAKE i b.bb_instructions = pre /\ TAKE j b.bb_instructions = pre ++ a::gap` by
    simp[TAKE_APPEND, arithmeticTheory.ADD1] >>
  `LENGTH (FLAT (MAP f (TAKE i b.bb_instructions))) = LENGTH image_pre /\
    LENGTH (FLAT (MAP f (TAKE j b.bb_instructions))) = LENGTH image_pre + SUC (LENGTH (MAP g gap))` by
    simp[Abbr `image_pre`, MAP_APPEND, FLAT_APPEND] >>
  asm_rewrite_tac[] >> irule mm_dload_revert_layout >>
  conj_tac >- simp[EVERY_MAP, Abbr `g`] >>
  qexistsl [`g a`, `r p`, `r p'`, `r rds`, `r rds'`, `FLAT (MAP f rest)`, `r data`, `g z`] >>
  suspend "matches"
QED

Resume mm_dload_revert_multi[matches]:
  `EVERY (\i. ~MEM old i.inst_outputs /\ ~MEM out i.inst_outputs /\
                ~MEM (Var out) i.inst_operands) (REVERSE gap)` by
    (simp[EVERY_MEM, MEM_REVERSE] >> metis_tac[MEM, MEM_APPEND]) >>
  `!op. op <> Var out ==>
     resolve_block_assigns (REVERSE (MAP g gap)) (r op) =
     r (resolve_block_assigns (REVERSE gap) op)` by
    (gen_tac >> strip_tac >> simp[GSYM MAP_REVERSE, Abbr `g`] >>
     irule mm_dload_rename_resolve >> qexistsl [`old`,`out`] >> fs[Abbr `r`]) >>
  `!p q. p <> Var out /\ q <> Var out /\ same_after_assigns (REVERSE pre) p q ==>
      same_after_assigns (REVERSE image_pre) (r p) (r q)` by
    (rpt gen_tac >> strip_tac >>
     simp_tac bool_ss [Abbr `image_pre`, mm_dload_reverse_chunks, Abbr `r`] >>
     simp_tac bool_ss [Abbr `f`] >>
     irule mm_dload_rename_prefix_match >> asm_simp_tac bool_ss [] >> conj_tac
     >- (rpt gen_tac >> strip_tac >> irule mm_dload_prefix_before_store >>
         rename1 `REVERSE pre = newer ++ x::older` >>
         qexistsl [`x`,`newer`,`pre`,`a::gap ++ z::rest`,`sid`,`b.bb_instructions`] >> simp[]) >>
     qpat_x_assum `EVERY _ b.bb_instructions` mp_tac >>
     simp_tac bool_ss [EVERY_MEM, MEM_REVERSE] >>
     strip_tac >> gen_tac >> strip_tac >>
     rename1 `MEM x pre` >>
     `MEM x b.bb_instructions` by simp[] >>
     first_x_assum drule >> simp[]) >>
  `data <> Var out /\ p <> Var out /\ rds <> Var out /\ p' <> Var out /\ rds' <> Var out` by
    (`MEM a (a::gap ++ [z]) /\ MEM z (a::gap ++ [z])` by simp[] >>
     qpat_assum `!x. MEM x (a::gap ++ [z]) ==> _`
       (fn th => drule_then strip_assume_tac (Q.SPEC `a` th) >>
                 drule_then strip_assume_tac (Q.SPEC `z` th)) >>
     qpat_assum `a.inst_operands = _` (fn ops =>
       qpat_x_assum `~MEM (Var out) a.inst_operands`
         (strip_assume_tac o SIMP_RULE bool_ss [ops, MEM])) >>
     qpat_assum `z.inst_operands = _` (fn ops =>
       qpat_x_assum `~MEM (Var out) z.inst_operands`
         (strip_assume_tac o SIMP_RULE bool_ss [ops, MEM])) >>
     simp[EQ_SYM_EQ]) >>
  `!op. op <> Var out ==> resolve_block_assigns (REVERSE gap) op <> Var out` by
    (rpt strip_tac >>
     qspecl_then [`REVERSE gap`,`op`,`COMPL {out}`] mp_tac
       contextCodegenRelPropsTheory.resolve_block_assigns_preserves_vars >>
     simp[EVERY_MEM, MEM_REVERSE] >> metis_tac[MEM, MEM_APPEND]) >>
  `r (Lit 0w) = Lit 0w` by simp[Abbr `r`] >>
  simp[Abbr `g`, EVERY_MAP] >> rpt conj_tac
  >~ [`same_after_assigns _ (r data) (Lit 0w)`]
  >- (qpat_x_assum `!p q. _ ==> same_after_assigns (REVERSE image_pre) _ _`
        (qspecl_then [`data`,`Lit 0w`] mp_tac) >> simp[])
QED

Finalise mm_dload_revert_multi[local]

Theorem mm_dload_chunk_member[local]:
  MEM i (FLAT (MAP f xs)) ==>
  ?n j. n < LENGTH xs /\ j < LENGTH (f (EL n xs)) /\ i = EL j (f (EL n xs))
Proof
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  gvs[MEM_EL] >> metis_tac[]
QED

Theorem mm_dload_multi_cfg[local]:
  wf_function fn /\ MEM li (fn_insts fn) /\ li.inst_opcode = DLOAD /\
  MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  block_image = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP block_image fn.fn_blocks ==>
  fn_labels fn' = fn_labels fn /\ fn_entry_label fn' = fn_entry_label fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_reachable fn' = fn_reachable fn /\
  fn_dominates fn' = fn_dominates fn /\ all_reachable fn' = all_reachable fn
Proof
  strip_tac >>
  `!b. MEM b fn.fn_blocks ==> bb_succs (block_image b) = bb_succs b` by
    (rpt strip_tac >> irule (cj 2 mm_dload_multi_block_shape) >>
     conj_tac >- metis_tac[wf_function_def] >>
     qexistsl [`dst`,`id`,`li.inst_id`,`old`,`out`,`store.inst_id`,`src`] >>
     simp[] >>
     rpt strip_tac >>
     `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
     metis_tac[fn_insts_id_unique, wf_function_def]) >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (qpat_x_assum `!b. MEM b fn.fn_blocks ==> _` mp_tac >>
     simp[FUN_EQ_THM, fn_cfg_edge_def, MEM_MAP, PULL_EXISTS] >>
     metis_tac[]) >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >> simp[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def]) >>
  `is_fn_path fn' = is_fn_path fn` by
    (simp_tac bool_ss [FUN_EQ_THM] >> Induct >> simp_tac bool_ss [is_fn_path_def] >>
     gen_tac >> rename1 `is_fn_path fn' (h::tail)` >> Cases_on `tail` >>
     asm_simp_tac bool_ss [is_fn_path_def]) >>
  `fn_reachable fn' = fn_reachable fn /\ fn_dominates fn' = fn_dominates fn` by
    (simp_tac bool_ss [FUN_EQ_THM] >> simp[fn_reachable_def, fn_dominates_def]) >>
  `fn_labels fn' = fn_labels fn` by simp[venomInstTheory.fn_labels_def, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[cfgWfTheory.all_reachable_def, MEM_MAP, PULL_EXISTS]
QED

Theorem mm_dload_find_prefix[local]:
  wf_function fn /\ MEM db fn.fn_blocks /\
  FIND (\i. MEM old (operand_vars i.inst_operands)) db.bb_instructions = SOME store /\
  MEM b fn.fn_blocks /\ b.bb_instructions = pre ++ i::rest /\ i.inst_id = store.inst_id ==>
  EVERY (\j. ~MEM (Var old) j.inst_operands) pre
Proof
  strip_tac >>
  `MEM store (fn_insts fn) /\ MEM i (fn_insts fn)` by
    (conj_tac >> irule MEM_fn_insts
     >- (qexists `db` >> simp[] >> metis_tac[FIND_MEM]) >>
     qexists `b` >> simp[]) >>
  `i = store` by metis_tac[fn_insts_id_unique, wf_function_def] >>
  `b = db` by
    (irule inst_in_unique_block >> conj_tac
     >- (qexists `fn` >> fs[wf_function_def]) >>
     qexists `store` >> simp[] >> metis_tac[FIND_MEM]) >>
  drule_then strip_assume_tac mm_dload_find_first_use >>
  `LENGTH pre < LENGTH db.bb_instructions /\ EL (LENGTH pre) db.bb_instructions = store` by
    gvs[EL_APPEND_EQN] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) db.bb_instructions)` by
    metis_tac[wf_function_def, fn_inst_ids_distinct_block] >>
  `k = LENGTH pre` by
    (qspec_then `MAP (\i. i.inst_id) db.bb_instructions`
       (qspecl_then [`k`,`LENGTH pre`] mp_tac) ALL_DISTINCT_EL_IMP >> simp[EL_MAP]) >>
  gvs[EVERY_EL, EL_APPEND_EQN]
QED

Theorem mm_dload_available_image[local]:
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn'.fn_blocks = MAP bt fn.fn_blocks /\ fn_dominates fn' = fn_dominates fn /\
  MEM db fn.fn_blocks /\ fn_dominates fn db.bb_label b.bb_label /\
  p < LENGTH db.bb_instructions /\ h < LENGTH (f (EL p db.bb_instructions)) /\
  MEM v (EL h (f (EL p db.bb_instructions))).inst_outputs /\
  (bt db = bt b ==> db = b) /\
  (bt db = bt b ==> at = NONE \/
    p < q /\ q < LENGTH b.bb_instructions /\ j < LENGTH (f (EL q b.bb_instructions)) /\
    at = SOME (EL j (f (EL q b.bb_instructions)))) ==>
  def_available_at fn' (bt b) at v
Proof
  strip_tac >> simp_tac bool_ss [def_available_at_def] >>
  qexistsl [`bt db`,`EL h (f (EL p db.bb_instructions))`] >>
  `get_instruction (bt db) (LENGTH (FLAT (MAP f (TAKE p db.bb_instructions))) + h) =
      SOME (EL h (f (EL p db.bb_instructions)))` by
    (mp_tac (Q.INST [`b` |-> `db`, `b'` |-> `(bt:basic_block -> basic_block) db`, `k` |-> `p`,
                     `j` |-> `h`, `rewrite` |-> `f`] mm_dload_chunk_instruction) >>
     simp[]) >>
  simp_tac bool_ss [GSYM CONJ_ASSOC] >> rpt conj_tac
  >- (simp[MEM_MAP] >> metis_tac[])
  >- (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[EL_MEM])
  >- first_assum ACCEPT_TAC
  >- simp[] >>
  strip_tac >>
  `db = b` by (qpat_assum `bt db = bt b ==> db = b` drule >> simp[]) >>
  qpat_x_assum `bt db = bt b ==> at = NONE \/ _` drule >>
  disch_then strip_assume_tac >- simp[] >>
  `get_instruction (bt b) (LENGTH (FLAT (MAP f (TAKE q b.bb_instructions))) + j) =
      SOME (EL j (f (EL q b.bb_instructions)))` by
    (mp_tac (Q.INST [`b'` |-> `(bt:basic_block -> basic_block) b`,
                     `k` |-> `q`, `rewrite` |-> `f`] mm_dload_chunk_instruction) >> simp[]) >>
  `LENGTH (FLAT (MAP f (TAKE p b.bb_instructions))) + h <
    LENGTH (FLAT (MAP f (TAKE q b.bb_instructions)))` by
    (irule mm_dload_chunk_indices_order >> fs[]) >>
  asm_simp_tac bool_ss [optionTheory.option_case_def] >>
  qexistsl [`LENGTH (FLAT (MAP f (TAKE p db.bb_instructions))) + h`,
            `LENGTH (FLAT (MAP f (TAKE q b.bb_instructions))) + j`] >>
  qpat_assum `get_instruction (bt db) _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venomInstTheory.get_instruction_def, AllCaseEqs()]) >>
  qpat_assum `get_instruction (bt b) _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venomInstTheory.get_instruction_def, AllCaseEqs()]) >>
  gvs[] >> decide_tac
QED

Theorem mm_dload_old_dominates[local]:
  wf_ssa fn /\ MEM db fn.fn_blocks /\ MEM li db.bb_instructions /\
  MEM old li.inst_outputs /\ def_available_at fn b at old ==>
  fn_dominates fn db.bb_label b.bb_label
Proof
  strip_tac >> fs[def_available_at_def] >>
  `def_bb = db /\ def_inst = li` by
     (irule ssa_unique_output_block >> metis_tac[wf_ssa_def]) >>
  fs[]
QED

Theorem mm_dload_rename_ranges[local]:
  new = i with inst_operands :=
    MAP (\op. if op = Var old then Var out else op) i.inst_operands /\
  execution_equiv {old; out} s t /\ ~MEM (Var out) i.inst_operands /\
  (MEM (Var old) i.inst_operands ==> lookup_var old s = lookup_var out t) ==>
  inst_mem_ranges new t = inst_mem_ranges i s
Proof
  strip_tac >>
  qabbrev_tac `r = \op. if op = Var old then Var out else op` >>
  qabbrev_tac `sg = FUN_FMAP (\v. if v = out then old else v)
                       (set (operand_vars (MAP r i.inst_operands)))` >>
  `!op. MEM op i.inst_operands ==>
    op_rename sg op (r op) /\ eval_operand (r op) t = eval_operand op s` by
    (gen_tac >> strip_tac >>
     `MEM (r op) (MAP r i.inst_operands)` by metis_tac[MEM_MAP] >>
     Cases_on `op` >>
     gvs[Abbr `r`, Abbr `sg`, o1FrameLockstepTheory.op_rename_def,
         FLOOKUP_FUN_FMAP, passSharedDefsTheory.MEM_operand_vars_eq_Var, eval_operand_def] >>
     Cases_on `s' = old` >> Cases_on `s' = out` >>
     gvs[execution_equiv_def, eval_operand_def, EQ_SYM_EQ]) >>
  `ops_pair sg s t i.inst_operands (MAP r i.inst_operands)` by
    (simp[o1FrameLockstepTheory.ops_pair_def, LIST_REL_EL_EQN, EL_MAP] >>
     gen_tac >> strip_tac >> first_x_assum irule >> simp[EL_MEM]) >>
  `t.vs_call_entry_fmp = s.vs_call_entry_fmp` by
    (fs[execution_equiv_def] >> metis_tac[o1FrameLockstepTheory.execution_frame_fields]) >>
  `ops_pair sg s t i.inst_operands new.inst_operands /\ new.inst_opcode = i.inst_opcode` by
    fs[Abbr `r`] >>
  simp_tac bool_ss [inst_mem_ranges_def] >>
  drule_all o1FrameLockstepTheory.read_ranges_pair >>
  drule_all o1FrameLockstepTheory.write_ranges_pair >> simp[]
QED

Theorem mm_dload_store_ceiling[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var old] /\
  src <> Var old /\ dst <> Var old /\ src <> Var out /\ dst <> Var out /\
  mm_dload_cached src old s /\ execution_equiv {old; out} s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ mm_mem_ok L eom ctx fn i s /\
  step_inst fuel ctx i s = OK u /\ eval_operand dst t' = eval_operand dst s /\
  copy = mk_dloadbytes_inst (i with inst_id := id) src dst /\
  reload = i with <|inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out]|> ==>
  mm_mem_ok L eom ctx fn' copy t /\ mm_mem_ok L eom ctx fn' reload t'
Proof
  strip_tac >>
  `?addr. eval_operand dst s = SOME addr` by
    (qpat_x_assum `step_inst _ _ i s = OK _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_def, exec_write2_def, AllCaseEqs()] >> metis_tac[]) >>
  `?value. lookup_var old s = SOME value` by fs[mm_dload_cached_def] >>
  drule_all_then assume_tac mm_dload_mstore_bound >>
  `eval_operand dst t = eval_operand dst s` by
    (Cases_on `dst` >> gvs[eval_operand_def, execution_equiv_def] >>
     metis_tac[o1FrameLockstepTheory.execution_frame_fields]) >>
  simp[mm_mem_ok_def, mmTraceProofsTheory.mm_static_mem_ok_def,
    inst_mem_ranges_def, mk_dloadbytes_inst_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def,
    codegenRelTheory.sized_source_write_range_def, eval_operand_def] >>
  `dimindex (:256) = 256` by CONV_TAC fcpLib.INDEX_CONV >>
  Cases_on `eval_operand src t` >> simp[wordsTheory.dimword_def]
QED

Theorem mm_dload_phi_resolve[local]:
  !prev ops old out.
    resolve_phi prev (MAP (\op. if op = Var old then Var out else op) ops) =
    OPTION_MAP (\op. if op = Var old then Var out else op)
      (resolve_phi prev ops)
Proof
  recInduct resolve_phi_ind >>
  simp[resolve_phi_def] >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  TRY (Cases_on `v2` >> gvs[resolve_phi_def]) >>
  BasicProvers.every_case_tac >> gvs[resolve_phi_def]
QED

Theorem mm_dload_phi_value[local]:
  new = i with inst_operands :=
    MAP (\op. if op = Var old then Var out else op) i.inst_operands /\
  state_equiv {old;out} s t /\ ~MEM (Var out) i.inst_operands /\
  (!prev. s.vs_prev_bb = SOME prev /\
    resolve_phi prev i.inst_operands = SOME (Var old) ==>
    lookup_var old s = lookup_var out t) ==>
  eval_one_phi t new = eval_one_phi s i
Proof
  strip_tac >>
  `t.vs_prev_bb = s.vs_prev_bb` by fs[state_equiv_def] >>
  simp[eval_one_phi_def, mm_dload_phi_resolve] >>
  Cases_on `s.vs_prev_bb` >> simp[] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  rename1 `resolve_phi prev i.inst_operands = SOME op` >>
  `MEM op i.inst_operands` by metis_tac[resolve_phi_MEM_el] >>
  `eval_operand (if op = Var old then Var out else op) t = eval_operand op s` by
    (Cases_on `op` >> gvs[eval_operand_def, state_equiv_def, execution_equiv_def] >>
     Cases_on `s' = old` >> gvs[EQ_SYM_EQ, eval_operand_def] >> metis_tac[]) >>
  Cases_on `i.inst_outputs` >> simp[] >>
  Cases_on `t'` >> simp[]
QED

Theorem mm_dload_phi_chunks[local]:
  !xs sp.
    EVERY (\i.
      case f i of
        [] => F
      | j::rest =>
          (j.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
          (i.inst_opcode = PHI ==>
            rest = [] /\ eval_one_phi t j = eval_one_phi s i /\
            ~MEM old i.inst_outputs /\ ~MEM out i.inst_outputs)) xs /\
    state_equiv {old;out} s t /\ eval_phis s xs = OK sp ==>
    phi_prefix_length (FLAT (MAP f xs)) = phi_prefix_length xs /\
    LENGTH (FLAT (MAP f (TAKE (phi_prefix_length xs) xs))) =
      phi_prefix_length xs /\
    ?tp. eval_phis t (FLAT (MAP f xs)) = OK tp /\
      state_equiv {old;out} sp tp /\
      lookup_var old sp = lookup_var old s /\ lookup_var out tp = lookup_var out t
Proof
  Induct >- simp[eval_phis_def, phi_prefix_length_def] >>
  gen_tac >> simp_tac bool_ss [EVERY_DEF, MAP, FLAT, BETA_THM] >> strip_tac >>
  Cases_on `f h` >> gvs[] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[eval_phis_def, phi_prefix_length_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `eval_one_phi s h` >> gvs[] >>
  PairCases_on `x` >> gvs[] >>
  Cases_on `eval_phis s xs` >> gvs[] >>
  `MEM x0 h.inst_outputs` by
    (qpat_x_assum `eval_one_phi s h = _` mp_tac >>
     simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >> simp[]) >>
  conj_tac
  >- metis_tac[update_var_preserves] >>
  `old <> x0 /\ out <> x0` by metis_tac[] >>
  simp[blockPrefixEquivTheory.lookup_var_update_var_other]
QED

Theorem mm_dload_prefix_take[local]:
  q < LENGTH xs ==>
  LENGTH (FLAT (MAP f (TAKE (SUC q) xs))) =
    LENGTH (FLAT (MAP f (TAKE q xs))) + LENGTH (f (EL q xs))
Proof
  strip_tac >>
  drule (Q.SPEC `xs` (GEN_ALL (Q.SPEC `q` TAKE_SUC_BY_TAKE))) >>
  simp[SNOC_APPEND, MAP_APPEND, FLAT_APPEND]
QED

Theorem mm_dload_term_index[local]:
  is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u ==>
  u.vs_inst_idx = 0
Proof
  strip_tac >> drule_all scfg_terminator_jump >> strip_tac >>
  qpat_assum `u = jump_to _ _` (fn th => once_rewrite_tac[th]) >>
  simp[jump_to_def]
QED

Theorem mm_dload_step_set_index[local]:
  step_inst fuel ctx i s = OK u ==>
  step_inst fuel ctx i (s with vs_inst_idx := j) =
    OK (u with vs_inst_idx := if is_terminator i.inst_opcode then 0 else j)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`fuel`,`ctx`,`i`,`s`,`j`] step_inst_idx_zero) >>
  Cases_on `step_inst fuel ctx i (s with vs_inst_idx := j)` >>
  simp[result_idx_zero_def, exec_result_map_def] >>
  rename1 `step_inst _ _ _ _ = OK v` >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`v.vs_inst_idx = 0` by
       metis_tac[mm_dload_term_index] >>
      simp[venomStateTheory.venom_state_component_equality]) >>
  `v.vs_inst_idx = j` by
    (mp_tac (Q.SPECL [`fuel`,`ctx`,`i`,`s with vs_inst_idx := j`,`v`]
       step_inst_preserves_inst_idx) >> simp[]) >>
  simp[venomStateTheory.venom_state_component_equality]
QED

Theorem mm_dload_index_recover[local]:
  (u with vs_inst_idx := 0) = (v with vs_inst_idx := 0) ==>
  u = v with vs_inst_idx := u.vs_inst_idx
Proof
  simp[venomStateTheory.venom_state_component_equality]
QED

Theorem mm_dload_step_index_equiv[local]:
  result_equiv N (step_inst fuel ctx i s) (step_inst fuel ctx j (t with vs_inst_idx := s.vs_inst_idx)) /\
  is_terminator j.inst_opcode = is_terminator i.inst_opcode ==>
  lift_result
    (\u v. state_equiv N u (v with vs_inst_idx := u.vs_inst_idx) /\
            (is_terminator i.inst_opcode ==> u.vs_inst_idx = v.vs_inst_idx))
    (execution_equiv N) (execution_equiv N)
    (step_inst fuel ctx i s) (step_inst fuel ctx j t)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`fuel`,`ctx`,`j`,`t`,`s.vs_inst_idx`] step_inst_idx_zero) >>
  Cases_on `step_inst fuel ctx j t` >>
  Cases_on `step_inst fuel ctx j (t with vs_inst_idx := s.vs_inst_idx)` >>
  gvs[result_idx_zero_def, exec_result_map_def] >>
  Cases_on `step_inst fuel ctx i s` >>
  fs[result_equiv_def, lift_result_def] >>
  strip_tac >>
  qpat_x_assum `(_ with vs_inst_idx := 0) = (_ with vs_inst_idx := 0)`
    (fn th =>
      let val eq = MATCH_MP mm_dload_index_recover th in
        RULE_ASSUM_TAC (ONCE_REWRITE_RULE [eq]) >> once_rewrite_tac[eq]
      end) >>
  fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
  strip_tac >> metis_tac[mm_dload_term_index]
QED

Theorem mm_dload_step_keep_lookup[local]:
  step_inst fuel ctx i s = OK u /\ ~MEM v i.inst_outputs ==>
  lookup_var v u = lookup_var v s
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- (drule_all venomExecPropsTheory.step_terminator_preserves_vars >> simp[lookup_var_def]) >>
  drule_all venomInstPropsTheory.step_preserves_non_output_vars >>
  simp[lookup_var_def]
QED

Theorem mm_dload_step_trace_safe[local]:
  EVERY (\((p,k,id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
        (trace_step [] d fuel ctx fn j t)
Proof
  simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> Cases_on `p = []` >> gvs[] >>
  metis_tac[cj 1 mm_dload_frame_trace]
QED

Theorem mm_dload_exec_chunks[local]:
  c = b with bb_instructions := FLAT (MAP f b.bb_instructions) /\
  (!s t i.
    P s t /\ get_instruction b s.vs_inst_idx = SOME i /\
    ~(?e. step_inst fuel ctx i s = Error e) /\ mm_mem_ok L eom ctx fn i s ==>
    (?j. f i = [j] /\ is_terminator j.inst_opcode = is_terminator i.inst_opcode /\
      mm_mem_ok L eom ctx fn' j t /\
      lift_result
        (\u v. if is_terminator i.inst_opcode then state_equiv N u v /\ Q u v
                else P (u with vs_inst_idx := SUC s.vs_inst_idx)
                       (v with vs_inst_idx := SUC t.vs_inst_idx))
        (execution_equiv N) (execution_equiv N)
        (step_inst fuel ctx i s) (step_inst fuel ctx j t)) \/
    (?j k u v w.
      f i = [j;k] /\ ~is_terminator i.inst_opcode /\
      ~is_terminator j.inst_opcode /\ ~is_terminator k.inst_opcode /\
      step_inst fuel ctx i s = OK u /\ step_inst fuel ctx j t = OK v /\
      step_inst fuel ctx k (v with vs_inst_idx := SUC t.vs_inst_idx) = OK w /\
      mm_mem_ok L eom ctx fn' j t /\
      mm_mem_ok L eom ctx fn' k (v with vs_inst_idx := SUC t.vs_inst_idx) /\
      P (u with vs_inst_idx := SUC s.vs_inst_idx)
        (w with vs_inst_idx := SUC (SUC t.vs_inst_idx)))) ==>
  !n s t.
    LENGTH b.bb_instructions - s.vs_inst_idx <= n /\ P s t /\
    t.vs_inst_idx = LENGTH (FLAT (MAP f (TAKE s.vs_inst_idx b.bb_instructions))) /\
    ~(?e. exec_block fuel ctx b s = Error e) /\
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_block [] d fuel ctx fn b s) ==>
    lift_result (\a1 a2. state_equiv N a1 a2 /\ Q a1 a2)
      (execution_equiv N) (execution_equiv N)
      (exec_block fuel ctx b s) (exec_block fuel ctx c t) /\
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_block [] d fuel ctx fn' c t)
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> strip_tac >>
      `~(s.vs_inst_idx < LENGTH b.bb_instructions)` by decide_tac >>
      qpat_x_assum `~(?e. exec_block _ _ _ _ = _)` mp_tac >>
      simp[Once exec_block_def, venomInstTheory.get_instruction_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (qpat_x_assum `~(?e. exec_block _ _ _ _ = _)` mp_tac >> simp[Once exec_block_def]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH b.bb_instructions /\ EL s.vs_inst_idx b.bb_instructions = i` by
    fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
  qpat_x_assum `EVERY _ (trace_block _ _ _ _ _ _ s)` mp_tac >>
  simp[Once trace_defs, EVERY_APPEND] >> strip_tac >>
  `!r. step_inst fuel ctx i s = OK r /\ ~is_terminator i.inst_opcode ==>
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_block [] d fuel ctx fn b (r with vs_inst_idx := SUC s.vs_inst_idx))` by
    (rpt strip_tac >>
     qpat_x_assum `EVERY _ (case step_inst _ _ i s of _ => _ | _ => _ | _ => _ | _ => _ | _ => _)` mp_tac >>
     simp[]) >>
  `~(?e. step_inst fuel ctx i s = Error e)` by
    (strip_tac >> qpat_x_assum `~(?e. exec_block _ _ _ _ = _)` mp_tac >>
     simp[Once exec_block_def]) >>
  `!j. j < LENGTH (f i) ==>
    get_instruction c (t.vs_inst_idx + j) = SOME (EL j (f i))` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`b'` |-> `c`,
                     `k` |-> `s.vs_inst_idx`, `rewrite` |-> `f`] mm_dload_chunk_instruction) >>
     simp[]) >>
  `LENGTH (FLAT (MAP f (TAKE (SUC s.vs_inst_idx) b.bb_instructions))) =
    t.vs_inst_idx + LENGTH (f i)` by
    metis_tac[mm_dload_prefix_take] >>
  qpat_x_assum `!s t i. P s t /\ _ ==> _`
    (qspecl_then [`s`,`t`,`i`] mp_tac) >>
  impl_tac >- fs[] >>
  qpat_x_assum `c = b with bb_instructions := _` SUBST_ALL_TAC >>
  qpat_x_assum `t.vs_inst_idx = LENGTH _` kall_tac >>
  strip_tac >- (
    `get_instruction (b with bb_instructions := FLAT (MAP f b.bb_instructions)) t.vs_inst_idx = SOME j` by
      (qpat_x_assum `!j. j < LENGTH (f i) ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
    ONCE_REWRITE_TAC [exec_block_def] >> ONCE_REWRITE_TAC [trace_defs] >>
    simp[EVERY_APPEND, mm_dload_step_trace_safe] >>
    Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx j t` >>
    fs[lift_result_def] >>
    rename1 `step_inst fuel ctx i s = OK u` >>
    rename1 `step_inst fuel ctx j t = OK v` >>
    Cases_on `is_terminator i.inst_opcode` >> gvs[]
    >- (`u.vs_halted = v.vs_halted` by metis_tac[blockPrefixEquivTheory.state_equiv_halted] >>
        Cases_on `v.vs_halted` >> simp[lift_result_def] >>
        fs[state_equiv_def]) >>
    `LENGTH b.bb_instructions - SUC s.vs_inst_idx <= n` by decide_tac >>
    qpat_x_assum `!s t:venom_state. _ ==> _`
      (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
                    `v with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
    qpat_x_assum `!e. exec_block _ _ _ s <> _` mp_tac >>
    fs[Once exec_block_def, arithmeticTheory.ADD1]) >>
  `get_instruction (b with bb_instructions := FLAT (MAP f b.bb_instructions)) t.vs_inst_idx = SOME j /\
    get_instruction (b with bb_instructions := FLAT (MAP f b.bb_instructions)) (SUC t.vs_inst_idx) = SOME k` by
    (qpat_x_assum `!j. j < LENGTH (f i) ==> _` (fn th =>
       mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >> simp[arithmeticTheory.ADD1]) >>
  ONCE_REWRITE_TAC [exec_block_def] >> ONCE_REWRITE_TAC [trace_defs] >>
  simp[EVERY_APPEND, mm_dload_step_trace_safe] >>
  CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [exec_block_def]))) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [trace_defs])) >>
  simp[EVERY_APPEND, mm_dload_step_trace_safe] >>
  `!e. exec_block fuel ctx b (u with vs_inst_idx := SUC s.vs_inst_idx) <> Error e` by
    (qpat_assum `~(?e. exec_block _ _ _ s = _)` mp_tac >>
     simp[Once exec_block_def]) >>
  `LENGTH b.bb_instructions - SUC s.vs_inst_idx <= n` by decide_tac >>
  `SUC (SUC t.vs_inst_idx) =
   LENGTH (FLAT (MAP f (TAKE (SUC s.vs_inst_idx) b.bb_instructions)))` by
    simp[arithmeticTheory.ADD1] >>
  qpat_x_assum `!s t:venom_state. _ ==> _`
    (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
                  `w with vs_inst_idx := SUC (SUC t.vs_inst_idx)`] MATCH_MP_TAC) >>
  rpt conj_tac >> asm_simp_tac (srw_ss()) []
  >- decide_tac >>
  qpat_assum `!r. step_inst _ _ i s = OK r /\ _ ==> _` (qspec_then `u` mp_tac) >>
  simp[]
QED

Theorem mm_dload_distinct_opcode_ids[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
  i.inst_opcode <> j.inst_opcode ==>
  i.inst_id <> j.inst_id
Proof
  rpt strip_tac >> metis_tac[fn_insts_id_unique, wf_function_def]
QED

Theorem mm_dload_multi_zero_write[local]:
  wf_function fn /\ wf_function fn' /\ ssa_form fn /\ ssa_form fn' /\
  MEM li (fn_insts fn) /\ li.inst_opcode = DLOAD /\ li.inst_outputs = [old] /\
  MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\
  store.inst_operands = [dst; Var old] /\ MEM i (fn_insts fn) /\
  i.inst_id <> li.inst_id /\ i.inst_id <> store.inst_id /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  fn' = fn with fn_blocks := MAP (\b.
    b with bb_instructions := FLAT (MAP f b.bb_instructions)) fn.fn_blocks /\
  j = i with inst_operands := MAP (\op. if op = Var old then Var out else op) i.inst_operands /\
  mm_zero_write fn i ==>
  mm_zero_write fn' j
Proof
  strip_tac >>
  qpat_x_assum `mm_zero_write fn i` (strip_assume_tac o REWRITE_RULE[mm_zero_write_def])
  >- (simp[mm_zero_write_def] >> disj1_tac >>
      qpat_x_assum `is_zero_store i` mp_tac >>
      simp[is_zero_store_def, AllCaseEqs(), operand_lit_val_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[operand_lit_val_def])) >>
  `?a v sz prod.
     i.inst_opcode = CALLDATACOPY /\ i.inst_operands = [Lit a; Var v; Lit sz] /\
     dfg_get_def (dfg_build_function fn) v = SOME prod /\
     prod.inst_opcode = CALLDATASIZE` by
    (qpat_x_assum `is_calldatasize_copy _ _` mp_tac >>
     simp[NoAsms, is_calldatasize_copy_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[operand_lit_val_def, venomInstTheory.operand_var_def]) >>
     rename1 `i.inst_operands = [a;b;c]` >>
     Cases_on `a` >> Cases_on `b` >> Cases_on `c` >>
     gvs[operand_lit_val_def, venomInstTheory.operand_var_def]) >>
  pop_assum strip_assume_tac >>
  `MEM prod (fn_insts fn) /\ MEM v prod.inst_outputs` by
    metis_tac[dfg_build_function_correct] >>
  `v <> old` by
    (strip_tac >>
     `prod = li` by (irule ssa_outputs_same_inst >> fs[venomInstTheory.fn_insts_def] >> metis_tac[MEM]) >>
     fs[]) >>
  `prod.inst_id <> li.inst_id /\ prod.inst_id <> store.inst_id` by
    (conj_tac >> irule mm_dload_distinct_opcode_ids >> simp[] >> qexists `fn` >> simp[]) >>
  qabbrev_tac `prod' = prod with inst_operands :=
      MAP (\op. if op = Var old then Var out else op) prod.inst_operands` >>
  `f prod = [prod']` by simp[Abbr `prod'`, mm_dload_multi_inst_def] >>
  `MEM prod' (fn_insts fn')` by
    (qpat_x_assum `fn' = _` SUBST1_TAC >>
     fs[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
     simp[MEM_MAP, MEM_FLAT, PULL_EXISTS] >> metis_tac[MEM]) >>
  `MEM v prod'.inst_outputs` by simp[Abbr `prod'`] >>
  `dfg_get_def (dfg_build_function fn') v = SOME prod'` by
    metis_tac[mm_dfg_build_matches, mm_dfg_matches_defines] >>
  qpat_x_assum `fn' = _` kall_tac >>
  simp[mm_zero_write_def, is_calldatasize_copy_def, operand_lit_val_def,
    venomInstTheory.operand_var_def, Abbr `prod'`]
QED

Theorem mm_dload_multi_revert_at[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  t.vs_current_bb = s.vs_current_bb /\
  t.vs_inst_idx = LENGTH (FLAT (MAP f (TAKE s.vs_inst_idx b.bb_instructions))) /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP bt fn.fn_blocks /\
  (!a z. revert_forward_pair b a z ==>
    revert_forward_pair (bt b)
      (LENGTH (FLAT (MAP f (TAKE a b.bb_instructions))))
      (LENGTH (FLAT (MAP f (TAKE z b.bb_instructions))))) /\
  in_revert_forward fn s ==>
  in_revert_forward fn' t
Proof
  strip_tac >>
  `lookup_block s.vs_current_bb (MAP bt fn.fn_blocks) = SOME (bt b)` by
    (mp_tac passSimulationPropsTheory.lookup_block_map >>
     disch_then (qspecl_then [`s.vs_current_bb`, `fn.fn_blocks`, `bt`] mp_tac) >>
     simp[]) >>
  qpat_x_assum `bt = _` kall_tac >>
  qpat_x_assum `in_revert_forward fn s` mp_tac >>
  simp[contextCodegenRelTheory.in_revert_forward_def,
       contextCodegenRelTheory.revert_forward_at_def] >>
  strip_tac >> qexists `LENGTH (FLAT (MAP f (TAKE j b.bb_instructions)))` >> metis_tac[]
QED

Theorem mm_dload_multi_regular_ceiling[local]:
  new = i with inst_operands :=
    MAP (\op. if op = Var old then Var out else op) i.inst_operands /\
  state_equiv {old;out} s (t with vs_inst_idx := s.vs_inst_idx) /\
  ~MEM (Var out) i.inst_operands /\
  (MEM (Var old) i.inst_operands ==> lookup_var old s = lookup_var out t) /\
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  (mm_zero_write fn i ==> mm_zero_write fn' new) /\
  mm_mem_ok L eom ctx fn i s ==>
  mm_mem_ok L eom ctx fn' new t
Proof
  strip_tac >> irule mm_mem_ok_transport >>
  qexistsl [`fn`, `i`, `s`] >> simp[] >>
  `execution_equiv {old;out} s t /\ t.vs_current_bb = s.vs_current_bb` by
    fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
  `inst_mem_ranges new t = inst_mem_ranges i s` by metis_tac[mm_dload_rename_ranges] >>
  qpat_x_assum `new = _` SUBST_ALL_TAC >>
  simp[mmTraceProofsTheory.mm_static_mem_ok_def] >> metis_tac[]
QED

Theorem mm_dload_nop_ceiling[local]:
  mm_mem_ok L eom ctx fn (mk_nop_from i) s
Proof
  simp[mm_mem_ok_def, mmTraceProofsTheory.mm_static_mem_ok_def,
       mk_nop_from_def, inst_mem_ranges_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem mm_dload_multi_store_indices[local]:
  i.inst_opcode = MSTORE /\ i.inst_operands = [dst; Var old] /\
  src <> Var old /\ dst <> Var old /\ src <> Var out /\ dst <> Var out /\
  mm_dload_cached src old s /\ state_equiv {old;out} s (t with vs_inst_idx := s.vs_inst_idx) /\
  step_inst fuel ctx i s = OK u /\
  copy = mk_dloadbytes_inst (i with inst_id := id) src dst /\
  reload = i with <|inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out]|> ==>
  ?v w. step_inst fuel ctx copy t = OK v /\
        step_inst fuel ctx reload (v with vs_inst_idx := SUC t.vs_inst_idx) = OK w /\
        state_equiv {old;out} u (w with vs_inst_idx := u.vs_inst_idx) /\
        lookup_var old u = lookup_var out w /\
        eval_operand dst (v with vs_inst_idx := SUC t.vs_inst_idx) = eval_operand dst s
Proof
  strip_tac >>
  drule_all_then (qspec_then `id` strip_assume_tac) mm_dload_multi_store_pair >>
  qpat_assum `copy = _` (fn th =>
    qpat_x_assum `step_inst _ _ (mk_dloadbytes_inst _ _ _) _ = OK _`
      (assume_tac o PURE_ONCE_REWRITE_RULE [GSYM th])) >>
  rename1 `step_inst _ _ reload v0 = OK w0` >>
  `copy.inst_opcode = DLOADBYTES /\ reload.inst_opcode = MLOAD` by simp[mk_dloadbytes_inst_def] >>
  qexistsl [`v0 with vs_inst_idx := t.vs_inst_idx`, `w0 with vs_inst_idx := SUC t.vs_inst_idx`] >>
  `step_inst fuel ctx copy t = OK (v0 with vs_inst_idx := t.vs_inst_idx)` by
    (qpat_assum `step_inst _ _ _ (t with vs_inst_idx := _) = OK v0`
       (mp_tac o Q.INST [`j` |-> `t.vs_inst_idx`] o MATCH_MP mm_dload_step_set_index) >>
     simp[venomInstTheory.is_terminator_def]) >>
  `step_inst fuel ctx reload (v0 with vs_inst_idx := SUC t.vs_inst_idx) =
    OK (w0 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (qpat_assum `step_inst _ _ reload v0 = OK w0`
       (mp_tac o Q.INST [`j` |-> `SUC t.vs_inst_idx`] o MATCH_MP mm_dload_step_set_index) >>
     simp[venomInstTheory.is_terminator_def]) >>
  `copy.inst_outputs = []` by simp[mk_dloadbytes_inst_def] >>
  qpat_x_assum `copy = _` kall_tac >> qpat_x_assum `reload = _` kall_tac >>
  simp[blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
  conj_tac
  >- fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
  `eval_operand dst t = eval_operand dst s` by
    (Cases_on `dst` >> gvs[eval_operand_def, state_equiv_def, execution_equiv_def, lookup_var_def]) >>
  `eval_operand dst v0 = eval_operand dst (t with vs_inst_idx := s.vs_inst_idx)` by
    (irule eval_operand_step_pres >>
     qexistsl [`ctx`,`fuel`,`copy`] >> simp[mk_dloadbytes_inst_def, venomInstTheory.is_terminator_def]) >>
  Cases_on `dst` >> gvs[eval_operand_def, lookup_var_def]
QED

Theorem mm_dload_store_ready_successor[local]:
  mm_dload_ready fn db k b (SUC q) /\ (b = db ==> q <> k) ==>
  mm_dload_ready fn db k b q
Proof
  simp[mm_dload_ready_def] >> rpt strip_tac >> gvs[] >> decide_tac
QED

Theorem mm_dload_multi_step_single[local]:
  inst_wf i /\ i.inst_opcode <> PHI /\ old <> out /\
  ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs /\
  ~MEM old i.inst_outputs /\
  (MEM (Var old) i.inst_operands ==> ready) /\
  (ready ==> lookup_var old s = lookup_var out t) /\
  state_equiv {old;out} s (t with vs_inst_idx := s.vs_inst_idx) /\
  j = i with inst_operands := MAP (\op. if op = Var old then Var out else op) i.inst_operands ==>
  lift_result
    (\u v. state_equiv {old;out} u (v with vs_inst_idx := u.vs_inst_idx) /\
           (is_terminator i.inst_opcode ==> u.vs_inst_idx = v.vs_inst_idx) /\
           (ready ==> lookup_var old u = lookup_var out v))
    (execution_equiv {old;out}) (execution_equiv {old;out})
    (step_inst fuel ctx i s) (step_inst fuel ctx j t)
Proof
  strip_tac >>
  `result_equiv {old;out} (step_inst fuel ctx i s)
      (step_inst fuel ctx j (t with vs_inst_idx := s.vs_inst_idx))` by
    (qpat_x_assum `j = _` SUBST1_TAC >> irule mm_dload_renamed_step_equiv >> simp[blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
     metis_tac[]) >>
  `is_terminator j.inst_opcode = is_terminator i.inst_opcode` by simp[] >>
  drule_all_then mp_tac mm_dload_step_index_equiv >>
  Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx j t` >>
  simp[lift_result_def] >> strip_tac >> strip_tac >>
  `j.inst_outputs = i.inst_outputs` by simp[] >>
  metis_tac[mm_dload_step_keep_lookup]
QED

Theorem mm_dload_instruction_position[local]:
  wf_function fn /\ MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
  p < LENGTH a.bb_instructions /\ q < LENGTH b.bb_instructions /\
  EL p a.bb_instructions = EL q b.bb_instructions ==>
  a = b /\ p = q
Proof
  strip_tac >>
  `MEM (EL p a.bb_instructions) a.bb_instructions /\
    MEM (EL p a.bb_instructions) b.bb_instructions` by metis_tac[EL_MEM] >>
  `a = b` by metis_tac[inst_in_unique_block, wf_function_def] >>
  metis_tac[inst_ids_el_eq, wf_function_def]
QED

Theorem mm_dload_multi_exec_block[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  wf_function fn' /\ ssa_form fn' /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ k < LENGTH db.bb_instructions /\
  li = EL p db.bb_instructions /\ store = EL k db.bb_instructions /\ p < k /\
  li.inst_opcode = DLOAD /\ li.inst_operands = [src] /\ li.inst_outputs = [old] /\
  store.inst_opcode = MSTORE /\ store.inst_operands = [dst; Var old] /\ store.inst_outputs = [] /\
  src <> Var old /\ dst <> Var old /\ old <> out /\
  (!i. MEM i (fn_insts fn) ==> ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands) /\
  (!a. a < k ==> ~MEM (Var old) (EL a db.bb_instructions).inst_operands) /\
  FIND (\i. MEM old (operand_vars i.inst_operands)) db.bb_instructions = SOME store /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP bt fn.fn_blocks /\
  mm_dload_frame_reachable ctx fn b s /\
  state_equiv {old;out} s (t with vs_inst_idx := s.vs_inst_idx) /\
  t.vs_inst_idx = LENGTH (FLAT (MAP f (TAKE s.vs_inst_idx b.bb_instructions))) /\
  (mm_dload_ready fn db k b s.vs_inst_idx ==> lookup_var old s = lookup_var out t) /\
  ~(?e. exec_block fuel ctx b s = Error e) /\
  EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
    (trace_block [] d fuel ctx fn b s) ==>
  lift_result
    (\u v. state_equiv {old;out} u v /\
      (mm_dload_ready fn db k b (LENGTH b.bb_instructions) ==> lookup_var old u = lookup_var out v))
    (execution_equiv {old;out}) (execution_equiv {old;out})
    (exec_block fuel ctx b s) (exec_block fuel ctx (bt b) t) /\
  EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
    (trace_block [] d fuel ctx fn' (bt b) t)
Proof
  strip_tac >>
  qpat_x_assum `li = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `store = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `bt = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `f = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `fn' = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  `MEM li (fn_insts fn) /\ MEM store (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM, markerTheory.Abbrev_def] >>
  `li.inst_id <> store.inst_id` by
    (irule mm_dload_distinct_opcode_ids >> simp[] >> qexists `fn` >> simp[]) >>
  `src <> Var out /\ dst <> Var out` by metis_tac[MEM] >>
  `!i. MEM i (fn_insts fn) /\ MEM old i.inst_outputs ==> i = li` by
    (rpt strip_tac >> irule allocaRemapSSATheory.ssa_unique_output >>
     conj_tac >- (qexists `fn` >> fs[wf_ssa_def]) >> qexists `old` >> simp[]) >>
  `MEM b fn.fn_blocks` by metis_tac[mm_dload_frame_reachable_location] >>
  `bb_well_formed b` by metis_tac[wf_function_def] >>
  `!a z. revert_forward_pair b a z ==>
    revert_forward_pair (bt b)
      (LENGTH (FLAT (MAP f (TAKE a b.bb_instructions))))
      (LENGTH (FLAT (MAP f (TAKE z b.bb_instructions))))` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`lid` |-> `li.inst_id`, `sid` |-> `store.inst_id`, `c` |-> `bt b`,
                     `i` |-> `a`, `j` |-> `z`]
       mm_dload_revert_multi) >>
     impl_tac >- (simp[EVERY_MEM, Abbr `bt`, Abbr `f`] >> rpt conj_tac
       >- (rpt strip_tac >>
           `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
           metis_tac[fn_insts_id_unique, wf_function_def]) >>
       rpt strip_tac >> rename1 `si.inst_id = store.inst_id` >>
       mp_tac (Q.INST [`i` |-> `si`] mm_dload_find_prefix) >> simp[EVERY_MEM, EXISTS_MEM] >> qexists `j` >> simp[]) >>
     simp[]) >>
  qabbrev_tac `P = \a1 a2.
    mm_dload_frame_reachable ctx fn b a1 /\
    state_equiv {old;out} a1 (a2 with vs_inst_idx := a1.vs_inst_idx) /\
    a2.vs_inst_idx = LENGTH (FLAT (MAP f (TAKE a1.vs_inst_idx b.bb_instructions))) /\
    (mm_dload_ready fn db k b a1.vs_inst_idx ==> lookup_var old a1 = lookup_var out a2)` >>
  qabbrev_tac `Q = \a1 a2. mm_dload_ready fn db k b (LENGTH b.bb_instructions) ==>
                         lookup_var old a1 = lookup_var out a2` >>
  qabbrev_tac `n = LENGTH b.bb_instructions - s.vs_inst_idx` >>
  mp_tac (Q.INST [`P` |-> `P`, `Q` |-> `Q`, `c` |-> `bt b`, `N` |-> `{old;out}`]
    mm_dload_exec_chunks) >>
  impl_tac
  >- (conj_tac >- simp[Abbr `bt`] >>
      rpt gen_tac >> strip_tac >>
      rename1 `P a1 a2` >>
      rename1 `get_instruction b a1.vs_inst_idx = SOME i` >>
      qpat_assum `Abbrev (P = _)` (fn th =>
        qpat_x_assum `P a1 a2` (strip_assume_tac o
          SIMP_RULE bool_ss [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
      `a1.vs_inst_idx < LENGTH b.bb_instructions /\ EL a1.vs_inst_idx b.bb_instructions = i` by
        fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
      `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts,EL_MEM] >>
      `inst_wf i` by metis_tac[fn_inst_wf_def, MEM_fn_insts_blocks_iff, venomInstTheory.fn_insts_def] >>
      `i.inst_opcode <> PHI` by
        (strip_tac >> qpat_x_assum `~(?e. step_inst _ _ i a1 = _)` mp_tac >>
         simp[step_inst_non_invoke, step_inst_base_def]) >>
      `!v w q. state_equiv {old;out} v (w with vs_inst_idx := q) ==>
        state_equiv {old;out} (v with vs_inst_idx := SUC a1.vs_inst_idx)
                             (w with vs_inst_idx := SUC a1.vs_inst_idx)` by
        (rpt strip_tac >> drule execEquivProofsTheory.state_equiv_inst_idx >> simp[]) >>
      `a1.vs_current_bb = b.bb_label` by
        (qpat_assum `mm_dload_frame_reachable ctx fn b a1`
           (mp_tac o MATCH_MP mm_dload_frame_reachable_location) >> simp[]) >>
      `lookup_block a1.vs_current_bb fn.fn_blocks = SOME b` by
        (irule MEM_lookup_block >> fs[wf_function_def, venomInstTheory.fn_labels_def]) >>
      Cases_on `i = li`
      >- (
        disj1_tac >> qexists `mk_nop_from i` >>
        `b = db /\ a1.vs_inst_idx = p` by
          (mp_tac (Q.INST [`a` |-> `b`, `b` |-> `db`, `fn` |-> `fn`, `p` |-> `a1.vs_inst_idx`, `q` |-> `p`]
             mm_dload_instruction_position) >> simp[Abbr `li`]) >>
        `i.inst_opcode = DLOAD /\ i.inst_outputs = [old]` by simp[] >>
        `?u. step_inst fuel ctx i a1 = OK u` by
          (irule mm_dload_nonerror_load >> simp[] >> metis_tac[]) >>
        pop_assum strip_assume_tac >>
        `step_inst fuel ctx (mk_nop_from i) a2 = OK a2` by
          simp[mk_nop_from_def, step_inst_non_invoke, step_inst_base_def] >>
        `state_equiv {old;out} u (a2 with vs_inst_idx := a1.vs_inst_idx)` by
          (mp_tac (Q.INST [`vars` |-> `{old;out}`, `s` |-> `a1`, `t` |-> `u`,
                            `u` |-> `a2 with vs_inst_idx := a1.vs_inst_idx`] mm_dload_producer_step) >>
           simp[pred_setTheory.SUBSET_DEF]) >>
        `~is_terminator i.inst_opcode` by simp[venomInstTheory.is_terminator_def] >>
        `~mm_dload_ready fn db k b (SUC p)` by fs[mm_dload_ready_def] >>
        `f i = [mk_nop_from i]` by simp[Abbr `f`, mm_dload_multi_inst_def] >>
        `~is_terminator (mk_nop_from i).inst_opcode` by
          simp[mk_nop_from_def, venomInstTheory.is_terminator_def] >>
        `mm_dload_frame_reachable ctx fn b (u with vs_inst_idx := SUC a1.vs_inst_idx)` by
          (irule (cj 2 mm_dload_frame_reachable_rules) >>
           conj_tac >- (qexistsl [`fuel`, `i`] >> simp[venomInstTheory.is_terminator_def]) >> simp[]) >>
        `state_equiv {old;out} (u with vs_inst_idx := SUC a1.vs_inst_idx)
                              (a2 with vs_inst_idx := SUC a1.vs_inst_idx)` by metis_tac[] >>
        `LENGTH (FLAT (MAP f (TAKE (SUC a1.vs_inst_idx) b.bb_instructions))) =
          SUC a2.vs_inst_idx` by
          (fs[mm_dload_prefix_take, arithmeticTheory.ADD1] >>
           simp[Abbr `f`, mm_dload_multi_inst_def]) >>
        fs[] >>
        simp[Abbr `P`, mm_dload_nop_ceiling, lift_result_def] >> gvs[] >> metis_tac[]) >>
      Cases_on `i = store`
      >- (
        disj2_tac >>
        qabbrev_tac `copy = mk_dloadbytes_inst (i with inst_id := id) src dst` >>
        qabbrev_tac `reload = i with <|inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out]|>` >>
        `b = db /\ a1.vs_inst_idx = k` by
          (mp_tac (Q.INST [`a` |-> `b`, `b` |-> `db`, `fn` |-> `fn`, `p` |-> `a1.vs_inst_idx`, `q` |-> `k`]
             mm_dload_instruction_position) >> simp[Abbr `store`, Abbr `li`]) >>
        `f i = [copy;reload]` by simp[Abbr `copy`, Abbr `reload`, Abbr `f`, mm_dload_multi_inst_def] >>
        `?u. step_inst fuel ctx i a1 = OK u` by
          (qpat_x_assum `~(?e. step_inst _ _ i a1 = _)` mp_tac >>
           simp[step_inst_non_invoke, step_inst_base_def, exec_write2_def, AllCaseEqs()] >>
           Cases_on `eval_operand dst a1` >> Cases_on `lookup_var old a1` >>
           simp[eval_operand_def]) >>
        pop_assum strip_assume_tac >>
        `mm_dload_cached src old a1` by
          (irule mm_dload_frame_reachable_use >> simp[] >>
           qexistsl [`b`, `ctx`, `db`, `fn`, `store`, `p`] >>
           simp[Abbr `store`, venomInstTheory.get_instruction_def]) >>
        `?v w. step_inst fuel ctx copy a2 = OK v /\
          step_inst fuel ctx reload (v with vs_inst_idx := SUC a2.vs_inst_idx) = OK w /\
          state_equiv {old;out} u (w with vs_inst_idx := u.vs_inst_idx) /\
          lookup_var old u = lookup_var out w /\
          eval_operand dst (v with vs_inst_idx := SUC a2.vs_inst_idx) = eval_operand dst a1` by
          (mp_tac (Q.INST [`s` |-> `a1`, `t` |-> `a2`]
             mm_dload_multi_store_indices) >> simp[Abbr `copy`, Abbr `reload`]) >>
        pop_assum strip_assume_tac >> qexistsl [`copy`,`reload`,`u`,`v`,`w`] >>
        `execution_equiv {old;out} a1 a2` by fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
        `mm_mem_ok L eom ctx fn' copy a2 /\
          mm_mem_ok L eom ctx fn' reload (v with vs_inst_idx := SUC a2.vs_inst_idx)` by
          (mp_tac (Q.INST [`s` |-> `a1`, `t` |-> `a2`, `t'` |-> `v with vs_inst_idx := SUC a2.vs_inst_idx`]
             mm_dload_store_ceiling) >> simp[Abbr `copy`, Abbr `reload`]) >>
        `~is_terminator copy.inst_opcode /\ ~is_terminator reload.inst_opcode /\
          ~is_terminator i.inst_opcode` by
          simp[Abbr `copy`, Abbr `reload`, mk_dloadbytes_inst_def, venomInstTheory.is_terminator_def] >>
        `mm_dload_frame_reachable ctx fn b (u with vs_inst_idx := SUC a1.vs_inst_idx)` by
          (irule (cj 2 mm_dload_frame_reachable_rules) >>
           conj_tac >- (qexistsl [`fuel`, `i`] >> simp[venomInstTheory.is_terminator_def]) >> simp[]) >>
        `state_equiv {old;out} (u with vs_inst_idx := SUC a1.vs_inst_idx)
                              (w with vs_inst_idx := SUC a1.vs_inst_idx)` by metis_tac[] >>
        `LENGTH (FLAT (MAP f (TAKE (SUC a1.vs_inst_idx) b.bb_instructions))) =
          SUC (SUC a2.vs_inst_idx)` by
          (fs[mm_dload_prefix_take, arithmeticTheory.ADD1] >>
           simp[Abbr `f`, mm_dload_multi_inst_def]) >>
        simp[Abbr `P`, blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
        gvs[] >> metis_tac[]) >>
      disj1_tac >>
      qabbrev_tac `j = i with inst_operands :=
        MAP (\op. if op = Var old then Var out else op) i.inst_operands` >>
      qexists `j` >>
      `i.inst_id <> li.inst_id /\ i.inst_id <> store.inst_id` by
        (rpt strip_tac >> metis_tac[fn_insts_id_unique, wf_function_def]) >>
      `f i = [j]` by simp[Abbr `f`, Abbr `j`, mm_dload_multi_inst_def] >>
      `j.inst_opcode = i.inst_opcode` by simp[Abbr `j`] >>
      `~MEM old i.inst_outputs /\ ~MEM out i.inst_outputs /\
        ~MEM (Var out) i.inst_operands` by metis_tac[] >>
      `MEM (Var old) i.inst_operands ==> mm_dload_ready fn db k b a1.vs_inst_idx` by
        (strip_tac >>
         mp_tac (Q.INST [`q` |-> `a1.vs_inst_idx`]
           mm_dload_multi_ready_use) >>
         simp[Abbr `li`, Abbr `store`]) >>
      `mm_mem_ok L eom ctx fn' j a2` by
        (mp_tac (Q.INST [`new` |-> `j`, `s` |-> `a1`, `t` |-> `a2`]
           mm_dload_multi_regular_ceiling) >>
         impl_tac >- (simp[Abbr `j`] >> rpt conj_tac
           >- (strip_tac >>
               mp_tac (Q.INST [`s` |-> `a1`, `t` |-> `a2`]
                 mm_dload_multi_revert_at) >>
               `a2.vs_current_bb = a1.vs_current_bb` by fs[state_equiv_def, execution_equiv_def] >>
               simp[Abbr `bt`, Abbr `fn'`]) >>
           strip_tac >>
           mp_tac (Q.INST [`j` |-> `i with inst_operands := MAP (\op. if op = Var old then Var out else op) i.inst_operands`]
             mm_dload_multi_zero_write) >>
           fs[wf_ssa_def, Abbr `bt`, Abbr `fn'`, Abbr `f`]) >>
         simp[]) >>
      `lift_result
        (\u v. state_equiv {old;out} u (v with vs_inst_idx := u.vs_inst_idx) /\
          (is_terminator i.inst_opcode ==> u.vs_inst_idx = v.vs_inst_idx) /\
          (mm_dload_ready fn db k b a1.vs_inst_idx ==> lookup_var old u = lookup_var out v))
        (execution_equiv {old;out}) (execution_equiv {old;out})
        (step_inst fuel ctx i a1) (step_inst fuel ctx j a2)` by
        (mp_tac (Q.INST [`s` |-> `a1`, `t` |-> `a2`,
                         `ready` |-> `mm_dload_ready fn db k b a1.vs_inst_idx`]
           mm_dload_multi_step_single) >> simp[Abbr `j`] >> metis_tac[]) >>
      `mm_dload_ready fn db k b (SUC a1.vs_inst_idx) ==>
        mm_dload_ready fn db k b a1.vs_inst_idx` by
        (strip_tac >> irule mm_dload_store_ready_successor >> simp[] >>
         strip_tac >> strip_tac >>
         fs[Abbr `store`]) >>
      `is_terminator i.inst_opcode ==> LENGTH b.bb_instructions = SUC a1.vs_inst_idx` by
        (strip_tac >>
         `a1.vs_inst_idx = PRE (LENGTH b.bb_instructions)` by
           metis_tac[bb_well_formed_def] >>
         decide_tac) >>
      `LENGTH (FLAT (MAP f (TAKE (SUC a1.vs_inst_idx) b.bb_instructions))) =
        SUC a2.vs_inst_idx` by simp[mm_dload_prefix_take, arithmeticTheory.ADD1] >>
      simp[] >>
      qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
      Cases_on `step_inst fuel ctx i a1` >> Cases_on `step_inst fuel ctx j a2` >>
      simp_tac bool_ss [lift_result_def, BETA_THM] >> strip_tac >>
      rename1 `step_inst fuel ctx i a1 = OK u` >>
      rename1 `step_inst fuel ctx j a2 = OK v` >>
      Cases_on `is_terminator i.inst_opcode`
      >- (simp[Abbr `Q`] >> gvs[] >> metis_tac[]) >>
      `mm_dload_frame_reachable ctx fn b (u with vs_inst_idx := SUC a1.vs_inst_idx)` by
        (irule (cj 2 mm_dload_frame_reachable_rules) >>
         conj_tac >- (qexistsl [`fuel`, `i`] >> simp[]) >> simp[]) >>
      simp[Abbr `P`, blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
      metis_tac[]) >>
  disch_then (qspecl_then [`n`,`s`,`t`] mp_tac) >>
  simp[Abbr `P`, Abbr `Q`, Abbr `n`] >> metis_tac[]
QED

Theorem mm_dload_multi_phis[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  MEM db fn.fn_blocks /\ MEM li db.bb_instructions /\
  li.inst_opcode = DLOAD /\ li.inst_outputs = [old] /\
  k < LENGTH db.bb_instructions /\ store = EL k db.bb_instructions /\
  store.inst_opcode = MSTORE /\ MEM b fn.fn_blocks /\ old <> out /\
  (!i. MEM i (fn_insts fn) ==> ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands) /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  state_equiv {old;out} s t /\ eval_phis s b.bb_instructions = OK sp /\
  (!prev. MEM prev fn.fn_blocks /\ s.vs_prev_bb = SOME prev.bb_label /\
    mm_dload_ready fn db k prev (LENGTH prev.bb_instructions) ==>
    lookup_var old s = lookup_var out t) ==>
  phi_prefix_length (FLAT (MAP f b.bb_instructions)) = phi_prefix_length b.bb_instructions /\
  LENGTH (FLAT (MAP f (TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions))) =
    phi_prefix_length b.bb_instructions /\
  ?tp. eval_phis t (FLAT (MAP f b.bb_instructions)) = OK tp /\
    state_equiv {old;out} sp tp /\
    lookup_var old sp = lookup_var old s /\ lookup_var out tp = lookup_var out t
Proof
  strip_tac >>
  qpat_x_assum `store = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  `MEM li (fn_insts fn) /\ MEM store (fn_insts fn)` by
    metis_tac[MEM_fn_insts, EL_MEM, markerTheory.Abbrev_def] >>
  mp_tac (Q.SPECL [`b.bb_instructions`, `sp`] mm_dload_phi_chunks) >>
  impl_tac >- (
    simp[EVERY_MEM] >> rpt gen_tac >> strip_tac >>
    `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
    Cases_on `i.inst_id = li.inst_id`
    >- (`i = li` by metis_tac[fn_insts_id_unique, wf_function_def] >>
        simp[mm_dload_multi_inst_def, mk_nop_from_def]) >>
    Cases_on `i.inst_id = store.inst_id`
    >- (`i = store` by metis_tac[fn_insts_id_unique, wf_function_def] >>
        fs[mm_dload_multi_inst_def, mk_dloadbytes_inst_def]) >>
    `~MEM old i.inst_outputs` by
      (strip_tac >>
       `i = li` by metis_tac[allocaRemapSSATheory.ssa_unique_output, wf_ssa_def, MEM] >>
       fs[]) >>
    `~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands` by simp[] >>
    simp[mm_dload_multi_inst_def] >> strip_tac >>
    irule mm_dload_phi_value >> qexistsl [`old`, `out`] >> simp[] >> rpt strip_tac >>
    drule_all resolved_phi_input_available >> strip_tac >>
    rename1 `MEM prev_bb fn.fn_blocks` >>
    first_x_assum irule >> simp[] >>
    `fn_dominates fn db.bb_label prev_bb.bb_label` by
      (irule mm_dload_old_dominates >> simp[] >> qexistsl [`NONE`,`li`,`old`] >> simp[]) >>
    qexists `prev_bb` >> simp[mm_dload_ready_def] >> metis_tac[]) >>
  simp[]
QED

Theorem mm_dload_exit_reaches[local]:
  wf_function fn /\ fn_inst_wf fn /\ mm_dload_frame_reachable ctx fn b s /\
  exec_block fuel ctx b s = OK u /\ ~u.vs_halted ==>
  MEM b fn.fn_blocks /\ fn_reachable fn b.bb_label /\ u.vs_prev_bb = SOME b.bb_label /\
  (!c. lookup_block u.vs_current_bb fn.fn_blocks = SOME c ==>
    MEM c fn.fn_blocks /\ fn_cfg_edge fn b.bb_label c.bb_label /\
    (!sp. eval_phis u c.bb_instructions = OK sp ==>
      mm_dload_frame_reachable ctx fn c
        (sp with vs_inst_idx := phi_prefix_length c.bb_instructions)))
Proof
  strip_tac >>
  `?v i. mm_dload_frame_reachable ctx fn b v /\
     get_instruction b v.vs_inst_idx = SOME i /\
     is_terminator i.inst_opcode /\ step_inst fuel ctx i v = OK u` by
    (mp_tac (Q.SPECL [`LENGTH b.bb_instructions - s.vs_inst_idx`,`s`,`u`]
       mm_dload_frame_block_exit) >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `mm_dload_frame_reachable ctx fn b v`
    (mp_tac o MATCH_MP mm_dload_frame_reachable_location) >> simp[] >> strip_tac >>
  `u.vs_prev_bb = SOME b.bb_label` by
    (drule_all_then strip_assume_tac scfg_terminator_jump >>
     qpat_assum `u = jump_to _ _` (fn th => once_rewrite_tac[th]) >> simp[jump_to_def]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
  simp[] >> conj_tac
  >- (`bb_well_formed b /\ EVERY inst_wf b.bb_instructions` by
        (fs[wf_function_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
      fs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
      metis_tac[sue_terminator_cfg_edge]) >>
  rpt strip_tac >>
  irule (cj 3 mm_dload_frame_reachable_rules) >> simp[] >>
  metis_tac[]
QED

Theorem mm_dload_multi_run_blocks[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  wf_function fn' /\ ssa_form fn' /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ k < LENGTH db.bb_instructions /\
  li = EL p db.bb_instructions /\ store = EL k db.bb_instructions /\ p < k /\
  li.inst_opcode = DLOAD /\ li.inst_operands = [src] /\ li.inst_outputs = [old] /\
  store.inst_opcode = MSTORE /\ store.inst_operands = [dst; Var old] /\ store.inst_outputs = [] /\
  src <> Var old /\ dst <> Var old /\ old <> out /\
  (!i. MEM i (fn_insts fn) ==> ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands) /\
  (!a. a < k ==> ~MEM (Var old) (EL a db.bb_instructions).inst_operands) /\
  FIND (\i. MEM old (operand_vars i.inst_operands)) db.bb_instructions = SOME store /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP bt fn.fn_blocks ==>
  !fuel s t d.
    state_equiv {old;out} s t /\
    (!b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b ==>
      (!sp. eval_phis s b.bb_instructions = OK sp ==>
        mm_dload_frame_reachable ctx fn b
          (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)) /\
      (mm_dload_ready fn db k b 0 ==> lookup_var old s = lookup_var out t)) /\
    (!prev. MEM prev fn.fn_blocks /\ s.vs_prev_bb = SOME prev.bb_label /\
      mm_dload_ready fn db k prev (LENGTH prev.bb_instructions) ==>
      lookup_var old s = lookup_var out t) /\
    ~(?e. run_blocks fuel ctx fn s = Error e) /\
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_blocks [] d fuel ctx fn s) ==>
    result_equiv {old;out} (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn' t) /\
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_blocks [] d fuel ctx fn' t)
Proof
  strip_tac >>
  qpat_x_assum `li = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `store = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `bt = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `f = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_assum `fn' = _` (fn th =>
    `!l b. lookup_block l fn.fn_blocks = SOME b ==>
      lookup_block l fn'.fn_blocks = SOME (bt b)` by
      (simp[passSimulationPropsTheory.lookup_block_map, Abbr `bt`]) >>
    qpat_x_assum `fn' = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)))) >>
  `MEM li db.bb_instructions` by simp[Abbr `li`, EL_MEM] >>
  Induct >- simp[run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (qpat_x_assum `~(?err. _)` mp_tac >> simp[Once run_blocks_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` >>
  `MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (bt b)` by metis_tac[] >>
  `?sp. eval_phis s b.bb_instructions = OK sp` by
    (mp_tac (Q.SPECL [`s`,`b.bb_instructions`] eval_phis_ok_or_error_defs) >>
     strip_tac >- metis_tac[] >>
     qpat_x_assum `~(?err. _)` mp_tac >> simp[Once run_blocks_def]) >>
  pop_assum strip_assume_tac >>
  `phi_prefix_length (bt b).bb_instructions = phi_prefix_length b.bb_instructions /\
   LENGTH (FLAT (MAP f (TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions))) =
     phi_prefix_length b.bb_instructions /\
   ?tp. eval_phis t (bt b).bb_instructions = OK tp /\
        state_equiv {old;out} sp tp /\
        lookup_var old sp = lookup_var old s /\ lookup_var out tp = lookup_var out t` by
    (mp_tac mm_dload_multi_phis >> simp[Abbr `store`, Abbr `f`, Abbr `bt`] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `se = sp with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  qabbrev_tac `te = tp with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `mm_dload_frame_reachable ctx fn b se` by metis_tac[markerTheory.Abbrev_def] >>
  `state_equiv {old;out} se (te with vs_inst_idx := se.vs_inst_idx) /\
   te.vs_inst_idx = LENGTH (FLAT (MAP f (TAKE se.vs_inst_idx b.bb_instructions)))` by
    (simp[Abbr `se`, Abbr `te`] >> metis_tac[execEquivProofsTheory.state_equiv_inst_idx]) >>
  `mm_dload_ready fn db k b se.vs_inst_idx ==> lookup_var old se = lookup_var out te` by
    (simp[Abbr `se`, Abbr `te`, blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
     strip_tac >>
     `mm_dload_ready fn db k b 0` by
       (mp_tac (Q.INST [`p` |-> `k`, `c` |-> `b`] mm_dload_ready_phi_entry) >> simp[Abbr `store`]) >>
     metis_tac[]) >>
  `~(?err. exec_block fuel ctx b se = Error err)` by
    (qpat_x_assum `~(?err. run_blocks _ _ _ _ = _)` mp_tac >>
     simp[Once run_blocks_def, Abbr `se`] >>
     Cases_on `exec_block fuel ctx b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >>
     simp[]) >>
  `EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
    (trace_block [] (SUC d) fuel ctx fn b se)` by
    (qpat_assum `EVERY _ (trace_blocks _ _ _ _ _ _)` (mp_tac o ONCE_REWRITE_RULE [trace_defs]) >>
     simp[EVERY_APPEND, Abbr `se`]) >>
  `lift_result
    (\u v. state_equiv {old;out} u v /\
      (mm_dload_ready fn db k b (LENGTH b.bb_instructions) ==> lookup_var old u = lookup_var out v))
    (execution_equiv {old;out}) (execution_equiv {old;out})
    (exec_block fuel ctx b se) (exec_block fuel ctx (bt b) te) /\
   EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
    (trace_block [] (SUC d) fuel ctx fn' (bt b) te)` by
    (mp_tac (Q.INST [`s` |-> `se`, `t` |-> `te`, `d` |-> `SUC d`]
       mm_dload_multi_exec_block) >> simp[Abbr `li`, Abbr `store`, Abbr `f`, Abbr `bt`, Abbr `fn'`] >>
     metis_tac[]) >>
  qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ fn s)` mp_tac >>
  simp[Once trace_defs, EVERY_APPEND, Abbr `se`] >> strip_tac >>
  once_rewrite_tac[run_blocks_def] >> once_rewrite_tac[trace_defs] >>
  simp[Abbr `te`, EVERY_APPEND] >>
  qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
  Cases_on `exec_block fuel ctx b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >>
  Cases_on `exec_block fuel ctx (bt b) (tp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >>
  simp_tac bool_ss [lift_result_def, result_equiv_def, BETA_THM] >> strip_tac >>
  simp[EVERY_APPEND, result_equiv_def] >>
  rename1 `state_equiv {old;out} u w` >>
  `u.vs_halted = w.vs_halted` by fs[state_equiv_def, execution_equiv_def] >>
  Cases_on `u.vs_halted` >- fs[result_equiv_def, state_equiv_def] >>
  gvs[] >>
  `~(?err. run_blocks fuel ctx fn u = Error err)` by
    (qpat_x_assum `!err. run_blocks (SUC fuel) _ _ _ <> _` mp_tac >> simp[Once run_blocks_def]) >>
  rename1 `exec_block fuel ctx b (sp with vs_inst_idx := _) = OK u` >>
  mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := phi_prefix_length b.bb_instructions`]
    mm_dload_exit_reaches) >> simp[] >> strip_tac >>
  qpat_x_assum `!s t d. _` (mp_tac o Q.SPECL [`u`,`w`,`SUC d`]) >>
  impl_tac >- (
    simp[] >> conj_tac
    >- (rpt gen_tac >> strip_tac >>
        qpat_assum `!c. lookup_block u.vs_current_bb _ = _ ==> _`
          (drule_then strip_assume_tac) >>
        simp[] >> strip_tac >>
        qpat_assum `mm_dload_ready fn db k b (LENGTH b.bb_instructions) ==> _` irule >>
        irule mm_dload_ready_edge >> simp[] >> metis_tac[]) >>
    rpt strip_tac >>
    `prev = b` by (irule same_label_same_block >> simp[] >> metis_tac[]) >>
    metis_tac[]) >>
  simp[]
QED

Theorem mm_dload_multi_execution[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  wf_function fn' /\ ssa_form fn' /\ MEM db fn.fn_blocks /\
  p < LENGTH db.bb_instructions /\ k < LENGTH db.bb_instructions /\
  li = EL p db.bb_instructions /\ store = EL k db.bb_instructions /\ p < k /\
  li.inst_opcode = DLOAD /\ li.inst_operands = [src] /\ li.inst_outputs = [old] /\
  store.inst_opcode = MSTORE /\ store.inst_operands = [dst; Var old] /\ store.inst_outputs = [] /\
  src <> Var old /\ dst <> Var old /\ old <> out /\
  (!i. MEM i (fn_insts fn) ==> ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands) /\
  (!a. a < k ==> ~MEM (Var old) (EL a db.bb_instructions).inst_operands) /\
  FIND (\i. MEM old (operand_vars i.inst_operands)) db.bb_instructions = SOME store /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP bt fn.fn_blocks /\ fn_entry_label fn' = fn_entry_label fn ==>
  !fuel ctx eom s.
    fn_entry_state fn s /\ eom < dimword (:256) /\
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
    EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
      (trace_function fuel ctx fn' s)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `fn_entry_label fn = SOME s.vs_current_bb /\ s.vs_inst_idx = 0 /\ s.vs_prev_bb = NONE` by
    fs[o1PassLiftTheory.fn_entry_state_def] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    simp[venomStateTheory.venom_state_component_equality] >>
  `result_equiv {old;out} (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
   EVERY (\((path,depth,key),g,op,st). path = [] ==> mm_mem_ok L eom ctx g op st)
     (trace_function fuel ctx fn' s)` by
    (mp_tac mm_dload_multi_run_blocks >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`fuel`,`s`,`s`,`0`] mp_tac) >>
     fs[run_function_def, trace_function_def, stateEquivProofsTheory.state_equiv_refl] >>
     impl_tac >- (rpt gen_tac >> strip_tac >>
       drule simplifyCfgDefsTheory.lookup_block_member_label >> strip_tac >>
       conj_tac
       >- (rpt gen_tac >> strip_tac >>
           irule (cj 1 mm_dload_frame_reachable_rules) >> simp[] >> metis_tac[]) >>
       metis_tac[mm_dload_ready_entry]) >>
     simp[]) >>
  reverse conj_tac >- simp[] >>
  qpat_x_assum `result_equiv _ _ _` mp_tac >>
  Cases_on `run_function fuel ctx fn s` >> Cases_on `run_function fuel ctx fn' s` >>
  simp[result_equiv_def, lift_result_def, state_equiv_def, execution_equiv_def, revert_equiv_def]
QED
Theorem mm_dload_available_retained[local]:
  wf_function fn /\ MEM b fn.fn_blocks /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn'.fn_blocks = MAP bt fn.fn_blocks /\ fn_dominates fn' = fn_dominates fn /\
  (!d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
       f d <> [] /\ MEM v (HD (f d)).inst_outputs) /\
  (at = NONE /\ at' = NONE \/
   k <= q /\ q < LENGTH b.bb_instructions /\ j < LENGTH (f (EL q b.bb_instructions)) /\
   at = SOME (EL k b.bb_instructions) /\ at' = SOME (EL j (f (EL q b.bb_instructions)))) /\
  def_available_at fn b at v ==>
  def_available_at fn' (bt b) at' v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `def_available_at fn b at v` (mp_tac o REWRITE_RULE[def_available_at_def]) >>
  disch_then (qx_choosel_then [`def_bb`,`def_inst`] strip_assume_tac) >>
  `bt def_bb = bt b ==> def_bb = b` by
    (strip_tac >> irule same_label_same_block >>
     conj_tac >- (pop_assum (mp_tac o AP_TERM ``(\b:basic_block. b.bb_label)``) >> simp[]) >>
     qexists `fn` >> simp[]) >>
  `f def_inst <> [] /\ MEM v (HD (f def_inst)).inst_outputs` by
    (`MEM def_inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >> res_tac >> simp[]) >>
  `?def_index. def_index < LENGTH def_bb.bb_instructions /\
    EL def_index def_bb.bb_instructions = def_inst /\
    (bt def_bb = bt b ==> at' = NONE \/ def_index < q)` suffices_by
    (disch_then (qx_choose_then `def_index` strip_assume_tac) >>
     mp_tac (Q.INST [`db` |-> `def_bb`, `h` |-> `0`, `p` |-> `def_index`, `at` |-> `at'`]
       mm_dload_available_image) >>
     impl_tac >- (simp[EL_CONS] >> conj_tac
       >- (Cases_on `f def_inst` >> gs[]) >>
       strip_tac >> qpat_x_assum `at = NONE /\ _ \/ _` strip_assume_tac >> gvs[]) >>
     simp[]) >>
  Cases_on `def_bb = b`
  >- (qpat_x_assum `def_bb = b ==> _` drule >>
      qpat_x_assum `at = NONE /\ _ \/ _` strip_assume_tac
      >- (fs[MEM_EL] >> metis_tac[]) >>
      simp[] >> strip_tac >>
      `j' = k` by
        (qspecl_then [`fn`,`b`,`j'`,`k`] mp_tac inst_ids_el_eq >>
         fs[wf_function_def] >> decide_tac) >>
      qexists `i` >> fs[] >> decide_tac) >>
  `bt def_bb <> bt b` by (strip_tac >> qpat_x_assum `bt def_bb = bt b ==> def_bb = b` drule >> simp[]) >>
  simp[] >> qpat_assum `MEM def_inst def_bb.bb_instructions`
    (mp_tac o REWRITE_RULE [MEM_EL]) >>
  disch_then (qx_choose_then `index_in_def_block` strip_assume_tac) >>
  qexists `index_in_def_block` >> simp[]
QED


Theorem mm_dload_reloaded_available[local]:
  wf_function fn /\ MEM b fn.fn_blocks /\ MEM db fn.fn_blocks /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn'.fn_blocks = MAP bt fn.fn_blocks /\ fn_dominates fn' = fn_dominates fn /\
  k < LENGTH db.bb_instructions /\
  f (EL k db.bb_instructions) = [copy;reload] /\ reload.inst_outputs = [out] /\
  fn_dominates fn db.bb_label b.bb_label /\
  (db = b ==> at = NONE \/
    k < q /\ q < LENGTH b.bb_instructions /\ j < LENGTH (f (EL q b.bb_instructions)) /\
    at = SOME (EL j (f (EL q b.bb_instructions)))) ==>
  def_available_at fn' (bt b) at out
Proof
  strip_tac >>
  `bt db = bt b ==> db = b` by
    (strip_tac >> irule same_label_same_block >>
     conj_tac >- (pop_assum (mp_tac o AP_TERM ``(\b:basic_block. b.bb_label)``) >> simp[]) >>
     qexists `fn` >> simp[]) >>
  mp_tac (Q.INST [`p` |-> `k`, `h` |-> `1`, `v` |-> `out`] mm_dload_available_image) >>
  simp[]
QED

Theorem mm_dload_phi_uses_image[local]:
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn'.fn_blocks = MAP bt fn.fn_blocks /\ fn_cfg_edge fn' = fn_cfg_edge fn /\
  phi_edge_uses_wf fn b i /\
  phi_well_formed j.inst_operands /\
  j.inst_operands = MAP (\op. if op = Var old then Var out else op) i.inst_operands /\
  (!pred v. MEM pred fn.fn_blocks /\ def_available_at fn pred NONE v ==>
    def_available_at fn' (bt pred) NONE (if v = old then out else v)) ==>
  phi_edge_uses_wf fn' (bt b) j
Proof
  strip_tac >>
  `phi_well_formed i.inst_operands` by fs[phi_edge_uses_wf_def] >>
  `phi_pairs j.inst_operands =
    MAP (\(lbl,v). (lbl,if v = old then out else v)) (phi_pairs i.inst_operands)` by
    simp[mm_dload_multi_phi_pairs] >>
  `MAP FST (phi_pairs j.inst_operands) = MAP FST (phi_pairs i.inst_operands)` by
    (simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp[pairTheory.FORALL_PROD]) >>
  fs[phi_edge_uses_wf_def] >>
  conj_tac
  >- (gen_tac >> first_x_assum (qspec_then `pred` (fn th => once_rewrite_tac[th])) >>
      simp[MEM_MAP, PULL_EXISTS, pairTheory.EXISTS_PROD]) >>
  simp[MEM_MAP, PULL_EXISTS, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  rename1 `MEM (lbl,v) (phi_pairs i.inst_operands)` >>
  qpat_assum `!pred v. MEM (pred,v) _ ==> _`
    (fn th => drule_then strip_assume_tac (Q.SPECL [`lbl`,`v`] th)) >>
  rename1 `def_available_at fn pred_bb NONE v` >>
  `def_available_at fn' (bt pred_bb) NONE (if v = old then out else v)` by metis_tac[] >>
  qexists `pred_bb` >> simp[] >> qexists `(lbl,v)` >> simp[] >>
  qpat_assum `bt = _` (fn th => pop_assum (mp_tac o REWRITE_RULE[th])) >> simp[]
QED

Theorem mm_dload_available_before[local]:
  wf_ssa fn /\ MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\
  i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands ==>
  def_available_at fn b (SOME i) v
Proof
  simp[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]
QED

Theorem mm_dload_multi_ssa[local]:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn' /\ ssa_form fn' /\
  MEM db fn.fn_blocks /\ p < LENGTH db.bb_instructions /\ k < LENGTH db.bb_instructions /\
  li = EL p db.bb_instructions /\ store = EL k db.bb_instructions /\ p < k /\
  li.inst_opcode = DLOAD /\ li.inst_operands = [src] /\ li.inst_outputs = [old] /\
  store.inst_opcode = MSTORE /\ store.inst_operands = [dst; Var old] /\ store.inst_outputs = [] /\
  src <> Var old /\ dst <> Var old /\
  (!a. a < k ==> ~MEM (Var old) (EL a db.bb_instructions).inst_operands) /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP bt fn.fn_blocks /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_dominates fn' = fn_dominates fn ==>
  wf_ssa fn'
Proof
  strip_tac >>
  qpat_x_assum `li = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `store = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `bt = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `f = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  qpat_x_assum `fn' = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  `MEM li db.bb_instructions /\ MEM store db.bb_instructions` by simp[Abbr `li`, Abbr `store`, EL_MEM] >>
  `MEM li (fn_insts fn) /\ MEM store (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `li.inst_id <> store.inst_id` by
    (irule mm_dload_distinct_opcode_ids >> simp[] >> qexists `fn` >> simp[]) >>
  `!d v. MEM d (fn_insts fn) /\ MEM v d.inst_outputs /\ v <> old ==>
     f d <> [] /\ MEM v (HD (f d)).inst_outputs` by
    (rpt gen_tac >> strip_tac >>
     `d.inst_id <> li.inst_id /\ d.inst_id <> store.inst_id` by
       (rpt strip_tac >> metis_tac[fn_insts_id_unique, wf_function_def, MEM]) >>
     simp[Abbr `f`, mm_dload_multi_inst_def]) >>
  qabbrev_tac `copy = mk_dloadbytes_inst (store with inst_id := id) src dst` >>
  qabbrev_tac `reload = store with <|inst_opcode := MLOAD; inst_operands := [dst]; inst_outputs := [out]|>` >>
  `f store = [copy;reload]` by simp[Abbr `copy`, Abbr `reload`, Abbr `f`, mm_dload_multi_inst_def] >>
  `reload.inst_outputs = [out]` by simp[Abbr `reload`] >>
  `fn'.fn_blocks = MAP bt fn.fn_blocks` by simp[Abbr `fn'`] >>
  simp[wf_ssa_def, def_dominates_uses_def, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM b fn.fn_blocks` >>
  rename1 `MEM new (bt b).bb_instructions` >>
  `MEM new (FLAT (MAP f b.bb_instructions))` by fs[Abbr `bt`] >>
  pop_assum (strip_assume_tac o MATCH_MP mm_dload_chunk_member) >>
  rename1 `new = EL j (f (EL q b.bb_instructions))` >>
  qabbrev_tac `i = EL q b.bb_instructions` >>
  `MEM i b.bb_instructions` by simp[Abbr `i`, EL_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  Cases_on `i = li`
  >- (`f i = [mk_nop_from li]` by simp[Abbr `f`, mm_dload_multi_inst_def] >>
      `j = 0` by fs[] >> fs[mk_nop_from_def]) >>
  Cases_on `i = store`
  >- (
    `b = db /\ q = k` by
      (mp_tac (Q.INST [`a` |-> `b`, `b` |-> `db`, `p` |-> `q`, `q` |-> `k`]
        mm_dload_instruction_position) >> simp[Abbr `i`, Abbr `store`]) >>
    `j = 0 \/ j = 1` by (gvs[Abbr `i`] >> decide_tac) >>
    `!v. MEM (Var v) new.inst_operands ==>
       v <> old /\ (MEM (Var v) li.inst_operands \/ MEM (Var v) store.inst_operands)` by
      (rpt strip_tac >>
       gvs[Abbr `i`, Abbr `copy`, Abbr `reload`, mk_dloadbytes_inst_def] >>
       metis_tac[]) >>
    `new.inst_opcode <> PHI` by
      gvs[Abbr `i`, Abbr `copy`, Abbr `reload`, mk_dloadbytes_inst_def] >>
    simp[] >> gen_tac >> strip_tac >>
    `v <> old /\ (MEM (Var v) li.inst_operands \/ MEM (Var v) store.inst_operands)` by simp[] >>
    `?r. r <= k /\ def_available_at fn b (SOME (EL r b.bb_instructions)) v` by
      (Cases_on `MEM (Var v) li.inst_operands`
       >- (`p <= k` by decide_tac >>
           qexists `p` >>
           mp_tac (Q.INST [`b` |-> `db`, `i` |-> `li`] mm_dload_available_before) >>
           simp[Abbr `li`] >> fs[]) >>
       qexists `k` >>
       mp_tac (Q.INST [`b` |-> `db`, `i` |-> `store`] mm_dload_available_before) >>
       simp[Abbr `store`] >> fs[]) >>
    mp_tac (Q.INST [`at` |-> `SOME (EL r b.bb_instructions)`, `at'` |-> `SOME new`,
                     `k` |-> `r`] mm_dload_available_retained) >>
    simp[Abbr `i`, Abbr `bt`] >> metis_tac[]) >>
  `i.inst_id <> li.inst_id /\ i.inst_id <> store.inst_id` by
    (rpt strip_tac >> metis_tac[fn_insts_id_unique, wf_function_def]) >>
  `f i = [i with inst_operands := MAP (\op. if op = Var old then Var out else op) i.inst_operands]` by
    simp[Abbr `f`, mm_dload_multi_inst_def] >>
  `j = 0` by fs[Abbr `i`] >>
  `new.inst_opcode = i.inst_opcode /\
   new.inst_operands = MAP (\op. if op = Var old then Var out else op) i.inst_operands` by
    fs[Abbr `i`] >>
  Cases_on `i.inst_opcode = PHI` >> simp[]
  >- (
    `phi_edge_uses_wf fn b i` by
      (fs[wf_ssa_def, def_dominates_uses_def] >>
       qpat_x_assum `!bb inst. _ ==> if _ then phi_edge_uses_wf _ _ _ else _`
         (mp_tac o Q.SPECL [`b`,`i`]) >> simp[]) >>
    `inst_wf new` by metis_tac[fn_inst_wf_def, MEM_MAP] >>
    `phi_well_formed new.inst_operands` by
      (qpat_x_assum `inst_wf new` (mp_tac o REWRITE_RULE [inst_wf_def]) >> simp[]) >>
    mp_tac (Q.INST [`j` |-> `new`] mm_dload_phi_uses_image) >> simp[Abbr `bt`] >>
    impl_tac >- (rpt gen_tac >> strip_tac >> rename1 `def_available_at fn prev NONE v` >>
      Cases_on `v = old`
      >- (`fn_dominates fn db.bb_label prev.bb_label` by
            (mp_tac (Q.INST [`b` |-> `prev`, `at` |-> `NONE`] mm_dload_old_dominates) >> fs[]) >>
          mp_tac (Q.INST [`b` |-> `prev`, `at` |-> `NONE`,
                          `bt` |-> `\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)`]
            mm_dload_reloaded_available) >> simp[Abbr `store`]) >>
      mp_tac (Q.INST [`b` |-> `prev`, `at` |-> `NONE`, `at'` |-> `NONE`,
                      `bt` |-> `\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)`]
        mm_dload_available_retained) >> simp[] >> metis_tac[]) >>
    simp[]) >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM op i.inst_operands` >>
  Cases_on `op = Var old` >> gvs[]
  >- (`mm_dload_ready fn db k b q` by
        (mp_tac mm_dload_multi_ready_use >> simp[Abbr `i`, Abbr `li`, Abbr `store`]) >>
      mp_tac (Q.INST [`j` |-> `0`, `at` |->
        `SOME (i with inst_operands := MAP (\op. if op = Var old then Var out else op) i.inst_operands)`]
        mm_dload_reloaded_available) >>
      fs[mm_dload_ready_def, Abbr `i`, Abbr `store`]) >>
  rename1 `MEM (Var v) i.inst_operands` >>
  `def_available_at fn b (SOME i) v` by (mp_tac mm_dload_available_before >> simp[]) >>
  mp_tac (Q.INST [`at` |-> `SOME i`, `j` |-> `0`, `k` |-> `q`, `at'` |->
    `SOME (i with inst_operands := MAP (\op. if op = Var old then Var out else op) i.inst_operands)`]
    mm_dload_available_retained) >>
  simp[Abbr `i`, Abbr `bt`] >> metis_tac[]
QED

Theorem mm_dload_fresh_fields[local]:
  fresh_inst_id supply = (id,mid) /\ fresh_ir_var mid = (out,supply') ==>
  id = supply.irs_next_inst /\ supply'.irs_next_inst = SUC id /\
  supply'.irs_used_inst_ids = id :: supply.irs_used_inst_ids /\
  ~MEM out supply.irs_used_vars /\ supply'.irs_used_vars = out :: supply.irs_used_vars /\
  supply'.irs_used_labels = supply.irs_used_labels
Proof
  strip_tac >> drule fresh_ir_var_contract >> gvs[fresh_inst_id_def]
QED

Theorem mm_dload_multi_inst_fields[local]:
  MEM j (mm_dload_multi_inst lid sid old src dst id out i) ==>
  (j.inst_id = i.inst_id \/ j.inst_id = id) /\
  (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs \/ v = out) /\
  (!op. MEM op j.inst_operands ==>
    MEM op i.inst_operands \/ op = src \/ op = dst \/ op = Lit 32w \/ op = Var out)
Proof
  simp[mm_dload_multi_inst_def] >> rpt IF_CASES_TAC >>
  simp[mk_nop_from_def, mk_dloadbytes_inst_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem mm_dload_supply_origins[local]:
  !i. MEM i (fn_insts fn) ==>
    MEM i.inst_id (fn_ir_inst_ids fn) /\
    (!x. MEM x i.inst_outputs \/ MEM (Var x) i.inst_operands ==> MEM x (fn_ir_vars fn)) /\
    (!x. MEM (Label x) i.inst_operands ==> MEM x (fn_ir_labels fn))
Proof
  rpt gen_tac >> strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  simp[fn_ir_inst_ids_def, block_ir_inst_ids_def, fn_ir_vars_def, block_ir_vars_def,
       fn_ir_labels_def, block_ir_labels_def, inst_ir_labels_def, inst_ir_vars_def,
       MEM_operand_ir_labels, MEM_FLAT, MEM_MAP, PULL_EXISTS, venomInstTheory.inst_uses_def,
       passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

Theorem mm_dload_multi_supply[local]:
  ir_supply_covers_fn supply fn /\ MEM li (fn_insts fn) /\ MEM store (fn_insts fn) /\
  li.inst_operands = [src] /\ store.inst_operands = [dst; Var old] /\
  f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
  bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
  fn' = fn with fn_blocks := MAP bt fn.fn_blocks /\
  fresh_inst_id supply = (id,mid) /\ fresh_ir_var mid = (out,supply') ==>
  ir_supply_covers_fn supply' fn'
Proof
  strip_tac >> drule_all_then strip_assume_tac mm_dload_fresh_fields >>
  qpat_x_assum `fn' = _` SUBST1_TAC >>
  fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
  assume_tac mm_dload_supply_origins >>
  `!i j. MEM i (fn_insts fn) /\ MEM j (f i) ==>
    (j.inst_id = i.inst_id \/ j.inst_id = id) /\
    (!v. MEM v j.inst_outputs ==> MEM v (fn_ir_vars fn) \/ v = out) /\
    (!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars fn) \/ v = out) /\
    (!l. MEM (Label l) j.inst_operands ==> MEM l (fn_ir_labels fn))` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `f = _` (fn th =>
       qpat_assum `MEM j (f i)` (strip_assume_tac o MATCH_MP mm_dload_multi_inst_fields o
         ONCE_REWRITE_RULE [th])) >>
     simp[] >> rpt strip_tac >>
     metis_tac[MEM, venomStateTheory.operand_distinct, venomStateTheory.operand_11]) >>
  simp[fn_ir_inst_ids_def, block_ir_inst_ids_def, fn_ir_vars_def, block_ir_vars_def,
       fn_ir_labels_def, block_ir_labels_def, inst_ir_labels_def, inst_ir_vars_def,
       MEM_operand_ir_labels, MEM_FLAT, MEM_MAP, PULL_EXISTS, venomInstTheory.inst_uses_def,
       passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[] >>
      rename1 `MEM i b.bb_instructions` >>
      `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
      qpat_assum `!i j. _ ==> _` (mp_tac o Q.SPECL [`i`,`inst`]) >>
      qpat_assum `!i. _ ==> MEM i.inst_id _ /\ _` (mp_tac o Q.SPEC `i`) >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >> gvs[] >>
      rename1 `MEM i b.bb_instructions` >>
      `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
      `i.inst_id < supply.irs_next_inst` by metis_tac[] >>
      `inst.inst_id = i.inst_id \/ inst.inst_id = supply.irs_next_inst` by metis_tac[] >>
      decide_tac)
  >- (rpt strip_tac >> gvs[] >>
      rename1 `MEM i b.bb_instructions` >>
      `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
      qpat_assum `!i j. _ ==> _` (mp_tac o Q.SPECL [`i`,`inst`]) >>
      simp[] >> metis_tac[])
  >>
  rpt strip_tac >> gvs[]
  >- (`MEM fn.fn_name (fn_ir_labels fn)` by simp[fn_ir_labels_def] >> simp[])
  >- (`MEM b.bb_label (fn_ir_labels fn)` by
        (simp[fn_ir_labels_def, block_ir_labels_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
         metis_tac[]) >> simp[]) >>
  rename1 `MEM i b.bb_instructions` >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  qpat_assum `!i j. _ ==> _` (mp_tac o Q.SPECL [`i`,`inst`]) >>
  simp[] >> metis_tac[]
QED

Theorem mm_dload_supply_context_initial[local]:
  wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn s fn ==>
  mm_supply_context s (fn_insts fn)
Proof
  `MAP (\i. i.inst_id) (fn_insts fn) = fn_ir_inst_ids fn` by
    (simp[fn_ir_inst_ids_def, venomInstTheory.fn_insts_def, fn_insts_blocks_map_id] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[block_ir_inst_ids_def]) >>
  strip_tac >>
  `fn_inst_ids_distinct fn /\ ssa_form fn` by metis_tac[wf_function_def, wf_ssa_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    (fs[fn_inst_ids_distinct_def, venomInstTheory.fn_insts_def, fn_insts_blocks_map_id] >> metis_tac[]) >>
  simp[mm_supply_context_def] >>
  metis_tac[ssa_form_def, ir_supply_covers_fn_def, mm_outputs_covered_fn]
QED

Theorem mm_dload_fresh_inputs[local]:
  ir_supply_covers_fn supply fn /\ ~MEM out supply.irs_used_vars ==>
  !i. MEM i (fn_insts fn) ==> ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands
Proof
  simp[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
  metis_tac[mm_dload_supply_origins]
QED

Theorem mm_dload_first_store[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ MEM db fn.fn_blocks /\
  li = EL p db.bb_instructions /\ p < LENGTH db.bb_instructions /\
  li.inst_operands = [src] /\ li.inst_outputs = [old] /\
  FIND (\i. MEM old (operand_vars i.inst_operands)) db.bb_instructions = SOME store /\
  dload_store_destination old store = SOME dst ==>
  ?k. k < LENGTH db.bb_instructions /\ store = EL k db.bb_instructions /\ p < k /\
      store.inst_opcode = MSTORE /\ store.inst_operands = [dst; Var old] /\
      store.inst_outputs = [] /\ dst <> Var old /\ src <> Var old /\
      (!a. a < k ==> ~MEM (Var old) (EL a db.bb_instructions).inst_operands)
Proof
  strip_tac >> drule mm_dload_find_first_use >> strip_tac >>
  qpat_x_assum `dload_store_destination _ _ = _` mp_tac >>
  simp[dload_store_destination_def, AllCaseEqs()] >> strip_tac >>
  `mm_dload_ready fn db p db k` by
    (mp_tac (Q.INST [`b` |-> `db`, `q` |-> `k`, `out` |-> `old`] mm_dload_ready_use) >> gvs[]) >>
  `p < k` by fs[mm_dload_ready_def] >>
  `MEM store db.bb_instructions` by metis_tac[EL_MEM] >>
  `inst_wf store` by metis_tac[fn_inst_wf_def, EVERY_MEM] >>
  `store.inst_outputs = []` by
    (qpat_x_assum `inst_wf store` mp_tac >> simp[inst_wf_def]) >>
  qexists `k` >> simp[] >>
  qpat_assum `!j. j < k ==> _` (mp_tac o Q.SPEC `p`) >> simp_tac bool_ss [ASSUME ``p < k``] >> metis_tac[MEM]
QED

Theorem mm_dload_identity_result[local]:
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv r r
Proof
  Cases_on `r` >> simp[lift_result_def, stateEquivProofsTheory.state_equiv_refl,
    execution_equiv_def, revert_equiv_def]
QED

Theorem mm_dload_single_cfg[local]:
  wf_function fn /\ MEM db fn.fn_blocks /\
  (!i. MEM i insts ==> MEM i db.bb_instructions) /\
  pairs = find_dload_pairs (dfg_build_function fn) insts /\
  fn' = fn with fn_blocks := MAP (transform_block_dload pairs) fn.fn_blocks ==>
  fn_labels fn' = fn_labels fn /\ all_reachable fn' = all_reachable fn
Proof
  strip_tac >>
  `!b. MEM b fn.fn_blocks ==> bb_succs (transform_block_dload pairs b) = bb_succs b` by
    (rpt strip_tac >> qpat_x_assum `pairs = _` SUBST1_TAC >>
     irule selected_dload_succs >> fs[wf_function_def, EVERY_MEM] >>
     qexists `db` >> simp[]) >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def, MEM_MAP, PULL_EXISTS, transform_block_dload_label] >>
     metis_tac[]) >>
  `fn_entry_label fn' = fn_entry_label fn` by simp[mm_dload_function_entry] >>
  simp[venomInstTheory.fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       transform_block_dload_label, cfgWfTheory.all_reachable_def, fn_reachable_def, MEM_MAP, PULL_EXISTS]
QED

Theorem mm_dload_multi_correct[local]:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn supply fn /\
  MEM db fn.fn_blocks /\ MEM li db.bb_instructions /\
  li.inst_opcode = DLOAD /\ li.inst_operands = [src] /\ li.inst_outputs = [old] /\
  FIND (\i. MEM old (operand_vars i.inst_operands)) db.bb_instructions = SOME store /\
  dload_store_destination old store = SOME dst /\
  fresh_inst_id supply = (id,mid) /\ fresh_ir_var mid = (out,supply') /\
  mm_supply_context supply' (fn_insts fn') /\
  fn' = fn with fn_blocks := MAP (\b. b with bb_instructions :=
    FLAT (MAP (mm_dload_multi_inst li.inst_id store.inst_id old src dst id out)
              b.bb_instructions)) fn.fn_blocks ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ ir_supply_covers_fn supply' fn' /\
  all_reachable fn' = all_reachable fn /\ fn_labels fn' = fn_labels fn /\
  fn_entry_label fn' = fn_entry_label fn /\
  (!fuel ctx eom s.
    fn_entry_state fn s /\ eom < dimword (:256) /\
    EVERY (\((p,d,key),g,i,t). p = [] ==> mm_mem_ok L eom ctx g i t)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
    EVERY (\((p,d,key),g,i,t). p = [] ==> mm_mem_ok L eom ctx g i t)
      (trace_function fuel ctx fn' s))
Proof
  strip_tac >>
  `?p. p < LENGTH db.bb_instructions /\ li = EL p db.bb_instructions` by metis_tac[MEM_EL] >>
  drule_all_then strip_assume_tac mm_dload_first_store >>
  `MEM li (fn_insts fn) /\ MEM store (fn_insts fn)` by
    metis_tac[MEM_fn_insts, FIND_MEM] >>
  `fn_inst_ids_distinct fn' /\ ssa_form fn'` by
    fs[mm_supply_context_def, ssa_form_def, fn_inst_ids_distinct_def, venomInstTheory.fn_insts_def,
       fn_insts_blocks_map_id] >>
  drule_all_then strip_assume_tac mm_dload_multi_function_wf >>
  drule_all_then strip_assume_tac mm_dload_fresh_fields >>
  `!i. MEM i (fn_insts fn) ==> ~MEM out i.inst_outputs /\ ~MEM (Var out) i.inst_operands` by
    (mp_tac mm_dload_fresh_inputs >> simp_tac bool_ss [ASSUME ``ir_supply_covers_fn supply fn``, ASSUME ``~MEM out supply.irs_used_vars``]) >>
  `old <> out` by metis_tac[MEM] >>
  qabbrev_tac `f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out` >>
  qabbrev_tac `bt = \b. b with bb_instructions := FLAT (MAP f b.bb_instructions)` >>
  `f = mm_dload_multi_inst li.inst_id store.inst_id old src dst id out /\
   bt = (\b. b with bb_instructions := FLAT (MAP f b.bb_instructions)) /\
   fn' = fn with fn_blocks := MAP bt fn.fn_blocks` by simp[Abbr `f`, Abbr `bt`] >>
  drule_all_then strip_assume_tac mm_dload_multi_cfg >>
  drule_all_then assume_tac mm_dload_multi_ssa >>
  drule_all_then assume_tac mm_dload_multi_supply >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  mp_tac mm_dload_multi_execution >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem mm_merge_dload_correct:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn supply fn /\
  index < LENGTH fn.fn_blocks /\ MEM li (EL index fn.fn_blocks).bb_instructions /\
  li.inst_opcode = DLOAD /\
  mm_merge_dload
    (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st))
    index (fn,supply) li.inst_id = (fn',supply') ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ ir_supply_covers_fn supply' fn' /\
  all_reachable fn' = all_reachable fn /\ fn_labels fn' = fn_labels fn /\
  fn_entry_label fn' = fn_entry_label fn /\
  (!fuel ctx eom s.
    fn_entry_state fn s /\ eom < dimword (:256) /\
    EVERY (\((p,d,key),g,i,t). p = [] ==> mm_mem_ok L eom ctx g i t)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
    EVERY (\((p,d,key),g,i,t). p = [] ==> mm_mem_ok L eom ctx g i t)
      (trace_function fuel ctx fn' s))
Proof
  strip_tac >>
  `MEM (EL index fn.fn_blocks) fn.fn_blocks` by simp[EL_MEM] >>
  `MEM li (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `mm_dfg_matches (dfg_build_function fn) (fn_insts fn)` by
    (irule mm_dfg_build_matches >> fs[wf_ssa_def, wf_function_def]) >>
  `dfg_get_inst_by_id (dfg_build_function fn) li.inst_id = SOME li` by fs[mm_dfg_matches_def] >>
  drule_all_then assume_tac mm_dload_supply_context_initial >>
  drule_all_then strip_assume_tac mm_merge_dload_supply_context >>
  gvs[Once mm_merge_dload_def] >>
  Cases_on `find_dload_mstore_pair (dfg_build_function fn) li`
  >- (gvs[] >>
      Cases_on `li.inst_operands` >> gvs[mm_dload_identity_result] >>
      rename1 `li.inst_operands = src::ops` >>
      Cases_on `ops` >> gvs[mm_dload_identity_result] >>
      Cases_on `li.inst_outputs` >> gvs[mm_dload_identity_result] >>
      rename1 `li.inst_outputs = old::outs` >>
      Cases_on `outs` >> gvs[mm_dload_identity_result] >>
      Cases_on `dfg_get_uses (dfg_build_function fn) old` >> gvs[mm_dload_identity_result] >>
      rename1 `dfg_get_uses _ old = first::uses` >>
      Cases_on `uses` >> gvs[mm_dload_identity_result] >>
      Cases_on `FIND (\i. MEM old (operand_vars i.inst_operands))
        (EL index fn.fn_blocks).bb_instructions` >> gvs[mm_dload_identity_result] >>
      rename1 `FIND _ _ = SOME store` >>
      Cases_on `dload_store_destination old store` >> gvs[mm_dload_identity_result] >>
      qpat_x_assum `_ = (fn',supply')` mp_tac >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
      strip_tac >>
      rename1 `dload_store_destination old store = SOME dst` >>
      rename1 `fresh_inst_id supply = (initial_id,mid)` >>
      Cases_on `fresh_ir_var mid` >>
      rename1 `fresh_ir_var mid = (out,final_supply)` >>
      `out = new_var /\ initial_id = id /\ final_supply = supply'` by
        (qpat_x_assum `(\(id,u). _) _ = _` mp_tac >> simp[]) >>
      mp_tac (Q.INST [`db` |-> `EL index fn.fn_blocks`, `mid` |-> `mid`,
        `out` |-> `new_var`] mm_dload_multi_correct) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      simp_tac bool_ss [NOT_EXISTS_THM] >> strip_tac >> metis_tac[]) >>
  rename1 `find_dload_mstore_pair _ _ = SOME dp` >> gvs[] >>
  `find_dload_pairs (dfg_build_function fn) [li] = [dp]` by simp[find_dload_pairs_def] >>
  mp_tac (Q.INST [`insts` |-> `[li]`, `bb` |-> `EL index fn.fn_blocks`,
    `pairs` |-> `[dp]`,
    `fn'` |-> `fn with fn_blocks := MAP (transform_block_dload [dp]) fn.fn_blocks`]
    mm_dload_single_visit_correct) >>
  mp_tac (Q.INST [`insts` |-> `[li]`, `db` |-> `EL index fn.fn_blocks`,
    `pairs` |-> `[dp]`,
    `fn'` |-> `fn with fn_blocks := MAP (transform_block_dload [dp]) fn.fn_blocks`]
    mm_dload_single_cfg) >>
  simp[] >> rpt strip_tac >> metis_tac[]
QED

Theorem mm_dload_visit_correct:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn supply fn /\
  all_reachable fn /\ index < LENGTH fn.fn_blocks /\
  MEM li (EL index fn.fn_blocks).bb_instructions /\ li.inst_opcode = DLOAD /\
  mm_merge_dload
    (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st))
    index (fn,supply) li.inst_id = (fn',supply') ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ ir_supply_covers_fn supply' fn' /\
  all_reachable fn' /\ fn_labels fn' = fn_labels fn /\ fn_entry_label fn' = fn_entry_label fn /\
  (!fuel ctx eom s.
    fn_entry_state fn s /\ eom < dimword (:256) /\
    EVERY (\((p,d,key),g,i,t). p = [] ==> mm_mem_ok L eom ctx g i t)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
    EVERY (\((p,d,key),g,i,t). p = [] ==> mm_mem_ok L eom ctx g i t)
      (trace_function fuel ctx fn' s))
Proof
  strip_tac >> drule_all_then strip_assume_tac mm_merge_dload_correct >>
  metis_tac[]
QED
