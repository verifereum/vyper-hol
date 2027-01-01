(* Execution histories, trace transport and paired-run facts. *)
Theory venomExecutionReplayProps
Ancestors
  dftGasFromListTraceDefs unitMemInv o1PassLift allocaRemapSSA gasEvents
  venomWf stateEquiv mmTraceProofs dftIndexedExec
  removeUnusedProofs analysisSimProofsBase venomFnInstsProofs venomInst
  venomExecSemantics venomExecProofs venomInstProofs venomInstProps
  venomWfProps stateFrame stateEquivProofs execEquivProofs
  instIdxIndep passSharedFrame contextCodegenRel contextCodegenRelProps o1ContractCfgNorm
  dfgCorrectnessProof mmTransformSupply mmTransform rich_list list
Libs
  wordsLib finite_mapLib stepInstBaseLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Theorem trace_step_every:
  reachability_closed Inv ctx ==>
  EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
    (trace_step [] d fuel ctx fn inst s)
Proof
  strip_tac >> drule (cj 1 mm_trace_root_inv) >>
  disch_then (qspecl_then [`[]`, `d`, `fuel`, `fn`, `inst`, `s`] mp_tac) >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]
QED

Theorem trace_visit_every:
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  (EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
     (trace_block [] d fuel ctx fn bb s) <=>
   P fn inst s /\
   EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
     (trace_step [] d fuel ctx fn inst s) /\
   (case step_inst fuel ctx inst s of
      OK u => is_terminator inst.inst_opcode \/
        EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
          (trace_block [] d fuel ctx fn bb
            (u with vs_inst_idx := SUC s.vs_inst_idx))
    | _ => T))
Proof
  strip_tac >> drule trace_block_visit >> disch_then (fn th => once_rewrite_tac[th]) >>
  simp[EVERY_APPEND] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[]
QED

Theorem trace_visit_root_every:
  reachability_closed Inv ctx /\
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  (EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
     (trace_block [] d fuel ctx fn bb s) <=>
   P fn inst s /\
   (case step_inst fuel ctx inst s of
      OK u => is_terminator inst.inst_opcode \/
        EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
          (trace_block [] d fuel ctx fn bb
            (u with vs_inst_idx := SUC s.vs_inst_idx))
    | _ => T))
Proof
  strip_tac >>
  `EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
     (trace_step [] d fuel ctx fn inst s)` by
    (irule trace_step_every >> metis_tac[]) >>
  drule trace_visit_every >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

Theorem trace_enter_every:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp ==>
  (EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
     (trace_blocks [] d (SUC fuel) ctx fn s) <=>
   EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
     (trace_block [] (SUC d) fuel ctx fn bb
       (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
   (case exec_block fuel ctx bb
       (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
      OK u => u.vs_halted \/
        EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
          (trace_blocks [] (SUC d) fuel ctx fn u)
    | _ => T))
Proof
  strip_tac >> drule_all trace_blocks_enter >> disch_then (fn th => once_rewrite_tac[th]) >>
  simp[EVERY_APPEND] >>
  Cases_on `exec_block fuel ctx bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> simp[] >>
  rename1 `OK u` >> Cases_on `u.vs_halted` >> simp[]
QED

Theorem trace_function_every:
  EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
    (trace_function fuel ctx fn s) <=>
  (case fn_entry_label fn of
     NONE => T
   | SOME lbl =>
     EVERY (\((p,d,id),f,i,t). p = [] ==> P f i t)
       (trace_blocks [] 0 fuel ctx fn
         (s with <|vs_current_bb := lbl; vs_inst_idx := 0|>)))
Proof
  Cases_on `fn_entry_label fn` >> simp[trace_function_def]
QED

Theorem alloca_memory_frame:
  i.inst_opcode = ALLOCA /\ step_inst fuel ctx i s = OK u ==>
  step_inst fuel ctx i (s with vs_memory := mem) = OK (u with vs_memory := mem)
Proof
  strip_tac >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke,
    venomExecSemanticsTheory.step_inst_base_opcode_eqs,
    venomExecSemanticsTheory.exec_alloca_def, AllCaseEqs()] >>
  gvs[venomStateTheory.update_var_def]
QED

Theorem state_non_ok:
  state_equiv excluded ((H n) with vs_inst_idx := pc) t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\
  ~(?u. step_inst fuel ctx i (H n) = OK u) ==>
  lift_result (\_ _. F) (execution_equiv excluded) revert_equiv
    (step_inst fuel ctx i (H n)) (step_inst fuel ctx i t)
Proof
  strip_tac >>
  `result_equiv excluded
    (step_inst fuel ctx i ((H n) with vs_inst_idx := pc))
    (step_inst fuel ctx i t)` by
    (irule removeUnusedProofsTheory.step_inst_result_equiv_full >> simp[]) >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (gvs[analysisSimProofsBaseTheory.invoke_step_inst_idx_OK_only] >>
      Cases_on `step_inst fuel ctx i (H n)` >>
      Cases_on `step_inst fuel ctx i t` >>
      gvs[result_equiv_def, lift_result_def, execution_equiv_def,
        revert_equiv_def, stateFrameTheory.execution_frame_def]) >>
  gvs[analysisSimProofsBaseTheory.step_inst_idx_indep] >>
  Cases_on `step_inst fuel ctx i (H n)` >>
  Cases_on `step_inst fuel ctx i t` >>
  gvs[instIdxIndepTheory.exec_result_map_def, result_equiv_def,
    lift_result_def, execution_equiv_def, revert_equiv_def,
    stateFrameTheory.execution_frame_def, venomStateTheory.lookup_var_def]
QED

Theorem source_stopping_history:
  !xs bb s h r.
  xs = DROP h bb.bb_instructions /\ h = s.vs_inst_idx /\
  h <= LENGTH bb.bb_instructions /\
  r = exec_block fuel ctx bb s /\ (~(?err. r = Error err) \/
   (?j. h <= j /\ j < LENGTH bb.bb_instructions /\
        is_terminator (EL j bb.bb_instructions).inst_opcode)) /\
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_block [] d fuel ctx fn bb s) ==>
  ?n H. h <= n /\ n < LENGTH bb.bb_instructions /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q bb.bb_instructions).inst_opcode /\
      ?u. step_inst fuel ctx (EL q bb.bb_instructions) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==>
      mm_mem_ok L eom ctx fn (EL q bb.bb_instructions) (H q)) /\
    (is_terminator (EL n bb.bb_instructions).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n bb.bb_instructions) (H n) = OK u)) /\
    r = dft_exec_suffix fuel ctx [EL n bb.bb_instructions] (H n)
Proof
  Induct_on `xs`
  >- (rpt strip_tac >>
      `exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [] s` by
        (irule dft_exec_suffix_boundary >> gvs[]) >>
      gvs[dft_exec_suffix_def, DROP_EQ_NIL] >> decide_tac) >>
  map_every qx_gen_tac [`i`,`bb`,`s`,`j`,`r`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `j < LENGTH bb.bb_instructions` by
    (qpat_x_assum `_::_ = DROP _ _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    (simp[venomInstTheory.get_instruction_def] >>
     qpat_x_assum `_::_ = DROP _ _` (mp_tac o AP_TERM ``EL 0:instruction list -> instruction``) >>
     simp[EL_DROP]) >>
  `EL j bb.bb_instructions = i` by gvs[venomInstTheory.get_instruction_def] >>
  `exec_block fuel ctx bb s = dft_exec_suffix fuel ctx (i::xs) s` by
    (irule dft_exec_suffix_boundary >> gvs[]) >>
  drule dftGasFromListTraceDefsTheory.trace_block_visit >>
  disch_then (fn th => qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [th])) >>
  simp[EVERY_APPEND] >> strip_tac >>
  Cases_on `is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i s = OK u)`
  >- (`r = dft_exec_suffix fuel ctx [i] s` by
        (qpat_x_assum `exec_block fuel ctx bb s = dft_exec_suffix _ _ _ _` mp_tac >>
         Cases_on `step_inst fuel ctx i s` >>
         simp[dft_exec_suffix_def] >> gvs[]) >>
      qexistsl [`j`,`\q. s`] >> simp[] >>
      simp[DECIDE ``(j:num) <= q /\ q <= j <=> q = j``] >>
      metis_tac[]) >>
  gvs[] >> rename1 `step_inst fuel ctx i s = OK u` >>
  `xs = DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    (qpat_x_assum `_::_ = DROP _ _`
      (mp_tac o AP_TERM ``DROP 1:instruction list -> instruction list``) >>
     simp[DROP_DROP,arithmeticTheory.ADD1]) >>
  `exec_block fuel ctx bb (u with vs_inst_idx := SUC s.vs_inst_idx) =
    dft_exec_suffix fuel ctx xs (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule dft_exec_suffix_boundary >> simp[]) >>
  `dft_exec_suffix fuel ctx (DROP s.vs_inst_idx bb.bb_instructions) s =
    exec_block fuel ctx bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_x_assum `_::_ = DROP _ _` (assume_tac o SYM) >>
     asm_rewrite_tac[dft_exec_suffix_def] >> simp[]) >>
  first_x_assum (qspecl_then [`bb`,`u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> (impl_tac >-
    (gvs[venomInstTheory.get_instruction_def] >>
     metis_tac[DECIDE ``a:num <= b /\ a <> b ==> SUC a <= b``])) >>
  strip_tac >>
  qexistsl [`n`,`\q. if q = s.vs_inst_idx then s else H q`] >>
  simp[] >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `q = s.vs_inst_idx` >>
  gvs[venomInstTheory.get_instruction_def] >>
  `SUC s.vs_inst_idx <= q` by decide_tac >>
  simp[] >> metis_tac[]
QED

Theorem source_history_label:
  (!q. h <= q /\ q < n ==>
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) ==>
  !q. h <= q /\ q <= n ==> (H q).vs_current_bb = (H h).vs_current_bb
Proof
  strip_tac >> Induct >> rpt strip_tac
  >- (`h = 0` by decide_tac >> gvs[]) >>
  Cases_on `SUC q = h` >- simp[] >>
  `h <= q /\ q < n` by decide_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >>
  simp[] >> metis_tac[]
QED

Theorem state_noninvoke_abort:
  state_equiv excluded
    ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel ctx i (H n) = Abort a u ==>
  ?v. step_inst fuel ctx i t = Abort a v /\ revert_equiv u v
Proof
  strip_tac >>
  `(!v. MEM (Var v) i.inst_operands ==> lookup_var v (H n) = lookup_var v t) /\
   (H n).vs_returndata = t.vs_returndata /\
   (H n).vs_labels = t.vs_labels /\
   ((H n).vs_outcomes = [] <=> t.vs_outcomes = []) /\
   (H n).vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    (gvs[state_equiv_def, execution_equiv_def, venomStateTheory.lookup_var_def] >>
     metis_tac[]) >>
  `step_inst_base i (H n) = Abort a u` by
    gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
  drule_all passSharedFrameTheory.step_inst_base_abort_input_equiv >> strip_tac >>
  qexists `s2'` >>
  conj_tac >- gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
  metis_tac[passSharedFrameTheory.step_inst_base_abort_returndata, revert_equiv_def]
QED

Theorem state_terminator_result:
  state_equiv excluded ((H n) with vs_inst_idx := pc) t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  is_terminator i.inst_opcode ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) revert_equiv
    (dft_exec_suffix fuel ctx [i] (H n)) (dft_exec_suffix fuel ctx [i] t)
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE` by
    (Cases_on `i.inst_opcode` >> gvs[venomInstTheory.is_terminator_def]) >>
  `result_equiv excluded
    (step_inst fuel ctx i ((H n) with vs_inst_idx := pc))
    (step_inst fuel ctx i t)` by
    (gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
     irule execEquivProofsTheory.step_inst_result_equiv >> simp[]) >>
  `instIdxIndep$exec_result_map (\u. u with vs_inst_idx := 0)
      (step_inst_base i ((H n) with vs_inst_idx := pc)) =
   instIdxIndep$exec_result_map (\u. u with vs_inst_idx := 0)
      (step_inst_base i (H n))` by
    simp[instIdxIndepTheory.terminator_step_inst_base_idx_norm0] >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
  Cases_on `step_inst_base i (H n)` >>
  Cases_on `step_inst_base i ((H n) with vs_inst_idx := pc)` >>
  gvs[instIdxIndepTheory.exec_result_map_def] >>
  Cases_on `step_inst_base i t` >>
  gvs[result_equiv_def, lift_result_def] >>
  gvs[instIdxIndepTheory.exec_result_map_def, result_equiv_def, lift_result_def,
    dft_exec_suffix_def, venomExecSemanticsTheory.step_inst_non_invoke,
    venomStateTheory.venom_state_component_equality, state_equiv_def,
    execution_equiv_def, revert_equiv_def, stateFrameTheory.execution_frame_def,
    venomStateTheory.lookup_var_def] >>
  IF_CASES_TAC >> gvs[lift_result_def, execution_equiv_def,
    stateFrameTheory.execution_frame_def, venomStateTheory.lookup_var_def]
QED

Theorem payload_history_fields:
  !n h H is fuel ctx.
  (!q. h <= q /\ q < h+n ==>
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) ==>
  (H (h+n)).vs_call_ctx = (H h).vs_call_ctx /\
  (H (h+n)).vs_data_section = (H h).vs_data_section
Proof
  Induct_on `n` >- simp[] >> rpt gen_tac >> strip_tac >>
  `(H (h+n)).vs_call_ctx = (H h).vs_call_ctx /\
   (H (h+n)).vs_data_section = (H h).vs_data_section` by
    (first_x_assum irule >> qexistsl [`ctx`,`fuel`,`is`] >>
     qx_gen_tac `q` >> strip_tac >>
     `q < h + SUC n` by decide_tac >> metis_tac[]) >>
  `~is_terminator (EL (h+n) is).inst_opcode /\
   ?u. step_inst fuel ctx (EL (h+n) is) (H (h+n)) = OK u /\
    H (SUC (h+n)) = u with vs_inst_idx := SUC (h+n)` by
    (first_x_assum irule >> simp[]) >>
  `u.vs_call_ctx = (H (h+n)).vs_call_ctx /\
   u.vs_data_section = (H (h+n)).vs_data_section` by
    metis_tac[venomInstProofsTheory.step_preserves_call_ctx,
      venomInstProofsTheory.step_preserves_data_section] >>
  simp[arithmeticTheory.ADD_CLAUSES]
QED

Theorem run_block_pair:
  ~(?err. run_block fuel ctx bb s = Error err) /\
  (!sp. eval_phis s bb.bb_instructions = OK sp ==>
    ?tp. eval_phis t bb'.bb_instructions = OK tp /\
      lift_result R Rt Ra
        (exec_block fuel ctx bb
          (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
        (exec_block fuel ctx bb'
          (tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)) /\
      EVERY P (trace_block [] d fuel ctx fn' bb'
        (tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions))) ==>
  lift_result R Rt Ra (run_block fuel ctx bb s) (run_block fuel ctx bb' t) /\
  EVERY P (case eval_phis t bb'.bb_instructions of
    OK tp => trace_block [] d fuel ctx fn' bb'
      (tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
  | _ => [])
Proof
  strip_tac >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac
    venomExecSemanticsTheory.eval_phis_ok_or_error_defs
  >- (qpat_x_assum `!sp. _` drule >> strip_tac >>
      simp[venomExecSemanticsTheory.run_block_def]) >>
  gvs[venomExecSemanticsTheory.run_block_def]
QED

Theorem trace_blocks_run_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  trace_blocks [] d (SUC fuel) ctx fn s =
    (case eval_phis s bb.bb_instructions of
       OK sp => trace_block [] (SUC d) fuel ctx fn bb
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)
     | _ => []) ++
    (case run_block fuel ctx bb s of
       OK u => if u.vs_halted then []
               else trace_blocks [] (SUC d) fuel ctx fn u
     | _ => [])
Proof
  strip_tac >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    venomExecSemanticsTheory.eval_phis_ok_or_error_defs >>
  simp[Once trace_defs, venomExecSemanticsTheory.run_block_def]
QED

Theorem blocks_pair:
  (!s t. R s t ==> s.vs_halted = t.vs_halted /\ Rt s t) /\
  (~G ==> !s t. R s t ==>
    lookup_block s.vs_current_bb fn.fn_blocks = NONE ==>
    lookup_block t.vs_current_bb fn'.fn_blocks = NONE) /\
  (!fuel d s t bb.
    R s t /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY Q (trace_blocks [] d (SUC fuel) ctx fn s) /\
    (G ==> ~(?err. run_block fuel ctx bb s = Error err)) ==>
    ?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      lift_result R Rt Ra (run_block fuel ctx bb s) (run_block fuel ctx bb' t) /\
      EVERY P (case eval_phis t bb'.bb_instructions of
        OK tp => trace_block [] (SUC d) fuel ctx fn' bb'
          (tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
      | _ => [])) ==>
  !fuel d s t.
    R s t /\ EVERY Q (trace_blocks [] d fuel ctx fn s) /\
    (G ==> ~(?err. run_blocks fuel ctx fn s = Error err)) ==>
    lift_result R Rt Ra (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn' t) /\
    EVERY P (trace_blocks [] d fuel ctx fn' t)
Proof
  strip_tac >> Induct_on `fuel`
  >- simp[venomExecSemanticsTheory.run_blocks_def, lift_result_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (Cases_on `G` >> gvs[venomExecSemanticsTheory.run_blocks_unfold] >>
      `lookup_block t.vs_current_bb fn'.fn_blocks = NONE` by metis_tac[] >>
      simp[venomExecSemanticsTheory.run_blocks_unfold, lift_result_def, Once trace_defs]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `G ==> ~(?err. run_block fuel ctx bb s = Error err)` by
    (strip_tac >> Cases_on `run_block fuel ctx bb s` >>
     gvs[venomExecSemanticsTheory.run_blocks_unfold]) >>
  qpat_x_assum `!fuel d s t bb. _`
    (qspecl_then [`fuel`,`d`,`s`,`t`,`bb`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `trace_blocks [] d (SUC fuel) ctx fn s =
    (case eval_phis s bb.bb_instructions of
       OK sp => trace_block [] (SUC d) fuel ctx fn bb
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)
     | _ => []) ++
    (case run_block fuel ctx bb s of
       OK u => if u.vs_halted then []
               else trace_blocks [] (SUC d) fuel ctx fn u
     | _ => [])` by
    (irule trace_blocks_run_block >> simp[]) >>
  `trace_blocks [] d (SUC fuel) ctx fn' t =
    (case eval_phis t bb'.bb_instructions of
       OK tp => trace_block [] (SUC d) fuel ctx fn' bb'
         (tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
     | _ => []) ++
    (case run_block fuel ctx bb' t of
       OK u => if u.vs_halted then []
               else trace_blocks [] (SUC d) fuel ctx fn' u
     | _ => [])` by
    (irule trace_blocks_run_block >> simp[]) >>
  Cases_on `run_block fuel ctx bb s` >>
  Cases_on `run_block fuel ctx bb' t` >>
  gvs[lift_result_def, EVERY_APPEND,
    venomExecSemanticsTheory.run_blocks_unfold] >>
  qpat_x_assum `!s t. R s t ==> _`
    (qspecl_then [`v`,`v'`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  Cases_on `v.vs_halted` >> gvs[lift_result_def] >>
  qpat_x_assum `!d s t. _` (qspecl_then [`SUC d`,`v`,`v'`] mp_tac) >>
  simp[]
QED

Theorem function_pair:
  fn_entry_label fn' = fn_entry_label fn /\
  (!fuel d s t. R s t /\
    EVERY Q (trace_blocks [] d fuel ctx fn s) /\
    (G ==> ~(?err. run_blocks fuel ctx fn s = Error err)) ==>
    lift_result R Rt Ra (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn' t) /\
    EVERY P (trace_blocks [] d fuel ctx fn' t)) /\
  (!s t lbl. R0 s t /\ fn_entry_label fn = SOME lbl ==> R
    (s with <|vs_current_bb := lbl; vs_inst_idx := 0|>)
    (t with <|vs_current_bb := lbl; vs_inst_idx := 0|>)) ==>
  !fuel s t. R0 s t /\ EVERY Q (trace_function fuel ctx fn s) /\
    (G ==> ~(?err. run_function fuel ctx fn s = Error err)) ==>
    lift_result R Rt Ra (run_function fuel ctx fn s) (run_function fuel ctx fn' t) /\
    EVERY P (trace_function fuel ctx fn' t)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fn_entry_label fn` >>
  gvs[venomExecSemanticsTheory.run_function_def, trace_function_def, lift_result_def] >>
  qpat_x_assum `!fuel d s t. _`
    (qspecl_then [`fuel`,`0`,
      `s with <|vs_current_bb := x; vs_inst_idx := 0|>`,
      `t with <|vs_current_bb := x; vs_inst_idx := 0|>`] mp_tac) >>
  impl_tac >- metis_tac[] >> simp[]
QED

Theorem cds_step_value:
  fn_inst_wf fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  dfg_get_def (dfg_build_function fn) v = SOME producer /\
  producer.inst_opcode = CALLDATASIZE /\
  (!w. lookup_var v s = SOME w ==>
       w = n2w (LENGTH s.vs_call_ctx.cc_calldata)) /\
  step_inst fuel ctx inst s = OK t ==>
  !w. lookup_var v t = SOME w ==>
      w = n2w (LENGTH t.vs_call_ctx.cc_calldata)
Proof
  strip_tac >>
  `t.vs_call_ctx = s.vs_call_ctx` by
    (reverse (Cases_on `is_terminator inst.inst_opcode`)
     >- metis_tac[venomInstPropsTheory.step_preserves_call_ctx] >>
     qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[Once venomExecSemanticsTheory.step_inst_def] >>
     Cases_on `inst.inst_opcode` >> fs[venomInstTheory.is_terminator_def] >>
     asm_simp_tac (srw_ss()) [venomExecSemanticsTheory.step_inst_base_opcode_eqs] >>
     simp[AllCaseEqs(), venomStateTheory.jump_to_def] >>
     rpt strip_tac >> gvs[] >> pairarg_tac >> gvs[]) >>
  `MEM producer (fn_insts fn) /\ MEM v producer.inst_outputs` by
    metis_tac[dfgCorrectnessProofTheory.dfg_build_function_correct_proof] >>
  Cases_on `MEM v inst.inst_outputs`
  >- (`inst = producer` by
        metis_tac[allocaRemapSSATheory.ssa_unique_output] >>
      `inst_wf producer` by
        (gvs[fn_inst_wf_def, venomInstTheory.fn_insts_def,
             venomWfPropsTheory.fn_insts_blocks_flat,
             MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
      gvs[inst_wf_def] >>
      qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
      simp[venomExecSemanticsTheory.step_inst_def, venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomExecSemanticsTheory.exec_read0_def,
           AllCaseEqs()] >>
      rpt strip_tac >> gvs[venomStateTheory.lookup_var_def, venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `lookup_var v t = lookup_var v s` by
    (Cases_on `is_terminator inst.inst_opcode`
     >- metis_tac[venomExecProofsTheory.step_terminator_preserves_vars] >>
     metis_tac[venomInstPropsTheory.step_preserves_non_output_vars]) >>
  metis_tac[]
QED

Theorem cds_enter_lookup:
  ssa_form fn /\
  dfg_get_def (dfg_build_function fn) v = SOME producer /\
  producer.inst_opcode = CALLDATASIZE /\ enters_block fn s t ==>
  lookup_var v t = lookup_var v s
Proof
  strip_tac >>
  `MEM producer (fn_insts fn) /\ MEM v producer.inst_outputs` by
    metis_tac[dfgCorrectnessProofTheory.dfg_build_function_correct_proof] >>
  fs[contextCodegenRelTheory.enters_block_def] >>
  `MEM bb fn.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `!inst. MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
          ~MEM v inst.inst_outputs` by
    (rpt strip_tac >>
     `MEM inst (fn_insts fn)` by
       (irule venomFnInstsProofsTheory.MEM_fn_insts >> metis_tac[]) >>
     `inst = producer` by
       metis_tac[allocaRemapSSATheory.ssa_unique_output] >> gvs[]) >>
  `FLOOKUP s_phi.vs_vars v = FLOOKUP s.vs_vars v` by
    metis_tac[venomExecProofsTheory.eval_phis_flookup_not_phi_output] >>
  gvs[venomStateTheory.lookup_var_def]
QED

Theorem cds_entry:
  s.vs_vars = FEMPTY /\ s.vs_call_ctx.cc_calldata = cd ==>
  fn_entry_inv
    (\ctx f i t. t.vs_call_ctx.cc_calldata = cd /\
      (fn_inst_wf f /\ ssa_form f ==>
       !v producer w.
         dfg_get_def (dfg_build_function f) v = SOME producer /\
         producer.inst_opcode = CALLDATASIZE /\
         lookup_var v t = SOME w ==> w = n2w (LENGTH cd))) ctx fn s
Proof
  rewrite_tac[contextCodegenRelTheory.fn_entry_inv_def] >> BETA_TAC >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `s1.vs_call_ctx = s.vs_call_ctx` by
    (fs[contextCodegenRelTheory.enters_block_def] >>
     drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  `lookup_var v s1 = lookup_var v s` by
    metis_tac[cds_enter_lookup] >>
  gvs[venomStateTheory.lookup_var_def]
QED

Theorem cds_closed:
  reachability_closed
    (\ctx f i t. t.vs_call_ctx.cc_calldata = cd /\
      (fn_inst_wf f /\ ssa_form f ==>
       !v producer w.
         dfg_get_def (dfg_build_function f) v = SOME producer /\
         producer.inst_opcode = CALLDATASIZE /\
         lookup_var v t = SOME w ==> w = n2w (LENGTH cd))) ctx
Proof
  rewrite_tac[contextCodegenRelTheory.reachability_closed_def] >> BETA_TAC >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `s'.vs_call_ctx = s.vs_call_ctx` by
        metis_tac[venomInstPropsTheory.step_preserves_call_ctx] >>
      simp[] >> rpt strip_tac >>
      `MEM inst (fn_insts fn)` by
        (gvs[contextCodegenRelTheory.active_inst_def] >>
         irule venomFnInstsProofsTheory.MEM_fn_insts >> metis_tac[EL_MEM]) >>
      `!w. lookup_var v s = SOME w ==>
           w = n2w (LENGTH s.vs_call_ctx.cc_calldata)` by metis_tac[] >>
      `lookup_var v s' = SOME w` by
        fs[venomStateTheory.lookup_var_def] >>
      `w = n2w (LENGTH s'.vs_call_ctx.cc_calldata)` by
        metis_tac[cds_step_value] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      `s'.vs_call_ctx = s.vs_call_ctx` by
        (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
         simp[Once venomExecSemanticsTheory.step_inst_def] >>
         Cases_on `inst.inst_opcode` >> fs[venomInstTheory.is_terminator_def] >>
         asm_simp_tac (srw_ss()) [venomExecSemanticsTheory.step_inst_base_opcode_eqs] >>
         simp[AllCaseEqs(), venomStateTheory.jump_to_def] >>
         rpt strip_tac >> gvs[] >> pairarg_tac >> gvs[]) >>
      `s1.vs_call_ctx = s'.vs_call_ctx` by
        (fs[contextCodegenRelTheory.enters_block_def] >>
         drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
         disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
      simp[] >> rpt strip_tac >>
      `lookup_var v s1 = lookup_var v s'` by
        metis_tac[cds_enter_lookup] >>
      `lookup_var v s' = lookup_var v s` by
        metis_tac[venomExecProofsTheory.step_terminator_preserves_vars] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> irule cds_entry >>
  gvs[venomExecSemanticsTheory.setup_callee_def, AllCaseEqs()]
QED

Theorem cds_trace:
  fn_entry_state fn s /\
  MEM (([],d,id),f,i,t) (trace_function fuel ctx fn s) ==>
  f = fn /\
  t.vs_call_ctx.cc_calldata = s.vs_call_ctx.cc_calldata /\
  (fn_inst_wf f /\ ssa_form f ==>
   !v producer w.
     dfg_get_def (dfg_build_function f) v = SOME producer /\
     producer.inst_opcode = CALLDATASIZE /\ lookup_var v t = SOME w ==>
     w = n2w (LENGTH t.vs_call_ctx.cc_calldata))
Proof
  strip_tac >>
  qabbrev_tac `Inv = \(ctx:venom_context) f (i:instruction) t.
    t.vs_call_ctx.cc_calldata = s.vs_call_ctx.cc_calldata /\
    (fn_inst_wf f /\ ssa_form f ==>
     !v producer w.
       dfg_get_def (dfg_build_function f) v = SOME producer /\
       producer.inst_opcode = CALLDATASIZE /\
       lookup_var v t = SOME w ==>
       w = n2w (LENGTH s.vs_call_ctx.cc_calldata))` >>
  `reachability_closed Inv ctx` by
    simp[Abbr `Inv`, cds_closed] >>
  `fn_entry_inv Inv ctx fn s` by
    (simp[Abbr `Inv`] >> irule cds_entry >>
     fs[fn_entry_state_def]) >>
  `trace_function fuel ctx fn s = trace_blocks [] 0 fuel ctx fn s` by
    (gvs[fn_entry_state_def, trace_function_def] >>
     AP_TERM_TAC >> simp[venomStateTheory.venom_state_component_equality]) >>
  qspecl_then [`[]`,`0`,`fuel`,`ctx`,`fn`,`s`] mp_tac
    (cj 3 mmTraceProofsTheory.mm_trace_root_inv) >>
  simp[] >> simp[EVERY_MEM, pairTheory.FORALL_PROD] >>
  strip_tac >> `f = fn /\ Inv ctx fn i t` by metis_tac[] >>
  gvs[Abbr `Inv`] >> metis_tac[]
QED

Theorem cds_history_value:
  fn_inst_wf fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  is = bb.bb_instructions /\ h <= n /\ n < LENGTH is /\
  (!q. h <= q /\ q < n ==>
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!v producer w.
    dfg_get_def (dfg_build_function fn) v = SOME producer /\
    producer.inst_opcode = CALLDATASIZE /\ lookup_var v (H h) = SOME w ==>
    w = n2w (LENGTH (H h).vs_call_ctx.cc_calldata)) ==>
  !j. h <= j /\ j <= n ==>
    (H j).vs_call_ctx.cc_calldata = (H h).vs_call_ctx.cc_calldata /\
    (!v producer w.
      dfg_get_def (dfg_build_function fn) v = SOME producer /\
      producer.inst_opcode = CALLDATASIZE /\ lookup_var v (H j) = SOME w ==>
      w = n2w (LENGTH (H j).vs_call_ctx.cc_calldata))
Proof
  strip_tac >> Induct_on `j`
  >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  strip_tac >> Cases_on `SUC j = h` >- (gvs[] >> metis_tac[]) >>
  `h <= j /\ j < n /\ j <= n` by decide_tac >>
  `(H j).vs_call_ctx.cc_calldata = (H h).vs_call_ctx.cc_calldata /\
   (!v producer w.
     dfg_get_def (dfg_build_function fn) v = SOME producer /\
     producer.inst_opcode = CALLDATASIZE /\ lookup_var v (H j) = SOME w ==>
     w = n2w (LENGTH (H j).vs_call_ctx.cc_calldata))` by metis_tac[] >>
  `?u. step_inst fuel ctx (EL j is) (H j) = OK u /\
       H (SUC j) = u with vs_inst_idx := SUC j` by metis_tac[] >>
  `u.vs_call_ctx = (H j).vs_call_ctx` by
    (reverse (Cases_on `is_terminator (EL j is).inst_opcode`)
     >- metis_tac[venomInstPropsTheory.step_preserves_call_ctx] >>
     qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     qpat_x_assum `is_terminator _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `(EL j is).inst_opcode` >>
     simp[venomInstTheory.is_terminator_def,
          Once venomExecSemanticsTheory.step_inst_def] >>
     asm_simp_tac (srw_ss()) [venomExecSemanticsTheory.step_inst_base_opcode_eqs] >>
     simp[AllCaseEqs(), venomStateTheory.jump_to_def] >>
     rpt strip_tac >> gvs[] >> pairarg_tac >> gvs[]) >>
  `j < LENGTH is` by decide_tac >>
  `MEM (EL j is) (fn_insts fn)` by
    (irule venomFnInstsProofsTheory.MEM_fn_insts >>
     qexists_tac `bb` >> metis_tac[EL_MEM]) >>
  simp[] >> rpt strip_tac >>
  `!w. lookup_var v (H j) = SOME w ==>
       w = n2w (LENGTH (H j).vs_call_ctx.cc_calldata)` by metis_tac[] >>
  `lookup_var v u = SOME w` by
    fs[venomStateTheory.lookup_var_def] >>
  `w = n2w (LENGTH u.vs_call_ctx.cc_calldata)` by
    metis_tac[cds_step_value] >> metis_tac[]
QED

Theorem function_forget_vars:
  lift_result R (execution_equiv excluded) revert_equiv
    (run_function fuel ctx fn s) (run_function fuel ctx fn' t) ==>
  lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
    (run_function fuel ctx fn s) (run_function fuel ctx fn' t)
Proof
  `!u. run_function fuel ctx fn s <> OK u` by
    (Cases_on `fn_entry_label fn` >>
     simp[venomExecSemanticsTheory.run_function_def,
       o1PassLiftTheory.run_blocks_not_OK]) >>
  Cases_on `run_function fuel ctx fn s` >>
  Cases_on `run_function fuel ctx fn' t` >>
  gvs[lift_result_def] >>
  metis_tac[stateEquivProofsTheory.execution_equiv_subset, pred_setTheory.SUBSET_UNIV]
QED

Theorem eval_phis_idx:
  !insts s n.
    eval_phis (s with vs_inst_idx := n) insts =
    instIdxIndep$exec_result_map (\u. u with vs_inst_idx := n)
      (eval_phis s insts)
Proof
  Induct >> rpt gen_tac >>
  simp[venomExecSemanticsTheory.eval_phis_def,
       instIdxIndepTheory.exec_result_map_def] >>
  `eval_one_phi (s with vs_inst_idx := n) h = eval_one_phi s h` by
    simp[venomExecSemanticsTheory.eval_one_phi_def,
         instIdxIndepTheory.eval_op_inst_idx] >>
  simp[] >> Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `eval_one_phi s h` >> simp[instIdxIndepTheory.exec_result_map_def] >>
  PairCases_on `x` >> simp[] >>
  Cases_on `eval_phis s insts` >>
  simp[instIdxIndepTheory.exec_result_map_def, venomStateTheory.update_var_def]
QED

Theorem phi_entry_pair:
  state_equiv excluded (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  EVERY (\inst. inst.inst_opcode = PHI ==>
    !v. MEM (Var v) inst.inst_operands ==> v NOTIN excluded) insts /\
  eval_phis s insts = OK sp ==>
  ?tp. eval_phis t insts = OK tp /\
    state_equiv excluded (sp with vs_inst_idx := h) (tp with vs_inst_idx := h)
Proof
  strip_tac >>
  `eval_phis (s with vs_inst_idx := 0) insts = OK (sp with vs_inst_idx := 0)` by
    simp[eval_phis_idx, instIdxIndepTheory.exec_result_map_def] >>
  `?u. eval_phis (t with vs_inst_idx := 0) insts = OK u /\
       state_equiv excluded (sp with vs_inst_idx := 0) u` by
    metis_tac[venomExecProofsTheory.eval_phis_state_equiv] >>
  qspecl_then [`t`,`insts`] strip_assume_tac
    venomExecSemanticsTheory.eval_phis_ok_or_error_defs
  >- (rename1 `eval_phis t insts = OK tp` >>
      qexists_tac `tp` >> simp[] >>
      `u = tp with vs_inst_idx := 0` by
        fs[eval_phis_idx, instIdxIndepTheory.exec_result_map_def] >>
      gvs[state_equiv_def, execution_equiv_def,
          stateFrameTheory.execution_frame_def, venomStateTheory.lookup_var_def]) >>
  gvs[eval_phis_idx, instIdxIndepTheory.exec_result_map_def]
QED

Theorem same_block_static:
  state_equiv excluded s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN excluded) /\
  static_mem_ok eom ctx fn inst s ==>
  static_mem_ok eom ctx fn' inst t
Proof
  strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx /\
   s.vs_call_entry_fmp = t.vs_call_entry_fmp` by
    fs[state_equiv_def, execution_equiv_def,
       stateFrameTheory.execution_frame_def] >>
  `inst_mem_ranges inst s = inst_mem_ranges inst t` by
    (irule o1ContractCfgNormTheory.supply_inst_mem_ranges_cong >> simp[] >>
     rpt strip_tac >> Cases_on `op` >>
     gvs[venomStateTheory.eval_operand_def, state_equiv_def,
         execution_equiv_def] >> metis_tac[]) >>
  `in_revert_forward fn s <=> in_revert_forward fn' t` by
    (gvs[contextCodegenRelTheory.in_revert_forward_def] >> metis_tac[]) >>
  gvs[mmTraceProofsTheory.mm_static_mem_ok_def]
QED

Theorem same_block_exec_result:
  !fuel ctx excluded bb s t.
    state_equiv excluded s t /\
    (!inst. MEM inst bb.bb_instructions ==>
      !v. MEM (Var v) inst.inst_operands ==> v NOTIN excluded) ==>
    result_equiv excluded (exec_block fuel ctx bb s) (exec_block fuel ctx bb t)
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  MAP_EVERY qid_spec_tac [`t`,`s`,`bb`,`ctx`,`fuel`] >>
  ho_match_mp_tac (cj 2 venomExecSemanticsTheory.run_defs_ind) >>
  qexists_tac `\fuel ctx inst s. T` >>
  qexists_tac `\fuel ctx fn s. T` >> rw[] >>
  simp[Once venomExecSemanticsTheory.exec_block_def] >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [venomExecSemanticsTheory.exec_block_def])) >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    fs[state_equiv_def, execution_equiv_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  gvs[result_equiv_def, revert_equiv_def] >>
  rename1 `get_instruction bb _ = SOME inst` >>
  `!v. MEM (Var v) inst.inst_operands ==> v NOTIN excluded` by
    (gvs[venomInstTheory.get_instruction_def] >> metis_tac[EL_MEM]) >>
  `result_equiv excluded (step_inst fuel ctx inst s) (step_inst fuel ctx inst t)` by
    (Cases_on `is_terminator inst.inst_opcode`
     >- (`inst.inst_opcode <> INVOKE` by
           (Cases_on `inst.inst_opcode` >> gvs[venomInstTheory.is_terminator_def]) >>
         simp[venomExecSemanticsTheory.step_inst_non_invoke] >>
         irule execEquivProofsTheory.step_inst_result_equiv >> metis_tac[]) >>
     irule removeUnusedProofsTheory.step_inst_result_equiv_full >> metis_tac[]) >>
  Cases_on `step_inst fuel ctx inst s` >> Cases_on `step_inst fuel ctx inst t` >>
  gvs[result_equiv_def, revert_equiv_def] >>
  rename1 `step_inst fuel ctx inst s = OK u` >>
  rename1 `step_inst fuel ctx inst t = OK v` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[]
  >- (`u.vs_halted = v.vs_halted` by fs[state_equiv_def, execution_equiv_def] >>
      Cases_on `u.vs_halted` >> gvs[result_equiv_def, revert_equiv_def] >>
      fs[state_equiv_def]) >>
  first_x_assum irule >> simp[] >>
  fs[state_equiv_def, execution_equiv_def] >>
  simp[venomStateTheory.lookup_var_def] >> metis_tac[venomStateTheory.lookup_var_def]
QED

Theorem same_block_trace:
  !s t.
    state_equiv excluded s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    (!inst v. MEM inst bb.bb_instructions /\
       MEM (Var v) inst.inst_operands ==> v NOTIN excluded) /\
    (!inst. MEM inst bb.bb_instructions /\ mm_zero_write fn inst ==>
       mm_zero_write fn' inst) /\
    EVERY (\((p,d',id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_block [] d fuel ctx fn bb s) ==>
    EVERY (\((p,d',id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
      (trace_block [] d fuel ctx fn' bb t)
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_equiv_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (`get_instruction bb t.vs_inst_idx = NONE` by metis_tac[] >>
      PURE_ONCE_REWRITE_TAC [cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
      asm_rewrite_tac[] >>
      simp[optionTheory.option_case_def, listTheory.EVERY_DEF]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `MEM inst bb.bb_instructions` by
    (gvs[venomInstTheory.get_instruction_def] >> simp[EL_MEM]) >>
  `!v. MEM (Var v) inst.inst_operands ==> v NOTIN excluded` by
    metis_tac[] >>
  `reachability_closed (\ctx fn inst s. T) ctx` by
    simp[contextCodegenRelTheory.reachability_closed_def,
         contextCodegenRelTheory.fn_entry_inv_def] >>
  drule_all trace_visit_root_every >>
  disch_then (fn th => qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [th])) >>
  strip_tac >>
  `get_instruction bb t.vs_inst_idx = SOME inst` by metis_tac[] >>
  drule_all (Q.INST [`s` |-> `t`, `fn` |-> `fn'`] trace_visit_root_every) >>
  disch_then (fn th => rewrite_tac[th]) >> conj_tac
  >- (irule mm_mem_ok_transport >>
      qexistsl [`fn`, `inst`, `s`] >>
      `t.vs_current_bb = s.vs_current_bb` by
        fs[state_equiv_def, execution_equiv_def] >>
      simp[] >> metis_tac[same_block_static]) >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (Cases_on `step_inst fuel ctx inst t` >> simp[]) >>
  `result_equiv excluded (step_inst fuel ctx inst s) (step_inst fuel ctx inst t)` by
    (irule removeUnusedProofsTheory.step_inst_result_equiv_full >> metis_tac[]) >>
  Cases_on `step_inst fuel ctx inst s` >> Cases_on `step_inst fuel ctx inst t` >>
  gvs[result_equiv_def] >>
  rename1 `step_inst fuel ctx inst s = OK u` >>
  rename1 `step_inst fuel ctx inst t = OK v` >>
  `u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  (impl_tac >- (gvs[venomInstTheory.get_instruction_def] >> decide_tac)) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (qspec_then `v with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> disch_then irule >> simp[] >>
  fs[state_equiv_def, execution_equiv_def] >>
  simp[venomStateTheory.lookup_var_def] >> metis_tac[venomStateTheory.lookup_var_def]
QED

Theorem same_run_block_correct:
  state_equiv excluded (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
  (!inst v. MEM inst bb.bb_instructions /\
    MEM (Var v) inst.inst_operands ==> v NOTIN excluded) /\
  (!inst. MEM inst bb.bb_instructions /\ mm_zero_write fn inst ==>
     mm_zero_write fn' inst) /\
  EVERY (\((p,d',id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
    (trace_blocks [] d (SUC fuel) ctx fn s) ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) revert_equiv
    (run_block fuel ctx bb s) (run_block fuel ctx bb t) /\
  EVERY (\((p,d',id),f,i,u). p = [] ==> mm_mem_ok L eom ctx f i u)
    (case eval_phis t bb.bb_instructions of
      OK tp => trace_block [] (SUC d) fuel ctx fn' bb
        (tp with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    | _ => [])
Proof
  strip_tac >>
  `EVERY (\inst. inst.inst_opcode = PHI ==>
    !v. MEM (Var v) inst.inst_operands ==> v NOTIN excluded) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac
    venomExecSemanticsTheory.eval_phis_ok_or_error_defs
  >- (rename1 `eval_phis s bb.bb_instructions = OK sp` >>
      `?tp. eval_phis t bb.bb_instructions = OK tp /\
        state_equiv excluded
          (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)
          (tp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
        (irule phi_entry_pair >> metis_tac[]) >>
      `result_equiv excluded (run_block fuel ctx bb s) (run_block fuel ctx bb t)` by
        (simp[venomExecSemanticsTheory.run_block_def] >>
         irule same_block_exec_result >> metis_tac[]) >>
      conj_tac
      >- (Cases_on `run_block fuel ctx bb s` >> Cases_on `run_block fuel ctx bb t` >>
          gvs[result_equiv_def, lift_result_def, state_equiv_def,
              execution_equiv_def, revert_equiv_def,
              stateFrameTheory.execution_frame_def, venomStateTheory.lookup_var_def]) >>
      simp[] >>
      mp_tac (Q.INST [`p` |-> `[]`]
        dftGasFromListTraceDefsTheory.trace_blocks_enter) >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (fn th =>
        qpat_x_assum `EVERY _ (trace_blocks _ _ _ _ _ _)`
          (mp_tac o REWRITE_RULE [th])) >>
      simp[EVERY_APPEND] >> strip_tac >>
      `sp.vs_current_bb = s.vs_current_bb /\ tp.vs_current_bb = t.vs_current_bb` by
        metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
      mp_tac (Q.SPECL
        [`sp with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
         `tp with vs_inst_idx := phi_prefix_length bb.bb_instructions`]
        (Q.INST [`d` |-> `SUC d`] same_block_trace)) >>
      (impl_tac >- (asm_rewrite_tac[] >> simp[])) >> simp[]) >>
  qspecl_then [`t`,`bb.bb_instructions`] strip_assume_tac
    venomExecSemanticsTheory.eval_phis_ok_or_error_defs
  >- (`state_equiv excluded (t with vs_inst_idx := 0) (s with vs_inst_idx := 0)` by
        metis_tac[stateEquivProofsTheory.state_equiv_sym] >>
      `?sp. eval_phis s bb.bb_instructions = OK sp` by
        metis_tac[phi_entry_pair] >> gvs[]) >>
  simp[venomExecSemanticsTheory.run_block_def, lift_result_def]
QED

Definition mm_local_exec_prefix_def:
  (mm_local_exec_prefix fuel ctx [] s t <=> t = s) /\
  (mm_local_exec_prefix fuel ctx (i::is) s t <=>
    ~is_terminator i.inst_opcode /\
    ?u. step_inst fuel ctx i s = OK u /\
      mm_local_exec_prefix fuel ctx is
        (u with vs_inst_idx := SUC s.vs_inst_idx) t)
End

Theorem mm_local_exec_prefix_append:
  !xs ys fuel ctx s t.
    mm_local_exec_prefix fuel ctx (xs ++ ys) s t <=>
    ?u. mm_local_exec_prefix fuel ctx xs s u /\
        mm_local_exec_prefix fuel ctx ys u t
Proof
  Induct_on `xs` >> simp[mm_local_exec_prefix_def] >> metis_tac[]
QED

Theorem mm_local_exec_prefix_single:
  mm_local_exec_prefix fuel ctx [i] s t <=>
  ~is_terminator i.inst_opcode /\
  ?u. step_inst fuel ctx i s = OK u /\
    t = u with vs_inst_idx := SUC s.vs_inst_idx
Proof
  simp[mm_local_exec_prefix_def]
QED

Theorem mm_local_exec_prefix_cursor:
  !is fuel ctx s t.
    mm_local_exec_prefix fuel ctx is s t ==>
    t.vs_inst_idx = s.vs_inst_idx + LENGTH is
Proof
  Induct_on `is` >> simp[mm_local_exec_prefix_def] >> rpt strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem mm_local_exec_prefix_suffix:
  !xs fuel ctx s t ys.
    mm_local_exec_prefix fuel ctx xs s t ==>
    dft_exec_suffix fuel ctx (xs ++ ys) s = dft_exec_suffix fuel ctx ys t
Proof
  Induct_on `xs` >> simp[mm_local_exec_prefix_def] >> rpt strip_tac >>
  simp[Once dft_exec_suffix_def] >> metis_tac[]
QED

Theorem gas_events_step_state_equiv:
  (i.inst_opcode = INVOKE ==>
    state_equiv excluded (u with vs_inst_idx := pc) v /\
    (!name ops x. decode_invoke i = SOME (name,ops) /\
      MEM (Var x) ops ==> x NOTIN excluded)) ==>
  gas_events_step fuel ctx owner i u =
    gas_events_step fuel ctx owner i v
Proof
  Cases_on `i.inst_opcode = INVOKE` >> simp[gasEventsTheory.gas_events_step_def] >>
  strip_tac >> Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >>
  `eval_operands x1 (u with vs_inst_idx := pc) = eval_operands x1 v` by
    (irule stateEquivProofsTheory.eval_operands_state_equiv >> qexists_tac `excluded` >>
     metis_tac[]) >>
  `!f args. setup_callee f args u = setup_callee f args v` by
    (rpt gen_tac >> irule setup_callee_execution_frame >>
     fs[state_equiv_def,execution_equiv_def]) >>
  fs[instIdxIndepTheory.eval_ops_inst_idx]
QED

Theorem mm_local_chunk_prefix_events:
  !xs H bb cc t v.
    DROP (H 0).vs_inst_idx bb.bb_instructions = xs ++ rest /\
    DROP t.vs_inst_idx cc.bb_instructions = FLAT (MAP chunk xs) ++ rest' /\
    (!j. j < LENGTH xs ==>
      ~is_terminator (EL j xs).inst_opcode /\
      ?u. step_inst fuel ctx (EL j xs) (H j) = OK u /\
          H (SUC j) = u with vs_inst_idx := SUC (H j).vs_inst_idx) /\
    mm_local_exec_prefix fuel ctx (FLAT (MAP chunk xs)) t v /\
    (!j. j < LENGTH xs ==>
      ?w. mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE j xs))) t w /\
        (((EL j xs).inst_opcode <> GAS /\ (EL j xs).inst_opcode <> INVOKE /\
          EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)
            (chunk (EL j xs))) \/
         (chunk (EL j xs) = [EL j xs] /\
          gas_events_step fuel ctx owner (EL j xs) (H j) =
          gas_events_step fuel ctx owner (EL j xs) w))) /\
    gas_events_block fuel ctx owner bb (H (LENGTH xs)) =
    gas_events_block fuel ctx owner cc v ==>
    gas_events_block fuel ctx owner bb (H 0) =
    gas_events_block fuel ctx owner cc t
Proof
  `!l:instruction list. !j i r. DROP j l = i::r ==>
    j < LENGTH l /\ EL j l = i /\ DROP (SUC j) l = r` by
    (rpt strip_tac >>
     `j < LENGTH l` by
       (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
        simp[LENGTH_DROP]) >>
     metis_tac[rich_listTheory.DROP_CONS_EL, CONS_11]) >>
  `!ys s t u. mm_local_exec_prefix fuel ctx ys s t /\
    mm_local_exec_prefix fuel ctx ys s u ==> t = u` by
    (Induct >> simp[mm_local_exec_prefix_def] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `!ys s t b r. mm_local_exec_prefix fuel ctx ys s t /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) ys /\
    DROP s.vs_inst_idx b.bb_instructions = ys ++ r ==>
    gas_events_block fuel ctx owner b s = gas_events_block fuel ctx owner b t` by
    (Induct >- simp[mm_local_exec_prefix_def] >>
     rpt gen_tac >> simp[mm_local_exec_prefix_def, rich_listTheory.DROP_CONS_EL] >>
     strip_tac >> res_tac >>
     `get_instruction b s.vs_inst_idx = SOME h` by
       simp[venomInstTheory.get_instruction_def] >>
     drule_all gasEventsTheory.gas_events_block_nonterminator >>
     simp[gasEventsTheory.gas_events_step_def] >> metis_tac[]) >>
  Induct >- simp[mm_local_exec_prefix_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j. j < LENGTH _ ==> ~is_terminator _ /\ _`
    (qspec_then `0` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `mm_local_exec_prefix _ _ _ t v`
    (strip_assume_tac o REWRITE_RULE [MAP, FLAT, mm_local_exec_prefix_append]) >>
  rename1 `mm_local_exec_prefix fuel ctx (chunk h) t m` >>
  `(H 0).vs_inst_idx < LENGTH bb.bb_instructions /\
    EL (H 0).vs_inst_idx bb.bb_instructions = h /\
    DROP (H 1).vs_inst_idx bb.bb_instructions = xs ++ rest` by
    (res_tac >> fs[]) >>
  `DROP m.vs_inst_idx cc.bb_instructions = FLAT (MAP chunk xs) ++ rest'` by
    (qpat_assum `mm_local_exec_prefix _ _ (chunk h) t m`
       (mp_tac o MATCH_MP mm_local_exec_prefix_cursor) >>
     disch_then (fn th => simp[ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM] th, GSYM rich_listTheory.DROP_DROP_T]) >>
     qpat_assum `DROP t.vs_inst_idx cc.bb_instructions = _`
       (fn th => pure_rewrite_tac[th, MAP, FLAT, GSYM APPEND_ASSOC]) >>
     simp[DROP_APPEND1]) >>
  `gas_events_block fuel ctx owner bb (H 0) =
    gas_events_step fuel ctx owner h (H 0) ++ gas_events_block fuel ctx owner bb (H 1)` by
    (qpat_assum `H 1 = _` (fn th => pure_rewrite_tac[th]) >>
     irule gasEventsTheory.gas_events_block_nonterminator >>
     simp[venomInstTheory.get_instruction_def]) >>
  `gas_events_block fuel ctx owner bb (H 1) = gas_events_block fuel ctx owner cc m` by
    (first_x_assum (qspecl_then [`\j. H (SUC j)`, `bb`, `cc`, `m`, `v`] mp_tac) >>
     simp[] >> disch_then irule >> rpt conj_tac
     >- (rpt strip_tac >> qpat_assum `!j. j < LENGTH _ ==> ?w. _`
            (qspec_then `SUC j` mp_tac) >>
         impl_tac >- simp[] >>
         disch_then (strip_assume_tac o REWRITE_RULE [mm_local_exec_prefix_append] o
           SIMP_RULE (srw_ss()) [TAKE_def, MAP, FLAT, EL]) >>
         rename1 `mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE j xs))) m' w` >>
         `m' = m` by
           (qpat_assum `!ys s t u. mm_local_exec_prefix _ _ _ _ _ /\ _ ==> _`
              (qspecl_then [`chunk h`,`t`,`m'`,`m`] mp_tac) >> simp[]) >>
         qexists_tac `w` >> gvs[])
     >- (gen_tac >> strip_tac >> qpat_assum `!j. j < LENGTH _ ==> ~is_terminator _ /\ _`
            (qspec_then `SUC j` mp_tac) >> impl_tac >- simp[] >>
         disch_then (ACCEPT_TAC o SIMP_RULE (srw_ss()) [EL])) >> fs[]) >>
  qpat_assum `!j. j < LENGTH _ ==> ?w. _` (qspec_then `0` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [mm_local_exec_prefix_def])
  >- (simp[gasEventsTheory.gas_events_step_def] >>
      qpat_assum `!ys s t b r. mm_local_exec_prefix _ _ _ _ _ /\ _ ==> _`
        (qspecl_then [`chunk h`,`t`,`m`,`cc`,`FLAT (MAP chunk xs) ++ rest'`] mp_tac) >>
      simp[MAP, FLAT, APPEND_ASSOC]) >>
  `get_instruction cc t.vs_inst_idx = SOME h` by
    (fs[] >> res_tac >> simp[venomInstTheory.get_instruction_def]) >>
  fs[mm_local_exec_prefix_single] >>
  drule_all gasEventsTheory.gas_events_block_nonterminator >> simp[]
QED

Theorem mm_local_flat_map_supply_append:
  !xs ys f s out t tail u.
    mm_flat_map_supply f s xs = (out,t) /\
    mm_flat_map_supply f t ys = (tail,u) ==>
    mm_flat_map_supply f s (xs ++ ys) = (out ++ tail,u)
Proof
  Induct_on `xs` >> simp[mm_flat_map_supply_def] >> rpt gen_tac >>
  Cases_on `f s h` >> Cases_on `mm_flat_map_supply f r xs` >>
  simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[pairTheory.pair_case_eq]
QED

Theorem mm_local_emitted_stopping_result:
  n < LENGTH is /\ t0.vs_inst_idx = LENGTH pre /\
  mm_flat_map_supply f supply (TAKE n is) = (pre ++ out,esn) /\
  (!es. f es (EL n is) = ([EL n is],es)) /\
  mm_flat_map_supply f supply is = (bb'.bb_instructions,fin) /\
  mm_local_exec_prefix fuel ctx out t0 t /\
  ~(?err. dft_exec_suffix fuel ctx [EL n is] s = Error err) /\
  (is_terminator (EL n is).inst_opcode \/
    ~(?u. step_inst fuel ctx (EL n is) s = OK u)) /\
  lift_result rok rhalt rabort
    (dft_exec_suffix fuel ctx [EL n is] s)
    (dft_exec_suffix fuel ctx [EL n is] t) ==>
  lift_result rok rhalt rabort
    (dft_exec_suffix fuel ctx [EL n is] s) (exec_block fuel ctx bb' t0)
Proof
  strip_tac >>
  Cases_on `mm_flat_map_supply f esn (DROP (SUC n) is)` >>
  rename1 `mm_flat_map_supply f esn (DROP (SUC n) is) = (tail,es')` >>
  `mm_flat_map_supply f esn (DROP n is) = (EL n is :: tail,es')` by
    (gvs[arithmeticTheory.ADD1] >>
     simp[rich_listTheory.DROP_EL_CONS, mm_flat_map_supply_def]) >>
  `mm_flat_map_supply f supply is = (pre ++ out ++ EL n is :: tail,es')` by
    (drule_all mm_local_flat_map_supply_append >> simp[TAKE_DROP, APPEND_ASSOC]) >>
  `bb'.bb_instructions = pre ++ out ++ EL n is :: tail` by metis_tac[pairTheory.PAIR_EQ] >>
  `exec_block fuel ctx bb' t0 = dft_exec_suffix fuel ctx (out ++ EL n is :: tail) t0` by
    (irule dft_exec_suffix_boundary >>
     `LENGTH pre - (LENGTH out + LENGTH pre) = 0` by decide_tac >>
     simp[listTheory.DROP_APPEND]) >>
  drule mm_local_exec_prefix_suffix >>
  disch_then (qspec_then `EL n is :: tail` assume_tac) >>
  Cases_on `is_terminator (EL n is).inst_opcode` >- gvs[dft_exec_suffix_def] >>
  Cases_on `step_inst fuel ctx (EL n is) s` >> gvs[dft_exec_suffix_def, lift_result_def] >>
  Cases_on `step_inst fuel ctx (EL n is) t` >> gvs[dft_exec_suffix_def, lift_result_def]
QED

Theorem mm_local_flat_map_supply_identity:
  !xs es out es'.
  (!i es. MEM i xs ==> f es i = ([i],es)) /\
  mm_flat_map_supply f es xs = (out,es') ==>
  out = xs /\ es' = es
Proof
  Induct_on `xs` >> simp[mm_flat_map_supply_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem mm_local_chunks_identity:
  (!x. MEM x xs ==> chunk x = [x]) ==> FLAT (MAP chunk xs) = xs
Proof
  Induct_on `xs` >> simp[] >> metis_tac[]
QED

Theorem mm_local_revert_forward_transport[local]:
  EVERY (\x. inst_wf x /\
    !v. MEM (Var v) x.inst_operands ==> v IN P) bb.bb_instructions /\
  (!x. MEM x bb.bb_instructions /\
    x.inst_opcode IN {ASSIGN; RETURNDATACOPY; REVERT} ==> chunk x = [x]) /\
  (!n p q.
    (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
    same_after_assigns (REVERSE (TAKE n bb.bb_instructions)) p q ==>
    same_after_assigns (REVERSE (FLAT (MAP chunk (TAKE n bb.bb_instructions)))) p q) /\
  pre = FLAT (MAP chunk (TAKE i bb.bb_instructions)) /\
  prej = FLAT (MAP chunk (TAKE j bb.bb_instructions)) /\
  bb'.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
  revert_forward_pair bb i j ==>
  revert_forward_pair bb' (LENGTH pre) (LENGTH prej)

Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair bb i j`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [contextCodegenRelTheory.revert_forward_pair_def, venomInstTheory.get_instruction_def]) >>
  qabbrev_tac `inst1 = EL i bb.bb_instructions` >>
  qabbrev_tac `inst2 = EL j bb.bb_instructions` >>
  qabbrev_tac `left = TAKE i bb.bb_instructions` >>
  qabbrev_tac `gap = TAKE (j - SUC i) (DROP (SUC i) bb.bb_instructions)` >>
  qabbrev_tac `right = DROP (SUC j) bb.bb_instructions` >>
  `bb.bb_instructions = left ++ inst1 :: gap ++ inst2 :: right /\
   LENGTH left = i /\ LENGTH gap = j - SUC i /\
   TAKE j bb.bb_instructions = left ++ inst1 :: gap` by
    suspend "source_layout" >>
  `EVERY (\x. x.inst_opcode = ASSIGN) gap` by
    (simp[Abbr `gap`, EVERY_EL, EL_TAKE, EL_DROP] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `!x. MEM x (inst1 :: gap ++ [inst2]) ==> chunk x = [x]` by
    (rpt strip_tac >> first_x_assum irule >>
     gvs[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `FLAT (MAP chunk gap) = gap` by
    (irule mm_local_chunks_identity >> simp[] >> metis_tac[MEM, MEM_APPEND]) >>
  `chunk inst1 = [inst1] /\ chunk inst2 = [inst2]` by
    metis_tac[MEM, MEM_APPEND] >>
  `pre = FLAT (MAP chunk left)` by simp[Abbr `left`] >>
  `prej = pre ++ inst1 :: gap` by simp[MAP_APPEND, FLAT_APPEND] >>
  `bb'.bb_instructions = pre ++ inst1 :: gap ++ inst2 :: FLAT (MAP chunk right)` by
    (qpat_x_assum `bb'.bb_instructions = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_x_assum `bb.bb_instructions = _` (fn th => CONV_TAC
       (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
     simp[MAP_APPEND, FLAT_APPEND]) >>
  `(!v. src = Var v ==> v IN P) /\
   (!v. p = Var v ==> v IN P) /\
   (!v. rds = Var v ==> v IN P) /\
   (!v. p' = Var v ==> v IN P) /\
   (!v. rds' = Var v ==> v IN P)` by
    (fs[EVERY_MEM] >> metis_tac[MEM, EL_MEM]) >>
  `EVERY (\x. !v. MEM (Var v) x.inst_operands ==> v IN P) (REVERSE gap)` by
    (fs[EVERY_MEM, MEM_REVERSE] >> metis_tac[MEM_APPEND]) >>
  `(!v. resolve_block_assigns (REVERSE gap) p' = Var v ==> v IN P) /\
   (!v. resolve_block_assigns (REVERSE gap) rds' = Var v ==> v IN P)` by
    metis_tac[contextCodegenRelPropsTheory.resolve_block_assigns_preserves_vars] >>
  `same_after_assigns (REVERSE pre) src (Lit 0w) /\
   same_after_assigns (REVERSE pre) p (resolve_block_assigns (REVERSE gap) p') /\
   same_after_assigns (REVERSE pre) rds (resolve_block_assigns (REVERSE gap) rds')` by
    (qpat_assum `!n p q. _` (qspec_then `i` mp_tac) >>
     qpat_assum `Abbrev (left = _)`
       (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `pre = FLAT (MAP chunk left)` (fn th => pure_rewrite_tac[GSYM th]) >>
     strip_tac >>
     rpt conj_tac >> first_assum irule >> simp[] >> metis_tac[]) >>
  suspend "target_layout"
QED

Resume mm_local_revert_forward_transport[source_layout]:
  `SUC i + (j - SUC i) = j /\ SUC (i + j - SUC i) = j` by decide_tac >>
  `DROP (SUC i) bb.bb_instructions = gap ++ inst2 :: right` by
    (qspecl_then [`j - SUC i`,`DROP (SUC i) bb.bb_instructions`] mp_tac
       rich_listTheory.TAKE_DROP_SUC >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
     simp[Abbr `gap`, Abbr `inst2`, Abbr `right`, EL_DROP, DROP_DROP,
       arithmeticTheory.ADD_CLAUSES]) >>
  `bb.bb_instructions = left ++ inst1 :: gap ++ inst2 :: right` by
    (qspecl_then [`i`,`bb.bb_instructions`] mp_tac rich_listTheory.TAKE_DROP_SUC >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
     simp[Abbr `left`, Abbr `inst1`]) >>
  `LENGTH left = i /\ LENGTH gap = j - SUC i` by
    simp[Abbr `left`, Abbr `gap`] >>
  asm_rewrite_tac[] >>
  `j = LENGTH left + SUC (LENGTH gap)` by decide_tac >>
  pop_assum SUBST1_TAC >> simp[NoAsms, TAKE_APPEND, TAKE_LENGTH_TOO_LONG, arithmeticTheory.ADD1]
QED

Resume mm_local_revert_forward_transport[target_layout]:
  qpat_x_assum `!n p q. _` kall_tac >>
  qpat_x_assum `pre = FLAT (MAP chunk left)` kall_tac >>
  qpat_x_assum `prej = FLAT (MAP chunk (TAKE j bb.bb_instructions))` kall_tac >>
  qpat_x_assum `bb'.bb_instructions = FLAT (MAP chunk bb.bb_instructions)` kall_tac >>
  qpat_x_assum `!x. _` kall_tac >>
  qpat_x_assum `LENGTH gap = _` kall_tac >>
  simp[contextCodegenRelTheory.revert_forward_pair_def,
    venomInstTheory.get_instruction_def, EL_APPEND_EQN,
    TAKE_APPEND, DROP_APPEND, arithmeticTheory.ADD1] >>
  `LENGTH pre - (LENGTH gap + (LENGTH pre + 1)) = 0 /\
   LENGTH pre - (LENGTH pre + 1) = 0 /\
   LENGTH pre + 1 - (LENGTH gap + (LENGTH pre + 1)) = 0` by decide_tac >>
  simp[] >> conj_tac >- (
    rpt strip_tac >>
    `k - LENGTH pre = SUC (k - LENGTH pre - 1) /\
     k - LENGTH pre - 1 < LENGTH gap` by decide_tac >>
    simp[] >> fs[EVERY_EL]) >>
  `DROP (LENGTH pre + 1) pre = []` by simp[DROP_EQ_NIL] >> simp[]
QED

Finalise mm_local_revert_forward_transport[local]

Theorem mm_local_in_revert_forward_transport:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  index < LENGTH fn.fn_blocks /\ bb = EL index fn.fn_blocks /\
  bb'.bb_label = bb.bb_label /\
  EVERY (\x. inst_wf x /\
    !v. MEM (Var v) x.inst_operands ==> v IN P) bb.bb_instructions /\
  (!x. MEM x bb.bb_instructions /\
    x.inst_opcode IN {ASSIGN; RETURNDATACOPY; REVERT} ==> chunk x = [x]) /\
  (!n p q.
    (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
    same_after_assigns (REVERSE (TAKE n bb.bb_instructions)) p q ==>
    same_after_assigns (REVERSE (FLAT (MAP chunk (TAKE n bb.bb_instructions)))) p q) /\
  bb'.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
  pre = FLAT (MAP chunk (TAKE n bb.bb_instructions)) /\
  s.vs_current_bb = bb.bb_label /\ s.vs_inst_idx = n /\
  t.vs_current_bb = bb.bb_label /\ t.vs_inst_idx = LENGTH pre /\
  in_revert_forward fn s ==>
  in_revert_forward (fn with fn_blocks := LUPDATE bb' index fn.fn_blocks) t

Proof
  strip_tac >>
  `MAP (\b. b.bb_label) (LUPDATE bb' index fn.fn_blocks) =
   MAP (\b. b.bb_label) fn.fn_blocks` by
    (simp[NoAsms, LUPDATE_MAP] >>
     `bb'.bb_label = EL index (MAP (\b. b.bb_label) fn.fn_blocks)` by simp[EL_MAP] >>
     pop_assum SUBST1_TAC >> irule LUPDATE_SAME >> simp[]) >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >> simp[EL_MEM]) >>
  `lookup_block t.vs_current_bb (LUPDATE bb' index fn.fn_blocks) = SOME bb'` by
    (irule venomExecProofsTheory.MEM_lookup_block >> simp[MEM_LUPDATE] >>
     metis_tac[]) >>
  `revert_forward_at bb n` by
    gvs[contextCodegenRelTheory.in_revert_forward_def] >>
  pure_rewrite_tac[contextCodegenRelTheory.in_revert_forward_def] >>
  qexists `bb'` >> conj_tac >- (simp[NoAsms] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `revert_forward_at bb n` mp_tac >>
  pure_rewrite_tac[contextCodegenRelTheory.revert_forward_at_def] >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  qabbrev_tac `prej = FLAT (MAP chunk (TAKE j bb.bb_instructions))` >>
  qexists `LENGTH prej` >>
  `prej = FLAT (MAP chunk (TAKE j bb.bb_instructions))` by simp[Abbr `prej`] >>
  drule_all mm_local_revert_forward_transport >>
  qpat_assum `t.vs_inst_idx = LENGTH pre` (fn th => pure_rewrite_tac[th]) >>
  tautLib.TAUT_TAC
QED

Definition mm_local_safe_exec_prefix_def:
  (mm_local_safe_exec_prefix P fuel ctx [] s t <=> t = s) /\
  (mm_local_safe_exec_prefix P fuel ctx (i::is) s t <=>
    P i s /\ ~is_terminator i.inst_opcode /\
    ?u. step_inst fuel ctx i s = OK u /\
      mm_local_safe_exec_prefix P fuel ctx is
        (u with vs_inst_idx := SUC s.vs_inst_idx) t)
End

Theorem mm_local_safe_exec_prefix_erase:
  !xs s t. mm_local_safe_exec_prefix P fuel ctx xs s t ==>
    mm_local_exec_prefix fuel ctx xs s t
Proof
  Induct_on `xs` >> simp[mm_local_safe_exec_prefix_def,
    mm_local_exec_prefix_def] >> metis_tac[]
QED

Theorem mm_local_safe_exec_prefix_append:
  !xs ys s t.
    mm_local_safe_exec_prefix P fuel ctx (xs ++ ys) s t <=>
    ?u. mm_local_safe_exec_prefix P fuel ctx xs s u /\
        mm_local_safe_exec_prefix P fuel ctx ys u t
Proof
  Induct_on `xs` >> simp[mm_local_safe_exec_prefix_def] >> metis_tac[]
QED

Theorem mm_local_safe_exec_prefix_universal:
  !xs s t. (!u. EVERY (\i. P i u) xs) /\
    mm_local_exec_prefix fuel ctx xs s t ==>
    mm_local_safe_exec_prefix P fuel ctx xs s t
Proof
  Induct_on `xs` >> simp[mm_local_safe_exec_prefix_def,
    mm_local_exec_prefix_def] >> metis_tac[]
QED

Theorem mm_local_safe_exec_prefix_trace[local]:
  !xs s t tail.
  reachability_closed Inv ctx /\
  mm_local_safe_exec_prefix (P fn) fuel ctx xs s t /\
  DROP s.vs_inst_idx bb.bb_instructions = xs ++ tail /\
  EVERY (\((p,d',id),f,i,u). p = [] ==> P f i u)
    (trace_block [] d fuel ctx fn bb t) ==>
  EVERY (\((p,d',id),f,i,u). p = [] ==> P f i u)
    (trace_block [] d fuel ctx fn bb s)
Proof
  Induct_on `xs` >- simp[mm_local_safe_exec_prefix_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[mm_local_safe_exec_prefix_def] >>
  `get_instruction bb s.vs_inst_idx = SOME h` by
    (`s.vs_inst_idx < LENGTH bb.bb_instructions` by
       (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
        simp[LENGTH_DROP] >> decide_tac) >>
     simp[venomInstTheory.get_instruction_def] >>
     qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``EL 0:instruction list -> instruction``) >>
     simp[EL_DROP]) >>
  drule_all trace_visit_root_every >>
  disch_then (fn th => rewrite_tac[th]) >> simp[] >>
  first_x_assum irule >> reverse conj_tac >- metis_tac[] >>
  qexists `tail` >> simp[] >>
  qpat_x_assum `DROP _ _ = _` (mp_tac o AP_TERM ``DROP 1:instruction list -> instruction list``) >>
  simp[rich_listTheory.DROP_DROP_T, arithmeticTheory.ADD1, arithmeticTheory.ADD_COMM]
QED

Theorem mm_local_chunk_stopping_trace:
  DROP t0.vs_inst_idx bb'.bb_instructions = out ++ i :: tail /\
  mm_local_safe_exec_prefix (P fn') fuel ctx out t0 t /\
  P fn' i t /\
  (is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i t = OK u)) ==>
  EVERY (\((p,d',id),fn,i,u). p = [] ==> P fn i u)
    (trace_block [] d fuel ctx fn' bb' t0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_local_exec_prefix fuel ctx out t0 t` by metis_tac[mm_local_safe_exec_prefix_erase] >>
  `t.vs_inst_idx = t0.vs_inst_idx + LENGTH out` by metis_tac[mm_local_exec_prefix_cursor] >>
  `LENGTH out < LENGTH (DROP t0.vs_inst_idx bb'.bb_instructions)` by
    (asm_rewrite_tac[] >> simp[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME i` by
    (simp[venomInstTheory.get_instruction_def] >>
     `LENGTH out + t0.vs_inst_idx < LENGTH bb'.bb_instructions` by
       (qpat_x_assum `LENGTH out < LENGTH (DROP _ _)` mp_tac >>
        simp[NoAsms, LENGTH_DROP]) >>
     simp[] >>
     drule EL_DROP >> disch_then (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[EL_APPEND_EQN]) >>
  `reachability_closed (\c fn i s. T) ctx` by
    simp[contextCodegenRelTheory.reachability_closed_def, contextCodegenRelTheory.fn_entry_inv_def] >>
  `EVERY (\((p,d',id),f,j,u). p = [] ==> P f j u)
    (trace_block [] d fuel ctx fn' bb' t)` by
    (drule_all trace_visit_root_every >>
     disch_then (fn th => rewrite_tac[th]) >>
     Cases_on `step_inst fuel ctx i t` >> gvs[]) >>
  irule mm_local_safe_exec_prefix_trace >>
  conj_tac >- (qexists_tac `\c fn i s. T` >> asm_rewrite_tac[]) >>
  qexistsl [`t`,`i::tail`,`out`] >> asm_rewrite_tac[]
QED

Theorem mm_local_emitted_stopping_trace:
  n < LENGTH is /\ t0.vs_inst_idx = LENGTH pre /\
  mm_flat_map_supply f supply (TAKE n is) = (pre ++ out,esn) /\
  (!es. f es (EL n is) = ([EL n is],es)) /\
  mm_flat_map_supply f supply is = (bb'.bb_instructions,fin) /\
  mm_local_safe_exec_prefix (P fn') fuel ctx out t0 t /\
  P fn' (EL n is) t /\
  (is_terminator (EL n is).inst_opcode \/
    ~(?u. step_inst fuel ctx (EL n is) t = OK u)) /\
  reachability_closed Inv ctx ==>
  EVERY (\((p,d',id),fn,i,u). p = [] ==> P fn i u)
    (trace_block [] d fuel ctx fn' bb' t0)
Proof
  strip_tac >>
  Cases_on `mm_flat_map_supply f esn (DROP (SUC n) is)` >>
  rename1 `mm_flat_map_supply f esn (DROP (SUC n) is) = (tail,es')` >>
  `mm_flat_map_supply f esn (DROP n is) = (EL n is :: tail,es')` by
    (gvs[arithmeticTheory.ADD1] >>
     simp[rich_listTheory.DROP_EL_CONS, mm_flat_map_supply_def]) >>
  `mm_flat_map_supply f supply is = (pre ++ out ++ EL n is :: tail,es')` by
    (drule_all mm_local_flat_map_supply_append >> simp[TAKE_DROP, APPEND_ASSOC]) >>
  `bb'.bb_instructions = pre ++ out ++ EL n is :: tail` by metis_tac[pairTheory.PAIR_EQ] >>
  `mm_local_exec_prefix fuel ctx out t0 t` by metis_tac[mm_local_safe_exec_prefix_erase] >>
  `t.vs_inst_idx = LENGTH pre + LENGTH out` by metis_tac[mm_local_exec_prefix_cursor] >>
  `get_instruction bb' t.vs_inst_idx = SOME (EL n is)` by
    simp[venomInstTheory.get_instruction_def, EL_APPEND_EQN] >>
  `EVERY (\((p,d',id),fn,i,u). p = [] ==> P fn i u)
    (trace_block [] d fuel ctx fn' bb' t)` by
    (drule_all trace_visit_root_every >>
     disch_then (fn th => rewrite_tac[th]) >>
     Cases_on `step_inst fuel ctx (EL n is) t` >> gvs[]) >>
  irule mm_local_safe_exec_prefix_trace >>
  (conj_tac >- metis_tac[]) >>
  qexistsl [`t`,`EL n is :: tail`,`out`] >> simp[] >>
  `LENGTH pre - (LENGTH out + LENGTH pre) = 0 /\
   LENGTH pre - (LENGTH out + (LENGTH pre + 1)) = 0` by decide_tac >>
  simp[DROP_APPEND]
QED

Theorem mm_local_zero_no_output_recognition:
  i.inst_outputs = [] /\
  apply_memzero_inst_supply ns rm s i = (out,s') /\
  (!v. p = Var v ==> MEM v s.irs_used_vars) /\
  (!v. q = Var v ==> MEM v s.irs_used_vars) ==>
  same_after_assigns (REVERSE out ++ xs) p q = same_after_assigns xs p q
Proof
  strip_tac >> Cases_on `p = q`
  >- simp[contextCodegenRelPropsTheory.same_after_assigns_refl] >>
  gvs[apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def,
      mk_memzero_calldatacopy_def, irSupplyTheory.fresh_inst_id_def] >>
  imp_res_tac irSupplyTheory.fresh_ir_var_contract >>
  Cases_on `p` >> Cases_on `q` >>
  gvs[contextCodegenRelTheory.same_after_assigns_def,
      contextCodegenRelTheory.step_back_assign_def] >>
  rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED
