(* Straight-line instruction windows in the raw allocation recorder. *)
Theory loweringBudgetDallocaWindows
Ancestors
  dallocaCalldata
  loweringCallBudgetHistory loweringBudgetStoreRecorder lowerDloadPtrRawReachable
  contextCodegenRel contextCodegenRelProps venomExecSemantics venomInst venomState
  venomExecProofs venomInstProofs1 instIdxIndep o1LowerDloadRunnerBoundary opcodeClass
  loweringCallBudgetBounds loweringBudgetPathDeterminism fragExec exprLoweringProps words list rich_list arithmetic

Theorem lower_budget_window_next:
  lower_budget_path F (D,lo,explicit,ctx) root h marks p /\
  lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) marks' q /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\ active_inst p.bp_fn i p.bp_state /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE ==>
  q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
  q.bp_state.vs_current_bb = p.bp_state.vs_current_bb /\
  ?fuel t.
    e = BudgetStep (LENGTH h) p i fuel (OK t) q /\
    step_inst_base i p.bp_state = OK t /\
    q.bp_state = t with vs_inst_idx := SUC p.bp_state.vs_inst_idx
Proof
  strip_tac >>
  `!j. active_inst p.bp_fn j p.bp_state ==> j = i` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  `!m r. lower_budget_path F (D,lo,explicit,ctx) root h m r ==>
    m = marks /\ r = p` by metis_tac[lower_budget_path_history_unique] >>
  qpat_x_assum `lower_budget_path _ _ _ (_ ++ [_]) _ _` mp_tac >>
  pure_once_rewrite_tac[lower_budget_path_cases] >> strip_tac >>
  full_simp_tac pure_ss [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
  qpat_x_assum `!m r. lower_budget_path _ _ _ _ m r ==> _` drule >>
  strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >> gvs[step_inst_non_invoke] >>
  TRY (drule step_inst_base_intret_opcodes >> strip_tac >>
       gvs[is_terminator_def]) >>
  metis_tac[cj 10 step_inst_base_preserves_all]
QED

Theorem lower_budget_path_saved_invokes[local]:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    root.bp_stack = [] ==>
    EVERY (\f. active_inst f.cf_fn f.cf_inst f.cf_state /\
               f.cf_inst.inst_opcode = INVOKE) q.bp_stack
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[]
QED

(* An entry skips only the PHI prefix. Any ordinary instruction immediately
   before the current cursor must have been stepped within this block. *)
Theorem lower_budget_window_not_entered[local]:
  enters_block fn s t /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  t.vs_inst_idx = SUC k /\ (EL k bb.bb_instructions).inst_opcode <> PHI ==>
  F
Proof
  strip_tac >>
  qpat_x_assum `enters_block _ _ _`
    (strip_assume_tac o REWRITE_RULE [enters_block_def]) >> gvs[] >>
  drule eval_phis_only_updates_vs_vars >>
  disch_then (fn th => qpat_x_assum `lookup_block s_phi.vs_current_bb _ = _`
    (mp_tac o ONCE_REWRITE_RULE [th])) >> simp[] >> strip_tac >> gvs[] >>
  `k < phi_prefix_length bb.bb_instructions` by decide_tac >>
  metis_tac[phi_prefix_length_el_phi]
QED

Theorem lower_budget_window_prev:
  root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) marks q /\
  ALL_DISTINCT (fn_labels q.bp_fn) /\
  lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
  q.bp_state.vs_inst_idx = SUC k /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> PHI /\
  (EL k bb.bb_instructions).inst_opcode <> INVOKE ==>
  ?m p fuel t.
    lower_budget_path F (D,lo,explicit,ctx) root h m p /\
    p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
    p.bp_state.vs_current_bb = q.bp_state.vs_current_bb /\
    p.bp_state.vs_inst_idx = k /\
    e = BudgetStep (LENGTH h) p (EL k bb.bb_instructions) fuel (OK t) q /\
    step_inst_base (EL k bb.bb_instructions) p.bp_state = OK t /\
    q.bp_state = t with vs_inst_idx := SUC k
Proof
  strip_tac >>
  qpat_x_assum `lower_budget_path _ _ _ (_ ++ [_]) _ _` mp_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [lower_budget_path_cases])) >>
  strip_tac >>
  full_simp_tac pure_ss [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
  gvs[]
  >- (`step_inst_base i p.bp_state = OK t` by gvs[step_inst_non_invoke] >>
      `t.vs_current_bb = p.bp_state.vs_current_bb` by
        metis_tac[cj 10 step_inst_base_preserves_all] >>
      mp_tac (Q.INST [`fn` |-> `p.bp_fn`, `inst` |-> `i`,
        `s` |-> `p.bp_state`] active_inst_block_lookup) >>
      simp[get_instruction_def] >>
      strip_tac >> gvs[] >> metis_tac[])
  >- metis_tac[lower_budget_window_not_entered]
  >- metis_tac[lower_budget_window_not_entered] >>
  drule ld_invoke_bind_control >> strip_tac >>
  `active_inst f.cf_fn f.cf_inst f.cf_state /\
    f.cf_inst.inst_opcode = INVOKE` by
    (drule lower_budget_path_saved_invokes >> simp[]) >>
  `?b. lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME b /\
       get_instruction b f.cf_state.vs_inst_idx = SOME f.cf_inst` by
    (irule active_inst_block_lookup >> simp[]) >>
  fs[get_instruction_def] >> gvs[]
QED

Theorem lower_budget_window_has_prev:
  root.bp_stack = [] /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  ALL_DISTINCT (fn_labels q.bp_fn) /\
  lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
  q.bp_state.vs_inst_idx = SUC k /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> PHI /\
  (EL k bb.bb_instructions).inst_opcode <> INVOKE ==>
  ?h0 m p fuel t.
    lower_budget_path F (D,lo,explicit,ctx) root h0 m p /\
    p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
    p.bp_state.vs_current_bb = q.bp_state.vs_current_bb /\
    p.bp_state.vs_inst_idx = k /\
    h = h0 ++ [BudgetStep (LENGTH h0) p
                 (EL k bb.bb_instructions) fuel (OK t) q] /\
    step_inst_base (EL k bb.bb_instructions) p.bp_state = OK t /\
    q.bp_state = t with vs_inst_idx := SUC k
Proof
  strip_tac >> Cases_on `h` using SNOC_CASES
  >- (qpat_x_assum `lower_budget_path _ _ _ [] _ _` mp_tac >>
      pure_once_rewrite_tac[lower_budget_path_cases] >>
      simp[GSYM SNOC_APPEND] >> strip_tac >> gvs[] >>
      metis_tac[lower_budget_window_not_entered]) >>
  gvs[SNOC_APPEND] >> drule_all lower_budget_window_prev >> metis_tac[]
QED

Theorem lower_budget_path_index_step:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  n < LENGTH h ==>
  ?m p m' p'.
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p /\
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h ++ [EL n h]) m' p'
Proof
  strip_tac >>
  drule lower_budget_path_take >>
  disch_then (fn th => mp_tac (Q.SPEC `n` th) >>
                       mp_tac (Q.SPEC `SUC n` th)) >>
  gs[TAKE_SUC_BY_TAKE, SNOC_APPEND] >> metis_tac[]
QED

Theorem lower_budget_path_at_base_step:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  n < LENGTH h /\
  EL n h = BudgetStep n p i fuel (OK t) p' ==>
  active_inst p.bp_fn i p.bp_state /\
  step_inst fuel ctx i p.bp_state = OK t /\
  ?m m'.
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p /\
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE (SUC n) h) m' p'
Proof
  strip_tac >> drule_all lower_budget_path_index_step >> strip_tac >>
  rename1 `lower_budget_path F _ _ (_ ++ [_]) mn pn` >>
  `LENGTH (TAKE n h) = n` by simp[LENGTH_TAKE] >>
  qpat_assum `lower_budget_path _ _ _ (_ ++ [_]) mn pn` mp_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [lower_budget_path_cases])) >>
  strip_tac >>
  full_simp_tac pure_ss [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
  gvs[] >> rpt (goal_assum (drule_at Any)) >>
  gs[TAKE_SUC_BY_TAKE, SNOC_APPEND] >> metis_tac[]
QED

Theorem calldatasize_step_value[local]:
  step_inst_base (mk_inst id CALLDATASIZE [] [x]) s = OK t ==>
  eval_operand (Var x) (t with vs_inst_idx := n) =
    SOME (n2w (LENGTH s.vs_call_ctx.cc_calldata))
Proof
  simp[step_inst_base_opcode_eqs, mk_inst_def, exec_read0_def,
       bind_outputs_def] >> strip_tac >>
  gvs[eval_operand_def, update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem lower_budget_dalloca_calldata_size:
  root.bp_stack = [] /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  ALL_DISTINCT (fn_labels q.bp_fn) /\
  lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
  q.bp_state.vs_inst_idx = SUC k /\ k < LENGTH bb.bb_instructions /\
  EL k bb.bb_instructions = mk_inst id CALLDATASIZE [] [x] /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 ==>
  eval_operand (Var x) q.bp_state =
    SOME (n2w (LENGTH q.bp_state.vs_call_ctx.cc_calldata)) /\
  w2n (n2w (LENGTH q.bp_state.vs_call_ctx.cc_calldata) : bytes32) < 2 ** 64
Proof
  strip_tac >>
  drule_all lower_budget_path_charge_facts >> strip_tac >>
  `(EL k bb.bb_instructions).inst_opcode <> PHI /\
   (EL k bb.bb_instructions).inst_opcode <> INVOKE` by simp[mk_inst_def] >>
  drule_all lower_budget_window_has_prev >> strip_tac >>
  `step_inst_base (mk_inst id CALLDATASIZE [] [x]) p.bp_state = OK t` by
    metis_tac[] >>
  `p.bp_state.vs_call_ctx = root.bp_state.vs_call_ctx` by
    (qpat_assum `lower_budget_path F _ _ h0 m p`
      (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] lower_budget_path_charge_facts)) >>
     simp[]) >>
  `t.vs_call_ctx = root.bp_state.vs_call_ctx` by
    (qpat_assum `q.bp_state = _` (fn eq =>
       qpat_assum `q.bp_state.vs_call_ctx = _`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq]))) >>
  conj_tac
  >- (qpat_x_assum `q.bp_state = _` (fn th => ONCE_REWRITE_TAC [th]) >>
      drule calldatasize_step_value >> simp[]) >>
  `?ptr len sb. compile_msg_data_to_memory (sa:compile_state) = ((ptr,len),sb)` by
    metis_tac[pairTheory.PAIR] >>
  rename1 `compile_msg_data_to_memory sa = ((data_ptr,data_len),sb)` >>
  qspecl_then [`sa`, `data_ptr`, `data_len`, `sb`, `q.bp_state`] mp_tac
    calldata_memory_prefix >>
  fs[] >> metis_tac[]
QED

Theorem lower_budget_window_index_next:
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p /\
  n < LENGTH h /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\ active_inst p.bp_fn i p.bp_state /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE ==>
  ?m' q fuel t.
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE (SUC n) h) m' q /\
    EL n h = BudgetStep n p i fuel (OK t) q /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
    q.bp_state.vs_current_bb = p.bp_state.vs_current_bb /\
    step_inst_base i p.bp_state = OK t /\
    q.bp_state = t with vs_inst_idx := SUC p.bp_state.vs_inst_idx
Proof
  strip_tac >>
  `?m' q. lower_budget_path F (D,lo,explicit,ctx) root
     (TAKE n h ++ [EL n h]) m' q` by metis_tac[lower_budget_path_index_step] >>
  `LENGTH (TAKE n h) = n` by simp[LENGTH_TAKE] >>
  drule_all lower_budget_window_next >> strip_tac >>
  metis_tac[TAKE_SUC_BY_TAKE, SNOC_APPEND]
QED

Theorem lower_budget_raw_call_alloc_record:
  root.bp_stack = [] /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  n < LENGTH h /\
  EL n h = BudgetStep n p (mk_inst alloc_id DALLOCA [Var x] [y]) fuel (OK t) q /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME bb /\
  p.bp_state.vs_inst_idx = SUC k /\ k < LENGTH bb.bb_instructions /\
  EL k bb.bb_instructions = mk_inst size_id CALLDATASIZE [] [x] /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 ==>
  ?sz. lower_alloc_record h n p.bp_fn (mk_inst alloc_id DALLOCA [Var x] [y])
          p.bp_state (Var x) sz t /\
       sz = n2w (LENGTH p.bp_state.vs_call_ctx.cc_calldata)
Proof
  strip_tac >> drule_all lower_budget_path_at_base_step >> strip_tac >>
  drule_all lower_budget_dalloca_calldata_size >> strip_tac >>
  qexists_tac `n2w (LENGTH p.bp_state.vs_call_ctx.cc_calldata)` >>
  simp[lower_alloc_record_def, mk_inst_def] >>
  qpat_x_assum `w2n _ < _` mp_tac >>
  simp_tac (srw_ss()) [w2n_n2w] >> decide_tac
QED

Theorem raw_call_alloc_copy_operands:
  x <> y /\ eval_operand (Var x) s = SOME sz /\
  run_inst_seq
    [mk_inst alloc_id DALLOCA [Var x] [y];
     mk_inst copy_id CALLDATACOPY [Var y; Lit 0w; Var x] []] s = OK t ==>
  eval_operand (Var y) (t with vs_inst_idx := n) = SOME s.vs_fmp /\
  eval_operand (Var x) (t with vs_inst_idx := n) = SOME sz
Proof
  simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
       eval_operand_def, update_var_def, lookup_var_def,
       finite_mapTheory.FLOOKUP_UPDATE] >>
  strip_tac >> gvs[write_memory_with_expansion_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem raw_call_effect_operands:
  ((call.inst_opcode = CALL /\
    call.inst_operands = [gas;addr;value;ptr_op;len_op;rbuf;rsz]) \/
   (MEM call.inst_opcode [STATICCALL;DELEGATECALL] /\
    call.inst_operands = [gas;addr;ptr_op;len_op;rbuf;rsz])) /\
  step_inst_base call s = OK t /\
  eval_operand ptr_op s = SOME offset /\ eval_operand len_op s = SOME sz ==>
  ?args g a v ro rz.
    eval_operands call.inst_operands s = SOME args /\
    ((call.inst_opcode = CALL /\ args = [g;a;v;offset;sz;ro;rz]) \/
     (MEM call.inst_opcode [STATICCALL;DELEGATECALL] /\
      args = [g;a;offset;sz;ro;rz]))
Proof
  simp[MEM] >> strip_tac >>
  qpat_x_assum `step_inst_base call s = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs(), eval_operands_def] >>
  metis_tac[]
QED

Theorem lower_budget_run_window:
  !steps n m p.
    lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p /\
    n + LENGTH steps <= LENGTH h /\
    ALL_DISTINCT (fn_labels p.bp_fn) /\
    lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME bb /\
    isPREFIX steps (DROP p.bp_state.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) steps ==>
    ?m' q t.
      lower_budget_path F (D,lo,explicit,ctx) root
        (TAKE (n + LENGTH steps) h) m' q /\
      q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
      q.bp_state.vs_current_bb = p.bp_state.vs_current_bb /\
      run_inst_seq steps p.bp_state = OK t /\
      q.bp_state = t with vs_inst_idx := p.bp_state.vs_inst_idx + LENGTH steps /\
      (!j. j < LENGTH steps ==>
        ?p0 fuel u p1.
          EL (n + j) h = BudgetStep (n + j) p0 (EL j steps) fuel (OK u) p1)
Proof
  Induct >- (simp[run_inst_seq_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `isPREFIX (i :: steps) _` >>
  full_simp_tac pure_ss [LENGTH] >>
  `n < LENGTH h /\ SUC n + LENGTH steps <= LENGTH h` by decide_tac >>
  `p.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL p.bp_state.vs_inst_idx bb.bb_instructions = i /\
   isPREFIX steps (DROP (SUC p.bp_state.vs_inst_idx) bb.bb_instructions)` by
    (qpat_x_assum `isPREFIX _ _` mp_tac >>
     Cases_on `DROP p.bp_state.vs_inst_idx bb.bb_instructions` >>
     simp[] >> metis_tac[DROP_EQ_CONS]) >>
  `active_inst p.bp_fn i p.bp_state` by
    (irule lookup_instruction_active >> qexists_tac `bb` >>
     simp[get_instruction_def]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
   EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) steps` by
    fs[] >>
  drule_all lower_budget_window_index_next >> strip_tac >>
  first_x_assum (qspecl_then [`SUC n`, `m'`, `q`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) steps` by fs[EVERY_MEM] >>
  `?u. run_inst_seq steps t = OK u /\
       t' = u with vs_inst_idx := SUC p.bp_state.vs_inst_idx` by
    (qpat_x_assum `run_inst_seq steps q.bp_state = OK _` mp_tac >>
     simp[run_inst_seq_inst_idx] >>
     Cases_on `run_inst_seq steps t` >> simp[exec_result_map_def]) >>
  qexistsl_tac [`m''`, `q'`, `u`] >>
  simp[run_inst_seq_def, ADD_CLAUSES] >>
  conj_tac >- fs[ADD_CLAUSES] >>
  gen_tac >> Cases_on `j` >> simp[] >> fs[ADD_CLAUSES] >> metis_tac[ADD_COMM]
QED

Theorem lower_budget_raw_call_effect_record:
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p /\
  n + 2 < LENGTH h /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME bb /\
  ai = mk_inst alloc_id DALLOCA [Var x] [y] /\
  ci = mk_inst copy_id CALLDATACOPY [Var y; Lit 0w; Var x] [] /\
  DROP p.bp_state.vs_inst_idx bb.bb_instructions = ai :: ci :: call :: rest /\
  x <> y /\ eval_operand (Var x) p.bp_state = SOME sz /\
  ((call.inst_opcode = CALL /\
    call.inst_operands = [gas;addr;value;Var y;Var x;rbuf;rsz]) \/
   (MEM call.inst_opcode [STATICCALL;DELEGATECALL] /\
    call.inst_operands = [gas;addr;Var y;Var x;rbuf;rsz])) ==>
  (?cpre cf cu cpost. EL (n + 1) h =
    BudgetStep (n + 1) cpre ci cf (OK cu) cpost) /\
  ?ep ef et eq ws.
    EL (n + 2) h = BudgetStep (n + 2) ep call ef (OK et) eq /\
    ep.bp_fn = p.bp_fn /\ ep.bp_stack = p.bp_stack /\
    eval_operands call.inst_operands ep.bp_state = SOME ws /\
    ?g a v ro rz.
      (call.inst_opcode = CALL /\ ws = [g;a;v;p.bp_state.vs_fmp;sz;ro;rz]) \/
      (MEM call.inst_opcode [STATICCALL;DELEGATECALL] /\
       ws = [g;a;p.bp_state.vs_fmp;sz;ro;rz])
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  mp_tac (Q.SPECL [`[ai;ci]`, `n`, `m`, `p`] lower_budget_run_window) >>
  impl_tac >- (simp[mk_inst_def, is_terminator_def] >> decide_tac) >>
  simp[] >> strip_tac >>
  conj_tac
  >- (qpat_x_assum `!j. _` (qspec_then `1` mp_tac) >> simp[ADD_COMM]) >>
  `eval_operand (Var y) q.bp_state = SOME p.bp_state.vs_fmp /\
   eval_operand (Var x) q.bp_state = SOME sz` by
    (qpat_assum `q.bp_state = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     drule_all raw_call_alloc_copy_operands >> simp[]) >>
  `DROP q.bp_state.vs_inst_idx bb.bb_instructions = call :: rest` by
    (fs[DECIDE ``n + 2 = SUC (SUC n)``] >>
     metis_tac[DROP_EQ_CONS]) >>
  `active_inst q.bp_fn call q.bp_state` by
    (irule lookup_instruction_active >> qexists_tac `bb` >>
     `q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
      EL q.bp_state.vs_inst_idx bb.bb_instructions = call` by
        metis_tac[DROP_EQ_CONS] >>
     simp[get_instruction_def]) >>
  `~is_terminator call.inst_opcode /\ call.inst_opcode <> INVOKE` by
    fs[MEM, is_terminator_def] >>
  `ALL_DISTINCT (fn_labels q.bp_fn)` by simp[] >>
  drule_all (Q.INST [`n` |-> `n + 2`, `i` |-> `call`,
                      `p` |-> `q`] lower_budget_window_index_next) >>
  strip_tac >>
  drule_all raw_call_effect_operands >> strip_tac >>
  qexistsl_tac [`q`, `fuel`, `t'`, `q'`, `args`] >>
  fs[MEM]
QED

(* A prefix that stops before the effect can have only the successful
   steps of this window after the reservation. *)
Theorem lower_budget_pending_before_effect:
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p /\
  n < LENGTH h /\ LENGTH h <= n + LENGTH steps /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME bb /\
  DROP p.bp_state.vs_inst_idx bb.bb_instructions = steps ++ effect :: rest /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) steps ==>
  (!j. n < j /\ j < LENGTH h ==>
    ?p0 fuel t p1. EL j h = BudgetStep j p0 (EL (j - n) steps) fuel (OK t) p1) /\
  (!i. active_inst last.bp_fn i last.bp_state ==>
    i = EL (LENGTH h - n) (steps ++ [effect]))
Proof
  strip_tac >> qabbrev_tac `k = LENGTH h - n` >>
  `k <= LENGTH steps /\ n + k = LENGTH h` by (fs[Abbr `k`] >> decide_tac) >>
  `LENGTH (TAKE k steps) = k` by simp[LENGTH_TAKE] >>
  mp_tac (Q.SPECL [`TAKE k steps`, `n`, `m`, `p`] lower_budget_run_window) >>
  impl_tac
  >- (simp[EVERY_TAKE, IS_PREFIX_EQ_TAKE', TAKE_APPEND1] >>
      qexists_tac `k` >> simp[TAKE_APPEND1]) >>
  simp[TAKE_LENGTH_ID] >> strip_tac >>
  `q = last` by metis_tac[lower_budget_path_history_unique] >>
  conj_tac
  >- (rpt strip_tac >>
      `j - n < k /\ n + (j - n) = j` by decide_tac >>
      qpat_x_assum `!j. j < _ ==> _` (qspec_then `j - n` mp_tac) >>
      simp[EL_TAKE]) >>
  rpt strip_tac >>
  `ALL_DISTINCT (fn_labels last.bp_fn)` by metis_tac[] >>
  `lookup_block last.bp_state.vs_current_bb last.bp_fn.fn_blocks = SOME bb` by
    metis_tac[] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `last.bp_state.vs_inst_idx = k + p.bp_state.vs_inst_idx` by fs[ADD_COMM] >>
  `k + p.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
   i = EL (k + p.bp_state.vs_inst_idx) bb.bb_instructions` by
    (fs[get_instruction_def] >> metis_tac[]) >>
  `EL k (steps ++ effect :: rest) = EL k (steps ++ [effect])` by
    (simp[EL_APPEND_EQN] >> IF_CASES_TAC >> simp[] >>
     `k - LENGTH steps = 0` by decide_tac >> simp[]) >>
  metis_tac[EL_DROP]
QED

val lower_history_geometry_quote = “\h a b.
  ?fn ai pre op sz post ap af aq ep ei ef et eq ws.
    lower_alloc_record h a fn ai pre op sz post /\
    EL a h = BudgetStep a ap ai af (OK post) aq /\
    EL b h = BudgetStep b ep ei ef (OK et) eq /\
    ep.bp_fn = fn /\ ep.bp_stack = ap.bp_stack /\
    eval_operands ei.inst_operands ep.bp_state = SOME ws /\
    ((sz = n2w (LENGTH pre.vs_call_ctx.cc_calldata) /\
      ?g addr v ro rz.
        (ei.inst_opcode = CALL /\
          ws = [g; addr; v; pre.vs_fmp; sz; ro; rz]) \/
        (MEM ei.inst_opcode [STATICCALL; DELEGATECALL] /\
          ws = [g; addr; pre.vs_fmp; sz; ro; rz])) \/
     (?v offset len salt.
       ((ei.inst_opcode = CREATE /\ ws = [v; offset; len]) \/
        (ei.inst_opcode = CREATE2 /\ ws = [v; offset; len; salt])) /\
       ((offset = pre.vs_fmp /\ sz = len) \/
        (offset = pre.vs_fmp + 21w /\ sz = len + 21w))))”;

val lower_history_window_quote = “\h q a.
  ?b. a < b /\ b <= LENGTH h /\
        (b < LENGTH h ==> lower_event_consumes (EL b h) /\
                          ^lower_history_geometry_quote h a b) /\
        (b = LENGTH h ==> !i.
          active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA) /\
        (?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post) /\
        !j. a < j /\ j < b ==>
          ?jp ji jf jt jq.
            EL j h = BudgetStep j jp ji jf (OK jt) jq /\
            ~lower_event_consumes (EL j h) /\
            ~lower_event_allocates (EL j h) /\ ~is_terminator ji.inst_opcode”;

Definition lower_history_restore_pending_def:
  lower_history_restore_pending h q a <=>
    a < LENGTH h /\ lower_event_allocates (EL a h) /\
    (!i. active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA) /\
    !j. a < j /\ j < LENGTH h ==>
      ?jp ji jf jt jq.
        EL j h = BudgetStep j jp ji jf (OK jt) jq /\
        ~lower_event_allocates (EL j h) /\
        ~lower_event_consumes (EL j h) /\
        ~lower_event_sets_fmp (EL j h)
End

Definition lower_history_window_def:
  lower_history_window h q a <=>
    ^lower_history_window_quote h q a \/
    (?r. lower_history_restored h a r) \/
    lower_history_restore_pending h q a
End

Theorem lower_history_pairs_before_allocation:
  EVERY (\e. ~lower_event_sets_fmp e) h /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    ^lower_history_window_quote h q a) ==>
  ?pair. lower_history_pairs h pair /\
    (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
      !a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
        pair a < LENGTH h) /\
    (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
      ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post)
Proof
  BETA_TAC >> strip_tac >>
  `!n. n < LENGTH h ==> ~lower_event_sets_fmp (EL n h)` by
    fs[EVERY_EL] >>
  qpat_x_assum `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> ?b. _` mp_tac >>
  CONV_TAC (LAND_CONV (SIMP_CONV pure_ss [GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM])) >>
  disch_then (qx_choose_then `pair` assume_tac) >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
     a < pair a /\ pair a <= LENGTH h /\
     !j. a < j /\ j < pair a ==> ~lower_event_allocates (EL j h)` by
    metis_tac[] >>
  `!a b. a < LENGTH h /\ b < LENGTH h /\
     lower_event_allocates (EL a h) /\ lower_event_allocates (EL b h) /\
     pair a = pair b ==> a = b` by
    (rpt strip_tac >>
     `a = b \/ a < b \/ b < a` by decide_tac >>
     metis_tac[]) >>
  qexists_tac `pair` >>
  REWRITE_TAC [lower_history_pairs_def] >>
  rpt conj_tac >> rpt strip_tac
  >- metis_tac[LESS_OR_EQ, LESS_LESS_EQ_TRANS]
  >- metis_tac[]
  >- metis_tac[]
  >- (qpat_x_assum `!a. _ ==> a < pair a /\ _ /\ _ /\ _ /\ _ /\ _`
       (qspec_then `a` mp_tac) >> simp[] >>
      disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
      qpat_x_assum `?ai pre op sz post ap af aq ep ei ef et eq ws. _`
        (qx_choosel_then [`ai`,`pre`,`op`,`sz`,`post`,`ap`,`af`,`aq`,
                          `ep`,`ei`,`ef`,`et`,`eq`,`ws`]
          (MAP_EVERY ASSUME_TAC o CONJUNCTS)) >>
      qexistsl_tac [`ai`,`pre`,`op`,`sz`,`post`,`ap`,`af`,`aq`,
                    `ep`,`ei`,`ef`,`et`,`eq`,`ws`] >>
      simp[] >>
      qpat_x_assum `?f f' f'' f''' f''''. !j. _` strip_assume_tac >>
      rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
      metis_tac[LESS_TRANS])
  >- metis_tac[]
  >- metis_tac[LESS_OR_EQ] >>
  metis_tac[]
QED

Theorem lower_history_pairs_from_windows:
  EVERY (\e. ~lower_event_sets_fmp e) h /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    ^lower_history_window_quote h q a) /\
  (!i op sz. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA /\
     i.inst_operands = [op] /\ eval_operand op q.bp_state = SOME sz ==>
     w2n sz <= 2 ** 255 + 2 ** 64) ==>
  ?pair. lower_history_pairs h pair /\ lower_history_current h pair q /\
    lower_history_current_size_ok q /\
    (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
      ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`h` |-> `h`, `q` |-> `q`]
    lower_history_pairs_before_allocation)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qexists_tac `pair` >>
  simp[lower_history_current_def, lower_history_current_size_ok_def,
       memSafeRunTheory.dalloca_size_bound_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  qpat_x_assum `!i op sz. _ ==> w2n sz <= _`
    (qspecl_then [`i`, `op`, `sz`] mp_tac) >> simp[]
QED

(* The endpoints in the recorded certificate have a common clean interior,
 * whether they charge a consuming instruction, restore, or are pending. *)
val recorded_interior_quote = “\h a b.
  !j. a < j /\ j < b ==>
    ?jp ji jf jt jq.
      EL j h = BudgetStep j jp ji jf (OK jt) jq /\
      ~lower_event_consumes (EL j h) /\
      ~lower_event_allocates (EL j h) /\ ~lower_event_sets_fmp (EL j h)”;

Theorem recorded_restore_properties[local]:
  lower_history_restored h a r ==>
  a < r /\ r < LENGTH h /\ lower_event_allocates (EL a h) /\
  lower_event_sets_fmp (EL r h) /\ ~lower_event_consumes (EL r h) /\
  ^recorded_interior_quote h a r
Proof
  simp[lower_history_restored_def] >> strip_tac >>
  simp[lower_event_allocates_def, lower_event_sets_fmp_def,
       lower_event_consumes_def] >> metis_tac[]
QED

Theorem recorded_restore_unique[local]:
  lower_history_restored h a b /\ lower_history_restored h a r ==> b = r
Proof
  strip_tac >>
  qpat_assum `lower_history_restored h a b`
    (mp_tac o MATCH_MP recorded_restore_properties) >>
  qpat_assum `lower_history_restored h a r`
    (mp_tac o MATCH_MP recorded_restore_properties) >>
  simp[] >> rpt strip_tac >>
  `b = r \/ b < r \/ r < b` by decide_tac >> metis_tac[]
QED

Theorem recorded_legacy_no_restore_interior[local]:
  (!r. r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
    ?a. lower_history_restored h a r) /\
  lower_event_allocates (EL a h) /\ b <= LENGTH h /\
  (!r. ~lower_history_restored h a r) /\
  (!j. a < j /\ j < b ==> ~lower_event_allocates (EL j h)) /\
  a < j /\ j < b ==>
  ~lower_event_sets_fmp (EL j h)
Proof
  rpt strip_tac >>
  `j < LENGTH h` by decide_tac >>
  `?c. lower_history_restored h c j` by metis_tac[] >>
  drule recorded_restore_properties >> BETA_TAC >> strip_tac >>
  `c = a \/ c < a \/ a < c` by decide_tac >>
  `a < c ==> c < b` by decide_tac >> metis_tac[]
QED

val recorded_endpoint_quote = “\h q a b.
  a < b /\ b <= LENGTH h /\
  (!r. lower_history_restored h a r ==> b = r) /\
  (b < LENGTH h ==> lower_history_restored h a b \/
     (lower_event_consumes (EL b h) /\ ^lower_history_geometry_quote h a b)) /\
  (b = LENGTH h ==> !i. active_inst q.bp_fn i q.bp_state ==>
                                      i.inst_opcode <> DALLOCA) /\
  ^recorded_interior_quote h a b”;

Theorem recorded_window_endpoint[local]:
  (!r. r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
    ?a. lower_history_restored h a r) /\
  a < LENGTH h /\ lower_event_allocates (EL a h) /\
  lower_history_window h q a ==>
  ?b. ^recorded_endpoint_quote h q a b
Proof
  BETA_TAC >> strip_tac >> Cases_on `?r. lower_history_restored h a r`
  >- (gvs[] >> qexists_tac `r` >>
      drule recorded_restore_properties >> BETA_TAC >> strip_tac >>
      `r <= LENGTH h /\ r <> LENGTH h` by decide_tac >>
      simp[] >> metis_tac[recorded_restore_unique]) >>
  qpat_x_assum `lower_history_window h q a` mp_tac >>
  simp[lower_history_window_def] >> strip_tac >-
    (qexists_tac `b` >> simp[] >>
     `!j. a < j /\ j < b ==> ~lower_event_allocates (EL j h)` by
       metis_tac[] >>
     rpt strip_tac >>
     `~lower_event_sets_fmp (EL j h)` by
       metis_tac[recorded_legacy_no_restore_interior] >>
     metis_tac[]) >>
  qexists_tac `LENGTH h` >> fs[lower_history_restore_pending_def] >>
  metis_tac[]
QED

Theorem lower_history_pairs_from_recorded_windows:
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    lower_history_window h q a) /\
  (!r. r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
    ?a. lower_history_restored h a r) ==>
  ?pair. lower_history_pairs h pair /\ lower_history_current h pair q /\
    (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
        pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h) ==>
      ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post)
Proof
  strip_tac >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
       ?b. ^recorded_endpoint_quote h q a b` by
    (rpt strip_tac >> irule recorded_window_endpoint >> simp[]) >>
  pop_assum mp_tac >>
  CONV_TAC (LAND_CONV (BINDER_CONV (HO_REWR_CONV (GSYM RIGHT_EXISTS_IMP_THM)))) >>
  CONV_TAC (LAND_CONV (HO_REWR_CONV SKOLEM_THM)) >>
  disch_then (qx_choose_then `pair` (mp_tac o BETA_RULE)) >> strip_tac >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
       a < pair a /\ pair a <= LENGTH h /\
       !j. a < j /\ j < pair a ==> ~lower_event_allocates (EL j h)` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule_all >> metis_tac[]) >>
  `!a b. a < LENGTH h /\ b < LENGTH h /\
         lower_event_allocates (EL a h) /\ lower_event_allocates (EL b h) /\
         pair a = pair b ==> a = b` by
    (rpt strip_tac >>
     `a = b \/ a < b \/ b < a` by decide_tac >> metis_tac[]) >>
  qexists_tac `pair` >>
  conj_tac >-
    (rewrite_tac[lower_history_pairs_def] >> rpt conj_tac >> rpt strip_tac
     >- (first_x_assum drule_all >> strip_tac >> metis_tac[LESS_OR_EQ])
     >- metis_tac[]
     >- metis_tac[]
     >- (qpat_assum `!a. _ ==> a < pair a /\ _ /\ _ /\ _ /\ _ /\ _`
           (qspec_then `a` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
         qpat_x_assum `pair a < LENGTH h ==> _` mp_tac >>
         (impl_tac >- simp[]) >>
         disch_then (DISJ_CASES_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
         >- metis_tac[recorded_restore_properties] >>
         qpat_x_assum `?fn ai pre op sz post ap af aq ep ei ef et eq ws. _`
           (qx_choosel_then
             [`fn`,`ai`,`pre`,`op`,`sz`,`post`,`ap`,`af`,`aq`,
              `ep`,`ei`,`ef`,`et`,`eq`,`ws`]
             (MAP_EVERY ASSUME_TAC o CONJUNCTS)) >>
         qexistsl_tac [`fn`,`ai`,`pre`,`op`,`sz`,`post`,`ap`,`af`,`aq`,
                      `ep`,`ei`,`ef`,`et`,`eq`,`ws`] >> simp[])
     >- (`?a. lower_history_restored h a r` by metis_tac[] >>
         qexists_tac `a` >> simp[] >>
         `a < LENGTH h /\ lower_event_allocates (EL a h)` by
           metis_tac[recorded_restore_properties, LESS_TRANS] >>
         metis_tac[])) >>
  conj_tac
  >- (rewrite_tac[lower_history_current_def] >> rpt strip_tac >>
      qpat_assum `!a. _ ==> a < pair a /\ _ /\ _ /\ _ /\ _ /\ _`
        (qspec_then `a` mp_tac) >> simp[] >>
      metis_tac[LESS_OR_EQ]) >>
  rpt strip_tac >>
  qpat_assum `!a. _ ==> a < pair a /\ _ /\ _ /\ _ /\ _ /\ _`
    (qspec_then `a` mp_tac) >> simp[] >>
  metis_tac[recorded_restore_properties]
QED

val raw_call_window_quote = “\fn i s.
  ?bb k size_id alloc_id copy_id x y call gas addr value rbuf rsz rest.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx = SUC k /\
    DROP k bb.bb_instructions =
      mk_inst size_id CALLDATASIZE [] [x] ::
      i :: mk_inst copy_id CALLDATACOPY [Var y; Lit 0w; Var x] [] :: call :: rest /\
    i = mk_inst alloc_id DALLOCA [Var x] [y] /\
    x <> y /\
    ((call.inst_opcode = CALL /\
      call.inst_operands = [gas;addr;value;Var y;Var x;rbuf;rsz]) \/
     (MEM call.inst_opcode [STATICCALL;DELEGATECALL] /\
      call.inst_operands = [gas;addr;Var y;Var x;rbuf;rsz]))”;

Definition raw_call_dalloca_window_def:
  raw_call_dalloca_window fn i s <=> ^raw_call_window_quote fn i s
End

Theorem lower_budget_raw_call_event_window:
  root.bp_stack = [] /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  n < LENGTH h /\
  EL n h = BudgetStep n p ai af (OK post) aq /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  ^raw_call_window_quote p.bp_fn ai p.bp_state ==>
  ^lower_history_window_quote h last n
Proof
  BETA_TAC >> disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `?bb k. _`
    (qx_choosel_then [`bb`, `k`, `size_id`, `alloc_id`, `copy_id`, `x`, `y`,
                      `call`, `gas`, `addr`, `value`, `rbuf`, `rsz`, `rest`]
      (MAP_EVERY ASSUME_TAC o CONJUNCTS)) >>
  qabbrev_tac `ci = mk_inst copy_id CALLDATACOPY [Var y; Lit 0w; Var x] []` >>
  `k < LENGTH bb.bb_instructions /\
   EL k bb.bb_instructions = mk_inst size_id CALLDATASIZE [] [x] /\
   DROP p.bp_state.vs_inst_idx bb.bb_instructions = ai :: ci :: call :: rest` by
    metis_tac[DROP_EQ_CONS] >>
  `?sz. lower_alloc_record h n p.bp_fn ai p.bp_state (Var x) sz post /\
        sz = n2w (LENGTH p.bp_state.vs_call_ctx.cc_calldata)` by
    (qpat_x_assum `ai = _` SUBST_ALL_TAC >>
     metis_tac[lower_budget_raw_call_alloc_record]) >>
  `eval_operand (Var x) p.bp_state = SOME sz` by fs[lower_alloc_record_def] >>
  drule_all lower_budget_path_at_base_step >> strip_tac >>
  `~is_terminator ai.inst_opcode /\ ai.inst_opcode <> INVOKE /\
   ~is_terminator ci.inst_opcode /\ ci.inst_opcode <> INVOKE` by
    simp[mk_inst_def, Abbr `ci`, is_terminator_def] >>
  Cases_on `n + 2 < LENGTH h`
  >- (mp_tac lower_budget_raw_call_effect_record >>
      impl_tac >- simp[Abbr `ci`] >>
      disch_then (CONJUNCTS_THEN2 strip_assume_tac
        (qx_choosel_then [`ep`,`ef`,`et`,`eq`,`ws`]
          (MAP_EVERY ASSUME_TAC o CONJUNCTS))) >>
      qexists_tac `n + 2` >>
      rpt conj_tac
      >- decide_tac
      >- decide_tac
      >- (strip_tac >> conj_tac
          >- fs[lower_event_consumes_def, MEM] >>
          qexistsl_tac [`p.bp_fn`, `ai`, `p.bp_state`, `Var x`, `sz`, `post`,
                        `p`, `af`, `aq`, `ep`, `call`, `ef`, `et`, `eq`, `ws`] >>
          asm_rewrite_tac[])
      >- (`n + 2 <> LENGTH h` by decide_tac >> simp[])
      >- (qexistsl_tac [`p.bp_fn`, `ai`, `p.bp_state`, `Var x`, `sz`, `post`] >>
          first_assum ACCEPT_TAC) >>
      rpt strip_tac >> `j = n + 1` by decide_tac >>
      qexistsl_tac [`cpre`, `ci`, `cf`, `cu`, `cpost`] >>
      fs[lower_event_allocates_def, lower_event_consumes_def, Abbr `ci`,
         mk_inst_def, is_terminator_def]) >>
  qexists_tac `LENGTH h` >> simp[] >>
  `LENGTH h <= n + 2` by decide_tac >>
  mp_tac (Q.INST [`steps` |-> `[ai;ci]`, `effect` |-> `call`]
    lower_budget_pending_before_effect) >>
  impl_tac >- simp[] >> strip_tac >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      `LENGTH h - n = 1 \/ LENGTH h - n = 2` by decide_tac >>
      fs[MEM, Abbr `ci`, mk_inst_def]) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `j = n + 1 /\ j - n = 1` by decide_tac >>
  qpat_x_assum `!j. n < j /\ j < LENGTH h ==> _` drule_all >>
  strip_tac >>
  fs[lower_event_allocates_def, lower_event_consumes_def, Abbr `ci`,
     mk_inst_def, is_terminator_def] >>
  metis_tac[]
QED

Theorem lower_budget_raw_call_recorded_window:
  root.bp_stack = [] /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  n < LENGTH h /\
  EL n h = BudgetStep n p ai af (OK post) aq /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  raw_call_dalloca_window p.bp_fn ai p.bp_state ==>
  lower_history_window h last n
Proof
  pure_rewrite_tac[raw_call_dalloca_window_def, lower_history_window_def] >>
  mp_tac lower_budget_raw_call_event_window >> tautLib.TAUT_TAC
QED

Theorem lower_budget_alloc_event:
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  n < LENGTH h /\ lower_event_allocates (EL n h) ==>
  ?p i fuel t q. EL n h = BudgetStep n p i fuel (OK t) q /\
                 i.inst_opcode = DALLOCA
Proof
  strip_tac >> drule_all lower_budget_path_ordinals >> strip_tac >>
  Cases_on `EL n h` >> gvs[lower_event_allocates_def, lower_event_ordinal_def] >>
  metis_tac[]
QED

(* Recover the start of an emitted prologue, including prefixes that reach
   its DALLOCA without reaching its consuming effect. *)
Theorem lower_budget_before_window:
  !len k root h marks q start bb.
    root.bp_stack = [] /\
    enters_block root.bp_fn start root.bp_state /\
    lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
    ALL_DISTINCT (fn_labels q.bp_fn) /\
    lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
    q.bp_state.vs_inst_idx = k + len /\ k + len < LENGTH bb.bb_instructions /\
    (!j. k <= j /\ j < k + len ==>
      (EL j bb.bb_instructions).inst_opcode <> PHI /\
      (EL j bb.bb_instructions).inst_opcode <> INVOKE) ==>
    ?h0 m p.
      isPREFIX h0 h /\ LENGTH h0 + len = LENGTH h /\
      lower_budget_path F (D,lo,explicit,ctx) root h0 m p /\
      p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
      p.bp_state.vs_current_bb = q.bp_state.vs_current_bb /\
      p.bp_state.vs_inst_idx = k
Proof
  Induct >- (simp[] >> metis_tac[IS_PREFIX_REFL]) >>
  rpt gen_tac >> strip_tac >>
  `q.bp_state.vs_inst_idx = SUC (k + len) /\
   k + len < LENGTH bb.bb_instructions` by decide_tac >>
  `(EL (k + len) bb.bb_instructions).inst_opcode <> PHI /\
   (EL (k + len) bb.bb_instructions).inst_opcode <> INVOKE` by
    (first_x_assum (qspec_then `k + len` mp_tac) >> simp[ADD_CLAUSES]) >>
  drule_all (Q.INST [`k` |-> `k + len`] lower_budget_window_has_prev) >> strip_tac >>
  `lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME bb` by metis_tac[] >>
  first_x_assum (qspecl_then [`k`, `root`, `h0`, `m`, `p`, `start`, `bb`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  strip_tac >>
  qexistsl_tac [`h0'`, `m'`, `p'`] >>
  fs[IS_PREFIX_APPEND, APPEND_ASSOC, ADD_CLAUSES]
QED

(* Calls, returns and loop back edges cannot interrupt a live allocation
   window. The bound carries the reservation across the straight-line
   steps, then charges its effect before any transfer of control. *)
Theorem lower_history_window_before_control_transfer:
  ^lower_history_window_quote h q a /\ a < j /\ j < LENGTH h /\
  (case EL j h of
     BudgetStep _ _ i _ _ _ => is_terminator i.inst_opcode
   | _ => T) ==>
  ?b. a < b /\ b < j /\ lower_event_consumes (EL b h)
Proof
  BETA_TAC >> strip_tac >>
  `~(j < b)` by
    (strip_tac >> qpat_x_assum `!j. a < j /\ j < b ==> _` drule_all >>
     strip_tac >> gvs[]) >>
  `j <> b` by
    (strip_tac >> gvs[] >>
     Cases_on `EL b h` >> gvs[lower_event_consumes_def, is_terminator_def]) >>
  `b < j /\ b < LENGTH h` by decide_tac >>
  qexists_tac `b` >> simp[]
QED

Theorem lower_history_window_before_next_allocation:
  ^lower_history_window_quote h q a /\ a < j /\ j < LENGTH h /\
  lower_event_allocates (EL j h) ==>
  ?b. a < b /\ b < j /\ lower_event_consumes (EL b h)
Proof
  BETA_TAC >> strip_tac >>
  `~(j < b)` by
    (strip_tac >> qpat_x_assum `!j. a < j /\ j < b ==> _` drule_all >>
     metis_tac[]) >>
  `j <> b` by
    (strip_tac >> gvs[] >>
     Cases_on `EL b h` >> gvs[lower_event_allocates_def, lower_event_consumes_def]) >>
  `b < j /\ b < LENGTH h` by decide_tac >>
  qexists_tac `b` >> simp[]
QED

(* An Extend window is a region of instruction cursors, not a list of
   blocks visited in order. In particular a jump can revisit a mid block. *)
val extend_region_quote = ``\(b0:basic_block) a mids bk r b j.
  if b0 = bk then b = b0 /\ a < j /\ j <= r
  else (b = b0 /\ a < j) \/ MEM b mids \/ (b = bk /\ j <= r)``;

val extend_clean_quote = ``\v (i:instruction).
  ~MEM v i.inst_outputs /\
  ~MEM i.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI]``;

val extend_static_quote = ``\bbs b0 a mids bk r v.
  MEM b0 bbs /\ MEM bk bbs /\ EVERY (\b. MEM b bbs) mids /\
  a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  (EL r bk.bb_instructions).inst_opcode = SETFMP /\
  (EL r bk.bb_instructions).inst_operands = [Var v] /\
  ~MEM bk mids /\ ~MEM b0 mids /\
  (b0 = bk ==> a < r) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^extend_region_quote b0 a mids bk r b j /\ ~(b = bk /\ j = r) ==>
     ^extend_clean_quote v (EL j b.bb_instructions)) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^extend_region_quote b0 a mids bk r b j /\ (b0 = bk \/ b = bk) ==>
     ~MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]) /\
  (b0 <> bk ==>
    ~MEM (HD bbs) (bk::mids) /\
    !b j lbl. MEM b bbs /\ j < LENGTH b.bb_instructions /\
      MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
      MEM lbl (extend_window_targets (EL j b.bb_instructions)) ==>
      (lbl IN (bk.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
       ^extend_region_quote b0 a mids bk r b j))``;

Theorem every_drop_index_extend[local]:
  EVERY P (DROP n xs) /\ n <= j /\ j < LENGTH xs ==> P (EL j xs)
Proof
  simp[EVERY_EL, LENGTH_DROP] >> strip_tac >>
  first_x_assum (qspec_then `j - n` mp_tac) >>
  `j - n < LENGTH xs - n /\ j - n + n = j` by decide_tac >> simp[EL_DROP]
QED

Theorem every_take_index_extend[local]:
  EVERY P (TAKE n xs) /\ j < n /\ n <= LENGTH xs ==> P (EL j xs)
Proof
  strip_tac >> `j < LENGTH (TAKE n xs)` by simp[LENGTH_TAKE] >>
  fs[EVERY_EL] >> first_x_assum (qspec_then `j` mp_tac) >> simp[EL_TAKE]
QED

Theorem every_slice_index_extend[local]:
  EVERY P (TAKE (r - SUC a) (DROP (SUC a) xs)) /\
  a < j /\ j < r /\ r <= LENGTH xs ==> P (EL j xs)
Proof
  strip_tac >>
  `j - SUC a < r - SUC a /\ r - SUC a <= LENGTH (DROP (SUC a) xs) /\
   j - SUC a + SUC a = j /\ j < LENGTH xs` by (simp[LENGTH_DROP] >> decide_tac) >>
  drule_all every_take_index_extend >> simp[EL_DROP]
QED

Theorem every_flat_map_index_extend[local]:
  EVERY P (FLAT (MAP (\b. b.bb_instructions) xs)) /\ MEM b xs /\
  j < LENGTH b.bb_instructions ==> P (EL j b.bb_instructions)
Proof
  simp[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >> metis_tac[EL_MEM]
QED

Theorem extend_static_region[local]:
  extend_restore_ok bbs b0 a mids bk r ==>
  ?v. ^extend_static_quote bbs b0 a mids bk r v
Proof
  simp[extend_restore_ok_def] >> strip_tac >> qexists_tac `v` >>
  Cases_on `b0 = bk` >> gvs[EVERY_APPEND]
  >- (conj_tac
      >- (qpat_x_assum `EVERY (\i. i.inst_opcode <> JMP /\ _) _` kall_tac >>
          gen_tac >> strip_tac >>
          `j < r /\ r <= LENGTH b0.bb_instructions` by decide_tac >>
          drule_all every_slice_index_extend >> simp[]) >>
      gen_tac >> strip_tac >> Cases_on `j = r` >> gvs[] >>
      `j < r /\ r <= LENGTH b0.bb_instructions` by decide_tac >>
      drule_all every_slice_index_extend >> simp[]) >>
  `!b j. MEM b mids /\ j < LENGTH b.bb_instructions ==>
     ^extend_clean_quote v (EL j b.bb_instructions)` by
    (rpt gen_tac >> strip_tac >>
     drule_all every_flat_map_index_extend >> simp[]) >>
  `~MEM bk mids /\ ~MEM b0 mids` by
    (conj_tac >> strip_tac
     >- (first_x_assum (qspecl_then [`bk`,`r`] mp_tac) >> simp[]) >>
     fs[MEM_MAP] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[]
      >- (`SUC a <= j` by decide_tac >>
          qpat_x_assum `EVERY (\i. ~MEM v i.inst_outputs /\ _) (DROP _ _)` mp_tac >>
          strip_tac >> drule_all every_drop_index_extend >> simp[])
      >- (rename1 `(EL r restore_block.bb_instructions).inst_opcode = SETFMP` >>
          `j < r /\ r <= LENGTH restore_block.bb_instructions` by decide_tac >>
          qpat_x_assum `EVERY (\i. ~MEM v i.inst_outputs /\ _) (TAKE _ _)` mp_tac >>
          strip_tac >> drule_all every_take_index_extend >> simp[]) >>
      qpat_assum `!b j. MEM b mids /\ j < LENGTH _ ==> _`
        (qspecl_then [`b`,`j`] mp_tac) >> simp[]) >>
  `!j. j < LENGTH bk.bb_instructions /\ j <= r ==>
      ~MEM (EL j bk.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by
    (gen_tac >> strip_tac >> Cases_on `j = r` >> gvs[] >>
     `j < r /\ r <= LENGTH bk.bb_instructions` by decide_tac >>
     qpat_x_assum `EVERY (\i. i.inst_opcode <> JMP /\ _) (TAKE _ _)` mp_tac >>
     strip_tac >> drule_all every_take_index_extend >> simp[]) >>
  fs[] >> rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `~(b = bk /\ j <= r)` by metis_tac[] >>
  Cases_on `b = b0`
  >- (Cases_on `a < j`
      >- (gvs[] >> `SUC a <= j` by decide_tac >>
          qpat_x_assum `EVERY (\i. EVERY _ (extend_window_targets i)) (DROP _ _)` mp_tac >>
          strip_tac >> drule_all every_drop_index_extend >>
          simp[EVERY_MEM] >> metis_tac[]) >>
      gvs[] >> `j <> a` by (strip_tac >> gvs[]) >>
      `j < a /\ a <= LENGTH b.bb_instructions` by decide_tac >>
      qpat_x_assum `EVERY (\i. EVERY _ (extend_window_targets i)) (TAKE _ _)` mp_tac >>
      strip_tac >> drule_all every_take_index_extend >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `MEM b mids` >> simp[]
  >- (qpat_x_assum `EVERY (\bb. EVERY _ bb.bb_instructions) mids` mp_tac >>
      simp[EVERY_MEM] >> metis_tac[EL_MEM]) >>
  qpat_x_assum `!bb. MEM bb bbs /\ _ ==> EVERY _ _`
    (qspec_then `b` mp_tac) >> simp[EVERY_MEM] >> metis_tac[EL_MEM]
QED

val extend_at_quote = ``\fn b j s.
  lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\ s.vs_inst_idx = j``;

val extend_protected_quote = ``\fn b0 a mids bk r s.
  ?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
      ^extend_region_quote b0 a mids bk r b s.vs_inst_idx``;

Theorem extend_region_next[local]:
  ~MEM bk mids /\ ~MEM b0 mids /\ (b0 = bk ==> a < r) ==>
  (^extend_region_quote b0 a mids bk r b (SUC j) <=>
   (b = b0 /\ j = a) \/
   (^extend_region_quote b0 a mids bk r b j /\ ~(b = bk /\ j = r)))
Proof
  simp[] >> strip_tac >> Cases_on `b0 = bk` >>
  Cases_on `b = b0` >> Cases_on `b = bk` >> gvs[] >>
  Cases_on `MEM b mids` >> gvs[] >> decide_tac
QED

Theorem extend_cursor_next[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  s'.vs_current_bb = s.vs_current_bb /\ s'.vs_inst_idx = SUC s.vs_inst_idx ==>
  (^extend_protected_quote fn b0 a mids bk r s' <=>
   ^extend_at_quote fn b0 a s \/
   (^extend_protected_quote fn b0 a mids bk r s /\
    ~(^extend_at_quote fn bk r s)))
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  drule_all (BETA_RULE extend_region_next) >> simp[]
QED

Theorem extend_cursor_fetch[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s ==>
  ?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
      MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb /\
      s.vs_inst_idx < LENGTH b.bb_instructions /\
      i = EL s.vs_inst_idx b.bb_instructions
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  qexists_tac `bb` >> fs[get_instruction_def, AllCaseEqs()] >>
  metis_tac[lookup_block_label, lookup_block_MEM]
QED

Theorem extend_cursor_opcodes[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s ==>
  ((^extend_at_quote fn b0 a s) ==>
    i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) /\
  ((^extend_at_quote fn bk r s) ==>
    i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\
    ^extend_protected_quote fn b0 a mids bk r s) /\
  ((^extend_protected_quote fn b0 a mids bk r s) /\
    ~(^extend_at_quote fn bk r s) ==> ^extend_clean_quote v i)
Proof
  BETA_TAC >> strip_tac >> drule_all extend_cursor_fetch >> strip_tac >>
  Cases_on `b = b0` >> Cases_on `b = bk` >> fs[] >>
  rpt conj_tac >> simp[]
QED

Theorem extend_enter_control[local]:
  enters_block fn s t ==>
  t.vs_current_bb = s.vs_current_bb /\
  ?b. lookup_block t.vs_current_bb fn.fn_blocks = SOME b /\
      t.vs_inst_idx = phi_prefix_length b.bb_instructions
Proof
  rw[enters_block_def] >> drule eval_phis_only_updates_vs_vars >>
  disch_then (once_rewrite_tac o single) >> simp[]
QED

Theorem extend_enter_head_not_phi[local]:
  enters_block fn s t /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
  (!i. 0 < LENGTH b.bb_instructions /\ i = EL 0 b.bb_instructions ==>
    i.inst_opcode <> PHI) ==>
  t.vs_inst_idx = 0 /\ t.vs_vars = s.vs_vars
Proof
  strip_tac >> `t.vs_current_bb = s.vs_current_bb` by metis_tac[extend_enter_control] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >> simp[enters_block_def] >>
  Cases_on `b.bb_instructions` >> fs[eval_phis_def, phi_prefix_length_def] >>
  strip_tac >> gvs[eval_phis_def, phi_prefix_length_def]
QED

Theorem extend_entered_protected[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME b ==>
  (^extend_protected_quote fn b0 a mids bk r t <=> b0 <> bk /\ MEM b (bk::mids)) /\
  (b0 <> bk /\ MEM b (bk::mids) ==> t.vs_vars = s.vs_vars)
Proof
  BETA_TAC >> strip_tac >> drule extend_enter_control >> strip_tac >> gvs[] >>
  `b = b0 ==> t.vs_inst_idx <= a` by
    (strip_tac >> gvs[] >> CCONTR_TAC >>
     `a < phi_prefix_length b.bb_instructions` by decide_tac >>
     drule phi_prefix_length_el_phi >> simp[]) >>
  Cases_on `b0 = bk` >> fs[]
  >- metis_tac[NOT_LESS_EQUAL] >>
  Cases_on `MEM b (bk::mids)`
  >- (`!i. 0 < LENGTH b.bb_instructions /\ i = EL 0 b.bb_instructions ==>
         i.inst_opcode <> PHI` by
       (gen_tac >> strip_tac >> Cases_on `b = bk /\ r = 0`
        >- gvs[] >>
        qpat_assum `!x j. _ ==> ~MEM v _ /\ _`
          (qspecl_then [`b`,`0`] mp_tac) >>
        (impl_tac >- (fs[] >> metis_tac[])) >> metis_tac[]) >>
      drule_all extend_enter_head_not_phi >> strip_tac >> fs[]) >>
  fs[] >> metis_tac[NOT_LESS_EQUAL]
QED

Theorem extend_function_entry_outside[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ fn_entry_label fn = SOME s.vs_current_bb /\
  enters_block fn s t ==>
  ~(^extend_protected_quote fn b0 a mids bk r t)
Proof
  BETA_TAC >> strip_tac >> drule extend_enter_control >> strip_tac >>
  `b = HD fn.fn_blocks` by
    (qpat_x_assum `fn_entry_label _ = _` mp_tac >>
     simp[fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
     strip_tac >> `MEM (HD fn.fn_blocks) fn.fn_blocks` by
       (Cases_on `fn.fn_blocks` >> gvs[]) >>
     metis_tac[MEM_lookup_block, fn_labels_def, optionTheory.SOME_11]) >>
  drule_all (BETA_RULE extend_entered_protected) >> fs[] >> metis_tac[]
QED

Theorem extend_target_member[local]:
  ALL_DISTINCT (fn_labels fn) /\ EVERY (\b. MEM b fn.fn_blocks) ts /\
  lookup_block lbl fn.fn_blocks = SOME b ==>
  (MEM lbl (MAP (\b. b.bb_label) ts) <=> MEM b ts)
Proof
  rw[fn_labels_def, EVERY_MEM, MEM_MAP] >> eq_tac >> strip_tac
  >- metis_tac[MEM_lookup_block, optionTheory.SOME_11] >>
  metis_tac[lookup_block_label]
QED

Theorem extend_step_target:
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\ step_inst fuel ctx i s = OK t ==>
  MEM t.vs_current_bb (extend_window_targets i)
Proof
  strip_tac >> fs[] >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
      jump_to_def, extend_window_targets_def, get_successors_def,
      is_terminator_def, get_label_def, DROP] >>
  drule extract_labels_all_labels >> strip_tac >>
  drule_all extract_labels_eq_map >> strip_tac >>
  `FILTER IS_SOME (MAP get_label label_ops) = MAP get_label label_ops` by
    simp[FILTER_EQ_ID, EVERY_MAP] >>
  fs[MAP_MAP_o]
QED

Theorem extend_jump_protected[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u /\
  ~u.vs_halted /\ enters_block fn u t ==>
  (^extend_protected_quote fn b0 a mids bk r s <=>
   ^extend_protected_quote fn b0 a mids bk r t) /\
  (^extend_protected_quote fn b0 a mids bk r s ==>
    t.vs_vars = u.vs_vars /\ ^extend_clean_quote v i)
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE extend_cursor_opcodes) >> strip_tac >>
  `~(^extend_at_quote fn bk r s)` by (BETA_TAC >> strip_tac >> fs[is_terminator_def]) >>
  drule_all extend_cursor_fetch >> strip_tac >>
  qpat_assum `enters_block _ _ _` (strip_assume_tac o MATCH_MP extend_enter_control) >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME dest` >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
     (simp[] >> metis_tac[step_inst_ok_terminator_jump]) >>
  `MEM t.vs_current_bb (extend_window_targets i)` by
    metis_tac[extend_step_target] >>
  drule_all (BETA_RULE extend_entered_protected) >> strip_tac >>
  `EVERY (\b. MEM b fn.fn_blocks) (bk::mids)` by simp[] >>
  drule_all extend_target_member >> strip_tac >>
  Cases_on `b0 = bk`
  >- (simp[] >> CCONTR_TAC >> fs[] >>
      qpat_assum `!j. _ ==> _ <> JMP /\ _`
        (qspec_then `s.vs_inst_idx` mp_tac) >> gvs[]) >>
  qpat_x_assum `b0 <> bk ==> _ /\ _` mp_tac >> simp[] >> strip_tac >>
  qpat_assum `!b j lbl. _ ==> _`
    (qspecl_then [`b`,`s.vs_inst_idx`,`t.vs_current_bb`] mp_tac) >>
  fs[] >> (impl_tac
  >- (conj_tac
      >- (qpat_assum `i = EL _ _` (SUBST1_TAC o SYM) >> asm_rewrite_tac[]) >>
      qpat_assum `i = EL _ _` (SUBST1_TAC o SYM) >>
      qpat_assum `t.vs_current_bb = u.vs_current_bb` (SUBST1_TAC o SYM) >>
      first_assum ACCEPT_TAC) >>
  disch_tac >>
  map_every (fn pat => qpat_assum pat mp_tac)
    [`dest = bk \/ MEM dest mids <=> _`,
     `dest = bk \/ MEM dest mids ==> t.vs_vars = u.vs_vars`,
     `b = b0 /\ a < s.vs_inst_idx \/ MEM b mids \/ b = bk /\ s.vs_inst_idx <= r ==> _`] >>
  POP_ASSUM_LIST kall_tac >> metis_tac[])
QED

Theorem extend_base_dalloca_binding:
  i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\
  step_inst_base i s = OK t ==> lookup_var v t = SOME s.vs_fmp
Proof
  strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs(), lookup_var_def,
    update_var_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem extend_base_setfmp_binding[local]:
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\
  step_inst_base i s = OK t /\ lookup_var v s = SOME old ==>
  eval_operands i.inst_operands s = SOME [old] /\ t.vs_fmp = old
Proof
  strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs(), eval_operands_def, eval_operand_def]
QED

Theorem extend_protected_opcode_exclusions[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ^extend_protected_quote fn b0 a mids bk r s ==>
  ~MEM i.inst_opcode [DALLOCA; INVOKE; RET; RETFMP; DRET]
Proof
  BETA_TAC >> strip_tac >> drule_all (BETA_RULE extend_cursor_opcodes) >>
  Cases_on `^extend_at_quote fn bk r s` >> fs[] >> metis_tac[]
QED

Theorem extend_next_observations[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel ctx i s = OK u /\
  t = u with vs_inst_idx := SUC s.vs_inst_idx ==>
  (^extend_protected_quote fn b0 a mids bk r t <=>
    ^extend_at_quote fn b0 a s \/
    (^extend_protected_quote fn b0 a mids bk r s /\ ~(^extend_at_quote fn bk r s))) /\
  (^extend_at_quote fn b0 a s ==>
    i.inst_opcode = DALLOCA /\ lookup_var v t = SOME s.vs_fmp) /\
  (^extend_at_quote fn bk r s ==>
    i.inst_opcode = SETFMP /\
    (!old. lookup_var v s = SOME old ==>
      eval_operands i.inst_operands s = SOME [old] /\ u.vs_fmp = old /\ t.vs_fmp = old)) /\
  (^extend_protected_quote fn b0 a mids bk r s /\ ~(^extend_at_quote fn bk r s) ==>
    ^extend_clean_quote v i /\ lookup_var v t = lookup_var v s)
Proof
  BETA_TAC >> strip_tac >> qpat_x_assum `t = u with vs_inst_idx := _` SUBST_ALL_TAC >>
  qabbrev_tac `t = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `step_inst_base i s = OK u` by metis_tac[step_inst_non_invoke] >>
  drule_all step_inst_base_preserves_all >> strip_tac >>
  drule_all (BETA_RULE extend_cursor_opcodes) >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx` by simp[Abbr `t`] >>
  conj_tac >- (drule_all (BETA_RULE extend_cursor_next) >> simp[]) >>
  rpt conj_tac >> strip_tac
  >- (fs[] >> simp[Abbr `t`, lookup_var_def] >> metis_tac[extend_base_dalloca_binding, lookup_var_def])
  >- (fs[Abbr `t`] >> metis_tac[extend_base_setfmp_binding]) >>
  fs[] >> `lookup_var v u = lookup_var v s` by metis_tac[] >>
  fs[Abbr `t`, lookup_var_def]
QED

Theorem extend_invoke_next_outside[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn call_inst s /\
  call_inst.inst_opcode = INVOKE /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx ==>
  ~(^extend_protected_quote fn b0 a mids bk r t)
Proof
  BETA_TAC >> strip_tac >> disch_tac >>
  drule_all (BETA_RULE extend_cursor_opcodes) >> strip_tac >>
  drule_all (BETA_RULE extend_cursor_next) >> strip_tac >>
  `call_inst.inst_opcode <> DALLOCA /\
   call_inst.inst_opcode <> INVOKE \/ call_inst.inst_opcode = DALLOCA` by
     (fs[] >> metis_tac[]) >> fs[]
QED

Theorem extend_intret_opcode[local]:
  i.inst_opcode <> INVOKE /\ step_inst fuel ctx i s = IntRet ret se ==>
  MEM i.inst_opcode [RET; RETFMP; DRET]
Proof
  strip_tac >> simp[] >> metis_tac[step_inst_non_invoke, step_inst_base_intret_opcodes]
QED

val extend_A_quote = ``\fn b0 a p.
  p.bp_fn = fn /\ ^extend_at_quote fn b0 a p.bp_state``;
val extend_R_quote = ``\fn bk r p.
  p.bp_fn = fn /\ ^extend_at_quote fn bk r p.bp_state``;
val extend_P_quote = ``\fn b0 a mids bk r p.
  p.bp_fn = fn /\ ^extend_protected_quote fn b0 a mids bk r p.bp_state``;

val extend_start_quote = ``\v n p e q.
  p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
  lookup_var v q.bp_state = SOME p.bp_state.vs_fmp /\
  ?i fuel t. e = BudgetStep n p i fuel (OK t) q /\ i.inst_opcode = DALLOCA``;
val extend_inner_quote = ``\n e.
  (?p i f t q. e = BudgetStep n p i f (OK t) q) /\
  ~lower_event_allocates e /\ ~lower_event_consumes e /\ ~lower_event_sets_fmp e``;
val extend_middle_quote = ``\v n p e q.
  p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
  lookup_var v q.bp_state = lookup_var v p.bp_state /\ ^extend_inner_quote n e``;
val extend_finish_quote = ``\v n p e q.
  ?i fuel t. e = BudgetStep n p i fuel (OK t) q /\ i.inst_opcode = SETFMP /\
    !old. lookup_var v p.bp_state = SOME old ==>
      eval_operands i.inst_operands p.bp_state = SOME [old] /\
      t.vs_fmp = old /\ q.bp_state.vs_fmp = old``;

Theorem extend_return_controls[local]:
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller se)) = SOME t ==>
  t.vs_current_bb = caller.vs_current_bb /\ t.vs_inst_idx = caller.vs_inst_idx
Proof
  strip_tac >> drule bind_outputs_inst_idx >> strip_tac >>
  `t.vs_current_bb = (adopt_return_fmp ret (merge_callee_state caller se)).vs_current_bb`
    by (irule bind_outputs_preserves >> simp[update_var_def] >> metis_tac[]) >>
  Cases_on `ret.iret_adopt_fmp` >> fs[adopt_return_fmp_def, merge_callee_state_def]
QED

(* Raw snoc inversion, independent of the static window witness. *)
Theorem extend_snoc_cases[local]:
  root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks p /\
  lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) marks' q ==>
  (?i fuel t. e = BudgetStep (LENGTH h) p i fuel (OK t) q /\
    p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
    active_inst p.bp_fn i p.bp_state /\ step_inst fuel ctx i p.bp_state = OK t /\
    (if is_terminator i.inst_opcode then
       ~t.vs_halted /\ enters_block p.bp_fn t q.bp_state
     else i.inst_opcode <> INVOKE /\
       q.bp_state = t with vs_inst_idx := SUC p.bp_state.vs_inst_idx)) \/
  (?i callee cs. e = BudgetCall (LENGTH h) p i callee cs q /\
    active_inst p.bp_fn i p.bp_state /\ i.inst_opcode = INVOKE /\
    q.bp_fn = callee /\ fn_entry_label callee = SOME cs.vs_current_bb /\
    enters_block callee cs q.bp_state) \/
  (?i fuel ret se s' f. e = BudgetReturn (LENGTH h) p i fuel ret se s' q /\
    active_inst p.bp_fn i p.bp_state /\ step_inst fuel ctx i p.bp_state = IntRet ret se /\
    q.bp_fn = f.cf_fn /\ f.cf_inst.inst_opcode = INVOKE /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\
    q.bp_state.vs_current_bb = f.cf_state.vs_current_bb /\
    q.bp_state.vs_inst_idx = SUC f.cf_state.vs_inst_idx)
Proof
  strip_tac >>
  `!m p'. lower_budget_path F (D,lo,explicit,ctx) root h m p' ==> p' = p` by
    metis_tac[lower_budget_path_history_unique] >>
  qpat_x_assum `lower_budget_path _ _ _ (_ ++ [_]) _ _` mp_tac >>
  pure_once_rewrite_tac[lower_budget_path_cases] >> strip_tac >>
  full_simp_tac pure_ss [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
  qpat_x_assum `!m p'. lower_budget_path _ _ _ _ m p' ==> _` drule >>
  strip_tac >> gvs[]
  >- gvs[setup_callee_def, fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
  drule extend_return_controls >> strip_tac >>
  `active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE` by
    (qpat_assum `lower_budget_path F _ root h _ p`
       (mp_tac o MATCH_MP lower_budget_path_saved_invokes) >> simp[]) >>
  qexists_tac `f` >> simp[]
QED

val extend_live_quote = ``\A P v h q n.
  P q /\ n < LENGTH h /\
  (?p i f t p'. EL n h = BudgetStep n p i f (OK t) p' /\
    i.inst_opcode = DALLOCA /\ A p /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
    lookup_var v q.bp_state = SOME p.bp_state.vs_fmp) /\
  !j. n < j /\ j < LENGTH h ==> ^extend_inner_quote j (EL j h)``;

Theorem extend_snoc_index[local]:
  (j < LENGTH h ==> EL j (h ++ [e]) = EL j h) /\
  EL (LENGTH h) (h ++ [e]) = e /\
  LENGTH (h ++ [e]) = SUC (LENGTH h)
Proof
  simp[GSYM SNOC_APPEND, EL_SNOC, EL_LENGTH_SNOC]
QED

Theorem extend_live_start[local]:
  A p /\ P q /\ ^extend_start_quote v (LENGTH h) p e q ==>
  ^extend_live_quote A P v (h ++ [e]) q (LENGTH h)
Proof
  simp[extend_snoc_index] >> metis_tac[]
QED

Theorem extend_live_middle[local]:
  ^extend_live_quote A P v h p n /\ P q /\
  ^extend_middle_quote v (LENGTH h) p e q ==>
  ^extend_live_quote A P v (h ++ [e]) q n
Proof
  BETA_TAC >> strip_tac >> simp[extend_snoc_index] >> conj_tac
  >- metis_tac[] >>
  gen_tac >> strip_tac >> Cases_on `j = LENGTH h`
  >- (gvs[extend_snoc_index] >> metis_tac[]) >>
  `j < LENGTH h` by decide_tac >> simp[extend_snoc_index] >> metis_tac[]
QED

Theorem extend_live_finish[local]:
  ^extend_live_quote A P v h p n /\ ^extend_finish_quote v (LENGTH h) p e q ==>
  lower_history_restored (h ++ [e]) n (LENGTH h)
Proof
  BETA_TAC >> strip_tac >> simp[extend_snoc_index, lower_history_restored_def] >>
  rpt (goal_assum (drule_at Any)) >> metis_tac[extend_snoc_index]
QED

Theorem extend_restore_prefix[local]:
  lower_history_restored pre n r ==> lower_history_restored (pre ++ suffix) n r
Proof
  simp[lower_history_restored_def] >> strip_tac >>
  `n < LENGTH pre /\ r < LENGTH pre + LENGTH suffix` by decide_tac >>
  simp[EL_APPEND_EQN] >> rpt (goal_assum (drule_at Any)) >>
  gen_tac >> strip_tac >> `j < LENGTH pre` by decide_tac >>
  simp[EL_APPEND_EQN] >> metis_tac[]
QED

(* The cursor transition preserves the live binding until the restore, and a
   cursor in the region can be reached from outside only at its allocation. *)
val extend_transition_quote = ``\A P R v n p e q.
  (A p ==> P q /\ ^extend_start_quote v n p e q) /\
  (P p /\ ~R p ==> P q /\ ^extend_middle_quote v n p e q) /\
  (R p ==> ~P q /\ ^extend_finish_quote v n p e q) /\
  (P q ==> A p \/ P p)``;

Theorem extend_base_transition[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\
  p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
  active_inst p.bp_fn i p.bp_state /\ step_inst fuel ctx i p.bp_state = OK t /\
  (if is_terminator i.inst_opcode then
     ~t.vs_halted /\ enters_block p.bp_fn t q.bp_state
   else i.inst_opcode <> INVOKE /\
     q.bp_state = t with vs_inst_idx := SUC p.bp_state.vs_inst_idx) ==>
  ^extend_transition_quote (^extend_A_quote fn b0 a)
    (^extend_P_quote fn b0 a mids bk r) (^extend_R_quote fn bk r)
    v n p (BudgetStep n p i fuel (OK t) q) q
Proof
  BETA_TAC >> strip_tac >> Cases_on `q.bp_fn = fn`
  >- (simp[] >> `active_inst fn i p.bp_state` by metis_tac[] >>
      Cases_on `is_terminator i.inst_opcode`
      >- (qpat_x_assum `if is_terminator _ then _ else _` mp_tac >> simp[] >> strip_tac >>
          `enters_block fn t q.bp_state` by metis_tac[] >>
          drule_all (BETA_RULE extend_jump_protected) >> strip_tac >>
          drule_all (BETA_RULE extend_cursor_opcodes) >> strip_tac >>
          `~(^extend_at_quote fn b0 a p.bp_state) /\
           ~(^extend_at_quote fn bk r p.bp_state)` by
            (BETA_TAC >> conj_tac >> strip_tac >> fs[is_terminator_def]) >>
          drule_all step_terminator_preserves_vars >> strip_tac >>
          rpt conj_tac >> simp[] >> strip_tac >>
          fs[lookup_var_def, lower_event_allocates_def, lower_event_consumes_def,
             lower_event_sets_fmp_def]) >>
      qpat_x_assum `if is_terminator _ then _ else _` mp_tac >> simp[] >> strip_tac >>
      drule_all (BETA_RULE extend_next_observations) >> simp[] >> strip_tac >>
      rpt conj_tac >> strip_tac >>
      fs[lower_event_allocates_def, lower_event_consumes_def, lower_event_sets_fmp_def] >>
      metis_tac[]) >> simp[]
QED

Theorem extend_frame_boundary_outside[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst p.bp_fn i p.bp_state /\
  MEM i.inst_opcode [INVOKE; RET; RETFMP; DRET] ==>
  ~(^extend_A_quote fn b0 a p) /\ ~(^extend_P_quote fn b0 a mids bk r p) /\
  ~(^extend_R_quote fn bk r p)
Proof
  BETA_TAC >> strip_tac >> Cases_on `p.bp_fn = fn` >> simp[] >>
  `active_inst fn i p.bp_state` by metis_tac[] >>
  drule_all (BETA_RULE extend_cursor_opcodes) >> strip_tac >>
  `~(^extend_protected_quote fn b0 a mids bk r p.bp_state)` by
    (BETA_TAC >> disch_tac >>
     drule_all (BETA_RULE extend_protected_opcode_exclusions) >> fs[]) >>
  rpt conj_tac >> strip_tac >> gvs[]
QED

Theorem extend_snoc_transition[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks p /\
  lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) marks' q ==>
  ^extend_transition_quote (^extend_A_quote fn b0 a)
    (^extend_P_quote fn b0 a mids bk r) (^extend_R_quote fn bk r)
    v (LENGTH h) p e q
Proof
  BETA_TAC >> strip_tac >> drule_all extend_snoc_cases >> strip_tac
  >- (drule_all (BETA_RULE extend_base_transition) >> simp[])
  >- (`MEM i.inst_opcode [INVOKE; RET; RETFMP; DRET]` by simp[] >>
      drule_all (BETA_RULE extend_frame_boundary_outside) >> strip_tac >>
      Cases_on `callee = fn` >> simp[] >>
      `fn_entry_label fn = SOME cs.vs_current_bb /\ enters_block fn cs q.bp_state`
        by metis_tac[] >>
      drule_all (BETA_RULE extend_function_entry_outside) >> simp[]) >>
  `MEM i.inst_opcode [INVOKE; RET; RETFMP; DRET]` by
    (Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
     drule_all extend_intret_opcode >> simp[]) >>
  drule_all (BETA_RULE extend_frame_boundary_outside) >> strip_tac >>
  Cases_on `f.cf_fn = fn` >> simp[] >>
  `active_inst fn f.cf_inst f.cf_state` by metis_tac[] >>
  drule_all (BETA_RULE extend_invoke_next_outside) >> simp[]
QED

Theorem extend_snoc_prefix[local]:
  lower_budget_path checked cfg root (h ++ [e]) m q ==>
  ?m' p. lower_budget_path checked cfg root h m' p
Proof
  disch_then (mp_tac o Q.SPEC `LENGTH (h:lower_budget_event list)` o
              MATCH_MP lower_budget_path_take) >>
  simp[TAKE_APPEND1] >> metis_tac[]
QED

val extend_path_transitions_quote = ``\A P R v D lo explicit ctx root.
  !h m p e m' q.
    lower_budget_path F (D,lo,explicit,ctx) root h m p /\
    lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) m' q ==>
    ^extend_transition_quote A P R v (LENGTH h) p e q``;

Theorem extend_live_or_restored[local]:
  ^extend_path_transitions_quote A P R v D lo explicit ctx root ==>
  !h m q n p i f t p'.
    lower_budget_path F (D,lo,explicit,ctx) root h m q /\
    n < LENGTH h /\ EL n h = BudgetStep n p i f (OK t) p' /\ A p ==>
    ^extend_live_quote A P v h q n \/ ?r. lower_history_restored h n r
Proof
  BETA_TAC >> disch_tac >> Induct_on `h` using SNOC_INDUCT
  >- simp[] >>
  pure_rewrite_tac[SNOC_APPEND] >> rpt gen_tac >> strip_tac >>
  drule extend_snoc_prefix >> strip_tac >>
  qpat_assum `!h m p e m' q. _` drule_all >> strip_tac >>
  rename1 `lower_budget_path F _ root h _ prev` >>
  Cases_on `n = LENGTH h`
  >- (`p = prev` by
        (drule_all lower_budget_path_at_base_step >> simp[TAKE_APPEND1] >>
         metis_tac[lower_budget_path_history_unique]) >>
      disj1_tac >> qpat_x_assum `n = LENGTH h` SUBST_ALL_TAC >>
      irule (BETA_RULE extend_live_start) >> metis_tac[]) >>
  `n < LENGTH h` by fs[] >>
  `EL n h = BudgetStep n p i f (OK t) p'` by metis_tac[extend_snoc_index] >>
  qpat_assum `!m q n p i f t p'. _` drule_all >>
  disch_then (DISJ_CASES_THEN assume_tac)
  >- (Cases_on `R prev`
      >- (disj2_tac >> qexists_tac `LENGTH h` >>
          match_mp_tac (Q.INST [`p` |-> `prev`] (BETA_RULE extend_live_finish)) >>
          fs[]) >>
      disj1_tac >>
      match_mp_tac (Q.INST [`p` |-> `prev`] (BETA_RULE extend_live_middle)) >> gvs[]) >>
  disj2_tac >> metis_tac[extend_restore_prefix]
QED

Theorem extend_protected_has_live[local]:
  ~P root /\ ^extend_path_transitions_quote A P R v D lo explicit ctx root ==>
  !h m q. lower_budget_path F (D,lo,explicit,ctx) root h m q /\ P q ==>
    ?n. ^extend_live_quote A P v h q n
Proof
  BETA_TAC >> strip_tac >> Induct_on `h` using SNOC_INDUCT
  >- (rpt gen_tac >> once_rewrite_tac[lower_budget_path_cases] >>
      simp[GSYM SNOC_APPEND] >> metis_tac[]) >>
  pure_rewrite_tac[SNOC_APPEND] >> rpt gen_tac >> strip_tac >>
  drule extend_snoc_prefix >> strip_tac >>
  rename1 `lower_budget_path F _ root h _ prev` >>
  qpat_assum `!h m p e m' q. _` drule_all >> strip_tac >>
  Cases_on `P prev`
  >- (`~R prev` by metis_tac[] >>
      qpat_assum `!m q. _` drule_all >> disch_then (qx_choose_then `n` assume_tac) >>
      qexists_tac `n` >>
      match_mp_tac (Q.INST [`p` |-> `prev`] (BETA_RULE extend_live_middle)) >> gvs[]) >>
  qexists_tac `LENGTH h` >>
  match_mp_tac (Q.INST [`p` |-> `prev`] (BETA_RULE extend_live_start)) >> fs[]
QED

Theorem extend_path_transitions[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk r v /\
  ALL_DISTINCT (fn_labels fn) /\ root.bp_stack = [] ==>
  ^extend_path_transitions_quote (^extend_A_quote fn b0 a)
    (^extend_P_quote fn b0 a mids bk r) (^extend_R_quote fn bk r)
    v D lo explicit ctx root
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all (BETA_RULE extend_snoc_transition) >> simp[]
QED

Theorem extend_live_window[local]:
  ^extend_live_quote A P v h q n /\
  (!i. active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA) ==>
  lower_history_window h q n
Proof
  BETA_TAC >> strip_tac >> simp[lower_history_window_def] >> disj2_tac >> disj2_tac >>
  simp[lower_history_restore_pending_def, lower_event_allocates_def] >>
  gen_tac >> strip_tac >> first_x_assum drule_all >> metis_tac[]
QED

Theorem lower_budget_extend_recorded_window:
  root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  n < LENGTH h /\ EL n h = BudgetStep n p i fuel (OK t) q /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  extend_dalloca_window p.bp_fn i p.bp_state ==>
  lower_history_window h last n
Proof
  simp[extend_dalloca_window_def] >> strip_tac >>
  drule (BETA_RULE extend_static_region) >> strip_tac >>
  `^extend_path_transitions_quote (^extend_A_quote p.bp_fn b0 p.bp_state.vs_inst_idx)
    (^extend_P_quote p.bp_fn b0 p.bp_state.vs_inst_idx mids bk r)
    (^extend_R_quote p.bp_fn bk r) v D lo explicit ctx root` by
    (BETA_TAC >> match_mp_tac (BETA_RULE extend_path_transitions) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (mp_tac o BETA_RULE o MATCH_MP (BETA_RULE (Q.INST
    [`A` |-> `^extend_A_quote p.bp_fn b0 p.bp_state.vs_inst_idx`,
     `P` |-> `^extend_P_quote p.bp_fn b0 p.bp_state.vs_inst_idx mids bk r`,
     `R` |-> `^extend_R_quote p.bp_fn bk r`] extend_live_or_restored)) o BETA_RULE) >>
  disch_then (qspecl_then [`h`,`marks`,`last`,`n`,`p`] mp_tac) >>
  simp[] >> disch_then (DISJ_CASES_THEN assume_tac)
  >- (match_mp_tac (BETA_RULE (Q.INST
         [`A` |-> `^extend_A_quote p.bp_fn b0 p.bp_state.vs_inst_idx`,
          `P` |-> `^extend_P_quote p.bp_fn b0 p.bp_state.vs_inst_idx mids bk r`,
          `q` |-> `last`] extend_live_window)) >>
      conj_tac >- fs[] >>
      qpat_assum `(last.bp_fn = p.bp_fn /\ _) /\ _`
        (CONJUNCTS_THEN ASSUME_TAC o CONJUNCT1) >>
      qx_gen_tac `j` >> strip_tac >>
      `active_inst p.bp_fn j last.bp_state` by metis_tac[] >>
      mp_tac (BETA_RULE (Q.INST
        [`fn` |-> `p.bp_fn`, `a` |-> `p.bp_state.vs_inst_idx`,
         `s` |-> `last.bp_state`, `i` |-> `j`] extend_protected_opcode_exclusions)) >>
      (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[]))) >> simp[]) >>
  pure_rewrite_tac[lower_history_window_def] >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

Theorem lower_budget_extend_pending_opening:
  root.bp_stack = [] /\
  fn_entry_label root.bp_fn = SOME root.bp_state.vs_current_bb /\
  root.bp_state.vs_inst_idx = 0 /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  ALL_DISTINCT (fn_labels q.bp_fn) /\
  extend_restore_ok q.bp_fn.fn_blocks b0 a mids bk r /\
  ^extend_protected_quote q.bp_fn b0 a mids bk r q.bp_state /\
  (!i. active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA) ==>
  ?n p i f t p'.
    lower_history_restore_pending h q n /\
    EL n h = BudgetStep n p i f (OK t) p' /\
    i.inst_opcode = DALLOCA /\ p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
    lookup_block p.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME b0 /\
    p.bp_state.vs_inst_idx = a
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS o BETA_RULE) >>
  drule (BETA_RULE extend_static_region) >> strip_tac >>
  `~(^extend_P_quote q.bp_fn b0 a mids bk r root)` by
    (BETA_TAC >> Cases_on `root.bp_fn = q.bp_fn` >> simp[] >>
     rpt strip_tac >>
     `b = HD q.bp_fn.fn_blocks` by
       (qpat_x_assum `fn_entry_label _ = _` mp_tac >>
        simp[fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
        strip_tac >> `MEM (HD q.bp_fn.fn_blocks) q.bp_fn.fn_blocks` by
          (Cases_on `q.bp_fn.fn_blocks` >> gvs[]) >>
        metis_tac[MEM_lookup_block, fn_labels_def, optionTheory.SOME_11]) >>
     Cases_on `b0 = bk` >> gvs[]) >>
  mp_tac (BETA_RULE (Q.INST
    [`A` |-> `^extend_A_quote q.bp_fn b0 a`, `P` |-> `^extend_P_quote q.bp_fn b0 a mids bk r`,
     `R` |-> `^extend_R_quote q.bp_fn bk r`] extend_protected_has_live)) >>
  impl_tac >-
    (conj_tac >- (pop_assum mp_tac >> BETA_TAC >> simp[]) >>
     match_mp_tac (BETA_RULE (Q.INST [`fn` |-> `q.bp_fn`] extend_path_transitions)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`h`, `marks`, `q`] mp_tac) >>
  impl_tac >- (BETA_TAC >> simp[]) >>
  disch_then (qx_choose_then `n` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?p i f t p'. _` (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `p`, `i`, `f`, `t`, `p'`] >>
  fs[lower_history_restore_pending_def, lower_event_allocates_def] >>
  rpt strip_tac >>
  qpat_assum `!j. n < j /\ j < LENGTH h ==> _` drule_all >>
  simp[]
QED

Theorem lower_budget_extend_pending_cursor:
  root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  n < LENGTH h /\
  (!j. n < j /\ j < LENGTH h ==> ~lower_event_sets_fmp (EL j h)) /\
  EL n h = BudgetStep n p i fuel (OK t) p' /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\
  extend_restore_ok p.bp_fn.fn_blocks b0 a mids bk r /\
  lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME b0 /\
  p.bp_state.vs_inst_idx = a ==>
  q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
  ^extend_protected_quote p.bp_fn b0 a mids bk r q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule (BETA_RULE extend_static_region) >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`A` |-> `^extend_A_quote p.bp_fn b0 a`, `P` |-> `^extend_P_quote p.bp_fn b0 a mids bk r`,
     `R` |-> `^extend_R_quote p.bp_fn bk r`] extend_live_or_restored)) >>
  impl_tac >-
    (match_mp_tac (BETA_RULE (Q.INST [`fn` |-> `p.bp_fn`] extend_path_transitions)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`h`, `marks`, `q`, `n`, `p`, `i`, `fuel`, `t`, `p'`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC))
  >- gvs[] >>
  fs[lower_history_restored_def] >>
  rename1 `EL close_idx h = BudgetStep close_idx rp ri rf (OK rt) rq` >>
  qpat_x_assum `!j. n < j /\ j < LENGTH h ==> _` (qspec_then `close_idx` mp_tac) >>
  simp[lower_event_sets_fmp_def]
QED

Theorem extend_finish_on_path[local]:
  ~P root /\ ^extend_path_transitions_quote A P R v D lo explicit ctx root /\
  lower_budget_path F (D,lo,explicit,ctx) root h m p /\
  lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) m' q /\ P p /\ R p ==>
  ?n. lower_history_restored (h ++ [e]) n (LENGTH h)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE extend_protected_has_live) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> disch_then drule_all >>
  disch_then (qx_choose_then `n` assume_tac) >> qexists_tac `n` >>
  match_mp_tac (BETA_RULE extend_live_finish) >>
  qpat_assum `!h m p e m' q. _` drule_all >> fs[]
QED

Theorem extend_restore_at_cursor[local]:
  ^extend_static_quote fn.fn_blocks b0 a mids bk k v /\
  ALL_DISTINCT (fn_labels fn) /\ root.bp_stack = [] /\
  fn_entry_label root.bp_fn = SOME start.vs_current_bb /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h m p /\
  lower_budget_path F (D,lo,explicit,ctx) root (h ++ [e]) m' q /\
  ^extend_R_quote fn bk k p /\ active_inst p.bp_fn i p.bp_state ==>
  ?n. lower_history_restored (h ++ [e]) n (LENGTH h)
Proof
  BETA_TAC >> strip_tac >>
  `active_inst fn i p.bp_state` by metis_tac[] >>
  `^extend_protected_quote fn b0 a mids bk k p.bp_state` by
    (BETA_TAC >> drule_all (BETA_RULE extend_cursor_opcodes) >> simp[]) >>
  `~(^extend_P_quote fn b0 a mids bk k root)` by
    (BETA_TAC >> Cases_on `root.bp_fn = fn` >> simp[] >>
     `fn_entry_label fn = SOME start.vs_current_bb /\ enters_block fn start root.bp_state`
       by metis_tac[] >>
     drule_all (BETA_RULE extend_function_entry_outside) >> simp[]) >>
  rule_assum_tac BETA_RULE >>
  match_mp_tac (BETA_RULE (Q.INST
    [`A` |-> `^extend_A_quote fn b0 a`, `P` |-> `^extend_P_quote fn b0 a mids bk k`,
     `R` |-> `^extend_R_quote fn bk k`] extend_finish_on_path)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac (BETA_RULE extend_path_transitions) >> rpt conj_tac >>
      first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem extend_setfmp_prefix[local]:
  root.bp_stack = [] /\ lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
  ?m p m' q i.
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE r h) m p /\
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE r h ++ [EL r h]) m' q /\
    active_inst p.bp_fn i p.bp_state /\ i.inst_opcode = SETFMP
Proof
  strip_tac >> drule_all lower_budget_path_index_step >> strip_tac >>
  drule_all extend_snoc_cases >> strip_tac >> gs[lower_event_sets_fmp_def] >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem lower_budget_setfmp_recorded_restore:
  root.bp_stack = [] /\ MEM root.bp_fn ctx.ctx_functions /\
  fn_entry_label root.bp_fn = SOME start.vs_current_bb /\
  enters_block root.bp_fn start root.bp_state /\
  lower_budget_path F (D,lo,explicit,ctx) root h marks last /\
  (!fn. MEM fn ctx.ctx_functions ==> ALL_DISTINCT (fn_labels fn)) /\
  (!fn bk k. MEM fn ctx.ctx_functions /\ MEM bk fn.fn_blocks /\
    k < LENGTH bk.bb_instructions /\
    (EL k bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 a mids. extend_restore_ok fn.fn_blocks b0 a mids bk k) /\
  r < LENGTH h /\ lower_event_sets_fmp (EL r h) ==>
  ?n. lower_history_restored h n r
Proof
  strip_tac >> drule_all extend_setfmp_prefix >> strip_tac >>
  `MEM p.bp_fn ctx.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
  `ALL_DISTINCT (fn_labels p.bp_fn)` by metis_tac[] >>
  drule_all extend_cursor_fetch >> strip_tac >>
  `?b0 a mids. extend_restore_ok p.bp_fn.fn_blocks b0 a mids b p.bp_state.vs_inst_idx` by
    (qpat_assum `!fn bk k. _`
       (qspecl_then [`p.bp_fn`,`b`,`p.bp_state.vs_inst_idx`] mp_tac) >> fs[]) >>
  pop_assum strip_assume_tac >> drule (BETA_RULE extend_static_region) >> strip_tac >>
  `?n. lower_history_restored (TAKE r h ++ [EL r h]) n (LENGTH (TAKE r h))` by
    (match_mp_tac (BETA_RULE (Q.INST
       [`fn` |-> `p.bp_fn`, `bk` |-> `b`, `k` |-> `p.bp_state.vs_inst_idx`]
       extend_restore_at_cursor)) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  `TAKE r h ++ [EL r h] = TAKE (SUC r) h` by simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >>
  `LENGTH (TAKE r h) = r` by simp[LENGTH_TAKE] >>
  metis_tac[extend_restore_prefix, TAKE_DROP]
QED

Theorem lower_budget_extend_next_control:
  extend_restore_ok fn.fn_blocks b0 a mids bk r /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel ctx i s = OK u /\ t = u with vs_inst_idx := SUC s.vs_inst_idx ==>
  (^extend_protected_quote fn b0 a mids bk r t <=>
    ^extend_at_quote fn b0 a s \/
    (^extend_protected_quote fn b0 a mids bk r s /\ ~(^extend_at_quote fn bk r s))) /\
  (!v. (EL a b0.bb_instructions).inst_outputs = [v] /\
    ^extend_protected_quote fn b0 a mids bk r s /\ ~(^extend_at_quote fn bk r s) ==>
    ^extend_clean_quote v i /\ lookup_var v t = lookup_var v s)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (BETA_RULE extend_static_region)) >>
  mp_tac (BETA_RULE (SPEC_ALL extend_next_observations)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (assume_tac o CONJUNCT2 o CONJUNCT2)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `w` >> strip_tac >> `w = v` by metis_tac[listTheory.CONS_11] >>
  qpat_x_assum `t = _` SUBST_ALL_TAC >>
  qpat_x_assum `w = v` SUBST_ALL_TAC >> fs[]
QED

Theorem lower_budget_extend_block_control:
  extend_restore_ok fn.fn_blocks b0 a mids bk r /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u /\
  ~u.vs_halted /\ enters_block fn u t ==>
  (^extend_protected_quote fn b0 a mids bk r s <=>
    ^extend_protected_quote fn b0 a mids bk r t) /\
  (^extend_protected_quote fn b0 a mids bk r t ==>
    t.vs_vars = u.vs_vars /\
    ?dst. lookup_block u.vs_current_bb fn.fn_blocks = SOME dst /\
      b0 <> bk /\ (MEM dst mids \/ dst = bk))
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (BETA_RULE extend_static_region)) >>
  mp_tac (BETA_RULE (SPEC_ALL extend_jump_protected)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> qpat_assum `enters_block _ _ _` (strip_assume_tac o MATCH_MP extend_enter_control) >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME dst` >>
  mp_tac (BETA_RULE (Q.INST [`b` |-> `dst`, `s` |-> `u`] (SPEC_ALL extend_entered_protected))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> conj_tac >- metis_tac[optionTheory.SOME_11] >>
  qexists_tac `dst` >> metis_tac[MEM]
QED

Theorem lower_budget_extend_entry_outside:
  extend_restore_ok fn.fn_blocks b0 a mids bk r /\
  ALL_DISTINCT (fn_labels fn) /\ fn_entry_label fn = SOME s.vs_current_bb /\
  enters_block fn s t ==>
  ~(^extend_protected_quote fn b0 a mids bk r t)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (BETA_RULE extend_static_region)) >>
  mp_tac (BETA_RULE (SPEC_ALL extend_function_entry_outside)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem lower_budget_extend_call_resume_outside:
  extend_restore_ok fn.fn_blocks b0 a mids bk r /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn call_inst s /\
  call_inst.inst_opcode = INVOKE /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx ==>
  ~(^extend_protected_quote fn b0 a mids bk r t)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (BETA_RULE extend_static_region)) >>
  mp_tac (BETA_RULE (SPEC_ALL extend_invoke_next_outside)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem lower_budget_extend_cursor_opcodes:
  extend_restore_ok fn.fn_blocks b0 a mids bk r /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s ==>
  ?v. (EL a b0.bb_instructions).inst_outputs = [v] /\
    ((^extend_at_quote fn b0 a s) ==> i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) /\
    ((^extend_at_quote fn bk r s) ==>
      i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\
      ^extend_protected_quote fn b0 a mids bk r s) /\
    ((^extend_protected_quote fn b0 a mids bk r s) /\
       ~(^extend_at_quote fn bk r s) ==> ^extend_clean_quote v i)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP (BETA_RULE extend_static_region)) >>
  drule_all (BETA_RULE extend_cursor_opcodes) >> strip_tac >>
  qexists_tac `v` >> simp[]
QED
