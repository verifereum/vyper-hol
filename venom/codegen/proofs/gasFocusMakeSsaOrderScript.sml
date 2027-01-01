Theory gasFocusMakeSsaOrder
Ancestors
  gasEvents gasEventsBlockLockstep makeSsaOrder makeSsaOrderExec makeSsaOrderCtx o1MakeSsaParams
  dftIndexedExec dftCommutation dftRunRel dftScheduleOrder dftSsaPreserve dftWf fmpStepContract o1PassLift
  venomExecSemantics venomExecProofs venomInst venomWf venomState
  instIdxIndep runInstsProps stateFrame list rich_list passSimulationProps passSimulationDefs venomFnInstsProofs

Definition gas_events_suffix_def:
  (gas_events_suffix fuel C owner [] s = []) /\
  (gas_events_suffix fuel C owner (i::xs) s =
    gas_events_step fuel C owner i s ++
    (case step_inst fuel C i s of
       OK t => if is_terminator i.inst_opcode then []
               else gas_events_suffix fuel C owner xs
                      (t with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => []))
End

Triviality gas_events_suffix_boundary:
  !xs s. DROP s.vs_inst_idx bb.bb_instructions = xs ==>
  gas_events_block fuel C owner bb s = gas_events_suffix fuel C owner xs s
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (fs[DROP_EQ_NIL] >> simp[Once gas_events_block_def, get_instruction_def,
       gas_events_suffix_def]) >>
  sg `s.vs_inst_idx < LENGTH bb.bb_instructions` >-
    (qpat_x_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  `get_instruction bb s.vs_inst_idx = SOME h` by
    (fs[DROP_CONS_EL, get_instruction_def]) >>
  drule gas_events_block_at >>
  disch_then (qspecl_then [`fuel`, `C`, `owner`] (fn th => once_rewrite_tac [th])) >>
  simp[gas_events_suffix_def] >>
  Cases_on `step_inst fuel C h s` >> simp[] >>
  Cases_on `is_terminator h.inst_opcode` >> simp[] >>
  first_x_assum irule >> fs[DROP_CONS_EL]
QED

Triviality gas_events_step_param_update:
  (!v. MEM (Var v) i.inst_operands ==> p <> v) ==>
  gas_events_step fuel C owner i (update_var p x s with vs_inst_idx := k) =
  gas_events_step fuel C owner i s
Proof
  strip_tac >> simp[Once gas_events_step_def, Ntimes gas_events_step_def 1] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME call` >> PairCases_on `call` >>
  Cases_on `lookup_function call0 C.ctx_functions` >> simp[] >>
  `!v. MEM (Var v) call1 ==> p <> v` by
    (fs[decode_invoke_def, AllCaseEqs()] >> metis_tac[MEM]) >>
  `!ops st. eval_operands ops (st with vs_inst_idx := k) = eval_operands ops st` by
    (Induct >> simp[eval_operands_def] >> Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `eval_operands call1 (update_var p x s) = eval_operands call1 s` by
    (irule eval_operands_update_var >> simp[] >> metis_tac[]) >>
  simp[] >> Cases_on `eval_operands call1 s` >> simp[] >>
  `!f a. setup_callee f a (update_var p x s with vs_inst_idx := k) =
         setup_callee f a s` by
    (rpt gen_tac >> irule setup_callee_execution_frame >>
     simp[execution_frame_def, update_var_def]) >>
  simp[]
QED

Triviality gas_events_param_swap:
  is_param_opcode p.inst_opcode /\ inst_wf p /\
  (!idx. p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
    w2n idx < LENGTH s.vs_params) /\
  ~is_terminator i.inst_opcode /\
  (!out. MEM out p.inst_outputs ==>
     ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) ==>
  gas_events_suffix fuel C owner (i::p::tail) s =
  gas_events_suffix fuel C owner (p::i::tail) s
Proof
  strip_tac >>
  `?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]` by
    (fs[is_param_opcode_iff] >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `~is_terminator p.inst_opcode /\ p.inst_opcode <> GAS /\ p.inst_opcode <> INVOKE` by
    (fs[is_param_opcode_iff] >> gvs[is_terminator_def]) >>
  `!v. MEM (Var v) i.inst_operands ==> out <> v` by (fs[] >> metis_tac[]) >>
  `~MEM out i.inst_outputs` by fs[] >>
  qabbrev_tac `v = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  `step_inst fuel C p s = OK (update_var out v s)` by
    (simp[Abbr `v`] >> irule make_ssa_param_step >> simp[]) >>
  `!st. gas_events_step fuel C owner p st = []` by
    simp[Once gas_events_step_def] >>
  `gas_events_step fuel C owner i (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx) =
   gas_events_step fuel C owner i s` by
    (irule gas_events_step_param_update >> simp[]) >>
  simp[gas_events_suffix_def] >>
  Cases_on `?t. step_inst fuel C i s = OK t`
  >- (qpat_x_assum `?t. _` strip_assume_tac >>
      `t.vs_params = s.vs_params /\ t.vs_return_pc_token = s.vs_return_pc_token` by
        metis_tac[make_ssa_step_ok_param_fields] >>
      `step_inst fuel C p (t with vs_inst_idx := SUC s.vs_inst_idx) =
       OK (update_var out v (t with vs_inst_idx := SUC s.vs_inst_idx))` by
        (mp_tac (Q.INST [`s` |-> `t with vs_inst_idx := SUC s.vs_inst_idx`]
          make_ssa_param_step) >> simp[Abbr `v`]) >>
      `step_inst fuel C i (update_var out v s) = OK (update_var out v t)` by
        (irule step_inst_ok_frame >> simp[] >> metis_tac[]) >>
      `step_inst fuel C i (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx) =
       OK (update_var out v t with vs_inst_idx := SUC s.vs_inst_idx)` by
        (irule dft_step_ok_idx >> simp[]) >>
      gvs[gas_events_suffix_def, update_var_def, gas_events_step_def]) >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (qpat_x_assum `~(?t. step_inst fuel C i s = OK t)` mp_tac >>
      simp[] >> strip_tac >>
      `step_inst fuel C i (update_var out v s) = step_inst fuel C i s` by
        (mp_tac (Q.INST [`r` |-> `step_inst fuel C i s`, `value` |-> `v`]
           dft_invoke_stopping_update) >> simp[]) >>
      `step_inst fuel C i (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx) =
       step_inst fuel C i s` by
        (mp_tac (Q.INST [`r` |-> `step_inst fuel C i s`,
                         `s` |-> `update_var out v s`, `n` |-> `SUC s.vs_inst_idx`]
           dft_invoke_stopping_idx) >> simp[] >> metis_tac[]) >>
      Cases_on `step_inst fuel C i s` >> gvs[]) >>
  drule_all step_inst_frame >>
  disch_then (qspecl_then [`fuel`, `C`, `s`, `v`] assume_tac) >>
  qspecl_then [`fuel`, `C`, `i`, `update_var out v s`, `SUC s.vs_inst_idx`] mp_tac
    step_inst_idx_indep >>
  Cases_on `step_inst fuel C i s` >>
  gvs[map_result_state_def, exec_result_map_def]
QED

Triviality gas_events_suffix_cons:
  (~is_terminator i.inst_opcode ==>
    !t. step_inst fuel C i s = OK t ==>
      gas_events_suffix fuel C owner xs (t with vs_inst_idx := SUC s.vs_inst_idx) =
      gas_events_suffix fuel C owner ys (t with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  gas_events_suffix fuel C owner (i::xs) s = gas_events_suffix fuel C owner (i::ys) s
Proof
  Cases_on `step_inst fuel C i s` >>
  simp[gas_events_suffix_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
QED

Triviality gas_events_param_extract:
  !pre s.
    is_param_opcode p.inst_opcode /\ inst_wf p /\
    (!idx. p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
      w2n idx < LENGTH s.vs_params) /\
    EVERY (\i. ~is_terminator i.inst_opcode /\
      !out. MEM out p.inst_outputs ==>
        ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) pre ==>
    gas_events_suffix fuel C owner (pre ++ p::post) s =
    gas_events_suffix fuel C owner (p::(pre ++ post)) s
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `gas_events_suffix fuel C owner (h::(pre ++ p::post)) s =
   gas_events_suffix fuel C owner (h::p::(pre ++ post)) s` by
    (irule gas_events_suffix_cons >> rpt strip_tac >>
     drule_all make_ssa_step_ok_param_fields >> strip_tac >>
     first_x_assum irule >> simp[]) >>
  drule_all gas_events_param_swap >>
  disch_then (qspec_then `pre ++ post` assume_tac) >> simp_tac std_ss [GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]
QED

Triviality gas_events_order_bubbles:
  !xs ys.
  dft_head_bubbles
    (\i p. is_param_opcode p.inst_opcode /\ ~is_terminator i.inst_opcode /\
      !out. MEM out p.inst_outputs ==>
        ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) xs ys ==>
  !s. EVERY (\p. is_param_opcode p.inst_opcode ==>
      inst_wf p /\ !idx. p.inst_opcode <> RETPC_PARAM /\
        p.inst_operands = [Lit idx] ==> w2n idx < LENGTH s.vs_params) xs ==>
    gas_events_suffix fuel C owner xs s = gas_events_suffix fuel C owner ys s
Proof
  ho_match_mp_tac dft_head_bubbles_ind >> simp[] >> rpt strip_tac >>
  `gas_events_suffix fuel C owner (pre ++ p::post) s =
   gas_events_suffix fuel C owner (p::(pre ++ post)) s` by
    (Cases_on `pre = []` >- simp[] >>
     irule gas_events_param_extract >>
     Cases_on `pre` >> gvs[] >> metis_tac[]) >>
  simp_tac std_ss [GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[] >> irule gas_events_suffix_cons >> rpt strip_tac >>
  drule_all make_ssa_step_ok_param_fields >> strip_tac >>
  first_x_assum irule >> simp[]
QED

Triviality gas_events_order_run_block:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  (!p idx. MEM p bb.bb_instructions /\ is_param_opcode p.inst_opcode /\
     p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params) ==>
  (case eval_phis s bb.bb_instructions of
     OK u => gas_events_block fuel C owner bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | _ => []) =
  (case eval_phis s (make_ssa_order_block bb).bb_instructions of
     OK u => gas_events_block fuel C owner (make_ssa_order_block bb)
       (u with vs_inst_idx := phi_prefix_length (make_ssa_order_block bb).bb_instructions)
   | _ => [])
Proof
  strip_tac >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  drule make_ssa_order_block_phi_split >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI)
    (make_ssa_order_block (bb with bb_instructions := rest)).bb_instructions` by
    simp[make_ssa_order_block_every_inst] >>
  `!xs. EVERY (\i. i.inst_opcode = PHI) xs ==> phi_prefix_length xs = LENGTH xs` by
    (Induct >> simp[phi_prefix_length_def]) >>
  simp[dft_eval_phis_append, dft_phi_prefix_append] >>
  Cases_on `eval_phis s phis` >> simp[] >>
  rename1 `eval_phis s phis = OK u` >>
  `u.vs_params = s.vs_params` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_params`) >> simp[]) >>
  `gas_events_block fuel C owner bb (u with vs_inst_idx := LENGTH phis) =
    gas_events_suffix fuel C owner rest (u with vs_inst_idx := LENGTH phis)` by
    (irule gas_events_suffix_boundary >> simp[DROP_APPEND]) >>
  `gas_events_block fuel C owner (make_ssa_order_block bb) (u with vs_inst_idx := LENGTH phis) =
    gas_events_suffix fuel C owner (make_ssa_order_block (bb with bb_instructions := rest)).bb_instructions
      (u with vs_inst_idx := LENGTH phis)` by
    (irule gas_events_suffix_boundary >> simp[DROP_APPEND]) >>
  asm_rewrite_tac[] >> irule gas_events_order_bubbles >>
  reverse conj_tac
  >- (mp_tac (Q.INST [`bb` |-> `bb with bb_instructions := rest`]
       make_ssa_order_phi_free_bubbles) >> simp[] >>
      `ALL_DISTINCT bb.bb_instructions` by
        metis_tac[wf_fn_block_inst_ids_distinct, ALL_DISTINCT_MAP] >>
      `ALL_DISTINCT rest` by
        (qpat_x_assum `ALL_DISTINCT bb.bb_instructions` mp_tac >>
         simp[ALL_DISTINCT_APPEND]) >>
      simp[] >>
      impl_tac
      >- (rpt strip_tac >>
          `id_before bb.bb_instructions i p` by simp[id_before_append] >>
          `i.inst_opcode <> PHI` by
            (qpat_x_assum `id_before rest i p` (strip_assume_tac o MATCH_MP id_before_mem) >>
             fs[EVERY_MEM]) >>
          `~is_pseudo i.inst_opcode` by simp[is_pseudo_param_or_phi] >>
          metis_tac[make_ssa_order_later_param_disjoint]) >>
      simp[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM p bb.bb_instructions` by simp[] >>
  fs[fn_inst_wf_def] >> metis_tac[]
QED

Triviality gas_events_order_ctx_suffix:
  !xs s.
    (!i t. MEM i xs ==>
      gas_events_step fuel C owner i t =
        gas_events_step fuel (ordered_ctx C) owner i t /\
      (step_inst fuel C i t = step_inst fuel (ordered_ctx C) i t \/
       frame_result_rel (step_inst fuel C i t) (step_inst fuel (ordered_ctx C) i t))) ==>
    gas_events_suffix fuel C owner xs s =
    gas_events_suffix fuel (ordered_ctx C) owner xs s
Proof
  Induct >> simp[gas_events_suffix_def] >> rpt strip_tac >>
  qpat_assum `!i t. _ ==> _`
    (qspecl_then [`h`, `s`] (mp_tac o SIMP_RULE bool_ss [])) >>
  strip_tac
  >- simp[] >>
  qpat_x_assum `frame_result_rel _ _` mp_tac >>
  Cases_on `step_inst fuel C h s` >>
  Cases_on `step_inst fuel (ordered_ctx C) h s` >>
  simp[frame_result_rel_def]
QED

Triviality gas_events_order_ctx_block:
  (!i t. MEM i bb.bb_instructions ==>
    gas_events_step fuel C owner i t =
      gas_events_step fuel (ordered_ctx C) owner i t /\
    (step_inst fuel C i t = step_inst fuel (ordered_ctx C) i t \/
     frame_result_rel (step_inst fuel C i t) (step_inst fuel (ordered_ctx C) i t))) ==>
  gas_events_block fuel C owner bb s =
  gas_events_block fuel (ordered_ctx C) owner bb s
Proof
  strip_tac >>
  `!D. gas_events_block fuel D owner bb s =
    gas_events_suffix fuel D owner (DROP s.vs_inst_idx bb.bb_instructions) s` by
    (gen_tac >> irule gas_events_suffix_boundary >> simp[]) >>
  asm_rewrite_tac[] >> irule gas_events_order_ctx_suffix >>
  metis_tac[MEM_DROP_IMP]
QED

Triviality gas_events_order_ctx_invoke:
  ctx_invoke_param_arity_ok C /\ MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
  (!f t. MEM f C.ctx_functions /\ make_ssa_params_in_range f t ==>
    gas_events_blocks fuel C f t = gas_events_blocks fuel (ordered_ctx C) (ordered_fn f) t) ==>
  gas_events_step fuel C owner i s = gas_events_step fuel (ordered_ctx C) owner i s
Proof
  strip_tac >> simp[gas_events_step_def, lookup_function_map] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME call` >> PairCases_on `call` >>
  Cases_on `lookup_function call0 C.ctx_functions` >> simp[] >>
  rename1 `lookup_function call0 C.ctx_functions = SOME callee` >>
  Cases_on `eval_operands call1 s` >> simp[] >>
  `!args. setup_callee (ordered_fn callee) args s = setup_callee callee args s` by
    (gen_tac >> irule setup_callee_entry_label >> simp[]) >>
  simp[] >> Cases_on `setup_callee callee x s` >> simp[] >>
  metis_tac[make_ssa_params_in_range_callee, lookup_function_MEM]
QED

Triviality gas_events_continue:
  (r = r' \/ frame_result_rel r r') /\
  (!t. r = OK t ==> events t = events' t) ==>
  (case r of OK t => if t.vs_halted then [] else events t | _ => []) =
  (case r' of OK t => if t.vs_halted then [] else events' t | _ => [])
Proof
  Cases_on `r` >> Cases_on `r'` >> simp[frame_result_rel_def]
QED

Theorem make_ssa_order_ctx_gas_events:
  ctx_invoke_param_arity_ok C /\
  EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C.ctx_functions ==>
  !fuel fn s. MEM fn C.ctx_functions /\ make_ssa_params_in_range fn s ==>
    gas_events_blocks fuel C fn s = gas_events_blocks fuel (ordered_ctx C) (ordered_fn fn) s
Proof
  strip_tac >> Induct >- simp[Once gas_events_blocks_def, Ntimes gas_events_blocks_def 1] >>
  rpt strip_tac >>
  simp[gas_events_blocks_run_block, lookup_block_map, make_ssa_order_block_label] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by fs[EVERY_MEM] >>
  `!i t. MEM i bb.bb_instructions ==>
    gas_events_step fuel C fn.fn_name i t =
      gas_events_step fuel (ordered_ctx C) fn.fn_name i t /\
    (step_inst fuel C i t = step_inst fuel (ordered_ctx C) i t \/
     frame_result_rel (step_inst fuel C i t) (step_inst fuel (ordered_ctx C) i t))` by
    (rpt gen_tac >> strip_tac >>
     `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
     conj_tac
     >- (irule gas_events_order_ctx_invoke >> simp[] >> metis_tac[]) >>
     irule make_ssa_order_ctx_step >> simp[] >>
     conj_tac >- metis_tac[make_ssa_order_ctx_run_blocks] >>
     qexists_tac `fn` >> simp[]) >>
  `!u. gas_events_block fuel C fn.fn_name bb u =
              gas_events_block fuel (ordered_ctx C) fn.fn_name bb u` by
    (rpt gen_tac >> irule gas_events_order_ctx_block >> simp[]) >>
  `(!p idx. MEM p bb.bb_instructions /\ is_param_opcode p.inst_opcode /\
     p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params)` by
    (fs[make_ssa_params_in_range_def, is_param_opcode_iff] >> metis_tac[MEM_fn_insts]) >>
  `(case eval_phis s bb.bb_instructions of
      OK u => gas_events_block fuel (ordered_ctx C) fn.fn_name bb
                (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    | _ => []) =
   (case eval_phis s (make_ssa_order_block bb).bb_instructions of
      OK u => gas_events_block fuel (ordered_ctx C) fn.fn_name (make_ssa_order_block bb)
        (u with vs_inst_idx := phi_prefix_length (make_ssa_order_block bb).bb_instructions)
    | _ => [])` by (irule gas_events_order_run_block >> metis_tac[]) >>
  `(case eval_phis s bb.bb_instructions of
      OK u => gas_events_block fuel C fn.fn_name bb
                (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    | _ => []) =
   (case eval_phis s (make_ssa_order_block bb).bb_instructions of
      OK u => gas_events_block fuel (ordered_ctx C) fn.fn_name (make_ssa_order_block bb)
        (u with vs_inst_idx := phi_prefix_length (make_ssa_order_block bb).bb_instructions)
    | _ => [])` by
    (qpat_x_assum `_ = (case eval_phis s (make_ssa_order_block bb).bb_instructions of _ => _)`
      (once_rewrite_tac o single o SYM) >>
     Cases_on `eval_phis s bb.bb_instructions` >> simp[]) >>
  asm_rewrite_tac[] >> AP_TERM_TAC >>
  irule gas_events_continue >> conj_tac
  >- (rpt strip_tac >>
      `t.vs_params = s.vs_params` by metis_tac[make_ssa_run_block_ok_params] >>
      `make_ssa_params_in_range fn t` by (fs[make_ssa_params_in_range_def] >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  sg `run_block fuel C bb s = run_block fuel (ordered_ctx C) bb s \/
      frame_result_rel (run_block fuel C bb s) (run_block fuel (ordered_ctx C) bb s)`
  >- (irule make_ssa_order_ctx_run_block >> metis_tac[]) >>
  drule_all (Q.INST [`C` |-> `ordered_ctx C`] make_ssa_order_run_block) >>
  metis_tac[frame_result_rel_trans]
QED

Theorem make_ssa_order_gas_events:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\
  make_ssa_params_in_range f0 s ==>
  !fuel. gas_events_blocks fuel X f0 s =
    gas_events_blocks fuel X
      (f0 with fn_blocks := MAP make_ssa_order_block f0.fn_blocks) s
Proof
  strip_tac >> gen_tac >>
  qpat_x_assum `make_ssa_params_in_range f0 s` mp_tac >>
  qid_spec_tac `s` >> qid_spec_tac `fuel` >>
  Induct >- simp[Once gas_events_blocks_def, Ntimes gas_events_blocks_def 1] >>
  rpt strip_tac >>
  simp[gas_events_blocks_run_block, lookup_block_map, make_ssa_order_block_label] >>
  Cases_on `lookup_block s.vs_current_bb f0.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `MEM bb f0.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `(!p idx. MEM p bb.bb_instructions /\ is_param_opcode p.inst_opcode /\
     p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params)` by
    (fs[make_ssa_params_in_range_def, is_param_opcode_iff] >> metis_tac[MEM_fn_insts]) >>
  `(case eval_phis s bb.bb_instructions of
      OK u => gas_events_block fuel X f0.fn_name bb
                (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    | _ => []) =
   (case eval_phis s (make_ssa_order_block bb).bb_instructions of
      OK u => gas_events_block fuel X f0.fn_name (make_ssa_order_block bb)
        (u with vs_inst_idx := phi_prefix_length (make_ssa_order_block bb).bb_instructions)
    | _ => [])` by (irule gas_events_order_run_block >> metis_tac[]) >>
  asm_rewrite_tac[] >> AP_TERM_TAC >>
  irule gas_events_continue >> conj_tac
  >- (rpt strip_tac >>
      `t.vs_params = s.vs_params` by metis_tac[make_ssa_run_block_ok_params] >>
      `make_ssa_params_in_range f0 t` by
        (fs[make_ssa_params_in_range_def] >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  irule make_ssa_order_run_block >> metis_tac[]
QED
