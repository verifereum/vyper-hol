Theory makeSsaOrderExec
Ancestors
  o1PassLift dftIndexedExec dftCommutation venomExecSemantics venomInst
  venomState venomWf venomInstProps venomInstProofs1 fnFrameBoundaryInvoke
  runInstsProps instIdxIndep dftRunRel dftScheduleOrder dftSsaPreserve
  stateFrame list sorting makeSsaOrder makeSsaOrderBasic makeSsaCurrentProps
  dftCorrectness
  passSharedDefs pred_set dftWf venomFnInstsProofs passSimulationProps
  venomExecProofs simplifyCfgMergeRuns fmpStepContract

Theorem make_ssa_param_step:
  is_param_opcode p.inst_opcode /\
  p.inst_operands = [Lit idx] /\ p.inst_outputs = [out] /\
  (p.inst_opcode <> RETPC_PARAM ==> w2n idx < LENGTH s.vs_params) ==>
  step_inst fuel C p s =
  OK (update_var out (if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                      else EL (w2n idx) s.vs_params) s)
Proof
  simp[is_param_opcode_iff] >> rpt strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs]
QED

Theorem make_ssa_step_ok_param_fields:
  ~is_terminator i.inst_opcode /\ step_inst fuel C i s = OK t ==>
  t.vs_params = s.vs_params /\ t.vs_return_pc_token = s.vs_return_pc_token
Proof
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
      simp[Once step_inst_def, AllCaseEqs()] >> strip_tac >>
      drule invoke_bind_frame_fields >>
      disch_then (mp_tac o Q.AP_TERM `\x:venom_state. (x.vs_params,x.vs_return_pc_token)`) >>
      Cases_on `ret.iret_adopt_fmp` >>
      simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  gvs[step_inst_non_invoke] >>
  drule_all step_inst_base_preserves_all >> simp[]
QED

Theorem make_ssa_param_suffix_swap_ok[local]:
  is_param_opcode p.inst_opcode /\
  p.inst_operands = [Lit idx] /\ p.inst_outputs = [out] /\
  (p.inst_opcode <> RETPC_PARAM ==> w2n idx < LENGTH s.vs_params) /\
  ~is_terminator i.inst_opcode /\ ~MEM (Var out) i.inst_operands /\
  ~MEM out i.inst_outputs /\ step_inst fuel C i s = OK t ==>
  dft_exec_suffix fuel C (i::p::tail) s = dft_exec_suffix fuel C (p::i::tail) s
Proof
  strip_tac >>
  `~is_terminator p.inst_opcode` by
    (fs[is_param_opcode_iff] >> gvs[is_terminator_def]) >>
  drule_all make_ssa_step_ok_param_fields >> strip_tac >>
  qabbrev_tac `v = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  `step_inst fuel C p s = OK (update_var out v s)` by
    (simp[Abbr `v`] >> irule make_ssa_param_step >> simp[]) >>
  `step_inst fuel C p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    OK (update_var out v (t with vs_inst_idx := SUC s.vs_inst_idx))` by
    (mp_tac (Q.INST [`s` |-> `t with vs_inst_idx := SUC s.vs_inst_idx`]
      make_ssa_param_step) >> simp[Abbr `v`]) >>
  `step_inst fuel C i (update_var out v s) = OK (update_var out v t)` by
    (irule step_inst_ok_frame >> simp[] >> metis_tac[]) >>
  `step_inst fuel C i (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx) =
    OK (update_var out v t with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule dft_step_ok_idx >> simp[]) >>
  gvs[dft_exec_suffix_cons, dft_exec_cons_def, update_var_def]
QED

Theorem make_ssa_param_suffix_swap[local]:
  is_param_opcode p.inst_opcode /\ inst_wf p /\
  (!idx. p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
    w2n idx < LENGTH s.vs_params) /\
  ~is_terminator i.inst_opcode /\
  (!out. MEM out p.inst_outputs ==>
     ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) ==>
  dft_exec_suffix fuel C (i::p::tail) s = dft_exec_suffix fuel C (p::i::tail) s \/
  frame_result_rel (dft_exec_suffix fuel C (i::p::tail) s)
    (dft_exec_suffix fuel C (p::i::tail) s)
Proof
  strip_tac >>
  `?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]` by
    (fs[is_param_opcode_iff] >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `~is_terminator p.inst_opcode` by
    (fs[is_param_opcode_iff] >> gvs[is_terminator_def]) >>
  `~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs` by fs[] >>
  Cases_on `?t. step_inst fuel C i s = OK t`
  >- (disj1_tac >> irule make_ssa_param_suffix_swap_ok >> metis_tac[]) >>
  qabbrev_tac `v = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  `step_inst fuel C p s = OK (update_var out v s)` by
    (simp[Abbr `v`] >> irule make_ssa_param_step >> gvs[]) >>
  `!y. MEM (Var y) i.inst_operands ==> out <> y` by metis_tac[] >>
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
           dft_invoke_stopping_idx) >> simp[]) >>
      Cases_on `step_inst fuel C i s` >> gvs[dft_exec_suffix_cons, dft_exec_cons_def]) >>
  drule_all step_inst_frame >>
  disch_then (qspecl_then [`fuel`, `C`, `s`, `v`] assume_tac) >>
  qspecl_then [`fuel`, `C`, `i`, `update_var out v s`, `SUC s.vs_inst_idx`] mp_tac
    step_inst_idx_indep >>
  Cases_on `step_inst fuel C i s` >>
  gvs[dft_exec_suffix_cons, dft_exec_cons_def, map_result_state_def, exec_result_map_def,
      update_var_def, frame_result_rel_def, execution_frame_def]
QED

Theorem make_ssa_order_suffix_cons[local]:
  (~is_terminator i.inst_opcode ==>
   !t. step_inst fuel C i s = OK t ==>
     dft_exec_suffix fuel C xs (t with vs_inst_idx := SUC s.vs_inst_idx) =
     dft_exec_suffix fuel C ys (t with vs_inst_idx := SUC s.vs_inst_idx) \/
     frame_result_rel
       (dft_exec_suffix fuel C xs (t with vs_inst_idx := SUC s.vs_inst_idx))
       (dft_exec_suffix fuel C ys (t with vs_inst_idx := SUC s.vs_inst_idx))) ==>
  dft_exec_suffix fuel C (i::xs) s = dft_exec_suffix fuel C (i::ys) s \/
  frame_result_rel (dft_exec_suffix fuel C (i::xs) s)
                   (dft_exec_suffix fuel C (i::ys) s)
Proof
  Cases_on `step_inst fuel C i s` >>
  simp[dft_exec_suffix_cons, dft_exec_cons_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
QED

Theorem make_ssa_extract_param_suffix[local]:
  !pre s.
    is_param_opcode p.inst_opcode /\ inst_wf p /\
    (!idx. p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
      w2n idx < LENGTH s.vs_params) /\
    EVERY (\i. ~is_terminator i.inst_opcode /\
      !out. MEM out p.inst_outputs ==>
        ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) pre ==>
    dft_exec_suffix fuel C (pre ++ p::post) s =
    dft_exec_suffix fuel C (p::(pre ++ post)) s \/
    frame_result_rel (dft_exec_suffix fuel C (pre ++ p::post) s)
      (dft_exec_suffix fuel C (p::(pre ++ post)) s)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `dft_exec_suffix fuel C (h::(pre ++ p::post)) s =
   dft_exec_suffix fuel C (h::p::(pre ++ post)) s \/
   frame_result_rel (dft_exec_suffix fuel C (h::(pre ++ p::post)) s)
     (dft_exec_suffix fuel C (h::p::(pre ++ post)) s)` by
    (irule make_ssa_order_suffix_cons >> rpt strip_tac >>
     drule_all make_ssa_step_ok_param_fields >> strip_tac >>
     first_x_assum irule >> simp[]) >>
  drule_all make_ssa_param_suffix_swap >>
  disch_then (qspec_then `pre ++ post` strip_assume_tac) >>
  fs[] >> metis_tac[frame_result_rel_trans]
QED

Theorem make_ssa_order_bubbles_suffix[local]:
  !xs ys.
  dft_head_bubbles
    (\i p. is_param_opcode p.inst_opcode /\ ~is_terminator i.inst_opcode /\
      !out. MEM out p.inst_outputs ==>
        ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) xs ys ==>
  !s. EVERY (\p. is_param_opcode p.inst_opcode ==>
      inst_wf p /\ !idx. p.inst_opcode <> RETPC_PARAM /\
        p.inst_operands = [Lit idx] ==> w2n idx < LENGTH s.vs_params) xs ==>
    dft_exec_suffix fuel C xs s = dft_exec_suffix fuel C ys s \/
    frame_result_rel (dft_exec_suffix fuel C xs s)
                     (dft_exec_suffix fuel C ys s)
Proof
  ho_match_mp_tac dft_head_bubbles_ind >> simp[] >> rpt strip_tac >>
  rename1 `dft_exec_suffix fuel C (pre ++ y::post) s =
            dft_exec_suffix fuel C (y::rest) s \/ _` >>
  `dft_exec_suffix fuel C (pre ++ y::post) s =
   dft_exec_suffix fuel C (y::(pre ++ post)) s \/
   frame_result_rel (dft_exec_suffix fuel C (pre ++ y::post) s)
     (dft_exec_suffix fuel C (y::(pre ++ post)) s)` by
    (Cases_on `pre = []` >- simp[] >>
     irule make_ssa_extract_param_suffix >>
     Cases_on `pre` >> gvs[] >> metis_tac[]) >>
  `dft_exec_suffix fuel C (y::(pre ++ post)) s =
   dft_exec_suffix fuel C (y::rest) s \/
   frame_result_rel (dft_exec_suffix fuel C (y::(pre ++ post)) s)
     (dft_exec_suffix fuel C (y::rest) s)` by
    (irule make_ssa_order_suffix_cons >> rpt strip_tac >>
     drule_all make_ssa_step_ok_param_fields >> strip_tac >>
     first_x_assum irule >> simp[]) >>
  metis_tac[frame_result_rel_trans]
QED

Theorem filter_partition_inversions[local]:
  ALL_DISTINCT xs /\ id_before xs i p /\
  id_before (FILTER P xs ++ FILTER (\x. ~P x) xs) p i ==>
  ~P i /\ P p
Proof
  strip_tac >>
  qpat_x_assum `id_before (_ ++ _) p i` mp_tac >>
  simp[id_before_append, MEM_FILTER] >> strip_tac >> simp[] >>
  qpat_x_assum `id_before (FILTER _ _) p i` (fn th =>
    mp_tac th >> mp_tac (MATCH_MP id_before_mem th)) >>
  simp[MEM_FILTER, dftScheduleOrderTheory.id_before_filter] >>
  metis_tac[id_before_asym]
QED

Theorem make_ssa_eval_phi_prefix[local]:
  bb.bb_instructions = phis ++ rest /\
  EVERY (\i. i.inst_opcode = PHI) phis /\
  EVERY (\i. i.inst_opcode <> PHI) rest ==>
  run_block fuel C bb s =
    case eval_phis s phis of
      OK u => dft_exec_suffix fuel C rest (u with vs_inst_idx := LENGTH phis)
    | Error e => Error e
Proof
  strip_tac >>
  `!xs. EVERY (\i. i.inst_opcode = PHI) xs ==>
    phi_prefix_length xs = LENGTH xs` by
    (Induct >> simp[phi_prefix_length_def]) >>
  simp[run_block_def, dft_eval_phis_append, dft_phi_prefix_append] >>
  qspecl_then [`s`, `phis`] mp_tac eval_phis_ok_or_error_defs >>
  strip_tac >> simp[] >> irule dft_exec_suffix_boundary >> simp[DROP_APPEND]
QED

Theorem make_ssa_order_phi_free_bubbles:
  bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions /\
  (!i p out. id_before bb.bb_instructions i p /\ ~is_param_opcode i.inst_opcode /\
    is_param_opcode p.inst_opcode /\ MEM out p.inst_outputs ==>
      ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) ==>
  dft_head_bubbles
    (\i p. is_param_opcode p.inst_opcode /\ ~is_terminator i.inst_opcode /\
      !out. MEM out p.inst_outputs ==>
        ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs)
    bb.bb_instructions (make_ssa_order_block bb).bb_instructions
Proof
  strip_tac >> irule dft_head_bubbles_complete >>
  simp[PERM_SYM, make_ssa_order_block_insts_perm] >>
  rpt gen_tac >> strip_tac >>
  drule_all make_ssa_order_block_phi_free >> strip_tac >>
  `~is_param_opcode x.inst_opcode /\ is_param_opcode y.inst_opcode` by
    (irule (SRULE [] (Q.INST
       [`P` |-> `\i:instruction. is_param_opcode i.inst_opcode`]
       (INST_TYPE [alpha |-> ``:instruction``] filter_partition_inversions))) >>
     qexists_tac `bb.bb_instructions` >> simp[] >> metis_tac[]) >>
  `~is_terminator x.inst_opcode` by
    (qpat_x_assum `id_before bb.bb_instructions x y` mp_tac >>
     simp[id_before_def] >> strip_tac >>
     `i < LENGTH bb.bb_instructions` by decide_tac >>
     fs[bb_well_formed_def] >>
     qpat_x_assum `!k. _ ==> k = PRE _` (qspec_then `i` mp_tac) >>
     simp[] >> decide_tac) >>
  simp[] >>
  metis_tac[]
QED

Theorem make_ssa_order_phi_free_suffix[local]:
  bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions /\
  EVERY (\p. is_param_opcode p.inst_opcode ==>
      inst_wf p /\ !idx. p.inst_opcode <> RETPC_PARAM /\
        p.inst_operands = [Lit idx] ==> w2n idx < LENGTH s.vs_params)
    bb.bb_instructions /\
  (!i p out. id_before bb.bb_instructions i p /\ ~is_param_opcode i.inst_opcode /\
    is_param_opcode p.inst_opcode /\ MEM out p.inst_outputs ==>
      ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs) ==>
  dft_exec_suffix fuel C bb.bb_instructions s =
    dft_exec_suffix fuel C (make_ssa_order_block bb).bb_instructions s \/
  frame_result_rel (dft_exec_suffix fuel C bb.bb_instructions s)
    (dft_exec_suffix fuel C (make_ssa_order_block bb).bb_instructions s)
Proof
  strip_tac >> drule_all make_ssa_order_phi_free_bubbles >> strip_tac >>
  drule make_ssa_order_bubbles_suffix >>
  disch_then (qspecl_then [`fuel`, `C`, `s`] mp_tac) >> simp[]
QED

Theorem make_ssa_order_later_param_disjoint:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  id_before bb.bb_instructions i p /\ ~is_pseudo i.inst_opcode /\
  is_param_opcode p.inst_opcode /\ MEM out p.inst_outputs ==>
  ~MEM (Var out) i.inst_operands /\ ~MEM out i.inst_outputs
Proof
  strip_tac >>
  `p <> i` by (strip_tac >> gvs[is_pseudo_param_or_phi]) >>
  `MEM i bb.bb_instructions /\ MEM p bb.bb_instructions` by
    metis_tac[id_before_mem] >>
  `id_before (MAP (\j. j.inst_id) bb.bb_instructions) i.inst_id p.inst_id` by
    metis_tac[id_before_map] >>
  `DISJOINT (set (inst_defs p)) (set (inst_uses i))` by
    metis_tac[dft_reverse_dependency_disjoint] >>
  `DISJOINT (set (inst_defs p)) (set (inst_defs i))` by
    (irule ssa_disjoint_defs >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`bb`, `fn`] >> fs[wf_ssa_def]) >>
  gvs[DISJOINT_DEF, EXTENSION, inst_defs_def, inst_uses_def, MEM_operand_vars_iff] >>
  metis_tac[]
QED

Theorem make_ssa_order_run_block:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  (!p idx. MEM p bb.bb_instructions /\ is_param_opcode p.inst_opcode /\
     p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params) ==>
  run_block fuel C bb s = run_block fuel C (make_ssa_order_block bb) s \/
  frame_result_rel (run_block fuel C bb s)
                   (run_block fuel C (make_ssa_order_block bb) s)
Proof
  strip_tac >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  drule make_ssa_order_block_phi_split >> strip_tac >>
  qabbrev_tac `tail_bb = bb with bb_instructions := rest` >>
  `tail_bb.bb_instructions = rest` by simp[Abbr `tail_bb`] >>
  `bb_well_formed tail_bb` by simp[Abbr `tail_bb`] >>
  `(make_ssa_order_block bb).bb_instructions =
    phis ++ (make_ssa_order_block tail_bb).bb_instructions` by
    simp[Abbr `tail_bb`] >>
  `EVERY (\i. i.inst_opcode <> PHI) (make_ssa_order_block tail_bb).bb_instructions`
    by simp[make_ssa_order_block_every_inst] >>
  mp_tac (Q.INST [`bb` |-> `bb`, `phis` |-> `phis`, `rest` |-> `rest`]
    make_ssa_eval_phi_prefix) >>
  mp_tac (Q.INST [`bb` |-> `make_ssa_order_block bb`, `phis` |-> `phis`,
    `rest` |-> `(make_ssa_order_block tail_bb).bb_instructions`]
    make_ssa_eval_phi_prefix) >>
  simp[] >> rpt (disch_then (fn th => rewrite_tac [th])) >>
  qspecl_then [`s`, `phis`] mp_tac eval_phis_ok_or_error_defs >>
  strip_tac >> simp[] >>
  rename1 `eval_phis s phis = OK u` >>
  `u.vs_params = s.vs_params` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_params`) >> simp[]) >>
  `ALL_DISTINCT bb.bb_instructions` by
    metis_tac[wf_fn_block_inst_ids_distinct, ALL_DISTINCT_MAP] >>
  `ALL_DISTINCT rest` by
    (qpat_x_assum `ALL_DISTINCT bb.bb_instructions` mp_tac >>
     simp[ALL_DISTINCT_APPEND]) >>
  `EVERY (\p. is_param_opcode p.inst_opcode ==>
      inst_wf p /\ !idx. p.inst_opcode <> RETPC_PARAM /\
        p.inst_operands = [Lit idx] ==> w2n idx < LENGTH s.vs_params)
    rest` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM p bb.bb_instructions` by simp[] >>
     fs[fn_inst_wf_def] >> metis_tac[]) >>
  irule (SRULE [ASSUME ``tail_bb.bb_instructions = rest``]
    (Q.INST [`bb` |-> `tail_bb`] make_ssa_order_phi_free_suffix)) >>
  simp[] >>
  rpt strip_tac >>
  `id_before bb.bb_instructions i p` by
    simp[id_before_append] >>
  `i.inst_opcode <> PHI` by
    (qpat_x_assum `id_before rest i p` (strip_assume_tac o MATCH_MP id_before_mem) >>
     fs[EVERY_MEM]) >>
  `~is_pseudo i.inst_opcode` by simp[is_pseudo_param_or_phi] >>
  metis_tac[make_ssa_order_later_param_disjoint]
QED

Theorem make_ssa_suffix_ok_params[local]:
  !is s t. dft_exec_suffix fuel C is s = OK t ==> t.vs_params = s.vs_params
Proof
  Induct >> simp[dft_exec_suffix_def] >> rpt gen_tac >>
  simp[dft_exec_suffix_cons, dft_exec_cons_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
  >- (drule_all scfg_terminator_jump >> strip_tac >>
      qpat_x_assum `_ = jump_to _ _`
        (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_params`) >>
      simp[jump_to_def]) >>
  drule_all step_preserves_params >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem make_ssa_run_block_ok_params:
  run_block fuel C bb s = OK t ==> t.vs_params = s.vs_params
Proof
  strip_tac >>
  qspecl_then [`s`, `bb.bb_instructions`] mp_tac eval_phis_ok_or_error_defs >>
  strip_tac >> gvs[run_block_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  drule eval_phis_only_updates_vs_vars >> strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
  qspecl_then [`DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions`,
    `fuel`, `C`, `bb`, `u with vs_inst_idx := phi_prefix_length bb.bb_instructions`]
    mp_tac dft_exec_suffix_boundary >>
  simp[] >> rpt strip_tac >>
  drule make_ssa_suffix_ok_params >>
  qpat_x_assum `u = _` (mp_tac o Q.AP_TERM `\x:venom_state. x.vs_params`) >>
  simp[]
QED

Theorem make_ssa_order_run_blocks:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn ==>
  !fuel s.
    (!p idx. MEM p (fn_insts fn) /\ is_param_opcode p.inst_opcode /\
      p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
      w2n idx < LENGTH s.vs_params) ==>
    run_blocks fuel C fn s =
      run_blocks fuel C (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks) s \/
    frame_result_rel (run_blocks fuel C fn s)
      (run_blocks fuel C (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks) s)
Proof
  strip_tac >> Induct >- simp[cj 1 run_blocks_def] >>
  rpt strip_tac >>
  simp[run_blocks_unfold, lookup_block_map, make_ssa_order_block_label] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `s` |-> `s`,
                   `fuel` |-> `fuel`, `C` |-> `C`]
    make_ssa_order_run_block) >>
  impl_tac
  >- (fs[fn_insts_def] >> metis_tac[mem_fn_insts_blocks]) >>
  Cases_on `run_block fuel C bb s` >>
  Cases_on `run_block fuel C (make_ssa_order_block bb) s` >>
  simp[] >>
  disch_then (fn th => assume_tac th >>
    strip_assume_tac (SIMP_RULE (srw_ss()) [frame_result_rel_def] th)) >>
  gvs[] >>
  rename1 `run_block fuel C bb s = OK t` >>
  drule make_ssa_run_block_ok_params >> strip_tac >>
  Cases_on `t.vs_halted` >> simp[] >>
  first_x_assum irule >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem make_ssa_order_block_parts:
  bb_well_formed bb ==>
  ?phis rest.
    bb.bb_instructions = phis ++ rest /\
    EVERY (\i. i.inst_opcode = PHI) phis /\
    EVERY (\i. i.inst_opcode <> PHI) rest /\
    (make_ssa_order_block bb).bb_instructions =
      phis ++ FILTER (\i. is_param_opcode i.inst_opcode) rest ++
              FILTER (\i. ~is_param_opcode i.inst_opcode) rest
Proof
  strip_tac >> drule make_ssa_order_block_phi_split >> strip_tac >>
  mp_tac (Q.INST [`bb` |-> `bb with bb_instructions := rest`]
    make_ssa_order_block_phi_free) >> simp[] >> strip_tac >>
  qexistsl_tac [`phis`, `rest`] >> fs[]
QED

Theorem make_ssa_order_param_ok:
  is_param_opcode i.inst_opcode /\ inst_wf i ==>
  (step_inst fuel C i s = OK t <=>
    ?idx out. i.inst_operands = [Lit idx] /\ i.inst_outputs = [out] /\
      (i.inst_opcode <> RETPC_PARAM ==> w2n idx < LENGTH s.vs_params) /\
      t = update_var out (if i.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                          else EL (w2n idx) s.vs_params) s)
Proof
  simp[is_param_opcode_iff] >> rpt strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  rw[EQ_SYM_EQ]
QED
