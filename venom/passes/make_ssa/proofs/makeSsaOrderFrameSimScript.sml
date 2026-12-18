Theory makeSsaOrderFrameSim
Ancestors
  makeSsaOrderFrame makeSsaOrderCtx makeSsaOrderCuts makeSsaOrderExec
  makeSsaOrderRf o1PassLift frameRawProjection decodeAbortDefs decodeAbortProps
  contextCodegenRel stateFrame dftIndexedExec venomExecSemantics
  venomExecProofs venomInst venomWf venomState list rich_list
  readWindowTransport passSharedProps sorting arithmetic
  makeSsaOrderDecodeWindow makeSsaOrderBasic[qualified] fmpStepContract[qualified]

(* Only the PARAMs of a block that actually executes successfully need
   to be in range. *)
Theorem make_ssa_order_successful_param_prefix[local]:
  !ps rest fuel D s.
    EVERY (\p. is_param_opcode p.inst_opcode /\ inst_wf p) ps /\
    ((?u. dft_exec_suffix fuel D (ps ++ rest) s = OK u) \/
     (?ret u. dft_exec_suffix fuel D (ps ++ rest) s = IntRet ret u)) ==>
    !p idx. MEM p ps /\ p.inst_opcode <> RETPC_PARAM /\
            p.inst_operands = [Lit idx] ==> w2n idx < LENGTH s.vs_params
Proof
  Induct >> simp[] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rename1 `is_param_opcode p.inst_opcode` >>
  `~is_terminator p.inst_opcode` by
    (fs[is_param_opcode_iff] >> gvs[is_terminator_def]) >>
  qpat_x_assum `(?u. dft_exec_suffix _ _ _ _ = OK u) \/ _` mp_tac >>
  simp[dft_exec_suffix_cons, dft_exec_cons_def] >>
  Cases_on `step_inst fuel D p s` >> simp[]
  >- (disch_tac >> rename1 `step_inst _ _ _ _ = OK u` >>
      qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
      simp[make_ssa_order_param_ok] >> strip_tac >>
      `u.vs_params = s.vs_params` by simp[update_var_def] >>
      first_x_assum (qspecl_then [`rest`, `fuel`, `D`,
        `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
      simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  metis_tac[dftRunRelTheory.dft_swap_nonterminator_no_intret]
QED

Theorem make_ssa_order_successful_block_params[local]:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  run_block fuel D (make_ssa_order_block bb) s = r /\
  ((?u. r = OK u) \/ (?ret u. r = IntRet ret u)) ==>
  !p idx. MEM p bb.bb_instructions /\ is_param_opcode p.inst_opcode /\
          p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
          w2n idx < LENGTH s.vs_params
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  drule make_ssa_order_block_parts >> strip_tac >>
  qabbrev_tac `ps = FILTER (\i. is_param_opcode i.inst_opcode) rest` >>
  qabbrev_tac `tail = FILTER (\i. ~is_param_opcode i.inst_opcode) rest` >>
  `EVERY (\i. i.inst_opcode <> PHI) (ps ++ tail)` by
    (fs[EVERY_MEM, Abbr `ps`, Abbr `tail`, MEM_FILTER] >> metis_tac[]) >>
  `EVERY (\p. is_param_opcode p.inst_opcode /\ inst_wf p) ps` by
    (simp[EVERY_MEM, Abbr `ps`, MEM_FILTER] >> rpt strip_tac >>
     rename1 `MEM p rest` >> `MEM p bb.bb_instructions` by simp[] >>
     metis_tac[fn_inst_wf_def]) >>
  `!xs. EVERY (\i. i.inst_opcode = PHI) xs ==>
        phi_prefix_length xs = LENGTH xs` by
    (Induct >> simp[phi_prefix_length_def]) >>
  qspecl_then [`s`, `phis`] strip_assume_tac eval_phis_ok_or_error_defs >>
  gvs[run_block_def, dft_phi_prefix_append, dft_eval_phis_append] >>
  rename1 `eval_phis s phis = OK sphi` >>
  `sphi.vs_params = s.vs_params` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (mp_tac o Q.AP_TERM `\v:venom_state. v.vs_params`) >> simp[]) >>
  `exec_block fuel D (make_ssa_order_block bb) (sphi with vs_inst_idx := LENGTH phis) =
   dft_exec_suffix fuel D (ps ++ tail) (sphi with vs_inst_idx := LENGTH phis)` by
    (irule dft_exec_suffix_boundary >> simp[] >>
     once_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
     pure_rewrite_tac[DROP_LENGTH_APPEND] >> REFL_TAC) >>
  qspecl_then [`ps`, `tail`, `fuel`, `D`, `sphi with vs_inst_idx := LENGTH phis`]
    mp_tac make_ssa_order_successful_param_prefix >>
  fs[] >> disch_then assume_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `p.inst_opcode <> PHI` by (fs[is_param_opcode_iff] >> gvs[]) >>
  `MEM p ps` by
    (fs[Abbr `ps`, MEM_FILTER, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem make_ssa_order_successful_block_back:
  !fuel D fn bb s r.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
    run_block fuel D (make_ssa_order_block bb) s = r /\
    ((?u. r = OK u) \/ (?ret u. r = IntRet ret u)) ==>
    run_block fuel D bb s = r \/ frame_result_rel (run_block fuel D bb s) r
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!p idx. MEM p bb.bb_instructions /\ is_param_opcode p.inst_opcode /\
           p.inst_opcode <> RETPC_PARAM /\ p.inst_operands = [Lit idx] ==>
           w2n idx < LENGTH s.vs_params` by
    metis_tac[make_ssa_order_successful_block_params] >>
  drule_all make_ssa_order_run_block >>
  disch_then (qspecl_then [`fuel`, `D`] mp_tac) >> simp[]
QED

(* Context replay on successful results does not need agreement on failures. *)
Theorem make_ssa_order_ctx_success_suffix[local]:
  (!i s t. step_inst fuel (ordered_ctx C) i s = OK t ==>
           step_inst fuel C i s = OK t) ==>
  !xs s r. dft_exec_suffix fuel (ordered_ctx C) xs s = r /\
    ((?t. r = OK t) \/ (?ret t. r = IntRet ret t)) ==>
    dft_exec_suffix fuel C xs s = r
Proof
  strip_tac >> Induct >> simp[dft_exec_suffix_def] >>
  rpt gen_tac >> simp[dft_exec_suffix_cons, dft_exec_cons_def] >>
  Cases_on `step_inst fuel (ordered_ctx C) h s` >> simp[]
  >- (rename1 `step_inst _ _ _ _ = OK t` >>
      `step_inst fuel C h s = OK t` by metis_tac[] >>
      simp[] >> Cases_on `is_terminator h.inst_opcode` >> simp[] >>
      metis_tac[]) >>
  rename1 `step_inst _ _ _ _ = IntRet ret t` >>
  `h.inst_opcode <> INVOKE` by
    (drule venomRetPropsTheory.step_inst_IntRet_opcode >>
     rpt strip_tac >> fs[callLayoutDefsTheory.is_raw_return_opcode_def]) >>
  fs[step_inst_non_invoke]
QED

Theorem make_ssa_order_ctx_success_block[local]:
  (!i s t. step_inst fuel (ordered_ctx C) i s = OK t ==>
           step_inst fuel C i s = OK t) /\
  run_block fuel (ordered_ctx C) bb s = r /\
  ((?t. r = OK t) \/ (?ret t. r = IntRet ret t)) ==>
  run_block fuel C bb s = r
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[run_block_def]
  >- (rename1 `eval_phis s bb.bb_instructions = OK u` >>
      `!D. exec_block fuel D bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
        dft_exec_suffix fuel D (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
        (gen_tac >> irule dft_exec_suffix_boundary >> simp[]) >>
      simp[] >> metis_tac[make_ssa_order_ctx_success_suffix]) >>
  Cases_on `r` >> simp[]
QED

Theorem make_ssa_order_ctx_success_step[local]:
  (!fn cs ret t. MEM fn C.ctx_functions /\
     run_blocks fuel (ordered_ctx C) (ordered_fn fn) cs = IntRet ret t ==>
     ?u. run_blocks fuel C fn cs = IntRet ret u /\
         execution_frame u = execution_frame t) ==>
  !i s t. step_inst fuel (ordered_ctx C) i s = OK t ==>
          step_inst fuel C i s = OK t
Proof
  strip_tac >> rpt gen_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (simp[Ntimes step_inst_def 2, lookup_function_map] >>
      Cases_on `decode_invoke i` >> simp[] >>
      PairCases_on `x` >> simp[] >>
      Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
      rename1 `lookup_function name C.ctx_functions = SOME callee` >>
      Cases_on `eval_operands x1 s` >> simp[] >>
      `!args. setup_callee (ordered_fn callee) args s = setup_callee callee args s` by
        (gen_tac >> irule setup_callee_entry_label >> simp[]) >>
      simp[] >> Cases_on `setup_callee callee x s` >> simp[] >>
      rename1 `setup_callee callee args s = SOME cs` >>
      pure_rewrite_tac[GSYM invoke_result_def] >>
      Cases_on `run_blocks fuel (ordered_ctx C) (ordered_fn callee) cs` >>
      simp[invoke_result_def] >>
      rename1 `run_blocks _ _ _ _ = IntRet ret v` >>
      `?u. run_blocks fuel C callee cs = IntRet ret u /\
           execution_frame u = execution_frame v` by metis_tac[lookup_function_MEM] >>
      drule execution_frame_merge_callee >>
      disch_then (qspec_then `s` assume_tac) >> simp[invoke_result_def]) >>
  simp[step_inst_non_invoke]
QED

Theorem make_ssa_order_ctx_success_block_rel[local]:
  (!i s t. step_inst fuel (ordered_ctx C) i s = OK t ==>
           step_inst fuel C i s = OK t) /\
  (run_block fuel (ordered_ctx C) bb s = r \/
   frame_result_rel (run_block fuel (ordered_ctx C) bb s) r) /\
  ((?t. r = OK t) \/ (?ret t. r = IntRet ret t)) ==>
  run_block fuel C bb s = r \/ frame_result_rel (run_block fuel C bb s) r
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `run_block fuel C bb s = run_block fuel (ordered_ctx C) bb s` suffices_by
    metis_tac[] >>
  irule make_ssa_order_ctx_success_block >> simp[] >>
  qpat_x_assum `run_block fuel (ordered_ctx C) bb s = r \/ _` strip_assume_tac
  >- gvs[] >>
  Cases_on `r` >> Cases_on `run_block fuel (ordered_ctx C) bb s` >>
  gvs[frame_result_rel_def]
QED

(* Step replay inherits the smaller-fuel return hypothesis, including for
   calls made while executing a block whose function is not in the context. *)
Theorem make_ssa_order_ctx_success_back_given_blocks:
  (!fuel D fn bb s r.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
    run_block fuel D (make_ssa_order_block bb) s = r /\
    ((?u. r = OK u) \/ (?ret u. r = IntRet ret u)) ==>
    run_block fuel D bb s = r \/ frame_result_rel (run_block fuel D bb s) r) /\
  EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions ==>
  (!fuel fn s ret t. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
     run_blocks fuel (ordered_ctx C) (ordered_fn fn) s = IntRet ret t ==>
     ?u. run_blocks fuel C fn s = IntRet ret u /\
         execution_frame u = execution_frame t) /\
  (!fuel i s t. step_inst fuel (ordered_ctx C) i s = OK t ==>
     step_inst fuel C i s = OK t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_asm1_tac
  >- (Induct >- simp[cj 1 run_blocks_def] >> rpt gen_tac >>
      `!i s t. step_inst fuel (ordered_ctx C) i s = OK t ==>
               step_inst fuel C i s = OK t` by
        (MATCH_MP_TAC make_ssa_order_ctx_success_step >> fs[EVERY_MEM] >> metis_tac[]) >>
      simp[run_blocks_unfold, passSimulationPropsTheory.lookup_block_map,
           makeSsaOrderTheory.make_ssa_order_block_label] >>
      Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
      rename1 `lookup_block _ _ = SOME bb` >>
      `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
      Cases_on `run_block fuel (ordered_ctx C) (make_ssa_order_block bb) s` >> simp[]
      >- (rename1 `run_block _ _ _ _ = OK post` >>
          Cases_on `post.vs_halted` >> simp[] >>
          disch_then (map_every assume_tac o CONJUNCTS) >>
          `run_block fuel C bb s = OK post \/
           frame_result_rel (run_block fuel C bb s) (OK post)` by
            (irule make_ssa_order_ctx_success_block_rel >> simp[] >> metis_tac[]) >>
          `run_block fuel C bb s = OK post` by
            (Cases_on `run_block fuel C bb s` >> gvs[frame_result_rel_def]) >>
          gvs[]) >>
      disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
      rename1 `run_block _ _ _ _ = IntRet ret_out st_out` >>
      `run_block fuel C bb s = IntRet ret_out st_out \/
       frame_result_rel (run_block fuel C bb s) (IntRet ret_out st_out)` by
        (irule make_ssa_order_ctx_success_block_rel >> simp[] >> metis_tac[]) >>
      Cases_on `run_block fuel C bb s` >> gvs[frame_result_rel_def]) >>
  gen_tac >> MATCH_MP_TAC make_ssa_order_ctx_success_step >> fs[EVERY_MEM] >> metis_tac[]
QED

(* Replay a ready prefix in the active frame, without changing its entry. *)
Theorem make_ssa_order_reach_drop_active[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP s.vs_inst_idx bb.bb_instructions = i::rest ==>
  active_inst fn i s
Proof
  strip_tac >> simp[active_inst_def] >> qexists_tac `bb` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _`
       (mp_tac o Q.AP_TERM `LENGTH:instruction list -> num`) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  drule_then strip_assume_tac lookup_block_MEM >>
  drule_then strip_assume_tac lookup_block_label >>
  qspecl_then [`s.vs_inst_idx`, `bb.bb_instructions`] mp_tac HD_DROP >> simp[]
QED

Theorem make_ssa_order_reach_drop_head[local]:
  ALL_DISTINCT (fn_labels fn) /\ frame_reach C fn s0 j s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP s.vs_inst_idx bb.bb_instructions = i::rest ==> j = i
Proof
  strip_tac >> drule frame_reach_active >> strip_tac >>
  drule_all make_ssa_order_active_drop >> simp[]
QED

Theorem make_ssa_order_reach_replay_params[local]:
  !ps s j.
    ALL_DISTINCT (fn_labels fn) /\ frame_reach C fn s0 j s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP s.vs_inst_idx bb.bb_instructions = ps ++ i::tail /\
    make_ssa_params_ready ps s ==>
    frame_reach C fn s0 i
      (make_ssa_param_updates (make_ssa_param_reads ps s) s with
        vs_inst_idx := s.vs_inst_idx + LENGTH ps)
Proof
  Induct >- (simp[] >> rpt strip_tac >>
             metis_tac[make_ssa_order_reach_drop_head]) >>
  rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  rename1 `is_param_opcode p.inst_opcode` >>
  `j = p` by metis_tac[make_ssa_order_reach_drop_head] >>
  qpat_x_assum `j = p` SUBST_ALL_TAC >>
  drule_all make_ssa_order_param_shape >> strip_tac >>
  rename1 `p.inst_outputs = [out]` >>
  qabbrev_tac `st = update_var out
    (if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
     else EL (w2n idx) s.vs_params) s` >>
  `step_inst 0 C p s = OK st` by simp[make_ssa_order_param_ok, Abbr `st`] >>
  `~is_terminator p.inst_opcode` by gvs[is_param_opcode_iff, is_terminator_def] >>
  `DROP (SUC s.vs_inst_idx) bb.bb_instructions = ps ++ i::tail` by
    (drule make_ssa_order_drop_suc >> simp[]) >>
  `ps ++ i::tail <> []` by simp[] >>
  Cases_on `ps ++ i::tail` >> gvs[] >>
  rename1 `DROP (SUC s.vs_inst_idx) bb.bb_instructions = k::rest` >>
  qabbrev_tac `t = st with vs_inst_idx := SUC s.vs_inst_idx` >>
  `active_inst fn k t` by
    (irule make_ssa_order_reach_drop_active >>
     simp[Abbr `t`, Abbr `st`, update_var_def] >> metis_tac[]) >>
  `frame_reach C fn s0 k t` by
    (simp[Abbr `t`] >> irule frame_reach_next >> metis_tac[]) >>
  `make_ssa_param_reads ps t = make_ssa_param_reads ps s` by
    simp[Abbr `t`, Abbr `st`, update_var_def] >>
  first_x_assum (qspecl_then [`t`, `k`] mp_tac) >>
  simp[make_ssa_order_param_updates_index, make_ssa_params_ready_def,
       Abbr `t`, Abbr `st`, update_var_def, venom_state_accfupds,
       arithmeticTheory.ADD_CLAUSES]
QED

Theorem make_ssa_order_reach_tail_disjoint[local]:
  wf_function fn /\ wf_ssa fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP s.vs_inst_idx bb.bb_instructions = prefix ++ i::tail /\
  i.inst_opcode <> PHI /\ ~is_param_opcode i.inst_opcode /\
  MEM p (order_params tail) /\ MEM x p.inst_outputs ==>
  ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs
Proof
  strip_tac >> irule make_ssa_order_pending_disjoint >>
  conj_tac
  >- (Cases_on `i.inst_opcode` >> gvs[is_pseudo_def, is_param_opcode_iff]) >>
  qexistsl_tac [`bb`, `fn`, `p`, `TAKE s.vs_inst_idx bb.bb_instructions ++ prefix`, `tail`] >>
  fs[MEM_FILTER] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  conj_tac
  >- (qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _` (fn th =>
        qspecl_then [`s.vs_inst_idx`, `bb.bb_instructions`]
          (mp_tac o REWRITE_RULE [th] o SYM) TAKE_DROP) >>
      simp_tac pure_ss [APPEND_ASSOC, APPEND] >> DISCH_THEN ACCEPT_TAC) >>
  simp[]
QED

Theorem make_ssa_order_reach_cut_align:
  wf_function fn /\ wf_ssa fn /\ frame_reach C fn s0 j s /\
  active_inst (ordered_fn fn) i t /\ ~is_param_opcode i.inst_opcode /\
  make_ssa_order_cut fn s t ps ==>
  ?u pending. frame_reach C fn s0 i u /\ make_ssa_order_cut fn u t pending /\
    (!p x. MEM p pending /\ MEM x p.inst_outputs ==>
       ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs)
Proof
  strip_tac >> drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
  qpat_x_assum `make_ssa_order_cut fn s t ps`
    (strip_assume_tac o REWRITE_RULE [make_ssa_order_cut_def]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  gvs[] >> drule_all make_ssa_order_tail_ordinary >> strip_tac >>
  `make_ssa_params_ready prefix s /\ make_ssa_params_ready (order_params tail) s` by
    fs[make_ssa_params_ready_def, EVERY_APPEND] >>
  drule_all make_ssa_order_reach_replay_params >> strip_tac >>
  qabbrev_tac `u = make_ssa_param_updates (make_ssa_param_reads prefix s) s with
                    vs_inst_idx := s.vs_inst_idx + LENGTH prefix` >>
  `u.vs_params = s.vs_params /\ u.vs_return_pc_token = s.vs_return_pc_token /\
    u.vs_current_bb = s.vs_current_bb` by
    (simp[Abbr `u`, makeSsaCurrentRuntimeTheory.current_runtime_fold_frame] >>
     mp_tac (Q.SPECL [`make_ssa_param_reads prefix s`, `s`]
       makeSsaCurrentRuntimeTheory.current_runtime_fold_frame) >>
     simp[execution_frame_def, venom_state_component_equality]) >>
  `DROP u.vs_inst_idx bb.bb_instructions = i::tail` by
    (simp[Abbr `u`] >>
     qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _`
       (mp_tac o Q.AP_TERM `DROP (LENGTH prefix)`) >>
     pure_rewrite_tac[DROP_DROP_T, DROP_LENGTH_APPEND] >>
     simp[arithmeticTheory.ADD_COMM]) >>
  qpat_x_assum `ps = prefix ++ order_params tail` SUBST_ALL_TAC >>
  qexistsl_tac [`u`, `order_params tail`] >>
  simp[make_ssa_order_cut_def] >> rpt conj_tac
  >- fs[make_ssa_params_ready_def]
  >- (simp[Abbr `u`, make_ssa_order_param_updates_index, MAP_APPEND, FOLDL_APPEND] >>
      qpat_x_assum `t = make_ssa_param_updates (make_ssa_param_reads _ s) s with
                      vs_inst_idx := t.vs_inst_idx` mp_tac >>
      simp[MAP_APPEND, FOLDL_APPEND])
  >- fs[EVERY_APPEND]
  >- fs[make_ssa_order_tail_def]
  >- (qpat_x_assum `make_ssa_order_tail tail rest _`
        (strip_assume_tac o REWRITE_RULE [make_ssa_order_tail_def]) >>
      simp[make_ssa_order_tail_def] >> Cases_on `params` >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  `i.inst_opcode <> PHI` by fs[EVERY_APPEND] >>
  metis_tac[make_ssa_order_reach_tail_disjoint]
QED

(* Pending PARAM writes commute with an INVOKE's return processing when
   the call does not bind any of their outputs. *)
Theorem make_ssa_order_invoke_bind_updates[local]:
  !ws s. (!x w. MEM (x,w) ws ==> ~MEM x outs) ==>
    bind_outputs outs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state (make_ssa_param_updates ws s) e)) =
    OPTION_MAP (make_ssa_param_updates ws)
      (bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s e)))
Proof
  Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >> simp[] >> strip_tac >>
  qpat_x_assum `!s. _ ==> _` (qspec_then `update_var h0 h1 s` mp_tac) >>
  simp[dftCommutationTheory.merge_callee_update_var] >>
  `!u. adopt_return_fmp ret (update_var h0 h1 u) =
       update_var h0 h1 (adopt_return_fmp ret u)` by
    (gen_tac >> Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, update_var_def]) >>
  simp[dftCommutationTheory.bind_outputs_update_var, optionTheory.OPTION_MAP_COMPOSE,
       combinTheory.o_DEF] >> metis_tac[]
QED

Theorem make_ssa_order_invoke_bind_fields[local]:
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state a e)) = SOME b ==>
  b.vs_current_bb = a.vs_current_bb /\ b.vs_params = a.vs_params /\
  b.vs_return_pc_token = a.vs_return_pc_token /\ b.vs_inst_idx = a.vs_inst_idx
Proof
  disch_tac >>
  mp_tac (Q.ISPEC `\u. (u.vs_current_bb,u.vs_params,u.vs_return_pc_token,u.vs_inst_idx)`
    venomInstProofs1Theory.bind_outputs_preserves) >>
  simp[update_var_def] >>
  disch_then (qspecl_then [`outs`, `ret.iret_values`,
    `adopt_return_fmp ret (merge_callee_state a e)`, `b`] mp_tac) >>
  Cases_on `ret.iret_adopt_fmp` >>
  simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem make_ssa_order_cut_invoke_resume[local]:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  i.inst_opcode = INVOKE /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM x i.inst_outputs) /\
  bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t e)) = SOME t1 /\
  active_inst (ordered_fn fn) j (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?s1 k. bind_outputs i.inst_outputs ret.iret_values
           (adopt_return_fmp ret (merge_callee_state s e)) = SOME s1 /\
    active_inst fn k (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    make_ssa_order_cut fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx) ps
Proof
  strip_tac >>
  `make_ssa_params_ready ps s /\ t =
    make_ssa_param_updates (make_ssa_param_reads ps s) s with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def] >>
  `!x w. MEM (x,w) (make_ssa_param_reads ps s) ==> ~MEM x i.inst_outputs` by
    (simp[MEM_MAP] >> rpt strip_tac >> rename1 `MEM p ps` >>
     `inst_wf p /\ is_param_opcode p.inst_opcode` by
       fs[make_ssa_params_ready_def, EVERY_MEM] >>
     drule_all make_ssa_order_param_shape >> strip_tac >> gvs[] >>
     qpat_assum `!p x. MEM p ps /\ MEM x p.inst_outputs ==> _`
       (qspecl_then [`p`, `out`] mp_tac) >> simp[]) >>
  qabbrev_tac `ws = make_ssa_param_reads ps s` >>
  `?s1. bind_outputs i.inst_outputs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state s e)) = SOME s1 /\
        t1 = make_ssa_param_updates ws s1 with vs_inst_idx := t.vs_inst_idx` by
    (`bind_outputs i.inst_outputs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state (make_ssa_param_updates ws s) e)) =
       OPTION_MAP (make_ssa_param_updates ws)
         (bind_outputs i.inst_outputs ret.iret_values
            (adopt_return_fmp ret (merge_callee_state s e)))` by
       (irule make_ssa_order_invoke_bind_updates >> first_assum ACCEPT_TAC) >>
     `merge_callee_state t e = merge_callee_state (make_ssa_param_updates ws s) e
                               with vs_inst_idx := t.vs_inst_idx` by
       (qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx`
          (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
        simp[merge_callee_state_def, venom_state_accfupds, combinTheory.o_DEF]) >>
     qpat_x_assum `bind_outputs _ _ (adopt_return_fmp _ (merge_callee_state t _)) = SOME t1` mp_tac >>
     simp[adopt_return_fmp_idx, bind_outputs_idx] >>
     Cases_on `bind_outputs i.inst_outputs ret.iret_values
                 (adopt_return_fmp ret (merge_callee_state s e))` >> gvs[]) >>
  imp_res_tac make_ssa_order_invoke_bind_fields >>
  `make_ssa_params_ready ps s1 /\ make_ssa_param_reads ps s1 = ws` by
    fs[Abbr `ws`, make_ssa_params_ready_def] >>
  `~is_param_opcode i.inst_opcode` by simp[is_param_opcode_iff] >>
  `t1 = make_ssa_param_updates (make_ssa_param_reads ps s1) s1 with vs_inst_idx := t1.vs_inst_idx` by
    simp[] >>
  drule_all make_ssa_order_cut_next >> strip_tac >> metis_tac[]
QED

(* Both callers set up the same callee state, so replay uses the exact
   same callee execution and its return record. *)
Theorem make_ssa_order_cut_invoke_ok:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  i.inst_opcode = INVOKE /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==>
    ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) /\
  step_inst fuel C i t = OK t1 /\
  active_inst (ordered_fn fn) j (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?s1 k. step_inst fuel C i s = OK s1 /\
    active_inst fn k (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    make_ssa_order_cut fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx) ps
Proof
  strip_tac >>
  drule_all lowerDloadSafetyRunInductionTheory.ld_invoke_success >>
  disch_then (qx_choosel_then [`name`,`ops`,`callee`,`args`,`cs`,`ret`,`e`]
    strip_assume_tac) >>
  `!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands` by metis_tac[] >>
  drule_all make_ssa_order_call_setup >> disch_then (assume_tac o cj 1 o SPEC_ALL) >>
  `setup_callee callee args t = setup_callee callee args s` by
    (irule setup_callee_execution_frame >> drule make_ssa_order_cut_control >> simp[]) >>
  `eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs` by metis_tac[] >>
  `!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM x i.inst_outputs` by metis_tac[] >>
  drule_all make_ssa_order_cut_invoke_resume >>
  disch_then (qx_choosel_then [`s1`,`k`] strip_assume_tac) >>
  qexistsl_tac [`s1`,`k`] >> simp[Once step_inst_def]
QED

(* Non-pseudos are kept in source order, including the final terminator. *)
(* These steps either leave the state alone or install the same output;
   no agreement outside the indicated variables is needed. *)
Theorem make_ssa_decode_eval_same[local]:
  s.vs_labels = t.vs_labels /\
  (!x. op = Var x ==> lookup_var x s = lookup_var x t) ==>
  eval_operand op s = eval_operand op t
Proof
  Cases_on `op` >> simp[eval_operand_def]
QED

Theorem make_ssa_decode_step_same[local]:
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  s.vs_labels = t.vs_labels /\ s.vs_memory = t.vs_memory /\
  (!x. MEM (Var x) i.inst_operands ==> P x) /\
  (!x. P x ==> lookup_var x s = lookup_var x t) /\
  step_inst_base i s = OK u ==>
  ?v. step_inst_base i t = OK v /\
      u.vs_labels = v.vs_labels /\ u.vs_memory = v.vs_memory /\
      !x. P x ==> lookup_var x u = lookup_var x v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\op op'. !x. eval_operand op s = SOME x ==> eval_operand op' t = SOME x)
    i.inst_operands i.inst_operands` by
    (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     rename1 `j < LENGTH i.inst_operands` >>
     `eval_operand (EL j i.inst_operands) s = eval_operand (EL j i.inst_operands) t` by
       (irule make_ssa_decode_eval_same >> metis_tac[EL_MEM]) >> fs[]) >>
  mp_tac (Q.INST [`i'` |-> `i`, `u` |-> `s`, `u1` |-> `u`]
    decode_window_step_operand_values) >>
  simp[] >> strip_tac
  >- (qexists_tac `t` >> simp[]) >>
  rename1 `step_inst_base i t = OK (update_var out' r t)` >>
  qexists_tac `update_var out' r t` >>
  gvs[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem make_ssa_decode_run_same[local]:
  !xs s t. pure_decode_run xs s /\
    s.vs_labels = t.vs_labels /\ s.vs_memory = t.vs_memory /\
    (!i x. MEM i xs /\ MEM (Var x) i.inst_operands ==> lookup_var x s = lookup_var x t) ==>
    pure_decode_run xs t
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `pure_decode_run (i::xs) s` >>
  qpat_x_assum `pure_decode_run (_::_) s` mp_tac >>
  PURE_ONCE_REWRITE_TAC[pure_decode_run_def] >> disch_then DISJ_CASES_TAC
  >- (disj1_tac >> fs[decode_fault_at_def] >>
      rename1 `i.inst_operands = [c]` >>
      `eval_operand c s = eval_operand c t` by
        (irule make_ssa_decode_eval_same >> simp[] >> metis_tac[MEM]) >>
      fs[]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac (qx_choose_then `s'` strip_assume_tac)) >>
  disj2_tac >> simp[] >>
  qabbrev_tac `P = \x. ?j. MEM j (i::xs) /\ MEM (Var x) j.inst_operands` >>
  `?v. step_inst_base i t = OK v /\
       s'.vs_labels = v.vs_labels /\ s'.vs_memory = v.vs_memory /\
       !x. P x ==> lookup_var x s' = lookup_var x v` by
    (irule make_ssa_decode_step_same >> conj_tac
     >- (simp[Abbr `P`] >> metis_tac[]) >>
     conj_tac >- (qexists_tac `s` >> simp[Abbr `P`, PULL_EXISTS] >> metis_tac[]) >>
     fs[]) >>
  qexists_tac `v` >> simp[] >> first_x_assum irule >>
  qexists_tac `s' with vs_inst_idx := SUC s.vs_inst_idx` >>
  simp[lookup_var_def] >> fs[Abbr `P`, lookup_var_def] >> metis_tac[]
QED

(* A pending PARAM is in the source suffix but cannot occur anywhere
   in the read-to-ASSERT window. Thus it is later than each window use. *)
Theorem make_ssa_order_decode_pending[local]:
  wf_function fn /\ wf_ssa fn /\ make_ssa_order_cut fn s t ps /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
  s.vs_inst_idx <= j /\ j <= m /\ MEM p ps /\ MEM x p.inst_outputs ==>
  ~MEM (Var x) (EL j bb.bb_instructions).inst_operands
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!k. s.vs_inst_idx <= k /\ k <= m ==> k < LENGTH bb.bb_instructions /\
    ~is_pseudo (EL k bb.bb_instructions).inst_opcode` by
    (rpt gen_tac >> strip_tac >> drule make_ssa_decode_window_ready >>
     disch_then drule_all >> metis_tac[decode_window_opcode_facts]) >>
  `MEM p (DROP s.vs_inst_idx bb.bb_instructions) /\ is_param_opcode p.inst_opcode` by
    (fs[make_ssa_order_cut_def, make_ssa_order_tail_def] >>
     `MEM p (order_params (DROP s.vs_inst_idx bb.bb_instructions))` by
       metis_tac[MEM_APPEND] >> fs[MEM_FILTER]) >>
  `?k. k < LENGTH bb.bb_instructions - s.vs_inst_idx /\
       p = EL k (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `MEM p (DROP _ _)` mp_tac >> simp_tac pure_ss [MEM_EL, LENGTH_DROP] >>
     disch_then ACCEPT_TAC) >>
  `k + s.vs_inst_idx < LENGTH bb.bb_instructions /\ s.vs_inst_idx <= k + s.vs_inst_idx` by decide_tac >>
  `EL (k + s.vs_inst_idx) bb.bb_instructions = p` by fs[listTheory.EL_DROP] >>
  `is_pseudo p.inst_opcode` by simp[fmpStepContractTheory.is_pseudo_param_or_phi] >>
  `m < k + s.vs_inst_idx` by
    (CCONTR_TAC >> `k + s.vs_inst_idx <= m` by decide_tac >> metis_tac[]) >>
  `id_before bb.bb_instructions (EL j bb.bb_instructions) p` by
    (simp[dftScheduleOrderTheory.id_before_def] >> qexistsl_tac [`j`, `k + s.vs_inst_idx`] >> simp[] >> decide_tac) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  metis_tac[make_ssa_order_later_param_disjoint]
QED

Theorem make_ssa_order_cut_operand_agree:
  make_ssa_order_cut fn s t ps /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands) ==>
  !x. MEM (Var x) i.inst_operands ==> lookup_var x s = lookup_var x t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all make_ssa_order_cut_pair >>
  simp[o1FrameLockstepTheory.state_rel_def, o1FrameLockstepTheory.vars_rel_def,
       finite_mapTheory.FLOOKUP_FUN_FMAP, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

Theorem make_ssa_order_decode_locations[local]:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t ==>
  ?bb. MEM bb fn.fn_blocks /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb) /\
       get_instruction bb s.vs_inst_idx = SOME i /\
       get_instruction (make_ssa_order_block bb) t.vs_inst_idx = SOME i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `ALL_DISTINCT (fn_labels (ordered_fn fn))` by
    fs[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, makeSsaOrderTheory.make_ssa_order_block_label] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct] >>
  `t.vs_current_bb = s.vs_current_bb` by metis_tac[make_ssa_order_cut_control] >>
  `lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb)` by
    simp[passSimulationPropsTheory.lookup_block_map,
         makeSsaOrderTheory.make_ssa_order_block_label] >>
  `get_instruction (make_ssa_order_block bb) t.vs_inst_idx = SOME i` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11] >>
  qexists_tac `bb` >> simp[] >> metis_tac[lookup_block_MEM]
QED

Theorem make_ssa_decode_read_replay[local]:
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ step_inst_base i s = OK u /\
  s.vs_labels = t.vs_labels /\ s.vs_memory = t.vs_memory /\
  (!j x. MEM j (i::xs) /\ MEM (Var x) j.inst_operands ==> lookup_var x s = lookup_var x t) /\
  (!v. pure_decode_run xs (update_var out v u with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  ?w. step_inst_base i t = OK w /\
      !v. pure_decode_run xs (update_var out v w with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `P = \x. ?j. MEM j (i::xs) /\ MEM (Var x) j.inst_operands` >>
  `?w. step_inst_base i t = OK w /\
       u.vs_labels = w.vs_labels /\ u.vs_memory = w.vs_memory /\
       !x. P x ==> lookup_var x u = lookup_var x w` by
    (irule make_ssa_decode_step_same >> conj_tac
     >- (simp[Abbr `P`] >> metis_tac[]) >>
     conj_tac >- (qexists_tac `s` >> simp[Abbr `P`, PULL_EXISTS] >> metis_tac[]) >>
     fs[]) >>
  qexists_tac `w` >> simp[] >> gen_tac >> irule make_ssa_decode_run_same >>
  qexists_tac `update_var out v u with vs_inst_idx := SUC s.vs_inst_idx` >>
  simp[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  fs[Abbr `P`, lookup_var_def] >> metis_tac[]
QED

Theorem make_ssa_decode_window_members[local]:
  k < m /\ m < LENGTH (xs:instruction list) /\
  MEM j (EL k xs :: TAKE (m - k) (DROP (SUC k) xs)) ==>
  ?n. k <= n /\ n <= m /\ EL n xs = j
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `MEM j (_::_)` (DISJ_CASES_TAC o REWRITE_RULE [MEM])
  >- (qexists_tac `k` >> simp[] >> decide_tac) >>
  `m - k <= LENGTH (DROP (SUC k) xs)` by (simp[LENGTH_DROP] >> decide_tac) >>
  qpat_x_assum `MEM j (TAKE _ _)` mp_tac >>
  simp[MEM_EL] >> disch_then (qx_choose_then `a` strip_assume_tac) >>
  `a + SUC k < LENGTH xs /\ a + SUC k <= m` by decide_tac >>
  qexists_tac `a + SUC k` >> fs[EL_TAKE, listTheory.EL_DROP]
QED

Theorem make_ssa_order_decode_window_agree[local]:
  wf_function fn /\ wf_ssa fn /\ make_ssa_order_cut fn s t ps /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
  !j x. MEM j (i::TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)) /\
        MEM (Var x) j.inst_operands ==> lookup_var x s = lookup_var x t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions` by fs[read_window_anchored_def] >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by fs[get_instruction_def, AllCaseEqs()] >>
  `?n. s.vs_inst_idx <= n /\ n <= m /\ EL n bb.bb_instructions = j` by
    metis_tac[make_ssa_decode_window_members] >>
  `!p y. MEM p ps /\ MEM y p.inst_outputs ==> ~MEM (Var y) j.inst_operands` by
    (rpt gen_tac >> strip_tac >>
     drule_all make_ssa_order_decode_pending >> simp[]) >>
  drule_all make_ssa_order_cut_operand_agree >> simp[]
QED

Theorem make_ssa_order_cut_decode_given_window:
  (!bb i k k' m. bb_well_formed bb /\ ALL_DISTINCT bb.bb_instructions /\
    get_instruction bb k = SOME i /\ get_instruction (make_ssa_order_block bb) k' = SOME i /\
    read_window_anchored bb.bb_instructions k m ==>
    ?m'. read_window_anchored (make_ssa_order_block bb).bb_instructions k' m' /\
         m' - k' = m - k /\
         TAKE (m' - k') (DROP (SUC k') (make_ssa_order_block bb).bb_instructions) =
         TAKE (m - k) (DROP (SUC k) bb.bb_instructions)) ==>
  wf_function fn /\ wf_ssa fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\ decode_read_at fn i s ==>
  decode_read_at (ordered_fn fn) i t
Proof
  disch_then (mk_asm "window") >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all make_ssa_order_decode_locations >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
    (irule venomFnInstsProofsTheory.all_distinct_flat_map_member >>
     qexists_tac `MAP (\b. b.bb_instructions) fn.fn_blocks` >>
     fs[wf_function_def, fn_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >>
     metis_tac[]) >>
  `ALL_DISTINCT bb.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
  mp_tac (Q.INST [`inst` |-> `i`] decode_read_at_window) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (fn th => qpat_x_assum `decode_read_at fn i s`
    (strip_assume_tac o REWRITE_RULE [th])) >>
  asm "window" (qspecl_then [`bb`, `i`, `s.vs_inst_idx`, `t.vs_inst_idx`, `m`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `m'` strip_assume_tac) >>
  mp_tac make_ssa_order_decode_window_agree >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  `s.vs_labels = t.vs_labels /\ s.vs_memory = t.vs_memory` by
    (drule make_ssa_order_cut_control >> simp[execution_frame_def, venom_state_component_equality]) >>
  drule_all make_ssa_decode_read_replay >> disch_then (qx_choose_then `w` strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `ordered_fn fn`, `s` |-> `t`, `inst` |-> `i`,
                  `bb` |-> `make_ssa_order_block bb`] decode_read_at_window) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`m'`, `w`, `out`] >> simp[]
QED

Theorem make_ssa_order_reach_replay_context[local]:
  !D f s0 i t. frame_reach D f s0 i t ==>
    !C. (!fuel j s u. step_inst fuel D j s = OK u ==>
                       step_inst fuel C j s = OK u) ==>
        frame_reach C f s0 i t
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule (cj 1 frame_reach_rules) >> simp[])
  >- (irule (cj 2 frame_reach_rules) >> simp[] >> metis_tac[])
  >> irule (cj 3 frame_reach_rules) >> simp[] >> metis_tac[]
QED

Theorem make_ssa_order_reach_source_context[local]:
  (D = C \/ (D = ordered_ctx C /\
    EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions)) /\
  frame_reach D f s0 i t ==> frame_reach C f s0 i t
Proof
  strip_tac >> gvs[] >>
  drule make_ssa_order_reach_replay_context >>
  disch_then (qspec_then `C` irule) >>
  mp_tac (Q.INST [`C` |-> `C`] make_ssa_order_ctx_success_back_given_blocks) >>
  (impl_tac >- (conj_tac >- metis_tac[make_ssa_order_successful_block_back] >> simp[])) >>
  disch_then (ACCEPT_TAC o cj 2)
QED

Theorem make_ssa_order_cut_active_wf[local]:
  wf_function fn /\ fn_inst_wf fn /\ make_ssa_order_cut fn s t ps /\
  active_inst (ordered_fn fn) i t ==> inst_wf i
Proof
  strip_tac >> drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
  `MEM i (make_ssa_order_block bb).bb_instructions` by
    metis_tac[MEM_DROP_IMP, MEM] >>
  `MEM i bb.bb_instructions` by
    fs[makeSsaDefsTheory.make_ssa_order_block_def, MEM_FILTER] >>
  fs[fn_inst_wf_def] >> metis_tac[lookup_block_MEM]
QED

Theorem make_ssa_order_reach_cut_next[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  frame_reach C fn s0 k s /\ make_ssa_order_cut fn s t ps /\
  active_inst (ordered_fn fn) i t /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i t = OK t1 /\
  active_inst (ordered_fn fn) j (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?k' u pending. frame_reach C fn s0 k' u /\
    make_ssa_order_cut fn u (t1 with vs_inst_idx := SUC t.vs_inst_idx) pending
Proof
  strip_tac >> Cases_on `is_param_opcode i.inst_opcode`
  >- (`inst_wf i` by metis_tac[make_ssa_order_cut_active_wf] >>
      drule_all make_ssa_order_cut_param_step >> strip_tac >>
      qexistsl [`k`, `s`, `ps ++ [i]`] >> simp[]) >>
  drule_all make_ssa_order_reach_cut_align >>
  disch_then (qx_choosel_then [`u`, `pending`] strip_assume_tac) >>
  `active_inst fn i u` by metis_tac[frame_reach_active] >>
  `?s1 k'. step_inst fuel C i u = OK s1 /\
    active_inst fn k' (s1 with vs_inst_idx := SUC u.vs_inst_idx) /\
    make_ssa_order_cut fn (s1 with vs_inst_idx := SUC u.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx) pending` by
    (Cases_on `i.inst_opcode = INVOKE`
     >- (drule_all make_ssa_order_cut_invoke_ok >> simp[]) >>
     drule_all make_ssa_order_cut_ordinary_step >>
     (metisTools.METIS_TAC [])) >>
  qexistsl [`k'`, `s1 with vs_inst_idx := SUC u.vs_inst_idx`, `pending`] >>
  simp[] >> irule (cj 2 frame_reach_rules) >> simp[] >> metis_tac[]
QED

Theorem make_ssa_order_reach_cut_block[local]:
  wf_function fn /\ wf_ssa fn /\ frame_reach C fn s0 k s /\
  make_ssa_order_cut fn s t ps /\ active_inst (ordered_fn fn) i t /\
  is_terminator i.inst_opcode /\ step_inst fuel C i t = OK t1 /\
  ~t1.vs_halted /\ enters_block (ordered_fn fn) t1 z /\
  active_inst (ordered_fn fn) j z ==>
  ?k' u pending. frame_reach C fn s0 k' u /\ make_ssa_order_cut fn u z pending
Proof
  strip_tac >>
  `~is_param_opcode i.inst_opcode` by
    (simp[is_param_opcode_iff] >> rpt strip_tac >> gvs[is_terminator_def]) >>
  drule_all make_ssa_order_reach_cut_align >>
  disch_then (qx_choosel_then [`u`, `pending`] strip_assume_tac) >>
  `active_inst fn i u` by metis_tac[frame_reach_active] >>
  drule_all make_ssa_order_block_step >>
  disch_then (qspecl_then [`tn`, `G`, `C`] strip_assume_tac) >>
  rename1 `active_inst fn k' z` >> qexistsl [`k'`, `z`, `[]`] >>
  simp[] >> irule (cj 3 frame_reach_rules) >> simp[] >> metis_tac[]
QED

Theorem make_ssa_order_reach_cut[local]:
  !C f s0 i t. frame_reach C f s0 i t ==>
    !fn. f = ordered_fn fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
      ?j s ps. frame_reach C fn s0 j s /\ make_ssa_order_cut fn s t ps
Proof
  ho_match_mp_tac frame_reach_strongind >> rpt conj_tac >> rpt strip_tac >> gvs[]
  >- (drule_all make_ssa_order_cut_enter >> strip_tac >>
      rename1 `active_inst fn k s1` >> qexistsl [`k`, `s1`, `[]`] >>
      simp[] >> irule (cj 1 frame_reach_rules) >> simp[])
  >- (qpat_x_assum `!fn. _` (qspec_then `fn` mp_tac) >> simp[] >> strip_tac >>
      qpat_assum `frame_reach C (ordered_fn fn) _ _ _`
        (mp_tac o MATCH_MP frame_reach_active) >> strip_tac >>
      drule_all make_ssa_order_reach_cut_next >> simp[]) >>
  qpat_x_assum `!fn. _` (qspec_then `fn` mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `frame_reach C (ordered_fn fn) _ _ _`
    (mp_tac o MATCH_MP frame_reach_active) >> strip_tac >>
  drule_all make_ssa_order_reach_cut_block >> simp[]
QED

Theorem make_ssa_order_param_ranges[local]:
  is_param_opcode i.inst_opcode ==> inst_mem_ranges i t = []
Proof
  simp[is_param_opcode_iff] >> strip_tac >>
  simp[unitMemInvTheory.inst_mem_ranges_def, source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem make_ssa_order_cut_param_observe[local]:
  make_ssa_order_cut fn s t ps /\ is_param_opcode i.inst_opcode ==>
  mem_corr j s i t /\ call_corr j s i t
Proof
  strip_tac >> drule make_ssa_order_cut_control >> strip_tac >>
  drule make_ssa_order_param_ranges >> strip_tac >>
  fs[execution_frame_def, venom_state_component_equality] >>
  fs[is_param_opcode_iff] >> gvs[mem_corr_def, call_corr_def,
    unitTransformDefsTheory.dalloca_no_wrap_def]
QED

Theorem make_ssa_order_cut_mem_observe[local]:
  make_ssa_order_cut fn s t ps /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands) ==>
  mem_corr i s i t
Proof
  strip_tac >> drule make_ssa_order_cut_control >> strip_tac >>
  drule_all make_ssa_order_cut_pair >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  drule_all o1FrameLockstepTheory.inst_mem_ranges_pair >> strip_tac >>
  `!x. MEM (Var x) i.inst_operands ==> lookup_var x s = lookup_var x t` by
    metis_tac[make_ssa_order_cut_operand_agree] >>
  fs[execution_frame_def, venom_state_component_equality] >>
  simp[mem_corr_def, unitTransformDefsTheory.dalloca_no_wrap_def] >>
  rpt strip_tac >>
  `eval_operand sz_op s = eval_operand sz_op t` by
    (irule make_ssa_decode_eval_same >> simp[] >> metis_tac[MEM]) >>
  metis_tac[]
QED

Theorem make_ssa_order_cut_call_observe[local]:
  make_ssa_order_cut fn s t ps /\ inst_wf i /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands) ==>
  call_corr i s i t
Proof
  strip_tac >> pure_rewrite_tac[call_corr_def] >> strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  `?nm ops. decode_invoke i = SOME (nm,ops)` by gvs[inst_wf_def, decode_invoke_def] >>
  drule_all make_ssa_order_call_setup >>
  disch_then (assume_tac o cj 1 o SPEC_ALL) >>
  asm_rewrite_tac[] >> qexistsl [`nm`, `ops`, `ops`] >> simp[]
QED

Theorem make_ssa_order_cut_exempt[local]:
  wf_function fn /\ wf_ssa fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\ mem_check_exempt fn i s ==>
  mem_check_exempt (ordered_fn fn) i t
Proof
  simp[mem_check_exempt_def] >> rpt strip_tac
  >- (disj1_tac >> drule_all make_ssa_order_revert_forward >> simp[]) >>
  disj2_tac >>
  drule_all (MATCH_MP make_ssa_order_cut_decode_given_window make_ssa_order_kept_decode_window) >>
  simp[]
QED

(* Non-PARAM observations are aligned at the very same instruction. The
   exemption implication is for that same source witness. *)
Theorem make_ssa_order_reach_observe[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  frame_reach C (ordered_fn fn) s0 i t ==>
  ?j s. frame_reach C fn s0 j s /\ mem_corr j s i t /\ call_corr j s i t /\
    (inst_mem_ranges i t <> [] /\ mem_check_exempt fn j s ==>
       mem_check_exempt (ordered_fn fn) i t)
Proof
  strip_tac >> drule make_ssa_order_reach_cut >>
  disch_then (qspec_then `fn` mp_tac) >> simp[] >> strip_tac >>
  `active_inst (ordered_fn fn) i t` by metis_tac[frame_reach_active] >>
  Cases_on `is_param_opcode i.inst_opcode`
  >- (qexistsl [`j`, `s`] >> simp[] >>
      drule_all make_ssa_order_cut_param_observe >>
      simp[make_ssa_order_param_ranges]) >>
  `inst_wf i` by metis_tac[make_ssa_order_cut_active_wf] >>
  drule_all make_ssa_order_reach_cut_align >>
  disch_then (qx_choosel_then [`u`, `pending`] strip_assume_tac) >>
  `active_inst fn i u` by metis_tac[frame_reach_active] >>
  `!p x. MEM p pending /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands` by
    metis_tac[] >>
  qexistsl [`i`, `u`] >> simp[] >> rpt conj_tac
  >- (drule_all make_ssa_order_cut_mem_observe >> simp[])
  >- (drule_all make_ssa_order_cut_call_observe >> simp[]) >>
  strip_tac >> drule_all make_ssa_order_cut_exempt >> simp[]
QED

(* Successful steps can be pulled back through the PARAM ordering even when
   the entry has too few arguments to execute every possible block. *)
Theorem make_ssa_order_frame_sim:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  (D = C \/
   (D = ordered_ctx C /\
    EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions)) ==>
  frame_sim L C D fn (ordered_fn fn) /\
  frame_sim_rf L C D fn (ordered_fn fn)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!s0 i t. frame_reach D (ordered_fn fn) s0 i t ==>
     ?j s. frame_reach C fn s0 j s /\ mem_corr j s i t /\ call_corr j s i t /\
       (inst_mem_ranges i t <> [] /\ mem_check_exempt fn j s ==>
          mem_check_exempt (ordered_fn fn) i t)` by
    (rpt strip_tac >> drule_all make_ssa_order_reach_source_context >>
     strip_tac >> drule_all make_ssa_order_reach_observe >> simp[]) >>
  simp[frame_sim_def, frame_sim_rf_def] >> metis_tac[]
QED
