Theory makeSsaOrderFrame
Ancestors
  makeSsaOrderCuts makeSsaOrderCtx makeSsaOrderExec makeSsaOrder
  ptrDiscipline contextCodegenRel calleeTransport stateFrame
  venomExecutionReplayProps venomExecSemantics venomExecProofs venomWf venomState venomInst
  venomInstProofs1 venomRetProps venomFnInstsProofs fmpStepStructural contextActiveInstProps
  o1ContractSimplifyCfgSrcFrame instIdxIndep list finite_map pred_set
  dftCommutation o1PassLift o1FrameLockstep callLayoutDefs dftScheduleOrder decodeStopReach

Theorem make_ssa_order_terminal_idx[local]:
  is_terminator i.inst_opcode ==>
  exec_result_map (\x. x with vs_inst_idx := 0)
    (step_inst fuel C' i (s with vs_inst_idx := k)) =
  exec_result_map (\x. x with vs_inst_idx := 0) (step_inst fuel C i s)
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
  simp[step_inst_non_invoke, terminator_step_inst_base_idx_norm0]
QED

Theorem make_ssa_order_pending_operands[local]:
  !ps s G.
    make_ssa_params_ready ps s /\
    (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) ops) ==>
    eval_operands ops (make_ssa_param_updates (make_ssa_param_reads ps s) s) =
      eval_operands ops s /\
    MAP (op_prov (make_ssa_param_provenance ps PG G)) ops = MAP (op_prov G) ops
Proof
  Induct >- simp[] >>
  rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  rename1 `is_param_opcode p.inst_opcode` >>
  `?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]` by
    metis_tac[make_ssa_order_param_shape] >>
  `~MEM (Var out) ops` by
    (qpat_assum `!p x. _ ==> ~MEM (Var x) ops`
       (qspecl_then [`p`, `out`] mp_tac) >> simp[]) >>
  qabbrev_tac `w = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  qpat_x_assum `!s G. _` (qspecl_then
    [`update_var out w s`, `step_prov PG G p ARB`] mp_tac) >>
  impl_tac
  >- (simp[make_ssa_params_ready_def, update_var_def] >> metis_tac[]) >>
  `make_ssa_param_reads ps (update_var out w s) = make_ssa_param_reads ps s` by
    (Induct_on `ps` >> simp[update_var_def]) >>
  simp[GSYM (Abbr `w`)] >>
  strip_tac >>
  conj_tac
  >- (qpat_assum `eval_operands _ _ = _` (fn th => ONCE_REWRITE_TAC [th]) >>
      irule eval_operands_update_var >> metis_tac[]) >>
  qpat_assum `MAP _ _ = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  drule_all make_ssa_order_param_ghost >> strip_tac >> simp[MAP_EQ_f] >>
  gen_tac >> Cases_on `e` >> simp[op_prov_def, FLOOKUP_set_prov] >>
  strip_tac >> rename1 `MEM (Var x) ops` >>
  `x <> out` by metis_tac[] >> simp[]
QED

Theorem make_ssa_order_call_setup:
  make_ssa_order_cut caller s t ps /\ decode_invoke i = SOME (name,ops) /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands) ==>
  eval_operands ops t = eval_operands ops s /\
  MAP (op_prov (make_ssa_param_provenance ps PG G)) ops = MAP (op_prov G) ops /\
  setup_callee (ordered_fn callee) args t = setup_callee callee args s
Proof
  strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  `?pre. i.inst_operands = pre::ops` by
    (fs[decode_invoke_def, AllCaseEqs()] >> metis_tac[]) >>
  `make_ssa_params_ready ps s /\ t =
    make_ssa_param_updates (make_ssa_param_reads ps s) s with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def] >>
  mp_tac (Q.SPECL [`ps`, `s`, `G`] make_ssa_order_pending_operands) >>
  impl_tac >- (fs[] >> metis_tac[]) >>
  strip_tac >>
  `scfg_data_agree (make_ssa_param_updates (make_ssa_param_reads ps s) s) t` by
    (qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx`
       (fn th => ONCE_REWRITE_TAC [th]) >> simp[scfg_data_agree_def]) >>
  simp[] >> conj_tac >- metis_tac[scfg_data_agree_eval_operands] >>
  irule setup_callee_execution_frame >>
  simp[fn_entry_label_def, entry_block_def, make_ssa_order_block_label] >>
  Cases_on `callee.fn_blocks` >> fs[make_ssa_order_block_label, execution_frame_def]
QED

Theorem make_ssa_order_enters_idx[local]:
  enters_block fn (s with vs_inst_idx := k) z <=> enters_block fn s z
Proof
  simp[enters_block_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  simp[eval_phis_idx] >> rename1 `eval_phis s bb.bb_instructions` >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[exec_result_map_def]
QED

Theorem make_ssa_order_block_step:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\ active_inst fn i s /\
  is_terminator i.inst_opcode /\ step_inst fuel C' i t = OK t1 /\
  ~t1.vs_halted /\ enters_block (ordered_fn fn) t1 z /\ active_inst (ordered_fn fn) j z ==>
  ps = [] /\ ?s1 k.
    step_inst fuel C i s = OK s1 /\ ~s1.vs_halted /\
    enters_block fn s1 z /\ active_inst fn k z /\ make_ssa_order_cut fn z z [] /\
    entry_prov (ordered_fn fn) t1 G = entry_prov fn s1 G /\
    entry_taint_vars (ordered_fn fn) t1 tn = entry_taint_vars fn s1 tn
Proof
  strip_tac >> drule_all make_ssa_order_cut_last >> strip_tac >>
  `?s1. step_inst fuel C i s = OK s1 /\
      t1 with vs_inst_idx := 0 = s1 with vs_inst_idx := 0` by
    (mp_tac (Q.INST [`k` |-> `t.vs_inst_idx`] make_ssa_order_terminal_idx) >>
     qpat_assum `t = s with vs_inst_idx := t.vs_inst_idx`
       (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     simp[] >> Cases_on `step_inst fuel C i s` >> simp[exec_result_map_def]) >>
  `s1.vs_halted = t1.vs_halted` by fs[venom_state_component_equality] >>
  `enters_block (ordered_fn fn) s1 z` by
    metis_tac[make_ssa_order_enters_idx] >>
  drule_all make_ssa_order_cut_enter >> strip_tac >>
  `t1.vs_current_bb = s1.vs_current_bb /\ t1.vs_prev_bb = s1.vs_prev_bb` by
    fs[venom_state_component_equality] >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  drule (Q.INST [`s` |-> `s1`] make_ssa_order_enter_block) >>
  simp[entry_prov_def, entry_taint_vars_def] >> metis_tac[]
QED

Theorem make_ssa_order_return_step[local]:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\ active_inst fn i s /\
  step_inst fuel C' i t = IntRet ret t_end ==>
  ps = [] /\ ?s_end. step_inst fuel C i s = IntRet ret s_end /\
    !u. merge_callee_state u s_end = merge_callee_state u t_end
Proof
  strip_tac >>
  `is_terminator i.inst_opcode` by
    (drule step_inst_IntRet_opcode >> rw[is_raw_return_opcode_def] >> simp[is_terminator_def]) >>
  drule_all make_ssa_order_cut_last >> strip_tac >>
  `?r. step_inst fuel C i s = IntRet ret r /\
       t_end with vs_inst_idx := 0 = r with vs_inst_idx := 0` by
    (mp_tac (Q.INST [`k` |-> `t.vs_inst_idx`] make_ssa_order_terminal_idx) >>
     qpat_assum `t = s with vs_inst_idx := t.vs_inst_idx`
       (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     simp[] >> Cases_on `step_inst fuel C i s` >> simp[exec_result_map_def]) >>
  metis_tac[merge_callee_state_callee_inst_idx]
QED

Theorem make_ssa_order_return_updates[local]:
  !ps s. (!x w. MEM (x,w) ps ==> ~MEM x outs) ==>
    bind_outputs outs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state (make_ssa_param_updates ps s) e)) =
    OPTION_MAP (make_ssa_param_updates ps)
      (bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s e)))
Proof
  Induct >> simp[] >> rpt gen_tac >> PairCases_on `h` >> simp[] >> strip_tac >>
  qpat_x_assum `!s. _ ==> _` (qspec_then `update_var h0 h1 s` mp_tac) >>
  simp[merge_callee_update_var] >>
  `!u. adopt_return_fmp ret (update_var h0 h1 u) =
       update_var h0 h1 (adopt_return_fmp ret u)` by
    (gen_tac >> Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, update_var_def]) >>
  simp[bind_outputs_update_var, optionTheory.OPTION_MAP_COMPOSE, combinTheory.o_DEF] >> metis_tac[]
QED

Theorem make_ssa_order_resume:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn call s /\ active_inst (ordered_fn fn) call t /\
  call.inst_opcode = INVOKE /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM x call.inst_outputs) /\
  bind_outputs call.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t e)) = SOME t1 /\
  active_inst (ordered_fn fn) j (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?s1 k.
    bind_outputs call.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state s e)) = SOME s1 /\
    active_inst fn k (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    make_ssa_order_cut fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx) ps
Proof
  strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  `make_ssa_params_ready ps s /\ t =
    make_ssa_param_updates (make_ssa_param_reads ps s) s with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def] >>
  `!x w. MEM (x,w) (make_ssa_param_reads ps s) ==> ~MEM x call.inst_outputs` by
    (simp[MEM_MAP] >> rpt strip_tac >>
     rename1 `MEM p ps` >>
     `inst_wf p /\ is_param_opcode p.inst_opcode` by
       fs[make_ssa_params_ready_def, EVERY_MEM] >>
     drule_all make_ssa_order_param_shape >> strip_tac >> gvs[] >>
     qpat_assum `!p x. MEM p ps /\ MEM x p.inst_outputs ==> _`
       (qspecl_then [`p`, `out`] mp_tac) >> simp[]) >>
  `?s1. bind_outputs call.inst_outputs ret.iret_values
          (adopt_return_fmp ret (merge_callee_state s e)) = SOME s1 /\
        t1 = make_ssa_param_updates (make_ssa_param_reads ps s) s1
               with vs_inst_idx := t.vs_inst_idx` by
    (`bind_outputs call.inst_outputs ret.iret_values
         (adopt_return_fmp ret
            (merge_callee_state (make_ssa_param_updates (make_ssa_param_reads ps s) s) e)) =
      OPTION_MAP (make_ssa_param_updates (make_ssa_param_reads ps s))
        (bind_outputs call.inst_outputs ret.iret_values
           (adopt_return_fmp ret (merge_callee_state s e)))` by
       (irule make_ssa_order_return_updates >> first_assum ACCEPT_TAC) >>
     `merge_callee_state t e =
       merge_callee_state (make_ssa_param_updates (make_ssa_param_reads ps s) s) e
          with vs_inst_idx := t.vs_inst_idx` by
       (qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx`
          (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
        simp[merge_callee_state_def, venom_state_accfupds, combinTheory.o_DEF]) >>
     qpat_x_assum `bind_outputs _ _ _ = SOME t1` mp_tac >>
     simp[adopt_return_fmp_idx, bind_outputs_idx] >>
     Cases_on `bind_outputs call.inst_outputs ret.iret_values
                 (adopt_return_fmp ret (merge_callee_state s e))` >> simp[]) >>
  `!a b. bind_outputs call.inst_outputs ret.iret_values
           (adopt_return_fmp ret (merge_callee_state a e)) = SOME b ==>
    b.vs_current_bb = a.vs_current_bb /\ b.vs_params = a.vs_params /\
    b.vs_return_pc_token = a.vs_return_pc_token` by
    (rpt gen_tac >> disch_tac >>
     mp_tac (Q.ISPEC `\u. (u.vs_current_bb,u.vs_params,u.vs_return_pc_token)`
               bind_outputs_preserves) >>
     simp[update_var_def] >>
     disch_then (qspecl_then [`call.inst_outputs`, `ret.iret_values`,
       `adopt_return_fmp ret (merge_callee_state a e)`, `b`] mp_tac) >>
     Cases_on `ret.iret_adopt_fmp` >>
     simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb /\
    s1.vs_params = s.vs_params /\ s1.vs_return_pc_token = s.vs_return_pc_token` by metis_tac[] >>
  `make_ssa_params_ready ps s1 /\
    make_ssa_param_reads ps s1 = make_ssa_param_reads ps s` by
    fs[make_ssa_params_ready_def] >>
  `t1.vs_inst_idx = t.vs_inst_idx` by
    (qpat_assum `bind_outputs _ _ _ = SOME t1`
       (mp_tac o MATCH_MP bind_outputs_inst_idx) >>
     simp[adopt_return_fmp_inst_idx, merge_callee_state_inst_idx]) >>
  qexists_tac `s1` >> simp[] >>
  mp_tac (Q.INST [`i` |-> `call`] make_ssa_order_cut_next) >>
  simp[is_param_opcode_iff] >> metis_tac[]
QED

Theorem make_ssa_order_return_ghosts[local]:
  !ps G (tv:(string,num set) fmap).
    make_ssa_params_ready ps s /\
    (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM x outs) ==>
    DRESTRICT (make_ssa_param_provenance ps PG G) (COMPL (set outs)) =
      make_ssa_param_provenance ps PG (DRESTRICT G (COMPL (set outs))) /\
    DRESTRICT (FOLDL (\m p. m |+ (HD p.inst_outputs,{})) tv ps) (COMPL (set outs)) =
      FOLDL (\m p. m |+ (HD p.inst_outputs,{})) (DRESTRICT tv (COMPL (set outs))) ps
Proof
  Induct >> simp[make_ssa_params_ready_def] >> rpt gen_tac >> strip_tac >>
  rename1 `is_param_opcode p.inst_opcode` >>
  drule_all make_ssa_order_param_shape >> strip_tac >>
  `~MEM out outs` by
    (qpat_assum `!p x. _ ==> ~MEM x outs` (qspecl_then [`p`, `out`] mp_tac) >> simp[]) >>
  `!g. DRESTRICT (step_prov PG g p ARB) (COMPL (set outs)) =
       step_prov PG (DRESTRICT g (COMPL (set outs))) p ARB` by
    (gen_tac >> drule_all make_ssa_order_param_ghost >> strip_tac >>
     simp[fmap_eq_flookup, FLOOKUP_set_prov, FLOOKUP_DRESTRICT] >>
     rpt strip_tac >> rw[] >> gvs[]) >>
  `DRESTRICT (tv |+ (out,{})) (COMPL (set outs)) =
    DRESTRICT tv (COMPL (set outs)) |+ (out,{})` by
    simp[DRESTRICT_FUPDATE] >>
  qpat_x_assum `!G tv. _` (qspecl_then [`step_prov PG G p ARB`, `tv |+ (out,{})`] mp_tac) >>
  impl_tac >- (fs[make_ssa_params_ready_def] >> metis_tac[]) >>
  simp[]
QED

Definition make_ssa_order_suspended_def:
  make_ssa_order_suspended C f f' <=>
    MEM f.cf_fn C.ctx_functions /\ wf_function f.cf_fn /\ f'.cf_fn = ordered_fn f.cf_fn /\
    f'.cf_inst = f.cf_inst /\ f.cf_inst.inst_opcode = INVOKE /\
    f'.cf_params = f.cf_params /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\
    active_inst f'.cf_fn f'.cf_inst f'.cf_state /\
    ?ps. make_ssa_order_cut f.cf_fn f.cf_state f'.cf_state ps /\
      f'.cf_prov = make_ssa_param_provenance ps f.cf_params f.cf_prov /\
      f'.cf_tvar = (make_ssa_param_taint ps (entry_taint with t_var := f.cf_tvar)).t_var /\
      (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM x f.cf_inst.inst_outputs)
End

Theorem make_ssa_order_frame_return[local]:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\ active_inst fn i s /\
  step_inst fuel (ordered_ctx C) i t = IntRet ret t_end /\ make_ssa_order_suspended C f f' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state t_end)) = SOME t1 /\
  active_inst f'.cf_fn j (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  ps = [] /\ ?s_end s1 k pending.
    step_inst fuel C i s = IntRet ret s_end /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s1 /\
    active_inst f.cf_fn k (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    make_ssa_order_cut f.cf_fn (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) pending /\
    DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)) =
      make_ssa_param_provenance pending f.cf_params
        (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))) /\
    tn with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)) =
      make_ssa_param_taint pending
        (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`C'` |-> `ordered_ctx C`] make_ssa_order_return_step) >>
  simp[] >> strip_tac >>
  rename1 `step_inst fuel C i s = IntRet ret s_end` >>
  gvs[make_ssa_order_suspended_def] >>
  rename1 `make_ssa_order_cut f.cf_fn f.cf_state f'.cf_state pending` >>
  drule_all make_ssa_order_resume >> strip_tac >>
  `make_ssa_params_ready pending f.cf_state` by fs[make_ssa_order_cut_def] >>
  mp_tac (Q.SPECL [`pending`, `f.cf_prov`, `f.cf_tvar`]
    (Q.INST [`s` |-> `f.cf_state`, `PG` |-> `f.cf_params`,
             `outs` |-> `f.cf_inst.inst_outputs`] make_ssa_order_return_ghosts)) >>
  impl_tac >- metis_tac[] >>
  strip_tac >> simp[] >> metis_tac[]
QED

Theorem make_ssa_order_lookup[local]:
  lookup_function nm (MAP (\f. ordered_fn f) C.ctx_functions) = SOME f' ==>
  ?f. lookup_function nm C.ctx_functions = SOME f /\ f' = ordered_fn f /\
    MEM f C.ctx_functions
Proof
  simp[lookup_function_map] >> Cases_on `lookup_function nm C.ctx_functions` >>
  simp[] >> metis_tac[lookup_function_MEM]
QED

Theorem make_ssa_order_active_wf:
  wf_function fn /\ fn_inst_wf fn /\ make_ssa_order_cut fn s t ps /\
  active_inst (ordered_fn fn) i t ==> inst_wf i
Proof
  strip_tac >> drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
  `MEM i (make_ssa_order_block bb).bb_instructions` by
    metis_tac[rich_listTheory.MEM_DROP_IMP, MEM] >>
  `MEM i bb.bb_instructions` by
    fs[makeSsaDefsTheory.make_ssa_order_block_def, MEM_FILTER] >>
  fs[fn_inst_wf_def] >> metis_tac[venomExecProofsTheory.lookup_block_MEM]
QED

Theorem make_ssa_order_frame_reachable_while:
  !Q vs C' stk' PG G' tn' fn' i' t.
    frame_reachable_while F Q vs C' stk' PG G' tn' fn' i' t ==>
    !C. C' = ordered_ctx C /\ EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions /\
    (!G tn f i s. active_inst f i s /\ is_param_opcode i.inst_opcode ==> Q G tn f i s) /\
    (!PG G tn f i s t ps.
      wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
      make_ssa_order_cut f s t ps /\ active_inst f i s /\ active_inst (ordered_fn f) i t /\
      ~is_param_opcode i.inst_opcode /\
      Q (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn) (ordered_fn f) i t ==>
      Q G tn f i s) ==>
    ?stk G tn fn i s ps.
      frame_reachable_while F Q vs C stk PG G tn fn i s /\ MEM fn C.ctx_functions /\
      fn' = ordered_fn fn /\ make_ssa_order_cut fn s t ps /\
      G' = make_ssa_param_provenance ps PG G /\ tn' = make_ssa_param_taint ps tn /\
      LIST_REL (make_ssa_order_suspended C) stk stk'
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume make_ssa_order_frame_reachable_while[entry]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  drule make_ssa_order_lookup >> strip_tac >> gvs[] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  `wf_function fn` by fs[EVERY_MEM] >>
  drule_all make_ssa_order_cut_enter >> strip_tac >>
  rename1 `active_inst fn k s1` >>
  qexistsl [`FEMPTY`, `entry_taint`, `fn`, `k`, `s1`, `[]`] >>
  simp[] >> irule frame_reachable_while_entry >> simp[] >> metis_tac[]
QED

Resume make_ssa_order_frame_reachable_while[next]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!C. _` drule_all >>
  disch_then (qx_choosel_then [`stkS`, `GS`, `tnS`, `fnS`, `iS`, `sS`, `ps`]
    strip_assume_tac) >>
  gvs[] >>
  `wf_function fnS /\ fn_inst_wf fnS /\ wf_ssa fnS` by fs[EVERY_MEM] >>
  rename1 `step_inst fuel (ordered_ctx C) inst _ = OK _` >>
  Cases_on `is_param_opcode inst.inst_opcode`
  >- (`inst_wf inst` by metis_tac[make_ssa_order_active_wf] >>
      drule_all make_ssa_order_cut_param_step >> strip_tac >>
      qexistsl [`stkS`, `GS`, `tnS`, `fnS`, `iS`, `sS`, `ps ++ [inst]`] >> simp[]) >>
  drule_all make_ssa_order_cut_align_while >>
  disch_then (qx_choosel_then [`u`, `G0`, `tn0`, `rest`] strip_assume_tac) >>
  `active_inst fnS inst u` by metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active] >>
  `Q G0 tn0 fnS inst u` by metis_tac[] >>
  drule_all make_ssa_order_cut_ordinary_step >>
  disch_then (qspecl_then [`tn0`, `PG`, `G0`, `C`]
    (qx_choosel_then [`v`, `k`] strip_assume_tac)) >>
  qexistsl [`stkS`, `step_prov PG G0 inst v`, `step_taint inst u v tn0`,
            `fnS`, `k`, `v with vs_inst_idx := SUC u.vs_inst_idx`, `rest`] >>
  simp[] >> irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_while_next)) >>
  simp[] >> metis_tac[]
QED

Resume make_ssa_order_frame_reachable_while[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!C. _` drule_all >>
  disch_then (qx_choosel_then [`stkS`, `GS`, `tnS`, `fnS`, `iS`, `sS`, `ps`]
    strip_assume_tac) >>
  gvs[] >>
  `wf_function fnS /\ fn_inst_wf fnS /\ wf_ssa fnS` by fs[EVERY_MEM] >>
  rename1 `step_inst fuel (ordered_ctx C) inst _ = OK _` >>
  `~is_param_opcode inst.inst_opcode` by
    (simp[is_param_opcode_iff] >> rpt strip_tac >> gvs[is_terminator_def]) >>
  drule_all make_ssa_order_cut_align_while >>
  disch_then (qx_choosel_then [`u`, `G0`, `tn0`, `rest`] strip_assume_tac) >>
  `active_inst fnS inst u` by metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active] >>
  `Q G0 tn0 fnS inst u` by metis_tac[] >>
  drule_all make_ssa_order_block_step >>
  disch_then (qspecl_then [`tn0`, `G0`, `C`] strip_assume_tac) >>
  rename1 `step_inst fuel C inst u = OK v` >>
  rename1 `active_inst fnS k s1` >>
  qexistsl [`stkS`, `entry_prov fnS v G0`, `entry_taint_vars fnS v tn0`,
            `fnS`, `k`, `s1`, `[]`] >>
  gvs[] >> irule frame_reachable_while_block >> simp[] >> metis_tac[]
QED

Resume make_ssa_order_frame_reachable_while[call]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!C. _` drule_all >>
  disch_then (qx_choosel_then [`stkS`, `GS`, `tnS`, `fnS`, `iS`, `sS`, `ps`]
    strip_assume_tac) >>
  gvs[] >>
  drule make_ssa_order_lookup >>
  disch_then (qx_choose_then `calleeS` strip_assume_tac) >> gvs[] >>
  `wf_function fnS /\ fn_inst_wf fnS /\ wf_ssa fnS /\ wf_function calleeS` by fs[EVERY_MEM] >>
  rename1 `call.inst_opcode = INVOKE` >>
  `~is_param_opcode call.inst_opcode` by simp[is_param_opcode_iff] >>
  drule_all make_ssa_order_cut_align_while >>
  disch_then (qx_choosel_then [`u`, `G0`, `tn0`, `rest`] strip_assume_tac) >>
  `active_inst fnS call u` by metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active] >>
  `Q G0 tn0 fnS call u` by metis_tac[] >>
  `!p x. MEM p rest /\ MEM x p.inst_outputs ==> ~MEM (Var x) call.inst_operands` by metis_tac[] >>
  drule_all make_ssa_order_call_setup >>
  disch_then (qspecl_then [`calleeS`, `args`, `PG`, `G0`] strip_assume_tac) >>
  drule_all make_ssa_order_cut_enter >> strip_tac >>
  rename1 `active_inst calleeS k s1` >>
  qabbrev_tac `frm = <| cf_fn := fnS; cf_inst := call; cf_state := u;
                   cf_params := PG; cf_prov := G0; cf_tvar := tn0.t_var |>` >>
  qexistsl [`frm::stkS`, `FEMPTY`, `tn0 with t_var := FEMPTY`,
            `calleeS`, `k`, `s1`, `[]`] >>
  simp[make_ssa_order_suspended_def, Abbr `frm`] >>
  conj_tac
  >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[]) >>
  fs[taint_component_equality] >> qexists_tac `rest` >> simp[] >> metis_tac[]
QED

Resume make_ssa_order_frame_reachable_while[ret]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!C. _` drule_all >>
  disch_then (qx_choosel_then [`stkS`, `GS`, `tnS`, `fnS`, `iS`, `sS`, `ps`]
    strip_assume_tac) >>
  Cases_on `stkS` >> gvs[] >>
  rename1 `make_ssa_order_suspended C fS f` >>
  `wf_function fnS /\ fn_inst_wf fnS /\ wf_ssa fnS` by fs[EVERY_MEM] >>
  rename1 `step_inst fuel (ordered_ctx C) rinst _ = IntRet ret _` >>
  `is_raw_return_opcode rinst.inst_opcode` by metis_tac[step_inst_IntRet_opcode] >>
  `~is_param_opcode rinst.inst_opcode` by
    (qpat_x_assum `is_raw_return_opcode rinst.inst_opcode`
       (strip_assume_tac o REWRITE_RULE [is_raw_return_opcode_def]) >>
     asm_simp_tac (srw_ss()) [is_param_opcode_iff]) >>
  drule_all make_ssa_order_cut_align_while >>
  disch_then (qx_choosel_then [`u`, `G0`, `tn0`, `rest`] strip_assume_tac) >>
  `active_inst fnS rinst u` by metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active] >>
  `Q G0 tn0 fnS rinst u` by metis_tac[] >>
  drule_all make_ssa_order_frame_return >> disch_then (qspec_then `tn0` strip_assume_tac) >>
  rename1 `bind_outputs fS.cf_inst.inst_outputs _ _ = SOME v` >>
  rename1 `active_inst fS.cf_fn k _` >>
  rename1 `LIST_REL (make_ssa_order_suspended C) stk0 _` >>
  rename1 `make_ssa_order_cut fS.cf_fn _ _ pending` >>
  rename1 `step_inst fuel C rinst u = IntRet ret eS` >>
  `frame_reachable_while F Q vs C stk0 fS.cf_params
     (DRESTRICT fS.cf_prov (COMPL (set fS.cf_inst.inst_outputs)))
     (tn0 with t_var := DRESTRICT fS.cf_tvar (COMPL (set fS.cf_inst.inst_outputs)))
     fS.cf_fn k (v with vs_inst_idx := SUC fS.cf_state.vs_inst_idx)` by
    (irule frame_reachable_while_ret >> simp[] >>
     qexistsl [`G0`, `PG`, `fnS`, `fuel`, `ret`, `rinst`, `u`, `eS`] >> simp[]) >>
  fs[make_ssa_order_suspended_def] >>
  qexistsl [`stk0`, `DRESTRICT fS.cf_prov (COMPL (set fS.cf_inst.inst_outputs))`,
            `tn0 with t_var := DRESTRICT fS.cf_tvar (COMPL (set fS.cf_inst.inst_outputs))`,
            `fS.cf_fn`, `k`, `v with vs_inst_idx := SUC fS.cf_state.vs_inst_idx`,
            `pending`] >>
  gvs[]
QED

Finalise make_ssa_order_frame_reachable_while

Theorem make_ssa_order_frame_reachable:
  !vs C' stk' PG G' tn' fn' i' t.
    frame_reachable F vs C' stk' PG G' tn' fn' i' t ==>
    !C. C' = ordered_ctx C /\ EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions ==>
    ?stk G tn fn i s ps.
      frame_reachable F vs C stk PG G tn fn i s /\ MEM fn C.ctx_functions /\
      fn' = ordered_fn fn /\ make_ssa_order_cut fn s t ps /\
      G' = make_ssa_param_provenance ps PG G /\ tn' = make_ssa_param_taint ps tn /\
      LIST_REL (make_ssa_order_suspended C) stk stk'
Proof
  mp_tac (Q.SPEC `\G tn fn i s. T` make_ssa_order_frame_reachable_while) >>
  simp[frame_reachable_unguarded]
QED

Theorem make_ssa_order_pending_var[local]:
  !ps s G tn.
    make_ssa_params_ready ps s /\ (!p. MEM p ps ==> ~MEM x p.inst_outputs) ==>
    lookup_var x (make_ssa_param_updates (make_ssa_param_reads ps s) s) = lookup_var x s /\
    FLOOKUP (make_ssa_param_provenance ps PG G) x = FLOOKUP G x /\
    var_taint (make_ssa_param_taint ps tn).t_var x = var_taint tn.t_var x
Proof
  Induct >> simp[] >> rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  drule_all make_ssa_order_param_shape >> strip_tac >>
  rename1 `p.inst_outputs = [out]` >>
  `x <> out` by
    (qpat_assum `!p'. _ ==> ~MEM x p'.inst_outputs` (qspec_then `p` mp_tac) >>
     simp_tac pure_ss [ASSUME ``p.inst_outputs = [out]``, MEM] >> decide_tac) >>
  qabbrev_tac `w = if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                   else EL (w2n idx) s.vs_params` >>
  qabbrev_tac `u = update_var out w s` >>
  `make_ssa_param_reads ps u = make_ssa_param_reads ps s` by
    (Induct_on `ps` >> simp[Abbr `u`, update_var_def]) >>
  qpat_x_assum `!s G tn. _` (qspecl_then
    [`u`, `step_prov PG G p ARB`, `tn with t_var := tn.t_var |+ (out,{})`] mp_tac) >>
  impl_tac >- (fs[make_ssa_params_ready_def, Abbr `u`, update_var_def] >> metis_tac[]) >>
  simp[GSYM (Abbr `w`), GSYM (Abbr `u`)] >>
  drule_all make_ssa_order_param_ghost >> strip_tac >>
  strip_tac >> fs[lookup_var_def, update_var_def, var_taint_def,
       FLOOKUP_UPDATE, FLOOKUP_set_prov]
QED

Theorem make_ssa_order_cut_pair:
  make_ssa_order_cut fn s t ps /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands) ==>
  inst_pair (FUN_FMAP I (set (operand_vars i.inst_operands))) i i /\
  state_rel (FUN_FMAP I (set (operand_vars i.inst_operands))) s t /\
  ghost_rel (FUN_FMAP I (set (operand_vars i.inst_operands))) G tn
    (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn)
Proof
  strip_tac >> drule make_ssa_order_cut_control >> strip_tac >>
  `make_ssa_params_ready ps s /\ t =
    make_ssa_param_updates (make_ssa_param_reads ps s) s with vs_inst_idx := t.vs_inst_idx` by
    fs[make_ssa_order_cut_def] >>
  `!x. MEM (Var x) i.inst_operands ==>
    lookup_var x t = lookup_var x s /\
    FLOOKUP (make_ssa_param_provenance ps PG G) x = FLOOKUP G x /\
    var_taint (make_ssa_param_taint ps tn).t_var x = var_taint tn.t_var x` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.SPECL [`ps`, `s`, `G`, `tn`] make_ssa_order_pending_var) >>
     impl_tac >- metis_tac[] >>
     qpat_assum `t = _ with vs_inst_idx := t.vs_inst_idx`
       (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[lookup_var_def]) >>
  simp[inst_pair_def, LIST_REL_EL_EQN, state_rel_def, vars_rel_def, ghost_rel_def,
       vars_ghost_rel_def, FLOOKUP_FUN_FMAP, MEM_operand_vars_eq_Var] >>
  conj_tac
  >- (rpt strip_tac >> rename1 `k < LENGTH _` >>
      Cases_on `EL k i.inst_operands` >> simp[op_rename_def, FLOOKUP_FUN_FMAP] >>
      metis_tac[MEM_EL, MEM_operand_vars_eq_Var]) >>
  fs[execution_frame_def] >> metis_tac[]
QED

Theorem make_ssa_order_frame_observe:
  frame_reachable F vs (ordered_ctx C) stk' PG G' tn' fn' i t /\
  EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions /\
  ~is_param_opcode i.inst_opcode ==>
  ?stk G tn fn s pending.
    frame_reachable F vs C stk PG G tn fn i s /\ MEM fn C.ctx_functions /\
    fn' = ordered_fn fn /\ make_ssa_order_cut fn s t pending /\
    G' = make_ssa_param_provenance pending PG G /\ tn' = make_ssa_param_taint pending tn /\
    (!p x. MEM p pending /\ MEM x p.inst_outputs ==>
       ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) /\
    inst_pair (FUN_FMAP I (set (operand_vars i.inst_operands))) i i /\
    state_rel (FUN_FMAP I (set (operand_vars i.inst_operands))) s t /\
    ghost_rel (FUN_FMAP I (set (operand_vars i.inst_operands))) G tn G' tn'
Proof
  strip_tac >> drule make_ssa_order_frame_reachable >>
  disch_then (qspec_then `C` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`stk`, `G`, `tn`, `fn`, `j`, `s`, `ps`] strip_assume_tac) >>
  `wf_function fn /\ wf_ssa fn` by fs[EVERY_MEM] >>
  `active_inst (ordered_fn fn) i t` by metis_tac[scfg_frame_reachable_active] >>
  drule_all make_ssa_order_cut_align >>
  disch_then (qx_choosel_then [`u`, `G0`, `tn0`, `rest`] strip_assume_tac) >>
  qexistsl [`stk`, `G0`, `tn0`, `fn`, `u`, `rest`] >>
  simp[] >>
  `!p x. MEM p rest /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands` by metis_tac[] >>
  drule_all make_ssa_order_cut_pair >>
  disch_then (qspecl_then [`tn0`, `PG`, `G0`] strip_assume_tac) >>
  fs[] >> first_assum ACCEPT_TAC
QED
