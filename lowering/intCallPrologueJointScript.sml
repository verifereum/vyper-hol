Theory intCallPrologueJoint
Ancestors
  intCallMaterializeFull intCallCallee intCallEntryFull moduleLowering
  compileEnv exprLoweringProps loweringStateRelDefs fragExec fragExecMem
  venomState venomInst venomExecSemantics instIdxIndep list rich_list
  arithmetic finite_map words bodyPtrDefs ptrDiscipline memSafeRun
  instSeqComposePtr fragGasSeqPtr ghostPcTransportPtr bodyFullUnwrapRun
  allocationPtr bodyPtrMakeArrayCopyStep robustCopyTransportPtr
  memoryValueEncoding memoryValueFrame unitTransformDefs
  emitHelper localPtrsProps venomMemDefs contextCodegenRel codegenRel loweringHalt

Definition joint_append_def[local]:
  joint_append a b <=>
    b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
    a.cs_next_var <= b.cs_next_var /\
    b.cs_current_insts = a.cs_current_insts ++ emitted_insts a b /\
    EVERY (\i. i.inst_opcode = PARAM \/ i.inst_opcode = ALLOCA \/
               i.inst_opcode = MSTORE) (emitted_insts a b)
End

Theorem joint_append_intro[local]:
  b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
  a.cs_next_var <= b.cs_next_var /\
  b.cs_current_insts = a.cs_current_insts ++ code /\
  EVERY (\i. i.inst_opcode = PARAM \/ i.inst_opcode = ALLOCA \/
             i.inst_opcode = MSTORE) code ==>
  joint_append a b
Proof
  strip_tac >> simp[joint_append_def, emitted_insts_def, DROP_LENGTH_APPEND]
QED

Theorem joint_append_refl[local]:
  joint_append a a
Proof
  simp[joint_append_def, emitted_insts_refl]
QED

Theorem joint_append_compose[local]:
  joint_append a b /\ joint_append b c ==>
  joint_append a c /\
  emitted_insts a c = emitted_insts a b ++ emitted_insts b c
Proof
  strip_tac >>
  `emitted_insts a c = emitted_insts a b ++ emitted_insts b c` by
    (irule emitted_insts_append >> fs[joint_append_def]) >>
  fs[joint_append_def, EVERY_APPEND, APPEND_ASSOC] >> decide_tac
QED

Theorem joint_append_extends[local]:
  joint_append a b ==> cs_extends a b
Proof
  simp[joint_append_def, cs_extends_def] >> strip_tac >>
  qexists_tac `[]` >> simp[]
QED

Theorem joint_append_reserved[local]:
  joint_append a b /\ not_fresh_at a p ==> not_fresh_at b p
Proof
  rw[joint_append_def, not_fresh_at_def] >>
  first_x_assum irule >> decide_tac
QED

Theorem joint_append_allowed[local]:
  joint_append a b ==>
  EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
             i.inst_opcode <> DALLOCA /\ ~is_terminator i.inst_opcode)
        (emitted_insts a b)
Proof
  simp[joint_append_def, EVERY_MEM] >> rpt strip_tac >>
  res_tac >> gvs[is_terminator_def]
QED

Theorem joint_append_members[local]:
  joint_append a b /\ fn_has_code a b func /\ MEM i (emitted_insts a b) ==>
  MEM i (fn_insts func)
Proof
  rw[joint_append_def, fn_has_code_def, IS_PREFIX_APPEND] >>
  irule lookup_block_fn_insts >> goal_assum (drule_at Any) >> simp[]
QED

Theorem joint_param_emit[local]:
  emit_op PARAM [Lit (n2w idx)] st = (arg,mid) ==>
  arg = Var (STRING #"%" (toString st.cs_next_var)) /\
  mid.cs_next_var = st.cs_next_var + 1 /\ mid.cs_next_id = st.cs_next_id + 1 /\
  joint_append st mid /\
  emitted_insts st mid = [mk_inst st.cs_next_id PARAM [Lit (n2w idx)]
                                  [STRING #"%" (toString st.cs_next_var)]]
Proof
  simp[emit_op_def, comp_bind_def, comp_return_def, comp_ignore_bind_def,
       fresh_id_def, fresh_var_def, emit_def] >> strip_tac >>
  gvs[joint_append_def, emitted_insts_def, DROP_LENGTH_APPEND, mk_inst_def]
QED

Theorem joint_materialize_shape[local]:
  materialize_internal_params ce [(nm,stack,arg)] st = (ce',mid) ==>
  joint_append st mid /\
  !key. key <> nm ==> FLOOKUP ce'.ce_vars key = FLOOKUP ce.ce_vars key
Proof
  Cases_on `FLOOKUP ce.ce_vars nm` >>
  TRY (rename1 `FLOOKUP ce.ce_vars nm = SOME loc` >> Cases_on `loc`) >>
  Cases_on `stack` >>
  fs[materialize_internal_params_def, comp_return_def, emit_op_def,
     emit_void_def, comp_bind_def, comp_ignore_bind_def, fresh_id_def,
     fresh_var_def, emit_def] >>
  strip_tac >> gvs[joint_append_refl, FLOOKUP_UPDATE] >>
  simp[joint_append_def, emitted_insts_def, mk_inst_def] >>
  pure_once_rewrite_tac[GSYM APPEND_ASSOC] >> simp[DROP_LENGTH_APPEND]
QED

Theorem joint_compile_shape[local]:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') ==>
    joint_append st st'
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def, joint_append_refl] >>
  Cases >> rpt gen_tac >> simp[compile_internal_prologue_args_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  drule joint_param_emit >> strip_tac >>
  drule joint_materialize_shape >> strip_tac >> first_x_assum drule >>
  metis_tac[joint_append_compose]
QED

Theorem joint_mat_frame_refl[local]:
  mat_frame st s s
Proof
  simp[mat_frame_def, venom_state_component_equality]
QED

Theorem joint_mat_frame_trans[local]:
  mat_frame a s t /\ mat_frame b t u /\ joint_append a b ==>
  mat_frame a s u
Proof
  `!a b p. joint_append a b /\ not_fresh_at a p ==> not_fresh_at b p` by
    metis_tac[joint_append_reserved] >>
  simp[mat_frame_def] >> strip_tac >>
  gvs[venom_state_component_equality] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem joint_stack_size_lookup[local]:
  !params ce ce'.
    (!nm. MEM nm (MAP FST params) ==>
       FLOOKUP ce.ce_vars nm = FLOOKUP ce'.ce_vars nm) ==>
    internal_stack_size ce params = internal_stack_size ce' params
Proof
  Induct >- simp[internal_stack_size_def] >>
  Cases >> simp[internal_stack_size_def] >> metis_tac[]
QED

Theorem joint_param_raw[local]:
  emit_op PARAM [Lit (n2w idx)] st = (Var x,mid) /\
  idx < LENGTH s.vs_params /\ idx < dimword (:256) /\
  mat_inv func ce env st s f0 mr ==>
  let t = update_var x (EL idx s.vs_params) s in
    not_fresh_at mid x /\ lookup_var x t = SOME (EL idx s.vs_params) /\
    step_inst_base (mk_inst st.cs_next_id PARAM [Lit (n2w idx)] [x]) s = OK t /\
    mat_inv func ce env mid t f0 mr /\ mat_frame st s t
Proof
  simp[emit_op_def, comp_bind_def, comp_return_def, comp_ignore_bind_def,
       fresh_id_def, fresh_var_def, emit_def] >> strip_tac >> gvs[] >>
  qabbrev_tac `x = STRING #"%" (toString st.cs_next_var)` >>
  qabbrev_tac `t = update_var x (EL idx s.vs_params) s` >>
  `step_inst_base (mk_inst st.cs_next_id PARAM [Lit (n2w idx)] [x]) s = OK t` by
    (PURE_ONCE_REWRITE_TAC[step_inst_base_def] >>
     gvs[Abbr `t`, mk_inst_def, wordsTheory.w2n_n2w, LESS_MOD]) >>
  `not_scope_ptr ce [env] x` by
    (simp[Abbr `x`] >> irule local_ptrs_rel_fresh_not_scope_ptr >>
     qexistsl_tac [`func`, `s`, `st`] >> fs[mat_inv_def]) >>
  `!n b sz. local_region ce [env] t n b sz ==>
    local_region ce [env] s n b sz` by
    (`!n b sz. local_region ce [env] t n b sz <=>
        local_region ce [env] s n b sz` suffices_by simp[] >>
     rpt gen_tac >> irule local_region_lookup_cong >> rpt strip_tac >>
     `p <> x` by (fs[not_scope_ptr_def] >> metis_tac[]) >>
     simp[Abbr `t`, update_var_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  `local_ptrs_rel func ce [env] t` by
    (simp[Abbr `t`] >> irule local_ptrs_rel_update_var >> fs[mat_inv_def]) >>
  simp[Abbr `t`, Abbr `x`, not_fresh_at_def, fresh_vars_wrt_def,
       lookup_var_def, update_var_def, FLOOKUP_UPDATE, ASCIInumbersTheory.toString_inj,
       mat_frame_def, venom_state_component_equality] >>
  fs[mat_inv_def, update_var_def, alloca_inv_def, allocas_non_overlapping_def,
     alloca_next_valid_def] >>
  rpt conj_tac >> rpt strip_tac >>
  fs[fresh_vars_wrt_def, FLOOKUP_UPDATE, ASCIInumbersTheory.toString_inj] >>
  res_tac >> fs[] >> decide_tac
QED
Definition joint_reserved_def[local]:
  joint_reserved ce st <=>
    (!nm p sz. FLOOKUP ce.ce_vars nm = SOME (PtrVar (Var p) sz) ==>
       not_fresh_at st p) /\
    (!p. ce.ce_imm_alloca = SOME (Var p) ==> not_fresh_at st p) /\
    (!p sz. ce.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at st p) /\
    (!p sz. ce.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at st p)
End

Definition joint_bind_def[local]:
  joint_bind ce nm p sz =
    ce with ce_vars updated_by (\m. m |+ (nm,PtrVar (Var p) sz))
End

Theorem joint_reserved_mono[local]:
  joint_append a b /\ joint_reserved ce a ==> joint_reserved ce b
Proof
  simp[joint_reserved_def] >> metis_tac[joint_append_reserved]
QED

Theorem joint_reserved_bind[local]:
  joint_reserved ce st /\ not_fresh_at st p ==>
  joint_reserved (joint_bind ce nm p sz) st
Proof
  simp[joint_reserved_def, joint_bind_def, FLOOKUP_UPDATE] >>
  rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem joint_fresh_distinct[local]:
  not_fresh_at st p ==> p <> STRING #"%" (toString st.cs_next_var)
Proof
  simp[not_fresh_at_def] >> metis_tac[LESS_EQ_REFL]
QED

Theorem joint_issued_reserved[local]:
  a.cs_next_var < b.cs_next_var ==>
  not_fresh_at b (STRING #"%" (toString a.cs_next_var))
Proof
  simp[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >> decide_tac
QED

Definition joint_room_def[local]:
  joint_room ctx func s <=>
    (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
      s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp)
End

Definition joint_ghost_frame_def[local]:
  joint_ghost_frame st f0 (G : string |-> num # num) tn J qt <=>
    (!p. not_fresh_at st p ==>
      FLOOKUP J p = FLOOKUP G p /\ op_taint qt (Var p) = op_taint tn (Var p)) /\
    (!i. i < f0 ==> (i IN qt.t_mem <=> i IN tn.t_mem))
End

Definition joint_ghost_result_def[local]:
  joint_ghost_result ctx func PG lo d cx es Ds f0 st ce' st'
      s G tn t J qt <=>
    run_inst_seq_mem_ok (emitted_insts st st') s /\
    (!D k. inst_seq_ptr D lo ctx func PG G tn (emitted_insts st st')
       (s with vs_inst_idx := k) J qt) /\
    joint_room ctx func t /\ joint_reserved ce' st' /\
    (!D. D IN Ds ==> ghost_inv_at D lo d ce' cx es J qt t) /\
    joint_ghost_frame st f0 G tn J qt
End

Theorem joint_mat_floor[local]:
  mat_inv func ce env st s f0 mr /\ lo <= f0 ==>
  allocas_from lo s /\ lo <= s.vs_alloca_next
Proof
  simp[mat_inv_def, allocas_from_def] >> rpt strip_tac >> res_tac >> decide_tac
QED

Theorem joint_capture_ghost_inv[local]:
  ghost_inv_at D lo d ce cx es G tn s /\ joint_reserved ce st /\
  joint_ghost_frame st f0 G tn J qt /\ mat_frame st s t /\
  t = s with vs_vars := t.vs_vars /\
  qt.t_mem = tn.t_mem /\ qt.t_stor = tn.t_stor /\
  qt.t_trans = tn.t_trans /\ qt.t_imm = tn.t_imm ==>
  ghost_inv_at D lo d ce cx es J qt t
Proof
  strip_tac >>
  `!p sz. not_fresh_at st p /\ ptr_covers G tn p s sz ==>
    ptr_covers J qt p t sz` by
    (rw[ptr_covers_def] >> fs[joint_ghost_frame_def, mat_frame_def] >> metis_tac[]) >>
  `t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
   t.vs_immutables = s.vs_immutables` by
    (qpat_assum `t = s with vs_vars := _` (once_rewrite_tac o single) >> simp[]) >>
  fs[ghost_inv_at_def, stor_taint_ok_at_def, allocas_from_def] >>
  simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `not_fresh_at st p` by metis_tac[joint_reserved_def] >>
      qpat_x_assum `!name entry p sz. _` (drule_all_then strip_assume_tac) >>
      fs[joint_ghost_frame_def, mat_frame_def] >> metis_tac[])
  >- (Cases_on `d` >> gvs[return_buf_ptr_def] >>
      rename1 `return_buf_ptr (SOME rb)` >> PairCases_on `rb` >>
      gvs[return_buf_ptr_def] >>
      fs[joint_ghost_frame_def, joint_reserved_def, mat_frame_def] >> metis_tac[])
  >- (rpt strip_tac >> fs[joint_ghost_frame_def, joint_reserved_def] >> metis_tac[]) >>
  rpt strip_tac >> fs[joint_ghost_frame_def, joint_reserved_def] >> metis_tac[]
QED

Theorem joint_param_seq_ptr[local]:
  step_inst_base (mk_inst id PARAM [Lit (n2w idx)] [x]) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  !D k. inst_seq_ptr D lo ctx func PG G tn
    [mk_inst id PARAM [Lit (n2w idx)] [x]] (s with vs_inst_idx := k)
    (step_prov PG G (mk_inst id PARAM [Lit (n2w idx)] [x]) t)
    (step_taint (mk_inst id PARAM [Lit (n2w idx)] [x]) s t tn)
Proof
  strip_tac >> rpt gen_tac >>
  `step_inst_base (mk_inst id PARAM [Lit (n2w idx)] [x])
     (s with vs_inst_idx := k) = OK (t with vs_inst_idx := k)` by
    (mp_tac (Q.SPECL [`mk_inst id PARAM [Lit (n2w idx)] [x]`, `s`, `k`]
       step_inst_inst_idx_indep) >>
     simp[mk_inst_def, is_terminator_def, exec_result_map_def]) >>
  simp[inst_seq_ptr_def, step_prov_inst_idx, step_taint_inst_idx] >>
  irule internal_capture_inst_ptr >>
  simp[mk_inst_def, allocas_from_def, allocas_below_fmp_def] >>
  fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]
QED

Theorem joint_set_prov_single[local]:
  FLOOKUP (set_prov G [x] site) y =
    if y = x then site else FLOOKUP G y
Proof
  Cases_on `site` >> simp[set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  Cases_on `x = y` >> simp[]
QED

Theorem joint_param_capture[local]:
  emit_op PARAM [Lit (n2w idx)] st = (Var x,mid) /\
  idx < LENGTH s.vs_params /\ idx < dimword (:256) /\
  mat_inv func ce env st s f0 mr /\ lo <= f0 /\
  joint_room ctx func s /\ joint_reserved ce st /\
  (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
  ?t J qt.
    run_inst_seq (emitted_insts st mid) s = OK t /\
    mat_inv func ce env mid t f0 mr /\ mat_frame st s t /\
    t = s with vs_vars := t.vs_vars /\
    not_fresh_at mid x /\ lookup_var x t = SOME (EL idx s.vs_params) /\
    qt.t_mem = tn.t_mem /\ op_taint qt (Var x) = {} /\
    FLOOKUP J x = (if idx < LENGTH PG then EL idx PG else NONE) /\
    joint_ghost_result ctx func PG lo d cx es Ds f0 st ce mid s G tn t J qt
Proof
  strip_tac >> drule_all joint_param_raw >> simp[LET_THM] >> strip_tac >>
  drule joint_param_emit >> simp[] >> strip_tac >>
  `allocas_from lo s` by metis_tac[joint_mat_floor] >>
  qabbrev_tac `t = update_var x (EL idx s.vs_params) s` >>
  qabbrev_tac `inst = mk_inst st.cs_next_id PARAM [Lit (n2w idx)] [x]` >>
  `MEM inst.inst_opcode [PARAM; RETPC_PARAM; ASSIGN] /\
     inst.inst_operands = [Lit (n2w idx)] /\ inst.inst_outputs = [x]` by
    simp[Abbr `inst`, mk_inst_def] >>
  drule_all internal_capture_step_ghost >>
  disch_then (qspecl_then [`tn`, `PG`, `G`] assume_tac) >>
  qabbrev_tac `J = step_prov PG G inst t` >>
  qabbrev_tac `qt = step_taint inst s t tn` >>
  `w2n (n2w idx : bytes32) = idx` by simp[wordsTheory.w2n_n2w, LESS_MOD] >>
  `qt = tn with t_var := tn.t_var |+ (x,{}) /\
   J = set_prov G [x] (if idx < LENGTH PG then EL idx PG else NONE)` by
    fs[Abbr `inst`, mk_inst_def] >>
  `joint_ghost_frame st f0 G tn J qt` by
    (simp[joint_ghost_frame_def, joint_set_prov_single, op_taint_def, FLOOKUP_UPDATE] >>
     rpt strip_tac >> drule joint_fresh_distinct >> simp[EQ_SYM_EQ]) >>
  `emitted_insts st mid = [inst]` by simp[Abbr `inst`] >>
  `run_inst_seq (emitted_insts st mid) s = OK t` by
    (qpat_assum `emitted_insts st mid = [inst]` (once_rewrite_tac o single) >>
     pure_rewrite_tac[run_inst_seq_def] >> simp[]) >>
  `run_inst_seq_mem_ok (emitted_insts st mid) s` by
    (qpat_assum `emitted_insts st mid = [inst]` (once_rewrite_tac o single) >>
     simp[run_inst_seq_mem_ok_def] >>
     simp[inst_mem_below_frontier_def, inst_dload_in_section_def,
          Abbr `inst`, mk_inst_def, source_memory_read_ranges_def,
          source_memory_write_ranges_def, fixed_source_write_range_def]) >>
  `!D k. inst_seq_ptr D lo ctx func PG G tn (emitted_insts st mid)
       (s with vs_inst_idx := k) J qt` by
    (qpat_assum `emitted_insts st mid = [inst]` (once_rewrite_tac o single) >>
     unabbrev_all_tac >> irule joint_param_seq_ptr >> fs[joint_room_def]) >>
  `joint_room ctx func t` by
    (simp[Abbr `t`, update_var_def, joint_room_def, allocas_below_fmp_def,
          pending_alloca_size_def] >>
     fs[joint_room_def, allocas_below_fmp_def, pending_alloca_size_def] >>
     metis_tac[]) >>
  `joint_reserved ce mid` by metis_tac[joint_reserved_mono] >>
  `!D. D IN Ds ==> ghost_inv_at D lo d ce cx es J qt t` by
    (rpt strip_tac >> irule joint_capture_ghost_inv >>
     qexistsl_tac [`G`, `f0`, `s`, `st`, `tn`] >>
     simp[] >> simp[Abbr `t`, update_var_def]) >>
  qexistsl_tac [`t`, `J`, `qt`] >>
  simp[joint_set_prov_single, op_taint_def, FLOOKUP_UPDATE, joint_ghost_result_def,
       IgnAsm `emitted_insts st mid = _`, IgnAsm `x = _`] >>
  simp[Abbr `t`, update_var_def]
  >> (bossLib.gvs [])
QED

Theorem joint_room_after[local]:
  joint_room ctx func s /\ mat_frame st s t /\ alloca_inv t /\
  run_inst_seq code s = OK t /\
  EVERY (\i. MEM i (fn_insts func) /\ i.inst_opcode <> INVOKE) code ==>
  joint_room ctx func t
Proof
  strip_tac >> drule_all run_inst_seq_static_charge >> strip_tac >>
  fs[joint_room_def, allocas_below_fmp_def, alloca_inv_def, alloca_next_valid_def] >>
  `t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp` by
    (qpat_assum `mat_frame st s t`
       (strip_assume_tac o REWRITE_RULE [mat_frame_def]) >>
     qpat_assum `t = _` (once_rewrite_tac o single) >> simp[]) >>
  rpt strip_tac >> res_tac >> fs[] >> decide_tac
QED

Theorem joint_stack_mstore[local]:
  FLOOKUP s.vs_allocas id = NONE /\
  s.vs_alloca_next + sz < dimword (:256) /\ dst <> src /\
  lookup_var src s = SOME w /\
  step_inst_base (mk_inst id ALLOCA [Lit (n2w sz)] [dst]) s = OK u /\
  step_inst_base (mk_inst (id+1) MSTORE [Var dst; Var src] []) u = OK t ==>
  lookup_var dst u = SOME (n2w s.vs_alloca_next) /\
  eval_operand (Var src) u = SOME w /\ t = mstore s.vs_alloca_next w u
Proof
  strip_tac >> `sz < dimword (:256) /\ s.vs_alloca_next < dimword (:256)` by decide_tac >>
  qspecl_then [`id`, `sz`, `dst`, `s`] mp_tac step_alloca_fresh >>
  simp[IgnAsm `dst <> src`] >> strip_tac >> gvs[] >>
  qpat_x_assum `step_inst_base (mk_inst _ MSTORE _ _) _ = OK t` mp_tac >>
  pure_once_rewrite_tac[step_inst_base_def] >>
  fs[mk_inst_def, exec_write2_def, eval_operand_def, lookup_var_def,
     update_var_def, FLOOKUP_UPDATE, wordsTheory.w2n_n2w]
QED

Theorem joint_stack_ghost_delta[local]:
  FLOOKUP s.vs_allocas id = NONE /\
  s.vs_alloca_next + sz < dimword (:256) /\
  lookup_var dst u = SOME (n2w s.vs_alloca_next) /\
  eval_operand (Var src) u = SOME w /\ t = mstore s.vs_alloca_next w u /\
  dst = STRING #"%" (toString st.cs_next_var) /\ f0 <= s.vs_alloca_next /\
  step_inst_base (mk_inst id ALLOCA [Lit (n2w sz)] [dst]) s = OK u ==>
  joint_ghost_frame st f0 G tn
    (step_prov PG (step_prov PG G (mk_inst id ALLOCA [Lit (n2w sz)] [dst]) u)
      (mk_inst (id+1) MSTORE [Var dst;Var src] []) t)
    (step_taint (mk_inst (id+1) MSTORE [Var dst;Var src] []) u t
      (step_taint (mk_inst id ALLOCA [Lit (n2w sz)] [dst]) s u tn))
Proof
  strip_tac >>
  `sz < dimword (:256) /\ s.vs_alloca_next < dimword (:256)` by decide_tac >>
  drule_all fresh_alloca_ghost >>
  disch_then (qspecl_then [`PG`, `G`, `tn`] strip_assume_tac) >>
  drule_all mstore_raw_ghost_frame >>
  disch_then (qspecl_then
    [`step_taint (mk_inst id ALLOCA [Lit (n2w sz)] [dst]) s u tn`,
     `id+1`, `PG`, `G |+ (dst,(s.vs_alloca_next,sz))`] mp_tac) >>
  simp[wordsTheory.w2n_n2w, LET_THM, IgnAsm `dst = _`] >> strip_tac >>
  fs[IgnAsm `dst = _`] >>
  pure_rewrite_tac[joint_ghost_frame_def] >> conj_tac
  >- (rpt strip_tac >>
      `dst <> p` by metis_tac[joint_fresh_distinct] >>
      simp[EQ_SYM_EQ, FLOOKUP_UPDATE, op_taint_def, IgnAsm `dst = _`]) >>
  rpt strip_tac >> simp[IgnAsm `dst = _`] >> rpt strip_tac >> decide_tac
QED

Theorem joint_stack_ghost_result[local]:
  joint_append st mid /\ fn_has_code st mid func /\
  dst = STRING #"%" (toString st.cs_next_var) /\
  mid.cs_next_var = st.cs_next_var + 1 /\
  emitted_insts st mid =
    [mk_inst st.cs_next_id ALLOCA [Lit (n2w sz)] [dst];
     mk_inst (st.cs_next_id+1) MSTORE [Var dst;Var src] []] /\
  run_inst_seq (emitted_insts st mid) s = OK t /\
  mat_inv func ce env st s f0 mr /\
  mat_inv func (joint_bind ce nm dst sz) env mid t f0 mr /\ mat_frame st s t /\
  32 <= sz /\ s.vs_alloca_next + sz < dimword (:256) /\
  not_fresh_at st src /\ lookup_var src s = SOME w /\ op_taint tn (Var src) = {} /\
  (!b mem. mem_word_at b mem = w ==> val_in_memory entry.type entry.value b mem) /\
  FLOOKUP env nm = SOME entry /\ es.scopes = [env] /\ lo <= f0 /\
  joint_room ctx func s /\ joint_reserved ce st /\
  (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
  ?J qt. joint_ghost_result ctx func PG lo d cx es Ds f0 st
            (joint_bind ce nm dst sz) mid s G tn t J qt
Proof
  strip_tac >>
  qabbrev_tac `a = mk_inst st.cs_next_id ALLOCA [Lit (n2w sz)] [dst]` >>
  qabbrev_tac `b = mk_inst (st.cs_next_id+1) MSTORE [Var dst;Var src] []` >>
  `?u. step_inst_base a s = OK u /\ step_inst_base b u = OK t` by
    (qpat_assum `run_inst_seq _ s = OK t` mp_tac >> Cases_on `step_inst_base a s` >>
     gvs[run_inst_seq_def, AllCaseEqs()] >> Cases_on `step_inst_base b v` >> gvs[]) >>
  `FLOOKUP s.vs_allocas st.cs_next_id = NONE` by
    (fs[mat_inv_def, FLOOKUP_DEF] >> strip_tac >> res_tac >> decide_tac) >>
  `dst <> src` by metis_tac[joint_fresh_distinct] >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by metis_tac[joint_mat_floor] >>
  `MEM a (fn_insts func) /\ MEM b (fn_insts func)` by
    (conj_tac >> irule joint_append_members >> qexistsl_tac [`st`, `mid`] >> simp[]) >>
  `lookup_var dst u = SOME (n2w s.vs_alloca_next) /\
   eval_operand (Var src) u = SOME w /\ t = mstore s.vs_alloca_next w u` by
    (qunabbrev_tac `a` >> qunabbrev_tac `b` >> metis_tac[joint_stack_mstore]) >>
  qabbrev_tac `J = step_prov PG (step_prov PG G a u) b t` >>
  qabbrev_tac `qt = step_taint b u t (step_taint a s u tn)` >>
  qexistsl_tac [`J`, `qt`] >>
  pure_rewrite_tac[joint_ghost_result_def] >>
  conj_tac
  >- (qpat_assum `emitted_insts st mid = [a;b]` SUBST1_TAC >>
      qunabbrev_tac `a` >> qunabbrev_tac `b` >> metis_tac[materialize_stack_seq_mem]) >>
  conj_tac
  >- (unabbrev_all_tac >> pure_asm_rewrite_tac[] >>
      irule materialize_stack_seq_ptr_cursors >> gvs[joint_room_def]) >>
  conj_tac
  >- (irule joint_room_after >> conj_tac >- fs[mat_inv_def] >>
      qexistsl_tac [`emitted_insts st mid`, `s`, `st`] >>
      gvs[Abbr `a`, Abbr `b`, mk_inst_def]) >>
  conj_tac
  >- (irule joint_reserved_bind >> conj_tac
      >- (irule joint_reserved_mono >> metis_tac[]) >>
      simp[] >> irule joint_issued_reserved >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> unabbrev_all_tac >>
      qpat_x_assum `t = mstore _ _ _` SUBST_ALL_TAC >>
      pure_rewrite_tac[joint_bind_def] >> irule materialize_stack_bind_ghost_vars >>
      simp[] >> conj_tac >-
        (qexists_tac `st` >> fs[joint_reserved_def, mat_inv_def] >> metis_tac[]) >>
      qexists_tac `func` >> fs[mat_inv_def]) >>
  unabbrev_all_tac >> irule joint_stack_ghost_delta >> gvs[mat_inv_def]
QED

Theorem joint_borrow_ghost_result[local]:
  joint_room ctx func s /\ joint_reserved ce st /\ not_fresh_at st p /\
  es.scopes = [env] /\ FLOOKUP env nm = SOME entry /\
  ptr_covers G tn p s sz /\
  (!w mem. lookup_var p s = SOME w /\ mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory entry.type entry.value (w2n w) mem) /\
  (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
  joint_ghost_result ctx func PG lo d cx es Ds f0 st (joint_bind ce nm p sz)
    st s G tn s G tn
Proof
  strip_tac >>
  simp[joint_ghost_result_def, joint_ghost_frame_def, emitted_insts_refl,
       run_inst_seq_mem_ok_def, inst_seq_ptr_def] >>
  conj_tac >- metis_tac[joint_reserved_bind] >>
  rpt strip_tac >> pure_rewrite_tac[joint_bind_def] >>
  irule materialize_param_ghost_bind >> simp[]
QED

Theorem joint_materialize_one[local]:
  materialize_internal_params ce [(nm,stack,Var p)] st = (ce',mid) /\
  fn_has_code st mid func /\ fn_inst_ids_distinct func /\
  mat_pending ce env st s f0 mr [(nm,stack,Var p)] /\
  (!n1 n2 b1 sz1 b2 sz2.
     n1 <> n2 /\ mr n1 = SOME (b1,sz1) /\ mr n2 = SOME (b2,sz2) ==>
     regions_disjoint b1 sz1 b2 sz2) /\
  mat_inv func ce env st s f0 mr /\
  s.vs_alloca_next + internal_stack_size ce [(nm,stack)] < dimword (:256) /\
  joint_room ctx func s /\ joint_reserved ce st /\ lo <= f0 /\
  es.scopes = [env] /\ op_taint tn (Var p) = {} /\
  (!off sz entry. FLOOKUP ce.ce_vars nm = SOME (MemLoc off sz) /\
     FLOOKUP env nm = SOME entry ==>
     if stack then
       !w b mem. lookup_var p s = SOME w /\ mem_word_at b mem = w ==>
         val_in_memory entry.type entry.value b mem
     else
       ptr_covers G tn p s sz /\
       !w mem. lookup_var p s = SOME w /\ mem_agree_outside tn.t_mem s.vs_memory mem ==>
         val_in_memory entry.type entry.value (w2n w) mem) /\
  (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
  ?t J qt.
    run_inst_seq (emitted_insts st mid) s = OK t /\
    mat_inv func ce' env mid t f0 mr /\ mat_frame st s t /\
    t.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce [(nm,stack)] /\
    joint_ghost_result ctx func PG lo d cx es Ds f0 st ce' mid s G tn t J qt
Proof
  strip_tac >> drule joint_materialize_shape >> strip_tac >>
  `!i. MEM i (emitted_insts st mid) ==> MEM i (fn_insts func)` by
    metis_tac[joint_append_members] >>
  qabbrev_tac `P = \c cs todo u. if todo = [] then
    cs = mid /\ c = ce' ==>
      ?J qt. joint_ghost_result ctx func PG lo d cx es Ds f0 st c cs s G tn u J qt
    else c = ce /\ cs = st /\ todo = [(nm,stack,Var p)] /\ u = s` >>
  qspecl_then [`[(nm,stack,Var p)]`,`ce`,`st`,`ce'`,`mid`,`func`,`env`,`s`,`f0`,`mr`,`P`]
    mp_tac (REWRITE_RULE [GSYM emitted_insts_def] materialize_run_invariant) >>
  impl_tac
  >- (simp[Abbr `P`] >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
      >- suspend "borrow" >> suspend "stack") >>
  strip_tac >> fs[Abbr `P`] >> metis_tac[]
QED

Resume joint_materialize_one[borrow]:
  rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_assum `mat_pending _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [mat_pending_def]) >>
  gvs[] >> strip_tac >> gvs[] >>
  qexistsl_tac [`G`, `tn`] >>
  pure_rewrite_tac[GSYM joint_bind_def] >>
  irule joint_borrow_ghost_result >> simp[] >>
  metis_tac[]
QED

Resume joint_materialize_one[stack]:
  rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_assum `mat_pending _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [mat_pending_def]) >>
  gvs[] >> strip_tac >> gvs[] >>
  pure_rewrite_tac[GSYM joint_bind_def] >>
  irule joint_stack_ghost_result >>
  qpat_assum `mat_pending _ _ _ _ _ _ [(nm,T,Var p)]`
    (strip_assume_tac o SRULE [mat_pending_def]) >>
  fs[joint_bind_def, emitted_insts_def, DROP_LENGTH_APPEND] >>
  metis_tac[]
QED
Finalise joint_materialize_one[local]

Theorem joint_ghost_result_refl[local]:
  joint_room ctx func s /\ joint_reserved ce st /\
  (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
  joint_ghost_result ctx func PG lo d cx es Ds f0 st ce st s G tn s G tn
Proof
  simp[joint_ghost_result_def, joint_ghost_frame_def, emitted_insts_refl,
       run_inst_seq_mem_ok_def, inst_seq_ptr_def]
QED

Theorem joint_ghost_result_append[local]:
  joint_append a b /\ joint_append b c /\
  run_inst_seq (emitted_insts a b) s = OK t /\
  joint_ghost_result ctx func PG lo d cx es Ds f0 a ce1 b s G tn t J qt /\
  joint_ghost_result ctx func PG lo d cx es Ds f0 b ce2 c t J qt u G2 rt ==>
  joint_ghost_result ctx func PG lo d cx es Ds f0 a ce2 c s G tn u G2 rt
Proof
  strip_tac >>
  `emitted_insts a c = emitted_insts a b ++ emitted_insts b c` by
    metis_tac[joint_append_compose] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts a b)` by
    (qpat_assum `joint_append a b` (mp_tac o MATCH_MP joint_append_allowed) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  fs[joint_ghost_result_def] >> conj_tac
  >- (irule run_inst_seq_mem_ok_append >> simp[]) >>
  conj_tac
  >- (gen_tac >> irule inst_seq_ptr_uniform_append >> simp[] >>
      qexistsl_tac [`J`, `qt`] >> simp[]) >>
  fs[joint_ghost_frame_def] >> metis_tac[joint_append_reserved]
QED

Definition joint_slot_def[local]:
  joint_slot ce env f0 mr PG s tn i nm stack <=>
    ?off sz entry.
      FLOOKUP ce.ce_vars nm = SOME (MemLoc off sz) /\
      FLOOKUP env nm = SOME entry /\ type_memory_size entry.type <= sz /\
      val_wf entry.type entry.value /\
      if stack then
        32 <= sz /\ !b m. mem_word_at b m = EL i s.vs_params ==>
          memory_value_rel entry.type entry.value b m
      else
        mr nm = SOME (w2n (EL i s.vs_params),sz) /\
        w2n (EL i s.vs_params) + sz <= f0 /\ i < LENGTH PG /\
        (?b cap. EL i PG = SOME (b,cap) /\ b <= w2n (EL i s.vs_params) /\
           w2n (EL i s.vs_params) + sz <= b + cap) /\
        !m. mem_agree_outside tn.t_mem s.vs_memory m ==>
          memory_value_rel entry.type entry.value (w2n (EL i s.vs_params)) m
End

Theorem joint_slot_pending[local]:
  joint_slot ce env f0 mr PG s tn idx nm stack /\
  t.vs_memory = s.vs_memory /\ qt.t_mem = tn.t_mem /\
  lookup_var p t = SOME (EL idx s.vs_params) /\ not_fresh_at cap p ==>
  mat_pending ce env cap t f0 mr [(nm,stack,Var p)]
Proof
  simp[joint_slot_def, mat_pending_def] >> strip_tac >>
  qexistsl_tac [`off`, `sz`, `entry`] >>
  Cases_on `stack` >> fs[mem_agree_outside_def]
QED

Theorem joint_slot_captured_ghost[local]:
  joint_slot ce env f0 mr PG s tn idx nm stack /\
  t.vs_memory = s.vs_memory /\ qt.t_mem = tn.t_mem /\
  lookup_var p t = SOME (EL idx s.vs_params) /\ op_taint qt (Var p) = {} /\
  FLOOKUP J p = (if idx < LENGTH PG then EL idx PG else NONE) /\
  (!nm entry. FLOOKUP env nm = SOME entry ==> value_has_type entry.type entry.value) ==>
  (!off sz entry. FLOOKUP ce.ce_vars nm = SOME (MemLoc off sz) /\
     FLOOKUP env nm = SOME entry ==>
     if stack then
       !w b mem. lookup_var p t = SOME w /\ mem_word_at b mem = w ==>
         val_in_memory entry.type entry.value b mem
     else
       ptr_covers J qt p t sz /\
       !w mem. lookup_var p t = SOME w /\ mem_agree_outside qt.t_mem t.vs_memory mem ==>
         val_in_memory entry.type entry.value (w2n w) mem)
Proof
  Cases_on `stack` >> simp[joint_slot_def, ptr_covers_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[memory_value_rel_val_in_memory]
QED

Theorem joint_head_run[local]:
  emit_op PARAM [Lit (n2w idx)] st = (Var p,cap) /\
  materialize_internal_params ce [(nm,stack,Var p)] cap = (ce',mid) /\
  fn_has_code cap mid func /\ fn_inst_ids_distinct func /\
  idx < LENGTH s.vs_params /\ idx < dimword (:256) /\
  joint_slot ce env f0 mr PG s tn idx nm stack /\
  (!n1 n2 b1 sz1 b2 sz2.
     n1 <> n2 /\ mr n1 = SOME (b1,sz1) /\ mr n2 = SOME (b2,sz2) ==>
     regions_disjoint b1 sz1 b2 sz2) /\
  mat_inv func ce env st s f0 mr /\ lo <= f0 /\
  s.vs_alloca_next + internal_stack_size ce [(nm,stack)] < dimword (:256) /\
  joint_room ctx func s /\ joint_reserved ce st /\ es.scopes = [env] /\
  (!nm entry. FLOOKUP env nm = SOME entry ==> value_has_type entry.type entry.value) /\
  (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
  ?t J qt.
    run_inst_seq (emitted_insts st mid) s = OK t /\
    mat_inv func ce' env mid t f0 mr /\ mat_frame st s t /\
    t.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce [(nm,stack)] /\
    joint_ghost_result ctx func PG lo d cx es Ds f0 st ce' mid s G tn t J qt
Proof
  strip_tac >> drule_all joint_param_capture >>
  disch_then (qspec_then `PG` (qx_choose_then `u` strip_assume_tac)) >>
  drule joint_param_emit >> strip_tac >> drule joint_materialize_shape >> strip_tac >>
  rename1 `mat_inv func ce env cap u f0 mr` >>
  `u.vs_memory = s.vs_memory /\ u.vs_alloca_next = s.vs_alloca_next` by
    (qpat_assum `u = _` (once_rewrite_tac o single) >> simp[]) >>
  `mat_pending ce env cap u f0 mr [(nm,stack,Var p)]` by
    metis_tac[joint_slot_pending] >>
  `!off sz entry. FLOOKUP ce.ce_vars nm = SOME (MemLoc off sz) /\
     FLOOKUP env nm = SOME entry ==>
     if stack then
       !w b mem. lookup_var p u = SOME w /\ mem_word_at b mem = w ==>
         val_in_memory entry.type entry.value b mem
     else
       ptr_covers J qt p u sz /\
       !w mem. lookup_var p u = SOME w /\ mem_agree_outside qt.t_mem u.vs_memory mem ==>
         val_in_memory entry.type entry.value (w2n w) mem` by
    (rpt gen_tac >> strip_tac >> irule joint_slot_captured_ghost >>
     metis_tac[]) >>
  `?t G2 rt. run_inst_seq (emitted_insts cap mid) u = OK t /\
     mat_inv func ce' env mid t f0 mr /\ mat_frame cap u t /\
     t.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce [(nm,stack)] /\
     joint_ghost_result ctx func PG lo d cx es Ds f0 cap ce' mid u J qt t G2 rt` by
    (qpat_assum `u.vs_alloca_next = _` (once_rewrite_tac o single o SYM) >>
     irule joint_materialize_one >> fs[joint_ghost_result_def] >>
     conj_tac >- metis_tac[] >> qexists_tac `p` >> gvs[]) >>
  drule_all joint_append_compose >> strip_tac >>
  qexistsl_tac [`t`, `G2`, `rt`] >> simp[IgnAsm `emitted_insts st cap = _`] >>
  conj_tac >-
    (qpat_assum `run_inst_seq (emitted_insts st cap) s = OK u`
       (mp_then Any (qspec_then `emitted_insts cap mid` SUBST1_TAC) run_inst_seq_append) >>
     simp[]) >>
  conj_tac >- (irule joint_mat_frame_trans >> qexistsl_tac [`cap`, `u`] >> simp[]) >>
  irule joint_ghost_result_append >> simp[] >>
  metis_tac[]
QED

Theorem joint_borrow_window[local]:
  val_wf ty v /\ type_memory_size ty <= sz /\ b + sz <= f0 /\
  f0 <= s.vs_alloca_next /\ mat_frame st s t /\
  joint_ghost_frame st f0 G tn J qt /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
         memory_value_rel ty v b mem) ==>
  !mem. mem_agree_outside qt.t_mem t.vs_memory mem ==>
         memory_value_rel ty v b mem
Proof
  rpt strip_tac >>
  `mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory` by
    (fs[mat_frame_def] >> first_x_assum irule >> decide_tac) >>
  `!i. i < sz ==> (b+i IN qt.t_mem <=> b+i IN tn.t_mem)` by
    (fs[joint_ghost_frame_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  drule_all copied_window_agree_witness >> strip_tac >>
  irule memory_value_rel_mem_agree_region >> simp[] >>
  qexistsl_tac [`sz`,`mix`] >> simp[] >> metis_tac[]
QED

Theorem joint_slot_transport[local]:
  joint_slot ce env f0 mr PG s tn i nm stack /\
  FLOOKUP ce'.ce_vars nm = FLOOKUP ce.ce_vars nm /\
  t.vs_params = s.vs_params /\ f0 <= s.vs_alloca_next /\
  mat_frame st s t /\ joint_ghost_frame st f0 G tn J qt ==>
  joint_slot ce' env f0 mr PG t qt i nm stack
Proof
  simp[joint_slot_def] >> strip_tac >> qexistsl_tac [`off`, `sz`, `entry`] >>
  Cases_on `stack` >> fs[] >> rpt strip_tac >>
  irule joint_borrow_window >> simp[] >> metis_tac[]
QED

Theorem joint_tail_slots[local]:
  (!i. i < LENGTH ((nm,stack)::params) ==>
    joint_slot ce env f0 mr PG s tn (idx+i) (FST (EL i ((nm,stack)::params)))
      (SND (EL i ((nm,stack)::params)))) /\
  ~MEM nm (MAP FST params) /\
  (!key. key <> nm ==> FLOOKUP ce'.ce_vars key = FLOOKUP ce.ce_vars key) /\
  f0 <= s.vs_alloca_next /\ mat_frame st s t /\ joint_ghost_frame st f0 G tn J qt ==>
  !i. i < LENGTH params ==>
    joint_slot ce' env f0 mr PG t qt (idx+1+i) (FST (EL i params)) (SND (EL i params))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `idx + SUC i = idx + 1 + i` by decide_tac >>
  `t.vs_params = s.vs_params` by
    (qpat_assum `mat_frame st s t`
       (strip_assume_tac o REWRITE_RULE [mat_frame_def]) >>
     qpat_assum `t = _` (once_rewrite_tac o single) >> simp[]) >>
  `FST (EL i params) <> nm` by (fs[MEM_MAP, MEM_EL] >> metis_tac[]) >>
  `joint_slot ce env f0 mr PG s tn (idx+1+i) (FST (EL i params)) (SND (EL i params))` by
    (qpat_x_assum `!i. i < LENGTH (_::params) ==> _` (qspec_then `SUC i` mp_tac) >>
     pure_asm_rewrite_tac[] >> simp[]) >>
  irule joint_slot_transport >>
  qexistsl_tac [`G`, `J`, `ce`, `s`, `st`, `tn`] >>
  simp[] >> metis_tac[ADD_COMM]
QED

Theorem joint_args_cert[local]:
  !params idx ce st pr st' func env s f0 mr ctx lo d cx es PG G tn Ds.
    compile_internal_prologue_args ce params idx st = (pr,st') /\
    fn_has_code st st' func /\ fn_inst_ids_distinct func /\
    ALL_DISTINCT (MAP FST params) /\
    idx + LENGTH params <= LENGTH s.vs_params /\ LENGTH s.vs_params < dimword (:256) /\
    (!i. i < LENGTH params ==>
      joint_slot ce env f0 mr PG s tn (idx+i) (FST (EL i params)) (SND (EL i params))) /\
    (!n1 n2 b1 sz1 b2 sz2.
      n1 <> n2 /\ mr n1 = SOME (b1,sz1) /\ mr n2 = SOME (b2,sz2) ==>
      regions_disjoint b1 sz1 b2 sz2) /\
    mat_inv func ce env st s f0 mr /\
    s.vs_alloca_next + internal_stack_size ce params < dimword (:256) /\
    joint_room ctx func s /\ lo <= f0 /\ es.scopes = [env] /\
    (!nm entry. FLOOKUP env nm = SOME entry ==> value_has_type entry.type entry.value) /\
    joint_reserved ce st /\ (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
    ?t J qt.
      run_inst_seq (emitted_insts st st') s = OK t /\
      mat_inv func (FST pr) env st' t f0 mr /\ mat_frame st s t /\
      t.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce params /\
      joint_ghost_result ctx func PG lo d cx es Ds f0 st (FST pr) st' s G tn t J qt
Proof
  Induct
  >- (simp[compile_internal_prologue_args_def, comp_return_def] >> rpt strip_tac >> gvs[] >>
      qexistsl_tac [`s`,`G`,`tn`] >>
      simp[emitted_insts_refl, internal_stack_size_def, run_inst_seq_def, joint_mat_frame_refl] >>
      irule joint_ghost_result_refl >> metis_tac[]) >>
  Cases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  rename1 `materialize_internal_params ce [(nm,stack,arg)] cap = (ce',mid)` >>
  `idx < LENGTH s.vs_params /\ idx < dimword (:256)` by decide_tac >>
  `joint_slot ce env f0 mr PG s tn idx nm stack` by
    (qpat_x_assum `!i. i < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  drule joint_param_emit >> simp[] >> strip_tac >>
  drule joint_materialize_shape >> strip_tac >>
  `joint_append mid st'` by metis_tac[joint_compile_shape] >>
  `fn_has_code cap mid func /\ fn_has_code mid st' func` by
    (imp_res_tac joint_append_extends >> metis_tac[fn_has_code_mid, cs_extends_trans, cs_extends_refl]) >>
  `internal_stack_size ce ((nm,stack)::params) =
     internal_stack_size ce [(nm,stack)] + internal_stack_size ce params` by
    simp[internal_stack_size_def] >>
  `s.vs_alloca_next + internal_stack_size ce [(nm,stack)] < dimword (:256)` by decide_tac >>
  `?u J qt. run_inst_seq (emitted_insts st mid) s = OK u /\
     mat_inv func ce' env mid u f0 mr /\ mat_frame st s u /\
     u.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce [(nm,stack)] /\
     joint_ghost_result ctx func PG lo d cx es Ds f0 st ce' mid s G tn u J qt` by
    (irule joint_head_run >> simp[] >> suspend "head") >>
  `joint_append st mid` by metis_tac[joint_append_compose] >>
  `internal_stack_size ce' params = internal_stack_size ce params` by
    (irule joint_stack_size_lookup >> metis_tac[]) >>
  `!i. i < LENGTH params ==>
     joint_slot ce' env f0 mr PG u qt (idx+1+i) (FST (EL i params)) (SND (EL i params))` by
    suspend "tail_slots" >>
  `?t G2 rt. run_inst_seq (emitted_insts mid st') u = OK t /\
     mat_inv func (FST pr) env st' t f0 mr /\ mat_frame mid u t /\
     t.vs_alloca_next = u.vs_alloca_next + internal_stack_size ce' params /\
     joint_ghost_result ctx func PG lo d cx es Ds f0 mid (FST pr) st' u J qt t G2 rt` by
    suspend "tail" >>
  qexistsl_tac [`t`, `G2`, `rt`] >>
  suspend "compose"
QED

Resume joint_args_cert[head]:
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`cap`, `idx`, `STRING #"%" (toString st.cs_next_var)`] >> gvs[]
QED

Resume joint_args_cert[tail_slots]:
  rpt gen_tac >> strip_tac >> irule joint_tail_slots >> simp[] >>
  qexistsl_tac [`G`, `J`, `ce`, `nm`, `s`, `st`, `stack`, `tn`] >>
  fs[joint_ghost_result_def, mat_inv_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume joint_args_cert[tail]:
  `u.vs_params = s.vs_params` by
    (qpat_assum `mat_frame st s u`
       (strip_assume_tac o REWRITE_RULE [mat_frame_def]) >>
     qpat_assum `u = _` (once_rewrite_tac o single) >> simp[]) >>
  first_x_assum (irule o Q.SPEC `idx + 1`) >>
  fs[joint_ghost_result_def] >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `idx` >> simp[] >> decide_tac
QED

Resume joint_args_cert[compose]:
  `emitted_insts st st' = emitted_insts st mid ++ emitted_insts mid st'` by
    metis_tac[joint_append_compose] >>
  simp[IgnAsm `emitted_insts st cap = _`] >>
  conj_tac >-
    (qpat_assum `run_inst_seq (emitted_insts st mid) s = OK u`
       (mp_then Any (qspec_then `emitted_insts mid st'` SUBST1_TAC) run_inst_seq_append) >> simp[]) >>
  conj_tac >- (irule joint_mat_frame_trans >> qexistsl_tac [`mid`, `u`] >> simp[]) >>
  irule joint_ghost_result_append >> simp[] >> metis_tac[]
QED
Finalise joint_args_cert[local]

(* The cursor-independent checks above describe the raw execution. Only the
   counted path gives the endpoint its compiler instruction index. *)
Theorem joint_origin_from_result[local]:
  joint_append st st' /\ fn_has_code st st' func /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  run_inst_seq (emitted_insts st st') s = OK t /\
  joint_ghost_result ctx func PG lo d cx es Ds f0 st ce' st' s G tn t J qt ==>
  !D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := LENGTH st'.cs_current_insts),J,qt)
Proof
  strip_tac >> gen_tac >>
  drule joint_append_allowed >> strip_tac >>
  fs[joint_ghost_result_def] >>
  `inst_seq_ptr D lo ctx func PG G tn (emitted_insts st st') s J qt` by
    (qpat_x_assum `!D k. inst_seq_ptr _ _ _ _ _ _ _ _ _ _ _`
       (qspecl_then [`D`, `s.vs_inst_idx`] mp_tac) >>
     simp[IgnAsm `s.vs_inst_idx = _`]) >>
  qspecl_then [`emitted_insts st st'`, `st`, `st'`, `s`, `t`, `G`, `tn`, `J`, `qt`]
    mp_tac bodyFullUnwrapRunTheory.emitted_origin_ptr_path >>
  simp[] >> impl_tac >-
    (fs[joint_append_def, EVERY_MEM] >> rpt strip_tac >>
     irule dalloca_no_wrap_non_dalloca >>
     qpat_assum `!i. MEM i (emitted_insts st st') ==> i.inst_opcode <> INVOKE /\ _`
       drule >> simp[MEM_APPEND]) >>
  fs[joint_append_def]
QED

Theorem internal_prologue_args_joint:
  !params idx ce st pr st' func env s f0 mr ctx lo d cx es PG G tn Ds explicit.
    compile_internal_prologue_args ce params idx st = (pr,st') /\
    fn_has_code st st' func /\ fn_inst_ids_distinct func /\
    ALL_DISTINCT (MAP FST params) /\
    idx + LENGTH params <= LENGTH s.vs_params /\
    LENGTH s.vs_params < dimword (:256) /\
    (!i. i < LENGTH params ==> ?off sz entry.
      FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) /\
      FLOOKUP env (FST (EL i params)) = SOME entry /\
      type_memory_size entry.type <= sz /\ val_wf entry.type entry.value /\
      if SND (EL i params) then
        32 <= sz /\ !b m. mem_word_at b m = EL (idx + i) s.vs_params ==>
          memory_value_rel entry.type entry.value b m
      else
        mr (FST (EL i params)) = SOME (w2n (EL (idx + i) s.vs_params),sz) /\
        w2n (EL (idx + i) s.vs_params) + sz <= f0 /\
        idx + i < LENGTH PG /\
        (?b cap. EL (idx + i) PG = SOME (b,cap) /\
                 b <= w2n (EL (idx + i) s.vs_params) /\
                 w2n (EL (idx + i) s.vs_params) + sz <= b + cap) /\
        !m. mem_agree_outside tn.t_mem s.vs_memory m ==>
          memory_value_rel entry.type entry.value (w2n (EL (idx + i) s.vs_params)) m) /\
    (!n1 n2 b1 sz1 b2 sz2.
      n1 <> n2 /\ mr n1 = SOME (b1,sz1) /\ mr n2 = SOME (b2,sz2) ==>
      regions_disjoint b1 sz1 b2 sz2) /\
    mat_inv func ce env st s f0 mr /\
    s.vs_alloca_next + internal_stack_size ce params < dimword (:256) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
      s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
    lo <= f0 /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts /\ es.scopes = [env] /\
    (!nm entry. FLOOKUP env nm = SOME entry ==> value_has_type entry.type entry.value) /\
    (!nm p sz. FLOOKUP ce.ce_vars nm = SOME (PtrVar (Var p) sz) ==>
       not_fresh_at st p) /\
    (!p. ce.ce_imm_alloca = SOME (Var p) ==> not_fresh_at st p) /\
    (!p sz. ce.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at st p) /\
    (!p sz. ce.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at st p) /\
    (!D. D IN Ds ==> ghost_inv_at D lo d ce cx es G tn s) ==>
    ?t G' tn'.
      run_inst_seq (emitted_insts st st') s = OK t /\
      mat_inv func (FST pr) env st' t f0 mr /\ mat_frame st s t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t /\
        t.vs_alloca_next + pending_alloca_size func t <= w2n t.vs_initial_fmp) /\
      t.vs_alloca_next = s.vs_alloca_next + internal_stack_size ce params /\
      (!p. not_fresh_at st p ==>
           FLOOKUP G' p = FLOOKUP G p /\ op_taint tn' (Var p) = op_taint tn (Var p)) /\
      (!i. i < f0 ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
      (!D. D IN Ds ==> ghost_inv_at D lo d (FST pr) cx es G' tn' t) /\
      (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) []
             (OK (t with vs_inst_idx := LENGTH st'.cs_current_insts),G',tn'))
Proof
  rpt gen_tac >> strip_tac >>
  `joint_append st st'` by metis_tac[joint_compile_shape] >>
  `joint_reserved ce st /\ joint_room ctx func s` by
    (simp[joint_reserved_def, joint_room_def] >> metis_tac[]) >>
  `!i. i < LENGTH params ==>
    joint_slot ce env f0 mr PG s tn (idx+i) (FST (EL i params)) (SND (EL i params))` by
    (pure_rewrite_tac[joint_slot_def] >> first_assum ACCEPT_TAC) >>
  drule_all joint_args_cert >> strip_tac >>
  `!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH st'.cs_current_insts),J,qt)` by
    (gen_tac >> irule joint_origin_from_result >> metis_tac[]) >>
  qexistsl_tac [`t`, `J`, `qt`] >>
  fs[joint_ghost_result_def, joint_room_def, joint_ghost_frame_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
