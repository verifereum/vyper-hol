Theory intCallInterleavedPrologueArgs
Ancestors
  intCallPrologueJoint intCallPrologueShape compileAllocaProvenance
  ghostPcTransportPtr intCallCallee exprLoweringProps fragExec
  localPtrsProps compileEnv venomState venomInst venomMemDefs list
  loweringStateRelDefs ptrDiscipline

Theorem args_emitted_members[local]:
  compile_internal_prologue_args ce params idx st = (pr,st') /\
  fn_has_code st st' func ==>
  st'.cs_current_bb = st.cs_current_bb /\
  (!x. not_fresh_at st x ==> not_fresh_at st' x) /\
  EVERY (\i. MEM i (fn_insts func) /\ i.inst_opcode <> INVOKE)
    (emitted_insts st st')
Proof
  strip_tac >> drule compile_internal_prologue_args_shape >> strip_tac >>
  conj_tac >- simp[] >>
  conj_tac
  >- (rw[not_fresh_at_def] >> first_x_assum irule >> decide_tac) >>
  simp[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND, EVERY_MEM] >>
  gen_tac >> disch_tac >> conj_tac
  >- (irule fn_has_code_current_member >> qexistsl_tac [`st`, `st'`] >> simp[]) >>
  fs[EVERY_MEM] >> res_tac >> gvs[]
QED

Theorem args_frame_control[local]:
  mat_frame st u raw ==>
  raw.vs_current_bb = u.vs_current_bb /\ raw.vs_inst_idx = u.vs_inst_idx /\
  raw.vs_halted = u.vs_halted /\ raw.vs_fmp = u.vs_fmp
Proof
  rw[mat_frame_def] >> qpat_assum `raw = _` (once_rewrite_tac o single) >> simp[]
QED

Theorem args_counted_transport[local]:
  (mat_inv func ce env st (s with vs_inst_idx := k) f0 mr <=>
   mat_inv func ce env st s f0 mr) /\
  (alloca_room ctx func (s with vs_inst_idx := k) <=> alloca_room ctx func s) /\
  (fmp_room ctx func (s with vs_inst_idx := k) <=> fmp_room ctx func s) /\
  (allocas_below_fmp (s with vs_inst_idx := k) <=> allocas_below_fmp s) /\
  (allocas_from lo (s with vs_inst_idx := k) <=> allocas_from lo s)
Proof
  simp[mat_inv_def, local_ptrs_rel_inst_idx, alloca_inv_def,
       allocas_non_overlapping_def, alloca_next_valid_def,
       fresh_vars_wrt_def, local_region_def, lookup_var_def,
       alloca_room_def, fmp_room_def, pending_alloca_size_def,
       allocas_below_fmp_def, allocas_from_def]
QED

Theorem interleaved_prologue_args:
  compile_internal_prologue_args ce params idx rb_end = (pr,args_end) /\
  fn_has_code rb_end args_end func /\ fn_inst_ids_distinct func /\
  ALL_DISTINCT (MAP FST params) /\
  idx + LENGTH params <= LENGTH u.vs_params /\
  LENGTH u.vs_params < dimword (:256) /\
  (!i. i < LENGTH params ==> ?off sz entry.
    FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) /\
    FLOOKUP env (FST (EL i params)) = SOME entry /\
    type_memory_size entry.type <= sz /\ val_wf entry.type entry.value /\
    if SND (EL i params) then
      32 <= sz /\ !b m. mem_word_at b m = EL (idx + i) u.vs_params ==>
        memory_value_rel entry.type entry.value b m
    else
      mr (FST (EL i params)) = SOME (w2n (EL (idx + i) u.vs_params),sz) /\
      w2n (EL (idx + i) u.vs_params) + sz <= f0 /\
      idx + i < LENGTH PG /\
      (?b cap. EL (idx + i) PG = SOME (b,cap) /\
               b <= w2n (EL (idx + i) u.vs_params) /\
               w2n (EL (idx + i) u.vs_params) + sz <= b + cap) /\
      !m. mem_agree_outside th.t_mem u.vs_memory m ==>
        memory_value_rel entry.type entry.value (w2n (EL (idx + i) u.vs_params)) m) /\
  (!n1 n2 b1 sz1 b2 sz2.
    n1 <> n2 /\ mr n1 = SOME (b1,sz1) /\ mr n2 = SOME (b2,sz2) ==>
    regions_disjoint b1 sz1 b2 sz2) /\
  mat_inv func ce env rb_end u f0 mr /\
  u.vs_alloca_next + internal_stack_size ce params < dimword (:256) /\
  alloca_room ctx func u /\ fmp_room ctx func u /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  lo <= f0 /\ ~u.vs_halted /\ u.vs_current_bb = rb_end.cs_current_bb /\
  u.vs_inst_idx = LENGTH rb_end.cs_current_insts /\ es.scopes = [env] /\
  (!nm entry. FLOOKUP env nm = SOME entry ==> value_has_type entry.type entry.value) /\
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!loc. ce.ce_return_buf = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!loc. ce.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!D. D IN Ds ==> ghost_inv_at D lo NONE ce cx es Gh th u) ==>
  ?v Ga ta.
    u.vs_current_bb = v.vs_current_bb /\ v.vs_current_bb = args_end.cs_current_bb /\
    v.vs_inst_idx = LENGTH args_end.cs_current_insts /\ ~v.vs_halted /\
    mat_inv func (FST pr) env args_end v f0 mr /\
    mat_frame rb_end u (v with vs_inst_idx := u.vs_inst_idx) /\
    alloca_room ctx func v /\ fmp_room ctx func v /\ allocas_from lo v /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp v) /\
    v.vs_alloca_next = u.vs_alloca_next + internal_stack_size ce params /\
    (!x. not_fresh_at rb_end x ==>
      not_fresh_at args_end x /\ FLOOKUP Ga x = FLOOKUP Gh x /\
      op_taint ta (Var x) = op_taint th (Var x)) /\
    (!i. i < f0 ==> (i IN ta.t_mem <=> i IN th.t_mem)) /\
    (!D. D IN Ds ==> ghost_inv_at D lo NONE (FST pr) cx es Ga ta v) /\
    !D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (u,Gh,th) [] (OK v,Ga,ta)
Proof
  strip_tac >> drule_all args_emitted_members >> strip_tac >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp u /\
     u.vs_alloca_next + pending_alloca_size func u <= w2n u.vs_initial_fmp)` by
    (strip_tac >> fs[fmp_room_def] >> decide_tac) >>
  `(!nm p sz. FLOOKUP ce.ce_vars nm = SOME (PtrVar (Var p) sz) ==>
       not_fresh_at rb_end p) /\
   (!p. ce.ce_imm_alloca = SOME (Var p) ==> not_fresh_at rb_end p) /\
   (!p sz. ce.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at rb_end p) /\
   (!p sz. ce.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at rb_end p)` by
    metis_tac[var_location_distinct, optionTheory.NOT_NONE_SOME] >>
  drule_all internal_prologue_args_joint >>
  disch_then (qspecl_then [`retaint`, `explicit`] (qx_choose_then `raw`
    (qx_choose_then `Ga` (qx_choose_then `ta` strip_assume_tac)))) >>
  drule args_frame_control >> strip_tac >>
  `alloca_room ctx func raw` by metis_tac[run_inst_seq_alloca_room] >>
  `fmp_room ctx func raw` by metis_tac[run_inst_seq_fmp_room] >>
  `allocas_from lo raw` by
    (fs[allocas_from_def, mat_inv_def] >> rpt strip_tac >>
     first_x_assum drule >> decide_tac) >>
  qabbrev_tac `v = raw with vs_inst_idx := LENGTH args_end.cs_current_insts` >>
  `v with vs_inst_idx := u.vs_inst_idx = raw` by
    simp[Abbr `v`, venom_state_component_equality] >>
  qexistsl_tac [`v`, `Ga`, `ta`] >>
  simp[] >> simp[Abbr `v`, args_counted_transport, ghost_inv_at_inst_idx]
QED
