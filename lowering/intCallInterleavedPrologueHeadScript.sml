Theory intCallInterleavedPrologueHead
Ancestors
  intCallPrologueCapture fragGasOriginPtrLoop bodyPtrDefs exprLoweringProps
  intCallCallee compileEnv venomMemDefs fragGasOriginPtr context
  localPtrsProps loweringStateRelDefs ptrDiscipline venomState finite_map list
Libs
  monadsyntax

Theorem head_mat_inv_reserve[local]:
  mat_inv func ce env st s floor mr /\ s.vs_allocas = FEMPTY /\
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  fresh_vars_wrt mid (s with <|vs_vars := vars; vs_inst_idx := k|>) ==>
  mat_inv func ce env mid (s with <|vs_vars := vars; vs_inst_idx := k|>) floor mr
Proof
  strip_tac >>
  `!sc n b sz t. ~local_region ce sc t n b sz` by simp[local_region_def] >>
  fs[mat_inv_def, local_ptrs_rel_def, alloca_inv_def,
     allocas_non_overlapping_def, alloca_next_valid_def]
QED

Theorem head_mat_inv_idx[local]:
  mat_inv func ce env st (s with vs_inst_idx := k) floor mr <=>
  mat_inv func ce env st s floor mr
Proof
  simp[mat_inv_def, local_ptrs_rel_inst_idx, alloca_inv_def,
       allocas_non_overlapping_def, alloca_next_valid_def,
       fresh_vars_wrt_def, local_region_def, lookup_var_def]
QED

Theorem head_ghost_vars_idx[local]:
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!loc. ce.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
  th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
  ghost_inv_at D lo NONE ce cx es G tn s ==>
  ghost_inv_at D lo NONE ce cx es Gh th
    (s with <|vs_vars := vars; vs_inst_idx := k|>)
Proof
  strip_tac >>
  `!x sz. ce.ce_return_pc <> SOME (PtrVar (Var x) sz)` by metis_tac[var_location_distinct] >>
  fs[ghost_inv_at_def, return_buf_ptr_def, stor_taint_ok_at_def, allocas_from_def] >>
  metis_tac[]
QED

Theorem internal_prologue_room_vars_idx:
  (alloca_room ctx func (s with <|vs_vars := vars; vs_inst_idx := k|>) <=>
   alloca_room ctx func s) /\
  (fmp_room ctx func (s with <|vs_vars := vars; vs_inst_idx := k|>) <=>
   fmp_room ctx func s) /\
  (allocas_below_fmp (s with <|vs_vars := vars; vs_inst_idx := k|>) <=>
   allocas_below_fmp s) /\
  (allocas_from lo (s with <|vs_vars := vars; vs_inst_idx := k|>) <=> allocas_from lo s)
Proof
  simp[alloca_room_def, fmp_room_def, pending_alloca_size_def,
       allocas_below_fmp_def, allocas_from_def]
QED

Theorem head_frame_vars_idx[local]:
  (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s) /\
  t = s with <|vs_vars := t.vs_vars; vs_inst_idx := k|> ==>
  mat_frame st s (t with vs_inst_idx := s.vs_inst_idx)
Proof
  strip_tac >> simp[mat_frame_def, lookup_var_def] >>
  qpat_assum `t = _` (once_rewrite_tac o single) >>
  simp[venom_state_component_equality] >> fs[lookup_var_def]
QED

Theorem interleaved_prologue_head:
  (if ctor /\ ilen > 0 then
     do ar <- compile_fixed_region_with_id ilen;
        return (SOME (SND ar).buf_operand) od
   else return NONE) entry = (imm,reserved) /\
  (if has_rb then do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
   else return NONE) reserved = (rb,rb_end) /\
  fn_has_code entry reserved func /\ fn_has_code reserved rb_end func /\
  mat_inv func ce env entry s s.vs_alloca_next mr /\
  s.vs_allocas = FEMPTY /\ ~s.vs_halted /\
  s.vs_current_bb = entry.cs_current_bb /\
  s.vs_inst_idx = LENGTH entry.cs_current_insts /\
  lo <= s.vs_alloca_next /\ alloca_room ctx func s /\ fmp_room ctx func s /\
  (has_rb ==> 0 < LENGTH s.vs_params) /\ LENGTH s.vs_params <= LENGTH PG /\
  (!nm p sz. FLOOKUP ce.ce_vars nm <> SOME (PtrVar p sz)) /\
  ce.ce_imm_alloca = NONE /\
  (!loc. ce.ce_return_pc = SOME loc ==> ?off sz. loc = MemLoc off sz) /\
  (!D. D IN Ds ==> ghost_inv_at D lo NONE ce cx es G tn s) ==>
  ?u Gh th.
    u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH rb_end.cs_current_insts|> /\
    u.vs_current_bb = rb_end.cs_current_bb /\
    mat_inv func ce env rb_end u s.vs_alloca_next mr /\
    alloca_room ctx func u /\ fmp_room ctx func u /\ allocas_from lo u /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    mat_frame entry s (u with vs_inst_idx := s.vs_inst_idx) /\
    (!x. not_fresh_at entry x ==>
       not_fresh_at rb_end x /\ lookup_var x u = lookup_var x s /\
       FLOOKUP Gh x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)) /\
    th.t_mem = tn.t_mem /\
    (!D. D IN Ds ==> ghost_inv_at D lo NONE ce cx es Gh th u) /\
    (if ctor /\ ilen > 0 then
       ?x. imm = SOME (Var x) /\ not_fresh_at rb_end x /\
           lookup_var x u = SOME 0w /\ FLOOKUP Gh x = NONE /\ op_taint th (Var x) = {}
     else imm = NONE) /\
    (if has_rb then
       ?x. rb = SOME (Var x) /\ not_fresh_at rb_end x /\
           lookup_var x u = SOME (EL 0 s.vs_params) /\
           FLOOKUP Gh x = EL 0 PG /\ op_taint th (Var x) = {}
     else rb = NONE) /\
    !D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gh,th)
Proof
  strip_tac >>
  `allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s)` by
    fs[allocas_from_def, allocas_below_fmp_def, fmp_room_def] >>
  `fresh_vars_wrt entry s` by fs[mat_inv_def] >>
  drule_all internal_prologue_reserve_path >>
  disch_then (qspecl_then [`tn`,`retaint`,`PG`,`G`]
    (qx_choose_then `v` (qx_choose_then `Gv` (qx_choose_then `tv` strip_assume_tac)))) >>
  `mat_inv func ce env reserved v s.vs_alloca_next mr` by
    (qpat_assum `v = _` (once_rewrite_tac o single) >>
     irule head_mat_inv_reserve >>
     qpat_assum `v = _` (once_rewrite_tac o single o GSYM) >>
     simp[] >> qexists_tac `entry` >> simp[]) >>
  `v.vs_params = s.vs_params /\ ~v.vs_halted /\
   v.vs_inst_idx = LENGTH reserved.cs_current_insts /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp v)` by
    (qpat_assum `v = _` (once_rewrite_tac o single) >> simp[internal_prologue_room_vars_idx]) >>
  `(has_rb ==> 0 < LENGTH v.vs_params)` by simp[] >>
  drule_all internal_prologue_retbuf_capture_full >>
  disch_then (qspecl_then [`tv`,`retaint`,`PG`,`Gv`]
    (qx_choose_then `raw` (qx_choose_then `Gh` (qx_choose_then `th` strip_assume_tac)))) >>
  qabbrev_tac `u = raw with vs_inst_idx := LENGTH rb_end.cs_current_insts` >>
  `u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH rb_end.cs_current_insts|>` by
    (unabbrev_all_tac >>
     qpat_assum `raw = _` (once_rewrite_tac o single) >>
     qpat_assum `v = _` (once_rewrite_tac o single) >>
     simp[venom_state_component_equality]) >>
  `!x. not_fresh_at reserved x ==>
       not_fresh_at rb_end x /\ lookup_var x u = lookup_var x v /\
       FLOOKUP Gh x = FLOOKUP Gv x /\ op_taint th (Var x) = op_taint tv (Var x)` by
    (simp[Abbr `u`] >> fs[lookup_var_def]) >>
  `!x. not_fresh_at entry x ==>
       not_fresh_at rb_end x /\ lookup_var x u = lookup_var x s /\
       FLOOKUP Gh x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at entry x ==> _` drule >> strip_tac >>
     qpat_assum `!x. not_fresh_at reserved x ==> not_fresh_at rb_end x /\ lookup_var x u = _ /\ _` drule >>
     simp[]) >>
  `u.vs_current_bb = rb_end.cs_current_bb /\
   mat_inv func ce env rb_end u s.vs_alloca_next mr` by simp[Abbr `u`, head_mat_inv_idx] >>
  `alloca_room ctx func u /\ fmp_room ctx func u /\ allocas_from lo u /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (qpat_assum `u = _` (once_rewrite_tac o single) >>
     simp[internal_prologue_room_vars_idx]) >>
  `th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
   th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm` by simp[] >>
  qexistsl_tac [`u`,`Gh`,`th`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- metis_tac[head_frame_vars_idx] >>
  simp[] >>
  conj_tac
  >- (rpt strip_tac >> qpat_assum `u = _` (once_rewrite_tac o single) >>
      irule head_ghost_vars_idx >> simp[] >> qexistsl_tac [`G`,`tn`] >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `if ctor /\ ilen > 0 then _ else _` mp_tac >>
      Cases_on `ctor /\ ilen > 0` >> simp[] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >>
      qpat_assum `!x. not_fresh_at reserved x ==> not_fresh_at rb_end x /\ lookup_var x u = _ /\ _` drule >>
      strip_tac >> qexists_tac `x` >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `if has_rb then _ else _` mp_tac >>
      reverse (Cases_on `has_rb`) >- simp[] >>
      `0 < LENGTH PG` by (fs[] >> decide_tac) >>
      simp[Abbr `u`, lookup_var_def]) >>
  gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gv`,`v`,`tv`] >> simp[]
QED
