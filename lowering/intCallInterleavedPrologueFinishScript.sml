Theory intCallInterleavedPrologueFinish
Ancestors
  intCallPrologueCapture intCallCallee fragGasOriginPtr bodyPtrDefs
  immSectionDead compileEnv emitHelperProps exprLoweringProps localPtrsProps
  loweringStateRelDefs ptrDiscipline venomState venomMemDefs finite_map pred_set

Theorem finish_mat_inv[local]:
  mat_inv func cenv env st s f0 mr ==>
  mat_inv func (cenv with <|ce_return_buf := rb; ce_return_pc := ret|>)
    env st (s with vs_inst_idx := k) f0 mr
Proof
  simp[mat_inv_def, local_ptrs_rel_inst_idx, local_ptrs_rel_def,
       local_region_def, alloca_inv_def, allocas_non_overlapping_def,
       alloca_next_valid_def, fresh_vars_wrt_def, lookup_var_def] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem finish_capture_old[local]:
  emit_op RETPC_PARAM [Lit (n2w k)] st = (Var out,st') /\
  mat_frame st v raw ==>
  !x. not_fresh_at st x ==>
     not_fresh_at st' x /\
     lookup_var x (raw with vs_inst_idx := j) = lookup_var x v /\
     FLOOKUP (set_prov (Ga : string |-> num # num) [out] NONE) x = FLOOKUP Ga x /\
     op_taint (ta with t_var := ta.t_var |+ (out,{})) (Var x) = op_taint ta (Var x)
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  gen_tac >> disch_tac >>
  `x <> out /\ not_fresh_at st' x` by
    (fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  gvs[mat_frame_def, lookup_var_def, set_prov_def, op_taint_def,
      FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]
QED

Theorem finish_ghost_local[local]:
  fresh_vars_wrt st v /\ ptr_covers Ga ta p v sz /\
  (!x. not_fresh_at st x ==>
       lookup_var x t = lookup_var x v /\ FLOOKUP G' x = FLOOKUP Ga x /\
       op_taint tn' (Var x) = op_taint ta (Var x)) ==>
  lookup_var p t = lookup_var p v /\ ptr_covers G' tn' p t sz
Proof
  simp[ptr_covers_def] >> strip_tac >>
  `not_fresh_at st p` by
    (`p IN FDOM v.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
     fs[not_fresh_at_def, fresh_vars_wrt_def, arithmeticTheory.GREATER_EQ] >>
     metis_tac[]) >>
  first_x_assum drule >> strip_tac >> simp[] >> metis_tac[]
QED

Theorem finish_ghost_fields[local]:
  ghost_inv_at D lo NONE cenv cx es Ga ta v /\ fresh_vars_wrt st v /\
  t = v with <|vs_vars := t.vs_vars; vs_inst_idx := j|> /\
  tn'.t_mem = ta.t_mem /\ tn'.t_stor = ta.t_stor /\
  tn'.t_trans = ta.t_trans /\ tn'.t_imm = ta.t_imm /\
  (!x. not_fresh_at st x ==>
       lookup_var x t = lookup_var x v /\ FLOOKUP G' x = FLOOKUP Ga x /\
       op_taint tn' (Var x) = op_taint ta (Var x)) /\
  op_taint tn' (Var out) = {} /\
  (!x. imm = SOME (Var x) ==> FLOOKUP G' x = NONE /\ op_taint tn' (Var x) = {}) ==>
  ghost_inv_at D lo NONE
    (cenv with <|ce_return_buf := rb; ce_return_pc := SOME (PtrVar (Var out) 0);
                ce_imm_alloca := imm|>) cx es G' tn' t
Proof
  strip_tac >>
  `t.vs_memory = v.vs_memory /\ t.vs_allocas = v.vs_allocas /\
   t.vs_alloca_next = v.vs_alloca_next /\ t.vs_call_ctx = v.vs_call_ctx /\
   t.vs_accounts = v.vs_accounts /\ t.vs_transient = v.vs_transient /\
   t.vs_immutables = v.vs_immutables` by
    (qpat_assum `t = _` (once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
  fs[ghost_inv_at_def, return_buf_ptr_def, stor_taint_ok_at_def,
     allocas_from_def, imm_section_dead_mods_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!name entry p sz. lookup_scopes name _ = SOME entry /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      drule_all finish_ghost_local >> simp[]) >>
  rpt strip_tac >> res_tac
QED

Theorem interleaved_prologue_retpc:
  emit_op RETPC_PARAM [Lit (n2w k)] args_end = (pc,pc_end) /\
  fn_has_code args_end pc_end func /\ mat_inv func cenv env args_end v f0 mr /\
  lo <= f0 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp v) /\
  ~v.vs_halted /\ v.vs_current_bb = args_end.cs_current_bb /\
  v.vs_inst_idx = LENGTH args_end.cs_current_insts /\
  (!D. D IN Ds ==> ghost_inv_at D lo NONE cenv cx es Ga ta v) /\
  (!x. imm = SOME (Var x) ==>
       not_fresh_at args_end x /\ FLOOKUP Ga x = NONE /\ op_taint ta (Var x) = {}) /\
  ce2 = cenv with <|ce_return_buf := rbfield; ce_return_pc := SOME (PtrVar pc 0)|> ==>
  ?t G' tn'.
    t = v with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH pc_end.cs_current_insts|> /\
    v.vs_current_bb = t.vs_current_bb /\ t.vs_current_bb = pc_end.cs_current_bb /\
    t.vs_inst_idx = LENGTH pc_end.cs_current_insts /\ ~t.vs_halted /\
    mat_inv func ce2 env pc_end t f0 mr /\
    mat_frame args_end v (t with vs_inst_idx := v.vs_inst_idx) /\
    (?x. pc = Var x /\ not_fresh_at pc_end x /\ ce2.ce_return_pc = SOME (PtrVar pc 0) /\
         lookup_var x t = SOME v.vs_return_pc_token /\
         FLOOKUP G' x = NONE /\ op_taint tn' pc = {}) /\
    (!x. not_fresh_at args_end x ==>
         not_fresh_at pc_end x /\ lookup_var x t = lookup_var x v /\
         FLOOKUP G' x = FLOOKUP Ga x /\ op_taint tn' (Var x) = op_taint ta (Var x)) /\
    tn'.t_mem = ta.t_mem /\
    (!D. D IN Ds ==> ghost_inv_at D lo NONE
       (ce2 with ce_imm_alloca := imm) cx es G' tn' t) /\
    !D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (v,Ga,ta) [] (OK t,G',tn')
Proof
  strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`is_retpc` |-> `T`] internal_prologue_capture_full)) >>
  disch_then (qspecl_then [`ta`, `retaint`, `PG`, `Ga`]
    (qx_choose_then `raw` (qx_choose_then `out` strip_assume_tac))) >>
  drule emit_op_same_blocks >> strip_tac >> fs[same_blocks_def] >>
  qabbrev_tac `t = raw with vs_inst_idx := LENGTH pc_end.cs_current_insts` >>
  qabbrev_tac `G' = set_prov Ga [out] NONE` >>
  qabbrev_tac `tn' = ta with t_var := ta.t_var |+ (out,{})` >>
  `t = v with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH pc_end.cs_current_insts|>` by
    (simp[Abbr `t`] >> qpat_assum `raw = _` (once_rewrite_tac o single) >>
     simp[venom_state_component_equality]) >>
  `t with vs_inst_idx := LENGTH args_end.cs_current_insts = raw` by
    (simp[Abbr `t`] >> qpat_assum `raw = _` (once_rewrite_tac o single) >>
     simp[venom_state_component_equality]) >>
  `!x. not_fresh_at args_end x ==>
       not_fresh_at pc_end x /\ lookup_var x t = lookup_var x v /\
       FLOOKUP G' x = FLOOKUP Ga x /\ op_taint tn' (Var x) = op_taint ta (Var x)` by
    (gen_tac >> disch_tac >> drule_all finish_capture_old >>
     disch_then (qspecl_then [`ta`, `LENGTH pc_end.cs_current_insts`, `Ga`] mp_tac) >>
     simp[Abbr `t`, Abbr `G'`, Abbr `tn'`]) >>
  `FLOOKUP G' out = NONE /\ op_taint tn' (Var out) = {} /\
   tn'.t_mem = ta.t_mem /\ tn'.t_stor = ta.t_stor /\
   tn'.t_trans = ta.t_trans /\ tn'.t_imm = ta.t_imm` by
    simp[Abbr `G'`, Abbr `tn'`, set_prov_def, op_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  `fresh_vars_wrt args_end v` by fs[mat_inv_def] >>
  `!x. not_fresh_at args_end x ==>
       lookup_var x t = lookup_var x v /\ FLOOKUP G' x = FLOOKUP Ga x /\
       op_taint tn' (Var x) = op_taint ta (Var x)` by simp[] >>
  `!x. imm = SOME (Var x) ==> FLOOKUP G' x = NONE /\ op_taint tn' (Var x) = {}` by
    (gen_tac >> strip_tac >>
     qpat_assum `!x. imm = SOME (Var x) ==> _` (drule_then strip_assume_tac) >> simp[]) >>
  `!D. D IN Ds ==> ghost_inv_at D lo NONE (ce2 with ce_imm_alloca := imm) cx es G' tn' t` by
    (rpt strip_tac >> qpat_assum `!D. D IN Ds ==> _` (drule_then assume_tac) >>
     drule_all finish_ghost_fields >> simp[]) >>
  qexistsl_tac [`t`,`G'`,`tn'`] >>
  `mat_inv func ce2 env pc_end t f0 mr` by simp[Abbr `t`, finish_mat_inv] >>
  `lookup_var out t = SOME v.vs_return_pc_token` by fs[Abbr `t`, lookup_var_def] >>
  `v.vs_current_bb = t.vs_current_bb /\ t.vs_current_bb = pc_end.cs_current_bb /\
   t.vs_inst_idx = LENGTH pc_end.cs_current_insts /\ ~t.vs_halted` by
    (qpat_assum `t = _` (once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `ce2 = _` SUBST_ALL_TAC >> fs[]
QED
