(* A deterministic MLOAD endpoint, shared by all finite horizons. *)
Theory augAssignFullLoadMemoryStep
Ancestors
  decoderNavigationPtr wordLoadStorePtr decoderGhostFramePtr
  emitHelperProps exprLoweringProps instMemFrontier memSafeRun ptrDiscipline
  venomExecSemantics venomInstProofs venomInst venomState stateFrame
  loweringStateRelDefs compileEnv finite_map words pred_set list arithmetic

val load_steps = LIST_CONJ (List.filter (fn th =>
  let val guard = #1 (dest_imp (#2 (strip_forall (concl th))))
  in List.exists (fn opc => aconv (rhs guard) opc)
       [``MLOAD``, ``SLOAD``, ``TLOAD``]
  end) (CONJUNCTS step_inst_base_opcode_eqs));

Theorem augassign_mload_joint_step:
  !K DF lo explicit ctx func PG sa arg a s G tn old sb x i raw u G1 tn1.
    x = STRING #"%" (toString sa.cs_next_var) /\
    i = mk_inst sa.cs_next_id MLOAD [arg] [x] /\
    raw = update_var x (mload (w2n a) s) s /\
    u = (raw with vs_inst_idx := SUC s.vs_inst_idx) /\
    G1 = step_prov PG G i raw /\
    tn1 = step_taint i s raw tn /\
    emit_op MLOAD [arg] sa = (old,sb) /\
    fn_has_code sa sb func /\ ~s.vs_halted /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    eval_operand arg s = SOME a /\
    (!q. arg = Var q ==> not_fresh_at sa q) /\
    w2n a + 32 <= s.vs_alloca_next /\
    (!j. w2n a <= j /\ j < w2n a + 32 ==> j NOTIN tn.t_mem) /\
    (!H. K H ==> ptr_inst_ok (DF H) lo 0 ctx func G tn i s)
    ==>
    (!H. K H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G1,tn1)) /\
    eval_operand old u = SOME (mload (w2n a) s) /\
    eval_operand arg u = SOME a /\
    op_taint tn1 old = {} /\ op_prov G1 old = NONE /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
    tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\
    tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
    (!q. not_fresh_at sa q ==> lookup_var q u = lookup_var q s /\
         FLOOKUP G1 q = FLOOKUP G q /\ op_taint tn1 (Var q) = op_taint tn (Var q))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `u = _` SUBST_ALL_TAC >>
  qpat_x_assum `x = _` (mk_asm "eq_x") >>
  qpat_x_assum `i = _` (mk_asm "eq_i") >>
  qpat_x_assum `raw = _` (mk_asm "eq_raw") >>
  qpat_x_assum `G1 = _` (mk_asm "eq_G1") >>
  qpat_x_assum `tn1 = _` (mk_asm "eq_tn1") >>
  drule emitted_insts_emit_op >> strip_tac >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `!q. not_fresh_at sa q ==> q <> x` by
    (simp[not_fresh_at_def, markerLib.L "eq_x"] >> metis_tac[LESS_EQ_REFL]) >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `s.vs_inst_idx = _` (fn th =>
        pure_rewrite_tac [GSYM th]) >>
      simp_tac bool_ss [markerLib.L "eq_G1", markerLib.L "eq_tn1"] >>
      irule navigation_instruction_origin >>
      goal_assum (drule_at Any) >>
      simp[markerLib.L "eq_i", below_frontier_MLOAD] >>
      simp[mk_inst_def, is_terminator_def,
        below_frontier_MLOAD, inst_dload_in_section_other,
        load_steps, exec_read1_def, markerLib.L "eq_raw"] >>
      qexistsl_tac [`sa`,`sb`] >> simp[markerLib.L "eq_x", mk_inst_def]) >>
  `op_taint tn1 (Var x) = {} /\ tn1.t_mem = tn.t_mem /\
   tn1.t_stor = tn.t_stor /\ tn1.t_trans = tn.t_trans` by
    (simp_tac bool_ss [markerLib.L "eq_tn1", markerLib.L "eq_i", markerLib.L "eq_raw"] >>
     irule mload_ghost_clean >> simp[]) >>
  `tn1.t_imm = tn.t_imm` by
    simp[markerLib.L "eq_tn1", markerLib.L "eq_i", step_taint_nonmemory_frame, mk_inst_def] >>
  `op_prov G1 (Var x) = NONE` by
    simp[markerLib.L "eq_G1", markerLib.L "eq_i", op_prov_def, step_prov_def,
      out_prov_def, set_prov_def, mk_inst_def, FLOOKUP_DRESTRICT] >>
  `eval_operand arg (raw with vs_inst_idx := SUC (LENGTH sa.cs_current_insts)) =
   SOME a` by
    (Cases_on `arg` >>
     gvs[eval_operand_def, markerLib.L "eq_raw", update_var_def, lookup_var_def,
       FLOOKUP_UPDATE] >> metis_tac[]) >>
  gvs[markerLib.L "eq_raw", markerLib.L "eq_x", eval_operand_def, lookup_var_def,
    update_var_def, state_frame_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >>
  `q <> STRING #"%" (toString sa.cs_next_var)` by metis_tac[] >>
  simp[markerLib.L "eq_G1", markerLib.L "eq_tn1", markerLib.L "eq_i",
    markerLib.L "eq_x", step_prov_other_output,
    step_taint_other_output, mk_inst_def]
QED
