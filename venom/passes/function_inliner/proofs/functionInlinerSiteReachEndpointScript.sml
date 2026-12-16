Theory functionInlinerSiteReachEndpoint
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachOperands
  functionInlinerSiteReachRanges functionInlinerSiteReachForward
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerContract
  o1LowerDloadOccurrence frameRawProjection contextRawReachable
  ptrDiscipline venomExecSemantics venomInst venomState finite_map pred_set list

Theorem aligned_access_transport[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_reach_aligned vs C C' lo D site s t w /\
  in_revert_forward s.rc_fn s.rc_state /\ rfp_cut_safe_at s.rc_fn s.rc_state ==>
  in_revert_forward t.rc_fn t.rc_state /\ rfp_cut_safe_at t.rc_fn t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  `wf_function w.rw_frame.if_fn` by fs[EVERY_MEM] >>
  `in_revert_forward w.rw_frame.if_fn w.rw_frame.if_state` by simp[] >>
  `rfp_cut_safe_at w.rw_frame.if_fn w.rw_frame.if_state` by simp[] >>
  drule_all inl_reach_forward_access_guard >> simp[]
QED

Theorem inl_reach_aligned_observe:
  inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_guarded vs C' t /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\ inliner_headroom_at C' t.rc_state /\
  (!fuel tp.
    t.rc_inst.inst_opcode <> INVOKE /\
    step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
    LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests ==>
    ?fuel0 sp. s.rc_inst.inst_opcode <> INVOKE /\
      step_inst fuel0 C s.rc_inst s.rc_state = OK sp /\
      LENGTH s.rc_state.vs_requests < LENGTH sp.vs_requests) ==>
  ?stk PG G tn fn inst s0 sites dyn clone_ids frame frames vmap.
    guarded_frame_reachable vs C stk PG G tn fn inst s0 /\
    inliner_checked_reachable vs C stk PG G tn fn inst s0 /\
    inliner_headroom_at C s0 /\
    (~cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state ==>
     ~cut_safe_decode_stop G tn fn s0) /\
    active_inst fn inst s0 /\ active_inst t.rc_fn t.rc_inst t.rc_state /\
    frame.if_fn = fn /\ frame.if_state = s0 /\
    frame.if_prov = G /\
    frame.if_tvar = tn.t_var /\ vmap = frame.if_var /\
    inl_R lo D tn sites dyn clone_ids (frame::frames) t.rc_state /\
    s0.vs_alloca_next <= t.rc_state.vs_alloca_next /\
    t.rc_taint.t_stor SUBSET tn.t_stor /\ t.rc_taint.t_trans SUBSET tn.t_trans /\
    t.rc_taint.t_imm SUBSET tn.t_imm /\
    (~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI] ==>
     inst.inst_opcode = t.rc_inst.inst_opcode) /\
    (!u. MEM (Var u) t.rc_inst.inst_operands /\ t.rc_inst.inst_opcode <> ASSIGN ==>
      ?v. MEM (Var v) inst.inst_operands /\ vmap v = u /\
          op_taint t.rc_taint (Var u) SUBSET op_taint tn (Var v)) /\
    (~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
     t.rc_inst.inst_operands =
       MAP (\op. case op of Var v => Var (vmap v) | _ => op)
           inst.inst_operands /\
     !op top.
       MEM op inst.inst_operands /\
       top = (case op of Var v => Var (vmap v) | _ => op) ==>
       op_taint t.rc_taint top SUBSET op_taint tn op /\
       (case op_prov G op of
          NONE => op_prov t.rc_prov top = NONE
        | SOME (b0,z0) =>
            ?b1. op_prov t.rc_prov top = SOME (b1,z0) /\
                 (case op_prov frame.if_occ op of
                    SOME id => FLOOKUP sites id = SOME (b0,b1,z0)
                  | NONE => FLOOKUP dyn (b0,z0) = SOME b1 \/ z0 = 0)) /\
       (op_prov G op = NONE /\ op_taint tn op = {} /\
        (!v. op = Var v ==> ~retpc_var fn v) ==>
        eval_operand top t.rc_state = eval_operand op s0)) /\
    (!u v b0 z0.
      MEM (Var u) inst.inst_operands /\ MEM (Var v) inst.inst_operands /\
      op_prov G (Var u) = SOME (b0,z0) /\ op_prov G (Var v) = SOME (b0,z0) /\
      0 < z0 /\ MEM t.rc_inst.inst_opcode [LT; GT; EQ] ==>
      op_prov t.rc_prov (Var (vmap u)) = op_prov t.rc_prov (Var (vmap v))) /\
    (!writing tops off len.
      ~cut_safe_decode_stop t.rc_prov t.rc_taint t.rc_fn t.rc_state /\
      (~in_revert_forward t.rc_fn t.rc_state \/ ~rfp_cut_safe_at t.rc_fn t.rc_state) /\
      (if writing then mem_write_ops t.rc_inst else mem_read_ops t.rc_inst) = SOME tops /\
      MEM (off,len)
        ((if writing then source_memory_write_ranges else source_memory_read_ranges)
           t.rc_inst t.rc_state) /\ len <> 0 ==>
      ?ops base_off.
        (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
        tops.iao_ofst = (case ops.iao_ofst of Var v => Var (vmap v) | op => op) /\
        MEM (base_off,len)
          ((if writing then source_memory_write_ranges else source_memory_read_ranges)
             inst s0) /\
        (~in_revert_forward fn s0 \/ ~rfp_cut_safe_at fn s0) /\
        (!j. j < len /\ off + j IN t.rc_taint.t_mem ==> base_off + j IN tn.t_mem) /\
        (case op_prov G ops.iao_ofst of
           NONE => op_prov t.rc_prov tops.iao_ofst = NONE /\ off = base_off
         | SOME (b0,z0) =>
             ?b1. op_prov t.rc_prov tops.iao_ofst = SOME (b1,z0) /\
                  off + b0 = base_off + b1)) /\
    (!fuel tp.
      t.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
      LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests ==>
      ?fuel0 sp. inst.inst_opcode <> INVOKE /\
        step_inst fuel0 C inst s0 = OK sp /\
        LENGTH s0.vs_requests < LENGTH sp.vs_requests)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_reach_aligned_source_checked >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  `in_revert_forward s.rc_fn s.rc_state /\ rfp_cut_safe_at s.rc_fn s.rc_state ==>
   in_revert_forward t.rc_fn t.rc_state /\ rfp_cut_safe_at t.rc_fn t.rc_state` by
    (strip_tac >> drule_all aligned_access_transport >> simp[]) >>
  drule_all inl_reach_aligned_operands >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [LET_THM]) >>
  `(~MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
    t.rc_inst.inst_operands =
      MAP (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op) s.rc_inst.inst_operands /\
    !op. MEM op s.rc_inst.inst_operands ==>
      inl_reach_prov w.rw_sites w.rw_dyn (op_prov w.rw_frame.if_occ op) (op_prov s.rc_prov op)
        (op_prov t.rc_prov (case op of Var v => Var (w.rw_frame.if_var v) | _ => op)) /\
      (op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
       (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
       eval_operand (case op of Var v => Var (w.rw_frame.if_var v) | _ => op) t.rc_state =
       eval_operand op s.rc_state))` by
    (strip_tac >> simp[inl_reach_prov_def] >> metis_tac[]) >>
  qexistsl_tac [`s.rc_stack`, `s.rc_params`, `s.rc_prov`, `s.rc_taint`,
    `s.rc_fn`, `s.rc_inst`, `s.rc_state`, `w.rw_sites`, `w.rw_dyn`,
    `inl_site_clone_ids site`, `w.rw_frame`, `w.rw_coframes`, `w.rw_frame.if_var`] >>
  ASM_SIMP_TAC bool_ss [] >>
  (conj_tac >- (rpt gen_tac >> strip_tac >>
     qpat_assum `!u v b z. _ ==> _` (qspecl_then [`u`,`v`,`b0`,`z0`] mp_tac) >>
     ASM_SIMP_TAC bool_ss [])) >>
  (conj_tac >-
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     res_tac >> drule_all inl_reach_aligned_ranges >> disch_then ACCEPT_TAC)) >>
  first_assum ACCEPT_TAC
QED
