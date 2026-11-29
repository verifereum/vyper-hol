(* A constructor load from a selected immutable path in any linked module. *)
Theory augAssignFullLinkedPathLoad
Ancestors
  immutableRegionFrameProps immutableRegionTypingProps bodyFullShadowBodyInv
  bodyPtrDefs stateRelProj loweringStateRelDefs bodyInvCodeProps exprBodyPreProps
  exprSimProps valueEncodingProps valueEncodingProofs vyperTypeEnv vyperTypeInvariants
  calldataTypedRobustPtr allocLimits ptrDiscipline venomState finite_map words arithmetic
  exprSimHypsDefs vyperPlaceStatePreservation exprLoweringProps
  targetSubscriptMemory assignTuplePtrLoadStep augAssignFullLoadFrame

Theorem augassign_linked_immutable_root_frame:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\ dead_lo_ok H D lo cenv cx /\
  stmt_state_rel H ctx func cenv cx es s /\ ghost_inv_at D lo d cenv cx es G tn s /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables src imms) id = SOME (rt,v) ==>
  immutable_region_mods mods src id off (type_memory_size rt) /\
  well_formed_type_value rt /\ off + type_memory_size rt <= lo /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory rt v off m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `dead_lo_ok_mods H D lo cenv cx` by
    fs[dead_lo_ok_def,dead_lo_ok_mods_def] >>
  `ghost_inv_at_mods D lo d cenv cx es G tn s` by
    (fs[ghost_inv_at_def,ghost_inv_at_mods_def] >> (bossLib.gvs [])) >>
  drule_all_then strip_assume_tac immutable_region_value_layout_mods >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `immutables_rel cenv cx.txn.target src T es s` by
    (drule_then (mp_tac o REWRITE_RULE [state_rel_def]) stmt_state_rel_state_rel >>
     strip_tac >>
     qpat_assum `!src tops. ALOOKUP cenv.ce_modules src = SOME tops ==> _`
       (qspecl_then [`src`,`ts`] mp_tac) >> gvs[]) >>
  `immutable_value_admissible rt v /\ val_in_memory rt v off s.vs_memory` by
    (qpat_x_assum `immutables_rel _ _ _ _ _ _` mp_tac >>
     simp[immutables_rel_def] >>
     disch_then (qspecl_then [`id`,`rt`,`v`,`off`] mp_tac) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  irule immutable_region_mem_frame_mods >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> gvs[]
QED

Theorem augassign_linked_immutable_path_load:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\ dead_lo_ok H D lo cenv cx /\
  stmt_state_rel H ctx func cenv cx es s /\ ghost_inv_at D lo d cenv cx es G tn s /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables src imms) id = SOME (itv,iv) /\
  mem_path_offset itv path = SOME (k,ptv) /\ evaluate_subscripts itv iv path = INL v /\
  evaluate_type (get_tenv cx) ty = SOME ptv /\ is_word_type ty ==>
  off+k+32 <= lo /\ w2n (n2w (off+k) : bytes32) = off+k /\
  value_has_type ptv v /\ mload (off+k) s = typed_val_to_w256 ptv v /\
  mem_word_taint tn.t_mem (off+k) = {}
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac augassign_linked_immutable_root_frame >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  `value_has_type ptv v` by (drule_all_then ACCEPT_TAC evaluate_subscripts_type) >>
  `type_memory_size ptv = 32` by metis_tac[word_tv_memory_size] >>
  `off+k+32 <= lo` by decide_tac >>
  `off+k < dimword (:256)` by
    (drule_then assume_tac stmt_state_rel_alloca_room >> drule alloca_room_next_lt >>
     fs[ghost_inv_at_def] >> decide_tac) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory ptv v (off+k) m` by
    (rpt strip_tac >> irule mem_path_offset_current_value >>
     qexistsl_tac [`iv`,`path`,`itv`] >> simp[]) >>
  drule_all (Q.INST [`a` |-> `off+k`,`tv` |-> `ptv`,`v` |-> `v`]
    robust_typed_word_clean) >> strip_tac >>
  `mload (off+k) s = typed_val_to_w256 ptv v` by
    (qpat_assum `!m. _ ==> mem_word_at _ _ = _` (qspec_then `s.vs_memory` mp_tac) >>
     simp_tac bool_ss [mem_agree_outside_def,mem_word_at_eq_mload]) >>
  simp[w2n_n2w,mem_word_taint_def,pred_setTheory.EXTENSION] >> qx_gen_tac `i` >>
  Cases_on `i < 32` >> simp[] >>
  qpat_assum `!j. off+k <= j /\ j < off+k+32 ==> _` irule >> decide_tac
QED


(* Specialization of the load frame to an immediate immutable address, with
   the load itself the first emitted slice of the statement. *)
Theorem augassign_bare_load_frame:
  stmt_state_rel H ctx func cenv cx es s /\
  ghost_inv_at D lo d cenv cx es G tn s /\
  target_ptr_ok cenv (PlaceR p) (Lit a,SOME LocMemory,SOME (ValPT ty)) G tn s /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  sa.cs_next_var <= sb.cs_next_var /\ return_buf_frame d cenv sa s /\
  state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
  tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\
  tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
  (!x. not_fresh_at sa x ==>
       lookup_var x u = lookup_var x s /\ FLOOKUP G1 x = FLOOKUP G x /\
       op_taint tn1 (Var x) = op_taint tn (Var x)) /\
  alloca_history func s /\ fn_has_code sa sb func /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  u.vs_inst_idx = LENGTH sb.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  stmt_state_rel H ctx func cenv cx es u /\ ghost_inv_at D lo d cenv cx es G1 tn1 u /\
  target_ptr_ok cenv (PlaceR p) (Lit a,SOME LocMemory,SOME (ValPT ty)) G1 tn1 u /\
  ghost_kept_at lo cenv es sa G tn s G1 tn1 /\ return_buf_frame d cenv sb u /\
  alloca_history func u /\ u.vs_alloca_next = s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u)
Proof
  strip_tac >>
  `ghost_kept_at lo cenv es sa G tn s G tn` by simp[wordArgsPtrTheory.ghost_kept_at_refl] >>
  mp_tac (Q.INST [`r` |-> `(Lit a,SOME LocMemory,SOME (ValPT ty))`, `addr` |-> `a`,
      `entry` |-> `sa`, `s0` |-> `s`, `G0` |-> `G`, `tn0` |-> `tn`, `st` |-> `es`]
      augassign_load_endpoint_frame) >>
  fs[eval_operand_def, stateFrameTheory.state_frame_def]
QED
