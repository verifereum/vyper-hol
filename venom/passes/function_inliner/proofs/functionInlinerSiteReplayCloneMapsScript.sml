Theory functionInlinerSiteReplayCloneMaps
Ancestors
  functionInlinerSiteReplayResumeMaps functionInlinerSiteRel functionInlinerSiteCall
  o1LowerDloadRelocationKernel o1LowerDloadJointRestore venomExecSemantics
  venomExecProofs venomState ptrDiscipline tailMergeStep frameActivationSeparation
  finite_map pred_set list

(* With an older witness for the same tags, agreeing with the extended maps
   already implies agreement with the saved maps. Masks and empty dynamic
   ranges do not require uniqueness of the agreeing word. *)
Theorem inl_replay_value_saved_maps:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  inl_value_agree sites0 dyn0 h g mask x y0 /\
  inl_value_agree sites dyn h g mask x y ==>
  inl_value_agree sites0 dyn0 h g mask x y
Proof
  Cases_on `g` >>
  TRY (qmatch_goalsub_rename_tac `SOME (range_pair:num # num)` >>
       PairCases_on `range_pair`) >>
  Cases_on `h` >>
  simp[inl_value_agree_def, ld_value_agree_def, pairTheory.FORALL_PROD] >>
  metis_tac[FLOOKUP_SUBMAP, optionTheory.SOME_11]
QED

Theorem inl_replay_clone_restore_maps:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  inl_R lo D tn sites dyn clone_ids [f1] t /\
  inl_R lo D before sites0 dyn0 clone_ids [f0] t0 /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state f0.if_state send)) = SOME p /\
  f1 = (f0 with <| if_state := p with vs_inst_idx := j;
    if_occ := DRESTRICT f0.if_occ (COMPL (set outs));
    if_prov := DRESTRICT f0.if_prov (COMPL (set outs));
    if_tvar := DRESTRICT f0.if_tvar (COMPL (set outs)) |>) ==>
  inl_R lo D tn sites0 dyn0 clone_ids [f1] t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `f1.if_state.vs_allocas = f0.if_state.vs_allocas /\ f1.if_owner = f0.if_owner` by
    (drule return_bind_allocation_frame >> simp[]) >>
  `!v. ~MEM v outs ==> lookup_var v f1.if_state = lookup_var v f0.if_state` by
    (rpt strip_tac >>
     `lookup_var v p = lookup_var v (adopt_return_fmp ret (merge_callee_state f0.if_state send))` by
       metis_tac[bind_outputs_lookup_outside] >>
     simp[lookup_var_def] >> fs[lookup_var_def, merge_callee_state_def, adopt_return_fmp_def]) >>
  qpat_assum `inl_R _ _ _ sites dyn _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  qpat_assum `inl_R _ _ _ sites0 dyn0 _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `inl_vars_agree sites0 dyn0 f1 t` by
    (qpat_x_assum `inl_vars_agree sites dyn f1 t` mp_tac >>
     qpat_x_assum `inl_vars_agree sites0 dyn0 f0 t0` mp_tac >>
     simp_tac bool_ss [inl_vars_agree_def] >> rpt strip_tac >>
     rename1 `lookup_var v f1.if_state = SOME x` >>
     qpat_assum `!v x. lookup_var v f1.if_state = SOME x /\ _ ==> _`
       (drule_all_then strip_assume_tac) >>
     goal_assum (drule_at Any) >>
     qpat_x_assum `inl_value_agree_bounded sites dyn _ _ _ _ x _` mp_tac >>
     Cases_on `MEM v outs` >>
     simp[FLOOKUP_DRESTRICT, op_taint_def]
     >- simp[inl_value_agree_bounded_def, inl_value_agree_def] >>
     strip_tac >>
     `lookup_var v f0.if_state = SOME x /\ ~retpc_var f0.if_fn v` by
       (conj_tac >- metis_tac[] >>
        qpat_x_assum `~retpc_var f1.if_fn v` mp_tac >> simp[]) >>
     qpat_assum `!v x. lookup_var v f0.if_state = SOME x /\ _ ==> _`
       (drule_all_then strip_assume_tac) >>
     qpat_x_assum `inl_value_agree_bounded sites0 dyn0 _ _ _ _ _ _`
       (assume_tac o SIMP_RULE (srw_ss()) [op_taint_def, Excl "inl_value_agree_def"]) >>
     fs[inl_value_agree_bounded_def] >>
     drule_all inl_replay_value_saved_maps >> simp[]) >>
  simp_tac (srw_ss()) [inl_R_def, LET_THM] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- (rpt strip_tac >>
      `FLOOKUP f0.if_state.vs_allocas aid = SOME (b,z)` by metis_tac[] >>
      qpat_assum `!aid b z. FLOOKUP f0.if_state.vs_allocas aid = _ ==> _`
        (drule_then (qx_choose_then `c0` strip_assume_tac)) >>
      qpat_assum `!aid b z. FLOOKUP f1.if_state.vs_allocas aid = _ ==> _`
        (drule_then (qx_choose_then `c1` strip_assume_tac)) >>
      `FLOOKUP sites (f0.if_owner,aid) = SOME (b,c0,z)` by
        (irule FLOOKUP_SUBMAP >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `FLOOKUP sites (f1.if_owner,aid) = SOME (b,c1,z)` mp_tac >>
      asm_rewrite_tac[] >> simp[] >> strip_tac >>
      qexists_tac `c1` >> asm_rewrite_tac[]) >>
  drule_all inl_replay_memory_submap >> simp[]
QED
