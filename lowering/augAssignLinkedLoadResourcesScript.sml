(* Load and frame facts for a nested immutable in a qualified module. *)
Theory augAssignLinkedLoadResources
Ancestors
  immutableRegionFrameProps immutableRegionTypingProps bodyInvCodeProps
  bodyFullShadowBodyInv bodyInvSplit bodyPtrDefs stateRelProj loweringStateRelDefs
  assignTuplePtrLoadStep exprSimProps exprSimHypsDefs vyperTypeEnv vyperTypeInvariants
  memoryValueEncoding ptrDiscipline allocLimits venomState words pred_set arithmetic
  vyperPlaceStatePreservation exprLoweringProps targetSubscriptMemory valueEncodingProps

Theorem augassign_immutable_root_frame_mods:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\ dead_lo_ok H D lo cenv cx /\
  stmt_state_rel H ctx func cenv cx es s /\ ghost_inv_at D lo d cenv cx es G tn s /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables src imms) id = SOME (itv,iv) ==>
  off + type_memory_size itv <= lo /\
  !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory itv iv off mem
Proof
  strip_tac >>
  `dead_lo_ok_mods H D lo cenv cx` by fs[dead_lo_ok_mods_def,dead_lo_ok_def] >>
  `ghost_inv_at_mods D lo d cenv cx es G tn s` by
    (qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[ghost_inv_at_mods_def,ghost_inv_at_def] >> simp[]) >>
  drule_all_then strip_assume_tac immutable_region_value_layout_mods >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `immutables_rel_mods cenv cx.txn.target cenv.ce_is_ctor es s` by
    (drule_then (mp_tac o REWRITE_RULE [state_rel_def]) stmt_state_rel_state_rel >>
     simp[immutables_rel_mods_def]) >>
  `ALOOKUP cenv.ce_modules src = SOME ts` by simp[] >>
  drule_all_then strip_assume_tac
    (SIMP_RULE bool_ss []
      (Q.INST [`entry` |-> `es`] qualified_immutable_ctor_frame_mods)) >>
  simp[]
QED

Theorem augassign_immutable_path_load_resources_mods:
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
  strip_tac >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  `value_has_type ptv v` by (drule_all evaluate_subscripts_type >> simp[]) >>
  drule_all_then strip_assume_tac augassign_immutable_root_frame_mods >>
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
  `mem_word_taint tn.t_mem (off+k) = {}` by
    (simp[mem_word_taint_def, EXTENSION] >> qx_gen_tac `i` >>
     Cases_on `i < 32` >> simp[] >>
     qpat_assum `!j. off+k <= j /\ j < off+k+32 ==> _` irule >> decide_tac) >>
  simp[w2n_n2w]
QED
