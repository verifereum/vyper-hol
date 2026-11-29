Theory assignPlaceMemoryCopyPost
Ancestors
  placeStore placeMemoryStateRebuild placeMemoryCopyEffect
  placeMemoryLiveRegion stateRelProj exprLoweringProps stmtSimDefs vyperScopePreservation
  bodyPtrMakeArrayCopyStateFrame bodyPtrBytestringBuiltinsCalldataReserved
  vyperTypeStatePreservation vyperTypeValues vyperPlaceFrames
  loweringPosts loweringStateRelDefs exprSimProps compileEnv venomState words
  emptyPlaceMemoryPost bodyPtrDefs ptrDiscipline arithmetic

(* A memory copy needs the reached scope-entry typing, independent of the
   source-module layout used to establish it. *)

Theorem memory_place_copy_state_well_typed:
  stmt_state_rel H ctx func cenv cx ee s /\ state_well_typed ee /\
  local_ptrs_reserved cenv sa /\
  place_ptr_rel cenv cx s (PlaceR p) dw (SOME LocMemory) (Type dty) /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ value_has_type dtv v /\
  write_place cx p v ee = (INL (),ff) /\
  (!id path entry t0. p = MemoryPlace id path /\
    lookup_scopes id ee.scopes = SOME entry /\ cenv.ce_var_type id = SOME t0 ==>
    evaluate_type (get_tenv cx) t0 = SOME entry.type) /\
  val_in_memory dtv v (w2n dw) t.vs_memory /\
  typed_copy_effect ctx func sa sb s t (w2n dw) (type_memory_size dtv) ==>
  stmt_state_rel H ctx func cenv cx ff t
Proof
  strip_tac >>
  `stmt_state_rel H ctx func cenv cx ff (s with vs_memory := t.vs_memory)` by
    suspend "memory" >>
  `stmt_state_rel H ctx func cenv cx ff
    (s with <|vs_memory := t.vs_memory; vs_vars := t.vs_vars|>)` by
    (qmatch_goalsub_abbrev_tac `stmt_state_rel H ctx func cenv cx ff u` >>
     irule stmt_state_rel_reserved_vars_update >>
     qexistsl [`s with vs_memory := t.vs_memory`,`sa`] >>
     simp[Abbr `u`,lookup_var_def] >>
     rpt strip_tac >> drule_all typed_copy_effect_lookup >> simp[lookup_var_def]) >>
  drule_then assume_tac typed_copy_effect_record >>
  qpat_x_assum `stmt_state_rel _ _ _ _ _ ff (s with <|vs_memory := _; vs_vars := _|>)` mp_tac >>
  qpat_x_assum `_ = s` (SUBST1_TAC o SYM) >>
  `((t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
       vs_prev_bb := s.vs_prev_bb; vs_current_bb := s.vs_current_bb;
       vs_inst_idx := s.vs_inst_idx|>) with
       <|vs_memory := t.vs_memory; vs_vars := t.vs_vars|>) =
    t with <|vs_prev_bb := s.vs_prev_bb; vs_current_bb := s.vs_current_bb;
       vs_inst_idx := s.vs_inst_idx|>` by simp[venom_state_component_equality] >>
  asm_rewrite_tac[literal_stmt_state_rel_cursor]
QED

Resume memory_place_copy_state_well_typed[memory]:
  Cases_on `p` >> gvs[place_ptr_rel_def,slot_loc_def,AllCaseEqs()] >>
  drule write_memory_place_entry_update >> strip_tac >>
  `tv0 = entry.type` by metis_tac[] >> gvs[] >>
  `value_has_type entry.type entry.value` by
    metis_tac[lookup_scopes_state_well_typed_value_has_type] >>
  `well_formed_type_value entry.type` by
    metis_tac[evaluate_type_well_formed_type_value] >>
  `w2n b + k < dimword (:256)` by
    (drule mem_path_offset_sound >> strip_tac >>
     drule_then (assume_tac o CONJUNCT1) stmt_state_rel_local_ptrs_alloca >>
     `s.vs_alloca_next < dimword (:256)` by
       metis_tac[stmt_state_rel_alloca_room,alloca_room_next_lt] >>
     fs[local_ptrs_rel_def] >>
     qpat_x_assum `!name entry p sz. _` (drule_all_then strip_assume_tac) >>
     gvs[] >> decide_tac) >>
  `w2n (b + n2w k) = w2n b + k` by simp[word_add_def] >>
  rename1 `write_place cx (MemoryPlace id path) v ee = (INL (),ff)` >>
  irule place_store_memory_state >>
  conj_tac >- drule_then ACCEPT_TAC typed_copy_effect_length >>
  qexistsl [`b`,`ee`,`entry`,`id`,`k`,`p`,`path`,`sz`,`dtv`,`v`] >>
  qpat_x_assum `ff = ee with scopes := _` kall_tac >>
  qpat_x_assum `w2n (b + n2w k) = _` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  simp[] >>
  rpt gen_tac >> strip_tac >> sym_tac >> irule typed_copy_effect_bytes >>
  goal_assum (drule_at (Pat `typed_copy_effect _ _ _ _ _ _ _ _`)) >>
  decide_tac
QED

Finalise memory_place_copy_state_well_typed

Theorem memory_place_copy_post_well_typed:
  typed_copy_effect ctx func sa sb s t (w2n dw) (type_memory_size dtv) /\
  stmt_state_rel H ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\
  state_well_typed ee /\ local_ptrs_reserved cenv sa /\
  place_ptr_rel cenv cx s (PlaceR p) dw (SOME LocMemory) (Type dty) /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ value_has_type dtv v /\
  write_place cx p v ee = (INL (),ff) /\
  (!id path entry t0. p = MemoryPlace id path /\
    lookup_scopes id ee.scopes = SOME entry /\ cenv.ce_var_type id = SOME t0 ==>
    evaluate_type (get_tenv cx) t0 = SOME entry.type) /\
  lo <= w2n dw /\
  (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
    val_in_memory dtv v (w2n dw) mem) /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==>
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
  (!i. ~(w2n dw <= i /\ i < w2n dw + type_memory_size dtv) ==>
    (i IN tf.t_mem <=> i IN tn.t_mem)) ==>
  stmt_state_rel H ctx func cenv cx ff t /\
  ghost_inv_at D lo d cenv cx ff Gf tf t /\
  alloca_frame cenv ee sa s cenv ff t /\
  (!aid off sz i.
    FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
    (!name a len. local_region cenv ee.scopes s name a len ==>
      off+sz <= a \/ a+len <= off) /\
    off <= i /\ i < off+sz /\ i IN tf.t_mem ==> i IN tn.t_mem)
Proof
  strip_tac >> conj_tac
  >- (`val_in_memory dtv v (w2n dw) t.vs_memory` by
        (first_x_assum irule >> simp[mem_agree_outside_def]) >>
      irule memory_place_copy_state_well_typed >> metis_tac[]) >>
  conj_tac
  >- (irule memory_place_copy_ghost_post >>
      goal_assum (drule_at (Pat `typed_copy_effect _ _ _ _ _ _ _ _`)) >>
      goal_assum (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)) >>
      goal_assum (drule_at (Pat `write_place _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `ghost_inv_at _ _ _ _ _ _ _ _ _`)) >>
      goal_assum (drule_at (Pat `place_ptr_rel _ _ _ _ _ _ _`)) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all memory_place_live_region >> strip_tac >> conj_tac
  >- (irule alloca_frame_of_mem_frame >>
      simp[] >> conj_tac >- metis_tac[typed_copy_effect_lookup] >>
      reverse conj_tac
      >- (conj_tac >- metis_tac[write_place_scopes_dom] >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      irule typed_copy_effect_bytes >> goal_assum (drule_at Any) >>
      qpat_x_assum `!n b sz'. local_region _ _ _ _ _ _ ==> _` drule >>
      simp[] >> decide_tac) >>
  rpt strip_tac >>
  `off + sz <= b \/ b + len <= off` by metis_tac[] >>
  `~(w2n dw <= i /\ i < w2n dw + type_memory_size dtv)` by decide_tac >>
  metis_tac[]
QED
