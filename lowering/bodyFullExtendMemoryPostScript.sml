Theory bodyFullExtendMemoryPost
Ancestors
  valueInfMemory[qualified]
  memoryPlaceStorePost placeMemoryLiveRegion placeMemoryProtectedFrame
  placeMemoryStateRebuild stmtSimDefs stateRelProj robustCopyTransportPtr
  bodyPtrDefs exprSimConvertFromBytes valueEncodingProofs valueEncodingTyping
  bodyPtrSubscriptMemoryRebuild exprSimProps exprSimHypsDefs
  loweringStateRelDefs exprLoweringProps vyperTypeStatePreservation
  vyperScopePreservation compileEnv venomMemDefs venomState words list rich_list
  arithmetic pred_set ptrDiscipline loweringPosts

Theorem bounded_memory_place_replace_robust[local]:
  mem_path_offset entry.type path = SOME (k,ptv) /\
  value_has_type entry.type entry.value /\ value_has_type ptv v /\
  replace_memory_entry entry path v = INL entry' /\
  off + type_memory_size entry.type <= frontier /\
  (!m. mem_agree_outside tm mem m ==> val_in_memory entry.type entry.value off m) /\
  (!m. mem_agree_outside tm' mem' m ==> val_in_memory ptv v (off+k) m) /\
  (!q. q < frontier /\ (q < off+k \/ off+k+type_memory_size ptv <= q) ==>
    mem_bytes_at q 1 mem = mem_bytes_at q 1 mem' /\ (q IN tm' ==> q IN tm)) ==>
  !m. mem_agree_outside tm' mem' m ==>
    val_in_memory entry'.type entry'.value off m
Proof
  strip_tac >>
  qabbrev_tac `baseline = GENLIST
    (\q. HD (mem_bytes_at q 1 (if q < frontier then mem else mem')))
    (MAX (LENGTH mem) (LENGTH mem'))` >>
  `!q. mem_bytes_at q 1 baseline =
        mem_bytes_at q 1 (if q < frontier then mem else mem')` by
    (gen_tac >> irule LIST_EQ >>
     simp[LENGTH_mem_bytes_at_proof, EL_mem_bytes_at, Abbr `baseline`,
          EL_GENLIST, GSYM EL] >>
     Cases_on `q < frontier` >> simp[] >>
     Cases_on `q < LENGTH mem` >> Cases_on `q < LENGTH mem'` >> simp[]) >>
  `!m. mem_agree_outside (tm UNION {q | frontier <= q}) baseline m ==>
     val_in_memory entry.type entry.value off m` by
    (qspecl_then [`entry.type`, `entry.value`, `off`, `off`,
       `type_memory_size entry.type`, `tm`, `tm UNION {q | frontier <= q}`,
       `mem`, `baseline`] MATCH_MP_TAC robust_val_in_memory_decreasing_taint_transport >>
     `val_wf entry.type entry.value` by (qpat_assum `!m. mem_agree_outside tm mem m ==> _` (qspec_then `mem` mp_tac) >>
        (impl_tac >- simp[mem_agree_outside_def]) >> strip_tac >>
        drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf)) >>
     simp[val_footprint_le] >> rpt conj_tac
     >- (irule mem_bytes_at_pointwise >> rpt strip_tac >>
         `addr < frontier` by decide_tac >>
         qpat_assum `!q. mem_bytes_at q 1 baseline = _`
           (qspec_then `addr` (mp_tac o Q.AP_TERM `EL 0`)) >>
         simp[EL_mem_bytes_at])
     >- (rpt strip_tac >> gvs[] >> decide_tac)) >>
  rpt strip_tac >> irule memory_place_replace_robust >>
  goal_assum (drule_at (Pat `replace_memory_entry _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `mem_path_offset _ _ = _`)) >>
  qexistsl_tac [`baseline`, `mem'`, `tm UNION {q | frontier <= q}`, `tm'`] >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `q < frontier` >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `q < frontier` >> gvs[] >> metis_tac[])
QED

Theorem body_extend_memory_place_store_post:
  (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
            vs_prev_bb := s.vs_prev_bb; vs_current_bb := s.vs_current_bb;
            vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH t.vs_memory /\
  (!a n. a+n <= s.vs_alloca_next /\
    (a+n <= w2n dw \/ w2n dw+type_memory_size dtv <= a) ==>
    mem_bytes_at a n t.vs_memory = mem_bytes_at a n s.vs_memory) /\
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
  (!i. i < s.vs_alloca_next /\ ~(w2n dw <= i /\ i < w2n dw + type_memory_size dtv) ==>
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
  strip_tac >>
  drule_all_then strip_assume_tac memory_place_live_region >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `!name a n. local_region cenv ee.scopes s name a n ==>
     a+n <= s.vs_alloca_next` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC dynamic_local_region_bound) >>
  `alloca_next_valid s` by fs[alloca_inv_def] >>
  `lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `val_in_memory dtv v (w2n dw) t.vs_memory` by
    (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  rpt conj_tac
  >- suspend "state"
  >- suspend "ghost"
  >- suspend "alloca"
  >- (rpt strip_tac >>
      `off+sz <= b \/ b+len <= off` by metis_tac[] >>
      `off+sz <= s.vs_alloca_next` by metis_tac[alloca_next_valid_def] >>
      `i < s.vs_alloca_next /\ ~(w2n dw <= i /\ i < w2n dw+type_memory_size dtv)`
        by decide_tac >>
      metis_tac[])
QED

Resume body_extend_memory_place_store_post[state]:
  `cenv.ce_is_ctor ==> !src nm tv iv off.
    (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
    FLOOKUP cenv.ce_module_vars (src,nm) = SOME (ImmutableLoc off) /\
    FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) nm = SOME (tv,iv) ==>
    mem_bytes_at off (type_memory_size tv) t.vs_memory =
    mem_bytes_at off (type_memory_size tv) s.vs_memory` by
    (strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `off+type_memory_size tv <= w2n dw \/ w2n dw+type_memory_size dtv <= off` by
       (irule immutable_local_slice_disjoint >>
        goal_assum (drule_at (Pat `local_region _ _ _ _ _ _`)) >>
        goal_assum (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)) >>
        simp[] >> metis_tac[]) >>
     `off+type_memory_size tv <= s.vs_alloca_next` by
       (`immutable_alloca_sep func (cenv with ce_module := src) cx ee s` by
          (irule stmt_state_rel_immutable_alloca_sep_source >> metis_tac[]) >>
        qpat_assum `immutable_alloca_sep _ _ _ _ _`
          (fn sep => qpat_assum `cenv.ce_is_ctor`
             (qspecl_then [`nm`, `tv`, `iv`, `off`] mp_tac o
              MATCH_MP (CONJUNCT2 (SIMP_RULE (srw_ss()) [immutable_alloca_sep_def] sep)))) >>
        simp[]) >>
     metis_tac[]) >>
  irule memory_place_write_typed_stmt_state >>
  goal_assum (drule_at (Pat `write_place _ _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `place_ptr_rel _ _ _ _ _ _ _`)) >>
  qexistsl_tac [`dtv`, `s`, `sa`] >> simp[] >>
  conj_tac
  >- (map_every qx_gen_tac [`local_name`, `region_base`, `region_size`, `start_addr`, `byte_count`] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      `region_base+region_size <= s.vs_alloca_next` by metis_tac[] >>
      `start_addr+byte_count <= s.vs_alloca_next` by decide_tac >>
      qpat_assum `!a n. _ ==> mem_bytes_at a n t.vs_memory = _`
        (qspecl_then [`start_addr`, `byte_count`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Resume body_extend_memory_place_store_post[alloca]:
  irule alloca_frame_of_mem_frame >> simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `off+sz <= s.vs_alloca_next` by metis_tac[alloca_next_valid_def] >>
      qpat_assum `!n b sz'. local_region _ _ _ _ _ _ ==> _ \/ _` drule >>
      strip_tac >>
      `off+sz <= w2n dw \/ w2n dw+type_memory_size dtv <= off` by decide_tac >>
      metis_tac[])
  >- metis_tac[write_place_scopes_dom]
  >- metis_tac[]
QED

Resume body_extend_memory_place_store_post[ghost]:
  qpat_assum `t with <|vs_vars := _; vs_memory := _; vs_prev_bb := _;
    vs_current_bb := _; vs_inst_idx := _|> = s` mp_tac >>
  simp[venom_state_component_equality] >> strip_tac >>
  `!x sz. not_fresh_at sa x ==>
    (ptr_covers Gf tf x t sz <=> ptr_covers G tn x s sz)` by
    (rpt strip_tac >>
     `lookup_var x t = lookup_var x s` by metis_tac[] >>
     simp[ptr_covers_def] >> metis_tac[]) >>
  fs[ghost_inv_at_def] >>
  conj_tac >- suspend "locals" >>
  conj_tac
  >- (Cases_on `d` >> simp[return_buf_ptr_def] >>
      PairCases_on `x` >> fs[return_buf_ptr_def] >> metis_tac[]) >>
  conj_tac >- gvs[stor_taint_ok_at_def] >>
  conj_tac
  >- (rpt strip_tac >>
      `mem_bytes_at 0 lo t.vs_memory = mem_bytes_at 0 lo s.vs_memory` by
        (simp[] >> metis_tac[ADD_CLAUSES]) >>
      `i < s.vs_alloca_next /\ ~(w2n dw <= i /\ i < w2n dw+type_memory_size dtv)`
        by decide_tac >>
      `i IN tn.t_mem` by
        (qpat_assum `!q. q < s.vs_alloca_next /\ _ ==> (q IN tf.t_mem <=> _)`
           (qspec_then `i` mp_tac) >> gvs[ADD_COMM]) >>
      qpat_assum `!q. q < lo /\ q IN tn.t_mem ==> _` (qspec_then `i` mp_tac) >>
      simp[]) >>
  conj_tac >- (fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  gvs[allocas_from_def] >> metis_tac[]
QED

Resume body_extend_memory_place_store_post[locals]:
  Cases_on `p` >> gvs[place_ptr_rel_def, slot_loc_def, COND_RAND, COND_RATOR] >>
  drule write_memory_place_entry_update >> strip_tac >>
  rename1 `lookup_scopes id ee.scopes = SOME entry` >>
  gvs[] >>
  rename1 `lookup_var _ s = SOME root_word` >>
  `w2n root_word + sz <= s.vs_alloca_next /\ type_memory_size entry.type <= sz` by
    (fs[local_ptrs_rel_def] >>
     qpat_x_assum `!name entry p sz. _` (drule_all_then strip_assume_tac) >> gvs[]) >>
  `s.vs_alloca_next < dimword (:256)` by
    metis_tac[stmt_state_rel_alloca_room, alloca_room_next_lt] >>
  drule exprSimPropsTheory.mem_path_offset_sound >> strip_tac >>
  `w2n root_word + k < dimword (:256) /\ k < dimword (:256)` by decide_tac >>
  `w2n (root_word + n2w k) = w2n root_word + k` by
    (`w2n (root_word + n2w k) = w2n root_word + w2n ((n2w k):bytes32)` suffices_by simp[] >>
     irule w2n_add_2 >> simp[] >> decide_tac) >>
  gvs[] >>
  `value_has_type entry.type entry.value` by
    (irule lookup_scopes_state_well_typed_value_has_type >>
     qexistsl_tac [`id`, `ee`] >> simp[]) >>
  `!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
    val_in_memory entry'.type entry'.value (w2n root_word) mem` by
    (rpt strip_tac >> irule bounded_memory_place_replace_robust >>
     goal_assum (drule_at (Pat `replace_memory_entry _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `mem_path_offset _ _ = _`)) >>
     qexistsl_tac [`s.vs_alloca_next`, `s.vs_memory`, `t.vs_memory`, `tn.t_mem`, `tf.t_mem`] >>
     rpt conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!name entry p sz. _ ==> ptr_covers G tn p s sz /\ _`
           (qspecl_then [`id`, `entry`, `p`, `sz`] mp_tac) >> simp[])
     >- (ONCE_REWRITE_TAC[ADD_COMM] >> first_assum ACCEPT_TAC)
     >- (rpt strip_tac
         >- (sym_tac >>
             qpat_assum `!a n. _ ==> mem_bytes_at a n t.vs_memory = _`
               (qspecl_then [`q`, `1`] irule) >> decide_tac) >>
         qpat_assum `!i. i < s.vs_alloca_next /\ _ ==> (i IN tf.t_mem <=> _)`
           (qspec_then `q` mp_tac) >>
         impl_tac >- decide_tac >> simp[])
     >- decide_tac >>
     first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`other_name`, `other`, `xp`, `cap`] >> strip_tac >>
  `not_fresh_at sa xp` by metis_tac[local_ptrs_reserved_def] >>
  `lookup_var xp t = lookup_var xp s` by metis_tac[] >>
  Cases_on `other_name = id`
  >- (gvs[] >> metis_tac[]) >>
  `lookup_scopes other_name ee.scopes = SOME other` by metis_tac[] >>
  `ptr_covers G tn xp s cap /\
   (!w mem. lookup_var xp s = SOME w /\ mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory other.type other.value (w2n w) mem)` by metis_tac[] >>
  simp[] >> rpt strip_tac >>
  fs[local_ptrs_rel_def] >>
  qpat_x_assum `!name entry p sz. _ ==> ?w. _`
    (qspecl_then [`other_name`, `other`, `xp`, `cap`] mp_tac) >> simp[] >> strip_tac >>
  `val_footprint other.type other.value <= cap` by
    metis_tac[exprSimPropsTheory.val_footprint_le, LESS_EQ_TRANS] >>
  `regions_disjoint (w2n w) cap (w2n root_word) sz` by
    (first_x_assum irule >> qexistsl_tac [`other_name`, `id`] >>
     simp[local_region_def]) >>
  qspecl_then [`other.type`, `other.value`, `w2n w`, `w2n w`, `cap`, `tn.t_mem`,
    `tf.t_mem`, `s.vs_memory`, `t.vs_memory`]
    mp_tac robust_val_in_memory_decreasing_taint_transport >>
  impl_tac
  >- (qpat_assum `regions_disjoint (w2n w) cap (w2n root_word) sz`
        (assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.regions_disjoint_def]) >>
      rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `!a n. _ ==> mem_bytes_at a n t.vs_memory = _`
            (qspecl_then [`w2n w`, `cap`] irule) >> decide_tac)
      >- (rpt strip_tac >>
          qpat_assum `!i. i < s.vs_alloca_next /\ _ ==> (i IN tf.t_mem <=> _)`
            (qspec_then `w2n w+i` mp_tac) >>
          impl_tac >- decide_tac >> simp[])
      >- (rpt strip_tac >> metis_tac[])) >>
  disch_then (qspec_then `mem` MATCH_MP_TAC) >>
  first_assum ACCEPT_TAC
QED
Finalise body_extend_memory_place_store_post
