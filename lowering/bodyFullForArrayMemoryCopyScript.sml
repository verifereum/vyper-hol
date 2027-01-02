(* Typed copy of the current non-slot memory iterator child, at the
   address cursor. Capture ownership and live place readback are distinct. *)
Theory bodyFullForArrayMemoryCopy
Ancestors
  valueInfMemory[qualified]
  memoryValueTyping[qualified]
  bodyFullForMemoryElementDispatch bodyFullForArray bodyInvCodeProps
  bodyFullForArrayItemReserved[qualified] forArrayIteratorSource
  exprSimHypsDefs[qualified] exprLoweringProps exprSimProps stateRelProj
  exprSimLayoutTransport stmtSimForArray bodyDynArraySource vyperTypeValues
  loweringPosts loweringStateRelDefs localPtrsProps bodyPtrDefs
  stmtSimDefs localValueStoreProps typedMemoryCopy venomMemDefs
  fragGasOriginPtr ptrDiscipline context stmtLowering compileEnv
  valueEncoding valueEncodingDefs abiDecodeStaticProps
  vyperInterpreter vyperTyping vyperValueOperation vyperValue vyperState
  vyperTypeArgFits vyperPlaceTyping[qualified,ignore_grammar]
  vyperTypeEnv[qualified,ignore_grammar] vyperTypeInvariants[qualified,ignore_grammar]
  wideningZeroLayout valueEncodingTyping vyperAST finite_map list words arithmetic

Theorem nonslot_child_extent[local]:
  compatible_bound bd n /\ k < n ==>
  (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * type_memory_size tv +
    type_memory_size tv <= type_memory_size (ArrayTV tv bd)
Proof
  namedCases_on `bd` ["cap", "cap"] >>
  simp[compatible_bound_def,type_memory_size_def] >> strip_tac >>
  `SUC k * type_memory_size tv <= cap * type_memory_size tv` by
    (irule LESS_MONO_MULT >> decide_tac) >>
  pop_assum (mp_tac o REWRITE_RULE [MULT_CLAUSES]) >>
  gvs[AC ADD_ASSOC ADD_COMM, LE_ADD_RCANCEL]
QED

Theorem nonslot_array_bound[local]:
  value_has_type (ArrayTV tv bd) (ArrayV av) ==>
  compatible_bound bd (LENGTH (array_elements (ArrayTV tv bd) av))
Proof
  Cases_on `bd` >> Cases_on `av` >>
  simp[value_has_type_inv,array_elements_def,compatible_bound_def]
QED

(* Normalize only the saved operand, without changing its capture anchor. *)
Theorem nonslot_owned_memory_location[local]:
  ~is_word_type ty /\
  vv_own c cx ty sa sb em (Value av) vv u /\
  ptr_vv_ok cx ty (Value av) vv em Gu tu u /\
  (!ann p. vv = LocatedValue ann p ==> p.ptr_location = LocMemory) ==>
  ?ann p. p.ptr_operand = vv_operand vv /\ p.ptr_location = LocMemory /\
    vv_own c cx ty sa sb em (Value av) (LocatedValue ann p) u /\
    ptr_vv_ok cx ty (Value av) (LocatedValue ann p) em Gu tu u
Proof
  Cases_on `vv` >> strip_tac
  >- (rename1 `StackValue ann op` >> qexistsl [`ann`,`mk_ptr op LocMemory`] >>
      fs[mk_ptr_def,vv_operand_def,vv_own_def,expr_val_own_def,ptr_vv_ok_def,
         ptr_val_ok_def,read_result_def,vyperStateTheory.return_def] >> metis_tac[]) >>
  rename1 `LocatedValue ann p` >> qexistsl [`ann`,`p`] >> simp[vv_operand_def]
QED

Theorem nonslot_memory_capture_pointer[local]:
  ~is_word_type ty /\ (vv_location vv = NONE \/ vv_location vv = SOME LocMemory) /\
  read_result cx rv em = (INL v,em) /\ ptr_vv_ok cx ty rv vv em Gu tu u ==>
  ptr_mem_ok cx ty v (vv_operand vv) Gu tu u
Proof
  Cases_on `vv` >> simp[vv_operand_def,vv_location_def,ptr_vv_ok_def,ptr_val_ok_def] >>
  strip_tac >> gvs[]
QED

(* Use the source pointer's full array extent, not the footprint of a
   potentially shorter dynamic child. A zero-byte copy needs no cover. *)
Theorem nonslot_memory_child_cover[local]:
  ptr_mem_ok cx ty (ArrayV av) op Gu tu u /\
  evaluate_type (get_tenv cx) ty = SOME (ArrayTV tv bd) /\
  eval_operand op u = SOME bw /\
  off + type_memory_size tv <= type_memory_size (ArrayTV tv bd) /\
  0 < type_memory_size tv /\ w2n sw = w2n bw + off /\
  lookup_var out s = SOME sw /\ op_taint tn (Var out) = {} /\
  op_prov G (Var out) = op_prov Gu op ==>
  ptr_covers G tn out s (type_memory_size tv)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ptr_mem_ok _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [ptr_mem_ok_def]) >>
  disch_then (qspecl_then [`ArrayTV tv bd`,`bw`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o cj 2) >>
  simp[val_footprint_def,val_store_size_def] >>
  disch_then (qx_choosel_then [`x`,`b`,`len`] strip_assume_tac) >>
  simp[ptr_covers_def] >> qexistsl [`b`,`len`] >>
  fs[op_prov_def] >> decide_tac
QED

Theorem nonslot_owned_alloca_extent[local]:
  alloca_inv s /\ FLOOKUP s.vs_allocas aidItem = SOME (dst,capacity) /\
  sb.cs_next_id <= aidItem /\
  (sz = 0 \/ ?aid b len. FLOOKUP s.vs_allocas aid = SOME (b,len) /\
     aid < sb.cs_next_id /\ b <= src /\ src + sz <= b + len) ==>
  sz = 0 \/ src + sz <= s.vs_alloca_next /\
    (src + sz <= dst \/ dst + capacity <= src)
Proof
  strip_tac >> simp[] >>
  `b + len <= s.vs_alloca_next` by metis_tac[allocaSiteResourceTheory.alloca_site_registered_below] >>
  `aid <> aidItem` by decide_tac >>
  `b + len <= dst \/ dst + capacity <= b` by
    (qpat_x_assum `alloca_inv s` (mp_tac o cj 1 o REWRITE_RULE [alloca_inv_def]) >>
     rewrite_tac[allocas_non_overlapping_def] >>
     disch_then (qspecl_then [`aid`,`aidItem`,`b`,`len`,`dst`,`capacity`] mp_tac) >> simp[]) >>
  decide_tac
QED

Theorem nonslot_owned_memory_child[local]:
  evaluate_type (get_tenv cx) (ArrayT ty bd) = SOME (ArrayTV tv bd) /\
  value_has_type (ArrayTV tv bd) (ArrayV av) /\
  vs = MAP Value (array_elements (ArrayTV tv bd) av) /\ k < LENGTH vs /\
  vv_own c cx (ArrayT ty bd) sa sb em (Value (ArrayV av)) vv u /\
  ptr_vv_ok cx (ArrayT ty bd) (Value (ArrayV av)) vv em Gu tu u /\
  (!ann p. vv = LocatedValue ann p ==> p.ptr_location = LocMemory) /\
  eval_operand (vv_operand vv) u = SOME bw /\
  eval_operand (vv_operand vv) s = SOME bw /\
  alloca_frame c em sb u c es s /\
  (!aid r. FLOOKUP u.vs_allocas aid = SOME r ==> FLOOKUP s.vs_allocas aid = SOME r) /\
  (!aid b len i. FLOOKUP u.vs_allocas aid = SOME (b,len) /\
    aid < sb.cs_next_id /\
    (!n lb lsz. local_region c em.scopes u n lb lsz ==> b + len <= lb \/ lb + lsz <= b) /\
    b <= i /\ i < b + len /\ i IN tn.t_mem ==> i IN tu.t_mem) /\
  alloca_inv s /\ sb.cs_next_id <= aidItem /\
  FLOOKUP s.vs_allocas aidItem = SOME (dst,capacity) ==>
  (type_memory_size (ArrayTV tv bd) = 0 \/
     w2n bw + type_memory_size (ArrayTV tv bd) <= s.vs_alloca_next /\
     (w2n bw + type_memory_size (ArrayTV tv bd) <= dst \/ dst + capacity <= w2n bw)) /\
  ?v. EL k vs = Value v /\ value_has_type tv v /\ val_wf tv v /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
        val_in_memory tv v
          (w2n bw + (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * type_memory_size tv) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_word_type (ArrayT ty bd)` by simp[is_word_type_def] >>
  drule_all nonslot_owned_memory_location >>
  disch_then (qx_choosel_then [`ann`,`p`] strip_assume_tac) >>
  `array_iterator_results cx (ArrayT ty bd) (Value (ArrayV av)) em = (INL vs,em)` by
    simp[array_iterator_results_def,vyperStateTheory.bind_def,read_result_def,
         extract_elements_def,vyperStateTheory.lift_option_type_def,vyperStateTheory.return_def] >>
  `eval_operand p.ptr_operand s = eval_operand p.ptr_operand u` by simp[] >>
  qpat_assum `vv_own _ _ _ _ _ _ _ (LocatedValue _ _) _`
    (mp_then (Pat `vv_own _ _ _ _ _ _ _ _ _`) mp_tac for_owned_array_current_child) >>
  disch_then (drule_at (Pat `array_iterator_results _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `alloca_frame _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `ptr_vv_ok _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (qspecl_then [`tn`,`k`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`w`,`v`] (map_every assume_tac o CONJUNCTS)) >>
  `w = bw` by
    (qpat_assum `eval_operand p.ptr_operand s = SOME w` mp_tac >>
     qpat_assum `p.ptr_operand = vv_operand vv` SUBST1_TAC >> simp[]) >>
  qpat_x_assum `w = bw` SUBST_ALL_TAC >>
  conj_tac >-
    (irule nonslot_owned_alloca_extent >> simp[] >> qexistsl [`aidItem`,`sb`] >>
     simp[] >> qpat_x_assum `val_footprint _ _ = 0 \/ _` mp_tac >>
     simp[val_footprint_def] >> metis_tac[]) >>
  qexists_tac `v` >> simp[]
QED

(* The path observation survives a round even if a different child of the
   same root changed. Do not equate the old and current root values. *)
Theorem nonslot_place_path_observation[local]:
  runtime_place_typed cx em (MemoryPlace name path) tv /\
  (?entry. lookup_scopes name em.scopes = SOME entry /\
    evaluate_subscripts entry.type entry.value path = INL v) /\
  OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
    (lookup_scopes name es.scopes) =
  OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
    (lookup_scopes name em.scopes) ==>
  ?entry. lookup_scopes name es.scopes = SOME entry /\
    subscripts_type entry.type path = SOME tv /\
    evaluate_subscripts entry.type entry.value path = INL v
Proof
  simp[vyperPlaceTypingTheory.runtime_place_typed_memory] >>
  Cases_on `lookup_scopes name es.scopes` >>
  Cases_on `lookup_scopes name em.scopes` >> simp[] >> metis_tac[]
QED

Theorem nonslot_place_root_type[local]:
  expr_sim_inv_mods mods c cx env es /\ lookup_scopes name es.scopes = SOME entry /\
  c.ce_var_type name = SOME ty ==>
  evaluate_type (get_tenv cx) ty = SOME entry.type /\
  value_has_type entry.type entry.value /\ well_formed_type_value entry.type
Proof
  simp[exprSimHypsDefsTheory.expr_sim_inv_mods_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `env_consistent _ _ _`
    (strip_assume_tac o REWRITE_RULE [vyperTypeInvariantsTheory.env_consistent_def,
                                     vyperTypeInvariantsTheory.env_scopes_consistent_def]) >>
  `IS_SOME (FLOOKUP env.var_types name)` by
    (qpat_assum `!id ent. lookup_scopes id es.scopes = SOME ent ==> IS_SOME _`
       drule >> simp[]) >>
  Cases_on `FLOOKUP env.var_types name` >> gvs[] >>
  `evaluate_type (get_tenv cx) ty = SOME entry.type` by
    (rename1 `FLOOKUP env.var_types name = SOME et` >>
     `c.ce_var_type name = SOME et` by
       (qpat_assum `!id t. FLOOKUP env.var_types id = SOME t ==> c.ce_var_type id = SOME t`
          drule >> simp[]) >>
     `et = ty` by
       (qpat_assum `c.ce_var_type name = SOME ty` mp_tac >>
        qpat_assum `c.ce_var_type name = SOME et` (fn th => simp[NoAsms,th])) >>
     qpat_assum `!id t ent. FLOOKUP env.var_types id = SOME t /\ lookup_scopes id _ = SOME ent ==> _`
       (qspecl_then [`name`,`et`,`entry`] mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> fs[]) >>
  simp[] >>
  qpat_x_assum `state_well_typed es`
    (assume_tac o cj 1 o REWRITE_RULE [vyperTypeInvariantsTheory.state_well_typed_def]) >>
  drule_all vyperTypeEnvTheory.scope_well_typed_lookup_scopes >> simp[]
QED

Theorem nonslot_place_saved_operand[local]:
  vv_post H ctx func c cx e es0 sa sb s0 em (PlaceR (MemoryPlace name path)) vv u /\
  ~is_word_type (post_value_type c e) ==>
  ?root room rw ty tv delta pathTV.
    FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) room) /\
    lookup_var root u = SOME rw /\ c.ce_var_type name = SOME ty /\
    evaluate_type (get_tenv cx) ty = SOME tv /\
    mem_path_offset tv path = SOME (delta,pathTV) /\
    eval_operand (vv_operand vv) u = SOME (rw + n2w delta)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  Cases_on `vv` >> fs[vv_at_def,vv_place_ptr_def,vv_operand_def]
QED

Theorem nonslot_place_alloca_extent[local]:
  alloca_inv s /\ fn_inst_ids_distinct func /\ local_ptrs_rel func c es.scopes s /\
  (?inst. MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
  not_local_ptr c es.scopes xd /\ FLOOKUP s.vs_allocas aidItem = SOME (dst,capacity) /\
  lookup_scopes name es.scopes = SOME entry /\
  FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) room) /\
  lookup_var root s = SOME rw ==>
  w2n rw + room <= s.vs_alloca_next /\ type_memory_size entry.type <= room /\
  (w2n rw + room <= dst \/ dst + capacity <= w2n rw)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `w2n rw + room <= s.vs_alloca_next /\ type_memory_size entry.type <= room` by
    (qpat_assum `local_ptrs_rel _ _ _ _`
       (mp_tac o cj 1 o REWRITE_RULE [local_ptrs_rel_def]) >>
     disch_then (qspecl_then [`name`,`entry`,`root`,`room`] mp_tac) >> simp[]) >>
  simp[] >>
  `local_region c es.scopes s name (w2n rw) room` by
    (simp[local_region_def] >> metis_tac[]) >>
  qpat_x_assum `?inst. _` (qx_choose_then `inst` strip_assume_tac) >>
  `loweringStateRelDefs$regions_disjoint dst capacity (w2n rw) room` by
    (irule local_ptrs_rel_alloca_disjoint >> qexistsl [`c`,`func`,`inst`,`name`,`xd`,`es.scopes`,`s`] >>
     simp[]) >>
  pop_assum mp_tac >> simp[loweringStateRelDefsTheory.regions_disjoint_def,DISJ_COMM]
QED

Theorem nonslot_live_place_memory_child[local]:
  vv_post H ctx func c cx e es0 sa sb s0 em (PlaceR (MemoryPlace name path)) vv u /\
  ~is_word_type (post_value_type c e) /\ expr_sim_inv_mods mods c cx env es /\
  runtime_place_typed cx em (MemoryPlace name path) (ArrayTV tv bd) /\
  (?entry. lookup_scopes name em.scopes = SOME entry /\
    evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
  OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
    (lookup_scopes name es.scopes) =
  OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
    (lookup_scopes name em.scopes) /\
  vs = MAP Value (array_elements (ArrayTV tv bd) av) /\ k < LENGTH vs /\
  eval_operand (vv_operand vv) u = SOME bw /\
  (!root room rw. FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) room) /\
    lookup_var root u = SOME rw ==> lookup_var root s = SOME rw) /\
  ghost_inv_at D lo d c cx es G tn s /\ stmt_state_rel H ctx func c cx es s /\
  s.vs_alloca_next < dimword(:256) /\ fn_inst_ids_distinct func /\
  (?inst. MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
  not_local_ptr c es.scopes xd /\ FLOOKUP s.vs_allocas aidItem = SOME (dst,capacity) ==>
  compatible_bound bd (LENGTH vs) /\
  w2n bw + type_memory_size (ArrayTV tv bd) <= s.vs_alloca_next /\
  (w2n bw + type_memory_size (ArrayTV tv bd) <= dst \/ dst + capacity <= w2n bw) /\
  ?v. EL k vs = Value v /\ value_has_type tv v /\ val_wf tv v /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
        val_in_memory tv v
          (w2n bw + (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * type_memory_size tv) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all nonslot_place_saved_operand >>
  disch_then (qx_choosel_then [`root`,`room`,`rw`,`rootTy`,`rootTV`,`delta`,`pathTV`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all nonslot_place_path_observation >> disch_then (qx_choose_then `entry` strip_assume_tac) >>
  drule_all nonslot_place_root_type >> strip_tac >>
  `rootTV = entry.type` by
    (qpat_assum `evaluate_type _ rootTy = SOME rootTV` mp_tac >>
     qpat_assum `evaluate_type _ rootTy = SOME entry.type` (fn th => simp[NoAsms,th])) >>
  qpat_x_assum `rootTV = entry.type` SUBST_ALL_TAC >>
  `pathTV = ArrayTV tv bd` by
    (drule_then (mp_tac o cj 1) mem_path_offset_sound >> simp[]) >>
  qpat_x_assum `pathTV = ArrayTV tv bd` SUBST_ALL_TAC >>
  `lookup_var root s = SOME rw` by
    (qpat_assum `!r n w. FLOOKUP _ _ = SOME _ /\ lookup_var r u = _ ==> _`
       (qspecl_then [`root`,`room`,`rw`] mp_tac) >> simp[]) >>
  qabbrev_tac `xs = array_elements (ArrayTV tv bd) av` >>
  `k < LENGTH xs` by
    (qpat_assum `k < LENGTH vs` mp_tac >> qpat_assum `vs = MAP Value xs` SUBST1_TAC >> simp[]) >>
  qpat_assum `mem_path_offset _ _ = SOME _`
    (mp_then (Pat `mem_path_offset _ _ = SOME _`) mp_tac for_local_place_array_current_child) >>
  disch_then (drule_at (Pat `ghost_inv_at _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `FLOOKUP _ _ = SOME (PtrVar _ _)`)) >>
  disch_then (drule_at (Pat `lookup_scopes _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `_ < LENGTH _`)) >>
  disch_then (qspecl_then [`rw`,`av`] mp_tac) >>
  impl_tac >- simp[Abbr `xs`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  drule_all nonslot_place_alloca_extent >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "bounds"
QED

Resume nonslot_live_place_memory_child[bounds]:
  `bw = rw + n2w delta` by
    (qpat_assum `eval_operand (vv_operand vv) u = SOME (rw + n2w delta)` mp_tac >>
     qpat_assum `eval_operand (vv_operand vv) u = SOME bw` (fn th => simp[NoAsms,th])) >>
  `w2n bw = w2n rw + delta` by
    (qpat_x_assum `bw = rw + n2w delta` SUBST1_TAC >>
     irule abiDecodeStaticPropsTheory.w2n_add_n2w_lt >> decide_tac) >>
  simp[] >>
  `w2n rw + delta + type_memory_size (ArrayTV tv bd) <= s.vs_alloca_next` by decide_tac >>
  `(w2n rw + delta + type_memory_size (ArrayTV tv bd) <= dst \/ dst + capacity <= w2n rw + delta)` by
    decide_tac >>
  simp[] >> qexists_tac `EL k xs` >> simp[EL_MAP] >>
  gvs[AC ADD_ASSOC ADD_COMM]
QED

Finalise nonslot_live_place_memory_child[local]

Theorem nonslot_array_element_typed[local]:
  value_has_type (ArrayTV tv bd) (ArrayV av) /\
  well_formed_type_value (ArrayTV tv bd) /\
  k < LENGTH (array_elements (ArrayTV tv bd) av) ==>
  value_has_type tv (EL k (array_elements (ArrayTV tv bd) av)) /\
  (value_no_inf tv (EL k (array_elements (ArrayTV tv bd) av)) ==>
   val_wf tv (EL k (array_elements (ArrayTV tv bd) av)))
Proof
  Cases_on `bd` >> Cases_on `av` >>
  simp[value_has_type_inv] >> strip_tac
  >- (irule fixed_array_elements_typed >> fs[array_elements_def, value_has_type_inv]) >>
  gvs[array_elements_def] >>
  irule dynarray_elements_typed >> fs[value_has_type_inv] >>
  qexists_tac `n` >> simp[]
QED

Theorem nonslot_widened_memory_child[local]:
  vv_widened_local c cx e (post_value_type c e) em (ArrayV av) vv u /\
  expr_writes_ok (λ_. F) e /\
  evaluate_type (get_tenv cx) (post_value_type c e) = SOME (ArrayTV tv bd) /\
  value_has_type (ArrayTV tv bd) (ArrayV av) /\
  expr_sim_inv_mods mods c cx env es /\
  (!name path. for_array_local_path e (Value (ArrayV av)) em name path ==>
    OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
      (lookup_scopes name es.scopes) =
    OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
      (lookup_scopes name em.scopes)) /\
  vs = MAP Value (array_elements (ArrayTV tv bd) av) /\ k < LENGTH vs /\
  eval_operand (vv_operand vv) u = SOME bw /\
  (!name root room rw. FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) room) /\
    lookup_var root u = SOME rw ==> lookup_var root s = SOME rw) /\
  ghost_inv_at D lo d c cx es G tn s /\ stmt_state_rel H ctx func c cx es s /\
  fn_inst_ids_distinct func /\
  (?inst. MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
  not_local_ptr c es.scopes xd /\ FLOOKUP s.vs_allocas aidItem = SOME (dst,capacity) ==>
  compatible_bound bd (LENGTH vs) /\
  w2n bw + type_memory_size (ArrayTV tv bd) <= s.vs_alloca_next /\
  (w2n bw + type_memory_size (ArrayTV tv bd) <= dst \/ dst + capacity <= w2n bw) /\
  ?v. EL k vs = Value v /\ value_has_type tv v /\ val_wf tv v /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
        val_in_memory tv v
          (w2n bw + (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * type_memory_size tv) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all for_array_widened_local_path >>
  disch_then (qx_choosel_then [`name`,`path`,`captured`,`root`,`room`,`rw`,`delta`,`src`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!name path. for_array_local_path _ _ _ _ _ ==> _`
    (drule_then assume_tac) >>
  `?entry. lookup_scopes name es.scopes = SOME entry /\
    entry.type = captured.type /\ evaluate_subscripts entry.type entry.value path = INL (ArrayV av)` by
    (Cases_on `lookup_scopes name es.scopes` >> gvs[]) >>
  `?ty. c.ce_var_type name = SOME ty` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [exprSimHypsDefsTheory.expr_sim_inv_mods_def]) >>
     qpat_assum `env_consistent _ _ _`
       (strip_assume_tac o REWRITE_RULE [vyperTypeInvariantsTheory.env_consistent_def,
                                       vyperTypeInvariantsTheory.env_scopes_consistent_def]) >>
     `IS_SOME (FLOOKUP env.var_types name)` by
       (qpat_assum `!id ent. lookup_scopes id es.scopes = SOME ent ==> IS_SOME _`
          (drule_then ACCEPT_TAC)) >>
     Cases_on `FLOOKUP env.var_types name` >> gvs[] >> metis_tac[]) >>
  drule_all nonslot_place_root_type >> strip_tac >>
  `lookup_var root s = SOME rw` by metis_tac[] >>
  `mem_path_offset entry.type path = SOME (delta,ArrayTV src bd)` by simp[] >>
  qabbrev_tac `xs = array_elements (ArrayTV tv bd) av` >>
  `xs = array_elements (ArrayTV src bd) av` by
    simp[Abbr `xs`, array_elements_same_evaluated_layout, EQ_SYM_EQ] >>
  `k < LENGTH xs` by
    (qpat_assum `k < LENGTH vs` mp_tac >>
     qpat_assum `vs = MAP Value xs` (fn th => simp[NoAsms, th, listTheory.LENGTH_MAP])) >>
  drule_all for_local_place_array_current_child >> strip_tac >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  drule_all nonslot_place_alloca_extent >> strip_tac >>
  `type_memory_size src = type_memory_size tv /\
    type_memory_size (ArrayTV src bd) = type_memory_size (ArrayTV tv bd)` by
    metis_tac[evaluated_memory_layout_size, evaluated_memory_layout_def] >>
  `w2n bw + type_memory_size (ArrayTV tv bd) <= s.vs_alloca_next` by decide_tac >>
  `w2n bw + type_memory_size (ArrayTV tv bd) <= dst \/ dst + capacity <= w2n bw` by decide_tac >>
  `compatible_bound bd (LENGTH vs)` by
    (qpat_assum `vs = MAP Value xs` (fn th => simp[NoAsms, th, listTheory.LENGTH_MAP]) >>
     first_assum ACCEPT_TAC) >>
  `?v. EL k vs = Value v /\ value_has_type tv v /\ val_wf tv v /\
     (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory tv v
         (w2n bw + (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * type_memory_size tv) m)` by
    (qexists_tac `EL k xs` >>
     conj_tac >-
       (qpat_assum `vs = MAP Value xs` (fn th => simp[NoAsms, th]) >>
        simp[EL_MAP]) >>
     `value_has_type tv (EL k xs) /\ (value_no_inf tv (EL k xs) ==> val_wf tv (EL k xs))` by
       (qunabbrev_tac `xs` >> irule nonslot_array_element_typed >>
        simp[] >> metis_tac[evaluate_type_well_formed_type_value]) >>
     `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory tv (EL k xs)
         (w2n bw + (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * type_memory_size tv) m` by
       (rpt strip_tac >>
         irule val_in_memory_same_evaluated_layout >>
         conj_tac >-
           (qpat_assum `value_has_type tv (EL k xs)` mp_tac >> simp[NoAsms] >>
            qpat_assum `xs = array_elements (ArrayTV src bd) av` SUBST_ALL_TAC >>
            simp[]) >>
         qexists_tac `src` >> rpt conj_tac
         >- first_assum ACCEPT_TAC
         >- (qpat_assum `xs = array_elements (ArrayTV src bd) av` (SUBST1_TAC o SYM) >>
             first_assum ACCEPT_TAC) >>
         qpat_assum `xs = array_elements (ArrayTV src bd) av` (SUBST1_TAC o SYM) >>
         qpat_assum `type_memory_size src = type_memory_size tv` (SUBST1_TAC o SYM) >>
         qpat_assum `!mem. mem_agree_outside _ _ mem ==> val_in_memory src _ _ mem`
           (drule_then mp_tac) >>
         qpat_assum `w2n bw = _` SUBST1_TAC >>
         simp[NoAsms, AC ADD_ASSOC ADD_COMM]) >>
     conj_tac >- first_assum ACCEPT_TAC >> reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!m. mem_agree_outside _ _ m ==> val_in_memory tv (EL k xs) _ m`
       (qspec_then `s.vs_memory` mp_tac) >>
     (impl_tac >- simp[mem_agree_outside_def]) >> strip_tac >>
     drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf)) >>
  (qpat_assum `compatible_bound bd (LENGTH vs)` (fn th => REWRITE_TAC[th])) >>
  (qpat_assum `w2n bw + type_memory_size (ArrayTV tv bd) <= s.vs_alloca_next`
    (fn th => REWRITE_TAC[th])) >>
  (conj_tac >- asm_rewrite_tac[] >>
   qexists_tac `v` >> asm_rewrite_tac[])
QED

(* With explicit stride and type equalities, the actual code is SameTy.
   Source certification uses one reached state's relation and ghosts;
   the execution witnesses below are independent of all dead masks. *)
Theorem for_nonslot_array_memory_copy_reached:
  compile_iter_elem_copy c (Var out) (Var xd) stride LocMemory F fty sty
    saCopy = ((),sbCopy) /\
  type_widens_to (get_tenv cx) sty fty /\ stride = type_memory_size stv /\
  capacity = type_memory_size dtv /\
  post_value_type c e = ArrayT sty bd /\
  evaluate_type (get_tenv cx) (ArrayT sty bd) = SOME (ArrayTV stv bd) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) fty = SOME dtv /\
  type_memory_bytes c fty = type_memory_size dtv /\
  contract_inv mods exps ctx c cx /\ expr_sim_inv_mods mods c cx env es /\
  read_result cx rv em = (INL (ArrayV av),em) /\
  (rv = Value (ArrayV av) ==> value_has_type (ArrayTV stv bd) (ArrayV av)) /\
  vs = MAP Value (array_elements (ArrayTV stv bd) av) /\ k < LENGTH vs /\
  ptr_vv_ok cx (post_value_type c e) rv vv em Gu tu u /\
  (rv = Value (ArrayV av) ==>
    (vv_own c cx (post_value_type c e) sa0 sbExpr em rv vv u \/
     expr_writes_ok (λ_. F) e /\
     vv_widened_local c cx e (post_value_type c e) em (ArrayV av) vv u) /\
    (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)) /\
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory) /\
  (rv = Value (ArrayV av) \/ ?name path. rv = PlaceR (MemoryPlace name path)) /\
  (!name path. for_array_local_path e rv em name path ==>
    OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
      (lookup_scopes name es.scopes) =
    OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
      (lookup_scopes name em.scopes)) /\
  (!name path. rv = PlaceR (MemoryPlace name path) ==>
    runtime_place_typed cx em (MemoryPlace name path) (ArrayTV stv bd)) /\
  (!name path. rv = PlaceR (MemoryPlace name path) ==>
    ?entry. lookup_scopes name em.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
  (!name root sz w. FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) sz) /\
    lookup_var root u = SOME w ==> lookup_var root s = SOME w) /\
  alloca_frame c em sbExpr u c es s /\
  (!aid r. FLOOKUP u.vs_allocas aid = SOME r ==> FLOOKUP s.vs_allocas aid = SOME r) /\
  (!aid b len i. FLOOKUP u.vs_allocas aid = SOME (b,len) /\
    aid < sbExpr.cs_next_id /\
    (!name lb lsz. local_region c em.scopes u name lb lsz ==>
      b + len <= lb \/ lb + lsz <= b) /\
    b <= i /\ i < b + len /\ i IN tn.t_mem ==> i IN tu.t_mem) /\
  eval_operand (vv_operand vv) u = SOME bw /\ eval_operand (vv_operand vv) s = SOME bw /\
  vv_post H ctx func c cx e es0 sa0 sbExpr s0 em rv vv u /\
  stmt_state_rel H ctx func c cx es s /\ ghost_inv_at D lo d c cx es G tn s /\
  lookup_var out sCopy = SOME
    (bw + n2w ((case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride)) /\
  op_taint tnCopy (Var out) = {} /\ op_prov GCopy (Var out) = op_prov Gu (vv_operand vv) /\
  sCopy.vs_memory = s.vs_memory /\ sCopy.vs_alloca_next = s.vs_alloca_next /\
  sCopy.vs_allocas = s.vs_allocas /\ tnCopy.t_mem = tn.t_mem /\
  lookup_scopes id es.scopes = NONE /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  local_ptrs_reserved bc sbCopy /\ cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  sbExpr.cs_next_id <= aidItem /\
  FLOOKUP sCopy.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  (?inst. MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
  not_fresh_at saCopy out /\ not_fresh_at saCopy xd /\
  lookup_var xd sCopy = SOME dw /\ ptr_covers GCopy tnCopy xd sCopy capacity /\
  fn_has_code saCopy sbCopy func /\ fn_inst_ids_distinct func /\
  allocas_from lo sCopy /\ lo <= sCopy.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp sCopy) /\
  ~sCopy.vs_halted /\ sCopy.vs_current_bb = saCopy.cs_current_bb /\
  sCopy.vs_inst_idx = LENGTH saCopy.cs_current_insts ==>
  ?v t Gf tnf.
    EL k vs = Value v /\ value_has_type dtv v /\ val_wf dtv v /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (sCopy,GCopy,tnCopy) [] (OK t,Gf,tnf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sbCopy.cs_current_bb /\
    t.vs_inst_idx = LENGTH sbCopy.cs_current_insts /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    FLOOKUP t.vs_allocas aidItem = SOME (w2n dw,capacity) /\
    lookup_var xd t = SOME dw /\ ptr_covers Gf tnf xd t capacity /\
    typed_copy_state_frame saCopy (w2n dw) capacity sCopy t /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
      (i IN tnf.t_mem <=> i IN tnCopy.t_mem)) /\
    tnf.t_stor = tnCopy.t_stor /\ tnf.t_trans = tnCopy.t_trans /\ tnf.t_imm = tnCopy.t_imm /\
    (!p. not_fresh_at saCopy p ==>
      FLOOKUP Gf p = FLOOKUP GCopy p /\ op_taint tnf (Var p) = op_taint tnCopy (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity)` by
    (qpat_assum `sCopy.vs_allocas = s.vs_allocas` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `alloca_inv s` by
    (drule_then (ACCEPT_TAC o cj 2) stmt_state_rel_local_ptrs_alloca) >>
  `s.vs_alloca_next < dimword(:256)` by
    (drule_then (irule o MATCH_MP alloca_room_next_lt) stmt_state_rel_alloca_room) >>
  `w2n dw + capacity <= s.vs_alloca_next` by metis_tac[allocaSiteResourceTheory.alloca_site_registered_below] >>
  `~is_word_type (post_value_type c e)` by simp[is_word_type_def] >>
  qabbrev_tac `off = (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride` >>
  qabbrev_tac `sz = type_memory_size (ArrayTV stv bd)` >>
  Q.SUBGOAL_THEN
    `compatible_bound bd (LENGTH vs) /\
     (sz = 0 \/ w2n bw + sz <= s.vs_alloca_next /\
       (w2n bw + sz <= w2n dw \/ w2n dw + capacity <= w2n bw)) /\
     ?v. EL k vs = Value v /\ value_has_type stv v /\ val_wf stv v /\
       !m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory stv v (w2n bw + off) m`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `v` (map_every assume_tac o CONJUNCTS))))
  >- suspend "source" >>
  suspend "dispatch"
QED

Resume for_nonslot_array_memory_copy_reached[source]:
  `not_local_ptr c es.scopes xd` by
    (drule_all_then (ACCEPT_TAC o cj 1) bodyFullForArrayItemReservedTheory.array_item_not_local) >>
  qpat_x_assum `rv = Value (ArrayV av) \/ _` DISJ_CASES_TAC
  >- (qpat_assum `rv = Value (ArrayV av) ==> (_ \/ _) /\ _`
        (drule_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac o cj 1))
      >- suspend "owned" >>
      suspend "widened") >>
  pop_assum (qx_choosel_then [`name`,`path`] SUBST_ALL_TAC) >>
  suspend "placed"
QED

Resume for_nonslot_array_memory_copy_reached[owned]:
  qpat_x_assum `rv = Value (ArrayV av)` SUBST_ALL_TAC >>
  `value_has_type (ArrayTV stv bd) (ArrayV av)` by simp[] >>
  conj_tac >- (drule nonslot_array_bound >> simp[]) >>
  `vv_own c cx (ArrayT sty bd) sa0 sbExpr em (Value (ArrayV av)) vv u /\
   ptr_vv_ok cx (ArrayT sty bd) (Value (ArrayV av)) vv em Gu tu u /\
   (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (qpat_assum `post_value_type c e = _` (SUBST1_TAC o SYM) >> simp[]) >>
  drule_all nonslot_owned_memory_child >>
  unabbrev_all_tac >> qpat_assum `stride = _` SUBST1_TAC >>
  pure_rewrite_tac[ADD_ASSOC] >> simp[NoAsms]
QED

Resume for_nonslot_array_memory_copy_reached[widened]:
  qpat_x_assum `rv = Value (ArrayV av)` SUBST_ALL_TAC >>
  `evaluate_type (get_tenv cx) (post_value_type c e) = SOME (ArrayTV stv bd)` by simp[] >>
  `value_has_type (ArrayTV stv bd) (ArrayV av)` by simp[] >>
  drule_all nonslot_widened_memory_child >>
  unabbrev_all_tac >> qpat_assum `stride = _` SUBST1_TAC >>
  pure_rewrite_tac[ADD_ASSOC] >> simp[NoAsms]
QED

Resume for_nonslot_array_memory_copy_reached[placed]:
  qpat_x_assum `!n p. for_array_local_path _ _ _ n p ==> OPTION_MAP _ _ = _`
    (assume_tac o SRULE [for_array_local_path_def] o Q.SPECL [`name`,`path`]) >>
  qpat_x_assum `!n p. PlaceR _ = PlaceR _ ==> runtime_place_typed _ _ _ _`
    (assume_tac o SRULE [] o Q.SPECL [`name`,`path`]) >>
  qpat_x_assum `!n p. PlaceR _ = PlaceR _ ==> ?en. _`
    (assume_tac o SRULE [] o Q.SPECL [`name`,`path`]) >>
  qpat_assum `!n r z w. FLOOKUP _.ce_vars n = _ /\ _ ==> _`
    (assume_tac o Q.SPEC `name`) >>
  drule_all nonslot_live_place_memory_child >>
  unabbrev_all_tac >> qpat_assum `stride = _` SUBST1_TAC >>
  pure_rewrite_tac[ADD_ASSOC] >> simp[NoAsms]
QED

Resume for_nonslot_array_memory_copy_reached[dispatch]:
  `off + stride <= sz` by
    (qpat_assum `stride = type_memory_size stv` SUBST1_TAC >>
     simp[Abbr `sz`,Abbr `off`] >>
     drule_all nonslot_child_extent >> simp[]) >>
  `w2n bw + off + stride < dimword(:256)` by
    (Cases_on `sz = 0` >- (`w2n bw < dimword(:256)` by simp[w2n_lt] >> decide_tac) >>
     qpat_assum `sz = 0 \/ _` mp_tac >> simp[] >> decide_tac) >>
  Q.SUBGOAL_THEN `stride = 0 \/ w2n bw + off + stride <= sCopy.vs_alloca_next` ASSUME_TAC
  >- (qpat_assum `sz = 0 \/ _` mp_tac >> simp[] >> decide_tac) >>
  `stride = 0 ==> capacity = 0` by
    (strip_tac >> `type_memory_size stv = 0` by fs[] >>
     `sty = fty` by drule_all_then ACCEPT_TAC type_widens_to_zero_layout >> fs[]) >>
  Q.SUBGOAL_THEN `w2n bw + off + stride <= w2n dw \/ w2n dw + capacity <= w2n bw + off` ASSUME_TAC
  >- (qpat_assum `sz = 0 \/ _` mp_tac >> decide_tac) >>
  `w2n (bw + n2w off) = w2n bw + off` by
    (irule abiDecodeStaticPropsTheory.w2n_add_n2w_lt >> decide_tac) >>
  qabbrev_tac `sw = bw + n2w off` >>
  `lookup_var out sCopy = SOME sw` by simp[Abbr `sw`,Abbr `off`] >>
  `w2n sw = w2n bw + off` by simp[Abbr `sw`] >>
  `!m. mem_agree_outside tnCopy.t_mem sCopy.vs_memory m ==>
       val_in_memory stv v (w2n sw) m` by
    (qpat_assum `sCopy.vs_memory = _` SUBST1_TAC >>
     qpat_assum `tnCopy.t_mem = _` SUBST1_TAC >>
     qpat_assum `w2n sw = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `ptr_mem_ok cx (ArrayT sty bd) (ArrayV av) (vv_operand vv) Gu tu u` by
    (drule_all nonslot_memory_capture_pointer >> simp[]) >>
  `off + type_memory_size stv <= type_memory_size (ArrayTV stv bd)` by
    (qpat_assum `off + stride <= sz` mp_tac >> simp[Abbr `sz`]) >>
  `(0 < type_memory_size stv \/ ~(fty = sty \/ tuple_memory_layout_eq fty sty)) ==>
   ptr_covers GCopy tnCopy out sCopy (type_memory_size stv)` by
    (disch_tac >>
     `0 < type_memory_size stv` by
       (Cases_on `type_memory_size stv = 0` >> simp[] >>
        drule_all_then assume_tac type_widens_to_zero_layout >> fs[]) >>
     drule_all nonslot_memory_child_cover >>
     disch_then ACCEPT_TAC) >>
  suspend "copy"
QED

Resume for_nonslot_array_memory_copy_reached[copy]:
  `value_has_type dtv v` by (drule_all type_widens_to_value_has_type >> simp[]) >>
  `val_wf dtv v` by (qpat_assum `type_widens_to _ sty fty` (DISJ_CASES_THEN strip_assume_tac o
       REWRITE_RULE [vyperTypeSystemTheory.type_widens_to_def])
     >- gvs[] >>
     drule_all_then ACCEPT_TAC (cj 1 memoryValueTypingTheory.arg_type_fits_val_wf)) >>
  `acyclic_struct_metadata c.ce_struct_fields` by
    (drule contract_inv_acyclic_struct_metadata >> simp[]) >>
  `sfields_tenv_consistent c.ce_struct_fields (get_tenv cx) /\
    (!name fields. FLOOKUP c.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\
      EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
        sz = type_memory_size tv) fields)` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [exprSimHypsDefsTheory.expr_sim_inv_mods_def]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  drule for_memory_element_dispatch_joint_frame >>
  disch_then (drule_at (Pat `EL _ _ = Value _`)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `ptr_covers _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `FLOOKUP _ _ = SOME (_,_)`)) >>
  disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `!m. mem_agree_outside _ _ m ==> val_in_memory _ _ _ m`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
  disch_then (drule_at (Pat `ctx_has_dalloca _ ==> _`)) >>
  disch_then (qspecl_then [`explicit`,`PG`] mp_tac) >>
  impl_tac >-
    (rpt conj_tac >> simp[]
     >>~- ([`_ ==> ptr_covers GCopy tnCopy out sCopy _`],
           qpat_assum `_ ==> ptr_covers GCopy tnCopy out sCopy _`
             (ACCEPT_TAC o SRULE []))
     >> decide_tac) >>
  disch_then (qx_choosel_then [`n`,`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`v`,`t`,`Gf`,`tnf`] >>
  rpt conj_tac >> simp[]
  >- (irule typed_copy_state_frame_subinterval >> qexistsl [`w2n dw`,`n`] >> simp[]) >>
  qx_gen_tac `i` >> disch_tac >>
  qpat_assum `!i. ~(_ <= i /\ i < _) ==> (i IN tnf.t_mem <=> _)`
    (qspec_then `i` irule) >> decide_tac
QED

Finalise for_nonslot_array_memory_copy_reached
