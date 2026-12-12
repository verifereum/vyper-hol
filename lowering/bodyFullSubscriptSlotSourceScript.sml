(* Source typing at an array-subscript cut and framing its live slot. *)
Theory bodyFullSubscriptSlotSource
Ancestors
  exprSimSubscriptArraySource exprSimSubscriptArrayLiveStorageEndpoint
  exprSimSubscriptArrayLiveStorage exprSimSubscriptArrayEndpoint
  exprSimHash exprSimWordArgs exprSimDefs exprSimProps exprBopSimProps
  exprLoweringProps loweringPosts loweringStateRelDefs context compileEnv
  freshWrites vyperAST finite_map vyperTypeSystem vyperTypeInvariants
  exprSimHypsDefs exprBodyPreProps vyperTypeConstantFold
  exprSimArith arithmeticProps valueEncoding vyperValue vyperTyping
  vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperStorageBackend vyperState venomState words integer_word vyperStorageFootprint
  vyperExprEffects vyperInterpreter

Theorem linked_array_subscript_base_typed:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd ==>
  well_typed_expr env obj /\ call_evaluation_safe cx (int_calls_expr obj)
Proof
  strip_tac >> conj_tac
  >- (drule expr_body_pre_mods_inv >> strip_tac >>
      drule expr_sim_inv_mods_env >> simp[env_consistent_def] >> strip_tac >>
      drule expr_body_pre_mods_well_typed >>
      simp[Once well_typed_expr_def] >> strip_tac >> gvs[] >>
      drule type_place_expr_vtype_annotation >> simp[] >>
      Cases_on `vt` >> gvs[vtype_annotation_ok_def] >> strip_tac >> gvs[] >>
      irule type_place_expr_context_value_typed >>
      conj_tac >- (qexists `ArrayT et bd` >> simp[]) >>
      qexists `cx` >> simp[]) >>
  fs[expr_body_pre_mods_def, int_calls_expr_def] >>
  metis_tac[call_evaluation_safe_append_left]
QED

Theorem typed_array_subscript_index:
  well_typed_expr env (Subscript ann obj idx) /\
  expr_type obj = ArrayT et bd ==> is_int_type (expr_type idx)
Proof
  simp[Once (cj 7 well_typed_expr_def)] >> strip_tac >>
  gvs[subscript_type_ok_def, subscript_vtype_def, AllCaseEqs()] >>
  drule type_place_expr_vtype_annotation >>
  rename1 `type_place_expr env obj = SOME pty` >>
  strip_tac >> Cases_on `pty` >>
  gvs[vtype_annotation_ok_def, subscript_vtype_def, AllCaseEqs()]
QED

Theorem int_index_post_view:
  is_int_type (expr_type idx) /\
  evaluate_type (get_tenv cx) (expr_type idx) = SOME tv /\
  value_has_type tv iv /\ expr_post H ctx func cenv cx idx t sm sc u ee iv iop q ==>
  ?i iw. iv = IntV i /\ eval_operand iop q = SOME iw /\
    i = (if is_signed_type (expr_type idx) then w2i iw else &(w2n iw))
Proof
  strip_tac >> Cases_on `expr_type idx` >> gvs[is_int_type_def] >>
  rename1 `is_int_type (BaseT bt)` >> Cases_on `bt` >>
  gvs[is_int_type_def, evaluate_type_def, value_has_type_def, well_formed_type_def] >>
  Cases_on `iv` >> gvs[value_has_type_def] >>
  fs[expr_post_def, expr_val_rel_def, evaluate_type_def, AllCaseEqs(),
     is_word_type_def, typed_val_to_w256_def, val_to_w256_def] >>
  mp_tac math_val_i2w >>
  disch_then (qspec_then `expr_type idx` (qspec_then `i` mp_tac)) >>
  gvs[math_val_def, is_signed_type_def, type_bits_def, within_int_bound_def]
QED

(* The live-slot framing argument only uses the two posts and machine
   frame; it does not need a singleton source invariant. *)
Theorem live_storage_array_base_frame:
  vv_post H ctx func cenv cx obj es sa sb s0 t
    (PlaceR (StoragePlace tr slot (ArrayTV etv bd))) (LocatedValue (ArrayT et bd) p) u /\
  expr_post H ctx func cenv cx idx t sb sc u t' iv iop v /\
  expr_type obj = ArrayT et bd /\ post_value_type cenv obj = expr_type obj /\
  is_word_type (expr_type idx) /\
  evaluate_type (get_tenv cx) et = SOME etv /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
  well_formed_type_value (ArrayTV etv bd) /\
  storage_read_live H tr (get_storage cx t' tr) slot (ArrayTV etv bd) /\
  slots_in_range (get_storage cx t' tr) (w2n slot) (ArrayTV etv bd) /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sb x) /\
  (!l. p.ptr_operand <> Label l) /\
  (!x. iop = Var x ==> not_fresh_at sc x) /\ (!l. iop <> Label l) /\
  stmt_state_rel H ctx func cenv cx es s0 /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sb /\
  MAP FDOM es.scopes = MAP FDOM t.scopes /\
  sa.cs_next_var <= sb.cs_next_var /\ sa.cs_next_id <= sb.cs_next_id /\
  sb.cs_next_var <= sc.cs_next_var /\ sb.cs_next_id <= sd.cs_next_id /\
  (!x w. not_fresh_at sc x /\ lookup_var x v = SOME w ==> lookup_var x q = SOME w) /\
  (!aid a. FLOOKUP v.vs_allocas aid = SOME a ==> FLOOKUP q.vs_allocas aid = SOME a) /\
  q.vs_memory = v.vs_memory /\ stmt_state_rel H ctx func cenv cx t' q ==>
  vv_post H ctx func cenv cx (Subscript (ArrayT et bd) obj idx) es sa sd s0 t'
    (PlaceR (StoragePlace tr slot (ArrayTV etv bd))) (LocatedValue (ArrayT et bd) p) q
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `expr_post H ctx func cenv cx idx t sb sd u t' iv iop q` by
    (irule word_expr_post_readonly_tail >> simp[] >>
     qexistsl [`v`,`sc`] >> simp[]) >>
  `wb_frame cenv es t sa s0 u` by
    (qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [vv_post_def]) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     simp[wb_frame_def] >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv t t' sb u q` by metis_tac[expr_post_frame] >>
  `wb_frame cenv es t' sa s0 q` by
    (drule_all wb_frame_trans >> simp[]) >>
  `p.ptr_location = slot_loc tr /\ eval_operand p.ptr_operand u = SOME slot` by
    fs[vv_post_def, vv_place_ptr_def] >>
  `eval_operand p.ptr_operand q = SOME slot` by
    (irule eval_operand_frame >> simp[] >> qexistsl [`sb`,`u`] >> fs[wb_frame_def]) >>
  `storage_holds cx tr (ArrayT et bd)
     (PlaceR (StoragePlace tr slot (ArrayTV etv bd))) slot t u` by
    (Cases_on `tr` >> fs[vv_post_def, vv_holds_def, slot_loc_def]) >>
  `storage_holds cx tr (ArrayT et bd)
     (PlaceR (StoragePlace tr slot (ArrayTV etv bd))) slot t' q` by
    (irule live_storage_holds_current >> simp[SF SFY_ss]) >>
  `~expr_has_effect obj /\ ~expr_has_effect idx ==> pure_frame cenv func es sa s0 q` by
    (strip_tac >>
     `pure_frame cenv func es sa s0 u` by fs[vv_post_def] >>
     `pure_frame cenv func t sb u q` by metis_tac[expr_post_pure_frame] >>
     irule pure_frame_trans >> conj_tac >- simp[] >>
     qexistsl [`t`,`sb`,`u`] >> fs[wb_frame_def] >> metis_tac[]) >>
  `storage_well_formed_on cx t' (FST H)` by fs[expr_post_def] >>
  irule vv_post_frame_intro >>
  simp[expr_type_def, expr_has_effect_thm, vv_holds_def, vv_at_def,
       vv_place_ptr_def, slot_loc_def] >>
  Cases_on `tr` >> fs[slot_loc_def]
QED
