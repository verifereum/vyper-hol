(* Read-only transport of runtime code-array pointers through the index. *)
Theory bodyCodeArrayEndpoint
Ancestors
  exprSimCopy[qualified]
  exprSimSubscriptArrayEndpoint exprSimSubscriptArrayFrame exprSimSubscriptArraySuffix
  exprSimProps exprBopSimProps exprSimVVFrame exprLoweringProps exprSimWordArgs exprSimHash
  loweringPosts compileEnv context vyperValue vyperValueOperation vyperTyping
  vyperTypeValues valueTypingMemoryProps vyperAST words arithmetic

Theorem code_array_base_endpoint:
  vv_post H ctx func cenv cx obj es sa sm s0 mid r (LocatedValue (ArrayT et bd) p) s /\
  expr_post H ctx func cenv cx idx mid sm st2 s fin v iop it /\
  post_value_type cenv obj = ArrayT et bd /\
  p.ptr_location = LocCode /\ ~cenv.ce_is_ctor /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (!l. p.ptr_operand <> Label l) /\
  (!tr slot vt. r <> PlaceR (StoragePlace tr slot vt)) /\
  fin.scopes = mid.scopes /\ fin.immutables = mid.immutables /\
  stmt_state_rel H ctx func cenv cx es s0 /\ local_ptrs_reserved cenv sa /\
  MAP FDOM es.scopes = MAP FDOM mid.scopes /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id ==>
  vv_post H ctx func cenv cx (Subscript (ArrayT et bd) obj idx) es sa st2 s0 fin r
    (LocatedValue (ArrayT et bd) p) it
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wb_frame cenv mid fin sm s it` by metis_tac[expr_post_frame] >>
  `wb_frame cenv es mid sa s0 s` by
    (qpat_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
     rewrite_tac[wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv es fin sa s0 it` by (drule_all wb_frame_trans >> simp[]) >>
  `~expr_has_effect obj /\ ~expr_has_effect idx ==> pure_frame cenv func es sa s0 it` by
    (strip_tac >>
     `pure_frame cenv func es sa s0 s` by fs[vv_post_def] >>
     `pure_frame cenv func mid sm s it` by (drule expr_post_pure_frame >> simp[]) >>
     irule pure_frame_trans >> simp[] >> qexistsl_tac [`mid`,`sm`,`s`] >> fs[wb_frame_def]) >>
  `stmt_state_rel H ctx func cenv cx fin it /\ storage_well_formed_on cx fin (FST H)` by
    fs[expr_post_def] >>
  `vv_holds cenv cx (ArrayT et bd) r (LocatedValue (ArrayT et bd) p) mid s` by
    fs[vv_post_def] >>
  `?w. eval_operand p.ptr_operand s = SOME w /\
       immutable_holds cenv cx (ArrayT et bd) r w mid s` by gvs[vv_holds_def] >>
  `eval_operand p.ptr_operand it = SOME w` by
    (irule eval_operand_frame >> simp[] >> qexistsl_tac [`sm`,`s`] >> fs[wb_frame_def]) >>
  `vv_holds cenv cx (ArrayT et bd) r (LocatedValue (ArrayT et bd) p) fin it` by
    (simp[vv_holds_def] >> irule immutable_holds_runtime_frame >>
     simp[] >> qexistsl_tac [`mid`,`s`] >> simp[]) >>
  `vv_place_ptr cenv cx mid s r (LocatedValue (ArrayT et bd) p)` by fs[vv_post_def] >>
  `vv_place_ptr cenv cx fin it r (LocatedValue (ArrayT et bd) p)` by
    (Cases_on `r` >> gvs[vv_place_ptr_def, slot_loc_def] >>
     rename1 `PlaceR pl` >> Cases_on `pl` >> gvs[vv_place_ptr_def,slot_loc_def]) >>
  irule vv_post_frame_intro >>
  simp[expr_type_def, vv_at_def, vv_storage_live_def, expr_has_effect_thm] >>
  rpt strip_tac >> gvs[vv_place_ptr_def]
QED

Theorem code_array_post_read_view:
  vv_post H ctx func cenv cx (Subscript (ArrayT et bd) obj idx) es sa st2 s0 fin r
    (LocatedValue (ArrayT et bd) p) it /\ p.ptr_location = LocCode ==>
  ?etv av w. evaluate_type (get_tenv cx) et = SOME etv /\
    evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
    read_result cx r fin = (INL (ArrayV av),fin) /\
    val_wf (ArrayTV etv bd) (ArrayV av) /\ value_has_type (ArrayTV etv bd) (ArrayV av) /\
    eval_operand p.ptr_operand it = SOME w /\
    array_length (ArrayTV etv bd) av < dimword (:256) /\
    (!al. av = SArrayV al ==> ?n. bd = Fixed n)
Proof
  strip_tac >> fs[vv_post_def, vv_holds_def, expr_type_def] >>
  qpat_assum `immutable_holds _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [immutable_holds_def]) >>
  `val_wf tvt v` by drule_all_then ACCEPT_TAC exprSimCopyTheory.immutable_holds_read_wf >>
  gvs[evaluate_type_def, AllCaseEqs()] >>
  Cases_on `v` >> gvs[value_has_type_def] >>
  rename1 `read_result cx r fin = (INL (ArrayV av),fin)` >>
  Cases_on `bd` >> Cases_on `av` >>
  gvs[value_has_type_def, type_slot_size_def, array_length_def] >>
  `n * 1 <= n * type_slot_size tv` by simp[LE_MULT_LCANCEL] >> decide_tac
QED
