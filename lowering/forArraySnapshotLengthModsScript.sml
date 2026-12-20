(* Source and length-load facts at a linked array snapshot endpoint. *)
Theory forArraySnapshotLengthMods
Ancestors
  bodyFullForArray bodySimStmtFacts forArrayIteratorSource exprBodyPreProps
  stmtReasonVvMemory exprSimBopRestWordLoadPath
  vyperState vyperInterpreter vyperValue vyperValueOperation vyperTyping vyperTypeValues
  vyperAST exprSimHypsDefs exprSimHyps loweringPosts compileEnv emitHelper context
  bodyPtrDefs bodyMemoryDefs exprSimMemDefs fragGasOriginPtr venomState venomExecSemantics
  exprSimOperands exprLoweringProps ptrDiscipline list words
  vyperTypeInvariants vyperTypeExprSoundness exprSimMemorySource
Libs monadsyntax

Theorem snapshot_read_mods:
  expr_body_pre_mods mods c cx env e start /\ eval_expr cx e start = (INL rv,em) /\
  expr_type e = ArrayT typ bd /\ evaluate_type (get_tenv cx) typ = SOME tyv /\
  vv_post H ctx func c cx e es sa se s0 em rv vv u /\
  ((?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) ==>
  evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV tyv bd) /\
  ?av xs. read_result cx rv em = (INL (ArrayV av),em) /\
    value_has_type (ArrayTV tyv bd) (ArrayV av) /\
    extract_elements (ArrayTV tyv bd) (ArrayV av) = SOME xs /\
    (rv = Value (ArrayV av) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
      (INL (MAP Value xs),em with gas_obs := tail)) /\
    (!tr slot etv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV etv b))) /\
    LENGTH xs <= bound_length bd
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac vv_post_read_ok >>
  `(do r <- eval_expr cx e; read_result cx r od) start = (INL v,em)` by simp[bind_def] >>
  drule_all_then strip_assume_tac expr_body_pre_eval_mods >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >> simp[env_consistent_def, env_context_consistent_def]) >>
  `?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v` by
    (first_x_assum (qspec_then `v` mp_tac) >> simp[value_runtime_typed_def]) >>
  `tv = ArrayTV tyv bd` by
    (`evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME tv` by
       (qpat_assum `expr_type e = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     drule_then strip_assume_tac evaluate_type_ArrayT_cases >> fs[]) >>
  pop_assum SUBST_ALL_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `?av. v = ArrayV av` by (Cases_on `bd` >> Cases_on `v` >> fs[value_has_type_def]) >>
  pop_assum SUBST_ALL_TAC >>
  `!tr slot etv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV etv b))` by
    (qpat_assum `(?av. rv = _) \/ _` strip_assume_tac >> simp[]) >>
  drule_then assume_tac read_result_gas_obs >>
  qexistsl [`av`,`array_elements (ArrayTV tyv bd) av`] >>
  simp[extract_elements_def, array_iterator_results_copy, bind_def, lift_option_type_def,
       return_def] >>
  conj_tac >-
    (qpat_assum `(?av. rv = _) \/ _` strip_assume_tac >> fs[read_result_def, return_def]) >>
  Cases_on `bd` >> Cases_on `av` >> gvs[value_has_type_inv, array_elements_def, bound_length_def]
QED

Theorem snapshot_location_mods:
  expr_body_pre_mods mods c cx env e es /\ expr_type e = ArrayT typ bd /\
  vv_post H ctx func c cx e es sa se s0 em rv vv u /\
  (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
       ~is_bytestring_type (post_value_type c e) ==>
       (vv_own c cx (post_value_type c e) sa se em rv vv u \/
        expr_writes_ok (λ_. F) e /\
        vv_widened_local c cx e (post_value_type c e) em v vv u) /\
       (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)) /\
  (rv = Value (ArrayV av) \/ ?src name path. rv = PlaceR (ImmutablePlace src name path)) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) ==>
  (loc = LocMemory \/ loc = LocCode) /\ (loc = LocMemory ==> rv = Value (ArrayV av))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `?pty pbd. post_value_type c e = ArrayT pty pbd` by
    (drule linked_post_value_type_widens >>
     simp[vyperTypeSystemTheory.type_widens_to_def] >>
     Cases_on `post_value_type c e` >> simp[vyperTypeSystemTheory.arg_type_fits_def]) >>
  qpat_x_assum `rv = _ \/ _` strip_assume_tac >>
  Cases_on `vv` >> gvs[vv_location_def,is_word_type_def,is_bytestring_type_def,
                      vv_post_def,vv_place_ptr_def,vv_at_def]
QED

Theorem snapshot_length_mods:
  expr_body_pre_mods mods c cx env e start /\ eval_expr cx e start = (INL rv,em) /\
  expr_type e = ArrayT typ bd /\ evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV tyv bd) /\
  (!tr slot etv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV etv b))) /\
  array_iterator_results cx (expr_type e) rv em = (INL vs,em) /\
  vv_post H ctx func c cx e start sa se s0 em rv vv u /\
  ptr_vv_ok cx (post_value_type c e) rv vv em Gu tu u /\
  ghost_inv_at D0 lo d c cx em Gu tu u /\
  (c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    ?v. read_result cx rv em = (INL v,em) /\
       !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
         eval_operand (vv_operand vv) u = SOME w ==>
         w2n w + type_memory_size rt <= lo /\
         (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
           val_in_memory rt v (w2n w) mem)) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) /\
  (loc = LocMemory \/ loc = LocCode) /\
  (case bd of Fixed cnt => comp_return (Lit (n2w cnt))
       | Dynamic _ => compile_ptr_load c.ce_is_ctor c.ce_imm_alloca loc
                        (vv_operand vv)) se = (len_op,sl) /\
  fn_has_code se sl func /\ ~u.vs_halted /\ u.vs_current_bb = se.cs_current_bb /\
  u.vs_inst_idx = LENGTH se.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) ==>
  ?t G' tn'.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (u,Gu,tu) [] (OK t,G',tn')) /\
    (ghost_sites_placed ctx Gu u ==> ghost_sites_placed ctx G' t) /\
    eval_operand len_op t = SOME (n2w (LENGTH vs)) /\
    op_taint tn' len_op = {} /\ op_prov G' len_op = NONE /\
    ~t.vs_halted /\ t.vs_current_bb = sl.cs_current_bb /\
    t.vs_inst_idx = LENGTH sl.cs_current_insts /\
    array_length_frame se u Gu tu t G' tn' /\
    ci_mono se sl /\ sl.cs_current_bb = se.cs_current_bb /\
    sl.cs_current_insts = se.cs_current_insts ++ emitted_insts se sl /\
    EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts se sl)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `dynamic = case bd of Fixed _ => F | Dynamic _ => T` >>
  qabbrev_tac `cnt = case bd of Fixed k => k | Dynamic k => k` >>
  `(if dynamic then compile_ptr_load c.ce_is_ctor c.ce_imm_alloca loc (vv_operand vv)
    else comp_return (Lit (n2w cnt))) se = (len_op,sl)` by
    (Cases_on `bd` >> gvs[Abbr `dynamic`,Abbr `cnt`]) >>
  `dynamic = (case bd of Fixed _ => F | Dynamic _ => T) /\
   cnt = (case bd of Fixed k => k | Dynamic k => k)` by simp[Abbr `dynamic`,Abbr `cnt`] >>
  drule_at_then (Pat `eval_expr _ _ _ = (INL _,_)`) drule_all
    (REWRITE_RULE [] (Q.INST [`addr` |-> `vv_operand vv`]
      (SPEC_ALL for_nonslot_array_length_observation))) >>
  disch_then (CONJUNCTS_THEN2 kall_tac
    (qx_choosel_then [`av`,`xs`,`pty`,`pbd`,`pet`,`a`] (map_every assume_tac o CONJUNCTS))) >>
  suspend "run"
QED

Resume snapshot_length_mods[run]:
  qpat_x_assum `dynamic = (case bd of Fixed _ => _ | Dynamic _ => _)` kall_tac >>
  qpat_x_assum `cnt = (case bd of Fixed _ => _ | Dynamic _ => _)` kall_tac >>
  qpat_x_assum `loc = (case vv_location vv of NONE => _ | SOME _ => _)` kall_tac >>
  qpat_x_assum `vs = MAP Value xs` kall_tac >>
  `dynamic ==> eval_operand (vv_operand vv) u = SOME a` by
    (disch_tac >> first_assum ACCEPT_TAC) >>
  `dynamic /\ loc = LocCode /\ c.ce_is_ctor /\ c.ce_imm_alloca <> NONE ==>
    eval_operand (THE c.ce_imm_alloca) u = SOME 0w` by
    (qpat_assum `dynamic /\ loc = LocCode ==> _` mp_tac >>
     Cases_on `c.ce_imm_alloca` >> simp[NoAsms] >> metis_tac[]) >>
  drule_then drule_all for_nonslot_array_length_run >>
  disch_then (qspec_then `ctx` (qx_choosel_then [`z`,`t`] (map_every assume_tac o CONJUNCTS))) >>
  `allocas_from lo u` by fs[ghost_inv_at_def] >>
  `dynamic ==> eval_operand (vv_operand vv) u = SOME a /\
    (if loc = LocCode /\ ~c.ce_is_ctor then
      word_of_bytes T (0w:bytes32)
        (TAKE 32 (DROP (w2n a) u.vs_data_section ++ REPLICATE 32 0w))
     else mload (w2n a) u) = n2w (LENGTH vs)` by (strip_tac >> fs[]) >>
  `dynamic /\ loc = LocCode ==>
    op_taint tu (vv_operand vv) = {} /\ op_prov Gu (vv_operand vv) = NONE /\
    (if c.ce_is_ctor then
       mem_word_taint tu.t_mem (w2n a) = {} /\
       w2n a + 32 <= lo /\ lo <= u.vs_alloca_next /\
       (!rb. c.ce_imm_alloca = SOME rb ==> eval_operand rb u = SOME 0w /\
         op_taint tu rb = {} /\ op_prov Gu rb = NONE)
     else w2n a + 32 <= LENGTH u.vs_data_section)` by
    (qpat_assum `dynamic /\ loc = LocCode ==> _ /\ _ /\ (_ ==> _) /\ _`
       (fn th => POP_ASSUM_LIST (K (mp_tac th))) >> Cases_on `c.ce_is_ctor` >> simp[]) >>
  drule_then drule_all for_nonslot_array_length_checked >>
  qpat_assum `t = z with vs_inst_idx := _` (ONCE_REWRITE_TAC o single o GSYM) >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choosel_then [`G'`,`tn'`] (map_every assume_tac o CONJUNCTS))) >>
  qexistsl [`t`,`G'`,`tn'`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  suspend "code"
QED

Resume snapshot_length_mods[code]:
  qpat_assum `(if dynamic then _ else _) se = _` mp_tac >>
  qpat_assum `loc = LocMemory \/ loc = LocCode` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  reverse (Cases_on `dynamic`) >> simp[]
  >- (simp[comp_return_def] >> strip_tac >> simp[ci_mono_refl,emitted_insts_def]) >>
  disch_tac >> disch_tac >>
  `loc <> LocCalldata` by (qpat_assum `loc = _ \/ loc = _` strip_assume_tac >> simp[]) >>
  drule_all exprSimBopRestWordLoadPathTheory.rest_word_ptr_load_code >> strip_tac >>
  conj_tac >-
    (qspecl_then [`c.ce_is_ctor`,`c.ce_imm_alloca`,`loc`,`vv_operand vv`,`se`]
       mp_tac ci_mono_compile_ptr_load >> simp[]) >>
  simp[EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
  qpat_assum `EVERY _ _` (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[] >> strip_tac >> simp[]
QED

Finalise snapshot_length_mods
