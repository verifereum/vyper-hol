(* A positioned LocCode element copy, with a robust destination value
   and the same ghost witnesses for every horizon. *)
Theory bodyFullForArrayCodeCopy
Ancestors
  whitelistForIterImmCopy bodyFullUnwrapCodeCtorRun bodyFullUnwrapCodeRuntimeRun
  fragGasOriginPtrDead bodySavedImmutableRead typedMemoryCopy exprSimProps
  exprSimCopy exprSimStorageCopy bodyPtrDefs loweringStateRelDefs loweringPosts
  context compileEnv stmtLowering emitHelper venomState valueEncoding
  valueEncodingDefs valueEncodingProps ptrDiscipline words arithmetic finite_map pred_set
  immutableCopyExecution logStoreDataOriginPtr immutableConstructorRelation
  stateRelProj vyperImmutableMetadataFrame bodyInvSplit exprSimHypsDefs

Theorem for_nonslot_code_copy_as_words[local]:
  compile_iter_elem_copy c src dst (32*n) LocCode F ty ty sa = ((),sb) /\ 0 < n ==>
  compile_imm_copy_to_memory c.ce_is_ctor c.ce_imm_alloca src dst n 0 sa = ((),sb)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `n = SUC 0` >-
    (gvs[] >> qpat_x_assum `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     pure_once_rewrite_tac [numLib.num_CONV ``1:num``] >>
     simp[immutable_iter_small_copy,compile_imm_copy_to_memory_def,
          compile_lit_byte_offset_def,comp_bind_def,comp_return_def,comp_ignore_bind_def] >>
     rpt (pairarg_tac >> gvs[])) >>
  `32 < 32*n` by decide_tac >>
  `(32*n+31) DIV 32 = n` by simp[Once MULT_COMM,ADD_DIV_ADD_DIV] >>
  drule immutable_iter_large_copy >> simp[] >> disch_then (fn th => fs[th])
QED

Theorem for_nonslot_array_code_copy_counted:
  compile_iter_elem_copy c src (Var root) (32*n) LocCode F ty ty sa = ((),sb) /\ 0 < n /\
  copy_old_operand sa src /\ not_fresh_at sa root /\
  eval_operand src s = SOME a /\ lookup_var root s = SOME b /\ op_taint tn src = {} /\
  ptr_covers G tn root s capacity /\ 32*n <= capacity /\
  w2n b + capacity < dimword(:256) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  w2n b + 32*n <= s.vs_alloca_next /\
  (c.ce_is_ctor ==>
    op_prov G src = NONE /\ w2n a + 32*n <= lo /\ lo <= w2n b /\
    w2n a + 32*n <= s.vs_alloca_next /\
    !region. c.ce_imm_alloca = SOME region ==>
      eval_operand region s = SOME 0w /\ copy_old_operand sa region /\
      op_taint tn region = {} /\ op_prov G region = NONE) /\
  (~c.ce_is_ctor ==>
    w2n a + 32*n <= LENGTH s.vs_data_section /\ w2n a + 32*n < dimword(:256)) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?J u z.
    copy_runtime_frame sa s sb z /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (z with vs_inst_idx := LENGTH sb.cs_current_insts),J,u)) /\
    z.vs_current_bb = sb.cs_current_bb /\ ~z.vs_halted /\
    (!i. i IN u.t_mem <=>
      if w2n b <= i /\ i < w2n b + 32*n then
        c.ce_is_ctor /\ w2n a + (i-w2n b) IN tn.t_mem
      else i IN tn.t_mem) /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!p. not_fresh_at sa p ==> FLOOKUP J p = FLOOKUP G p /\
      op_taint u (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all for_nonslot_code_copy_as_words >> strip_tac >>
  Cases_on `c.ce_is_ctor` >> fs[]
  >- (drule (code_copy_ctor_range_origin_ptr |> Q.INST [`off` |-> `0`] |> SRULE []) >>
      disch_then (drule_at (Pat `ptr_covers _ _ _ _ _`)) >>
      disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
      disch_then (drule_at (Pat `allocas_from _ _`)) >>
      disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
      disch_then (drule_at (Pat `eval_operand src s = SOME _`)) >>
      disch_then (qspecl_then [`explicit`,`ctx`,`a`,`PG`,
        `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`] mp_tac) >>
      impl_tac >- (gvs []) >>
      disch_then (qx_choosel_then [`J`,`u`,`z`] strip_assume_tac) >>
      qexistsl [`J`,`u`,`z`] >> simp[] >> gen_tac >>
      irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  drule (runtime_code_copy_range_origin |> Q.INST [`off` |-> `0`] |> SRULE []) >>
  disch_then (drule_at (Pat `ptr_covers _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `eval_operand src s = SOME _`)) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,
    `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`] mp_tac) >>
  impl_tac >- gvs[] >>
  disch_then (qx_choosel_then [`J`,`u`,`z`] strip_assume_tac) >>
  qexistsl [`J`,`u`,`z`] >> simp[IN_DIFF] >> conj_tac >-
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  simp[CONJ_COMM]
QED

(* Translate a destination perturbation back to the source before applying
   the robust source representation theorem. *)
Theorem nonslot_code_copy_robust_translate[local]:
  n = type_memory_size tv /\ val_wf tv v /\
  (!m. mem_agree_outside dirty s.vs_memory m ==> val_in_memory tv v src m) /\
  mem_bytes_at dst n t.vs_memory = mem_bytes_at src n s.vs_memory /\
  (!i. i < n /\ dst+i IN dirty' ==> src+i IN dirty) ==>
  !m. mem_agree_outside dirty' t.vs_memory m ==> val_in_memory tv v dst m
Proof
  strip_tac >> qx_gen_tac `m` >> disch_tac >>
  qabbrev_tac `win = mem_bytes_at dst n m` >>
  qabbrev_tac `spliced = (write_memory_with_expansion src win s).vs_memory` >>
  `LENGTH win = n` by simp[Abbr `win`] >>
  `mem_bytes_at src n spliced = mem_bytes_at dst n m` by
    (qpat_assum `LENGTH win = n` (SUBST1_TAC o SYM) >>
     qpat_assum `Abbrev (win = _)` kall_tac >>
     simp[Abbr `spliced`, write_memory_mem_bytes_at_same] >>
     simp[Abbr `win`]) >>
  `mem_agree_outside dirty s.vs_memory spliced` by
    (simp[Once mem_agree_outside_def] >> qx_gen_tac `j` >> disch_tac >>
     Cases_on `src <= j /\ j < src+n` >-
       (`?i. i < n /\ j = src+i` by (qexists `j-src` >> decide_tac) >>
        qpat_assum `j = src+i` SUBST_ALL_TAC >>
        `dst+i NOTIN dirty'` by metis_tac[] >>
        `mem_bytes_at (dst+i) 1 t.vs_memory = mem_bytes_at (dst+i) 1 m` by
          fs[mem_agree_outside_def] >>
        `i+1 <= n` by decide_tac >>
        metis_tac[mem_bytes_at_translated_window]) >>
     `j + 1 <= src \/ src+n <= j` by decide_tac >>
     simp[Abbr `spliced`, write_memory_mem_bytes_at_disjoint]) >>
  irule valueEncodingPropsTheory.val_in_memory_relocate >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`spliced`,`n`,`src`] >> simp[]
QED

Theorem nonslot_code_copy_ctor_snapshot[local]:
  compile_iter_elem_copy c src dst (type_memory_size tv) LocCode F ty ty sa = ((),sb) /\
  copy_runtime_frame sa s sb t /\ c.ce_is_ctor /\ 0 < type_memory_size tv /\
  copy_old_operand sa src /\ copy_old_operand sa dst /\
  eval_operand src s = SOME a /\ eval_operand dst s = SOME b /\
  (!region. c.ce_imm_alloca = SOME region ==>
    eval_operand region s = SOME 0w /\ copy_old_operand sa region) /\
  w2n a + type_memory_size tv < dimword (:256) /\
  w2n b + type_memory_size tv < dimword (:256) /\
  regions_disjoint (w2n a) (type_memory_size tv) (w2n b) (type_memory_size tv) ==>
  mem_bytes_at (w2n b) (type_memory_size tv) t.vs_memory =
  mem_bytes_at (w2n a) (type_memory_size tv) s.vs_memory
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `type_memory_size tv = 32 * type_slot_size tv` by simp[type_memory_size_slots] >>
  `0 < type_slot_size tv` by decide_tac >>
  `compile_imm_copy_to_memory T c.ce_imm_alloca src dst (type_slot_size tv) 0 sa = ((),sb)` by
    (qpat_assum `type_memory_size tv = _` SUBST_ALL_TAC >>
     drule_all for_nonslot_code_copy_as_words >> simp[]) >>
  drule_all copy_ctor_run >>
  disch_then (qx_choose_then `z` strip_assume_tac) >>
  `z = t` by fs[copy_runtime_frame_def] >> gvs[] >>
  `type_slot_size tv <> 0` by decide_tac >>
  ` (immutable_transfers F T a b (type_slot_size tv) 0 s).vs_memory =
    (write_memory_with_expansion (w2n b)
        (mem_bytes_at (w2n a) (type_memory_size tv) s.vs_memory) s).vs_memory` by
    (irule copy_ctor_memory_snapshot >> gvs[]) >>
  simp[immutable_copy_memory_readback,type_memory_size_slots]
QED

(* Typed and robust readback for the very same raw endpoint as the counted
   path, rather than a second unrelated execution witness. *)
Theorem for_nonslot_array_code_copy_payload:
  compile_iter_elem_copy c src dst (type_memory_size tv) LocCode F ty ty sa = ((),sb) /\
  copy_runtime_frame sa s sb t /\ 0 < type_memory_size tv /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ stmt_state_rel H ctx func c cx es s /\
  immutable_holds c cx ty (Value v) a es s /\
  copy_old_operand sa src /\ copy_old_operand sa dst /\
  eval_operand src s = SOME a /\ eval_operand dst s = SOME b /\
  w2n b + type_memory_size tv < dimword (:256) /\
  (c.ce_is_ctor ==> w2n a + type_memory_size tv < dimword (:256) /\
    regions_disjoint (w2n a) (type_memory_size tv) (w2n b) (type_memory_size tv) /\
    (!m. mem_agree_outside dirty s.vs_memory m ==> val_in_memory tv v (w2n a) m)) /\
  (!region. c.ce_is_ctor /\ c.ce_imm_alloca = SOME region ==>
    eval_operand region s = SOME 0w /\ copy_old_operand sa region) /\
  (!i. i < type_memory_size tv /\ w2n b+i IN dirty' ==> c.ce_is_ctor /\ w2n a+i IN dirty) ==>
  typed_copy_state_frame sa (w2n b) (type_memory_size tv) s t /\
  val_wf tv v /\ val_in_memory tv v (w2n b) t.vs_memory /\
  (!m. mem_agree_outside dirty' t.vs_memory m ==> val_in_memory tv v (w2n b) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `c.ce_is_ctor ==> regions_disjoint (w2n a) (type_memory_size tv) (w2n b) (type_memory_size tv)` by
    simp[] >>
  drule immutable_iter_copy_typed_run_full >>
  disch_then (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `immutable_holds _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (qspec_then `b` mp_tac) >>
  impl_tac >- gvs[] >>
  disch_then (qx_choose_then `z` strip_assume_tac) >>
  `z = t` by fs[copy_runtime_frame_def] >>
  qpat_assum `z = t` SUBST_ALL_TAC >>
  conj_tac >-
    (qpat_assum `copy_runtime_frame _ _ _ _`
       (assume_tac o last o CONJUNCTS o REWRITE_RULE [copy_runtime_frame_def]) >>
     simp[typed_copy_state_frame_def,typed_copy_frame_def,venom_state_component_equality] >>
     fs[venom_state_component_equality] >>
     rpt gen_tac >> strip_tac >> first_x_assum irule >> decide_tac) >>
  simp[] >> Cases_on `c.ce_is_ctor` >> fs[]
  >- (`!region. c.ce_imm_alloca = SOME region ==>
           eval_operand region s = SOME 0w /\ copy_old_operand sa region` by simp[] >>
      `mem_bytes_at (w2n b) (type_memory_size tv) t.vs_memory =
       mem_bytes_at (w2n a) (type_memory_size tv) s.vs_memory` by
        (irule nonslot_code_copy_ctor_snapshot >> simp[] >>
         qexistsl [`c`,`dst`,`sa`,`sb`,`src`,`ty`] >> gvs[]) >>
      qx_gen_tac `m` >> disch_tac >>
      irule nonslot_code_copy_robust_translate >> simp[] >>
      qexistsl [`dirty`,`dirty'`,`s`,`w2n a`,`t`] >> simp[]) >>
  qx_gen_tac `m` >> disch_tac >>
  irule val_in_memory_footprint_agree >> simp[] >>
  qexists `t.vs_memory` >> simp[] >>
  irule mem_agree_outside_window >> qexists `dirty'` >> simp[] >>
  qx_gen_tac `j` >> strip_tac >>
  `?i. i < type_memory_size tv /\ j = w2n b + i` by
    (qexists `j - w2n b` >> decide_tac) >>
  gvs[] >>
  rename1 `i + w2n b NOTIN dirty'` >>
  qpat_x_assum `!i. ~(i < type_memory_size tv) \/ _`
    (qspec_then `i` mp_tac) >>
  `i < type_memory_size tv` by decide_tac >> simp[]
QED

(* Use the current constructor source and taint, not the capture anchor. *)
Theorem for_nonslot_array_ctor_source_read:
  contract_inv mods exps ctx c cx /\ expr_sim_inv_mods mods c cx env es /\
  c.ce_is_ctor /\ stmt_state_rel H ctx fn c cx es s /\
  dead_lo_ok H D lo c cx /\ ghost_inv_at D lo d c cx es G tn s /\
  immutable_holds c cx ty (Value v) a es s /\ evaluate_type (get_tenv cx) ty = SOME tv /\
  (immutable_holds (c with ce_is_ctor := F) cx ty (Value v) a es s \/
   (immutable_base_zero c s /\
    w2n a + type_memory_size tv <= lo /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory tv v (w2n a) mem))) ==>
  w2n a + type_memory_size tv <= lo /\
  !m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory tv v (w2n a) m
Proof
  strip_tac >>
  reverse (Cases_on `immutable_holds (c with ce_is_ctor := F) cx ty (Value v) a es s`)
  >- fs[] >>
  drule_then assume_tac stmt_state_rel_state_rel >>
  `immutable_metadata_frame es es` by simp[] >>
  mp_tac (Q.INST [`cenv` |-> `c`, `entry` |-> `es`, `ee` |-> `es`,
    `func` |-> `fn`, `t` |-> `ty`, `tv` |-> `Value v`, `w` |-> `a`,
    `u` |-> `s`, `Gu` |-> `G`, `tnu` |-> `tn`] immutable_held_ctor_read_from_entry) >>
  simp[vyperStateTheory.read_result_def, vyperStateTheory.return_def]
QED
