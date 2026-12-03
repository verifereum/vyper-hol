(* Resolve the immutable child at the reached copy cursor, then use one
   counted execution endpoint for both the path and the typed payload. *)
Theory bodyFullForArrayCodeElement
Ancestors
  bodyFullForArrayCodeCopy bodyFullForImmutableElementInput
  assignTuplePtrCopyLen typedMemoryCopy exprLoweringProps exprSimCopy
  exprSimHypsDefs bodyInvSplit bodyPtrDefs loweringStateRelDefs loweringPosts
  compileEnv stmtLowering ptrDiscipline words arithmetic
  venomState valueEncoding valueEncodingDefs valueEncodingProps finite_map list
  supportedStmts vyperAST vyperState vyperValueOperation

Theorem for_nonslot_array_code_copy_reached:
  contract_inv mods exps ctx c cx /\ expr_sim_inv_mods mods c cx env es /\
  stmt_state_rel (H : (bool # bytes32 # type_value) list # num list) ctx func c cx es s /\
  ghost_inv_at (DF H) lo d c cx es G tn s /\ dead_lo_ok H (DF H) lo c cx /\
  immutable_holds c cx (ArrayT fty bd) (Value (ArrayV av)) bw es s /\
  evaluate_type (get_tenv cx) (ArrayT fty bd) = SOME (ArrayTV dtv bd) /\
  evaluate_type (get_tenv cx) fty = SOME dtv /\
  vs = MAP Value (array_elements (ArrayTV dtv bd) av) /\ k < LENGTH vs /\
  stride = elem_size_in_location c LocCode fty /\ stride = type_memory_size dtv /\
  lookup_var out s = SOME (bw + n2w ((case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride)) /\
  not_fresh_at sa out /\ op_taint tn (Var out) = {} /\ op_prov G (Var out) = NONE /\
  compile_iter_elem_copy c (Var out) (Var xd) stride LocCode F fty fty sa = ((),sb) /\
  local_ptrs_reserved c sa /\ not_fresh_at sa xd /\
  FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  lookup_var xd s = SOME dw /\ ptr_covers G tn xd s capacity /\ stride <= capacity /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?v t Gf tnf.
    EL k vs = Value v /\ value_has_type dtv v /\ val_wf dtv v /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    FLOOKUP t.vs_allocas aidItem = SOME (w2n dw,capacity) /\
    lookup_var xd t = SOME dw /\ ptr_covers Gf tnf xd t capacity /\
    typed_copy_state_frame sa (w2n dw) capacity s t /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
      (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
    (!p. not_fresh_at sa p ==> FLOOKUP Gf p = FLOOKUP G p /\
       op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `c.ce_is_ctor ==> w2n bw + type_memory_size (ArrayTV dtv bd) <= lo` by
    (disch_tac >> drule_all for_nonslot_array_ctor_source_read >> simp[]) >>
  `!x. c.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sa x` by
    metis_tac[local_ptrs_reserved_imm_base] >>
  (* Only the input lemma's syntactic type-link needs the dummy Name. *)
  Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
  `ArrayT fty bd = ArrayT fty bd /\ fty = fty /\
   evaluate_type (get_tenv cx) fty = SOME dtv /\ stride = type_memory_size dtv /\
   (stride = 32 \/ ?q. stride = 32 * q /\ 32 < stride) /\
   w2n dw + capacity < dimword (:256) /\
   ?v a. EL k vs = Value v /\ value_has_type dtv v /\ val_wf dtv v /\
     immutable_holds c cx fty (Value v) a es s /\
     eval_operand (Var out) s = SOME a /\ copy_old_operand sa (Var out) /\
     op_taint tn (Var out) = {} /\
     w2n a = w2n bw + (case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride /\
     w2n dw + stride <= s.vs_alloca_next /\
     (c.ce_is_ctor ==>
       op_prov G (Var out) = NONE /\ w2n a + stride <= lo /\ lo <= w2n dw /\
       w2n a + stride <= s.vs_alloca_next /\
       regions_disjoint (w2n a) stride (w2n dw) stride /\
       !region. c.ce_imm_alloca = SOME region ==>
         eval_operand region s = SOME 0w /\ copy_old_operand sa region /\
         op_taint tn region = {} /\ op_prov G region = NONE) /\
     (~c.ce_is_ctor ==>
       w2n a + stride <= LENGTH s.vs_data_section /\ w2n a + stride < dimword (:256))`
    >- (irule (for_immutable_element_copy_input_mods |>
       INST_TYPE [alpha |-> ``:256``] |>
       Q.INST [`e` |-> `Name (ArrayT fty bd) ""`,
               `n` |-> `bound_length bd`, `loop_body` |-> `[]`]) >>
     simp[expr_type_def, supported_stmt_def] >>
     rpt conj_tac
     >- (qexists_tac `aidItem` >> simp[])
     >- (qexistsl [`env`,`mods`] >> Cases_on `bd` >>
         simp[supported_iterator_def])
     >- (qexistsl [`av`,`Value (ArrayV av)`] >> simp[read_result_def,return_def])
     >- (qexistsl [`H`,`ctx`,`func`] >> simp[]) >>
     qexistsl [`DF H`,`d`] >> simp[]) >>
  qpat_x_assum `ArrayT fty bd = ArrayT fty bd /\ _`
    (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?v a. EL k vs = Value v /\ _`
    (qx_choosel_then [`v`,`a`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "counted"
QED

Resume for_nonslot_array_code_copy_reached[counted]:
  `0 < type_memory_size dtv` by
    (qpat_assum `stride = 32 \/ _` mp_tac >> qpat_assum `stride = type_memory_size dtv` SUBST1_TAC >>
     strip_tac >> simp[] >> decide_tac) >>
  `0 < type_slot_size dtv` by
    (qpat_assum `0 < type_memory_size dtv` mp_tac >>
     pure_rewrite_tac[type_memory_size_slots] >> simp[]) >>
  `copy_old_operand sa (Var xd)` by simp[copy_old_operand_def] >>
  qpat_x_assum `w2n a = _` kall_tac >>
  qpat_x_assum `stride = 32 \/ _` kall_tac >>
  qpat_x_assum `stride = type_memory_size dtv` SUBST_ALL_TAC >>
  drule_at (Pat `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`)
    (for_nonslot_array_code_copy_counted |>
     Q.INST [`n` |-> `type_slot_size dtv`] |> REWRITE_RULE [GSYM type_memory_size_slots]) >>
  disch_then (drule_at (Pat `ptr_covers _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `eval_operand _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `ctx_has_dalloca _ ==> allocas_below_fmp _`)) >>
  disch_then (qspecl_then [`explicit`,`PG`] mp_tac) >>
  impl_tac >- (Cases_on `c.ce_is_ctor` >> fs[]) >>
  disch_then (qx_choosel_then [`Gf`,`tnf`,`z`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "payload"
QED

Resume for_nonslot_array_code_copy_reached[payload]:
  `eval_operand (Var xd) s = SOME dw` by simp[eval_operand_def] >>
  `c.ce_is_ctor ==> w2n a + type_memory_size dtv < dimword (:256) /\
      regions_disjoint (w2n a) (type_memory_size dtv) (w2n dw) (type_memory_size dtv) /\
      !m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory dtv v (w2n a) m` by
    (strip_tac >> drule_all for_nonslot_array_ctor_source_read >> strip_tac >>
     fs[] >> decide_tac) >>
  `!region. c.ce_is_ctor /\ c.ce_imm_alloca = SOME region ==>
     eval_operand region s = SOME 0w /\ copy_old_operand sa region` by
    (qx_gen_tac `region` >> strip_tac >>
     qpat_assum `c.ce_is_ctor ==> op_prov G (Var out) = NONE /\ _`
       (drule_then (qspec_then `region` mp_tac o last o CONJUNCTS)) >> simp[]) >>
  `!i. i < type_memory_size dtv /\ w2n dw+i IN tnf.t_mem ==>
      c.ce_is_ctor /\ w2n a+i IN tn.t_mem` by
    (rpt strip_tac >>
     qpat_assum `!i. i IN tnf.t_mem <=> _` (qspec_then `w2n dw+i` mp_tac) >> simp[]) >>
  `w2n dw + type_memory_size dtv < dimword (:256)` by
    (qpat_assum `type_memory_size dtv <= capacity` mp_tac >>
     qpat_assum `w2n dw + capacity < dimword (:256)` mp_tac >> decide_tac) >>
  drule_all for_nonslot_array_code_copy_payload >> strip_tac >>
  suspend "frame"
QED

Resume for_nonslot_array_code_copy_reached[frame]:
  qabbrev_tac `t = z with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `typed_copy_state_frame sa (w2n dw) capacity s z` by
    (irule typed_copy_state_frame_subinterval >>
     qexistsl [`w2n dw`,`type_memory_size dtv`] >> simp[]) >>
  `typed_copy_state_frame sa (w2n dw) capacity s t` by
    (qpat_assum `typed_copy_state_frame sa (w2n dw) capacity s z` mp_tac >>
     simp[NoAsms,Abbr`t`,typed_copy_state_frame_def,lookup_var_def]) >>
  `t.vs_allocas = s.vs_allocas /\ lookup_var xd t = lookup_var xd s` by
    (qpat_assum `typed_copy_state_frame sa (w2n dw) capacity s t`
       (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     conj_tac >- fs[venom_state_component_equality] >> simp[]) >>
  `ptr_covers Gf tnf xd t capacity` by
    (irule ptr_covers_lookup_frame >> qexistsl [`G`,`s`,`tn`] >> simp[]) >>
  qexistsl [`v`,`t`,`Gf`,`tnf`] >> simp[] >>
  simp[NoAsms,Abbr`t`] >> asm_rewrite_tac[]
QED

Finalise for_nonslot_array_code_copy_reached
