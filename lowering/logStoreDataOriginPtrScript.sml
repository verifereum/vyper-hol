(*
 * The joint (gas-origin and pointer-ghost) run of a Log statement's data
 * store: each non-indexed argument is stored into the declared field layout
 * of the data buffer, whatever its supported place type.
 *
 * TOP-LEVEL:
 *   compile_copy_memory_origin_ptr_path -- one MCOPY of a robust value
 *   compile_store_memory_origin_ptr_path -- compile_store_memory of a
 *     non-word value: bytestring, relayout or bulk copy
 *   compile_store_memory_word_origin_ptr_path -- its word branch, one MSTORE
 *)
Theory logStoreDataOriginPtr
Ancestors
  vyperValue arithmetic compileEnv
  typedCopyOriginPtrBase fragGasOriginPtr fragGasOriginPtrDead fragGasSeqPtr
  bodyPtrDefs ptrSafeRun ptrDiscipline typedMemoryCopy
  robustCopyTransportPtr valueEncoding valueEncodingDefs codegenRel
  typedCopyOriginPtr layoutStoreProps memoryLayoutSource memoryLayoutRel
  memoryValueEncoding exprSimProps typedCopyOriginPtrDynArray
  valueEncodingProofs list memoryValueFrame exprSimLayoutTransport

(* compile_copy_memory copies n bytes holding a robust value to a disjoint
   destination; the copy holds the value robustly. *)
Theorem compile_copy_memory_origin_ptr_path:
  compile_copy_memory (Var xd) (Var xs) n sa = ((),sb) /\
  val_wf tv v /\ val_footprint tv v <= n /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem) /\
  w2n sw + n < dimword (:256) /\ w2n dw + n < dimword (:256) /\
  (n = 0 \/ w2n sw + n <= s.vs_alloca_next) /\
  (n = 0 \/ w2n dw + n <= s.vs_alloca_next) /\
  (w2n sw + n <= w2n dw \/ w2n dw + n <= w2n sw) /\
  ptr_covers G tn xs s n /\ ptr_covers G tn xd s n /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf.
    (!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tnf)) /\
    val_in_memory tv v (w2n dw) t.vs_memory /\
    typed_copy_state_frame sa (w2n dw) n s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + n) ==>
      (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory tv v (w2n dw) mem) /\
    (!p. not_fresh_at sa p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `?t Gf tnf.
     gas_origin_ptr_path retaint
       (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
           d_ret := K {} |>,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,Gf,tnf) /\
     val_in_memory tv v (w2n dw) t.vs_memory /\
     typed_copy_state_frame sa (w2n dw) n s t /\
     ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
     t.vs_inst_idx = LENGTH sb.cs_current_insts /\
     tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\
     tnf.t_trans = tn.t_trans /\
     (!i. ~(w2n dw <= i /\ i < w2n dw + n) ==>
       (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
     (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
       val_in_memory tv v (w2n dw) mem) /\
     (!p. not_fresh_at sa p ==>
       FLOOKUP Gf p = FLOOKUP G p /\
       op_taint tnf (Var p) = op_taint tn (Var p))`
    suffices_by metis_tac[gas_origin_ptr_path_from_no_dead] >>
  Cases_on `n = 0`
  >- suspend "zero" >>
  suspend "positive"
QED

Resume compile_copy_memory_origin_ptr_path[zero]:
  fs[contextTheory.compile_copy_memory_def, compileEnvTheory.comp_return_def] >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory tv v (w2n dw) mem` by
    (rpt strip_tac >> irule robust_val_in_memory_copy_transport >>
     conj_tac >- simp[] >>
     qexistsl_tac [`s.vs_memory`, `s.vs_memory`, `0`, `w2n sw`,
                   `tn.t_mem`, `tn.t_mem`] >>
     simp[mem_bytes_at_def]) >>
  qexistsl_tac [`s`, `G`, `tn`] >> simp[typed_copy_state_frame_def] >>
  conj_tac >- (irule (cj 1 gas_origin_ptr_path_rules) >> simp[]) >>
  fs[mem_agree_outside_def, venomStateTheory.venom_state_component_equality]
QED

Resume compile_copy_memory_origin_ptr_path[positive]:
  qabbrev_tac `inst = mk_inst sa.cs_next_id MCOPY
    [Var xd; Var xs; Lit (n2w n)] []` >>
  qabbrev_tac `sc = mcopy (w2n dw) (w2n sw) n s` >>
  qabbrev_tac `tf = step_taint inst s sc tn` >>
  `step_inst_base inst s = OK sc` by
    simp[Abbr `inst`, Abbr `sc`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         venomInstTheory.mk_inst_def, venomStateTheory.eval_operand_def] >>
  `step_prov PG G inst sc = G /\ tf.t_var = tn.t_var /\
   tf.t_imm = tn.t_imm /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
   tf.t_mem = (tn.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + n}) UNION
     {w2n dw + i | i < n /\ w2n sw + i IN tn.t_mem}` by suspend "ghost" >>
  qexistsl_tac [`sc with vs_inst_idx := LENGTH sb.cs_current_insts`, `G`, `tf`] >>
  conj_tac >- suspend "path" >>
  `!mem. mem_agree_outside tf.t_mem sc.vs_memory mem ==>
     val_in_memory tv v (w2n dw) mem` by
    (rpt strip_tac >> irule robust_val_in_memory_copy_transport >>
     conj_tac >- simp[] >>
     qexistsl_tac [`s.vs_memory`, `sc.vs_memory`, `n`, `w2n sw`,
                   `tn.t_mem`, `tf.t_mem`] >>
     simp[Abbr `sc`, valueEncodingPropsTheory.mcopy_mem_bytes_at_same]) >>
  suspend "post"
QED

Resume compile_copy_memory_origin_ptr_path[ghost]:
  simp[Abbr `tf`, Abbr `inst`, Abbr `sc`,
       step_prov_def, set_prov_def, out_prov_def, step_taint_def,
       venomInstTheory.mk_inst_def, set_var_taint_def,
       finite_mapTheory.DRESTRICT_UNIV, store_taint_def, adopt_reset_def,
       mem_taint_def, imm_taint_def, step_writes_def, source_memory_write_ranges_def,
       fixed_source_write_range_def, sized_source_write_range_def,
       written_taint_def, range_bytes_def, new_site_bytes_def,
       venomExecSemanticsTheory.mcopy_def,
       venomStateTheory.write_memory_with_expansion_def,
       venomStateTheory.eval_operand_def, finite_mapTheory.FLOOKUP_DEF,
       pred_setTheory.EXTENSION] >> metis_tac[]
QED

Resume compile_copy_memory_origin_ptr_path[path]:
  `sb.cs_current_bb = sa.cs_current_bb /\
   sb.cs_current_insts = sa.cs_current_insts ++ [inst] /\
   sb.cs_blocks = sa.cs_blocks` by
    (qpat_x_assum `compile_copy_memory _ _ _ _ = _` mp_tac >> Cases_on `n` >>
     simp[contextTheory.compile_copy_memory_def, emitHelperTheory.emit_void_def,
          emitHelperTheory.emit_inst_def, compileEnvTheory.comp_bind_def,
          compileEnvTheory.fresh_id_def, compileEnvTheory.emit_def,
          compileEnvTheory.comp_return_def, Abbr `inst`] >> strip_tac >> gvs[]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    (fs[fragExecTheory.fn_has_code_def] >>
     suspend "instruction") >>
  `ptr_inst_ok
      <| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
         d_ret := K {} |> lo 0 ctx func G tn inst s` by suspend "pointer" >>
  `inst_mem_below_frontier inst s /\ inst_dload_in_section inst s` by
    (simp[Abbr `inst`, unitTransformDefsTheory.inst_mem_below_frontier_def,
          memSafeRunTheory.inst_dload_in_section_def, venomInstTheory.mk_inst_def,
          contextCodegenRelTheory.source_memory_read_ranges_def, source_memory_write_ranges_def,
          sized_source_write_range_def,
          venomStateTheory.eval_operand_def]) >>
  `gas_origin_ptr_edge retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>,lo,explicit,ctx,func,PG)
      (s,G,tn) []
      (OK (sc with vs_inst_idx := SUC s.vs_inst_idx),G,tf)` by
    (`inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
       inst.inst_opcode <> GAS` by
       simp[Abbr `inst`, venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def] >>
     `ctx_has_dalloca ctx ==>
       unitTransformDefs$dalloca_no_wrap inst s /\
       (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound inst s)` by
       simp[Abbr `inst`, venomInstTheory.mk_inst_def,
            unitTransformDefsTheory.dalloca_no_wrap_def] >>
     `mem_safe_step 0 ctx inst s` by simp[memSafeRunTheory.mem_safe_step_non_invoke] >>
     `mode_step_taint retaint inst s sc tn = tf` by
       simp[Abbr `tf`, Abbr `inst`, mode_step_taint_non_alloca, venomInstTheory.mk_inst_def] >>
     drule_all straight_line_origin_ptr_edge_mem_safe >>
     disch_then (qspecl_then [`retaint`, `explicit`, `PG`] mp_tac) >>
     simp[Abbr `tf`]) >>
  `~sc.vs_halted` by
    simp[Abbr `sc`, venomExecSemanticsTheory.mcopy_def,
         venomStateTheory.write_memory_with_expansion_def] >>
  `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  simp[] >> disch_then irule >>
  irule (cj 1 gas_origin_ptr_path_rules) >> simp[]
QED

Resume compile_copy_memory_origin_ptr_path[instruction]:
  markerLib.RESUME_TAC >>
  gvs[rich_listTheory.IS_PREFIX_APPEND, venomInstTheory.get_instruction_def,
      listTheory.EL_APPEND_EQN]
QED

Resume compile_copy_memory_origin_ptr_path[pointer]:
  gvs[ptr_covers_def] >>
  simp[ptr_inst_ok_def, Abbr `inst`, venomInstTheory.mk_inst_def,
       venomExecSemanticsTheory.step_inst_def, taint_ok_def, op_taint_def,
       Abbr `sc`, venomExecSemanticsTheory.mcopy_def,
       venomStateTheory.write_memory_with_expansion_def] >>
  suspend "access"
QED

Resume compile_copy_memory_origin_ptr_path[post]:
  `sb.cs_current_bb = sa.cs_current_bb` by
    (qpat_x_assum `compile_copy_memory _ _ _ _ = _` mp_tac >>
     Cases_on `n` >>
     simp[contextTheory.compile_copy_memory_def, emitHelperTheory.emit_void_def,
          emitHelperTheory.emit_inst_def, compileEnvTheory.comp_bind_def,
          compileEnvTheory.fresh_id_def, compileEnvTheory.emit_def,
          compileEnvTheory.comp_return_def] >> strip_tac >> gvs[]) >>
  simp[Abbr `sc`, op_taint_def] >> conj_tac
  >- (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  conj_tac >- irule typed_copy_mcopy_state_frame >>
  simp[venomExecSemanticsTheory.mcopy_def,
       venomStateTheory.write_memory_with_expansion_def] >>
  rpt strip_tac >> simp[] >> metis_tac[arithmeticTheory.LE_ADD,
    arithmeticTheory.LESS_MONO_ADD, arithmeticTheory.ADD_COMM]
QED

Resume compile_copy_memory_origin_ptr_path[access]:
  markerLib.RESUME_TAC >> (
  simp[access_ok_def, source_memory_write_ranges_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       sized_source_write_range_def, venomStateTheory.eval_operand_def] >>
  conj_tac
  >- simp[memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def] >>
  qpat_x_assum `op_taint tn (Var xs) = {}` mp_tac >>
  qpat_x_assum `op_taint tn (Var xd) = {}` mp_tac >>
  simp[op_taint_def] >> ntac 2 disch_tac >>
  qx_gen_tac `operand` >> Cases_on `operand` >> simp[] >> metis_tac[])
QED

Finalise compile_copy_memory_origin_ptr_path

(* A layout-preserving copy turns a robust source-typed value into a robust
   destination-typed one. *)
Theorem robust_val_in_memory_layout_rel[local]:
  memory_layout_rel dtv stv /\ value_has_type stv v /\ value_has_type dtv v /\
  (!mem. mem_agree_outside tn m0 mem ==> val_in_memory stv v a mem) ==>
  !mem. mem_agree_outside tn m0 mem ==> val_in_memory dtv v a mem
Proof
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  irule memory_value_rel_val_in_memory >> simp[] >>
  irule memory_layout_rel_value >> goal_assum drule >>
  irule val_in_memory_memory_value_rel >> simp[]
QED

(* compile_store_memory of a non-word value: the bytestring and relayout
   branches are the typed copy; the bulk branch is one MCOPY. *)
Theorem compile_store_memory_origin_ptr_path:
  compile_store_memory cenv (Var xs) (Var xd) dty sty sa = ((),sb) /\
  ~is_word_type dty /\ (is_bytestring_type dty ==> is_bytestring_type sty) /\
  type_memory_bytes cenv dty = type_memory_size dtv /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields tenv /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
     ALL_DISTINCT (MAP FST fields) /\
     EVERY (\(fname,fty,sz). !tv. evaluate_type tenv fty = SOME tv ==>
       sz = type_memory_size tv) fields) /\
  type_widens_to tenv sty dty /\
  evaluate_type tenv sty = SOME stv /\ evaluate_type tenv dty = SOME dtv /\
  value_has_type stv v /\ value_has_type dtv v /\ val_wf stv v /\ val_wf dtv v /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
         val_in_memory stv v (w2n sw) mem) /\
  w2n sw + type_memory_size stv < dimword (:256) /\
  w2n dw + type_memory_size dtv < dimword (:256) /\
  (type_memory_size stv = 0 \/ w2n sw + type_memory_size stv <= s.vs_alloca_next) /\
  (type_memory_size dtv = 0 \/ w2n dw + type_memory_size dtv <= s.vs_alloca_next) /\
  (w2n sw + type_memory_size stv <= w2n dw \/
   w2n dw + type_memory_size dtv <= w2n sw) /\
  ptr_covers G tn xs s (type_memory_size stv) /\
  ptr_covers G tn xd s (type_memory_size dtv) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf.
    (!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    typed_copy_state_frame sa (w2n dw) (type_memory_size dtv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + type_memory_size dtv) ==>
         (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
           val_in_memory dtv v (w2n dw) mem) /\
    (!p. not_fresh_at sa p ==>
       FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  Cases_on `is_bytestring_type dty \/ ~same_memory_layout cenv sty dty`
  >- (`compile_store_memory_typed cenv (Var xd) dty (Var xs) sty sa = ((),sb)` by
        (Cases_on `is_bytestring_type dty`
         >- (`is_bytestring_type sty` by res_tac >>
             qpat_x_assum `compile_store_memory _ _ _ _ _ _ = _` mp_tac >>
             asm_simp_tac (srw_ss()) [contextTheory.compile_store_memory_def] >>
             strip_tac >>
             asm_simp_tac (srw_ss()) [Once contextTheory.compile_store_memory_typed_def]) >>
         qpat_x_assum `compile_store_memory _ _ _ _ _ _ = _` mp_tac >>
         fs[contextTheory.compile_store_memory_def]) >>
      drule compile_store_memory_typed_origin_ptr_path >>
      disch_then irule >> simp[] >>
      qexistsl_tac [`stv`, `tenv`] >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> fs[] >> decide_tac) >>
  `~is_bytestring_type dty /\ same_memory_layout cenv sty dty` by fs[] >>
  `compile_copy_memory (Var xd) (Var xs) (type_memory_size dtv) sa = ((),sb)` by
    (qpat_x_assum `compile_store_memory _ _ _ _ _ _ = _` mp_tac >>
     qpat_x_assum `type_memory_bytes _ _ = _` (SUBST1_TAC o SYM) >>
     fs[contextTheory.compile_store_memory_def]) >>
  `!ty tv. evaluate_type tenv ty = SOME tv ==>
    type_memory_bytes cenv ty = type_memory_size tv` by
    (rpt strip_tac >> irule typed_copy_memory_size >>
     qexists_tac `tenv` >> simp[] >> metis_tac[]) >>
  `memory_layout_rel dtv stv` by
    (fs[vyperTypeSystemTheory.type_widens_to_def] >>
     metis_tac[compatible_memory_layout_rel, vyperTypeSystemTheory.arg_type_fits_refl]) >>
  `type_memory_size stv = type_memory_size dtv` by fs[memory_layout_rel_def] >>
  `val_footprint stv v <= type_memory_size dtv` by
    (qpat_x_assum `type_memory_size stv = _` (SUBST1_TAC o SYM) >>
     irule val_footprint_le >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `type_memory_size stv = _`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  mp_tac (Q.INST [`tv` |-> `stv`, `n` |-> `type_memory_size dtv`]
            compile_copy_memory_origin_ptr_path) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> qexistsl_tac [`t`, `Gf`, `tnf`] >> simp[] >>
  `!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
     val_in_memory dtv v (w2n dw) mem` by
    (match_mp_tac robust_val_in_memory_layout_rel >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> first_x_assum irule >> simp[mem_agree_outside_def]
QED

(* compile_store_memory of a word: one MSTORE of a clean operand. *)
Theorem mem_agree_outside_window:
  !dead m m' a n.
    mem_agree_outside dead m m' /\
    (!i. a <= i /\ i < a+n ==> i NOTIN dead) ==>
    mem_bytes_at a n m = mem_bytes_at a n m'
Proof
  rpt strip_tac >> irule LIST_EQ >> simp[] >> rpt strip_tac >>
  rename1 `j < n` >>
  `mem_bytes_at (a+j) 1 m = mem_bytes_at (a+j) 1 m'` by
    (fs[mem_agree_outside_def] >> metis_tac[]) >>
  qpat_x_assum `mem_bytes_at _ 1 _ = _` mp_tac >>
  simp[LIST_EQ_REWRITE, EL_mem_bytes_at]
QED

Theorem ctor_immutable_kept_bytewise:
  (!i. i < lo ==> mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory /\
                  (i IN tt.t_mem ==> i IN tn.t_mem)) ==>
  ctor_immutable_kept lo [] cenv cx s tn t tt
Proof
  strip_tac >> simp[ctor_immutable_kept_def] >> rpt strip_tac
  >- (irule mem_agree_outside_window >>
      qexists_tac `{i | lo <= i}` >>
      simp[mem_agree_outside_def] >> decide_tac) >>
  `i < lo` by decide_tac >>
  qpat_assum `!i. i < lo ==> _` (qspec_then `i` (drule_then strip_assume_tac)) >>
  first_assum ACCEPT_TAC
QED

Theorem compile_store_memory_word_origin_ptr_path_mode:
  compile_store_memory cenv src (Var xd) dty sty sa = ((),sb) /\
  is_word_type dty /\ evaluate_type tenv dty = SOME dtv /\ value_has_type dtv v /\
  eval_operand src s = SOME (typed_val_to_w256 dtv v) /\ op_taint tn src = {} /\
  lookup_var xd s = SOME dw /\ w2n dw + 32 < dimword (:256) /\
  w2n dw + 32 <= s.vs_alloca_next /\ ptr_covers G tn xd s 32 /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf.
    (!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    typed_copy_state_frame sa (w2n dw) 32 s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + 32) ==> (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
           val_in_memory dtv v (w2n dw) mem) /\
    (!p. FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  strip_tac >>
  qabbrev_tac `inst = mk_inst sa.cs_next_id MSTORE [Var xd; src] []` >>
  qabbrev_tac `w = typed_val_to_w256 dtv v` >>
  qabbrev_tac `r = mstore (w2n dw) w s` >>
  `emit_inst MSTORE [Var xd; src] [] sa = ((),sb)` by
    (qpat_x_assum `compile_store_memory _ _ _ _ _ _ = _` mp_tac >>
     simp[contextTheory.compile_store_memory_def, emitHelperTheory.emit_void_def,
          emitHelperTheory.emit_inst_def]) >>
  `step_inst_base inst s = OK r` by
    simp[Abbr `inst`, Abbr `r`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_write2_def,
         venomStateTheory.eval_operand_def] >>
  `ptr_inst_ok
      <| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
         d_ret := K {} |> lo 0 ctx func G tn inst s` by suspend "pointer" >>
  `inst_mem_below_frontier inst s /\ inst_dload_in_section inst s` by
    (simp[Abbr `inst`, unitTransformDefsTheory.inst_mem_below_frontier_def,
          memSafeRunTheory.inst_dload_in_section_def, venomInstTheory.mk_inst_def,
          contextCodegenRelTheory.source_memory_read_ranges_def,
          source_memory_write_ranges_def, fixed_source_write_range_def,
          venomStateTheory.eval_operand_def]) >>
  mp_tac (Q.INST [`opc` |-> `MSTORE`, `args` |-> `[Var xd; src]`, `outs` |-> `[]`,
                  `u` |-> `r`,
                  `D` |-> `<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
                              d_ret := K {} |>`]
            typed_copy_emit_inst_origin_ptr_path) >>
  impl_tac
  >- (gvs[Abbr `inst`, venomInstTheory.is_terminator_def]) >>
  strip_tac >>
  drule emitHelperPropsTheory.emit_inst_extends >> strip_tac >>
  qabbrev_tac `tf = step_taint inst s r tn` >>
  `step_prov PG G inst r = G /\ tf.t_var = tn.t_var /\
   tf.t_imm = tn.t_imm /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
   tf.t_mem = tn.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32}` by
    suspend "ghost" >>
  qexistsl_tac [`r with vs_inst_idx := SUC s.vs_inst_idx`, `G`, `tf`] >>
  conj_tac
  >- (gen_tac >> irule gas_origin_ptr_path_from_no_dead >>
      gvs[Abbr `inst`, mode_step_taint_non_alloca, venomInstTheory.mk_inst_def]) >>
  suspend "post"
QED

Resume compile_store_memory_word_origin_ptr_path_mode[pointer]:
  `step_inst 0 ctx inst s = OK r` by
    (qpat_x_assum `step_inst_base inst s = _` (SUBST1_TAC o SYM) >>
     simp[venomExecSemanticsTheory.step_inst_non_invoke, Abbr `inst`,
          venomInstTheory.mk_inst_def]) >>
  `r.vs_requests = s.vs_requests` by
    simp[Abbr `r`, venomStateTheory.mstore_def,
         venomStateTheory.write_memory_with_expansion_def] >>
  gvs[ptr_covers_def] >>
  simp[ptr_inst_ok_def] >> rpt conj_tac
  >- (simp[Abbr `inst`, access_ok_def, venomInstTheory.mk_inst_def,
           source_memory_write_ranges_def, fixed_source_write_range_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           venomStateTheory.eval_operand_def,
           memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def] >>
      rpt strip_tac >> gvs[] >> metis_tac[])
  >- (simp[Abbr `inst`, taint_ok_def, venomInstTheory.mk_inst_def,
           contextCodegenRelTheory.source_memory_read_ranges_def] >>
      rpt strip_tac >> gvs[op_taint_def])
QED

Resume compile_store_memory_word_origin_ptr_path_mode[ghost]:
  simp[Abbr `tf`, Abbr `inst`, Abbr `r`,
       step_prov_def, set_prov_def, out_prov_def, step_taint_def,
       venomInstTheory.mk_inst_def, set_var_taint_def,
       finite_mapTheory.DRESTRICT_UNIV, store_taint_def, adopt_reset_def,
       mem_taint_def, imm_taint_def, step_writes_def, source_memory_write_ranges_def,
       fixed_source_write_range_def, written_taint_def, range_bytes_def,
       new_site_bytes_def, venomStateTheory.mstore_def,
       venomStateTheory.write_memory_with_expansion_def,
       venomStateTheory.eval_operand_def, finite_mapTheory.FLOOKUP_DEF,
       pred_setTheory.EXTENSION] >> metis_tac[]
QED

Resume compile_store_memory_word_origin_ptr_path_mode[post]:
  `!mem. mem_word_at (w2n dw) mem = w ==> val_in_memory dtv v (w2n dw) mem` by
    (rpt strip_tac >> drule_all exprSimPropsTheory.val_in_memory_word >>
     strip_tac >> simp[Abbr `w`]) >>
  `mem_word_at (w2n dw) r.vs_memory = w` by
    simp[Abbr `r`, valueEncodingPropsTheory.mstore_mem_word_at_same] >>
  `~r.vs_halted /\ r.vs_current_bb = s.vs_current_bb` by
    simp[Abbr `r`, venomStateTheory.mstore_def,
         venomStateTheory.write_memory_with_expansion_def] >>
  simp[] >> rpt conj_tac
  >~ [`typed_copy_state_frame`] >- simp[Abbr `r`, typed_copy_mstore_state_frame]
  >~ [`mem_agree_outside`]
  >- (rpt strip_tac >>
      `mem_bytes_at (w2n dw) 32 r.vs_memory = mem_bytes_at (w2n dw) 32 mem` by
        (irule mem_agree_outside_window >>
         qexists_tac `tn.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32}` >>
         simp[]) >>
      qpat_x_assum `!mem. _ ==> val_in_memory _ _ _ mem` irule >>
      metis_tac[memoryValueFrameTheory.memory_word_agree,
                arithmeticTheory.LESS_EQ_REFL]) >>
  rpt strip_tac >> gvs[op_taint_def]
QED

Finalise compile_store_memory_word_origin_ptr_path_mode

Theorem compile_store_memory_word_origin_ptr_path:
  compile_store_memory cenv src (Var xd) dty sty sa = ((),sb) /\
  is_word_type dty /\ evaluate_type tenv dty = SOME dtv /\ value_has_type dtv v /\
  eval_operand src s = SOME (typed_val_to_w256 dtv v) /\ op_taint tn src = {} /\
  lookup_var xd s = SOME dw /\ w2n dw + 32 < dimword (:256) /\
  w2n dw + 32 <= s.vs_alloca_next /\ ptr_covers G tn xd s 32 /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    typed_copy_state_frame sa (w2n dw) 32 s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + 32) ==> (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
           val_in_memory dtv v (w2n dw) mem) /\
    (!p. FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] compile_store_memory_word_origin_ptr_path_mode))
QED
