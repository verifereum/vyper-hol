Theory bodyFullEmptyPost
Ancestors
  stateRelProj
  exprSimBufferEmptyExec exprSimBuffer vyperTyping
  loweringPosts
  exprSimAggregateLayout exprSimMemDefs bodyMemAggregateBounds
  exprSimHyps exprSimProps valueEncodingProofs valueEncoding
  exprLowering compileEnv venomState ptrDiscipline finite_map pred_set context
  bodyEmptyMemoryLayout bodyPtrDefs exprSimHypsDefs[qualified]

Theorem empty_memory_full_post:
  !cenv cx env es typ rt sa sb buf func ctx s t p w G tn.
    expr_sim_inv_mods mods cenv cx env es /\
    evaluate_type (get_tenv cx) typ = SOME rt /\ ~is_word_type typ /\
    default_inf_leaves_ok (K F) rt /\
    compile_builtin_empty_complex (type_memory_bytes cenv typ)
      (is_bytestring_type typ \/ (case typ of ArrayT _ (Dynamic _) => T | _ => F))
      sa = (buf,sb) /\
    fn_has_code sa sb func /\ stmt_state_rel H ctx func cenv cx es s /\
    storage_well_formed_on cx es (FST H) /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    type_memory_bytes cenv typ < dimword (:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t /\
    buf.buf_operand = Var p /\ lookup_var p t = SOME w /\
    ptr_covers G tn p t (type_memory_bytes cenv typ) /\
    (!i. w2n w <= i /\
      i < w2n w + (if is_bytestring_type typ \/
        (case typ of ArrayT _ (Dynamic _) => T | _ => F)
        then 32 else type_memory_bytes cenv typ) ==> i NOTIN tn.t_mem) ==>
    vv_post H ctx func cenv cx (TypeBuiltin typ Empty typ []) es sa sb s es
      (Value (default_value rt)) (LocatedValue typ (base_ptr buf)) t /\
    vv_store_bound cx typ typ es (Value (default_value rt))
      (LocatedValue typ (base_ptr buf)) t /\
    ptr_vv_ok cx typ (Value (default_value rt))
      (LocatedValue typ (base_ptr buf)) es G tn t /\
    ptr_buf_ok cenv (TypeBuiltin typ Empty typ []) (Var p) G t
Proof
  rpt gen_tac >> strip_tac >>
  drule_all empty_buffer_layout >> strip_tac >>
  drule_all compile_builtin_empty_complex_run >> strip_tac >>
  gvs[eval_operand_def] >>
  `!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==>
     val_in_memory rt (default_value rt) (w2n w) mem` by
    (rpt strip_tac >> irule empty_default_clean_memory >> simp[] >>
     qexistsl_tac [`cenv`, `tn.t_mem`, `t.vs_memory`, `get_tenv cx`, `typ`] >> simp[]) >>
  `val_in_memory rt (default_value rt) (w2n w) t.vs_memory` by
    simp[mem_agree_outside_def] >>
  `val_wf rt (default_value rt)` by
    metis_tac[val_in_memory_default_val_wf] >>
  conj_asm1_tac
  >- (irule (SRULE [vyperASTTheory.expr_type_def]
        (Q.SPECL [`func`, `cenv`, `cx`, `TypeBuiltin typ Empty typ []`] buffer_memory_vv_post)) >>
      simp[post_value_type_def, lowered_value_type_def, vyperASTTheory.expr_type_def,
        base_ptr_def, eval_operand_def, val_footprint_le] >>
      conj_tac >- metis_tac[] >>
      conj_tac
      >- (rpt strip_tac >>
          qpat_assum `!a len. _ ==> mem_bytes_at a len _ = _` irule >>
          qpat_assum `!aid b len. _ ==> regions_disjoint _ _ b len` drule_all >>
          simp[loweringStateRelDefsTheory.regions_disjoint_def]) >>
      rpt strip_tac >>
      `local_region cenv es.scopes s n lb lsz` by
        (irule local_region_frame >> conj_tac
         >- metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca] >>
         qexistsl_tac [`sa`, `es.scopes`, `t`] >> simp[]) >>
      qpat_x_assum `!name b len. local_region _ _ s _ _ _ ==> _` drule >> simp[]) >>
  conj_tac
  >- (drule_all aggregate_alloca_capacity_mem >> strip_tac >>
      irule (SRULE [vyperASTTheory.expr_type_def]
        (Q.INST [`e` |-> `TypeBuiltin typ Empty typ []`] vv_store_bound_capacity)) >>
      conj_tac
      >- (qexistsl_tac [`rt`, `w`] >> simp[base_ptr_def, eval_operand_def]) >>
      metis_tac[]) >>
  fs[ptr_vv_ok_def, base_ptr_def, ptr_covers_def, ptr_buf_ok_def,
     ptr_mem_ok_def, eval_operand_def, vyperStateTheory.read_result_def,
     vyperStateTheory.return_def, lowered_value_type_def, vyperASTTheory.expr_type_def] >>
  rpt strip_tac >> gvs[] >>
  `val_store_size rt (default_value rt) <= type_memory_size rt` by
    simp[val_store_size_le] >>
  decide_tac
QED
