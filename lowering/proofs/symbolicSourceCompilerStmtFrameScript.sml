Theory symbolicSourceCompilerStmtFrame
Ancestors
  moduleLowering
  symbolicSourceCompilerFrame symbolicSourceCompilerExprFrame
  symbolicSourceCompilerCallFrame symbolicSourceCompilerAddressFrame
  symbolicSourceCompilerCopyFrame stmtLowering compileEnv context
Libs symbolicSourceCompilerFrameLib

open symbolicSourceCompilerFrameLib

Theorem symbolic_frame_log_saved_topics[local]:
  (!vv. symbolic_frame R (unwrap_value cenv vv)) /\
  (!opc args. symbolic_frame R (emit_op opc args)) ==>
  !rows. symbolic_frame R (compile_log_saved_topics cenv rows)
Proof
  strip_tac >>
  `!op bs. symbolic_frame R (compile_encode_log_topic op bs)` by
    (rpt gen_tac >> Cases_on `bs` >> simp[compile_encode_log_topic_def] >>
     rpt (ho_match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
     simp[]) >>
  Induct >> rpt gen_tac >> TRY (PairCases_on `h`) >>
  simp[compile_log_saved_topics_def] >>
  rpt (ho_match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  simp[]
QED

Theorem symbolic_frame_tuple_load_all:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op b. symbolic_frame R (compile_load_memory op b)) ==>
  !tys cenv op off. symbolic_frame R (compile_tuple_load_all cenv op tys off)
Proof
  strip_tac >> Induct >> simp[compile_tuple_load_all_def, comp_ignore_bind_def] >>
  rpt gen_tac >>
  rpt (BETA_TAC >> irule symbolic_frame_bind >> reverse conj_tac >- simp[] >> gen_tac) >> simp[]
QED

Theorem symbolic_frame_stmt_option_case[simp]:
  symbolic_frame R (case x of NONE => m | SOME y => f y) =
  (case x of NONE => symbolic_frame R m | SOME y => symbolic_frame R (f y))
Proof
  Cases_on `x` >> simp[]
QED

Theorem symbolic_frame_stmt_pair_case[simp]:
  symbolic_frame R ((\(x,y). f x y) p) =
  (\(x,y). symbolic_frame R (f x y)) p
Proof
  Cases_on `p` >> simp[]
QED


val _ = augment_srw_ss [rewrites [symbolic_frame_bind, symbolic_frame_ignore_bind,
                                symbolic_frame_cond]];

Theorem symbolic_frame_get_terminated[local]:
  (!g s t. R g s t ==> block_is_terminated s = block_is_terminated t) /\
  (!b. symbolic_frame R (k b)) ==>
  symbolic_frame R (comp_bind comp_get (\s. k (block_is_terminated s)))
Proof
  simp[symbolic_frame_def, comp_get_def, comp_bind_def] >> rpt strip_tac >>
  qpat_x_assum `!g s t. R g s t ==> _` (qspecl_then [`g`,`s`,`t`] mp_tac) >>
  simp[] >> strip_tac >> fs[] >>
  qpat_x_assum `!b s g t. R g s t ==> _`
    (qspecl_then [`block_is_terminated t`,`s`,`g`,`t`] mp_tac) >>
  simp[]
QED

val get_terminated_tac =
  qpat_assum `!g s t. R g s t ==> block_is_terminated s = block_is_terminated t`
    (ho_match_mp_tac o
     MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] symbolic_frame_get_terminated))

Theorem symbolic_frame_declare_stmt_local[local]:
  (!ce id ty. symbolic_frame R (declare_local ce id ty)) ==>
  symbolic_frame R (declare_stmt_local cenv s)
Proof
  strip_tac >> Cases_on `s` >> simp[declare_stmt_local_def]
QED

Theorem symbolic_frame_mcopy_guard[simp]:
  symbolic_frame R (emit_inst INVALID [] []) /\ symbolic_frame R m ==>
  symbolic_frame R (compile_mcopy_guard cenv m)
Proof
  simp[compile_mcopy_guard_def]
QED

Theorem symbolic_frame_annassign[local]:
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!c id. symbolic_frame R (emit_local_alloca c id)) /\
  (!c t e. symbolic_frame R (compile_expr c t e)) /\
  (!c v. symbolic_frame R (unwrap_value c v)) /\
  (!c dst loc v p sl t s n.
    symbolic_frame R (compile_assign_value c dst loc v p sl t s n)) ==>
  symbolic_frame R (compile_stmt cenv lctx ty (AnnAssign id vtyp e))
Proof
  strip_tac >> simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  Cases_on `FLOOKUP cenv.ce_vars id` >> simp[] >>
  rename1 `SOME binding` >> Cases_on `binding` >> simp[]
QED

Theorem symbolic_frame_slot_loops[local]:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args outs. symbolic_frame R (emit_inst op args outs)) /\
  (!name. symbolic_frame R (fresh_label name)) /\
  symbolic_frame R fresh_var /\
  (!name. symbolic_frame R (new_block name)) ==>
  (!name count. symbolic_frame R (begin_slot_loop name count)) /\
  (!loop. symbolic_frame R (end_slot_loop loop))
Proof
  strip_tac >> conj_tac
  >- (rpt gen_tac >> simp[begin_slot_loop_def] >> frame_tac) >>
  gen_tac >> rename1 `end_slot_loop slot_loop` >> PairCases_on `slot_loop` >>
  simp[end_slot_loop_def] >> frame_tac
QED

Theorem symbolic_frame_empty_slots[local]:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!name count. symbolic_frame R (begin_slot_loop name count)) /\
  (!loop. symbolic_frame R (end_slot_loop loop)) ==>
  (!c dst ty op. symbolic_frame R (compile_store_empty_slots c dst ty op)) /\
  (!c dst tys off op. symbolic_frame R (compile_clear_slot_members c dst tys off op))
Proof
  strip_tac >>
  `!n op slot off. symbolic_frame R (clear_slot_words op slot off n)` by
    (Induct >> simp[clear_slot_words_def, comp_ignore_bind_def]) >>
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> simp[Once compile_store_empty_slots_def, LET_THM] >>
  rpt (CASE_TAC >> gvs[]) >> frame_tac >>
  spose_not_then (strip_assume_tac o SIMP_RULE (srw_ss()) [DE_MORGAN_THM]) >>
  gvs[] >> qpat_x_assum `~symbolic_frame _ _` mp_tac >> simp[] >> frame_tac
QED

Theorem symbolic_frame_recheck_target[local]:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!ctor imm loc v. symbolic_frame R (compile_ptr_load ctor imm loc v)) ==>
  !ancestors. symbolic_frame R (compile_recheck_target cenv ancestors)
Proof
  strip_tac >> Induct >> simp[exprLoweringTheory.compile_recheck_target_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[exprLoweringTheory.compile_recheck_target_def] >> frame_tac
QED

Theorem symbolic_frame_stage_extend_source[local]:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!name count. symbolic_frame R (begin_slot_loop name count)) /\
  (!loop. symbolic_frame R (end_slot_loop loop)) /\
  (!c b t v s. symbolic_frame R (compile_store_memory_typed c b t v s)) ==>
  symbolic_frame R (stage_extend_source cenv src src_ty elem_ty)
Proof
  strip_tac >>
  Cases_on `src_ty = elem_ty` >>
  simp[stage_extend_source_def, comp_ignore_bind_def] >>
  rpt (match_mp_tac symbolic_frame_bind >> conj_tac
       >- (simp[symbolic_frame_alloc_dynamic, symbolic_frame_copy_dynamic] >> frame_tac) >>
       gen_tac >> BETA_TAC) >> simp[]
QED

Theorem symbolic_frame_extend_array[local]:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!c v. symbolic_frame R (unwrap_value c v)) /\
  (!c src st dt. symbolic_frame R (stage_extend_source c src st dt)) /\
  (!src dst n sl dl ctor imm.
    symbolic_frame R (compile_word_copy_loop_base src dst n sl dl ctor imm)) /\
  (!c src dst ty count trans.
    symbolic_frame R (compile_copy_elements_to_slots c src dst ty count trans)) ==>
  symbolic_frame R (compile_extend_array cenv dst loc elem cap src_ty vv)
Proof
  strip_tac >> Cases_on `loc` >>
  simp[compile_extend_array_def, comp_ignore_bind_def, symbolic_frame_ptr_store] >>
  rpt (match_mp_tac symbolic_frame_bind >> conj_tac
       >- (simp[symbolic_frame_copy_dynamic] >> frame_tac) >>
       gen_tac >> BETA_TAC) >>
  simp[symbolic_frame_ptr_store]
QED

Theorem symbolic_frame_extend_slot_copy[local]:
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!op args outs. symbolic_frame R (emit_inst op args outs)) /\
  symbolic_frame R fresh_var /\
  (!name. symbolic_frame R (fresh_label name)) /\
  (!name. symbolic_frame R (new_block name)) ==>
  symbolic_frame R (compile_copy_elements_to_slots cenv src dst ty elem_count trans)
Proof
  strip_tac >>
  `!src dst n sl dl ctor imm.
    symbolic_frame R (compile_word_copy_loop_base src dst n sl dl ctor imm)` by
    (rpt gen_tac >> irule symbolic_frame_word_copy_base >>
     simp[symbolic_frame_ptr_store]) >>
  irule (cj 3 symbolic_frame_store_slots) >>
  simp[symbolic_frame_storage_copy, symbolic_frame_word_copy] >>
  simp[compile_bytestring_word_count_def] >> frame_tac
QED

Theorem symbolic_frame_stmt_cond:
  (!g s t. R g s t ==> block_is_terminated s = block_is_terminated t) /\
  (!op args. symbolic_frame R (emit_op op args)) /\
  (!op args. symbolic_frame R (emit_void op args)) /\
  (!op args outs. symbolic_frame R (emit_inst op args outs)) /\
  (!s. symbolic_frame R (fresh_label s)) /\
  symbolic_frame R fresh_var /\
  (!s. symbolic_frame R (new_block s)) /\
  (!s. symbolic_frame R (emit_jmp_if_not_terminated s)) /\
  (!c id. symbolic_frame R (emit_local_alloca c id)) /\
  (!a b c d s. symbolic_frame R (compile_range_bound_checks a b c d s)) /\
  (!n. symbolic_frame R (compile_alloc_buffer n)) /\
  (!c id t. symbolic_frame R (declare_local c id t)) /\
  (!c err. symbolic_frame R (compile_revert_with_custom_error c err)) /\
  (!c t e. symbolic_frame R (compile_expr c t e)) /\
  (!c t e. symbolic_frame R (lower_value compile_expr c t e)) /\
  (!c bt. symbolic_frame R (compile_get_target_ptr compile_expr c bt)) /\
  (!c v. symbolic_frame R (unwrap_value c v)) /\
  (!c b v. symbolic_frame R (compile_snapshot_vv c b v)) /\
  (!op a b t lo hi. symbolic_frame R (compile_binop op a b t lo hi)) /\
  (!c dst loc v p sl t s n.
    symbolic_frame R (compile_assign_value c dst loc v p sl t s n)) /\
  (!i b v loc. symbolic_frame R (compile_store_at_loc i b v loc)) /\
  (!c e. symbolic_frame R (compile_reason_message c e)) /\
  (!c v (t:type) n. symbolic_frame R (compile_revert_with_reason c v t n)) /\
  (!a b i. symbolic_frame R (compile_abi_encode_to_buf a b i)) /\
  (!c. symbolic_frame R (compile_return_unlock c)) /\
  (!k t v. symbolic_frame R (compile_nonreentrant_unlock k t v)) /\
  (!c t s v rpc. symbolic_frame R (compile_internal_return_from_env c t s v rpc)) /\
  (!rv p r i n nr k t v.
    symbolic_frame R (compile_external_return rv p r i n nr k t v)) /\
  (!c b t v s. symbolic_frame R (compile_store_memory_typed c b t v s)) /\
  (!c v b t s. symbolic_frame R (compile_store_memory c v b t s)) /\
  (!c a b w n t s cap p loc.
    symbolic_frame R (compile_dynarray_append c a b w n t s cap p loc)) /\
  (!c ty stage ts op. symbolic_frame R (compile_tuple_unpack c ty stage ts op)) /\
  (!ctor i l v. symbolic_frame R (compile_ptr_load ctor i l v)) /\
  (!c a b n l slot t s.
    symbolic_frame R (compile_iter_elem_copy c a b n l slot t s)) ==>
  (!cenv lctx ty s. symbolic_frame R (compile_stmt cenv lctx ty s)) /\
  (!cenv lctx ty ss. symbolic_frame R (compile_stmts cenv lctx ty ss))
Proof
  strip_tac >>
  ho_match_mp_tac compile_stmt_ind >> rpt strip_tac >>
  simp[symbolic_frame_annassign]
  >~ [`compile_stmt _ _ _ (Assign (BaseTarget _) _)`] >- suspend "assign"
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >- suspend "augassign"
  >~ [`compile_stmt _ _ _ (Append _ _)`] >- suspend "append"
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >- suspend "extend"
  >~ [`compile_stmt _ _ _ (Log _ _)`] >- suspend "log"
  >~ [`compile_stmt _ _ _ (Return NONE)`] >- suspend "return_none"
  >~ [`compile_stmt _ _ _ (Return (SOME _))`] >- suspend "return_some"
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >- suspend "if"
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >- suspend "range"
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >- suspend "iter" >>
  simp[Once compile_stmt_def, comp_ignore_bind_def, compile_empty_revert_def] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  simp[] >> suspend "cons"
QED

Resume symbolic_frame_stmt_cond[assign]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >> IF_CASES_TAC >> simp[]
  >- (`!c dst t op. symbolic_frame R (compile_store_empty_slots c dst t op)` by
        (rpt gen_tac >> irule (cj 1 symbolic_frame_empty_slots) >>
         simp[symbolic_frame_slot_loops]) >>
      match_mp_tac symbolic_frame_bind >> simp[] >>
      gen_tac >> PairCases_on `x` >> simp[]) >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Resume symbolic_frame_stmt_cond[append]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  match_mp_tac symbolic_frame_bind >> conj_tac
  >- (irule symbolic_frame_target_reference >>
      simp[symbolic_frame_mapping_subscript, symbolic_frame_array_subscript]) >>
  gen_tac >> PairCases_on `x` >> simp[] >>
  `!xs. symbolic_frame R (compile_recheck_target cenv xs)` by
    (irule symbolic_frame_recheck_target >> simp[]) >>
  frame_tac
QED

Resume symbolic_frame_stmt_cond[extend]:
  rename1 `compile_stmt cenv _ _ (Extend target source)` >>
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  match_mp_tac symbolic_frame_bind >> conj_tac
  >- (irule symbolic_frame_target_reference >>
      simp[symbolic_frame_mapping_subscript, symbolic_frame_array_subscript]) >>
  gen_tac >> PairCases_on `x` >> simp[] >>
  Cases_on `lowered_value_type cenv source` >> simp[] >>
  rpt (CASE_TAC >> simp[]) >>
  `!xs. symbolic_frame R (compile_recheck_target cenv xs)` by
    (irule symbolic_frame_recheck_target >> simp[]) >>
  `!c src ty dt. symbolic_frame R (stage_extend_source c src ty dt)` by
    (rpt gen_tac >> irule symbolic_frame_stage_extend_source >>
     simp[symbolic_frame_slot_loops]) >>
  `!c src dst ty count trans.
    symbolic_frame R (compile_copy_elements_to_slots c src dst ty count trans)` by
    (rpt gen_tac >> irule symbolic_frame_extend_slot_copy >> simp[]) >>
  `!src dst n sl dl ctor imm.
    symbolic_frame R (compile_word_copy_loop_base src dst n sl dl ctor imm)` by
    (rpt gen_tac >> irule symbolic_frame_word_copy_base >>
     simp[symbolic_frame_ptr_store]) >>
  `!dst loc elem cap ty vv.
    symbolic_frame R (compile_extend_array cenv dst loc elem cap ty vv)` by
    (rpt gen_tac >> irule symbolic_frame_extend_array >> simp[]) >>
  frame_tac
QED

Resume symbolic_frame_stmt_cond[augassign]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[contextTheory.compile_ptr_store_def] >>
  Cases_on `cenv.ce_is_ctor` >> Cases_on `cenv.ce_imm_alloca` >>
  simp[contextTheory.compile_imm_store_word_def, comp_ignore_bind_def] >>
  match_mp_tac symbolic_frame_bind >> simp[]
QED

Resume symbolic_frame_stmt_cond[log]:
  `!es tys. symbolic_frame R (compile_ext_call_args compile_expr cenv [] tys es)` by
    (rpt gen_tac >> irule symbolic_frame_ext_call_args >> simp[]) >>
  `!rows. symbolic_frame R (compile_log_saved_topics cenv rows)` by
    (irule symbolic_frame_log_saved_topics >> simp[]) >>
  `!dst rows. symbolic_frame R (compile_abi_encode_values_to_buf cenv dst rows)` by
    (rpt gen_tac >> irule symbolic_frame_abi_encode_values_to_buf >> simp[]) >>
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> rename1 `SOME info` >> PairCases_on `info` >> simp[] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  disj2_tac >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[]
QED

Resume symbolic_frame_stmt_cond[return_none]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  Cases_on `cenv.ce_return_pc` >> simp[]
  >- (Cases_on `cenv.ce_ctor_exit_label` >> simp[] >>
      pairarg_tac >> simp[] >>
      match_mp_tac symbolic_frame_bind >> simp[]) >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  Cases_on `cenv.ce_ctor_exit_label` >> simp[] >> pairarg_tac >> simp[] >>
  match_mp_tac symbolic_frame_bind >> simp[]
QED

Resume symbolic_frame_stmt_cond[return_some]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac >> BETA_TAC >>
  Cases_on `cenv.ce_return_pc` >> simp[]
  >- suspend "external_return" >>
  rename1 `SOME loc` >> Cases_on `loc` >> simp[] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  suspend "external_return"
QED

Resume symbolic_frame_stmt_cond[external_return]:
  markerLib.RESUME_TAC >> (
  Cases_on `is_inf_bytestring_type ty`
  >- (Cases_on `cenv.ce_raw_return` >>
      simp[pairTheory.ELIM_UNCURRY, compile_external_inf_return_def,
           compile_bytestring_rounded_len_def, comp_bind_assoc, comp_ignore_bind_def,
           compile_alloc_dynamic_def] >>
      frame_tac >>
      rpt (BasicProvers.TOP_CASE_TAC >> frame_tac)) >>
  simp[] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[])
QED

Resume symbolic_frame_stmt_cond[if]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  simp[] >> suspend "if_get"
QED

Resume symbolic_frame_stmt_cond[iter]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  qpat_x_assum `!arr_ty isdyn count elem c ex inc. _` (assume_tac o SRULE []) >>
  irule symbolic_frame_bind >> reverse conj_tac
  >- rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  gen_tac >> BETA_TAC >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[]
QED

Resume symbolic_frame_stmt_cond[range]:
  simp[Once compile_stmt_def, comp_ignore_bind_def] >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  qpat_x_assum `!sgn c ex inc. _` (assume_tac o SRULE []) >>
  irule symbolic_frame_bind >> reverse conj_tac
  >- (Cases_on `start_e` >> simp[] >>
      Cases_on `end_e` >> simp[] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  gen_tac >> BETA_TAC >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  irule symbolic_frame_bind >> reverse conj_tac
  >- (Cases_on `start_e` >> simp[] >>
      Cases_on `end_e` >> simp[] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  gen_tac >> BETA_TAC >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[] >>
  irule symbolic_frame_bind >> reverse conj_tac
  >- (BasicProvers.TOP_CASE_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
  gen_tac >> BETA_TAC >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >> simp[]
QED

Resume symbolic_frame_stmt_cond[cons]:
  qpat_x_assum `!cs cenv. _ ==> symbolic_frame R (compile_stmt _ _ _ _)`
    (qspec_then `ARB with cs_current_insts := []`
       (assume_tac o SRULE [block_is_terminated_def])) >>
  qpat_x_assum `!cs cenv. _ ==> symbolic_frame R (compile_stmts _ _ _ _)`
    (qspec_then `ARB with cs_current_insts := []`
       (assume_tac o SRULE [block_is_terminated_def])) >>
  get_terminated_tac >>
  gen_tac >> Cases_on `b` >> simp[symbolic_frame_declare_stmt_local]
QED
Resume symbolic_frame_stmt_cond[if_get]:
  get_terminated_tac >> gen_tac >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  BETA_TAC >> get_terminated_tac >> gen_tac >>
  rpt (BETA_TAC >> match_mp_tac symbolic_frame_bind >> conj_tac >- simp[] >> gen_tac) >>
  simp[]
QED
Finalise symbolic_frame_stmt_cond

Theorem symbolic_frame_revert_with_reason:
  (!opc args. symbolic_frame R (emit_op opc args)) /\
  (!opc args. symbolic_frame R (emit_void opc args)) /\
  (!opc args outs. symbolic_frame R (emit_inst opc args outs)) /\
  (!n. symbolic_frame R (compile_alloc_buffer n)) /\
  (!c v. symbolic_frame R (unwrap_value c v)) ==>
  symbolic_frame R (compile_revert_with_reason cenv msg ty n)
Proof
  strip_tac >> simp[compile_revert_with_reason_def, comp_ignore_bind_def] >>
  rpt gen_tac >>
  rpt (BETA_TAC >> irule symbolic_frame_bind >> reverse conj_tac >- simp[] >> gen_tac) >> simp[]
QED

Theorem symbolic_frame_reason_message:
  (!c t e. symbolic_frame R (compile_expr c t e)) /\
  (!bs n. symbolic_frame R (compile_bytelike_literal bs n)) ==>
  symbolic_frame R (compile_reason_message cenv e)
Proof
  strip_tac >> Cases_on `e` >> simp[compile_reason_message_def] >>
  rename1 `Literal t l` >> Cases_on `t` >> simp[compile_reason_message_def] >>
  rename1 `BaseT b` >> Cases_on `b` >> simp[compile_reason_message_def] >>
  Cases_on `l` >> simp[compile_reason_message_def]
QED

Theorem symbolic_frame_internal_param_decls:
  (!opc args. symbolic_frame R (emit_op opc args)) ==>
  !params idx. symbolic_frame R (compile_internal_param_decls params idx)
Proof
  strip_tac >> Induct >> simp[compile_internal_param_decls_def] >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  simp[compile_internal_param_decls_def] >>
  rpt (match_mp_tac symbolic_frame_bind >> conj_tac >- frame_tac >>
       gen_tac >> BETA_TAC) >> frame_tac
QED

Theorem symbolic_frame_materialize_internal_params:
  (!opc args. symbolic_frame R (emit_op opc args)) /\
  (!opc args. symbolic_frame R (emit_void opc args)) ==>
  !params cenv. symbolic_frame R (materialize_internal_params cenv params)
Proof
  strip_tac >> Induct >> simp[materialize_internal_params_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `h1` >> simp[materialize_internal_params_def] >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >> simp[] >>
  Cases_on `x` >> simp[comp_ignore_bind_def] >>
  rpt (match_mp_tac symbolic_frame_bind >> conj_tac >- frame_tac >>
       gen_tac >> BETA_TAC) >> frame_tac
QED

Theorem symbolic_frame_emit_local_alloca:
  (!opc args outs. symbolic_frame R (emit_inst opc args outs)) ==>
  symbolic_frame R (emit_local_alloca cenv id)
Proof
  strip_tac >> simp[emit_local_alloca_def] >> rpt BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem symbolic_frame_range_bound_checks:
  (!opc args. symbolic_frame R (emit_op opc args)) /\
  (!opc args. symbolic_frame R (emit_void opc args)) ==>
  symbolic_frame R (compile_range_bound_checks a b c d s)
Proof
  strip_tac >> Cases_on `s` >> simp[compile_range_bound_checks_def, comp_ignore_bind_def] >>
  rpt gen_tac >>
  rpt (BETA_TAC >> irule symbolic_frame_bind >> reverse conj_tac >- simp[] >> gen_tac) >> simp[]
QED

Theorem symbolic_frame_return_unlock:
  (!k t v. symbolic_frame R (compile_nonreentrant_unlock k t v)) ==>
  symbolic_frame R (compile_return_unlock cenv)
Proof
  strip_tac >> simp[compile_return_unlock_def] >>
  pairarg_tac >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem symbolic_frame_store_at_loc:
  (!opc args. symbolic_frame R (emit_void opc args)) /\
  (!imm dst v. symbolic_frame R (compile_imm_store_word imm dst v)) ==>
  symbolic_frame R (compile_store_at_loc imm dst v loc)
Proof
  strip_tac >> Cases_on `loc` >> simp[compile_store_at_loc_def] >>
  rename1 `SOME l` >> Cases_on `l` >> simp[compile_store_at_loc_def]
QED

Theorem symbolic_frame_load_tuple_elements[simp]:
  (!opc args. symbolic_frame R (emit_op opc args)) ==>
  !tys cenv op off.
  symbolic_frame R (compile_load_tuple_elements cenv op tys off)
Proof
  strip_tac >> Induct >> simp[compile_load_tuple_elements_def]
QED

Theorem symbolic_frame_internal_return:
  (!opc args. symbolic_frame R (emit_op opc args)) /\
  (!opc args. symbolic_frame R (emit_void opc args)) /\
  (!opc args outs. symbolic_frame R (emit_inst opc args outs)) /\
  (!c v b t s. symbolic_frame R (compile_store_memory c v b t s)) ==>
  symbolic_frame R (compile_internal_return cenv rv rpc n ty sty tys rb)
Proof
  strip_tac >> Cases_on `tys` >> simp[compile_internal_return_def, comp_ignore_bind_def] >>
  rpt (FIRST [CHANGED_TAC (simp[]),
    irule symbolic_frame_bind >> reverse conj_tac >- simp[] >> gen_tac,
    BasicProvers.TOP_CASE_TAC])
QED

Theorem symbolic_frame_tuple_store_all:
  (!opc args. symbolic_frame R (emit_void opc args)) /\
  (!c bt. symbolic_frame R (compile_get_target_ptr compile_expr c bt)) /\
  (!i b v. symbolic_frame R (compile_imm_store_word i b v)) /\
  (!c b l v p sl t s n.
    symbolic_frame R (compile_assign_value c b l v p sl t s n)) ==>
  !tys targets vals cenv.
    symbolic_frame R (compile_tuple_store_all cenv tys targets vals)
Proof
  strip_tac >> Induct >> Cases_on `targets` >> Cases_on `vals` >>
  simp[compile_tuple_store_all_def, comp_ignore_bind_def] >> rpt gen_tac >>
  rename1 `compile_tuple_store_all env (src::srctys) (tgt::tgts) (value::values)` >>
  Cases_on `tgt` >> simp[compile_tuple_store_all_def, comp_ignore_bind_def] >>
  rpt (FIRST [CHANGED_TAC (simp[symbolic_frame_store_at_loc]),
    irule symbolic_frame_bind >> reverse conj_tac >- simp[] >> gen_tac,
    BasicProvers.TOP_CASE_TAC])
QED

Theorem symbolic_frame_iter_elem_copy:
  (!opc args. symbolic_frame R (emit_op opc args)) /\
  (!opc args. symbolic_frame R (emit_void opc args)) /\
  (!v b n l. symbolic_frame R (compile_slot_to_memory v b n l)) /\
  (!ctor i l v. symbolic_frame R (compile_ptr_load ctor i l v)) /\
  (!ctor i v b n k. symbolic_frame R (compile_imm_copy_to_memory ctor i v b n k)) /\
  (!a b n. symbolic_frame R (compile_copy_memory a b n)) /\
  (!c v b t s. symbolic_frame R (compile_store_memory c v b t s)) ==>
  symbolic_frame R (compile_iter_elem_copy cenv a b n loc slot ty sty)
Proof
  strip_tac >> simp[compile_iter_elem_copy_def, comp_ignore_bind_def] >>
  rpt (FIRST [CHANGED_TAC (simp[]),
    irule symbolic_frame_bind >> reverse conj_tac >- simp[] >> gen_tac,
    BasicProvers.TOP_CASE_TAC])
QED

Theorem symbolic_frame_declare_local:
  (symbolic_frame R fresh_var) ==>
  symbolic_frame R (declare_local cenv id ty)
Proof
  strip_tac >> simp[declare_local_def] >> IF_CASES_TAC >> simp[]
QED
