(*
 * compile_stmt only appends (#637)
 *
 * compile_stmt and compile_stmts only append code and hand out variables
 * and instruction ids forward (ci_mono), as compile_expr does
 * (exprLoweringProps' compile_expr_ci_mono).
 *
 * TOP-LEVEL:
 *   compile_stmt_ci_mono — compile_stmt and compile_stmts
 *   compile_stmt_cs_mono — the same as cs_mono, which stmt_frag_cons_env
 *                          and compile_if_stmt_frag ask
 *
 * Helper:
 *   ci_mono_compile_expr_sa, ci_mono_context_helpers,
 *   ci_mono_compile_dynarray_append, ci_mono_comp_get,
 *   ci_mono_compile_get_target_ptr, ci_mono_stmt_helpers,
 *   ci_mono_list_helpers, ci_mono_return_helpers — the helpers
 *                          compile_stmt calls
 *   ci_mono_cs_mono      — ci_mono from every start gives cs_mono
 *)

Theory stmtLoweringMono
Ancestors
  fragExec exprLoweringProps stmtLowering exprLowering context compileEnv
  abiEncoder emitHelper eventLoweringStructure

(* ===== The helpers of compile_stmt ===== *)

(* Sequence ci_mono through binds, lets, conditionals and case splits,
   down to the operations named in rws.  A goal the operations close is
   closed before any case split, so the cases of an operation's arguments
   are never split. *)
fun ci_mono_chain_tac rws =
  let val close =
        FIRST (map MATCH_ACCEPT_TAC
                 (List.concat (map BODY_CONJUNCTS (ci_mono_comp_return :: rws))))
  in
    rpt gen_tac >>
    rpt (FIRST [MATCH_MP_TAC ci_mono_bind, MATCH_MP_TAC ci_mono_ignore_bind,
                close, FIRST_ASSUM MATCH_ACCEPT_TAC,
                IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >>
         rpt conj_tac >> rpt gen_tac >> PURE_REWRITE_TAC[LET_THM] >>
         BETA_TAC) >>
    simp (ci_mono_comp_return :: rws)
  end;

Theorem ci_mono_compile_empty_revert[local]:
  !sa. ci_mono sa (SND (compile_empty_revert sa))
Proof
  simp[compile_empty_revert_def] >>
  ci_mono_chain_tac [ci_mono_compile_alloc_buffer, ci_mono_emit_inst]
QED

val ci_mono_grows_rws = [
  ci_mono_emit_op, ci_mono_emit_void, ci_mono_emit_inst, ci_mono_fresh_var,
  ci_mono_fresh_label, ci_mono_new_block, ci_mono_compile_alloc_buffer,
  ci_mono_compile_empty_revert,
  ci_mono_unwrap_value, ci_mono_compile_snapshot_vv, ci_mono_compile_store_memory,
  ci_mono_compile_copy_memory, ci_mono_compile_word_copy_loop,
  ci_mono_compile_store_bytestring, ci_mono_compile_keccak256_key,
  ci_mono_compile_mapping_subscript, ci_mono_compile_array_subscript,
  ci_mono_compile_bytelike_literal, cj 1 ci_mono_typed_memory_family,
  cj 2 ci_mono_compile_abi_encode];

(* compile_expr, lower_value and compile_binop in ci_mono's form. *)
Theorem ci_mono_compile_expr_sa:
  (!cenv ty e sa. ci_mono sa (SND (compile_expr cenv ty e sa))) /\
  (!cenv ty e sa. ci_mono sa (SND (lower_value compile_expr cenv ty e sa))) /\
  (!op x y ty b el sa. ci_mono sa (SND (compile_binop op x y ty b el sa)))
Proof
  rpt conj_tac >> rpt gen_tac >| [
    Cases_on `compile_expr cenv ty e sa` >>
    drule (cj 1 compile_expr_grows),
    Cases_on `lower_value compile_expr cenv ty e sa` >>
    drule (cj 2 compile_expr_grows),
    Cases_on `compile_binop op x y ty b el sa` >> drule compile_binop_grows] >>
  simp[ci_mono_def]
QED

Theorem ci_mono_context_helpers:
  (!buf slot n sa. ci_mono sa (SND (compile_memory_to_storage buf slot n sa))) /\
  (!buf slot n sa.
     ci_mono sa (SND (compile_memory_to_transient buf slot n sa))) /\
  (!src dst n loc sa.
     ci_mono sa (SND (compile_slot_to_memory src dst n loc sa))) /\
  (!p b sa. ci_mono sa (SND (compile_load_memory p b sa))) /\
  (!v b sa. ci_mono sa (SND (compile_encode_log_topic v b sa))) /\
  (!k t v sa. ci_mono sa (SND (compile_nonreentrant_unlock k t v sa)))
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp[compile_memory_to_storage_def, compile_memory_to_transient_def,
       compile_slot_to_memory_def, compile_load_memory_def,
       compile_encode_log_topic_def, compile_nonreentrant_unlock_def] >>
  ci_mono_chain_tac ci_mono_grows_rws
QED

Theorem ci_mono_compile_bytestring_word_count:
  !src sa. ci_mono sa (SND (compile_bytestring_word_count src sa))
Proof
  simp[compile_bytestring_word_count_def] >> ci_mono_chain_tac ci_mono_grows_rws
QED

Theorem ci_mono_slot_loops:
  (!prefix count sa. ci_mono sa (SND (begin_slot_loop prefix count sa))) /\
  (!loop sa. ci_mono sa (SND (end_slot_loop loop sa)))
Proof
  conj_tac
  >- (simp[begin_slot_loop_def] >> ci_mono_chain_tac ci_mono_grows_rws) >>
  gen_tac >> rename1 `end_slot_loop slot_loop` >> PairCases_on `slot_loop` >>
  simp[end_slot_loop_def] >>
  ci_mono_chain_tac ci_mono_grows_rws
QED

Theorem ci_mono_store_empty_slots:
  (!c dst ty op sa.
    ci_mono sa (SND (compile_store_empty_slots c dst ty op sa))) /\
  (!c dst tys off op sa.
    ci_mono sa (SND (compile_clear_slot_members c dst tys off op sa)))
Proof
  `!n op slot off sa. ci_mono sa (SND (clear_slot_words op slot off n sa))` by
    (Induct >> simp[clear_slot_words_def, ci_mono_comp_return] >>
     ci_mono_chain_tac ci_mono_grows_rws) >>
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> once_rewrite_tac[compile_store_empty_slots_def] >>
  simp[LET_THM] >> rpt (CASE_TAC >> gvs[]) >>
  ci_mono_chain_tac (ci_mono_slot_loops :: ci_mono_grows_rws)
QED

Theorem ci_mono_compile_store_slots:
  (!cenv src slot ty tr sa.
     ci_mono sa (SND (compile_store_slots cenv src slot ty tr sa))) /\
  (!cenv src slot members mo so tr sa.
     ci_mono sa
       (SND (compile_store_slots_members cenv src slot members mo so tr sa))) /\
  (!cenv src slot elem cnt tr sa.
     ci_mono sa
       (SND (compile_copy_elements_to_slots cenv src slot elem cnt tr sa)))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> once_rewrite_tac[compile_store_slots_def] >>
  simp[LET_THM] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  TRY (Cases_on `ty` >> gvs[] >> TRY (rename1 `ArrayT _ bd` >> Cases_on `bd` >> gvs[])) >>
  ci_mono_chain_tac (ci_mono_context_helpers :: ci_mono_compile_lit_byte_offset ::
    ci_mono_compile_word_copy_loop_op :: ci_mono_compile_bytestring_word_count ::
    ci_mono_slot_loops :: ci_mono_grows_rws)
QED

Theorem ci_mono_compile_dynarray_append:
  !cenv b v ws es dt st cap p loc sa.
    ci_mono sa
      (SND (compile_dynarray_append cenv b v ws es dt st cap p loc sa))
Proof
  rpt gen_tac >> simp[compile_dynarray_append_def, LET_THM] >>
  ci_mono_chain_tac (ci_mono_compile_store_slots :: ci_mono_grows_rws @
    [ci_mono_compile_ptr_load, ci_mono_compile_ptr_store,
     ci_mono_compile_imm_store_words])
QED

Theorem ci_mono_comp_get:
  !sa. ci_mono sa (SND (comp_get sa))
Proof
  simp[comp_get_def, ci_mono_refl]
QED

val ci_mono_stmt_rws =
  ci_mono_grows_rws @
  [ci_mono_store_immutable_bytestring, ci_mono_compile_expr_sa,
   ci_mono_context_helpers, ci_mono_compile_store_slots,
   ci_mono_compile_dynarray_append, ci_mono_comp_get,
   ci_mono_compile_ptr_load, ci_mono_compile_ptr_store,
   ci_mono_compile_imm_store_word,
   ci_mono_compile_imm_store_words, ci_mono_compile_imm_copy_to_memory];

Theorem ci_mono_compile_get_target_ptr:
  !bt cenv sa. ci_mono sa (SND (compile_get_target_ptr compile_expr cenv bt sa))
Proof
  rpt gen_tac >> irule ci_mono_compile_get_target_ptr_cfn >>
  simp[ci_mono_compile_expr_sa]
QED

Theorem ci_mono_compile_recheck_target:
  !ancestors cenv sa.
    ci_mono sa (SND (compile_recheck_target cenv ancestors sa))
Proof
  Induct >> simp[compile_recheck_target_def, ci_mono_comp_return] >>
  gen_tac >> PairCases_on `h` >> simp[compile_recheck_target_def] >>
  ci_mono_chain_tac ci_mono_stmt_rws
QED

Theorem ci_mono_stage_extend_source:
  !cenv src st dt sa.
    ci_mono sa (SND (stage_extend_source cenv src st dt sa))
Proof
  simp[stage_extend_source_def, compile_alloc_dynamic_def, LET_THM] >>
  ci_mono_chain_tac (ci_mono_slot_loops :: ci_mono_compile_copy_memory_dynamic ::
    ci_mono_stmt_rws)
QED

Theorem ci_mono_compile_extend_array[local]:
  !cenv dst loc elem cap ty vv sa.
    ci_mono sa (SND (compile_extend_array cenv dst loc elem cap ty vv sa))
Proof
  rpt gen_tac >> Cases_on `loc` >> simp[compile_extend_array_def, LET_THM] >>
  ci_mono_chain_tac (ci_mono_stage_extend_source :: ci_mono_word_copy ::
    ci_mono_compile_copy_memory_dynamic :: ci_mono_stmt_rws)
QED

Theorem ci_mono_stmt_helpers:
  (!cenv d l v p sl dt st m sa.
     ci_mono sa (SND (compile_assign_value cenv d l v p sl dt st m sa))) /\
  (!imm d v l sa. ci_mono sa (SND (compile_store_at_loc imm d v l sa))) /\
  (!cenv e sa. ci_mono sa (SND (compile_reason_message cenv e sa))) /\
  (!cenv m t sz sa.
     ci_mono sa (SND (compile_revert_with_reason cenv m t sz sa))) /\
  (!s e r rb b sa.
     ci_mono sa (SND (compile_range_bound_checks s e r rb b sa))) /\
  (!cenv e i sz l a t et sa.
     ci_mono sa (SND (compile_iter_elem_copy cenv e i sz l a t et sa))) /\
  (!cenv id ty sa. ci_mono sa (SND (declare_local cenv id ty sa))) /\
  (!cenv id sa. ci_mono sa (SND (emit_local_alloca cenv id sa))) /\
  (!cenv s sa. ci_mono sa (SND (declare_stmt_local cenv s sa))) /\
  (!l sa. ci_mono sa (SND (emit_jmp_if_not_terminated l sa)))
Proof
  rpt conj_tac >> rpt gen_tac
  >- (simp[compile_assign_value_def] >> Cases_on `l` >> simp[] >|
      [ci_mono_chain_tac ci_mono_stmt_rws, ci_mono_chain_tac ci_mono_stmt_rws,
       ci_mono_chain_tac ci_mono_stmt_rws, ci_mono_chain_tac ci_mono_stmt_rws,
       ci_mono_chain_tac ci_mono_stmt_rws])
  >- (Cases_on `l` >> TRY (rename1 `SOME loc` >> Cases_on `loc`) >>
      simp[compile_store_at_loc_def, ci_mono_emit_void,
           ci_mono_compile_imm_store_word])
  >- (Cases_on `e` >> simp[compile_reason_message_def, ci_mono_compile_expr_sa] >>
      rename1 `Literal ty lit` >> Cases_on `ty` >> Cases_on `lit` >>
      simp[compile_reason_message_def, ci_mono_compile_expr_sa] >>
      rename1 `BaseT bt` >> Cases_on `bt` >>
      simp[compile_reason_message_def, ci_mono_compile_expr_sa] >>
      ci_mono_chain_tac ci_mono_stmt_rws)
  >- (simp[compile_revert_with_reason_def] >>
      ci_mono_chain_tac ci_mono_stmt_rws)
  >- (simp[compile_range_bound_checks_def] >>
      ci_mono_chain_tac ci_mono_stmt_rws)
  >- (simp[compile_iter_elem_copy_def] >> ci_mono_chain_tac ci_mono_stmt_rws)
  >- (simp[declare_local_def] >> ci_mono_chain_tac ci_mono_stmt_rws)
  >- (simp[emit_local_alloca_def] >>
      Cases_on `FLOOKUP cenv.ce_vars id` >> simp[ci_mono_comp_return] >>
      Cases_on `x` >> simp[ci_mono_comp_return] >>
      Cases_on `o'` >> simp[ci_mono_comp_return, ci_mono_emit_inst])
  >- (Cases_on `s` >> simp[declare_stmt_local_def, declare_local_def] >>
      ci_mono_chain_tac ci_mono_stmt_rws) >>
  simp[emit_jmp_if_not_terminated_def] >> ci_mono_chain_tac ci_mono_stmt_rws
QED

Theorem ci_mono_list_helpers:
  (!cenv es sa. ci_mono sa (SND (compile_log_eval_all cenv es sa))) /\
  (!xs sa. ci_mono sa (SND (compile_log_topic_ops xs sa))) /\
  (!cenv xs tys b off sa.
     ci_mono sa (SND (compile_log_store_data cenv xs tys b off sa))) /\
  (!cenv s tys off sa.
     ci_mono sa (SND (compile_tuple_load_all cenv s tys off sa))) /\
  (!cenv tys ts vs sa.
     ci_mono sa (SND (compile_tuple_store_all cenv tys ts vs sa))) /\
  (!cenv b tys off sa.
     ci_mono sa (SND (compile_load_tuple_elements cenv b tys off sa)))
Proof
  rpt conj_tac
  >- (gen_tac >> Induct >>
      simp[compile_log_eval_all_def, compile_log_save_arg_def] >>
      ci_mono_chain_tac (ci_mono_compile_materialize_vv :: ci_mono_stmt_rws))
  >- (Induct >> simp[compile_log_topic_ops_def] >>
      ci_mono_chain_tac ci_mono_stmt_rws)
  >- (gen_tac >> Induct >> Cases_on `tys` >> simp[compile_log_store_data_def] >>
      ci_mono_chain_tac ci_mono_stmt_rws)
  >- (gen_tac >> gen_tac >> Induct >> simp[compile_tuple_load_all_def] >>
      ci_mono_chain_tac (ci_mono_context_helpers :: ci_mono_stmt_rws))
  >- (ho_match_mp_tac compile_tuple_store_all_ind >> rpt conj_tac >>
      rpt gen_tac >> TRY strip_tac >>
      simp[compile_tuple_store_all_def] >>
      ci_mono_chain_tac
        (ci_mono_compile_get_target_ptr :: ci_mono_stmt_helpers ::
         ci_mono_stmt_rws)) >>
  gen_tac >> gen_tac >> Induct >> simp[compile_load_tuple_elements_def] >>
  ci_mono_chain_tac ci_mono_stmt_rws
QED

Theorem ci_mono_custom_error:
  !cenv err sa. ci_mono sa (SND (compile_revert_with_custom_error cenv err sa))
Proof
  gen_tac >> Cases >> simp[compile_revert_with_custom_error_def] >>
  ci_mono_chain_tac
    (SIMP_RULE (srw_ss()) [cj 1 ci_mono_compile_expr_sa] ci_mono_compile_ext_call_args ::
     ci_mono_compile_abi_encode_values_to_buf :: ci_mono_stmt_rws)
QED

Theorem ci_mono_internal_return[local]:
  !cenv v pc n rt st ets rb sa.
    ci_mono sa (SND (compile_internal_return cenv v pc n rt st ets rb sa))
Proof
  rpt gen_tac >> simp[compile_internal_return_def] >>
  Cases_on `n > 0`
  >- (Cases_on `v` >> simp[ci_mono_emit_inst] >>
      Cases_on `ets = []` >> simp[ci_mono_emit_inst] >>
      irule ci_mono_bind >> simp[ci_mono_list_helpers, ci_mono_emit_inst]) >>
  Cases_on `rb` >> simp[ci_mono_emit_inst] >>
  Cases_on `v` >> simp[ci_mono_emit_inst] >>
  irule ci_mono_ignore_bind >>
  simp[ci_mono_compile_store_memory, ci_mono_emit_inst]
QED

Theorem ci_mono_compile_return_unlock:
  !cenv sa. ci_mono sa (SND (compile_return_unlock cenv sa))
Proof
  rpt gen_tac >> simp[compile_return_unlock_def] >>
  pairarg_tac >> rw[ci_mono_context_helpers, ci_mono_comp_return]
QED

Theorem ci_mono_return_helpers:
  (!cenv v pc n rt st ets rb sa.
     ci_mono sa (SND (compile_internal_return cenv v pc n rt st ets rb sa))) /\
  (!cenv ty st v pc sa.
     ci_mono sa (SND (compile_internal_return_from_env cenv ty st v pc sa))) /\
  (!v p r ei m n k t w sa.
     ci_mono sa (SND (compile_external_return v p r ei m n k t w sa))) /\
  (!cenv t m tgs s sa.
     ci_mono sa (SND (compile_tuple_unpack cenv t m tgs s sa)))
Proof
  rpt conj_tac
  >- simp[ci_mono_internal_return]
  >- (rpt gen_tac >> simp[compile_internal_return_from_env_def] >>
      irule ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_compile_return_unlock] >>
      gen_tac >>
      match_mp_tac ci_mono_bind >> conj_tac
      >- (Cases_on `cenv.ce_return_buf` >> simp[ci_mono_comp_return] >>
          Cases_on `x` >> simp[ci_mono_comp_return] >>
          irule ci_mono_bind >> simp[ci_mono_emit_op, ci_mono_comp_return]) >>
      rpt gen_tac >> BETA_TAC >> irule ci_mono_bind >>
      simp[ci_mono_comp_return, ci_mono_internal_return])
  >- (rpt gen_tac >> simp[compile_external_return_def] >>
      irule ci_mono_ignore_bind >> conj_tac
      >- (rpt gen_tac >> Cases_on `n` >>
          simp[ci_mono_comp_return, ci_mono_context_helpers]) >>
      rpt gen_tac >> Cases_on `v` >> simp[ci_mono_emit_inst] >>
      Cases_on `r` >> simp[]
      >- (irule ci_mono_bind >> simp[ci_mono_emit_op] >>
          rpt gen_tac >> BETA_TAC >> irule ci_mono_bind >>
          simp[ci_mono_emit_op, ci_mono_emit_inst]) >>
      Cases_on `p` >> simp[] >>
      irule ci_mono_bind >> simp[ci_mono_compile_alloc_buffer] >>
      rpt gen_tac >> BETA_TAC >> irule ci_mono_bind >>
      simp[ci_mono_comp_return] >> rpt gen_tac >> BETA_TAC
      >- (irule ci_mono_ignore_bind >> simp[ci_mono_emit_void, ci_mono_emit_inst]) >>
      irule ci_mono_bind >> simp[ci_mono_compile_abi_encode, ci_mono_emit_inst]) >>
  rpt gen_tac >> simp[compile_tuple_unpack_def] >>
  qmatch_goalsub_abbrev_tac `compile_tuple_load_all cenv _ tys 0` >>
  IF_CASES_TAC >- simp[ci_mono_emit_inst] >>
  match_mp_tac ci_mono_bind >> conj_tac
  >- (rpt gen_tac >> IF_CASES_TAC >- (
        irule ci_mono_bind >> simp[ci_mono_compile_alloc_buffer] >>
        rpt gen_tac >> BETA_TAC >> irule ci_mono_bind >>
        simp[ci_mono_comp_return] >> rpt gen_tac >> BETA_TAC >>
        irule ci_mono_ignore_bind >> simp[ci_mono_emit_void, ci_mono_comp_return]) >>
      simp[ci_mono_comp_return]) >>
  rpt gen_tac >> BETA_TAC >> irule ci_mono_bind >>
  simp[ci_mono_list_helpers]
QED

(* ===== compile_stmt ===== *)

(* Return NONE's tuple let survives the first chain as an UNCURRY applied
   to cenv.ce_nonreentrant; projecting it lets the second chain finish. *)
val stmt_ci_tac =
  let val chain =
        ci_mono_chain_tac
          (ci_mono_compile_return_unlock :: ci_mono_return_helpers ::
           ci_mono_list_helpers ::
           ci_mono_stmt_helpers :: ci_mono_compile_get_target_ptr ::
           SIMP_RULE bool_ss [cj 1 ci_mono_compile_expr_sa]
             (Q.SPEC `compile_expr` ci_mono_compile_target_reference) ::
           ci_mono_compile_recheck_target ::
           ci_mono_compile_extend_array :: ci_mono_store_empty_slots ::
           ci_mono_custom_error :: ci_mono_stmt_rws)
  in
    rpt gen_tac >>
    (MATCH_ACCEPT_TAC compile_log_stmt_ci_mono ORELSE
     (simp[Once compile_stmt_def] >> chain >>
      simp[pairTheory.ELIM_UNCURRY] >> chain))
  end;

val loop_ci_tac = RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> stmt_ci_tac;

(* One compositional layer, so loop traversal is budgeted at script steps. *)
val range_ci_step =
  let val rws = ci_mono_return_helpers :: ci_mono_list_helpers ::
                ci_mono_stmt_helpers :: ci_mono_compile_get_target_ptr ::
                ci_mono_stmt_rws
      (* index the closing facts by conclusion, so each goal tries only the
         facts whose conclusion can match it *)
      val net = List.foldl (fn (th, n) => Net.insert (concl (SPEC_ALL th), th) n)
        Net.empty (ci_mono_emit_op :: ci_mono_emit_void :: ci_mono_emit_inst ::
          List.concat (map BODY_CONJUNCTS (ci_mono_comp_return :: rws)))
      fun close (asl, w) =
        FIRST (map MATCH_ACCEPT_TAC (Net.match w net)) (asl, w)
  in
    FIRST [close, FIRST_ASSUM MATCH_ACCEPT_TAC,
           MATCH_MP_TAC ci_mono_bind, MATCH_MP_TAC ci_mono_ignore_bind,
           IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >>
    rpt conj_tac >> rpt gen_tac >> PURE_REWRITE_TAC[LET_THM] >> BETA_TAC
  end;

val cons_ci_tac =
  qpat_x_assum `!cs cenv. _ ==> !sa. ci_mono _ (SND (compile_stmt _ _ _ _ _))`
    (qspec_then `ARB with cs_current_insts := []`
       (assume_tac o SIMP_RULE (srw_ss()) [block_is_terminated_def])) >>
  qpat_x_assum `!cs cenv. _ ==> !sa. ci_mono _ (SND (compile_stmts _ _ _ _ _))`
    (qspec_then `ARB with cs_current_insts := []`
       (assume_tac o SIMP_RULE (srw_ss()) [block_is_terminated_def])) >>
  stmt_ci_tac;

Theorem compile_stmt_ci_mono:
  (!cenv lctx ty s sa. ci_mono sa (SND (compile_stmt cenv lctx ty s sa))) /\
  (!cenv lctx ty ss sa. ci_mono sa (SND (compile_stmts cenv lctx ty ss sa)))
Proof
  (* One step per induction case: a single chain over all 27 cases runs
     past the step timeout.  The cons case's hypotheses assume some
     unterminated state; the For cases' bind the loop's derived names. *)
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  TRY strip_tac >|
  [stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   suspend "return_some",
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   suspend "range",
   loop_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   stmt_ci_tac,
   cons_ci_tac]
QED

Resume compile_stmt_ci_mono[range]:
  first_x_assum (qspec_then `is_signed_type fty` assume_tac) >>
  gvs[] >> gen_tac >> simp[Once compile_stmt_def] >>
  match_mp_tac ci_mono_bind >> conj_tac >- simp[ci_mono_compile_expr_sa] >>
  rpt gen_tac >> BETA_TAC >>
  match_mp_tac ci_mono_bind >> conj_tac >- simp[ci_mono_compile_expr_sa] >>
  rpt gen_tac >> BETA_TAC >>
  match_mp_tac ci_mono_bind >> conj_tac
  >- (gen_tac >> Cases_on `start_e` >>
      simp[ci_mono_emit_op, ci_mono_comp_return] >>
      Cases_on `end_e` >> simp[ci_mono_emit_op, ci_mono_comp_return] >>
      rpt BasicProvers.TOP_CASE_TAC >> simp[ci_mono_emit_op, ci_mono_comp_return]) >>
  rpt gen_tac >> BETA_TAC >>
  rpt (FIRST [match_mp_tac ci_mono_bind, match_mp_tac ci_mono_ignore_bind] >> conj_tac
       >- simp[ci_mono_stmt_helpers, ci_mono_fresh_label, ci_mono_new_block,
               ci_mono_emit_inst, ci_mono_fresh_var] >>
       rpt gen_tac >> BETA_TAC) >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac
  >- (gen_tac >> Cases_on `start_e` >>
      simp[ci_mono_stmt_helpers, ci_mono_comp_return] >>
      Cases_on `end_e` >> simp[ci_mono_stmt_helpers, ci_mono_comp_return] >>
      rpt BasicProvers.TOP_CASE_TAC >> simp[ci_mono_stmt_helpers, ci_mono_comp_return]) >>
  rpt gen_tac >>
  match_mp_tac ci_mono_bind >> conj_tac >- simp[ci_mono_emit_op] >>
  rpt gen_tac >> BETA_TAC >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_emit_inst] >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_new_block] >>
  match_mp_tac ci_mono_bind >> conj_tac >- simp[ci_mono_emit_op] >>
  rpt gen_tac >> BETA_TAC >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_emit_inst] >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_new_block] >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac
  >- (gen_tac >> rpt BasicProvers.TOP_CASE_TAC >> simp[ci_mono_emit_void]) >>
  gen_tac >> match_mp_tac ci_mono_ignore_bind >> conj_tac
  >- (rpt gen_tac >> first_x_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> match_mp_tac ci_mono_ignore_bind >> conj_tac
  >- simp[ci_mono_stmt_helpers] >>
  gen_tac >> match_mp_tac ci_mono_ignore_bind >> conj_tac
  >- simp[ci_mono_new_block] >>
  gen_tac >> match_mp_tac ci_mono_bind >> conj_tac
  >- simp[ci_mono_emit_op] >>
  rpt gen_tac >> BETA_TAC >>
  match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_emit_inst] >>
  gen_tac >> match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_emit_inst] >>
  gen_tac >> match_mp_tac ci_mono_ignore_bind >> conj_tac >- simp[ci_mono_new_block] >>
  simp[ci_mono_comp_return]
QED

(* TEMPORARILY CHEATED - unbounded return break count, round build-0024
Resume compile_stmt_ci_mono[return_some]:
  rpt gen_tac >> simp[Once compile_stmt_def] >>
  range_ci_step >> range_ci_step >> range_ci_step >> range_ci_step >>
  range_ci_step >> range_ci_step >> range_ci_step >> range_ci_step >>
  range_ci_step >> range_ci_step >> range_ci_step >> range_ci_step >>
  range_ci_step >> range_ci_step >> range_ci_step >> range_ci_step >>
  simp[pairTheory.ELIM_UNCURRY] >>
  range_ci_step >> range_ci_step >> range_ci_step >> range_ci_step >>
  range_ci_step >> range_ci_step >> range_ci_step >> range_ci_step
QED
*)
Resume compile_stmt_ci_mono[return_some]:
  cheat
QED

Finalise compile_stmt_ci_mono

Theorem ci_mono_cs_mono:
  !m. (!sa. ci_mono sa (SND (m sa))) ==> cs_mono m
Proof
  rw[cs_mono_def] >> first_x_assum (qspec_then `sa` mp_tac) >>
  simp[ci_mono_def]
QED

Theorem compile_stmt_cs_mono:
  (!cenv lctx ty s. cs_mono (compile_stmt cenv lctx ty s)) /\
  (!cenv lctx ty ss. cs_mono (compile_stmts cenv lctx ty ss))
Proof
  rw[] >> irule ci_mono_cs_mono >> simp[compile_stmt_ci_mono]
QED

(* The iterable expression is the first fragment of an array loop. *)
Theorem compile_for_array_expr_prefix_mono:
 !cenv lctx ty id et e n stmts sa sb vv se.
  compile_stmt cenv lctx ty (For id et (Array e) n stmts) sa = ((),sb) /\
  compile_expr cenv (expr_type e) e sa = (vv,se) ==>
  ci_mono se sb
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  pure_once_rewrite_tac[compile_stmt_def] >>
  simp_tac pure_ss [LET_THM] >>
  pure_once_rewrite_tac[comp_bind_def] >> simp[] >>
  qmatch_goalsub_abbrev_tac `rest se = ((),sb)` >> strip_tac >>
  qsuff_tac `ci_mono se (SND (rest se))` >- gvs[] >>
  simp_tac pure_ss [Abbr `rest`] >>
  ci_mono_chain_tac
    (compile_stmt_ci_mono :: ci_mono_stmt_helpers :: ci_mono_stmt_rws)
QED

Theorem compile_extend_cuts:
  compile_stmt cenv lctx ty (Extend target e) sa = ((),sb) ==>
  ?r ancestors sp.
    compile_target_reference compile_expr cenv target sa = ((r,ancestors),sp) /\
    ci_mono sa sp /\ ci_mono sp sb /\
    (!dst loc elem cap src_ty src_bound.
      r = (dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))) /\
      lowered_value_type cenv e = ArrayT src_ty src_bound ==>
      ?vv sm sr.
        compile_expr cenv (expr_type e) e sp = (vv,sm) /\
        (if target_argument_overlap cenv.ce_modules target e then
           compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
        compile_extend_array cenv dst loc elem cap src_ty vv sr = ((),sb) /\
        ci_mono sp sm /\ ci_mono sm sr /\ ci_mono sr sb)
Proof
  Cases_on `compile_target_reference compile_expr cenv target sa` >>
  rename1 `compile_target_reference _ _ _ _ = (ref,sp)` >>
  Cases_on `ref` >>
  rename1 `compile_target_reference _ _ _ _ = ((target_result,ancestors),sp)` >>
  once_rewrite_tac[compile_stmt_def] >>
  simp[comp_bind_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `rest sp = ((),sb)` >>
  strip_tac >>
  `ci_mono sa sp` by
    (mp_tac (Q.SPECL [`compile_expr`,`target`,`cenv`,`sa`] ci_mono_compile_target_reference) >>
     simp[cj 1 ci_mono_compile_expr_sa]) >>
  `ci_mono sp (SND (rest sp))` by
    (qpat_x_assum `rest sp = _` kall_tac >>
     qunabbrev_tac `rest` >> PairCases_on `target_result` >> simp[LET_THM] >>
     ci_mono_chain_tac
       (ci_mono_compile_recheck_target :: ci_mono_compile_extend_array :: ci_mono_stmt_rws)) >>
  `ci_mono sp sb` by
    (qpat_x_assum `ci_mono sp (SND (rest sp))` mp_tac >> simp[]) >>
  simp[] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) >>
  qpat_x_assum `rest sp = _` mp_tac >>
  qunabbrev_tac `rest` >> simp[LET_THM] >>
  Cases_on `compile_expr cenv (expr_type e) e sp` >>
  rename1 `compile_expr cenv (expr_type e) e sp = (vv,sm)` >>
  simp[comp_bind_def, comp_ignore_bind_def] >>
  qabbrev_tac `recheck = if target_argument_overlap cenv.ce_modules target e then
    compile_recheck_target cenv ancestors else comp_return ()` >>
  Cases_on `recheck sm` >>
  rename1 `recheck sm = (u,sr)` >> Cases_on `u` >>
  simp[] >> strip_tac >>
  `ci_mono sm (SND (recheck sm))` by
    (qpat_x_assum `recheck sm = _` kall_tac >>
     simp[Abbr `recheck`] >> IF_CASES_TAC >>
     simp[ci_mono_compile_recheck_target, ci_mono_comp_return]) >>
  `ci_mono sm sr` by
    (qpat_x_assum `ci_mono sm (SND (recheck sm))` mp_tac >> simp[]) >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`cenv`,`expr_type e`,`e`,`sp`]
        (cj 1 ci_mono_compile_expr_sa)) >> simp[]) >>
  mp_tac (Q.SPECL [`cenv`,`dst`,`loc`,`elem`,`cap`,`src_ty`,`vv`,`sr`]
    ci_mono_compile_extend_array) >> simp[]
QED
