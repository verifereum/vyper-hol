(* Statements use unrestricted expression preservation for conditions,
   assignment places and declaration initializers. *)
Theory runtimePeakMemoryStmtAll
Ancestors
  runtimePeakMemoryExprAll runtimePeakMemoryStmt runtimePeakMemoryControl
  runtimePeakMemoryStmtOps runtimePeakMemoryExpr runtimePeakMemoryBuiltins
  runtimePeakMemoryCode runtimePeakMemoryAbi
  entryStatementStoreCode stmtLowering exprLowering compileEnv context
  emitHelper venomInst vyperAST list pair fragFuel
  supportedStmtTraverse supportedStmtTraverseFalse supportedExprTraverse supportedTraverseFalse

(* Split sequencing, then discharge the individual compiler operations. *)
val stmt_windows_tac =
  rpt (FIRST [
    gen_tac,
    irule dalloca_windows_bind >> conj_tac,
    irule dalloca_windows_ignore_bind >> conj_tac,
    CHANGED_TAC (simp[LET_THM, pairTheory.UNCURRY_DEF, comp_bind_return,
      dalloca_windows_emit_helpers, dalloca_windows_new_block,
      dalloca_windows_fresh, dalloca_windows_return, dalloca_windows_select,
      dalloca_windows_alloc_buffer, dalloca_windows_ptr_access,
      dalloca_windows_unwrap_value, dalloca_windows_lower_value,
      dalloca_windows_get, dalloca_windows_jmp_if_live,
      dalloca_windows_declare_local, dalloca_windows_declare_stmt_local,
      dalloca_windows_range_checks, dalloca_windows_iter_elem_copy,
      dalloca_windows_emit_local_alloca, dalloca_windows_store_at_loc,
      dalloca_windows_assign_value, dalloca_windows_snapshot,
      dalloca_windows_binop, dalloca_windows_revert_with_reason,
      dalloca_windows_internal_return_from_env, dalloca_windows_return_unlock,
      dalloca_windows_external_return, dalloca_windows_nonreentrant,
      dalloca_windows_store_memory_typed, dalloca_windows_store_memory,
      dalloca_windows_dynarray_append, dalloca_windows_abi_encode,
      dalloca_windows_log_saved_topics, dalloca_windows_abi_encode_values]),
    irule dalloca_windows_revert_with_custom_error,
    irule dalloca_windows_ext_call_args,
    irule dalloca_windows_tuple_unpack,
    irule dalloca_windows_reason_message,
    CHANGED_TAC (first_assum irule >> simp[]),
    COND_CASES_TAC, BasicProvers.TOP_CASE_TAC, pairarg_tac]);

Theorem dalloca_windows_compile_stmt_targets_with_runs:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  ((!ce lc ty s st. compile_state_ok st /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     peak_region_with_extend_runs window (peak_stmt_targets ce lc) {} st
       (SND (compile_stmt ce lc ty s st))) /\
   (!ce lc ty ss st. compile_state_ok st /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     peak_region_with_extend_runs window (peak_stmt_targets ce lc) {} st
       (SND (compile_stmts ce lc ty ss st))))
Proof
  strip_tac >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (simp[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
  mp_tac (Q.INST [
    `policy` |-> `\ce. T`,
    `r1` |-> `\x. F`,
    `r2` |-> `\x. F`] runtimePeakMemoryStmtTheory.peak_compile_stmt_policy_mutual_with_runs) >>
  simp[supported_stmt_exists_false, supported_exists_false] >>
  impl_tac
  >- (rpt strip_tac >> Cases_on `compile_expr ce ety e a` >> simp[] >>
      metis_tac[peak_compile_expr_from_windows_with_runs]) >>
  strip_tac >> conj_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  first_x_assum drule >> disch_then drule >> simp[]
QED

Theorem dalloca_windows_compile_stmt_targets_all:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  ((!ce lc ty s st. compile_state_ok st /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     peak_target_region_step window (peak_stmt_targets ce lc) {} st
       (SND (compile_stmt ce lc ty s st))) /\
   (!ce lc ty ss st. compile_state_ok st /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     peak_target_region_step window (peak_stmt_targets ce lc) {} st
       (SND (compile_stmts ce lc ty ss st))))
Proof
  strip_tac >> drule_all dalloca_windows_compile_stmt_targets_with_runs >>
  simp_tac bool_ss [] >> strip_tac >> conj_tac >> rpt gen_tac >>
  disch_then (fn h => first_x_assum (fn th => strip_assume_tac (MATCH_MP th h))) >>
  first_assum ACCEPT_TAC
QED

Theorem dalloca_windows_compile_stmts_all:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  ((!ce lc ty s.
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) [s] /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     emits_dalloca_regions window ce lc (compile_stmt ce lc ty s)) /\
   (!ce lc ty ss.
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\ ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     emits_dalloca_regions window ce lc (compile_stmts ce lc ty ss)))
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  strip_tac >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (rw[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >>
     (impl_tac >- simp[]) >> strip_tac >> first_assum irule >> simp[]) >>
  `!ce bt. preserves_dalloca_windows window
             (compile_get_target_ptr compile_expr ce bt)` by
    (rpt gen_tac >> irule dalloca_windows_get_target_ptr >> simp[]) >>
  ho_match_mp_tac compile_stmt_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  simp[Once compile_stmt_def, LET_THM, pairTheory.UNCURRY_DEF, comp_bind_return]
  (* Work backwards in small batches, treating the two loop cases separately. *)
  >>> SPLIT_LT 23 (ALL_LT, ALLGOALS stmt_windows_tac)
  >>> SPLIT_LT 22 (ALL_LT, ALLGOALS stmt_windows_tac)
  >>> SPLIT_LT 21 (ALL_LT, ALLGOALS stmt_windows_tac)
  >>> SPLIT_LT 17 (ALL_LT, SPLIT_LT 4 (ALLGOALS stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 12 (ALL_LT, SPLIT_LT 5 (ALLGOALS stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 7 (ALL_LT, SPLIT_LT 5 (ALLGOALS stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 3 (ALL_LT, SPLIT_LT 4 (ALLGOALS stmt_windows_tac, ALL_LT))
  >>> SPLIT_LT 3 (ALLGOALS stmt_windows_tac, ALL_LT) >>
  (* The live state supplies the witness required by the list IHs. *)
  HINT_EXISTS_TAC >> simp[]
*)
  strip_tac >> drule_all dalloca_windows_compile_stmt_targets_all >> strip_tac >>
  conj_tac >> rpt gen_tac >> strip_tac >> irule peak_target_region_step_to_emits >>
  rpt strip_tac >> metis_tac[pairTheory.SND]
QED
