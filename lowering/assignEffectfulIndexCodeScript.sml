(* Assignment compiler boundaries.  In particular, the RHS representation is
   lowered_value_type, not necessarily the source annotation. *)
Theory assignEffectfulIndexCode
Ancestors
  stmtLowering exprLowering compileEnv

Theorem assign_effectful_empty_code:
  is_empty_value_expr e /\
  (has_length_word (expr_type e) \/
   (is_slot_aggregate (expr_type e) /\ target_in_slot_storage ce bt)) ==>
  (compile_stmt ce lctx ty (Assign (BaseTarget bt) e) sa = ((),sb) <=>
   ?dst loc pt st dst_ty.
     compile_get_target_ptr compile_expr ce bt sa = ((dst,loc,pt),st) /\
     dst_ty = (case pt of SOME (ValPT t) => t | _ => expr_type e) /\
     (if has_length_word dst_ty then
        compile_store_at_loc ce.ce_imm_alloca dst (Lit 0w) loc st = ((),sb)
      else
        compile_store_empty_slots ce dst dst_ty
          (if loc = SOME LocTransient then TSTORE else SSTORE) st = ((),sb)))
Proof
  strip_tac >>
  simp[Once compile_stmt_def, comp_bind_def] >>
  Cases_on `compile_get_target_ptr compile_expr ce bt sa` >>
  qmatch_asmsub_rename_tac `compile_get_target_ptr _ _ _ _ = (res,st)` >>
  PairCases_on `res` >> simp[LET_THM] >> IF_CASES_TAC >> simp[]
QED

Theorem assign_effectful_value_code:
  ~(is_empty_value_expr e /\
    (has_length_word (expr_type e) \/
     (is_slot_aggregate (expr_type e) /\ target_in_slot_storage ce bt))) ==>
  (compile_stmt ce lctx ty (Assign (BaseTarget bt) e) sa = ((),sb) <=>
   ?vv0 sr vv ss r st op su dty.
     compile_expr ce (expr_type e) e sa = (vv0,sr) /\
     ((expr_can_mutate ce (target_to_expr bt) /\
       compile_snapshot_vv ce T (vv_with_type (lowered_value_type ce e) vv0)
         sr = (vv,ss)) \/
      (~expr_can_mutate ce (target_to_expr bt) /\ vv = vv0 /\ ss = sr)) /\
     compile_get_target_ptr compile_expr ce bt ss = (r,st) /\
     unwrap_value ce vv st = (op,su) /\
     dty = (case SND (SND r) of SOME (ValPT t) => t
                              | _ => lowered_value_type ce e) /\
     (case FST (SND r) of
        SOME loc =>
          compile_assign_value ce (FST r) loc op (is_word_type dty)
            (vv_location vv) dty (lowered_value_type ce e)
            (type_memory_bytes ce dty) su = ((),sb)
      | NONE => emit_void INVALID [] su = ((),sb)))
Proof
  strip_tac >>
  simp[Once compile_stmt_def, comp_bind_def, comp_return_def, LET_THM] >>
  Cases_on `compile_expr ce (expr_type e) e sa` >>
  rename1 `compile_expr _ _ _ _ = (vv0,sr)` >>
  Cases_on `expr_can_mutate ce (target_to_expr bt)`
  >- (Cases_on `compile_snapshot_vv ce T
         (vv_with_type (lowered_value_type ce e) vv0) sr` >>
      rename1 `compile_snapshot_vv _ _ _ _ = (vv,ss)` >> simp[] >>
      Cases_on `compile_get_target_ptr compile_expr ce bt ss` >>
      rename1 `compile_get_target_ptr _ _ _ _ = (tr,st)` >> simp[] >>
      Cases_on `unwrap_value ce vv st` >> simp[] >>
      Cases_on `FST (SND tr)` >> simp[]) >>
  simp[comp_return_def] >>
  Cases_on `compile_get_target_ptr compile_expr ce bt sr` >>
  rename1 `compile_get_target_ptr _ _ _ _ = (tr,st)` >> simp[] >>
  Cases_on `unwrap_value ce vv0 st` >> simp[] >>
  Cases_on `FST (SND tr)` >> simp[]
QED
