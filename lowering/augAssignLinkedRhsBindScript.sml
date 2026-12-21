(* Compose the linked RHS with the operator and write, retaining exempt exits. *)
Theory augAssignLinkedRhsBind
Ancestors augAssignFullBindStages gasOutcomeFullBindMods gasExemptCertMods
  stmtSimAugAssignPlace stmtSimAugAssignPlaceMemory vyperStorageTrace

Theorem augassign_rhs_bind_full_mods:
  gas_outcome_full_mods F (DF, lo, explicit, ctx, func, PG) mods cx st0
    (bind (eval_expr cx e) (read_result cx)) (es, s, G, tn)
    Q1 (\H res ee gt r. ?exc. res = INR exc /\ R H (INR exc) ee gt r) /\
  (!marks res mid G1 tn1 t.
     (!tail. bind (eval_expr cx e) (read_result cx)
        (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
        (res, mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
          Q1 H res mid G1 tn1 t) ==>
     (?rhs. res = INL rhs /\
       gas_outcome_full_mods F (DF, lo, explicit, ctx, func, PG) mods cx st0
         (bind (lift_sum (evaluate_binop
           (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
           ptv bop cur rhs)) (write_place cx p))
         (mid, t, G1, tn1) Q R) \/
     (?exc. res = INR exc /\
       !H. valid_horizon cx st0 H mid.storage_trace ==>
           Q H (INR exc) mid G1 tn1 t)) ==>
  gas_outcome_full_mods F (DF, lo, explicit, ctx, func, PG) mods cx st0
    (bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
      bind (lift_sum (evaluate_binop
        (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
        ptv bop cur rhs)) (write_place cx p)))
    (es, s, G, tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all >> BETA_TAC >>
  conj_tac >- simp[aug_place_store_trace_frame] >>
  conj_tac
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[]) >>
  conj_tac >- simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame] >>
  qexists_tac `Q1` >> conj_tac >- first_assum ACCEPT_TAC >>
  first_assum ACCEPT_TAC
QED
