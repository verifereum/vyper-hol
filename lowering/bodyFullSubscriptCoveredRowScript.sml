Theory bodyFullSubscriptCoveredRow
Ancestors
  targetSubscriptMemory arithmetic words vyperTypeEvalProofs
  vyperPlaceStatePreservation vyperPlaceResultTyping vyperState
  vyperValueOperation loweringPosts exprSimProps bodyPtrDefs loweringStateRelDefs

Theorem subscript_covered_row_read_robust:
  lookup_scopes id fin.scopes = SOME entry /\
  FLOOKUP ce.ce_vars id = SOME (PtrVar (Var q) sz) /\
  lookup_var q u = SOME B /\
  type_memory_size entry.type <= sz /\
  live_memory_result fin (PlaceR (MemoryPlace id path)) /\
  well_formed_type_value entry.type /\ value_has_type entry.type entry.value /\
  mem_path_offset entry.type path = SOME (k,tv) /\ w2n a = w2n B + k /\
  ghost_inv_at D lo d ce cx fin Gi tni u ==>
  ?v. read_result cx (PlaceR (MemoryPlace id path)) fin = (INL v,fin) /\
      value_has_type tv v /\ well_formed_type_value tv /\
      k + type_memory_size tv <= sz /\
      !m. mem_agree_outside tni.t_mem u.vs_memory m ==>
          val_in_memory tv v (w2n a) m
Proof
  strip_tac >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  `well_formed_type_value tv` by metis_tac[subscripts_type_well_formed] >>
  `k + type_memory_size tv <= sz` by decide_tac >>
  gvs[live_memory_result_def] >>
  `value_has_type tv v` by (drule_all evaluate_subscripts_type >> simp[]) >>
  qexists_tac `v` >>
  simp[read_result_def, read_place_def, get_scopes_def, bind_def,
       lift_option_type_def, lift_sum_def, return_def] >>
  rpt strip_tac >>
  `val_in_memory entry.type entry.value (w2n B) m` by
    (qpat_assum `ghost_inv_at D _ _ _ _ fin Gi tni u`
       (strip_assume_tac o CONJUNCT1 o REWRITE_RULE [ghost_inv_at_def]) >>
     first_x_assum drule_all >> simp[]) >>
  drule_all mem_path_offset_current_value >> simp[ADD_COMM]
QED
