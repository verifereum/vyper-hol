(* Local placement and payload framing for the ordinary dynamic Slice. *)
Theory bodySlicePayloadFrameMods
Ancestors
  exprSimSliceOrdinaryFrame localPathLengthSeparationMods
  stmtSimLogArgs loweringPosts exprSimProps vyperTypeValues valueEncodingProofs

Theorem slice_log_arg_clear_base_mods:
  expr_sim_inv_mods mods cenv cx env es ==> log_arg_clear cenv cx (BaseT bt) v
Proof
  rw[log_arg_clear_def] >>
  drule vyperTypeValuesTheory.evaluate_type_BaseT_cases >> strip_tac >>
  gvs[] >>
  `dynarray_free (BaseTV btv)` by simp[dynarray_free_base] >>
  fs[local_val_at_def]
  >- (drule_all localPathLengthSeparationModsTheory.local_path_at_dynarray_apart_mods >>
      drule val_footprint_le >> decide_tac) >>
  rename1 `local_path_at cenv cx n j (BaseTV bt0)` >>
  `dynarray_free (BaseTV bt0)` by simp[dynarray_free_base] >>
  drule_all localPathLengthSeparationModsTheory.local_path_at_dynarray_apart_mods >>
  decide_tac
QED

Triviality slice_payload_kept:
  log_arg_clear cenv cx ty v /\ expr_val_at cenv cx ty sa sm es v op s /\
  evaluate_type (get_tenv cx) ty = SOME vt /\
  ~is_word_type ty /\ eval_operand op s = SOME p /\
  32 + LENGTH bs <= val_footprint vt v /\
  mem_bytes_at (w2n p + 32) (LENGTH bs) s.vs_memory = bs /\
  expr_post H ctx func cenv cx e es sm sb s es' v' op' t ==>
  mem_bytes_at (w2n p + 32) (LENGTH bs) t.vs_memory = bs
Proof
  strip_tac >>
  drule_then strip_assume_tac exprSimWordArgsTheory.expr_post_frame >>
  drule_all log_argument_footprint_kept >> strip_tac >>
  `mem_bytes_at (w2n p + 32) (LENGTH bs) t.vs_memory =
   mem_bytes_at (w2n p + 32) (LENGTH bs) s.vs_memory` by
    (irule mem_bytes_at_translated_window >>
     qexists_tac `val_footprint vt v` >> simp[]) >> simp[]
QED

Theorem slice_dynamic_payload_from_clear:
  log_arg_clear cenv cx ty v /\
  stmt_state_rel H ctx func cenv cx es s /\
  expr_val_at cenv cx ty sa sb es v src s /\
  evaluate_type (get_tenv cx) ty = SOME vt /\
  ~is_word_type ty /\ eval_operand src s = SOME p /\
  32 + LENGTH bs <= val_footprint vt v /\
  mem_bytes_at (w2n p + 32) (LENGTH bs) s.vs_memory = bs /\
  local_ptrs_reserved cenv sb /\ sb.cs_next_id <= sc.cs_next_id /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (!z. src = Var z ==> not_fresh_at sb z) /\ (!l. src <> Label l) /\
  expr_post H ctx func cenv cx start es sb sc s es1 v1 op1 t /\
  expr_post H ctx func cenv cx len es1 sc sd t es2 v2 op2 u ==>
  mem_bytes_at (w2n p + 32) (LENGTH bs) u.vs_memory = bs
Proof
  strip_tac >>
  `wb_frame cenv es es1 sb s t` by
    (irule exprSimWordArgsTheory.expr_post_frame >> goal_assum (drule_at Any)) >>
  `expr_val_at cenv cx ty sa sc es1 v src t` by
    (drule_all log_frame_placement >> simp[]) >>
  `eval_operand src t = SOME p` by (drule_all log_frame_operand >> simp[]) >>
  `mem_bytes_at (w2n p + 32) (LENGTH bs) t.vs_memory = bs` by
    (drule_all slice_payload_kept >> simp[]) >>
  drule_all slice_payload_kept >> simp[]
QED
