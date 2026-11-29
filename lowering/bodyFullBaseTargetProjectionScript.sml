Theory bodyFullBaseTargetProjection
Ancestors bodyFullPreds
  bodyFullPredsMods[qualified]

Theorem body_base_target_full_ok_attribute_projection:
  body_base_target_full_ok_mods mods exps cx (AttributeTarget t id) = body_base_target_full_ok_mods mods exps cx t
Proof
  PURE_REWRITE_TAC[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
  REFL_TAC
QED

Theorem body_base_target_full_ok_subscript_projection:
  body_base_target_full_ok_mods mods exps cx (SubscriptTarget t e) =
    (body_base_target_full_ok_mods mods exps cx t /\
     ((?s pv s1. eval_base_place cx t s = (INL pv, s1)) ==>
      body_expr_full_ok_mods mods exps cx e))
Proof
  PURE_ONCE_REWRITE_TAC[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
  REFL_TAC
QED
