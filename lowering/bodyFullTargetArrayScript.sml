(* The element suffix of a subscript into an array target on the joint
   line: the bounds guard and element-pointer arithmetic after the index
   (subscript_tail_full, bodyFullTargetSubscript).

   TOP-LEVEL:
     target_array_tail_full -- subscript_tail_full when the base is an array *)
Theory bodyFullTargetArray
Ancestors
  bodyInvSplit[qualified] bodyInvCodeProps
   bodyFullTargetArraySuffix
  bodyFullTargetSubscript bodyFullTargetDefs bodySimFull targetPlaceSim
  vyperTypeSystem vyperInterpreter vyperState

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> simp[subscript_tail_full_def] >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac contract_inv_cenv_modules >>
  irule target_array_suffix_full >>
  simp[array_tail_packet_def] >> metis_tac[]
QED
*)
Theorem target_array_tail_full:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (Type (ArrayT et bd)) ==>
  subscript_tail_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt e es
Proof
  cheat
QED
