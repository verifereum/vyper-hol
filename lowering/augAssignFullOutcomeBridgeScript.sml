(* Reuse the original composition rules: the full outcome's exemption
   classifier is currently independent of the choice of module table. *)
Theory augAssignFullOutcomeBridge
Ancestors bodyFullTargetDefs gasOutcomeFull

Theorem augassign_full_outcome_bridge:
  gas_outcome_full_mods F cfg mods cx st0 source start Q R <=>
  gas_outcome_full F cfg tops cx st0 source start Q R
Proof
  rewrite_tac[gas_outcome_full_singleton_def] >>
  eq_tac >> strip_tac >> drule_then irule gas_outcome_full_mods_change_modules
QED
