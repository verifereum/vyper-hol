(* Project an actual scheduled static prefix into its source shadow. *)
Theory dftStaticShadowObservation
Ancestors
  staticShadowEvent staticShadowDefs dftGasInvExtraction dftGasInvFlexibleTrace
  dftGasOracleDefs dftRunRel venomWfProps venomState venomExecSemantics
  list

Theorem static_shadow_remaining_inv:
  static_shadow_rel s sh ==>
  (dft_remaining_inv fn bb todo sh <=> dft_remaining_inv fn bb todo s)
Proof
  simp[static_shadow_rel_def, static_shadow_def,
       venom_state_component_equality, dft_remaining_inv_def,
       strict_dom_vars_defined_def]
QED
