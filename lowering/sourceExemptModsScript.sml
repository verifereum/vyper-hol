Theory sourceExemptMods
Ancestors
  e2eDefs supportedProgram vyperContext vyperABI finite_map

(* The only exempt error is a selfdestruct recipient overflow; the module
   list is unused. *)
Definition unspecified_behaviour_exempt_mods_def:
  unspecified_behaviour_exempt_mods (mods : (num option # toplevel list) list) e <=>
    e = RuntimeError "transfer_value recipient overflow"
End

(* A failed abi_decode is never exempt. *)
Theorem not_unspecified_behaviour_exempt_abi_decode:
  ~unspecified_behaviour_exempt tops (RuntimeError "abi_decode invalid")
Proof
  simp[unspecified_behaviour_exempt_def]
QED

Theorem not_unspecified_behaviour_exempt_mods_abi_decode:
  ~unspecified_behaviour_exempt_mods mods (RuntimeError "abi_decode invalid")
Proof
  simp[unspecified_behaviour_exempt_mods_def]
QED

Theorem unspecified_behaviour_exempt_mods_singleton:
  unspecified_behaviour_exempt_mods [(NONE, tops)] e <=>
    unspecified_behaviour_exempt tops e
Proof
  simp[unspecified_behaviour_exempt_mods_def, unspecified_behaviour_exempt_def,
       type_env_all_modules_def, type_env_def, FUNION_FEMPTY_2]
QED
