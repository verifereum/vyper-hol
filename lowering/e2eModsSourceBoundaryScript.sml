(* Source observations used by the linked lowering certificate. *)
Theory e2eModsSourceBoundary
Ancestors
  e2eDefs sourceExemptMods vyperContext vyperABI finite_map

Definition return_bytes_mods_def:
  return_bytes_mods mods ret v out <=>
    let tenv = type_env_all_modules mods in
    if ret = NoneT then out = []
    else ?abi_v.
           vyper_to_abi tenv ret v = SOME abi_v /\
           out = if needs_external_call_wrap ret
                 then enc (Tuple [vyper_to_abi_type tenv ret]) (ListV [abi_v])
                 else enc (vyper_to_abi_type tenv ret) abi_v
End

Theorem return_bytes_mods_singleton:
  return_bytes_mods [(NONE, tops)] ret v out <=> return_bytes tops ret v out
Proof
  simp[return_bytes_mods_def, return_bytes_def,
       type_env_all_modules_def, type_env_def, FUNION_FEMPTY_2]
QED

Definition source_exempt_mods_def:
  source_exempt_mods mods (src : (value + exception) # abstract_machine # call_request list) <=>
    case FST src of INR (Error e) => unspecified_behaviour_exempt_mods mods e | _ => F
End

Theorem source_exempt_mods_singleton:
  source_exempt_mods [(NONE, tops)] src <=> source_exempt tops src
Proof
  simp[source_exempt_mods_def, source_exempt_def,
       unspecified_behaviour_exempt_mods_singleton] >>
  BasicProvers.EVERY_CASE_TAC >> simp[]
QED
