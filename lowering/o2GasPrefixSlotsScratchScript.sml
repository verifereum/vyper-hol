(*
 * Scratch statements: a readings relation whose slots depend on the readings
 * before them.  Every Theorem here is a statement only, its proof is `cheat`.
 *
 * gas_readings_rel (e2eDefs) ties a source position to a target reading once,
 * for all fillings.  When a pass deletes a source reading, the value filled
 * in for it can decide which later source position the kept reading is at, so
 * no fixed list of slots holds at every filling.  gas_slot_example_text below
 * is the case.  gas_readings_rel and its readers are cited, not changed.
 *)
Theory o2GasPrefixSlotsScratch
Ancestors
  o2CallSimLinkScratch[qualified,ignore_grammar] o2UntiedResult
  e2eDefs e2eModsDefs e2eCorrectness[qualified]
  vyperInterpreter vyperCalldata callTrace frameOutcome frameGas
  vfmExecution list sorting words

(* ===== The relation ===== *)

(* The slot at each position of gs: slot applied to the readings before it. *)
Definition gas_slots_along_def:
  gas_slots_along slot gs = GENLIST (\i. slot (TAKE i gs)) (LENGTH gs)
End

(* A filling is complete at length n, one n for all fillings: beyond it any
   tail will do.  The tied values of each complete filling are distinct
   observations of readings, as in gas_readings_rel; which observations are
   left over may differ between fillings. *)
Definition gas_readings_prefix_rel_def:
  gas_readings_prefix_rel readings P <=>
    ?n slot.
      !gobs tail.
        LENGTH gobs = n /\
        LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
          (gas_slots_along slot gobs) gobs ==>
        (?unused.
           PERM (MAP THE (FILTER IS_SOME (gas_slots_along slot gobs)) ++ unused)
             readings) /\
        P (gobs ++ tail)
End

(* Fixed slots are the case where slot reads only the length:
   n = LENGTH slots and
   slot pre = if LENGTH pre < n then EL (LENGTH pre) slots else NONE. *)
Theorem gas_readings_rel_prefix:
  !readings P. gas_readings_rel readings P ==> gas_readings_prefix_rel readings P
Proof
  cheat
QED

(* ===== The O2 result relation and the gas link ===== *)

(* call_result_rel_mods_o2_untied, which the first O2 top concludes, over the
   new relation. *)
Definition call_result_rel_mods_o2_untied_prefix_def:
  call_result_rel_mods_o2_untied_prefix H mods exps am tx es r es' <=>
    let os = MAP SND (call_trace es) in
    gas_readings_prefix_rel (gas_readings es)
      (\gobs. call_result_rel_at_mods_o2_untied gobs mods exps am tx es r es' /\
              let (res, am', rqs) = call_external (SOME os) gobs am tx in
                e2eCorrectness$storage_ok H am' tx)
End

Definition calldata_result_rel_mods_o2_untied_prefix_def:
  calldata_result_rel_mods_o2_untied_prefix H mods exps am tx es r es' <=>
    case calldata_dispatch_mods mods exps tx.calldata of
      NONE => frame_raises es Reverted /\
              ?lgs. frame_outcome es r es' (SOME Reverted) [] lgs
    | SOME (f, vals) =>
        call_result_rel_mods_o2_untied_prefix H mods exps am
          (tx with <| function_name := f; args := vals |>) es r es'
End

(* o2_call_gas_link_idle_fwd with the new relation for the old one and no
   other change. *)
val link_text =
  let
    val old = concl o2CallSimLinkScratchTheory.o2_call_gas_link_idle_fwd
    val rel = ``gasReadingsMaskScratch$gas_readings_mask_rel :
                  bytes32 list -> (bytes32 list -> bool) -> bool``
    val new = Term.subst
      [rel |-> ``gas_readings_prefix_rel :
                   bytes32 list -> (bytes32 list -> bool) -> bool``] old
    val _ = not (aconv old new) orelse raise Fail "gas_readings_mask_rel not found"
  in new end;

Theorem o2_call_gas_link_idle_fwd_prefix:
  ^link_text
Proof
  cheat
QED

(* ===== The example ===== *)

(* x: uint256 = 0
   if msg.gas > 5:
       x = msg.gas
   return msg.gas
   O2 keeps one GAS, whose value r the call returns.  The source returns its
   third reading when the first exceeds 5 and its second otherwise. *)
val returns_r = ``\gs.
  gs <> [] /\
  if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
  else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32)``;

(* n = 3 and slot [] = NONE,
   slot [a] = if 5w <+ a then NONE else SOME r,
   slot [a; b] = if 5w <+ a then SOME r else NONE. *)
Theorem gas_slot_example_text:
  !r. gas_readings_prefix_rel [r] ^returns_r /\
      ~gas_readings_rel [r] ^returns_r
Proof
  cheat
QED
