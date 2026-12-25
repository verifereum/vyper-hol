structure o2RunGasPrefixLib =
struct
open HolKernel Parse boolLib bossLib
open venomInstTheory venomStateTheory gasEventsTheory

fun entry lbl =
  ``vs with <|vs_prev_bb := NONE; vs_current_bb := ^lbl; vs_inst_idx := 0|>``;

(* For every fuel, errored and out-of-fuel runs included, the entry events
   of the run in Y from vs extend those in X: o2_prefix_mid's event
   prefix with nothing deleted.  No stage's simulation gives it; each
   stage proves it through prefix_in_of_fn_events.  AssignElimination
   (drops copies) and RevertToAssert (one terminator becomes two or three
   instructions) get its per-function premise through the drop-cursor
   lemmas of the AssertCombiner chain at 49, not gas_events_block_aligned. *)
fun prefix_in X Y = ``
  !name fn fn' lbl lbl' fuel.
    ^X.ctx_entry = SOME name /\
    lookup_function name ^X.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    lookup_function name ^Y.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' ==>
    ?fuel' extra.
      gas_events_blocks fuel' ^Y fn' ^(entry ``lbl':string``) =
      gas_events_blocks fuel ^X fn ^(entry ``lbl:string``) ++ extra``;

end
