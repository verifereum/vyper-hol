(*
 * Scratch statement: from the stage after the last RemoveUnused back to the
 * source, for one O2 call link.  STATED, NOT PROVED.
 *)
Theory o2GasMaskProjectionScratch
Ancestors
  gasReadingsMaskScratch gasEvents gasEventPadding gasSummary venomExecSemantics venomState
  list rich_list sorting

(* The gas events, each a function name and an instruction id, of the run of
   fn in X from st with the readings gs. *)
fun events fuel X f st gs lbl = ``
  gas_events_blocks ^fuel ^X ^f
    (^st with <|vs_gas_readings := ^gs; vs_prev_bb := NONE;
                vs_current_bb := ^lbl; vs_inst_idx := 0|>)``;

val src = ``C:venom_context``;
fun source fuel = events fuel src ``fn:ir_function`` ``vs:venom_state``
  ``rs:bytes32 list`` ``lbl:string``;
val fits = ``LIST_REL (\slot v. slot = NONE \/ slot = SOME v)
               (slots:bytes32 option list) raw``;

(* The source reads rs, the target raw.  del says which source events have
   no target event, explicit which are msg.gas; both read the event alone.
   The target's events are one list tev for every filling, so the tied
   values are one list, the slots of tev's explicit events in order.  The
   source event after k readings depends on those readings only
   (gas_events_readings_causal), and mask reads it.  No premise asks about
   an event past the end of rs: the producer gives none there. *)
Theorem gas_mask_projection_prefix:
  LENGTH slots = LENGTH tev /\
  PERM (MAP THE (FILTER IS_SOME slots) ++ unused) readings /\
  (* up to the marks, the kept ones among the source's events are tev's *)
  (!rs raw tail k fuel.
     ^fits /\ k <= LENGTH (markf rs) /\ k <= LENGTH rs /\
     k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs (raw ++ tail) ==>
     FILTER (\e. ~del e) (TAKE k ^(source ``fuel:num``)) <<= tev) /\
  (* the marks are the explicit sites along the source's events *)
  (!rs. ?fuel.
     MAP explicit (TAKE (MIN (LENGTH (markf rs)) (LENGTH rs))
                     ^(source ``fuel:num``)) =
     TAKE (MIN (LENGTH (markf rs)) (LENGTH rs)) (markf rs)) /\
  (* one length for all fillings *)
  (!rs raw k fuel.
     ^fits /\ k <= LENGTH (markf rs) /\ k <= LENGTH rs /\
     k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs raw ==> k <= n) /\
  (* the result at every filling *)
  (!rs raw fuel.
     ^fits /\ LENGTH (markf rs) <= LENGTH rs /\
     LENGTH (markf rs) <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE (LENGTH (markf rs)) ^(source ``fuel:num``)) rs raw ==>
     !suffix. P (gas_explicit (markf rs) rs ++ suffix)) ==>
  gas_readings_mask_rel readings P
Proof
  cheat
QED
