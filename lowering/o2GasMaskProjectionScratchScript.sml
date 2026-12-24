(*
 * Scratch statement: from the stage after the last RemoveUnused back to the
 * source, for one O2 call link.  STATED, NOT PROVED.
 *
 * gas_readings_mask_rel is a constant without a definition here; its
 * definition belongs to gasReadingsMaskScratch and replaces it.
 *)
Theory o2GasMaskProjectionScratch
Ancestors
  gasEvents gasEventPadding gasSummary venomExecSemantics venomState
  list rich_list sorting

val _ = new_constant ("gas_readings_mask_rel",
  ``:'a list -> ('a list -> bool) -> bool``);

(* The gas events, each a function name and an instruction id, of the run of
   fn in X from st with the readings gs. *)
fun events fuel X f st gs lbl = ``
  gas_events_blocks ^fuel ^X ^f
    (^st with <|vs_gas_readings := ^gs; vs_prev_bb := NONE;
                vs_current_bb := ^lbl; vs_inst_idx := 0|>)``;

val src = ``C:venom_context``;
val tgt = ``C':venom_context``;
fun source fuel = events fuel src ``fn:ir_function`` ``vs:venom_state``
  ``rs:bytes32 list`` ``lbl:string``;
fun target fuel gs = events fuel tgt ``fn':ir_function`` ``w:venom_state``
  gs ``lbl':string``;
val fits = ``LIST_REL (\slot v. slot = NONE \/ slot = SOME v)
               (slots:bytes32 option list) raw``;

(* The source reads rs, the target raw.  del says which source events have
   no target event, explicit which are msg.gas; both read the event alone.
   The target's events are one list tev for every filling, so the tied
   values are one list, the slots of tev's explicit events in order.  The
   source event after k readings depends on those readings only
   (gas_events_readings_causal), and mask reads it. *)
Theorem gas_mask_projection_prefix:
  LENGTH slots = LENGTH tev /\
  PERM (MAP THE (FILTER IS_SOME slots) ++ unused) readings /\
  (* the producer at the stage after the last RemoveUnused *)
  (!raw tail fuel. ^fits ==> ^(target ``fuel:num`` ``(raw ++ tail) : bytes32 list``) <<= tev) /\
  (* the stages between, up to the source's k-th event *)
  (!rs ts k fuel.
     k <= LENGTH (markf rs) /\ k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs ts ==>
     ?fuel'. FILTER (\e. ~del e) (TAKE k ^(source ``fuel:num``)) <<=
             ^(target ``fuel':num`` ``ts:bytes32 list``)) /\
  (* the marks are the explicit sites along the source's events *)
  (!rs. ?fuel rest. MAP explicit ^(source ``fuel:num``) = markf rs ++ rest) /\
  (* one length for all fillings *)
  (!rs raw k fuel.
     ^fits /\ k <= LENGTH (markf rs) /\ k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs raw ==> k <= n) /\
  (* the result at every filling *)
  (!rs raw fuel.
     ^fits /\ LENGTH (markf rs) <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE (LENGTH (markf rs)) ^(source ``fuel:num``)) rs raw ==>
     !suffix. P (gas_explicit (markf rs) rs ++ suffix)) ==>
  gas_readings_mask_rel readings P
Proof
  cheat
QED
