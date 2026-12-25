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

(* The source readings and target readings the proof picks for one list gobs
   of explicit readings, event by event.  ev fuel rs is the source's events
   on the readings rs, so the next event is read off the readings so far, at
   any fuel that reaches it.  A kept event with a tied slot reads the slot; an
   explicit event without one reads the next of gobs; any other reads 0w.
   Every explicit event uses up one of gobs, every kept event one slot.  The
   target's readings are the kept events' and, past them, the slots'. *)
Definition gas_mask_filling_def:
  gas_mask_filling ev del explicit slots gobs (rs:bytes32 list) 0 =
    (rs, MAP (\slot. case slot of NONE => 0w | SOME v => v) slots) /\
  gas_mask_filling ev del explicit slots gobs rs (SUC k) =
    if ?fuel:num. LENGTH rs < LENGTH (ev fuel rs) then
      let e = EL (LENGTH rs) (ev (@fuel. LENGTH rs < LENGTH (ev fuel rs)) rs);
          tied = (~del e /\ slots <> []);
          v = (if tied /\ HD slots <> NONE then THE (HD slots)
               else if explicit e /\ gobs <> [] then HD gobs else 0w);
          (rs',raw) =
            gas_mask_filling ev del explicit
              (if tied then TL slots else slots)
              (if explicit e then TL gobs else gobs) (rs ++ [v]) k
      in (rs', if tied then v::raw else raw)
    else gas_mask_filling ev del explicit slots gobs (rs ++ [0w]) k
End

(* The premises of gas_mask_projection_prefix, in its order. *)
val [sizes, _, kept_events, marked, one_length, _] =
  strip_conj (fst (dest_imp (concl gas_mask_projection_prefix)));
val filled = ``
  gas_mask_filling (\fuel rs. ^(source ``fuel:num``)) del explicit slots gobs
    [] (SUC n) = (rs,raw)``;

(* The target readings fit the slots, and the pad holds up to the marks. *)
Theorem gas_mask_filling_pad:
  ^sizes /\ ^kept_events /\ ^filled ==>
  LENGTH rs = SUC n /\ ^fits /\
  !k fuel.
    k <= SUC n /\ k <= LENGTH (markf rs) /\
    k <= LENGTH ^(source ``fuel:num``) ==>
    gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs raw
Proof
  cheat
QED

(* The explicit readings are the given ones.  One mask and one list of tied
   values, the slots of tev's explicit events in order, serve every gobs. *)
Theorem gas_mask_filling_explicit:
  ^sizes /\ ^kept_events /\ ^marked /\ ^one_length ==>
  ?mask. !gobs tail rs raw.
    LENGTH gobs = SUC n /\
    LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
      (gas_mask_slots mask []
         (MAP THE (FILTER IS_SOME
            (MAP SND (FILTER (\(e,slot). explicit e) (ZIP (tev,slots))))))
         gobs) gobs /\
    ^filled ==>
    gas_explicit (markf rs) rs <<= gobs ++ tail
Proof
  cheat
QED
