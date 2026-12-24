(*
 * Scratch statements: three examples of gas_readings_mask_rel.  STATED, NOT
 * PROVED.
 *)
Theory o2GasMaskExamplesScratch
Ancestors
  gasReadingsMaskScratch

Theorem gas_readings_mask_rel_nonvacuous:
  gas_readings_mask_rel readings P ==> ?gobs. P gobs
Proof
  cheat
QED

(* The reading and the predicate of gas_slot_example_one_unused
   (o2GasSlotFormsScratch), which gas_readings_rel rejects: both branches tie
   the one reading, at different positions. *)
Theorem gas_mask_example_accepted:
  !r. gas_readings_mask_rel [r]
        (\gs. gs <> [] /\
              if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
              else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32))
Proof
  cheat
QED

(* The source reads g, b, c; which of b and c is which reading depends on g. *)
val swapped = ``
  \gobs. ?g b c tail.
    gobs = g::b::c::tail /\
    if 5w <+ g then (b,c) = (x,y) else (b,c) = (y,x:bytes32)``;

Theorem gas_mask_swap_rejected:
  x <> y ==> ~gas_readings_mask_rel [x; y] ^swapped
Proof
  cheat
QED

Theorem gas_mask_swap_rejected_9_7:
  ~gas_readings_mask_rel [9w; 7w]
     ^(subst [``x:bytes32`` |-> ``9w:bytes32``, ``y:bytes32`` |-> ``7w:bytes32``]
         swapped)
Proof
  cheat
QED
