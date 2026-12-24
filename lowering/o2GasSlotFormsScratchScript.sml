(*
 * Scratch statements: the readings relation with prefix-dependent slots and
 * ONE leftover list for all fillings, beside the per-filling form
 * gas_readings_prefix_rel.  Every Theorem here is a statement only, its proof
 * is `cheat`.
 *)
Theory o2GasSlotFormsScratch
Ancestors
  o2GasPrefixSlotsScratch e2eDefs vyperInterpreter vyperState list sorting words

(* gas_readings_prefix_rel with unused chosen before the filling. *)
Definition gas_readings_prefix_one_unused_def:
  gas_readings_prefix_one_unused readings P <=>
    ?n slot unused.
      !gobs tail.
        LENGTH gobs = n /\
        LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
          (gas_slots_along slot gobs) gobs ==>
        PERM (MAP THE (FILTER IS_SOME (gas_slots_along slot gobs)) ++ unused)
          readings /\
        P (gobs ++ tail)
End

(* The witness of gas_readings_rel_prefix, with the fixed form's unused. *)
Theorem gas_readings_rel_one_unused:
  !readings P.
    gas_readings_rel readings P ==> gas_readings_prefix_one_unused readings P
Proof
  cheat
QED

Theorem gas_readings_one_unused_prefix:
  !readings P.
    gas_readings_prefix_one_unused readings P ==>
    gas_readings_prefix_rel readings P
Proof
  cheat
QED

(* The converse, so the two forms are one relation.  P holds with any tail
   beyond n, so the readings a filling leaves over can be tied at the
   LENGTH readings positions after n.  Every filling of the longer length
   then ties all of readings, and unused = []. *)
Theorem gas_readings_prefix_one_unused_of_prefix:
  !readings P.
    gas_readings_prefix_rel readings P ==>
    gas_readings_prefix_one_unused readings P
Proof
  cheat
QED

(* gas_slot_example_text's program.  Both branches tie the one reading, so it
   has the one-unused form with unused = [] and no fixed slots. *)
Theorem gas_slot_example_one_unused:
  !r. gas_readings_prefix_one_unused [r]
        (\gs. gs <> [] /\
              if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
              else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32)) /\
      ~gas_readings_rel [r]
        (\gs. gs <> [] /\
              if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
              else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32))
Proof
  cheat
QED

(* The count bound for n.  A position of the relation is a reading of the
   source call, so n has to cover the source's reads at every filling.  One n
   does for a given call: with that many readings no run asks for another.
   The error is the one next_gas_reading raises on an empty list. *)
Theorem call_external_readings_bounded:
  !os am tx. ?n. !gobs.
    n <= LENGTH gobs ==>
    FST (call_external (SOME os) gobs am tx) <>
      INR (Error (RuntimeError "msg.gas: no gas reading"))
Proof
  cheat
QED
