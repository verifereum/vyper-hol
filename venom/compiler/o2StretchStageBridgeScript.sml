(*
 * Scratch bridge text for the non-deleting positions of the O2 gas stretch
 * stage.  The Theorem below is cheated: it is a statement to be supplied,
 * not a result.
 *)
Theory o2StretchStageBridge
Ancestors
  o2MiddleStretchDefs midRu45Padding ctxLookupAgree

(* Same-context runs from one entry state, restarted at the new function's
   entry label, against every replacement reading list that pads its events
   and agrees on the tail give the middle contract with nothing deleted
   between two contexts that agree on everything the new function can call.
   Event equality is asked at one fuel only: runs_rel and gas_events_fuel_extension
   carry it to any two fuels at which both runs exit normally. *)
Theorem mid_fn_rel_padded_bridge:
  (!s l rs.
     fn_entry_state f s /\ fn_entry_label f' = SOME l /\ Guard X f s /\
     (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
               s.vs_gas_readings rs) /\
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
        DROP (gas_count_blocks fuel X f s) s.vs_gas_readings =
        DROP (gas_count_blocks fuel X f s) rs) ==>
     runs_rel mid_res (\fuel. run_blocks fuel X f s)
       (\fuel. run_blocks fuel X f'
                 (s with <| vs_current_bb := l; vs_gas_readings := rs |>)) /\
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
        gas_events_blocks fuel X f'
          (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
          gas_events_blocks fuel X f s) /\
     (!fuel. ?fuel' extra.
        gas_events_blocks fuel' X f'
          (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
          gas_events_blocks fuel X f s ++ extra)) /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f') /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)) X.ctx_functions /\
  ctx_agree R X X' /\ fn_calls_within R f' ==>
  mid_fn_rel Guard (\e. F) X X' f f'
Proof
  cheat
QED
