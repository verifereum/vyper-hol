(*
 * Scratch, statements only: AlgebraicOptimization from a function entry.
 * Every Theorem whose proof is `cheat` is a statement, not a result.
 *
 * Both take the premises of ao_transform_function_correct, at an entry
 * state, and nothing else.
 *
 * Readers: ao_stage_prefix (o2WholeContextSimScratch), at positions 5 and 16, and
 * mid_ao48_fixed_filling (o2StretchStageFold), at position 48.
 *)
Theory algebraicOptEntryScratch
Ancestors
  algebraicOptDefs o2UnitShapeDefs o1PassLift gasEvents stateEquiv irSupply
  venomFnScheduleRunner venomExecSemantics venomWf venomInst venomState
  list pred_set

(* At the same fuel the transformed run has the source run's gas events and
   then extra, with nothing extra when the source run ends at that fuel. *)
Theorem ao_entry_gas_events:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok sp /\ ir_supply_covers_fn sp fn /\
  ao_transform_function_supply sp fn = (fn',sp') /\
  fn_entry_state fn s ==>
  ?extra.
    gas_events_blocks fuel ctx fn' s = gas_events_blocks fuel ctx fn s ++ extra /\
    ((?ir u. run_blocks fuel ctx fn s = IntRet ir u) \/
     (?u. run_blocks fuel ctx fn s = Halt u) ==> extra = [])
Proof
  cheat
QED

(* Two-way: a source run that is an error, out of fuel included, is one of
   the transformed function too, which ao_transform_function_correct leaves
   open.  An ending run agrees on all but the variables, so the variable set
   is UNIV and the supply's names do not show. *)
Theorem ao_entry_result_equiv:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok sp /\ ir_supply_covers_fn sp fn /\
  ao_transform_function_supply sp fn = (fn',sp') /\
  fn_entry_state fn s ==>
  result_equiv UNIV (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn' s)
Proof
  cheat
QED
