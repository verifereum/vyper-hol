(* Scratch statement: the GAS events of a run at a fixed fuel are bounded over
   all start states. *)
Theory gasEventsBoundScratch
Ancestors
  gasEvents venomExecSemantics venomInst venomState list arithmetic

Theorem gas_events_blocks_bounded:
  !fuel ctx fn. ?n. !s. LENGTH (gas_events_blocks fuel ctx fn s) <= n
Proof
  cheat
QED
