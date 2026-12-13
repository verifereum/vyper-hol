(*
 * DFT's request companion, under the input oracle dft_ctx_sim_gas_oracle chooses:
 * the same chosen input state gives the simulation, the abort companion
 * (ctx_abort_rq) and the lowered invariant.  DFT may run an ASSERT before
 * a CALL it does not depend on, so the output's requests at an abort are
 * a prefix of the input's, not the whole list.
 *)
Theory dftRequestsGas
Ancestors
  dftGasRequestContract dftGasRequestLift dftGasRequestSwap dftGasRequestPartner
  dftGasRequestSchedule dftGasRequestRel
  dftContractGas o1DftStageSsa o1RequestContract o1PassContract o1PassLift unitMemInv
  dftDefs venomPassSchedule venomExecSemantics venomState list

(* The selector supplies replay for this literal filling; no new input
   reading list is selected at the stage boundary. *)
