Theory icfOutputsSingle
Ancestors
  invokeCopyFwdCommonDefs list pred_set venomInst

(* Every output of an instruction whose opcode is in ops has one definition
   in fn. *)
Definition icf_outputs_single_def_def:
  icf_outputs_single_def ops fn <=>
    !inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode IN ops /\
      MEM v inst.inst_outputs ==> v NOTIN icf_multi_defined_vars fn
End
