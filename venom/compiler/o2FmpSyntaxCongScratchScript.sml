(* Scratch: fmp_signature_syntax_wf reads only the call ABI, the parameter
   prefix and the shape of the return instructions.  Statement only. *)
Theory o2FmpSyntaxCongScratch
Ancestors
  callLayoutDefs fmpWfDefs

Theorem fmp_signature_syntax_wf_cong:
  !sig f g.
    f.fn_call_abi = g.fn_call_abi /\
    (canonical_param_prefix f <=> canonical_param_prefix g) /\
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g) ==>
    (fmp_signature_syntax_wf sig f <=> fmp_signature_syntax_wf sig g)
Proof
  cheat (* statement only *)
QED
