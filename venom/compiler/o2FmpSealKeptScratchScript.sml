(* Scratch: what fmp_signature_syntax_wf_cong reads is kept by the passes that
   run after FmpPrune.  Statements only.  DFT and CFGNormalization have their
   parameter half here: it needs the pass equation alone, their return half
   needs more. *)
Theory o2FmpSealKeptScratch
Ancestors
  callLayoutDefs removeUnusedDefs dftDefs cfgNormDefs

Theorem remove_unused_function_signature_syntax_kept:
  !f g.
    remove_unused_function f = g ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = []) /\
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  cheat (* statement only *)
QED

Theorem dft_fn_param_signature_syntax_kept:
  !f g.
    dft_fn f = g ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = [])
Proof
  cheat (* statement only *)
QED

Theorem cfg_norm_function_supply_param_signature_syntax_kept:
  !s f g relabels s'.
    cfg_norm_function_supply s f = SOME (g,relabels,s') ==>
    (IS_SOME (fn_hidden_fmp_param f) <=> IS_SOME (fn_hidden_fmp_param g)) /\
    (fn_user_param_insts f = [] <=> fn_user_param_insts g = [])
Proof
  cheat (* statement only *)
QED
