(* Scratch: what fmp_signature_syntax_wf_cong reads is kept by the passes that
   run after FmpPrune.  Statements only.
   RemoveUnused: the pass equation alone.
   SingleUseExpansion: wf_function of the input, for all three conjuncts.
   DFT and CFGNormalization are split.  The parameter half needs the pass
   equation alone.  The return half needs wf_function of the input, with
   fn_inst_wf for DFT and ir_supply_covers_fn for CFGNormalization. *)
Theory o2FmpSealKeptScratch
Ancestors
  callLayoutDefs venomWf venomFnScheduleRunner removeUnusedDefs
  singleUseExpansionDefs dftDefs cfgNormDefs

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

Theorem sue_expand_function_supply_signature_syntax_kept:
  !s f g s'.
    sue_expand_function_supply s f = (g,s') /\ wf_function f ==>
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

Theorem dft_fn_return_signature_syntax_kept:
  !f g.
    dft_fn f = g /\ wf_function f /\ fn_inst_wf f ==>
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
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

Theorem cfg_norm_function_supply_return_signature_syntax_kept:
  !s f g relabels s'.
    cfg_norm_function_supply s f = SOME (g,relabels,s') /\
    wf_function f /\ ir_supply_covers_fn s f ==>
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts f) =
    MAP (\i. (i.inst_opcode, LENGTH i.inst_operands)) (fn_return_insts g)
Proof
  cheat (* statement only *)
QED
