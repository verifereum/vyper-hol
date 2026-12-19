(* Scratch: carries of the Mem2Var store line across the first two walk
   passes, SimplifyCFG (position 1, row 0 to 1) and MakeSSA (position 2,
   row 1 to 2).  Statements only. *)
Theory o2M2vStoreLineCarryScratch
Ancestors
  o2M2vStoreLineScratch simplifyCfgDefs simplifyCfgReachuses makeSsaDefs
  o1PassContract unitShapeDefs cfgWf irSupply venomFnScheduleRunner
  algebraicOptDefs phiTransform affineFoldingDefs assignElimDefs
  venomWeakSsaDefs

(* Hypotheses as simplify_cfg_o2_first_step's, plus the line at row 0. *)
Theorem m2v_store_line_simplify_cfg_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    scfg_jnz_condition_ok fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    m2v_store_line 0 fn ==>
    m2v_store_line 1 (simplify_cfg_fn fn)
Proof
  cheat (* statement only *)
QED

Theorem m2v_store_line_make_ssa_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    make_ssa_current_fn s fn = (fn',s') /\
    m2v_store_line 1 fn ==>
    m2v_store_line 2 fn'
Proof
  cheat (* statement only *)
QED

(* AlgebraicOptimization, row 4 to 5: M loses the fold arm and W the
   zero-offset copies. *)
Theorem m2v_store_line_algebraic_opt_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    ao_transform_function_supply s fn = (fn',s') /\
    m2v_store_line 4 fn ==>
    m2v_store_line 5 fn'
Proof
  cheat (* statement only *)
QED

(* PhiElimination, row 2 to 3. *)
Theorem m2v_store_line_phi_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 2 fn ==>
    m2v_store_line 3 (phiTransform$transform_function fn)
Proof
  cheat (* statement only *)
QED

(* AffineFolding, row 3 to 4. *)
Theorem m2v_store_line_affine_folding_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 3 fn ==>
    m2v_store_line 4 (af_transform_function fn)
Proof
  cheat (* statement only *)
QED

(* SCCP, row 5 to 6. *)
Theorem m2v_store_line_sccp_carry:
  !fn fn'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    sccp_function fn = SOME fn' /\
    m2v_store_line 5 fn ==>
    m2v_store_line 6 fn'
Proof
  cheat (* statement only *)
QED

(* SimplifyCFG, row 6 to 7: the input is in weak SSA with PHIs. *)
Theorem m2v_store_line_simplify_cfg_phi_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
    m2v_store_line 6 fn ==>
    m2v_store_line 7 (simplify_cfg_fn fn)
Proof
  cheat (* statement only *)
QED

(* AssignElimination, row 7 to 8. *)
Theorem m2v_store_line_assign_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 7 fn ==>
    m2v_store_line 8 (assign_elim_function fn)
Proof
  cheat (* statement only *)
QED
