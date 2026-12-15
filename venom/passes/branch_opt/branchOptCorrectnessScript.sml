(*
 * Branch Optimization Pass — Correctness
 *
 * Top-level correctness theorem: branch_opt_function_supply preserves
 * result equivalence up to fresh-variable projection from function entry.
 *
 * TOP-LEVEL:
 *   branch_opt_function_supply_correct — supply-threaded transform
 *
 * Required preservation obligations, over branch_opt_function_supply:
 *   branch_opt_preserves_ssa_form       — SSA form preservation
 *   branch_opt_preserves_wf_function     — well-formed function preservation
 *)

Theory branchOptCorrectness
Ancestors
  branchOptProofs branchOptSupplyProofs venomExecSemantics venomWf
  ssaBoundaryState o1PassLift branchOptBoundary stateEquivProps
  branchOptDefs irSupply venomFnScheduleRunner venomInst pred_set list rich_list

Theorem bo_supply_block_rewrite[local]:
  branch_opt_block_supply (dfg_build_function fn) live_at supply bb = (bb',supply_out) ==>
  set supply.irs_used_vars SUBSET set supply_out.irs_used_vars /\
  bo_block_rewrite fn (set supply_out.irs_used_vars DIFF set supply.irs_used_vars) bb bb'
Proof
  strip_tac >> drule branch_opt_block_supply_cases >> strip_tac >>
  gvs[bo_block_rewrite_def, NULL_EQ, LAST_APPEND, FRONT_APPEND, SUBSET_DEF] >>
  drule fresh_ir_var_contract >> strip_tac >>
  gvs[fresh_inst_id_def] >> metis_tac[]
QED

Theorem bo_supply_blocks_rewrite[local]:
  !bbs supply bbs' supply_out.
    branch_opt_blocks_supply (dfg_build_function fn) live_at supply bbs = (bbs',supply_out) ==>
    set supply.irs_used_vars SUBSET set supply_out.irs_used_vars /\
    LIST_REL (bo_block_rewrite fn (set supply_out.irs_used_vars DIFF set supply.irs_used_vars))
      bbs bbs'
Proof
  Induct >> simp[branch_opt_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `branch_opt_block_supply (dfg_build_function fn) live_at supply h` >>
  rename1 `_ = (bb',mid)` >>
  Cases_on `branch_opt_blocks_supply (dfg_build_function fn) live_at mid bbs` >>
  simp[] >> strip_tac >> gvs[] >>
  rename1 `branch_opt_blocks_supply _ _ mid bbs = (_,supply_out)` >>
  drule bo_supply_block_rewrite >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `set mid.irs_used_vars DIFF set supply.irs_used_vars SUBSET
    set supply_out.irs_used_vars DIFF set supply.irs_used_vars` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  `set supply_out.irs_used_vars DIFF set mid.irs_used_vars SUBSET
    set supply_out.irs_used_vars DIFF set supply.irs_used_vars` by
    (fs[SUBSET_DEF] >> metis_tac[]) >>
  rpt conj_tac
  >- metis_tac[SUBSET_TRANS]
  >- metis_tac[bo_block_rewrite_mono] >>
  irule (REWRITE_RULE [AND_IMP_INTRO] LIST_REL_mono) >>
  qexists_tac `bo_block_rewrite fn (set supply_out.irs_used_vars DIFF set mid.irs_used_vars)` >>
  simp[] >> metis_tac[bo_block_rewrite_mono]
QED

(* Only fresh_ir_var adds a used variable, and it chooses a name absent
   from the current supply. The set difference is exactly the names issued. *)
Theorem branch_opt_function_supply_correct:
  !fuel ctx live_at fn s supply fn' supply_out.
    wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s /\
    ir_supply_covers_fn supply fn /\
    branch_opt_function_supply live_at supply fn = (fn',supply_out) ==>
    lift_result
      (state_equiv (set supply_out.irs_used_vars DIFF set supply.irs_used_vars))
      (execution_equiv (set supply_out.irs_used_vars DIFF set supply.irs_used_vars))
      (execution_equiv (set supply_out.irs_used_vars DIFF set supply.irs_used_vars))
      (run_blocks fuel ctx fn s) (run_blocks fuel ctx fn' s)
Proof
  rpt strip_tac >>
  irule bo_function_rewrite_correct >> simp[state_equiv_refl, boundary_state_entry] >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM x (fn_ir_vars fn)` by
        (simp[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def,
              MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
         metis_tac[operand_var_in_inst_uses]) >>
      fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM]) >>
  gvs[branch_opt_function_supply_def, AllCaseEqs()] >>
  metis_tac[bo_supply_blocks_rewrite]
QED

(* ===== Obligations ===== *)

(* Over the supply-aware form: the inserted ISZERO's variable and
   instruction id come from the supply, so they are fresh. *)
Theorem branch_opt_preserves_ssa_form:
  ∀fn live_at s fn' s'.
    ssa_form fn ∧ ir_supply_covers_fn s fn ∧
    branch_opt_function_supply live_at s fn = (fn',s') ⇒
    ssa_form fn'
Proof
  ACCEPT_TAC branch_opt_function_supply_ssa_form
QED

(* Case 1 makes the ISZERO's operand the JNZ condition, so it must be
   its only operand and not a label for the successors to stay put. *)
Theorem branch_opt_preserves_wf_function:
  ∀fn live_at s fn' s'.
    wf_function fn ∧ fn_inst_wf fn ∧ EVERY label_positions_ok (fn_insts fn) ∧
    ir_supply_inst_ok s ∧ ir_supply_covers_fn s fn ∧
    branch_opt_function_supply live_at s fn = (fn',s') ⇒
    wf_function fn'
Proof
  ACCEPT_TAC branch_opt_function_supply_wf
QED
