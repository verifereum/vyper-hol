Theory cseBlockSimulationProps
Ancestors cseAvailabilityProps cseRootReplayProps cseTransformProps
  passSharedProps passSimulationProps venomInstProps stateEquivProps
  availExprDefs venomInst venomWf venomState
  cseExecutionProps venomExecProps venomWfProps finite_map passSharedDefs cseDefs stateEquiv venomFnInstsProofs

Theorem cse_snapshot_member_opcode[local]:
 avail_cse_inv fn cr result ∧
 MEM inst (fn_insts fn) ∧ MEM bb fn.fn_blocks ∧
 get_instruction bb idx = SOME inst ∧
 FLOOKUP result.aw_snapshots inst.inst_id = SOME sn ∧
 avail_result_key result inst = SOME key ∧
 FLOOKUP sn.as_exprs key = SOME xs ∧ MEM src xs ⇒
 ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
 ¬is_terminator inst.inst_opcode ∧ ¬avail_nonidempotent inst.inst_opcode
Proof
 strip_tac >>
 fs[avail_cse_inv_def] >>
 `avail_table_ok fn cr sn.as_exprs (bb.bb_label,idx)` by metis_tac[] >>
 `∃args. key = ExprOp inst.inst_opcode args` by
   (fs[avail_result_key_def, optionTheory.OPTION_BIND_EQUALS_OPTION,
       avail_holds_def, cse_token_binding_def] >> metis_tac[]) >>
 fs[avail_table_ok_def] >>
 metis_tac[avail_expr_11]
QED

Theorem cse_prefix_inst_replacement[local]:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_analyze fn = SOME result ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 get_instruction bb s.vs_inst_idx = SOME inst ⇒
 (∃e. step_inst n ctx inst s = Error e) ∨
 lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
   (step_inst n ctx inst s)
   (step_inst n ctx
     (cse_inst cutoff ids (dfg_build_function fn)
       (OPTION_BIND (avail_result_key result inst) (λkey.
          OPTION_MAP ($, key) (FLOOKUP result.aw_snapshots inst.inst_id))) inst) s)
Proof
 strip_tac >>
 qabbrev_tac `snapshot =
   OPTION_BIND (avail_result_key result inst) (λkey.
     OPTION_MAP ($, key) (FLOOKUP result.aw_snapshots inst.inst_id))` >>
 qabbrev_tac `changed = cse_inst cutoff ids (dfg_build_function fn) snapshot inst` >>
 Cases_on `changed = inst`
 >- (simp[] >> disj2_tac >> irule lift_result_refl >>
     simp[state_equiv_refl, execution_equiv_refl]) >>
 `∃key sn src xs. snapshot = SOME (key,sn) ∧
    FLOOKUP sn.as_exprs key = SOME xs ∧ MEM src xs ∧
    ((∃x y. inst.inst_outputs = [x] ∧ src.inst_outputs = [y] ∧
      changed = mk_assign_inst inst (Var y)) ∨
     (inst.inst_outputs = [] ∧ changed = mk_nop_inst inst))` by
   (fs[Abbr `changed`] >> metis_tac[cse_inst_replay_cases]) >>
 `avail_result_key result inst = SOME key ∧
   FLOOKUP result.aw_snapshots inst.inst_id = SOME sn` by
   fs[Abbr `snapshot`, optionTheory.OPTION_BIND_EQUALS_OPTION, optionTheory.OPTION_MAP_EQ_SOME] >>
 `MEM bb fn.fn_blocks` by
   (drule_all cse_prefix_exec_control >> metis_tac[lookup_block_MEM]) >>
 `MEM inst (fn_insts fn)` by
   (fs[get_instruction_def, AllCaseEqs()] >>
    metis_tac[listTheory.EL_MEM, MEM_fn_insts]) >>
 `inst_wf inst ∧ ¬is_alloca_op inst.inst_opcode ∧ inst.inst_opcode ≠ BUMP` by
   (fs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[fn_insts_mem_block]) >>
 `¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
   ¬is_terminator inst.inst_opcode ∧ ¬avail_nonidempotent inst.inst_opcode` by
   (drule_all avail_analyze_cse_inv >> strip_tac >> drule_all cse_snapshot_member_opcode >> simp[])
 >- (drule_all cse_singleton_result_shape >>
     disch_then (qspecl_then [`s`, `n`, `ctx`] strip_assume_tac) >> simp[] >>
     drule_all avail_final_member_replay >> simp[] >> strip_tac >>
     `lookup_var y s = SOME v` by
       (qpat_assum `lookup_var x (update_var x v s) = SOME w`
         (mp_tac o SIMP_RULE (srw_ss()) [lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
        simp[EQ_SYM_EQ]) >>
     `step_inst n ctx (mk_assign_inst inst (Var y)) s = OK (update_var x v s)` by
       (irule mk_assign_inst_correct >> simp[eval_operand_def]) >>
     simp[lift_result_def, state_equiv_refl]) >>
 drule_all avail_final_zero_result >> strip_tac >> simp[] >>
 drule_all avail_final_member_replay >> simp[] >> strip_tac >>
 `step_inst n ctx (mk_nop_inst inst) s = OK s` by
   (irule step_nop_identity >> simp[mk_nop_inst_def]) >>
 simp[lift_result_def, state_equiv_refl]
QED

Theorem cse_prefix_block_replacement:
 wf_function fn ∧ fn_inst_wf fn ∧ cse_reachable_wf_ssa fn ∧
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ∧
 (∀i. MEM i (fn_insts fn) ⇒ i.inst_opcode ≠ DALLOCA ∧ i.inst_opcode ≠ BUMP) ∧
 avail_analyze fn = SOME result ∧
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) ∧
 state_equiv {} s t ∧ get_instruction bb s.vs_inst_idx = SOME inst ∧
 get_instruction (cse_block_transform cutoff (dfg_build_function fn) result bb)
   s.vs_inst_idx = SOME j ⇒
 (∃e. step_inst n ctx inst s = Error e) ∨
 lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
   (step_inst n ctx inst s) (step_inst n ctx j t)
Proof
 strip_tac >>
 `t = s` by metis_tac[state_equiv_empty_eq] >>
 gvs[cse_block_transform_def, get_instruction_def, listTheory.EL_MAP] >>
 irule cse_prefix_inst_replacement >>
 metis_tac[get_instruction_def]
QED
