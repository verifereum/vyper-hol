Theory invokeCopyFwdRetpc
Ancestors
  internalReturnCopyFwdPlan internalReturnCopyFwdDefs invokeCopyFwdCommonDefs
  dfgAnalysisProps unitShapeDefs venomWf venomInst venomInstIdsProps list pred_set

Triviality retpc_var_alias_root:
  !f root v. ircf_alias f root v ==>
    fn_inst_wf f /\ retpc_shape_ok f /\ retpc_var f v ==> retpc_var f root
Proof
  ho_match_mp_tac ircf_alias_ind >> simp[] >> rpt strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, MEM_fn_insts_blocks_iff, fn_insts_def] >>
  `inst.inst_operands = [Var v]` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_operands` >> gvs[]) >>
  rename1 `inst.inst_outputs = [alias]` >>
  `retpc_var f v` by
    (qpat_assum `retpc_shape_ok f` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
     qpat_x_assum `!i x. MEM i (fn_insts f) /\ _ ==> _`
       (qspecl_then [`inst`, `alias`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Triviality retpc_var_not_alloca_output:
  retpc_shape_ok f /\ MEM allocation (fn_insts f) /\
  allocation.inst_opcode = ALLOCA /\ MEM v allocation.inst_outputs ==>
  ~retpc_var f v
Proof
  rpt strip_tac >> fs[retpc_shape_ok_def] >>
  qpat_x_assum `!i x. MEM i (fn_insts f) /\ _ ==> _`
    (qspecl_then [`allocation`, `v`] mp_tac) >> simp[]
QED

Theorem ircf_edit_assign_unchanged:
  fn_inst_wf f /\ fn_inst_ids_distinct f /\ MEM bb f.fn_blocks /\
  ctx.icf_dfg = dfg_build_function f /\ ircf_try_forward ctx bb k = SOME xs /\
  j < LENGTH bb.bb_instructions /\ (EL j bb.bb_instructions).inst_opcode = ASSIGN ==>
  EL j xs = EL j bb.bb_instructions
Proof
  strip_tac >> drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_update >> gvs[] >>
  `j <> k` by (strip_tac >> gvs[]) >>
  simp[indexedListsTheory.EL_MAPi] >> IF_CASES_TAC >> simp[] >>
  qpat_x_assum `MEM (EL j _).inst_id (MAP _ _)` mp_tac >>
  simp[MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD, PULL_EXISTS] >>
  rpt strip_tac >>
  drule icf_collect_aliases_ircf_alias >> strip_tac >>
  fs[ircf_alias_use_positions_mem] >>
  rename1 `(EL j bb.bb_instructions).inst_id = ri.inst_id` >>
  `ri = EL j bb.bb_instructions` by
    metis_tac[EL_MEM, fn_inst_ids_distinct_inj, MEM_fn_insts_blocks_iff, fn_insts_def] >>
  pop_assum SUBST_ALL_TAC >>
  `inst_wf (EL j bb.bb_instructions)` by (fs[fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
  `LENGTH (EL j bb.bb_instructions).inst_operands = 1` by
    (Cases_on `(EL j bb.bb_instructions).inst_opcode` >> gvs[inst_wf_def]) >>
  gvs[icf_is_assign_output_use_def]
QED

Theorem ircf_edit_retpc_operands:
  fn_inst_wf f /\ retpc_shape_ok f /\ ctx.icf_dfg = dfg_build_function f /\
  ircf_try_forward ctx bb k = SOME xs /\ j < LENGTH bb.bb_instructions /\ j <> k ==>
  (EL j xs).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
  (EL j xs).inst_outputs = (EL j bb.bb_instructions).inst_outputs /\
  ?rewrite. (EL j xs).inst_operands = MAP rewrite (EL j bb.bb_instructions).inst_operands /\
    (!w. rewrite (Lit w) = Lit w) /\
    !op v. retpc_var f v ==> (rewrite op = Var v <=> op = Var v)
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_checks >>
  drule_then strip_assume_tac ircf_try_forward_update >> gvs[] >>
  drule dfg_build_function_correct >> strip_tac >>
  `~retpc_var f src_root /\ ~retpc_var f dst_root` by
    (fs[icf_is_alloca_def] >> metis_tac[retpc_var_not_alloca_output, dfg_build_function_correct]) >>
  `!v. v IN dst_aliases ==> ~retpc_var f v` by
    (drule icf_collect_aliases_ircf_alias >> simp[] >>
     metis_tac[retpc_var_alias_root]) >>
  simp[indexedListsTheory.EL_MAPi] >> IF_CASES_TAC >> simp[]
  >- (qexists_tac `\op. case op of Var v => if v IN dst_aliases then Var src_root else op | _ => op` >>
      simp[] >> Cases >> simp[] >> rpt strip_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  qexists_tac `I` >> simp[]
QED
