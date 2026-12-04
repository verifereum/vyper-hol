Theory functionInlinerSiteReplayReturnOperands
Ancestors
  frameRelocationCleanOperands[qualified,ignore_grammar]
  functionInlinerSiteShape
  functionInlinerSiteRun functionInlinerSiteCall functionInlinerSiteInv
  functionInlinerContract lowerDloadOpaqueExecution venomRetProps
  o1PassContract ptrDiscipline pointerConfinedDefs memLocDefs
  unitShapeDefs stackPlanTypes o1LowerDloadOccurrence allocaFrontierBound
  callLayoutDefs venomExecSemantics functionInlinerDefs venomState list pred_set

(* IntRet on the successful internal-return edge is an ordinary RET in the
   input language. Only the operands before the return token are observable. *)
Theorem inl_replay_return_operands:
  inliner_shape_ok C /\ fmp_free_ctx C /\ mem_inv raw_mem_ok C vs /\
  ptr_discipline lo C vs /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send ==>
  i.inst_opcode = RET /\ send = s /\ ret.iret_adopt_fmp = NONE /\
  ?ops pc. i.inst_operands = ops ++ [pc] /\
    step_inst_base i s = IntRet ret s /\ EVERY (\op. ~is_label_op op) ops /\
    (!v. MEM (Var v) ops ==> ~retpc_var fn v /\ FLOOKUP H v = NONE /\
      FLOOKUP G v = NONE /\ op_taint (entry_taint with t_var := tn.t_var) (Var v) = {})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
    metis_tac[inliner_shape_context_functions] >>
  drule_all frame_reachable_inliner_ctx >> strip_tac >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  `MEM fn C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `pre_fmp_opcode i.inst_opcode` by
    (qpat_assum `fmp_free_ctx _` mp_tac >>
     simp_tac (srw_ss()) [fmp_free_ctx_def, EVERY_MEM, pre_fmp_ops_def] >>
     disch_then drule >> simp[]) >>
  `i.inst_opcode = RET` by
    (drule step_inst_IntRet_opcode >> fs[is_raw_return_opcode_def, pre_fmp_opcode_def]) >>
  `step_inst_base i s = IntRet ret send` by
    (qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac >> simp[Once step_inst_def]) >>
  `i.inst_operands <> []` by
    (strip_tac >> qpat_x_assum `step_inst_base _ _ = IntRet _ _` mp_tac >>
     simp[Once step_inst_base_def, eval_operands_def]) >>
  `i.inst_operands = FRONT i.inst_operands ++ [LAST i.inst_operands]` by
    simp[APPEND_FRONT_LAST] >>
  `send = s /\ ret.iret_adopt_fmp = NONE` by
    (qpat_x_assum `step_inst_base _ _ = IntRet _ _` mp_tac >>
     simp[Once step_inst_base_def] >> Cases_on `eval_operands i.inst_operands s` >> simp[] >>
     rename1 `eval_operands _ _ = SOME vals` >> Cases_on `vals` >> simp[] >> strip_tac >> gvs[]) >>
  simp[] >> qexistsl_tac [`FRONT i.inst_operands`, `LAST i.inst_operands`] >>
  simp[] >>
  `opaque_use_ok fn /\ label_positions_ok i` by
    (qpat_assum `inliner_shape_ok _` mp_tac >>
     simp_tac (srw_ss()) [inliner_shape_ok_def, LET_THM, EVERY_MEM] >> strip_tac >>
     qpat_assum `!f. _ ==> canonical_param_prefix f /\ _` (qspec_then `fn` mp_tac) >> simp[]) >>
  `!op. MEM op (FRONT i.inst_operands) ==> MEM op i.inst_operands` by
    (rpt strip_tac >> qpat_assum `i.inst_operands = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
  conj_tac >-
    (simp[EVERY_MEM] >> qx_gen_tac `op` >> disch_tac >>
     `MEM op i.inst_operands` by (first_x_assum drule >> simp[]) >>
     qpat_x_assum `label_positions_ok i` mp_tac >>
     simp[label_positions_ok_def, EVERY_MEM] >> strip_tac >> first_x_assum drule >>
     Cases_on `op` >> simp[is_label_op_def, is_label_operand_def]) >>
  qx_gen_tac `v` >> disch_tac >>
  `MEM (Var v) i.inst_operands` by (first_x_assum drule >> simp[]) >>
  `MEM i.inst_opcode [RET; RETFMP; DRET]` by simp[] >>
  `~retpc_var fn v` by (drule_all ld_retpc_return_front >> simp[]) >>
  `taint_ok fn tn i s /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[ptr_discipline_def, EVERY_MEM] >> metis_tac[]) >>
  `op_taint tn (Var v) = {}` by
    (`~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by simp[] >>
     drule_all frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion >> simp[]) >>
  `op_prov G (Var v) = NONE /\ op_prov H (Var v) = NONE` by
    (drule (Q.INST [`op` |-> `Var v`] (SPEC_ALL inl_scalar_operand_provenance)) >>
     simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >> metis_tac[]) >>
  fs[op_prov_def, op_taint_def]
QED
