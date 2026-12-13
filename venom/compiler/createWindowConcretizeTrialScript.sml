Theory createWindowConcretizeTrial
Ancestors
  createWindowTrial concretizeMemLocDefs concretizePtrMixedLoadTransport concretizePtrOpaqueRetpc
  concretizePtrValueTransport concretizePtrComparisonTransport
  concretizePtrPrefixLedger concretizeStepStructure concretizePtrRequestHistory
  concretizePtrTaintContent concretizePtrSharedFields
  memSafeRun contextCodegenRel codegenRel unitMemInv unitTransformDefs ptrDiscipline venomExecSemantics
  venomState venomInst venomEffects memLocDefs finite_map list words arithmetic

Triviality window_mload_source_range:
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  eval_operand (Var v) s = SOME x /\ FLOOKUP G v = SOME (b,sz) /\
  ptr_state_ok lo G tn f i s ==>
  b <= w2n x /\ w2n x + 32 <= b + sz
Proof
  strip_tac >>
  `~in_revert_forward f s` by
    (simp[in_revert_forward_def] >> strip_tac >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  qpat_x_assum `ptr_state_ok _ _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC[ptr_state_ok_def, access_ok_def, mem_read_ops_def,
                   source_memory_read_ranges_def] >>
  ASM_REWRITE_TAC[] >>
  simp[op_prov_def]
QED

Triviality window_mload_skip_transfer:
  (!tv tr tw. skip tv tr tw i <=> v IN tv \/ Eff_MEMORY IN tw) /\
  (v IN sv ==> v IN tv) /\ (Eff_MEMORY IN sw ==> Eff_MEMORY IN tw) /\
  ~skip tv tr tw i ==>
  ~skip sv sr sw i
Proof
  metis_tac[]
QED

Triviality window_mload_dependent:
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] ==>
  !tv tr tw. window_dependent tv tr tw i <=> v IN tv \/ Eff_MEMORY IN tw
Proof
  strip_tac >>
  PURE_REWRITE_TAC[window_dependent_def, window_write_effects_def, inst_uses_def,
                   operand_vars_def, operand_var_def, read_effects_def, write_effects_def] >>
  ASM_REWRITE_TAC[] >>
  simp[operand_vars_def, operand_var_def, read_effects_def, write_effects_def,
       empty_effects_def, pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION]
QED

Triviality window_mload_target_point:
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] /\
  eval_operand (Var v) t = SOME y /\
  p <= w2n y /\ w2n y + 32 <= p + sz /\ p + sz <= eom /\
  (FLOOKUP Gt v = NONE \/ FLOOKUP Gt v = SOME (p,sz)) /\
  op_taint tt (Var v) = {} /\ w2n t.vs_initial_fmp <= w2n t.vs_fmp ==>
  static_mem_ok eom Ct g i t /\ ptr_state_ok eom Gt tt g i t
Proof
  strip_tac >>
  `w2n y + 32 <= eom` by decide_tac >>
  PURE_REWRITE_TAC[static_mem_ok_def, dalloca_no_wrap_def, inst_mem_ranges_def,
                   ptr_state_ok_def, access_ok_def, taint_ok_def,
                   mem_read_ops_def, source_memory_read_ranges_def,
                   source_memory_write_ranges_def] >>
  ASM_REWRITE_TAC[] >> gvs[op_prov_def]
QED

Triviality window_mload_execution:
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] /\
  i.inst_outputs = [out] /\ ~retpc_var f out /\
  eval_operand (Var v) s = SOME x /\ eval_operand (Var v) t = SOME y /\
  ptr_mixed_vars (births:(num # num, num # num) fmap) positions TG tn f g s t /\
  (!j. j < 32 /\ w2n x + j NOTIN tn.t_mem ==>
       read_byte (w2n x+j) s.vs_memory = read_byte (w2n y+j) t.vs_memory) /\
  step_inst_base i s = OK s' ==>
  ?t'. step_inst_base i t = OK t' /\
       ptr_mixed_vars births positions (step_prov PT TG i s')
         (step_taint i s s' tn) f g s' t'
Proof
  strip_tac >>
  qabbrev_tac `t' = update_var out (mload (w2n y) t) t` >>
  `step_inst_base i t = OK t'` by
    simp[Abbr `t'`, step_inst_base_def, exec_read1_def, eval_operands_def] >>
  qexists_tac `t'` >> simp[] >>
  mp_tac (Q.INST [`fuel` |-> `0`, `C` |-> `ARB:venom_context`,
                  `C'` |-> `ARB:venom_context`, `inst` |-> `i`,
                  `op` |-> `Var v`]
    (Q.INST_TYPE [`:'a` |-> `:num`] (SPEC_ALL ptr_mixed_mload_transport_back))) >>
  simp[step_inst_non_invoke] >> metis_tac[]
QED

Triviality window_mload_relocation:
  ptr_mixed_vars births positions TG tn f g s t /\ ~retpc_var f v /\
  eval_operand (Var v) s = SOME x /\
  FLOOKUP TG v = SOME (token,aid) /\
  FLOOKUP births (token,aid) = SOME (b,sz) /\
  FLOOKUP positions (Allocation aid) = SOME (p,sz) /\
  b <= w2n x /\ w2n x + 32 <= b+sz /\ p+sz < dimword(:256) ==>
  ?y. eval_operand (Var v) t = SOME y /\
      w2n y = p + (w2n x - b) /\ w2n y + 32 <= p+sz
Proof
  strip_tac >>
  fs[eval_operand_def] >>
  drule_all ptr_mixed_vars_lookup >>
  simp[ptr_lookup_transport_some, ptr_value_transport_def] >>
  strip_tac >>
  `w2n (x - n2w b + n2w p) = p + (w2n x - b)` by
    (irule ptr_closed_relocation_value >> simp[] >>
     qexists_tac `sz` >> simp[] >> decide_tac) >>
  decide_tac
QED

Triviality window_mload_slot_bytes:
  b <= w2n (x:bytes32) /\ w2n x + 32 <= b+sz /\
  w2n (y:bytes32) = p + (w2n x - b) /\
  (!j. j < sz /\ b+j NOTIN M ==>
       read_byte (b+j) sm = read_byte (p+j) tm) ==>
  !j. j < 32 /\ w2n x+j NOTIN M ==>
       read_byte (w2n x+j) sm = read_byte (w2n y+j) tm
Proof
  rpt strip_tac >>
  qpat_x_assum `!j. _ ==> _`
    (qspec_then `w2n x - b + j` mp_tac) >>
  `w2n x - b + j < sz /\ b+(w2n x-b+j) = w2n x+j /\
   p+(w2n x-b+j) = w2n y+j` by decide_tac >>
  ASM_REWRITE_TAC[]
QED

Theorem concretize_window_mload_point:
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] /\
  i.inst_outputs = [out] /\ ~retpc_var f v /\ ~retpc_var f out /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  raw_mem_ok C f i s /\ ptr_state_ok lo G tn f i s /\
  ptr_mixed_vars births positions TG tn f g s t /\
  ptr_history_content tn s t /\ FLOOKUP TG v = SOME (token,aid) /\
  ptr_ledger_erases dyn births TG G /\ FLOOKUP G v = SOME (b,sz) /\
  FLOOKUP positions (Allocation aid) = SOME (p,sz) /\
  p+sz <= eom /\ p+sz < dimword(:256) /\
  (FLOOKUP Gt v = NONE \/ FLOOKUP Gt v = SOME (p,sz)) /\
  op_taint tt (Var v) = {} /\
  (!j. j < sz /\ b+j NOTIN tn.t_mem ==>
       read_byte (b+j) s.vs_memory = read_byte (p+j) t.vs_memory) /\
  step_inst_base i s = OK s' ==>
  static_mem_ok eom Ct g i t /\ ptr_state_ok eom Gt tt g i t /\
  ?t'. step_inst_base i t = OK t' /\
       ptr_mixed_vars births positions (step_prov PT TG i s')
         (step_taint i s s' tn) f g s' t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?x. eval_operand (Var v) s = SOME x` by
    (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     simp[step_inst_base_def, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `FLOOKUP births (token,aid) = SOME (b,sz)` by
    (qpat_assum `ptr_ledger_erases _ _ _ _`
       (mp_tac o Q.SPEC `v` o CONJUNCT1 o REWRITE_RULE[ptr_ledger_erases_def]) >>
     simp[ptr_owner_erases_def]) >>
  drule_all window_mload_source_range >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all window_mload_relocation >>
  disch_then (qx_choose_then `y` (map_every assume_tac o CONJUNCTS)) >>
  `p <= w2n y` by decide_tac >>
  `w2n t.vs_initial_fmp <= w2n t.vs_fmp` by
    (drule ptr_history_content_control >>
     simp[ptr_taint_control_def, ptr_core_shared_def, ptr_shared_fields_def] >>
     disch_then (map_every assume_tac o CONJUNCTS) >> fs[raw_mem_ok_def]) >>
  `static_mem_ok eom Ct g i t /\ ptr_state_ok eom Gt tt g i t` by
    (mp_tac (SPEC_ALL window_mload_target_point) >> simp[]) >>
  asm_rewrite_tac[] >>
  `!j. j < 32 /\ w2n x+j NOTIN tn.t_mem ==>
       read_byte (w2n x+j) s.vs_memory = read_byte (w2n y+j) t.vs_memory` by
    (mp_tac (Q.INST [`M` |-> `tn.t_mem`, `sm` |-> `s.vs_memory`,
                     `tm` |-> `t.vs_memory`] (SPEC_ALL window_mload_slot_bytes)) >>
     simp[]) >>
  mp_tac (SPEC_ALL window_mload_execution) >> simp[]
QED

Theorem concretize_create_window_mload:
  create_window_ok
    (\G tn f i s. raw_mem_ok C f i s /\
                 (ptr_state_ok lo G tn f i s \/ decode_stop G tn f s))
    (\G tn f s. ~decode_stop G tn f s) f PG G0 tn0 start /\
  create_window (\G tn f s. ~decode_stop G tn f s)
    f PG (start with vs_gas_readings := rs) G0 tn0 sv sr sw G tn s /\
  create_window (\G tn f s. ~decode_stop G tn f s)
    g Pt (start_t with vs_gas_readings := rt) Gt0 tt0 tv tr tw Gt tt t /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bt /\
  get_instruction bt t.vs_inst_idx = SOME (concretize_inst_with_positions lp i) /\
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var v] /\
  i.inst_outputs = [out] /\ ~retpc_var f v /\ ~retpc_var f out /\
  ~decode_stop G tn f s /\ ~decode_stop Gt tt g t /\
  (v IN sv ==> v IN tv) /\ (Eff_MEMORY IN sw ==> Eff_MEMORY IN tw) /\
  ~window_dependent tv tr tw i /\
  ptr_mixed_vars births positions TG tn f g s t /\
  ptr_history_content tn s t /\ FLOOKUP TG v = SOME (token,aid) /\
  ptr_ledger_erases dyn births TG G /\ FLOOKUP G v = SOME (b,sz) /\
  FLOOKUP positions (Allocation aid) = SOME (p,sz) /\
  p+sz <= eom /\ p+sz < dimword(:256) /\
  (FLOOKUP Gt v = NONE \/ FLOOKUP Gt v = SOME (p,sz)) /\
  op_taint tt (Var v) = {} /\
  (!j. j < sz /\ b+j NOTIN tn.t_mem ==>
       read_byte (b+j) s.vs_memory = read_byte (p+j) t.vs_memory) /\
  step_inst_base i s = OK s' ==>
  static_mem_ok eom Ct g i t /\ ptr_state_ok eom Gt tt g i t /\
  ?t'. step_inst_base i t = OK t' /\
       ptr_mixed_vars births positions (step_prov PT TG i s')
         (step_taint i s s' tn) f g s' t' /\
       create_window (\G tn f s. ~decode_stop G tn f s)
         g Pt (start_t with vs_gas_readings := rt) Gt0 tt0
         (tv DIFF {out}) tr tw (step_prov Pt Gt i t') (step_taint i t t' tt)
         (t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `concretize_inst_with_positions lp i = i` by simp[concretize_positions_unchanged] >>
  `~window_dependent sv sr sw i` by
    (irule window_mload_skip_transfer >>
     drule_all window_mload_dependent >> metis_tac[]) >>
  `~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode` by
    simp[is_terminator_def, is_pseudo_def] >>
  `raw_mem_ok C f i s /\ ptr_state_ok lo G tn f i s` by
    (qpat_x_assum `create_window_ok _ _ _ _ _ _ _` mp_tac >>
     simp[create_window_ok_def] >>
     disch_then (qspecl_then [`rs`,`sv`,`sr`,`sw`,`G`,`tn`,`s`,`bb`,`i`] mp_tac) >>
     simp[]) >>
  drule_all concretize_window_mload_point >>
  disch_then (qspecl_then [`PT`,`Ct`] strip_assume_tac) >> simp[] >>
  rename1 `step_inst_base i t = OK target_post` >>
  mp_tac (Q.SPECL [`\G tn f s. ~decode_stop G tn f s`, `g`, `Pt`,
    `start_t with vs_gas_readings := rt`, `Gt0`, `tt0`, `tv`, `tr`, `tw`,
    `Gt`, `tt`, `t`, `bt`, `i`, `target_post`] create_window_step) >>
  simp[]
QED
