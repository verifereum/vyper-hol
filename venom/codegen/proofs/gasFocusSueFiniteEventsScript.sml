Theory gasFocusSueFiniteEvents
Ancestors o1ContractSue[qualified]
  singleUseExpansionSupplySim gasEvents o1PassLift
  singleUseExpansionSupplyProofs singleUseExpansionDefs irSupply
  stateFrame stateEquiv venomExecProps venomExecProofs
  venomExecSemantics venomWf venomInst venomState
  analysisSimDefs instIdxIndep execEquivParamProofs passSharedSubst
  venomFnScheduleRunner ctxLookupAgreeHelpers cfgWf contextCodegenRelProps
  venomWfProps singleUseExpansionBlockSegments

Theorem sue_assign_prefix_gas_events[local]:
  !assigns k bb tail t u.
  EVERY (\a. a.inst_opcode = ASSIGN) assigns /\
  DROP k bb.bb_instructions = assigns ++ tail /\
  run_insts fuel ctx assigns t = OK u ==>
  gas_events_block fuel ctx owner bb (t with vs_inst_idx := k) =
  gas_events_block fuel ctx owner bb (u with vs_inst_idx := k + LENGTH assigns)
Proof
  Induct >> rpt gen_tac
  >- simp[run_insts_def] >>
  strip_tac >> fs[] >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = h /\
   DROP (SUC k) bb.bb_instructions = assigns ++ tail` by
    (`k < LENGTH bb.bb_instructions` by
       (qpat_x_assum `DROP k _ = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
        simp[listTheory.LENGTH_DROP]) >>
     fs[rich_listTheory.DROP_CONS_EL]) >>
  `step_inst fuel ctx h (t with vs_inst_idx := k) =
   exec_result_map (\u. u with vs_inst_idx := k) (step_inst fuel ctx h t)` by
    (simp[Once step_inst_def] >> simp[Once step_inst_def] >>
     irule step_inst_inst_idx_indep >> simp[is_terminator_def]) >>
  Cases_on `step_inst fuel ctx h t` >> gvs[run_insts_def] >>
  simp[Once gas_events_block_def, get_instruction_def, gas_events_step_def,
       is_terminator_def, exec_result_map_def] >>
  first_x_assum (qspec_then `SUC k` mp_tac) >>
  pure_rewrite_tac[arithmeticTheory.ADD_CLAUSES] >>
  disch_then irule >> simp[]
QED

Theorem sue_rewritten_gas_events_step[local]:
  inst_wf inst /\ execution_frame s = execution_frame t /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
    inst.inst_operands ops /\
  (!i. i < LENGTH inst.inst_operands ==>
    !lbl. EL i inst.inst_operands = Label lbl ==> EL i ops = Label lbl) ==>
  gas_events_step fuel ctx owner (inst with inst_operands := ops) t =
  gas_events_step fuel ctx owner inst s
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (gvs[inst_wf_def] >>
      `newop = Label lbl` by
        (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
      gvs[decode_invoke_def] >>
      drule o1ContractSueTheory.sue_eval_operands_related >> strip_tac >>
      `!callee args. setup_callee callee args t = setup_callee callee args s` by
        (rpt gen_tac >> irule setup_callee_execution_frame >> simp[]) >>
      simp[gas_events_step_def, decode_invoke_def]) >>
  simp[gas_events_step_def]
QED

Theorem sue_segment_gas_events_step[local]:
  inst.inst_opcode <> PHI /\ inst_wf inst /\
  sue_block_seg_rel dfg supply fn' inst seg /\ sue_state_rel P s u /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  (!a op v. MEM a (FRONT seg) /\ a.inst_operands = [op] /\ a.inst_outputs = [v] ==>
       lookup_var v u = eval_operand op s) ==>
  gas_events_step fuel ctx owner (LAST seg) u = gas_events_step fuel ctx owner inst s
Proof
  strip_tac >> drule_all sue_block_seg_operand_provenance >> strip_tac >>
  drule sue_block_seg_syntax >> strip_tac >> fs[sue_seg_syntax_def] >>
  fs[rich_listTheory.LAST_APPEND_NOT_NIL, rich_listTheory.FRONT_APPEND_NOT_NIL] >>
  `execution_frame s = execution_frame u` by fs[sue_state_rel_def] >>
  `!i. i < LENGTH inst.inst_operands ==>
      !lbl. EL i inst.inst_operands = Label lbl ==> EL i ops = Label lbl` by
    (qpat_x_assum `inst.inst_opcode <> PHI ==> LIST_REL _ _ _` mp_tac >>
     simp[listTheory.LIST_REL_EL_EQN] >> metis_tac[]) >>
  `LIST_REL (\op nop. eval_operand nop u = eval_operand op s) inst.inst_operands ops` by
    (qpat_x_assum `LIST_REL _ inst.inst_operands ops` mp_tac >>
     simp[listTheory.LIST_REL_EL_EQN] >> strip_tac >> simp[] >> rpt strip_tac >>
     qpat_x_assum `!n. n < LENGTH _ ==> _ \/ _` (qspec_then `n` mp_tac) >>
     impl_tac >- decide_tac >> strip_tac
     >- (simp[] >> irule sue_state_rel_eval_operand >> qexists_tac `P` >>
         simp[] >> metis_tac[listTheory.EL_MEM]) >>
     simp[eval_operand_def] >> metis_tac[]) >>
  irule sue_rewritten_gas_events_step >> simp[] >> fs[execution_frame_def, venom_state_component_equality]
QED

Theorem sue_gas_events_step_idx[local]:
  gas_events_step fuel ctx owner inst (u with vs_inst_idx := k) =
  gas_events_step fuel ctx owner inst u
Proof
  simp[gas_events_step_def, setup_callee_def, eval_ops_inst_idx]
QED

Theorem sue_segment_indexed_gas_events[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = s.vs_current_bb /\ i < LENGTH bb.bb_instructions /\
  inst = EL i bb.bb_instructions /\ inst_wf inst /\
  inst.inst_opcode <> PHI /\ ~is_alloca_op inst.inst_opcode /\
  sue_boundary_defined fn bb i s /\ ir_supply_covers_fn supply fn /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn supply) bb.bb_instructions segs /\
  bb' = bb with bb_instructions := FLAT segs /\
  sue_state_rel (set (fn_ir_vars fn)) s t /\ t.vs_inst_idx = sue_segment_offset segs i ==>
  ?k u inst'.
    gas_events_block fuel ctx owner bb' t = gas_events_block fuel ctx owner bb' u /\
    gas_events_step fuel ctx owner inst' u = gas_events_step fuel ctx owner inst s /\
    u.vs_inst_idx = k /\ k < LENGTH bb'.bb_instructions /\
    EL k bb'.bb_instructions = inst' /\ inst'.inst_opcode = inst.inst_opcode /\
    SUC k = sue_segment_offset segs (SUC i) /\
    sue_result_rel (set (fn_ir_vars fn)) (step_inst fuel ctx inst s) (step_inst fuel ctx inst' u)
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `i < LENGTH segs` by simp[] >>
  `sue_block_seg_rel (dfg_build_function fn) supply fn' inst (EL i segs) /\
   sue_segment_copies fn supply inst (EL i segs)` by
    (qpat_x_assum `inst = _` SUBST_ALL_TAC >> fs[listTheory.LIST_REL_EL_EQN]) >>
  drule sue_block_seg_shape >> strip_tac >>
  drule_all sue_joined_segment_prefix_step >>
  disch_then (qspecl_then [`fuel`,`ctx`] strip_assume_tac) >>
  `EVERY (\a. a.inst_opcode = ASSIGN) (FRONT (EL i segs))` by
    fs[listTheory.EVERY_MEM] >>
  `DROP (sue_segment_offset segs i) bb'.bb_instructions =
     FRONT (EL i segs) ++ LAST (EL i segs)::FLAT (DROP (SUC i) segs)` by
    (simp[sue_segment_offset_drop] >>
     metis_tac[listTheory.APPEND_FRONT_LAST,listTheory.APPEND_ASSOC,listTheory.APPEND]) >>
  `t with vs_inst_idx := sue_segment_offset segs i = t` by
    simp[venom_state_component_equality] >>
  drule_all sue_assign_prefix_gas_events >> disch_then (qspec_then `owner` assume_tac) >>
  qabbrev_tac `k = sue_segment_offset segs i + LENGTH (FRONT (EL i segs))` >>
  `k < LENGTH bb'.bb_instructions /\ EL k bb'.bb_instructions = LAST (EL i segs)` by
    (qpat_assum `DROP _ bb'.bb_instructions = _ ++ _::_`
       (mp_tac o MATCH_MP sue_drop_prefix_index) >> simp[Abbr `k`]) >>
  `0 < LENGTH (EL i segs)` by (Cases_on `EL i segs` >> fs[]) >>
  `SUC k = sue_segment_offset segs (SUC i)` by
    (simp[Abbr `k`, sue_segment_offset_suc, rich_listTheory.LENGTH_FRONT] >> decide_tac) >>
  `gas_events_step fuel ctx owner (LAST (EL i segs)) u =
   gas_events_step fuel ctx owner inst s` by
    (irule sue_segment_gas_events_step >> simp[] >>
     conj_tac
     >- metis_tac[] >>
     conj_tac
     >- (qexists_tac `set (fn_ir_vars fn)` >> simp[] >>
         metis_tac[sue_original_operand_covered,listTheory.EL_MEM]) >>
     qexistsl [`dfg_build_function fn`,`fn'`,`supply`] >> metis_tac[]) >>
  qexistsl [`k`,`u with vs_inst_idx := k`,`LAST (EL i segs)`] >> simp[] >>
  rpt conj_tac
  >- (qpat_x_assum `gas_events_block fuel ctx owner bb' _ = _` mp_tac >> simp[Abbr `k`])
  >- (simp[sue_gas_events_step_idx] >> metis_tac[]) >>
  qpat_x_assum `sue_result_rel _ _ _` mp_tac >>
  once_rewrite_tac[GSYM (Q.INST [`n` |-> `0`, `m` |-> `0`] sue_result_rel_idx)] >>
  pure_rewrite_tac[sue_step_inst_idx_norm] >> simp[]
QED

Theorem sue_block_supply_gas_events:
  !i s t.
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = s.vs_current_bb /\ fn_reachable fn s.vs_current_bb /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn supply) bb.bb_instructions segs /\
  bb' = bb with bb_instructions := FLAT segs /\
  phi_prefix_length bb.bb_instructions <= i /\ i <= LENGTH bb.bb_instructions /\
  s.vs_inst_idx = i /\ t.vs_inst_idx = sue_segment_offset segs i /\
  sue_boundary_defined fn bb i s /\ sue_state_rel (set (fn_ir_vars fn)) s t ==>
  gas_events_block fuel ctx owner bb' t = gas_events_block fuel ctx owner bb s
Proof
  measureInduct_on `LENGTH bb.bb_instructions - i` >> rpt gen_tac >> strip_tac >>
  Cases_on `i = LENGTH bb.bb_instructions`
  >- (`LENGTH segs = LENGTH bb.bb_instructions` by metis_tac[sue_block_segs_shape] >>
      `sue_segment_offset segs i = LENGTH (FLAT segs)` by metis_tac[sue_segment_offset_end] >>
      gvs[] >> simp[Once gas_events_block_def, get_instruction_def] >>
      simp[Once gas_events_block_def, get_instruction_def]) >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  `inst_wf (EL i bb.bb_instructions)` by metis_tac[listTheory.EVERY_EL] >>
  `!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
       v IN set (fn_ir_vars fn)` by metis_tac[sue_original_operand_covered, listTheory.MEM_EL] >>
  `(EL i bb.bb_instructions).inst_opcode <> PHI` by metis_tac[sue_phi_suffix_nonphi] >>
  `!v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==> v IN FDOM s.vs_vars` by
    metis_tac[sue_boundary_operand_defined] >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
    (`!bbs. MEM bb bbs ==> MEM (EL i bb.bb_instructions) (fn_insts_blocks bbs)` by
       (Induct >> simp[fn_insts_blocks_def] >> metis_tac[listTheory.MEM_EL]) >>
     simp[fn_insts_def]) >>
  `(EL i bb.bb_instructions).inst_opcode <> ALLOCA` by
    (qpat_x_assum `EVERY (\inst. inst.inst_opcode <> ALLOCA) _` mp_tac >>
     simp[listTheory.EVERY_MEM] >> disch_then drule >> simp[]) >>
  `~is_alloca_op (EL i bb.bb_instructions).inst_opcode` by
    (qpat_x_assum `(EL i bb.bb_instructions).inst_opcode <> ALLOCA` mp_tac >>
     Cases_on `(EL i bb.bb_instructions).inst_opcode` >> simp[is_alloca_op_def]) >>
  `?k u inst'.
    gas_events_block fuel ctx owner bb' t = gas_events_block fuel ctx owner bb' u /\
    gas_events_step fuel ctx owner inst' u =
      gas_events_step fuel ctx owner (EL i bb.bb_instructions) s /\
    u.vs_inst_idx = k /\ k < LENGTH bb'.bb_instructions /\
    EL k bb'.bb_instructions = inst' /\
    inst'.inst_opcode = (EL i bb.bb_instructions).inst_opcode /\
    SUC k = sue_segment_offset segs (SUC i) /\
    sue_result_rel (set (fn_ir_vars fn))
      (step_inst fuel ctx (EL i bb.bb_instructions) s) (step_inst fuel ctx inst' u)` by
    (irule sue_segment_indexed_gas_events >> simp[] >>
     qexistsl [`bb`,`fn'`,`supply`] >> simp[]) >>
  suspend "step"
QED

Resume sue_block_supply_gas_events[step]:
  qpat_x_assum `gas_events_block _ _ _ bb' t = _` SUBST1_TAC >>
  `get_instruction bb s.vs_inst_idx = SOME (EL i bb.bb_instructions)` by
    simp[get_instruction_def] >>
  `get_instruction bb' u.vs_inst_idx = SOME inst'` by gvs[get_instruction_def] >>
  once_rewrite_tac[gas_events_block_def] >> simp[] >>
  Cases_on `step_inst fuel ctx (EL i bb.bb_instructions) s` >>
  Cases_on `step_inst fuel ctx inst' u` >>
  fs[sue_result_rel_def, lift_result_def] >>
  rename1 `sue_state_rel (set (fn_ir_vars fn)) v v'` >>
  Cases_on `is_terminator (EL i bb.bb_instructions).inst_opcode` >> simp[] >>
  `v.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `sue_boundary_defined fn bb (SUC i) (v with vs_inst_idx := SUC i)` by
    (irule sue_boundary_defined_step >> simp[] >> metis_tac[]) >>
  first_x_assum (qspec_then `SUC i` mp_tac) >>
  (impl_tac >- decide_tac) >>
  disch_then (qspecl_then [`v with vs_inst_idx := SUC i`,
    `v' with vs_inst_idx := sue_segment_offset segs (SUC i)`] mp_tac) >>
  simp[]
QED

Finalise sue_block_supply_gas_events

Theorem sue_function_supply_gas_events:
  !fuel st tt.
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ir_supply_covers_fn supply fn /\ ir_supply_inst_ok supply /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  fn_reachable fn st.vs_current_bb /\ strict_dom_vars_defined fn st /\
  sue_state_rel (set (fn_ir_vars fn)) st tt /\
  sue_function_phi_ready fn supply st tt ==>
  gas_events_blocks fuel ctx fn' tt = gas_events_blocks fuel ctx fn st
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (pure_once_rewrite_tac[gas_events_blocks_def] >> simp[]) >>
  `tt.vs_current_bb = st.vs_current_bb` by fs[sue_state_rel_def] >>
  Cases_on `lookup_block st.vs_current_bb fn.fn_blocks`
  >- (`lookup_block st.vs_current_bb fn'.fn_blocks = NONE` by
        (Cases_on `lookup_block st.vs_current_bb fn'.fn_blocks` >> simp[] >>
         drule_all sue_function_lookup_ready_back >> simp[]) >>
      pure_once_rewrite_tac[gas_events_blocks_def] >> simp[]) >>
  rename1 `lookup_block st.vs_current_bb fn.fn_blocks = SOME bb` >>
  drule_all sue_function_exec_segments >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = st.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `sue_phi_values_agree st tt bb.bb_instructions segs` by
    (fs[sue_function_phi_ready_def] >>
     first_x_assum irule >> fs[listTheory.LIST_REL_EL_EQN]) >>
  `sue_result_rel (set (fn_ir_vars fn))
     (eval_phis st bb.bb_instructions) (eval_phis tt (FLAT segs))` by
    (irule sue_joined_phi_entry >> simp[] >>
     qexistsl [`dfg_build_function fn`, `fn'`, `supply`] >> simp[]) >>
  drule sue_block_segs_phi_prefix >> strip_tac >>
  `sue_segment_offset segs (phi_prefix_length bb.bb_instructions) =
    phi_prefix_length bb.bb_instructions` by simp[sue_segment_offset_def] >>
  pure_once_rewrite_tac[gas_events_blocks_def] >> simp[] >>
  Cases_on `eval_phis st bb.bb_instructions` >>
  Cases_on `eval_phis tt (FLAT segs)` >>
  gvs[sue_result_rel_def, lift_result_def] >>
  suspend "block"
QED

Resume sue_function_supply_gas_events[block]:
  `sue_boundary_defined fn bb (phi_prefix_length bb.bb_instructions)
    (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[sue_boundary_defined_phis] >>
  `v.vs_current_bb = st.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `fn'.fn_name = fn.fn_name` by metis_tac[sue_expand_function_supply_identity] >>
  `gas_events_block fuel ctx fn'.fn_name (bb with bb_instructions := FLAT segs)
    (v' with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
   gas_events_block fuel ctx fn.fn_name bb
    (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[] >> irule sue_block_supply_gas_events >> simp[phi_prefix_length_le] >>
     qexistsl [`fn`,`fn'`,`segs`,`supply`] >> simp[]) >>
  `sue_result_rel (set (fn_ir_vars fn))
    (exec_block fuel ctx bb (v with vs_inst_idx := phi_prefix_length bb.bb_instructions))
    (exec_block fuel ctx (bb with bb_instructions := FLAT segs)
      (v' with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
    (!x y. exec_block fuel ctx bb
        (v with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK x /\
      exec_block fuel ctx (bb with bb_instructions := FLAT segs)
        (v' with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK y ==>
      sue_block_exit_values bb segs x y)` by
    (irule sue_exec_block_supply_sim >> simp[phi_prefix_length_le] >> metis_tac[]) >>
  Cases_on `exec_block fuel ctx bb
    (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  Cases_on `exec_block fuel ctx (bb with bb_instructions := FLAT segs)
    (v' with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  gvs[sue_result_rel_def, lift_result_def] >>
  suspend "exit"
QED

Resume sue_function_supply_gas_events[exit]:
  rename1 `sue_state_rel (set (fn_ir_vars fn)) src dst` >>
  `src.vs_halted = dst.vs_halted` by
    (fs[sue_state_rel_def] >>
     qpat_x_assum `execution_frame src = _` mp_tac >>
     simp[execution_frame_def, venom_state_component_equality]) >>
  Cases_on `src.vs_halted` >> gvs[] >>
  first_x_assum irule >> simp[] >>
  `fn_reachable fn src.vs_current_bb /\ strict_dom_vars_defined fn src` by
    (irule sue_exec_block_defined_exit >> simp[] >>
     qexistsl [`bb`, `ctx`, `fuel`,
       `v with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
     simp[phi_prefix_length_le]) >>
  simp[] >> irule sue_block_exit_phi_ready >> simp[] >>
  qexistsl [`bb`,`segs`] >> simp[]
QED

Finalise sue_function_supply_gas_events
