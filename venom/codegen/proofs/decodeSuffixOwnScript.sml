Theory decodeSuffixOwn
Ancestors
  decodeAbortBlock decodeSuffixConcrete decodeAbortDefs fnBlockBodyClasses fnBlockBodySteps
  symFrameInstOwn symControlTerminalDischargeOwn staticAbortProtectedActualPrefix
  symBodyStaticFacts asmOwnProtectedBoundTransport asmSpliceWithin asmOwnProtectedTrace asmSpliceOwn asmSymSem asmSem
  asmSymBridge codegenSymRel frameRel contextCodegenRel codegenRel unitShapeDefs
  venomExecProofs venomExecSemantics venomInstructionLookup venomState venomInst
  stackPlanGen planExec asmRunBounded asmSymWithin asmSymSemWithin asmRefinesWithin
  finalizerContract finalizerContractOwn list rich_list arithmetic o2UnitShapeDefs
  symControlTerminalPrepareOwn codegenSymO2Mode symEmitSim planEmissionProps stackOpSim asmIR asmSymTable asmSymTableProps asmSymForwardOwn codegenSymStaticAt o2DataLabelRefs codegenO2Layout

val _ = Parse.hide "cp";

Theorem decode_steps_own:
  (~allow_own \/ target_code = own) /\
  sym_steps_mode allow_own p env own n ss = res /\
  (!msg. res <> SymBad msg) ==>
  sym_steps_own p env target_code n ss = res
Proof
  Cases_on `allow_own` >> simp[sym_steps_mode_def] >> strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `T`, `own` |-> `target_code`] sym_steps_mode_nonbad) >>
  disch_then (qspecl_then [`n`,`ss`] mp_tac) >> simp[sym_steps_mode_def]
QED

Triviality pure_decode_plan_straight:
  pure_decode_opcode inst.inst_opcode /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops,final) ==>
  EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI") (execute_plan fmp ops)
Proof
  strip_tac >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> INVOKE /\
   inst.inst_opcode <> NOP /\ inst.inst_opcode <> JMP /\
   ~is_param_opcode inst.inst_opcode` by
    (Cases_on `inst.inst_opcode` >>
     fs[pure_decode_opcode_def, operand_only_opcode_def, is_param_opcode_iff]) >>
  qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_inst_plan_def] >>
  Cases_on `is_pre_codegen_opcode inst.inst_opcode` >> simp[] >>
  Cases_on `inst.inst_opcode = OFFSET`
  >- (simp[generate_offset_plan_def, LET_THM] >>
      Cases_on `EL 1 inst.inst_operands` >>
      simp[] >> strip_tac >> gvs[execute_plan_def, exec_stack_op_def]) >>
  simp[] >> strip_tac >>
  `EVERY (\op. EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI")
     (exec_stack_op fmp op)) ops` by
    (drule (Q.INST [`P` |-> `\op. EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI")
          (exec_stack_op fmp op)`] generate_regular_inst_plan_preserves) >>
     simp[] >> disch_then irule >> conj_tac
     >- (rpt gen_tac >> Cases_on `inst.inst_opcode` >>
         fs[pure_decode_opcode_def, operand_only_opcode_def, generate_emit_ops_def,
            venom_to_evm_name_def, LET_THM, exec_stack_op_def]) >>
     rpt strip_tac >> drule plan_admin_exec_safe >>
     disch_then (qspec_then `fmp` mp_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
  fs[execute_plan_def, EVERY_FLAT, EVERY_MAP]
QED

Triviality decode_assert_steps_mode:
  inst.inst_opcode = ASSERT /\ inst_wf inst /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops,final) /\
  asm_block_at p ss.sym_base.as_pc (execute_plan fmp ops) /\
  sym_steps_mode_at sh allow_own p env own (LENGTH (execute_plan fmp ops)) ss = SymOK out ==>
  sym_steps_mode allow_own p env own (LENGTH (execute_plan fmp ops)) ss = SymOK out
Proof
  strip_tac >>
  `?cond. inst.inst_operands = [cond]` by
    (qpat_assum `inst_wf inst` (mp_tac o REWRITE_RULE [venomWfTheory.inst_wf_def]) >>
     simp[LENGTH_EQ_NUM_compute]) >>
  drule_all_then strip_assume_tac assert_selected_prefix_decompose >>
  `EVERY plan_admin_op iops /\ EVERY plan_admin_op rops` by
    metis_tac[emit_input_plan_admin, reorder_plan_admin] >>
  qabbrev_tac `pre = execute_plan fmp (iops ++ rops ++ [SOEmit "ISZERO"; SOPushLabel "revert"])` >>
  `execute_plan fmp ops = pre ++ [AsmOp "JUMPI"]` by
    simp[Abbr `pre`, execute_plan_def, exec_stack_op_def] >>
  `EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI") pre` by
    (simp[Abbr `pre`, execute_plan_def, exec_stack_op_def] >>
     mp_tac (Q.INST [`ops` |-> `iops ++ rops`, `fmp` |-> `fmp`] plan_admin_execute_safe) >>
     simp[EVERY_MEM, execute_plan_def]) >>
  `asm_block_at p ss.sym_base.as_pc pre /\
   asm_block_at p (ss.sym_base.as_pc + LENGTH pre) [AsmOp "JUMPI"]` by
    fs[asm_block_at_append] >>
  `LENGTH (execute_plan fmp ops) = LENGTH pre + 1` by simp[] >>
  `?mid. sym_steps_mode_at sh allow_own p env own (LENGTH pre) ss = SymOK mid /\
    sym_steps_mode_at sh allow_own p env own 1 mid = SymOK out` by
    (qpat_assum `LENGTH (execute_plan fmp ops) = _` (fn eq =>
       qpat_assum `sym_steps_mode_at _ _ _ _ _ _ ss = SymOK out`
         (mp_tac o PURE_REWRITE_RULE [eq, sym_steps_mode_at_add])) >>
     Cases_on `sym_steps_mode_at sh allow_own p env own (LENGTH pre) ss` >> simp[]) >>
  `LENGTH pre <= LENGTH pre` by simp[] >>
  drule_all_then strip_assume_tac sym_steps_mode_at_straight >>
  `asm_block_at p mid.sym_base.as_pc [AsmOp "JUMPI"]` by fs[arithmeticTheory.ADD_COMM] >>
  `sym_steps_mode_at sh allow_own p env own 1 mid =
   sym_steps_mode allow_own p env own 1 mid` by
    (mp_tac (Q.INST [`name` |-> `"JUMPI"`, `ss` |-> `mid`] sym_steps_mode_at_single_non_jump) >>
     simp[]) >>
  qpat_assum `LENGTH (execute_plan fmp ops) = LENGTH pre + 1`
    (pure_rewrite_tac o single) >>
  simp[sym_steps_mode_add] >> gvs[]
QED

Theorem decode_suffix_frame_step_own_at[local]:
  body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []) /\
  asm_static_wf_tbl p /\
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else sh = ShapeO1 /\ label_flow_ok unit.cu_context) /\
  sym_unit_static_ok_at sh unit /\
  (sh = ShapeO2 ==> unit_data_refs_ok unit) /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  (!e. step_inst 0 unit.cu_context inst u <> Error e) ==>
  ((!v. step_inst 0 unit.cu_context inst u = OK v ==>
    ?ops remaining_ops final n b bs.
      sym_steps_mode allow_own p env own n ss = SymOK bs /\
      body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
        fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
        ps_dfs block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops (SUC k)
        final pc0 (v with vs_inst_idx := SUC k) b ra pc_ret rest mem0 /\
      sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs final b bs) /\
   (decode_fault_at inst u ==> ?n out.
      sym_steps_mode allow_own p env own n ss = SymRevert out /\
      out.sym_base.as_requests = u.vs_requests /\ out.sym_base.as_returndata = []))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `u`] decode_suffix_opcode_facts) >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_label_resolve_at >>
  disch_then (qspecl_then [`inst`,`0`] mp_tac) >> simp[] >> strip_tac >>
  drule_all body_plan_inv_step_at >>
  disch_then (qx_choosel_then [`ops`, `final`, `remaining_ops`]
    (map_every assume_tac o CONJUNCTS)) >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `!j. ~revert_forward_pair bb k j` by
    (simp[revert_forward_pair_def] >> metis_tac[]) >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >> gvs[unit_shape_ok_at_def, unit_shape_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  `inst.inst_opcode <> CODESIZE /\ inst.inst_opcode <> CODECOPY /\
    inst.inst_opcode <> ASSERT_UNREACHABLE /\
    inst_value_operands inst = inst.inst_operands` by
    (qpat_assum `pure_decode_opcode inst.inst_opcode \/ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `inst.inst_opcode` >>
     simp[pure_decode_opcode_def, operand_only_opcode_def, inst_value_operands_def]) >>
  `case sh of
     ShapeO1 => sym_data_label p env "code_end" /\
       (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label p env "runtime_begin")
   | ShapeO2 => !l.
        MEM (Label l) inst.inst_operands \/
        (?x z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x) ==>
        sym_data_label p env l` by
    (Cases_on `sh` >> simp[]
     >- (conj_tac >- (drule_all codegen_sym_code_end_label >> simp[]) >>
         `sym_unit_static_ok unit` by fs[sym_unit_static_ok_at_o1] >>
         strip_tac >> drule_all codegen_sym_runtime_begin_label >> simp[]) >>
     `unit_data_refs_ok unit` by simp[] >>
     rpt strip_tac
     >- (`MEM (Label l) (inst_value_operands inst)` by simp[] >>
         drule_all codegen_value_label_sym_data_label >> simp[]) >>
     drule data_ptr_var_value_label >>
     disch_then strip_assume_tac >>
     drule_all codegen_value_label_sym_data_label >> simp[]) >>
  `(case sh of
     ShapeO1 => !dst x sz w off. inst.inst_opcode = CODECOPY /\
       inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
       eval_operand (Var x) u = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2
   | ShapeO2 => !dst x sz l z w off. inst.inst_opcode = CODECOPY /\
       inst.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
       eval_operand (Var x) u = SOME w /\ FLOOKUP lo l = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2)` by (Cases_on `sh` >> simp[]) >>
  `asm_sym_rel_own lo p env own a ss` by
    (Cases_on `sh` >> fs[sym_frame_inv_own_at_def, asm_sym_rel_own_at_def]) >>
  conj_tac >- suspend "ordinary" >>
  suspend "fault"
QED

Resume decode_suffix_frame_step_own_at[ordinary]:
  gen_tac >> disch_tac >>
  qspecl_then [`sh`, `allow_own`, `own`, `0`, `unit.cu_context`, `cpl`, `lo`, `o2pc`,
    `p`, `lv`, `dfg`, `cfg`, `fn`, `inst`, `live_vars_at lv bb.bb_label (k + 1)`,
    `bb_is_halting bb`, `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`, `bb.bb_label`,
    `sb`, `ps`, `u`, `a`, `ops`, `final`, `r`, `ra`, `rest`, `mem0`, `env`,
    `ret`, `srest`, `labs`, `ss`] mp_tac sym_inst_frame_sim_deep_own_bounded_at >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  disch_then (qspec_then `v` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`n`,`b`,`bs`] (map_every assume_tac o CONJUNCTS)) >>
  `asm_block_at p ss.sym_base.as_pc (execute_plan cpl.cp_initial_fmp ops)` by
    (drule_then SUBST1_TAC asm_sym_rel_own_pc >> first_assum ACCEPT_TAC) >>
  `n = LENGTH (execute_plan cpl.cp_initial_fmp ops)` by simp[] >>
  `sym_steps_mode allow_own p env own n ss = SymOK bs` by
    (qpat_assum `n = LENGTH _` SUBST_ALL_TAC >>
     Cases_on `inst.inst_opcode = ASSERT`
     >- (drule_all decode_assert_steps_mode >> simp[]) >>
     `EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI")
        (execute_plan cpl.cp_initial_fmp ops)` by
       (Cases_on `inst.inst_opcode = NOP`
        >- (`ops = []` by
              gvs[generate_inst_plan_def, is_pre_codegen_opcode_def,
                  is_param_opcode_def, is_unlowered_fmp_opcode_def,
                  is_unlowered_internal_call_opcode_def, is_raw_fmp_opcode_def] >>
            simp[execute_plan_def]) >>
        `pure_decode_opcode inst.inst_opcode` by fs[] >>
        drule_all pure_decode_plan_straight >> simp[]) >>
     `LENGTH (execute_plan cpl.cp_initial_fmp ops) <=
      LENGTH (execute_plan cpl.cp_initial_fmp ops)` by simp[] >>
     drule_all sym_steps_mode_at_straight >> simp[]) >>
  qexistsl_tac [`ops`,`remaining_ops`,`final`,`n`,`b`,`bs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  irule body_plan_advance_at >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`a`,`0`,`inst`,`ps`,`rest_ops`,`u`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume decode_suffix_frame_step_own_at[fault]:
  disch_tac >>
  `inst.inst_opcode = ASSERT /\ step_inst 0 unit.cu_context inst u =
    Abort Revert_abort (revert_state (set_returndata [] u))` by
    (fs[decode_fault_at_def] >> simp[venomExecProofsTheory.step_inst_assert]) >>
  `MEM (AsmLabel "revert") p` by metis_tac[placed_revert_sym_code_label] >>
  `?off dest. FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
    FLOOKUP o2pc off = SOME dest /\
    asm_block_at p dest (execute_plan cpl.cp_initial_fmp revert_postamble)` by
    (qexistsl_tac [`roff`, `rpc`] >> simp[]) >>
  qspecl_then [`sh`, `0`, `unit.cu_context`, `cpl`, `lo`, `o2pc`,
    `p`, `lv`, `dfg`, `cfg`, `fn`, `inst`, `live_vars_at lv bb.bb_label (k + 1)`,
    `bb_is_halting bb`, `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`, `bb.bb_label`,
    `sb`, `ps`, `u`, `a`, `ops`, `final`, `r`, `ra`, `rest`, `mem0`, `env`,
    `ret`, `srest`, `labs`, `ss`, `allow_own`, `own`] mp_tac sym_abort_frame_sim_deep_own_at >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  disch_then (qspecl_then [`Revert_abort`, `revert_state (set_returndata [] u)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp_tac (srw_ss()) [] >>
  disch_then (qx_choosel_then [`n`, `out`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `inst.inst_opcode = ASSERT` (fn opcode =>
    qpat_x_assum `sym_terminal (sym_steps_mode_at _ _ _ _ _ _ _)`
      (assume_tac o SIMP_RULE (srw_ss()) [opcode, sym_steps_mode_at_o1])) >>
  `!msg. sym_steps_mode allow_own p env own n ss <> SymBad msg` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `sym_terminal (sym_steps_mode _ _ _ _ _ _)` mp_tac >>
     qpat_assum `sym_steps_mode _ _ _ _ _ _ = SymBad msg`
       (pure_rewrite_tac o single) >>
     simp[NoAsms, sym_terminal_def]) >>
  `sym_steps_own p env own n ss = sym_steps_mode allow_own p env own n ss` by
    (irule decode_steps_own >> simp[] >> qexistsl_tac [`allow_own`,`own`] >> simp[]) >>
  `sym_terminal (sym_steps_own p env own n ss)` by
    (qpat_assum `sym_steps_own p env own n ss = _` (pure_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  drule_all installed_symbolic_terminal_reloc >>
  qpat_assum `asm_steps _ _ _ n a = AsmRevert out` (pure_rewrite_tac o single) >>
  qpat_x_assum `sym_steps_own p env own n ss = sym_steps_mode _ _ _ _ _ _`
    (pure_rewrite_tac o single) >>
  Cases_on `sym_steps_mode allow_own p env own n ss` >>
  simp[asm_result_sym_def, sym_result_rel_def] >> strip_tac >>
  qexists_tac `n` >> simp[] >>
  fs[venom_asm_terminal_rel_def, revert_state_def, set_returndata_def] >>
  drule sym_obs_requests_returndata >> simp[sym_init_def] >>
  gvs[]
QED

Finalise decode_suffix_frame_step_own_at[local]

Theorem decode_suffix_frame_exit_mode_at[local]:
  !xs k prefix_ops rest_ops ps u a ss.
    body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
      fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
      ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
      u a ra pc_ret rest mem0 /\
    sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
    asm_static_wf_tbl p /\
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else sh = ShapeO1 /\ label_flow_ok unit.cu_context) /\
    sym_unit_static_ok_at sh unit /\
  (sh = ShapeO2 ==> unit_data_refs_ok unit) /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
    DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    ?n out. sym_steps_mode allow_own p env own n ss = SymRevert out /\
      out.sym_base.as_requests = u.vs_requests /\ out.sym_base.as_returndata = []
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.ISPECL [
    `\k u (pre,suf,plan,st,sy).
      body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
        fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
        ps_dfs block_ops ps_dfs_after ps_after pre suf k plan pc0
        u st ra pc_ret rest mem0 /\
      sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs plan st sy`,
    `\limit:num u:venom_state (pre:stack_op list,suf:stack_op list,plan:plan_state,st:asm_state,sy:sym_state).
      ?n out. sym_steps_mode allow_own p env own n sy = SymRevert out /\
      out.sym_base.as_requests = u.vs_requests /\ out.sym_base.as_returndata = []`]
    (Q.GENL [`inv_at`, `exit_at`]
      (Q.INST [`ctx` |-> `unit.cu_context`] decode_suffix_frame_induction))) >>
  simp[pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD] >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> fs[body_plan_inv_reloc_at_def])
      >- (rpt gen_tac >> strip_tac >>
          rename1 `decode_fault_at (EL slot bb.bb_instructions) state` >>
          rename1 `sym_frame_inv_own_at sh lo p env own _ _ _ _ _ _ plan st sy` >>
          rename1 `body_plan_inv_reloc_at sh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ prefix remaining slot plan pc0 state st ra pc_ret rest mem0` >>
          mp_tac (Q.INST [`inst` |-> `EL slot bb.bb_instructions`, `k` |-> `slot`, `ps` |-> `plan`,
            `u` |-> `state`, `a` |-> `st`, `ss` |-> `sy`,
            `prefix_ops` |-> `prefix`, `rest_ops` |-> `remaining`] decode_suffix_frame_step_own_at) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
          disch_then (irule o CONJUNCT2) >> simp[]) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      rename1 `sym_frame_inv_own_at sh lo p env own _ _ _ _ _ _ plan st sy` >>
      rename1 `step_inst 0 unit.cu_context (EL slot bb.bb_instructions) state = OK next` >>
      rename1 `body_plan_inv_reloc_at sh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         _ _ _ _ _ prefix remaining slot plan pc0 state st ra pc_ret rest mem0` >>
      mp_tac (Q.INST [`inst` |-> `EL slot bb.bb_instructions`, `k` |-> `slot`, `ps` |-> `plan`,
        `u` |-> `state`, `a` |-> `st`, `ss` |-> `sy`,
        `prefix_ops` |-> `prefix`, `rest_ops` |-> `remaining`] decode_suffix_frame_step_own_at) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
      disch_then (qspec_then `next` mp_tac o CONJUNCT1) >>
      simp[] >> disch_then (qx_choosel_then [`ops`,`remain`,`final`,`steps`,`mid`,`mid_sym`]
        (map_every assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`prefix ++ ops`,`remain`,`final`,`mid`,`mid_sym`] >>
      simp[] >> disch_then (qx_choosel_then [`suffix_steps`,`out`] strip_assume_tac) >>
      `next.vs_requests = state.vs_requests` by
        (qpat_assum `next = state with vs_vars := _`
          (mp_tac o AP_TERM ``venom_state_vs_requests``) >> simp[]) >>
      qexistsl_tac [`steps + suffix_steps`,`out`] >> simp[sym_steps_mode_add]) >>
  disch_then (qspecl_then [`k`,`u`,`prefix_ops`,`rest_ops`,`ps`,`a`,`ss`] mp_tac) >>
  simp[]
QED

Theorem decode_suffix_frame_exit_own_at:
  !xs k prefix_ops rest_ops ps u a ss.
    body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
      fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
      ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
      u a ra pc_ret rest mem0 /\
    sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
    asm_static_wf_tbl p /\
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else sh = ShapeO1 /\ label_flow_ok unit.cu_context) /\
  (~allow_own \/ target_code = own) /\
    sym_unit_static_ok_at sh unit /\
  (sh = ShapeO2 ==> unit_data_refs_ok unit) /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
    DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    asm_own_protected_exit p env target_code u.vs_requests ss
Proof
  rpt gen_tac >> strip_tac >>
  drule_all decode_suffix_frame_exit_mode_at >>
  disch_then (qx_choosel_then [`n`,`out`] strip_assume_tac) >>
  simp[asm_own_protected_exit_def] >> qexistsl_tac [`n`,`out`] >> simp[] >>
  irule decode_steps_own >> simp[] >> qexistsl_tac [`allow_own`,`own`] >> simp[]
QED

Triviality decode_canonical_within_own:
  sym_run_within_for (sym_step_own p env own) (sym_gas_ok H) (\i. F) p k ss /\
  sym_steps p env n ss = SymRevert sout ==>
  sym_run_within_for (sym_step_own p env target_code) (sym_gas_ok H) (\i. F) p k ss
Proof
  strip_tac >> drule sym_within_terminal_steps >>
  disch_then (qx_choose_then `m` strip_assume_tac) >>
  `!j msg. sym_steps p env j ss <> SymBad msg` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `sym_steps p env n ss = SymRevert sout` mp_tac >>
     Cases_on `j <= n`
     >- (`n = j + (n-j)` by decide_tac >> pop_assum SUBST1_TAC >>
         simp[Once asmSpliceTheory.sym_steps_add]) >>
     `j = n + (j-n)` by decide_tac >>
     qpat_x_assum `sym_steps p env j ss = SymBad msg` mp_tac >>
     pop_assum SUBST1_TAC >> simp[Once asmSpliceTheory.sym_steps_add]) >>
  `!j code. sym_steps_own p env code j ss = sym_steps p env j ss` by
    (rpt gen_tac >>
     mp_tac (Q.INST [`allow_own` |-> `T`, `own` |-> `code`] sym_steps_mode_nonbad) >>
     disch_then (qspecl_then [`j`, `ss`] mp_tac) >> simp[sym_steps_mode_def]) >>
  irule sym_run_within_for_mono >> qexists_tac `m` >> simp[] >>
  match_mp_tac own_gas_steps_within >>
  conj_tac
  >- (qpat_assum `!j code. sym_steps_own p env code j ss = _`
        (assume_tac o Q.SPECL [`m`, `own`]) >>
      fs[]) >>
  qpat_assum `own_gas_prefix p env own H m ss` (mp_tac o BETA_RULE) >>
  BETA_TAC >> simp[] >> metis_tac[]
QED

Theorem decode_suffix_frame_within_own_at:
  !xs k prefix_ops rest_ops ps u a ss.
    body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
      fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
      ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
      u a ra pc_ret rest mem0 /\
    sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
    asm_static_wf_tbl p /\
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else sh = ShapeO1 /\ label_flow_ok unit.cu_context) /\
  (~allow_own \/ target_code = own) /\
    sym_unit_static_ok_at sh unit /\
  (sh = ShapeO2 ==> unit_data_refs_ok unit) /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
    DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    sym_run_within_for (sym_step_own p env target_code)
      (sym_gas_ok (2 * dimword (:256))) (\i. F) p
      (SUC (LENGTH xs * (LENGTH p + 8))) ss
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all decode_suffix_frame_revert_reloc >>
  disch_then (qx_choosel_then [`m`,`cout`] strip_assume_tac) >>
  `asm_run_bounded lo o2pc p (2 * dimword (:256))
      (SUC m) a` by
    (irule create_safe_prefix_run_bounded >> simp[] >>
     qexists_tac `AsmRevert cout` >> simp[]) >>
  `asm_run_bounded lo o2pc p (2 * dimword (:256))
      (SUC (LENGTH xs * (LENGTH p + 8))) a` by
    (irule asm_run_bounded_mono >> qexists_tac `SUC m` >> simp[]) >>
  drule_all decode_suffix_frame_exit_mode_at >>
  disch_then (qx_choosel_then [`n`,`sout`] strip_assume_tac) >>
  `asm_sym_rel_own lo p env own a ss` by
    (Cases_on `sh` >> fs[sym_frame_inv_own_at_def, asm_sym_rel_own_at_def]) >>
  `sym_steps_own p env own n ss = SymRevert sout` by
    (irule decode_steps_own >> simp[] >> qexistsl_tac [`allow_own`,`own`] >> simp[]) >>
  `sym_run_own p env own n ss = SymRevert sout` by
    (mp_tac (Q.INST [`allow_own` |-> `T`] sym_steps_mode_terminal_run) >>
     disch_then (qspecl_then [`n`, `ss`, `0`] mp_tac) >>
     simp[sym_terminal_def, sym_steps_mode_def]) >>
  `!fuel msg. sym_run_own p env own fuel ss <> SymBad msg` by
    (irule sym_terminal_own_not_bad >> qexists_tac `n` >> simp[sym_terminal_def]) >>
  `sym_run_within_for (sym_step_own p env own) (sym_gas_ok (2 * dimword (:256)))
      (\i. F) p (SUC (LENGTH xs * (LENGTH p + 8))) ss` by
    (`code_jump_map_ok p lo o2pc` by fs[body_plan_inv_reloc_at_def] >>
     mp_tac (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `o2pc`,
       `allow_own` |-> `T`, `H` |-> `2 * dimword (:256)`]
       asm_run_bounded_sym_within_mode_at) >>
     disch_then (qspecl_then [`SUC (LENGTH xs * (LENGTH p + 8))`, `a`, `ss`] mp_tac) >>
     simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  Cases_on `allow_own` >> gvs[] >>
  fs[sym_steps_mode_def] >> drule_all decode_canonical_within_own >> simp[]
QED

Theorem decode_suffix_frame_within_own:
  !xs k prefix_ops rest_ops ps u a ss.
    body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
      fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
      ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
      u a ra pc_ret rest mem0 /\
    sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
    code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  (~allow_own \/ target_code = own) /\
    sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
    DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    sym_run_within_for (sym_step_own p env target_code)
      (sym_gas_ok (2 * dimword (:256))) (\i. F) p
      (SUC (LENGTH xs * (LENGTH p + 8))) ss
Proof
  rpt gen_tac >> strip_tac >>
  `asm_static_wf_tbl p` by metis_tac[asm_static_wf_tbl_of_wf] >>
  qhdtm_assum `body_plan_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_o1_alias_def]) >>
  irule (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`]
    (SPEC_ALL decode_suffix_frame_within_own_at)) >>
  simp[GSYM sym_frame_inv_own_o1_def] >> metis_tac[]
QED
