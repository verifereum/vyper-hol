Theory decodeSuffixOwn
Ancestors
  decodeAbortBlock decodeSuffixConcrete decodeAbortDefs fnBlockBodyClasses fnBlockBodySteps
  symFrameInstOwn symControlTerminalDischargeOwn staticAbortProtectedActualPrefix
  symBodyStaticFacts asmOwnProtectedBoundTransport asmSpliceWithin asmOwnProtectedTrace asmSpliceOwn asmSymSem asmSem
  asmSymBridge codegenSymRel frameRel contextCodegenRel codegenRel unitShapeDefs
  venomExecProofs venomExecSemantics venomInstructionLookup venomState venomInst
  stackPlanGen planExec asmRunBounded asmSymWithin asmSymSemWithin asmRefinesWithin
  finalizerContract finalizerContractOwn list rich_list arithmetic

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

Theorem decode_suffix_frame_step_own[local]:
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []) /\
  code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  (!e. step_inst 0 unit.cu_context inst u <> Error e) ==>
  ((!v. step_inst 0 unit.cu_context inst u = OK v ==>
    ?ops remaining_ops final n b bs.
      sym_steps_mode allow_own p env own n ss = SymOK bs /\
      body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
        fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
        ps_dfs block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops (SUC k)
        final pc0 (v with vs_inst_idx := SUC k) b ra pc_ret rest mem0 /\
      sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs final b bs) /\
   (decode_fault_at inst u ==> ?n out.
      sym_steps_mode allow_own p env own n ss = SymRevert out /\
      out.sym_base.as_requests = u.vs_requests /\ out.sym_base.as_returndata = []))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `u`] decode_suffix_opcode_facts) >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_label_resolve_reloc >>
  disch_then (qspecl_then [`inst`,`0`] mp_tac) >> simp[] >> strip_tac >>
  drule_all body_plan_inv_step_reloc >>
  disch_then (qx_choosel_then [`ops`, `final`, `remaining_ops`]
    (map_every assume_tac o CONJUNCTS)) >>
  qhdtm_assum `body_plan_inv_reloc`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `!j. ~revert_forward_pair bb k j` by
    (simp[revert_forward_pair_def] >> metis_tac[]) >>
  `fn_shape_ok fn` by fs[unit_shape_ok_def, EVERY_MEM] >>
  `inst.inst_opcode <> CODESIZE /\ inst.inst_opcode <> CODECOPY` by
    (qpat_assum `pure_decode_opcode inst.inst_opcode \/ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[pure_decode_opcode_def, operand_only_opcode_def] >>
     strip_tac >> gvs[]) >>
  `sym_data_label p env "code_end" /\
   (MEM (Label "runtime_begin") inst.inst_operands ==> sym_data_label p env "runtime_begin")` by
    (conj_tac >- (drule_all codegen_sym_code_end_label >> simp[]) >>
     strip_tac >> drule_all codegen_sym_runtime_begin_label >> simp[]) >>
  conj_tac >- suspend "ordinary" >>
  suspend "fault"
QED

Resume decode_suffix_frame_step_own[ordinary]:
  gen_tac >> disch_tac >>
  qspecl_then [`allow_own`, `own`, `0`, `unit.cu_context`, `cpl`, `lo`, `build_offset_to_pc p`,
    `p`, `lv`, `dfg`, `cfg`, `fn`, `inst`, `live_vars_at lv bb.bb_label (k + 1)`,
    `bb_is_halting bb`, `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`, `bb.bb_label`,
    `sb`, `ps`, `u`, `a`, `ops`, `final`, `r`, `ra`, `rest`, `mem0`, `env`,
    `ret`, `srest`, `labs`, `ss`] mp_tac sym_inst_frame_sim_deep_own >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  disch_then (qspec_then `v` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`n`,`b`,`bs`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`ops`,`remaining_ops`,`final`,`n`,`b`,`bs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  irule body_plan_advance_reloc >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`a`,`0`,`inst`,`ps`,`rest_ops`,`u`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume decode_suffix_frame_step_own[fault]:
  disch_tac >>
  `inst.inst_opcode = ASSERT /\ step_inst 0 unit.cu_context inst u =
    Abort Revert_abort (revert_state (set_returndata [] u))` by
    (fs[decode_fault_at_def] >> simp[venomExecProofsTheory.step_inst_assert]) >>
  `MEM (AsmLabel "revert") p` by metis_tac[placed_revert_sym_code_label] >>
  `?off dest. FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
    FLOOKUP (build_offset_to_pc p) off = SOME dest /\
    asm_block_at p dest (execute_plan cpl.cp_initial_fmp revert_postamble)` by
    (qexistsl_tac [`roff`, `rpc`] >> simp[]) >>
  qspecl_then [`0`, `unit.cu_context`, `cpl`, `lo`, `build_offset_to_pc p`,
    `p`, `lv`, `dfg`, `cfg`, `fn`, `inst`, `live_vars_at lv bb.bb_label (k + 1)`,
    `bb_is_halting bb`, `k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode`, `bb.bb_label`,
    `sb`, `ps`, `u`, `a`, `ops`, `final`, `r`, `ra`, `rest`, `mem0`, `env`,
    `ret`, `srest`, `labs`, `ss`, `allow_own`, `own`] mp_tac sym_abort_frame_sim_deep_own >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  disch_then (qspecl_then [`Revert_abort`, `revert_state (set_returndata [] u)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp_tac (srw_ss()) [] >>
  disch_then (qx_choosel_then [`n`, `out`] (map_every assume_tac o CONJUNCTS)) >>
  `!msg. sym_steps_mode allow_own p env own n ss <> SymBad msg` by
    (gen_tac >> strip_tac >> fs[sym_terminal_def]) >>
  `sym_steps_own p env own n ss = sym_steps_mode allow_own p env own n ss` by
    (irule decode_steps_own >> simp[] >> qexistsl_tac [`allow_own`,`own`] >> simp[]) >>
  `sym_terminal (sym_steps_own p env own n ss)` by simp[] >>
  `asm_sym_rel_own lo p env own a ss` by fs[sym_frame_inv_own_def] >>
  drule_all installed_symbolic_terminal >>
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

Finalise decode_suffix_frame_step_own[local]

Theorem decode_suffix_frame_exit_mode[local]:
  !xs k prefix_ops rest_ops ps u a ss.
    body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
      fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
      ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
      u a ra pc_ret rest mem0 /\
    sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
    code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
    sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
    DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    ?n out. sym_steps_mode allow_own p env own n ss = SymRevert out /\
      out.sym_base.as_requests = u.vs_requests /\ out.sym_base.as_returndata = []
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.ISPECL [
    `\k u (pre,suf,plan,st,sy).
      body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
        fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
        ps_dfs block_ops ps_dfs_after ps_after pre suf k plan pc0
        u st ra pc_ret rest mem0 /\
      sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs plan st sy`,
    `\limit:num u:venom_state (pre:stack_op list,suf:stack_op list,plan:plan_state,st:asm_state,sy:sym_state).
      ?n out. sym_steps_mode allow_own p env own n sy = SymRevert out /\
      out.sym_base.as_requests = u.vs_requests /\ out.sym_base.as_returndata = []`]
    (Q.GENL [`inv_at`, `exit_at`]
      (Q.INST [`ctx` |-> `unit.cu_context`] decode_suffix_frame_induction))) >>
  simp[pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD] >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> fs[body_plan_inv_reloc_def])
      >- (rpt gen_tac >> strip_tac >>
          rename1 `decode_fault_at (EL slot bb.bb_instructions) state` >>
          rename1 `sym_frame_inv_own lo p env own _ _ _ _ _ _ plan st sy` >>
          rename1 `body_plan_inv_reloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ prefix remaining slot plan pc0 state st ra pc_ret rest mem0` >>
          mp_tac (Q.INST [`inst` |-> `EL slot bb.bb_instructions`, `k` |-> `slot`, `ps` |-> `plan`,
            `u` |-> `state`, `a` |-> `st`, `ss` |-> `sy`,
            `prefix_ops` |-> `prefix`, `rest_ops` |-> `remaining`] decode_suffix_frame_step_own) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
          disch_then (irule o CONJUNCT2) >> simp[]) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      rename1 `sym_frame_inv_own lo p env own _ _ _ _ _ _ plan st sy` >>
      rename1 `step_inst 0 unit.cu_context (EL slot bb.bb_instructions) state = OK next` >>
      rename1 `body_plan_inv_reloc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         _ _ _ _ _ prefix remaining slot plan pc0 state st ra pc_ret rest mem0` >>
      mp_tac (Q.INST [`inst` |-> `EL slot bb.bb_instructions`, `k` |-> `slot`, `ps` |-> `plan`,
        `u` |-> `state`, `a` |-> `st`, `ss` |-> `sy`,
        `prefix_ops` |-> `prefix`, `rest_ops` |-> `remaining`] decode_suffix_frame_step_own) >>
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

Theorem decode_suffix_frame_exit_own:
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
    asm_own_protected_exit p env target_code u.vs_requests ss
Proof
  rpt gen_tac >> strip_tac >>
  drule_all decode_suffix_frame_exit_mode >>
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
  drule_all decode_suffix_frame_revert_reloc >>
  disch_then (qx_choosel_then [`m`,`cout`] strip_assume_tac) >>
  `asm_run_bounded lo (build_offset_to_pc p) p (2 * dimword (:256))
      (SUC m) a` by
    (irule create_safe_prefix_run_bounded >> simp[] >>
     qexists_tac `AsmRevert cout` >> simp[]) >>
  `asm_run_bounded lo (build_offset_to_pc p) p (2 * dimword (:256))
      (SUC (LENGTH xs * (LENGTH p + 8))) a` by
    (irule asm_run_bounded_mono >> qexists_tac `SUC m` >> simp[]) >>
  drule_all decode_suffix_frame_exit_mode >>
  disch_then (qx_choosel_then [`n`,`sout`] strip_assume_tac) >>
  `asm_sym_rel_own lo p env own a ss` by fs[sym_frame_inv_own_def] >>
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
    (mp_tac (Q.INST [`allow_own` |-> `T`, `H` |-> `2 * dimword (:256)`]
       asm_run_bounded_sym_within_mode) >>
     disch_then (qspecl_then [`SUC (LENGTH xs * (LENGTH p + 8))`, `a`, `ss`] mp_tac) >>
     simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  Cases_on `allow_own` >> gvs[] >>
  fs[sym_steps_mode_def] >> drule_all decode_canonical_within_own >> simp[]
QED
