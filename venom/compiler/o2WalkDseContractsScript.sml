Theory o2WalkDseContracts
Ancestors
  o2WalkDseRound o2WalkDseFirstRepeat o2WalkStepWrappers o2FnRowCheck o2WalkCert o2WalkCertIntro o2WalkSsaOutputs
  o2WalkRetpcFrame o2DseSyntax o2PassContract o1PassContract fnScheduleRowContract
  o2UnitShapeDefs unitShapeDefs o2UnitShapeProps o2ScfgDjumpSccpRow
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  deadStoreElimDefs deadStoreElimRefDefs deadStoreElimStructure
  passSharedDefs passTransform concretizeAllocationFree fmpRestoreEraseProps
  cfgReachability o1ContractMakeSsaPtrOk venomEffects icfOutputsSingle
  fmpRestoreCheck unitLabelMapIdentity irSupply
  venomWf venomWfProps venomInst venomFnInstsProofs list rich_list pair pred_set

Overload dse_keeps_outputs[local] = ``
  \ids f. !i. MEM i (fn_insts f) /\ i.inst_id IN ids ==> i.inst_outputs = []``

Triviality dse_round_writer_retained:
  dse_keeps_outputs ids f /\ MEM i (fn_insts f) /\ MEM v i.inst_outputs ==>
  dse_inst ids space i = i
Proof
  rw[dse_inst_def] >> metis_tac[MEM]
QED

Triviality dse_round_geometry:
  fn_labels (dse_single_pass ids space f) = fn_labels f /\
  fn_entry_label (dse_single_pass ids space f) = fn_entry_label f /\
  (wf_function f ==> wf_function (dse_single_pass ids space f)) /\
  (first_block_no_phi f ==> first_block_no_phi (dse_single_pass ids space f))
Proof
  simp[dse_single_pass_preserves_wf] >> Cases_on `f.fn_blocks` >>
  simp[dse_single_pass_def, function_map_transform_def, fn_labels_def, fn_entry_label_def,
       entry_block_def, block_map_transform_label, MAP_MAP_o, combinTheory.o_DEF,
       first_block_no_phi_def, block_map_transform_def, EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> fs[dse_inst_def] >>
  qpat_x_assum `(if _ then _ else _).inst_opcode = PHI` mp_tac >>
  IF_CASES_TAC >> simp[mk_nop_inst_def] >> metis_tac[]
QED

Triviality dse_round_retpc:
  wf_function f /\ all_reachable f /\ wf_ssa f /\ dse_keeps_outputs ids f /\
  retpc_shape_ok f /\ opaque_use_ok f ==>
  retpc_shape_ok (dse_single_pass ids space f) /\
  opaque_use_ok (dse_single_pass ids space f)
Proof
  strip_tac >>
  qabbrev_tac `g = dse_single_pass ids space f` >>
  `fn_insts g = MAP (dse_inst ids space) (fn_insts f)` by
    simp[Abbr `g`, dse_single_pass_def, fn_insts_map_instructions] >>
  `wf_ssa g` by
    (simp[Abbr `g`] >> irule dse_single_pass_preserves_wf_ssa >>
     simp[] >> metis_tac[dse_round_writer_retained]) >>
  `reachable_fn f = f /\ reachable_fn g = g` by
    (`all_reachable g` by
       (irule cfg_preserves_all_reachable >> qexists_tac `f` >>
        simp[Abbr `g`, dse_round_geometry, dse_cfg_and_dominates]) >>
     metis_tac[mssa_reachable_fn_identity]) >>
  qabbrev_tac `edited = MAP (\i. i.inst_opcode)
    (FILTER (\i. is_memory_def_opcode space i.inst_opcode) (fn_insts f)) ++ [NOP]` >>
  match_mp_tac (Q.INST [`fn` |-> `f`, `ops` |-> `edited`] retpc_frame_transport_opcode_edits) >>
  asm_simp_tac bool_ss [] >> rpt conj_tac
  >- (simp[Abbr `edited`, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
      rpt strip_tac >> Cases_on `space` >>
      gvs[is_memory_def_opcode_def, is_terminator_def, write_effects_def, empty_effects_def])
  >- (simp[Abbr `edited`, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
      rpt strip_tac >> qexists_tac `i` >> rw[dse_inst_def] >> metis_tac[]) >>
  simp[Abbr `edited`, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM src (fn_insts f)` >>
  Cases_on `src.inst_id IN ids /\ is_memory_def_opcode space src.inst_opcode` >>
  gvs[dse_inst_def, mk_nop_inst_def]
QED

Triviality dse_round_pre_fmp:
  dse_keeps_outputs ids f /\ pre_fmp_syntax_ok f ==>
  pre_fmp_syntax_ok (dse_single_pass ids space f)
Proof
  strip_tac >>
  `fn_insts (dse_single_pass ids space f) = MAP (dse_inst ids space) (fn_insts f)` by
    simp[dse_single_pass_def, fn_insts_map_instructions] >>
  `!xs. (!i. MEM i xs ==> MEM i (fn_insts f)) ==>
       !v. FILTER (\i. MEM v i.inst_outputs) (MAP (dse_inst ids space) xs) =
           FILTER (\i. MEM v i.inst_outputs) xs` by
    (Induct >> simp[] >> rpt strip_tac >>
     rename1 `dse_inst ids space i` >>
     Cases_on `MEM v i.inst_outputs`
     >- (`MEM i (fn_insts f)` by simp[] >>
         drule_all dse_round_writer_retained >> simp[] >> metis_tac[]) >>
     `~MEM v (dse_inst ids space i).inst_outputs` by rw[dse_inst_def, mk_nop_inst_def] >>
     simp[] >> metis_tac[]) >>
  irule pre_fmp_syntax_ok_intro >> simp[MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM i (fn_insts f)` >>
  `dse_inst ids space i = i` by
    (qpat_x_assum `~pre_fmp_opcode (dse_inst ids space i).inst_opcode` mp_tac >>
     rw[dse_inst_def, mk_nop_inst_def, pre_fmp_opcode_def]) >>
  `i.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  metis_tac[]
QED

Overload dse_walk_state[local] = ``
  \ctx s src f.
    wf_function f /\ all_reachable f /\ wf_ssa f /\ pre_fmp_syntax_ok f /\
    first_block_no_phi f /\ f.fn_name = src.fn_name /\
    fn_labels f = fn_labels src /\ fn_cfg_edge f = fn_cfg_edge src /\
    retpc_shape_ok f /\ opaque_use_ok f /\
    EVERY (walk_cert_inst ShapeO2 ctx src s) (fn_insts f) /\
    (!v. MEM v (fn_ir_vars f) ==> MEM v (fn_ir_vars src)) /\
    EVERY (\i. i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DLOAD /\
      i.inst_opcode <> DLOADBYTES /\
      (i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]))
      (fn_insts f)``

Triviality dse_round_walk_inst:
  walk_cert_inst ShapeO2 ctx src s i ==>
  walk_cert_inst ShapeO2 ctx src s (dse_inst ids space i)
Proof
  rw[dse_inst_def] >>
  qpat_x_assum `walk_cert_inst _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [walk_cert_inst_def]) >>
  `inst_wf (mk_nop_inst i)` by simp[mk_nop_inst_def, inst_wf_def] >>
  `inst_shape_ok_at ShapeO2 (mk_nop_inst i)` by
    (simp[mk_nop_inst_def, inst_shape_ok_at_def, unitShapeDefsTheory.is_read0_opcode_def] >>
     simp[o2_label_positions_ok_def, unitShapeDefsTheory.label_positions_ok_def]) >>
  simp_tac bool_ss [walk_cert_inst_def] >>
  asm_rewrite_tac[] >>
  simp[mk_nop_inst_def, inst_label_refs_ok_at_def, is_param_opcode_iff]
QED

Triviality dse_walk_state_round:
  dse_walk_state ctx s src f /\ dse_keeps_outputs ids f ==>
  dse_walk_state ctx s src (dse_single_pass ids space f)
Proof
  strip_tac >>
  qabbrev_tac `g = dse_single_pass ids space f` >>
  `fn_insts g = MAP (dse_inst ids space) (fn_insts f)` by
    simp[Abbr `g`, dse_single_pass_def, fn_insts_map_instructions] >>
  `wf_function g /\ first_block_no_phi g /\ fn_labels g = fn_labels f /\
    fn_entry_label g = fn_entry_label f /\ fn_cfg_edge g = fn_cfg_edge f` by
    simp[Abbr `g`, dse_round_geometry, dse_cfg_and_dominates] >>
  `all_reachable g` by
    (irule cfg_preserves_all_reachable >> qexists_tac `f` >> simp[]) >>
  `wf_ssa g` by
    (simp[Abbr `g`] >> irule dse_single_pass_preserves_wf_ssa >>
     simp[] >> metis_tac[dse_round_writer_retained]) >>
  `pre_fmp_syntax_ok g` by simp[Abbr `g`, dse_round_pre_fmp] >>
  `retpc_shape_ok g /\ opaque_use_ok g` by simp[Abbr `g`, dse_round_retpc] >>
  `g.fn_name = f.fn_name` by simp[Abbr `g`, dse_single_pass_def, function_map_transform_def] >>
  simp[] >> rpt conj_tac
  >- (simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      irule dse_round_walk_inst >> fs[EVERY_MEM])
  >- (`!fn v. MEM v (fn_ir_vars fn) <=> ?i. MEM i (fn_insts fn) /\
       (MEM v i.inst_outputs \/ MEM v (inst_uses i))` by
        (simp_tac bool_ss [fn_ir_vars_member, fn_insts_MEM] >> metis_tac[]) >>
      simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      qpat_assum `!fn v. MEM v (fn_ir_vars fn) <=> _`
        (fn th => PURE_ONCE_REWRITE_TAC [GSYM (Q.SPECL [`src`, `v`] th)]) >>
      qpat_x_assum `!v. MEM v (fn_ir_vars f) ==> _` match_mp_tac >>
      simp[MEM_MAP, PULL_EXISTS] >>
      rename1 `MEM src_i (fn_insts f)` >>
      qexists_tac `src_i` >> simp[] >>
      qpat_x_assum `MEM v _` mp_tac >>
      simp[dse_inst_def] >> IF_CASES_TAC >>
      simp[mk_nop_inst_def, inst_uses_def, operand_vars_def]) >>
  simp_tac bool_ss [EVERY_MEM, MEM_MAP, PULL_EXISTS] >> rpt gen_tac >> disch_tac >>
  rename1 `MEM y (fn_insts f)` >>
  qpat_x_assum `EVERY (\i. i.inst_opcode <> MEMTOP /\ _) _`
    (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `y` mp_tac) >>
  simp[dse_inst_def] >> IF_CASES_TAC >> simp[mk_nop_inst_def]
QED

Triviality o2_walk_dse_certificate:
  o2_fn_row k fn /\
  ((k = 28 /\ space = AddrSp_Memory) \/ (k = 29 /\ space = AddrSp_Storage) \/
    (k = 30 /\ space = AddrSp_Transient)) /\
  fn_pass_step rp (CFP_DeadStoreElimination space) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function /\
  o2_fn_row (SUC k) out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  `MEM k [28; 29; 30] /\ EL k o2_fn_passes = CFP_DeadStoreElimination space` by
    gvs[o2_fn_passes_def] >>
  `fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn` by
    (fs[o2_fn_row_def, MEM] >> gvs[]) >>
  drule_all dse_first_repeat_step >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
    retpc_shape_ok fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >>
  `out.fpo_function = dse_ref_function_space space fn /\
    out.fpo_label_map = [] /\ out.fpo_supply = s` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  `all_reachable fn /\ wf_ssa fn /\ pre_fmp_syntax_ok fn /\
    EVERY (\i. i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DLOAD /\
      i.inst_opcode <> DLOADBYTES /\
      (i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])) (fn_insts fn)` by
    (fs[o2_fn_row_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM space [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient]` by fs[] >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `dse_walk_state observed.cu_context s fn out.fpo_function` by
    (asm_rewrite_tac[] >>
     match_mp_tac (Q.INST [`property` |-> `dse_walk_state observed.cu_context s fn`]
       dse_ref_function_space_induct |> BETA_RULE) >>
     asm_simp_tac bool_ss [] >> conj_tac
     >- simp[walk_cert_insts_self] >>
     rpt gen_tac >> disch_tac >>
     mp_tac (Q.INST [`ctx` |-> `observed.cu_context`, `src` |-> `fn`,
       `ids` |-> `ids`, `space` |-> `space`, `s` |-> `s`, `f` |-> `f`]
       dse_walk_state_round |> BETA_RULE) >>
     fs[]) >>
  `ssa_form out.fpo_function` by fs[wf_ssa_def] >>
  simp[walk_cert_def, GSYM fn_labels_def, ssa_form_icf_outputs_single_def] >>
  qpat_x_assum `o2_fn_row k fn` kall_tac >>
  gvs[wf_function_def, o2_fn_row_def, EVERY_MEM] >> metis_tac[]
QED

Triviality o2_walk_dse_shared:
  (k = 28 /\ space = AddrSp_Memory) \/ (k = 29 /\ space = AddrSp_Storage) \/
    (k = 30 /\ space = AddrSp_Transient) ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_DeadStoreElimination space)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all o2_walk_dse_certificate >> strip_tac >>
  drule_all walk_cert_structural >> simp[]
QED

Theorem o2_walk_dse_linear_steps:
  (k = 28 /\ space = AddrSp_Memory) \/ (k = 29 /\ space = AddrSp_Storage) \/
    (k = 30 /\ space = AddrSp_Transient) ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_DeadStoreElimination space)
Proof
  disch_tac >> irule o2_walk_step_linear >>
  gvs[o2_fn_passes_def] >> irule o2_walk_dse_shared >> simp[]
QED
