(* Bounded same-filling safety through the actual pre-walk SimplifyCFG stage. *)
Theory o1SimplifyCfgStageUpto
Ancestors
  o1SimplifyCfgCutFrames o1SimplifyCfgCutTaint o1SimplifyCfgCutMemory
  o1SafeUpto o1ContractSimplifyCfg o1ContractSimplifyCfgSrcStatic
  o1ContractSimplifyCfgSrcFrame o1PassContract unitTransformDefs
  unitMemInv ptrDiscipline simplifyCfgStaticInterface simplifyCfgShapeCore
  simplifyCfgControl simplifyCfgDefs simplifyCfgStruct simplifyCfgProof
  simplifyCfgLabelProps
  simplifyCfgCorrectness simplifyCfgInvariant venomInst venomState list

(* Proof before the SETFMP redraft - scratch break count, job 1998931 proof
Proof
  strip_tac >>
  `C' = C with ctx_functions := MAP simplify_cfg_fn C.ctx_functions` by
    (drule simplify_cfg_stage_functions >> strip_tac >>
     fs[ctx_pass_stage_def, venom_context_component_equality]) >>
  `EVERY scfg_static C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM, scfg_static_def] >>
     metis_tac[o1_fn_shape_def, fn_shape_ok_scfg_shape]) >>
  `scfg_context_trace C C'` by metis_tac[scfg_context_trace_simplify_cfg] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_initial_state_ok_def] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by
    metis_tac[scfg_simplify_cfg_no_dalloca] >>
  `mem_inv dload_headroom_ok C' vs /\
   (!fn inst s. raw_reachable vs C' fn inst s /\ gas_cut n vs s ==>
     raw_mem_ok C' fn inst s /\ dload_offset_ok C' fn inst s)` by
    (drule_all simplify_cfg_stage_cut_memory >> simp[]) >>
  `EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
   fmp_free_ctx C' /\ fixed_region_reserved lo C' /\
   (?P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
          C'.ctx_functions)` by suspend "static" >>
  `taint_within_upto D n C' vs` by
    (irule scfg_context_trace_taint_within_upto >> simp[] >>
     qexists_tac `C` >> fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
     metis_tac[]) >>
  `C'.ctx_global_reserved = C.ctx_global_reserved` by simp[] >>
  qpat_x_assum `C' = _` kall_tac >>
  `reserved_intervals_wf C.ctx_global_reserved /\
   ptr_discipline_upto lo n C vs` by
    fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  `lo <= vs.vs_alloca_next` by fs[ptr_discipline_upto_def] >>
  simp[o1_safe_upto_def, o1_ptr_safe_upto_def, ptr_discipline_upto_def] >>
  conj_tac >- (qexists_tac `P` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  drule_all scfg_context_trace_frame_rows_upto >> simp[]
QED

Resume simplify_cfg_stage_safe_upto[static]:
  fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  conj_tac >- (fs[EVERY_MAP, EVERY_MEM] >>
    metis_tac[simplify_cfg_fn_metadata, fn_static_layout_eq_def]) >>
  conj_tac >- suspend "fmp" >>
  conj_tac >- fs[fixed_region_reserved_def] >>
  fs[ptr_discipline_upto_def] >> qexists_tac `P` >>
  simp[EVERY_MAP, EVERY_MEM] >> rpt gen_tac >> strip_tac >>
  irule simplify_cfg_fn_shape_ptr_ok >>
  fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]
QED

Resume simplify_cfg_stage_safe_upto[fmp]:
  fs[fmp_free_ctx_def, EVERY_MAP, EVERY_MEM] >>
  rpt gen_tac >> strip_tac >> gvs[MEM_MAP] >> conj_tac
  >- metis_tac[simplify_cfg_fn_metadata, fn_fmp_convention_eq_def] >>
  simp[pre_fmp_ops_def, simplify_cfg_fn_def] >>
  irule simplify_cfg_fn_with_labels_opcodes >>
  fs[pre_fmp_ops_def, pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]
QED

Finalise simplify_cfg_stage_safe_upto
*)
Triviality scfg_pre_fmp_syntax_ok:
  scfg_static f /\ fn_shape_ok f /\ EVERY no_phis f.fn_blocks /\
  pre_fmp_syntax_ok f ==>
  pre_fmp_syntax_ok (simplify_cfg_fn f)
Proof
  strip_tac >>
  qabbrev_tac `g = simplify_cfg_fn f` >>
  `scfg_static g` by
    (qspecl_then [`LENGTH f.fn_blocks`, `f`] mp_tac
        simplifyCfgRoundSemanticsTheory.scfg_iter_contract >>
     simp[Abbr `g`, simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def]) >>
  `wf_function f /\ wf_function g /\ fn_inst_wf g` by
    metis_tac[scfg_static_wf, scfg_static_inst_wf] >>
  `!i. MEM i (fn_insts g) /\ ~is_terminator i.inst_opcode ==>
       MEM i (fn_insts f)` by
    (drule_all simplify_cfg_fn_data_insts >>
     simp[reachable_fn_no_phi_cleanup, GSYM (ASSUME ``g = simplify_cfg_fn f``),
          pred_setTheory.EXTENSION, MEM_FILTER] >>
     strip_tac >> rpt strip_tac >>
     irule (Q.INST [`fn` |-> `f`, `P` |-> `\i. MEM i (fn_insts f)`]
       remove_unreachable_blocks_inst_property |> BETA_RULE) >>
     metis_tac[]) >>
  `!i v. MEM i (fn_insts g) /\ MEM v i.inst_outputs ==>
         MEM i (fn_insts f)` by
    (rpt strip_tac >>
     `inst_wf i` by
       metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, venomWfTheory.fn_inst_wf_def] >>
     `~is_terminator i.inst_opcode` by
       metis_tac[venomExecProofsTheory.terminator_no_outputs, MEM] >>
     metis_tac[]) >>
  `fn_defs_reach_uses g /\ all_reachable g` by
    (simp[Abbr `g`] >>
     metis_tac[simplify_cfg_preserves_defs_reach_uses,
       simplify_cfg_establishes_all_reachable, scfg_static_inst_wf,
       scfg_static_first_no_preds, scfg_static_ok]) >>
  `ALL_DISTINCT (fn_insts g)` by
    metis_tac[venomWfTheory.wf_function_def,
      venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP] >>
  `EVERY (\i. pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP)
        (fn_insts g)` by
    (simp[Abbr `g`, simplify_cfg_fn_def] >>
     irule (Q.INST [`R` |-> `\op. pre_fmp_opcode op \/ op = SETFMP`]
       simplify_cfg_fn_with_labels_opcodes |> BETA_RULE) >>
     fs[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def,
        fmpRestoreCheckTheory.pre_fmp_opcode_def, EVERY_MEM] >>
     metis_tac[]) >>
  simp[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  qx_gen_tac `i` >> strip_tac >>
  Cases_on `pre_fmp_opcode i.inst_opcode` >> simp[] >>
  `i.inst_opcode = SETFMP` by
    (qpat_assum `EVERY (\i. pre_fmp_opcode _ \/ _) _`
       (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `~is_terminator i.inst_opcode` by simp[venomInstTheory.is_terminator_def] >>
  `MEM i (fn_insts f)` by metis_tac[] >>
  qpat_x_assum `pre_fmp_syntax_ok f`
    (mp_tac o SIMP_RULE std_ss [fmpRestoreCheckTheory.pre_fmp_syntax_ok_def,
      LET_THM, EVERY_MEM]) >>
  disch_then (qspec_then `i` mp_tac) >> simp[] >>
  strip_tac >>
  Cases_on `i.inst_operands` >> gvs[] >>
  rename1 `i.inst_operands = operand::rest` >>
  Cases_on `operand` >> gvs[] >>
  Cases_on `rest` >> gvs[] >>
  rename1 `i.inst_operands = [Var v]` >>
  Cases_on `FILTER (\d. MEM v d.inst_outputs) (fn_insts f)` >> gvs[] >>
  rename1 `FILTER (\d. MEM v d.inst_outputs) (fn_insts f) = allocation::rest` >>
  Cases_on `rest` >> gvs[] >>
  `?bb. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
  `fn_reachable g bb.bb_label` by metis_tac[cfgWfTheory.all_reachable_def] >>
  `def_on_all_paths g bb (SOME i) v` by
    (qpat_assum `fn_defs_reach_uses g`
      (qspecl_then [`bb`, `i`] mp_tac o
        REWRITE_RULE [venomWfTheory.fn_defs_reach_uses_def]) >> simp[]) >>
  `?di. MEM di (fn_insts g) /\ MEM v di.inst_outputs` by
    metis_tac[venomWfPropsTheory.def_on_all_paths_first_witness,
      unitLabelMapIdentityTheory.fn_insts_MEM] >>
  qabbrev_tac `defs = FILTER (\d. MEM v d.inst_outputs) (fn_insts g)` >>
  `MEM di defs /\ ALL_DISTINCT defs` by
    simp[Abbr `defs`, MEM_FILTER, FILTER_ALL_DISTINCT] >>
  `!d. MEM d defs ==> d = allocation` by
    (rpt strip_tac >>
     `MEM d (fn_insts f) /\ MEM v d.inst_outputs` by
       (fs[Abbr `defs`, MEM_FILTER] >> metis_tac[]) >>
     `MEM d (FILTER (\d. MEM v d.inst_outputs) (fn_insts f))` by simp[MEM_FILTER] >>
     qpat_x_assum `MEM d (FILTER _ _)` mp_tac >>
     pure_rewrite_tac [ASSUME ``FILTER (\d. MEM v d.inst_outputs) (fn_insts f) =
                                  [allocation]``] >> simp[]) >>
  `defs = [allocation]` by
    (Cases_on `defs` >> gvs[] >>
     rename1 `rest = ([]:instruction list)` >>
     Cases_on `rest` >> gvs[] >> metis_tac[MEM]) >>
  simp[]
QED

Theorem simplify_cfg_stage_safe_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) view C C' /\
  o1_ctx_shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) C.ctx_functions /\
  o1_initial_state_ok vs /\ o1_safe_upto D lo n C vs ==>
  o1_safe_upto D lo n C' vs
Proof
  strip_tac >>
  `C' = C with ctx_functions := MAP simplify_cfg_fn C.ctx_functions` by
    (drule simplify_cfg_stage_functions >> strip_tac >>
     fs[ctx_pass_stage_def, venom_context_component_equality]) >>
  `EVERY scfg_static C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM, scfg_static_def] >>
     metis_tac[o1_fn_shape_def, fn_shape_ok_scfg_shape]) >>
  `scfg_context_trace C C'` by metis_tac[scfg_context_trace_simplify_cfg] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_initial_state_ok_def] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by
    metis_tac[scfg_simplify_cfg_no_dalloca] >>
  `mem_inv dload_headroom_ok C' vs /\
   (!fn inst s. raw_reachable vs C' fn inst s /\ gas_cut n vs s ==>
     raw_mem_ok C' fn inst s /\ dload_offset_ok C' fn inst s)` by
    (drule_all simplify_cfg_stage_cut_memory >> simp[]) >>
  `EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
   fmp_free_ctx C' /\ fixed_region_reserved lo C' /\
   (?P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
          C'.ctx_functions)` by suspend "static" >>
  `taint_within_upto D n C' vs` by
    (irule scfg_context_trace_taint_within_upto >> simp[] >>
     qexists_tac `C` >> fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
     metis_tac[]) >>
  `C'.ctx_global_reserved = C.ctx_global_reserved` by simp[] >>
  qpat_x_assum `C' = _` kall_tac >>
  `reserved_intervals_wf C.ctx_global_reserved /\
   ptr_discipline_upto lo n C vs` by
    fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  `lo <= vs.vs_alloca_next` by fs[ptr_discipline_upto_def] >>
  simp[o1_safe_upto_def, o1_ptr_safe_upto_def, ptr_discipline_upto_def] >>
  conj_tac >- (qexists_tac `P` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  drule_all scfg_context_trace_frame_rows_upto >> simp[ptr_state_ok_def]
QED

Resume simplify_cfg_stage_safe_upto[static]:
  fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  conj_tac >- (fs[EVERY_MAP, EVERY_MEM] >>
    metis_tac[simplify_cfg_fn_metadata, fn_static_layout_eq_def]) >>
  conj_tac >- suspend "fmp" >>
  conj_tac >- fs[fixed_region_reserved_def] >>
  fs[ptr_discipline_upto_def] >> qexists_tac `P` >>
  simp[EVERY_MAP, EVERY_MEM] >> rpt gen_tac >> strip_tac >>
  irule simplify_cfg_fn_shape_ptr_ok >>
  fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]
QED

Resume simplify_cfg_stage_safe_upto[fmp]:
  fs[fmp_free_ctx_def, EVERY_MAP, EVERY_MEM] >>
  rpt gen_tac >> strip_tac >> gvs[MEM_MAP] >> conj_tac
  >- metis_tac[simplify_cfg_fn_metadata, fn_fmp_convention_eq_def] >>
  irule scfg_pre_fmp_syntax_ok >>
  fs[o1_ctx_shape_def, o1_fn_shape_def, scfg_no_phi_insts_iff, EVERY_MEM] >>
  metis_tac[]
QED

Finalise simplify_cfg_stage_safe_upto
