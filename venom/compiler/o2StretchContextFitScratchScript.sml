(*
 * Scratch statements: what the whole-context stage at 37 to 56 needs beside
 * the stretch stage, to apply it and to use its conclusion.
 * Statements only, each proof is `cheat`.
 *)
Theory o2StretchContextFitScratch
Ancestors
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs o2LateRow o2DynRootsDefs
  o2FnRowCheck o1PassContract o2PassContract o1PassLift o2UnitShapeDefs
  unitShapeDefs unitTransformDefs ptrStaticDiscipline ptrDiscipline
  pointerConfinedDefs callLayoutDefs fmpWfDefs dftRunRel
  venomFnScheduleRunner venomPassSchedule venomPassDispatcher venomWf
  gasEventPadding gasEvents gasCount passSimulationDefs
  venomExecSemantics venomInst venomState pred_set finite_map list
  o1FnScheduleDecomp memLocDefs o2LateRowJoinScratch venomWeakSsaDefs
  fmpStageFmpStepsRetInvokeObserved fmpStageFmpStepsCallAbi fmpStepBridge
  fmpRestoreErase fmpLowerDefs fmpStageOpBase fmpStepLayout fmpRestoreEraseShape
  o2RowPseudos o2RunStagesScratch o2StretchStageFold paramLayout
  phiTransform sorting rich_list o2RowLoadElimLayout
  o1MakeSsaRows o1ContractMakeSsaReplay mmSupplyWalkWfProofs mmTransformSupply lowerDloadPtrStatic
  simplifyCfgLiteralParamPrefix

(* ===== Labels in the mixed context ===== *)

(* stretch_ctx takes each function from position p or from 56. *)
Theorem ctx_labels_bound_stretch_ctx:
  ctx_labels_bound (all_at C form p) L /\
  ctx_labels_bound (all_at C form 56) L /\
  MEM g (ctx_fn_names C) ==>
  ctx_labels_bound (stretch_ctx C form p g) L
Proof
  strip_tac >>
  `!f. MEM f (stretch_ctx C form p g).ctx_functions ==>
       MEM f (all_at C form p).ctx_functions \/
       MEM f (all_at C form 56).ctx_functions` by
    (simp[stretch_ctx_def, ctx_with_fn_def, replace_fn_def, MEM_MAP] >>
     rpt strip_tac >>
     Cases_on `y.fn_name = (form p g).fn_name` >> gvs[] >>
     fs[ctx_fn_names_def, all_at_def, MEM_MAP] >> metis_tac[]) >>
  fs[ctx_labels_bound_def] >> metis_tac[]
QED

(* The stretch stage's `sections`: one section for each label read. *)
Theorem stretch_label_sections:
  (!p. 38 <= p /\ p <= 56 ==> ctx_labels_bound (all_at C form p) L0) ==>
  ?sections : data_section list.
    (!ds. MEM ds sections ==> ds.ds_label IN FDOM L0) /\
    !p g (L : string |-> bytes32).
      38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) /\
      (!ds. MEM ds sections ==> ds.ds_label IN FDOM L) ==>
      ctx_labels_bound (stretch_ctx C form p g) L
Proof
  strip_tac >>
  qexists_tac `MAP (\l. <| ds_label := l; ds_items := [] |>)
                   (SET_TO_LIST (FDOM L0))` >>
  simp[MEM_MAP, PULL_EXISTS, MEM_SET_TO_LIST] >> rpt strip_tac >>
  irule ctx_labels_bound_stretch_ctx >>
  simp[] >>
  `p <= 56` by decide_tac >>
  qpat_x_assum `!j. _ ==> ctx_labels_bound (all_at C form j) L0`
    (fn th => assume_tac (Q.SPEC `p` th) >> assume_tac (Q.SPEC `56` th)) >>
  fs[ctx_labels_bound_def] >> metis_tac[]
QED

(* ===== The late pointer row at 38 ===== *)

(* The four clauses of fmp_lower_late_ptr_row. *)
Theorem fn_static_ptr_ok_late_clauses:
  fn_static_ptr_ok P fn ==>
  affine_pointer_ops fn (ptr_roots P fn) /\
  non_mem_addr_ok fn (ptr_roots P fn) /\
  non_ptr_store_ok fn (ptr_roots P fn) /\
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
            MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)
Proof
  simp[fn_static_ptr_ok_def, non_mem_addr_ok_def,
       non_ptr_store_ok_def, GSYM fn_pv_def] >> strip_tac >>
  `!i v. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands /\
         v IN fn_pv P fn /\ ~is_pointer_preserving_op i.inst_opcode /\
         ~MEM i.inst_opcode [SETFMP; INVOKE; LT; GT; EQ] ==>
         FILTER ($= (Var v)) i.inst_operands = [Var v] /\
         ?ops. (mem_write_ops i = SOME ops \/ mem_read_ops i = SOME ops) /\
               ops.iao_ofst = Var v` by
    (rpt strip_tac >>
     `ptr_use_static_ok P (fn_pv P fn) i` by
       (qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _`
          (qspec_then `i` mp_tac) >> fs[]) >>
     fs[ptr_use_static_ok_def] >>
     qpat_x_assum `!x. _ ==> _` (qspec_then `v` mp_tac) >> simp[]) >>
  conj_tac >-
    (rpt strip_tac >>
     rename1 `i.inst_operands = Var v :: rest` >>
     qpat_x_assum `!i v. _ ==> FILTER _ _ = _ /\ _`
       (qspecl_then [`i`, `v`] mp_tac) >>
     fs[le_nonmemory_opcodes_def] >> gvs[is_pointer_preserving_op_def,
        mem_write_ops_def, mem_read_ops_def]) >>
  conj_tac >-
    (rpt strip_tac >>
     rename1 `i.inst_operands = [a; Var v]` >>
     qpat_x_assum `!i v. _ ==> FILTER _ _ = _ /\ _`
       (qspecl_then [`i`, `v`] mp_tac) >>
     simp[is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def] >>
     Cases_on `a = Var v` >> gvs[]) >>
  rpt strip_tac >>
  rename1 `MEM (Var v) i.inst_operands` >>
  qpat_x_assum `!i v. _ ==> FILTER _ _ = _ /\ _`
    (qspecl_then [`i`, `v`] mp_tac) >>
  simp[is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def]
QED

Theorem static_inv_late_ptr_row:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) view X X' /\
  o1_static_inv D X v ==>
  o2_late_ptr_row X'
Proof
  strip_tac >>
  fs[o1_static_inv_def, fmp_free_ctx_def] >>
  irule fmp_lower_late_ptr_row >>
  qexistsl_tac [`X`, `P`, `rpolicy`] >>
  conj_tac >- fs[EVERY_MEM] >>
  conj_tac >- (fs[EVERY_MEM] >> metis_tac[fn_static_ptr_ok_late_clauses]) >>
  fs[ctx_pass_stage_def] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

(* ===== FMP signatures, 38 to 56 ===== *)

Theorem stretch_signature_constant:
  (!p. 39 <= p /\ p <= 55 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  !p. 38 <= p /\ p <= 55 ==>
      (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature
Proof
  strip_tac >>
  `EVERY (\pass. fn_pass_abi_effect (fn_pass_tag pass) =
                FAE_PreserveFmpConvention)
          (TAKE 17 (DROP 38 o2_fn_passes))` by EVAL_TAC >>
  `!k. 38 <= k /\ k < 55 ==>
       fn_pass_abi_effect (fn_pass_tag (EL k o2_fn_passes)) =
       FAE_PreserveFmpConvention` by
    (rpt strip_tac >>
     `k - 38 < 17 /\ 38 + (k - 38) = k` by decide_tac >>
     `MEM (EL k o2_fn_passes) (TAKE 17 (DROP 38 o2_fn_passes))` by
       (simp[MEM_EL] >> qexists_tac `k - 38` >>
        simp[EL_TAKE, EL_DROP, LENGTH_DROP, LENGTH_TAKE, o2_fn_passes_def]) >>
     fs[EVERY_MEM]) >>
  `!p. 38 <= p /\ p <= 55 ==>
       (form p g).fn_fmp_signature = (form 38 g).fn_fmp_signature` by
    (Induct >> simp[] >> strip_tac >>
     Cases_on `p = 37` >- gvs[] >>
     `38 <= p /\ p < 55 /\ p <= 55` by decide_tac >>
     qpat_x_assum `!p. _ ==> ?obs sp out. _`
       (qspec_then `SUC p` mp_tac) >>
     simp[] >> strip_tac >>
     `fn_pass_abi_effect (fn_pass_tag (EL p o2_fn_passes)) =
        FAE_PreserveFmpConvention` by metis_tac[] >>
     drule_all fmp_call_step_signature >> metis_tac[]) >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL, DECIDE ``38:num <= 55``]
QED

Theorem stretch_signature_nonpublishing:
  (!k. MEM k (ctx_fn_names C) ==>
     (form 37 k).fn_name = k /\ (form 38 k).fn_name = k) /\
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) view
    (all_at C form 37) (all_at C form 38) /\
  fmp_free_ctx (all_at C form 37) /\
  MEM g (ctx_fn_names C) /\
  (!p. 39 <= p /\ p <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  ?sig. (form 56 g).fn_fmp_signature = SOME sig /\ ~sig.fms_publishes
Proof
  strip_tac >>
  `!p. p = 37 \/ p = 38 ==>
       lookup_function g (all_at C form p).ctx_functions = SOME (form p g)` by
    (rpt strip_tac >>
     qpat_x_assum `!k. MEM k (ctx_fn_names C) ==> _` mp_tac >>
     qpat_x_assum `MEM g (ctx_fn_names C)` mp_tac >>
     simp[all_at_def, ctx_fn_names_def] >>
     qspec_tac (`C.ctx_functions`, `fns`) >>
     Induct >> rw[lookup_function_def, FIND_thm] >>
     gvs[Once lookup_function_def]) >>
  `lookup_function g (all_at C form 37).ctx_functions = SOME (form 37 g) /\
   lookup_function g (all_at C form 38).ctx_functions = SOME (form 38 g)` by
    metis_tac[] >>
  drule_all fmp_return_stage_callee_signature >> strip_tac >> gvs[] >>
  `(form 55 g).fn_fmp_signature = SOME sig` by
    (mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `form` |-> `form`,
       `g` |-> `g`] (INST_TYPE [alpha |-> ``:string``] stretch_signature_constant)) >>
     impl_tac >-
       (rpt strip_tac >>
        `38 <= p /\ p <= 56` by decide_tac >>
        metis_tac[]) >>
     disch_then (qspec_then `38` mp_tac) >> simp[]) >>
  qpat_x_assum `!p. _ ==> ?obs sp out. _` (qspec_then `56` mp_tac) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  fs[fn_pass_step_def, fn_pass_effects_hold_def, fn_pass_tag_def,
     fn_abi_effect_holds_def, fn_pass_abi_effect_def] >>
  Cases_on `(form 56 g).fn_fmp_signature` >> gvs[]
QED

(* The context entry has no FMP parameter: fmp_stretch_entry asks it of the
   target when no frame is saved. *)
Theorem stretch_entry_no_fmp_param:
  (form 37 g).fn_fmp_signature = NONE /\ pre_fmp_syntax_ok (form 37 g) /\
  entry_fn_no_params (form 38 g) /\
  (!p. 38 <= p /\ p <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) (form 56 g)
Proof
  strip_tac >>
  `fmp_sig_no_param (form 38 g)` by
    (qpat_x_assum `!p. _ ==> ?obs sp out. _` (qspec_then `38` mp_tac) >>
     simp[o2_fn_passes_def] >> strip_tac >>
     drule fmp_fn_pass_step_result >> strip_tac >>
     `(strip_dalloca_restores (form 37 g)).fn_fmp_signature = NONE` by
       simp[strip_dalloca_restores_def] >>
     `?sg. (form 38 g).fn_fmp_signature = SOME sg /\
            fmp_signature_syntax_wf sg (form 38 g)` by
       (fs[fmp_lower_function_def, fmp_lower_function_with_info_def,
           AllCaseEqs()] >>
        drule fmp_checked_seal_some >> metis_tac[]) >>
     `fn_hidden_fmp_param (form 38 g) = NONE` by
       (`no_param_insts (fn_entry_insts (form 38 g))` by
          (Cases_on `(form 38 g).fn_blocks` >>
           fs[entry_fn_no_params_def, no_param_insts_def, fn_entry_insts_def,
              entry_block_def, fn_insts_def, fn_insts_blocks_def]) >>
        drule no_param_insts_queries >> simp[fn_hidden_fmp_param_def]) >>
     fs[fmp_sig_no_param_def, fmp_signature_syntax_wf_def]) >>
  `fmp_sig_no_param (form 55 g)` by
    (mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `form` |-> `form`,
       `g` |-> `g`] stretch_signature_constant) >>
     impl_tac >-
       (rpt strip_tac >>
        `38 <= p /\ p <= 56` by decide_tac >>
        metis_tac[]) >>
     disch_then (qspec_then `38` mp_tac) >>
     fs[fmp_sig_no_param_def] >> metis_tac[]) >>
  qpat_x_assum `!p. _ ==> ?obs sp out. _` (qspec_then `56` mp_tac) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule fn_pass_step_fmp_sig_no_param >>
  simp[fn_pass_tag_def] >>
  Cases_on `(form 56 g).fn_fmp_signature` >>
  gvs[fmp_sig_no_param_def, fmp_sig_flag_def]
QED

(* ===== The user PARAM count, 37 to 56 ===== *)

Triviality stretch_fmp_user_param_count:
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed s fn out ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts fn)
Proof
  strip_tac >> drule fmp_fn_pass_step_result >> strip_tac >>
  drule fmp_lower_function_user_param_count >> simp[fmp_strip_user_params]
QED

Triviality stretch_phi_param_count_insts:
  LENGTH (FILTER (\i. i.inst_opcode = PARAM) (phi_partition_insts xs)) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs) /\
  LENGTH (FILTER (\i. i.inst_opcode = PARAM) (phiTransform$transform_insts dfg xs)) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) xs)
Proof
  `!ys. LENGTH (FILTER (\i. i.inst_opcode = PARAM) (phi_partition_insts ys)) =
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) ys)` by
    metis_tac[phi_partition_insts_perm, PERM_FILTER, PERM_LENGTH] >>
  simp[phiTransformTheory.transform_insts_def, FILTER_MAP, combinTheory.o_DEF, transform_inst_param_iff]
QED

Triviality stretch_phi_param_count:
  fn_pass_step rpolicy (CFP_Simple VP_PhiElimination) observed s f out ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  strip_tac >> gvs[] >> Cases_on `f.fn_blocks` >>
  simp[phiTransformTheory.transform_function_def, fn_user_param_insts_def,
       fn_entry_insts_def, entry_block_def] >> IF_CASES_TAC >>
  simp[phiTransformTheory.transform_block_def, stretch_phi_param_count_insts]
QED

Triviality stretch_prefix_pass_count:
  fn_pass_step rpolicy pass observed s f out /\ wf_function f /\
  MEM pass [CFP_Simple VP_SCCP; CFP_Simple VP_BranchOptimization;
            CFP_Simple VP_AffineFolding; CFP_Simple VP_AssertCombiner;
            CFP_Simple VP_AssignElimination; CFP_Simple VP_RemoveUnusedVariables;
            CFP_CSE 20] ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  simp[fn_pass_step_def] >> rpt strip_tac >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs(), LET_THM] >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  metis_tac[block_prefix_rewrite_user_count, sccp_prefix_rewrite,
    branch_prefix_rewrite, affine_prefix_rewrite, assert_prefix_rewrite,
    assign_elim_prefix_rewrite, remove_unused_function_user_count, cse_function_user_count]
QED

Triviality stretch_prune_param_count:
  fn_pass_step rpolicy (CFP_Simple VP_FmpPrune) observed s f out /\
  canonical_param_prefix f ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  strip_tac >> drule canonical_param_prefix_param_layout_ok >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  Cases_on `out.fpo_function = f` >> gvs[] >>
  metis_tac[stretch_prune_entry_data]
QED

Triviality stretch_available_param_counts:
  fn_pass_step rpolicy pass observed s f out /\ o1_fn_shape_at ShapeO2 C f /\
  (pass = CFP_Simple VP_FmpPrune ==> canonical_param_prefix f) /\
  MEM pass [CFP_Simple VP_FmpLowering; CFP_Simple VP_PhiElimination;
            CFP_Simple VP_SCCP; CFP_Simple VP_LoadElimination;
            CFP_Simple VP_RemoveUnusedVariables; CFP_Simple VP_BranchOptimization;
            CFP_Simple VP_AffineFolding; CFP_Simple VP_AlgebraicOptimization;
            CFP_Simple VP_AssertCombiner; CFP_Simple VP_AssignElimination;
            CFP_CSE 20; CFP_Simple VP_FmpPrune] ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  strip_tac >> `wf_function f` by fs[o1_fn_shape_at_def] >>
  fs[] >> rpt strip_tac >> gvs[] >>
  metis_tac[stretch_fmp_user_param_count, stretch_phi_param_count,
    REWRITE_RULE [MEM] stretch_prefix_pass_count, ao_fn_user_param_count,
    stretch_prune_param_count, load_elim_step_user_params]
QED

Triviality stretch_scfg_user_params:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  canonical_param_prefix f ==>
  fn_user_param_insts (simplify_cfg_fn f) = fn_user_param_insts f
Proof
  strip_tac >>
  qpat_x_assum `canonical_param_prefix f`
    (mp_tac o REWRITE_RULE [canonical_param_prefix_iff]) >>
  disch_then (qx_choosel_then [`source_entry:basic_block`, `rest`, `users`,
    `fmp`, `retpc`, `input_body`] (CONJUNCTS_THEN ASSUME_TAC)) >>
  qabbrev_tac `params = users ++ fmp ++ retpc` >>
  `EVERY (\i. is_param_opcode i.inst_opcode) params` by
    (fs[Abbr `params`, EVERY_APPEND, EVERY_MEM, is_param_opcode_iff] >>
     metis_tac[]) >>
  `~MEM source_entry.bb_label (MAP (\bb. bb.bb_label) rest)` by
    fs[wf_function_def, fn_labels_def] >>
  `EVERY (\bb.
      (?tail. bb.bb_instructions =
        (if bb.bb_label = source_entry.bb_label then params else []) ++ tail /\
        no_param_insts tail) /\
      (bb.bb_label = source_entry.bb_label ==> no_phis bb)) f.fn_blocks` by
    (simp[EVERY_MEM] >> qx_gen_tac `bb` >>
     disch_then (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)
     >- (conj_tac >- (qexists_tac `input_body` >> fs[Abbr `params`, APPEND_ASSOC]) >>
         fs[first_block_no_phi_def, cfgTransformTheory.no_phis_def]) >>
     `bb.bb_label <> source_entry.bb_label` by (fs[MEM_MAP] >> metis_tac[]) >>
     simp[] >> fs[EVERY_MEM]) >>
  mp_tac (Q.INST [`entry` |-> `source_entry.bb_label`]
    (BETA_RULE simplify_cfg_iter_literal_param_prefix)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`LENGTH f.fn_blocks`, `f`] mp_tac) >>
  simp[GSYM simplifyCfgDefsTheory.simplify_cfg_fn_with_labels_def,
       GSYM simplifyCfgDefsTheory.simplify_cfg_fn_def] >>
  strip_tac >>
  qabbrev_tac `g = simplify_cfg_fn f` >>
  `g.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `MEM (HD g.fn_blocks) g.fn_blocks` by (Cases_on `g.fn_blocks` >> fs[]) >>
  `?tail. (HD g.fn_blocks).bb_instructions = params ++ tail /\
          no_param_insts tail` by
    (qpat_assum `EVERY _ g.fn_blocks` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `HD g.fn_blocks` mp_tac) >> simp[]) >>
  `source_entry.bb_instructions = params ++ input_body` by
    fs[Abbr `params`, APPEND_ASSOC] >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def, NULL_EQ,
       FILTER_APPEND_DISTRIB, no_param_insts_queries]
QED

Triviality stretch_scfg_user_param_count:
  (?observed sp out.
    fn_pass_step rpolicy (EL (42 - 1) o2_fn_passes) observed sp
      (form 41 g) out /\ out.fpo_function = form 42 g) /\
  o1_fn_shape_at ShapeO2 (all_at C form 41) (form 41 g) /\
  o2_fn_row_djmp_inv 41 (form 41 g) ==>
  LENGTH (fn_user_param_insts (form 42 g)) =
    LENGTH (fn_user_param_insts (form 41 g))
Proof
  simp[o2_fn_passes_def] >> strip_tac >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_pass_step_function >>
  strip_tac >>
  `form 42 g = simplify_cfg_fn (form 41 g)` by metis_tac[] >>
  fs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
  drule_all stretch_scfg_user_params >> simp[]
QED

Triviality stretch_makessa_user_param_count:
  fn_pass_step rpolicy (CFP_Simple VP_MakeSSA) observed s f out /\
  o1_fn_shape_at ShapeO2 C f ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  strip_tac >> drule make_ssa_pass_step_replay >> strip_tac >>
  fs[o1_fn_shape_at_def] >> drule_all make_ssa_step_user_param_count >> simp[]
QED

Triviality stretch_mm_user_param_count:
  fn_pass_step rpolicy (CFP_MemMerge F) observed s f out /\
  o1_fn_shape_at ShapeO2 C f /\ wf_ssa f ==>
  LENGTH (fn_user_param_insts out.fpo_function) = LENGTH (fn_user_param_insts f)
Proof
  strip_tac >> drule fn_pass_step_input_covers_fn >> strip_tac >>
  `mm_supply_wf_inv s f` by
    (fs[o1_fn_shape_at_def, wf_ssa_def] >> metis_tac[mm_supply_wf_inv_init]) >>
  Cases_on `mmTransformSupply$transform_function_supply s f` >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  fs[transform_function_supply_fold] >>
  drule_all (SIMP_RULE (srw_ss()) [] mm_supply_fold_row) >> simp[]
QED

Theorem stretch_user_param_count:
  (!p. 38 <= p /\ p <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) /\
  (!p. 37 <= p /\ p < 56 ==>
     o1_fn_shape_at ShapeO2 (all_at C form p) (form p g) /\
     o2_fn_row_djmp_inv p (form p g)) ==>
  LENGTH (fn_user_param_insts (form 56 g)) =
    LENGTH (fn_user_param_insts (form 37 g))
Proof
  strip_tac >>
  `!p. 37 <= p /\ p < 56 ==>
     LENGTH (fn_user_param_insts (form (SUC p) g)) =
     LENGTH (fn_user_param_insts (form p g))` by
    (rpt strip_tac >> `38 <= SUC p /\ SUC p <= 56` by decide_tac >>
     qpat_x_assum `!p. _ ==> ?observed sp out. _` (qspec_then `SUC p` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     qpat_x_assum `!p. _ ==> o1_fn_shape_at _ _ _ /\ _` (qspec_then `p` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     Cases_on `p = 41` >- (gvs[] >> metis_tac[SIMP_RULE (srw_ss()) [] stretch_scfg_user_param_count]) >>
     Cases_on `p = 38` >- (gvs[o2_fn_passes_def] >> metis_tac[stretch_makessa_user_param_count]) >>
     Cases_on `p = 42` >- (gvs[o2_fn_passes_def, o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
                           metis_tac[stretch_mm_user_param_count]) >>
     `p = 55 ==> canonical_param_prefix (form p g)` by
       (strip_tac >> gvs[o2_fn_row_djmp_inv_def, o2_fn_row_def]) >>
     `MEM p (GENLIST (\n. n + 37) 19)` by
       (simp[MEM_GENLIST] >> qexists_tac `p - 37` >> decide_tac) >>
     qpat_x_assum `MEM p _`
       (strip_assume_tac o REWRITE_RULE [EVAL ``GENLIST (\n. n + 37) 19``, MEM]) >>
     gvs[o2_fn_passes_def] >>
     drule stretch_available_param_counts >> simp[] >> metis_tac[]) >>
  `!n. n <= 19 ==> LENGTH (fn_user_param_insts (form (37+n) g)) =
                  LENGTH (fn_user_param_insts (form 37 g))` by
    (Induct >> simp[] >> strip_tac >>
     `SUC n + 37 = SUC (37 + n) /\ 37 <= 37+n /\ 37+n < 56 /\ n <= 19` by decide_tac >>
     metis_tac[]) >>
  pop_assum (qspec_then `19` mp_tac) >> simp[]
QED

(* ===== The view at 56 ===== *)

Triviality fmp_call_step_abi:
  fn_pass_step rpolicy pass observed s fn out ==>
  out.fpo_function.fn_call_abi = fn.fn_call_abi
Proof
  simp[fn_pass_step_def, fn_pass_effects_hold_def, fn_abi_effect_holds_def]
QED

(* fn calls functions that it observes finished, at 60.  X' is the context at
   56, and each callee's last four passes start from its function there. *)
Theorem fmp_lowering_view_from_finished:
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  fn.fn_fmp_signature = NONE /\
  observed.cu_context.ctx_entry = X'.ctx_entry /\
  (!nm h'.
     MEM nm (fn_invoke_targets fn) /\
     lookup_function nm X'.ctx_functions = SOME h' ==>
     ?h. lookup_function nm observed.cu_context.ctx_functions = SOME h /\
         fn_steps_from
           (\m f. o1_fn_shape_at ShapeO2 (stage m) f /\ o2_fn_row_no_djmp m f)
           rpolicy 56 (DROP 56 o2_fn_passes) h' h /\
         LENGTH (fn_user_param_insts h) = LENGTH (fn_user_param_insts h') /\
         !sig. h'.fn_fmp_signature = SOME sig ==>
               fmp_seal_layout_matches_fn h' sig /\
               fmp_expected_user_return_arity sig h =
                 fmp_expected_user_return_arity sig h') ==>
  fmp_lowering_view X' fn observed
Proof
  strip_tac >> simp[fmp_lowering_view_def] >> rpt strip_tac >>
  qpat_x_assum `!nm h'. _ ==> ?h. _` (drule_all_then strip_assume_tac) >>
  rename1 `lookup_function nm observed.cu_context.ctx_functions = SOME h` >>
  qexists_tac `h` >> asm_rewrite_tac[] >>
  drule fn_steps_from_fn_steps >> strip_tac >>
  `h.fn_fmp_signature = h'.fn_fmp_signature` by
    (irule fmp_call_steps_signature >>
     qexistsl [`DROP 56 o2_fn_passes`, `rpolicy`] >>
     simp[o2_fn_passes_def, fn_pass_tag_def, fn_pass_abi_effect_def]) >>
  `!passes f g. fn_steps rpolicy passes f g ==> g.fn_call_abi = f.fn_call_abi` by
    (Induct >> simp[fn_steps_def] >> rpt strip_tac >>
     drule_then assume_tac fmp_call_step_abi >> metis_tac[]) >>
  `h.fn_call_abi = h'.fn_call_abi` by
    (first_x_assum irule >> qexists_tac `DROP 56 o2_fn_passes` >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[]
QED

(* ===== The input of the stretch root at 37 ===== *)

(* Row 37 has wf_ssa, and phi_edge_uses_wf inside it covers every edge. *)
Theorem o2_fn_row_37_reach_cover:
  o2_fn_row 37 fn /\ wf_function fn ==>
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn
Proof
  simp[o2_fn_row_def] >> strip_tac >>
  drule_all wf_ssa_ssa_weak >> simp[ssa_weak_def]
QED

Theorem o2_fn_row_37_stage_input:
  o1_ctx_shape_at ShapeO2 X /\ EVERY (o2_fn_row 37) X.ctx_functions /\
  callee_first names X.ctx_functions /\ o1_static_inv D X v ==>
  fmp_stage_input D X v
Proof
  strip_tac >>
  fs[o1_ctx_shape_at_def, EVERY_MEM] >>
  simp[fmp_stage_input_def, EVERY_MEM] >> conj_tac >-
    (gen_tac >> strip_tac >>
     `wf_function fn` by metis_tac[o1_fn_shape_at_def] >>
     `o2_fn_row 37 fn` by metis_tac[] >>
     drule_all o2_fn_row_37_reach_cover >> strip_tac >>
     fs[o2_fn_row_def, wf_ssa_def, EVERY_MEM]) >>
  drule o1_static_inv_fmp_input_clauses >> strip_tac >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* ===== From the functions to the whole context ===== *)

(* Every source state v whose readings pad to w's and whose leftover readings
   after a normal end are w's.  o2_gas_fill gives one such v.
   At a non-static entry static_run_cond is empty, so this serves both
   context statements.  Everything but their lowered_inv conjunct. *)
Theorem fmp_stretch_fn_rel_ctx:
  o1_ctx_shape_at ShapeO2 X /\ o1_ctx_shape_at ShapeO2 X' /\
  X'.ctx_entry = X.ctx_entry /\ max_live_eom X' = max_live_eom X /\
  EVERY (o2_fn_row 37) X.ctx_functions /\
  callee_first names X.ctx_functions /\
  X.ctx_entry = SOME name /\
  lookup_function name X.ctx_functions = SOME g /\
  lookup_function name X'.ctx_functions = SOME g' /\
  fn_entry_label g = SOME lbl /\
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' /\
  o1_initial_state_ok w /\ w.vs_fmp = w.vs_initial_fmp /\
  code_layout_valid w /\ fmp_variant_room (SOME fmp) X' w /\
  (!eom. max_live_eom X = SOME eom ==>
         fmp_stretch_fn_rel del X X' w fmp eom g g') ==>
  !v.
    raw_variant fmp v w /\
    (!fuel.
       gas_event_pad del
         (gas_events_blocks fuel X g
            (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
         v.vs_gas_readings w.vs_gas_readings) /\
    (!fuel.
       ((?ir u. run_blocks fuel X g
                  (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) =
                IntRet ir u) \/
        (?u. run_blocks fuel X g
               (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) =
             Halt u)) ==>
       DROP (gas_count_blocks fuel X g
               (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
         v.vs_gas_readings =
       DROP (LENGTH (FILTER (\e. ~del e)
               (gas_events_blocks fuel X g
                  (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))))
         w.vs_gas_readings) ==>
    !D. dead_wf D /\ o1_static_inv D X v /\ static_run_cond X v ==>
        ctx_sim_fuel I D X X' v w /\
        (!fuel u.
           run_context fuel X v = Abort Revert_abort u ==>
           ?u'. run_context fuel X' w = Abort Revert_abort u' /\
                u'.vs_returndata = u.vs_returndata) /\
        (!lbl'. fn_entry_label g' = SOME lbl' ==>
           !fuel. ?fuel' extra.
             gas_events_blocks fuel' X' g'
               (w with <| vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0 |>) =
             FILTER (\e. ~del e)
               (gas_events_blocks fuel X g
                  (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)) ++
             extra)
Proof
  cheat
QED

(* The last conjunct.  fmp_stretch_fn_rel relates results only and says
   nothing of the memory accesses at 56, so this needs its own walk.  v is
   any state fmp_stretch_fn_rel_ctx speaks of. *)
Theorem o2_stretch_lowered_inv:
  (!k. 37 <= k /\ k < 56 ==>
     ctx_pass_stage rpolicy (EL k o2_fn_passes)
       (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
          (DROP (SUC k) o2_fn_passes)) (all_at C form k) (all_at C form (SUC k))) /\
  (!k. 37 <= k /\ k <= 56 ==>
     o1_ctx_shape_at ShapeO2 (all_at C form k) /\
     EVERY (o2_fn_row_no_djmp k) (all_at C form k).ctx_functions /\
     ctx_labels_bound (all_at C form k) w.vs_labels) /\
  callee_first names (all_at C form 37).ctx_functions /\
  o1_initial_state_ok w /\ w.vs_fmp = w.vs_initial_fmp /\ code_layout_valid w /\
  LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) /\
  fmp_variant_room (SOME fmp) (all_at C form 56) w /\
  C.ctx_entry = SOME name /\ fn_entry_label (form 37 name) = SOME lbl /\
  raw_variant fmp v w /\
  (!fuel.
     gas_event_pad
       (\e. ?p. MEM p [45; 50; 55] /\
                ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
       (gas_events_blocks fuel (all_at C form 37) (form 37 name)
          (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
       v.vs_gas_readings w.vs_gas_readings) /\
  dead_wf D /\ o1_static_inv D (all_at C form 37) v /\
  static_run_cond (all_at C form 37) v /\
  (!eom. max_live_eom (all_at C form 56) = SOME eom ==>
         w2n w.vs_initial_fmp = 0 \/ eom < w2n w.vs_initial_fmp) ==>
  o1_lowered_inv (all_at C form 56) w
Proof
  cheat
QED
