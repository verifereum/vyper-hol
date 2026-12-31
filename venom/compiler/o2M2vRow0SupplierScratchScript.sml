(* Scratch: the row-0 supplier of the widened Mem2Var row. Statement only. *)
Theory o2M2vRow0SupplierScratch
Ancestors
  o2M2vStoreLineCarryScratch o2M2vStoreTrialScratch
  o2M2vReturnSitePreWalkScratch o2PinWalkInput o2ReadonlyMemoryArgsScratch
  readonlyMemoryArgsDefs readonlyMemoryArgsSound readonlyMemoryArgsParam
  callLayoutDefs functionInlinerPtrCheck functionInlinerWriteParams
  invokeCopyFwdCommonDefs o1OpcodeRunnerPreservation o2LoweredWalkFacts
  o2PreWalkOpcodes o2UnitShapeDefs o2WalkInputInvariant o2WalkSrcInv
  readonlyInvokeCopyFwdExecutionWriteClassification[qualified]
  unitShapeDefs venomInst venomPipelineRunner venomWf
  list rich_list finite_map alist pair pred_set While

Theorem icf_invoke_layout_decode_no_hidden:
  EVERY (\fn. fn_hidden_fmp_param fn = NONE) functions ==>
  (icf_invoke_layout functions inst = SOME (nm,h) <=>
   h = NONE /\ (?ops. decode_invoke inst = SOME (nm,ops)) /\
   IS_SOME (FIND (\fn. fn.fn_name = nm) functions))
Proof
  strip_tac >> Cases_on `inst.inst_operands` >>
  simp[icf_invoke_layout_def, icf_get_callee_name_def,
       venomExecSemanticsTheory.decode_invoke_def] >>
  rename1 `inst.inst_operands = operand::args` >> Cases_on `operand` >>
  simp[icf_invoke_layout_def, icf_get_callee_name_def,
       venomExecSemanticsTheory.decode_invoke_def] >>
  rename1 `inst.inst_operands = Label name :: args` >>
  Cases_on `FIND (\fn. fn.fn_name = name) functions`
  >- (simp[] >> rpt strip_tac >> gvs[]) >>
  rename1 `FIND _ functions = SOME callee` >>
  `fn_hidden_fmp_param callee = NONE` by (drule venomInstTheory.FIND_MEM >> fs[EVERY_MEM]) >>
  simp[] >> Cases_on `name = nm` >> gvs[]
QED

Theorem m2v_pin_walk_input_row:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    m2v_store_line_pre_walk
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context ==>
    EVERY (m2v_fn_row_no_djmp 0)
      (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  cheat
QED

(* SimplifyCFG: the store line at the output, given that the guard goes back
   to the input. *)
Theorem m2v_store_line_pre_walk_simplify_cfg:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    (!fn' a ao.
       MEM fn' unit'.cu_context.ctx_functions /\
       MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
       a.inst_operands = [Lit (32w : bytes32)] /\
       m2v_ctx_guard
         (\nm. {k | ~rma_is_readonly (readonly_mem_analyze unit'.cu_context) nm k})
         unit'.cu_context fn' ao ==>
       ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
            MEM a (fn_insts fn) /\
            m2v_ctx_guard
              (\nm. {k | ~rma_is_readonly (readonly_mem_analyze unit.cu_context) nm k})
              unit.cu_context fn ao) /\
    m2v_store_line_pre_walk unit.cu_context ==>
    m2v_store_line_pre_walk unit'.cu_context
Proof
  cheat
QED

(* m2v_no_ret_buf_copy at the lowered unit. *)
Theorem m2v_no_ret_buf_copy_lowering:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit ==>
    EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions
Proof
  cheat
QED

(* m2v_no_ret_buf_copy across SimplifyCFG. *)
Theorem m2v_no_ret_buf_copy_simplify_cfg:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    EVERY (m2v_no_ret_buf_copy unit.cu_context) unit.cu_context.ctx_functions ==>
    EVERY (m2v_no_ret_buf_copy unit'.cu_context) unit'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_readonly_param_root[local]:
  fn_inst_wf f /\ ricf_param_order_ok f /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_user_param_insts f))) /\
  MEM (k,root) (param_root_idx_list pl f) /\
  k < LENGTH (collect_param_info meta f).fpi_invoke_params /\
  pv_closure f [root] = SOME vars /\ MEM v vars ==>
  k IN root_param_indices_op (fn_var_defs f)
    (collect_param_info meta f).fpi_invoke_param_index
    (LENGTH (collect_param_info meta f).fpi_invoke_params) {} (Var v)
Proof
  simp[inline_param_idx_roots] >> strip_tac >>
  qpat_x_assum `ricf_param_order_ok f` (mp_tac o REWRITE_RULE [ricf_param_order_ok_def]) >>
  disch_then drule_all >> strip_tac >> gvs[inst_output_def] >>
  simp[root_param_indices_op_def] >>
  irule pv_closure_param_root_index >> simp[] >>
  qexistsl_tac [`vars`, `EL (w2n idx)
    (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts f)))`, `i`] >>
  simp[inst_output_def, collect_param_info_index]
QED

Theorem m2v_readonly_write_step[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
  EVERY (\f. fn_hidden_fmp_param f = NONE) C.ctx_functions /\
  MEM f C.ctx_functions /\ fn_inst_wf f /\ ricf_param_order_ok f /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_user_param_insts f))) /\
  (!nm j. rma_is_readonly (readonly_mem_analyze C) nm j ==> ~MEM j (wl nm)) /\
  rma_is_readonly (readonly_mem_analyze C) f.fn_name k ==>
  ~MEM k (write_reach_params pl wl f)
Proof
  strip_tac >>
  qabbrev_tac `info = collect_param_info (icf_fn_meta_of C) f` >>
  qabbrev_tac `tab = readonly_mem_analyze C` >>
  qabbrev_tac `marks = rma_analyze_fn C.ctx_functions tab (fn_var_defs f) info f` >>
  `k < LENGTH marks /\ EL k marks` by
    (mp_tac (Q.SPECL [`icf_fn_meta_of C`, `C`, `f`, `k`] rma_analyze_fn_equation) >>
     fs[GSYM readonly_mem_analyze_def, Abbr `tab`, Abbr `marks`, Abbr `info`,
        rma_is_readonly_iff] >> strip_tac >> gvs[]) >>
  `k < LENGTH info.fpi_invoke_params` by
    metis_tac[Abbr `marks`, rma_analyze_fn_readonly] >>
  simp[write_reach_params_def, MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> rename1 `MEM (k,root) (param_root_idx_list pl f)` >>
  CCONTR_TAC >> fs[] >>
  qspecl_then [`f`, `[root]`] strip_assume_tac o2_pv_closure_total >> gvs[] >>
  rename1 `pv_closure f [root] = SOME vars` >>
  `!v. MEM v vars ==> k IN root_param_indices_op (fn_var_defs f)
      info.fpi_invoke_param_index (LENGTH info.fpi_invoke_params) {} (Var v)` by
    metis_tac[Abbr `info`, m2v_readonly_param_root] >>
  fs[EXISTS_MEM, unitLabelMapIdentityTheory.fn_insts_MEM] >>
  rename1 `MEM i bb.bb_instructions`
  >- (Cases_on `mem_write_ops i` >> gvs[] >>
      rename1 `mem_write_ops i = SOME ops` >>
      Cases_on `ops.iao_ofst` >> gvs[] >>
      `i.inst_opcode <> INVOKE` by (CCONTR_TAC >> fs[memLocDefsTheory.mem_write_ops_def]) >>
      metis_tac[Abbr `marks`, rma_analyze_fn_no_write]) >>
  Cases_on `decode_invoke i` >> gvs[] >>
  rename1 `decode_invoke i = SOME target` >> PairCases_on `target` >>
  fs[EXISTS_MEM, indexedListsTheory.MEM_MAPi] >>
  rename1 `j < LENGTH args` >> Cases_on `EL j args` >> gvs[] >>
  rename1 `decode_invoke i = SOME (nm,args)` >>
  `i.inst_operands = Label nm :: args` by
    fs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()] >>
  `!h. icf_invoke_layout C.ctx_functions i = SOME (nm,h) ==> h <> SOME (SUC j)` by
    metis_tac[readonlyInvokeCopyFwdExecutionWriteClassificationTheory.icf_invoke_layout_no_hidden] >>
  metis_tac[Abbr `marks`, Abbr `tab`, rma_analyze_fn_readonly_call]
QED

Theorem m2v_readonly_write_rounds[local]:
  !n nm k.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    EVERY (\f. fn_hidden_fmp_param f = NONE) C.ctx_functions /\
    EVERY (\f. fn_inst_wf f /\ ricf_param_order_ok f) C.ctx_functions /\
    EVERY (\f. ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_user_param_insts f))))
      C.ctx_functions /\
    rma_is_readonly (readonly_mem_analyze C) nm k ==>
    ~MEM k (case ALOOKUP (FUNPOW (write_params_step pm C) n []) nm of
              NONE => [] | SOME ws => ws)
Proof
  Induct >- simp[ALOOKUP_def] >>
  rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC[arithmeticTheory.FUNPOW_SUC] >>
  ONCE_REWRITE_TAC[o2_write_step_lookup] >>
  Cases_on `lookup_function nm C.ctx_functions` >> simp[] >>
  rename1 `lookup_function nm C.ctx_functions = SOME f` >>
  `f.fn_name = nm /\ MEM f C.ctx_functions` by
    metis_tac[vyperCompilerTheory.lookup_function_result_name, venomInstTheory.lookup_function_MEM] >>
  irule m2v_readonly_write_step >> fs[EVERY_MEM] >> metis_tac[]
QED

(* At SimplifyCFG's output a position marked readonly is outside the lowered
   write set.  The set is the lowered_w quotation of o2WalkFirstPathScratch. *)
Theorem o2_scfg_readonly_outside_lowered_w:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    exports_ok layouts addr mods exps /\
    (!fn. MEM fn unit.cu_context.ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
           k NOTIN
             (\nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
                         (functionInlinerContract$reachable_ctx unit.cu_context
                            with ctx_functions updated_by MAP reachable_fn) nm) INTER
                   (\nm. set (ctx_ptr_param_list unit.cu_context nm)) nm) nm
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule_all o2_scfg_param_order_ok >> strip_tac >>
  drule_all o2_scfg_user_param_outputs_distinct >> strip_tac >>
  `ctx_wf u1.cu_context` by
    (irule run_pipeline_stages_ctx_wf >>
     qexistsl_tac [`rp`, `init_ir_supply unit`, `s1`,
                   `[PS_MapFunctions [CFP_Simple VP_SimplifyCFG]]`, `unit`] >>
     fs[run_pipeline_stages_def, walk_input_invariant_def]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) u1.cu_context.ctx_functions)` by
    fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  `EVERY (\f. EVERY (\i. i.inst_opcode <> FMP_PARAM) (fn_insts f))
     u1.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST [`op_ok` |-> `\op. op <> FMP_PARAM`,
      `s` |-> `init_ir_supply unit`, `out` |-> `u1`, `s'` |-> `s1`]
       o2_simplify_cfg_stage_opcode_every)) >> simp[] >>
     fs[o1_source_unit_ok_at_def, raw_opcode_ok_def, EVERY_MEM] >>
     `SETFMP <> FMP_PARAM` by simp[] >> metis_tac[]) >>
  `EVERY (\f. fn_hidden_fmp_param f = NONE) u1.cu_context.ctx_functions` by
    (fs[EVERY_MEM, fn_hidden_fmp_param_def, fn_entry_insts_def,
        mem2varBlockSimHelpersTheory.FIND_NONE_EVERY] >>
     qx_gen_tac `f` >> strip_tac >>
     first_x_assum drule >> Cases_on `f.fn_blocks` >>
     simp[entry_block_def, fn_insts_def, fn_insts_blocks_def, EVERY_MEM]) >>
  rpt strip_tac >> BETA_TAC >>
  drule_all o2_scfg_write_set_grows >>
  disch_then (qspecl_then [`ctx_ptr_param_list unit.cu_context`, `nm`] assume_tac) >>
  `~MEM k (ctx_write_params_with (ctx_ptr_param_list unit.cu_context) u1.cu_context nm)` by
    (simp[ctx_write_params_with_def] >> irule m2v_readonly_write_rounds >> simp[]) >>
  gvs[SUBSET_DEF] >> metis_tac[]
QED

(* The forwarding pair: a position marked readonly stays marked. *)
Theorem m2v_forwarding_stage_readonly:
  !rp u sp u' sp'.
    walk_input_invariant u sp /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      u sp = SOME (u',sp') /\
    EVERY (\inst. inst.inst_opcode <> PHI)
      (FLAT (MAP fn_insts u.cu_context.ctx_functions)) /\
    EVERY (m2v_no_ret_buf_copy u.cu_context) u.cu_context.ctx_functions /\
    EVERY (m2v_return_size_line 0) u.cu_context.ctx_functions ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u.cu_context) nm k ==>
           rma_is_readonly (readonly_mem_analyze u'.cu_context) nm k
Proof
  cheat
QED

Theorem rma_canonical_lookup[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) functions) /\ MEM f functions ==>
  FLOOKUP (FOLDL (\fm f. fm |+ (f.fn_name, make f)) FEMPTY functions)
    f.fn_name = SOME (make f)
Proof
  strip_tac >> rewrite_tac[FOLDL_FUPDATE_LIST] >> irule mem_to_flookup >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >> metis_tac[]
QED

Theorem rma_supported_step[local]:
  (!nm k. rma_is_readonly lower nm k ==> rma_is_readonly tab nm k) /\
  (!f info defs k. MEM f functions /\
    FLOOKUP infos f.fn_name = SOME info /\ FLOOKUP dfgs f.fn_name = SOME defs /\
    rma_is_readonly lower f.fn_name k ==>
    k < LENGTH (rma_analyze_fn functions lower defs info f) /\
    EL k (rma_analyze_fn functions lower defs info f)) ==>
  !nm k. rma_is_readonly lower nm k ==>
    rma_is_readonly (SND (rma_fixpoint_step functions infos dfgs tab)) nm k
Proof
  strip_tac >>
  simp[rma_fixpoint_step_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,tab) functions` >>
  qabbrev_tac `P = \(_:bool, table). !nm k. rma_is_readonly lower nm k ==>
                                       rma_is_readonly table nm k` >>
  `!f a. MEM f functions /\ P a ==> P (advance a f)` by
    (gen_tac >> Cases >> simp[Abbr `P`, Abbr `advance`] >> strip_tac >>
     Cases_on `FLOOKUP infos f.fn_name` >> Cases_on `FLOOKUP dfgs f.fn_name` >>
     gvs[] >> IF_CASES_TAC >> gvs[] >>
     rpt strip_tac >> Cases_on `nm = f.fn_name` >>
     gvs[] >> simp[rma_is_readonly_iff, FLOOKUP_UPDATE]
     >- (irule rma_analyze_fn_table_monotone >> qexists_tac `lower` >>
         simp[] >> metis_tac[]) >>
     metis_tac[rma_is_readonly_iff]) >>
  `P (F,tab)` by simp[Abbr `P`] >>
  qspecl_then [`P`, `advance`, `advance`, `functions`, `(F,tab)`]
    mp_tac FOLDL_CONG_invariant >>
  simp[] >> Cases_on `FOLDL advance (F,tab) functions` >> simp[Abbr `P`]
QED

Theorem rma_init_full_lookup[local]:
  ALL_DISTINCT (MAP (\f. f.fn_name) functions) /\ MEM f functions /\
  (!g. MEM g functions ==> FLOOKUP infos g.fn_name = SOME (make g)) ==>
  FLOOKUP (rma_init_state functions infos) f.fn_name =
    SOME (GENLIST (\i. T) (LENGTH (make f).fpi_invoke_params))
Proof
  strip_tac >>
  simp[rma_init_state_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL lhs FEMPTY functions` >>
  qabbrev_tac `rhs = \fm g. fm |+ (g.fn_name, GENLIST (\i. T)
    (LENGTH (make g).fpi_invoke_params))` >>
  `FOLDL lhs FEMPTY functions = FOLDL rhs FEMPTY functions` by
    (irule FOLDL_CONG >> simp[Abbr `lhs`, Abbr `rhs`]) >>
  simp[Abbr `rhs`, rma_canonical_lookup]
QED

(* The every-context hypothesis of m2v_store_line_pre_walk_reachable. *)
Theorem readonly_mem_analyze_above_supported:
  !C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
   !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
           ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
               k < LENGTH
                 (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                    (collect_param_info (icf_fn_meta_of C0) f) f) /\
               EL k
                 (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                    (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
        !nm k. rma_is_readonly st nm k ==>
               rma_is_readonly (readonly_mem_analyze C0) nm k
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  qabbrev_tac `functions = C0.ctx_functions` >>
  qabbrev_tac `infos = FOLDL
    (\fm f. fm |+ (f.fn_name, collect_param_info (icf_fn_meta_of C0) f))
    FEMPTY functions` >>
  qabbrev_tac `dfgs = FOLDL (\fm f. fm |+ (f.fn_name, fn_var_defs f))
    FEMPTY functions` >>
  qabbrev_tac `initial = rma_init_state functions infos` >>
  qabbrev_tac `advance = \(_:bool, table). rma_fixpoint_step functions infos dfgs table` >>
  `?final. OWHILE (\(changed, _). changed) advance (T,initial) =
              SOME (F, final)` by
    (simp[Abbr `advance`, Abbr `initial`] >> irule rma_owhile_terminates >> simp[]) >>
  `readonly_mem_analyze C0 = final` by
    fs[readonly_mem_analyze_def, rma_analyze_def, Abbr `functions`,
       Abbr `infos`, Abbr `dfgs`, Abbr `initial`, Abbr `advance`] >>
  simp[] >>
  `!f. MEM f functions ==>
       FLOOKUP infos f.fn_name = SOME (collect_param_info (icf_fn_meta_of C0) f) /\
       FLOOKUP dfgs f.fn_name = SOME (fn_var_defs f)` by
    (simp[Abbr `infos`, Abbr `dfgs`, rma_canonical_lookup]) >>
  `!nm k. rma_is_readonly st nm k ==>
      ?f. MEM f functions /\ f.fn_name = nm /\
          k < LENGTH (rma_analyze_fn functions st (fn_var_defs f)
                        (collect_param_info (icf_fn_meta_of C0) f) f) /\
          EL k (rma_analyze_fn functions st (fn_var_defs f)
                        (collect_param_info (icf_fn_meta_of C0) f) f)` by
    metis_tac[rma_is_readonly_iff] >>
  `!f info defs k. MEM f functions /\ FLOOKUP infos f.fn_name = SOME info /\
        FLOOKUP dfgs f.fn_name = SOME defs /\ rma_is_readonly st f.fn_name k ==>
        k < LENGTH (rma_analyze_fn functions st defs info f) /\
        EL k (rma_analyze_fn functions st defs info f)` by
    (rpt strip_tac >> qpat_x_assum `!f. MEM f functions ==> _` drule >>
     strip_tac >> gvs[] >>
     qpat_x_assum `!nm k. rma_is_readonly st nm k ==> _` drule >>
     strip_tac >>
     `f' = f` by metis_tac[MEM_EL, EL_MAP, ALL_DISTINCT_EL_IMP, LENGTH_MAP] >>
     gvs[]) >>
  qabbrev_tac `P = \(_:bool, table). !nm k. rma_is_readonly st nm k ==>
                                       rma_is_readonly table nm k` >>
  `P (T,initial)` by
    (simp[Abbr `P`, Abbr `initial`] >> rpt strip_tac >>
     qpat_x_assum `!nm k. rma_is_readonly st nm k ==> _` drule >>
     strip_tac >> gvs[] >>
     `FLOOKUP (rma_init_state functions infos) f.fn_name =
        SOME (GENLIST (\i. T) (LENGTH (collect_param_info (icf_fn_meta_of C0) f).fpi_invoke_params))` by
       (irule rma_init_full_lookup >> simp[] >> metis_tac[]) >>
     simp[rma_is_readonly_iff] >>
     qspecl_then [`functions`, `st`, `fn_var_defs f`,
       `collect_param_info (icf_fn_meta_of C0) f`, `f`, `k`]
       mp_tac rma_analyze_fn_readonly >>
     impl_tac >- metis_tac[] >> simp[]) >>
  `!a. P a /\ (\(changed, _). changed) a ==> P (advance a)` by
    (Cases >> simp[Abbr `P`, Abbr `advance`, ELIM_UNCURRY] >> rpt strip_tac >>
     irule rma_supported_step >> metis_tac[]) >>
  qspecl_then [`P`, `\(changed, _). changed`, `advance`, `(T,initial)`]
    mp_tac (Q.GEN `P` OWHILE_INV_IND) >>
  simp[Abbr `P`]
QED

(* The store line through the whole pre-walk run and the prune. *)
Theorem m2v_pin_walk_store_line_carry:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    (!fn. MEM fn unit.cu_context.ctx_functions ==>
          LENGTH (fn_insts fn) < dimword (:256)) /\
    m2v_store_line_pre_walk unit.cu_context ==>
    m2v_store_line_pre_walk
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context
Proof
  cheat
QED
