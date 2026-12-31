(* Scratch: the row-0 supplier of the widened Mem2Var row. Statement only. *)
Theory o2M2vRow0SupplierScratch
Ancestors
  o2M2vStoreLineCarryScratch o2M2vStoreTrialScratch
  o2M2vReturnSitePreWalkScratch o2PinWalkInput o2ReadonlyMemoryArgsScratch
  readonlyMemoryArgsDefs readonlyMemoryArgsSound
  list rich_list finite_map alist pair While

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

(* At SimplifyCFG's output a position marked readonly is outside the lowered
   write set.  The set is the lowered_w quotation of o2WalkFirstPathScratch. *)
Theorem o2_scfg_readonly_outside_lowered_w:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    exports_ok layouts addr mods exps /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) ==>
    !nm k. rma_is_readonly (readonly_mem_analyze u1.cu_context) nm k ==>
           k NOTIN
             (\nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
                         (functionInlinerContract$reachable_ctx unit.cu_context
                            with ctx_functions updated_by MAP reachable_fn) nm) INTER
                   (\nm. set (ctx_ptr_param_list unit.cu_context nm)) nm) nm
Proof
  cheat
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
