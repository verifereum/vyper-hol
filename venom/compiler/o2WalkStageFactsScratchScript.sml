(*
 * Stage facts used by the walk caller of o2WalkSrcInv in addition to the
 * pair facts. The caller takes those stage facts as hypotheses.
 *
 * - o2_pre_walk_stage_code_scoped replaces o2_pre_walk_stage_code.
 * - The code, geometry and definition texts each have a form over facts at the
 *   pair's output (u2) and a first-path supplier from
 *   u2.cu_context = u1.cu_context.  The general supplier of each is the text
 *   over the whole run.
 * - o2_pre_walk_stage_inputs stays one text, for both paths.
 *
 * Premises and conclusions are read off o2WalkSrcInv's theorems, so they are
 * the same terms.
 *)
Theory o2WalkStageFactsScratch
Ancestors
  o2WalkSrcInv
  o2FunctionInlinerContract functionInlinerContract functionInlinerDefs
  o2PassContract o1PassContract ptrDiscipline unitMemInv compileUnit cfgWf
  lowerDloadDefs venomPipelineRunner venomWf venomInst callLayoutDefs
  functionInlinerScopedGuard functionInlinerRestoreContract

(* ===== Copies of o2WalkSrcInv's quotations, dropped when the texts move there ===== *)

val lowered_pmap = ``\nm. set (ctx_ptr_param_list (unit : compilation_unit).cu_context nm)``

fun every_both pred C = ``
  EVERY (\fn. ^pred P fn /\ ^pred P (reachable_fn fn)) (^C).ctx_functions``

fun guard_parts C = ``
  EVERY (\fn.
    ~isPREFIX "inl" fn.fn_name /\
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label /\
      !i inst. get_instruction bb i = SOME inst /\
               inst.inst_opcode = RETURNDATACOPY ==>
               ?p rds inst'. inst.inst_operands = [p; Lit 0w; rds] /\
                 get_instruction bb (SUC i) = SOME inst' /\
                 inst'.inst_opcode = REVERT /\ inst'.inst_operands = [p; rds])
      fn.fn_blocks /\
    EVERY (\inst.
      EVERY (\v. ~isPREFIX "inl" v) inst.inst_outputs /\
      EVERY (\op. case op of Var v => ~isPREFIX "inl" v | _ => T)
        inst.inst_operands) (fn_insts fn))
    (^C).ctx_functions``

fun inst_count_bound C = ``
  !fn. MEM fn (^C).ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)``

val pair_stage = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

(* ===== Shared pieces ===== *)

fun premises_and_conclusion th = dest_imp (snd (strip_forall (concl th)))

val pair_run = ``run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2)``

val dret_run = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
    SOME (u3,s3)``

(* DretDesugar returns its input context under this row (o2_dret_identity). *)
fun no_dret_row C = ``EVERY (fn_ptr_ok P) (^C).ctx_functions``

(* ===== The shape at SimplifyCFG's output ===== *)

(* inst_shape_ok_at_o2_from_o1 at a context.  The other clause that differs is
   fn_label_refs_ok_at, weaker at ShapeO2. *)
Theorem o1_ctx_shape_at_o2_from_o1:
  o1_ctx_shape_at ShapeO1 C ==> o1_ctx_shape_at ShapeO2 C
Proof
  simp[o1_ctx_shape_at_def, o1_ctx_shape_def, listTheory.EVERY_MEM] >>
  rpt strip_tac >>
  first_x_assum (drule_then (strip_assume_tac o REWRITE_RULE [o1_fn_shape_def])) >>
  asm_simp_tac (srw_ss()) [o1_fn_shape_at_def] >>
  conj_tac
  >- (fs[unitShapeDefsTheory.fn_shape_ok_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def,
         listTheory.EVERY_MEM] >>
      metis_tac[SIMP_RULE (srw_ss()) [] o2UnitShapeDefsTheory.inst_shape_ok_at_o2_from_o1]) >>
  fs[fn_label_refs_ok_def, fn_label_refs_ok_at_def] >> metis_tac[]
QED

val (code_premises, today_code_conclusion) =
  premises_and_conclusion o2_pre_walk_stage_code

fun mentions names c =
  exists (fn v => mem (#1 (dest_var v)) names) (free_vars c)

(* From the lowering and SimplifyCFG only: lowered_source_unit_ok, then
   mapped_pass_stage for the O1 shape at u1, then the step above.  Two readers:
   the restore geometry, and o2_inline_input_shape for the inliner's shape. *)
Theorem o2_scfg_shape_o2:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1.
    ^(list_mk_conj (filter (not o mentions ["u2","u3"]) (strip_conj code_premises))) ==>
    o1_ctx_shape_at ShapeO2 u1.cu_context
Proof
  rpt gen_tac >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1PipelineComposeTheory.o1_source_unit_ok_ctx_shape >> Cases_on `deploy` >> gvs[] >>
     metis_tac[ctorDeployShapeModsTheory.checked_lower_vyper_deploy_unit_source_shape_mods,
               runtimeUnitShapeModsTheory.lower_vyper_runtime_unit_source_unit_ok_mods]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[venomCompilerWfTheory.unit_wf_def, o1ComposeSupportTheory.unit_labels_wf_namespace] >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] unit (init_ir_supply unit) =
     SOME (u1,s1)` by fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1ContractSimplifyCfgStepTheory.simplify_cfg_step_contract] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all_then strip_assume_tac o1ComposeSupportTheory.mapped_pass_stage >>
  irule o1_ctx_shape_at_o2_from_o1 >> simp[]
QED

(* ===== 1. o2_pre_walk_stage_code ===== *)

(* Today's conclusion without the shape at u1, which has its own text above, and
   with inliner_scoped_input_guard for inliner_input_guard. *)
val code_conclusion =
  let
    val old = ``inliner_input_guard u3.cu_context``
    val new = ``inliner_scoped_input_guard u3.cu_context``
    val ([_], kept) =
      partition (aconv ``o1_ctx_shape_at ShapeO2 u1.cu_context``)
        (strip_conj today_code_conclusion)
    val ([_], _) = partition (aconv old) kept
  in subst [old |-> new] (list_mk_conj kept) end

(* The site freshness: inliner_initial_id_bound for the ids; the names are
   clauses of the guard, as inliner_o2_scoped_entry_seed derives them.  The
   entry length is a clause of the guard. *)
Theorem o2_pre_walk_stage_code_scoped:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^code_premises ==> ^code_conclusion
Proof
  cheat
QED

(* inliner_scoped_input_guard is asked by its parts: guard_parts, the restore
   discipline, and the count bound for the entry length.  Suppliers at u1:
   - the discipline: lowered_inl_restore_discipline, then
     prewalk_inl_restore_discipline at SimplifyCFG (o2RunStagesScratch);
   - inliner_shape_ok_at: o2_inline_input_shape (o2WalkInputStatements at
     b9dee8f9c1). *)
fun stage_code_facts C = ``
  inliner_shape_ok_at ShapeO2 ^C /\
  EVERY inl_restore_discipline (^C).ctx_functions /\
  ^(guard_parts C) /\
  ^(every_both ``fn_ptr_ok`` C) /\
  fmp_free_ctx ^C /\
  ^(inst_count_bound C)``

(* The map is free, so neither the lowering nor SimplifyCFG is a premise. *)
Theorem o2_pre_walk_stage_code_from_facts:
  !rp u2 s2 u3 s3 P.
    ^dret_run /\ ^(stage_code_facts ``u2.cu_context``) ==>
    ^(subst [subst [``P : string -> num set`` |-> lowered_pmap]
               (every_both ``fn_ptr_ok`` ``u3.cu_context``) |->
             every_both ``fn_ptr_ok`` ``u3.cu_context``] code_conclusion)
Proof
  rpt gen_tac >> strip_tac >>
  `u3.cu_context = u2.cu_context` by
    (irule o2_dret_identity >> fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
        (functionInlinerContract$reachable_ctx u2.cu_context).ctx_functions` by
    (rw[listTheory.EVERY_MEM, functionInlinerContractTheory.reachable_ctx_def, listTheory.MEM_FILTER] >>
     `LENGTH (fn_entry_insts fn) <= LENGTH (fn_insts fn)` by
       (Cases_on `fn.fn_blocks` >> simp[fn_entry_insts_def, entry_block_def,
          fn_insts_def, fn_insts_blocks_def]) >> res_tac >> decide_tac) >>
  asm_rewrite_tac[] >> conj_tac
  >- (simp[inliner_scoped_input_guard_def] >> conj_tac
      >- (rw[functionInlinerContractTheory.reachable_ctx_def, listTheory.MEM_FILTER] >>
          qpat_assum `^(guard_parts ``u2.cu_context``)`
            (drule_then strip_assume_tac o BETA_RULE o ONCE_REWRITE_RULE [listTheory.EVERY_MEM]) >>
          qpat_assum `EVERY _ fn.fn_blocks` (drule_then strip_assume_tac o BETA_RULE o ONCE_REWRITE_RULE [listTheory.EVERY_MEM]) >>
          qpat_x_assum `revert_forward_pair bb i j`
            (strip_assume_tac o REWRITE_RULE [contextCodegenRelTheory.revert_forward_pair_def]) >>
          qpat_x_assum `!k x. get_instruction bb k = SOME x /\ _ ==> _`
            (drule_all_then strip_assume_tac) >>
          `j = SUC i` by (Cases_on `SUC i < j` >> res_tac >> gvs[] >> decide_tac) >>
          gvs[] >> irule (SIMP_RULE (srw_ss()) [] (Q.INST [`i` |-> `0`] rawCallBufferPtrTheory.revert_forward_pair_consecutive)) >>
          fs[get_instruction_def, listTheory.HD_DROP, listTheory.EL_DROP, arithmeticTheory.SUB_LEFT_LESS, AllCaseEqs(), arithmeticTheory.ADD1] >>
          metis_tac[]) >>
      fs[listTheory.EVERY_MEM, functionInlinerContractTheory.reachable_ctx_def, listTheory.MEM_FILTER] >>
      metis_tac[]) >>
  simp[functionInlinerSiteInvTheory.inliner_site_fresh_def,
       functionInlinerWfTheory.inliner_initial_id_bound, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  gvs[functionInlinerContractTheory.reachable_ctx_def, fn_labels_def, listTheory.EVERY_MAP,
      cfgTransformPropsTheory.fn_all_vars_in, cfgTransformPropsTheory.inst_vars_in_operands,
      listTheory.EVERY_MEM, listTheory.MEM_FILTER, listTheory.MEM_MAP, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]
QED

Theorem o2_stage_code_facts_from_context_eq:
  !u1 u2 P.
    u2.cu_context = u1.cu_context /\ ^(stage_code_facts ``u1.cu_context``) ==>
    ^(stage_code_facts ``u2.cu_context``)
Proof
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[]
QED

(* ===== 2. o2_pre_inline_restore_geometry ===== *)

fun restore_geometry_facts C = ``
  o1_ctx_shape_at ShapeO2 ^C /\
  EVERY all_reachable (^C).ctx_functions /\
  EVERY (scfg_opcode_outputs_single {ALLOCA; DALLOCA}) (^C).ctx_functions /\
  ^(no_dret_row C)``

val (_, geometry_conclusion) =
  premises_and_conclusion o2_pre_inline_restore_geometry

Theorem o2_pre_inline_restore_geometry_from_facts:
  !rp u2 s2 u3 s3 P.
    ^dret_run /\ ^(restore_geometry_facts ``u2.cu_context``) ==>
    ^geometry_conclusion
Proof
  cheat
QED

Theorem o2_restore_geometry_facts_from_context_eq:
  !u1 u2 P.
    u2.cu_context = u1.cu_context /\
    ^(restore_geometry_facts ``u1.cu_context``) ==>
    ^(restore_geometry_facts ``u2.cu_context``)
Proof
  cheat
QED

(* ===== 3. o2_pre_inline_defs_reach_uses ===== *)

fun defs_reach_facts C = ``
  EVERY fn_defs_reach_uses (^C).ctx_functions /\ ^(no_dret_row C)``

val (_, defs_reach_conclusion) =
  premises_and_conclusion o2_pre_inline_defs_reach_uses

Theorem o2_pre_inline_defs_reach_uses_from_facts:
  !rp u2 s2 u3 s3 P.
    ^dret_run /\ ^(defs_reach_facts ``u2.cu_context``) ==>
    ^defs_reach_conclusion
Proof
  rpt gen_tac >> strip_tac >>
  `u3.cu_context = u2.cu_context` by
    (irule o2_dret_identity >> metis_tac[]) >>
  simp[]
QED

Theorem o2_defs_reach_facts_from_context_eq:
  !u1 u2 P.
    u2.cu_context = u1.cu_context /\ ^(defs_reach_facts ``u1.cu_context``) ==>
    ^(defs_reach_facts ``u2.cu_context``)
Proof
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[]
QED

(* ===== 4. The walk caller ===== *)

val (body_premises, body_conclusion) =
  premises_and_conclusion o2_walk_src_inv_from_pair_facts

(* u3 leaves DretDesugar and u4 the inliner.  The caller's whole-list run
   already determines both; these equations only name them. *)
val stage_runs = ``
  ^dret_run /\
  run_pipeline_stage rp (PS_InlineFunctions threshold) u3 s3 = SOME (u4,s4)``

(* At the whole run. *)
val inputs_conclusion =
  subst [``n:num`` |-> ``SUC (LENGTH (vs:venom_state).vs_gas_readings)``]
    (#2 (premises_and_conclusion o2_pre_walk_stage_inputs))

val (_, input_memory_conclusion) = premises_and_conclusion o2_pre_inline_input_memory

val stage_facts = list_mk_conj
  [code_conclusion, inputs_conclusion, input_memory_conclusion,
   geometry_conclusion, defs_reach_conclusion]

val lowered_w =
  let
    val (_, inline_ptr) = premises_and_conclusion o2_lowered_inline_ptr_ok
  in hd (tl (#2 (strip_comb inline_ptr))) end

val at_lowered_maps =
  subst [``P : string -> num set`` |-> lowered_pmap,
         ``Wp : string -> num set`` |-> lowered_w]

val universal_windows = ``
  \fn. !opening a mids closing r. extend_decode_window_ok fn opening a mids closing r
``

(* o2_walk_src_inv_from_pair_facts without a citation of the five texts.  The
   shape at u1 is o2_scfg_shape_o2, on either path. *)
Theorem o2_walk_src_inv_from_pair_and_stage_facts:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2 u3 s3 u4 s4.
    ^body_premises /\ ^stage_runs /\ ^stage_facts ==> ^body_conclusion
Proof
  rpt gen_tac >> strip_tac >>
  `pre = u4` by
    (qpat_x_assum `run_pipeline_stages _ _ _ _ = _` mp_tac >>
     asm_simp_tac (srw_ss()) [run_pipeline_stages_def] >>
     simp[run_pipeline_stage_def]) >>
  qpat_x_assum `pre = u4` SUBST_ALL_TAC >>
  drule_all o2_lowered_chain >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1PipelineComposeTheory.o1_source_unit_ok_ctx_shape >> simp[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[venomCompilerWfTheory.unit_wf_def, o1ComposeSupportTheory.unit_labels_wf_namespace] >>
  assume_tac (Q.INST [`unit` |-> `unit`] irSupplyTheory.init_ir_supply_inst_ok) >>
  drule_all scfg_chain >> strip_tac >>
  drule_all o2_scfg_shape_o2 >> strip_tac >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^lowered_pmap`, `Wp` |-> `^lowered_w`]
      probe_facts_chain)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!nm. ^lowered_w nm SUBSET ^lowered_pmap nm` by simp[pred_setTheory.SUBSET_DEF] >>
  `EVERY wf_function unit.cu_context.ctx_functions /\
   EVERY wf_function u1.cu_context.ctx_functions` by
    fs[listTheory.EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def,
       o1_ctx_shape_at_def, o1_fn_shape_at_def] >>
  `EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks) unit.cu_context.ctx_functions` by
    (qpat_assum `o1_ctx_shape unit.cu_context` mp_tac >>
     qpat_assum `EVERY (\fn. fn_defs_reach_uses fn /\ _) unit.cu_context.ctx_functions` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >>
     simp[listTheory.EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def,
          simplifyCfgStaticInterfaceTheory.scfg_static_def, cfgTransformTheory.no_phis_def] >>
     rpt strip_tac >> res_tac
     >- (irule simplifyCfgShapeCoreTheory.fn_shape_ok_scfg_shape >> first_assum ACCEPT_TAC)
     >- (irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi >> simp[listTheory.EVERY_MEM]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> PHI` (qspec_then `inst` mp_tac) >>
     simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `EVERY no_dret u2.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\fn. fn_ptr_ok _ fn /\ _) u2.cu_context.ctx_functions` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >>
     simp[listTheory.EVERY_MEM, dretDesugarDefsTheory.no_dret_def] >> rpt strip_tac >>
     rename1 `MEM fn u2.cu_context.ctx_functions` >> first_x_assum drule >> strip_tac >>
     qpat_x_assum `fn_ptr_ok _ fn` (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` drule >> gvs[]) >>
  mp_tac (Q.INST [`raw` |-> `unit`, `cfg` |-> `u1`, `copied` |-> `u2`, `src` |-> `u3`,
    `st` |-> `init_ir_supply unit`, `st1` |-> `s1`, `st2` |-> `s2`, `st3` |-> `s3`]
    (BETA_RULE lowered_unit_witness_decode_windows_pre_inliner)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY ^universal_windows (functionInlinerContract$reachable_ctx u3.cu_context).ctx_functions` by
    (qpat_assum `EVERY ^universal_windows u3.cu_context.ctx_functions`
       (fn th => rpt (pop_assum (K ALL_TAC)) >> mp_tac th) >>
     simp[functionInlinerContractTheory.reachable_ctx_def, listTheory.EVERY_MEM,
          listTheory.MEM_FILTER] >> metis_tac[]) >>
  `u3.cu_context = u2.cu_context` by
    (irule o2_dret_identity >> fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  drule_then (assume_tac o CONJUNCT1) functionInlinerSiteRunTheory.inliner_shape_context_functions_at >>
  mp_tac (Q.INST [`P` |-> `^lowered_pmap`, `C` |-> `u3.cu_context`] o2PtrRowBaseTheory.src_inv_o2_entry) >>
  impl_tac >- (fs[listTheory.EVERY_MEM] >>
    metis_tac[functionInlinerSitePtrTheory.inline_pruned_pre_fmp_syntax_ok]) >> strip_tac >>
  `inliner_o2_input_memory_ok_at F u3.cu_context vs` by
    (qpat_assum `inliner_input_memory_ok _ _` (strip_assume_tac o PURE_REWRITE_RULE
       [inliner_input_memory_ok_def, GSYM taintAgreeReadWindowTheory.ptr_discipline_of_fn_ptr_ok,
        o2PtrRowTheory.ptr_discipline_of_run_ok]) >>
     PURE_REWRITE_TAC [inliner_o2_input_memory_ok_at_def, o2PtrRowTheory.ptr_discipline_of_run_ok] >>
     asm_rewrite_tac[] >> qexists_tac `lo` >> asm_rewrite_tac[] >>
     qexists_tac `^lowered_pmap` >> fs[listTheory.EVERY_MEM]) >>
  `inliner_stage_inv_at ShapeO2 D u3.cu_context vs` by
    (rewrite_tac[inliner_stage_inv_at_def] >> asm_rewrite_tac[] >>
     qexistsl_tac [`^lowered_pmap`,`^lowered_w`] >>
     fs[listTheory.EVERY_MEM, functionInlinerContractTheory.reachable_ctx_def,
        fcgReachableContextTheory.reachable_ctx_def]) >>
  `u4.cu_context = function_inliner_ctx threshold u3.cu_context` by
    (qpat_x_assum `run_pipeline_stage _ (PS_InlineFunctions _) _ _ = _` mp_tac >>
     simp[run_pipeline_stage_def] >> strip_tac >> gvs[]) >>
  `wf_invoke_targets (functionInlinerContract$reachable_ctx u4.cu_context) /\
   ctx_wf (functionInlinerContract$reachable_ctx u4.cu_context)` by
    (mp_tac (BETA_RULE (Q.SPECL [`u3.cu_context`, `threshold`, `u4.cu_context`,
                              `^lowered_pmap`, `^lowered_w`] o2_inliner_output_reachable_wf)) >>
     impl_tac >- (asm_rewrite_tac[] >> simp[]) >> simp[]) >>
  `inlined_dallocas_fit vs u4.cu_context /\
   mem_inv (\ctx fn inst s.
     s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
     inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s) u4.cu_context vs` by
    (qpat_assum `mem_inv (\ctx fn inst s. o1SafeUpto$gas_cut _ _ _ ==> _) _ _`
       (fn th => rpt (pop_assum (K ALL_TAC)) >> mp_tac th) >>
     simp[unitMemInvTheory.mem_inv_raw_reachable, inlined_dallocas_fit_def,
          o1SafeUptoTheory.gas_cut_whole] >> metis_tac[]) >>
  drule_all_then assume_tac o2_walk_inline_stage_inv_remainder >>
  qspecl_then [`u4`,`fcg`,`D`,`vs`] mp_tac
    (REWRITE_RULE [GSYM inliner_stage_inv_at_f_def]
       functionInlinerOutputPruneTheory.o2_inliner_stage_inv_prune_F) >>
  impl_tac >- asm_rewrite_tac[] >> fs[inliner_stage_inv_at_def]
QED

(* The premises of the caller that speak of the lowering and the run state.  Its
   room premise speaks of pre and is asked at u4 below. *)
val lowering_side =
  filter (not o mentions ["pre","supply","fcg","walk","threshold"])
    (strip_conj (#1 (premises_and_conclusion o2_walk_src_inv_from_lowering)))

val room_at_u4 =
  subst [``pre:compilation_unit`` |-> ``u4:compilation_unit``]
    (valOf (List.find TypeBase.is_case
       (strip_conj (#1 (premises_and_conclusion o2_walk_src_inv_from_lowering)))))

val (pair_text_premises, pair_facts) =
  premises_and_conclusion o2_pair_facts_from_pair_texts

(* The general suppliers: o2_pair_facts_from_pair_texts at the lowered maps,
   o2_pre_walk_stage_code_scoped, o2_pre_walk_stage_inputs at the whole run,
   o2_pre_inline_input_memory,
   o2_pre_inline_restore_geometry and o2_pre_inline_defs_reach_uses. *)
Theorem o2_pair_and_stage_facts_from_general_texts:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold D vs
   u1 s1 u2 s2 u3 s3 u4 s4.
    ^(list_mk_conj (op_mk_set aconv
        (lowering_side @
         strip_conj ``
           run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
             unit (init_ir_supply unit) = SOME (u1,s1) /\ ^stage_runs`` @
         [room_at_u4] @
         strip_conj (at_lowered_maps pair_text_premises)))) ==>
    ^(at_lowered_maps pair_facts) /\ ^stage_facts
Proof
  cheat
QED

val (first_path_premises, first_path_conclusion) =
  premises_and_conclusion o2_walk_src_inv_from_lowering_context_eq

(* The first path: o2_pair_facts_from_context_eq, and the forms over facts of
   the code, geometry and definition texts by their suppliers from the
   equation.  o2_pre_walk_stage_inputs is the general text.  The last premise
   has its supplier, o2_inline_input_shape, on another head; it goes when the
   heads are joined. *)
Theorem o2_walk_src_inv_from_lowering_context_eq_stages:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^first_path_premises /\ inliner_shape_ok_at ShapeO2 u1.cu_context ==>
    ^first_path_conclusion
Proof
  cheat
QED
