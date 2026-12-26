(*
 * A step fact beside the row.  STATED, NOT PROVED: every Theorem
 * here ends in `cheat`.
 *
 * `fact pass fn fn'` speaks of a step's pass, its input and its output
 * function.  The row contract takes it as one more hypothesis; the schedule
 * theorems take a runner whose successful step is the ordinary step and gives
 * the fact, and return the fact at every step of the chain.  fn_pass_step, the
 * chains, the partial schedules, ctx_pass_stage and walk_view_at keep their
 * text.  At the fact that always holds and the ordinary runner the theorems
 * are the landed ones.
 *)
Theory o2StepFactSchedule
Ancestors
  copyPhiVarOrigin firstRepeatAlgebraicRows firstRepeatNonassignOutputs firstRepeatSteps fnScheduleReplaceProps lowerDloadPtrStatic mem2varCorrectness mem2varProofs o1ContractMakeSsaPtrOk o1MakeSsaCfg o1ScheduleDecompHelpers o2RowMem2Var o2ScfgDjumpSccpRow[qualified] o2WalkAlgebraicContracts[qualified] o2WalkCert o2WalkCertIntro o2WalkCfgContracts[qualified] o2WalkCleanupContracts[qualified] o2WalkDseContracts[qualified] o2WalkLoadElimContracts[qualified] o2WalkLowerDloadContracts[qualified] o2WalkPhiSccpContracts[qualified] o2WalkReachable o2WalkRetpcFrame o2WalkRewriteContracts[qualified] o2WalkTailContracts[qualified] rtaSupplyProofs[qualified] stackPlanTypes unitLabelMapIdentity venomFnScheduleRunnerProps
  o2IdleFwdTexts mem2varDefs o2ScheduleDecomp o2ScheduleDataStages
  o2ScheduleLabelHistory o2ScheduleRelabel o1PartialSchedule
  o1FnScheduleDecomp o1FnScheduleDecompHelpers fnScheduleRowContract
  o1PassContract o2PassContract o2PassDataRefs o2DataLabelRefs o2DataLayout
  o2FnRowCheck o2UnitShapeDefs unitShapeDefs fnScheduleContextShape
  venomFnScheduleRunner venomPipelineRunner venomPassDispatcher
  venomPassSchedule venomCompilerWf venomCompilerTypes venomWf venomInst
  irSupply list rich_list

(* ===== The step row ===== *)

(* The step of pass from g to g' with the relabel list r: the row of
   fn_chain_data_relabels_def, and both of its supplies are ok. *)
fun step_row rpolicy pass observed g g' r = ``
  ?sj out resolved.
    fn_pass_step ^rpolicy ^pass ^observed sj ^g out /\
    ir_supply_inst_ok sj /\ ir_supply_inst_ok out.fpo_supply /\
    out.fpo_function = ^g' /\
    resolve_label_map out.fpo_label_map = SOME resolved /\
    ^r = resolved ++ out.fpo_data_relabels /\
    EVERY (\e. MEM (FST e) (fn_labels ^g) /\
               (MEM (SND e) (fn_labels ^g) \/ MEM (SND e) (fn_labels ^g'))) ^r``;

(* The row at every step of a chain. *)
fun step_rows rpolicy fs obs rs = ``
  !j. j < LENGTH passes ==>
    ^(step_row rpolicy ``EL j passes : configured_fn_pass`` ``EL j ^obs``
        ``EL j ^fs`` ``EL (SUC j) ^fs`` ``EL j ^rs``)``;

val rp_tm = ``rp:resolved_compiler_policy``;
val rpolicy_tm = ``rpolicy:resolved_compiler_policy``;
val fs_tm = ``fs:ir_function list``;
val obs_tm = ``obs:compilation_unit list``;
val rs_tm = ``rs:(string # string) list list``;

(* The rows of the chain at i, its relabel lists in traces. *)
fun chain_step_rows rpolicy chains traces =
  step_rows rpolicy
    ``FST (EL i ^chains) : ir_function list``
    ``SND (EL i ^chains) : compilation_unit list``
    ``EL i ^traces : (string # string) list list``;

val chains_tm = ``chains:(ir_function list # compilation_unit list) list``;
val chains_tm' = ``chains':(ir_function list # compilation_unit list) list``;
val traces_tm = ``traces:(string # string) list list list``;
val traces_tm' = ``traces':(string # string) list list list``;

(* ===== The contract with a step fact, and the runners that give it ===== *)

Definition step_runner_gives_def:
  step_runner_gives fact runner rpolicy <=>
    !pass observed s fn out.
      runner rpolicy pass observed s fn = SOME out ==>
      execute_configured_fn_pass rpolicy pass observed s fn = SOME out /\
      fact pass fn out.fpo_function
End

(* The fact at every step of the chains of the functions named in done. *)
Definition chains_give_def:
  chains_give fact passes ctx done chains <=>
    !i k.
      i < LENGTH chains /\ MEM (EL i ctx.ctx_functions).fn_name done /\
      k < LENGTH passes ==>
      fact (EL k passes) (EL k (FST (EL i chains)))
        (EL (SUC k) (FST (EL i chains)))
End

Definition rows_step_contract_if_def:
  rows_step_contract_if fact shape R k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      fact pass fn out.fpo_function /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s /\
      EVERY (\g. ?j. R j g) observed.cu_context.ctx_functions /\
      R k fn ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      R (SUC k) out.fpo_function
End

Definition rows_step_contracts_from_if_def:
  (rows_step_contracts_from_if fact shape R rpolicy k [] <=> T) /\
  (rows_step_contracts_from_if fact shape R rpolicy k (pass::passes) <=>
     rows_step_contract_if fact shape R k rpolicy pass /\
     rows_step_contracts_from_if fact shape R rpolicy (SUC k) passes)
End

(* The landed contracts are the instances at the fact that always holds. *)
Theorem step_contracts_if_trivial:
  rows_step_contract_if (\pass fn fn'. T) = rows_step_contract_with_shape /\
  rows_step_contracts_from_if (\pass fn fn'. T) =
    rows_step_contracts_from_with_shape
Proof
  `rows_step_contract_if (\pass fn fn'. T) = rows_step_contract_with_shape` by
    simp[FUN_EQ_THM, rows_step_contract_if_def, rows_step_contract_with_shape_def] >>
  simp[FUN_EQ_THM] >> qx_genl_tac [`sh`,`rows`,`rp`,`k`,`passes`] >>
  qid_spec_tac `k` >> Induct_on `passes` >>
  simp[rows_step_contracts_from_if_def, rows_step_contracts_from_with_shape_def]
QED

Theorem step_runner_gives_ordinary:
  !rpolicy.
    step_runner_gives (\pass fn fn'. T) execute_configured_fn_pass rpolicy
Proof
  simp[step_runner_gives_def]
QED

(* The contracts already proved serve any fact. *)
Theorem rows_step_contract_if_of_ordinary:
  !fact shape R k rpolicy pass.
    rows_step_contract_with_shape shape R k rpolicy pass ==>
    rows_step_contract_if fact shape R k rpolicy pass
Proof
  simp[rows_step_contract_if_def, rows_step_contract_with_shape_def] >> metis_tac[]
QED

(* ===== The schedule theorems with a step fact ===== *)

(* Each is the landed theorem of its name without `_if`, with the fact. *)

Theorem run_configured_fn_pass_fold_cons_step_if:
  step_runner_gives fact runner rpolicy /\
  run_configured_fn_pass_fold runner rpolicy
    (pass::passes) unit s fn labels data_relabels = SOME result /\
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
       MAP (\f. if f.fn_name = fn.fn_name then fn else f)
         unit.cu_context.ctx_functions) ==>
  ?observed out resolved.
    fn_pass_step rpolicy pass observed s fn out /\
    fact pass fn out.fpo_function /\
    resolve_label_map out.fpo_label_map = SOME resolved /\
    observed = (unit with cu_context := unit.cu_context with ctx_functions :=
      MAP (\f. if f.fn_name = fn.fn_name then fn else f)
        unit.cu_context.ctx_functions) /\
    ir_supply_covers_unit out.fpo_supply
      (unit with cu_context := unit.cu_context with ctx_functions :=
         MAP (\f. if f.fn_name = fn.fn_name then out.fpo_function else f)
           unit.cu_context.ctx_functions) /\
    run_configured_fn_pass_fold runner rpolicy passes
      unit out.fpo_supply out.fpo_function (labels ++ out.fpo_label_map)
      (data_relabels ++ resolved ++ out.fpo_data_relabels) =
      SOME result
Proof
  simp[Once run_configured_fn_pass_fold_def, AllCaseEqs(), step_runner_gives_def] >>
  strip_tac >> rename1 `runner rpolicy pass observed s fn = SOME out` >>
  rename1 `resolve_label_map out.fpo_label_map = SOME resolved` >>
  drule unit_with_current_fn_lookup >> strip_tac >>
  drule unit_with_current_fn_MAP >> strip_tac >>
  qpat_assum `!p u z g o'. _` (drule_then strip_assume_tac) >>
  qexistsl_tac [`out`, `resolved`] >> gvs[fn_pass_step_def] >>
  irule covers_unit_replace >> simp[] >> qexists_tac `fn` >> simp[]
QED

Theorem observed_step_contract_at_shape_if:
  rows_step_contract_if fact shape R k rpolicy pass /\
  fn_pass_step rpolicy pass observed s fn out /\
  fact pass fn out.fpo_function /\
  observed = unit_with_fns unit
               (replace_fn fn.fn_name fn unit.cu_context.ctx_functions) /\
  o1_ctx_shape_at shape unit.cu_context /\
  o1_fn_shape_at shape unit.cu_context fn /\
  (!h id. MEM h unit.cu_context.ctx_functions /\ h.fn_name <> fn.fn_name /\
     MEM id (fn_ir_inst_ids fn) ==> ~MEM id (fn_ir_inst_ids h)) /\
  EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
  ir_supply_inst_ok s /\ R k fn ==>
  o1_ctx_shape_at shape observed.cu_context /\
  o1_fn_shape_at shape unit.cu_context out.fpo_function /\
  fresh_names_ok s fn out.fpo_function /\
  label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
  ir_supply_inst_ok out.fpo_supply /\ R (SUC k) out.fpo_function /\
  o1_ctx_shape_at shape
    (unit_with_fns unit
       (replace_fn fn.fn_name out.fpo_function
          unit.cu_context.ctx_functions)).cu_context
Proof
  strip_tac >>
  `o1_ctx_shape_at shape observed.cu_context` by
    (gvs[unit_with_fns_def] >> irule o1_ctx_shape_at_replace >> simp[]) >>
  `ctx_fn_names observed.cu_context = ctx_fn_names unit.cu_context /\
   observed.cu_context.ctx_entry = unit.cu_context.ctx_entry` by
    gvs[unit_with_fns_def, replace_fn_def, ctx_fn_names_MAP_replace] >>
  `EVERY (\g. ?j. R j g) observed.cu_context.ctx_functions` by
    (gvs[unit_with_fns_def, replace_fn_def, EVERY_MEM] >> rpt strip_tac >>
     drule MEM_MAP_replace_fn >> strip_tac >> metis_tac[]) >>
  qpat_x_assum `rows_step_contract_if _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [rows_step_contract_if_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `o1_fn_shape_at shape unit.cu_context out.fpo_function` by
    metis_tac[o1_fn_shape_at_ctx_eq] >>
  simp[unit_with_fns_def] >> irule o1_ctx_shape_at_replace >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  simp[] >> drule fresh_inst_ids_separate >>
  disch_then (qspec_then `unit` mp_tac) >>
  fs[fn_pass_step_def, unit_with_fns_def, replace_fn_def] >> metis_tac[]
QED

Theorem fold_prepend_label_history[local]:
  fn_pass_step rp pass observed s fn out /\ o1_fn_shape_at shape ctx fn /\
  fresh_names_ok s fn out.fpo_function /\
  label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
  label_map_dead out.fpo_supply out.fpo_function final tail_map /\
  MEM final tail /\ list_subset s.irs_used_labels sf.irs_used_labels /\
  (!g l. MEM g tail /\ MEM l (fn_labels g) ==>
     (MEM l (fn_labels out.fpo_function) \/ ~MEM l out.fpo_supply.irs_used_labels) /\
     MEM l sf.irs_used_labels) ==>
  label_map_dead s fn final (out.fpo_label_map ++ tail_map) /\
  (!g l. MEM g (fn::tail) /\ MEM l (fn_labels g) ==>
     (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\ MEM l sf.irs_used_labels)
Proof
  strip_tac >>
  `MEM fn observed.cu_context.ctx_functions` by
    (fs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
  `!l. MEM l (fn_labels fn) ==>
       MEM l s.irs_used_labels /\ MEM l out.fpo_supply.irs_used_labels` by
    (fs[fn_pass_step_def] >> metis_tac[unit_supply_member_label]) >>
  `out.fpo_function.fn_name = fn.fn_name /\
   list_subset s.irs_used_labels out.fpo_supply.irs_used_labels` by
    fs[fn_pass_step_def, ir_supply_extends_def] >>
  fs[label_map_dead_def, label_map_sources_ok_def, fresh_names_ok_def,
     list_subset_def, EVERY_MEM, EVERY_APPEND] >> rpt conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!e. MEM e out.fpo_label_map ==> _` (drule_then strip_assume_tac) >>
      simp[] >> conj_tac >- metis_tac[o1_fn_shape_at_labels_not_reserved] >> metis_tac[])
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!e. MEM e tail_map ==> _` (drule_then strip_assume_tac) >>
      simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem fold_prepend_id_history[local]:
  fresh_names_ok s fn mid /\ list_subset s.irs_used_inst_ids sm.irs_used_inst_ids /\
  list_subset sm.irs_used_inst_ids sf.irs_used_inst_ids /\
  (!id. MEM id (fn_ir_inst_ids fn) ==> MEM id s.irs_used_inst_ids) /\
  (!g id. MEM g tail /\ MEM id (fn_ir_inst_ids g) ==>
     MEM id (fn_ir_inst_ids mid) \/ ~MEM id sm.irs_used_inst_ids) /\
  (!g id. MEM g tail /\ MEM id (fn_ir_inst_ids g) ==> MEM id sf.irs_used_inst_ids) ==>
  list_subset s.irs_used_inst_ids sf.irs_used_inst_ids /\
  (!g id. MEM g (fn::tail) /\ MEM id (fn_ir_inst_ids g) ==>
     MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids) /\
  (!g id. MEM g (fn::tail) /\ MEM id (fn_ir_inst_ids g) ==> MEM id sf.irs_used_inst_ids)
Proof
  simp[fresh_names_ok_def, list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fold_prepend_indices[local]:
  fn_chain rp passes out.fpo_supply tail os /\ HD tail = out.fpo_function /\
  fn_pass_step rp pass observed s fn out /\ ir_supply_inst_ok s /\
  fact pass fn out.fpo_function /\
  resolve_label_map out.fpo_label_map = SOME resolved /\
  observed = unit_with_fns unit (replace_fn fn.fn_name fn unit.cu_context.ctx_functions) /\
  out.fpo_function.fn_name = fn.fn_name /\ R k fn /\
  (!j. j < LENGTH passes ==> fact (EL j passes) (EL j tail) (EL (SUC j) tail)) /\
  (!j. j < LENGTH passes ==> ?sj step rel.
     fn_pass_step rp (EL j passes) (EL j os) sj (EL j tail) step /\ ir_supply_inst_ok sj /\
     step.fpo_function = EL (SUC j) tail /\ resolve_label_map step.fpo_label_map = SOME rel /\
     EL j rs = rel ++ step.fpo_data_relabels) /\
  (!j. j < LENGTH os ==> EL j os = unit_with_fns unit
     (replace_fn out.fpo_function.fn_name (EL j tail) unit.cu_context.ctx_functions)) /\
  (!j. j < LENGTH tail ==> R (SUC k + j) (EL j tail)) ==>
  fn_chain rp (pass::passes) s (fn::tail) (observed::os) /\
  (!j. j < LENGTH (pass::passes) ==>
     fact (EL j (pass::passes)) (EL j (fn::tail)) (EL (SUC j) (fn::tail))) /\
  (!j. j < LENGTH (pass::passes) ==> ?sj step rel.
     fn_pass_step rp (EL j (pass::passes)) (EL j (observed::os)) sj (EL j (fn::tail)) step /\
     ir_supply_inst_ok sj /\
     step.fpo_function = EL (SUC j) (fn::tail) /\ resolve_label_map step.fpo_label_map = SOME rel /\
     EL j ((resolved ++ out.fpo_data_relabels)::rs) = rel ++ step.fpo_data_relabels) /\
  (!j. j < LENGTH (observed::os) ==> EL j (observed::os) = unit_with_fns unit
     (replace_fn fn.fn_name (EL j (fn::tail)) unit.cu_context.ctx_functions)) /\
  (!j. j < LENGTH (fn::tail) ==> R (k + j) (EL j (fn::tail)))
Proof
  strip_tac >> Cases_on `tail` >- (drule fn_chain_length >> simp[]) >> gvs[] >>
  conj_tac >- (simp[fn_chain_def] >> metis_tac[]) >>
  rpt conj_tac
  >- (Cases >> simp[])
  >- (Cases >> simp[] >> metis_tac[])
  >- (Cases >> simp[]) >>
  Cases >> simp[arithmeticTheory.ADD_CLAUSES] >> (metis_tac [arithmeticTheory.ADD, arithmeticTheory.ADD_COMM])
QED

Theorem fold_chain_entry_history[local]:
  !passes k s fn label_map rels fn' label_map' rels' s'.
    step_runner_gives fact runner rpolicy /\
    rows_step_contracts_from_if fact shape R rpolicy k passes /\ R k fn /\
    EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
    run_configured_fn_pass_fold runner rpolicy passes
      unit s fn label_map rels = SOME (fn', label_map', rels', s') /\
    o1_ctx_shape_at shape unit.cu_context /\
    MEM fn.fn_name (ctx_fn_names unit.cu_context) /\
    o1_fn_shape_at shape unit.cu_context fn /\
    (!h id. MEM h unit.cu_context.ctx_functions /\ h.fn_name <> fn.fn_name /\
       MEM id (fn_ir_inst_ids fn) ==> ~MEM id (fn_ir_inst_ids h)) /\
    ir_supply_covers_unit s
      (unit_with_fns unit (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)) /\
    ir_supply_inst_ok s ==>
    ?fs obs new rs.
      fn_chain rpolicy passes s fs obs /\ HD fs = fn /\ LAST fs = fn' /\
      (!j. j < LENGTH passes ==> fact (EL j passes) (EL j fs) (EL (SUC j) fs)) /\
      label_map' = label_map ++ new /\
      rels' = rels ++ FLAT rs /\ LENGTH rs = LENGTH passes /\
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\ ir_supply_inst_ok sj /\
           out.fpo_function = EL (SUC j) fs /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL j rs = resolved ++ out.fpo_data_relabels) /\
      (!j. j < LENGTH obs ==> EL j obs = unit_with_fns unit
         (replace_fn fn.fn_name (EL j fs) unit.cu_context.ctx_functions)) /\
      EVERY (o1_fn_shape_at shape unit.cu_context) fs /\
      (!j. j < LENGTH fs ==> R (k + j) (EL j fs)) /\
      EVERY (\u. o1_ctx_shape_at shape u.cu_context) obs /\
      list_subset s.irs_used_inst_ids s'.irs_used_inst_ids /\
      (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
        MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids) /\
      (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==> MEM id s'.irs_used_inst_ids) /\
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
        (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\ MEM l s'.irs_used_labels) /\
      label_map_dead s fn fn' new /\ ir_supply_inst_ok s'
Proof
  Induct
  >- (qx_genl_tac [`k`,`s`,`fn`,`label_map`,`rels`,`fn'`,`label_map'`,`rels'`,`s'`] >>
      simp[run_configured_fn_pass_fold_def] >> strip_tac >> gvs[] >>
      rename1 `R k fn` >>
      `MEM fn (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)` by
        (fs[ctx_fn_names_def, MEM_MAP, replace_fn_def] >> metis_tac[]) >>
      `!l. MEM l (fn_labels fn) ==> MEM l s.irs_used_labels` by
        (qx_gen_tac `l` >> strip_tac >> irule unit_supply_member_label >>
         qexistsl_tac [`fn`,`unit_with_fns unit (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)`] >>
         fs[unit_with_fns_def]) >>
      `!id. MEM id (fn_ir_inst_ids fn) ==> MEM id s.irs_used_inst_ids` by
        (fs[unit_with_fns_def, replace_fn_def] >> metis_tac[covers_unit_replacement_inst_ids]) >>
      qexistsl_tac [`[fn]`,`[]`] >> simp[fn_chain_def, label_map_dead_def, list_subset_def, EVERY_MEM]) >>
  pop_assum (mk_asm "ih") >>
  qx_genl_tac [`pass`,`k`,`s`,`fn`,`label_map`,`rels`,`fn'`,`label_map'`,`rels'`,`s'`] >>
  pure_rewrite_tac[rows_step_contracts_from_if_def] >> strip_tac >>
  drule_at (Pos (el 2)) run_configured_fn_pass_fold_cons_step_if >>
  disch_then (qspec_then `fact` mp_tac) >> impl_tac >- fs[unit_with_fns_def, replace_fn_def] >>
  disch_then (qx_choosel_then [`observed`,`out`,`resolved`] strip_assume_tac) >>
  `observed = unit_with_fns unit (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)`
    by simp[unit_with_fns_def, replace_fn_def] >>
  drule_all observed_step_contract_at_shape_if >> strip_tac >>
  `out.fpo_function.fn_name = fn.fn_name /\ list_subset s.irs_used_inst_ids out.fpo_supply.irs_used_inst_ids`
    by fs[fn_pass_step_def, ir_supply_extends_def] >>
  `!h id. MEM h unit.cu_context.ctx_functions /\ h.fn_name <> out.fpo_function.fn_name /\
          MEM id (fn_ir_inst_ids out.fpo_function) ==> ~MEM id (fn_ir_inst_ids h)` by
    (drule fresh_inst_ids_separate >> disch_then (qspec_then `unit` mp_tac) >>
     fs[unit_with_fns_def, replace_fn_def] >> metis_tac[]) >>
  asm_x "ih" (drule_at (Pos (el 5))) >> disch_then (qspec_then `SUC k` mp_tac) >>
  impl_tac >- fs[unit_with_fns_def, replace_fn_def] >>
  disch_then (qx_choosel_then [`tail`,`os`,`tail_map`,`tail_rs`] strip_assume_tac) >>
  drule_all fold_prepend_indices >> strip_tac >>
  `tail <> []` by (drule fn_chain_length >> Cases_on `tail` >> simp[]) >>
  `MEM fn' tail` by metis_tac[MEM_LAST_NOT_NIL] >>
  `list_subset s.irs_used_labels s'.irs_used_labels` by
    (qpat_assum `run_configured_fn_pass_fold _ _ (_::_) _ _ _ _ _ = _`
       (mp_tac o MATCH_MP schedule_fold_supply_labels) >> simp[]) >>
  drule_all fold_prepend_label_history >> strip_tac >>
  `!id. MEM id (fn_ir_inst_ids fn) ==> MEM id s.irs_used_inst_ids` by
    (fs[unit_with_fns_def, replace_fn_def] >> metis_tac[covers_unit_replacement_inst_ids]) >>
  drule_all fold_prepend_id_history >> strip_tac >>
  qexistsl_tac [`fn::tail`,`observed::os`,`out.fpo_label_map ++ tail_map`,
               `(resolved ++ out.fpo_data_relabels)::tail_rs`] >>
  simp[LAST_CONS_cond, APPEND_ASSOC] >> fs[APPEND_ASSOC] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem run_configured_fn_pass_fold_chain_at_if:
  !passes k s fn label_map rels fn' label_map' rels' s' s0 fn0.
    step_runner_gives fact runner rpolicy /\
    rows_step_contracts_from_if fact shape R rpolicy k passes /\ R k fn /\
    EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
    run_configured_fn_pass_fold runner rpolicy passes
      unit s fn label_map rels = SOME (fn', label_map', rels', s') /\
    o1_ctx_shape_at shape unit.cu_context /\
    MEM fn.fn_name (ctx_fn_names unit.cu_context) /\
    o1_fn_shape_at shape unit.cu_context fn /\ fn.fn_name = fn0.fn_name /\
    (!h id. MEM h unit.cu_context.ctx_functions /\ h.fn_name <> fn.fn_name /\
       MEM id (fn_ir_inst_ids fn) ==> ~MEM id (fn_ir_inst_ids h)) /\
    ir_supply_covers_unit s
      (unit_with_fns unit (replace_fn fn0.fn_name fn unit.cu_context.ctx_functions)) /\
    (!l. MEM l (fn_labels fn) ==>
         MEM l (fn_labels fn0) \/ ~MEM l s0.irs_used_labels) /\
    list_subset s0.irs_used_labels s.irs_used_labels /\
    ir_supply_inst_ok s
    ==>
    ?fs obs new rs.
      fn_chain rpolicy passes s fs obs /\ HD fs = fn /\ LAST fs = fn' /\
      (!j. j < LENGTH passes ==>
         fact (EL j passes) (EL j fs) (EL (SUC j) fs)) /\
      label_map' = label_map ++ new /\
      rels' = rels ++ FLAT rs /\ LENGTH rs = LENGTH passes /\
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
           out.fpo_function = EL (SUC j) fs /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL j rs = resolved ++ out.fpo_data_relabels) /\
      (!j. j < LENGTH obs ==>
           EL j obs = unit_with_fns unit
             (replace_fn fn.fn_name (EL j fs) unit.cu_context.ctx_functions)) /\
      EVERY (o1_fn_shape_at shape unit.cu_context) fs /\
      (!j. j < LENGTH fs ==> R (k + j) (EL j fs)) /\
      EVERY (\u. o1_ctx_shape_at shape u.cu_context) obs /\
      list_subset s.irs_used_inst_ids s'.irs_used_inst_ids /\
      (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
        MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids) /\
      (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
        MEM id s'.irs_used_inst_ids) /\
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
        (MEM l (fn_labels fn0) \/ ~MEM l s0.irs_used_labels) /\
        MEM l s'.irs_used_labels) /\
      label_map_dead s0 fn0 fn' new /\
      ir_supply_inst_ok s'
Proof
  qx_genl_tac [`passes`,`k`,`s`,`fn`,`label_map`,`rels`,`fn'`,
               `label_map'`,`rels'`,`s'`,`s0`,`fn0`] >> strip_tac >>
  `ir_supply_covers_unit s
     (unit_with_fns unit (replace_fn fn.fn_name fn unit.cu_context.ctx_functions))` by fs[] >>
  drule_all fold_chain_entry_history >>
  disch_then (qx_choosel_then [`fs`,`obs`,`new`,`rs`] strip_assume_tac) >>
  qexistsl_tac [`fs`,`obs`,`new`,`rs`] >> simp[] >>
  conj_tac
  >- (qpat_x_assum `!g l. MEM g fs /\ _ ==> _` mp_tac >>
      rpt (qpat_x_assum `run_configured_fn_pass_fold _ _ _ _ _ _ _ _ = _` kall_tac) >>
      fs[list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  fs[label_map_dead_def, list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem prefix_operands_in_replacement[local]:
  unit_data_refs_ok unit /\
  (!src. MEM src unit.cu_context.ctx_functions ==>
    !g. g = (if src.fn_name = name then dst else src) ==>
    (!inst l. MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
      l = "code_end" \/ ?inst0. MEM inst0 (fn_insts src) /\ MEM (Label l) (inst_value_operands inst0)) /\
    (!inst sel ops l. MEM inst (fn_insts g) /\ inst.inst_opcode = DJMP /\
      inst.inst_operands = sel::ops /\ MEM (Label l) ops ==>
      ?inst0 sel0 ops0 l0. MEM inst0 (fn_insts src) /\ inst0.inst_opcode = DJMP /\
        inst0.inst_operands = sel0::ops0 /\ MEM (Label l0) ops0 /\ l = relabel_label rels l0)) ==>
  (!g inst l. MEM g (replace_fn name dst unit.cu_context.ctx_functions) /\
    MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
    l = "code_end" \/ MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment)) /\
  (!l. ctx_djmp_listed (unit.cu_context with ctx_functions :=
                         replace_fn name dst unit.cu_context.ctx_functions) l ==>
    ?l0. ctx_djmp_listed unit.cu_context l0 /\ l = relabel_label rels l0)
Proof
  simp[ctx_djmp_listed_def, replace_fn_def, MEM_MAP] >> strip_tac >> conj_tac
  >- (qx_gen_tac `g` >> rpt gen_tac >> disch_then (CONJUNCTS_THEN2
        (qx_choose_then `src` strip_assume_tac) strip_assume_tac) >>
      qpat_x_assum `g = if _ then _ else _` SUBST_ALL_TAC >>
  qpat_x_assum `!src. MEM src unit.cu_context.ctx_functions ==> _` (drule_then strip_assume_tac) >>
      qpat_x_assum `!inst l. _ ==> _` (drule_all_then
        (DISJ_CASES_THEN2 assume_tac (qx_choose_then `origin` strip_assume_tac))) >> simp[] >>
      fs[unit_data_refs_ok_def] >> metis_tac[]) >>
  gen_tac >> disch_then (qx_choosel_then [`g`,`inst`,`sel`,`ops`]
    (CONJUNCTS_THEN2 (qx_choose_then `src` strip_assume_tac) strip_assume_tac)) >>
  qpat_x_assum `g = if _ then _ else _` SUBST_ALL_TAC >>
  qpat_x_assum `!src. MEM src unit.cu_context.ctx_functions ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `!inst sel ops l. _ ==> _`
    (drule_all_then (qx_choosel_then [`origin`,`sel0`,`ops0`,`l0`] strip_assume_tac)) >>
  qexistsl_tac [`l0`] >> simp[] >> qexistsl_tac [`src`,`origin`,`sel0`,`ops0`] >> simp[]
QED

Theorem dead_map_keeps_replaced_context[local]:
  o1_ctx_shape_at shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s unit /\
  lookup_unique_function fn.fn_name unit.cu_context.ctx_functions = SOME fn /\
  o1_fn_shape_at shape unit.cu_context dst /\ dst.fn_name = fn.fn_name /\
  label_map_dead s fn dst labels /\
  (shape = ShapeO2 ==> unit_data_refs_ok unit /\
     !g inst l. MEM g (replace_fn fn.fn_name dst unit.cu_context.ctx_functions) /\
       MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
       l = "code_end" \/ MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment)) /\
  apply_unit_label_map labels
    (unit_with_fns unit (replace_fn fn.fn_name dst unit.cu_context.ctx_functions)) = SOME mapped ==>
  mapped.cu_context = unit.cu_context with ctx_functions :=
    replace_fn fn.fn_name dst unit.cu_context.ctx_functions
Proof
  strip_tac >> fs[unit_with_fns_def] >> drule apply_unit_label_map_context >> simp[] >>
  impl_tac >- (map_every qx_gen_tac [`g`,`inst`,`l`] >> strip_tac >>
    qpat_x_assum `label_map_dead _ _ _ _` (strip_assume_tac o REWRITE_RULE [label_map_dead_def]) >>
    `~MEM l (MAP FST labels) \/ shape = ShapeO2 /\ fn_data_label_operand inst l` by
      (fs[replace_fn_def] >> drule_all dead_sources_replacement_labels_at >> simp[]) >>
    gvs[] >>
    `MEM (Label l) (inst_value_operands inst)` by
      (fs[fn_data_label_operand_def] >> simp[inst_value_operands_def]) >>
    qpat_x_assum `!g inst l. _ ==> _` (drule_all_then strip_assume_tac)
    >- (simp[MEM_MAP] >> fs[EVERY_MEM, reserved_label_def] >> metis_tac[]) >>
    `MEM l (unit_ir_labels unit)` by (fs[MEM_MAP] >> metis_tac[unit_ir_labels_section]) >>
    `MEM l s.irs_used_labels` by fs[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM] >>
    `~MEM l (unit_label_namespace unit)` by (fs[unit_data_refs_ok_def, MEM_MAP] >> metis_tac[]) >>
    drule lookup_unique_function_member >> strip_tac >>
    fs[MEM_MAP, EVERY_MEM, MEM_unit_label_namespace] >> metis_tac[]) >>
  simp[]
QED

Theorem replaced_context_data_refs[local]:
  unit_data_refs_ok unit /\ ir_supply_covers_unit s unit /\
  (!l. MEM l (fn_labels dst) ==> ~reserved_label l /\
     (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels)) /\
  MEM fn unit.cu_context.ctx_functions /\
  next.cu_context.ctx_functions = replace_fn name dst unit.cu_context.ctx_functions /\
  next.cu_data_segment = (apply_unit_data_relabels rels unit).cu_data_segment /\
  (!l. ctx_djmp_listed next.cu_context l ==>
    ?l0. ctx_djmp_listed unit.cu_context l0 /\ l = relabel_label rels l0) /\
  (!g inst l. MEM g next.cu_context.ctx_functions /\ MEM inst (fn_insts g) /\
     MEM (Label l) (inst_value_operands inst) ==>
     l = "code_end" \/ MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment)) ==>
  unit_data_refs_ok next
Proof
  strip_tac >>
  `MAP (\ds. ds.ds_label) next.cu_data_segment = MAP (\ds. ds.ds_label) unit.cu_data_segment` by
    simp[apply_unit_data_relabels_headers] >>
  `!l. ctx_djmp_listed next.cu_context l ==> MEM l (unit_data_label_refs next)` by
    (qx_gen_tac `l` >> strip_tac >> first_x_assum (drule_then (qx_choose_then `orig` strip_assume_tac)) >>
     `unit_data_label_refs next = MAP (relabel_label rels) (unit_data_label_refs unit)` by
       (pure_rewrite_tac[GSYM apply_unit_data_relabels_refs] >> simp[unit_data_label_refs_def]) >>
     `MEM orig (unit_data_label_refs unit)` by fs[unit_data_refs_ok_def] >>
     qpat_assum `unit_data_label_refs next = _` (pure_rewrite_tac o single) >>
     pure_rewrite_tac[MEM_MAP] >> qexists_tac `orig` >> simp[]) >>
  `!l. reserved_label l /\ ~MEM l (unit_label_namespace unit) \/
       MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment) ==>
       ~MEM l (unit_label_namespace next)` by
    (qx_gen_tac `l` >> strip_tac >>
     spose_not_then (strip_assume_tac o REWRITE_RULE [MEM_unit_label_namespace]) >>
     fs[]
     >- (qpat_x_assum `MEM _ next.cu_context.ctx_functions` mp_tac >> simp[replace_fn_def] >>
         disch_then (strip_assume_tac o MATCH_MP MEM_MAP_replace_fn) >>
         fs[MEM_unit_label_namespace] >> metis_tac[]) >>
     `MEM l s.irs_used_labels` by
       (fs[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM, MEM_MAP] >>
        metis_tac[unit_ir_labels_section]) >>
     `~MEM l (unit_label_namespace unit)` by (fs[unit_data_refs_ok_def, MEM_MAP] >> metis_tac[]) >>
     qpat_x_assum `MEM _ next.cu_context.ctx_functions` mp_tac >> simp[replace_fn_def] >>
     disch_then (strip_assume_tac o MATCH_MP MEM_MAP_replace_fn) >>
     fs[MEM_unit_label_namespace] >> metis_tac[]) >>
  `~MEM "code_end" (unit_label_namespace next) /\ ~MEM "revert" (unit_label_namespace next)` by
    (qpat_x_assum `!l. _ ==> ~MEM l (unit_label_namespace next)`
       (fn th => mp_tac (Q.SPEC `"code_end"` th) >> mp_tac (Q.SPEC `"revert"` th)) >>
     fs[reserved_label_def, unit_data_refs_ok_def]) >>
  `!l. MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment) ==>
       ~MEM l (unit_label_namespace next) /\ l <> "code_end" /\ l <> "revert"` by
    (qx_gen_tac `l` >> strip_tac >> conj_tac >- metis_tac[] >>
     fs[unit_data_refs_ok_def, MEM_MAP] >> metis_tac[]) >>
  pure_rewrite_tac[unit_data_refs_ok_def] >>
  conj_tac >- fs[unit_data_refs_ok_def] >>
  simp[] >> conj_tac
  >- (qx_gen_tac `ds` >> strip_tac >>
      `MEM ds.ds_label (MAP (\d. d.ds_label) next.cu_data_segment)` by
        (simp[MEM_MAP] >> metis_tac[]) >> (bossLib.gvs [])) >>
  map_every qx_gen_tac [`g`,`inst`,`l`] >> strip_tac >> gvs[] >>
  qpat_x_assum `!g inst l. _ ==> _` (drule_all_then strip_assume_tac)
  >- gvs[] >>
  `MEM l (MAP (\ds. ds.ds_label) next.cu_data_segment)` by fs[] >>
  conj_tac >- gvs[] >> fs[MEM_MAP] >> metis_tac[]
QED

Theorem fold_step_slot_operands[local]:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_labels_wf unit /\ unit_data_refs_ok unit /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_covers_unit s unit /\
  MEM fn unit.cu_context.ctx_functions /\ MEM src unit.cu_context.ctx_functions /\
  (!l. MEM l (fn_labels mid) ==> MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\
  fn_pass_step rp pass observed sm mid out /\ o1_ctx_shape_at ShapeO2 observed.cu_context /\
  ir_supply_inst_ok sm /\
  resolve_label_map out.fpo_label_map = SOME resolved /\ pass_data_refs_ok rp pass /\
  rel = resolved ++ out.fpo_data_relabels /\
  a = (if src.fn_name = fn.fn_name then mid else src) /\
  b = (if src.fn_name = fn.fn_name then out.fpo_function else src) ==>
  (!inst l. MEM inst (fn_insts b) /\ MEM (Label l) (inst_value_operands inst) ==>
    l = "code_end" \/ ?inst0. MEM inst0 (fn_insts a) /\ MEM (Label l) (inst_value_operands inst0)) /\
  (!inst sel ops l. MEM inst (fn_insts b) /\ inst.inst_opcode = DJMP /\
    inst.inst_operands = sel::ops /\ MEM (Label l) ops ==>
    ?inst0 sel0 ops0 l0. MEM inst0 (fn_insts a) /\ inst0.inst_opcode = DJMP /\
      inst0.inst_operands = sel0::ops0 /\ MEM (Label l0) ops0 /\ l = relabel_label rel l0)
Proof
  strip_tac >>
  qpat_x_assum `pass_data_refs_ok _ _` (mp_tac o REWRITE_RULE [pass_data_refs_ok_def]) >>
  disch_then (drule_all_then strip_assume_tac) >> Cases_on `src.fn_name = fn.fn_name`
  >- (gvs[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  fs[] >> conj_tac >- metis_tac[] >>
  qx_genl_tac [`inst`,`sel`,`ops`,`l`] >> strip_tac >>
  `MEM l (fn_labels src)` by (drule_all o2ScheduleDjmpsTheory.original_djmp_block_label >> simp[]) >>
  `MEM l s.irs_used_labels` by metis_tac[unit_supply_member_label] >>
  `src <> fn` by metis_tac[] >>
  `~MEM l (fn_labels fn)` by (drule_all unit_distinct_function_labels >> simp[]) >>
  `~MEM l (fn_labels mid)` by metis_tac[] >>
  `relabel_label (resolved ++ out.fpo_data_relabels) l = l` by
    (irule relabel_label_avoids_sources >> fs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  qexistsl_tac [`inst`,`sel`,`ops`,`l`] >> simp[]
QED

Theorem fold_slot_prefix_operands[local]:
  fn_chain rp passes s fs obs /\
  lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\ HD fs = fn /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_labels_wf unit /\ unit_data_refs_ok unit /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_covers_unit s unit /\
  EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs /\
  EVERY (pass_data_refs_ok rp) passes /\ LENGTH rs = LENGTH passes /\
  (!g l. MEM g fs /\ MEM l (fn_labels g) ==>
     (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\ MEM l sf.irs_used_labels) /\
  (!j. j < LENGTH passes ==> ?sj out resolved.
     fn_pass_step rp (EL j passes) (EL j obs) sj (EL j fs) out /\ ir_supply_inst_ok sj /\
     out.fpo_function = EL (SUC j) fs /\
     resolve_label_map out.fpo_label_map = SOME resolved /\
     EL j rs = resolved ++ out.fpo_data_relabels) ==>
  LENGTH fs = SUC (LENGTH passes) /\ LENGTH obs = LENGTH passes /\
  (!src. MEM src unit.cu_context.ctx_functions ==>
    !j g. j < LENGTH fs /\ g = (if src.fn_name = name then EL j fs else src) ==>
    (!inst l. MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
      l = "code_end" \/ ?inst0. MEM inst0 (fn_insts src) /\ MEM (Label l) (inst_value_operands inst0)) /\
    (!inst sel ops l. MEM inst (fn_insts g) /\ inst.inst_opcode = DJMP /\
      inst.inst_operands = sel::ops /\ MEM (Label l) ops ==>
      ?inst0 sel0 ops0 l0. MEM inst0 (fn_insts src) /\ inst0.inst_opcode = DJMP /\
        inst0.inst_operands = sel0::ops0 /\ MEM (Label l0) ops0 /\
        l = relabel_label (FLAT (TAKE j rs)) l0))
Proof
  strip_tac >> drule fn_chain_length >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  drule lookup_unique_function_member >> strip_tac >> qx_gen_tac `src` >> strip_tac >> Induct
  >- (`EL 0 fs = HD fs` by (Cases_on `fs` >> simp[]) >>
      `src.fn_name = name ==> src = fn` by metis_tac[lookup_unique_function_unique] >>
      qx_gen_tac `g` >> strip_tac >> `g = src` by (Cases_on `src.fn_name = name` >> fs[]) >>
      gvs[relabel_label_def] >> metis_tac[]) >>
  qx_gen_tac `g` >> strip_tac >> rename1 `SUC j < LENGTH fs` >>
  `j < LENGTH passes /\ j < LENGTH obs /\ j < LENGTH rs /\ j < LENGTH fs` by decide_tac >>
  `o1_ctx_shape_at ShapeO2 (EL j obs).cu_context /\ pass_data_refs_ok rp (EL j passes)` by fs[EVERY_EL] >>
  qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
    (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`sj`,`out`,`resolved`] strip_assume_tac) >>
  `!l. MEM l (fn_labels (EL j fs)) ==> MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels` by
    (gen_tac >> strip_tac >> `MEM (EL j fs) fs` by simp[EL_MEM] >>
     qpat_assum `!h l. MEM h fs /\ _ ==> _` (drule_all_then strip_assume_tac) >> simp[]) >>
  qabbrev_tac `a = if src.fn_name = name then EL j fs else src` >>
  `a = (if src.fn_name = fn.fn_name then EL j fs else src) /\
   g = (if src.fn_name = fn.fn_name then out.fpo_function else src)` by simp[Abbr `a`] >>
  drule_all fold_step_slot_operands >> strip_tac >>
  qpat_x_assum `!g. j < LENGTH fs /\ _ ==> _` (qspec_then `a` mp_tac) >>
  impl_tac >- simp[Abbr `a`] >> strip_tac >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!inst l. MEM inst (fn_insts g) /\ _ ==> _`
        (drule_all_then (DISJ_CASES_THEN2 assume_tac (qx_choose_then `prior` strip_assume_tac))) >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!inst sel ops l. MEM inst (fn_insts g) /\ _ ==> _`
    (drule_all_then (qx_choosel_then [`prior`,`sel1`,`ops1`,`l1`] strip_assume_tac)) >>
  qpat_x_assum `!inst sel ops l. MEM inst (fn_insts a) /\ _ ==> _`
    (drule_all_then (qx_choosel_then [`origin`,`sel0`,`ops0`,`l0`] strip_assume_tac)) >>
  `TAKE (SUC j) rs = TAKE j rs ++ [EL j rs]` by metis_tac[SNOC_EL_TAKE, SNOC_APPEND] >>
  qexistsl_tac [`origin`,`sel0`,`ops0`,`l0`] >> simp[FLAT_APPEND, relabel_label_append]
QED

Theorem guarded_fold_data_provenance[local]:
  fn_chain rp passes s fs obs /\
  lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\ HD fs = fn /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_labels_wf unit /\ unit_data_refs_ok unit /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_covers_unit s unit /\
  EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs /\
  EVERY (pass_data_refs_ok rp) passes /\ LENGTH rs = LENGTH passes /\
  (!g l. MEM g fs /\ MEM l (fn_labels g) ==>
     (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\ MEM l sf.irs_used_labels) /\
  (!j. j < LENGTH passes ==> ?sj out resolved.
     fn_pass_step rp (EL j passes) (EL j obs) sj (EL j fs) out /\ ir_supply_inst_ok sj /\
     ir_supply_inst_ok out.fpo_supply /\
     out.fpo_function = EL (SUC j) fs /\ resolve_label_map out.fpo_label_map = SOME resolved /\
     EL j rs = resolved ++ out.fpo_data_relabels) ==>
  (!g inst l. MEM g (replace_fn name (LAST fs) unit.cu_context.ctx_functions) /\
    MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
    l = "code_end" \/ MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment)) /\
  (!l. ctx_djmp_listed (unit.cu_context with ctx_functions :=
                         replace_fn name (LAST fs) unit.cu_context.ctx_functions) l ==>
    ?l0. ctx_djmp_listed unit.cu_context l0 /\ l = relabel_label (FLAT rs) l0) /\
  (!g inst l. MEM g fs /\ MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
    l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) /\
  (!j inst sel ops l. j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
    inst.inst_opcode = DJMP /\ inst.inst_operands = sel::ops /\ MEM (Label l) ops ==>
    ?inst0 sel0 ops0 l0. MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
      inst0.inst_operands = sel0::ops0 /\ MEM (Label l0) ops0 /\
      l = relabel_label (FLAT (TAKE j rs)) l0) /\
  ^(step_rows rp_tm fs_tm obs_tm rs_tm) /\
  (!j. j < LENGTH passes ==> EVERY (\e. FST e <> name) (EL j rs))
Proof
  strip_tac >>
  `!j. j < LENGTH passes ==> ?sj out resolved.
    fn_pass_step rp (EL j passes) (EL j obs) sj (EL j fs) out /\ ir_supply_inst_ok sj /\
    out.fpo_function = EL (SUC j) fs /\ resolve_label_map out.fpo_label_map = SOME resolved /\
    EL j rs = resolved ++ out.fpo_data_relabels` by
    (qx_gen_tac `j` >> strip_tac >>
     qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
       (drule_then strip_assume_tac) >> metis_tac[]) >>
  drule_all fold_slot_prefix_operands >> strip_tac >>
  qpat_x_assum `!j. _ ==> ?sj out resolved. fn_pass_step _ _ _ _ _ _ /\
    ir_supply_inst_ok sj /\ out.fpo_function = _ /\ _` kall_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `LAST fs = EL (LENGTH rs) fs` by (Cases_on `fs` >> fs[LAST_EL]) >>
  `LENGTH rs < LENGTH fs` by decide_tac >>
  drule prefix_operands_in_replacement >>
  disch_then (qspecl_then [`FLAT rs`,`name`,`LAST fs`] mp_tac) >>
  impl_tac >- (gen_tac >> strip_tac >>
    first_x_assum (drule_then (qspec_then `LENGTH rs` mp_tac)) >> simp[TAKE_LENGTH_ID]) >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qx_gen_tac `g` >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `MEM g fs` (qx_choose_then `j` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      qpat_x_assum `g = EL j fs` SUBST_ALL_TAC >>
      qpat_assum `!src. MEM src unit.cu_context.ctx_functions ==> _`
        (qspec_then `fn` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`j`,`EL j fs`] mp_tac) >> simp[] >> strip_tac >>
      qpat_x_assum `!inst l. MEM inst (fn_insts (EL j fs)) /\ _ ==> _`
        (drule_all_then (DISJ_CASES_THEN2 assume_tac (qx_choose_then `origin` strip_assume_tac))) >>
      fs[unit_data_refs_ok_def] >> metis_tac[]) >>
  conj_tac
  >- (qx_gen_tac `j` >> rpt gen_tac >> strip_tac >>
      qpat_assum `!src. MEM src unit.cu_context.ctx_functions ==> _`
        (qspec_then `fn` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`j`,`EL j fs`] mp_tac) >> simp[] >> strip_tac >>
      qpat_x_assum `!inst sel ops l. MEM inst (fn_insts (EL j fs)) /\ _ ==> _`
        (drule_all_then ACCEPT_TAC)) >>
  conj_tac >> gen_tac >> strip_tac >> rename1 `j < LENGTH passes` >>
  `j < LENGTH fs /\ j < LENGTH obs` by decide_tac >>
  `pass_data_refs_ok rp (EL j passes) /\ o1_ctx_shape_at ShapeO2 (EL j obs).cu_context` by fs[EVERY_EL] >>
  `(EL j fs).fn_name = name` by (drule fn_chain_names >> fs[EVERY_EL]) >>
  qpat_x_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
    (drule_then (qx_choosel_then [`sj`,`out`,`resolved`] strip_assume_tac)) >>
  `MEM (EL j fs) (EL j obs).cu_context.ctx_functions` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member] >>
  `ALL_DISTINCT (fn_labels (EL j fs))` by
    fs[o1_ctx_shape_at_components, EVERY_MEM, o1_fn_shape_at_def, wf_function_def] >>
  `execute_configured_fn_pass rp (EL j passes) (EL j obs) sj (EL j fs) = SOME out` by
    fs[fn_pass_step_def] >>
  qpat_x_assum `pass_data_refs_ok _ _` (mp_tac o REWRITE_RULE [pass_data_refs_ok_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `EVERY (\e. MEM (FST e) (fn_labels (EL j fs))) (resolved ++ out.fpo_data_relabels)` by
    fs[EVERY_MEM] >>
  drule_all execute_configured_fn_pass_relabel_endpoints >> strip_tac
  >- (qexistsl_tac [`sj`,`out`,`resolved`] >>
      qpat_assum `out.fpo_function = _` (fn th =>
        qpat_assum `EVERY (\e. MEM (FST e) _ /\ (MEM (SND e) _ \/ MEM (SND e) _)) _`
          (assume_tac o REWRITE_RULE [th])) >> fs[]) >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem run_configured_fn_passes_decomp_at_if:
  step_runner_gives fact runner rpolicy /\
  rows_step_contracts_from_if fact shape R rpolicy 0 passes /\
  EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
  (!fn. lookup_unique_function name unit.cu_context.ctx_functions = SOME fn ==>
        R 0 fn) /\
  run_configured_fn_passes runner rpolicy passes name
    unit s = SOME (unit', s') /\
  o1_ctx_shape_at shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s /\
  (shape = ShapeO2 ==>
     unit_labels_wf unit /\ unit_data_refs_ok unit /\
     EVERY (pass_data_refs_ok rpolicy) passes) ==>
  ?fn fs obs.
    lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\
    fn_chain rpolicy passes s fs obs /\ HD fs = fn /\
    (!j. j < LENGTH passes ==>
       fact (EL j passes) (EL j fs) (EL (SUC j) fs)) /\
    (!k. k < LENGTH obs ==>
         EL k obs = unit_with_fns unit
           (replace_fn name (EL k fs) unit.cu_context.ctx_functions)) /\
    EVERY (o1_fn_shape_at shape unit.cu_context) fs /\
    (!j. j < LENGTH fs ==> R j (EL j fs)) /\
    EVERY (\u. o1_ctx_shape_at shape u.cu_context) obs /\
    list_subset s.irs_used_inst_ids s'.irs_used_inst_ids /\
    (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
      MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids) /\
    (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
      MEM id s'.irs_used_inst_ids) /\
    unit'.cu_context = unit.cu_context with ctx_functions :=
      replace_fn name (LAST fs) unit.cu_context.ctx_functions /\
    unit_labels_wf unit' /\ ir_supply_inst_ok s' /\
    (shape = ShapeO2 ==> ?rs.
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
         (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\
         MEM l s'.irs_used_labels) /\
      LENGTH rs = LENGTH passes /\
      ^(step_rows rpolicy_tm fs_tm obs_tm rs_tm) /\
      (!j. j < LENGTH passes ==> EVERY (\e. FST e <> name) (EL j rs)) /\
      unit'.cu_data_segment =
        (apply_unit_data_relabels (FLAT rs) unit).cu_data_segment /\
      (!f inst l. MEM f fs /\ MEM inst (fn_insts f) /\
         MEM (Label l) (inst_value_operands inst) ==>
         l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) /\
      (!j inst sel ops l.
         j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
         inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
         MEM (Label l) ops ==>
         ?inst0 sel0 ops0 l0.
           MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
           inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
           l = relabel_label (FLAT (TAKE j rs)) l0) /\
      unit_data_refs_ok unit')
Proof
  strip_tac >> drule run_configured_fn_passes_success >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`fn`,`dst`,`labels`,`data_relabels`,`fns`,`mapped`] strip_assume_tac))) >>
  drule lookup_unique_function_member >> strip_tac >>
  `o1_fn_shape_at shape unit.cu_context fn` by fs[o1_ctx_shape_at_components, EVERY_MEM] >>
  `MEM fn.fn_name (ctx_fn_names unit.cu_context)` by
    (simp[ctx_fn_names_def, MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
  `R 0 fn` by metis_tac[] >>
  drule_at (Pos (el 5)) fold_chain_entry_history >>
  disch_then (qspecl_then [`shape`,`fact`,`R`,`0`] mp_tac) >>
  impl_tac >- (simp[replace_fn_unique_id] >> rpt strip_tac >> gvs[unit_with_fns_def] >>
    `ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids unit.cu_context.ctx_functions))` by
      fs[o1_ctx_shape_at_components, ctx_inst_ids_distinct_ir_ids] >>
    metis_tac[distinct_flat_map_members_disjoint]) >>
  disch_then (qx_choosel_then [`fs`,`obs`,`net_map`,`rs`] strip_assume_tac) >>
  rule_assum_tac (REWRITE_RULE [APPEND, arithmeticTheory.ADD_CLAUSES]) >>
  drule replace_unique_function_MAP >> strip_tac >>
  `fs <> []` by (drule fn_chain_length >> Cases_on `fs` >> simp[]) >>
  `MEM dst fs` by (qpat_assum `LAST fs = dst` (pure_rewrite_tac o single o GSYM) >> simp[MEM_LAST_NOT_NIL]) >>
  `o1_fn_shape_at shape unit.cu_context dst` by fs[EVERY_MEM] >>
  `apply_unit_label_map net_map (unit_with_fns unit
     (replace_fn fn.fn_name dst unit.cu_context.ctx_functions)) = SOME mapped` by
    fs[unit_with_fns_def, replace_fn_def] >>
  qexistsl_tac [`fn`,`fs`,`obs`] >> Cases_on `shape = ShapeO2`
  >- (`unit_labels_wf unit /\ unit_data_refs_ok unit /\ EVERY (pass_data_refs_ok rpolicy) passes /\
        o1_ctx_shape_at ShapeO2 unit.cu_context /\ EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs`
        by fs[] >>
      `!j. j < LENGTH passes ==> ?sj out resolved.
         fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
         ir_supply_inst_ok sj /\ ir_supply_inst_ok out.fpo_supply /\
         out.fpo_function = EL (SUC j) fs /\
         resolve_label_map out.fpo_label_map = SOME resolved /\
         EL j rs = resolved ++ out.fpo_data_relabels` by
        (qx_gen_tac `j` >> strip_tac >>
         `j < LENGTH obs /\ SUC j < LENGTH fs` by
           (drule fn_chain_length >> strip_tac >> decide_tac) >>
         `rows_step_contract_if fact ShapeO2 R j rpolicy (EL j passes)` by
           (qsuff_tac `!ps k m. rows_step_contracts_from_if fact ShapeO2 R rpolicy k ps /\
              m < LENGTH ps ==> rows_step_contract_if fact ShapeO2 R (k + m) rpolicy (EL m ps)`
            >- (disch_then (qspecl_then [`passes`,`0`,`j`] mp_tac) >> fs[]) >>
            Induct >> simp[rows_step_contracts_from_if_def] >>
            qx_genl_tac [`pass`,`k`,`m`] >> Cases_on `m` >>
            simp[arithmeticTheory.ADD_CLAUSES] >> strip_tac >>
            qpat_assum `!k m. rows_step_contracts_from_if _ _ _ _ _ _ /\ _ ==> _`
              (qspecl_then [`SUC k`,`n`] (drule_all_then (ACCEPT_TAC o REWRITE_RULE [arithmeticTheory.ADD_CLAUSES])))) >>
         qpat_x_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
           (drule_then (qx_choosel_then [`sj`,`out`,`resolved`] strip_assume_tac)) >>
         `EVERY (\g. ?m. R m g) (EL j obs).cu_context.ctx_functions` by
           (simp[unit_with_fns_def, replace_fn_def, EVERY_MEM] >>
            qx_gen_tac `g` >> strip_tac >> drule MEM_MAP_replace_fn >>
            strip_tac >- (qexists_tac `j` >> simp[]) >> fs[EVERY_MEM]) >>
         qpat_assum `EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs`
           (drule_then assume_tac o BETA_RULE o REWRITE_RULE [EVERY_EL]) >>
         `fact (EL j passes) (EL j fs) out.fpo_function /\ R j (EL j fs)` by
           fs[] >>
         qpat_x_assum `rows_step_contract_if _ _ _ _ _ _`
           (mp_tac o REWRITE_RULE [rows_step_contract_if_def]) >>
         disch_then (drule_all_then strip_assume_tac) >>
         qexistsl_tac [`sj`,`out`,`resolved`] >> simp[]) >>
      drule_all guarded_fold_data_provenance >> strip_tac >>
      `mapped.cu_context = unit.cu_context with ctx_functions :=
         replace_fn name dst unit.cu_context.ctx_functions` by
        (drule_at (Pat `apply_unit_label_map _ _ = _`) dead_map_keeps_replaced_context >>
         disch_then (qspecl_then [`ShapeO2`,`s`] mp_tac) >> simp[] >> metis_tac[]) >>
      `unit'.cu_context = mapped.cu_context /\
       unit'.cu_data_segment = (apply_unit_data_relabels (FLAT rs) unit).cu_data_segment` by
         fs[apply_unit_data_relabels_context, apply_unit_data_relabels_items] >>
      `!l. MEM l (fn_labels dst) ==> ~reserved_label l /\
         (MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels)` by
         (rpt strip_tac >> metis_tac[o1_fn_shape_at_labels_not_reserved]) >>
      `unit_data_refs_ok unit'` by
        (drule_at (Pat `unit'.cu_data_segment = _`) replaced_context_data_refs >>
         disch_then (qspecl_then [`s`,`name`,`fn`,`dst`] mp_tac) >> simp[] >> metis_tac[]) >>
      qpat_x_assum `unit' = _` kall_tac >>
      simp[] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qexists_tac `rs` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_at (Pat `apply_unit_label_map _ (unit_with_fns _ _) = _`) dead_map_keeps_replaced_context >>
  disch_then (qspecl_then [`shape`,`s`] mp_tac) >> simp[apply_unit_data_relabels_context] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem partial_ids_used_update[local]:
  chains_ids_used ctx done chains s /\ LENGTH chains = LENGTH ctx.ctx_functions /\
  ALL_DISTINCT (ctx_fn_names ctx) /\ i < LENGTH chains /\
  (EL i ctx.ctx_functions).fn_name = n /\
  list_subset s.irs_used_inst_ids sf.irs_used_inst_ids /\
  (!g id. MEM g fs /\ MEM id (fn_ir_inst_ids g) ==> MEM id sf.irs_used_inst_ids) ==>
  chains_ids_used ctx (done ++ [n]) (LUPDATE (fs,obs) i chains) sf
Proof
  strip_tac >> rewrite_tac[chains_ids_used_def] >> qx_genl_tac [`j`,`g`,`id`] >> strip_tac >>
  Cases_on `j = i` >- (gvs[EL_LUPDATE] >> metis_tac[]) >>
  `j < LENGTH ctx.ctx_functions` by metis_tac[LENGTH_LUPDATE] >>
  `(EL j ctx.ctx_functions).fn_name <> (EL i ctx.ctx_functions).fn_name` by
    (`((EL j ctx.ctx_functions).fn_name = (EL i ctx.ctx_functions).fn_name) <=> j = i` by
      (irule distinct_fn_name_index >> fs[ctx_fn_names_def]) >> simp[]) >>
  `MEM (EL j ctx.ctx_functions).fn_name done` by
    ((qpat_x_assum `MEM _ (done ++ _)` mp_tac >> simp[] >> (metisTools.METIS_TAC []))) >>
  qpat_x_assum `MEM g _` mp_tac >> simp[EL_LUPDATE] >> strip_tac >>
  qpat_x_assum `chains_ids_used _ _ _ _` mp_tac >>
  simp[chains_ids_used_def] >> disch_then drule_all >> fs[list_subset_def, EVERY_MEM]
QED

Theorem partial_observations_update[local]:
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  (!k fn. R k fn ==> P fn) /\ EVERY (\g. ?j. R j g) current.cu_context.ctx_functions /\
  fn_chain rp passes s fs obs /\ (!j. j < LENGTH fs ==> R j (EL j fs)) /\
  (!j. j < LENGTH obs ==> EL j obs = unit_with_fns current
    (replace_fn n (EL j fs) current.cu_context.ctx_functions)) ==>
  !j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions)
    (SND (EL j (LUPDATE (fs,obs) i chains)))
Proof
  strip_tac >> drule fn_chain_length >> strip_tac >>
  `EVERY P current.cu_context.ctx_functions` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\u. EVERY P u.cu_context.ctx_functions) obs` by
    (simp[Once EVERY_EL] >> qx_gen_tac `k` >> strip_tac >>
     `k < LENGTH fs` by decide_tac >> simp[unit_with_fns_def, replace_fn_def, EVERY_MEM] >>
     qx_gen_tac `g` >> strip_tac >>
     drule fnScheduleReplacePropsTheory.MEM_MAP_replace_fn >> strip_tac
     >- (simp[] >> metis_tac[]) >> fs[EVERY_MEM]) >>
  rpt strip_tac >> simp[EL_LUPDATE] >> IF_CASES_TAC >> simp[]
QED

Theorem partial_data_step_rows[local]:
  fn_chain rp passes s fs obs /\ EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs /\
  EVERY (\g. ?j. R j g) current.cu_context.ctx_functions /\ (!j. j < LENGTH fs ==> R j (EL j fs)) /\
  (!j. j < LENGTH obs ==> EL j obs = unit_with_fns current
    (replace_fn n (EL j fs) current.cu_context.ctx_functions)) ==>
  (!j. j < LENGTH passes ==> o1_ctx_shape_at ShapeO2 (EL j obs).cu_context /\
    EVERY (\g. ?m. R m g) (EL j obs).cu_context.ctx_functions /\ R j (EL j fs))
Proof
  strip_tac >> drule fn_chain_length >> strip_tac >>
  qx_gen_tac `j` >> strip_tac >> conj_tac >- fs[EVERY_EL] >>
  reverse conj_tac >- simp[] >> simp[unit_with_fns_def, replace_fn_def, EVERY_MEM] >>
  qx_gen_tac `g` >> strip_tac >>
  drule fnScheduleReplacePropsTheory.MEM_MAP_replace_fn >> strip_tac
  >- (qexists_tac `j` >> simp[]) >> fs[EVERY_MEM]
QED

Theorem partial_schedule_step_chain_at_if:
  step_runner_gives fact runner rpolicy /\
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_if fact shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  ALL_DISTINCT (done ++ n::todo) /\
  (!name. MEM name (done ++ n::todo) <=> MEM name (ctx_fn_names original.cu_context)) /\
  ALL_DISTINCT (unit_label_namespace current) /\
  (shape = ShapeO2 ==> unit_labels_wf current /\ unit_data_refs_ok current /\
    EVERY (pass_data_refs_ok rpolicy) passes) /\
  chains_ids_used original.cu_context done chains s /\
  run_configured_fn_passes runner rpolicy passes n current s = SOME (next,s') /\
  ir_supply_inst_ok s ==>
  ?i fs obs.
    i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
    HD fs = EL i original.cu_context.ctx_functions /\ fn_chain rpolicy passes s fs obs /\
    (!j. j < LENGTH passes ==>
       fact (EL j passes) (EL j fs) (EL (SUC j) fs)) /\
    partial_schedule_at shape R rpolicy passes original (done ++ n::todo)
      (done ++ [n]) (LUPDATE (fs,obs) i chains) next /\ unit_labels_wf next /\ ir_supply_inst_ok s' /\
    chains_ids_used original.cu_context (done ++ [n]) (LUPDATE (fs,obs) i chains) s' /\
    (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions)
      (SND (EL j (LUPDATE (fs,obs) i chains)))) /\
    (shape = ShapeO2 ==> ?rs.
      unit_data_refs_ok next /\
      LENGTH rs = LENGTH passes /\
      ^(step_rows rpolicy_tm fs_tm obs_tm rs_tm) /\
      (!f inst l. MEM f fs /\ MEM inst (fn_insts f) /\
         MEM (Label l) (inst_value_operands inst) ==>
         l = "code_end" \/ ?ds. MEM ds current.cu_data_segment /\ ds.ds_label = l) /\
      (!j inst sel ops l.
         j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
         inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
         MEM (Label l) ops ==>
         ?inst0 sel0 ops0 l0.
           MEM inst0 (fn_insts (HD fs)) /\ inst0.inst_opcode = DJMP /\
           inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
           l = relabel_label (FLAT (TAKE j rs)) l0) /\
      (!j. j < LENGTH passes ==>
         o1_ctx_shape_at ShapeO2 (EL j obs).cu_context /\
         EVERY (\g. ?m. R m g) (EL j obs).cu_context.ctx_functions /\ R j (EL j fs)) /\
      EVERY (o1_fn_shape_at ShapeO2 current.cu_context) fs /\
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
         (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
         MEM l s'.irs_used_labels) /\
      next.cu_data_segment =
        (apply_unit_data_relabels (FLAT rs) current).cu_data_segment /\
      list_subset s.irs_used_labels s'.irs_used_labels /\
      ir_supply_covers_unit s current)
Proof
  strip_tac >>
  `o1_ctx_shape_at shape current.cu_context /\ LENGTH chains = LENGTH original.cu_context.ctx_functions`
    by fs[partial_schedule_at_def] >>
  drule_all partial_schedule_rows_at >> strip_tac >>
  `ALL_DISTINCT (ctx_fn_names original.cu_context)` by
    (drule partial_schedule_names_at >> strip_tac >>
     fs[o1_ctx_shape_at_components, ctx_wf_def, ctx_distinct_fn_names_def]) >>
  `~MEM n done` by (fs[ALL_DISTINCT_APPEND] >> (metisTools.METIS_TAC [])) >>
  `MEM n (ctx_fn_names original.cu_context)` by metis_tac[MEM_APPEND, MEM] >>
  qpat_x_assum `MEM n (ctx_fn_names _)`
    (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [ctx_fn_names_def, MEM_EL]) >>
  `i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n` by fs[EL_MAP] >>
  qpat_x_assum `n = EL i (MAP _ _)` kall_tac >>
  `lookup_unique_function n current.cu_context.ctx_functions =
     SOME (EL i original.cu_context.ctx_functions)` by
    ((drule partial_schedule_pending_lookup_at >> disch_then (qspec_then `i` mp_tac) >> simp[] >> (metisTools.METIS_TAC []))) >>
  `!fn. lookup_unique_function n current.cu_context.ctx_functions = SOME fn ==> R 0 fn` by fs[EVERY_EL] >>
  drule_all run_configured_fn_passes_decomp_at_if >>
  disch_then (qx_choosel_then [`fn`,`fs`,`obs`] strip_assume_tac) >>
  `fn = EL i original.cu_context.ctx_functions` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn = EL i _` SUBST_ALL_TAC >>
  `ir_supply_covers_unit s current /\ list_subset s.irs_used_labels s'.irs_used_labels` by
    (drule run_configured_fn_passes_success >> strip_tac >>
     drule schedule_fold_supply_labels >> simp[]) >>
  `~MEM (EL i original.cu_context.ctx_functions).fn_name done` by simp[] >>
  drule_all partial_schedule_new_apart_at >> disch_then (qspec_then `obs` assume_tac) >>
  drule_all partial_schedule_extend_at >> strip_tac >>
  drule_all partial_ids_used_update >> disch_then (qspec_then `obs` assume_tac) >>
  qexistsl_tac [`i`,`fs`,`obs`] >> simp[] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qx_gen_tac `j` >> strip_tac >>
    `j < LENGTH chains` by fs[] >>
    drule_all partial_observations_update >> disch_then (qspec_then `i` ACCEPT_TAC)) >>
  strip_tac >> qpat_x_assum `shape = ShapeO2 ==> ?rs. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qx_choose_then `rs` strip_assume_tac) >>
  `EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs` by fs[] >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `current` |-> `current`, `n` |-> `n`] partial_data_step_rows) >>
  impl_tac >- simp[] >> strip_tac >>
  qexists_tac `rs` >> simp[] >> rpt conj_tac >> (bossLib.gvs [])
QED

Theorem fn_chain_label_history_if:
  !passes k s fs obs.
    fn_chain rp passes s fs obs /\
    rows_step_contracts_from_if fact shape R rp k passes /\
    ir_supply_inst_ok s /\
    (!j. j < LENGTH passes ==>
       fact (EL j passes) (EL j fs) (EL (SUC j) fs)) /\
    (!j. j < LENGTH passes ==>
       o1_ctx_shape_at shape (EL j obs).cu_context /\
       EVERY (\g. ?m. R m g) (EL j obs).cu_context.ctx_functions /\
       R (k + j) (EL j fs)) ==>
    (!j l. j < LENGTH fs /\
       MEM l s.irs_used_labels /\ MEM l (fn_labels (EL j fs)) ==>
       MEM l (fn_labels (HD fs))) /\
    (!i j m l. i <= j /\ j <= m /\ m < LENGTH fs /\
       MEM l (fn_labels (EL i fs)) /\ MEM l (fn_labels (EL m fs)) ==>
       MEM l (fn_labels (EL j fs)))
Proof
  Induct
  >- (qx_genl_tac [`k`,`s`,`fs`,`obs`] >> simp[fn_chain_def] >> strip_tac >> gvs[] >>
      qx_genl_tac [`i`,`j`,`m`] >> rpt strip_tac >>
      `i = 0 /\ j = 0 /\ m = 0` by decide_tac >> gvs[]) >>
  pop_assum (mk_asm "ih") >> qx_genl_tac [`pass`,`k`,`s`,`fs`,`obs`] >> strip_tac >>
  gvs[fn_chain_def, rows_step_contracts_from_if_def] >>
  rename1 `fn_pass_step rp pass observed s fn out` >>
  `o1_ctx_shape_at shape observed.cu_context /\
   EVERY (\g. ?m. R m g) observed.cu_context.ctx_functions /\ R k fn` by
    (qpat_x_assum `!j. _ ==> o1_ctx_shape_at _ _ /\ _`
       (qspec_then `0` mp_tac) >> simp[]) >>
  `fact pass fn out.fpo_function` by
    (qpat_x_assum `!j. _ ==> fact _ _ _` (qspec_then `0` mp_tac) >> simp[]) >>
  qpat_x_assum `rows_step_contract_if _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [rows_step_contract_if_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `list_subset s.irs_used_labels out.fpo_supply.irs_used_labels` by
    fs[fn_pass_step_def, ir_supply_extends_def] >>
  `!l. MEM l (fn_labels fn) ==> MEM l out.fpo_supply.irs_used_labels` by
    (qx_gen_tac `l` >> strip_tac >> `MEM l s.irs_used_labels` by
       metis_tac[fn_pass_step_def, lookup_unique_function_member, unit_supply_member_label] >>
     fs[list_subset_def, EVERY_MEM]) >>
  rename1 `fn_chain rp passes out.fpo_supply (out.fpo_function::rest) tail_obs` >>
  asm_x "ih" (qspecl_then [`SUC k`, `out.fpo_supply`, `out.fpo_function::rest`, `tail_obs`] mp_tac) >>
  impl_tac >-
    (simp[] >> conj_tac >> qx_gen_tac `j` >> strip_tac
     >- (qpat_x_assum `!j. _ ==> fact _ _ _` (qspec_then `SUC j` mp_tac) >> simp[]) >>
     qpat_x_assum `!j. _ ==> o1_ctx_shape_at _ _ /\ _`
       (qspec_then `SUC j` mp_tac) >> simp[arithmeticTheory.ADD_CLAUSES]) >>
  strip_tac >> conj_tac
  >- (qx_genl_tac [`j`,`l`] >> Cases_on `j` >> simp[] >>
      strip_tac >> fs[list_subset_def, EVERY_MEM, fresh_names_ok_def] >> metis_tac[]) >>
  qx_genl_tac [`i`,`j`,`m`,`l`] >>
  namedCases_on `j` ["", "j1"] >- (Cases_on `i` >> simp[]) >>
  namedCases_on `m` ["", "m1"] >> simp[] >>
  namedCases_on `i` ["", "i1"] >> simp[] >> strip_tac
  >- (`MEM l (fn_labels out.fpo_function)` by
        (qpat_assum `!j l. j < LENGTH _ /\ _ ==> _`
           (qspecl_then [`m1`, `l`] mp_tac) >> simp[]) >>
      qpat_assum `!i j m l. _ ==> _`
        (qspecl_then [`0`, `j1`, `m1`, `l`] mp_tac) >> simp[]) >>
  qpat_assum `!i j m l. _ ==> _`
    (qspecl_then [`i1`, `j1`, `m1`, `l`] mp_tac) >> simp[]
QED

Theorem partial_schedule_step_witness_at_if:
  step_runner_gives fact runner rpolicy /\
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_if fact shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  ALL_DISTINCT (done ++ n::todo) /\
  (!name. MEM name (done ++ n::todo) <=> MEM name (ctx_fn_names original.cu_context)) /\
  ALL_DISTINCT (unit_label_namespace current) /\
  (shape = ShapeO2 ==> unit_labels_wf current /\ unit_data_refs_ok current /\
    EVERY (pass_data_refs_ok rpolicy) passes) /\
  chains_ids_used original.cu_context done chains s /\
  run_configured_fn_passes runner rpolicy passes n current s = SOME (next,s') /\
  ir_supply_inst_ok s ==>
  ?i fs obs.
    i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
    HD fs = EL i original.cu_context.ctx_functions /\ fn_chain rpolicy passes s fs obs /\
    (!j. j < LENGTH passes ==>
       fact (EL j passes) (EL j fs) (EL (SUC j) fs)) /\
    partial_schedule_at shape R rpolicy passes original (done ++ n::todo)
      (done ++ [n]) (LUPDATE (fs,obs) i chains) next /\ unit_labels_wf next /\ ir_supply_inst_ok s' /\
    chains_ids_used original.cu_context (done ++ [n]) (LUPDATE (fs,obs) i chains) s' /\
    (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions)
      (SND (EL j (LUPDATE (fs,obs) i chains)))) /\
    (shape = ShapeO2 ==> ?rs.
      unit_data_refs_ok next /\
      fn_chain_data_relabels rpolicy passes
        (MAP (\ds. ds.ds_label) current.cu_data_segment) fs obs rs /\
      ^(step_rows rpolicy_tm fs_tm obs_tm rs_tm) /\
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
         (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
         MEM l s'.irs_used_labels) /\
      next.cu_data_segment =
        (apply_unit_data_relabels (FLAT rs) current).cu_data_segment /\
      list_subset s.irs_used_labels s'.irs_used_labels /\
      ir_supply_covers_unit s current)
Proof
  strip_tac >> drule_all partial_schedule_step_chain_at_if >>
  disch_then (qx_choosel_then [`i`,`fs`,`obs`] strip_assume_tac) >>
  qexistsl_tac [`i`,`fs`,`obs`] >> simp[] >> strip_tac >>
  qpat_x_assum `shape = ShapeO2 ==> ?rs. _` mp_tac >> simp[] >>
  disch_then (qx_choose_then `rs` strip_assume_tac) >>
  qexists_tac `rs` >> gvs[fn_chain_data_relabels_def] >>
  rpt conj_tac
  >- (qx_gen_tac `j` >> strip_tac >>
      qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
        (qspec_then `j` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
      rename1 `fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out` >>
      rename1 `resolve_label_map out.fpo_label_map = SOME resolved` >>
      qexistsl_tac [`sj`,`out`,`resolved`] >> simp[])
  >- (simp[MEM_MAP] >> rpt strip_tac >> metis_tac[])
  >- first_assum ACCEPT_TAC
  >- (qspecl_then [`passes`,`0`,`s`,`fs`,`obs`] mp_tac
        (Q.INST [`shape` |-> `ShapeO2`, `rp` |-> `rpolicy`] fn_chain_label_history_if) >>
      simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Theorem partial_schedule_data_suffix_if:
  !todo done chains traces current s final sf order.
  step_runner_gives fact runner rpolicy /\
  rows_step_contracts_from_if fact ShapeO2 R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  EVERY (pass_data_refs_ok rpolicy) passes /\
  order = done ++ todo /\
  partial_schedule_at ShapeO2 R rpolicy passes original order done chains current /\
  partial_schedule_data rpolicy passes original done chains traces current s /\
  (!i. i < LENGTH chains /\
       MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
     ^(chain_step_rows rpolicy_tm chains_tm traces_tm)) /\
  chains_give fact passes original.cu_context done chains /\
  ALL_DISTINCT order /\
  (!name. MEM name order <=> MEM name (ctx_fn_names original.cu_context)) /\
  unit_labels_wf current /\ unit_data_refs_ok current /\ ir_supply_inst_ok s /\
  chains_ids_used original.cu_context done chains s /\
  run_named_fn_schedules runner rpolicy passes todo
    current s = SOME (final,sf) ==>
  ?chains' traces'.
    partial_schedule_at ShapeO2 R rpolicy passes original order order chains' final /\
    partial_schedule_data rpolicy passes original order chains' traces' final sf /\
    (!i. i < LENGTH chains' /\
         MEM (EL i original.cu_context.ctx_functions).fn_name order ==>
       ^(chain_step_rows rpolicy_tm chains_tm' traces_tm')) /\
    chains_give fact passes original.cu_context order chains' /\
    unit_labels_wf final /\ unit_data_refs_ok final /\ ir_supply_inst_ok sf
Proof
  Induct
  >- (simp[run_named_fn_schedules_def] >> rpt strip_tac >>
      qexistsl_tac [`chains`,`traces`] >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  gvs[Once run_named_fn_schedules_def, AllCaseEqs()] >>
  rename1 `run_configured_fn_passes _ _ _ h current s = SOME (mid,sm)` >>
  rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  `!n. MEM n (done ++ h::todo) <=> MEM n (ctx_fn_names original.cu_context)` by
    (simp[] >> metis_tac[]) >>
  `ALL_DISTINCT (unit_label_namespace current)` by fs[unit_labels_wf_def] >>
  mp_tac (BETA_RULE (Q.INST [`shape` |-> `ShapeO2`,
    `n` |-> `h`, `next` |-> `mid`, `s'` |-> `sm`,
    `P` |-> `\f:ir_function. T`] partial_schedule_step_witness_at_if)) >>
  simp[] >>
  disch_then (qx_choosel_then [`i`,`fs`,`obs`] strip_assume_tac) >>
  `~MEM h done` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `!l. MEM l (chain_labels (fs,obs)) ==>
       (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
       MEM l sm.irs_used_labels` by
    (simp[MEM_chain_labels] >> metis_tac[]) >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions` by
    fs[partial_schedule_at_def] >>
  `ALL_DISTINCT (ctx_fn_names original.cu_context)` by
    (drule partial_schedule_names_at >> strip_tac >>
     fs[partial_schedule_at_def, o1_ctx_shape_at_components, ctx_wf_def,
        ctx_distinct_fn_names_def]) >>
  `chains_give fact passes original.cu_context (done ++ [h])
     (LUPDATE (fs,obs) i chains)` by
    (simp[chains_give_def] >> qx_genl_tac [`slot`,`k`] >> strip_tac >>
     Cases_on `slot = i` >> gvs[EL_LUPDATE] >>
     `((EL slot original.cu_context.ctx_functions).fn_name =
        (EL i original.cu_context.ctx_functions).fn_name <=> slot = i)` by
       (irule o1ScheduleDecompHelpersTheory.distinct_fn_name_index >> fs[ctx_fn_names_def]) >>
     fs[chains_give_def] >> metis_tac[]) >>
  `LENGTH traces = LENGTH chains` by fs[partial_schedule_data_def] >>
  `!slot. slot < LENGTH (LUPDATE (fs,obs) i chains) /\
      MEM (EL slot original.cu_context.ctx_functions).fn_name (done ++ [h]) ==>
    ^(step_rows rpolicy_tm
      ``FST (EL slot (LUPDATE (fs:ir_function list,obs:compilation_unit list) i ^chains_tm))``
      ``SND (EL slot (LUPDATE (fs:ir_function list,obs:compilation_unit list) i ^chains_tm))``
      ``EL slot (LUPDATE (rs:(string # string) list list) i ^traces_tm)``)` by
    (simp[MEM_APPEND] >> qx_gen_tac `slot` >> strip_tac >>
     Cases_on `slot = i` >> gvs[EL_LUPDATE] >>
     `((EL slot original.cu_context.ctx_functions).fn_name =
        (EL i original.cu_context.ctx_functions).fn_name <=> slot = i)` by
       (irule o1ScheduleDecompHelpersTheory.distinct_fn_name_index >> fs[ctx_fn_names_def]) >>
     metis_tac[]) >>
  drule_all partial_schedule_data_update >> strip_tac >>
  `partial_schedule_at ShapeO2 R rpolicy passes original ((done ++ [h]) ++ todo)
     (done ++ [h]) (LUPDATE (fs,obs) i chains) mid` by
    (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]) >>
  first_x_assum (drule_at (Pat `partial_schedule_at _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `partial_schedule_data _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `run_named_fn_schedules _ _ _ _ _ _ = _`)) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Theorem run_named_fn_schedules_data_decomp_if:
  step_runner_gives fact runner rp /\
  rows_step_contracts_from_if fact ShapeO2 R rp 0 passes /\
  EVERY (pass_data_refs_ok rp) passes /\
  EVERY (R 0) u.cu_context.ctx_functions /\
  run_named_fn_schedules runner rp passes names u s =
    SOME (u',s') /\
  o1_ctx_shape_at ShapeO2 u.cu_context /\
  unit_labels_wf u /\ unit_data_refs_ok u /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  ir_supply_inst_ok s ==>
  unit_labels_wf u' /\ unit_data_refs_ok u' /\ ir_supply_inst_ok s' /\
  ?chains traces.
    partial_schedule_at ShapeO2 R rp passes u names names chains u' /\
    partial_schedule_data rp passes u names chains traces u' s' /\
    (!i. i < LENGTH chains ==> ^(chain_step_rows rp_tm chains_tm traces_tm)) /\
    chains_give fact passes u.cu_context names chains /\
    (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i)
Proof
  strip_tac >> drule partial_schedule_initial_at >> strip_tac >>
  drule_all partial_schedule_data_initial >> strip_tac >>
  drule_at (Pat `run_named_fn_schedules _ _ _ _ _ _ = _`) partial_schedule_data_suffix_if >>
  disch_then (qspecl_then [`u`,`fact`,`R`,`[]`,
    `MAP (\g. ([g],[])) u.cu_context.ctx_functions`,
    `REPLICATE (LENGTH u.cu_context.ctx_functions) []`,`names`] mp_tac) >>
  simp[chains_ids_used_def, chains_give_def] >>
  disch_then (qx_choosel_then [`chains`,`traces`] strip_assume_tac) >>
  simp[] >> qexistsl_tac [`chains`,`traces`] >> simp[] >>
  drule_at (Pat `partial_schedule_at _ _ _ _ _ _ _ _ _`) partial_schedule_exhausted_at >> simp[] >>
  strip_tac >> qx_gen_tac `i` >> strip_tac >>
  `LENGTH chains = LENGTH u.cu_context.ctx_functions` by fs[partial_schedule_at_def] >>
  `MEM (EL i u.cu_context.ctx_functions).fn_name (ctx_fn_names u.cu_context)` by
    (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[EL_MEM]) >>
  qpat_assum `!i. i < LENGTH chains /\ MEM _ _ ==> _`
    (qspec_then `i` mp_tac) >> simp[]
QED

Theorem o2_schedule_stages_if:
  step_runner_gives fact runner rp /\
  rows_step_contracts_from_if fact ShapeO2 R rp 0 passes /\
  EVERY (pass_data_refs_ok rp) passes /\
  EVERY (R 0) u.cu_context.ctx_functions /\
  run_named_fn_schedules runner rp passes names u s =
    SOME (u',s') /\
  o1_ctx_shape_at ShapeO2 u.cu_context /\
  unit_labels_wf u /\ unit_data_refs_ok u /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  ir_supply_inst_ok s ==>
  unit_labels_wf u' /\ unit_data_refs_ok u' /\ ir_supply_inst_ok s' /\
  ?stage relss.
    stage 0 = u.cu_context /\ stage (LENGTH passes) = u'.cu_context /\
    u'.cu_data_segment =
      (apply_unit_data_relabels
         (FLAT (GENLIST (FLAT o relss) (LENGTH passes))) u).cu_data_segment /\
    (!k. k <= LENGTH passes ==>
      o1_ctx_shape_at ShapeO2 (stage k) /\
      (stage k).ctx_entry = u.cu_context.ctx_entry /\
      (stage k).ctx_global_reserved = u.cu_context.ctx_global_reserved /\
      ctx_fn_names (stage k) = ctx_fn_names u.cu_context /\
      EVERY (R k) (stage k).ctx_functions /\
      unit_labels_wf
        (u with <| cu_context := stage k;
                   cu_data_segment := (apply_unit_data_relabels
                     (FLAT (GENLIST (FLAT o relss) k)) u).cu_data_segment |>) /\
      unit_data_refs_ok
        (u with <| cu_context := stage k;
                   cu_data_segment := (apply_unit_data_relabels
                     (FLAT (GENLIST (FLAT o relss) k)) u).cu_data_segment |>)) /\
    (!k. k < LENGTH passes ==>
      LENGTH (relss k) = LENGTH (stage k).ctx_functions /\
      (!i. i < LENGTH (stage k).ctx_functions ==>
         (?observed.
            ^(step_row rp_tm ``EL (k:num) passes : configured_fn_pass``
                ``observed : compilation_unit``
                ``EL i (stage (k:num) : venom_context).ctx_functions``
                ``EL i (stage (SUC k) : venom_context).ctx_functions``
                ``EL i (relss (k:num)) : (string # string) list``)) /\
         fact (EL k passes) (EL i (stage k).ctx_functions)
           (EL i (stage (SUC k)).ctx_functions)) /\
      ctx_pass_stage rp (EL k passes) any_view (stage k) (stage (SUC k)) /\
      (callee_first names u.cu_context.ctx_functions ==>
       ctx_pass_stage rp (EL k passes)
         (walk_view_at ShapeO2 R rp (SUC k) (DROP (SUC k) passes))
         (stage k) (stage (SUC k))))
Proof
  strip_tac >> drule_all run_named_fn_schedules_data_decomp_if >>
  disch_then (strip_assume_tac) >>
  `LENGTH chains = LENGTH u.cu_context.ctx_functions /\ chains_ids_apart chains` by
    fs[partial_schedule_at_def] >>
  drule_all final_schedule_data_slots >> strip_tac >>
  `stage_ctx u.cu_context chains 0 = u.cu_context` by
    (irule o1ScheduleDecompTheory.stage_ctx_zero >> simp[] >>
     rpt strip_tac >> metis_tac[chain_facts_head_length_at, LENGTH_NIL, numTheory.NOT_SUC]) >>
  `u'.cu_context = stage_ctx u.cu_context chains (LENGTH passes)` by
    (irule partial_schedule_final_context_at >> metis_tac[]) >>
  drule_all final_schedule_data_order >> strip_tac >>
  `schedule_stage_unit u chains traces 0 = u` by
    (simp[schedule_stage_unit_def, unitLabelMapTheory.apply_unit_data_relabels_def] >>
     Cases_on `u` >> simp[]) >>
  `schedule_stage_unit u chains traces (LENGTH passes) = u'` by
    simp[schedule_stage_unit_def, venomCompilerTypesTheory.compilation_unit_component_equality] >>
  `unit_data_labels_consistent (schedule_stage_unit u chains traces 0) /\
   unit_data_labels_consistent (schedule_stage_unit u chains traces (LENGTH passes))` by
    fs[unit_labels_wf_def] >>
  `!k. k <= LENGTH passes ==> unit_labels_wf (schedule_stage_unit u chains traces k)` by
    (simp[unit_labels_wf_def] >> rpt strip_tac
     >- (irule schedule_stage_namespace_distinct >> fs[partial_schedule_data_def] >> metis_tac[]) >>
     irule schedule_stage_data_labels_consistent >> fs[partial_schedule_data_def] >> metis_tac[]) >>
  `!k. k <= LENGTH passes ==> unit_data_refs_ok (schedule_stage_unit u chains traces k)` by
    (rpt strip_tac >> irule schedule_stage_data_refs_ok >>
     fs[partial_schedule_data_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >>
  qexistsl_tac [`stage_ctx u.cu_context chains`,`\k. MAP (EL k) traces`] >>
  simp[combinTheory.o_DEF] >>
  conj_tac
  >- suspend "at_stage"
  >- suspend "between_stages"
QED

Resume o2_schedule_stages_if[at_stage]:
  qx_gen_tac `k` >> strip_tac >>
  `ctx_fn_names (stage_ctx u.cu_context chains k) = ctx_fn_names u.cu_context /\
   o1_ctx_shape_at ShapeO2 (stage_ctx u.cu_context chains k)` by
    (irule o1ScheduleDecompTheory.chain_facts_stage_shape_at >> metis_tac[]) >>
  `EVERY (R k) (stage_ctx u.cu_context chains k).ctx_functions` by
    (irule o1ScheduleDecompTheory.stage_ctx_rows_at >> metis_tac[]) >>
  `u with <| cu_context := stage_ctx u.cu_context chains k;
      cu_data_segment := (apply_unit_data_relabels
        (FLAT (GENLIST (\j. FLAT (MAP (EL j) traces)) k)) u).cu_data_segment |> =
    schedule_stage_unit u chains traces k` by
    simp[schedule_stage_unit_def, venomCompilerTypesTheory.compilation_unit_component_equality] >>
  qpat_assum `u with <|cu_context := stage_ctx u.cu_context chains k; cu_data_segment := _|> = schedule_stage_unit _ _ _ _` (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
  asm_rewrite_tac[] >> simp[stage_ctx_def]
QED

Resume o2_schedule_stages_if[between_stages]:
  qx_gen_tac `k` >> strip_tac >>
  `ctx_pass_stage rp (EL k passes) any_view
      (stage_ctx u.cu_context chains k) (stage_ctx u.cu_context chains (SUC k)) /\
   (callee_first names u.cu_context.ctx_functions ==>
      ctx_pass_stage rp (EL k passes)
        (walk_view_at ShapeO2 R rp (SUC k) (DROP (SUC k) passes))
        (stage_ctx u.cu_context chains k) (stage_ctx u.cu_context chains (SUC k)))` by
    (irule o1ScheduleDecompTheory.chain_facts_stages_at >> metis_tac[]) >>
  simp[] >>
  simp[stage_ctx_def, stage_fns_def, EL_MAP] >>
  qx_gen_tac `i` >> strip_tac >>
  `i < LENGTH chains` by metis_tac[] >>
  qpat_assum `!i. i < LENGTH chains ==> !j. j < LENGTH passes ==> ?sj out resolved. _`
    (qspec_then `i` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
    (qspec_then `k` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  `MEM (EL i u.cu_context.ctx_functions).fn_name names` by
    (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[EL_MEM]) >>
  `fact (EL k passes) (EL k (FST (EL i chains)))
     (EL (SUC k) (FST (EL i chains)))` by fs[chains_give_def] >>
  simp[] >> qexistsl_tac [`EL k (SND (EL i chains))`,`sj`,`out`,`resolved`] >> simp[]
QED

Finalise o2_schedule_stages_if

(* ===== The fact of the first O2 result ===== *)

(* Mem2Var is given a function with its two text premises; the copy forwarding
   passes return the function they are given. *)
Definition first_o2_step_fact_def:
  first_o2_step_fact pass fn fn' <=>
    (fn_pass_tag pass = VP_Mem2Var ==>
     m2v_promotable_wf fn /\ m2v_return_size_bounded fn) /\
    (MEM (fn_pass_tag pass)
       [VP_InternalReturnCopyForwarding;
        VP_ReadonlyInvokeArgCopyForwarding] ==>
     fn' = fn)
End

Theorem idle_fwd_step_runner_gives:
  !rpolicy. step_runner_gives first_o2_step_fact idle_fwd_runner rpolicy
Proof
  simp[step_runner_gives_def, idle_fwd_runner_some, first_o2_step_fact_def] >>
  metis_tac[mem2varCheckTheory.m2v_promotable_wf_check_sound,
            mem2varCheckTheory.m2v_return_size_check_sound]
QED

Triviality m2v_step_retpc:
  reachable_fn fn = fn /\ reachable_fn dst = dst /\
  retpc_shape_ok fn /\ opaque_use_ok fn /\
  (!i. MEM i (fn_insts fn) /\ ~MEM i.inst_opcode [MLOAD; MSTORE] ==>
       MEM i (fn_insts dst)) /\
  (!i. MEM i (fn_insts dst) ==> MEM i (fn_insts fn) \/
       (MEM i.inst_opcode [ASSIGN; MSTORE] /\
        !v. retpc_var fn v ==> ~MEM v i.inst_outputs /\ ~MEM (Var v) i.inst_operands)) ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`fn` |-> `fn`] (BETA_RULE retpc_frame_transport_members)) >>
  asm_simp_tac bool_ss [EVERY_MEM, EXISTS_MEM] >>
  qpat_assum `retpc_shape_ok fn` (mp_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  rpt conj_tac >> gen_tac >> disch_tac
  >- (eq_tac >> strip_tac
      >- (qpat_x_assum `!j. MEM j (fn_insts dst) ==> _`
            (drule_then strip_assume_tac) >> simp[] >>
          Cases_on `i.inst_opcode = RETPC_PARAM` >> fs[] >> metis_tac[]) >>
      qpat_x_assum `!j. MEM j (fn_insts fn) /\ _ ==> _`
        (qspec_then `i` irule) >> simp[] >>
      Cases_on `i.inst_opcode = MLOAD` >> Cases_on `i.inst_opcode = MSTORE` >>
      fs[] >> qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x _ /\ _ ==> _`
        (qspecl_then [`i`, `e`] mp_tac) >> simp[])
  >- (Cases_on `MEM i (fn_insts fn)` >- metis_tac[] >>
      qpat_x_assum `!j. MEM j (fn_insts dst) ==> _` (drule_then strip_assume_tac) >>
      fs[MEM] >> qpat_x_assum `i.inst_opcode = ASSIGN \/ i.inst_opcode = MSTORE`
        (DISJ_CASES_THEN (fn th => simp[th]))) >>
  qpat_x_assum `!j. MEM j (fn_insts dst) ==> _`
    (drule_then strip_assume_tac) >> rpt strip_tac >> metis_tac[opaque_use_ok_retpc_use]
QED

Overload m2v_plain_edit[local] = ``\fn j.
  MEM j.inst_opcode [ASSIGN; MSTORE] /\
  inst_wf j /\ inst_shape_ok_at ShapeO2 j /\
  (!l. ~MEM (Label l) j.inst_operands) /\
  (!v. retpc_var fn v ==> ~MEM v j.inst_outputs /\ ~MEM (Var v) j.inst_operands)``

Triviality m2v_step_chunk:
  fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn /\ m2v_fresh_names_disjoint fn /\
  MEM i (fn_insts fn) /\ m2v_rewrite_inst_supply (m2v_promo_list fn) s i = (xs,t) ==>
  xs <> [] /\ get_successors (LAST xs) = get_successors i /\
  (i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE ==> MEM i xs) /\
  s.irs_next_inst <= t.irs_next_inst /\ (ir_supply_inst_ok s ==> ir_supply_inst_ok t) /\
  (!j. MEM j xs ==> (j = i \/ m2v_plain_edit fn j) /\
    (j.inst_id = i.inst_id \/ s.irs_next_inst <= j.inst_id))
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[]
  >- (strip_tac >> gvs[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  drule_then assume_tac venomInstTheory.FIND_MEM >>
  `~retpc_var fn x1` by
    (strip_tac >> fs[retpc_var_def, m2v_fresh_names_disjoint_def] >>
     drule_then strip_assume_tac copy_phi_var_has_writer >>
     metis_tac[m2v_promo_list_in_fresh_vars]) >>
  `inst_wf i /\ inst_shape_ok_at ShapeO2 i` by
    (fs[fn_inst_wf_def, fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[fn_insts_MEM]) >>
  `MEM i.inst_opcode [MLOAD; MSTORE; RETURN] ==>
    (!v. retpc_var fn v ==> ~MEM (Var v) i.inst_operands) /\
    (i.inst_opcode = MLOAD ==> !v. retpc_var fn v ==> ~MEM v i.inst_outputs)` by
    (fs[fn_shape_ok_at_def, retpc_shape_ok_def, opaque_use_ok_def, retpc_use_ok_def] >>
     disch_tac >> conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!j u. MEM j (fn_insts fn) /\ MEM (Var u) _ ==> _`
           (qspecl_then [`i`, `v`] mp_tac) >>
         qpat_x_assum `i.inst_opcode = MLOAD \/ i.inst_opcode = MSTORE \/ i.inst_opcode = RETURN`
           strip_assume_tac >> simp[]) >>
     rpt strip_tac >>
     qpat_assum `!j u. MEM j (fn_insts fn) /\ MEM u _ /\ _ ==> _`
       (qspecl_then [`i`, `v`] mp_tac) >> simp[]) >>
  qpat_x_assum `m2v_promote_inst_supply _ _ _ _ _ = _` mp_tac >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> fs[]) >> strip_tac >> gvs[fresh_inst_id_def] >>
  simp[get_successors_def, is_terminator_def] >>
  simp[DISJ_IMP_THM, FORALL_AND_THM, ir_supply_inst_ok_def, EVERY_MEM] >>
  qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
  simp[inst_wf_def] >> simp[inst_shape_ok_at_def, o2_label_positions_ok_def] >>
  simp[label_positions_ok_def, is_read0_opcode_def, is_label_operand_def] >>
  rpt strip_tac >> gvs[]
  >- (res_tac >> decide_tac) >>
  rename1 `~is_label_operand value` >> Cases_on `value` >> gvs[is_label_operand_def]
QED

Overload m2v_edit_list[local] = ``\fn s xs ys.
  (!i. MEM i xs /\ ~MEM i.inst_opcode [MLOAD; MSTORE] ==> MEM i ys) /\
  (!j. MEM j ys ==> (MEM j xs \/ m2v_plain_edit fn j) /\
    ((?i. MEM i xs /\ i.inst_id = j.inst_id) \/ s.irs_next_inst <= j.inst_id))``

Triviality m2v_step_insts:
  !xs s ys t. fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn /\ m2v_fresh_names_disjoint fn /\
    EVERY (\i. MEM i (fn_insts fn)) xs /\
    m2v_rewrite_insts_supply (m2v_promo_list fn) s xs = (ys,t) ==>
    m2v_edit_list fn s xs ys /\ (ys = [] <=> xs = []) /\
    (xs <> [] ==> get_successors (LAST ys) = get_successors (LAST xs)) /\
    s.irs_next_inst <= t.irs_next_inst /\ (ir_supply_inst_ok s ==> ir_supply_inst_ok t)
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) s h` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) r xs` >> simp[] >>
  strip_tac >> gvs[] >> first_x_assum (drule_all_then strip_assume_tac) >>
  drule_all_then strip_assume_tac m2v_step_chunk >>
  Cases_on `xs = []` >> gvs[LAST_CONS_cond, LAST_APPEND_NOT_NIL, MEM_APPEND] >>
  rpt strip_tac >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality m2v_step_blocks:
  !bs s bs' t. fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn /\ m2v_fresh_names_disjoint fn /\
    EVERY (\b. MEM b fn.fn_blocks) bs /\
    m2v_rewrite_blocks_supply (m2v_promo_list fn) s bs = (bs',t) ==>
    LIST_REL (\a b. a.bb_label = b.bb_label /\ bb_succs a = bb_succs b /\
      m2v_edit_list fn s a.bb_instructions b.bb_instructions) bs bs' /\
    s.irs_next_inst <= t.irs_next_inst /\ (ir_supply_inst_ok s ==> ir_supply_inst_ok t)
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) s h.bb_instructions` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) r bs` >> simp[] >>
  strip_tac >> gvs[] >>
  `EVERY (\i. MEM i (fn_insts fn)) h.bb_instructions` by
    (simp[EVERY_MEM, fn_insts_MEM] >> metis_tac[]) >>
  drule_all_then strip_assume_tac m2v_step_insts >> first_x_assum (drule_all_then strip_assume_tac) >>
  `bb_succs (h with bb_instructions := q) = bb_succs h` by
    (Cases_on `h.bb_instructions` >> Cases_on `q` >> gvs[bb_succs_def]) >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >> qpat_assum `!j. MEM j q ==> _` (drule_then strip_assume_tac) >> fs[])
  >- (irule LIST_REL_mono >> first_assum (irule_at Any) >> simp[] >> rpt strip_tac >> fs[] >>
      metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

(* Position 8, Mem2Var: what its step gives besides row 9.  An ordinary step
   gives it, with no step fact. *)
Theorem o2_mem2var_step_shape:
  !rpolicy observed s fn out.
    fn_pass_step rpolicy (CFP_Simple VP_Mem2Var) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
    o2_fn_row 8 fn ==>
    o1_fn_shape_at ShapeO2 observed.cu_context out.fpo_function /\
    fresh_names_ok s fn out.fpo_function /\
    label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
    ir_supply_inst_ok out.fpo_supply
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  drule_then assume_tac fn_pass_step_input_covers_fn >>
  fs[o2_fn_row_def, Excl "isPREFIX"] >> drule_then assume_tac m2v_row_fresh_names_disjoint >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  drule_all_then strip_assume_tac mem2var_step_phi_operand_origins >>
  match_mp_tac (Q.SPECL [`ShapeO2`,`""`,`rpolicy`,`CFP_Simple VP_Mem2Var`,
     `observed`,`s`,`fn`,`out`] walk_cert_structural_nonopaque_dalloca) >> simp[] >>
  reverse conj_tac >- (
    fs[gas_var_def, retpc_var_def, fn_nonassign_outputs_single_def_filter] >>
    rpt strip_tac >> drule_then strip_assume_tac copy_phi_var_has_writer >>
    `FILTER (\j. MEM v j.inst_outputs) (fn_insts out.fpo_function) = [i]` by
      (first_x_assum (qspecl_then [`i`,`v`] mp_tac) >> simp[]) >>
    `MEM inst (FILTER (\j. MEM v j.inst_outputs) (fn_insts out.fpo_function))`
      by simp[MEM_FILTER] >>
    qpat_x_assum `MEM inst (FILTER _ _)` mp_tac >> asm_simp_tac bool_ss [MEM] >> strip_tac >> gvs[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn /\ first_block_no_phi fn`
    by fs[o1_fn_shape_at_def] >>
  `wf_function (FST (m2v_transform_function_supply_raw s fn))` by
    (irule m2v_preserves_wf_function >> fs[ir_supply_covers_fn_def]) >>
  drule_then assume_tac walk_cert_insts_self >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
  mp_tac (Q.SPECL [`fn.fn_blocks`,`s`,`q`,`r`] m2v_step_blocks) >>
  simp[EVERY_MEM] >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
      m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
      m2v_transform_function_supply_raw_def, AllCaseEqs(), LET_THM] >>
  `MAP (\b. (b.bb_label,bb_succs b)) q =
    MAP (\b. (b.bb_label,bb_succs b)) fn.fn_blocks` by
    fs[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  `fn_cfg_edge (fn with fn_blocks := q) = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >> simp[]) >>
  qabbrev_tac `dst = fn with fn_blocks := q` >>
  `fn_labels dst = fn_labels fn` by
    (fs[LIST_REL_EL_EQN] >> simp[Abbr `dst`, fn_labels_def, LIST_EQ_REWRITE, EL_MAP]) >>
  `fn_entry_label dst = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >> Cases_on `q` >>
     gvs[Abbr `dst`, fn_entry_label_def, entry_block_def]) >>
  `reachable_fn dst = dst` by
    (irule walk_reachable_preserved_phis >> qexists_tac `fn` >> simp[] >>
     simp[Abbr `dst`] >> rpt strip_tac >>
     drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
     rename1 `MEM src fn.fn_blocks` >> qexists_tac `src` >> simp[] >>
     qpat_assum `!j. MEM j b.bb_instructions ==> _` (drule_then strip_assume_tac) >> fs[]) >>
  `m2v_edit_list fn s (fn_insts fn) (fn_insts dst)` by
    (simp[fn_insts_MEM, Abbr `dst`] >> conj_tac
     >- (rpt strip_tac >> drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP >>
         gvs[] >> metis_tac[]) >>
     rpt strip_tac >> drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
     gvs[] >> metis_tac[]) >>
  `retpc_shape_ok dst /\ opaque_use_ok dst` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`] m2v_step_retpc) >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
     metis_tac[mssa_reachable_fn_identity]) >>
  `first_block_no_phi dst` by
    (Cases_on `fn.fn_blocks` >> Cases_on `q` >>
     gvs[Abbr `dst`, first_block_no_phi_def, EVERY_MEM, fn_has_entry_def, wf_function_def] >>
     rpt strip_tac >>
     qpat_assum `!j. MEM j _.bb_instructions ==> (_ \/ _) /\ _`
       (drule_then strip_assume_tac) >> fs[] >> metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts dst)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!j. MEM j (fn_insts dst) ==> _` (drule_then strip_assume_tac) >>
     fs[walk_cert_inst_def, inst_label_refs_ok_at_def, is_param_opcode_iff,
        fn_ir_inst_ids_def, GSYM rtaSupplyProofsTheory.fn_insts_blocks_inst_ids, GSYM fn_insts_def,
        MEM_MAP, ir_supply_inst_ok_def, EVERY_MEM] >>
     metis_tac[arithmeticTheory.NOT_LESS_EQUAL]) >>
  fs[walk_cert_def, GSYM fn_labels_def, wf_function_def, ir_supply_inst_ok_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality m2v_step_no_memtop:
  fn_pass_step rp (CFP_Simple VP_Mem2Var) observed s fn out /\
  o1_fn_shape_at ShapeO2 observed.cu_context fn /\ m2v_fresh_names_disjoint fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)
Proof
  strip_tac >> fs[o1_fn_shape_at_def] >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
  mp_tac (Q.SPECL [`fn.fn_blocks`,`s`,`q`,`r`] m2v_step_blocks) >>
  simp[EVERY_MEM] >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
      m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
      m2v_transform_function_supply_raw_def, AllCaseEqs(), LET_THM, EVERY_MEM, fn_insts_MEM] >>
  rpt strip_tac >> drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  qpat_assum `!j. MEM j _.bb_instructions ==> (_ \/ _) /\ _`
    (drule_then strip_assume_tac) >> fs[] >> metis_tac[]
QED

(* o2_mem2var_step_shape and the clauses of row 9. *)
Theorem o2_mem2var_row_contract_if:
  !rpolicy.
    rows_step_contract_if first_o2_step_fact ShapeO2 o2_fn_row 8 rpolicy
      (CFP_Simple VP_Mem2Var)
Proof
  simp[rows_step_contract_if_def, first_o2_step_fact_def, fn_pass_tag_def] >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac o2_mem2var_step_shape >>
  drule_all_then assume_tac walk_step_input_shape >>
  qpat_x_assum `EVERY (\g. ?j. o2_fn_row j g) _` kall_tac >>
  fs[o2_fn_row_def, Excl "isPREFIX"] >>
  drule_then assume_tac m2v_row_fresh_names_disjoint >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  drule_all_then assume_tac m2v_step_no_memtop >>
  drule_all_then assume_tac o2_mem2var_no_late_params >>
  drule_all_then assume_tac o2_mem2var_pre_fmp_syntax_ok >>
  drule_all_then assume_tac o2_mem2var_defs_reach_uses >>
  drule_all_then strip_assume_tac o2_mem2var_phi_input_facts >>
  drule_all_then assume_tac o2_mem2var_all_reachable >>
  drule_all_then assume_tac (SIMP_RULE (srw_ss()) [] o2_mem2var_no_label_second_add) >>
  drule_all_then strip_assume_tac mem2var_step_first_repeat_carry >>
  drule_all_then strip_assume_tac mem2var_step_phi_operand_origins >>
  simp[Excl "isPREFIX"] >> first_assum ACCEPT_TAC
QED

(* Positions 23 and 24: the function returned is the one given, and rows 23,
   24 and 25 are the same row. *)
Theorem o2_ircf_row_contract_if:
  !rpolicy.
    rows_step_contract_if first_o2_step_fact ShapeO2 o2_fn_row 23 rpolicy
      (CFP_Simple VP_InternalReturnCopyForwarding)
Proof
  qx_gen_tac `rpolicy` >> pure_rewrite_tac[rows_step_contract_if_def] >>
  map_every qx_gen_tac [`observed`,`s`,`fn`,`out`] >> strip_tac >>
  fs[first_o2_step_fact_def, fn_pass_tag_def, fn_pass_step_def] >>
  drule lookup_unique_function_member >> strip_tac >>
  `out.fpo_label_map = [] /\ out.fpo_supply = s` by
    (qpat_x_assum `execute_configured_fn_pass _ _ _ _ _ = _` mp_tac >>
     simp[execute_configured_fn_pass_def, fn_pass_output_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  simp[fresh_names_ok_def, label_map_sources_ok_def] >>
  conj_tac >- fs[o1_ctx_shape_at_components, EVERY_MEM] >>
  fs[o2_fn_row_def]
QED

Theorem o2_ricf_row_contract_if:
  !rpolicy.
    rows_step_contract_if first_o2_step_fact ShapeO2 o2_fn_row 24 rpolicy
      (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding)
Proof
  qx_gen_tac `rpolicy` >> pure_rewrite_tac[rows_step_contract_if_def] >>
  map_every qx_gen_tac [`observed`,`s`,`fn`,`out`] >> strip_tac >>
  fs[first_o2_step_fact_def, fn_pass_tag_def, fn_pass_step_def] >>
  drule lookup_unique_function_member >> strip_tac >>
  `out.fpo_label_map = [] /\ out.fpo_supply = s` by
    (qpat_x_assum `execute_configured_fn_pass _ _ _ _ _ = _` mp_tac >>
     simp[execute_configured_fn_pass_def, fn_pass_output_def,
          optionTheory.OPTION_MAP_EQ_SOME] >>
     strip_tac >> gvs[]) >>
  simp[fresh_names_ok_def, label_map_sources_ok_def] >>
  conj_tac >- fs[o1_ctx_shape_at_components, EVERY_MEM] >>
  fs[o2_fn_row_def]
QED

Theorem o2_walk_step_linear_if:
  !fact pass k rp.
    MEM pass o2_fn_passes /\
    rows_step_contract_if fact ShapeO2 o2_fn_row k rp pass ==>
    rows_step_contract_if fact ShapeO2 o2_fn_row_no_djmp k rp pass
Proof
  map_every qx_gen_tac [`fact`,`pass`,`k`,`rp`] >> strip_tac >>
  fs[rows_step_contract_if_def, o2_fn_row_no_djmp_def] >>
  map_every qx_gen_tac [`observed`,`s`,`fn`,`out`] >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row j g) observed.cu_context.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp[] >>
  drule_all (Q.SPEC `DJMP` o2ScfgDjumpSccpRowTheory.o2_fn_pass_preserves_opcode_absence
             |> SIMP_RULE (srw_ss()) []) >> simp[]
QED

(* The whole list.  Positions 0 and 37 are still owed. *)
(* TEMPORARILY CHEATED - the two linear row contracts it cites have no built proof
Proof
  let
    fun lift_row th =
      let val row = SPEC_ALL th in
        if is_imp (concl row) then
          DISCH (fst (dest_imp (concl row)))
            (MATCH_MP rows_step_contract_if_of_ordinary (UNDISCH row))
        else MATCH_MP rows_step_contract_if_of_ordinary row
      end
    val ordinary_rows = map lift_row [
      o2WalkLinearSplitsScratchTheory.o2_walk_simplify_cfg_linear,
      o2WalkRewriteContractsTheory.o2_walk_make_ssa_linear_steps,
      o2WalkPhiSccpContractsTheory.o2_walk_phi_elimination_linear_steps,
      o2WalkCleanupContractsTheory.o2_walk_affine_linear_steps,
      o2WalkAlgebraicContractsTheory.o2_walk_algebraic_linear_steps,
      o2WalkPhiSccpContractsTheory.o2_walk_sccp_linear_steps,
      o2WalkCfgContractsTheory.o2_walk_simplify_cfg_linear_steps,
      o2WalkCleanupContractsTheory.o2_walk_assign_linear_steps,
      o2WalkLoadElimContractsTheory.o2_walk_load_elim_linear_steps,
      o2WalkCfgContractsTheory.o2_walk_rta_linear,
      o2WalkLowerDloadContractsTheory.o2_walk_lower_dload_linear,
      o2WalkCleanupContractsTheory.o2_walk_remove_unused_linear_steps,
      o2WalkDseContractsTheory.o2_walk_dse_linear_steps,
      o2WalkCleanupContractsTheory.o2_walk_cse_linear_steps,
      o2WalkCfgContractsTheory.o2_walk_concretize_linear,
      o2WalkLinearSplitsScratchTheory.o2_walk_fmp_lowering_linear,
      o2WalkRewriteContractsTheory.o2_walk_mem_merge_linear,
      o2WalkTailContractsTheory.o2_walk_branch_opt_linear,
      o2WalkTailContractsTheory.o2_walk_assert_combiner_linear,
      o2WalkTailContractsTheory.o2_walk_fmp_prune_linear,
      o2WalkRewriteContractsTheory.o2_walk_single_use_linear,
      o2WalkTailContractsTheory.o2_walk_dft_linear,
      o2WalkTailContractsTheory.o2_walk_cfg_norm_linear]
  in
    simp (o2_fn_passes_def :: rows_step_contracts_from_if_def :: ordinary_rows) >>
    rpt strip_tac >> irule o2_walk_step_linear_if >>
    simp[o2_fn_passes_def, o2_mem2var_row_contract_if,
         o2_ircf_row_contract_if, o2_ricf_row_contract_if]
  end
QED
*)
Theorem o2_walk_rows_linear_if:
  !policy rpolicy.
    resolve_o1_policy policy = SOME rpolicy ==>
    rows_step_contracts_from_if first_o2_step_fact ShapeO2 o2_fn_row_no_djmp
      rpolicy 0 o2_fn_passes
Proof
  cheat
QED
