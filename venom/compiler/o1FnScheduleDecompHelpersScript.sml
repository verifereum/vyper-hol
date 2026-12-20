(*
 * Helpers for o1FnScheduleDecomp: replacing one function in a context
 * (the *_MAP_replace lemmas), what o1_fn_shape says about a function's
 * labels and names, and why a step's label-map sources stay dead
 * for dead sources and fresh labels.
 *)
Theory o1FnScheduleDecompHelpers
Ancestors
  o1PassContract unitLabelMapIdentity venomFnScheduleRunner
  venomFnScheduleRunnerProps venomPassDispatcher venomInst irSupply
  venomCompilerWf venomWf unitShapeDefs list rich_list fnScheduleReplaceProps
  fnScheduleContextShape o2PassContract o2UnitShapeDefs

Theorem ctx_inst_ids_distinct_ir_ids:
  ctx_inst_ids_distinct ctx <=>
  ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids ctx.ctx_functions))
Proof
  simp[ctx_inst_ids_distinct_def, GSYM block_ir_inst_ids_def,
       GSYM fn_ir_inst_ids_def, ETA_THM]
QED

Theorem replace_unique_function_MAP:
  replace_unique_function name g fns = SOME fns' ==>
  g.fn_name = name /\
  fns' = MAP (\f. if f.fn_name = name then g else f) fns
Proof
  simp[replace_unique_function_def, AllCaseEqs()] >>
  Cases_on `g.fn_name = name` >> simp[] >>
  Cases_on `FILTER (\f. f.fn_name = name) fns` >> simp[] >>
  rename1 `_ :: tail` >> Cases_on `tail` >> simp[]
QED

Theorem unit_with_current_fn_MAP:
  unit_with_current_fn unit fn = SOME observed ==>
  observed = unit with cu_context := unit.cu_context with ctx_functions :=
    MAP (\f. if f.fn_name = fn.fn_name then fn else f)
      unit.cu_context.ctx_functions
Proof
  simp[unit_with_current_fn_def, AllCaseEqs()] >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >> gvs[]
QED

(* A supply that covers a unit and a function covers the unit with that
   function put in. *)
Theorem covers_unit_replace:
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
       MAP (\f. if f.fn_name = name then g else f) fns) /\
  ir_supply_covers_fn s g' /\ g'.fn_name = name ==>
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
       MAP (\f. if f.fn_name = name then g' else f) fns)
Proof
  simp[ir_supply_covers_unit_def, ir_supply_covers_fn_def, list_subset_def,
       EVERY_MEM, unit_ir_inst_ids_def, unit_ir_vars_def, unit_ir_labels_def,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[COND_RAND, COND_EXPAND_OR] >> metis_tac[]
QED

Theorem run_configured_fn_pass_fold_cons_step:
  run_configured_fn_pass_fold execute_configured_fn_pass rpolicy
    (pass::passes) unit s fn labels data_relabels = SOME result /\
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
       MAP (\f. if f.fn_name = fn.fn_name then fn else f)
         unit.cu_context.ctx_functions) ==>
  ?observed out resolved.
    fn_pass_step rpolicy pass observed s fn out /\
    resolve_label_map out.fpo_label_map = SOME resolved /\
    observed = (unit with cu_context := unit.cu_context with ctx_functions :=
      MAP (\f. if f.fn_name = fn.fn_name then fn else f)
        unit.cu_context.ctx_functions) /\
    ir_supply_covers_unit out.fpo_supply
      (unit with cu_context := unit.cu_context with ctx_functions :=
         MAP (\f. if f.fn_name = fn.fn_name then out.fpo_function else f)
           unit.cu_context.ctx_functions) /\
    run_configured_fn_pass_fold execute_configured_fn_pass rpolicy passes
      unit out.fpo_supply out.fpo_function (labels ++ out.fpo_label_map)
      (data_relabels ++ resolved ++ out.fpo_data_relabels) =
      SOME result
Proof
  simp[run_configured_fn_pass_fold_def, AllCaseEqs()] >> rpt strip_tac >>
  drule unit_with_current_fn_lookup >> strip_tac >>
  drule unit_with_current_fn_MAP >> strip_tac >>
  qexistsl_tac [`out`, `resolved`] >> gvs[fn_pass_step_def] >>
  irule covers_unit_replace >> simp[] >>
  qexists_tac `fn` >> simp[]
QED

Theorem run_configured_fn_passes_success:
  run_configured_fn_passes runner rpolicy passes name unit s = SOME (unit',s') ==>
  ir_supply_covers_unit s unit /\ unit_labels_wf unit' /\
  ?fn fn' labels data_relabels fns mapped.
    lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\
    run_configured_fn_pass_fold runner rpolicy passes unit s fn [] [] =
      SOME (fn',labels,data_relabels,s') /\
    replace_unique_function name fn' unit.cu_context.ctx_functions = SOME fns /\
    apply_unit_label_map labels
      (unit with cu_context := unit.cu_context with ctx_functions := fns) =
      SOME mapped /\
    unit' = apply_unit_data_relabels data_relabels
      (mapped with cu_data_segment := unit.cu_data_segment)
Proof
  simp[run_configured_fn_passes_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem o1_fn_shape_name_label:
  o1_fn_shape ctx f ==> MEM f.fn_name (fn_labels f)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] o1_fn_shape_at_name_label))
QED

Theorem o1_fn_shape_labels_not_reserved:
  o1_fn_shape ctx f /\ MEM l (fn_labels f) ==> ~reserved_label l
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] o1_fn_shape_at_labels_not_reserved))
QED

Theorem invoke_label_operand_target:
  label_positions_ok inst /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target :: args /\ MEM (Label l) inst.inst_operands ==>
  l = target
Proof
  strip_tac >> gvs[label_positions_ok_def, EVERY_MEM,
                    stackPlanTypesTheory.is_label_operand_def] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem distinct_flat_map_members_disjoint:
  !xs a b l.
    ALL_DISTINCT (FLAT (MAP labels xs)) /\ MEM a xs /\ MEM b xs /\ a <> b /\
    MEM l (labels a) ==> ~MEM l (labels b)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >> gvs[ALL_DISTINCT_APPEND] >>
  metis_tac[MEM_FLAT, MEM_MAP]
QED

Theorem unit_distinct_function_labels:
  ALL_DISTINCT (unit_label_namespace unit) /\
  MEM f unit.cu_context.ctx_functions /\ MEM g unit.cu_context.ctx_functions /\
  f <> g /\ MEM l (fn_labels f) ==> ~MEM l (fn_labels g)
Proof
  simp[unit_label_namespace_def] >>
  metis_tac[distinct_flat_map_members_disjoint]
QED

Theorem unit_supply_member_label:
  ir_supply_covers_unit s unit /\ MEM f unit.cu_context.ctx_functions /\
  MEM l (fn_labels f) ==> MEM l s.irs_used_labels
Proof
  simp[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM,
       fn_labels_def, MEM_MAP] >> metis_tac[unit_ir_labels_block]
QED

Theorem dead_source_other_function_general[local]:
  ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s unit /\
  MEM f unit.cu_context.ctx_functions /\ MEM g unit.cu_context.ctx_functions /\
  l <> f.fn_name /\ (MEM l (fn_labels f) \/ ~MEM l s.irs_used_labels) /\
  g.fn_name <> f.fn_name ==> ~MEM l (fn_labels g)
Proof
  strip_tac >> `f <> g` by metis_tac[] >>
  metis_tac[unit_distinct_function_labels, unit_supply_member_label]
QED

Theorem dead_source_not_function_name_at[local]:
  o1_ctx_shape_at shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s unit /\
  MEM f unit.cu_context.ctx_functions /\ l <> f.fn_name /\
  (MEM l (fn_labels f) \/ ~MEM l s.irs_used_labels) ==>
  ~MEM l (ctx_fn_names unit.cu_context)
Proof
  strip_tac >> simp[ctx_fn_names_def, MEM_MAP] >> qx_gen_tac `g` >>
  rpt strip_tac >> gvs[] >>
  `o1_fn_shape_at shape unit.cu_context g` by
    fs[o1_ctx_shape_at_components, EVERY_MEM] >>
  drule o1_fn_shape_at_name_label >> strip_tac >>
  metis_tac[dead_source_other_function_general]
QED

Theorem dead_sources_replacement_labels_at:
  o1_ctx_shape_at shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s0 unit /\
  lookup_unique_function fn0.fn_name unit.cu_context.ctx_functions = SOME fn0 /\
  o1_fn_shape_at shape unit.cu_context fn' /\ fn'.fn_name = fn0.fn_name /\
  EVERY (\e. (MEM (FST e) (fn_labels fn0) \/
                ~MEM (FST e) s0.irs_used_labels) /\
               FST e <> fn0.fn_name /\ ~reserved_label (FST e) /\
               ~MEM (FST e) (fn_labels fn')) label_map /\
  MEM g (MAP (\f. if f.fn_name = fn0.fn_name then fn' else f)
    unit.cu_context.ctx_functions) /\
  MEM inst (fn_insts g) /\ MEM (Label l) inst.inst_operands ==>
  ~MEM l (MAP FST label_map) \/ shape = ShapeO2 /\ fn_data_label_operand inst l
Proof
  strip_tac >> Cases_on `MEM l (MAP FST label_map)` >> simp[] >>
  drule lookup_unique_function_member >> strip_tac >>
  qpat_x_assum `MEM l (MAP FST label_map)` mp_tac >>
  pure_rewrite_tac[MEM_MAP] >> strip_tac >>
  rename1 `MEM e label_map` >>
  qpat_x_assum `EVERY _ label_map` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `e` mp_tac) >> impl_tac >- simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS o CONV_RULE BETA_CONV) >>
  qpat_x_assum `l = FST e` (SUBST_ALL_TAC o SYM) >>
  `~MEM l (ctx_fn_names unit.cu_context)` by metis_tac[dead_source_not_function_name_at] >>
  `~MEM l (fn_labels g) /\ o1_fn_shape_at shape unit.cu_context g` by
    (drule MEM_MAP_replace_fn >> strip_tac >>
     fs[o1_ctx_shape_at_components, EVERY_MEM] >>
     metis_tac[dead_source_other_function_general]) >>
  drule_all o1_fn_shape_at_label_operand >> simp[]
QED

Theorem dead_sources_replacement_no_refs:
  o1_ctx_shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s0 unit /\
  lookup_unique_function fn0.fn_name unit.cu_context.ctx_functions = SOME fn0 /\
  o1_fn_shape unit.cu_context fn' /\ fn'.fn_name = fn0.fn_name /\
  EVERY (\e. (MEM (FST e) (fn_labels fn0) \/
                ~MEM (FST e) s0.irs_used_labels) /\
               FST e <> fn0.fn_name /\ ~reserved_label (FST e) /\
               ~MEM (FST e) (fn_labels fn')) label_map /\
  MEM g (MAP (\f. if f.fn_name = fn0.fn_name then fn' else f)
    unit.cu_context.ctx_functions) /\
  MEM inst (fn_insts g) /\ MEM (Label l) inst.inst_operands ==>
  ~MEM l (MAP FST label_map)
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] dead_sources_replacement_labels_at) >> simp[]
QED

Theorem fresh_labels_exclude_used_dead:
  (!l. MEM l (fn_labels after) ==>
       MEM l (fn_labels before) \/ ~MEM l s.irs_used_labels) /\
  ~MEM l (fn_labels before) /\ MEM l s.irs_used_labels ==>
  ~MEM l (fn_labels after)
Proof
  metis_tac[]
QED
Theorem fresh_inst_ids_trans:
  list_subset s0.irs_used_inst_ids s1.irs_used_inst_ids /\
  (!id. MEM id (fn_ir_inst_ids mid) ==>
    MEM id (fn_ir_inst_ids before) \/ ~MEM id s0.irs_used_inst_ids) /\
  (!id. MEM id (fn_ir_inst_ids after) ==>
    MEM id (fn_ir_inst_ids mid) \/ ~MEM id s1.irs_used_inst_ids) ==>
  (!id. MEM id (fn_ir_inst_ids after) ==>
    MEM id (fn_ir_inst_ids before) \/ ~MEM id s0.irs_used_inst_ids)
Proof
  simp[list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fresh_inst_ids_separate:
  fresh_names_ok s before after /\ after.fn_name = before.fn_name /\
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
      MAP (\f. if f.fn_name = before.fn_name then before else f)
        unit.cu_context.ctx_functions) /\
  (!h id. MEM h unit.cu_context.ctx_functions /\ h.fn_name <> before.fn_name /\
     MEM id (fn_ir_inst_ids before) ==> ~MEM id (fn_ir_inst_ids h)) ==>
  (!h id. MEM h unit.cu_context.ctx_functions /\ h.fn_name <> after.fn_name /\
     MEM id (fn_ir_inst_ids after) ==> ~MEM id (fn_ir_inst_ids h))
Proof
  simp[fresh_names_ok_def, ir_supply_covers_unit_def, list_subset_def,
       EVERY_MEM, unit_ir_inst_ids_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem covers_unit_replacement_inst_ids:
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
      MAP (\f. if f.fn_name = fn.fn_name then fn else f)
        unit.cu_context.ctx_functions) /\
  MEM fn.fn_name (ctx_fn_names unit.cu_context) ==>
  (!id. MEM id (fn_ir_inst_ids fn) ==> MEM id s.irs_used_inst_ids)
Proof
  simp[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM,
       unit_ir_inst_ids_def, ctx_fn_names_def, MEM_MAP, MEM_FLAT,
       PULL_EXISTS] >> rpt strip_tac >> metis_tac[]
QED


(* The step contract of the k-th run for a family R of function rows:
   row k of the input to row k+1 of the output, in an observed unit whose
   functions are each at some row.  o1_step_contract_at is the instance
   R = o1_fn_row (o1_step_contracts_from_rows), and the plain step
   contract the instance with no rows (o1_step_contract_rows_plain), as
   for a pass mapped over every function outside the walk. *)
Definition rows_step_contract_def:
  rows_step_contract R k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape observed.cu_context /\ ir_supply_inst_ok s /\
      EVERY (\g. ?j. R j g) observed.cu_context.ctx_functions /\
      R k fn ==>
      o1_fn_shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      R (SUC k) out.fpo_function
End

Definition rows_step_contracts_from_def:
  (rows_step_contracts_from R rpolicy k [] <=> T) /\
  (rows_step_contracts_from R rpolicy k (pass::passes) <=>
     rows_step_contract R k rpolicy pass /\
     rows_step_contracts_from R rpolicy (SUC k) passes)
End

Theorem o1_step_contracts_from_rows:
  !passes k.
    o1_step_contracts_from rpolicy k passes ==>
    rows_step_contracts_from o1_fn_row rpolicy k passes
Proof
  Induct >> simp[o1_step_contracts_from_def, rows_step_contracts_from_def] >>
  rpt strip_tac >> simp[rows_step_contract_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `o1_step_contract_at _ _ _`
    (mp_tac o REWRITE_RULE [o1_step_contract_at_def]) >>
  disch_then drule_all >> simp[]
QED

Theorem o1_step_contract_rows_plain:
  o1_step_contract rpolicy pass ==>
  rows_step_contracts_from (\k fn. T) rpolicy k [pass]
Proof
  simp[rows_step_contracts_from_def, rows_step_contract_def] >>
  rpt strip_tac >> fs[o1_step_contract_def] >>
  first_x_assum drule_all >> simp[]
QED
