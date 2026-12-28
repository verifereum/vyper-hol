(*
 * One function's schedule, decomposed into its chain of pass runs.
 *
 * run_configured_fn_passes folds the pass list over one function, each
 * pass observing the unit with the function's current form, then applies
 * the accumulated label map to the whole unit.  Under the step contracts
 * (o1PassContract) the label map's sources are dead labels of the
 * function (label_map_dead), so applying it is the identity on code
 * (unitLabelMapIdentity), and the run is a fn_chain: the function's
 * trajectory through the passes and the units the passes observed
 * (run_configured_fn_passes_decomp).
 *)
Theory o1FnScheduleDecomp
Ancestors
  o1FnScheduleDecompHelpers o1PassContract unitLabelMapIdentity venomFnScheduleRunner
  venomFnScheduleRunnerProps venomPassDispatcher venomInst irSupply
  venomCompilerWf venomWf unitShapeDefs list rich_list
  fnScheduleRowContract o2PassContract o2UnitShapeDefs o2UnitShapeProps
  o2PassDataRefs o2DataLabelRefs fnScheduleContextShape fnScheduleReplaceProps
  o2ScheduleDjmps

(* ===== Chains ===== *)

(* fs = [f_0; ...; f_n] is a function's trajectory through the passes,
   obs = [o_1; ...; o_n] the units the passes observed, with the supply
   threaded from s. *)
Definition fn_chain_def:
  (fn_chain rpolicy [] s fs obs <=> (?fn. fs = [fn]) /\ obs = []) /\
  (fn_chain rpolicy (pass::passes) s fs obs <=>
     ?fn fn' rest observed obs' out.
       fs = fn::fn'::rest /\ obs = observed::obs' /\
       fn_pass_step rpolicy pass observed s fn out /\
       out.fpo_function = fn' /\
       fn_chain rpolicy passes out.fpo_supply (fn'::rest) obs')
End

Theorem fn_chain_length:
  !passes s fs obs.
    fn_chain rpolicy passes s fs obs ==>
    LENGTH fs = SUC (LENGTH passes) /\ LENGTH obs = LENGTH passes
Proof
  Induct >> simp[fn_chain_def] >> rw[] >> res_tac >> simp[]
QED

Theorem fn_chain_step:
  !passes s fs obs k.
    fn_chain rpolicy passes s fs obs /\ k < LENGTH passes ==>
    ?s' out.
      fn_pass_step rpolicy (EL k passes) (EL k obs) s' (EL k fs) out /\
      out.fpo_function = EL (SUC k) fs
Proof
  Induct >> simp[fn_chain_def] >> rw[] >> namedCases_on `k` ["", "j"] >> gvs[]
  >- (qexistsl_tac [`s`,`out`] >> simp[])
  >> first_x_assum drule >> disch_then (qspec_then `j` mp_tac) >> simp[]
QED

Theorem fn_chain_fn_steps_from:
  !passes s fs obs k k0.
    fn_chain rpolicy passes s fs obs /\ k <= LENGTH passes /\
    (!m. m <= LENGTH passes ==> R (k0 + m) (EL m fs)) ==>
    fn_steps_from R rpolicy (k0 + k) (DROP k passes) (EL k fs) (LAST fs)
Proof
  Induct
  >- (simp[fn_chain_def, fn_steps_from_def] >> rw[] >> gvs[] >>
      first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >> fs[fn_chain_def] >> gvs[] >>
  rename1 `fn_chain rpolicy passes out.fpo_supply (out.fpo_function::rest) obs'` >>
  `!m. m <= LENGTH passes ==>
       R (SUC k0 + m) (EL m (out.fpo_function::rest))` by
    (rpt strip_tac >> first_x_assum (qspec_then `SUC m` mp_tac) >>
     simp[arithmeticTheory.ADD_CLAUSES]) >>
  Cases_on `k`
  >- (simp[fn_steps_from_def] >> conj_tac
      >- (qpat_x_assum `!m. m <= SUC _ ==> _` (qspec_then `0` mp_tac) >>
          simp[]) >>
      goal_assum drule >>
      first_x_assum (drule_then (qspecl_then [`0`,`SUC k0`] mp_tac)) >>
      simp[]) >>
  first_x_assum (drule_then (qspecl_then [`n`,`SUC k0`] mp_tac)) >>
  simp[arithmeticTheory.ADD_CLAUSES]
QED

Theorem fn_chain_names:
  !passes s fs obs.
    fn_chain rpolicy passes s fs obs ==>
    EVERY (\f. f.fn_name = (HD fs).fn_name) fs
Proof
  Induct >> simp[fn_chain_def] >> rw[] >> res_tac >>
  gvs[fn_pass_step_def, EVERY_MEM]
QED

Theorem fn_chain_invoke_targets:
  !passes s fs obs.
    fn_chain rpolicy passes s fs obs ==>
    !f. MEM f fs ==> list_subset (fn_invoke_targets f) (fn_invoke_targets (HD fs))
Proof
  Induct
  >- (simp[fn_chain_def] >> rw[] >> gvs[list_subset_def, EVERY_MEM]) >>
  rpt gen_tac >> simp[fn_chain_def] >> strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >>
  `list_subset (fn_invoke_targets out.fpo_function) (fn_invoke_targets fn)`
    by fs[fn_pass_step_def, introduces_no_invoke_edges_def,
          fn_invoke_targets_def, list_subset_def] >>
  fs[] >> rpt strip_tac >> gvs[]
  >- simp[list_subset_def, EVERY_MEM] >>
  irule list_subset_trans >> goal_assum (drule_at Any) >>
  first_x_assum irule >> simp[]
QED

(* ===== Replacing one function ===== *)

Definition replace_fn_def:
  replace_fn name g fns = MAP (\f. if f.fn_name = name then g else f) fns
End

Definition unit_with_fns_def:
  unit_with_fns unit fns =
    unit with cu_context := unit.cu_context with ctx_functions := fns
End

Theorem map_replace_filter_nil[local]:
  !l. FILTER P l = [] ==> MAP (\f. if P f then g else f) l = l
Proof
  Induct >> rw[] >> gvs[]
QED

(* Putting back the unique function of a name changes nothing. *)
Theorem replace_fn_unique_id:
  lookup_unique_function name fns = SOME fn ==> replace_fn name fn fns = fns
Proof
  simp[lookup_unique_function_def, AllCaseEqs(), replace_fn_def] >>
  Induct_on `fns` >> rw[] >> gvs[map_replace_filter_nil]
QED

Theorem unit_with_fns_id[simp]:
  unit_with_fns unit unit.cu_context.ctx_functions = unit
Proof
  simp[unit_with_fns_def, venomCompilerTypesTheory.compilation_unit_component_equality,
       venom_context_component_equality]
QED

Theorem fn_data_label_operand_value[local]:
  fn_data_label_operand inst l ==> MEM (Label l) (inst_value_operands inst)
Proof
  rw[fn_data_label_operand_def] >> simp[inst_value_operands_def]
QED

Theorem o1_ctx_shape_at_replace:
  o1_ctx_shape_at shape ctx /\ o1_fn_shape_at shape ctx g /\ g.fn_name = name /\
  (!h id. MEM h ctx.ctx_functions /\ h.fn_name <> name /\
     MEM id (fn_ir_inst_ids g) ==> ~MEM id (fn_ir_inst_ids h)) ==>
  o1_ctx_shape_at shape (ctx with ctx_functions := replace_fn name g ctx.ctx_functions)
Proof
  simp[replace_fn_def] >> metis_tac[o1_ctx_shape_at_MAP_replace]
QED

(* ===== One function's schedule ===== *)

(* The sources of a label map are dead: original block labels of fn0 or
   fresh since s0, never the function's name or a reserved label, and
   gone from fn'. *)
Definition label_map_dead_def:
  label_map_dead s0 fn0 fn' label_map <=>
    EVERY (\e. (MEM (FST e) (fn_labels fn0) \/
                ~MEM (FST e) s0.irs_used_labels) /\
               FST e <> fn0.fn_name /\ ~reserved_label (FST e) /\
               ~MEM (FST e) (fn_labels fn')) label_map
End

Theorem observed_step_contract_at_shape[local]:
  rows_step_contract_with_shape shape R k rpolicy pass /\
  fn_pass_step rpolicy pass observed s fn out /\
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
  qpat_x_assum `rows_step_contract_with_shape _ _ _ _ _`
    (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `o1_fn_shape_at shape unit.cu_context out.fpo_function` by
    metis_tac[o1_fn_shape_at_ctx_eq] >>
  simp[unit_with_fns_def] >> irule o1_ctx_shape_at_replace >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  simp[] >>
  drule fresh_inst_ids_separate >>
  disch_then (qspec_then `unit` mp_tac) >>
  fs[fn_pass_step_def, unit_with_fns_def, replace_fn_def] >> metis_tac[]
QED

Theorem step_map_dead_after_fold_at[local]:
  fn_pass_step rpolicy pass observed s fn out /\
  o1_fn_shape_at shape ctx fn /\
  label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
  (!l. MEM l (fn_labels fn) ==>
       MEM l (fn_labels fn0) \/ ~MEM l s0.irs_used_labels) /\
  fn.fn_name = fn0.fn_name /\
  (!l. MEM l (fn_labels final) ==>
       MEM l (fn_labels out.fpo_function) \/ ~MEM l out.fpo_supply.irs_used_labels) ==>
  label_map_dead s0 fn0 final out.fpo_label_map
Proof
  strip_tac >>
  `MEM fn observed.cu_context.ctx_functions`
    by (fs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
  `!l. MEM l (fn_labels fn) ==> MEM l out.fpo_supply.irs_used_labels`
    by (fs[fn_pass_step_def] >> metis_tac[unit_supply_member_label]) >>
  fs[label_map_dead_def, label_map_sources_ok_def, EVERY_MEM] >>
  rpt strip_tac
  >- metis_tac[o1_fn_shape_at_labels_not_reserved] >>
  metis_tac[fresh_labels_exclude_used_dead]
QED

Theorem schedule_fold_supply_labels:
  !passes unit s fn labels rels fn' labels' rels' s'.
    run_configured_fn_pass_fold runner rp passes unit s fn labels rels =
      SOME (fn',labels',rels',s') ==>
    list_subset s.irs_used_labels s'.irs_used_labels
Proof
  Induct
  >- simp[run_configured_fn_pass_fold_def, list_subset_def, EVERY_MEM] >>
  simp[run_configured_fn_pass_fold_def, AllCaseEqs()] >>
  rpt strip_tac >> fs[ir_supply_extends_def] >>
  metis_tac[list_subset_trans]
QED

Theorem replacement_supply_labels[local]:
  ir_supply_covers_unit s
    (unit_with_fns unit (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)) /\
  MEM fn.fn_name (ctx_fn_names unit.cu_context) /\ MEM l (fn_labels fn) ==>
  MEM l s.irs_used_labels
Proof
  strip_tac >>
  `MEM fn (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)` by
    (fs[ctx_fn_names_def, MEM_MAP, replace_fn_def] >> metis_tac[]) >>
  irule unit_supply_member_label >>
  qexistsl_tac [`fn`, `unit_with_fns unit
    (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)`] >>
  simp[unit_with_fns_def]
QED

Theorem run_configured_fn_pass_fold_chain_at[local]:
  !passes k s fn label_map rels fn' label_map' rels' s' s0 fn0.
    rows_step_contracts_from_with_shape shape R rpolicy k passes /\ R k fn /\
    EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
    run_configured_fn_pass_fold execute_configured_fn_pass rpolicy passes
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
      label_map' = label_map ++ new /\
      rels' = rels ++ FLAT rs /\ LENGTH rs = LENGTH passes /\
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
           ir_supply_inst_ok sj /\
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
  Induct
  >- (rpt gen_tac >> simp[run_configured_fn_pass_fold_def] >>
      strip_tac >> gvs[] >>
      qexistsl_tac [`[fn]`, `[]`] >>
      simp[fn_chain_def, label_map_dead_def, list_subset_def, EVERY_MEM] >>
      fs[unit_with_fns_def, replace_fn_def] >>
      metis_tac[covers_unit_replacement_inst_ids, replacement_supply_labels,
                unit_with_fns_def, replace_fn_def]) >>
  pop_assum (mk_asm "ih") >>
  rpt gen_tac >> pure_rewrite_tac[rows_step_contracts_from_with_shape_def] >>
  strip_tac >>
  drule run_configured_fn_pass_fold_cons_step >>
  impl_tac >- gvs[unit_with_fns_def, replace_fn_def] >>
  strip_tac >>
  `observed = unit_with_fns unit
     (replace_fn fn.fn_name fn unit.cu_context.ctx_functions)` by
    simp[unit_with_fns_def, replace_fn_def] >>
  drule_all observed_step_contract_at_shape >> strip_tac >>
  `out.fpo_function.fn_name = fn.fn_name /\
   list_subset s.irs_used_labels out.fpo_supply.irs_used_labels /\
   list_subset s.irs_used_inst_ids out.fpo_supply.irs_used_inst_ids` by
    fs[fn_pass_step_def, ir_supply_extends_def] >>
  `!l. MEM l (fn_labels out.fpo_function) ==>
       MEM l (fn_labels fn0) \/ ~MEM l s0.irs_used_labels` by
    (fs[fresh_names_ok_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `list_subset s0.irs_used_labels out.fpo_supply.irs_used_labels` by
    metis_tac[list_subset_trans] >>
  `MEM out.fpo_function.fn_name (ctx_fn_names unit.cu_context) /\
   out.fpo_function.fn_name = fn0.fn_name` by (asm_x "ih" kall_tac >> metis_tac[]) >>
  `ir_supply_covers_unit out.fpo_supply
     (unit_with_fns unit
        (replace_fn fn0.fn_name out.fpo_function unit.cu_context.ctx_functions))`
    by gvs[unit_with_fns_def, replace_fn_def] >>
  `!h id. MEM h unit.cu_context.ctx_functions /\
     h.fn_name <> out.fpo_function.fn_name /\
     MEM id (fn_ir_inst_ids out.fpo_function) ==> ~MEM id (fn_ir_inst_ids h)`
    by (drule fresh_inst_ids_separate >>
        disch_then (qspec_then `unit` mp_tac) >>
        fs[unit_with_fns_def, replace_fn_def] >> metis_tac[]) >>
  `!l. MEM l (fn_labels fn') ==>
       MEM l (fn_labels out.fpo_function) \/ ~MEM l out.fpo_supply.irs_used_labels` by
    (asm "ih" (drule_at (Pos (el 4))) >>
     disch_then (qspecl_then [`SUC k`, `out.fpo_supply`, `out.fpo_function`] mp_tac) >>
     simp[list_subset_def, EVERY_MEM] >>
     rpt strip_tac >>
     drule fn_chain_length >> strip_tac >>
     `fs <> []` by (Cases_on `fs` >> fs[]) >>
     metis_tac[MEM_LAST_NOT_NIL]) >>
  asm_x "ih" (drule_at (Pos (el 4))) >>
  disch_then (qspecl_then [`SUC k`, `s0`, `fn0`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`tail`, `tail_obs`, `tail_map`, `tail_rs`] strip_assume_tac) >>
  `label_map_dead s0 fn0 fn' out.fpo_label_map` by
    (drule_all step_map_dead_after_fold_at >> simp[]) >>
  `list_subset s.irs_used_inst_ids s'.irs_used_inst_ids` by
    metis_tac[list_subset_trans] >>
  `!id. MEM id (fn_ir_inst_ids fn) ==> MEM id s'.irs_used_inst_ids` by
    (qpat_x_assum `list_subset s.irs_used_inst_ids s'.irs_used_inst_ids` mp_tac >>
     fs[list_subset_def, EVERY_MEM, unit_with_fns_def, replace_fn_def] >>
     metis_tac[covers_unit_replacement_inst_ids]) >>
  `!l. MEM l (fn_labels fn) ==> MEM l s'.irs_used_labels` by
    (qpat_x_assum `run_configured_fn_pass_fold _ _ (_::_) _ _ _ _ _ = _`
       (mp_tac o MATCH_MP schedule_fold_supply_labels) >>
     rpt strip_tac >>
     fs[list_subset_def, EVERY_MEM] >> metis_tac[replacement_supply_labels]) >>
  `tail <> []` by (drule fn_chain_length >> Cases_on `tail` >> simp[]) >>
  Cases_on `tail` >- fs[] >>
  rename1 `fn_chain rpolicy passes out.fpo_supply (_::rest) tail_obs` >>
  qexistsl_tac [`fn::out.fpo_function::rest`, `observed::tail_obs`,
               `out.fpo_label_map ++ tail_map`,
               `(resolved ++ out.fpo_data_relabels)::tail_rs`] >>
  gvs[APPEND_ASSOC, label_map_dead_def, LAST_DEF] >>
  conj_tac
  >- (simp[fn_chain_def] >> metis_tac[]) >>
  rpt conj_tac
  >- (Cases >> simp[] >> metis_tac[])
  >- (Cases >> simp[] >> fs[])
  >- (Cases >> fs[arithmeticTheory.ADD_CLAUSES] >>
      metis_tac[arithmeticTheory.ADD_COMM])
  >- (qpat_x_assum `!f id. _ ==> _ \/ ~MEM id out.fpo_supply.irs_used_inst_ids`
        mp_tac >>
      qpat_x_assum `fresh_names_ok s fn out.fpo_function` mp_tac >>
      qpat_x_assum `list_subset s.irs_used_inst_ids out.fpo_supply.irs_used_inst_ids` mp_tac >>
      rpt (pop_assum kall_tac) >>
      simp[fresh_names_ok_def, list_subset_def, EVERY_MEM] >> metis_tac[])
  >- (qpat_x_assum `!f id. _ ==> MEM id s'.irs_used_inst_ids` mp_tac >>
      qpat_x_assum `!id. MEM id (fn_ir_inst_ids fn) ==> MEM id s'.irs_used_inst_ids` mp_tac >>
      rpt (pop_assum kall_tac) >> metis_tac[]) >>
  qpat_x_assum `!f l. _ ==> (_ \/ _) /\ MEM l s'.irs_used_labels` mp_tac >>
  qpat_x_assum `!l. MEM l (fn_labels fn) ==> _ \/ _` mp_tac >>
  qpat_x_assum `!l. MEM l (fn_labels fn) ==> MEM l s'.irs_used_labels` mp_tac >>
  rpt (pop_assum kall_tac) >> metis_tac[]
QED

Theorem label_map_dead_no_refs_o2[local]:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s0 unit /\
  lookup_unique_function fn0.fn_name unit.cu_context.ctx_functions = SOME fn0 /\
  o1_fn_shape_at ShapeO2 unit.cu_context fn' /\ fn'.fn_name = fn0.fn_name /\
  label_map_dead s0 fn0 fn' label_map /\
  (!ds. MEM ds unit.cu_data_segment ==>
        ~MEM ds.ds_label (unit_label_namespace unit)) /\
  (!g inst l.
     MEM g (replace_fn fn0.fn_name fn' unit.cu_context.ctx_functions) /\
     MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
     l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) /\
  MEM g (replace_fn fn0.fn_name fn' unit.cu_context.ctx_functions) /\
  MEM inst (fn_insts g) /\ MEM (Label l) inst.inst_operands ==>
  ~MEM l (MAP FST label_map)
Proof
  strip_tac >> Cases_on `MEM l (MAP FST label_map)` >> simp[] >>
  `fn_data_label_operand inst l` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`] dead_sources_replacement_labels_at) >>
     fs[label_map_dead_def, replace_fn_def]) >>
  drule fn_data_label_operand_value >> strip_tac >>
  Cases_on `l = "code_end"`
  >- fs[fn_data_label_operand_def, reserved_label_def] >>
  `?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l` by metis_tac[] >>
  `MEM l (unit_ir_labels unit)` by metis_tac[unit_ir_labels_section] >>
  `MEM l s0.irs_used_labels` by
    fs[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM] >>
  drule lookup_unique_function_member >> strip_tac >>
  fs[MEM_MAP, label_map_dead_def, EVERY_MEM, MEM_unit_label_namespace] >> metis_tac[]
QED
(* No label operand of the candidate unit is a dead source. *)
Theorem label_map_dead_no_refs:
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_covers_unit s0 unit /\
  lookup_unique_function fn0.fn_name unit.cu_context.ctx_functions = SOME fn0 /\
  o1_fn_shape unit.cu_context fn' /\ fn'.fn_name = fn0.fn_name /\
  label_map_dead s0 fn0 fn' label_map /\
  MEM g (replace_fn fn0.fn_name fn' unit.cu_context.ctx_functions) /\
  MEM inst (fn_insts g) /\ MEM (Label l) inst.inst_operands ==>
  ~MEM l (MAP FST label_map)
Proof
  rewrite_tac[label_map_dead_def, replace_fn_def] >>
  MATCH_ACCEPT_TAC dead_sources_replacement_no_refs
QED

Theorem scheduled_value_labels[local]:
  (!inst l. MEM inst (fn_insts (HD fs)) /\ MEM (Label l) (inst_value_operands inst) ==>
      P l) /\
  (!j inst l. SUC j < LENGTH fs /\
     MEM inst (fn_insts (EL (SUC j) fs)) /\
     MEM (Label l) (inst_value_operands inst) ==>
     l = "code_end" \/
     ?inst0. MEM inst0 (fn_insts (EL j fs)) /\
             MEM (Label l) (inst_value_operands inst0)) /\ P "code_end" ==>
  !f inst l. MEM f fs /\ MEM inst (fn_insts f) /\
             MEM (Label l) (inst_value_operands inst) ==> P l
Proof
  strip_tac >>
  `!j inst l. j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
              MEM (Label l) (inst_value_operands inst) ==> P l` by
    (Induct
     >- (Cases_on `fs` >> fs[] >> metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!j inst l. SUC j < LENGTH fs /\ _ ==> _`
       (drule_all_then strip_assume_tac) >> fs[] >>
     first_x_assum irule >>
     qexists_tac `inst0` >> simp[]) >>
  metis_tac[MEM_EL]
QED

Theorem scheduled_djmp_labels[local]:
  LENGTH fs = SUC (LENGTH rs) /\
  (!j inst sel ops l.
     j < LENGTH rs /\ MEM inst (fn_insts (EL (SUC j) fs)) /\
     inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
     MEM (Label l) ops ==>
     ?inst0 sel0 ops0 l0.
       MEM inst0 (fn_insts (EL j fs)) /\ inst0.inst_opcode = DJMP /\
       inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
       l = relabel_label (EL j rs) l0) ==>
  !j inst sel ops l.
     j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
     inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
     MEM (Label l) ops ==>
     ?inst0 sel0 ops0 l0.
       MEM inst0 (fn_insts (HD fs)) /\ inst0.inst_opcode = DJMP /\
       inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
       l = relabel_label (FLAT (TAKE j rs)) l0
Proof
  strip_tac >> Induct
  >- (Cases_on `fs` >> fs[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `j < LENGTH rs` by simp[] >>
  `j < LENGTH fs` by simp[] >>
  qpat_x_assum `!j inst sel ops l. j < LENGTH rs /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `TAKE (SUC j) rs = TAKE j rs ++ [EL j rs]` by
    metis_tac[SNOC_EL_TAKE, SNOC_APPEND] >>
  simp[FLAT_APPEND, relabel_label_append] >> metis_tac[]
QED

Theorem scheduled_data_steps[local]:
  fn_chain rp passes s fs obs /\
  EVERY (\u. o1_ctx_shape_at ShapeO2 u.cu_context) obs /\
  EVERY (pass_data_refs_ok rp) passes /\
  (!j. j < LENGTH passes ==>
     ?sj out resolved.
       fn_pass_step rp (EL j passes) (EL j obs) sj (EL j fs) out /\
       ir_supply_inst_ok sj /\
       out.fpo_function = EL (SUC j) fs /\
       resolve_label_map out.fpo_label_map = SOME resolved /\
       EL j rs = resolved ++ out.fpo_data_relabels) ==>
  !j. j < LENGTH passes ==>
     (!inst l. MEM inst (fn_insts (EL (SUC j) fs)) /\
               MEM (Label l) (inst_value_operands inst) ==>
        l = "code_end" \/
        ?inst0. MEM inst0 (fn_insts (EL j fs)) /\
                MEM (Label l) (inst_value_operands inst0)) /\
     (!inst sel ops l.
        MEM inst (fn_insts (EL (SUC j) fs)) /\ inst.inst_opcode = DJMP /\
        inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
        ?inst0 sel0 ops0 l0.
          MEM inst0 (fn_insts (EL j fs)) /\ inst0.inst_opcode = DJMP /\
          inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
          l = relabel_label (EL j rs) l0) /\
     EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\ FST e <> (EL j fs).fn_name)
       (EL j rs)
Proof
  strip_tac >> drule fn_chain_length >> strip_tac >>
  qx_gen_tac `j` >> strip_tac >>
  `pass_data_refs_ok rp (EL j passes) /\
   o1_ctx_shape_at ShapeO2 (EL j obs).cu_context` by
    fs[EVERY_EL] >>
  qpat_x_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
    (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `pass_data_refs_ok _ _`
    (mp_tac o REWRITE_RULE [pass_data_refs_ok_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  gvs[] >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem section_labels_disjoint_replacement[local]:
  ir_supply_covers_unit s unit /\ unit_data_refs_ok unit /\
  (!l. MEM l (fn_labels fn') ==> MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\
  MEM fn unit.cu_context.ctx_functions /\ MEM ds unit.cu_data_segment ==>
  !f. MEM f (replace_fn name fn' unit.cu_context.ctx_functions) ==>
      ~MEM ds.ds_label (fn_labels f)
Proof
  strip_tac >>
  `MEM ds.ds_label s.irs_used_labels` by
    (fs[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM] >>
     metis_tac[unit_ir_labels_section]) >>
  `~MEM ds.ds_label (unit_label_namespace unit)` by fs[unit_data_refs_ok_def] >>
  rpt strip_tac >> fs[replace_fn_def] >> drule MEM_MAP_replace_fn >>
  fs[MEM_unit_label_namespace] >> metis_tac[]
QED

Theorem replacement_djmp_refs[local]:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_covers_unit s unit /\
  MEM fn unit.cu_context.ctx_functions /\
  (!g l. MEM g fs /\ MEM l (fn_labels g) ==>
    MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels) /\
  LENGTH fs = SUC (LENGTH rs) /\
  (!j. j < LENGTH rs ==>
     EVERY (\e. MEM (FST e) (fn_labels (EL j fs))) (EL j rs)) /\
  (!j inst sel ops l.
     j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
     inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
     MEM (Label l) ops ==>
     ?inst0 sel0 ops0 l0.
       MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
       inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
       l = relabel_label (FLAT (TAKE j rs)) l0) /\
  next.cu_context.ctx_functions = replace_fn fn.fn_name (LAST fs) unit.cu_context.ctx_functions /\
  next.cu_data_segment = (apply_unit_data_relabels (FLAT rs) unit).cu_data_segment ==>
  !l. ctx_djmp_listed next.cu_context l ==> MEM l (unit_data_label_refs next)
Proof
  strip_tac >> pure_rewrite_tac[ctx_djmp_listed_def, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM g next.cu_context.ctx_functions` >>
  `!l. ctx_djmp_listed unit.cu_context l ==> MEM l (unit_data_label_refs unit)`
    by fs[unit_data_refs_ok_def] >>
  `unit_data_label_refs next = MAP (relabel_label (FLAT rs)) (unit_data_label_refs unit)`
    by (pure_rewrite_tac[GSYM apply_unit_data_relabels_refs] >>
        simp[unit_data_label_refs_def]) >>
  qpat_x_assum `unit_data_label_refs next = _` (fn th => REWRITE_TAC [th, MEM_MAP]) >>
  qpat_x_assum `MEM g next.cu_context.ctx_functions` mp_tac >>
  simp[replace_fn_def] >> disch_then (strip_assume_tac o MATCH_MP MEM_MAP_replace_fn)
  >- (`LAST fs = EL (LENGTH rs) fs` by
       (Cases_on `fs` >> fs[LAST_EL]) >>
      `LENGTH rs < LENGTH fs` by simp[] >>
      qpat_x_assum `!j inst sel ops l. j < LENGTH fs /\ _ ==> _`
        (qspecl_then [`LENGTH rs`,`inst`,`sel`,`ops`,`l`] mp_tac) >>
      gvs[TAKE_LENGTH_ID] >> strip_tac >>
      qexists_tac `l0` >> simp[] >>
      qpat_x_assum `!l. ctx_djmp_listed _ l ==> _` irule >>
      simp[ctx_djmp_listed_def] >> metis_tac[]) >>
  `MEM l (fn_labels g)` by metis_tac[original_djmp_block_label] >>
  `~MEM l (MAP FST (FLAT rs))` by
    (spose_not_then (strip_assume_tac o REWRITE_RULE [MEM_MAP, MEM_FLAT]) >>
     qpat_x_assum `MEM _ rs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `k < LENGTH rs` >> gvs[] >>
     rename1 `MEM entry (EL k rs)` >>
     `MEM (FST entry) (fn_labels (EL k fs))` by fs[EVERY_MEM] >>
     `MEM (EL k fs) fs` by (irule EL_MEM >> simp[]) >>
     `MEM (FST entry) s.irs_used_labels` by metis_tac[unit_supply_member_label] >>
     `g <> fn` by metis_tac[] >>
     `ALL_DISTINCT (unit_label_namespace unit)` by fs[unit_labels_wf_def] >>
     metis_tac[unit_distinct_function_labels]) >>
  `ctx_djmp_listed unit.cu_context l` by
    (simp[ctx_djmp_listed_def] >> metis_tac[]) >>
  qexists_tac `l` >> simp[relabel_label_avoids_sources] >>
  qpat_x_assum `!l. ctx_djmp_listed _ l ==> _`
    (qspec_then `l` mp_tac) >> simp[]
QED

Theorem run_configured_fn_passes_decomp_at:
  rows_step_contracts_from_with_shape shape R rpolicy 0 passes /\
  EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
  (!fn. lookup_unique_function name unit.cu_context.ctx_functions = SOME fn ==>
        R 0 fn) /\
  run_configured_fn_passes execute_configured_fn_pass rpolicy passes name
    unit s = SOME (unit', s') /\
  o1_ctx_shape_at shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s /\
  (shape = ShapeO2 ==>
     unit_labels_wf unit /\ unit_data_refs_ok unit /\
     EVERY (pass_data_refs_ok rpolicy) passes) ==>
  ?fn fs obs.
    lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\
    fn_chain rpolicy passes s fs obs /\ HD fs = fn /\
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
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
           ir_supply_inst_ok sj /\
           out.fpo_function = EL (SUC j) fs /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL j rs = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\ FST e <> name)
             (EL j rs)) /\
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
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `o1_fn_shape_at shape unit.cu_context fn`
    by fs[o1_ctx_shape_at_components, EVERY_MEM] >>
  `MEM fn.fn_name (ctx_fn_names unit.cu_context)`
    by (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `R 0 fn` by metis_tac[] >>
  drule_at (Pos (el 4))
    run_configured_fn_pass_fold_chain_at >>
  disch_then (qspecl_then [`shape`,`R`,`0`,`s`,`fn`] mp_tac) >>
  simp[list_subset_def, EVERY_MEM, replace_fn_unique_id] >>
  (impl_tac >- (rpt strip_tac >>
    `ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids unit.cu_context.ctx_functions))`
      by fs[o1_ctx_shape_at_components, ctx_inst_ids_distinct_ir_ids] >>
    metis_tac[distinct_flat_map_members_disjoint])) >>
  disch_then (qx_choosel_then [`fs`,`obs`,`rs`] strip_assume_tac) >>
  drule replace_unique_function_MAP >> strip_tac >>
  drule fn_chain_length >> strip_tac >>
  `fs <> []` by (Cases_on `fs` >> fs[]) >>
  `!f. MEM f fs ==> f.fn_name = name` by (drule fn_chain_names >> simp[EVERY_MEM]) >>
  `MEM (LAST fs) fs` by simp[MEM_LAST_NOT_NIL] >>
  `o1_fn_shape_at shape unit.cu_context fn'` by metis_tac[] >>
  `EVERY (\u. o1_ctx_shape_at shape u.cu_context) obs` by simp[EVERY_MEM] >>
  `shape = ShapeO2 ==>
     (!f inst l. MEM f fs /\ MEM inst (fn_insts f) /\
        MEM (Label l) (inst_value_operands inst) ==>
        l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) /\
     (!j inst sel ops l. j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
        inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
        MEM (Label l) ops ==>
        ?inst0 sel0 ops0 l0.
          MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
          inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
          l = relabel_label (FLAT (TAKE j rs)) l0) /\
     (!g inst l. MEM g (replace_fn name fn' unit.cu_context.ctx_functions) /\
        MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
        l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) /\
     (!j. j < LENGTH rs ==>
        EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\ FST e <> name)
          (EL j rs))` by
    (strip_tac >>
     `unit_data_refs_ok unit /\ EVERY (pass_data_refs_ok rpolicy) passes`
       by (qpat_assum `shape = ShapeO2 ==> _` mp_tac >> simp[]) >>
     mp_tac (Q.INST [`rp` |-> `rpolicy`, `passes` |-> `passes`,
       `s` |-> `s`, `fs` |-> `fs`, `obs` |-> `obs`, `rs` |-> `rs`]
       scheduled_data_steps) >>
     (impl_tac >-
       (qpat_assum `shape = ShapeO2` (pure_rewrite_tac o single o GSYM) >>
        rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
     `!f inst l. MEM f fs /\ MEM inst (fn_insts f) /\
                 MEM (Label l) (inst_value_operands inst) ==>
                 l = "code_end" \/
                 ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l` by
       (mp_tac (Q.INST [`fs` |-> `fs`,
           `P` |-> `\l. l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l`]
           scheduled_value_labels) >>
        BETA_TAC >> (impl_tac >- (simp[] >> conj_tac
        >- (fs[unit_data_refs_ok_def] >> metis_tac[]) >>
        rpt strip_tac >>
        `j < LENGTH passes` by fs[] >>
        qpat_x_assum `!j. j < LENGTH passes ==> (!inst l. _) /\ _`
          (qspec_then `j` mp_tac) >>
        simp[] >> strip_tac >> first_x_assum drule_all >> simp[])) >>
        disch_then ACCEPT_TAC) >>
     `!j inst sel ops l. j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
          inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
          MEM (Label l) ops ==>
          ?inst0 sel0 ops0 l0.
            MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
            inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
            l = relabel_label (FLAT (TAKE j rs)) l0` by
       (mp_tac (Q.INST [`fs` |-> `fs`, `rs` |-> `rs`] scheduled_djmp_labels) >>
        (impl_tac >- (simp[] >>
        rpt strip_tac >>
        `j < LENGTH passes` by fs[] >>
        qpat_x_assum `!j. j < LENGTH passes ==> (!inst l. _) /\ _`
          (qspec_then `j` mp_tac) >>
        simp[] >> strip_tac >> first_x_assum drule_all >> simp[])) >>
        simp[]) >>
     `!g inst l. MEM g (replace_fn name fn' unit.cu_context.ctx_functions) /\
                  MEM inst (fn_insts g) /\ MEM (Label l) (inst_value_operands inst) ==>
                  l = "code_end" \/
                  ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l` by
       (rpt gen_tac >> strip_tac >>
        fs[replace_fn_def] >> drule MEM_MAP_replace_fn >> strip_tac >>
        fs[unit_data_refs_ok_def] >> metis_tac[]) >>
     `!j. j < LENGTH rs ==>
         EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\ FST e <> name) (EL j rs)` by
       (rpt strip_tac >>
        `j < LENGTH passes` by simp[] >>
        `MEM (EL j fs) fs` by (irule EL_MEM >> simp[]) >>
        `((EL j fs).fn_name = name)` by simp[] >>
        qpat_x_assum `!j. j < LENGTH passes ==> (!inst l. _) /\ _`
          (qspec_then `j` mp_tac) >> simp[]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!g inst l. MEM g (replace_fn name fn' unit.cu_context.ctx_functions) /\
               MEM inst (fn_insts g) /\ MEM (Label l) inst.inst_operands ==>
               ~MEM l (MAP FST labels)` by
    (rpt gen_tac >> strip_tac >>
     `lookup_unique_function fn.fn_name unit.cu_context.ctx_functions = SOME fn` by simp[] >>
     `fn'.fn_name = fn.fn_name` by metis_tac[] >>
     `MEM g (replace_fn fn.fn_name fn' unit.cu_context.ctx_functions)` by simp[] >>
     Cases_on `shape`
     >- (fs[o1_ctx_shape_at_o1, o1_fn_shape_at_o1] >>
         drule_all label_map_dead_no_refs >> simp[]) >>
     qpat_assum `ShapeO2 = ShapeO2 ==> unit_labels_wf unit /\ _`
       (strip_assume_tac o REWRITE_RULE []) >>
     qpat_assum `ShapeO2 = ShapeO2 ==> (!f inst l. _) /\ _`
       (strip_assume_tac o REWRITE_RULE []) >>
     `!ds. MEM ds unit.cu_data_segment ==> ~MEM ds.ds_label (unit_label_namespace unit)`
       by fs[unit_data_refs_ok_def] >>
     mp_tac (Q.INST [`unit` |-> `unit`, `s0` |-> `s`, `fn0` |-> `fn`,
       `fn'` |-> `fn'`, `g` |-> `g`, `inst` |-> `inst`, `l` |-> `l`]
       (Q.ISPEC `labels : (string # string) list`
         (Q.GEN `label_map` label_map_dead_no_refs_o2))) >>
     (impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then ACCEPT_TAC) >>
  `mapped.cu_context = unit.cu_context with ctx_functions :=
      replace_fn name fn' unit.cu_context.ctx_functions`
    by (drule apply_unit_label_map_context >>
        simp[replace_fn_def] >> metis_tac[replace_fn_def]) >>
  `unit'.cu_context = unit.cu_context with ctx_functions :=
      replace_fn name (LAST fs) unit.cu_context.ctx_functions`
    by fs[apply_unit_data_relabels_context] >>
  `unit'.cu_data_segment =
    (apply_unit_data_relabels (FLAT rs) unit).cu_data_segment`
    by fs[apply_unit_data_relabels_items] >>
  qpat_x_assum `unit' = _` (pure_rewrite_tac o single o GSYM) >>
  qexistsl_tac [`fs`,`obs`] >>
  simp[list_subset_def, EVERY_MEM] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  strip_tac >>
  qpat_assum `shape = ShapeO2 ==> unit_labels_wf unit /\ _`
    (fn th => mp_tac th >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
  qpat_assum `shape = ShapeO2 ==> (!f inst l. _) /\ _`
    (fn th => mp_tac th >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
  `o1_ctx_shape_at ShapeO2 unit.cu_context /\
   o1_fn_shape_at ShapeO2 unit.cu_context fn'` by metis_tac[] >>
  `!l. ctx_djmp_listed unit'.cu_context l ==> MEM l (unit_data_label_refs unit')` by
    (mp_tac (Q.INST [`unit` |-> `unit`, `next` |-> `unit'`, `s` |-> `s`,
      `fn` |-> `fn`, `fs` |-> `fs`, `rs` |-> `rs`] replacement_djmp_refs) >>
     (impl_tac >- (
       `!g l. MEM g fs /\ MEM l (fn_labels g) ==>
              MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels` by
         (rpt gen_tac >> strip_tac >>
          qpat_x_assum `!f l. MEM f fs /\ _ ==> (_ \/ _) /\ _`
            (drule_all_then strip_assume_tac) >> simp[]) >>
       `!j. j < LENGTH rs ==>
         EVERY (\e. MEM (FST e) (fn_labels (EL j fs))) (EL j rs)` by
         (rpt gen_tac >> strip_tac >> fs[EVERY_MEM]) >>
       asm_rewrite_tac[] >> simp[])) >>
     disch_then ACCEPT_TAC) >>
  `!l. reserved_label l ==> ~MEM l (unit_label_namespace unit')` by
    (pure_rewrite_tac[MEM_unit_label_namespace] >> rpt gen_tac >> strip_tac >>
     spose_not_then strip_assume_tac >>
     qpat_x_assum `MEM _ unit'.cu_context.ctx_functions` mp_tac >>
     simp[replace_fn_def] >>
     disch_then (strip_assume_tac o MATCH_MP MEM_MAP_replace_fn) >>
     fs[o1_ctx_shape_at_components, EVERY_MEM] >>
     metis_tac[o1_fn_shape_at_labels_not_reserved]) >>
  `MAP (\ds. ds.ds_label) unit'.cu_data_segment =
    MAP (\ds. ds.ds_label) unit.cu_data_segment` by
    metis_tac[apply_unit_data_relabels_headers] >>
  `!l. (?ds. MEM ds unit'.cu_data_segment /\ ds.ds_label = l) <=>
         (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)` by
    (qx_gen_tac `l` >>
     qpat_x_assum `MAP _ unit'.cu_data_segment = MAP _ unit.cu_data_segment`
       (mp_tac o AP_TERM (Term `MEM (l:string)`)) >>
     rpt (pop_assum kall_tac) >> simp[MEM_MAP] >> metis_tac[]) >>
  `!l. (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) ==>
       ~MEM l (unit_label_namespace unit') /\ l <> "code_end" /\ l <> "revert"` by
    (rpt gen_tac >> strip_tac >>
     `!l. MEM l (fn_labels fn') ==> MEM l (fn_labels fn) \/ ~MEM l s.irs_used_labels`
       by (qx_gen_tac `label` >> strip_tac >>
           qpat_x_assum `!f l. MEM f fs /\ _ ==> (_ \/ _) /\ _`
             (qspecl_then [`LAST fs`,`label`] mp_tac) >> simp[]) >>
     `!g. MEM g (replace_fn name fn' unit.cu_context.ctx_functions) ==>
          ~MEM ds.ds_label (fn_labels g)` by
       (mp_tac (Q.INST [`s` |-> `s`, `unit` |-> `unit`, `fn` |-> `fn`,
          `fn'` |-> `fn'`, `ds` |-> `ds`, `name` |-> `name`]
          section_labels_disjoint_replacement) >> simp[]) >>
     qpat_x_assum `ds.ds_label = l` (SUBST_ALL_TAC o SYM) >> conj_tac
     >- (pure_rewrite_tac[MEM_unit_label_namespace] >>
         spose_not_then strip_assume_tac >>
         rename1 `MEM g unit'.cu_context.ctx_functions` >>
         `MEM g (replace_fn name fn' unit.cu_context.ctx_functions)` by
           (qpat_assum `unit'.cu_context = _`
              (fn th => qpat_x_assum `MEM g unit'.cu_context.ctx_functions`
                (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
         qpat_x_assum `!g. MEM g (replace_fn _ _ _) ==> _`
           (qspec_then `g` mp_tac) >> simp[]) >>
     qpat_x_assum `unit_data_refs_ok unit`
       (strip_assume_tac o REWRITE_RULE [unit_data_refs_ok_def]) >>
     qpat_x_assum `!ds. MEM ds unit.cu_data_segment ==> _` drule >> simp[]) >>
  `~MEM "code_end" (unit_label_namespace unit') /\
   ~MEM "revert" (unit_label_namespace unit')` by
    (qpat_x_assum `!l. reserved_label l ==> _`
       (fn th => mp_tac (Q.SPEC `"code_end"` th) >> mp_tac (Q.SPEC `"revert"` th)) >>
     simp[reserved_label_def]) >>
  `!ds. MEM ds unit'.cu_data_segment ==>
     ~MEM ds.ds_label (unit_label_namespace unit') /\
     ds.ds_label <> "code_end" /\ ds.ds_label <> "revert"` by
    (qx_gen_tac `section` >> strip_tac >>
     qpat_x_assum `!l. (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) ==> _`
       (qspec_then `section.ds_label` mp_tac) >>
     qpat_x_assum `!l. (?ds. MEM ds unit'.cu_data_segment /\ ds.ds_label = l) <=>
                       (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)`
       (qspec_then `section.ds_label` mp_tac) >>
     qpat_x_assum `MEM section unit'.cu_data_segment` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]) >>
  `unit_data_refs_ok unit'` by
    (pure_rewrite_tac [unit_data_refs_ok_def] >>
     (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC))
     >- fs[unit_data_refs_ok_def]
     >> rpt gen_tac >> strip_tac >>
     rename1 `MEM g unit'.cu_context.ctx_functions` >>
     `MEM g (replace_fn name fn' unit.cu_context.ctx_functions)` by
       (qpat_assum `unit'.cu_context = _`
          (fn th => qpat_x_assum `MEM g unit'.cu_context.ctx_functions`
            (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
     qpat_x_assum `!g inst l. MEM g (replace_fn _ _ _) /\ _ /\ MEM (Label l) (inst_value_operands _) ==> _`
       (drule_all_then strip_assume_tac)
     >- (qpat_x_assum `~MEM "code_end" (unit_label_namespace unit')` mp_tac >>
         simp[])
     >> qpat_x_assum `!l. (?ds. MEM ds unit'.cu_data_segment /\ ds.ds_label = l) <=>
                           (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)`
          (qspec_then `l` mp_tac) >>
     qpat_x_assum `!l. (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) ==> _`
       (qspec_then `l` mp_tac) >>
     qpat_x_assum `MEM _ unit.cu_data_segment` mp_tac >>
     qpat_x_assum `_.ds_label = l` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]) >>
  qexists_tac `rs` >>
  simp[list_subset_def, EVERY_MEM] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC)
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
        (qspec_then `j` mp_tac) >>
      impl_tac >- simp[] >>
      strip_tac >>
      qexistsl_tac [`sj`,`out`,`resolved`] >> simp[EVERY_MEM] >>
      conj_tac
      >- (qpat_assum `!k. k < LENGTH obs ==> _` (qspec_then `j` mp_tac) >>
          impl_tac >- simp[] >>
          disch_then (fn th => qpat_assum `fn_pass_step _ _ _ _ _ _`
            (ACCEPT_TAC o REWRITE_RULE [th]))) >>
      qpat_assum `!k. k < LENGTH rs ==> EVERY _ _` (qspec_then `j` mp_tac) >>
      impl_tac >- simp[] >>
      qpat_assum `EL j rs = resolved ++ out.fpo_data_relabels` (fn th =>
        pure_rewrite_tac[th, EVERY_MEM, MEM_APPEND] >> simp[])) >>
  qpat_assum `!j inst sel ops l. j < LENGTH fs /\ _ ==> _` mp_tac >> simp[]
QED

Theorem run_configured_fn_passes_decomp:
  rows_step_contracts_from R rpolicy 0 passes /\
  EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
  (!fn. lookup_unique_function name unit.cu_context.ctx_functions = SOME fn ==>
        R 0 fn) /\
  run_configured_fn_passes execute_configured_fn_pass rpolicy passes name
    unit s = SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s ==>
  ?fn fs obs.
    lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\
    fn_chain rpolicy passes s fs obs /\ HD fs = fn /\
    (!k. k < LENGTH obs ==>
         EL k obs =
         unit_with_fns unit
           (replace_fn name (EL k fs) unit.cu_context.ctx_functions)) /\
    EVERY (o1_fn_shape unit.cu_context) fs /\
    (!j. j < LENGTH fs ==> R j (EL j fs)) /\
    EVERY (\u. o1_ctx_shape u.cu_context) obs /\
    list_subset s.irs_used_inst_ids s'.irs_used_inst_ids /\
    (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
      MEM id (fn_ir_inst_ids fn) \/ ~MEM id s.irs_used_inst_ids) /\
    (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
      MEM id s'.irs_used_inst_ids) /\
    unit'.cu_context =
      unit.cu_context with ctx_functions :=
        replace_fn name (LAST fs) unit.cu_context.ctx_functions /\
    unit_labels_wf unit' /\ ir_supply_inst_ok s'
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] run_configured_fn_passes_decomp_at) >>
  simp[rows_step_contracts_from_with_shape_o1]
QED

