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
  o2IdleFwdTexts mem2varDefs o2ScheduleDecomp o2ScheduleDataStages
  o2ScheduleLabelHistory o2ScheduleRelabel o1PartialSchedule
  o1FnScheduleDecomp o1FnScheduleDecompHelpers fnScheduleRowContract
  o1PassContract o2PassContract o2PassDataRefs o2DataLabelRefs o2DataLayout
  o2FnRowCheck o2UnitShapeDefs unitShapeDefs fnScheduleContextShape
  venomFnScheduleRunner venomPipelineRunner venomPassDispatcher
  venomPassSchedule venomCompilerWf venomCompilerTypes venomWf venomInst
  irSupply list rich_list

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
  cheat
QED

Theorem step_runner_gives_ordinary:
  !rpolicy.
    step_runner_gives (\pass fn fn'. T) execute_configured_fn_pass rpolicy
Proof
  cheat
QED

(* The contracts already proved serve any fact. *)
Theorem rows_step_contract_if_of_ordinary:
  !fact shape R k rpolicy pass.
    rows_step_contract_with_shape shape R k rpolicy pass ==>
    rows_step_contract_if fact shape R k rpolicy pass
Proof
  cheat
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
  cheat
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
  cheat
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
  cheat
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
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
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
  cheat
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
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
           out.fpo_function = EL (SUC j) fs /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL j rs = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL j fs))) (EL j rs)) /\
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
  cheat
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
  cheat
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
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
         (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
         MEM l s'.irs_used_labels) /\
      next.cu_data_segment =
        (apply_unit_data_relabels (FLAT rs) current).cu_data_segment /\
      list_subset s.irs_used_labels s'.irs_used_labels /\
      ir_supply_covers_unit s current)
Proof
  cheat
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
    chains_give fact passes original.cu_context order chains' /\
    unit_labels_wf final /\ unit_data_refs_ok final /\ ir_supply_inst_ok sf
Proof
  cheat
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
    chains_give fact passes u.cu_context names chains /\
    (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i)
Proof
  cheat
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
         ?obs sk out resolved.
           fn_pass_step rp (EL k passes) obs sk
             (EL i (stage k).ctx_functions) out /\
           out.fpo_function = EL i (stage (SUC k)).ctx_functions /\
           fact (EL k passes) (EL i (stage k).ctx_functions)
             out.fpo_function /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL i (relss k) = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL i (stage k).ctx_functions)) /\
                      (MEM (SND e) (fn_labels (EL i (stage k).ctx_functions)) \/
                       MEM (SND e) (fn_labels (EL i (stage (SUC k)).ctx_functions))))
             (EL i (relss k))) /\
      ctx_pass_stage rp (EL k passes) any_view (stage k) (stage (SUC k)) /\
      (callee_first names u.cu_context.ctx_functions ==>
       ctx_pass_stage rp (EL k passes)
         (walk_view_at ShapeO2 R rp (SUC k) (DROP (SUC k) passes))
         (stage k) (stage (SUC k))))
Proof
  cheat
QED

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
  cheat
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
  cheat
QED

(* o2_mem2var_step_shape and the clauses of row 9. *)
Theorem o2_mem2var_row_contract_if:
  !rpolicy.
    rows_step_contract_if first_o2_step_fact ShapeO2 o2_fn_row 8 rpolicy
      (CFP_Simple VP_Mem2Var)
Proof
  cheat
QED

(* Positions 23 and 24: the function returned is the one given, and rows 23,
   24 and 25 are the same row. *)
Theorem o2_ircf_row_contract_if:
  !rpolicy.
    rows_step_contract_if first_o2_step_fact ShapeO2 o2_fn_row 23 rpolicy
      (CFP_Simple VP_InternalReturnCopyForwarding)
Proof
  cheat
QED

Theorem o2_ricf_row_contract_if:
  !rpolicy.
    rows_step_contract_if first_o2_step_fact ShapeO2 o2_fn_row 24 rpolicy
      (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding)
Proof
  cheat
QED

Theorem o2_walk_step_linear_if:
  !fact pass k rp.
    MEM pass o2_fn_passes /\
    rows_step_contract_if fact ShapeO2 o2_fn_row k rp pass ==>
    rows_step_contract_if fact ShapeO2 o2_fn_row_no_djmp k rp pass
Proof
  cheat
QED

(* The whole list.  Positions 0 and 37 are still owed. *)
Theorem o2_walk_rows_linear_if:
  !policy rpolicy.
    resolve_o1_policy policy = SOME rpolicy ==>
    rows_step_contracts_from_if first_o2_step_fact ShapeO2 o2_fn_row_no_djmp
      rpolicy 0 o2_fn_passes
Proof
  cheat
QED
