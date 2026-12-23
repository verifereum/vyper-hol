(*
 * Variant P: the schedule theorems with the step runner as a parameter.
 * STATED, NOT PROVED: every Theorem here ends in `cheat`.
 *
 * fn_pass_step names the ordinary step runner.  The definitions named `_with`
 * are it and the seven definitions between it and o2_schedule_stages, word for
 * word but for a runner; at the ordinary runner they are the landed ones.  A
 * theorem that reads an ordinary step asks that each successful step of the
 * runner is the ordinary one, which gives the ordinary fn_pass_step wherever one is read:
 * pass_data_refs_ok, ctx_pass_stage and walk_view_at keep the ordinary runner.
 *
 * Mem2Var's row contract then reads its two text premises off the run: they
 * follow from the runner's own success on the step's input.
 *)
Theory o2StepRunnerSchedule
Ancestors
  o2IdleFwdTexts mem2varDefs o2ScheduleDecomp o2ScheduleDataStages
  o2ScheduleLabelHistory o2ScheduleRelabel o1PartialSchedule
  o1FnScheduleDecomp o1FnScheduleDecompHelpers fnScheduleRowContract
  o1PassContract o2PassContract o2PassDataRefs o2DataLabelRefs o2DataLayout
  o2FnRowCheck o2UnitShapeDefs unitShapeDefs fnScheduleContextShape
  venomFnScheduleRunner venomPipelineRunner venomPassDispatcher
  venomPassSchedule venomCompilerWf venomCompilerTypes venomWf venomInst
  irSupply list rich_list

(* ===== The step and its contract over a runner ===== *)

Definition step_runner_ok_def:
  step_runner_ok runner rpolicy <=>
    !pass observed s fn out.
      runner rpolicy pass observed s fn = SOME out ==>
      execute_configured_fn_pass rpolicy pass observed s fn = SOME out
End

Definition fn_pass_step_with_def:
  fn_pass_step_with runner rpolicy pass observed s fn out <=>
    lookup_unique_function fn.fn_name observed.cu_context.ctx_functions =
      SOME fn /\
    runner rpolicy pass observed s fn = SOME out /\
    out.fpo_function.fn_name = fn.fn_name /\
    fn_pass_effects_hold (fn_pass_tag pass) fn out /\
    introduces_no_invoke_edges fn out.fpo_function /\
    ir_supply_covers_unit s observed /\
    ir_supply_extends s out.fpo_supply /\
    ir_supply_covers_fn out.fpo_supply out.fpo_function /\
    ir_supply_covers_unit out.fpo_supply observed
End

Definition rows_step_contract_with_def:
  rows_step_contract_with runner shape R k rpolicy pass <=>
    !observed s fn out.
      fn_pass_step_with runner rpolicy pass observed s fn out /\
      o1_ctx_shape_at shape observed.cu_context /\ ir_supply_inst_ok s /\
      EVERY (\g. ?j. R j g) observed.cu_context.ctx_functions /\
      R k fn ==>
      o1_fn_shape_at shape observed.cu_context out.fpo_function /\
      fresh_names_ok s fn out.fpo_function /\
      label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
      ir_supply_inst_ok out.fpo_supply /\
      R (SUC k) out.fpo_function
End

Definition rows_step_contracts_from_with_def:
  (rows_step_contracts_from_with runner shape R rpolicy k [] <=> T) /\
  (rows_step_contracts_from_with runner shape R rpolicy k (pass::passes) <=>
     rows_step_contract_with runner shape R k rpolicy pass /\
     rows_step_contracts_from_with runner shape R rpolicy (SUC k) passes)
End

Definition fn_chain_with_def:
  (fn_chain_with runner rpolicy [] s fs obs <=> (?fn. fs = [fn]) /\ obs = []) /\
  (fn_chain_with runner rpolicy (pass::passes) s fs obs <=>
     ?fn fn' rest observed obs' out.
       fs = fn::fn'::rest /\ obs = observed::obs' /\
       fn_pass_step_with runner rpolicy pass observed s fn out /\
       out.fpo_function = fn' /\
       fn_chain_with runner rpolicy passes out.fpo_supply (fn'::rest) obs')
End

Definition chain_facts_with_def:
  chain_facts_with runner shape R rpolicy passes unit order chains i <=>
    (?s0. fn_chain_with runner rpolicy passes s0 (FST (EL i chains)) (SND (EL i chains))) /\
    HD (FST (EL i chains)) = EL i unit.cu_context.ctx_functions /\
    EVERY (o1_fn_shape_at shape unit.cu_context) (FST (EL i chains)) /\
    (!j. j < LENGTH (FST (EL i chains)) ==> R j (EL j (FST (EL i chains)))) /\
    !k. k < LENGTH passes ==>
      (EL k (SND (EL i chains))).cu_context.ctx_entry =
        unit.cu_context.ctx_entry /\
      (EL k (SND (EL i chains))).cu_context.ctx_global_reserved =
        unit.cu_context.ctx_global_reserved /\
      ctx_fn_names (EL k (SND (EL i chains))).cu_context =
        ctx_fn_names unit.cu_context /\
      !j. j < LENGTH chains /\ j <> i /\
          list_precedes (EL j unit.cu_context.ctx_functions).fn_name
                        (EL i unit.cu_context.ctx_functions).fn_name order ==>
          lookup_function (EL j unit.cu_context.ctx_functions).fn_name
            (EL k (SND (EL i chains))).cu_context.ctx_functions =
          SOME (LAST (FST (EL j chains)))
End

Definition partial_schedule_with_def:
  partial_schedule_with runner shape R rpolicy passes original order done chains current <=>
    LENGTH chains = LENGTH original.cu_context.ctx_functions /\
    (!i. i < LENGTH chains /\
         ~MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
         FST (EL i chains) = [EL i original.cu_context.ctx_functions]) /\
    (!i. i < LENGTH chains /\
         MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
         chain_facts_with runner shape R rpolicy passes original order chains i) /\
    current.cu_context = original.cu_context with ctx_functions :=
      mixed_fns original.cu_context done chains /\
    o1_ctx_shape_at shape current.cu_context /\
    chains_ids_apart chains
End

Definition fn_chain_data_relabels_with_def:
  fn_chain_data_relabels_with runner rpolicy passes section_names fs obs rs <=>
    LENGTH rs = LENGTH passes /\
    (!j. j < LENGTH passes ==>
       ?sj out resolved.
         fn_pass_step_with runner rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
         out.fpo_function = EL (SUC j) fs /\
         resolve_label_map out.fpo_label_map = SOME resolved /\
         EL j rs = resolved ++ out.fpo_data_relabels /\
         EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\
           (MEM (SND e) (fn_labels (EL j fs)) \/
            MEM (SND e) (fn_labels (EL (SUC j) fs)))) (EL j rs)) /\
    (!f inst l. MEM f fs /\ MEM inst (fn_insts f) /\
       MEM (Label l) (inst_value_operands inst) ==>
       l = "code_end" \/ MEM l section_names) /\
    (!j inst sel ops l.
       j < LENGTH fs /\ MEM inst (fn_insts (EL j fs)) /\
       inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
       MEM (Label l) ops ==>
       ?inst0 sel0 ops0 l0.
         MEM inst0 (fn_insts (HD fs)) /\ inst0.inst_opcode = DJMP /\
         inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
         l = relabel_label (FLAT (TAKE j rs)) l0) /\
    (!a b c l. a <= b /\ b <= c /\ c < LENGTH fs /\
       MEM l (fn_labels (EL a fs)) /\ MEM l (fn_labels (EL c fs)) ==>
       MEM l (fn_labels (EL b fs)))
End

Definition partial_schedule_data_with_def:
  partial_schedule_data_with runner rp passes original done chains traces current s <=>
    LENGTH traces = LENGTH chains /\
    (!i. i < LENGTH chains ==>
       if MEM (EL i original.cu_context.ctx_functions).fn_name done then
         fn_chain_data_relabels_with runner rp passes (MAP (\ds. ds.ds_label) original.cu_data_segment)
           (FST (EL i chains)) (SND (EL i chains)) (EL i traces)
       else EL i traces = []) /\
    LIST_REL (\ls steps. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
      (MAP chain_labels chains) traces /\
    ALL_DISTINCT (FLAT (MAP chain_labels chains)) /\
    chains_labels_used original done chains s /\
    (!i l. i < LENGTH chains /\ MEM l (chain_labels (EL i chains)) ==>
           ~MEM l (MAP (\ds. ds.ds_label) original.cu_data_segment)) /\
    current.cu_data_segment =
      (apply_unit_data_relabels (FLAT (MAP FLAT traces)) original).cu_data_segment
End

(* The landed definitions are the instances at the ordinary step runner. *)
Theorem step_definitions_with_ordinary:
  fn_pass_step_with execute_configured_fn_pass = fn_pass_step /\
  rows_step_contract_with execute_configured_fn_pass =
    rows_step_contract_with_shape /\
  rows_step_contracts_from_with execute_configured_fn_pass =
    rows_step_contracts_from_with_shape /\
  fn_chain_with execute_configured_fn_pass = fn_chain /\
  chain_facts_with execute_configured_fn_pass = chain_facts_at /\
  partial_schedule_with execute_configured_fn_pass = partial_schedule_at /\
  fn_chain_data_relabels_with execute_configured_fn_pass =
    fn_chain_data_relabels /\
  partial_schedule_data_with execute_configured_fn_pass = partial_schedule_data
Proof
  cheat
QED

Theorem fn_pass_step_with_ordinary_step:
  !runner rpolicy pass observed s fn out.
    step_runner_ok runner rpolicy /\
    fn_pass_step_with runner rpolicy pass observed s fn out ==>
    fn_pass_step rpolicy pass observed s fn out
Proof
  cheat
QED

(* A chain over the runner is an ordinary chain, so a landed fact about chains
   is read from it as it stands. *)
Theorem schedule_with_ordinary:
  !runner rpolicy.
    step_runner_ok runner rpolicy ==>
    (!passes s fs obs.
       fn_chain_with runner rpolicy passes s fs obs ==>
       fn_chain rpolicy passes s fs obs) /\
    (!shape R passes unit order chains i.
       chain_facts_with runner shape R rpolicy passes unit order chains i ==>
       chain_facts_at shape R rpolicy passes unit order chains i) /\
    (!shape R passes original order done chains current.
       partial_schedule_with runner shape R rpolicy passes original order done
         chains current ==>
       partial_schedule_at shape R rpolicy passes original order done chains
         current) /\
    (!passes section_names fs obs rs.
       fn_chain_data_relabels_with runner rpolicy passes section_names fs obs
         rs ==>
       fn_chain_data_relabels rpolicy passes section_names fs obs rs) /\
    (!passes original done chains traces current s.
       partial_schedule_data_with runner rpolicy passes original done chains
         traces current s ==>
       partial_schedule_data rpolicy passes original done chains traces current
         s)
Proof
  cheat
QED

(* The contracts already proved serve any such runner. *)
Theorem rows_step_contract_with_of_ordinary:
  !runner shape R k rpolicy pass.
    step_runner_ok runner rpolicy /\
    rows_step_contract_with_shape shape R k rpolicy pass ==>
    rows_step_contract_with runner shape R k rpolicy pass
Proof
  cheat
QED

(* ===== The schedule theorems over a runner ===== *)

(* Each is the landed theorem of its name without `_with`, over a runner. *)

Theorem fn_chain_step_with:
  !passes s fs obs k.
    fn_chain_with runner rpolicy passes s fs obs /\ k < LENGTH passes ==>
    ?s' out.
      fn_pass_step_with runner rpolicy (EL k passes) (EL k obs) s' (EL k fs) out /\
      out.fpo_function = EL (SUC k) fs
Proof
  cheat
QED

Theorem chain_facts_update_unobserved_at_with:
  i < LENGTH chains /\ t <> i /\
  ~list_precedes (EL t unit.cu_context.ctx_functions).fn_name
                 (EL i unit.cu_context.ctx_functions).fn_name order /\
  chain_facts_with runner shape R rpolicy passes unit order chains i ==>
  chain_facts_with runner shape R rpolicy passes unit order (LUPDATE c t chains) i
Proof
  cheat
QED

Theorem partial_schedule_completed_update_at_with:
  partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  t < LENGTH chains /\
  (EL t original.cu_context.ctx_functions).fn_name = n ==>
  !i. i < LENGTH chains /\
      MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
      chain_facts_with runner shape R rpolicy passes original (done ++ n::todo) (LUPDATE c t chains) i
Proof
  cheat
QED

Theorem partial_schedule_new_chain_at_with:
  partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
  fn_chain_with runner rpolicy passes s fs obs /\ HD fs = EL i original.cu_context.ctx_functions /\
  EVERY (o1_fn_shape_at shape current.cu_context) fs /\
  (!j. j < LENGTH fs ==> R j (EL j fs)) /\
  (!k. k < LENGTH obs ==> EL k obs =
    unit_with_fns current (replace_fn n (EL k fs) current.cu_context.ctx_functions)) ==>
  chain_facts_with runner shape R rpolicy passes original (done ++ n::todo) (LUPDATE (fs,obs) i chains) i
Proof
  cheat
QED

Theorem partial_schedule_extend_at_with:
  partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  ALL_DISTINCT (ctx_fn_names original.cu_context) /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
  fn_chain_with runner rpolicy passes s fs obs /\ HD fs = EL i original.cu_context.ctx_functions /\
  EVERY (o1_fn_shape_at shape current.cu_context) fs /\
  (!j. j < LENGTH fs ==> R j (EL j fs)) /\
  (!k. k < LENGTH obs ==> EL k obs =
    unit_with_fns current (replace_fn n (EL k fs) current.cu_context.ctx_functions)) /\
  next.cu_context = current.cu_context with ctx_functions :=
    replace_fn n (LAST fs) current.cu_context.ctx_functions /\
  chains_ids_apart (LUPDATE (fs,obs) i chains) ==>
  partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo) (done ++ [n])
    (LUPDATE (fs,obs) i chains) next
Proof
  cheat
QED

Theorem partial_schedule_initial_at_with:
  o1_ctx_shape_at shape original.cu_context ==>
  partial_schedule_with runner shape R rpolicy passes original order []
    (MAP (\f. ([f],[])) original.cu_context.ctx_functions) original
Proof
  cheat
QED

Theorem partial_schedule_exhausted_at_with:
  partial_schedule_with runner shape R rpolicy passes original order order chains final /\
  (!n. MEM n order <=> MEM n (ctx_fn_names original.cu_context)) ==>
  !i. i < LENGTH chains ==> chain_facts_with runner shape R rpolicy passes original order chains i
Proof
  cheat
QED

Theorem chain_facts_step_at_with:
  chain_facts_with runner shape R rpolicy passes unit order chains i /\ k < LENGTH passes ==>
  ?s out. fn_pass_step_with runner rpolicy (EL k passes) (EL k (SND (EL i chains)))
    s (EL k (FST (EL i chains))) out /\
    out.fpo_function = EL (SUC k) (FST (EL i chains))
Proof
  cheat
QED

Theorem partial_schedule_data_initial_with:
  unit_labels_wf original /\ unit_data_refs_ok original ==>
  partial_schedule_data_with runner rp passes original []
    (MAP (\f. ([f],[])) original.cu_context.ctx_functions)
    (REPLICATE (LENGTH original.cu_context.ctx_functions) []) original s
Proof
  cheat
QED

Theorem partial_schedule_data_update_with:
  partial_schedule_with runner ShapeO2 R rp passes original order done chains current /\
  partial_schedule_data_with runner rp passes original done chains traces current s /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = name /\
  ~MEM name done /\ HD fs = EL i original.cu_context.ctx_functions /\
  fn_chain_with runner rp passes s fs obs /\ ir_supply_covers_unit s current /\
  list_subset s.irs_used_labels s'.irs_used_labels /\
  (!l. MEM l (chain_labels (fs,obs)) ==>
       (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
       MEM l s'.irs_used_labels) /\
  fn_chain_data_relabels_with runner rp passes (MAP (\ds. ds.ds_label) current.cu_data_segment) fs obs rs /\
  next.cu_data_segment = (apply_unit_data_relabels (FLAT rs) current).cu_data_segment ==>
  partial_schedule_data_with runner rp passes original (done ++ [name])
    (LUPDATE (fs,obs) i chains) (LUPDATE rs i traces) next s'
Proof
  cheat
QED

Theorem final_schedule_data_slots_with:
  partial_schedule_with runner ShapeO2 R rp passes original names names chains final /\
  partial_schedule_data_with runner rp passes original names chains traces final s /\
  (!n. MEM n names <=> MEM n (ctx_fn_names original.cu_context)) ==>
  LENGTH traces = LENGTH chains /\
  !i. i < LENGTH chains ==>
    fn_chain_data_relabels_with runner rp passes (MAP (\ds. ds.ds_label) original.cu_data_segment)
      (FST (EL i chains)) (SND (EL i chains)) (EL i traces)
Proof
  cheat
QED

(* The ten that name a run or a row contract. *)

Theorem run_configured_fn_pass_fold_cons_step_with:
  run_configured_fn_pass_fold runner rpolicy
    (pass::passes) unit s fn labels data_relabels = SOME result /\
  ir_supply_covers_unit s
    (unit with cu_context := unit.cu_context with ctx_functions :=
       MAP (\f. if f.fn_name = fn.fn_name then fn else f)
         unit.cu_context.ctx_functions) ==>
  ?observed out resolved.
    fn_pass_step_with runner rpolicy pass observed s fn out /\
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

Theorem observed_step_contract_at_shape_with:
  rows_step_contract_with runner shape R k rpolicy pass /\
  fn_pass_step_with runner rpolicy pass observed s fn out /\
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

Theorem run_configured_fn_pass_fold_chain_at_with:
  !passes k s fn label_map rels fn' label_map' rels' s' s0 fn0.
    rows_step_contracts_from_with runner shape R rpolicy k passes /\ R k fn /\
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
      fn_chain_with runner rpolicy passes s fs obs /\ HD fs = fn /\ LAST fs = fn' /\
      label_map' = label_map ++ new /\
      rels' = rels ++ FLAT rs /\ LENGTH rs = LENGTH passes /\
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step_with runner rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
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

Theorem run_configured_fn_passes_decomp_at_with:
  step_runner_ok runner rpolicy /\
  rows_step_contracts_from_with runner shape R rpolicy 0 passes /\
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
    fn_chain_with runner rpolicy passes s fs obs /\ HD fs = fn /\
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
           fn_pass_step_with runner rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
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

Theorem partial_schedule_step_chain_at_with:
  step_runner_ok runner rpolicy /\
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_with runner shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo) done chains current /\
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
    HD fs = EL i original.cu_context.ctx_functions /\ fn_chain_with runner rpolicy passes s fs obs /\
    partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo)
      (done ++ [n]) (LUPDATE (fs,obs) i chains) next /\ unit_labels_wf next /\ ir_supply_inst_ok s' /\
    chains_ids_used original.cu_context (done ++ [n]) (LUPDATE (fs,obs) i chains) s' /\
    (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions)
      (SND (EL j (LUPDATE (fs,obs) i chains)))) /\
    (shape = ShapeO2 ==> ?rs.
      unit_data_refs_ok next /\
      LENGTH rs = LENGTH passes /\
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step_with runner rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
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

Theorem fn_chain_label_history_with:
  !passes k s fs obs.
    fn_chain_with runner rp passes s fs obs /\
    rows_step_contracts_from_with runner shape R rp k passes /\
    ir_supply_inst_ok s /\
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

Theorem partial_schedule_step_witness_at_with:
  step_runner_ok runner rpolicy /\
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_with runner shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo) done chains current /\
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
    HD fs = EL i original.cu_context.ctx_functions /\ fn_chain_with runner rpolicy passes s fs obs /\
    partial_schedule_with runner shape R rpolicy passes original (done ++ n::todo)
      (done ++ [n]) (LUPDATE (fs,obs) i chains) next /\ unit_labels_wf next /\ ir_supply_inst_ok s' /\
    chains_ids_used original.cu_context (done ++ [n]) (LUPDATE (fs,obs) i chains) s' /\
    (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions)
      (SND (EL j (LUPDATE (fs,obs) i chains)))) /\
    (shape = ShapeO2 ==> ?rs.
      unit_data_refs_ok next /\
      fn_chain_data_relabels_with runner rpolicy passes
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

Theorem partial_schedule_data_suffix_with:
  !todo done chains traces current s final sf order.
  step_runner_ok runner rpolicy /\
  rows_step_contracts_from_with runner ShapeO2 R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  EVERY (pass_data_refs_ok rpolicy) passes /\
  order = done ++ todo /\
  partial_schedule_with runner ShapeO2 R rpolicy passes original order done chains current /\
  partial_schedule_data_with runner rpolicy passes original done chains traces current s /\
  ALL_DISTINCT order /\
  (!name. MEM name order <=> MEM name (ctx_fn_names original.cu_context)) /\
  unit_labels_wf current /\ unit_data_refs_ok current /\ ir_supply_inst_ok s /\
  chains_ids_used original.cu_context done chains s /\
  run_named_fn_schedules runner rpolicy passes todo
    current s = SOME (final,sf) ==>
  ?chains' traces'.
    partial_schedule_with runner ShapeO2 R rpolicy passes original order order chains' final /\
    partial_schedule_data_with runner rpolicy passes original order chains' traces' final sf /\
    unit_labels_wf final /\ unit_data_refs_ok final /\ ir_supply_inst_ok sf
Proof
  cheat
QED

Theorem run_named_fn_schedules_data_decomp_with:
  step_runner_ok runner rp /\
  rows_step_contracts_from_with runner ShapeO2 R rp 0 passes /\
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
    partial_schedule_with runner ShapeO2 R rp passes u names names chains u' /\
    partial_schedule_data_with runner rp passes u names chains traces u' s' /\
    (!i. i < LENGTH chains ==> chain_facts_with runner ShapeO2 R rp passes u names chains i)
Proof
  cheat
QED

Theorem o2_schedule_stages_with:
  step_runner_ok runner rp /\
  rows_step_contracts_from_with runner ShapeO2 R rp 0 passes /\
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
           fn_pass_step_with runner rp (EL k passes) obs sk
             (EL i (stage k).ctx_functions) out /\
           out.fpo_function = EL i (stage (SUC k)).ctx_functions /\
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

(* ===== The guarded runner ===== *)

Theorem idle_fwd_step_runner_ok:
  !rpolicy. step_runner_ok idle_fwd_runner rpolicy
Proof
  cheat
QED

(* Where the two text premises come from: the runner's success on fn, which
   fn_pass_step_with holds, and the soundness of the two checks. *)
Theorem mem2var_step_idle_fwd_premises:
  !rpolicy observed s fn out.
    fn_pass_step_with idle_fwd_runner rpolicy (CFP_Simple VP_Mem2Var)
      observed s fn out ==>
    m2v_promotable_wf fn /\ m2v_return_size_bounded fn
Proof
  cheat
QED

(* Position 8, Mem2Var. *)
Theorem o2_mem2var_row_contract_idle_fwd:
  !rpolicy.
    rows_step_contract_with idle_fwd_runner ShapeO2 o2_fn_row 8 rpolicy
      (CFP_Simple VP_Mem2Var)
Proof
  cheat
QED

(* Positions 23 and 24: the function returned is the one given, and rows 23,
   24 and 25 are the same row. *)
Theorem o2_ircf_row_contract_idle_fwd:
  !rpolicy.
    rows_step_contract_with idle_fwd_runner ShapeO2 o2_fn_row 23 rpolicy
      (CFP_Simple VP_InternalReturnCopyForwarding)
Proof
  cheat
QED

Theorem o2_ricf_row_contract_idle_fwd:
  !rpolicy.
    rows_step_contract_with idle_fwd_runner ShapeO2 o2_fn_row 24 rpolicy
      (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding)
Proof
  cheat
QED

Theorem o2_walk_step_linear_with:
  !runner pass k rp.
    step_runner_ok runner rp /\ MEM pass o2_fn_passes /\
    rows_step_contract_with runner ShapeO2 o2_fn_row k rp pass ==>
    rows_step_contract_with runner ShapeO2 o2_fn_row_no_djmp k rp pass
Proof
  cheat
QED

(* The whole list.  Positions 0 and 37 are still owed. *)
Theorem o2_walk_rows_linear_idle_fwd:
  !policy rpolicy.
    resolve_o1_policy policy = SOME rpolicy ==>
    rows_step_contracts_from_with idle_fwd_runner ShapeO2 o2_fn_row_no_djmp
      rpolicy 0 o2_fn_passes
Proof
  cheat
QED
