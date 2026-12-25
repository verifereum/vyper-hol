(*
 * Scratch statements: what the margin of the compiled O2 seed asks of the
 * walk, and the start state it serves.
 *
 * The margin itself, seed + 2 ** 128 < 2 ** 254, is o2_compiled_seed_margin
 * (o2StaticWalkEntry at 49ff9570a3), not yet over the current entry.  Its
 * antecedents on the walk's input are in o2_walk_input_current_entry, those at
 * the prefix points of the walk in o2_walk_prefix_facts.  Neither is a premise
 * of a text here.
 *)
Theory o2SeedRowsScratch
Ancestors
  o2FunctionInlinerContract functionInlinerPtrCheck ptrDiscipline callLayoutDefs
  o2IdleFwdTexts o2StepFactSchedule o2CompileEntry o2PolicySpec compileUnit
  linkedOutputLayout[qualified]
  vyperTypeContract vyperCompiler immSectionDead e2eEntry callRawVariant
  functionInlinerContract o1PassContract o2PassContract o2PassDataRefs
  o2FnRowCheck unitShapeDefs lowerDloadDefs staticLayoutDefs stackPlanGen
  codegen codegenO2Vars codegenSymO2Rel fcgDefs irSupply venomCompilerTypes venomFnScheduleRunner
  venomPassDispatcher venomPassSchedule venomPipelineRunner venomPolicyTypes
  venomLayout venomWf venomInst venomState rich_list list

val _ = Parse.hide "tops";

(* ===== The first room check ===== *)

(* o2_lowered_budget_room_exclusion concludes the right side, with the DLOADs
   counted over the concatenated instructions.  The reserved end r is 0 at
   runtime and the immutables' length at deploy, by
   lower_vyper_runtime_unit_global_reserved_mods and its deploy twin. *)
Theorem o2_lowered_room_check_link:
  !C r.
    global_reserved_end C.ctx_global_reserved 0 = SOME r ==>
    (o2_fmp_room_check (2 ** 128) (unit_alloca_budget C) C <=>
     r + unit_alloca_budget C +
       32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
                      (FLAT (MAP fn_insts C.ctx_functions))) +
       2 ** 128 < 2 ** 254)
Proof
  cheat
QED

(* ===== The walk's input ===== *)

(* check_contract and exports_ok are in the typing predicates of the tops. *)
val lowered = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``;

val compiled = ``
  ^lowered /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps``;

val pre_walk = ``
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply)``;

val walk_start =
  ``(pre : compilation_unit) with cu_context := reachable_ctx pre.cu_context``;

(* o2_pin_walk_input and o2_pin_walk_input_row at the current entry, guarded,
   whose success gives their other premises: unit_wf of the lowered unit, an entry
   and an acyclic call graph.  The names clause asks no well-formedness of the
   whole pre-walk output, which can fail it. *)
Theorem o2_walk_input_current_entry:
  !deploy mods exps rp runtime_bc unit layouts addr art out pre supply.
    ^compiled /\
    o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
    ^pre_walk ==>
    ?entry.
      pre.cu_context.ctx_entry = SOME entry /\
      o1_ctx_shape_at ShapeO2 (reachable_ctx pre.cu_context) /\
      ALL_DISTINCT (fcg_postorder (fcg_analyze pre.cu_context) entry) /\
      (!n. MEM n (fcg_postorder (fcg_analyze pre.cu_context) entry) <=>
           MEM n (ctx_fn_names (reachable_ctx pre.cu_context))) /\
      unit_labels_wf (^walk_start) /\ unit_data_refs_ok (^walk_start) /\
      ir_supply_inst_ok supply /\
      EVERY (o2_fn_row_no_djmp 0) (reachable_ctx pre.cu_context).ctx_functions
Proof
  cheat
QED

(* No variable holds a label pointer at the walk's input: the lowering emits no
   OFFSET and adds to no label, and no pre-walk pass makes either.  This is the
   start of the static half of the CODECOPY bound (o2_no_label_pointer_step). *)
Theorem o2_walk_input_no_label_pointer:
  !deploy mods exps rp runtime_bc unit layouts addr art out pre supply.
    ^compiled /\
    o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
    ^pre_walk ==>
    label_flow_own_ok_at ShapeO2 (reachable_ctx pre.cu_context) /\
    !fn l z x. MEM fn (reachable_ctx pre.cu_context).ctx_functions ==>
               ~data_ptr_var fn l z x
Proof
  cheat
QED

(* The walk starts from the pruned unit, which is the unit cut to its reachable
   part.  By the two definitions. *)
Theorem prune_unit_fcg_unreachable_reachable_ctx:
  !unit. prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context) =
         unit with cu_context := reachable_ctx unit.cu_context
Proof
  cheat
QED

(* Two premises of o2_pre_walk_shape_rows at the lowered unit.  The second by
   lower_vyper_runtime_unit_data_empty_mods and
   lower_vyper_deploy_unit_runtime_data_mods. *)
Theorem o2_lowered_inliner_shape_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^compiled ==> inliner_shape_ok_at ShapeO2 unit.cu_context
Proof
  cheat
QED

Theorem o2_lowered_data_labels_not_inl:
  !deploy mods exps rp runtime_bc unit.
    ^lowered ==>
    EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment
Proof
  Cases >> simp[] >> rpt strip_tac >>
  FIRST
    [drule_then SUBST1_TAC linkedOutputLayoutTheory.lower_vyper_deploy_unit_runtime_data_mods,
     drule_then SUBST1_TAC linkedOutputLayoutTheory.lower_vyper_runtime_unit_data_empty_mods] >>
  simp[]
QED

(* o1_pre_walk_stage and o1_pre_walk_rows (o1PipelineCompose) over the five O2
   pre-walk stages.  The inliner can leave an unreachable function that names a
   removed one, so the conclusions are of the reachable part.  The two copy
   forwarding stages return their input in the guarded run.  Beyond O1's
   premises are the inliner's: its shape, its pointer judgment, its bound on
   the entry instructions, and no name with its own prefix. *)
Theorem o2_pre_walk_shape_rows:
  !rp unit s pre s'.
    run_pipeline_stages_with idle_fwd_runner rp
      o2_pipeline_spec.ps_pre_walk_stages unit s = SOME (pre,s') /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_inst_ok s /\
    EVERY (o2_fn_row_no_djmp 0) unit.cu_context.ctx_functions /\
    fmp_free_ctx unit.cu_context /\
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    (?P W. (!nm. W nm SUBSET P nm) /\
           EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
             unit.cu_context.ctx_functions /\
           inline_ptr_ok P W (reachable_ctx unit.cu_context)) /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256) /\
                ~isPREFIX "inl" fn.fn_name /\ EVERY (\x. ~isPREFIX "inl" x) (fn_all_vars fn))
      unit.cu_context.ctx_functions /\
    EVERY (\l. ~isPREFIX "inl" l) (unit_label_namespace unit) /\
    EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment ==>
    o1_ctx_shape_at ShapeO2 (reachable_ctx pre.cu_context) /\
    EVERY (o2_fn_row_no_djmp 0) (reachable_ctx pre.cu_context).ctx_functions /\
    unit_labels_wf (^walk_start) /\ unit_data_refs_ok (^walk_start) /\
    ir_supply_inst_ok s'
Proof
  cheat
QED

(* ===== The prefix points of the walk ===== *)

(* A schedule that succeeds has the shape, the row and a good supply at every
   point inside it: after the functions named in done, and after the passes in
   prefix on the next one.  The induction over done is
   partial_schedule_step_witness_at_if from partial_schedule_initial_at, the
   last function run_configured_fn_pass_fold_chain_at_if at prefix. *)
Theorem schedule_prefix_shape_if:
  !fact runner R rp passes u s u' s' done name todo cur su fn prefix rest
   f0 ls ds s0.
    step_runner_gives fact runner rp /\
    rows_step_contracts_from_if fact ShapeO2 R rp 0 passes /\
    EVERY (pass_data_refs_ok rp) passes /\
    EVERY (R 0) u.cu_context.ctx_functions /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    unit_labels_wf u /\ unit_data_refs_ok u /\ ir_supply_inst_ok s /\
    ALL_DISTINCT (done ++ name::todo) /\
    (!n. MEM n (done ++ name::todo) <=> MEM n (ctx_fn_names u.cu_context)) /\
    run_named_fn_schedules runner rp passes (done ++ name::todo) u s =
      SOME (u',s') /\
    run_named_fn_schedules runner rp passes done u s = SOME (cur,su) /\
    lookup_unique_function name cur.cu_context.ctx_functions = SOME fn /\
    passes = prefix ++ rest /\
    run_configured_fn_pass_fold runner rp prefix cur su fn [] [] =
      SOME (f0,ls,ds,s0) ==>
    o1_fn_shape_at ShapeO2 u.cu_context f0 /\ R (LENGTH prefix) f0 /\
    ir_supply_inst_ok s0
Proof
  cheat
QED

(* The antecedent of o2_compiled_seed_margin at the prefix points, for every
   pass and not only the five it names.  From schedule_prefix_shape_if at
   first_o2_step_fact and idle_fwd_runner, with o2_walk_input_current_entry,
   o2_walk_rows_linear_if and idle_fwd_step_runner_gives.  The guarded run
   succeeds, so the ordinary run agrees with it at every prefix point.  Without
   the guard the rows after Mem2Var have no contract. *)
Theorem o2_walk_prefix_facts:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out pre supply
   entry done name todo cur su fn prefix pass rest f0 ls ds s0.
    resolve_o1_policy policy = SOME rp /\
    ^compiled /\
    o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
    ^pre_walk /\
    pre.cu_context.ctx_entry = SOME entry /\
    fcg_postorder (fcg_analyze pre.cu_context) entry = done ++ name::todo /\
    run_named_fn_schedules execute_configured_fn_pass rp o2_fn_passes done
      (^walk_start) supply = SOME (cur,su) /\
    lookup_unique_function name cur.cu_context.ctx_functions = SOME fn /\
    TAKE 36 o2_fn_passes = prefix ++ pass::rest /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp prefix cur su fn
      [] [] = SOME (f0,ls,ds,s0) ==>
    wf_function f0 /\ fn_inst_wf f0 /\ ir_supply_inst_ok s0
Proof
  cheat
QED

(* ===== The start state ===== *)

(* generated_context_raw_fmp with a margin; that theorem is the instance at 0,
   where generate_context_plan's own test gives the premise on the seed. *)
Theorem generated_context_raw_fmp_margin:
  !C cplan s budget margin.
    generate_context_plan C = SOME cplan /\
    s.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom + margin <
      2 ** 254 /\
    budget + margin < 2 ** 254 ==>
    ?fmp. fmp_variant_room (SOME fmp) C s /\
          w2n fmp + margin < 2 ** 254 /\ budget <= w2n fmp
Proof
  cheat
QED

(* The start state of a compiled unit, runtime or deploy, at any label map;
   the runtime one's vs_alloca_next is 0 already.  Its initial free
   pointer can be raised to one fmp above both budgets, that of the lowered
   unit and that of the pre-walk's output, with 2 ** 128 left below 2 ** 254.
   No premise is on fmp or on the seed: the seed's margin is
   o2_compiled_seed_margin_first_path's, a corollary the port owes, and the
   budgets' the two room checks'.
   The margin is not o2_dynamic_fmp_reserve, which is twice this one: neither
   the seed nor the lowered unit's check leaves that much. *)
Theorem o2_start_state_fmp:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out pre supply
   fin bc cplan prog' labels es vs0.
    resolve_o1_policy policy = SOME rp /\
    ^compiled /\
    o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
    ^pre_walk /\
    finalize_codegen fin rp out.po_unit = SOME bc /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    vs0 = (entry_venom_state prog' cplan es with
             <| vs_labels := labels;
                vs_alloca_next := if deploy then imm_len_mods mods else 0 |>) ==>
    ?reserved fmp.
      global_reserved_end unit.cu_context.ctx_global_reserved 0 =
        SOME reserved /\
      global_reserved_end pre.cu_context.ctx_global_reserved 0 =
        SOME reserved /\
      fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
      w2n fmp + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
      reserved + unit_alloca_budget unit.cu_context +
        32 * ctx_dload_count unit.cu_context <= w2n fmp /\
      reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
        32 * ctx_dload_count pre.cu_context <= w2n fmp /\
      !vs. raw_variant fmp vs vs0 ==>
           vs.vs_initial_fmp = fmp /\ vs.vs_fmp = fmp /\
           vs.vs_alloca_next <= reserved
Proof
  cheat
QED
