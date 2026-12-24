Theory o2StaticWalkSchedule
Ancestors
  o2StaticWalkBudget o2StaticWalkFunction o2StaticWalkRelabel o2StaticWalkSuffix
  o1FnScheduleDecompHelpers venomFnScheduleRunnerProps venomFnScheduleRunner
  venomPassDispatcher venomPassSchedule venomInst finite_map list arithmetic

Overload unplaced[local] =
  ``\fn. fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
    fn.fn_mems_used = [] /\ EVERY
      (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]) (fn_insts fn)``

Triviality run_configured_fn_fold_split:
  !prefix unit s fn labels relabels result.
    run_configured_fn_pass_fold runner rpolicy (prefix ++ suffix)
      unit s fn labels relabels = SOME result ==>
    ?mid ls ds t.
      run_configured_fn_pass_fold runner rpolicy prefix unit s fn labels relabels =
        SOME (mid,ls,ds,t) /\
      run_configured_fn_pass_fold runner rpolicy suffix unit t mid ls ds = SOME result
Proof
  Induct >> simp[run_configured_fn_pass_fold_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  first_x_assum drule >> rw[] >> metis_tac[]
QED

Triviality o2_static_walk_schedule_split:
  o2_fn_passes = TAKE 36 o2_fn_passes ++
    (CFP_Simple VP_ConcretizeMemLoc :: DROP 37 o2_fn_passes)
Proof
  EVAL_TAC
QED

Theorem o2_static_walk_reached_schedule_budget:
  (!fn fn' ls ds t.
    lookup_unique_function name unit.cu_context.ctx_functions = SOME fn /\
    ir_supply_covers_unit supply unit /\ unplaced fn /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp (TAKE 36 o2_fn_passes)
      unit supply fn [] [] = SOME (fn',ls,ds,t) ==>
    fn'.fn_name = fn.fn_name /\ unplaced fn' /\
    o2_fn_static_charge fn' <= o2_fn_static_charge fn) /\
  ~MEM name pending /\
  o2_static_walk_budget unit.cu_context (name::pending) reserved spent charge /\
  run_configured_fn_passes execute_configured_fn_pass rp o2_fn_passes name unit supply =
    SOME (out,out_supply) ==>
  ?used. o2_static_walk_budget out.cu_context pending reserved used charge
Proof
  strip_tac >>
  qpat_x_assum `run_configured_fn_passes _ _ _ _ _ _ = _` mp_tac >>
  simp[run_configured_fn_passes_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  qpat_x_assum `run_configured_fn_pass_fold _ _ o2_fn_passes _ _ _ _ _ = _`
    (mp_tac o ONCE_REWRITE_RULE [o2_static_walk_schedule_split]) >>
  strip_tac >>
  drule run_configured_fn_fold_split >> strip_tac >>
  drule run_configured_fn_pass_fold_threads_current >> strip_tac >>
  drule run_configured_fn_pass_fold_first_effects >> strip_tac >>
  gvs[] >>
  drule unit_with_current_fn_MAP >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  drule o2_static_walk_suffix_layout >> strip_tac >>
  `unplaced fn` by (fs[o2_static_walk_budget_def, EVERY_MEM] >> metis_tac[]) >>
  rpt (first_x_assum drule_all) >> gvs[AllCaseEqs()] >> rpt strip_tac >>
  fs[fn_pass_effects_hold_def, fn_metadata_effect_holds_def, fn_identity_metadata_eq_def] >>
  rename1 `replace_unique_function final.fn_name final _ = _` >>
  rename1 `concretize_function_fuel_in_context _ _ _ mid = SOME laid_out` >>
  `o2_static_walk_budget (unit.cu_context with ctx_functions :=
      MAP (\f. if f.fn_name = final.fn_name then final else f) unit.cu_context.ctx_functions)
    pending reserved (spent + o2_fn_static_charge mid) charge` by
    (mp_tac (Q.INST [`C` |-> `unit.cu_context`, `fuel` |-> `concretize_memloc_fuel mid`]
      o2_static_walk_budget_finish_function) >> gvs[]) >>
  simp[apply_unit_data_relabels_context] >>
  qexists_tac `spent + o2_fn_static_charge mid` >>
  irule o2_static_walk_budget_label_map >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem o2_static_walk_schedule_budget:
  (!cur su fn labels relabels fn' ls ds t.
    unplaced fn /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp (TAKE 36 o2_fn_passes)
      cur su fn labels relabels = SOME (fn',ls,ds,t) ==>
    fn'.fn_name = fn.fn_name /\ unplaced fn' /\
    o2_fn_static_charge fn' <= o2_fn_static_charge fn) /\
  ~MEM name pending /\
  o2_static_walk_budget unit.cu_context (name::pending) reserved spent charge /\
  run_configured_fn_passes execute_configured_fn_pass rp o2_fn_passes name unit supply =
    SOME (out,out_supply) ==>
  ?used. o2_static_walk_budget out.cu_context pending reserved used charge
Proof
  strip_tac >> irule o2_static_walk_reached_schedule_budget >>
  goal_assum (drule_at Any) >> simp[] >>
  qexists_tac `spent` >> simp[] >> metis_tac[]
QED
