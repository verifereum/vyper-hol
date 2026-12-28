(*
 * Partial schedules of the function-schedule runner.
 *
 * A run of run_named_fn_schedules is read as one fn_chain per function
 * (chain_facts), and the stage contexts (stage_ctx) take every
 * function's k-th form.  partial_schedule describes the unit after the
 * first names of the order have run, in terms of the chains; the
 * schedule runner is taken step by step through it
 * (partial_schedule_step_chain_at, partial_schedule_final_context).  The stage
 * results are in o1ScheduleDecomp.
 *)
Theory o1PartialSchedule
Ancestors
  o1PassContract o1FnScheduleDecomp venomPipelineRunner
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPassDispatcher
  venomInst irSupply venomCompilerWf venomWf unitShapeDefs fcgDefs
  list rich_list o1ScheduleDecompHelpers o1FnScheduleDecompHelpers
  o2PassContract o2PassDataRefs fnScheduleContextShape fnScheduleRowContract o2DataLabelRefs
  fnScheduleReplaceProps


(* ===== The whole schedule ===== *)

(* chains has one (fs, obs) per function of the unit, in order; the
   stage-k context takes every function's k-th form. *)
Definition stage_fns_def:
  stage_fns chains k = MAP (\c. EL k (FST c)) chains
End

Definition stage_ctx_def:
  stage_ctx ctx chains k = ctx with ctx_functions := stage_fns chains k
End

(* What the schedule establishes for the i-th function's chain, with the
   names in the order the schedule took them: the units its passes
   observed have the unit's entry, reservations and names, and show every
   function scheduled earlier in its final form; the j-th function of the
   chain satisfies row j of the row family R (o1_fn_row for the walk,
   rows_step_contract). *)
Definition chain_facts_at_def:
  chain_facts_at shape R rpolicy passes unit order chains i <=>
    (?s0. fn_chain rpolicy passes s0 (FST (EL i chains)) (SND (EL i chains))) /\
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

Definition chain_facts_def:
  chain_facts R rpolicy passes unit order chains i <=>
    chain_facts_at ShapeO1 R rpolicy passes unit order chains i
End

(* No instruction id is shared between functions of two different
   chains: Concretize keys imported callee allocations by ALLOCA id, so
   every stage context's ids must be distinct across its functions. *)
Definition chains_ids_apart_def:
  chains_ids_apart chains <=>
    !i j f g id. i < LENGTH chains /\ j < LENGTH chains /\ i <> j /\
      MEM f (FST (EL i chains)) /\ MEM g (FST (EL j chains)) /\
      MEM id (fn_ir_inst_ids f) ==> ~MEM id (fn_ir_inst_ids g)
End

(* The supply has seen every id of every scheduled function's chain. *)
Definition chains_ids_used_def:
  chains_ids_used ctx done chains s <=>
    !i f id. i < LENGTH chains /\ MEM (EL i ctx.ctx_functions).fn_name done /\
      MEM f (FST (EL i chains)) /\ MEM id (fn_ir_inst_ids f) ==>
      MEM id s.irs_used_inst_ids
End

Theorem ALL_DISTINCT_FLAT_EL_disjoint:
  !ls i j x. ALL_DISTINCT (FLAT ls) /\ i < LENGTH ls /\ j < LENGTH ls /\
    i <> j /\ MEM x (EL i ls) ==> ~MEM x (EL j ls)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  gvs[ALL_DISTINCT_APPEND] >> Cases_on `i` >> Cases_on `j` >> gvs[]
  >- metis_tac[MEM_FLAT, EL_MEM]
  >- metis_tac[MEM_FLAT, EL_MEM] >>
  metis_tac[]
QED

Theorem ALL_DISTINCT_FLAT_EL_apart:
  !ls. EVERY ALL_DISTINCT ls /\
    (!i j x. i < LENGTH ls /\ j < LENGTH ls /\ i <> j /\
       MEM x (EL i ls) ==> ~MEM x (EL j ls)) ==>
    ALL_DISTINCT (FLAT ls)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  simp[ALL_DISTINCT_APPEND] >> conj_tac
  >- (first_x_assum irule >> rpt strip_tac >>
      first_x_assum (qspecl_then [`SUC i`,`SUC j`,`x`] mp_tac) >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum `MEM e (FLAT ls)` (strip_assume_tac o REWRITE_RULE [MEM_FLAT]) >>
  `?m. m < LENGTH ls /\ EL m ls = l` by metis_tac[MEM_EL] >>
  first_x_assum (qspecl_then [`0`,`SUC m`,`e`] mp_tac) >> simp[]
QED

(* Partial schedules keep chains in the original function order. *)
Definition mixed_fns_def:
  mixed_fns ctx done chains =
    GENLIST (\i. if MEM (EL i ctx.ctx_functions).fn_name done
                 then LAST (FST (EL i chains))
                 else EL i ctx.ctx_functions) (LENGTH ctx.ctx_functions)
End

Definition partial_schedule_at_def:
  partial_schedule_at shape R rpolicy passes original order done chains current <=>
    LENGTH chains = LENGTH original.cu_context.ctx_functions /\
    (!i. i < LENGTH chains /\
         ~MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
         FST (EL i chains) = [EL i original.cu_context.ctx_functions]) /\
    (!i. i < LENGTH chains /\
         MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
         chain_facts_at shape R rpolicy passes original order chains i) /\
    current.cu_context = original.cu_context with ctx_functions :=
      mixed_fns original.cu_context done chains /\
    o1_ctx_shape_at shape current.cu_context /\
    chains_ids_apart chains
End

Definition partial_schedule_def:
  partial_schedule R rpolicy passes original order done chains current <=>
    partial_schedule_at ShapeO1 R rpolicy passes original order done chains current
End

Theorem mixed_fns_length[simp]:
  LENGTH (mixed_fns ctx done chains) = LENGTH ctx.ctx_functions
Proof
  simp[mixed_fns_def]
QED

Theorem mixed_fns_EL:
  i < LENGTH ctx.ctx_functions ==>
  EL i (mixed_fns ctx done chains) =
    if MEM (EL i ctx.ctx_functions).fn_name done
    then LAST (FST (EL i chains)) else EL i ctx.ctx_functions
Proof
  simp[mixed_fns_def, EL_GENLIST]
QED

Theorem mixed_fns_nil[simp]:
  mixed_fns ctx [] chains = ctx.ctx_functions
Proof
  simp[mixed_fns_def, LIST_EQ_REWRITE, EL_GENLIST]
QED

Theorem partial_schedule_mixed_mem_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  j < LENGTH chains ==>
  MEM (EL j (mixed_fns original.cu_context done chains)) (FST (EL j chains))
Proof
  rw[partial_schedule_at_def] >>
  `j < LENGTH original.cu_context.ctx_functions` by simp[] >>
  simp[mixed_fns_EL] >> IF_CASES_TAC >> simp[] >>
  first_x_assum drule_all >> simp[chain_facts_at_def] >> strip_tac >>
  drule fn_chain_length >> strip_tac >>
  `FST (EL j chains) <> []` by (strip_tac >> gvs[]) >>
  drule LAST_MEM >> simp[]
QED

Theorem partial_schedule_names_at:
  partial_schedule_at shape R rpolicy passes original order done chains current ==>
  ctx_fn_names current.cu_context = ctx_fn_names original.cu_context
Proof
  rw[partial_schedule_at_def, ctx_fn_names_def] >>
  irule LIST_EQ >> simp[EL_MAP] >> qx_gen_tac `i` >> strip_tac >>
  simp[mixed_fns_EL] >> IF_CASES_TAC >> simp[] >>
  qpat_x_assum `!i. _` (qspec_then `i` mp_tac) >>
  simp[chain_facts_at_def] >> rpt strip_tac >>
  drule fn_chain_names >> drule fn_chain_length >> rpt strip_tac >>
  gvs[EVERY_MEM] >> first_x_assum irule >>
  simp[MEM_EL] >> qexists_tac `LENGTH passes` >> simp[] >>
  `FST (EL i chains) <> []` by (strip_tac >> gvs[]) >>
  drule LAST_EL >> simp[]
QED

Theorem chain_facts_update_unobserved_at:
  i < LENGTH chains /\ t <> i /\
  ~list_precedes (EL t unit.cu_context.ctx_functions).fn_name
                 (EL i unit.cu_context.ctx_functions).fn_name order /\
  chain_facts_at shape R rpolicy passes unit order chains i ==>
  chain_facts_at shape R rpolicy passes unit order (LUPDATE c t chains) i
Proof
  simp[chain_facts_at_def, EL_LUPDATE] >> rpt strip_tac >>
  Cases_on `j = t` >> gvs[]
QED

Theorem partial_schedule_completed_update_at:
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  t < LENGTH chains /\
  (EL t original.cu_context.ctx_functions).fn_name = n ==>
  !i. i < LENGTH chains /\
      MEM (EL i original.cu_context.ctx_functions).fn_name done ==>
      chain_facts_at shape R rpolicy passes original (done ++ n::todo) (LUPDATE c t chains) i
Proof
  rpt strip_tac >> irule chain_facts_update_unobserved_at >>
  gvs[partial_schedule_at_def] >>
  drule list_precedes_prefix >> rpt strip_tac >>
  gvs[] >> metis_tac[]
QED

Theorem partial_schedule_mixed_name_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  j < LENGTH original.cu_context.ctx_functions ==>
  (EL j (mixed_fns original.cu_context done chains)).fn_name =
    (EL j original.cu_context.ctx_functions).fn_name
Proof
  strip_tac >> drule partial_schedule_names_at >>
  disch_then (mp_tac o Q.AP_TERM `EL j`) >>
  gvs[partial_schedule_at_def, ctx_fn_names_def, EL_MAP]
QED

Theorem partial_schedule_mixed_update_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  ALL_DISTINCT (ctx_fn_names original.cu_context) /\
  t < LENGTH chains /\
  (EL t original.cu_context.ctx_functions).fn_name = n /\ ~MEM n done ==>
  mixed_fns original.cu_context (done ++ [n]) (LUPDATE (fs,obs) t chains) =
  replace_fn n (LAST fs) (mixed_fns original.cu_context done chains)
Proof
  rpt strip_tac >> irule LIST_EQ >> simp[] >>
  qx_gen_tac `j` >> strip_tac >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions` by
    gvs[partial_schedule_at_def] >>
  `(EL j (mixed_fns original.cu_context done chains)).fn_name =
   (EL j original.cu_context.ctx_functions).fn_name` by
    (irule partial_schedule_mixed_name_at >> metis_tac[]) >>
  `(EL j original.cu_context.ctx_functions).fn_name = n <=> j = t` by
    (gvs[ctx_fn_names_def] >> irule distinct_fn_name_index >> simp[]) >>
  simp[replace_fn_EL, mixed_fns_EL, EL_LUPDATE] >>
  Cases_on `j = t` >> gvs[]
QED

Theorem partial_schedule_fields_at:
  partial_schedule_at shape R rpolicy passes original order done chains current ==>
  current.cu_context.ctx_entry = original.cu_context.ctx_entry /\
  current.cu_context.ctx_global_reserved = original.cu_context.ctx_global_reserved
Proof
  simp[partial_schedule_at_def] >> rpt strip_tac >> simp[]
QED

Theorem partial_schedule_completed_lookup_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  j < LENGTH chains /\
  MEM (EL j original.cu_context.ctx_functions).fn_name done ==>
  lookup_function (EL j original.cu_context.ctx_functions).fn_name
    current.cu_context.ctx_functions = SOME (LAST (FST (EL j chains)))
Proof
  rpt strip_tac >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions` by
    gvs[partial_schedule_at_def] >>
  `j < LENGTH original.cu_context.ctx_functions` by simp[] >>
  drule_all partial_schedule_mixed_name_at >>
  simp[mixed_fns_EL] >> strip_tac >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) current.cu_context.ctx_functions)` by
    gvs[partial_schedule_at_def, o1_ctx_shape_at_components, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  simp[lookup_function_member_iff] >>
  qpat_x_assum `partial_schedule_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[partial_schedule_at_def] >> strip_tac >>
  simp[MEM_EL] >> qexists_tac `j` >> simp[mixed_fns_EL]
QED

Theorem partial_schedule_observed_fields_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  g.fn_name = n ==>
  (unit_with_fns current (replace_fn n g current.cu_context.ctx_functions)).cu_context.ctx_entry =
    original.cu_context.ctx_entry /\
  (unit_with_fns current (replace_fn n g current.cu_context.ctx_functions)).cu_context.ctx_global_reserved =
    original.cu_context.ctx_global_reserved /\
  ctx_fn_names (unit_with_fns current (replace_fn n g current.cu_context.ctx_functions)).cu_context =
    ctx_fn_names original.cu_context
Proof
  strip_tac >> drule partial_schedule_fields_at >>
  drule partial_schedule_names_at >> rpt strip_tac >>
  simp[unit_with_fns_def, ctx_fn_names_def, replace_fn_names] >>
  gvs[ctx_fn_names_def]
QED

Theorem partial_schedule_observed_lookup_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  j < LENGTH chains /\
  MEM (EL j original.cu_context.ctx_functions).fn_name done /\
  (EL j original.cu_context.ctx_functions).fn_name <> n /\ g.fn_name = n ==>
  lookup_function (EL j original.cu_context.ctx_functions).fn_name
    (unit_with_fns current (replace_fn n g current.cu_context.ctx_functions)).cu_context.ctx_functions =
      SOME (LAST (FST (EL j chains)))
Proof
  strip_tac >> simp[unit_with_fns_def, replace_fn_lookup_other] >>
  irule partial_schedule_completed_lookup_at >> metis_tac[]
QED

Theorem partial_schedule_chain_observations_at:
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
  fn_chain rpolicy passes s fs obs /\ HD fs = EL i original.cu_context.ctx_functions /\
  (!k. k < LENGTH obs ==> EL k obs =
    unit_with_fns current (replace_fn n (EL k fs) current.cu_context.ctx_functions)) ==>
  !k. k < LENGTH passes ==>
    (EL k obs).cu_context.ctx_entry = original.cu_context.ctx_entry /\
    (EL k obs).cu_context.ctx_global_reserved = original.cu_context.ctx_global_reserved /\
    ctx_fn_names (EL k obs).cu_context = ctx_fn_names original.cu_context /\
    !j. j < LENGTH chains /\ j <> i /\
      list_precedes (EL j original.cu_context.ctx_functions).fn_name
                    (EL i original.cu_context.ctx_functions).fn_name (done ++ n::todo) ==>
      lookup_function (EL j original.cu_context.ctx_functions).fn_name
        (EL k obs).cu_context.ctx_functions = SOME (LAST (FST (EL j chains)))
Proof
  strip_tac >> qx_gen_tac `k` >> strip_tac >>
  drule fn_chain_length >> strip_tac >>
  `(EL k fs).fn_name = n` by
    (drule fn_chain_names >> simp[EVERY_EL] >>
     disch_then (qspec_then `k` mp_tac) >> simp[]) >>
  `EL k obs = unit_with_fns current
     (replace_fn n (EL k fs) current.cu_context.ctx_functions)` by simp[] >>
  asm_rewrite_tac[] >>
  conj_tac >- (irule (cj 1 partial_schedule_observed_fields_at) >> metis_tac[]) >>
  conj_tac >- (irule (cj 2 partial_schedule_observed_fields_at) >> metis_tac[]) >>
  conj_tac >- (irule (cj 3 partial_schedule_observed_fields_at) >> metis_tac[]) >>
  rpt strip_tac >> irule partial_schedule_observed_lookup_at >>
  drule list_precedes_prefix >> rpt strip_tac >>
  metis_tac[]
QED

Theorem partial_schedule_shapes_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  EVERY (o1_fn_shape_at shape current.cu_context) fs ==>
  EVERY (o1_fn_shape_at shape original.cu_context) fs
Proof
  strip_tac >> drule partial_schedule_names_at >>
  drule partial_schedule_fields_at >> rpt strip_tac >>
  gvs[EVERY_MEM] >> metis_tac[o1_fn_shape_at_ctx_eq]
QED

Theorem partial_schedule_last_apart_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
  fs <> [] /\ chains_ids_apart (LUPDATE (fs,obs) i chains) /\
  MEM h current.cu_context.ctx_functions /\ h.fn_name <> n /\
  MEM id (fn_ir_inst_ids (LAST fs)) ==>
  ~MEM id (fn_ir_inst_ids h)
Proof
  rpt strip_tac >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions` by
    gvs[partial_schedule_at_def] >>
  `?j. j < LENGTH chains /\ h = EL j (mixed_fns original.cu_context done chains)` by
    (qpat_x_assum `MEM h _` mp_tac >>
     `current.cu_context.ctx_functions = mixed_fns original.cu_context done chains`
       by gvs[partial_schedule_at_def] >>
     simp[MEM_EL] >> metis_tac[]) >>
  `(EL j original.cu_context.ctx_functions).fn_name <> n` by
    metis_tac[partial_schedule_mixed_name_at] >>
  `j <> i` by (strip_tac >> gvs[]) >>
  drule_all partial_schedule_mixed_mem_at >> strip_tac >>
  qpat_x_assum `chains_ids_apart _` mp_tac >>
  rewrite_tac[chains_ids_apart_def] >>
  disch_then (qspecl_then [`i`,`j`,`LAST fs`,`h`,`id`] mp_tac) >>
  simp[EL_LUPDATE, LAST_MEM] >> gvs[]
QED

Theorem partial_schedule_new_chain_at:
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
  fn_chain rpolicy passes s fs obs /\ HD fs = EL i original.cu_context.ctx_functions /\
  EVERY (o1_fn_shape_at shape current.cu_context) fs /\
  (!j. j < LENGTH fs ==> R j (EL j fs)) /\
  (!k. k < LENGTH obs ==> EL k obs =
    unit_with_fns current (replace_fn n (EL k fs) current.cu_context.ctx_functions)) ==>
  chain_facts_at shape R rpolicy passes original (done ++ n::todo) (LUPDATE (fs,obs) i chains) i
Proof
  strip_tac >> drule partial_schedule_chain_observations_at >> simp[] >> strip_tac >>
  drule_all partial_schedule_shapes_at >> strip_tac >>
  simp[chain_facts_at_def, EL_LUPDATE] >> conj_tac
  >- (qexists_tac `s` >> simp[]) >>
  simp[] >> rpt strip_tac >> simp[EL_LUPDATE] >> metis_tac[]
QED

Theorem partial_schedule_extend_at:
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  ALL_DISTINCT (done ++ n::todo) /\
  ALL_DISTINCT (ctx_fn_names original.cu_context) /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
  fn_chain rpolicy passes s fs obs /\ HD fs = EL i original.cu_context.ctx_functions /\
  EVERY (o1_fn_shape_at shape current.cu_context) fs /\
  (!j. j < LENGTH fs ==> R j (EL j fs)) /\
  (!k. k < LENGTH obs ==> EL k obs =
    unit_with_fns current (replace_fn n (EL k fs) current.cu_context.ctx_functions)) /\
  next.cu_context = current.cu_context with ctx_functions :=
    replace_fn n (LAST fs) current.cu_context.ctx_functions /\
  chains_ids_apart (LUPDATE (fs,obs) i chains) ==>
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) (done ++ [n])
    (LUPDATE (fs,obs) i chains) next
Proof
  strip_tac >>
  drule list_precedes_prefix >> strip_tac >>
  `fs <> []` by (drule fn_chain_length >> strip_tac >> strip_tac >> gvs[]) >>
  `(LAST fs).fn_name = (HD fs).fn_name /\
   o1_fn_shape_at shape current.cu_context (LAST fs)` by
    (drule fn_chain_names >> fs[EVERY_MEM, LAST_MEM]) >>
  `!h id. MEM h current.cu_context.ctx_functions /\ h.fn_name <> n /\
     MEM id (fn_ir_inst_ids (LAST fs)) ==> ~MEM id (fn_ir_inst_ids h)` by
    (rpt strip_tac >> drule_all partial_schedule_last_apart_at >> simp[]) >>
  `o1_ctx_shape_at shape next.cu_context` by
    (asm_rewrite_tac[] >> irule o1_ctx_shape_at_replace >>
     gvs[partial_schedule_at_def]) >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions` by
    gvs[partial_schedule_at_def] >>
  `chain_facts_at shape R rpolicy passes original (done ++ n::todo)
     (LUPDATE (fs,obs) i chains) i` by
    (irule partial_schedule_new_chain_at >> metis_tac[]) >>
  `!j. j < LENGTH chains /\
       MEM (EL j original.cu_context.ctx_functions).fn_name done ==>
       chain_facts_at shape R rpolicy passes original (done ++ n::todo)
         (LUPDATE (fs,obs) i chains) j` by
    (rpt strip_tac >> irule partial_schedule_completed_update_at >> metis_tac[]) >>
  `!j. j < LENGTH chains /\
       (EL j original.cu_context.ctx_functions).fn_name = n ==> j = i` by
    (rpt strip_tac >>
     `((EL j original.cu_context.ctx_functions).fn_name =
       (EL i original.cu_context.ctx_functions).fn_name <=> j = i)` by
       (irule distinct_fn_name_index >> gvs[ctx_fn_names_def]) >> metis_tac[]) >>
  drule partial_schedule_mixed_update_at >> simp[] >> strip_tac >>
  simp[partial_schedule_at_def] >> conj_tac
  >- (qx_gen_tac `j` >> strip_tac >> `j <> i` by (strip_tac >> gvs[]) >>
      simp[EL_LUPDATE] >> gvs[partial_schedule_at_def]) >>
  conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  gvs[partial_schedule_at_def]
QED

Theorem partial_schedule_initial_at:
  o1_ctx_shape_at shape original.cu_context ==>
  partial_schedule_at shape R rpolicy passes original order []
    (MAP (\f. ([f],[])) original.cu_context.ctx_functions) original
Proof
  strip_tac >> simp[partial_schedule_at_def, EL_MAP, chains_ids_apart_def] >>
  rpt strip_tac >>
  `ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids original.cu_context.ctx_functions))`
    by fs[o1_ctx_shape_at_components, ctx_inst_ids_distinct_ir_ids] >>
  drule ALL_DISTINCT_FLAT_EL_disjoint >>
  disch_then (qspecl_then [`i`,`j`,`id`] mp_tac) >> gvs[EL_MAP]
QED

Theorem partial_schedule_pending_lookup_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  t < LENGTH original.cu_context.ctx_functions /\
  ~MEM (EL t original.cu_context.ctx_functions).fn_name done ==>
  lookup_unique_function (EL t original.cu_context.ctx_functions).fn_name
    current.cu_context.ctx_functions = SOME (EL t original.cu_context.ctx_functions)
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) current.cu_context.ctx_functions)` by
    gvs[partial_schedule_at_def, o1_ctx_shape_at_components, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  simp[lookup_unique_function_member_iff] >>
  qpat_x_assum `partial_schedule_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[partial_schedule_at_def] >> strip_tac >>
  simp[MEM_EL] >> qexists_tac `t` >> simp[mixed_fns_EL]
QED

Theorem partial_schedule_new_apart_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  chains_ids_used original.cu_context done chains s /\
  ir_supply_covers_unit s current /\
  i < LENGTH chains /\
  ~MEM (EL i original.cu_context.ctx_functions).fn_name done /\
  (!f id. MEM f fs /\ MEM id (fn_ir_inst_ids f) ==>
     MEM id (fn_ir_inst_ids (EL i original.cu_context.ctx_functions)) \/
     ~MEM id s.irs_used_inst_ids) ==>
  chains_ids_apart (LUPDATE (fs,obs) i chains)
Proof
  strip_tac >>
  qpat_x_assum `partial_schedule_at _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[partial_schedule_at_def] >> strip_tac >>
  `FST (EL i chains) = [EL i original.cu_context.ctx_functions]` by
    (first_x_assum irule >> simp[]) >>
  `!j g id. j < LENGTH chains /\ j <> i /\ MEM g (FST (EL j chains)) /\
     MEM id (fn_ir_inst_ids g) ==>
     MEM id s.irs_used_inst_ids /\
     ~MEM id (fn_ir_inst_ids (EL i original.cu_context.ctx_functions))` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (Cases_on `MEM (EL j original.cu_context.ctx_functions).fn_name done`
         >- (fs[chains_ids_used_def] >> metis_tac[]) >>
         `FST (EL j chains) = [EL j original.cu_context.ctx_functions]` by
           (first_x_assum irule >> simp[]) >>
         `MEM g (mixed_fns original.cu_context done chains)` by
           (simp[MEM_EL] >> qexists_tac `j` >> gvs[mixed_fns_EL]) >>
         qpat_x_assum `ir_supply_covers_unit _ _` mp_tac >>
         simp[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM,
              unit_ir_inst_ids_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
         metis_tac[]) >>
     qpat_x_assum `chains_ids_apart chains` mp_tac >>
     rewrite_tac[chains_ids_apart_def] >>
     disch_then (qspecl_then [`j`,`i`,`g`,
       `EL i original.cu_context.ctx_functions`,`id`] mp_tac) >>
     simp[]) >>
  simp[chains_ids_apart_def, EL_LUPDATE] >>
  qx_genl_tac [`a`,`b`,`f`,`g`,`x`] >> strip_tac >>
  Cases_on `a = i` >> Cases_on `b = i` >> gvs[]
  >- metis_tac[]
  >- metis_tac[] >>
  qpat_x_assum `chains_ids_apart chains` mp_tac >>
  rewrite_tac[chains_ids_apart_def] >> metis_tac[]
QED

Theorem partial_schedule_rows_at:
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  EVERY (R 0) original.cu_context.ctx_functions ==>
  EVERY (\g. ?j. R j g) current.cu_context.ctx_functions
Proof
  strip_tac >> fs[partial_schedule_at_def] >>
  simp[EVERY_EL, mixed_fns_EL] >> rpt strip_tac >>
  IF_CASES_TAC
  >- (`chain_facts_at shape R rpolicy passes original order chains n` by
        (first_x_assum irule >> simp[]) >>
      fs[chain_facts_at_def] >>
      drule fn_chain_length >> strip_tac >>
      `FST (EL n chains) <> []` by (strip_tac >> fs[]) >>
      simp[LAST_EL] >> qexists_tac `LENGTH passes` >>
      first_x_assum irule >> simp[]) >>
  qexists_tac `0` >> fs[EVERY_EL]
QED

Theorem partial_schedule_exhausted_at:
  partial_schedule_at shape R rpolicy passes original order order chains final /\
  (!n. MEM n order <=> MEM n (ctx_fn_names original.cu_context)) ==>
  !i. i < LENGTH chains ==> chain_facts_at shape R rpolicy passes original order chains i
Proof
  rw[partial_schedule_at_def] >> first_x_assum irule >> simp[] >>
  simp[ctx_fn_names_def, MEM_MAP] >>
  qexists_tac `EL i original.cu_context.ctx_functions` >> simp[MEM_EL] >>
  qexists_tac `i` >> simp[]
QED

Theorem chain_facts_last_at:
  chain_facts_at shape R rpolicy passes unit order chains i ==>
  LAST (FST (EL i chains)) = EL (LENGTH passes) (FST (EL i chains))
Proof
  simp[chain_facts_at_def] >> rpt strip_tac >>
  drule fn_chain_length >> strip_tac >>
  `FST (EL i chains) <> []` by (strip_tac >> gvs[]) >>
  drule LAST_EL >> simp[]
QED

Theorem partial_schedule_final_context_at:
  partial_schedule_at shape R rpolicy passes original order order chains final /\
  (!n. MEM n order <=> MEM n (ctx_fn_names original.cu_context)) ==>
  final.cu_context = stage_ctx original.cu_context chains (LENGTH passes)
Proof
  strip_tac >> drule partial_schedule_exhausted_at >> simp[] >> strip_tac >>
  gvs[partial_schedule_at_def, stage_ctx_def] >>
  simp[venom_context_component_equality] >>
  irule LIST_EQ >> simp[stage_fns_def, EL_MAP] >>
  qx_gen_tac `i` >> strip_tac >> simp[mixed_fns_EL] >>
  `MEM (EL i original.cu_context.ctx_functions).fn_name
       (ctx_fn_names original.cu_context)` by
    (simp[ctx_fn_names_def, MEM_MAP] >>
     qexists_tac `EL i original.cu_context.ctx_functions` >> simp[MEM_EL] >>
     qexists_tac `i` >> simp[]) >>
  qpat_x_assum `!n. MEM n order <=> _` kall_tac >>
  simp[] >> irule chain_facts_last_at >> metis_tac[]
QED

Theorem partial_schedule_initial:
  o1_ctx_shape original.cu_context ==>
  partial_schedule R rpolicy passes original order []
    (MAP (\f. ([f],[])) original.cu_context.ctx_functions) original
Proof
  REWRITE_TAC [partial_schedule_def, chain_facts_def] >>
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] partial_schedule_initial_at))
QED

(* Each function of the current unit is a member of its own chain. *)
(* A function's new chain keeps its ids apart from every other chain:
   each of its ids is the function's own or unused in the supply, which
   has seen every id of the other chains, scheduled or not. *)
(* Every function of a partial schedule's unit is at some row: a
   scheduled one at its chain's last, a pending one at row 0. *)
Theorem observed_rows_property[local]:
  (!k:num. !fn. R k fn ==> P fn) /\
  observed = unit_with_fns unit
    (replace_fn name fn unit.cu_context.ctx_functions) /\
  EVERY (\g. ?j. R j g) unit.cu_context.ctx_functions /\
  R k fn ==>
  EVERY P observed.cu_context.ctx_functions
Proof
  strip_tac >> gvs[unit_with_fns_def, replace_fn_def, EVERY_MEM] >>
  rpt strip_tac >> drule MEM_MAP_replace_fn >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem partial_schedule_step_chain_at:
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_with_shape shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  ALL_DISTINCT (done ++ n::todo) /\
  (!name. MEM name (done ++ n::todo) <=> MEM name (ctx_fn_names original.cu_context)) /\
  ALL_DISTINCT (unit_label_namespace current) /\
  (shape = ShapeO2 ==> unit_labels_wf current /\ unit_data_refs_ok current /\
    EVERY (pass_data_refs_ok rpolicy) passes) /\
  chains_ids_used original.cu_context done chains s /\
  run_configured_fn_passes execute_configured_fn_pass rpolicy passes n current s = SOME (next,s') /\
  ir_supply_inst_ok s ==>
  ?i fs obs.
    i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = n /\
    HD fs = EL i original.cu_context.ctx_functions /\ fn_chain rpolicy passes s fs obs /\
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
           ir_supply_inst_ok sj /\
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
  strip_tac >>
  `o1_ctx_shape_at shape current.cu_context` by gvs[partial_schedule_at_def] >>
  `ir_supply_covers_unit s current` by
    (drule run_configured_fn_passes_success >> simp[]) >>
  `EVERY (\g. ?j. R j g) current.cu_context.ctx_functions` by
    metis_tac[partial_schedule_rows_at] >>
  `ALL_DISTINCT (ctx_fn_names original.cu_context)` by
    (drule partial_schedule_names_at >> strip_tac >>
     gvs[o1_ctx_shape_at_components, ctx_wf_def, ctx_distinct_fn_names_def]) >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions` by gvs[partial_schedule_at_def] >>
  `MEM n (ctx_fn_names original.cu_context)` by metis_tac[MEM_APPEND, MEM] >>
  `?i. i < LENGTH original.cu_context.ctx_functions /\
       (EL i original.cu_context.ctx_functions).fn_name = n` by
    (qpat_x_assum `MEM n (ctx_fn_names _)` mp_tac >>
     simp[ctx_fn_names_def, MEM_EL] >>
     disch_then (qx_choose_then `idx` strip_assume_tac) >>
     qexists_tac `idx` >> gvs[EL_MAP]) >>
  drule list_precedes_prefix >> strip_tac >>
  `lookup_unique_function n current.cu_context.ctx_functions =
     SOME (EL i original.cu_context.ctx_functions)` by
    (drule partial_schedule_pending_lookup_at >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `!fn. lookup_unique_function n current.cu_context.ctx_functions = SOME fn ==> R 0 fn` by gvs[EVERY_EL] >>
  drule_all run_configured_fn_passes_decomp_at >> strip_tac >>
  `HD fs = EL i original.cu_context.ctx_functions` by metis_tac[optionTheory.SOME_11] >>
  `~MEM n done` by gvs[ALL_DISTINCT_APPEND] >>
  `chains_ids_apart (LUPDATE (fs,obs) i chains)` by
    (irule partial_schedule_new_apart_at >> simp[] >>
     qexistsl_tac [`R`,`current`,`done`,`done ++ n::todo`,`original`,`passes`,`rpolicy`,`s`,`shape`] >>
     simp[] >> metis_tac[]) >>
  `EVERY (\u. EVERY P u.cu_context.ctx_functions) obs` by
    (simp[Once EVERY_EL] >> qx_gen_tac `k` >> strip_tac >>
     drule fn_chain_length >> strip_tac >>
     irule observed_rows_property >> qexistsl_tac [`R`,`EL k fs`,`k`,`n`,`current`] >>
     fs[] >> metis_tac[]) >>
  qexistsl_tac [`i`,`fs`,`obs`] >> simp[] >> conj_tac
  >- (irule partial_schedule_extend_at >> metis_tac[]) >>
  reverse conj_tac
  >- (conj_tac >- (rpt strip_tac >> simp[EL_LUPDATE] >> IF_CASES_TAC >> gvs[]) >>
      strip_tac >>
      qpat_x_assum `shape = ShapeO2 ==> ?rs. _` (mp_tac) >> simp[] >>
      disch_then (qx_choose_then `rs` strip_assume_tac) >>
      `fn = EL i original.cu_context.ctx_functions` by metis_tac[optionTheory.SOME_11] >>
      `list_subset s.irs_used_labels s'.irs_used_labels` by
        (drule run_configured_fn_passes_success >> strip_tac >>
         drule schedule_fold_supply_labels >> simp[]) >>
      qexists_tac `rs` >>
      `!j. j < LENGTH passes ==>
           o1_ctx_shape_at ShapeO2 (EL j obs).cu_context /\
           EVERY (\g. ?m. R m g) (EL j obs).cu_context.ctx_functions /\ R j (EL j fs)` by
        (qx_gen_tac `j` >> strip_tac >> drule fn_chain_length >> strip_tac >>
         conj_tac >- fs[EVERY_EL] >> reverse conj_tac >- simp[] >>
         irule observed_rows_property >> qexistsl_tac [`R`,`EL j fs`,`j`,`(EL i original.cu_context.ctx_functions).fn_name`,`current`] >>
         simp[] >> rpt strip_tac >> qexists_tac `k` >> simp[]) >>
      gvs[] >> rpt conj_tac
      >- (qx_gen_tac `j` >> strip_tac >>
          qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
            (qspec_then `j` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
          rename1 `fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out` >>
          rename1 `resolve_label_map out.fpo_label_map = SOME resolved` >>
          qexistsl_tac [`sj`,`out`,`resolved`] >> fs[EVERY_MEM]) >>
      first_assum ACCEPT_TAC) >>
  rewrite_tac[chains_ids_used_def] >> qx_genl_tac [`j`,`f`,`id`] >> strip_tac >>
  Cases_on `j = i` >- (gvs[EL_LUPDATE] >> metis_tac[]) >>
  `j < LENGTH original.cu_context.ctx_functions` by metis_tac[LENGTH_LUPDATE] >>
  `(EL j original.cu_context.ctx_functions).fn_name <> (EL i original.cu_context.ctx_functions).fn_name` by
    (`((EL j original.cu_context.ctx_functions).fn_name = (EL i original.cu_context.ctx_functions).fn_name) <=> j = i` by
       (irule distinct_fn_name_index >> fs[ctx_fn_names_def]) >> simp[]) >>
  `MEM (EL j original.cu_context.ctx_functions).fn_name done` by
    (qpat_x_assum `MEM _ (done ++ _)` mp_tac >> simp[] >> metis_tac[]) >>
  qpat_x_assum `MEM f _` mp_tac >> simp[EL_LUPDATE] >> strip_tac >>
  qpat_x_assum `chains_ids_used _ _ _ _` mp_tac >>
  simp[chains_ids_used_def] >> disch_then drule_all >> fs[list_subset_def, EVERY_MEM]
QED

Theorem partial_schedule_step_observations_at:
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_with_shape shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  partial_schedule_at shape R rpolicy passes original (done ++ n::todo) done chains current /\
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  ALL_DISTINCT (done ++ n::todo) /\
  (!name. MEM name (done ++ n::todo) <=> MEM name (ctx_fn_names original.cu_context)) /\
  ALL_DISTINCT (unit_label_namespace current) /\
  (shape = ShapeO2 ==> unit_labels_wf current /\ unit_data_refs_ok current /\
    EVERY (pass_data_refs_ok rpolicy) passes) /\
  chains_ids_used original.cu_context done chains s /\
  run_configured_fn_passes execute_configured_fn_pass rpolicy passes n current s = SOME (next,s') /\
  ir_supply_inst_ok s ==>
  ?chains'. partial_schedule_at shape R rpolicy passes original (done ++ n::todo)
    (done ++ [n]) chains' next /\ unit_labels_wf next /\ ir_supply_inst_ok s' /\
    (shape = ShapeO2 ==> unit_data_refs_ok next) /\
    chains_ids_used original.cu_context (done ++ [n]) chains' s' /\
    (!j. j < LENGTH chains' ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains')))
Proof
  strip_tac >> drule_all partial_schedule_step_chain_at >>
  disch_then (qx_choosel_then [`i`,`fs`,`obs`] strip_assume_tac) >>
  qexists_tac `LUPDATE (fs,obs) i chains` >> fs[] >> metis_tac[]
QED

Theorem partial_schedule_suffix_observations_at:
  !todo done chains current s final sf order.
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from_with_shape shape R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  order = done ++ todo /\
  partial_schedule_at shape R rpolicy passes original order done chains current /\
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  ALL_DISTINCT order /\
  (!name. MEM name order <=> MEM name (ctx_fn_names original.cu_context)) /\
  ALL_DISTINCT (unit_label_namespace current) /\
  (shape = ShapeO2 ==> unit_labels_wf current /\ unit_data_refs_ok current /\
    EVERY (pass_data_refs_ok rpolicy) passes) /\
  chains_ids_used original.cu_context done chains s /\
  run_named_fn_schedules execute_configured_fn_pass rpolicy passes todo
    current s = SOME (final,sf) /\ ir_supply_inst_ok s ==>
  ?chains'. partial_schedule_at shape R rpolicy passes original order order chains' final /\
    (todo <> [] ==> unit_labels_wf final) /\
    (shape = ShapeO2 ==> unit_data_refs_ok final) /\
  ir_supply_inst_ok sf /\
  (!j. j < LENGTH chains' ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains')))
Proof
  Induct
  >- (simp[run_named_fn_schedules_def] >> rpt strip_tac >>
      qexists_tac `chains` >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  gvs[Once run_named_fn_schedules_def, AllCaseEqs()] >>
  rename1 `run_configured_fn_passes _ _ _ h current s = SOME (mid,sm)` >>
  rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  `!name. MEM name (done ++ h::todo) <=>
          MEM name (ctx_fn_names original.cu_context)` by
    (simp[] >> metis_tac[]) >>
  drule_all partial_schedule_step_observations_at >>
  disch_then (qx_choose_then `nextchains` strip_assume_tac) >>
  `ALL_DISTINCT (unit_label_namespace mid)` by gvs[unit_labels_wf_def] >>
  `partial_schedule_at shape R rpolicy passes original ((done ++ [h]) ++ todo)
     (done ++ [h]) nextchains mid` by (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]) >>
  `ALL_DISTINCT ((done ++ [h]) ++ todo)` by
    (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]) >>
  first_x_assum (drule_at (Pat `partial_schedule_at _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `run_named_fn_schedules _ _ _ _ _ _ = _`)) >>
  asm_simp_tac (srw_ss()) [APPEND_ASSOC] >>
  disch_then drule_all >>
  disch_then (qx_choose_then `finalchains` strip_assume_tac) >>
  qexists_tac `finalchains` >> simp[] >> Cases_on `todo` >> gvs[run_named_fn_schedules_def]
QED

Theorem partial_schedule_suffix_observations:
  !todo done chains current s final sf order.
  (!k fn. R k fn ==> P fn) /\
  rows_step_contracts_from R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  order = done ++ todo /\
  partial_schedule R rpolicy passes original order done chains current /\
  (!j. j < LENGTH chains ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains))) /\
  ALL_DISTINCT order /\
  (!name. MEM name order <=> MEM name (ctx_fn_names original.cu_context)) /\
  ALL_DISTINCT (unit_label_namespace current) /\
  chains_ids_used original.cu_context done chains s /\
  run_named_fn_schedules execute_configured_fn_pass rpolicy passes todo
    current s = SOME (final,sf) /\ ir_supply_inst_ok s ==>
  ?chains'. partial_schedule R rpolicy passes original order order chains' final /\
    (todo <> [] ==> unit_labels_wf final) /\
  ir_supply_inst_ok sf /\
  (!j. j < LENGTH chains' ==> EVERY (\u. EVERY P u.cu_context.ctx_functions) (SND (EL j chains')))
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] partial_schedule_suffix_observations_at) >>
  simp[rows_step_contracts_from_with_shape_o1, partial_schedule_def]
QED

Theorem partial_schedule_exhausted:
  partial_schedule R rpolicy passes original order order chains final /\
  (!n. MEM n order <=> MEM n (ctx_fn_names original.cu_context)) ==>
  !i. i < LENGTH chains ==> chain_facts R rpolicy passes original order chains i
Proof
  REWRITE_TAC [partial_schedule_def, chain_facts_def] >>
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] partial_schedule_exhausted_at))
QED

Theorem partial_schedule_final_context:
  partial_schedule R rpolicy passes original order order chains final /\
  (!n. MEM n order <=> MEM n (ctx_fn_names original.cu_context)) ==>
  final.cu_context = stage_ctx original.cu_context chains (LENGTH passes)
Proof
  REWRITE_TAC [partial_schedule_def, chain_facts_def] >>
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] partial_schedule_final_context_at))
QED
