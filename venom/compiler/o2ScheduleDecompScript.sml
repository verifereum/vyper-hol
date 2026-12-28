Theory o2ScheduleDecomp
Ancestors
  o2ScheduleDataStages o2ScheduleLabelHistory o2ScheduleRelabel o2DataLayout
  o2DataLayoutProofs o2PassDataRefs o2PassContract venomInst venomCompilerWf
  venomFnScheduleRunner venomPipelineRunner venomFnScheduleRunnerProps
  o1PassContract o1PartialSchedule o1FnScheduleDecompHelpers
  o1ScheduleDecompHelpers irSupply venomWf list rich_list sorting
  o1ScheduleDecomp unitShapeDefs o1FnScheduleDecomp fnScheduleRowContract
  o2DataLabelRefs fnScheduleContextShape
  o2ScheduleDjmps

Definition chain_labels_def:
  chain_labels c = nub (FLAT (MAP fn_labels (FST c)))
End

Theorem MEM_chain_labels:
  MEM l (chain_labels c) <=> ?f. MEM f (FST c) /\ MEM l (fn_labels f)
Proof
  simp[chain_labels_def, MEM_nub, MEM_FLAT, MEM_MAP] >> metis_tac[]
QED

Definition chains_labels_used_def:
  chains_labels_used original done chains s <=>
    !i l. i < LENGTH chains /\
          MEM (EL i original.cu_context.ctx_functions).fn_name done /\
          MEM l (chain_labels (EL i chains)) ==>
          MEM l s.irs_used_labels
End

Theorem partial_schedule_new_labels:
  partial_schedule_at shape R rp passes original order done chains current /\
  chains_labels_used original done chains s /\
  ALL_DISTINCT (FLAT (MAP chain_labels chains)) /\
  ir_supply_covers_unit s current /\
  i < LENGTH chains /\
  ~MEM (EL i original.cu_context.ctx_functions).fn_name done /\
  (!l. MEM l (chain_labels (fs,obs)) ==>
       MEM l (fn_labels (EL i original.cu_context.ctx_functions)) \/
       ~MEM l s.irs_used_labels) ==>
  ALL_DISTINCT (FLAT (MAP chain_labels (LUPDATE (fs,obs) i chains)))
Proof
  strip_tac >>
  `!j l. j < LENGTH chains /\ j <> i /\ MEM l (chain_labels (EL j chains)) ==>
         MEM l s.irs_used_labels /\
         ~MEM l (fn_labels (EL i original.cu_context.ctx_functions))` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (Cases_on `MEM (EL j original.cu_context.ctx_functions).fn_name done`
         >- metis_tac[chains_labels_used_def] >>
         `FST (EL j chains) = [EL j original.cu_context.ctx_functions]` by
           fs[partial_schedule_at_def] >>
         `MEM (EL j original.cu_context.ctx_functions) current.cu_context.ctx_functions` by
           (fs[partial_schedule_at_def, MEM_EL] >>
            qexists_tac `j` >> simp[mixed_fns_EL]) >>
         fs[MEM_chain_labels] >> metis_tac[unit_supply_member_label]) >>
     `FST (EL i chains) = [EL i original.cu_context.ctx_functions]` by
       fs[partial_schedule_at_def] >>
     drule ALL_DISTINCT_FLAT_EL_disjoint >>
     disch_then (qspecl_then [`j`,`i`,`l`] mp_tac) >>
     simp[EL_MAP] >> fs[MEM_chain_labels]) >>
  match_mp_tac ALL_DISTINCT_FLAT_EL_apart >> conj_tac
  >- simp[EVERY_MAP, chain_labels_def] >>
  simp[EL_MAP, EL_LUPDATE] >> qx_genl_tac [`a`,`b`,`l`] >> strip_tac >>
  Cases_on `a = i` >> Cases_on `b = i` >> gvs[EL_MAP, EL_LUPDATE]
  >- metis_tac[]
  >- metis_tac[] >>
  drule ALL_DISTINCT_FLAT_EL_disjoint >>
  disch_then (qspecl_then [`a`,`b`,`l`] mp_tac) >>
  simp[EL_MAP]
QED

Theorem relabel_lists_LUPDATE_perm[local]:
  !old i rs. i < LENGTH old /\ EL i old = [] ==>
  PERM (MAP FLAT old ++ [FLAT rs]) ([] :: MAP FLAT (LUPDATE rs i old))
Proof
  Induct >- simp[] >>
  gen_tac >> Cases >> simp[LUPDATE_def]
  >- (rpt strip_tac >> qspecl_then [`MAP FLAT old`,`[FLAT rs]`] mp_tac PERM_APPEND >> simp[])
  >> rpt strip_tac >>
  first_x_assum drule_all >>
  disch_then (qspec_then `rs` mp_tac) >>
  strip_tac >> irule PERM_TRANS >>
  qexists_tac `FLAT h::[]::MAP FLAT (LUPDATE rs n old)` >>
  simp[PERM_SWAP_AT_FRONT]
QED

Theorem apply_unit_data_relabels_domain_perm[local]:
  LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs) domains relss /\
  ALL_DISTINCT (FLAT domains) /\ PERM relss ordered ==>
  apply_unit_data_relabels (FLAT relss) u = apply_unit_data_relabels (FLAT ordered) u
Proof
  strip_tac >> irule apply_unit_data_relabels_perm >> simp[] >>
  simp[MEM_EL] >> rpt strip_tac >>
  rename1 `xs = EL i relss` >> rename1 `ys = EL j relss` >>
  `i <> j` by metis_tac[] >>
  `LENGTH relss = LENGTH domains` by fs[LIST_REL_EL_EQN] >>
  drule ALL_DISTINCT_FLAT_EL_disjoint >>
  disch_then (qspecl_then [`i`,`j`] mp_tac) >> simp[] >>
  fs[LIST_REL_EL_EQN, EVERY_MEM] >>
  simp[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem schedule_data_LUPDATE:
  i < LENGTH old /\ EL i old = [] /\
  LIST_REL (\ls steps. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
    domains (LUPDATE rs i old) /\
  ALL_DISTINCT (FLAT domains) ==>
  apply_unit_data_relabels (FLAT (MAP FLAT (LUPDATE rs i old))) u =
  apply_unit_data_relabels (FLAT rs) (apply_unit_data_relabels (FLAT (MAP FLAT old)) u)
Proof
  strip_tac >>
  `LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs)
     ([]::domains) ([] :: MAP FLAT (LUPDATE rs i old))` by
    fs[LIST_REL_EL_EQN, EL_MAP] >>
  `PERM ([] :: MAP FLAT (LUPDATE rs i old)) (MAP FLAT old ++ [FLAT rs])` by
    metis_tac[relabel_lists_LUPDATE_perm, PERM_SYM] >>
  `ALL_DISTINCT (FLAT ([]::domains))` by simp[] >>
  drule_all apply_unit_data_relabels_domain_perm >>
  simp[apply_unit_data_relabels_append]
QED

Theorem fn_chain_data_relabels_bounds:
  fn_chain rp passes s fs obs /\
  fn_chain_data_relabels rp passes sections fs obs rs ==>
  EVERY (\e. MEM (FST e) (chain_labels (fs,obs)) /\
             MEM (SND e) (chain_labels (fs,obs))) (FLAT rs)
Proof
  strip_tac >> drule o1FnScheduleDecompTheory.fn_chain_length >> strip_tac >>
  fs[fn_chain_data_relabels_def] >>
  simp[EVERY_FLAT, EVERY_MEM] >> qx_gen_tac `steps` >> strip_tac >> qx_gen_tac `e` >> strip_tac >>
  qpat_x_assum `MEM steps rs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `steps = EL j rs` >>
  `j < LENGTH passes` by fs[] >>
  qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
    (qspec_then `j` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  `MEM e (EL j rs)` by gvs[] >>
  qpat_assum `EVERY _ (EL j rs)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `e` mp_tac) >> simp[MEM_chain_labels] >>
  `MEM (EL j fs) fs /\ MEM (EL (SUC j) fs) fs` by simp[EL_MEM] >>
  metis_tac[]
QED

Definition partial_schedule_data_def:
  partial_schedule_data rp passes original done chains traces current s <=>
    LENGTH traces = LENGTH chains /\
    (!i. i < LENGTH chains ==>
       if MEM (EL i original.cu_context.ctx_functions).fn_name done then
         fn_chain_data_relabels rp passes (MAP (\ds. ds.ds_label) original.cu_data_segment)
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

Theorem partial_schedule_data_initial:
  unit_labels_wf original /\ unit_data_refs_ok original ==>
  partial_schedule_data rp passes original []
    (MAP (\f. ([f],[])) original.cu_context.ctx_functions)
    (REPLICATE (LENGTH original.cu_context.ctx_functions) []) original s
Proof
  strip_tac >>
  simp[partial_schedule_data_def, EL_REPLICATE, LIST_REL_EL_EQN,
       chains_labels_used_def, EL_MAP] >>
  conj_tac
  >- (fs[unit_labels_wf_def, unit_label_namespace_def] >>
      simp[MAP_MAP_o, combinTheory.o_DEF, chain_labels_def] >>
      irule ALL_DISTINCT_FLAT_EL_apart >> simp[EVERY_MAP, EL_MAP] >>
      drule ALL_DISTINCT_FLAT_EL_disjoint >> strip_tac >>
      qx_genl_tac [`i`,`j`,`l`] >> strip_tac >>
      first_x_assum (qspecl_then [`i`,`j`,`l`] mp_tac) >> gvs[EL_MAP, MEM_nub]) >>
  conj_tac
  >- (rpt strip_tac >> gvs[MEM_chain_labels, unit_data_refs_ok_def, MEM_MAP, EL_MAP] >>
      metis_tac[EL_MEM, MEM_unit_label_namespace]) >>
  `!n. FLAT (REPLICATE n ([] : (string # string) list)) = []` by
    (Induct >> simp[REPLICATE]) >>
  simp[unitLabelMapTheory.apply_unit_data_relabels_def]
QED

Theorem partial_schedule_data_update:
  partial_schedule_at ShapeO2 R rp passes original order done chains current /\
  partial_schedule_data rp passes original done chains traces current s /\
  i < LENGTH chains /\ (EL i original.cu_context.ctx_functions).fn_name = name /\
  ~MEM name done /\ HD fs = EL i original.cu_context.ctx_functions /\
  fn_chain rp passes s fs obs /\ ir_supply_covers_unit s current /\
  list_subset s.irs_used_labels s'.irs_used_labels /\
  (!l. MEM l (chain_labels (fs,obs)) ==>
       (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
       MEM l s'.irs_used_labels) /\
  fn_chain_data_relabels rp passes (MAP (\ds. ds.ds_label) current.cu_data_segment) fs obs rs /\
  next.cu_data_segment = (apply_unit_data_relabels (FLAT rs) current).cu_data_segment ==>
  partial_schedule_data rp passes original (done ++ [name])
    (LUPDATE (fs,obs) i chains) (LUPDATE rs i traces) next s'
Proof
  strip_tac >>
  `LENGTH chains = LENGTH original.cu_context.ctx_functions /\
   LENGTH traces = LENGTH chains` by fs[partial_schedule_data_def, partial_schedule_at_def] >>
  `ALL_DISTINCT (ctx_fn_names original.cu_context)` by
    (drule partial_schedule_names_at >> strip_tac >>
     fs[partial_schedule_at_def, o1_ctx_shape_at_components, ctx_wf_def, ctx_distinct_fn_names_def]) >>
  `!j. j < LENGTH chains /\ j <> i ==>
       (EL j original.cu_context.ctx_functions).fn_name <> name` by
    (rpt strip_tac >>
     `((EL j original.cu_context.ctx_functions).fn_name =
        (EL i original.cu_context.ctx_functions).fn_name <=> j = i)` by
       (irule distinct_fn_name_index >> fs[ctx_fn_names_def]) >> metis_tac[]) >>
  `EL i traces = []` by
    (fs[partial_schedule_data_def] >>
     qpat_assum `!j. j < LENGTH original.cu_context.ctx_functions ==> _` (qspec_then `i` mp_tac) >> simp[] >> metis_tac[]) >>
  `MAP (\ds. ds.ds_label) current.cu_data_segment =
    MAP (\ds. ds.ds_label) original.cu_data_segment` by
    fs[partial_schedule_data_def, apply_unit_data_relabels_headers] >>
  `ALL_DISTINCT (FLAT (MAP chain_labels (LUPDATE (fs,obs) i chains)))` by
    (irule partial_schedule_new_labels >> fs[partial_schedule_data_def] >>
     qexistsl_tac [`R`,`current`,`done`,`order`,`original`,`passes`,`rp`,`s`,`ShapeO2`] >>
     fs[partial_schedule_data_def] >> metis_tac[]) >>
  `EVERY (\e. MEM (FST e) (chain_labels (fs,obs)) /\
              MEM (SND e) (chain_labels (fs,obs))) (FLAT rs)` by
    metis_tac[fn_chain_data_relabels_bounds] >>
  `LIST_REL (\ls steps. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
     (MAP chain_labels (LUPDATE (fs,obs) i chains)) (LUPDATE rs i traces)` by
    (simp[LIST_REL_EL_EQN] >> qx_gen_tac `j` >> strip_tac >>
     Cases_on `j = i` >> gvs[EL_MAP, EL_LUPDATE] >>
     fs[partial_schedule_data_def, LIST_REL_EL_EQN] >>
     `EL j (MAP chain_labels chains) = chain_labels (EL j chains)` by simp[EL_MAP] >>
     qpat_assum `!n. n < LENGTH original.cu_context.ctx_functions ==> EVERY _ _`
       (qspec_then `j` mp_tac) >> simp[] >> metis_tac[]) >>
  simp[partial_schedule_data_def] >>
  rpt conj_tac
  >- suspend "trace"
  >- suspend "supply"
  >- suspend "sections"
  >- suspend "data_segment"
QED

Resume partial_schedule_data_update[trace]:
  qx_gen_tac `j` >> strip_tac >> Cases_on `j = i` >> gvs[EL_LUPDATE] >>
  fs[partial_schedule_data_def] >>
  qpat_assum `!i. _ ==> if MEM _ done then _ else _` (qspec_then `j` mp_tac) >> simp[]
QED

Resume partial_schedule_data_update[supply]:
  simp[chains_labels_used_def] >>
  qx_genl_tac [`j`,`l`] >> strip_tac >> Cases_on `j = i` >>
  gvs[EL_LUPDATE, partial_schedule_data_def, chains_labels_used_def, list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Resume partial_schedule_data_update[sections]:
  qx_genl_tac [`j`,`l`] >> strip_tac >> Cases_on `j = i`
  >- (gvs[EL_LUPDATE] >> strip_tac >>
      `MEM l s.irs_used_labels` by
        (`MEM l (MAP (\ds. ds.ds_label) current.cu_data_segment)` by metis_tac[] >>
         qpat_x_assum `MEM l (MAP _ current.cu_data_segment)` (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
         fs[ir_supply_covers_unit_def, list_subset_def, EVERY_MEM] >>
         metis_tac[unit_ir_labels_section]) >>
      `FST (EL i chains) = [EL i original.cu_context.ctx_functions]` by
        fs[partial_schedule_at_def] >>
      `~MEM l (chain_labels (EL i chains))` by (fs[partial_schedule_data_def] >> metis_tac[]) >>
      gvs[MEM_chain_labels] >> metis_tac[]) >>
  fs[partial_schedule_data_def, EL_LUPDATE] >> metis_tac[]
QED

Resume partial_schedule_data_update[data_segment]:
  `i < LENGTH traces` by simp[] >>
  drule_all schedule_data_LUPDATE >>
  disch_then (qspec_then `original` (mp_tac o AP_TERM ``\u:compilation_unit. u.cu_data_segment``)) >>
  fs[partial_schedule_data_def, apply_unit_data_relabels_items]
QED

Finalise partial_schedule_data_update

Theorem partial_schedule_data_suffix[local]:
  !todo done chains traces current s final sf order.
  rows_step_contracts_from_with_shape ShapeO2 R rpolicy 0 passes /\
  EVERY (R 0) original.cu_context.ctx_functions /\
  EVERY (pass_data_refs_ok rpolicy) passes /\
  order = done ++ todo /\
  partial_schedule_at ShapeO2 R rpolicy passes original order done chains current /\
  partial_schedule_data rpolicy passes original done chains traces current s /\
  ALL_DISTINCT order /\
  (!name. MEM name order <=> MEM name (ctx_fn_names original.cu_context)) /\
  unit_labels_wf current /\ unit_data_refs_ok current /\ ir_supply_inst_ok s /\
  chains_ids_used original.cu_context done chains s /\
  run_named_fn_schedules execute_configured_fn_pass rpolicy passes todo
    current s = SOME (final,sf) ==>
  ?chains' traces'.
    partial_schedule_at ShapeO2 R rpolicy passes original order order chains' final /\
    partial_schedule_data rpolicy passes original order chains' traces' final sf /\
    unit_labels_wf final /\ unit_data_refs_ok final /\ ir_supply_inst_ok sf /\
    (!j. j < LENGTH chains ==>
      if MEM (EL j original.cu_context.ctx_functions).fn_name todo then
        (!k. k < LENGTH passes ==>
        ?sk out resolved.
          fn_pass_step rpolicy (EL k passes) (EL k (SND (EL j chains'))) sk
            (EL k (FST (EL j chains'))) out /\
          ir_supply_inst_ok sk /\
          out.fpo_function = EL (SUC k) (FST (EL j chains')) /\
          resolve_label_map out.fpo_label_map = SOME resolved /\
          EL k (EL j traces') = resolved ++ out.fpo_data_relabels /\
          EVERY (\e. MEM (FST e) (fn_labels (EL k (FST (EL j chains')))) /\
                     (MEM (SND e) (fn_labels (EL k (FST (EL j chains')))) \/
                      MEM (SND e) (fn_labels (EL (SUC k) (FST (EL j chains'))))))
            (EL k (EL j traces')))
      else EL j chains' = EL j chains /\ EL j traces' = EL j traces)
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
    `P` |-> `\f:ir_function. T`] partial_schedule_step_witness_at)) >>
  simp[] >>
  disch_then (qx_choosel_then [`i`,`fs`,`obs`] strip_assume_tac) >>
  `~MEM h done` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `!l. MEM l (chain_labels (fs,obs)) ==>
       (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
       MEM l sm.irs_used_labels` by
    (simp[MEM_chain_labels] >> metis_tac[]) >>
  drule_all partial_schedule_data_update >> strip_tac >>
  `partial_schedule_at ShapeO2 R rpolicy passes original ((done ++ [h]) ++ todo)
     (done ++ [h]) (LUPDATE (fs,obs) i chains) mid` by
    (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]) >>
  rename1 `fn_chain_data_relabels _ _ _ fs obs rs` >>
  `LENGTH traces = LENGTH chains /\
   LENGTH chains = LENGTH original.cu_context.ctx_functions /\
   ALL_DISTINCT (ctx_fn_names original.cu_context)` by
    (qpat_assum `partial_schedule_at _ _ _ _ _ _ _ _ current`
       (mp_tac o MATCH_MP partial_schedule_names_at) >>
     fs[partial_schedule_data_def, partial_schedule_at_def,
        o1_ctx_shape_at_components, ctx_wf_def, ctx_distinct_fn_names_def] >>
     metis_tac[]) >>
  first_x_assum (drule_at (Pat `partial_schedule_at _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `partial_schedule_data _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `run_named_fn_schedules _ _ _ _ _ _ = _`)) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[] >>
  disch_then (qx_choosel_then [`completed`,`completed_traces`] strip_assume_tac) >>
  qexistsl_tac [`completed`,`completed_traces`] >> simp[] >>
  qx_gen_tac `j` >> strip_tac >>
  qpat_x_assum `!j. _ ==> if _ then _ else EL j completed = _ /\ _`
    (qspec_then `j` mp_tac) >>
  simp[] >>
  Cases_on `MEM (EL j original.cu_context.ctx_functions).fn_name todo` >>
  simp[] >> strip_tac >>
  Cases_on `j = i` >- (gvs[EL_LUPDATE] >> first_assum ACCEPT_TAC) >>
  `(EL j original.cu_context.ctx_functions).fn_name <> h` by
    (`((EL j original.cu_context.ctx_functions).fn_name =
        (EL i original.cu_context.ctx_functions).fn_name <=> j = i)` by
       (irule distinct_fn_name_index >> fs[ctx_fn_names_def]) >> gvs[]) >>
  gvs[EL_LUPDATE]
QED

Theorem run_named_fn_schedules_data_decomp:
  rows_step_contracts_from_with_shape ShapeO2 R rp 0 passes /\
  EVERY (pass_data_refs_ok rp) passes /\
  EVERY (R 0) u.cu_context.ctx_functions /\
  run_named_fn_schedules execute_configured_fn_pass rp passes names u s =
    SOME (u',s') /\
  o1_ctx_shape_at ShapeO2 u.cu_context /\
  unit_labels_wf u /\ unit_data_refs_ok u /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  ir_supply_inst_ok s ==>
  unit_labels_wf u' /\ unit_data_refs_ok u' /\ ir_supply_inst_ok s' /\
  ?chains traces.
    partial_schedule_at ShapeO2 R rp passes u names names chains u' /\
    partial_schedule_data rp passes u names chains traces u' s' /\
    (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i) /\
    (!j. j < LENGTH chains ==>
     (!k. k < LENGTH passes ==>
       ?sk out resolved.
         fn_pass_step rp (EL k passes) (EL k (SND (EL j chains))) sk
           (EL k (FST (EL j chains))) out /\
         ir_supply_inst_ok sk /\
         out.fpo_function = EL (SUC k) (FST (EL j chains)) /\
         resolve_label_map out.fpo_label_map = SOME resolved /\
         EL k (EL j traces) = resolved ++ out.fpo_data_relabels /\
         EVERY (\e. MEM (FST e) (fn_labels (EL k (FST (EL j chains)))) /\
                    (MEM (SND e) (fn_labels (EL k (FST (EL j chains)))) \/
                     MEM (SND e) (fn_labels (EL (SUC k) (FST (EL j chains))))))
           (EL k (EL j traces))))
Proof
  strip_tac >>
  drule partial_schedule_initial_at >> strip_tac >>
  drule_all partial_schedule_data_initial >> strip_tac >>
  `chains_ids_used u.cu_context [] (MAP (\f. ([f],[])) u.cu_context.ctx_functions) s` by
    simp[chains_ids_used_def] >>
  mp_tac (Q.INST [`R` |-> `R`, `rpolicy` |-> `rp`, `passes` |-> `passes`,
    `original` |-> `u`] partial_schedule_data_suffix) >>
  disch_then (qspecl_then [`names`,`[]`,`MAP (\f. ([f],[])) u.cu_context.ctx_functions`,
    `REPLICATE (LENGTH u.cu_context.ctx_functions) []`,`u`,`s`,`u'`,`s'`,`names`] mp_tac) >>
  simp[chains_ids_used_def] >> disch_then (qx_choosel_then [`chains`,`traces`] strip_assume_tac) >>
  simp[] >> qexistsl_tac [`chains`,`traces`] >> simp[] >>
  `!j. j < LENGTH chains ==>
       MEM (EL j u.cu_context.ctx_functions).fn_name names` by
    (fs[partial_schedule_at_def, ctx_fn_names_def] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  conj_tac
  >- (drule_at (Pat `partial_schedule_at _ _ _ _ _ _ _ _ _`)
        partial_schedule_exhausted_at >> simp[]) >>
  fs[partial_schedule_at_def] >> rpt strip_tac >>
  `MEM (EL j u.cu_context.ctx_functions).fn_name (ctx_fn_names u.cu_context)` by metis_tac[] >>
  qpat_x_assum `!j. _ ==> if _ then _ else _` (qspec_then `j` mp_tac) >> simp[]
QED

Theorem final_schedule_data_slots:
  partial_schedule_at ShapeO2 R rp passes original names names chains final /\
  partial_schedule_data rp passes original names chains traces final s /\
  (!n. MEM n names <=> MEM n (ctx_fn_names original.cu_context)) ==>
  LENGTH traces = LENGTH chains /\
  !i. i < LENGTH chains ==>
    fn_chain_data_relabels rp passes (MAP (\ds. ds.ds_label) original.cu_data_segment)
      (FST (EL i chains)) (SND (EL i chains)) (EL i traces)
Proof
  strip_tac >> fs[partial_schedule_at_def, partial_schedule_data_def] >>
  qx_gen_tac `i` >> strip_tac >>
  `MEM (EL i original.cu_context.ctx_functions).fn_name names` by
    (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[EL_MEM]) >>
  qpat_assum `!i. _ ==> if MEM _ (ctx_fn_names original.cu_context) then _ else _` (qspec_then `i` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem final_schedule_data_order:
  partial_schedule_at ShapeO2 R rp passes original names names chains final /\
  partial_schedule_data rp passes original names chains traces final s /\
  (!n. MEM n names <=> MEM n (ctx_fn_names original.cu_context)) ==>
  final.cu_data_segment =
    (apply_unit_data_relabels (FLAT (GENLIST (\k. FLAT (MAP (EL k) traces))
      (LENGTH passes))) original).cu_data_segment
Proof
  strip_tac >> drule_all final_schedule_data_slots >> strip_tac >>
  fs[partial_schedule_data_def] >>
  `LIST_REL (\ls steps. LENGTH steps = LENGTH passes /\
      EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
        (MAP chain_labels chains) traces` by
    (fs[LIST_REL_EL_EQN] >> rpt strip_tac >> simp[] >>
     qpat_assum `!i. i < LENGTH chains ==> fn_chain_data_relabels _ _ _ _ _ _`
       (qspec_then `n` (mp_tac o CONV_RULE (RAND_CONV (REWR_CONV fn_chain_data_relabels_def)))) >>
     metis_tac[]) >>
  drule_all apply_unit_data_relabels_stage_order >> simp[]
QED

Definition schedule_stage_unit_def:
  schedule_stage_unit u (chains : (ir_function list # compilation_unit list) list) traces k =
    (apply_unit_data_relabels (FLAT (GENLIST (\j. FLAT (MAP (EL j) traces)) k)) u)
      with cu_context := stage_ctx u.cu_context chains k
End

Theorem schedule_stage_namespace[local]:
  MEM l (unit_label_namespace (schedule_stage_unit u chains traces k)) <=>
  ?i. i < LENGTH chains /\ MEM l (fn_labels (EL k (FST (EL i chains))))
Proof
  simp[MEM_unit_label_namespace, schedule_stage_unit_def, stage_ctx_def, stage_fns_def,
       MEM_MAP, PULL_EXISTS, MEM_EL, EL_MAP] >>
  EQ_TAC >> rpt strip_tac
  >- (qexistsl_tac [`n`,`n'`] >> gvs[EL_MAP]) >>
  qexistsl_tac [`i`,`n`] >> gvs[EL_MAP]
QED

Theorem chain_facts_head_length_at:
  chain_facts_at shape R rp passes u names chains i ==>
  HD (FST (EL i chains)) = EL i u.cu_context.ctx_functions /\
  LENGTH (FST (EL i chains)) = SUC (LENGTH passes)
Proof
  metis_tac[chain_facts_at_def, chain_facts_length_at]
QED

Theorem schedule_stage_namespace_history[local]:
  (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i) /\
  (!i. i < LENGTH chains ==> fn_chain_data_relabels rp passes sections
    (FST (EL i chains)) (SND (EL i chains)) (EL i traces)) /\
  ALL_DISTINCT (FLAT (MAP chain_labels chains)) ==>
  !a b c l. a <= b /\ b <= c /\ c <= LENGTH passes /\
    MEM l (unit_label_namespace (schedule_stage_unit u chains traces a)) /\
    MEM l (unit_label_namespace (schedule_stage_unit u chains traces c)) ==>
    MEM l (unit_label_namespace (schedule_stage_unit u chains traces b))
Proof
  strip_tac >> simp[schedule_stage_namespace, PULL_EXISTS] >>
  qx_genl_tac [`a`,`b`,`c`,`l`,`i`,`j`] >> strip_tac >>
  `LENGTH (FST (EL i chains)) = SUC (LENGTH passes) /\
   LENGTH (FST (EL j chains)) = SUC (LENGTH passes)` by
    metis_tac[chain_facts_head_length_at] >>
  `MEM l (chain_labels (EL i chains)) /\ MEM l (chain_labels (EL j chains))` by
    (simp[MEM_chain_labels] >> metis_tac[EL_MEM, arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_IFF_LESS_SUC]) >>
  `i = j` by
    (drule ALL_DISTINCT_FLAT_EL_disjoint >>
     disch_then (qspecl_then [`i`,`j`,`l`] mp_tac) >> simp[EL_MAP]) >>
  qexists_tac `i` >> gvs[] >>
  qpat_assum `!i. _ ==> fn_chain_data_relabels _ _ _ _ _ _`
    (qspec_then `i` (fn th => first_assum (strip_assume_tac o REWRITE_RULE [fn_chain_data_relabels_def] o MATCH_MP th))) >>
  qpat_assum `!a b c l. _ ==> MEM _ _` (qspecl_then [`a`,`b`,`c`,`l`] mp_tac) >>
  simp[arithmeticTheory.LESS_EQ_IFF_LESS_SUC]
QED

Theorem schedule_stage_namespace_distinct:
  (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i) /\
  ALL_DISTINCT (FLAT (MAP chain_labels chains)) /\ k <= LENGTH passes ==>
  ALL_DISTINCT (unit_label_namespace (schedule_stage_unit u chains traces k))
Proof
  strip_tac >>
  `!i. i < LENGTH chains ==> EL k (FST (EL i chains)) IN set (FST (EL i chains))` by
    (rpt strip_tac >> irule EL_MEM >> metis_tac[chain_facts_head_length_at, arithmeticTheory.LESS_EQ_IFF_LESS_SUC]) >>
  simp[unit_label_namespace_def, schedule_stage_unit_def, stage_ctx_def, stage_fns_def,
       MAP_MAP_o, combinTheory.o_DEF] >>
  match_mp_tac ALL_DISTINCT_FLAT_EL_apart >> conj_tac
  >- (simp[EVERY_EL] >> qx_gen_tac `i` >> strip_tac >> gvs[EL_MAP] >>
      qpat_assum `!i. _ ==> chain_facts_at _ _ _ _ _ _ _ _`
        (qspec_then `i` (fn th => first_assum (strip_assume_tac o REWRITE_RULE [chain_facts_at_def] o MATCH_MP th))) >>
      `o1_fn_shape_at ShapeO2 u.cu_context (EL k (FST (EL i chains)))` by
        fs[EVERY_MEM] >>
      fs[o1_fn_shape_at_def, wf_function_def]) >>
  qx_genl_tac [`i`,`j`,`l`] >> strip_tac >> gvs[EL_MAP] >>
  `MEM l (chain_labels (EL i chains))` by (simp[MEM_chain_labels] >> metis_tac[]) >>
  drule ALL_DISTINCT_FLAT_EL_disjoint >>
  disch_then (qspecl_then [`i`,`j`,`l`] mp_tac) >> simp[EL_MAP, MEM_chain_labels] >>
  metis_tac[]
QED

Theorem schedule_stage_relabel_endpoints[local]:
  LENGTH traces = LENGTH chains /\
  (!i. i < LENGTH chains ==> fn_chain_data_relabels rp passes sections
    (FST (EL i chains)) (SND (EL i chains)) (EL i traces)) /\ k < LENGTH passes ==>
  EVERY (\e. MEM (FST e) (unit_label_namespace (schedule_stage_unit u chains traces k)) /\
     (MEM (SND e) (unit_label_namespace (schedule_stage_unit u chains traces k)) \/
      MEM (SND e) (unit_label_namespace (schedule_stage_unit u chains traces (SUC k)))))
    (FLAT (MAP (EL k) traces))
Proof
  strip_tac >>
  simp[EVERY_FLAT, EVERY_MAP, EVERY_EL, EL_MAP,
       Excl "MEM_unit_label_namespace", Excl "MEM_unit_data_label_refs"] >>
  qx_gen_tac `i` >> strip_tac >>
  qpat_assum `!i. _ ==> fn_chain_data_relabels _ _ _ _ _ _`
    (qspec_then `i` (fn th => first_assum (strip_assume_tac o REWRITE_RULE [fn_chain_data_relabels_def] o MATCH_MP th))) >>
  qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
    (qspec_then `k` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  simp[schedule_stage_namespace, Excl "MEM_unit_label_namespace"] >>
  qx_gen_tac `j` >> strip_tac >>
  `MEM (EL j (EL k (EL i traces))) (EL k (EL i traces))` by
    (irule EL_MEM >> fs[]) >>
  qpat_assum `EVERY _ (EL k (EL i traces))`
    (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `EL j (EL k (EL i traces))` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  gvs[] >> metis_tac[]
QED

Theorem schedule_stage_refs[local]:
  unit_data_label_refs (schedule_stage_unit u chains traces k) =
  MAP (relabel_label (FLAT (GENLIST (\j. FLAT (MAP (EL j) traces)) k)))
    (unit_data_label_refs u)
Proof
  simp[schedule_stage_unit_def] >>
  match_mp_tac EQ_TRANS >>
  qexists_tac `unit_data_label_refs
    (apply_unit_data_relabels (FLAT (GENLIST (\j. FLAT (MAP (EL j) traces)) k)) u)` >>
  conj_tac >- simp[unit_data_label_refs_def] >>
  simp[apply_unit_data_relabels_refs]
QED

Theorem schedule_stage_data_labels_consistent:
  (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i) /\
  LENGTH traces = LENGTH chains /\
  (!i. i < LENGTH chains ==> fn_chain_data_relabels rp passes sections
    (FST (EL i chains)) (SND (EL i chains)) (EL i traces)) /\
  ALL_DISTINCT (FLAT (MAP chain_labels chains)) /\
  unit_data_labels_consistent (schedule_stage_unit u chains traces 0) /\
  unit_data_labels_consistent (schedule_stage_unit u chains traces (LENGTH passes)) ==>
  !k. k <= LENGTH passes ==> unit_data_labels_consistent (schedule_stage_unit u chains traces k)
Proof
  strip_tac >>
  mp_tac (Q.INST [`units` |-> `schedule_stage_unit u chains traces`,
    `n` |-> `LENGTH (passes:configured_fn_pass list)`, `rels` |-> `\j. FLAT (MAP (EL j) traces)`]
    data_relabels_stage_consistency) >>
  simp[Excl "MEM_unit_label_namespace"] >> impl_tac
  >- (conj_tac
      >- (qx_gen_tac `k` >> strip_tac >> conj_tac
          >- simp[schedule_stage_refs, GENLIST, SNOC_APPEND, relabel_label_append,
                  MAP_MAP_o] >>
          irule schedule_stage_relabel_endpoints >> metis_tac[]) >>
      mp_tac (Q.INST [`traces` |-> `traces`, `u` |-> `u`, `chains` |-> `chains`]
        schedule_stage_namespace_history) >>
      asm_rewrite_tac[]) >>
  simp[]
QED

Theorem schedule_stage_relabel_owner[local]:
  LIST_REL (\ls steps. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
    domains traces /\
  ALL_DISTINCT (FLAT domains) /\
  (!i. i < LENGTH traces ==> k <= LENGTH (EL i traces)) /\
  i < LENGTH domains /\ MEM l (EL i domains) ==>
  relabel_label (FLAT (GENLIST (\j. FLAT (MAP (EL j) traces)) k)) l =
  relabel_label (FLAT (TAKE k (EL i traces))) l
Proof
  strip_tac >>
  `LENGTH domains = LENGTH traces` by fs[LIST_REL_EL_EQN] >>
  `!j. j < k ==>
     LIST_REL (\ls rs. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) rs)
       domains (MAP (EL j) traces)` by
    (fs[LIST_REL_EL_EQN, EVERY_FLAT] >> rpt strip_tac >>
     rename1 `EL m (MAP (EL j) traces)` >>
     `m < LENGTH traces` by fs[] >>
     `j < LENGTH (EL m traces)` by (first_x_assum (qspec_then `m` mp_tac) >> simp[]) >>
     gvs[EL_MAP, EVERY_EL]) >>
  `GENLIST (\j. EL i (MAP (EL j) traces)) k = TAKE k (EL i traces)` by
    (irule LIST_EQ >> simp[LENGTH_TAKE] >> rpt strip_tac >> gvs[EL_MAP, EL_TAKE]) >>
  qspecl_then [`k`,`domains`,`\j. MAP (EL j) traces`,`i`,`l`]
    mp_tac relabel_stage_order_owner >>
  simp[combinTheory.o_DEF]
QED

Theorem schedule_stage_djmp_covered[local]:
  o1_ctx_shape_at ShapeO2 u.cu_context /\ unit_labels_wf u /\ unit_data_refs_ok u /\
  LENGTH chains = LENGTH u.cu_context.ctx_functions /\
  (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i) /\
  (!i. i < LENGTH chains ==> fn_chain_data_relabels rp passes sections
    (FST (EL i chains)) (SND (EL i chains)) (EL i traces)) /\
  LIST_REL (\ls steps. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
    (MAP chain_labels chains) traces /\
  ALL_DISTINCT (FLAT (MAP chain_labels chains)) /\ k <= LENGTH passes /\
  ctx_djmp_listed (schedule_stage_unit u chains traces k).cu_context l ==>
  MEM l (unit_data_label_refs (schedule_stage_unit u chains traces k))
Proof
  strip_tac >>
  qpat_x_assum `ctx_djmp_listed _ _` (strip_assume_tac o SIMP_RULE (srw_ss())
    [ctx_djmp_listed_def, schedule_stage_unit_def, stage_ctx_def, stage_fns_def,
     MEM_MAP, PULL_EXISTS]) >>
  rename1 `MEM c chains` >>
  qpat_x_assum `MEM c chains` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `c = EL i chains` >>
  `HD (FST (EL i chains)) = EL i u.cu_context.ctx_functions /\
   LENGTH (FST (EL i chains)) = SUC (LENGTH passes)` by metis_tac[chain_facts_head_length_at] >>
  gvs[Excl "MEM_unit_data_label_refs"] >>
  qpat_assum `!i. _ ==> fn_chain_data_relabels _ _ _ _ _ _`
    (qspec_then `i` (fn th => first_assum (strip_assume_tac o REWRITE_RULE [fn_chain_data_relabels_def] o MATCH_MP th))) >>
  `k < LENGTH (FST (EL i chains))` by simp[] >>
  qpat_assum `!j inst sel ops l. _ ==> ?inst0 sel0 ops0 l0. _`
    (qspecl_then [`k`,`inst`,`sel`,`ops`,`l`] mp_tac) >>
  simp[Excl "MEM_unit_data_label_refs"] >>
  disch_then (qx_choosel_then [`inst0`,`sel0`,`ops0`,`l0`] strip_assume_tac) >>
  `MEM (EL i u.cu_context.ctx_functions) u.cu_context.ctx_functions` by metis_tac[EL_MEM] >>
  `MEM l0 (unit_data_label_refs u)` by
    (fs[unit_data_refs_ok_def, ctx_djmp_listed_def, Excl "MEM_unit_data_label_refs"] >>
     metis_tac[]) >>
  drule_all original_djmp_block_label >> strip_tac >>
  `MEM l0 (EL i (MAP chain_labels chains))` by
    (simp[EL_MAP, MEM_chain_labels] >>
     qexists_tac `HD (FST (EL i chains))` >>
     `FST (EL i chains) <> []` by (strip_tac >> fs[]) >>
     Cases_on `FST (EL i chains)` >> gvs[]) >>
  `!m. m < LENGTH traces ==> k <= LENGTH (EL m traces)` by
    (rpt strip_tac >>
     `LENGTH traces = LENGTH chains` by fs[LIST_REL_EL_EQN] >>
     `m < LENGTH u.cu_context.ctx_functions` by fs[] >>
     qpat_assum `!i. _ ==> fn_chain_data_relabels _ _ _ _ _ _`
       (qspec_then `m` (fn th =>
         qpat_assum `m < LENGTH u.cu_context.ctx_functions`
           (strip_assume_tac o REWRITE_RULE [fn_chain_data_relabels_def] o MATCH_MP th))) >>
     simp[]) >>
  `i < LENGTH (MAP chain_labels chains)` by simp[] >>
  drule_all schedule_stage_relabel_owner >> strip_tac >>
  simp[schedule_stage_refs, MEM_MAP, Excl "MEM_unit_data_label_refs"] >>
  qexists_tac `l0` >> asm_rewrite_tac[]
QED

Theorem schedule_stage_data_refs_ok:
  o1_ctx_shape_at ShapeO2 u.cu_context /\ unit_labels_wf u /\ unit_data_refs_ok u /\
  LENGTH chains = LENGTH u.cu_context.ctx_functions /\
  (!i. i < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains i) /\
  (!i. i < LENGTH chains ==> fn_chain_data_relabels rp passes
    (MAP (\ds. ds.ds_label) u.cu_data_segment) (FST (EL i chains))
    (SND (EL i chains)) (EL i traces)) /\
  LIST_REL (\ls steps. EVERY (\e. MEM (FST e) ls /\ MEM (SND e) ls) (FLAT steps))
    (MAP chain_labels chains) traces /\
  ALL_DISTINCT (FLAT (MAP chain_labels chains)) /\
  (!i l. i < LENGTH chains /\ MEM l (chain_labels (EL i chains)) ==>
    ~MEM l (MAP (\ds. ds.ds_label) u.cu_data_segment)) /\ k <= LENGTH passes ==>
  unit_data_refs_ok (schedule_stage_unit u chains traces k)
Proof
  strip_tac >>
  `!i. i < LENGTH chains ==> MEM (EL k (FST (EL i chains))) (FST (EL i chains))` by
    (rpt strip_tac >> irule EL_MEM >> metis_tac[chain_facts_head_length_at, arithmeticTheory.LESS_EQ_IFF_LESS_SUC]) >>
  `!l. MEM l (unit_label_namespace (schedule_stage_unit u chains traces k)) ==>
       ~reserved_label l /\ ~MEM l (MAP (\ds. ds.ds_label) u.cu_data_segment)` by
    (simp[schedule_stage_namespace, PULL_EXISTS, Excl "MEM_unit_label_namespace"] >>
     qx_genl_tac [`l`,`i`] >> strip_tac >> conj_tac
     >- (`chain_facts_at ShapeO2 R rp passes u names chains i` by metis_tac[] >>
         fs[chain_facts_at_def, EVERY_MEM] >> metis_tac[o1_fn_shape_at_labels_not_reserved]) >>
     fs[MEM_chain_labels] >> metis_tac[]) >>
  `!fn inst l. MEM fn (schedule_stage_unit u chains traces k).cu_context.ctx_functions /\
       MEM inst (fn_insts fn) /\ MEM (Label l) (inst_value_operands inst) ==>
       l = "code_end" \/ MEM l (MAP (\ds. ds.ds_label) u.cu_data_segment)` by
    (simp[schedule_stage_unit_def, stage_ctx_def, stage_fns_def, MEM_MAP, PULL_EXISTS] >>
     qx_genl_tac [`inst`,`l`,`c`] >> strip_tac >>
     qpat_x_assum `MEM c chains` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `c = EL i chains` >> gvs[] >>
     qpat_assum `!i. _ ==> fn_chain_data_relabels _ _ _ _ _ _`
       (qspec_then `i` (fn th => first_assum (strip_assume_tac o REWRITE_RULE [fn_chain_data_relabels_def] o MATCH_MP th))) >>
     qpat_assum `!f inst l. _ ==> l = "code_end" \/ _`
       (qspecl_then [`EL k (FST (EL i chains))`,`inst`,`l`] mp_tac) >>
     `MEM (EL k (FST (EL i chains))) (FST (EL i chains))` by metis_tac[] >>
     simp[MEM_MAP]) >>
  `!l. ctx_djmp_listed (schedule_stage_unit u chains traces k).cu_context l ==>
       MEM l (unit_data_label_refs (schedule_stage_unit u chains traces k))` by
    (rpt strip_tac >> irule schedule_stage_djmp_covered >> metis_tac[]) >>
  `MAP (\ds. ds.ds_label) (schedule_stage_unit u chains traces k).cu_data_segment =
   MAP (\ds. ds.ds_label) u.cu_data_segment` by
    simp[schedule_stage_unit_def, apply_unit_data_relabels_headers] >>
  qpat_x_assum `unit_data_refs_ok u`
    (strip_assume_tac o REWRITE_RULE [unit_data_refs_ok_def]) >>
  `!l. MEM l (MAP (\ds. ds.ds_label) u.cu_data_segment) ==>
       l <> "code_end" /\ l <> "revert"` by
    (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> metis_tac[]) >>
  rewrite_tac[unit_data_refs_ok_def] >>
  conj_tac >- asm_rewrite_tac[] >>
  conj_tac
  >- (qpat_assum `!l. MEM l (unit_label_namespace _) ==> ~reserved_label l /\ _`
        (qspec_then `"code_end"`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [reserved_label_def, Excl "MEM_unit_label_namespace"]))) >>
  conj_tac
  >- (qpat_assum `!l. MEM l (unit_label_namespace _) ==> ~reserved_label l /\ _`
        (qspec_then `"revert"`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [reserved_label_def, Excl "MEM_unit_label_namespace"]))) >>
  conj_tac
  >- (qx_gen_tac `ds` >> strip_tac >>
      `MEM ds.ds_label (MAP (\ds. ds.ds_label) (schedule_stage_unit u chains traces k).cu_data_segment)` by
        (simp[MEM_MAP] >> metis_tac[]) >>
      metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`fn`,`inst`,`l`] >> strip_tac >>
  qpat_assum `!fn inst l. MEM fn (schedule_stage_unit _ _ _ _).cu_context.ctx_functions /\ _ ==> _`
    (qspecl_then [`fn`,`inst`,`l`] mp_tac) >>
  simp[Excl "MEM_unit_label_namespace"] >> strip_tac
  >- (asm_rewrite_tac[] >> qpat_assum `!l. MEM l (unit_label_namespace _) ==> ~reserved_label l /\ _`
        (qspec_then `"code_end"`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [reserved_label_def, Excl "MEM_unit_label_namespace"]))) >>
  conj_tac >- metis_tac[] >>
  `MEM l (MAP (\ds. ds.ds_label) (schedule_stage_unit u chains traces k).cu_data_segment)` by
    asm_rewrite_tac[] >>
  qpat_x_assum `MEM l (MAP _ (schedule_stage_unit _ _ _ _).cu_data_segment)`
    (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
  metis_tac[]
QED

Theorem schedule_stage_observations[local]:
  LENGTH chains = LENGTH u.cu_context.ctx_functions /\
  o1_ctx_shape_at ShapeO2 u.cu_context /\
  (!j. j < LENGTH chains ==> chain_facts_at ShapeO2 R rp passes u names chains j) /\
  (!nm. MEM nm names <=> MEM nm (ctx_fn_names u.cu_context)) /\
  i < LENGTH chains /\ k < LENGTH passes ==>
  (EL k (SND (EL i chains))).cu_context.ctx_entry =
    (stage_ctx u.cu_context chains k).ctx_entry /\
  ctx_fn_names (EL k (SND (EL i chains))).cu_context =
    ctx_fn_names (stage_ctx u.cu_context chains k) /\
  !nm. list_precedes nm (EL k (FST (EL i chains))).fn_name names ==>
       lookup_function nm (EL k (SND (EL i chains))).cu_context.ctx_functions =
       lookup_function nm (stage_fns chains (LENGTH passes))
Proof
  strip_tac >>
  `chain_facts_at ShapeO2 R rp passes u names chains i` by simp[] >>
  `k <= LENGTH passes` by simp[] >>
  `ctx_fn_names (stage_ctx u.cu_context chains k) = ctx_fn_names u.cu_context /\
   ctx_fn_names (stage_ctx u.cu_context chains (LENGTH passes)) =
     ctx_fn_names u.cu_context` by
    (conj_tac >> irule stage_ctx_names_at >> simp[] >>
     qexistsl_tac [`R`,`names`,`passes`,`rp`,`ShapeO2`] >> simp[]) >>
  `(EL k (FST (EL i chains))).fn_name = (EL i u.cu_context.ctx_functions).fn_name` by
    (drule_all chain_facts_name_at >> simp[]) >>
  qpat_assum `chain_facts_at _ _ _ _ _ _ _ i` (strip_assume_tac o REWRITE_RULE [chain_facts_at_def]) >>
  qpat_x_assum `!k. k < LENGTH passes ==> _ /\ _`
    (qspec_then `k` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  simp[stage_ctx_def] >> qx_gen_tac `nm` >> strip_tac >>
  `MEM nm names` by
    (fs[fcgDefsTheory.list_precedes_iff, fcgDefsTheory.list_index_def] >> metis_tac[INDEX_OF_eq_NONE, optionTheory.NOT_SOME_NONE]) >>
  `?j. j < LENGTH chains /\ (EL j u.cu_context.ctx_functions).fn_name = nm` by
    (qpat_assum `!nm. MEM nm names <=> _` (qspec_then `nm` mp_tac) >>
     simp[] >> simp[ctx_fn_names_def, MEM_EL, EL_MAP] >>
     disch_then (qx_choose_then `j` strip_assume_tac) >> qexists_tac `j` >> simp[EL_MAP]) >>
  `j <> i` by (strip_tac >> gvs[fcgDefsTheory.list_precedes_iff]) >>
  `lookup_function nm (EL k (SND (EL i chains))).cu_context.ctx_functions =
     SOME (LAST (FST (EL j chains)))` by
    (qpat_assum `!j. _ ==> lookup_function _ _ = _` (qspec_then `j` mp_tac) >> gvs[]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) (stage_fns chains (LENGTH passes)))` by
    fs[o1_ctx_shape_at_components, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def, stage_ctx_def] >>
  `LAST (FST (EL j chains)) = EL (LENGTH passes) (FST (EL j chains)) /\
   (EL (LENGTH passes) (FST (EL j chains))).fn_name = nm` by
    (`chain_facts_at ShapeO2 R rp passes u names chains j` by simp[] >>
     conj_tac >-
       (qpat_assum `chain_facts_at _ _ _ _ _ _ _ j`
          (mp_tac o MATCH_MP chain_facts_last_at) >> simp[]) >>
     `LENGTH passes <= LENGTH passes` by simp[] >>
     drule_all (Q.INST [`i` |-> `j`, `k` |-> `LENGTH passes`] chain_facts_name_at) >>
     gvs[]) >>
  simp[] >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >> simp[lookup_function_index_iff] >>
  qexists_tac `j` >> simp[stage_fns_def, EL_MAP]
QED

Theorem o2_schedule_stages:
  rows_step_contracts_from_with_shape ShapeO2 R rp 0 passes /\
  EVERY (pass_data_refs_ok rp) passes /\
  EVERY (R 0) u.cu_context.ctx_functions /\
  run_named_fn_schedules execute_configured_fn_pass rp passes names u s =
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
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL i (relss k) = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL i (stage k).ctx_functions)) /\
                      (MEM (SND e) (fn_labels (EL i (stage k).ctx_functions)) \/
                       MEM (SND e) (fn_labels (EL i (stage (SUC k)).ctx_functions))))
             (EL i (relss k)) /\
           ir_supply_inst_ok sk /\
           obs.cu_context.ctx_entry = (stage k).ctx_entry /\
           ctx_fn_names obs.cu_context = ctx_fn_names (stage k) /\
           (!nm. list_precedes nm (EL i (stage k).ctx_functions).fn_name names ==>
             lookup_function nm obs.cu_context.ctx_functions =
             lookup_function nm (stage (LENGTH passes)).ctx_functions)) /\
      ctx_pass_stage rp (EL k passes) any_view (stage k) (stage (SUC k)) /\
      (callee_first names u.cu_context.ctx_functions ==>
       ctx_pass_stage rp (EL k passes)
         (walk_view_at ShapeO2 R rp (SUC k) (DROP (SUC k) passes))
         (stage k) (stage (SUC k))))
Proof
  strip_tac >> drule_all run_named_fn_schedules_data_decomp >>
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

Resume o2_schedule_stages[at_stage]:
  qx_gen_tac `k` >> strip_tac >>
  `ctx_fn_names (stage_ctx u.cu_context chains k) = ctx_fn_names u.cu_context /\
   o1_ctx_shape_at ShapeO2 (stage_ctx u.cu_context chains k)` by
    (irule chain_facts_stage_shape_at >> metis_tac[]) >>
  `EVERY (R k) (stage_ctx u.cu_context chains k).ctx_functions` by
    (irule stage_ctx_rows_at >> metis_tac[]) >>
  `u with <| cu_context := stage_ctx u.cu_context chains k;
      cu_data_segment := (apply_unit_data_relabels
        (FLAT (GENLIST (\j. FLAT (MAP (EL j) traces)) k)) u).cu_data_segment |> =
    schedule_stage_unit u chains traces k` by
    simp[schedule_stage_unit_def, venomCompilerTypesTheory.compilation_unit_component_equality] >>
  qpat_assum `u with <|cu_context := stage_ctx u.cu_context chains k; cu_data_segment := _|> = schedule_stage_unit _ _ _ _` (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
  asm_rewrite_tac[] >> simp[stage_ctx_def]
QED

Resume o2_schedule_stages[between_stages]:
  qx_gen_tac `k` >> strip_tac >>
  `ctx_pass_stage rp (EL k passes) any_view
      (stage_ctx u.cu_context chains k) (stage_ctx u.cu_context chains (SUC k)) /\
   (callee_first names u.cu_context.ctx_functions ==>
      ctx_pass_stage rp (EL k passes)
        (walk_view_at ShapeO2 R rp (SUC k) (DROP (SUC k) passes))
        (stage_ctx u.cu_context chains k) (stage_ctx u.cu_context chains (SUC k)))` by
    (irule chain_facts_stages_at >> metis_tac[]) >>
  simp[] >>
  simp[stage_ctx_def, stage_fns_def, EL_MAP] >>
  qx_gen_tac `i` >> strip_tac >>
  `i < LENGTH chains` by metis_tac[] >>
  qpat_assum `!j. j < LENGTH chains ==> !k. k < LENGTH passes ==> ?sk out resolved. _`
    (qspec_then `i` (fn th => first_assum (assume_tac o MATCH_MP th))) >>
  qpat_assum `!k. k < LENGTH passes ==> ?sk out resolved. _`
    (qspec_then `k` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  qexistsl_tac [`EL k (SND (EL i chains))`,`sk`,`out`,`resolved`] >> simp[] >>
  drule_all schedule_stage_observations >> simp[stage_ctx_def, stage_fns_def]
QED

Finalise o2_schedule_stages
