Theory o2ScheduleDataStages
Ancestors
  o1PartialSchedule o1FnScheduleDecomp venomInst venomWf unitShapeDefs rich_list
  irSupply o1PassContract venomPassDispatcher o2ScheduleRelabel o2DataLayout
  o2DataLayoutProofs o2PassContract venomState pred_set venomFnScheduleRunner
  finite_map venomCompilerTypes venomCompilerWf list o2PassDataRefs
  venomFnScheduleRunnerProps o2ScheduleLabelHistory fnScheduleRowContract
  o2DataLabelRefs unitLabelMap

Theorem partial_schedule_step_witness_at:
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
      fn_chain_data_relabels rpolicy passes
        (MAP (\ds. ds.ds_label) current.cu_data_segment) fs obs rs /\
      (!f l. MEM f fs /\ MEM l (fn_labels f) ==>
         (MEM l (fn_labels (HD fs)) \/ ~MEM l s.irs_used_labels) /\
         MEM l s'.irs_used_labels) /\
      next.cu_data_segment =
        (apply_unit_data_relabels (FLAT rs) current).cu_data_segment /\
      list_subset s.irs_used_labels s'.irs_used_labels /\
      ir_supply_covers_unit s current /\
      (!j. j < LENGTH passes ==>
         ?sj out resolved.
           fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
           ir_supply_inst_ok sj /\
           out.fpo_function = EL (SUC j) fs /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL j rs = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\
             (MEM (SND e) (fn_labels (EL j fs)) \/
              MEM (SND e) (fn_labels (EL (SUC j) fs)))) (EL j rs)))
Proof
  strip_tac >> drule_all partial_schedule_step_chain_at >>
  disch_then (qx_choosel_then [`i`,`fs`,`obs`] strip_assume_tac) >>
  qexistsl_tac [`i`,`fs`,`obs`] >> simp[] >>
  strip_tac >>
  qpat_x_assum `shape = ShapeO2 ==> ?rs. _` (mp_tac) >> simp[] >>
  disch_then (qx_choose_then `rs` strip_assume_tac) >>
  `!j. j < LENGTH passes ==>
     ?sj out resolved.
       fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
       ir_supply_inst_ok sj /\
       out.fpo_function = EL (SUC j) fs /\
       resolve_label_map out.fpo_label_map = SOME resolved /\
       EL j rs = resolved ++ out.fpo_data_relabels /\
       EVERY (\e. MEM (FST e) (fn_labels (EL j fs)) /\
         (MEM (SND e) (fn_labels (EL j fs)) \/
          MEM (SND e) (fn_labels (EL (SUC j) fs)))) (EL j rs)` by
    (qx_gen_tac `j` >> strip_tac >>
      qpat_assum `!j. j < LENGTH passes ==> ?sj out resolved. _`
        (qspec_then `j` (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
      rename1 `fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out` >>
      rename1 `resolve_label_map out.fpo_label_map = SOME resolved` >>
      qexistsl_tac [`sj`,`out`,`resolved`] >> simp[] >>
      `ALL_DISTINCT (fn_labels (EL j fs))` by
        (drule fn_chain_length >> strip_tac >>
         fs[EVERY_EL, o1_fn_shape_at_def, wf_function_def]) >>
      `execute_configured_fn_pass rpolicy (EL j passes) (EL j obs) sj (EL j fs) = SOME out` by
        fs[fn_pass_step_def] >>
      `EVERY (\e. MEM (FST e) (fn_labels (EL j fs))) (resolved ++ out.fpo_data_relabels)` by
        fs[EVERY_MEM] >>
      drule_all execute_configured_fn_pass_relabel_endpoints >> simp[]) >>
  qexists_tac `rs` >> gvs[fn_chain_data_relabels_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> res_tac >> metis_tac[])
  >- (simp[MEM_MAP] >> rpt strip_tac >> metis_tac[])
  >- first_assum ACCEPT_TAC
  >- (qspecl_then [`passes`,`0`,`s`,`fs`,`obs`] mp_tac
        (Q.INST [`shape` |-> `ShapeO2`, `rp` |-> `rpolicy`] fn_chain_label_history) >>
      simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Theorem apply_unit_data_relabels_fixed_refs:
  (!l. MEM l (unit_data_label_refs u) ==> relabel_label rels l = l) ==>
  (apply_unit_data_relabels rels u).cu_data_segment = u.cu_data_segment
Proof
  strip_tac >>
  simp[apply_unit_data_relabels_items] >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >>
  irule MAP_CONG >> simp[] >> qx_gen_tac `ds` >> strip_tac >>
  simp[venomInstTheory.data_section_component_equality] >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >>
  irule MAP_CONG >> simp[] >> Cases >> simp[] >> rw[] >>
  first_x_assum irule >> simp[MEM_unit_data_label_refs] >> metis_tac[]
QED

Definition label_addresses_unique_def:
  label_addresses_unique labels names <=>
    !l. l IN names ==>
        ?a. FLOOKUP labels l = SOME a /\ resolve_label_addr labels a = SOME l
End

Theorem label_addresses_unique_djmp_targets_resolve:
  label_addresses_unique labels refs /\
  (!l. ctx_djmp_listed C l ==> l IN refs) ==>
  djmp_targets_resolve labels C
Proof
  simp[label_addresses_unique_def, djmp_targets_resolve_def] >> metis_tac[]
QED

Theorem schedule_stage_data_refs_disjoint:
  unit_labels_wf
    (u with <|cu_context := ctx;
               cu_data_segment := (apply_unit_data_relabels rels u).cu_data_segment|>) /\
  unit_data_refs_ok
    (u with <|cu_context := ctx;
               cu_data_segment := (apply_unit_data_relabels rels u).cu_data_segment|>) ==>
  DISJOINT (set (unit_data_label_refs (apply_unit_data_relabels rels u)))
    (set ("code_end" :: MAP (\ds. ds.ds_label) u.cu_data_segment))
Proof
  strip_tac >>
  `!l. MEM l (unit_data_label_refs (apply_unit_data_relabels rels u)) ==>
       l <> "code_end" /\ ~MEM l (MAP (\ds. ds.ds_label) u.cu_data_segment)` suffices_by
    (simp[DISJOINT_ALT, Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
  gen_tac >> strip_tac >>
  `MEM l (unit_data_label_refs
    (u with <|cu_context := ctx;
               cu_data_segment := (apply_unit_data_relabels rels u).cu_data_segment|>))` by
    fs[unit_data_label_refs_def, Excl "MEM_unit_data_label_refs"] >>
  drule_all unit_label_refs_avoid_fixed >>
  simp[apply_unit_data_relabels_headers]
QED

Theorem data_sections_step_pullback[local]:
  DISJOINT (set (unit_data_label_refs u))
    (set ("code_end" :: MAP (\ds. ds.ds_label) u.cu_data_segment)) /\
  DISJOINT (set (unit_data_label_refs (apply_unit_data_relabels rels u)))
    (set ("code_end" :: MAP (\ds. ds.ds_label) u.cu_data_segment)) /\
  (!k l. MEM k (unit_data_label_refs u) /\ MEM l (unit_data_label_refs u) /\
         relabel_label rels k = relabel_label rels l ==> k = l) /\
  EVERY (data_section_laid_out vs) (apply_unit_data_relabels rels u).cu_data_segment /\
  label_addresses_unique vs.vs_labels
    (set (unit_data_label_refs (apply_unit_data_relabels rels u))) ==>
  ?labels.
    EVERY (data_section_laid_out (vs with vs_labels := labels)) u.cu_data_segment /\
    label_addresses_unique labels (set (unit_data_label_refs u)) /\
    FLOOKUP labels "code_end" = FLOOKUP vs.vs_labels "code_end" /\
    ((!l. MEM l (unit_data_label_refs u) ==> relabel_label rels l = l) ==>
       labels = vs.vs_labels) /\
    !t. labels_relabeled u rels (t with vs_labels := labels) (t with vs_labels := vs.vs_labels)
Proof
  strip_tac >>
  Cases_on `!l. MEM l (unit_data_label_refs u) ==> relabel_label rels l = l`
  >- (qexists_tac `vs.vs_labels` >>
      drule apply_unit_data_relabels_fixed_refs >> strip_tac >>
      fs[labels_relabeled_def, unit_data_label_refs_def, Excl "MEM_unit_data_label_refs"]) >>
  qabbrev_tac `refs = set (unit_data_label_refs u)` >>
  qabbrev_tac `fixed = set ("code_end" :: MAP (\ds. ds.ds_label) u.cu_data_segment)` >>
  qabbrev_tac `move = \l. if l IN refs then relabel_label rels l else l` >>
  `!l. l IN refs ==> relabel_label rels l NOTIN fixed` by
    (fs[Abbr`refs`, apply_unit_data_relabels_refs, DISJOINT_ALT,
        MEM_MAP, Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
  `!k j. k IN refs UNION fixed /\ j IN refs UNION fixed /\ move k = move j ==> k = j` by
    (simp[] >> rpt gen_tac >> strip_tac >>
     Cases_on `k IN refs` >> Cases_on `j IN refs` >>
     gvs[Abbr`move`, Abbr`refs`, Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
  `FINITE (refs UNION fixed)` by simp[Abbr`refs`, Abbr`fixed`] >>
  drule_then (qspecl_then [`vs.vs_labels`, `move`] (qx_choose_then `labels` assume_tac))
    flookup_pullback_exists >>
  `!l. l IN fixed ==> FLOOKUP labels l = FLOOKUP vs.vs_labels l` by
    (gen_tac >> strip_tac >>
     qpat_assum `!l. FLOOKUP labels l = _` (qspec_then `l` SUBST1_TAC) >>
     `l NOTIN refs` by metis_tac[DISJOINT_ALT] >>
     simp[Abbr`move`]) >>
  `!l. MEM l (unit_data_label_refs u) ==>
        FLOOKUP labels l = FLOOKUP vs.vs_labels (relabel_label rels l)` by
    (rpt strip_tac >>
     qpat_assum `!l. FLOOKUP labels l = _` (qspec_then `l` SUBST1_TAC) >>
     simp[Abbr`refs`, Abbr`move`, Excl "MEM_unit_data_label_refs"]) >>
  `"code_end" IN fixed /\ !ds. MEM ds u.cu_data_segment ==> ds.ds_label IN fixed` by
    (simp_tac bool_ss [Abbr`fixed`, MEM] >> rpt strip_tac >>
     disj2_tac >> simp_tac bool_ss [MEM_MAP] >>
     qexists_tac `ds` >> asm_rewrite_tac[]) >>
  `!t. labels_relabeled u rels (t with vs_labels := labels)
         (t with vs_labels := vs.vs_labels)` by
    (simp[labels_relabeled_def, Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
  qexists_tac `labels` >> simp[] >>
  rpt conj_tac
  >- (irule data_sections_laid_out_pullback >>
      qexistsl_tac [`u.cu_context`, `rels`, `vs`] >>
      conj_tac
      >~ [`labels_relabeled u rels _ vs`]
      >- (`vs with vs_labels := vs.vs_labels = vs` by (Cases_on `vs` >> simp[]) >>
          qpat_assum `!t. labels_relabeled u rels _ _`
            (qspec_then `vs` (ACCEPT_TAC o REWRITE_RULE
              [ASSUME ``vs with vs_labels := vs.vs_labels = vs``]))) >>
      `u with cu_context := u.cu_context = u` by (Cases_on `u` >> simp[]) >>
      asm_rewrite_tac[]) >>
  pure_rewrite_tac [label_addresses_unique_def] >>
  qx_gen_tac `l` >> strip_tac >>
  `move l IN set (unit_data_label_refs (apply_unit_data_relabels rels u))` by
    (simp_tac bool_ss [Abbr`move`, ASSUME ``l IN refs``, apply_unit_data_relabels_refs, MEM_MAP] >>
     qexists_tac `l` >> qpat_assum `l IN refs` mp_tac >>
     simp_tac bool_ss [Abbr`refs`]) >>
  qpat_x_assum `label_addresses_unique vs.vs_labels _`
    (drule_then (qx_choose_then `a` strip_assume_tac) o
      REWRITE_RULE [label_addresses_unique_def]) >>
  qexists_tac `a` >> irule resolve_label_addr_pullback >>
  qexistsl_tac [`refs UNION fixed`, `move`, `vs.vs_labels`] >>
  rpt conj_tac
  >~ [`l IN refs UNION fixed`]
  >- (pure_rewrite_tac [IN_UNION] >> disj1_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Theorem o2_stage_sections_chain:
  (!k. k < n ==>
     EVERY (\e. FST e <> "code_end" /\
                !ds. MEM ds u.cu_data_segment ==> FST e <> ds.ds_label)
       (rels k)) /\
  (!k. k <= n ==>
     DISJOINT (set (unit_data_label_refs
       (apply_unit_data_relabels (FLAT (GENLIST rels k)) u)))
       (set ("code_end" :: MAP (\ds. ds.ds_label) u.cu_data_segment))) /\
  (!k l m. k < n /\
     MEM l (unit_data_label_refs (apply_unit_data_relabels (FLAT (GENLIST rels k)) u)) /\
     MEM m (unit_data_label_refs (apply_unit_data_relabels (FLAT (GENLIST rels k)) u)) /\
     relabel_label (rels k) l = relabel_label (rels k) m ==> l = m) /\
  EVERY (data_section_laid_out vs)
    (apply_unit_data_relabels (FLAT (GENLIST rels n)) u).cu_data_segment /\
  label_addresses_unique vs.vs_labels
    (set (unit_data_label_refs (apply_unit_data_relabels (FLAT (GENLIST rels n)) u))) ==>
  ?labs.
    labs n = vs.vs_labels /\
    !k. k <= n ==>
      EVERY (data_section_laid_out (vs with vs_labels := labs k))
        (apply_unit_data_relabels (FLAT (GENLIST rels k)) u).cu_data_segment /\
      label_addresses_unique (labs k)
        (set (unit_data_label_refs (apply_unit_data_relabels (FLAT (GENLIST rels k)) u))) /\
      FLOOKUP (labs k) "code_end" = FLOOKUP vs.vs_labels "code_end" /\
      (k < n ==>
         ((!l. MEM l (unit_data_label_refs
              (u with cu_data_segment :=
                 (apply_unit_data_relabels (FLAT (GENLIST rels k)) u).cu_data_segment))
            ==> relabel_label (rels k) l = l) ==> labs k = labs (SUC k)) /\
         !t. labels_relabeled
               (u with cu_data_segment :=
                  (apply_unit_data_relabels (FLAT (GENLIST rels k)) u).cu_data_segment)
               (rels k)
               (t with vs_labels := labs k) (t with vs_labels := labs (SUC k)))
Proof
  qid_spec_tac `vs` >> Induct_on `n`
  >- (simp[apply_unit_data_relabels_def] >> rpt strip_tac >> qexists_tac `K vs.vs_labels` >>
      simp[apply_unit_data_relabels_def]) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = apply_unit_data_relabels (FLAT (GENLIST rels n)) u` >>
  `apply_unit_data_relabels (rels n) mid =
    apply_unit_data_relabels (FLAT (GENLIST rels (SUC n))) u` by
    simp[GENLIST, SNOC_APPEND, FLAT_APPEND, apply_unit_data_relabels_append, Abbr`mid`] >>
  `MAP (\ds. ds.ds_label) mid.cu_data_segment = MAP (\ds. ds.ds_label) u.cu_data_segment` by
    simp[Abbr`mid`, apply_unit_data_relabels_headers] >>
  `DISJOINT (set (unit_data_label_refs mid))
     (set ("code_end" :: MAP (\ds. ds.ds_label) mid.cu_data_segment)) /\
   DISJOINT (set (unit_data_label_refs (apply_unit_data_relabels (rels n) mid)))
     (set ("code_end" :: MAP (\ds. ds.ds_label) mid.cu_data_segment))` by
    (qpat_assum `!k. k <= SUC n ==> DISJOINT _ _`
       (fn th => mp_tac (Q.SPEC `n` th) >> mp_tac (Q.SPEC `SUC n` th)) >>
     gvs[Abbr`mid`]) >>
  `!l m. MEM l (unit_data_label_refs mid) /\ MEM m (unit_data_label_refs mid) /\
         relabel_label (rels n) l = relabel_label (rels n) m ==> l = m` by
    (qpat_assum `!k l m. _ ==> l = m` (qspec_then `n` mp_tac) >> simp[Abbr`mid`]) >>
  `EVERY (data_section_laid_out vs) (apply_unit_data_relabels (rels n) mid).cu_data_segment /\
   label_addresses_unique vs.vs_labels
     (set (unit_data_label_refs (apply_unit_data_relabels (rels n) mid)))` by simp[] >>
  drule_all_then (qx_choose_then `labels` strip_assume_tac) data_sections_step_pullback >>
  qpat_x_assum `!vs. _ ==> ?labs. _`
    (qspec_then `vs with vs_labels := labels` mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> `k < SUC n` by decide_tac >>
          qpat_assum `!k. k < SUC n ==> EVERY _ _`
            (qspec_then `k` (fn th => drule_then ACCEPT_TAC th)))
      >- (rpt strip_tac >> `k <= SUC n` by decide_tac >>
          qpat_assum `!k. k <= SUC n ==> DISJOINT _ _`
            (qspec_then `k` (fn th => drule_then ACCEPT_TAC th)))
      >- (rpt strip_tac >> `k < SUC n` by decide_tac >>
          qpat_assum `!k l m. _ ==> l = m`
            (qspecl_then [`k`, `l`, `m`] (fn th => drule_all_then ACCEPT_TAC th)))
      >- first_assum ACCEPT_TAC >>
      simp_tac (srw_ss ()) [] >> first_assum ACCEPT_TAC) >>
  `!m. (vs with vs_labels := labels) with vs_labels := m = vs with vs_labels := m` by
    simp[venom_state_component_equality] >>
  disch_then (qx_choose_then `labs`
    (strip_assume_tac o SIMP_RULE (srw_ss ()) [Excl "MEM_unit_data_label_refs"])) >>
  qexists_tac `\k. if k = SUC n then vs.vs_labels else labs k` >>
  simp_tac bool_ss [] >> qx_gen_tac `k` >> strip_tac >>
  Cases_on `k = SUC n`
  >- (qpat_x_assum `k = SUC n` SUBST_ALL_TAC >>
      `vs with vs_labels := vs.vs_labels = vs` by (Cases_on `vs` >> simp[]) >>
      `~(SUC n < SUC n)` by decide_tac >> asm_rewrite_tac []) >>
  `k <= n` by decide_tac >>
  qpat_assum `!k. k <= n ==> _` (qspec_then `k` (drule_then strip_assume_tac)) >>
  `FLOOKUP (labs k) "code_end" = FLOOKUP vs.vs_labels "code_end"` by
    metis_tac[] >>
  simp_tac bool_ss [ASSUME ``k <> SUC n``] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  strip_tac >> Cases_on `k = n`
  >- (qpat_x_assum `k = n` SUBST_ALL_TAC >>
      `u with cu_data_segment := mid.cu_data_segment = mid` by
        simp[compilation_unit_component_equality, Abbr`mid`, apply_unit_data_relabels_context] >>
      qpat_assum `Abbrev (mid = _)`
        (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      asm_rewrite_tac []) >>
  `k < n /\ SUC k <> SUC n` by decide_tac >>
  qpat_assum `k < n ==> _` (drule_then mp_tac) >>
  simp_tac bool_ss [ASSUME ``SUC k <> SUC n``]
QED

Theorem o2_stage_label_maps_equal:
  i <= j /\
  (!k. i <= k /\ k < j ==>
     ((!l. MEM l (refs k) ==> relabel_label (rels k) l = l) ==>
       labs k = labs (SUC k))) /\
  (!k l. i <= k /\ k < j /\ MEM l (refs k) ==> relabel_label (rels k) l = l) ==>
  labs i = labs j
Proof
  strip_tac >>
  `!d. i + d <= j ==> labs i = labs (i + d)` suffices_by
    (disch_then (qspec_then `j - i` mp_tac) >>
     `i + (j - i) = j` by decide_tac >> simp[]) >>
  Induct >> simp[] >> strip_tac >>
  `i <= i + d /\ i + d < j /\ i + d <= j` by decide_tac >>
  `labs (i + d) = labs (SUC (i + d))` by metis_tac[] >>
  `i + SUC d = SUC (d + i)` by decide_tac >> simp[]
QED
