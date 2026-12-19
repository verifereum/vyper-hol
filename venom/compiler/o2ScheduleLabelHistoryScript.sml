Theory o2ScheduleLabelHistory
Ancestors
  o1FnScheduleDecomp o1FnScheduleDecompHelpers o1PassContract
  venomFnScheduleRunner venomFnScheduleRunnerProps o2ScheduleRelabel
  o2DataLayout o2DataLayoutProofs venomCompilerWf pair venomInst irSupply list
  fnScheduleRowContract o2DataLabelRefs

Theorem fn_chain_label_history:
  !passes k s fs obs.
    fn_chain rp passes s fs obs /\
    rows_step_contracts_from_with_shape shape R rp k passes /\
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
  Induct
  >- (simp[fn_chain_def] >> rpt strip_tac >> gvs[] >>
      `i = 0 /\ j = 0 /\ m = 0` by decide_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  fs[fn_chain_def, rows_step_contracts_from_with_shape_def, rows_step_contract_with_shape_def] >>
  gvs[] >>
  rename1 `fn_pass_step rp pass observed s fn out` >>
  `o1_ctx_shape_at shape observed.cu_context /\
   EVERY (\g. ?m. R m g) observed.cu_context.ctx_functions /\ R k fn` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `fresh_names_ok s fn out.fpo_function /\ ir_supply_inst_ok out.fpo_supply` by
    metis_tac[] >>
  `list_subset s.irs_used_labels out.fpo_supply.irs_used_labels` by
    fs[fn_pass_step_def, ir_supply_extends_def] >>
  `!l. MEM l (fn_labels fn) ==> MEM l out.fpo_supply.irs_used_labels` by
    (rpt strip_tac >>
     `MEM l s.irs_used_labels` by
       metis_tac[fn_pass_step_def, lookup_unique_function_member, unit_supply_member_label] >>
     fs[list_subset_def, EVERY_MEM]) >>
  first_x_assum (qspecl_then [`SUC k`, `out.fpo_supply`, `out.fpo_function::rest`, `obs'`]
    mp_tac) >>
  impl_tac >-
    (simp[] >> qx_gen_tac `j` >> strip_tac >>
     qpat_x_assum `!j. j < SUC (LENGTH passes) ==> _`
       (qspec_then `SUC j` mp_tac) >> simp[arithmeticTheory.ADD_CLAUSES]) >>
  strip_tac >>
  conj_tac
  >- (qx_genl_tac [`j`,`l`] >> Cases_on `j` >> simp[] >>
      strip_tac >> fs[list_subset_def, EVERY_MEM, fresh_names_ok_def] >> metis_tac[]) >>
  qx_genl_tac [`i`,`j`,`m`,`l`] >>
  namedCases_on `j` ["", "j1"]
  >- (Cases_on `i` >> simp[]) >>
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

Theorem relabel_label_target[local]:
  !rels l. relabel_label rels l = l \/ MEM (relabel_label rels l) (MAP SND rels)
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[Once relabel_label_cons] >>
  rpt gen_tac >>
  rename1 `relabel_label [(source,target)] l` >>
  Cases_on `source = l` >> simp[relabel_label_def] >>
  simp[GSYM relabel_label_def] >> metis_tac[]
QED

Theorem data_relabels_stage_consistency:
  unit_data_labels_consistent (units 0) /\
  unit_data_labels_consistent (units n) /\
  (!k. k < n ==>
     unit_data_label_refs (units (SUC k)) =
       MAP (relabel_label (rels k)) (unit_data_label_refs (units k)) /\
     EVERY (\e. MEM (FST e) (unit_label_namespace (units k)) /\
                (MEM (SND e) (unit_label_namespace (units k)) \/
                 MEM (SND e) (unit_label_namespace (units (SUC k))))) (rels k)) /\
  (!i j m l. i <= j /\ j <= m /\ m <= n /\
     MEM l (unit_label_namespace (units i)) /\
     MEM l (unit_label_namespace (units m)) ==>
     MEM l (unit_label_namespace (units j))) ==>
  !k. k <= n ==> unit_data_labels_consistent (units k)
Proof
  strip_tac >>
  `!k l. k <= n /\ MEM l (unit_data_label_refs (units k)) ==>
          ?j. j <= k /\ MEM l (unit_label_namespace (units j))` by
    (Induct
     >- (simp[unit_data_labels_consistent_def, EVERY_MEM,
          Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
         fs[unit_data_labels_consistent_def, EVERY_MEM,
          Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"]) >>
     rpt strip_tac >>
     `k < n` by decide_tac >>
     qpat_assum `!k. k < n ==> _` (qspec_then `k` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `MEM l (unit_data_label_refs (units (SUC k)))` mp_tac >>
     simp[MEM_MAP, Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >> strip_tac >>
     rename1 `MEM l0 (unit_data_label_refs (units k))` >>
     Cases_on `relabel_label (rels k) l0 = l0`
      >- (qpat_x_assum `!l. k <= n /\ MEM l (unit_data_label_refs (units k)) ==> _`
           (qspec_then `l0` mp_tac) >>
         impl_tac >- simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
         disch_then (qx_choose_then `j` strip_assume_tac) >>
         qexists_tac `j` >> simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >> decide_tac) >>
     `MEM (relabel_label (rels k) l0) (MAP SND (rels k))` by
       metis_tac[relabel_label_target] >>
     fs[MEM_MAP, EVERY_MEM, Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
     rename1 `MEM e (rels k)` >>
     qpat_x_assum `!e. MEM e (rels k) ==> _` (drule_then strip_assume_tac)
     >- (qexists_tac `k` >> simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"])
     >> qexists_tac `SUC k` >> simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"]) >>
  `!d. d <= n ==> unit_data_labels_consistent (units (n - d))` by
    (Induct >- simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
     strip_tac >>
     qabbrev_tac `k = n - SUC d` >>
     `k < n /\ SUC k = n - d` by (simp[Abbr`k`] >> decide_tac) >>
     `unit_data_labels_consistent (units (SUC k))` by simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
     simp[unit_data_labels_consistent_def, EVERY_MEM,
          Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
     qx_gen_tac `l` >> strip_tac >>
     qpat_assum `!k. k < n ==> _` (qspec_then `k` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     Cases_on `MEM l (MAP FST (rels k))`
     >- (fs[MEM_MAP, EVERY_MEM, Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >> metis_tac[]) >>
     `relabel_label (rels k) l = l` by metis_tac[relabel_label_avoids_sources] >>
     `MEM l (unit_data_label_refs (units (SUC k)))` by
       (qpat_assum `unit_data_label_refs (units (SUC k)) = _` (fn th => simp[th, MEM_MAP, Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"]) >>
        qexists_tac `l` >> simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"]) >>
     `MEM l (unit_label_namespace (units (SUC k)))` by
       (fs[unit_data_labels_consistent_def, EVERY_MEM,
          Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >>
        metis_tac[]) >>
     `?j. j <= k /\ MEM l (unit_label_namespace (units j))` by
       (qpat_assum `!k l. k <= n /\ _ ==> _` (qspecl_then [`k`, `l`] mp_tac) >>
        simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"] >> decide_tac) >>
     qpat_assum `!i j m l. _ ==> _`
       (qspecl_then [`j`, `k`, `SUC k`, `l`] mp_tac) >> simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"]) >>
  rpt strip_tac >>
  first_x_assum (qspec_then `n - k` mp_tac) >>
  `n - (n - k) = k` by decide_tac >> simp[Excl "MEM_unit_data_label_refs", Excl "MEM_unit_label_namespace"]
QED

Definition fn_chain_data_relabels_def:
  fn_chain_data_relabels rpolicy passes section_names fs obs rs <=>
    LENGTH rs = LENGTH passes /\
    (!j. j < LENGTH passes ==>
       ?sj out resolved.
         fn_pass_step rpolicy (EL j passes) (EL j obs) sj (EL j fs) out /\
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
