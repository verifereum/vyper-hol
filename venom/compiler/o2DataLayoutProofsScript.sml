Theory o2DataLayoutProofs
Ancestors
  o2DataLayout o1PassLift o1PassContract finite_map unitTransformDefs
  stateEquiv venomExecSemantics venomState passSimulationDefs
  unitLabelMap venomFnScheduleRunnerProps venomCompilerTypes venomInst
  venomCompilerWf venomExecProofs symbolResolve asmIR
  alist list pair pred_set rich_list sorting

Theorem unit_result_rel_with_labels[local]:
  unit_result_rel r (result_with_labels labels r') <=> unit_result_rel r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[unit_result_rel_def, result_with_labels_def, observable_equiv_def]
QED

Theorem fold_data_relabels_section[local]:
  !rels ds.
    FOLDL (\section entry. map_unit_data_section [entry] section) ds rels =
    ds with ds_items := MAP
      (\item. case item of
         DataBytes bytes => DataBytes bytes
       | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items
Proof
  Induct
  >- (simp[relabel_label_def] >>
      `(\item. case item of DataBytes bytes => DataBytes bytes
                         | DataLabel l => DataLabel l) = I`
        by (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
      simp[]) >>
  Cases_on `h` >>
  simp[map_unit_data_section_def, MAP_MAP_o, combinTheory.o_DEF,
       data_section_component_equality] >>
  gen_tac >> irule MAP_CONG >> simp[] >>
  Cases >> simp[map_unit_data_item_def, relabel_label_def, ALOOKUP_def] >>
  Cases_on `q = s` >> simp[]
QED

Theorem apply_unit_data_relabels_items:
  (apply_unit_data_relabels rels unit).cu_data_segment =
  MAP (\ds. ds with ds_items := MAP
        (\item. case item of
           DataBytes bytes => DataBytes bytes
         | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items)
      unit.cu_data_segment
Proof
  simp[apply_unit_data_relabels_segment, fold_data_relabels_section]
QED

Theorem apply_unit_data_relabels_refs:
  unit_data_label_refs (apply_unit_data_relabels rels unit) =
  MAP (relabel_label rels) (unit_data_label_refs unit)
Proof
  simp[unit_data_label_refs_def, apply_unit_data_relabels_items,
       MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[data_section_label_refs_def, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> Cases >>
  simp[data_item_label_refs_def]
QED

Theorem apply_unit_data_relabels_headers:
  MAP (\ds. ds.ds_label) (apply_unit_data_relabels rels unit).cu_data_segment =
  MAP (\ds. ds.ds_label) unit.cu_data_segment
Proof
  simp[apply_unit_data_relabels_items, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem relabel_label_append:
  relabel_label (xs ++ ys) = relabel_label ys o relabel_label xs
Proof
  simp[FUN_EQ_THM, relabel_label_def, FOLDL_APPEND]
QED

Theorem relabel_label_nil[simp]:
  relabel_label [] = I
Proof
  simp[FUN_EQ_THM, relabel_label_def]
QED

Theorem relabel_label_cons:
  !p ps. relabel_label (p::ps) = relabel_label ps o relabel_label [p]
Proof
  simp[FUN_EQ_THM, relabel_label_def, pairTheory.FORALL_PROD]
QED

Theorem relabel_label_in_set:
  !rels l.
    EVERY (\entry. FST entry IN labels /\ SND entry IN labels) rels ==>
    (relabel_label rels l IN labels <=> l IN labels) /\
    (l NOTIN labels ==> relabel_label rels l = l)
Proof
  Induct >> simp[relabel_label_def] >>
  Cases_on `h` >>
  simp[GSYM relabel_label_def] >> metis_tac[]
QED

Theorem relabel_label_flat_bounds[local]:
  !domains relss.
    LIST_REL (\ls rs. EVERY (\p. MEM (FST p) ls /\ MEM (SND p) ls) rs) domains relss ==>
    EVERY (\p. MEM (FST p) (FLAT domains) /\ MEM (SND p) (FLAT domains)) (FLAT relss)
Proof
  Induct >- (Cases >> simp[]) >>
  gen_tac >> Cases >> fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]
QED

Theorem relabel_label_flat_owner:
  !domains relss i l.
    LIST_REL (\ls rs. EVERY (\p. MEM (FST p) ls /\ MEM (SND p) ls) rs) domains relss /\
    ALL_DISTINCT (FLAT domains) /\ i < LENGTH domains /\ MEM l (EL i domains) ==>
    relabel_label (FLAT relss) l = relabel_label (EL i relss) l
Proof
  Induct >- simp[] >>
  gen_tac >> Cases >> simp[ALL_DISTINCT_APPEND, relabel_label_append] >>
  rpt gen_tac >> strip_tac >>
  rename1 `ALL_DISTINCT (FLAT domains)` >>
  rename1 `LIST_REL _ domains relss` >>
  rename1 `EVERY (\p. MEM (FST p) dom /\ MEM (SND p) dom) rs` >>
  Cases_on `i` >> fs[]
  >- (`relabel_label rs l IN set dom` by metis_tac[relabel_label_in_set] >>
      drule relabel_label_flat_bounds >> strip_tac >>
      `relabel_label rs l NOTIN set (FLAT domains)` by metis_tac[] >>
      metis_tac[relabel_label_in_set]) >>
  `l IN set (FLAT domains)` by metis_tac[MEM_FLAT, EL_MEM] >>
  `l NOTIN set dom` by metis_tac[] >>
  `relabel_label rs l = l` by metis_tac[relabel_label_in_set] >>
  simp[]
QED

Theorem relabel_label_commute[local]:
  EVERY (\entry. FST entry IN A /\ SND entry IN A) xs /\
  EVERY (\entry. FST entry IN B /\ SND entry IN B) ys /\
  DISJOINT A B ==>
  relabel_label (xs ++ ys) l = relabel_label (ys ++ xs) l
Proof
  simp[relabel_label_append, DISJOINT_DEF, EXTENSION] >>
  rpt strip_tac >>
  Cases_on `l IN A`
  >- metis_tac[relabel_label_in_set] >>
  Cases_on `l IN B` >> metis_tac[relabel_label_in_set]
QED

Theorem apply_unit_data_relabels_commute:
  EVERY (\entry. FST entry IN A /\ SND entry IN A) xs /\
  EVERY (\entry. FST entry IN B /\ SND entry IN B) ys /\
  DISJOINT A B ==>
  apply_unit_data_relabels (xs ++ ys) unit =
  apply_unit_data_relabels (ys ++ xs) unit
Proof
  simp[compilation_unit_component_equality, apply_unit_data_relabels_context,
       apply_unit_data_relabels_items] >>
  rpt strip_tac >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[data_section_component_equality] >>
  irule MAP_CONG >> simp[] >> Cases >> simp[] >>
  metis_tac[relabel_label_commute]
QED

Theorem apply_unit_data_relabels_append:
  apply_unit_data_relabels (xs ++ ys) unit =
  apply_unit_data_relabels ys (apply_unit_data_relabels xs unit)
Proof
  simp[apply_unit_data_relabels_def, FOLDL_APPEND]
QED

Overload relabel_endpoints[local] = ``\rs. set (MAP FST rs ++ MAP SND rs)``

Theorem apply_unit_data_relabels_perm:
  !relss ordered. PERM relss ordered ==>
    (!xs ys. MEM xs relss /\ MEM ys relss /\ xs <> ys ==>
             DISJOINT (relabel_endpoints xs) (relabel_endpoints ys)) ==>
    !unit. apply_unit_data_relabels (FLAT relss) unit =
           apply_unit_data_relabels (FLAT ordered) unit
Proof
  ho_match_mp_tac PERM_STRONG_IND >> rpt conj_tac
  >- simp[]
  >- (simp[apply_unit_data_relabels_append] >> metis_tac[])
  >- (rpt strip_tac >>
      rename1 `PERM xs ys` >>
      rename1 `apply_unit_data_relabels (FLAT (a::b::xs)) unit = _` >>
      `!u. apply_unit_data_relabels (FLAT xs) u =
           apply_unit_data_relabels (FLAT ys) u` by metis_tac[listTheory.MEM] >>
      asm_simp_tac std_ss [FLAT, apply_unit_data_relabels_append] >>
      AP_TERM_TAC >> simp[GSYM apply_unit_data_relabels_append] >>
      Cases_on `a = b` >> simp[] >>
      irule apply_unit_data_relabels_commute >>
      qexistsl_tac [`relabel_endpoints a`, `relabel_endpoints b`] >>
      simp[EVERY_MEM, MEM_MAP] >> metis_tac[listTheory.MEM]) >>
  metis_tac[PERM_MEM_EQ]
QED

Theorem flookup_pullback_exists[local]:
  FINITE keys ==>
  ?m. !l. FLOOKUP m l = if l IN keys then FLOOKUP offsets (move l) else NONE
Proof
  strip_tac >>
  qabbrev_tac `ks = {l | move l IN FDOM offsets} INTER keys` >>
  `FINITE ks` by simp[Abbr`ks`, FINITE_INTER] >>
  qexists_tac `FUN_FMAP (\l. offsets ' (move l)) ks` >>
  simp[FLOOKUP_FUN_FMAP, Abbr`ks`, FLOOKUP_DEF] >>
  gen_tac >> Cases_on `l IN keys` >> simp[]
QED

Theorem resolve_label_addr_unique_lookup[local]:
  (!k. FLOOKUP offsets k = SOME a <=> k = l) ==>
  resolve_label_addr offsets a = SOME l
Proof
  strip_tac >>
  `{k | FLOOKUP offsets k = SOME a} = {l}` by simp[EXTENSION] >>
  simp[resolve_label_addr_def, SING_DEF, CHOICE_SING]
QED

Theorem resolve_label_addr_pullback[local]:
  (!k. FLOOKUP m k = if k IN keys then FLOOKUP n (move k) else NONE) /\
  (!k j. k IN keys /\ j IN keys /\ move k = move j ==> k = j) /\
  l IN keys /\ resolve_label_addr n a = SOME (move l) ==>
  FLOOKUP m l = SOME a /\ resolve_label_addr m a = SOME l
Proof
  strip_tac >> drule resolve_label_addr_some_unique >> strip_tac >>
  `FLOOKUP m l = SOME a` by metis_tac[] >> simp[] >>
  irule resolve_label_addr_unique_lookup >>
  gen_tac >>
  qpat_assum `!k. FLOOKUP m k = _` (fn th => once_rewrite_tac[th]) >>
  Cases_on `k IN keys` >> fs[] >> metis_tac[]
QED

Theorem encode_relabeled_section[local]:
  (!l. MEM (DataLabel l) ds.ds_items ==>
       FLOOKUP t.vs_labels (relabel_label rels l) = FLOOKUP s.vs_labels l) ==>
  MAP (encode_inst (w2n o_f t.vs_labels))
      (data_section_asm
        (ds with ds_items := MAP
          (\item. case item of
             DataBytes bytes => DataBytes bytes
           | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items)) =
  MAP (encode_inst (w2n o_f s.vs_labels)) (data_section_asm ds)
Proof
  simp[data_section_asm_def, MAP_MAP_o, combinTheory.o_DEF, encode_inst_def] >>
  strip_tac >> irule MAP_CONG >> simp[] >>
  Cases >> simp[encode_inst_def, FLOOKUP_o_f]
QED

Theorem data_section_laid_out_pullback[local]:
  t.vs_code = s.vs_code /\
  FLOOKUP t.vs_labels ds.ds_label = FLOOKUP s.vs_labels ds.ds_label /\
  (!l. MEM (DataLabel l) ds.ds_items ==>
       FLOOKUP t.vs_labels (relabel_label rels l) = FLOOKUP s.vs_labels l) /\
  data_section_laid_out t
    (ds with ds_items := MAP
      (\item. case item of
         DataBytes bytes => DataBytes bytes
       | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items) ==>
  data_section_laid_out s ds
Proof
  strip_tac >> drule encode_relabeled_section >> strip_tac >>
  gvs[data_section_laid_out_def] >> rpt strip_tac >>
  `MEM (DataLabel (relabel_label rels l))
     (MAP (\item. case item of
        DataBytes bytes => DataBytes bytes
      | DataLabel k => DataLabel (relabel_label rels k)) ds.ds_items)` by
    (simp[MEM_MAP] >> qexists_tac `DataLabel l` >> simp[]) >>
  qpat_x_assum `!l. MEM (DataLabel l) (MAP _ _) ==> _`
    (drule_then strip_assume_tac) >>
  metis_tac[]
QED

Theorem data_sections_laid_out_pullback[local]:
  labels_relabeled unit rels s t /\
  EVERY (data_section_laid_out t)
    (apply_unit_data_relabels rels (unit with cu_context := ctx)).cu_data_segment ==>
  EVERY (data_section_laid_out s) unit.cu_data_segment
Proof
  simp[apply_unit_data_relabels_items, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  irule data_section_laid_out_pullback >>
  qexistsl_tac [`rels`, `t`] >> simp[] >>
  fs[labels_relabeled_def] >>
  rpt conj_tac
  >~ [`t.vs_code = s.vs_code`]
  >- (qpat_assum `t = s with vs_labels := _`
        (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
      simp[])
  >~ [`FLOOKUP t.vs_labels _.ds_label = _`] >- metis_tac[] >>
  rpt strip_tac >>
  `MEM l (unit_data_label_refs unit)` by
    (simp[MEM_unit_data_label_refs] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem unit_label_refs_avoid_fixed[local]:
  unit_labels_wf unit /\ unit_data_refs_ok unit /\
  MEM l (unit_data_label_refs unit) ==>
  l <> "code_end" /\ ~MEM l (MAP (\ds. ds.ds_label) unit.cu_data_segment)
Proof
  simp[unit_labels_wf_def, unit_data_labels_consistent_def, unit_data_refs_ok_def,
       EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Theorem unit_data_layout_pullback:
  unit_labels_wf unit /\ unit_data_refs_ok unit /\
  unit_labels_wf (apply_unit_data_relabels rels (unit with cu_context := ctx)) /\
  unit_data_refs_ok (apply_unit_data_relabels rels (unit with cu_context := ctx)) /\
  (!k l. MEM k (unit_data_label_refs unit) /\ MEM l (unit_data_label_refs unit) /\
         relabel_label rels k = relabel_label rels l ==> k = l) /\
  (!l. ctx_djmp_listed unit.cu_context l ==>
       ctx_djmp_listed ctx (relabel_label rels l)) /\
  unit_data_layout (apply_unit_data_relabels rels (unit with cu_context := ctx)) t ==>
  ?s. labels_relabeled unit rels s t /\ unit_data_layout unit s
Proof
  strip_tac >>
  qabbrev_tac `unit' = apply_unit_data_relabels rels (unit with cu_context := ctx)` >>
  qabbrev_tac `fixed = set ("code_end" :: MAP (\ds. ds.ds_label) unit.cu_data_segment)` >>
  qabbrev_tac `refs = set (unit_data_label_refs unit)` >>
  qabbrev_tac `move = \l. if l IN refs then relabel_label rels l else l` >>
  `DISJOINT refs fixed` by
    (simp[Abbr`fixed`, Abbr`refs`, DISJOINT_ALT, Excl "MEM_unit_data_label_refs"] >>
     metis_tac[unit_label_refs_avoid_fixed]) >>
  `!l. l IN refs ==> relabel_label rels l NOTIN fixed` by
    (gen_tac >> strip_tac >>
     `unit_data_label_refs (unit with cu_context := ctx) = unit_data_label_refs unit` by
       simp[unit_data_label_refs_def] >>
     `MEM (relabel_label rels l) (unit_data_label_refs unit')` by
       (qpat_x_assum `l IN refs` mp_tac >>
        simp[Abbr`unit'`, Abbr`refs`, apply_unit_data_relabels_refs, MEM_MAP,
             Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
     drule_all unit_label_refs_avoid_fixed >>
     simp[Abbr`unit'`, Abbr`fixed`, apply_unit_data_relabels_headers]) >>
  `FINITE (refs UNION fixed)` by simp[Abbr`refs`, Abbr`fixed`] >>
  drule_then (qspecl_then [`t.vs_labels`, `move`] strip_assume_tac)
    flookup_pullback_exists >>
  qexists_tac `t with vs_labels := m` >>
  `labels_relabeled unit rels (t with vs_labels := m) t` by
    (simp[labels_relabeled_def, Excl "MEM_unit_data_label_refs"] >>
     qpat_assum `!l. FLOOKUP m l = _` (fn th => simp[th]) >>
     gvs[Abbr`move`, Abbr`fixed`, Abbr`refs`, DISJOINT_ALT,
         Excl "MEM_unit_data_label_refs"] >>
     conj_tac
     >- (`~MEM "code_end" (unit_data_label_refs unit)` by metis_tac[] >> simp[]) >>
     rpt strip_tac >>
     `MEM ds.ds_label (MAP (\ds. ds.ds_label) unit.cu_data_segment)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     `~MEM ds.ds_label (unit_data_label_refs unit)` by metis_tac[] >> simp[]) >>
  fs[unit_data_layout_def, apply_unit_data_relabels_context, Abbr`unit'`] >>
  conj_tac >- metis_tac[data_sections_laid_out_pullback] >>
  simp[djmp_targets_resolve_def] >> rpt strip_tac >>
  `l IN refs /\ ctx_djmp_listed ctx (move l)` by
    (gvs[Abbr`refs`, Abbr`move`, unit_data_refs_ok_def] >> metis_tac[]) >>
  `?a. resolve_label_addr t.vs_labels a = SOME (move l)` by
    metis_tac[djmp_targets_resolve_def] >>
  pop_assum strip_assume_tac >>
  `!k j. k IN refs UNION fixed /\ j IN refs UNION fixed /\ move k = move j ==> k = j` by
    (simp[] >> rpt gen_tac >> strip_tac >>
     Cases_on `k IN refs` >> Cases_on `j IN refs` >>
     gvs[Abbr`move`] >> metis_tac[]) >>
  `FLOOKUP m l = SOME a /\ resolve_label_addr m a = SOME l` by
    (irule resolve_label_addr_pullback >>
     qexistsl_tac [`refs UNION fixed`, `move`, `t.vs_labels`] >> simp[]) >>
  qexists_tac `a` >> simp[] >> metis_tac[resolve_label_addr_some_unique]
QED

Theorem labels_relabeled_entry[local]:
  labels_relabeled unit rels s t ==>
  labels_relabeled unit rels
    (s with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    (t with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  simp[labels_relabeled_def] >> strip_tac >>
  qpat_assum `t = s with vs_labels := t.vs_labels`
    (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[]
QED

Theorem ctx_relabel_bisim_ctx_sim_fuel:
  ctx_relabel_bisim f unit rels C' /\
  C'.ctx_entry = unit.cu_context.ctx_entry /\
  (!fuel v t. run_context fuel unit.cu_context s <> IntRet v t) /\
  s.vs_vars = FEMPTY /\ ~s.vs_halted /\
  labels_relabeled unit rels s s' /\
  djmp_targets_resolve s.vs_labels unit.cu_context /\
  djmp_targets_resolve s'.vs_labels C' ==>
  ctx_sim_fuel f D unit.cu_context C' s s'
Proof
  strip_tac >> simp[ctx_sim_fuel_def] >> rpt strip_tac >>
  Cases_on `unit.cu_context.ctx_entry` >>
  gvs[run_context_def, terminates_def] >>
  rename1 `unit.cu_context.ctx_entry = SOME name` >>
  Cases_on `lookup_function name unit.cu_context.ctx_functions` >>
  gvs[terminates_def] >>
  rename1 `lookup_function name unit.cu_context.ctx_functions = SOME fn` >>
  fs[ctx_relabel_bisim_def] >> first_x_assum drule >> strip_tac >>
  Cases_on `fn_entry_label fn` >> gvs[run_function_def, terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `entry = s with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `entry' = s' with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_state fn entry` by simp[Abbr`entry`, context_fn_entry_state] >>
  `labels_relabeled unit rels entry entry'` by
    simp[Abbr`entry`, Abbr`entry'`, labels_relabeled_entry] >>
  `entry.vs_labels = s.vs_labels /\ entry'.vs_labels = s'.vs_labels` by
    simp[Abbr`entry`, Abbr`entry'`] >>
  first_x_assum (qspecl_then [`entry`, `entry'`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!n. _ ==> frame_result_rel (run_blocks n _ _ _) _`
    (qspec_then `fuel` mp_tac) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  irule unit_result_rel_dead_result_rel >>
  drule frame_result_rel_unit >> simp[unit_result_rel_with_labels]
QED

Theorem eval_operand_relabeled:
  labels_relabeled unit rels s s' /\
  (!l. op = Label l ==>
       l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l) ==>
  eval_operand op s' = eval_operand op s
Proof
  Cases_on `op` >> simp[labels_relabeled_def, eval_operand_def] >>
  rpt strip_tac
  >- (qpat_assum `s' = s with vs_labels := s'.vs_labels`
        (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
      simp[lookup_var_def]) >>
  metis_tac[]
QED
