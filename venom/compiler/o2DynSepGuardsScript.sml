Theory o2DynSepGuards
Ancestors
  o2DynSepTransport o2DynRootsDefs decodeAbortDefs loadElimDefs
  pointerConfinedDefs codegenRel contextCodegenRel venomExecSemantics
  loadElimFrameVisits loadElimTableRootFresh loadElimDynRooted simplifyCfgFixupStatic
  o2RootOccurrence assignElimDefs assignElimMap venomWfProps
  venomWf venomExecProofs venomInstructionPositionProps venomInst
  venomState finite_map list rich_list
  arithmetic o1FrameLockstep memLocDefs o1PassLift
  assignElimExec assignElimReach assignElimStep assignElimStructure
  o2AssignElimAnchor o2AssignElimWindow o2AssignElimCopyRun o2AssignElimStop
  o2AssignElimRevert venomInstructionLookup venomFnInstsProofs irSupply
  passSharedDefs stateEquiv stateEquivProps o2Keep2Access
  o2PtrRowBase o2UnitShapeDefs o1ContractSue affineFoldingDefs
  affineFoldingBoundary affineFoldingCorrectness affineFoldingProofs dfgAnalysisProps
  relation ssaBoundaryState readWindowTransport execEquivParamProps
  blockPrefixEquiv branchOptCorrectness branchOptProofs branchOptBoundary

Theorem dyn_root_operands_corr:
  i'.inst_opcode = i.inst_opcode /\
  LIST_REL (\op' op. op_root E op = OPTION_MAP G (op_root E' op'))
    i'.inst_operands i.inst_operands ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i')
Proof
  strip_tac >> Cases_on `i.inst_opcode` >> gvs[gen_derived_root_def] >>
  rpt (CASE_TAC >> fs[]) >> gvs[]
QED

Theorem dyn_set_prov_corr:
  env_corr V G E' E /\ LENGTH outs' = LENGTH outs /\
  (!v u. V v u ==> (MEM v outs' <=> MEM u outs)) /\ r = OPTION_MAP G r' ==>
  env_corr V G (set_prov E' outs' r') (set_prov E outs r)
Proof
  simp[env_corr_def, FLOOKUP_set_prov] >>
  rpt strip_tac >>
  `MEM v outs' <=> MEM u outs` by metis_tac[] >>
  Cases_on `MEM u outs` >> gvs[] >>
  Cases_on `outs` >> Cases_on `outs'` >> gvs[] >>
  Cases_on `t` >> Cases_on `t'` >> gvs[] >>
  rpt (IF_CASES_TAC >> fs[]) >> metis_tac[]
QED

Theorem dyn_source_only_corr[local]:
  env_corr V G E' E /\ (!v u. V v u ==> ~MEM u outs) ==>
  env_corr V G E' (set_prov E outs r)
Proof
  simp[env_corr_def, FLOOKUP_set_prov] >> metis_tac[]
QED

Overload dyn_kept[local] = ``\kept v u. v = u /\ u IN kept``

Triviality dyn_mem_offset_operand:
  mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops ==>
  MEM ops.iao_ofst i.inst_operands
Proof
  Cases_on `i.inst_opcode` >> simp[mem_read_ops_def, mem_write_ops_def] >>
  rpt (CASE_TAC >> fs[MEM_REVERSE]) >> strip_tac >> gvs[MEM_REVERSE] >>
  metis_tac[MEM, MEM_REVERSE]
QED

Theorem dyn_kept_visit_pair:
  dyn_alloc_site i t = dyn_alloc_site i s /\
  set i.inst_outputs SUBSET kept /\
  (!x. MEM (Var x) i.inst_operands ==> x IN kept) /\
  source_memory_write_ranges i t = source_memory_write_ranges i s /\
  source_memory_read_ranges i t = source_memory_read_ranges i s /\
  (decode_read_at f i s ==> decode_read_at f' i t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) ==>
  visit_pair_ok (dyn_kept kept) (e',f',i,t) (e,f,i,s)
Proof
  simp[visit_pair_ok_def] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `dyn_alloc_site i s` >>
      fs[gen_step_def, env_corr_def] >> rpt strip_tac >> gvs[] >>
      Cases_on `i.inst_outputs` >> gvs[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
      rw[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >> gvs[] >> rpt (IF_CASES_TAC >> simp[]))
  >- (rpt strip_tac >>
      `gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i)` by
        (irule dyn_root_operands_corr >> simp[] >> irule LIST_REL_refl >>
         Cases >> fs[op_root_def, env_corr_def]) >>
      fs[env_corr_def, FLOOKUP_set_prov] >> rpt strip_tac >>
      gvs[] >> rw[] >> fs[]) >>
  rpt strip_tac >> rename1 `ops.iao_ofst = Var v` >>
  `MEM (Var v) i.inst_operands` by metis_tac[dyn_mem_offset_operand] >>
  qexists_tac `ops` >> metis_tac[]
QED

Theorem dyn_path_use_available[local]:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  MEM b f.fn_blocks /\ fn_reachable f b.bb_label /\
  MEM i b.bb_instructions /\ i.inst_opcode <> PHI /\ MEM (Var x) i.inst_operands ==>
  def_available_at f b (SOME i) x
Proof
  strip_tac >> irule def_on_all_paths_available >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses f` (mp_tac o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  disch_then (qspecl_then [`b`,`i`] mp_tac) >> simp[]
QED

Theorem dyn_path_known_writer[local]:
  wf_function f /\ ssa_form f /\ MEM b f.fn_blocks /\ MEM u f.fn_blocks /\
  j < LENGTH b.bb_instructions /\ k < LENGTH u.bb_instructions /\
  MEM x (EL j b.bb_instructions).inst_outputs /\
  def_available_at f u (SOME (EL k u.bb_instructions)) x ==>
  fn_dominates f b.bb_label u.bb_label /\ (b = u ==> j < k)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `db` |-> `b`, `di` |-> `EL j b.bb_instructions`,
    `bb` |-> `u`, `v` |-> `x`, `point` |-> `SOME (EL k u.bb_instructions)`]
    assign_elim_available_writer) >> simp[EL_MEM] >> strip_tac >>
  simp[] >> strip_tac >> gvs[] >>
  rename1 `EL ix u.bb_instructions = EL j u.bb_instructions` >>
  rename1 `EL ux u.bb_instructions = EL k u.bb_instructions` >>
  `fn_inst_ids_distinct f /\ ix < LENGTH u.bb_instructions` by
    (fs[wf_function_def] >> decide_tac) >>
  `ix = j /\ ux = k` by metis_tac[fn_inst_ids_distinct_position_unique] >>
  decide_tac
QED

Theorem dyn_path_dominating_interval[local]:
  is_fn_path f labels /\ r <= q /\ q < LENGTH labels /\
  fn_dominates f (EL r labels) c /\ fn_dominates f c (EL q labels) ==>
  ?h. r <= h /\ h <= q /\ EL h labels = c
Proof
  strip_tac >>
  Cases_on `EL r labels = c` >- (qexists_tac `r` >> simp[]) >>
  `SUC q <= LENGTH labels` by decide_tac >>
  `r < LENGTH (TAKE (SUC q) labels)` by simp[LENGTH_TAKE] >>
  qabbrev_tac `tail = DROP r (TAKE (SUC q) labels)` >>
  `tail = EL r labels :: DROP (SUC r) (TAKE (SUC q) labels)` by
    (simp[Abbr`tail`] >> drule DROP_EL_CONS >> simp[EL_TAKE, ADD1]) >>
  `is_fn_path f tail /\ LAST tail = EL q labels` by
    (qpat_x_assum `tail = _::_` kall_tac >>
     simp[Abbr`tail`, le_path_drop, is_fn_path_take] >>
     `LENGTH (DROP r (TAKE (SUC q) labels)) = SUC (q - r)` by
       (simp[LENGTH_TAKE] >> decide_tac) >>
     `DROP r (TAKE (SUC q) labels) <> []` by
       (strip_tac >> gvs[]) >>
     `q - r + r = q` by decide_tac >>
     simp[LAST_EL, EL_DROP, EL_TAKE]) >>
  `MEM c tail` by
    (qpat_x_assum `tail = _::_` SUBST_ALL_TAC >>
     irule le_dominating_separator >> metis_tac[]) >>
  qpat_x_assum `tail = _::_` kall_tac >>
  `LENGTH (TAKE (SUC q) labels) = SUC q` by simp[LENGTH_TAKE] >>
  fs[Abbr`tail`, MEM_EL] >>
  `n + r <= q /\ n + r < SUC q /\ n + r < LENGTH labels` by decide_tac >>
  qexists_tac `n + r` >> fs[EL_DROP, EL_TAKE]
QED

Theorem dyn_copy_between_writes[local]:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  EVERY (\b. MEM b f.fn_blocks) bs /\
  labels = MAP (\b. b.bb_label) bs /\ is_fn_path f labels /\
  fn_entry_label f = SOME (HD labels) /\
  r <= q /\ q < LENGTH bs /\ yb = EL r bs /\ ub = EL q bs /\
  a < LENGTH yb.bb_instructions /\ k < LENGTH ub.bb_instructions /\
  MEM y (EL a yb.bb_instructions).inst_outputs /\
  MEM cb f.fn_blocks /\ j < LENGTH cb.bb_instructions /\
  c = EL j cb.bb_instructions /\ c.inst_opcode <> PHI /\
  MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  (EL k ub.bb_instructions).inst_opcode <> PHI /\
  (MEM (Var x) (EL k ub.bb_instructions).inst_operands \/
   def_available_at f ub (SOME (EL k ub.bb_instructions)) x) ==>
  ?h. r <= h /\ h <= q /\ EL h bs = cb /\
      (h = r ==> a < j) /\ (h = q ==> j < k)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `r < LENGTH bs /\ q < LENGTH labels` by (simp[] >> decide_tac) >>
  `MEM yb f.fn_blocks /\ MEM ub f.fn_blocks` by fs[EVERY_EL] >>
  `fn_reachable f ub.bb_label` by
    (drule_all is_fn_path_prefix_at >> strip_tac >>
     mp_tac (Q.SPECL [`f`,`TAKE (SUC q) labels`] is_fn_path_rtc) >>
     fs[fn_reachable_def, EL_MAP]) >>
  `def_available_at f ub (SOME (EL k ub.bb_instructions)) x` by
    (metis_tac[dyn_path_use_available, EL_MEM]) >>
  `fn_dominates f cb.bb_label ub.bb_label /\ (cb = ub ==> j < k)` by
    (irule dyn_path_known_writer >> simp[] >> qexists_tac `x` >>
     metis_tac[MEM]) >>
  `def_available_at f cb (SOME c) y` by
    (irule dyn_path_use_available >> simp[EL_MEM] >>
     metis_tac[fn_dominates_dom_reachable]) >>
  `fn_dominates f yb.bb_label cb.bb_label /\ (yb = cb ==> a < j)` by
    (irule dyn_path_known_writer >> simp[] >> qexists_tac `y` >> metis_tac[]) >>
  `EL r labels = yb.bb_label /\ EL q labels = ub.bb_label` by fs[EL_MAP] >>
  `?h. r <= h /\ h <= q /\ EL h labels = cb.bb_label` by
    (irule dyn_path_dominating_interval >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `h < LENGTH bs` by decide_tac >>
  `EL h bs = cb` by
    (irule same_label_same_block >> conj_tac
     >- (qpat_x_assum `EL h labels = _` mp_tac >> simp[EL_MAP]) >>
     qexists_tac `f` >> fs[EVERY_EL]) >>
  qexists_tac `h` >> simp[] >> metis_tac[]
QED

Triviality dyn_copy_frame_row:
  le_frame_block p f row /\ j < LENGTH (SND row) /\ wf_function f ==>
  MEM (FST row) f.fn_blocks /\
  phi_prefix_length (FST row).bb_instructions + j < LENGTH (FST row).bb_instructions /\
  ?e s. EL j (SND row) =
        (e,f,EL (phi_prefix_length (FST row).bb_instructions + j) (FST row).bb_instructions,s) /\
        lookup_block s.vs_current_bb f.fn_blocks = SOME (FST row) /\
        (block_entry_visit f s <=> j = 0)
Proof
  Cases_on `row` >> simp[le_frame_block_def] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `lookup_block q.bb_label f.fn_blocks = SOME q` by simp[wf_lookup_block] >>
  simp[block_entry_visit_def] >> metis_tac[]
QED

Triviality dyn_copy_body_nonphi:
  bb_well_formed b /\ phi_prefix_length b.bb_instructions <= m /\
  m < LENGTH b.bb_instructions ==> (EL m b.bb_instructions).inst_opcode <> PHI
Proof
  strip_tac >>
  qabbrev_tac `n = phi_prefix_length b.bb_instructions` >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP n b.bb_instructions)` by
    (simp[Abbr`n`] >> irule scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  `m - n + n = m /\ m - n < LENGTH b.bb_instructions - n` by decide_tac >>
  qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `m - n` mp_tac) >> simp[EL_DROP]
QED

Triviality dyn_copy_phi_keeps:
  !is. (!a. a < phi_prefix_length is ==> ~MEM v (EL a is).inst_outputs) ==>
    FLOOKUP (phis_roots prev G is) v = FLOOKUP G v
Proof
  Induct >- simp[phis_roots_def] >>
  qx_gen_tac `h` >> Cases_on `h.inst_opcode = PHI` >>
  simp[phis_roots_def, phi_prefix_length_def] >>
  strip_tac >>
  `~MEM v h.inst_outputs` by
    (qpat_assum `!a. a < SUC _ ==> _` (qspec_then `0` mp_tac) >>
     pure_rewrite_tac[EL, HD] >> simp[]) >>
  simp[FLOOKUP_set_prov] >> first_x_assum irule >>
  rpt strip_tac >> qpat_assum `!a. a < SUC _ ==> _` (qspec_then `SUC a` mp_tac) >>
  pure_rewrite_tac[EL, TL] >> simp[]
QED

Triviality dyn_copy_splice_visits:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  EVERY (le_frame_block p f) rows /\ bs = MAP FST rows /\
  labels = MAP (\b. b.bb_label) bs /\ is_fn_path f labels /\
  fn_entry_label f = SOME (HD labels) /\
  (!h. SUC h < LENGTH rows ==>
    phi_prefix_length (EL h bs).bb_instructions + LENGTH (SND (EL h rows)) =
      LENGTH (EL h bs).bb_instructions) /\
  off = (\r. LENGTH (FLAT (MAP SND (TAKE r rows)))) /\
  r < LENGTH rows /\ q < LENGTH rows /\
  j < LENGTH (SND (EL r rows)) /\ u < LENGTH (SND (EL q rows)) /\
  off r + j <= off q + u /\ yb = EL r bs /\ ub = EL q bs /\
  a < LENGTH yb.bb_instructions /\ MEM y (EL a yb.bb_instructions).inst_outputs /\
  (if ph then j = 0 /\ a < phi_prefix_length yb.bb_instructions
   else a = phi_prefix_length yb.bb_instructions + j) /\
  MEM cb f.fn_blocks /\ b < LENGTH cb.bb_instructions /\ c = EL b cb.bb_instructions /\
  c.inst_opcode <> PHI /\ MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  cut = phi_prefix_length ub.bb_instructions + u /\
  (MEM (Var x) (EL cut ub.bb_instructions).inst_operands \/
   def_available_at f ub (SOME (EL cut ub.bb_instructions)) x) ==>
  ?l. (if ph then off r + j <= l else off r + j < l) /\ l < off q + u /\
      ?e t. EL l (FLAT (MAP SND rows)) = (e,f,c,t)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `r <= q` by
    (CCONTR_TAC >> `q < r` by decide_tac >>
     qspecl_then [`rows`,`q`,`r`,`u`] mp_tac le_visit_row_order >> gvs[] >> decide_tac) >>
  `EVERY (\b. MEM b f.fn_blocks) bs` by
    (simp[EVERY_MAP] >> simp[EVERY_MEM] >> qx_gen_tac `row` >> strip_tac >>
     `le_frame_block p f row` by fs[EVERY_MEM] >> Cases_on `row` >> fs[le_frame_block_def]) >>
  `!h. h < LENGTH rows ==> EL h bs = FST (EL h rows)` by simp[EL_MAP] >>
  `le_frame_block p f (EL q rows)` by fs[EVERY_EL] >>
  `cut < LENGTH ub.bb_instructions /\ MEM ub f.fn_blocks` by
    (drule_all dyn_copy_frame_row >> simp[]) >>
  `(EL cut ub.bb_instructions).inst_opcode <> PHI` by
    (irule dyn_copy_body_nonphi >> simp[] >> metis_tac[wf_function_bb_well_formed]) >>
  `?h. r <= h /\ h <= q /\ EL h bs = cb /\ (h = r ==> a < b) /\ (h = q ==> b < cut)` by
    (mp_tac (Q.INST [`j` |-> `b`, `k` |-> `cut`] dyn_copy_between_writes) >>
     impl_tac >- gvs[] >> simp[]) >>
  pop_assum strip_assume_tac >> `h < LENGTH rows` by decide_tac >>
  qabbrev_tac `pref = phi_prefix_length cb.bb_instructions` >>
  `pref <= b` by
    (CCONTR_TAC >> `b < phi_prefix_length cb.bb_instructions` by
       (fs[Abbr`pref`] >> decide_tac) >>
     `(EL b cb.bb_instructions).inst_opcode = PHI` by (irule phi_prefix_length_el_phi >> simp[]) >> gvs[]) >>
  qabbrev_tac `z = b - pref` >>
  `pref + z = b` by (fs[Abbr`z`] >> decide_tac) >>
  `z < LENGTH (SND (EL h rows))` by
    (Cases_on `h = q` >- (rpt (first_x_assum drule) >> gvs[] >> decide_tac) >>
     `SUC h < LENGTH rows` by decide_tac >>
     qpat_assum `!h. SUC h < LENGTH rows ==> _` drule >> fs[Abbr`pref`] >> decide_tac) >>
  qexists_tac `off h + z` >>
  conj_tac
  >- (Cases_on `h = r` >-
        (`a < b /\ yb = cb` by metis_tac[] >> Cases_on `ph` >> gvs[] >> decide_tac) >>
      `r < h` by decide_tac >>
      qspecl_then [`rows`,`r`,`h`,`j`] mp_tac le_visit_row_order >> simp[] >> decide_tac) >>
  conj_tac
  >- (Cases_on `h = q` >-
        (`b < cut /\ ub = cb` by metis_tac[] >> gvs[] >> decide_tac) >>
      `h < q` by decide_tac >>
      qspecl_then [`rows`,`h`,`q`,`z`] mp_tac le_visit_row_order >> simp[] >> decide_tac) >>
  `le_frame_block p f (EL h rows)` by fs[EVERY_EL] >>
  `off h + z = LENGTH (FLAT (MAP SND (TAKE h rows))) + z` by simp[] >>
  `EL (off h + z) (FLAT (MAP SND rows)) = EL z (SND (EL h rows))` by
    (qspecl_then [`rows`,`h`,`z`] mp_tac le_visit_row_lookup >> simp[]) >>
  `FST (EL h rows) = cb` by metis_tac[] >>
  mp_tac (Q.INST [`row` |-> `EL h rows`, `j` |-> `z`, `p` |-> `p`]
    dyn_copy_frame_row) >>
  gvs[Abbr`pref`] >> metis_tac[]
QED

Triviality dyn_copy_agreement_ind:
  !agree_pre agree_mid pwr swr is_copy (k:num).
  agree_pre 0 /\
  (!j. j <= k /\ ~pwr j /\ agree_pre j ==> agree_mid j) /\
  (!j. j < k ==> (is_copy j ==> agree_pre (SUC j)) /\ (~swr j /\ agree_mid j ==> agree_pre (SUC j))) /\
  (!j. j <= k /\ pwr j ==> ?h. j <= h /\ h < k /\ is_copy h) /\
  (!j. j < k /\ swr j ==> ?h. j < h /\ h < k /\ is_copy h) ==> agree_mid k
Proof
  rpt gen_tac >> strip_tac >>
  `!j. j <= k ==> agree_pre j \/ ?h. j <= h /\ h < k /\ is_copy h` by
    (Induct >- simp[] >> strip_tac >>
     `j < k /\ j <= k` by decide_tac >>
     Cases_on `is_copy j` >- metis_tac[] >>
     Cases_on `?h. SUC j <= h /\ h < k /\ is_copy h` >- simp[] >>
     `agree_pre j /\ ~pwr j /\ ~swr j` suffices_by metis_tac[] >>
     `!h. j <= h /\ h < k /\ is_copy h ==> F` by
       (rpt strip_tac >> `SUC j <= h` by (Cases_on `j = h` >> fs[] >> decide_tac) >> metis_tac[]) >>
     metis_tac[LESS_EQ]) >>
  `agree_pre k /\ ~pwr k` suffices_by metis_tac[LESS_EQ_REFL] >>
  `!h. ~(k <= h /\ h < k)` by decide_tac >> metis_tac[LESS_EQ_REFL]
QED

Triviality dyn_copy_row_at:
  wf_function f /\ EVERY (le_frame_block p f) rows /\
  vs = FLAT (MAP SND rows) /\
  off = (\r. LENGTH (FLAT (MAP SND (TAKE r rows)))) /\ m < LENGTH vs ==>
  ?r j bb a e t. r < LENGTH rows /\ j < LENGTH (SND (EL r rows)) /\ m = off r + j /\
    bb = FST (EL r rows) /\ a = phi_prefix_length bb.bb_instructions + j /\
    MEM bb f.fn_blocks /\ a < LENGTH bb.bb_instructions /\
    EL m vs = (e,f,EL a bb.bb_instructions,t) /\
    lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\ (block_entry_visit f t <=> j = 0)
Proof
  strip_tac >> `?r j. r < LENGTH rows /\ j < LENGTH (SND (EL r rows)) /\ m = off r + j` by
    (qspecl_then [`rows`,`m`] mp_tac le_visit_row_index >> gvs[]) >>
  pop_assum strip_assume_tac >>
  `EL m vs = EL j (SND (EL r rows))` by
    (qspecl_then [`rows`,`r`,`j`] mp_tac le_visit_row_lookup >> gvs[]) >>
  `le_frame_block p f (EL r rows)` by fs[EVERY_EL] >>
  drule_all dyn_copy_frame_row >> strip_tac >>
  qexistsl_tac [`r`,`j`] >> simp[] >> metis_tac[]
QED

Triviality dyn_copy_writer_followed:
  wf_function f /\ ssa_form f /\ fn_defs_reach_uses f /\
  EVERY (le_frame_block p f) rows /\ is_fn_path f labels /\
  labels = MAP (\r. (FST r).bb_label) rows /\ fn_entry_label f = SOME (HD labels) /\
  (!h. SUC h < LENGTH rows ==>
    phi_prefix_length (FST (EL h rows)).bb_instructions + LENGTH (SND (EL h rows)) =
      LENGTH (FST (EL h rows)).bb_instructions) /\
  vs = FLAT (MAP SND rows) /\
  MEM c (fn_insts f) /\ c.inst_opcode <> PHI /\
  MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ def_available_at f bb (SOME i) x) /\
  m <= k /\ EL m vs = (ve,f,vi,t) /\
  (if ph then block_entry_visit f t /\
     (?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
       a < phi_prefix_length bb.bb_instructions /\ MEM y (EL a bb.bb_instructions).inst_outputs)
   else MEM y vi.inst_outputs) ==>
  ?h. (if ph then m <= h else m < h) /\ h < k /\ ?ev u. EL h vs = (ev,f,c,u)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> qabbrev_tac `off = \r. LENGTH (FLAT (MAP SND (TAKE r rows)))` >>
  `m < LENGTH vs` by decide_tac >>
  `off = (\r. LENGTH (FLAT (MAP SND (TAKE r rows))))` by simp[Abbr`off`] >>
  mp_tac (Q.INST [`m` |-> `m`, `off` |-> `off`, `f` |-> `f`, `p` |-> `p`,
    `rows` |-> `rows`, `vs` |-> `vs`] dyn_copy_row_at) >> impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`r`,`j`,`yb`,`a0`,`ee`,`tt`] strip_assume_tac) >>
  mp_tac (Q.INST [`m` |-> `k`, `off` |-> `off`, `f` |-> `f`, `p` |-> `p`,
    `rows` |-> `rows`, `vs` |-> `vs`] dyn_copy_row_at) >> impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`q`,`u`,`ub`,`cut`,`ue`,`ut`] strip_assume_tac) >>
  `?a. a < LENGTH yb.bb_instructions /\ MEM y (EL a yb.bb_instructions).inst_outputs /\
       (if ph then j = 0 /\ a < phi_prefix_length yb.bb_instructions else a = a0)` by
    (Cases_on `ph` >>
     qpat_x_assum `if _ then _ else _` (strip_assume_tac o REWRITE_RULE[COND_CLAUSES]) >>
     simp[] >-
      (`t = tt /\ j = 0` by metis_tac[pairTheory.PAIR_EQ] >>
       `bb = yb` by metis_tac[optionTheory.SOME_11] >> pop_assum SUBST_ALL_TAC >>
       `phi_prefix_length yb.bb_instructions <= LENGTH yb.bb_instructions` by simp[phi_prefix_length_le] >>
       `a < LENGTH yb.bb_instructions` by decide_tac >>
       qpat_x_assum `yb = FST _` SUBST_ALL_TAC >> qexists_tac `a` >> simp[]) >>
     metis_tac[pairTheory.PAIR_EQ, ADD_COMM]) >>
  pop_assum strip_assume_tac >>
  `?cb b. MEM cb f.fn_blocks /\ b < LENGTH cb.bb_instructions /\ c = EL b cb.bb_instructions` by
    metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, MEM_EL] >>
  pop_assum strip_assume_tac >>
  `i = EL cut ub.bb_instructions /\ s = ut` by
    (qpat_x_assum `EL k vs = (e,f,i,s)` mp_tac >> simp[]) >>
  `MEM (Var x) (EL cut ub.bb_instructions).inst_operands \/
   def_available_at f ub (SOME (EL cut ub.bb_instructions)) x` by
    (qpat_assum `MEM (Var x) i.inst_operands \/ _` strip_assume_tac
     >- (disj1_tac >> metis_tac[]) >>
     disj2_tac >> metis_tac[optionTheory.SOME_11]) >>
  `off r + j <= off q + u` by decide_tac >>
  qpat_x_assum `EL k vs = (e,f,i,s)` kall_tac >> qpat_x_assum `EL m vs = (ve,f,vi,t)` kall_tac >>
  qpat_x_assum `yb = FST _` SUBST_ALL_TAC >> qpat_x_assum `ub = FST _` SUBST_ALL_TAC >>
  qpat_x_assum `a0 = _` SUBST_ALL_TAC >> qpat_x_assum `cut = _` SUBST_ALL_TAC >>
  qpat_assum `m = off r + j` SUBST1_TAC >> qpat_assum `k = off q + u` SUBST1_TAC >>
  qpat_assum `vs = FLAT _` SUBST1_TAC >>
  match_mp_tac (Q.INST [`f` |-> `f`, `p` |-> `p`, `ph` |-> `ph`, `c` |-> `c`,
    `bs` |-> `MAP FST rows`, `yb` |-> `FST (EL r rows)`, `ub` |-> `FST (EL q rows)`,
    `cut` |-> `phi_prefix_length (FST (EL q rows)).bb_instructions + u`] dyn_copy_splice_visits) >>
  simp[Abbr`off`, EL_MAP, MAP_MAP_o, combinTheory.o_DEF, ADD_COMM] >>
  metis_tac[ADD_COMM]
QED

Triviality dyn_copy_visit_keeps:
  ~(block_entry_visit f t /\
     ?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
       a < phi_prefix_length bb.bb_instructions /\ MEM v (EL a bb.bb_instructions).inst_outputs) ==>
  FLOOKUP (visit_roots R (e,f,i,t)).re_vars v = FLOOKUP R.re_vars v
Proof
  Cases_on `block_entry_visit f t` >> simp[visit_roots_def] >>
  Cases_on `lookup_block t.vs_current_bb f.fn_blocks` >>
  simp[entry_roots_def] >> strip_tac >> irule dyn_copy_phi_keeps >> metis_tac[]
QED

Triviality dyn_copy_phi_keeps_x:
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = c) /\ c.inst_opcode <> PHI ==>
  FLOOKUP (visit_roots R (e,f,i,t)).re_vars x = FLOOKUP R.re_vars x
Proof
  strip_tac >> irule dyn_copy_visit_keeps >> strip_tac >>
  `a < LENGTH bb.bb_instructions` by
    (mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_length_le) >> decide_tac) >>
  `MEM (EL a bb.bb_instructions) (fn_insts f)` by
    (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> qexists_tac `bb` >>
     metis_tac[lookup_block_MEM, EL_MEM]) >>
  `EL a bb.bb_instructions = c` by metis_tac[] >>
  `(EL a bb.bb_instructions).inst_opcode = PHI` by (irule phi_prefix_length_el_phi >> simp[]) >>
  qpat_x_assum `EL a _ = c` SUBST_ALL_TAC >> fs[]
QED

Triviality dyn_unrooted_writer:
  k < LENGTH vs /\ c.inst_opcode <> PHI /\ c.inst_outputs = [x] /\
  (!E:(string,num # num) fmap. gen_derived_root E c = NONE) /\ (!u. dyn_alloc_site c u = NONE) /\
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = c) /\
  (!j. j <= k ==> ?e i t. EL j vs = (e,f,i,t) /\ MEM i (fn_insts f)) ==>
  FLOOKUP (roots_at vs k).re_vars x = NONE
Proof
  strip_tac >>
  `!j. j <= k ==> FLOOKUP (roots_at vs j).re_vars x = NONE` suffices_by simp[] >>
  Induct
  >- (strip_tac >> qpat_assum `!j. j <= k ==> _` drule >> strip_tac >>
      simp[roots_at_def, empty_roots_def] >>
      metis_tac[dyn_copy_phi_keeps_x, empty_roots_def, FLOOKUP_EMPTY]) >>
  strip_tac >> `j <= k /\ j < LENGTH vs` by decide_tac >>
  qpat_assum `!j. j <= k ==> ?e i t. _` (fn th =>
    qpat_assum `j <= k` (strip_assume_tac o MATCH_MP th)) >>
  qpat_assum `!j. j <= k ==> ?e i t. _` (fn th =>
    qpat_assum `SUC j <= k` (strip_assume_tac o MATCH_MP th)) >>
  rename1 `EL (SUC j) vs = (en,f,next,u)` >>
  simp[Once roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def] >>
  `!R. FLOOKUP (visit_roots R (en,f,next,u)).re_vars x = FLOOKUP R.re_vars x` by
    metis_tac[dyn_copy_phi_keeps_x] >>
  simp[] >> Cases_on `i = c`
  >- (qpat_assum `!E. gen_derived_root E _ = NONE` (fn th =>
        gvs[Once roots_at_def,gen_step_def,th,FLOOKUP_set_prov])) >>
  `~MEM x i.inst_outputs` by metis_tac[] >>
  simp[le_dyn_step_vars_unchanged] >> fs[roots_at_def]
QED

Triviality dyn_copy_eval_agree:
  k < LENGTH vs /\ x <> y /\
  c.inst_opcode <> PHI /\ c.inst_outputs = [x] /\
  (!E:(string,num # num) fmap. gen_derived_root E c = op_root E (Var y)) /\ (!u. dyn_alloc_site c u = NONE) /\
  (!i. MEM i (fn_insts f) /\ MEM x i.inst_outputs ==> i = c) /\
  (!j. j <= k ==> ?e i t. EL j vs = (e,f,i,t) /\ MEM i (fn_insts f)) /\
  (!m e i t ph. m <= k /\ EL m vs = (e,f,i,t) /\
    (if ph then block_entry_visit f t /\
       (?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
         a < phi_prefix_length bb.bb_instructions /\ MEM y (EL a bb.bb_instructions).inst_outputs)
     else MEM y i.inst_outputs) ==>
    ?h. (if ph then m <= h else m < h) /\ h < k /\ ?ev u. EL h vs = (ev,f,c,u)) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  strip_tac >>
  qabbrev_tac `same_root = \R:root_env. FLOOKUP R.re_vars x = FLOOKUP R.re_vars y` >>
  qabbrev_tac `prior_roots = \j. FOLDL visit_step empty_roots (TAKE j vs)` >>
  qabbrev_tac `is_copy = \j. ?e t. EL j vs = (e,f,c,t)` >>
  qabbrev_tac `pwr = \j. ?e i t. EL j vs = (e,f,i,t) /\ block_entry_visit f t /\
     ?bb a. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
       a < phi_prefix_length bb.bb_instructions /\ MEM y (EL a bb.bb_instructions).inst_outputs` >>
  qabbrev_tac `swr = \j. ?e i t. EL j vs = (e,f,i,t) /\ MEM y i.inst_outputs` >>
  `same_root (roots_at vs k)` suffices_by simp[Abbr`same_root`] >>
  qspecl_then [`\j. same_root ((prior_roots:num -> root_env) j)`,
    `\j. same_root (roots_at vs j)`, `pwr`,`swr`,`is_copy`,`k`]
    (match_mp_tac o BETA_RULE) dyn_copy_agreement_ind >>
  conj_tac >- simp[Abbr`same_root`, Abbr`prior_roots`, empty_roots_def] >>
  conj_tac >-
    (rpt strip_tac >> qpat_assum `!j. j <= k ==> _` drule >> strip_tac >>
     `roots_at vs j = visit_roots (prior_roots j) (e,f,i,t)` by
       simp[roots_at_def, Abbr`prior_roots`] >>
     `FLOOKUP (roots_at vs j).re_vars x = FLOOKUP (prior_roots j).re_vars x` by
       (asm_rewrite_tac[] >> irule dyn_copy_phi_keeps_x >> qexists_tac `c` >> simp[]) >>
     `FLOOKUP (roots_at vs j).re_vars y = FLOOKUP (prior_roots j).re_vars y` by
       (asm_rewrite_tac[] >> irule dyn_copy_visit_keeps >> fs[Abbr`pwr`] >> metis_tac[]) >>
     fs[Abbr`same_root`]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> `j <= k /\ j < LENGTH vs` by decide_tac >>
     qpat_assum `!j. j <= k ==> _` drule >> strip_tac >>
     `prior_roots (SUC j) = gen_step i t (roots_at vs j)` by
       simp[Abbr`prior_roots`, Once roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def] >>
     simp[Abbr`same_root`] >> conj_tac
     >- (simp[Abbr`is_copy`] >> rpt strip_tac >> `i = c` by metis_tac[pairTheory.PAIR_EQ] >>
         gvs[] >> qpat_assum `!E. gen_derived_root E _ = _` (fn th =>
           simp[gen_step_def,th,op_root_def,FLOOKUP_set_prov])) >>
     strip_tac >> Cases_on `i = c` >- (gvs[] >> qpat_assum `!E. gen_derived_root E _ = _` (fn th =>
           simp[gen_step_def,th,op_root_def,FLOOKUP_set_prov])) >>
     `~MEM x i.inst_outputs /\ ~MEM y i.inst_outputs` by (fs[Abbr`swr`] >> metis_tac[]) >>
     simp[le_dyn_step_vars_unchanged] >> fs[Abbr`same_root`]) >>
  simp[Abbr`is_copy`, Abbr`swr`, Abbr`pwr`] >> conj_tac
  >- (rpt strip_tac >> qpat_assum `!m e i t ph. _` (mp_tac o Q.SPECL [`j`,`e`,`i`,`t`,`T`]) >>
      pure_rewrite_tac[COND_CLAUSES] >> disch_then irule >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> `j <= k` by decide_tac >>
  qpat_assum `!m e i t ph. _` (mp_tac o Q.SPECL [`j`,`e`,`i`,`t`,`F`]) >>
  pure_rewrite_tac[COND_CLAUSES] >> disch_then irule >> simp[]
QED

Theorem dyn_root_writer_link[local]:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode <> PHI /\
  MEM (Var y) c.inst_operands /\ c.inst_outputs = [x] /\
  (!E:(string,num # num) fmap. gen_derived_root E c = op_root E (Var y)) /\ (!u. dyn_alloc_site c u = NONE) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ def_available_at f bb (SOME i) x) /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> Cases_on `x = y` >- simp[] >>
  qspecl_then [`n`,`d`,`s0`] mp_tac
    (Q.INST [`fn` |-> `f`, `p` |-> `p`, `ctx` |-> `C`] le_trace_blocks_frame_path) >>
  impl_tac >- simp[] >> strip_tac >>
  `vs = FLAT (MAP SND rows)` by metis_tac[] >>
  qpat_x_assum `vs = frame_visits _ _` kall_tac >>
  `rows <> []` by (strip_tac >> gvs[]) >>
  qabbrev_tac `labels = MAP (\r. (FST r).bb_label) rows` >>
  `fn_entry_label f = SOME (HD labels)` by (Cases_on `rows` >> gvs[Abbr`labels`, o1PassLiftTheory.fn_entry_state_def]) >>
  `ssa_form f /\ fn_defs_reach_uses f` by fs[venomWeakSsaDefsTheory.ssa_weak_def] >>
  match_mp_tac (Q.INST [`c` |-> `c`,`f` |-> `f`] dyn_copy_eval_agree) >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule ssa_form_output_unique >>
      metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, MEM]) >>
  conj_tac
  >- (rpt strip_tac >> `j < LENGTH vs` by decide_tac >>
      mp_tac (Q.INST [`m` |-> `j`, `off` |-> `\r. LENGTH (FLAT (MAP SND (TAKE r rows)))`,
        `f` |-> `f`, `p` |-> `p`, `rows` |-> `rows`, `vs` |-> `vs`] dyn_copy_row_at) >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl_tac [`e'`,`EL a bb.bb_instructions`,`t`] >>
      conj_tac >- metis_tac[] >>
      metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, EL_MEM]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`rows` |-> `rows`, `p` |-> `p`, `labels` |-> `labels`,
    `e` |-> `e`, `i` |-> `i`, `s` |-> `s`, `ve` |-> `e'`, `vi` |-> `i'`, `t` |-> `t`]
    dyn_copy_writer_followed) >> simp[Abbr`labels`] >> metis_tac[]
QED

Triviality dyn_copy_root_link:
  wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
  MEM c (fn_insts f) /\ c.inst_opcode = ASSIGN /\
  c.inst_operands = [Var y] /\ c.inst_outputs = [x] /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ def_available_at f bb (SOME i) x) /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`C` |-> `C`, `c` |-> `c`, `d` |-> `d`, `n` |-> `n`,
    `p` |-> `p`, `s0` |-> `s0`, `e` |-> `e`, `i` |-> `i`, `s` |-> `s`] dyn_root_writer_link) >>
  simp[gen_derived_root_def,dyn_alloc_site_def]
QED

Theorem dyn_copy_chain_root_agree[local]:
  !f s0 x k vs e i s p d n C.
    wf_function f /\ ssa_weak f /\ fn_entry_state f s0 /\
    k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ MEM (Var x) i.inst_operands /\
    vs = frame_visits p (trace_blocks p d n C f s0) ==>
    FLOOKUP (roots_at vs k).re_vars x =
      op_root (roots_at vs k).re_vars
        (assign_elim_resolve (assign_elim_copy f) (SUC (LENGTH (fn_insts f))) (Var x))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`n`,`d`,`s0`] mp_tac (Q.INST [`fn` |-> `f`, `p` |-> `p`, `ctx` |-> `C`]
    le_trace_blocks_frame_path) >> impl_tac >- simp[] >> strip_tac >>
  `vs = FLAT (MAP SND rows)` by metis_tac[] >>
  qabbrev_tac `labels = MAP (\r. (FST r).bb_label) rows` >>
  qabbrev_tac `off = \r. LENGTH (FLAT (MAP SND (TAKE r rows)))` >>
  `ssa_form f /\ fn_defs_reach_uses f` by fs[venomWeakSsaDefsTheory.ssa_weak_def] >>
  mp_tac (Q.INST [`m` |-> `k`, `vs` |-> `vs`, `f` |-> `f`, `p` |-> `p`, `rows` |-> `rows`,
    `off` |-> `off`] dyn_copy_row_at) >> impl_tac >- simp[Abbr`off`] >>
  disch_then (qx_choosel_then [`q`,`j`,`bb`,`a`,`ve`,`t`] strip_assume_tac) >>
  `i = EL a bb.bb_instructions /\ s = t` by metis_tac[pairTheory.PAIR_EQ] >>
  `q < LENGTH labels /\ fn_entry_label f = SOME (HD labels)` by
    (Cases_on `rows` >> gvs[Abbr`labels`, o1PassLiftTheory.fn_entry_state_def]) >>
  `fn_reachable f bb.bb_label` by
    (drule_all is_fn_path_prefix_at >> strip_tac >>
     mp_tac (Q.SPECL [`f`,`TAKE (SUC q) labels`] is_fn_path_rtc) >>
     fs[Abbr`labels`, EL_MAP, fn_reachable_def]) >>
  `def_available_at f bb (SOME i) x` by
    (`bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
     `phi_prefix_length bb.bb_instructions <= a` by decide_tac >>
     `i.inst_opcode <> PHI` by metis_tac[dyn_copy_body_nonphi] >>
     metis_tac[dyn_path_use_available, EL_MEM]) >>
  `!m. m <= k ==> ?ev u z. EL m vs = (ev,f,u,z) /\ MEM u (fn_insts f)` by
    (rpt strip_tac >> `m < LENGTH vs` by decide_tac >>
     mp_tac (Q.INST [`m` |-> `m`, `vs` |-> `vs`, `f` |-> `f`, `p` |-> `p`, `rows` |-> `rows`,
       `off` |-> `off`] dyn_copy_row_at) >> simp[Abbr`off`] >>
     metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, EL_MEM]) >>
  qabbrev_tac `R = (roots_at vs k).re_vars` >>
  `!v src. def_available_at f bb (SOME i) v /\ FLOOKUP (assign_elim_copy f) v = SOME src ==>
           FLOOKUP R v = op_root R src` by
    (rpt strip_tac >> drule assign_elim_copy_lookup >>
     disch_then (qx_choosel_then [`cb`,`copy`] strip_assume_tac) >>
     `MEM copy (fn_insts f) /\ copy.inst_opcode = ASSIGN` by
       (fs[passSharedDefsTheory.is_forwardable_assign_def, unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
     Cases_on `?y. src = Var y` >- (fs[op_root_def, Abbr`R`] >> metis_tac[dyn_copy_root_link]) >>
     `op_root R src = NONE` by (Cases_on `src` >> gvs[op_root_def]) >>
     simp[Abbr`R`] >>
     match_mp_tac (Q.INST [`c` |-> `copy`, `f` |-> `f`, `x` |-> `v`] dyn_unrooted_writer) >>
     fs[gen_derived_root_def,dyn_alloc_site_def] >>
     `!E:(string,num # num) fmap. op_root E src = NONE` by (Cases_on `src` >> gvs[op_root_def]) >>
     metis_tac[ssa_form_output_unique, unitLabelMapIdentityTheory.fn_insts_MEM, MEM]) >>
  `!N v. def_available_at f bb (SOME i) v ==>
         FLOOKUP R v = op_root R (assign_elim_resolve (assign_elim_copy f) N (Var v))`
    suffices_by metis_tac[] >>
  Induct >- simp[assign_elim_resolve_def, op_root_def] >>
  rpt strip_tac >> PURE_ONCE_REWRITE_TAC [assign_elim_resolve_def] >>
  Cases_on `FLOOKUP (assign_elim_copy f) v` >- simp[op_root_def] >>
  rename1 `FLOOKUP (assign_elim_copy f) v = SOME src` >>
  `FLOOKUP R v = op_root R src` by metis_tac[] >>
  Cases_on `src` >> simp[Once assign_elim_resolve_def] >>
  rename1 `FLOOKUP (assign_elim_copy f) v = SOME (Var w)` >>
  `def_available_at f bb (SOME i) w` by (drule_all assign_elim_copy_available >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[op_root_def]
QED

Triviality ae_target_vars_outside_copy:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  MEM v (fn_ir_vars (assign_elim_function fn)) ==>
  v NOTIN FDOM (assign_elim_copy fn)
Proof
  strip_tac >>
  qpat_x_assum `MEM v (fn_ir_vars _)` (strip_assume_tac o REWRITE_RULE [fn_ir_vars_member]) >>
  rename1 `MEM j tb.bb_instructions` >>
  qpat_x_assum `MEM tb _` (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
  gvs[pin_list_mem, inst_uses_def, MEM_operand_vars_eq_Var] >>
  rename1 `MEM i bb.bb_instructions` >>
  Cases_on `v IN FDOM (assign_elim_copy fn)` >> simp[]
  >- (qpat_x_assum `v IN FDOM _` (strip_assume_tac o REWRITE_RULE [assign_elim_copy_domain]) >>
      `MEM i (fn_insts fn) /\ MEM v i.inst_outputs` by
        (conj_tac >- metis_tac[MEM_fn_insts] >>
         Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def]) >>
      fs[wf_ssa_def] >> metis_tac[allocaRemapSSATheory.ssa_unique_output,MEM]) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def,MEM_MAP]
  >- metis_tac[assign_elim_phi_operand_kept] >>
  rename1 `Var v = subst_op_map (assign_elim_copies fn) op` >>
  Cases_on `op` >> gvs[subst_op_map_def] >>
  rename1 `MEM (Var u) i.inst_operands` >>
  `ssa_form fn /\ fn_defs_reach_uses fn` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `def_available_at fn bb (SOME i) u` by
    (fs[wf_ssa_def,def_dominates_uses_def] >>
     qpat_x_assum `!bb inst. _` (qspecl_then [`bb`,`i`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `point` |-> `SOME i`,
    `v` |-> `u`, `w` |-> `v`] assign_elim_subst_available) >>
  simp[subst_op_map_def]
QED

Theorem decode_read_at_transport_window[local]:
  !f g b c s t i j.
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME c /\
  get_instruction b s.vs_inst_idx = SOME i /\
  get_instruction c t.vs_inst_idx = SOME j /\
  MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ j.inst_outputs = i.inst_outputs /\
  (!m u out. read_window_anchored b.bb_instructions s.vs_inst_idx m /\
    step_inst_base i s = OK u /\ i.inst_outputs = [out] ==>
    ?n v. read_window_anchored c.bb_instructions t.vs_inst_idx n /\
      step_inst_base j t = OK v /\
      !w. pure_decode_run
        (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) b.bb_instructions))
        (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx) ==>
      pure_decode_run
        (TAKE (n - t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) c.bb_instructions))
        (update_var out w v with vs_inst_idx := SUC t.vs_inst_idx)) /\
  decode_read_at f i s ==> decode_read_at g j t
Proof
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `decode_read_at f i s` mp_tac >>
  mp_tac (Q.INST [`fn` |-> `g`, `bb` |-> `c`, `s` |-> `t`, `inst` |-> `j`] decode_read_at_window) >>
  impl_tac >- simp[] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `b`, `s` |-> `s`, `inst` |-> `i`] decode_read_at_window) >>
  impl_tac >- simp[] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  strip_tac >> simp[] >>
  qpat_x_assum `!m u out. _` (qspecl_then [`m`,`u`,`out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> qexistsl_tac [`n`,`v`] >> fs[]
QED

Theorem ae_decode_read_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C f s0 i s /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) /\
  decode_read_at f i s ==>
  decode_read_at f' i' t
Proof
  strip_tac >> qpat_x_assum `f' = _` SUBST_ALL_TAC >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `fn_reachable f bb.bb_label` by
    metis_tac[assign_elim_frame_direct_copy] >>
  `tb.bb_instructions = FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
       bb.bb_instructions)` by
    (`MEM tb (assign_elim_function f).fn_blocks /\ tb.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM,lookup_block_label] >>
     qpat_x_assum `MEM tb _` (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
     gvs[] >> metis_tac[same_label_same_block]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `inst` |-> `i`, `s` |-> `s`, `bb` |-> `bb`]
    decode_read_at_window) >>
  impl_tac >- simp[] >>
  disch_then (fn th => qpat_assum `decode_read_at f i s`
    (strip_assume_tac o REWRITE_RULE [th])) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
   t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = i'` by
    gvs[get_instruction_def] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    metis_tac[DROP_CONS_EL] >>
  `~is_forwardable_assign (phi_used_vars f) i /\ i.inst_opcode <> PHI` by
    (conj_tac >- (strip_tac >> drule assign_elim_forwardable_shape >> fs[]) >> fs[]) >>
  `i' = subst_operands_map (assign_elim_copies f) i` by
    (qpat_x_assum `DROP t.vs_inst_idx tb.bb_instructions = _` mp_tac >>
     simp[assign_elim_inst_def] >> strip_tac >> metis_tac[get_instruction_drop,optionTheory.SOME_11]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`,
    `k` |-> `s.vs_inst_idx`, `n` |-> `t.vs_inst_idx`] ae_stop_position) >>
  impl_tac >- (fs[subst_operands_map_def] >> metis_tac[]) >> strip_tac >>
  rename1 `read_window_anchored _ _ m` >>
  rename1 `step_inst_base i s = OK source_post` >>
  rename1 `i.inst_outputs = [out]` >>
  qabbrev_tac `m' = LENGTH (FILTER (\i. ~ae_deleted f i) (TAKE m bb.bb_instructions))` >>
  `read_window_anchored tb.bb_instructions t.vs_inst_idx m'` by
    (mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `k` |-> `s.vs_inst_idx`,
      `m` |-> `m`, `k'` |-> `t.vs_inst_idx`, `m'` |-> `m'`, `ys` |-> `tb.bb_instructions`]
      ae_block_anchored) >> simp[Abbr `m'`]) >>
  qabbrev_tac `xs = TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` >>
  `TAKE (m' - t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) tb.bb_instructions) =
     MAP (subst_operands_map (assign_elim_copies f)) (FILTER (\i. ~ae_deleted f i) xs)` by
    (mp_tac (Q.INST [`fn` |-> `f`, `xs` |-> `bb.bb_instructions`, `ys` |-> `tb.bb_instructions`,
      `k` |-> `s.vs_inst_idx`, `m` |-> `m`, `k'` |-> `t.vs_inst_idx`, `m'` |-> `m'`]
      ae_block_window_slice) >> simp[Abbr `m'`,Abbr `xs`]) >>
  `i::xs = TAKE (SUC (m - s.vs_inst_idx)) (DROP s.vs_inst_idx bb.bb_instructions)` by
    simp[Abbr `xs`] >>
  `?b pre post. MEM b f.fn_blocks /\ fn_reachable f b.bb_label /\
     b.bb_instructions = pre ++ (i::xs) ++ post` by
    (mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `k` |-> `s.vs_inst_idx`,
      `n` |-> `SUC (m - s.vs_inst_idx)`] ae_window_slice) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `i::xs = TAKE _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     disch_then ACCEPT_TAC) >>
  `(!v. v NOTIN FDOM (assign_elim_copy f) ==> lookup_var v t = lookup_var v s) /\
     execution_frame t = execution_frame s` by
    (qpat_x_assum `state_equiv _ _ _` mp_tac >>
     simp[state_equiv_def,execution_equiv_def,lookup_var_def,stateFrameTheory.execution_frame_def] >>
     metis_tac[]) >>
  `t.vs_labels = s.vs_labels` by metis_tac[execution_frame_fields] >>
  `!v. MEM v (fn_ir_vars (assign_elim_function f)) ==> lookup_var v t = lookup_var v s` by
    metis_tac[ae_target_vars_outside_copy] >>
  `!x r. FLOOKUP (assign_elim_copies f) x = SOME r /\
    def_available_at f bb (SOME i) x ==> lookup_var x s = eval_operand r t` by
    (rpt strip_tac >>
     `eval_operand r s = lookup_var x s` by
       (irule ae_available_copy_value >> qexistsl_tac [`C`,`bb`,`f`,`i`,`s0`] >> simp[]) >>
     `subst_op_map (assign_elim_copies f) (Var x) = r` by simp[subst_op_map_def] >>
     Cases_on `r` >> fs[eval_operand_def] >> metis_tac[assign_elim_subst_available]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `p` |-> `s.vs_inst_idx`,
    `u` |-> `s`, `v` |-> `t`, `xs` |-> `i::xs`, `len` |-> `SUC (m - s.vs_inst_idx)`]
    ae_stop_window_inputs) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `i` |-> `i`, `xs` |-> `xs`, `s` |-> `s`,
    `t` |-> `t`, `u` |-> `source_post`, `out` |-> `out`] ae_window_read_stutter) >>
  impl_tac >-
    (rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- (qexistsl_tac [`b`,`pre`,`post`] >> asm_rewrite_tac[])
     >> first_assum ACCEPT_TAC) >>
  disch_then (CHOOSE_THEN (map_every ASSUME_TAC o CONJUNCTS)) >>
  match_mp_tac (Q.SPECL [`f`,`assign_elim_function f`,`bb`,`tb`,`s`,`t`,`i`,`i'`]
    decode_read_at_transport_window) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- fs[subst_operands_map_def]) >>
  conj_tac >- (rpt strip_tac >> qexists_tac `m'` >>
    qpat_assum `step_inst_base (subst_operands_map _ _) _ = OK _` (EXISTS_TAC o rand o rhs o concl) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `TAKE (m' - _) _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_x_assum `!w. pure_decode_run (MAP _ _) _` mp_tac >> gvs[]) >>
  first_assum ACCEPT_TAC
QED

Theorem ae_revert_forward_shift:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C f s0 i s /\
  ~is_forwardable_assign (phi_used_vars f) i /\
  in_revert_forward f s ==>
  in_revert_forward f' t
Proof
  strip_tac >> qpat_x_assum `f' = _` SUBST_ALL_TAC >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `fn_reachable f bb.bb_label` by metis_tac[assign_elim_frame_direct_copy] >>
  `tb.bb_instructions = MAP (subst_operands_map (assign_elim_copies f))
      (FILTER (\i. ~ae_deleted f i) bb.bb_instructions)` by
    (`MEM tb (assign_elim_function f).fn_blocks /\ tb.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM,lookup_block_label] >>
     qpat_x_assum `MEM tb _` (strip_assume_tac o REWRITE_RULE [pin_block_mem]) >>
     `bb' = bb` by (gvs[] >> metis_tac[same_label_same_block]) >>
     gvs[] >> metis_tac[ae_block_filter]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    fs[get_instruction_def] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i :: DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    metis_tac[DROP_CONS_EL] >>
  `?j. get_instruction tb t.vs_inst_idx = SOME j /\ j.inst_id = i.inst_id` by
    (`DROP t.vs_inst_idx tb.bb_instructions =
        (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies f) i) ::
        FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
          (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
       (qpat_x_assum `DROP t.vs_inst_idx tb.bb_instructions = _` mp_tac >>
        Cases_on `i.inst_opcode = PHI` >> simp[assign_elim_inst_def]) >>
     drule get_instruction_drop >> metis_tac[pin_kept_fields]) >>
  `t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = j` by
    fs[get_instruction_def] >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`,
    `k` |-> `s.vs_inst_idx`, `n` |-> `t.vs_inst_idx`] ae_stop_position) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `revert_forward_at bb s.vs_inst_idx` by
    (qpat_x_assum `in_revert_forward f s` mp_tac >> simp[in_revert_forward_def]) >>
  simp[in_revert_forward_def] >>
  mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`, `k` |-> `s.vs_inst_idx`]
    ae_revert_forward_at) >> simp[]
QED

Theorem ae_visit_pair_shift[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  f' = assign_elim_function f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb f'.fn_blocks = SOME tb /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME i' /\
  ~is_forwardable_assign (phi_used_vars f) i /\ frame_reach C f s0 i s /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) /\
  (!x y. MEM (Var x) i.inst_operands /\
         FLOOKUP (assign_elim_copies f) x = SOME (Var y) ==>
         FLOOKUP R.re_vars x = FLOOKUP R.re_vars y) /\
  (!x c. MEM (Var x) i.inst_operands /\
         FLOOKUP (assign_elim_copies f) x = SOME c /\ (!y. c <> Var y) ==>
         FLOOKUP R.re_vars x = NONE) ==>
  visit_pair_roots_ok (dyn_kept (set (fn_ir_vars f'))) R' R
    (e',f',i',t) (e,f,i,s)
Proof
  strip_tac >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
   MEM tb f'.fn_blocks` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
   t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = i'` by
    fs[get_instruction_def] >>
  `MEM i bb.bb_instructions /\ MEM i' tb.bb_instructions` by metis_tac[EL_MEM] >>
  `inst_wf i` by (fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[]) >>
  `i' = subst_operands_map (assign_elim_copies f) i` by
    (`DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[DROP_CONS_EL] >>
     `DROP t.vs_inst_idx tb.bb_instructions =
       (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies f) i) ::
       FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
         (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
       (qpat_x_assum `DROP t.vs_inst_idx tb.bb_instructions = _` mp_tac >>
        Cases_on `i.inst_opcode = PHI` >> simp[assign_elim_inst_def]) >>
     `(EL t.vs_inst_idx tb.bb_instructions).inst_id = i.inst_id` by
       (drule get_instruction_drop >> simp[] >> metis_tac[pin_kept_fields]) >>
     mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `bb'` |-> `tb`,
       `k` |-> `s.vs_inst_idx`, `n` |-> `t.vs_inst_idx`] ae_stop_position) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  qabbrev_tac `opmap = subst_op_map (assign_elim_copies f)` >>
  `i'.inst_opcode = i.inst_opcode /\ i'.inst_id = i.inst_id /\
   i'.inst_outputs = i.inst_outputs /\ i'.inst_operands = MAP opmap i.inst_operands` by
    simp[subst_operands_map_def,Abbr `opmap`] >>
  `!op v. MEM op i.inst_operands /\ opmap op = Var v ==> MEM v (fn_ir_vars f')` by
    (rpt strip_tac >> irule (iffRL fn_ir_vars_member) >>
     qexistsl_tac [`tb`,`i'`] >> simp[inst_uses_def,MEM_operand_vars_eq_Var,MEM_MAP] >>
     metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> op_root R.re_vars (opmap op) = op_root R.re_vars op` by
    (Cases >> simp[Abbr `opmap`,subst_op_map_def,op_root_def] >> rpt strip_tac >>
     rename1 `MEM (Var v) i.inst_operands` >>
     Cases_on `FLOOKUP (assign_elim_copies f) v` >> simp[] >>
     rename1 `FLOOKUP (assign_elim_copies f) v = SOME r` >>
     Cases_on `r` >> fs[] >> metis_tac[]) >>
  `!op. i.inst_opcode <> PHI /\ MEM op i.inst_operands ==>
     eval_operand (opmap op) t = eval_operand op s` by
    (rpt strip_tac >>
     `eval_operand (opmap op) s = eval_operand op s` by
       metis_tac[assign_elim_frame_subst_operand,Abbr `opmap`] >>
     `eval_operand (opmap op) s = eval_operand (opmap op) (t with vs_inst_idx := s.vs_inst_idx)` by
       (irule eval_operand_equiv >> qexists_tac `FDOM (assign_elim_copy f)` >>
        simp[] >> metis_tac[assign_elim_frame_subst_operand,Abbr `opmap`]) >>
     pop_assum mp_tac >> Cases_on `opmap op` >> simp[eval_operand_def,lookup_var_def]) >>
  `t.vs_fmp = s.vs_fmp` by
    fs[state_equiv_def,execution_equiv_def,stateFrameTheory.execution_frame_def,venom_state_component_equality] >>
  `dyn_alloc_site i' t = dyn_alloc_site i s` by
    (Cases_on `i.inst_opcode = BUMP` >> Cases_on `i.inst_opcode = DALLOCA` >>
     fs[dyn_alloc_site_def] >>
     namedCases_on `i.inst_operands` ["","a rest"] >> fs[] >>
     namedCases_on `rest` ["","b tail"] >> fs[] >> Cases_on `tail` >> fs[]) >>
  `decode_read_at f i s ==> decode_read_at f' i' t` by metis_tac[ae_decode_read_shift] >>
  `in_revert_forward f s ==> in_revert_forward f' t` by metis_tac[ae_revert_forward_shift] >>
  simp[visit_pair_roots_ok_def] >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `dyn_alloc_site i s` >>
      fs[gen_step_def,env_corr_def] >>
      Cases_on `i.inst_outputs` >> gvs[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
      rw[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >> gvs[] >> rpt (IF_CASES_TAC >> simp[]))
  >- (rpt strip_tac >> match_mp_tac dyn_set_prov_corr >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- simp[] >>
      conj_tac >- simp[] >>
      match_mp_tac dyn_root_operands_corr >>
      conj_tac >- simp[subst_operands_map_def] >>
      `(subst_operands_map (assign_elim_copies f) i).inst_operands = MAP opmap i.inst_operands` by
        simp[subst_operands_map_def,Abbr `opmap`] >>
      pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
      simp[LIST_REL_EL_EQN,EL_MAP] >>
      qx_gen_tac `idx` >> strip_tac >>
      qabbrev_tac `op = EL idx i.inst_operands` >>
      `MEM op i.inst_operands` by simp[Abbr `op`,EL_MEM] >>
      `op_root R.re_vars (opmap op) = op_root R.re_vars op` by metis_tac[] >>
      pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      Cases_on `opmap op` >> fs[op_root_def,env_corr_def,MEM_EL] >> metis_tac[]) >>
  qx_genl_tac [`ops'`,`target_var`,`r`] >> strip_tac >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> DRET` by
    (conj_tac >> strip_tac >> fs[subst_operands_map_def,mem_read_ops_def,mem_write_ops_def]) >>
  `subst_operands_map (assign_elim_copies f) i = i with inst_operands := MAP opmap i.inst_operands` by
    simp[subst_operands_map_def,Abbr `opmap`] >>
  pop_assum (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `source_memory_read_ranges (i with inst_operands := MAP opmap i.inst_operands) t =
      source_memory_read_ranges i s /\
    source_memory_write_ranges (i with inst_operands := MAP opmap i.inst_operands) t =
      source_memory_write_ranges i s` by
    (match_mp_tac keep2_ranges_map >> simp[Abbr `opmap`,subst_op_map_def]) >>
  `~decode_read_at f i s` by metis_tac[] >>
  `?ops. opmap ops.iao_ofst = Var target_var /\
    ((mem_write_ops i = SOME ops /\ MEM r (source_memory_write_ranges i s)) \/
     (mem_read_ops i = SOME ops /\ MEM r (source_memory_read_ranges i s)))` by
    (drule_then (qspec_then `opmap` assume_tac) mem_write_address_map >>
     drule_then (qspec_then `opmap` assume_tac) mem_read_address_map >>
     Cases_on `mem_write_ops i` >> Cases_on `mem_read_ops i` >> fs[] >> metis_tac[optionTheory.SOME_11]) >>
  `MEM ops.iao_ofst i.inst_operands` by metis_tac[dyn_mem_offset_operand] >>
  `?v. ops.iao_ofst = Var v` by
    (Cases_on `ops.iao_ofst` >> fs[Abbr `opmap`,subst_op_map_def]) >>
  `MEM (Var v) i.inst_operands /\ opmap (Var v) = Var target_var` by metis_tac[] >>
  `MEM target_var (fn_ir_vars f')` by metis_tac[] >>
  `FLOOKUP R.re_vars v = FLOOKUP R.re_vars target_var` by
    (qpat_x_assum `!op. MEM op _ ==> op_root _ _ = _` (qspec_then `Var v` mp_tac) >>
     simp[op_root_def]) >>
  qexistsl_tac [`ops`,`v`] >> simp[] >> metis_tac[]
QED

Theorem ae_reached_visit_step:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  frame_reach C f s0 i s /\ i.inst_opcode <> PHI /\ o2_label_positions_ok i /\
  state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
  if is_forwardable_assign (phi_used_vars f) i then
    ?u. step_inst fuel C i s = OK u /\
        state_equiv (FDOM (assign_elim_copy f)) u (t with vs_inst_idx := u.vs_inst_idx)
  else
    lift_result (\u v. state_equiv (FDOM (assign_elim_copy f)) u
                         (v with vs_inst_idx := u.vs_inst_idx))
      (execution_equiv (FDOM (assign_elim_copy f))) (execution_equiv (FDOM (assign_elim_copy f)))
      (step_inst fuel C i s) (step_inst fuel C (subst_operands_map (assign_elim_copies f) i) t)
Proof
  strip_tac >> Cases_on `is_forwardable_assign (phi_used_vars f) i` >> simp[]
  >- (drule assign_elim_forwardable_shape >> strip_tac >>
      `MEM i (fn_insts f)` by
        (drule frame_reach_active >> simp[active_inst_def] >>
         metis_tac[MEM_fn_insts,EL_MEM]) >>
      `?w. eval_operand op s = SOME w` by
        (namedCases_on `op` ["word","name","label"] >- simp[eval_operand_def]
         >- (`name IN FDOM s.vs_vars` by metis_tac[sue_frame_reach_operand_defined,MEM] >>
             simp[eval_operand_def,lookup_var_def,FLOOKUP_DEF]) >>
         qpat_x_assum `o2_label_positions_ok i` mp_tac >>
         PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >> simp[] >>
         PURE_ONCE_REWRITE_TAC [unitShapeDefsTheory.label_positions_ok_def] >>
         simp[stackPlanTypesTheory.is_label_operand_def]) >>
      `?u. step_inst fuel C i s = OK u` by
        simp[step_inst_non_invoke,step_inst_base_opcode_eqs] >>
      `state_equiv (FDOM (assign_elim_copy f)) s u` by
        metis_tac[assign_elim_forwardable_step,exec_result_distinct,exec_result_11] >>
      qexists_tac `u` >> simp[] >>
      `u.vs_inst_idx = s.vs_inst_idx` by fs[state_equiv_def] >>
      metis_tac[state_equiv_sym,state_equiv_trans]) >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  `inst_wf i` by
    (drule frame_reach_active >> simp[active_inst_def] >>
     fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `step_inst fuel C (subst_operands_map (assign_elim_copies f) i) s = step_inst fuel C i s /\
   (!w. MEM (Var w) (subst_operands_map (assign_elim_copies f) i).inst_operands ==>
        w NOTIN FDOM (assign_elim_copy f))` by metis_tac[assign_elim_reached_subst_step] >>
  rewrite_tac[GSYM assign_elim_result_idx_equiv] >>
  qpat_x_assum `step_inst fuel C (subst_operands_map _ i) s = _` (REWRITE_TAC o single o SYM) >>
  irule assign_elim_step_idx_equiv >> simp[]
QED

Triviality ae_trace_block_visits:
  !xs s t.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
    MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    DROP s.vs_inst_idx bb.bb_instructions = xs /\
    EVERY (\i. i.inst_opcode <> PHI /\ o2_label_positions_ok i) xs /\
    (!i rest. xs = i::rest ==> frame_reach C f s0 i s) /\
    DROP t.vs_inst_idx tb.bb_instructions =
      FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) xs) /\
    state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx) ==>
    lift_result (\u v. state_equiv (FDOM (assign_elim_copy f)) u
                         (v with vs_inst_idx := u.vs_inst_idx))
      (execution_equiv (FDOM (assign_elim_copy f))) (execution_equiv (FDOM (assign_elim_copy f)))
      (exec_block fuel C bb s) (exec_block fuel C tb t) /\
    LIST_REL (\(e',g,j,t) (e,h,i,s).
        h = f /\ g = assign_elim_function f /\
        frame_reach C f s0 i s /\ s.vs_current_bb = bb.bb_label /\
        get_instruction bb s.vs_inst_idx = SOME i /\
        get_instruction tb t.vs_inst_idx = SOME j /\
        DROP t.vs_inst_idx tb.bb_instructions =
          FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
            (DROP s.vs_inst_idx bb.bb_instructions)) /\
        state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx))
      (frame_visits p (trace_block p d' fuel C (assign_elim_function f) tb t))
      (FILTER (\(e,h,i,s). ~ae_deleted f i) (frame_visits p (trace_block p d fuel C f bb s))) /\
    (!w. exec_block fuel C bb s = OK w ==> !i z.
      enters_block f w z /\ active_inst f i z ==> frame_reach C f s0 i z)
Proof
  Induct >-
    (simp[DROP_EQ_NIL] >> rpt gen_tac >> strip_tac >>
     PURE_ONCE_REWRITE_TAC [exec_block_def,cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
     simp[get_instruction_def,frame_visits_def,lift_result_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `DROP s.vs_inst_idx bb.bb_instructions = i::xs` >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
   DROP (SUC s.vs_inst_idx) bb.bb_instructions = xs` by metis_tac[get_instruction_drop] >>
  `frame_reach C f s0 i s /\ i.inst_opcode <> PHI /\ o2_label_positions_ok i` by fs[] >>
  `!u j rest. step_inst fuel C i s = OK u /\ ~is_terminator i.inst_opcode /\ xs = j::rest ==>
     frame_reach C f s0 j (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (rpt strip_tac >> irule (cj 2 frame_reach_rules) >>
     reverse conj_tac >- metis_tac[] >>
     simp[active_inst_def] >> qexists_tac `bb` >>
     `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
     `get_instruction bb (SUC s.vs_inst_idx) = SOME j` by metis_tac[get_instruction_drop] >>
     fs[get_instruction_def] >> metis_tac[]) >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i`
    (fn th => PURE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  mp_tac (Q.INST [`f` |-> `f`, `C` |-> `C`, `s0` |-> `s0`, `i` |-> `i`,
    `s` |-> `s`, `t` |-> `t`, `fuel` |-> `fuel`] ae_reached_visit_step) >>
  impl_tac >- simp[] >>
  Cases_on `is_forwardable_assign (phi_used_vars f) i` >>
  pop_assum (fn th => assume_tac th >> simp_tac (srw_ss()) [ae_deleted_def,th])
  >- (strip_tac >>
      `~is_terminator i.inst_opcode` by
        (drule assign_elim_forwardable_shape >> simp[is_terminator_def]) >>
      `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
      `exec_block fuel C bb s = exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by
        simp[Once exec_block_def] >>
      pop_assum SUBST1_TAC >>
      qpat_x_assum `!s t. _ ==> lift_result _ _ _ _ _ /\ LIST_REL _ _ _ /\ _`
        (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,`t`] mp_tac) >>
      impl_tac >- fs[assign_elim_inst_def,state_equiv_def,execution_equiv_def,lookup_var_def] >>
      simp[ae_deleted_def]) >>
  strip_tac >> qabbrev_tac `j = subst_operands_map (assign_elim_copies f) i` >>
  `get_instruction tb t.vs_inst_idx = SOME j /\
   DROP (SUC t.vs_inst_idx) tb.bb_instructions =
     FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) xs)` by
    (irule get_instruction_drop >> fs[assign_elim_inst_def,Abbr `j`]) >>
  qpat_assum `get_instruction tb t.vs_inst_idx = SOME j`
    (fn th => PURE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  `j.inst_opcode = i.inst_opcode` by simp[Abbr `j`,subst_operands_map_def] >>
  PURE_ONCE_REWRITE_TAC [exec_block_def] >>
  simp_tac (srw_ss()) [ASSUME ``get_instruction bb s.vs_inst_idx = SOME i``,
    ASSUME ``get_instruction tb t.vs_inst_idx = SOME j``, ASSUME ``j.inst_opcode = i.inst_opcode``] >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel C j t` >>
  fs[lift_result_def] >>
  rename1 `step_inst fuel C i s = OK u` >>
  rename1 `step_inst fuel C j t = OK v` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (Cases_on `u.vs_halted` >> fs[lift_result_def,state_equiv_def,execution_equiv_def,lookup_var_def] >>
      metis_tac[frame_reach_rules]) >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  qpat_x_assum `!s t. _ ==> lift_result _ _ _ _ _ /\ LIST_REL _ _ _ /\ _`
    (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
      `v with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
  impl_tac >- fs[state_equiv_def,execution_equiv_def,lookup_var_def] >>
  simp[ae_deleted_def]
QED

Theorem ae_entered_block_visits:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK u /\
  state_equiv (FDOM (assign_elim_copy f)) s t /\
  (!i. MEM i bb.bb_instructions ==> o2_label_positions_ok i) /\
  (!i z. enters_block f s z /\ active_inst f i z ==> frame_reach C f s0 i z) ==>
  ?tb v.
    lookup_block t.vs_current_bb (assign_elim_function f).fn_blocks = SOME tb /\
    eval_phis t tb.bb_instructions = OK v /\
    lift_result (\u v. state_equiv (FDOM (assign_elim_copy f)) u
                         (v with vs_inst_idx := u.vs_inst_idx))
      (execution_equiv (FDOM (assign_elim_copy f))) (execution_equiv (FDOM (assign_elim_copy f)))
      (run_block fuel C bb s) (run_block fuel C tb t) /\
    LIST_REL (\(e',g,j,t) (e,h,i,s).
        h = f /\ g = assign_elim_function f /\
        frame_reach C f s0 i s /\ s.vs_current_bb = bb.bb_label /\
        get_instruction bb s.vs_inst_idx = SOME i /\
        get_instruction tb t.vs_inst_idx = SOME j /\
        DROP t.vs_inst_idx tb.bb_instructions =
          FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
            (DROP s.vs_inst_idx bb.bb_instructions)) /\
        state_equiv (FDOM (assign_elim_copy f)) s (t with vs_inst_idx := s.vs_inst_idx))
      (frame_visits p (trace_block p d' fuel C (assign_elim_function f) tb
        (v with vs_inst_idx := phi_prefix_length tb.bb_instructions)))
      (FILTER (\(e,h,i,s). ~ae_deleted f i) (frame_visits p (trace_block p d fuel C f bb
        (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))) /\
    (!w. run_block fuel C bb s = OK w ==> !i z.
      enters_block f w z /\ active_inst f i z ==> frame_reach C f s0 i z)
Proof
  strip_tac >> simp[assignElimFunctionTheory.assign_elim_pin_lookup] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  drule passTransformProofsTheory.ao_main_block_nonphi_suffix >> strip_tac >>
  qabbrev_tac `tb = bb with bb_instructions := FLAT (MAP
    (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) bb.bb_instructions)` >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length bb.bb_instructions /\
   DROP (phi_prefix_length bb.bb_instructions) tb.bb_instructions =
     FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
       (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) /\
   eval_phis t tb.bb_instructions = eval_phis t bb.bb_instructions` by
    (simp[Abbr`tb`] >> metis_tac[assignElimFunctionTheory.pin_phi_prefix]) >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==>
     x NOTIN FDOM (assign_elim_copy f)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[assign_elim_phi_operand_kept]) >>
  drule_all eval_phis_state_equiv >> disch_then (qx_choose_then `v` strip_assume_tac) >>
  qexistsl_tac [`tb`,`v`] >> simp[run_block_def] >>
  conj_tac >- (qexists_tac `bb` >> fs[Abbr`tb`]) >>
  qabbrev_tac `a = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `b = v with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  mp_tac (Q.SPEC `DROP a.vs_inst_idx bb.bb_instructions` (Q.INST
    [`f` |-> `f`,`s0` |-> `s0`,`bb` |-> `bb`,`tb` |-> `tb`,`p` |-> `p`,`C` |-> `C`,
     `fuel` |-> `fuel`,`d` |-> `d`,`d'` |-> `d'`] ae_trace_block_visits)) >>
  disch_then (qspecl_then [`a`,`b`] mp_tac) >> impl_tac
  >- (simp[Abbr`a`,Abbr`b`,execEquivProofsTheory.state_equiv_inst_idx,EVERY_MEM] >>
      rpt conj_tac >- metis_tac[eval_phis_preserves_current_bb]
      >- (rpt strip_tac
          >- (qpat_x_assum `EVERY _ (DROP _ _)` (mp_tac o REWRITE_RULE[EVERY_MEM]) >> simp[] >> qexists_tac `i` >> simp[])
          >> qpat_x_assum `!i. MEM i bb.bb_instructions ==> o2_label_positions_ok i` irule >>
          qpat_x_assum `MEM i (DROP _ _)` (strip_assume_tac o REWRITE_RULE[MEM_DROP]) >>
          simp[MEM_EL] >> qexists_tac `m + phi_prefix_length bb.bb_instructions` >> simp[]) >>
      rpt strip_tac >> first_x_assum irule >> simp[enters_block_def] >>
      simp[active_inst_def] >> qexists_tac `bb` >>
      `u.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
      simp[] >> imp_res_tac get_instruction_drop >> fs[get_instruction_def]) >>
  simp_tac bool_ss [ASSUME ``bb.bb_label = s.vs_current_bb``, ASSUME ``s.vs_current_bb = t.vs_current_bb``] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

Overload dyn_visit_map_V[local] = ``\V R0' R0 us ws St m.
  dyn_visit_sim_roots V R0' R0 St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)``

Triviality dyn_stutter_weak_append_left:
  j < LENGTH xs /\ dyn_stutter_weak R St1 xs j ==>
  dyn_stutter_weak R (\k. if k < LENGTH xs then St1 k else St2 (k - LENGTH xs))
    (xs ++ ys) j
Proof
  strip_tac >> qabbrev_tac `w = EL j xs` >> PairCases_on `w` >>
  `EL j xs = ((w0,w1,w2),w3,w4,w5)` by fs[markerTheory.Abbrev_def,EQ_SYM_EQ] >>
  fs[dyn_stutter_weak_def,EL_APPEND_EQN] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `h < LENGTH xs /\ h <= LENGTH xs /\ j <= LENGTH xs` by decide_tac >>
  `!k. h < k /\ k < j ==> if k < LENGTH xs then St1 k else St2 (k - LENGTH xs)` by
    (qx_gen_tac `k` >> strip_tac >> `k < LENGTH xs` by decide_tac >> simp[]) >>
  qexistsl_tac [`h`,`e`,`f`,`inst`,`s`,`ops`,`v`] >>
  qpat_assum `EL h xs = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> simp[EL_APPEND_EQN,TAKE_APPEND1,th])
QED

Triviality dyn_stutter_weak_append_right:
  j < LENGTH ys /\ dyn_stutter_weak (FOLDL visit_step R xs) St2 ys j ==>
  dyn_stutter_weak R (\k. if k < LENGTH xs then St1 k else St2 (k - LENGTH xs))
    (xs ++ ys) (LENGTH xs + j)
Proof
  strip_tac >> qabbrev_tac `w = EL j ys` >> PairCases_on `w` >>
  `EL j ys = ((w0,w1,w2),w3,w4,w5)` by fs[markerTheory.Abbrev_def,EQ_SYM_EQ] >>
  fs[dyn_stutter_weak_def,EL_APPEND_EQN] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `!k. LENGTH xs + h < k /\ k < LENGTH xs + j ==>
       if k < LENGTH xs then St1 k else St2 (k - LENGTH xs)` by
    (qx_gen_tac `k` >> strip_tac >>
     `~(k < LENGTH xs) /\ h < k - LENGTH xs /\ k - LENGTH xs < j` by decide_tac >>
     simp[]) >>
  qexistsl_tac [`LENGTH xs + h`,`e`,`f`,`inst`,`s`,`ops`,`v`] >>
  qpat_assum `EL h ys = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th]) >> simp[EL_APPEND_EQN,TAKE_APPEND2,FOLDL_APPEND,th])
QED

Triviality dyn_visit_sim_roots_append:
  dyn_visit_sim_roots V R0' R0 St1 m us xs /\ dyn_visit_sim_roots V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) St2 n vs ys /\
  (!j. j < LENGTH ys /\ ~St2 j /\ (!h. h < j ==> St2 h) /\
    (!h. h < LENGTH xs ==> St1 h) ==>
    visit_gap_ok V (xs ++ TAKE j ys) (EL j ys)
      (us ++ TAKE (n j) vs) (EL (n j) vs)) /\
  (!i j. i < LENGTH xs /\ j < LENGTH ys /\ ~St1 i /\ ~St2 j /\
    (!h. i < h /\ h < LENGTH xs ==> St1 h) /\ (!h. h < j ==> St2 h) ==>
    visit_gap_ok V (DROP (SUC i) xs ++ TAKE j ys) (EL j ys)
      (DROP (SUC (m i)) us ++ TAKE (n j) vs) (EL (n j) vs)) ==>
  dyn_visit_sim_roots V R0' R0
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
    (us ++ vs) (xs ++ ys)
Proof
  strip_tac >>
  qpat_x_assum `dyn_visit_sim_roots V R0' R0 St1 m us xs`
    (strip_assume_tac o REWRITE_RULE [dyn_visit_sim_roots_def]) >>
  qpat_x_assum `dyn_visit_sim_roots V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) St2 n vs ys`
    (strip_assume_tac o REWRITE_RULE [dyn_visit_sim_roots_def]) >>
  simp[dyn_visit_sim_roots_def,LENGTH_APPEND] >> rpt conj_tac
  >- (rpt strip_tac >> IF_CASES_TAC >> simp[]
      >- (`m j < LENGTH us` by metis_tac[] >> decide_tac) >>
      `j - LENGTH xs < LENGTH ys` by decide_tac >> metis_tac[])
  >- (qx_genl_tac [`i`,`j`] >> strip_tac >>
      Cases_on `j < LENGTH xs`
      >- (`i < LENGTH xs` by decide_tac >> simp[] >> metis_tac[]) >>
      Cases_on `i < LENGTH xs` >> simp[]
      >- (`m i < LENGTH us` by metis_tac[] >> decide_tac) >>
      `i - LENGTH xs <= j - LENGTH xs /\ j - LENGTH xs < LENGTH ys` by decide_tac >>
      metis_tac[])
  >- (qx_genl_tac [`i`,`j`] >> strip_tac >>
      Cases_on `j < LENGTH xs`
      >- (`i < LENGTH xs` by decide_tac >> fs[] >> metis_tac[]) >>
      Cases_on `i < LENGTH xs` >> fs[]
      >- (`m i < LENGTH us` by metis_tac[] >> decide_tac) >>
      `i - LENGTH xs < j - LENGTH xs /\ j - LENGTH xs < LENGTH ys` by decide_tac >>
      metis_tac[])
  >- (qx_gen_tac `j` >> strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
      >- (`m j < LENGTH us` by metis_tac[] >>
          simp[TAKE_APPEND1,EL_APPEND_EQN] >> metis_tac[]) >>
      qabbrev_tac `k = j - LENGTH xs` >>
      `j = LENGTH xs + k /\ k < LENGTH ys` by (simp[Abbr `k`] >> decide_tac) >>
      `n k < LENGTH vs` by metis_tac[] >>
      qpat_x_assum `j = _` SUBST1_TAC >>
      simp[TAKE_APPEND2,EL_APPEND_EQN,FOLDL_APPEND] >> metis_tac[])
  >- (qx_gen_tac `j` >> strip_tac >> Cases_on `j < LENGTH xs` >> fs[EL_APPEND_EQN]
      >- (qpat_x_assum `!j. j < LENGTH xs /\ St1 j ==> _` drule_all >> strip_tac >> simp[] >>
          disj2_tac >> irule dyn_stutter_weak_append_left >> simp[]) >>
      `j - LENGTH xs < LENGTH ys` by decide_tac >>
      qpat_x_assum `!j. j < LENGTH ys /\ St2 j ==> _` drule_all >> strip_tac >> simp[] >>
      disj2_tac >> `j = LENGTH xs + (j - LENGTH xs)` by decide_tac >>
      pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      irule dyn_stutter_weak_append_right >> simp[])
  >- (rpt strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
      >- (`m j < LENGTH us` by metis_tac[] >>
          `!k. k < j ==> St1 k` by
            (rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
          simp[TAKE_APPEND1,EL_APPEND_EQN] >> metis_tac[]) >>
      qabbrev_tac `k = j - LENGTH xs` >>
      `j = LENGTH xs + k /\ k < LENGTH ys` by (simp[Abbr `k`] >> decide_tac) >>
      `!h. h < LENGTH xs ==> St1 h` by
        (rpt strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
      `!h. h < k ==> St2 h` by
        (rpt strip_tac >> qpat_x_assum `!l. l < j ==> if _ then _ else _`
           (qspec_then `LENGTH xs + h` mp_tac) >> simp[]) >>
      `n k < LENGTH vs` by metis_tac[] >>
      simp[TAKE_APPEND2,EL_APPEND_EQN] >> metis_tac[]) >>
  qx_genl_tac [`i`,`j`] >> strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
  >- (`i < LENGTH xs` by decide_tac >> fs[] >>
      `m j < LENGTH us /\ m i < m j` by metis_tac[] >>
      `!h. i < h /\ h < j ==> St1 h` by
        (rpt strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
      simp[EL_APPEND_EQN,DROP_APPEND,TAKE_APPEND1] >>
      metis_tac[]) >>
  qabbrev_tac `k = j - LENGTH xs` >>
  `j = LENGTH xs + k /\ k < LENGTH ys` by (simp[Abbr `k`] >> decide_tac) >>
  `n k < LENGTH vs` by metis_tac[] >>
  Cases_on `i < LENGTH xs` >> fs[]
  >- (`m i < LENGTH us` by metis_tac[] >>
      `!h. i < h /\ h < LENGTH xs ==> St1 h` by
        (rpt strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
      `!h. h < k ==> St2 h` by
        (rpt strip_tac >> qpat_x_assum `!l. i < l /\ l < _ ==> if _ then _ else _`
           (qspec_then `LENGTH xs + h` mp_tac) >> simp[]) >>
      `SUC i <= LENGTH xs /\ SUC (m i) <= LENGTH us` by decide_tac >>
      `LENGTH (DROP (SUC i) xs) <= j - SUC i /\
        LENGTH (DROP (SUC (m i)) us) <= n k + LENGTH us - SUC (m i)` by
        (simp[] >> decide_tac) >>
      `j - SUC i - LENGTH (DROP (SUC i) xs) = k /\
        n k + LENGTH us - SUC (m i) - LENGTH (DROP (SUC (m i)) us) = n k` by
        (simp[] >> decide_tac) >>
      simp[EL_APPEND_EQN,DROP_APPEND1,TAKE_APPEND2] >> metis_tac[]) >>
  qabbrev_tac `h = i - LENGTH xs` >>
  `i = LENGTH xs + h /\ h < k` by (simp[Abbr `h`] >> decide_tac) >>
  `~St2 h` by fs[Abbr `h`] >>
  `n h < n k` by metis_tac[] >>
  `!l. h < l /\ l < k ==> St2 l` by
    (rpt strip_tac >> qpat_x_assum `!l. i < l /\ l < _ ==> St2 _`
       (qspec_then `LENGTH xs + l` mp_tac) >> simp[]) >>
  `k + LENGTH xs - SUC (h + LENGTH xs) = k - SUC h /\
    SUC (h + LENGTH xs) - LENGTH xs = SUC h /\
    n k + LENGTH us - SUC (n h + LENGTH us) = n k - SUC (n h) /\
    SUC (n h + LENGTH us) - LENGTH us = SUC (n h)` by decide_tac >>
  simp[EL_APPEND_EQN,DROP_APPEND2] >> metis_tac[]
QED

Theorem dyn_visit_map_V_append:
  dyn_visit_map_V V R0' R0 us xs St1 m /\
  dyn_visit_map_V V (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) vs ys St2 n /\
  xs <> [] /\ ~St1 (LENGTH xs - 1) /\
  EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
    (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
    (DROP (SUC (m (LENGTH xs - 1))) us) ==>
  dyn_visit_map_V V R0' R0 (us ++ vs) (xs ++ ys)
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
Proof
  BETA_TAC >> strip_tac >>
  `LENGTH xs - 1 < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
  `!ws. EVERY (\w. !R. (visit_step R w).re_vars = R.re_vars) ws ==>
    !R. (FOLDL visit_step R ws).re_vars = R.re_vars` by
    (Induct >> simp[] >> metis_tac[]) >>
  `!R. (FOLDL visit_step R (DROP (SUC (m (LENGTH xs - 1))) us)).re_vars = R.re_vars` by
    (first_x_assum irule >> fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac dyn_visit_sim_roots_append >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- metis_tac[] >>
      rpt strip_tac >>
      `i = LENGTH xs - 1` by
        (Cases_on `i = LENGTH xs - 1` >> simp[] >>
         qpat_x_assum `!h. i < h /\ h < LENGTH xs ==> St1 h`
           (qspec_then `LENGTH xs - 1` mp_tac) >> simp[] >> decide_tac) >>
      qpat_x_assum `i = _` SUBST_ALL_TAC >>
      fs[dyn_visit_sim_roots_def] >>
      qpat_x_assum `!j. j < LENGTH ys /\ ~St2 j /\ _ ==> visit_gap_ok _ _ _ _ _`
        (qspec_then `j` mp_tac) >> simp[] >>
      simp[visit_gap_ok_def,FOLDL_APPEND] >> strip_tac >> rpt strip_tac >>
      qpat_x_assum `!G R' R. _ ==> env_corr _ _ (visit_roots _ _).re_vars _`
        (qspecl_then [`G`,`FOLDL visit_step R' (DROP (SUC (LENGTH xs - 1)) xs)`,
          `FOLDL visit_step R (DROP (SUC (m (LENGTH xs - 1))) us)`] mp_tac) >>
      impl_tac >-
        (`SUC (LENGTH xs - 1) = LENGTH xs` by decide_tac >> simp[]) >> simp[]) >>
  fs[dyn_visit_sim_roots_def] >> simp[EL_APPEND_EQN] >> rpt conj_tac
  >- (rpt strip_tac >> IF_CASES_TAC >> fs[] >> metis_tac[]) >>
  rpt strip_tac >> Cases_on `j < LENGTH xs` >> fs[]
  >- (`m j < LENGTH us` by metis_tac[] >> fs[] >>
      `k < LENGTH us` by decide_tac >>
      `?h. h < LENGTH xs /\ ~St1 h /\ m h = k` by metis_tac[] >>
      qexists_tac `h` >> simp[]) >>
  Cases_on `k < LENGTH us` >> fs[]
  >- (Cases_on `k = m (LENGTH xs - 1)`
      >- (qexists_tac `LENGTH xs - 1` >> simp[]) >>
      Cases_on `k < m (LENGTH xs - 1)`
      >- (qpat_assum `!k j. j < LENGTH xs /\ _ ==> ?h. _`
             (qspecl_then [`k`,`LENGTH xs - 1`] mp_tac) >> simp[] >>
          strip_tac >> qexists_tac `h` >> simp[]) >>
      `SUC (m (LENGTH xs - 1)) <= k` by decide_tac >>
      `k - SUC (m (LENGTH xs - 1)) < LENGTH (DROP (SUC (m (LENGTH xs - 1))) us)` by
        (simp[LENGTH_DROP] >> decide_tac) >>
      qpat_assum `EVERY _ (DROP _ us)` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
      disch_then (qspec_then `k - SUC (m (LENGTH xs - 1))` mp_tac) >>
      simp[EL_DROP]) >>
  `k - LENGTH us < n (j - LENGTH xs) /\ k - LENGTH us < LENGTH vs /\
    j - LENGTH xs < LENGTH ys` by decide_tac >>
  `?h. h < LENGTH ys /\ ~St2 h /\ n h = k - LENGTH us` by metis_tac[] >>
  qexists_tac `LENGTH xs + h` >> simp[]
QED

Triviality dyn_visit_map_V_source_append:
  dyn_visit_map_V V R0' R0 us xs St m ==> dyn_visit_map_V V R0' R0 (us ++ vs) xs St m
Proof
  BETA_TAC >> simp[dyn_visit_sim_roots_def] >> strip_tac >> simp[EL_APPEND_EQN] >>
  rpt conj_tac >> rpt strip_tac >> `m j < LENGTH us` by metis_tac[] >> simp[]
  >- (`m j <= LENGTH us` by decide_tac >> simp[TAKE_APPEND1] >> metis_tac[])
  >- (`m j <= LENGTH us` by decide_tac >> simp[TAKE_APPEND1] >> metis_tac[])
  >- (`m i < m j` by metis_tac[] >>
      `SUC (m i) <= LENGTH us /\ m j - SUC (m i) <= LENGTH us - SUC (m i)` by decide_tac >>
      simp[DROP_APPEND1,TAKE_APPEND1,LENGTH_DROP] >> metis_tac[])
  >- metis_tac[] >>
  `k < LENGTH us` by decide_tac >> fs[] >> metis_tac[]
QED

Theorem dyn_visit_run_fold_V:
  (!n k d d' s t R0' R0. 2 * SUC n <= k /\ A R0' R0 s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      dyn_visit_map_V V R0' R0 us xs St m /\
      (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
       ?k' ds u v.
         2 * n <= k' /\
         A (FOLDL visit_step R0' xs) (FOLDL visit_step R0 us) u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))) ==>
  !n k d d' s t R0' R0. 2 * n <= k /\ A R0' R0 s t ==>
    ?St m. dyn_visit_map_V V R0' R0 (frame_visits p (trace_blocks p d k C f s))
      (frame_visits p (trace_blocks p d' n C g t)) St m
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> qexistsl_tac [`K F`,`I`] >>
      simp[dftGasFromListTraceDefsTheory.trace_blocks_zero,frame_visits_def,dyn_visit_sim_roots_def]) >>
  rpt strip_tac >>
  qpat_assum `!n k d d' s t R0' R0. _ ==> _`
    (qspecl_then [`n`,`k`,`d`,`d'`,`s`,`t`,`R0'`,`R0`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `frame_visits p (trace_blocks p d k C f s) = _` SUBST1_TAC
  >- (qexistsl_tac [`St`,`m`] >> asm_rewrite_tac[] >>
      irule dyn_visit_map_V_source_append >> BETA_TAC >> rpt conj_tac >>
      first_assum ACCEPT_TAC) >>
  qpat_x_assum `!k d d' s t R0' R0. _ ==> _`
    (qspecl_then [`k'`,`ds`,`SUC d'`,`u`,`v`,
      `FOLDL visit_step R0' xs`,`FOLDL visit_step R0 us`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `vs = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` SUBST1_TAC >>
  rename1 `dyn_visit_sim_roots V _ _ St2 m2 vs _` >>
  qexistsl_tac [`\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs)`,
    `\j. if j < LENGTH xs then m j else LENGTH us + m2 (j - LENGTH xs)`] >>
  irule dyn_visit_map_V_append >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED


Triviality ae_deleted_gen_corr:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM i (fn_insts f) /\ ae_deleted f i /\
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E R.re_vars ==>
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E (gen_step i s R).re_vars
Proof
  simp[ae_deleted_def] >> strip_tac >> drule assign_elim_forwardable_shape >> strip_tac >>
  simp[gen_step_def,dyn_alloc_site_def] >> irule dyn_source_only_corr >> simp[] >>
  rpt strip_tac >> drule_all ae_target_vars_outside_copy >> simp[assign_elim_copy_domain] >>
  qexists_tac `i` >> simp[]
QED

Triviality ae_phi_root_corr:
  !xs.
    EVERY (\i. i.inst_opcode = PHI ==> !v. MEM (Var v) i.inst_operands ==> v IN kept) xs /\
    EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length xs) xs) /\
    env_corr (dyn_kept kept) G E' E ==>
    env_corr (dyn_kept kept) G (phis_roots prev E' (FLAT (MAP (assign_elim_inst pv m) xs)))
      (phis_roots prev E xs)
Proof
  Induct >- simp[phis_roots_def] >> qx_gen_tac `h` >> Cases_on `h.inst_opcode = PHI`
  >- (fs[phi_prefix_length_def,assign_elim_inst_def,is_forwardable_assign_def,phis_roots_def] >>
      strip_tac >> irule dyn_set_prov_corr >> simp[] >> Cases_on `prev` >> simp[phi_root_def] >>
      Cases_on `resolve_phi x h.inst_operands` >> simp[] >>
      rename1 `resolve_phi _ _ = SOME op` >> Cases_on `op` >> fs[op_root_def,env_corr_def] >>
      metis_tac[resolve_phi_MEM_el]) >>
  simp[phi_prefix_length_def,phis_roots_def] >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP (assign_elim_inst pv m) (h::xs)))` by
    (fs[EVERY_MEM,pin_list_mem] >> metis_tac[pin_kept_fields]) >>
  pop_assum mp_tac >> Cases_on `FLAT (MAP (assign_elim_inst pv m) (h::xs))` >>
  qpat_assum `FLAT _ = _` (fn th => simp[phis_roots_def,SIMP_RULE (srw_ss()) [] th])
QED

Triviality ae_entry_root_corr:
  wf_function f /\ s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G R'.re_vars R.re_vars ==>
  env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G
    (entry_roots (assign_elim_function f) t R').re_vars (entry_roots f s R).re_vars
Proof
  strip_tac >> simp[entry_roots_def,assignElimFunctionTheory.assign_elim_pin_lookup] >>
  Cases_on `lookup_block t.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `MEM bb f.fn_blocks /\ bb_well_formed bb` by metis_tac[lookup_block_MEM,wf_function_bb_well_formed] >>
  irule ae_phi_root_corr >> simp[passTransformProofsTheory.ao_main_block_nonphi_suffix] >>
  simp[EVERY_MEM,fn_ir_vars_member] >> rpt strip_tac >>
  qexistsl_tac [`bb with bb_instructions := FLAT (MAP
    (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) bb.bb_instructions)`,`i`] >>
  simp[pin_block_mem,pin_list_mem,inst_uses_def,MEM_operand_vars_eq_Var] >>
  conj_tac >- metis_tac[] >>
  qexists_tac `i` >> simp[is_forwardable_assign_def]
QED

Triviality ae_gap_next:
  wf_function f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\ SUC k < LENGTH vs /\
  EL k vs = (e,f,i,s) /\ EL (SUC k) vs = (e',f,j,t) ==>
  (block_entry_visit f t <=> is_terminator i.inst_opcode) /\
  (~is_terminator i.inst_opcode ==> s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb)
Proof
  strip_tac >> drule_all le_frame_visits_execution >> strip_tac >>
  qpat_x_assum `!j. j < LENGTH vs ==> _` (qspec_then `k` mp_tac) >>
  `k < LENGTH vs` by decide_tac >> simp[] >> strip_tac >> gvs[] >>
  metis_tac[venomInstPropsTheory.step_preserves_control_flow]
QED

Triviality ae_gap_fold:
  !n e i s.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
    vs = frame_visits [] (trace_function fuel X f s0) /\
    EL a vs = (ea,f,ia,sa) /\ a + n < LENGTH vs /\ EL (a + n) vs = (e,f,i,s) /\
    (!k. a <= k /\ k < a + n ==> case EL k vs of (ev,g,j,t) => ae_deleted f j) ==>
    s.vs_current_bb = sa.vs_current_bb /\ s.vs_prev_bb = sa.vs_prev_bb /\
    !G E R. env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E
               (visit_roots R (EL a vs)).re_vars ==>
      env_corr (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) G E
        (visit_roots (FOLDL visit_step R (TAKE n (DROP a vs))) (EL (a + n) vs)).re_vars
Proof
  Induct >- (simp[] >> rpt strip_tac >> gvs[]) >> rpt gen_tac >> strip_tac >>
  `a + n < LENGTH vs /\ SUC (a + n) = a + SUC n` by decide_tac >>
  `?ek ik sk. EL (a + n) vs = (ek,f,ik,sk) /\ MEM ik (fn_insts f)` by
    (qabbrev_tac `w = EL (a+n) vs` >> PairCases_on `w` >>
     fs[markerTheory.Abbrev_def] >> metis_tac[le_frame_visits_insts,EL_MEM]) >>
  qpat_x_assum `!e i s. _ ==> _` (qspecl_then [`ek`,`ik`,`sk`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >> strip_tac >>
  `ae_deleted f ik` by (qpat_x_assum `!k. _ ==> (case EL k vs of (ev,g,j,t) => ae_deleted f j)`
     (qspec_then `a + n` mp_tac) >> simp[]) >>
  `~is_terminator ik.inst_opcode` by
    (fs[ae_deleted_def] >> drule assign_elim_forwardable_shape >> simp[is_terminator_def]) >>
  mp_tac (Q.INST [`k` |-> `a+n`,`s` |-> `sk`,`t` |-> `s`,`i` |-> `ik`,`j` |-> `i`,
    `e` |-> `ek`,`e'` |-> `e`] ae_gap_next) >> impl_tac >- fs[ADD_CLAUSES] >> strip_tac >>
  `n < LENGTH (DROP a vs)` by (pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
  `TAKE (SUC n) (DROP a vs) = TAKE n (DROP a vs) ++ [EL (a+n) vs]` by
    (qpat_assum `n < LENGTH (DROP a vs)` (mp_tac o MATCH_MP (SPEC_ALL TAKE_SUC_BY_TAKE)) >>
     `n+a < LENGTH vs` by decide_tac >>
     qpat_assum `n+a < LENGTH vs` (fn th => PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL EL_DROP) th]) >>
     `n + a = a + n` by decide_tac >>
     qpat_assum `n + a = a + n` (fn th => PURE_REWRITE_TAC [SNOC_APPEND,th]) >> simp_tac bool_ss []) >>
  `~block_entry_visit f s /\ s.vs_current_bb = sa.vs_current_bb /\ s.vs_prev_bb = sa.vs_prev_bb` by metis_tac[] >>
  rpt conj_tac >> simp[] >> rpt strip_tac >>
  qpat_assum `TAKE (SUC n) (DROP a vs) = _` (fn th => PURE_REWRITE_TAC [th,FOLDL_APPEND,FOLDL]) >>
  simp[visit_roots_def,visit_step_def] >> irule ae_deleted_gen_corr >> simp[] >>
  qpat_x_assum `!G E R. _ ==> _` (qspecl_then [`G`,`E`,`R`] mp_tac) >> fs[visit_roots_def]
QED

Triviality ae_gap_roots:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\
  EL a vs = (ea,f,ia,sa) /\ a <= b /\ b < LENGTH vs /\ EL b vs = (e,f,i,s) /\
  (!k. a <= k /\ k < b ==> case EL k vs of (ev,g,j,u) => ae_deleted f j) /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb /\
  (block_entry_visit (assign_elim_function f) t <=> block_entry_visit f sa) ==>
  visit_gap_ok (dyn_kept (set (fn_ir_vars (assign_elim_function f)))) [] (et,assign_elim_function f,j,t)
    (TAKE (b-a) (DROP a vs)) (e,f,i,s)
Proof
  strip_tac >> mp_tac (Q.SPECL [`b-a`,`e`,`i`,`s`] ae_gap_fold) >>
  `a + (b-a) = b` by decide_tac >>
  impl_tac >- (PURE_REWRITE_TAC [ASSUME ``a + (b-a) = b``] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  simp[visit_gap_ok_def] >> rpt strip_tac >>
  qpat_x_assum `!G E R. _ ==> _` (qspecl_then [`G`,`(visit_roots R' (et,assign_elim_function f,j,t)).re_vars`,`R`] mp_tac) >>
  impl_tac >- (simp[visit_roots_def] >> Cases_on `block_entry_visit f sa` >> simp[] >>
    irule ae_entry_root_corr >> simp[]) >> gvs[]
QED

Triviality ae_fold_target_wf:
  wf_function f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
  wf_function (assign_elim_function f)
Proof
  strip_tac >> irule assignElimPreserveTheory.pin_wf_function >> simp[] >>
  `!v l. FLOOKUP (assign_elim_copy f) v <> SOME (Label l)` by
    (rpt strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
     `MEM i (fn_insts f) /\ i.inst_opcode = ASSIGN` by
       metis_tac[MEM_fn_insts,assign_elim_forwardable_shape] >>
     `o2_label_positions_ok i` by fs[EVERY_MEM] >>
     pop_assum mp_tac >> PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >> simp[] >>
     PURE_ONCE_REWRITE_TAC [unitShapeDefsTheory.label_positions_ok_def] >>
     simp[stackPlanTypesTheory.is_label_operand_def]) >>
  simp[assign_elim_copies_def,FLOOKUP_o_f] >> rpt strip_tac >>
  Cases_on `FLOOKUP (assign_elim_copy f) v` >> gvs[] >>
  metis_tac[assignElimResolvePropsTheory.assign_elim_resolve_label_origin]
QED

Triviality ae_fold_filter:
  !vs (P:'a -> bool). ?m. (!j. j < LENGTH (FILTER P vs) ==> m j < LENGTH vs /\
           EL j (FILTER P vs) = EL (m j) vs /\ P (EL (m j) vs)) /\
      (!i j. i < j /\ j < LENGTH (FILTER P vs) ==> m i < m j) /\
      !j k. j < LENGTH (FILTER P vs) /\ (if j = 0 then 0 else SUC (m (j-1))) <= k /\
            k < m j ==> ~P (EL k vs)
Proof
  rpt gen_tac >> `!j. ?k. j < LENGTH (FILTER P vs) ==> k < LENGTH vs /\ P (EL k vs) /\
             LENGTH (FILTER P (TAKE k vs)) = j` by metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_index_back] >>
  fs[SKOLEM_THM] >> qexists_tac `f` >>
  rpt conj_tac
  >- metis_tac[passSharedPropsTheory.filter_take_el]
  >- (rpt strip_tac >> SPOSE_NOT_THEN ASSUME_TAC >> `j <> i /\ i < LENGTH (FILTER P vs) /\ f j <= f i` by decide_tac >>
      metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_mono,LESS_EQ_ANTISYM,LESS_IMP_LESS_OR_EQ]) >>
  rpt strip_tac >>
  `f j < LENGTH vs /\ LENGTH (FILTER P (TAKE (f j) vs)) = j` by metis_tac[] >>
  `LENGTH (FILTER P (TAKE k vs)) < j` by
    metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_strict,LESS_TRANS] >>
  `j-1 < LENGTH (FILTER P vs) /\ f (j-1) < k` by (Cases_on `j` >> fs[] >> decide_tac) >>
  `j-1 < LENGTH (FILTER P (TAKE k vs))` by
    metis_tac[makeSsaOrderDecodeWindowTheory.make_ssa_filter_count_strict] >> decide_tac
QED

Triviality ae_visit_opcode:
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME j /\ ~ae_deleted f i /\
  DROP t.vs_inst_idx tb.bb_instructions =
    FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
      (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  j.inst_opcode = i.inst_opcode
Proof
  simp[ae_deleted_def] >> strip_tac >>
  `?xs. DROP s.vs_inst_idx bb.bb_instructions = i::xs` by
    (qexists_tac `DROP (SUC s.vs_inst_idx) bb.bb_instructions` >> fs[get_instruction_def] >> metis_tac[DROP_CONS_EL]) >>
  `?ys. DROP t.vs_inst_idx tb.bb_instructions = j::ys` by
    (qexists_tac `DROP (SUC t.vs_inst_idx) tb.bb_instructions` >> fs[get_instruction_def] >> metis_tac[DROP_CONS_EL]) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[assign_elim_inst_def,subst_operands_map_def]
QED

Triviality ae_visit_first:
  wf_function f /\ fn_entry_state f s /\
  vs = frame_visits [] (trace_function fuel X f s) /\ 0 < LENGTH vs /\
  EL 0 vs = (e,f,i,u) ==> block_entry_visit f u
Proof
  strip_tac >> drule_all le_frame_visits_execution >> disch_then (mp_tac o CONJUNCT1) >>
  `vs <> []` by (strip_tac >> fs[]) >> simp_tac bool_ss [] >>
  simp[enters_block_def,block_entry_visit_def] >> rpt strip_tac >> gvs[] >>
  drule eval_phis_preserves_current_bb >> simp[]
QED

val ae_frame_trace_align_term = ``
  !fuel p d C f s0 s t.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
    EVERY o2_label_positions_ok (fn_insts f) /\
    state_equiv (FDOM (assign_elim_copy f)) s t /\
    (!i z. enters_block f s z /\ active_inst f i z ==> frame_reach C f s0 i z) ==>
    LIST_REL (\(e',g,j,tv) (e,h,i,sv).
      h = f /\ g = assign_elim_function f /\
      frame_reach C f s0 i sv /\
      state_equiv (FDOM (assign_elim_copy f)) sv (tv with vs_inst_idx := sv.vs_inst_idx) /\
      ?bb tb.
        lookup_block sv.vs_current_bb f.fn_blocks = SOME bb /\
        lookup_block tv.vs_current_bb g.fn_blocks = SOME tb /\
        get_instruction bb sv.vs_inst_idx = SOME i /\
        get_instruction tb tv.vs_inst_idx = SOME j /\
        DROP tv.vs_inst_idx tb.bb_instructions =
          FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
            (DROP sv.vs_inst_idx bb.bb_instructions)))
      (frame_visits p (trace_blocks p d fuel C (assign_elim_function f) t))
      (FILTER (\(e,h,i,sv). ~ae_deleted f i) (frame_visits p (trace_blocks p d fuel C f s)))
``

val ae_fold_root_sim_term = ``
  !fuel X f s f'.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s /\
    EVERY o2_label_positions_ok (fn_insts f) /\ f' = assign_elim_function f ==>
    ?m. dyn_visit_sim_roots (dyn_kept (set (fn_ir_vars f'))) empty_roots empty_roots (K F) m
      (frame_visits [] (trace_function fuel X f s))
      (frame_visits [] (trace_function fuel X f' s))
``

Theorem ae_fold_root_sim_from_alignment[local]:
  ^ae_frame_trace_align_term ==> ^ae_fold_root_sim_term
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  `fn_entry_state (assign_elim_function f) s` by fs[fn_entry_state_def,pin_entry_label] >>
  `wf_function (assign_elim_function f)` by metis_tac[ae_fold_target_wf] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X f s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel X (assign_elim_function f) s)` >>
  `vs = frame_visits [] (trace_blocks [] 0 fuel X f s) /\
   ws = frame_visits [] (trace_blocks [] 0 fuel X (assign_elim_function f) s)` by
    fs[Abbr `vs`,Abbr `ws`,dftGasFromListTraceDefsTheory.trace_function_def,fn_entry_state_def,pin_entry_label] >>
  first_x_assum (qspecl_then [`fuel`,`[]`,`0`,`X`,`f`,`s`,`s`,`s`] mp_tac) >>
  impl_tac >- simp[frame_reach_rules,state_equiv_refl] >>
  qabbrev_tac `P = \(e,h,i,u):list_visit. ~ae_deleted f i` >>
  `(\(e,h,i,u):list_visit. ~ae_deleted f i) = P` by simp[Abbr `P`] >>
  qpat_assum `ws = frame_visits [] (trace_blocks _ _ _ _ _ _)`
    (fn w => qpat_assum `vs = frame_visits [] (trace_blocks _ _ _ _ _ _)`
      (fn v => pop_assum (fn th => PURE_REWRITE_TAC [GSYM w,GSYM v,th,LIST_REL_EL_EQN]))) >> strip_tac >>
  mp_tac (Q.ISPECL [`vs:list_visit list`,`P:list_visit -> bool`] ae_fold_filter) >> strip_tac >>
  qexists_tac `m` >>
  `!j. j < LENGTH ws ==>
   ?et e i tj u t bb tb.
     EL j ws = (et,assign_elim_function f,tj,t) /\ EL (m j) vs = (e,f,i,u) /\
     ~ae_deleted f i /\ t.vs_current_bb = u.vs_current_bb /\ t.vs_prev_bb = u.vs_prev_bb /\
     tj.inst_opcode = i.inst_opcode /\ frame_reach X f s i u /\
     state_equiv (FDOM (assign_elim_copy f)) u (t with vs_inst_idx := u.vs_inst_idx) /\
     lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
     lookup_block u.vs_current_bb (assign_elim_function f).fn_blocks = SOME tb /\
     get_instruction bb u.vs_inst_idx = SOME i /\ get_instruction tb t.vs_inst_idx = SOME tj /\
     DROP t.vs_inst_idx tb.bb_instructions =
       FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f)) (DROP u.vs_inst_idx bb.bb_instructions))` by
    (rpt strip_tac >> qpat_x_assum `!n. n < LENGTH ws ==> _` (qspec_then `j` mp_tac) >>
     qpat_x_assum `!j. _ ==> m j < _ /\ _` (qspec_then `j` mp_tac) >>
     `j < LENGTH (FILTER P vs)` by decide_tac >>
     qabbrev_tac `v = EL (m j) vs` >> qabbrev_tac `w = EL j ws` >>
     PairCases_on `v` >> PairCases_on `w` >>
     simp_tac (srw_ss()) [Abbr `P`,state_equiv_def] >> rpt strip_tac >>
     gvs[] >> metis_tac[ae_visit_opcode]) >>
  simp_tac (srw_ss()) [dyn_visit_sim_roots_def] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[LESS_OR_EQ]
  >- metis_tac[]
  >- (rpt strip_tac >>
      qpat_x_assum `!j. _ ==> ?et e i tj u t bb tb. _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      `ssa_weak f /\ m j < LENGTH vs` by metis_tac[venomWeakSsaDefsTheory.wf_ssa_ssa_weak] >>
      qpat_assum `EL j ws = _` (fn w => qpat_assum `EL (m j) vs = _` (fn v => PURE_REWRITE_TAC [w,v])) >>
      `~is_forwardable_assign (phi_used_vars f) i` by fs[ae_deleted_def] >>
      irule ae_visit_pair_shift >> asm_simp_tac bool_ss [optionTheory.SOME_11] >> rpt conj_tac
      >| [ALL_TAC, ALL_TAC, qexistsl_tac [`X`,`s`] >> simp[]] >>
      rpt strip_tac >>
      qspecl_then [`f`,`s`,`x`,`m j`,`vs`,`e`,`i`,`u`,`[]`,`0`,`fuel`,`X`] mp_tac dyn_copy_chain_root_agree >>
      simp_tac bool_ss [] >> gvs[GSYM o2AssignElimPtrTheory.pin_subst_resolve,subst_op_map_def,op_root_def,roots_at_def] >>
      (ALL_TAC >- (Cases_on `c` >> gvs[]))) >>
  `!j. j < LENGTH ws ==> visit_gap_ok (dyn_kept (set (fn_ir_vars (assign_elim_function f))))
      [] (EL j ws) (TAKE (m j - (if j=0 then 0 else SUC (m (j-1))))
        (DROP (if j=0 then 0 else SUC (m (j-1))) vs)) (EL (m j) vs)` by
    (rpt strip_tac >> qabbrev_tac `a = if j=0 then 0 else SUC (m (j-1))` >>
     `j < LENGTH (FILTER P vs)` by decide_tac >>
     `m j < LENGTH vs` by
       (qpat_assum `!j. _ ==> m j < _ /\ _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> first_assum ACCEPT_TAC) >>
     `a <= m j` by
       (Cases_on `j = 0` >- simp[Abbr `a`] >>
        `j-1 < j` by decide_tac >>
        qpat_assum `!i j. i < j /\ _ ==> m i < m j` (qspecl_then [`j-1`,`j`] mp_tac) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >> fs[Abbr `a`] >> decide_tac) >>
     `?ea ia sa. EL a vs = (ea,f,ia,sa)` by metis_tac[le_frame_visits_insts,EL_MEM,LESS_EQ_LESS_TRANS,pairTheory.PAIR] >>
     `vs = frame_visits [] (trace_function fuel X f s) /\
      ws = frame_visits [] (trace_function fuel X (assign_elim_function f) s)` by
       simp[Abbr `vs`,Abbr `ws`] >>
     qpat_assum `!j. _ ==> ?et e i tj u t bb tb. _` (qspec_then `j` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `block_entry_visit (assign_elim_function f) t <=> block_entry_visit f sa` by
       (Cases_on `j = 0`
        >- (`a = 0` by simp[Abbr `a`] >> `0 < LENGTH vs /\ 0 < LENGTH ws` by decide_tac >>
            metis_tac[ae_visit_first]) >>
        `j-1 < LENGTH ws /\ SUC (j-1) = j` by decide_tac >>
        `a = SUC (m (j-1)) /\ a < LENGTH vs` by (conj_tac >- simp[Abbr `a`] >> decide_tac) >>
        qpat_assum `!j. _ ==> ?et e i tj u t bb tb. _` (qspec_then `j-1` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qx_choosel_then [`ep`,`es`,`ip`,`jp`,`up`,`tp`,`bp`,`bt`] strip_assume_tac) >>
        `SUC (m (j-1)) < LENGTH vs /\ EL (SUC (m (j-1))) vs = (ea,f,ia,sa)` by
          metis_tac[] >>
        `SUC (j-1) < LENGTH ws /\ EL (SUC (j-1)) ws = (et,assign_elim_function f,tj,t)` by
          metis_tac[] >>
        mp_tac (Q.SPECL [`f`,`vs`,`s`,`m (j-1)`,`es`,`ea`,`ip`,`ia`,`up`,`sa`]
          (Q.GENL [`f`,`vs`,`s0`,`k`,`e`,`e'`,`i`,`j`,`s`,`t`] ae_gap_next)) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then (assume_tac o CONJUNCT1) >>
        mp_tac (Q.SPECL [`assign_elim_function f`,`ws`,`s`,`j-1`,`ep`,`et`,`jp`,`tj`,`tp`,`t`]
          (Q.GENL [`f`,`vs`,`s0`,`k`,`e`,`e'`,`i`,`j`,`s`,`t`] ae_gap_next)) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then (assume_tac o CONJUNCT1) >> simp[]) >>
     qpat_assum `EL j ws = _` (fn w => qpat_assum `EL (m j) vs = _` (fn v => PURE_REWRITE_TAC [w,v])) >>
     irule ae_gap_roots >> rpt (FIRST [CONJ_TAC, first_assum ACCEPT_TAC])
     >- (rpt strip_tac >> qpat_assum `!j k. _ ==> ~P (EL k vs)`
           (qspecl_then [`j`,`k`] mp_tac) >>
         impl_tac >- (qpat_assum `Abbrev (a = _)` (fn th => PURE_REWRITE_TAC
           [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         qabbrev_tac `w = EL k vs` >> PairCases_on `w` >>
         simp_tac (srw_ss()) [Abbr `P`]) >>
     metis_tac[])
  >- (rpt strip_tac >> `j = 0` by
        (qpat_assum `!k. ~(k < j)` (qspec_then `0` mp_tac) >> decide_tac) >>
      qpat_assum `!j. _ ==> visit_gap_ok _ _ _ _ _` (qspec_then `j` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> fs[]) >>
  rpt strip_tac >> `j = SUC i` by
    (qpat_assum `!k. ~(i < k) \/ ~(k < j)` (qspec_then `SUC i` mp_tac) >> decide_tac) >>
  qpat_assum `!j. _ ==> visit_gap_ok _ _ _ _ _` (qspec_then `j` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> fs[]
QED

Theorem ae_frame_trace_align:
  ^ae_frame_trace_align_term
Proof
  Induct >- simp[dftGasFromListTraceDefsTheory.trace_blocks_zero,frame_visits_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  `lookup_block t.vs_current_bb f.fn_blocks = lookup_block s.vs_current_bb f.fn_blocks` by simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[frame_visits_def,assignElimFunctionTheory.assign_elim_pin_lookup]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >| [ALL_TAC,
      `bb_well_formed bb` by metis_tac[lookup_block_MEM,wf_function_bb_well_formed] >>
      drule passTransformProofsTheory.ao_main_block_nonphi_suffix >> strip_tac >>
      `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==>
         x NOTIN FDOM (assign_elim_copy f)) bb.bb_instructions` by
        (simp[EVERY_MEM] >> metis_tac[lookup_block_MEM,assign_elim_phi_operand_kept]) >>
      qspecl_then [`t`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
      >- metis_tac[eval_phis_state_equiv,state_equiv_sym,exec_result_distinct] >>
      PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[assignElimFunctionTheory.assign_elim_pin_lookup,assignElimFunctionTheory.pin_phi_prefix,
        frame_visits_def]] >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  mp_tac (Q.INST [`d` |-> `SUC d`, `d'` |-> `SUC d`] ae_entered_block_visits) >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[lookup_block_MEM,unitLabelMapIdentityTheory.fn_insts_MEM]) >>
  disch_then (qx_choosel_then [`tb`,`v`] strip_assume_tac) >>
  PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[o2FmpHandoffDynTraceTheory.fmp_dyn_frame_visits_append,FILTER_APPEND_DISTRIB] >>
  `run_block_non_phis fuel C bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
      run_block fuel C bb s /\
   run_block_non_phis fuel C tb (v with vs_inst_idx := phi_prefix_length tb.bb_instructions) =
      run_block fuel C tb t` by simp[run_block_def] >>
  simp[] >> irule LIST_REL_APPEND_suff >> conj_tac
  >- (irule LIST_REL_mono >> qpat_assum `LIST_REL _ _ _` (EXISTS_TAC o rand o rator o rator o concl) >>
      conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
      rpt gen_tac >> PairCases_on `x` >> PairCases_on `y` >>
      simp[state_equiv_def] >> strip_tac >> conj_tac >- metis_tac[] >>
      `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
      qexistsl_tac [`bb`,`tb`] >> fs[]) >>
  Cases_on `run_block fuel C bb s` >> Cases_on `run_block fuel C tb t` >>
  fs[lift_result_def,frame_visits_def] >>
  rename1 `run_block fuel C bb s = OK w` >>
  rename1 `run_block fuel C tb t = OK z` >>
  `w.vs_inst_idx = 0 /\ z.vs_inst_idx = 0 /\ ~w.vs_halted /\ ~z.vs_halted` by
    metis_tac[run_block_OK_inst_idx_0,run_block_OK_not_halted] >>
  `state_equiv (FDOM (assign_elim_copy f)) w z` by fs[state_equiv_def] >>
  simp[] >> PURE_REWRITE_TAC [GSYM frame_visits_def] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem ae_fold_root_sim[local]:
  ^ae_fold_root_sim_term
Proof
  ACCEPT_TAC (MATCH_MP ae_fold_root_sim_from_alignment ae_frame_trace_align)
QED

Theorem ae_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AssignElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >>
  `f' = assign_elim_function f` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
       venomPassDispatcherTheory.fn_pass_output_def] >>
  `wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o2PassContractTheory.o1_fn_shape_at_def,fn_shape_ok_at_def,inst_shape_ok_at_def,EVERY_MEM] >>
  match_mp_tac (Q.INST [`V` |-> `dyn_kept (set (fn_ir_vars f'))`,`X` |-> `X`,
    `f` |-> `f`,`s` |-> `s`] dyn_sep_guard_transport) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >> gen_tac >>
  `frame_visits [] (trace_function fuel' X f' s) =
    frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qspecl_then [`fuel'`,`X`,`f`,`s`,`f'`] mp_tac ae_fold_root_sim >>
  impl_tac >- simp[] >> strip_tac >> qexistsl_tac [`fuel'`,`K F`,`m`] >> simp[]
QED

Overload af_operand_link[local] = ``\dfg a b.
  ?v i. a = Var v /\ LENGTH (dfg_get_uses dfg v) <= 1 /\
    dfg_get_def dfg v = SOME i /\
    ((i.inst_opcode = ASSIGN /\ i.inst_operands = [b]) \/
     (i.inst_opcode = ADD /\ ?lit. af_extract_val_lit i = SOME (b,lit)))``

Overload af_source_link[local] = ``\f a b.
  ?v i. a = Var v /\ LENGTH (dfg_get_uses (dfg_build_function f) v) <= 1 /\
    dfg_get_def (dfg_build_function f) v = SOME i /\
    ((i.inst_opcode = ASSIGN /\ i.inst_operands = [b]) \/
     (i.inst_opcode = ADD /\ ?lit. af_extract_val_lit i = SOME (b,lit)) \/
     (i.inst_opcode = SUB /\ ?lit. af_extract_sub_val_lit i = SOME (b,lit)))``

Triviality af_root_writer:
  fn_inst_wf f /\ af_source_link f (Var x) b ==>
  ?c. dfg_get_def (dfg_build_function f) x = SOME c /\ MEM c (fn_insts f) /\
      c.inst_outputs = [x] /\ MEM b c.inst_operands /\ c.inst_opcode <> PHI /\
      (!E:(string,num # num) fmap. gen_derived_root E c = op_root E b) /\
      (!u. dyn_alloc_site c u = NONE)
Proof
  strip_tac >> gvs[] >> rename1 `dfg_get_def (dfg_build_function f) x = SOME i` >>
  `MEM x i.inst_outputs /\ MEM i (fn_insts f)` by metis_tac[dfg_build_function_correct] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `i.inst_outputs = [x]` by (Cases_on `i.inst_outputs` >> gvs[inst_wf_def,LENGTH_NIL]) >>
  simp[dyn_alloc_site_def,gen_derived_root_def] >>
  gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs(),is_lit_op_def] >>
  Cases_on `lit` >> gvs[is_lit_op_def,op_root_def] >>
  gen_tac >> Cases_on `op_root E b` >> fs[op_root_def]
QED

Triviality af_root_hop:
  wf_function f /\ ssa_weak f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  af_source_link f (Var x) (Var y) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\
  (MEM (Var x) i.inst_operands \/
    ?bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
         def_available_at f bb (SOME i) x) /\
  vs = frame_visits p (trace_blocks p d n C f s0) ==>
  FLOOKUP (roots_at vs k).re_vars x = FLOOKUP (roots_at vs k).re_vars y
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >> drule_all af_root_writer >> strip_tac >>
  match_mp_tac (Q.INST [`C` |-> `C`, `c` |-> `c`, `d` |-> `d`, `n` |-> `n`,
    `p` |-> `p`, `s0` |-> `s0`, `e` |-> `e`, `i` |-> `i`, `s` |-> `s`]
    dyn_root_writer_link) >> simp[] >> metis_tac[]
QED

Triviality af_effective_base_path:
  !dfg seen curr target. RTC (af_operand_link dfg) curr (af_effective_base dfg seen curr target)
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [af_effective_base_def] >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> Cases_on `curr` >> gvs[] >>
  rename1 `Var v <> target` >>
  Cases_on `1 < LENGTH (dfg_get_uses dfg v)` >> gvs[] >>
  Cases_on `dfg_get_def dfg v` >> gvs[] >>
  rename1 `dfg_get_def dfg v = SOME i` >>
  Cases_on `i.inst_id IN seen` >> gvs[] >>
  Cases_on `i.inst_opcode = ASSIGN` >> gvs[]
  >- (Cases_on `i.inst_operands` >> gvs[] >>
      rename1 `i.inst_operands = op::tail` >> Cases_on `tail` >> gvs[] >>
      irule (cj 2 RTC_RULES) >> metis_tac[NOT_LESS]) >>
  Cases_on `i.inst_opcode = ADD` >> gvs[] >>
  Cases_on `af_extract_val_lit i` >> gvs[] >>
  rename1 `af_extract_val_lit i = SOME pair` >> PairCases_on `pair` >> gvs[] >>
  irule (cj 2 RTC_RULES) >> metis_tac[NOT_LESS]
QED

Triviality af_effective_base_var:
  af_effective_base dfg seen curr target = Var y ==>
  ?x. curr = Var x /\ RTC (af_operand_link dfg) (Var x) (Var y)
Proof
  strip_tac >> mp_tac (Q.SPECL [`dfg`,`seen`,`curr`,`target`] af_effective_base_path) >>
  rw[Once RTC_CASES1] >> irule (cj 2 RTC_RULES) >> metis_tac[]
QED

Triviality af_rewrite_operand_path:
  af_rewrite_inst dfg info i = SOME j /\ MEM (Var y) j.inst_operands ==>
  ?x. MEM (Var x) i.inst_operands /\ RTC (af_operand_link dfg) (Var x) (Var y)
Proof
  simp[af_rewrite_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `i.inst_outputs` >> simp[] >> rename1 `i.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[] >> Cases_on `ALOOKUP info out` >> simp[] >>
  rename1 `ALOOKUP info out = SOME vi` >> Cases_on `vi` >> simp[vi_base_def,vi_offset_def] >>
  rename1 `ALOOKUP info out = SOME (VarInfo bopt off)` >> Cases_on `bopt` >> simp[] >>
  rename1 `ALOOKUP info out = SOME (VarInfo (SOME bop) off)` >>
  Cases_on `bop` >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule af_effective_base_var >> strip_tac >>
  rename1 `imm_base = Var x` >> (qexists_tac `x` >> conj_tac
  >- (gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs()]) >> gs[])
QED

Triviality af_extracted_var:
  (af_extract_val_lit i = SOME (opnd,literal) \/
   af_extract_sub_val_lit i = SOME (opnd,literal)) /\
  MEM (Var x) i.inst_operands ==> opnd = Var x
Proof
  strip_tac >> gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs(),is_lit_op_def] >>
  Cases_on `literal` >> gvs[is_lit_op_def]
QED

Triviality af_rewrite_operand_image:
  af_rewrite_inst dfg info i = SOME j /\ MEM (Var x) i.inst_operands ==>
  ?opnd. MEM opnd j.inst_operands /\ RTC (af_operand_link dfg) (Var x) opnd
Proof
  simp[af_rewrite_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `i.inst_outputs` >> simp[] >> rename1 `i.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[] >> Cases_on `ALOOKUP info out` >> simp[] >>
  rename1 `ALOOKUP info out = SOME vi` >> Cases_on `vi` >> simp[vi_base_def,vi_offset_def] >>
  rename1 `ALOOKUP info out = SOME (VarInfo bopt off)` >> Cases_on `bopt` >> simp[] >>
  rename1 `ALOOKUP info out = SOME (VarInfo (SOME bop) off)` >>
  Cases_on `bop` >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  `imm_base = Var x` by metis_tac[af_extracted_var] >>
  metis_tac[af_effective_base_path]
QED

Theorem af_transform_operand_image[local]:
  MEM (Var x) i.inst_operands ==>
  ?opnd. MEM opnd (af_transform_inst dfg info i).inst_operands /\
         RTC (af_operand_link dfg) (Var x) opnd
Proof
  `MEM (Var x) i.inst_operands ==>
    ?opnd. MEM opnd i.inst_operands /\ RTC (af_operand_link dfg) (Var x) opnd`
    by (strip_tac >> qexists_tac `Var x` >> simp[]) >>
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg info i` >> simp[] >> metis_tac[af_rewrite_operand_image]
QED

Triviality af_effective_link_var:
  fn_inst_wf fn /\ af_source_link fn (Var x) (Var y) ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\
    pure_decode_opcode i.inst_opcode /\
    (!v. MEM (Var v) i.inst_operands <=> v = y) /\
    (!j1 j2. MEM j1 (fn_insts fn) /\ MEM j2 (fn_insts fn) /\
      MEM (Var x) j1.inst_operands /\ MEM (Var x) j2.inst_operands ==> j1 = j2)
Proof
  strip_tac >> gvs[] >> rename1 `LENGTH (dfg_get_uses (dfg_build_function fn) x) <= 1` >>
  `(!j1 j2. MEM j1 (fn_insts fn) /\ MEM j2 (fn_insts fn) /\
    MEM (Var x) j1.inst_operands /\ MEM (Var x) j2.inst_operands ==> j1 = j2)`
    by (rpt strip_tac >>
        `MEM j1 (dfg_get_uses (dfg_build_function fn) x) /\
         MEM j2 (dfg_get_uses (dfg_build_function fn) x)` by
          (conj_tac >> irule dfg_build_function_uses_complete >> simp[MEM_operand_vars_eq_Var]) >>
        Cases_on `dfg_get_uses (dfg_build_function fn) x` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  drule dfg_build_function_correct >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `i.inst_outputs = [x]`
    by (Cases_on `i.inst_outputs` >> gvs[inst_wf_def,LENGTH_NIL]) >>
  qexists_tac `i` >>
  gvs[pure_decode_opcode_def,operand_only_opcode_def,af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs(),is_lit_op_def] >> Cases_on `lit` >> gvs[is_lit_op_def]
QED

Triviality af_transform_operand_path:
  MEM (Var y) (af_transform_inst dfg info i).inst_operands ==>
  ?x. MEM (Var x) i.inst_operands /\ RTC (af_operand_link dfg) (Var x) (Var y)
Proof
  `MEM (Var y) i.inst_operands ==>
    ?x. MEM (Var x) i.inst_operands /\ RTC (af_operand_link dfg) (Var x) (Var y)`
    by (strip_tac >> qexists_tac `y` >> simp[]) >>
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg info i` >> simp[] >>
  metis_tac[af_rewrite_operand_path]
QED

Overload af_block[local] = ``\f bb.
  THE (lookup_block bb.bb_label (af_transform_function f).fn_blocks)``

Triviality af_lookup_block:
  lookup_block l (af_transform_function f).fn_blocks =
  OPTION_MAP (af_block f) (lookup_block l f.fn_blocks)
Proof
  mp_tac (Q.SPECL [`f.fn_blocks`, `(af_transform_function f).fn_blocks`,
    `\bb bb'. bb'.bb_label = bb.bb_label /\
        LIST_REL (af_inst_image f) bb.bb_instructions bb'.bb_instructions`, `l`]
    branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[af_transform_blocks] >> Cases_on `lookup_block l f.fn_blocks` >> simp[] >>
  metis_tac[lookup_block_label, optionTheory.THE_DEF]
QED

Theorem af_block_slots[local]:
  wf_function f /\ MEM b f.fn_blocks ==>
  (af_block f b).bb_label = b.bb_label /\
  LIST_REL (af_inst_image f) b.bb_instructions (af_block f b).bb_instructions
Proof
  strip_tac >>
  qspec_then `f` assume_tac af_transform_blocks >>
  drule_all_then (qx_choose_then `out` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP >>
  `lookup_block b.bb_label f.fn_blocks = SOME b` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  `lookup_block b.bb_label (af_transform_function f).fn_blocks = SOME out` by
    (irule MEM_lookup_block >>
     metis_tac[af_preserves_wf_function, wf_function_def, fn_labels_def]) >>
  simp[]
QED

Theorem af_transform_operand_source[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  p < LENGTH b.bb_instructions ==>
  (!y. MEM (Var y) (EL p (af_block f b).bb_instructions).inst_operands ==>
       ?x. MEM (Var x) (EL p b.bb_instructions).inst_operands /\
           RTC (af_source_link f) (Var x) (Var y)) /\
  (!x. MEM (Var x) (EL p b.bb_instructions).inst_operands ==>
       ?opnd. MEM opnd (EL p (af_block f b).bb_instructions).inst_operands /\
              RTC (af_source_link f) (Var x) opnd)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `out = af_transform_function f` >>
  qabbrev_tac `input_shape = \i a.
    (i.inst_opcode = ADD /\ ?l. af_extract_val_lit i = SOME (a,l)) \/
    (i.inst_opcode = SUB /\ ?l. af_extract_sub_val_lit i = SOME (a,l))` >>
  qabbrev_tac `output_shape = \j a.
    (j.inst_opcode = ASSIGN /\ j.inst_operands = [a]) \/
    (j.inst_opcode = ADD /\ ?l. j.inst_operands = [Lit l;a])` >>
  qabbrev_tac `source = \i j. j = i \/ ?a a'.
    input_shape i a /\ output_shape j a' /\ RTC (af_source_link f) a a'` >>
  `!i a a'. output_shape i a /\
     ((i.inst_opcode = ASSIGN /\ i.inst_operands = [a']) \/
      (i.inst_opcode = ADD /\ ?l. af_extract_val_lit i = SOME (a',l))) ==>
     a = a'` by
    (simp_tac (srw_ss()) [Abbr `output_shape`] >> rpt strip_tac >>
     gvs[af_extract_val_lit_def, is_lit_op_def, AllCaseEqs()]) >>
  `!dfg info i j. af_rewrite_inst dfg info i = SOME j ==>
    ?a a'. input_shape i a /\ output_shape j a' /\ RTC (af_operand_link dfg) a a'` by
    (simp_tac (srw_ss()) [af_rewrite_inst_def, LET_THM, AllCaseEqs(),
                          Abbr `input_shape`, Abbr `output_shape`] >>
     rpt strip_tac >> gvs[] >>
     metis_tac[af_effective_base_path]) >>
  `!i v. MEM i (fn_insts f) /\ MEM v i.inst_outputs ==>
     dfg_get_def (dfg_build_function f) v = SOME i` by
    (rpt gen_tac >> strip_tac >> drule_all dfg_build_function_defs_complete >>
     strip_tac >> drule dfg_build_function_correct >> strip_tac >>
     fs[wf_ssa_def, fn_insts_def] >> metis_tac[ssa_outputs_same_inst]) >>
  `!k t. k < LENGTH f.fn_blocks /\ t < LENGTH (EL k f.fn_blocks).bb_instructions ==>
    (EL t (EL k out.fn_blocks).bb_instructions).inst_outputs =
    (EL t (EL k f.fn_blocks).bb_instructions).inst_outputs` by
    (rpt strip_tac >>
     qspec_then `f` (qspecl_then [`k`,`t`] mp_tac o List.last o CONJUNCTS)
       af_transform_position >>
     impl_tac >- simp[] >>
     disch_then (qx_choose_then `cur` (map_every assume_tac o CONJUNCTS)) >>
     fs[Abbr `out`, af_transform_inst_outputs]) >>
  `!k t. k < LENGTH f.fn_blocks /\ t < LENGTH (EL k f.fn_blocks).bb_instructions ==>
    source (EL t (EL k f.fn_blocks).bb_instructions) (EL t (EL k out.fn_blocks).bb_instructions)` by
    (completeInduct_on `k` >> completeInduct_on `t` >> rpt strip_tac >>
     qspec_then `f` (qspecl_then [`k`,`t`] mp_tac o List.last o CONJUNCTS)
       af_transform_position >>
     impl_tac >- simp[] >>
     disch_then (qx_choose_then `cur` (map_every assume_tac o CONJUNCTS)) >>
     qabbrev_tac `old = EL t (EL k f.fn_blocks).bb_instructions` >>
     qabbrev_tac `new = EL t (EL k out.fn_blocks).bb_instructions` >>
     `new = af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info f) old`
       by fs[Abbr `old`, Abbr `new`, Abbr `out`] >>
     Cases_on `new = old` >- simp[Abbr `source`] >>
     `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) old = SOME new` by
       (qpat_x_assum `new = af_transform_inst _ _ old` mp_tac >>
        simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
        Cases_on `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) old` >>
        fs[]) >>
     `!a a'. af_operand_link (dfg_build_function cur) a a' ==>
        RTC (af_source_link f) a a'` by
       (rpt gen_tac >> disch_then (strip_assume_tac o BETA_RULE) >>
        qpat_x_assum `a = Var _` SUBST_ALL_TAC >>
        rename1 `dfg_get_def (dfg_build_function cur) v = SOME prod` >>
        `LENGTH (dfg_get_uses (dfg_build_function f) v) <= 1` by metis_tac[NOT_LESS] >>
        drule dfg_build_function_correct >> strip_tac >>
        `?c d. c < LENGTH cur.fn_blocks /\ d < LENGTH (EL c cur.fn_blocks).bb_instructions /\
               prod = EL d (EL c cur.fn_blocks).bb_instructions` by
          metis_tac[fn_insts_mem_block, MEM_EL] >>
        `c < LENGTH f.fn_blocks /\ d < LENGTH (EL c f.fn_blocks).bb_instructions` by
          (qpat_x_assum `MAP _ cur.fn_blocks = MAP _ f.fn_blocks`
             (strip_assume_tac o REWRITE_RULE [MAP_EQ_LIST_REL, LIST_REL_EL_EQN, BETA_THM]) >>
           qpat_x_assum `!n. n < LENGTH cur.fn_blocks ==> _` (qspec_then `c` mp_tac) >> simp[]) >>
        qabbrev_tac `orig = EL d (EL c f.fn_blocks).bb_instructions` >>
        qpat_x_assum `!c d. _ ==> _ = if _ then _ else _` (qspecl_then [`c`,`d`] mp_tac) >>
        (impl_tac >- simp[]) >>
        disch_then assume_tac >>
        Cases_on `c < k \/ c = k /\ d < t` >>
        `source orig prod /\ orig.inst_outputs = prod.inst_outputs` by
          (fs[Abbr `orig`, Abbr `out`] >> metis_tac[markerTheory.Abbrev_def]) >>
        `MEM orig (fn_insts f)` by
          (simp[Abbr `orig`] >> metis_tac[MEM_fn_insts, EL_MEM]) >>
        `dfg_get_def (dfg_build_function f) v = SOME orig` by metis_tac[] >>
        (qpat_x_assum `source orig prod` mp_tac >> simp_tac std_ss [Abbr `source`] >>
        disch_then (DISJ_CASES_THEN2 ASSUME_TAC
          (qx_choose_then `first` (qx_choose_then `last`
            (map_every assume_tac o CONJUNCTS))))
        >- (irule RTC_SINGLE >> simp[] >> metis_tac[]) >>
        `last = a'` by
          (qpat_assum `!i a a'. output_shape i a /\ _ ==> a = a'`
             (qspecl_then [`prod`,`last`,`a'`] irule) >>
           metis_tac[]) >>
        `RTC (af_source_link f) (Var v) first` by
          (irule RTC_SINGLE >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
           qexistsl_tac [`v`,`orig`] >> rpt conj_tac
           >| [REFL_TAC, first_assum ACCEPT_TAC, first_assum ACCEPT_TAC, ALL_TAC] >>
           disj2_tac >>
           qpat_x_assum `input_shape orig first` mp_tac >>
           simp_tac std_ss [Abbr `input_shape`]) >>
        qpat_x_assum `last = a'` SUBST_ALL_TAC >>
        irule RTC_TRANS >> qexists_tac `first` >>
        conj_tac >> first_assum ACCEPT_TAC)) >>
     `!a a'. RTC (af_operand_link (dfg_build_function cur)) a a' ==>
        RTC (af_source_link f) a a'` by
       (rpt strip_tac >>
        qsuff_tac `RTC (RTC (\u v. af_source_link f u v)) a a'`
        >- simp[RTC_RTC] >>
        irule RTC_MONOTONE >>
        qexists_tac `af_operand_link (dfg_build_function cur)` >>
        CONV_TAC (DEPTH_CONV BETA_CONV) >>
        conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
     qpat_assum `!dfg info i j. af_rewrite_inst dfg info i = SOME j ==> _`
       drule >> strip_tac >>
     simp_tac std_ss [Abbr `source`] >> disj2_tac >>
     metis_tac[]) >>
  drule_all af_block_slots >> strip_tac >>
  `?k. k < LENGTH f.fn_blocks /\ EL k f.fn_blocks = b` by metis_tac[MEM_EL] >>
  `EL k out.fn_blocks = af_block f b` by
    (qspec_then `f` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) af_transform_blocks >>
     `k < LENGTH out.fn_blocks` by fs[Abbr `out`] >>
     irule same_label_same_block >> conj_tac
     >- (qpat_x_assum `!n. n < LENGTH f.fn_blocks ==> _` (qspec_then `k` mp_tac) >>
         fs[Abbr `out`]) >>
     qexists_tac `out` >>
     simp[EL_MEM, Abbr `out`, af_preserves_wf_function] >>
     `lookup_block b.bb_label f.fn_blocks = SOME b` by
        metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
     irule lookup_block_MEM >> qexists_tac `b.bb_label` >>
     ONCE_REWRITE_TAC [af_lookup_block] >>
     qpat_assum `lookup_block b.bb_label f.fn_blocks = SOME b`
       (fn th => simp_tac (srw_ss()) [th])) >>
  qabbrev_tac `i = EL p b.bb_instructions` >>
  qabbrev_tac `j = EL p (THE (lookup_block b.bb_label out.fn_blocks)).bb_instructions` >>
  `source i j` by
    (qpat_x_assum `!k t. _ ==> source _ _` (qspecl_then [`k`,`p`] mp_tac) >>
     simp[Abbr `i`, Abbr `j`, Abbr `out`]) >>
  qpat_x_assum `source i j` mp_tac >> simp_tac std_ss [Abbr `source`] >>
  disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC
    (qx_choose_then `first` (qx_choose_then `last`
      (map_every assume_tac o CONJUNCTS))))
  >- (conj_tac >> rpt strip_tac
      >- (qexists_tac `y` >> simp[]) >>
      qexists_tac `Var x` >> simp[]) >>
  `MEM first i.inst_operands /\
   (!x. MEM (Var x) i.inst_operands ==> first = Var x)` by
    (qpat_x_assum `input_shape i first` mp_tac >>
     simp_tac (srw_ss()) [Abbr `input_shape`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     strip_tac >>
     (conj_tac
      >- gvs[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
      metis_tac[af_extracted_var])) >>
  `MEM last j.inst_operands /\
   (!y. MEM (Var y) j.inst_operands ==> last = Var y)` by
    (qpat_x_assum `output_shape j last` mp_tac >>
     simp_tac (srw_ss()) [Abbr `output_shape`] >>
     rpt strip_tac >> gvs[]) >>
  conj_tac >> rpt strip_tac
  >- (`last = Var y` by metis_tac[] >>
      `?x. first = Var x` by
        (qpat_x_assum `RTC (af_source_link f) first last` mp_tac >>
         ONCE_REWRITE_TAC [RTC_CASES1] >>
         simp_tac (srw_ss()) [ASSUME ``last = Var y``, PULL_EXISTS] >>
         metis_tac[]) >>
      qexists_tac `x` >> fs[]) >>
  `first = Var x` by metis_tac[] >>
  qexists_tac `last` >> fs[]
QED

Overload af_read_cone[local] = ``\xs k p.
  ?j. j <= k /\ (j = k \/ (EL j xs).inst_opcode = ASSERT) /\
    RTC (pure_dda_step xs) j p``

Triviality af_window_hop_source:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m /\
  ((k < p /\ p <= m) \/ (p < k /\ anchored_before b.bb_instructions k p x)) /\
  ~af_read_cone b.bb_instructions k p /\
  MEM (Var x) (EL p b.bb_instructions).inst_operands /\
  af_source_link f (Var x) (Var y) ==>
  ?d. d < p /\ ~af_read_cone b.bb_instructions k d /\
      MEM (Var y) (EL d b.bb_instructions).inst_operands /\
      ((k < d /\ d <= m) \/ (d < k /\ anchored_before b.bb_instructions k d y))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac af_effective_link_var >>
  qpat_assum `read_window_anchored _ _ _` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `p < LENGTH b.bb_instructions` by (qpat_x_assum `(_ /\ _) \/ (_ /\ _)` mp_tac >> rpt strip_tac >> decide_tac) >>
  `!u. u < LENGTH b.bb_instructions /\ MEM (Var x) (EL u b.bb_instructions).inst_operands ==> p = u`
    by (rpt strip_tac >>
        `EL p b.bb_instructions = EL u b.bb_instructions` by metis_tac[MEM_fn_insts,EL_MEM] >>
        metis_tac[inst_ids_el_eq,wf_function_def]) >>
  `!j u. u <= j /\ j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
       RTC (pure_dda_step b.bb_instructions) j u ==>
       ~MEM (Var x) (EL u b.bb_instructions).inst_operands`
    by (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
        `u < LENGTH b.bb_instructions` by decide_tac >>
        `p = u` by metis_tac[] >>
        qpat_x_assum `~af_read_cone _ _ p` mp_tac >>
        simp[] >> qexists_tac `j` >> simp[]) >>
  `?d. d < p /\ MEM x (EL d b.bb_instructions).inst_outputs /\
       (k <= d \/ (d < k /\ !v. MEM (Var v) (EL d b.bb_instructions).inst_operands ==>
                               anchored_before b.bb_instructions k d v))`
    by (`(?d. k <= d /\ d < p /\ MEM x (EL d b.bb_instructions).inst_outputs) \/
         anchored_before b.bb_instructions k p x` by metis_tac[]
        >- (qexists_tac `d` >> simp[]) >>
        qpat_x_assum `anchored_before _ _ _ _`
          (strip_assume_tac o ONCE_REWRITE_RULE [anchored_before_cases])
        >| [qsuff_tac `F` >- simp[] >> metis_tac[],
            qsuff_tac `F` >- simp[] >> metis_tac[],
            qexists_tac `d` >> fs[MIN_DEF,AllCaseEqs()] >> decide_tac]) >>
  `d < LENGTH b.bb_instructions` by decide_tac >>
  `EL d b.bb_instructions = i`
    by (fs[wf_ssa_def] >>
        metis_tac[fn_insts_mem_block,ssa_unique_output_block,EL_MEM,MEM]) >>
  `i.inst_opcode <> ASSERT`
    by (strip_tac >> qpat_x_assum `pure_decode_opcode i.inst_opcode` mp_tac >>
        simp[pure_decode_opcode_def,operand_only_opcode_def]) >>
  `d <> k`
    by (strip_tac >> `MEM i.inst_opcode [MLOAD;ILOAD;SHA3]` by metis_tac[] >>
        pop_assum mp_tac >> qpat_x_assum `pure_decode_opcode i.inst_opcode` mp_tac >>
        simp[pure_decode_opcode_def,operand_only_opcode_def] >> rpt strip_tac >> fs[]) >>
  `(EL d b.bb_instructions).inst_outputs = [x]` by metis_tac[] >>
  `~af_read_cone b.bb_instructions k d`
    by (disch_then (qx_choose_then `j` (map_every assume_tac o CONJUNCTS)) >>
        qpat_x_assum `RTC (pure_dda_step _) j d`
          (strip_assume_tac o ONCE_REWRITE_RULE [RTC_CASES2])
        >- gvs[] >>
        qpat_x_assum `pure_dda_step _ _ _`
          (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
        `v = x` by (qpat_x_assum `MEM v (EL d b.bb_instructions).inst_outputs` mp_tac >>
                     qpat_assum `(EL d b.bb_instructions).inst_outputs = [x]`
                       (fn th => simp_tac bool_ss [th,MEM])) >>
        `p = u` by metis_tac[] >>
        qpat_x_assum `~af_read_cone _ _ p` (mp_tac o BETA_RULE) >>
        simp[] >> qexists_tac `j` >> fs[]) >>
  `p <= m` by (qpat_x_assum `(_ /\ _) \/ (_ /\ _)` strip_assume_tac >> decide_tac) >>
  qexists_tac `d` >> fs[LESS_OR_EQ] >>
  (disj1_tac >> decide_tac)
QED

Overload af_source_window_operand[local] = ``\xs k m p v.
  MEM (Var v) (EL p xs).inst_operands /\
  ((k < p /\ p <= m) \/ (p < k /\ anchored_before xs k p v)) /\
  ~af_read_cone xs k p``

Triviality af_window_chain_source:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m ==>
  !a c. RTC (af_source_link f) a c ==>
    !p x y. a = Var x /\ c = Var y /\ af_source_window_operand b.bb_instructions k m p x ==>
      ?q. q <= p /\ af_source_window_operand b.bb_instructions k m q y
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (rpt strip_tac >> qexists_tac `p` >> gvs[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `_ = Var y` SUBST_ALL_TAC >>
  `?v. a' = Var v` by (qpat_assum `af_source_link _ _ (Var y)` (mp_tac o BETA_RULE) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `a' = Var v` SUBST_ALL_TAC >>
  first_x_assum (qspecl_then [`p`,`x`,`v`] mp_tac) >> impl_tac >- fs[] >>
  disch_then (qx_choose_then `q` (map_every assume_tac o CONJUNCTS o BETA_RULE)) >>
  drule_all af_window_hop_source >>
  disch_then (qx_choose_then `d` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `d` >> fs[] >> decide_tac
QED

Triviality af_decode_inst_shape:
  (pure_decode_opcode i.inst_opcode ==>
   pure_decode_opcode (af_transform_inst dfg info i).inst_opcode) /\
  (~MEM i.inst_opcode [ADD;SUB] ==> af_transform_inst dfg info i = i)
Proof
  simp[af_transform_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg info i` >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> fs[pure_decode_opcode_def,operand_only_opcode_def]
QED

Theorem af_window_operand_order[local]:
  wf_function f /\ wf_ssa f /\ MEM b f.fn_blocks /\
  p < LENGTH b.bb_instructions /\ d < LENGTH b.bb_instructions /\
  (EL p b.bb_instructions).inst_opcode <> PHI /\
  MEM v (EL d b.bb_instructions).inst_outputs /\
  MEM (Var v) (EL p (af_block f b).bb_instructions).inst_operands ==>
  d < p
Proof
  strip_tac >> qabbrev_tac `i = EL p b.bb_instructions` >>
  `MEM i b.bb_instructions` by simp[Abbr `i`,EL_MEM] >>
  `def_available_at f b (SOME i) v`
    by (`?c. c < LENGTH f.fn_blocks /\ EL c f.fn_blocks = b` by metis_tac[MEM_EL] >>
        qspec_then `f` (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
          af_transform_blocks >>
        `c < LENGTH (af_transform_function f).fn_blocks` by decide_tac >>
        `(EL c (af_transform_function f).fn_blocks).bb_label = b.bb_label /\
          LENGTH (EL c (af_transform_function f).fn_blocks).bb_instructions =
          LENGTH b.bb_instructions` by
          (qpat_x_assum `!n. n < LENGTH f.fn_blocks ==> _` (qspec_then `c` mp_tac) >> simp[]) >>
        `lookup_block b.bb_label (af_transform_function f).fn_blocks =
          SOME (EL c (af_transform_function f).fn_blocks)` by
          (irule MEM_lookup_block >>
           metis_tac[af_preserves_wf_function, wf_function_def, fn_labels_def, EL_MEM]) >>
        qpat_x_assum `MEM (Var v) (EL p (af_block f b).bb_instructions).inst_operands`
          (assume_tac o SIMP_RULE (srw_ss())
             [ASSUME ``lookup_block b.bb_label (af_transform_function f).fn_blocks =
                       SOME (EL c (af_transform_function f).fn_blocks)``]) >>
        qspecl_then [`f`,`c`,`p`,`v`] mp_tac
          affineFoldingWfSsaTheory.af_transform_operands_available >>
        simp[Abbr `i`]) >>
  qpat_x_assum `def_available_at _ _ _ _` (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
  `def_bb = b /\ def_inst = EL d b.bb_instructions`
    by metis_tac[ssa_unique_output_block,wf_ssa_def,EL_MEM] >>
  gvs[Abbr `i`] >>
  rename1 `EL prior b.bb_instructions = EL d b.bb_instructions` >>
  `prior < LENGTH b.bb_instructions` by decide_tac >>
  `d = prior /\ p = j` by metis_tac[inst_ids_el_eq,wf_function_def] >> simp[]
QED

Triviality af_block_output_index:
  wf_function f /\ wf_ssa f /\ MEM b f.fn_blocks /\
  d < LENGTH b.bb_instructions /\ q < LENGTH b.bb_instructions /\
  MEM x (EL d b.bb_instructions).inst_outputs /\ MEM x (EL q b.bb_instructions).inst_outputs ==>
  d = q
Proof
  metis_tac[wf_ssa_def,wf_function_def,EL_MEM,ssa_unique_output_block,inst_ids_el_eq]
QED

Triviality af_dda_target_edge:
  wf_function f /\ wf_ssa f /\ MEM b f.fn_blocks /\
  d < LENGTH b.bb_instructions /\ q < LENGTH b.bb_instructions /\
  (EL q b.bb_instructions).inst_opcode <> PHI /\ pure_decode_opcode (EL d b.bb_instructions).inst_opcode /\
  MEM x (EL d b.bb_instructions).inst_outputs /\
  MEM (Var x) (EL q (af_block f b).bb_instructions).inst_operands ==>
  pure_dda_step (af_block f b).bb_instructions q d
Proof
  strip_tac >> `d < q` by (irule af_window_operand_order >> metis_tac[]) >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_block_slots >>
  `!i. i < LENGTH b.bb_instructions ==>
    (EL i (af_block f b).bb_instructions).inst_outputs = (EL i b.bb_instructions).inst_outputs`
      by metis_tac[af_transform_inst_outputs] >>
  `~writes_between (af_block f b).bb_instructions x (SUC d) q` by
    (strip_tac >> fs[writes_between_def] >>
     `MEM x (EL i b.bb_instructions).inst_outputs` by metis_tac[] >>
     `d = i` by (irule af_block_output_index >> qexistsl_tac [`b`,`f`,`x`] >> simp[] >> decide_tac) >>
     decide_tac) >>
  simp[pure_dda_step_def] >> conj_tac
  >- metis_tac[af_decode_inst_shape] >>
  qexists_tac `x` >> simp[]
QED

Triviality af_skipped_writer_input:
  wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\ d < LENGTH b.bb_instructions /\
  MEM z (EL d b.bb_instructions).inst_outputs /\ MEM (Var x) (EL d b.bb_instructions).inst_operands /\
  af_source_link f (Var z) a ==> a = Var x
Proof
  strip_tac >> fs[] >>
  drule dfg_build_function_correct >> strip_tac >>
  `i = EL d b.bb_instructions` by
    metis_tac[wf_ssa_def,fn_insts_mem_block,EL_MEM,ssa_unique_output_block] >>
  gvs[] >> metis_tac[af_extracted_var]
QED

Triviality af_skipped_producer_operand:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks ==>
  !j u. RTC (pure_dda_step b.bb_instructions) j u ==>
    j < LENGTH b.bb_instructions /\ (EL j b.bb_instructions).inst_opcode <> PHI ==>
    u < LENGTH b.bb_instructions /\ (EL u b.bb_instructions).inst_opcode <> PHI /\
    !x. MEM (Var x) (EL u b.bb_instructions).inst_operands ==>
      ?q a. q < LENGTH b.bb_instructions /\ (EL q b.bb_instructions).inst_opcode <> PHI /\
        RTC (pure_dda_step (af_block f b).bb_instructions) j q /\
        MEM a (EL q (af_block f b).bb_instructions).inst_operands /\
        RTC (af_source_link f) (Var x) a
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (rpt strip_tac >> simp[] >>
      drule_all_then (qspec_then `x` mp_tac o CONJUNCT2) af_transform_operand_source >>
      simp[] >> strip_tac >>
      qexistsl_tac [`j`,`opnd`] >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `pure_dda_step _ _ _` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  rename1 `pure_decode_opcode (EL d b.bb_instructions).inst_opcode` >>
  rename1 `MEM z (EL d b.bb_instructions).inst_outputs` >>
  `d < LENGTH b.bb_instructions /\ (EL d b.bb_instructions).inst_opcode <> PHI`
    by metis_tac[LESS_TRANS,decode_window_opcode_facts] >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `j < _ /\ _ ==> u < _ /\ _` mp_tac >> simp[] >>
  disch_then (qspec_then `z` mp_tac o CONJUNCT2) >> simp[] >>
  disch_then (qx_choosel_then [`q`,`a`] (map_every ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `RTC (af_source_link f) (Var z) a`
    (DISJ_CASES_THEN2 ASSUME_TAC (qx_choose_then `mid` (map_every ASSUME_TAC o CONJUNCTS)) o
     BETA_RULE o ONCE_REWRITE_RULE [RTC_CASES1])
  >- (gvs[] >> `pure_dda_step (af_block f b).bb_instructions q d`
        by (irule af_dda_target_edge >> simp[] >> metis_tac[LESS_TRANS]) >>
      qspecl_then [`f`,`b`,`d`] mp_tac (GENL [``f:ir_function``,``b:basic_block``,``p:num``]
        af_transform_operand_source) >> impl_tac >- simp[] >>
      disch_then (qspec_then `x` mp_tac o CONJUNCT2) >> simp[] >> strip_tac >>
      qexistsl_tac [`d`,`opnd`] >> simp[] >>
      irule (cj 2 RTC_RULES_RIGHT1) >> qexists_tac `q` >> simp[]) >>
  `mid = Var x` by (match_mp_tac (Q.INST [`f` |-> `f`, `b` |-> `b`,
    `d` |-> `d`, `z` |-> `z`] af_skipped_writer_input) >> simp[]) >>
  qexistsl_tac [`q`,`a`] >> gvs[]
QED

Triviality af_read_prefix_shared_nonphi:
!f b k j u x.
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  k < LENGTH b.bb_instructions /\
  MEM (EL k b.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3] /\
  j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
  RTC (pure_dda_step b.bb_instructions) j u /\
  MEM (Var x) (EL u b.bb_instructions).inst_operands /\
  1 < LENGTH (dfg_get_uses (dfg_build_function f) x) ==>
  ?q. q < LENGTH b.bb_instructions /\ (EL q b.bb_instructions).inst_opcode <> PHI /\
      RTC (pure_dda_step (af_block f b).bb_instructions) j q /\
      MEM (Var x) (EL q (af_block f b).bb_instructions).inst_operands
Proof
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `j < LENGTH b.bb_instructions /\ (EL j b.bb_instructions).inst_opcode <> PHI` by
    (conj_tac >- decide_tac >> metis_tac[decode_window_opcode_facts,MEM]) >>
  mp_tac (Q.INST [`f` |-> `f`, `b` |-> `b`] af_skipped_producer_operand) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`j`,`u`] mp_tac) >> simp[] >>
  disch_then (qspec_then `x` mp_tac o cj 3) >> simp[] >>
  disch_then (qx_choosel_then [`q`,`a`] (map_every ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `RTC (af_source_link f) (Var x) a` mp_tac >>
  simp[Once RTC_CASES1] >> strip_tac >> qexists_tac `q` >> simp[]
QED

Triviality af_anchor_from_cone_use:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  k < LENGTH b.bb_instructions /\ MEM (EL k b.bb_instructions).inst_opcode [MLOAD;ILOAD;SHA3] /\
  p < LENGTH b.bb_instructions /\ ~af_read_cone b.bb_instructions k p /\
  MEM (Var x) (EL p b.bb_instructions).inst_operands /\
  q < LENGTH b.bb_instructions /\ (EL q b.bb_instructions).inst_opcode <> PHI /\
  MEM (Var x) (EL q (af_block f b).bb_instructions).inst_operands /\
  j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
  RTC (pure_dda_step b.bb_instructions) j u /\ MEM (Var x) (EL u b.bb_instructions).inst_operands ==>
  anchored_before (af_block f b).bb_instructions k q x
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_block_slots >>
  `u <= j` by
    (drule dftReadWindowProducerTheory.pure_dda_reaches_producer >>
     disch_then (qspec_then `$<` mp_tac) >> simp[transitive_def,pure_dda_step_def] >> decide_tac) >>
  `u < LENGTH b.bb_instructions /\ p <> u` by
    (conj_tac >- decide_tac >> strip_tac >> qpat_x_assum `p = u` SUBST_ALL_TAC >>
     qpat_x_assum `~af_read_cone _ _ _` mp_tac >> simp_tac bool_ss [] >>
     qexists_tac `j` >> asm_rewrite_tac[]) >>
  `1 < LENGTH (dfg_get_uses (dfg_build_function f) x)` by
    (`MEM (EL p b.bb_instructions) (dfg_get_uses (dfg_build_function f) x) /\
      MEM (EL u b.bb_instructions) (dfg_get_uses (dfg_build_function f) x)` by
       (conj_tac >> irule dfg_build_function_uses_complete >> simp[MEM_operand_vars_eq_Var] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
     `EL p b.bb_instructions <> EL u b.bb_instructions` by metis_tac[wf_function_def,inst_ids_el_eq] >>
     Cases_on `dfg_get_uses (dfg_build_function f) x` >> gvs[] >> rename1 `_ = h::rest` >> Cases_on `rest` >> gvs[]) >>
  drule_all af_read_prefix_shared_nonphi >> disch_then (qx_choose_then `r` strip_assume_tac) >>
  `j < LENGTH b.bb_instructions /\ (EL j b.bb_instructions).inst_opcode <> PHI` by
    (conj_tac >- decide_tac >> metis_tac[decode_window_opcode_facts,MEM]) >>
  `r <= j` by
    (qpat_assum `RTC (pure_dda_step (af_block f b).bb_instructions) j r`
       (qspec_then `$<` mp_tac o MATCH_MP dftReadWindowProducerTheory.pure_dda_reaches_producer) >>
     simp[transitive_def,pure_dda_step_def] >> decide_tac) >>
  `EL j (af_block f b).bb_instructions = EL j b.bb_instructions` by
    (`~MEM (EL j b.bb_instructions).inst_opcode [ADD;SUB]` by (Cases_on `j = k` >> gvs[]) >>
     metis_tac[af_decode_inst_shape]) >>
  irule anchored_before_use >> qexistsl_tac [`j`,`r`] >> simp[] >>
  strip_tac >> fs[writes_between_def] >>
  `MEM x (EL i b.bb_instructions).inst_outputs` by
    metis_tac[af_transform_inst_outputs] >>
  `i < r /\ i < q` by (conj_tac >> irule af_window_operand_order >>
    qexistsl_tac [`b`,`f`,`x`] >> fs[af_transform_inst_outputs] >> decide_tac) >> decide_tac
QED

Triviality af_cone_writer_use:
  fn_inst_wf f /\ MEM b f.fn_blocks /\ d < k /\ k < LENGTH b.bb_instructions /\
  pure_decode_opcode (EL d b.bb_instructions).inst_opcode /\ MEM x (EL d b.bb_instructions).inst_outputs /\
  af_read_cone b.bb_instructions k d ==>
  ?j u. j <= k /\ (j = k \/ (EL j b.bb_instructions).inst_opcode = ASSERT) /\
    RTC (pure_dda_step b.bb_instructions) j u /\ MEM (Var x) (EL u b.bb_instructions).inst_operands
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `af_read_cone _ _ _` (qx_choose_then `j` (map_every ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `RTC _ _ d` (strip_assume_tac o ONCE_REWRITE_RULE [RTC_CASES2])
  >- gvs[pure_decode_opcode_def,operand_only_opcode_def] >>
  fs[pure_dda_step_def] >> `inst_wf (EL d b.bb_instructions)` by
    metis_tac[fn_inst_wf_def,EL_MEM,LESS_TRANS] >>
  `LENGTH (EL d b.bb_instructions).inst_outputs = 1` by
    (Cases_on `(EL d b.bb_instructions).inst_opcode` >> gvs[pure_decode_opcode_def,operand_only_opcode_def,inst_wf_def]) >>
  Cases_on `(EL d b.bb_instructions).inst_outputs` >> gvs[LENGTH_NIL] >> qexistsl_tac [`j`,`u`] >> simp[]
QED

Theorem af_block_window_anchor[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ MEM b f.fn_blocks /\
  read_window_anchored b.bb_instructions k m ==>
  read_window_anchored (af_block f b).bb_instructions k m
Proof
  strip_tac >> drule_all_then strip_assume_tac af_block_slots >>
  qabbrev_tac `xs = b.bb_instructions` >>
  qabbrev_tac `ys = (af_block f b).bb_instructions` >>
  fs[LIST_REL_EL_EQN] >>
  `!t. t < LENGTH xs ==>
     (EL t ys).inst_outputs = (EL t xs).inst_outputs /\
     (pure_decode_opcode (EL t xs).inst_opcode ==> pure_decode_opcode (EL t ys).inst_opcode) /\
     (~MEM (EL t xs).inst_opcode [ADD;SUB] ==> EL t ys = EL t xs)` by
    metis_tac[af_transform_inst_outputs, af_decode_inst_shape] >>
  qpat_assum `read_window_anchored xs k m` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `k < LENGTH xs` by decide_tac >>
  `!p q x. af_source_window_operand xs k m p x /\ q < LENGTH xs /\ (EL q xs).inst_opcode <> PHI /\
     MEM (Var x) (EL q ys).inst_operands ==>
     (?d. k <= d /\ d < q /\ MEM x (EL d (ys)).inst_outputs) \/
     anchored_before (ys) k q x` by
    (completeInduct_on `p` >> rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
     `p <= m /\ p < LENGTH xs` by
       (qpat_x_assum `(k < p /\ _) \/ (_ /\ _)` strip_assume_tac >> decide_tac) >>
     `(?d. k <= d /\ d < p /\ MEM x (EL d xs).inst_outputs) \/ anchored_before xs k p x` by metis_tac[] >>
     pop_assum strip_assume_tac
     >- (disj1_tac >> `d < LENGTH xs` by decide_tac >> qexists_tac `d` >>
         `d < q` by (unabbrev_all_tac >> irule af_window_operand_order >> metis_tac[]) >>
         simp[]) >>
     disj2_tac >> qpat_x_assum `anchored_before xs k p x`
       (DISJ_CASES_THEN2 (qx_choosel_then [`u`,`j`] (map_every ASSUME_TAC o CONJUNCTS))
         (qx_choose_then `d` (map_every ASSUME_TAC o CONJUNCTS)) o ONCE_REWRITE_RULE [anchored_before_cases])
     >- (unabbrev_all_tac >> irule af_anchor_from_cone_use >> metis_tac[]) >>
     `d < p /\ d < k /\ d < LENGTH xs` by (fs[MIN_LT] >> decide_tac) >>
     Cases_on `af_read_cone xs k d`
     >- (unabbrev_all_tac >> drule_all af_cone_writer_use >> strip_tac >>
         irule af_anchor_from_cone_use >> metis_tac[]) >>
     `d < q` by (unabbrev_all_tac >> irule af_window_operand_order >> metis_tac[]) >>
     irule anchored_before_pure >> qexists_tac `d` >>
     simp[MIN_LT] >> reverse conj_tac
     >- (strip_tac >> fs[writes_between_def] >>
         `i = d` by (unabbrev_all_tac >> metis_tac[af_block_output_index]) >>
         decide_tac) >>
     rpt strip_tac >> rename1 `MEM (Var y) (EL d ys).inst_operands` >>
     qspecl_then [`f`,`b`,`d`] mp_tac
       (GENL [``f:ir_function``,``b:basic_block``,``p:num``] af_transform_operand_source) >>
     (impl_tac >- fs[Abbr `xs`]) >>
     disch_then (qspec_then `y` mp_tac o CONJUNCT1) >> fs[Abbr `ys`] >> strip_tac >>
     `?r. r <= d /\ af_source_window_operand xs k m r y` by
       (unabbrev_all_tac >> irule af_window_chain_source >> metis_tac[]) >>
     (qpat_x_assum `!r. r < p ==> _` (qspec_then `r` mp_tac) >> impl_tac >- decide_tac) >>
     disch_then (qspecl_then [`d`,`y`] mp_tac) >>
     (impl_tac >- (fs[] >> metis_tac[decode_window_opcode_facts,LESS_TRANS])) >>
     strip_tac >> fs[] >> decide_tac) >>
  simp[read_window_anchored_def] >> conj_tac
  >- (`EL k ys = EL k xs /\ EL m ys = EL m xs` by fs[] >> fs[]) >>
  rpt gen_tac >> strip_tac >> `p < LENGTH xs` by decide_tac >>
  qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `p` mp_tac) >>
  impl_tac >- simp[] >> disch_then (ASSUME_TAC o CONJUNCT1) >> conj_tac
  >- (pop_assum strip_assume_tac >> fs[]) >>
  rpt strip_tac >> `(EL p xs).inst_opcode <> PHI` by metis_tac[read_window_opcode_facts,MEM] >>
  `?q. q <= p /\ af_source_window_operand xs k m q v` by
    (unabbrev_all_tac >> drule_all_then (qspec_then `v` mp_tac o CONJUNCT1) af_transform_operand_source >>
     simp[] >> strip_tac >>
     `~af_read_cone b.bb_instructions k p` by
       (rpt strip_tac >> drule dftReadWindowProducerTheory.pure_dda_reaches_producer >>
        disch_then (qspec_then `$<` mp_tac) >> simp[transitive_def,pure_dda_step_def] >> decide_tac) >>
     mp_tac af_window_chain_source >> simp[] >>
     disch_then (qspecl_then [`Var x`,`Var v`] mp_tac) >> simp[] >>
     disch_then (qspec_then `p` mp_tac) >> fs[]) >>
  qpat_x_assum `!p q x. af_source_window_operand _ _ _ p x /\ _ ==> _`
    (qspecl_then [`q`,`p`,`v`] mp_tac) >> fs[]
QED

Overload af_boundary[local] = ``\f. boundary_state f
  (\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s)``

Triviality af_decode_seed:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  i.inst_outputs = [out] /\ step_inst_base i s = OK u ==>
  af_boundary f (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all decode_read_step_result >> strip_tac >>
  fs[get_instruction_def,AllCaseEqs()] >>
  `MEM i (fn_insts f)` by metis_tac[lookup_block_MEM,MEM_fn_insts,EL_MEM] >>
  `?pre tail. fn_insts f = pre ++ i::tail` by metis_tac[MEM_SPLIT] >>
  `ALOOKUP (af_compute_fn_var_info f) out = SOME (VarInfo (SOME (Var out)) 0w)` by
    (mp_tac (Q.INST [`fn` |-> `f`,`inst` |-> `i`,`v` |-> `out`] af_info_at_definition) >>
     simp[af_compute_info_step_def]) >>
  rename1 `u = update_var out actual s` >>
  qpat_x_assum `u = update_var _ _ _` SUBST_ALL_TAC >>
  `update_var out w (update_var out actual s) = update_var out w s` by simp[update_var_def,FUPDATE_EQ] >>
  pop_assum SUBST1_TAC >>
  irule (BETA_RULE (Q.INST [`Q` |->
    `\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s`]
    boundary_state_single_output)) >>
  asm_simp_tac bool_ss [] >> simp[af_local_fact,vi_sound_def,eval_operand_def,lookup_var_def,FLOOKUP_UPDATE,wordsTheory.WORD_ADD_0]
QED

Triviality af_decode_inst:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\
  get_instruction (af_block f b) s.vs_inst_idx = SOME j /\
  i.inst_opcode <> INVOKE ==>
  step_inst_base j s = step_inst_base i s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM b f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `?c. c < LENGTH f.fn_blocks /\ EL c f.fn_blocks = b` by metis_tac[MEM_EL] >>
  qspec_then `f` (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_transform_blocks >>
  `c < LENGTH (af_transform_function f).fn_blocks` by decide_tac >>
  qpat_x_assum `!n. n < LENGTH f.fn_blocks ==> _` (qspec_then `c` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (strip_assume_tac o PURE_REWRITE_RULE [ASSUME ``EL c f.fn_blocks = b``]) >>
  `lookup_block b.bb_label (af_transform_function f).fn_blocks =
    SOME (EL c (af_transform_function f).fn_blocks)` by
    (irule MEM_lookup_block >>
     metis_tac[af_preserves_wf_function, wf_function_def, fn_labels_def, EL_MEM]) >>
  fs[get_instruction_def, AllCaseEqs()] >>
  `af_inst_image f i j` by metis_tac[] >>
  Cases_on `j = i` >- simp[] >>
  `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ i` mp_tac >>
     simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
     Cases_on `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) i` >> fs[]) >>
  drule_then strip_assume_tac af_rewrite_inst_cases >>
  `!v. MEM (Var v) j.inst_operands ==> def_available_at f b (SOME i) v` by
    (gen_tac >> strip_tac >> qspecl_then [`f`,`c`,`s.vs_inst_idx`,`v`] mp_tac
       affineFoldingWfSsaTheory.af_transform_operands_available >> simp[] >> metis_tac[]) >>
  `get_instruction b s.vs_inst_idx = SOME i` by simp[get_instruction_def] >>
  drule_all af_rewrite_step_at_boundary >>
  disch_then (qspecl_then [`0`,`X`] mp_tac) >> fs[step_inst_non_invoke, get_instruction_def]
QED

Triviality af_decode_slice:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  pure_decode_run (TAKE n (DROP s.vs_inst_idx b.bb_instructions)) s ==>
  pure_decode_run (TAKE n (DROP s.vs_inst_idx (af_block f b).bb_instructions)) s
Proof
  strip_tac >>
  `MEM b f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_block_slots >>
  match_mp_tac (Q.SPECL [`n`,`s.vs_inst_idx`,`s.vs_inst_idx`,`s`,`s`]
    (MP_CANON (Q.INST [`xs` |-> `b.bb_instructions`,
      `ys` |-> `(af_block f b).bb_instructions`,
      `R` |-> `\n k l u v. k = l /\ u = v /\ k = u.vs_inst_idx /\
        af_boundary f u /\ lookup_block u.vs_current_bb f.fn_blocks = SOME b`]
      pure_decode_slice_rel_transport))) >>
  BETA_TAC >> simp[] >> conj_tac
  >- (rpt strip_tac >> gvs[] >> fs[decode_fault_at_def] >>
      `~MEM (EL t.vs_inst_idx b.bb_instructions).inst_opcode [ADD;SUB]` by simp[] >>
      `EL t.vs_inst_idx (af_block f b).bb_instructions = EL t.vs_inst_idx b.bb_instructions`
        by metis_tac[af_decode_inst_shape] >>
      simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  rename1 `step_inst_base (EL st.vs_inst_idx b.bb_instructions) st = OK z` >>
  qabbrev_tac `i = EL st.vs_inst_idx b.bb_instructions` >>
  qabbrev_tac `j = EL st.vs_inst_idx (af_block f b).bb_instructions` >>
  `af_inst_image f i j` by (simp_tac std_ss [Abbr `i`,Abbr `j`] >> metis_tac[]) >>
  `i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI`
    by metis_tac[read_window_opcode_facts,MEM] >>
  `get_instruction b st.vs_inst_idx = SOME i` by simp[Abbr `i`,get_instruction_def] >>
  `get_instruction (af_block f b) st.vs_inst_idx = SOME j` by
    simp[Abbr `j`,get_instruction_def] >>
  `step_inst_base j st = OK z` by metis_tac[af_decode_inst] >>
  `step_inst 0 X i st = OK z` by simp[step_inst_non_invoke] >>
  (conj_tac >- (Cases_on `pure_decode_opcode i.inst_opcode`
      >- metis_tac[af_decode_inst_shape] >>
      `~MEM i.inst_opcode [ADD;SUB]` by fs[pure_decode_opcode_def,operand_only_opcode_def] >>
      `j = i` by metis_tac[af_decode_inst_shape] >> fs[])) >>
  qexists_tac `z` >> simp[] >>
  (conj_tac >| [ALL_TAC, metis_tac[venomInstPropsTheory.step_preserves_control_flow]]) >>
  irule (BETA_RULE (Q.INST [`Q` |->
    `\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s`,
    `bb` |-> `b`, `fuel` |-> `0`, `ctx` |-> `X`] boundary_state_step)) >>
  fs[Abbr `i`,af_local_fact] >> qexists_tac `X` >> simp[]
QED

Theorem af_decode_slice_after_read[local]:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  get_instruction b s.vs_inst_idx = SOME i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  i.inst_outputs = [out] /\ step_inst_base i s = OK u ==>
  !w n. pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) b.bb_instructions))
          (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx) ==>
        pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) (af_block f b).bb_instructions))
          (update_var out w u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all af_decode_seed >> rpt strip_tac >>
  rename1 `pure_decode_run _ (update_var out w u with vs_inst_idx := _)` >>
  first_x_assum (qspec_then `w` assume_tac) >>
  drule_all decode_read_step_result >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `update_var out w u with vs_inst_idx := SUC s.vs_inst_idx`]
    af_decode_slice) >>
  fs[update_var_def]
QED

Overload af_aligned_visit[local] = ``\f (e,g,i,u) (e',g',j,v).
  e = e' /\ g = f /\ g' = af_transform_function f /\
  u = v /\ af_boundary f u /\
  ?bb. lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb u.vs_inst_idx = SOME i /\
       get_instruction (af_block f bb) u.vs_inst_idx = SOME j``

Triviality af_trace_block_align:
  !n s. n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME b /\ af_boundary f s ==>
    LIST_REL (af_aligned_visit f)
      (frame_visits p (trace_block p d fuel C f b s))
      (frame_visits p (trace_block p d fuel C (af_transform_function f) (af_block f b) s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  `!q. frame_visits q [] = []` by simp[frame_visits_def] >>
  `MEM b f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_block_slots >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (`get_instruction (af_block f b) s.vs_inst_idx = NONE` by fs[get_instruction_def] >>
      PURE_ONCE_REWRITE_TAC [cj 2 dftGasFromListTraceDefsTheory.trace_defs] >> simp[]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  `s.vs_inst_idx < LENGTH b.bb_instructions /\ EL s.vs_inst_idx b.bb_instructions = i` by
    fs[get_instruction_def,AllCaseEqs()] >>
  qabbrev_tac `j = EL s.vs_inst_idx (af_block f b).bb_instructions` >>
  `get_instruction (af_block f b) s.vs_inst_idx = SOME j` by simp[Abbr `j`, get_instruction_def] >>
  `af_inst_image f i j` by (simp[Abbr `j`] >> metis_tac[]) >>
  `step_inst fuel C j s = step_inst fuel C i s` by
    (Cases_on `i.inst_opcode = INVOKE`
     >- (qpat_assum `j = af_transform_inst _ _ i` SUBST1_TAC >>
         simp[af_decode_inst_shape]) >>
     Cases_on `j = i` >- simp[] >>
     `j.inst_opcode <> INVOKE` by
       (qpat_assum `j = af_transform_inst _ _ i` SUBST1_TAC >>
        simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
        rename1 `af_rewrite_inst dfg info i` >>
        Cases_on `af_rewrite_inst dfg info i` >> simp[] >>
        drule af_rewrite_inst_cases >> strip_tac >> simp[]) >>
     simp[step_inst_non_invoke] >> irule af_decode_inst >> metis_tac[]) >>
  `j.inst_id = i.inst_id /\ is_terminator j.inst_opcode = is_terminator i.inst_opcode`
    by metis_tac[af_transform_inst_id, af_transform_inst_terminator] >>
  qpat_assum `get_instruction b _ = SOME i` (fn src =>
    qpat_assum `get_instruction (af_block f b) _ = SOME _` (fn dst =>
      PURE_ONCE_REWRITE_TAC
        (map (MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) [src,dst]))) >>
  simp[] >>
  Cases_on `step_inst fuel C i s` >> simp[] >>
  rename1 `step_inst fuel C i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH b.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` irule) >>
  simp[] >> metis_tac[boundary_state_step,af_local_fact]
QED

Theorem af_frame_trace_align[local]:
  !fuel p d C f s.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f s ==>
    LIST_REL (af_aligned_visit f)
      (frame_visits p (trace_blocks p d fuel C f s))
      (frame_visits p (trace_blocks p d fuel C (af_transform_function f) s))
Proof
  Induct >- simp[dftGasFromListTraceDefsTheory.trace_blocks_zero,frame_visits_def] >>
  rpt gen_tac >> strip_tac >>
  `!q. frame_visits q [] = []` by simp[frame_visits_def] >>
  PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
  PURE_REWRITE_TAC [Q.INST [`f` |-> `f`,`l` |-> `s.vs_current_bb`] af_lookup_block] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  `MEM b f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `LIST_REL (\i j. ?dfg info. j = af_transform_inst dfg info i)
      b.bb_instructions (af_block f b).bb_instructions` by
    (drule_all_then strip_assume_tac af_block_slots >>
     irule LIST_REL_mono >> qexists_tac `af_inst_image f` >> simp[] >> metis_tac[]) >>
  `eval_phis s (af_block f b).bb_instructions = eval_phis s b.bb_instructions /\
   phi_prefix_length (af_block f b).bb_instructions = phi_prefix_length b.bb_instructions` by
    metis_tac[eval_phis_af_transform_slots,phi_prefix_length_af_transform_slots] >>
  `run_block fuel C (af_block f b) s = run_block fuel C b s` by
    (`lookup_block s.vs_current_bb (af_transform_function f).fn_blocks = SOME (af_block f b)` by
       (CONV_TAC (LAND_CONV (REWR_CONV af_lookup_block)) >> simp[]) >>
     drule_all_then (qspecl_then [`fuel`,`C`] strip_assume_tac)
       affineFoldingCorrectnessTheory.af_block_eq_from_boundary >> gvs[]) >>
  simp[] >> Cases_on `eval_phis s b.bb_instructions` >> simp[] >>
  rename1 `eval_phis s b.bb_instructions = OK u` >>
  qabbrev_tac `v = u with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `af_boundary f v /\ lookup_block v.vs_current_bb f.fn_blocks = SOME b` by
    (simp[Abbr`v`] >> metis_tac[boundary_state_phis,eval_phis_preserves_current_bb,af_local_fact]) >>
  `run_block_non_phis fuel C (af_block f b) v = run_block_non_phis fuel C b v` by
    (qpat_x_assum `run_block fuel C _ s = run_block fuel C b s` mp_tac >>
     simp[run_block_def,Abbr `v`]) >>
  simp[] >> irule LIST_REL_APPEND_suff >> conj_tac
  >- (irule af_trace_block_align >> simp[] >> metis_tac[]) >>
  Cases_on `run_block_non_phis fuel C b v` >> simp[] >>
  rename1 `run_block_non_phis fuel C b v = OK w` >>
  Cases_on `w.vs_halted` >> simp[] >>
  first_x_assum irule >> simp[] >>
  match_mp_tac (BETA_RULE (Q.INST [`fn` |-> `f`, `bb` |-> `b`,
    `fuel` |-> `fuel`, `ctx` |-> `C`, `s` |-> `s`,
    `Q` |-> `\v s. !vi. ALOOKUP (af_compute_fn_var_info f) v = SOME vi ==> vi_sound vi v s`]
    boundary_state_block)) >>
  simp[run_block_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
    (ASSUME ``Abbrev (v = u with vs_inst_idx := phi_prefix_length b.bb_instructions)``)),
    af_local_fact]
QED

Triviality af_add_literal_root:
  i.inst_opcode = ADD /\ (i.inst_operands = [a; Lit w] \/ i.inst_operands = [Lit w; a]) ==>
  gen_derived_root E i = op_root E a
Proof
  strip_tac >> simp[gen_derived_root_def,op_root_def] >>
  Cases_on `a` >> simp[] >> BasicProvers.CASE_TAC >> simp[]
QED

Triviality af_extracted_root:
  (i.inst_opcode = ADD /\ af_extract_val_lit i = SOME (a,l)) \/
  (i.inst_opcode = SUB /\ af_extract_sub_val_lit i = SOME (a,l)) ==>
  MEM a i.inst_operands /\ !E:(string,num # num) fmap. gen_derived_root E i = op_root E a
Proof
  strip_tac >> gvs[af_extract_val_lit_def,af_extract_sub_val_lit_def,AllCaseEqs(),is_lit_op_def] >>
  Cases_on `l` >> gvs[is_lit_op_def] >> simp[af_add_literal_root,gen_derived_root_def,op_root_def] >>
  metis_tac[af_add_literal_root]
QED

Triviality af_root_path_at_visit:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\ i.inst_opcode <> PHI /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\ MEM a i.inst_operands /\
  RTC (af_source_link f) a b ==>
  op_root (roots_at vs k).re_vars a = op_root (roots_at vs k).re_vars b
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `ssa_weak f /\ ssa_form f /\ def_dominates_uses f` by
    metis_tac[wf_ssa_def,venomWeakSsaDefsTheory.wf_ssa_ssa_weak] >>
  `vs = frame_visits [] (trace_blocks [] 0 fuel X f s0)` by
    fs[dftGasFromListTraceDefsTheory.trace_function_def,fn_entry_state_def,venom_state_component_equality] >>
  qabbrev_tac `E = (roots_at vs k).re_vars` >>
  qspecl_then [`af_source_link f`,
    `\w. op_root E a = op_root E w /\ !v. w = Var v ==> def_available_at f bb (SOME i) v`,
    `a`] (mp_tac o BETA_RULE) RTC_ALT_RIGHT_INDUCT >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >>
          `MEM bb f.fn_blocks /\ MEM i bb.bb_instructions` by
            (gvs[get_instruction_def,AllCaseEqs()] >> metis_tac[lookup_block_MEM,EL_MEM]) >>
          fs[def_dominates_uses_def] >> metis_tac[]) >>
      rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `?x. y = Var x` by fs[] >> pop_assum strip_assume_tac >>
      qpat_x_assum `y = Var x` SUBST_ALL_TAC >>
      drule_all af_root_writer >> strip_tac >>
      `def_available_at f bb (SOME i) x` by metis_tac[] >>
      Cases_on `?u. z = Var u`
      >- (pop_assum (qx_choose_then `u` SUBST_ALL_TAC) >> simp[] >> conj_tac
          >- (qpat_assum `op_root E a = _` (fn th => REWRITE_TAC [th]) >>
              simp_tac (srw_ss()) [Abbr`E`,op_root_def] >>
              match_mp_tac (Q.INST [`C` |-> `X`,`d` |-> `0`,`p` |-> `[]`,`n` |-> `fuel`,
                `e` |-> `e`,`i` |-> `i`,`s` |-> `s`,`s0` |-> `s0`] af_root_hop) >>
              asm_rewrite_tac[] >> metis_tac[]) >>
          `?db. MEM db f.fn_blocks /\ MEM c db.bb_instructions` by metis_tac[fn_insts_mem_block] >>
          `def_available_at f db (SOME c) u` by (fs[def_dominates_uses_def] >> metis_tac[]) >>
          metis_tac[loadElimNormalizeAvailabilityTheory.le_available_via_definition,MEM]) >>
      `!j. j <= k ==> ?ev inst t. EL j vs = (ev,f,inst,t) /\ MEM inst (fn_insts f)` by
        (rpt strip_tac >> `j < LENGTH vs` by decide_tac >>
         qabbrev_tac `w = EL j vs` >> PairCases_on `w` >>
         fs[markerTheory.Abbrev_def] >> metis_tac[le_frame_visits_insts,EL_MEM]) >>
      `op_root E z = NONE` by (Cases_on `z` >> gvs[op_root_def]) >>
      simp[] >> gvs[op_root_def,Abbr`E`] >>
      `MEM x c.inst_outputs` by simp[] >>
      `!M:(string,num # num) fmap. gen_derived_root M c = NONE` by
        (Cases_on `z` >> gvs[]) >>
      match_mp_tac (Q.INST [`c` |-> `c`,`f` |-> `f`] dyn_unrooted_writer) >> simp[] >>
      qx_gen_tac `other_inst` >> strip_tac >>
      `?cb. MEM cb f.fn_blocks /\ MEM c cb.bb_instructions` by metis_tac[fn_insts_mem_block] >>
      `?ob. MEM ob f.fn_blocks /\ MEM other_inst ob.bb_instructions` by
        metis_tac[fn_insts_mem_block] >>
      mp_tac (Q.INST [`fn` |-> `f`,`v` |-> `x`,`inst` |-> `c`,`inst'` |-> `other_inst`,
        `bb` |-> `cb`,`bb'` |-> `ob`] venomWfPropsTheory.ssa_form_output_unique) >>
      simp[]) >>
  disch_then (qspec_then `b` mp_tac) >> simp[]
QED

Triviality af_phis_roots:
  !xs ys. LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) xs ys ==>
    phis_roots p E ys = phis_roots p E xs
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `phis_roots p E (af_transform_inst dfg info inst :: _)` >>
  Cases_on `inst.inst_opcode = PHI`
  >- simp[af_transform_inst_def,phis_roots_def] >>
  simp[phis_roots_def,af_transform_inst_not_phi]
QED

Triviality af_visit_roots:
  visit_roots G (e,af_transform_function f,j,s) = visit_roots G (e,f,i,s)
Proof
  simp[visit_roots_def,block_entry_visit_def,entry_roots_def] >>
  PURE_REWRITE_TAC [Q.INST [`f` |-> `f`,`l` |-> `s.vs_current_bb`] af_lookup_block] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  qspecl_then [`f.fn_blocks`,`(af_transform_function f).fn_blocks`,
    `\bb bb'. bb'.bb_label = bb.bb_label /\
     LIST_REL (af_inst_image f) bb.bb_instructions bb'.bb_instructions`, `s.vs_current_bb`]
    mp_tac branchOptCheckProofsTheory.lookup_block_LIST_REL >>
  simp[af_transform_blocks] >>
  CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)) >>
  disch_then (qx_choose_then `b'` strip_assume_tac o CONJUNCT2) >>
  `b.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  `b' = af_block f b` by fs[] >>
  qpat_x_assum `lookup_block _ (af_transform_function f).fn_blocks = SOME b'` (K ALL_TAC) >>
  qpat_x_assum `b' = af_block f b` SUBST_ALL_TAC >>
  `LIST_REL (\i j. ?dfg info. j = af_transform_inst dfg info i)
      b.bb_instructions (af_block f b).bb_instructions` by
    (irule LIST_REL_mono >> qexists_tac `af_inst_image f` >> simp[] >> metis_tac[]) >>
  `phi_prefix_length (af_block f b).bb_instructions = phi_prefix_length b.bb_instructions /\
    phis_roots s.vs_prev_bb G.re_vars (af_block f b).bb_instructions =
    phis_roots s.vs_prev_bb G.re_vars b.bb_instructions` by
    metis_tac[phi_prefix_length_af_transform_slots,af_phis_roots] >>
  fs[]
QED

Triviality af_gen_step_at_visit:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s0 /\
  vs = frame_visits [] (trace_function fuel X f s0) /\
  k < LENGTH vs /\ EL k vs = (e,f,i,s) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction (af_block f bb) s.vs_inst_idx = SOME j ==>
  gen_step j s (roots_at vs k) = gen_step i s (roots_at vs k)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_block_slots >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
    EL s.vs_inst_idx (af_block f bb).bb_instructions = j` by
    fs[get_instruction_def,AllCaseEqs()] >>
  `af_inst_image f i j` by metis_tac[] >>
  Cases_on `j = i` >- simp[] >>
  `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) i = SOME j` by
    (qpat_x_assum `j = af_transform_inst _ _ i` mp_tac >>
     simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
     Cases_on `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info f) i` >> fs[]) >>
  qpat_x_assum `j = af_transform_inst _ _ i` (K ALL_TAC) >>
  `?a l. (i.inst_opcode = ADD /\ af_extract_val_lit i = SOME (a,l)) \/
         (i.inst_opcode = SUB /\ af_extract_sub_val_lit i = SOME (a,l))` by
    (qpat_assum `af_rewrite_inst _ _ i = SOME j` mp_tac >>
     simp_tac (srw_ss()) [af_rewrite_inst_def, LET_THM, AllCaseEqs()] >>
     rpt strip_tac >> metis_tac[]) >>
  (qabbrev_tac `E = (roots_at vs k).re_vars` >>
   `MEM a i.inst_operands /\ gen_derived_root E i = op_root E a /\
     (!x. MEM (Var x) i.inst_operands ==> a = Var x)` by
     metis_tac[af_extracted_root, af_extracted_var] >>
   `?b. gen_derived_root E j = op_root E b /\
        (!y. MEM (Var y) j.inst_operands <=> b = Var y)` by
     (drule_then strip_assume_tac af_rewrite_inst_cases >>
      qexists_tac `eff_base` >> simp[af_add_literal_root] >>
      simp[gen_derived_root_def] >> metis_tac[]) >>
   qspecl_then [`f`,`bb`,`s.vs_inst_idx`] mp_tac
     (GENL [``f:ir_function``,``b:basic_block``,``p:num``] af_transform_operand_source) >>
   impl_tac >- simp[] >>
   qpat_assum `EL s.vs_inst_idx bb.bb_instructions = i` (fn old_slot =>
     qpat_assum `EL s.vs_inst_idx (af_block f bb).bb_instructions = j` (fn new_slot =>
       disch_then (strip_assume_tac o PURE_REWRITE_RULE [old_slot, new_slot]))) >>
   `!x y. MEM x i.inst_operands /\ RTC (af_source_link f) x y ==>
     op_root E x = op_root E y` by
     (rpt strip_tac >> simp_tac std_ss [Abbr `E`] >>
      match_mp_tac (Q.INST [`X` |-> `X`, `fuel` |-> `fuel`, `e` |-> `e`,
        `i` |-> `i`, `s` |-> `s`, `s0` |-> `s0`, `bb` |-> `bb`]
        af_root_path_at_visit) >> asm_rewrite_tac[] >> simp[]) >>
   `op_root E a = op_root E b` by
     (Cases_on `?y. b = Var y` >- metis_tac[] >>
      `op_root E b = NONE` by (Cases_on `b` >> gvs[op_root_def]) >>
      Cases_on `?x. a = Var x`
      >- (pop_assum (qx_choose_then `x` SUBST_ALL_TAC) >>
          qpat_x_assum `!x. MEM (Var x) i.inst_operands ==> ?opnd. _`
            (qspec_then `x` mp_tac) >> simp[] >> strip_tac >>
          `op_root E opnd = NONE` by (Cases_on `opnd` >> gvs[op_root_def]) >>
          metis_tac[]) >>
      Cases_on `a` >> gvs[op_root_def]) >>
   drule_then strip_assume_tac af_rewrite_inst_cases >>
   gvs[gen_step_def,dyn_alloc_site_def,Abbr `E`] >> metis_tac[])
QED

Theorem af_function_visits_align:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s ==>
  LIST_REL (af_aligned_visit f) (frame_visits [] (trace_function fuel X f s))
    (frame_visits [] (trace_function fuel X (af_transform_function f) s))
Proof
  strip_tac >>
  `fn_entry_label (af_transform_function f) = fn_entry_label f` by
    (mp_tac (Q.SPEC `f` af_transform_function_labels) >>
     Cases_on `(af_transform_function f).fn_blocks` >> Cases_on `f.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def]) >>
  `fn_entry_label f = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  `s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def] >>
  irule af_frame_trace_align >> metis_tac[boundary_state_entry]
QED

Theorem af_fold_root_sim[local]:
  !fuel X f s vs ws.
    wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s /\
    vs = frame_visits [] (trace_function fuel X f s) /\
    ws = frame_visits [] (trace_function fuel X (af_transform_function f) s) ==>
    LENGTH ws = LENGTH vs /\ !k. k < LENGTH vs ==> roots_at ws k = roots_at vs k
Proof
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `LIST_REL (af_aligned_visit f) vs ws` by metis_tac[af_function_visits_align] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  conj_tac >- simp[] >>
  `!k. k < LENGTH vs ==> ?e i j u bb.
      EL k vs = (e,f,i,u) /\ EL k ws = (e,af_transform_function f,j,u) /\
      lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
      get_instruction bb u.vs_inst_idx = SOME i /\
      get_instruction (af_block f bb) u.vs_inst_idx = SOME j` by
    (rpt strip_tac >> first_x_assum drule >>
     qabbrev_tac `v = EL k vs` >> qabbrev_tac `w = EL k ws` >>
     PairCases_on `v` >> PairCases_on `w` >> simp[markerTheory.Abbrev_def] >> metis_tac[]) >>
  `!k. k <= LENGTH vs ==> FOLDL visit_step empty_roots (TAKE k ws) =
                           FOLDL visit_step empty_roots (TAKE k vs)` by
    (Induct >- simp[] >> strip_tac >>
     `k < LENGTH vs /\ k < LENGTH ws` by decide_tac >>
     qpat_assum `!k. k < LENGTH vs ==> ?e i j u bb. _` (qspec_then `k` mp_tac) >> simp_tac bool_ss [] >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `TAKE (SUC k) vs = TAKE k vs ++ [EL k vs] /\
      TAKE (SUC k) ws = TAKE k ws ++ [EL k ws]` by metis_tac[TAKE_SUC,TAKE1_DROP] >>
     qpat_x_assum `vs = frame_visits _ _` (fn src =>
       qpat_x_assum `ws = frame_visits _ _` kall_tac >>
       simp[FOLDL_APPEND,visit_step_def] >>
       assume_tac src) >>
     SUBST1_TAC (Q.INST [`G` |-> `FOLDL visit_step empty_roots (TAKE k vs)`,
       `e` |-> `e`, `s` |-> `u`, `i` |-> `i`, `j` |-> `j`] af_visit_roots) >>
     qpat_assum `EL k vs = _` (fn th => PURE_REWRITE_TAC [GSYM th,GSYM roots_at_def]) >>
     match_mp_tac (Q.INST [`X` |-> `X`,`fuel` |-> `fuel`,`s0` |-> `s`,`s` |-> `u`] af_gen_step_at_visit) >>
     metis_tac[]) >>
  rpt strip_tac >> qpat_assum `!k. k < LENGTH vs ==> _` drule >> strip_tac >>
  qpat_x_assum `vs = frame_visits _ _` kall_tac >> qpat_x_assum `ws = frame_visits _ _` kall_tac >>
  simp[roots_at_def] >>
  MATCH_ACCEPT_TAC (Q.INST [`i` |-> `i`, `j` |-> `j`] af_visit_roots)
QED

Triviality af_step_back:
  step_back_assign i a = SOME b ==>
  step_back_assign (af_transform_inst dfg info i) a = SOME b
Proof
  Cases_on `a` >> simp[step_back_assign_def, af_transform_inst_outputs] >>
  rw[] >> gvs[AllCaseEqs(), af_decode_inst_shape]
QED

Triviality af_same_after_assigns:
  !xs ys a b.
    LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) xs ys /\
    same_after_assigns xs a b ==>
    same_after_assigns ys a b
Proof
  `!xs ys. LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) xs ys ==>
    !a b. same_after_assigns xs a b ==> same_after_assigns ys a b`
    suffices_by metis_tac[] >>
  ho_match_mp_tac LIST_REL_ind >> simp[same_after_assigns_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `a = b` >> fs[] >>
  Cases_on `step_back_assign i a` >> Cases_on `step_back_assign i b` >>
  gvs[] >> imp_res_tac af_step_back >> fs[]
QED

Triviality af_revert_forward_pair:
  LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i)
    bb.bb_instructions bb1.bb_instructions /\
  revert_forward_pair bb i j ==>
  revert_forward_pair bb1 i j
Proof
  strip_tac >>
  drule_then strip_assume_tac lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >>
  qpat_x_assum `LIST_REL _ bb.bb_instructions _` mp_tac >>
  asm_rewrite_tac[] >> simp[LIST_REL_SPLIT1, LIST_REL_CONS1] >> strip_tac >>
  rename1 `LIST_REL _ pre pre'` >>
  rename1 `LIST_REL _ mid mid'` >>
  rename1 `LIST_REL _ post post'` >>
  `mid' = mid` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> simp[LIST_EQ_REWRITE] >>
     rpt strip_tac >>
     qpat_assum `!n. n < LENGTH mid ==> ?dfg info. _` (qspec_then `x` mp_tac) >>
     impl_tac >- decide_tac >> strip_tac >>
     `(EL x mid).inst_opcode = ASSIGN` by metis_tac[] >>
     simp[af_decode_inst_shape]) >>
  `af_transform_inst dfg info a = a /\ af_transform_inst dfg' info' b = b` by
    (conj_tac >> match_mp_tac (CONJUNCT2 af_decode_inst_shape) >> simp[]) >>
  `LENGTH pre' = LENGTH pre /\ LIST_REL
    (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) (REVERSE pre) (REVERSE pre')` by
    (simp[LIST_REL_REVERSE] >> metis_tac[LIST_REL_EL_EQN]) >>
  mp_tac (Q.INST [`pre` |-> `pre'`, `post` |-> `post'`, `bb` |-> `bb1`]
    lowerDloadConfiguredOriginsTheory.revert_forward_pair_segment) >>
  simp[] >> metis_tac[af_same_after_assigns]
QED

Theorem af_revert_forward[local]:
  in_revert_forward f s ==> in_revert_forward (af_transform_function f) s
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >> rpt strip_tac >>
  mp_tac (Q.SPECL [`f.fn_blocks`, `(af_transform_function f).fn_blocks`,
    `\bb bb'. bb'.bb_label = bb.bb_label /\
       LIST_REL (af_inst_image f) bb.bb_instructions bb'.bb_instructions`,
    `s.vs_current_bb`] branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[af_transform_blocks] >> strip_tac >>
  rename1 `lookup_block _ (af_transform_function f).fn_blocks = SOME b'` >>
  `LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i)
    bb.bb_instructions b'.bb_instructions` by (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  metis_tac[af_revert_forward_pair]
QED

Triviality af_gen_access:
  gen_access E (e,g1,af_transform_inst dfg info i,u) g r ==> gen_access E (e,f,i,u) g r
Proof
  Cases_on `r` >> simp[o2FmpLoweringHandoffDefsTheory.gen_access_def,af_transform_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg info i` >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[mem_read_ops_def,mem_write_ops_def]
QED

Theorem af_visit_exempt:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ af_boundary f u /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME b /\ get_instruction b u.vs_inst_idx = SOME i /\
  get_instruction (af_block f b) u.vs_inst_idx = SOME j /\
  visit_exempt (e,f,i,u) ==> visit_exempt (e,af_transform_function f,j,u)
Proof
  simp[o2FmpLoweringHandoffDefsTheory.visit_exempt_def,mem_check_exempt_def] >> strip_tac
  >- metis_tac[af_revert_forward] >>
  disj2_tac >> `MEM i.inst_opcode [MLOAD;ILOAD;SHA3]` by fs[decode_read_at_def] >>
  `MEM b f.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
    af_block_slots >>
  `af_inst_image f i j` by (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[]) >>
  `j = i` by (fs[af_decode_inst_shape] >> metis_tac[]) >>
  qpat_x_assum `j = af_transform_inst _ _ i` (K ALL_TAC) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `lookup_block u.vs_current_bb (af_transform_function f).fn_blocks = SOME (af_block f b)` by
    (mp_tac (Q.INST [`f` |-> `f`, `l` |-> `u.vs_current_bb`] af_lookup_block) >> simp[]) >>
  match_mp_tac (Q.SPECL [`f`,`af_transform_function f`,`b`,`af_block f b`,`u`,`u`,`i`,`i`]
    decode_read_at_transport_window) >>
  simp[] >> rpt strip_tac >>
  qexists_tac `m` >> conj_tac
  >- (irule af_block_window_anchor >> metis_tac[lookup_block_MEM]) >>
  mp_tac (Q.INST [`s` |-> `u`, `u` |-> `u'`] af_decode_slice_after_read) >> simp[]
QED

Theorem af_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AffineFolding) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >> `f' = af_transform_function f` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def] >>
  fs[o2PassContractTheory.o1_fn_shape_at_def,o2FmpLoweringHandoffDefsTheory.dyn_sep_guard_def] >> gen_tac >>
  `frame_visits [] (trace_function fuel X (af_transform_function f) s) = frame_visits [] (trace_function fuel X' (af_transform_function f) s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >> qabbrev_tac `vs = frame_visits [] (trace_function fuel X f s)` >>
  qabbrev_tac `ws = frame_visits [] (trace_function fuel X (af_transform_function f) s)` >>
  `dyn_sep vs /\ LIST_REL (af_aligned_visit f) vs ws` by
    simp[Abbr `vs`,Abbr `ws`,af_function_visits_align] >>
  `LENGTH ws = LENGTH vs /\ !k. k < LENGTH vs ==> roots_at ws k = roots_at vs k` by
    (irule af_fold_root_sim >> qexistsl_tac [`X`,`f`,`fuel`,`s`] >> simp[Abbr `vs`,Abbr `ws`]) >>
  `!k g r. k < LENGTH ws /\ gen_access (roots_at ws k) (EL k ws) g r /\ ~visit_exempt (EL k ws) ==>
    gen_access (roots_at vs k) (EL k vs) g r /\ ~visit_exempt (EL k vs)` by
    (rpt gen_tac >> strip_tac >> `k < LENGTH vs` by decide_tac >>
     qpat_assum `LIST_REL _ vs ws` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     disch_then (qspec_then `k` mp_tac o CONJUNCT2) >> impl_tac >- first_assum ACCEPT_TAC >>
     qabbrev_tac `a = EL k vs` >> qabbrev_tac `b = EL k ws` >>
     PairCases_on `a` >> PairCases_on `b` >> fs[] >> strip_tac >>
     `MEM bb f.fn_blocks` by metis_tac[lookup_block_MEM] >>
     drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LIST_REL_EL_EQN, BETA_THM])
       af_block_slots >>
     `af_inst_image f a4 b4` by (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[]) >>
     metis_tac[af_gen_access,af_visit_exempt]) >>
  `!k g. gen_demanded ws k g ==> gen_demanded vs k g` by
    (simp[o2FmpLoweringHandoffDefsTheory.gen_demanded_def] >> metis_tac[]) >>
  qpat_x_assum `dyn_sep vs` mp_tac >> simp[o2FmpLoweringHandoffDefsTheory.dyn_sep_def] >> metis_tac[]
QED

Theorem bo_inserted_jnz_visits[local]:
  i.inst_opcode = JNZ /\ j.inst_opcode = JNZ /\ iz.inst_opcode = ISZERO /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction tb t.vs_inst_idx = SOME iz /\
  get_instruction tb (SUC t.vs_inst_idx) = SOME j ==>
  frame_visits p (trace_block p d fuel C f bb s) =
    [((p,d,i.inst_id),f,i,s)] /\
  frame_visits p (trace_block p e fuel C g tb t) =
    ((p,e,iz.inst_id),g,iz,t) ::
    (case step_inst fuel C iz t of
       OK u => [((p,e,j.inst_id),g,j,u with vs_inst_idx := SUC t.vs_inst_idx)]
     | _ => [])
Proof
  strip_tac >> conj_tac
  >- (qpat_assum `get_instruction bb s.vs_inst_idx = SOME i`
        (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
      Cases_on `step_inst fuel C i s` >> simp[is_terminator_def]) >>
  qpat_assum `get_instruction tb t.vs_inst_idx = SOME iz`
    (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  Cases_on `step_inst fuel C iz t` >> simp[is_terminator_def] >>
  rename1 `step_inst fuel C iz t = OK u` >>
  `get_instruction tb ((u with vs_inst_idx := SUC t.vs_inst_idx):venom_state).vs_inst_idx = SOME j` by simp[] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  Cases_on `step_inst fuel C j (u with vs_inst_idx := SUC t.vs_inst_idx)` >>
  simp[is_terminator_def]
QED

Triviality bo_jnz_pair:
  i.inst_opcode = JNZ /\ j.inst_opcode = JNZ /\ j.inst_outputs = i.inst_outputs ==>
  visit_pair_roots_ok (dyn_kept kept) Rt Rs (e,g,j,t) (d,f,i,s)
Proof
  strip_tac >>
  simp[visit_pair_roots_ok_def,dyn_alloc_site_def,gen_derived_root_def,
       mem_read_ops_def,mem_write_ops_def] >>
  rpt strip_tac >> irule dyn_set_prov_corr >> simp[]
QED

Theorem bo_inserted_jnz_visit_map[local]:
  i.inst_opcode = JNZ /\ j.inst_opcode = JNZ /\ j.inst_outputs = i.inst_outputs /\
  iz.inst_opcode = ISZERO /\ iz.inst_outputs = [tmp] /\ tmp NOTIN kept /\
  ~block_entry_visit g u /\
  visit_gap_ok (dyn_kept kept) [] (e,g,iz,t) [] (d,f,i,s) ==>
  dyn_visit_map_V (dyn_kept kept) Rt Rs [(d,f,i,s)]
    [(e,g,iz,t); (e',g,j,u)] ($= 0) (K 0)
Proof
  strip_tac >>
  `visit_gap_ok (dyn_kept kept) [(e,g,iz,t)] (e',g,j,u) [] (d,f,i,s)` by
    (qpat_x_assum `visit_gap_ok _ [] _ [] _` (mp_tac o REWRITE_RULE [visit_gap_ok_def,FOLDL]) >>
     simp[visit_gap_ok_def,visit_step_def,gen_step_def,dyn_alloc_site_def,gen_derived_root_def] >>
     simp[visit_roots_def] >> rpt strip_tac >> first_x_assum drule >> strip_tac >>
     fs[env_corr_def] >> rpt strip_tac >>
     `u' <> tmp` by metis_tac[] >> simp[FLOOKUP_set_prov]) >>
  `visit_pair_roots_ok (dyn_kept kept) (visit_roots (visit_step Rt (e,g,iz,t)) (e',g,j,u))
      (visit_roots Rs (d,f,i,s)) (e',g,j,u) (d,f,i,s)` by metis_tac[bo_jnz_pair] >>
  simp[dyn_visit_sim_roots_def,visit_stutter_ok_def,dyn_alloc_site_def,mem_read_ops_def,
       mem_write_ops_def,DECIDE ``n < 2 <=> n = 0 \/ n = 1``,
       DISJ_IMP_THM,FORALL_AND_THM,LEFT_AND_OVER_OR,RIGHT_AND_OVER_OR]
QED

Triviality bo_jnz_window:
  j.inst_opcode = JNZ /\ read_window_anchored (xs ++ [j]) k m ==>
  read_window_anchored (xs ++ ys) k m /\ m < LENGTH xs
Proof
  strip_tac >>
  `!i. i < LENGTH (xs ++ [j]) /\
    (pure_decode_opcode (EL i (xs ++ [j])).inst_opcode \/
     MEM (EL i (xs ++ [j])).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
    i < LENGTH xs` by
    (rpt strip_tac >> Cases_on `i < LENGTH xs` >> fs[EL_APPEND_EQN] >>
     `i = LENGTH xs` by decide_tac >> gvs[] >>
     metis_tac[read_window_opcode_facts,is_terminator_def]) >>
  conj_tac
  >- (mp_tac (Q.INST [`offset` |-> `0`,`lo` |-> `0`,`hi` |-> `LENGTH xs`,
        `xs` |-> `xs ++ [j]`,`ys` |-> `xs ++ ys`]
        readWindowTransportTheory.read_window_anchored_interval) >>
      fs[EL_APPEND1] >> metis_tac[]) >>
  fs[read_window_anchored_def] >> metis_tac[]
QED

Triviality bo_common_pair:
  state_equiv mask s t /\ inst_wf i /\ i.inst_opcode <> DRET /\
  set i.inst_outputs SUBSET kept /\
  (!v. MEM (Var v) i.inst_operands ==> v IN kept /\ v NOTIN mask) /\
  (decode_read_at f i s ==> decode_read_at g i t) /\
  (in_revert_forward f s ==> in_revert_forward g t) ==>
  visit_pair_roots_ok (dyn_kept kept) Rt Rs (e,g,i,t) (d,f,i,s) /\
  (visit_stutter_ok (d,f,i,s) ==> visit_stutter_ok (e,g,i,t))
Proof
  strip_tac >>
  `!op. MEM op i.inst_operands ==> eval_operand op t = eval_operand op s` by
    (Cases >> simp[eval_operand_def] >> rpt strip_tac >>
     metis_tac[eval_operand_def,stateEquivProofsTheory.eval_operand_equiv]) >>
  `s.vs_fmp = t.vs_fmp` by fs[state_equiv_def,execution_equiv_def] >>
  `dyn_alloc_site i t = dyn_alloc_site i s` by
    (simp[dyn_alloc_site_def] >> IF_CASES_TAC >> simp[] >>
     Cases_on `i.inst_operands` >> simp[] >>
     rename1 `i.inst_operands = a::as` >> Cases_on `as` >> simp[] >>
     rename1 `i.inst_operands = a::b::bs` >> Cases_on `bs` >> simp[]) >>
  `source_memory_read_ranges i t = source_memory_read_ranges i s /\
   source_memory_write_ranges i t = source_memory_write_ranges i s` by
    (mp_tac (Q.INST [`f` |-> `I`] keep2_ranges_map) >> simp[]) >>
  conj_tac >| [ALL_TAC, simp[visit_stutter_ok_def]] >>
  mp_tac (Q.INST [`e'` |-> `e`,`f'` |-> `g`,`e` |-> `d`,`f` |-> `f`] dyn_kept_visit_pair) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[visit_pair_ok_def,visit_pair_roots_ok_def] >> metis_tac[]
QED

Triviality bo_common_exempt:
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME c /\
  state_equiv mask s t /\ bb_well_formed b /\
  (!i v. MEM i b.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN mask) /\
  (b = c \/ ?xs j ys. b.bb_instructions = xs ++ [j] /\ j.inst_opcode = JNZ /\
    c.bb_instructions = xs ++ ys) ==>
  (decode_read_at f i s ==> decode_read_at g i t) /\
  (in_revert_forward f s ==> in_revert_forward g t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx` by fs[state_equiv_def] >>
  conj_tac
  >- (disch_tac >> irule readWindowTransportTheory.decode_read_at_transport_same_window >>
      qexistsl_tac [`b`,`c`,`f`,`mask`,`s`] >>
      qpat_x_assum `b = c \/ _` strip_assume_tac >>
      fs[state_equiv_def]
      >- (conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
          `t.vs_inst_idx <= m` by fs[read_window_anchored_def] >>
          `t.vs_inst_idx + (m - t.vs_inst_idx) = m` by decide_tac >> simp[]) >>
      conj_tac >- first_assum ACCEPT_TAC >> gen_tac >> strip_tac >>
      `t.vs_inst_idx <= m` by fs[read_window_anchored_def] >>
      `t.vs_inst_idx + (m - t.vs_inst_idx) = m` by decide_tac >> simp[] >>
      drule_all bo_jnz_window >> disch_then (qspec_then `ys` strip_assume_tac) >> simp[] >> rpt strip_tac >>
      `j' + t.vs_inst_idx < LENGTH xs` by decide_tac >> simp[EL_APPEND1]) >>
  qpat_x_assum `b = c \/ _` strip_assume_tac >> fs[in_revert_forward_def] >>
  `FRONT b.bb_instructions = xs` by simp[FRONT_APPEND] >>
  `!k z. get_instruction b k = SOME z ==> z.inst_opcode <> REVERT` by
    (drule simplifyCfgStructTheory.bb_well_formed_front_nonterminators >>
     simp[EVERY_EL,get_instruction_def,EL_APPEND_EQN] >> rpt strip_tac >>
     Cases_on `k < LENGTH xs` >> fs[] >- metis_tac[is_terminator_def] >>
     `k = LENGTH xs` by decide_tac >> gvs[]) >>
  simp[contextCodegenRelTheory.revert_forward_at_def,contextCodegenRelTheory.revert_forward_pair_def] >>
  metis_tac[]
QED

Triviality bo_phi_roots_corr:
  !ps E' E.
    (!i v. MEM i ps /\ MEM (Var v) i.inst_operands ==> v IN kept) /\
    env_corr (dyn_kept kept) G E' E ==>
    env_corr (dyn_kept kept) G (phis_roots prev E' ps) (phis_roots prev E ps)
Proof
  Induct >> simp[phis_roots_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_roots_def] >>
  irule dyn_set_prov_corr >> simp[] >>
  conj_tac >- (Cases_on `prev` >> simp[phi_root_def] >>
    Cases_on `resolve_phi x h.inst_operands` >> simp[] >>
    rename1 `resolve_phi _ _ = SOME op` >> Cases_on `op` >>
    fs[op_root_def,env_corr_def] >> metis_tac[resolve_phi_MEM_el]) >>
  metis_tac[]
QED

Theorem bo_empty_gap:
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME c /\
  s.vs_inst_idx = t.vs_inst_idx /\ s.vs_prev_bb = t.vs_prev_bb /\
  phi_prefix_length b.bb_instructions = phi_prefix_length c.bb_instructions /\
  TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions =
    TAKE (phi_prefix_length c.bb_instructions) c.bb_instructions /\
  (!i v. MEM i b.bb_instructions /\ MEM (Var v) i.inst_operands ==> v IN kept) ==>
  visit_gap_ok (dyn_kept kept) [] (e,g,j,t) [] (d,f,i,s)
Proof
  strip_tac >> simp[visit_gap_ok_def,visit_roots_def,block_entry_visit_def,entry_roots_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  PURE_ONCE_REWRITE_TAC [phis_roots_take_prefix] >> simp[] >>
  irule bo_phi_roots_corr >> simp[] >> metis_tac[MEM_TAKE]
QED

Overload bo_end_map[local] = ``\V Rt Rs us ws.
  ?St m. dyn_visit_map_V V Rt Rs us ws St m /\
    (ws = [] <=> us = []) /\
    (ws <> [] ==> ~St (LENGTH ws - 1) /\ SUC (m (LENGTH ws - 1)) = LENGTH us)``

Triviality bo_end_map_append:
  bo_end_map V Rt Rs us xs /\
  bo_end_map V (FOLDL visit_step Rt xs) (FOLDL visit_step Rs us) vs ys ==>
  bo_end_map V Rt Rs (us ++ vs) (xs ++ ys)
Proof
  strip_tac >> Cases_on `xs = []`
  >- (gvs[] >> qexistsl_tac [`St'`,`m'`] >> simp[] >> metis_tac[]) >>
  Cases_on `ys = []` >- (gvs[] >> qexistsl_tac [`St`,`m`] >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`\j. if j < LENGTH xs then St j else St' (j - LENGTH xs)`,
    `\j. if j < LENGTH xs then m j else LENGTH us + m' (j - LENGTH xs)`] >>
  `LENGTH xs <= LENGTH xs + LENGTH ys - 1 /\
   LENGTH xs + LENGTH ys - 1 - LENGTH xs = LENGTH ys - 1`
    by (Cases_on `ys` >> fs[]) >>
  simp[] >> conj_tac
  >- (mp_tac (Q.INST [`R0'` |-> `Rt`,`R0` |-> `Rs`,`St1` |-> `St`,`St2` |-> `St'`,`n` |-> `m'`] dyn_visit_map_V_append) >>
      simp[] >> metis_tac[]) >>
  fs[] >> decide_tac
QED

Triviality bo_end_map_single:
  visit_pair_roots_ok V (visit_roots Rt w) (visit_roots Rs v) w v /\
  visit_gap_ok V [] w [] v /\
  (visit_stutter_ok v ==> visit_stutter_ok w) ==>
  bo_end_map V Rt Rs [v] [w]
Proof
  strip_tac >> qexistsl_tac [`K F`,`K 0`] >> simp[dyn_visit_sim_roots_def,DECIDE ``n < 1 <=> n = 0``]
QED

Triviality bo_common_prefix_visit_map:
  (!s t Rt Rs. A s t /\ DROP s.vs_inst_idx b.bb_instructions = bt /\
    DROP t.vs_inst_idx c.bb_instructions = ct ==>
    bo_end_map V Rt Rs (frame_visits p (trace_block p d fuel X f b s))
      (frame_visits p (trace_block p e fuel X g c t))) /\
  (!s t i. A s t /\ get_instruction b s.vs_inst_idx = SOME i /\
    get_instruction c t.vs_inst_idx = SOME i ==>
    (!Rt Rs. bo_end_map V Rt Rs [((p,d,i.inst_id),f,i,s)] [((p,e,i.inst_id),g,i,t)]) /\
    lift_result B E E (step_inst fuel X i s) (step_inst fuel X i t)) /\
  (!s t u v i. A s t /\ B u v /\ step_inst fuel X i s = OK u /\
    step_inst fuel X i t = OK v /\ ~is_terminator i.inst_opcode ==>
    A (u with vs_inst_idx := SUC s.vs_inst_idx) (v with vs_inst_idx := SUC t.vs_inst_idx)) ==>
  !xs s t Rt Rs. A s t /\ DROP s.vs_inst_idx b.bb_instructions = xs ++ bt /\
    DROP t.vs_inst_idx c.bb_instructions = xs ++ ct ==>
    bo_end_map V Rt Rs (frame_visits p (trace_block p d fuel X f b s))
      (frame_visits p (trace_block p e fuel X g c t))
Proof
  strip_tac >> Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  fs[] >> qpat_x_assum `DROP s.vs_inst_idx _ = _` (strip_assume_tac o MATCH_MP get_instruction_drop) >>
  qpat_x_assum `DROP t.vs_inst_idx _ = _` (strip_assume_tac o MATCH_MP get_instruction_drop) >>
  qpat_x_assum `!s t i. _ ==> _` (qspecl_then [`s`,`t`,`h`] mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `get_instruction b _ = _`
    (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  qpat_assum `get_instruction c _ = _`
    (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  Cases_on `step_inst fuel X h s` >> Cases_on `step_inst fuel X h t` >>
  fs[lift_result_def] >> Cases_on `is_terminator h.inst_opcode` >> simp[] >>
  rename1 `step_inst fuel X h s = OK u` >> rename1 `step_inst fuel X h t = OK v` >>
  qpat_x_assum `!s t Rt Rs. _ /\ DROP s.vs_inst_idx _ = xs ++ bt /\ _ ==> _`
    (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,`v with vs_inst_idx := SUC t.vs_inst_idx`,
      `visit_step Rt ((p,e,h.inst_id),g,h,t)`,`visit_step Rs ((p,d,h.inst_id),f,h,s)`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> disch_tac >>
  mp_tac (Q.INST [`xs` |-> `[((p,e,h.inst_id),g,h,t)]`,
    `us` |-> `[((p,d,h.inst_id),f,h,s)]`,
    `vs` |-> `frame_visits p (trace_block p d fuel X f b (u with vs_inst_idx := SUC s.vs_inst_idx))`,
    `ys` |-> `frame_visits p (trace_block p e fuel X g c (v with vs_inst_idx := SUC t.vs_inst_idx))`]
    bo_end_map_append) >> PURE_REWRITE_TAC [APPEND,FOLDL] >>
  impl_tac >- (conj_tac >- simp[] >> first_assum ACCEPT_TAC) >> simp[]
QED

Overload bo_block_states[local] = ``\mask f g b c s t.
  state_equiv mask s t /\ lookup_block s.vs_current_bb f.fn_blocks = SOME b /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME c``

Theorem bo_common_block_visit_map[local]:
  bo_block_states mask f g b c s t /\ bb_well_formed b /\
  (!i. MEM i b.bb_instructions ==> inst_wf i /\ i.inst_opcode <> DRET /\
    set i.inst_outputs SUBSET kept /\
    !v. MEM (Var v) i.inst_operands ==> v IN kept /\ v NOTIN mask) /\
  (b = c \/ ?pre j ys. b.bb_instructions = pre ++ [j] /\ j.inst_opcode = JNZ /\
    c.bb_instructions = pre ++ ys) /\
  phi_prefix_length b.bb_instructions = phi_prefix_length c.bb_instructions /\
  TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions =
    TAKE (phi_prefix_length c.bb_instructions) c.bb_instructions /\
  DROP s.vs_inst_idx b.bb_instructions = xs ++ bt /\
  DROP t.vs_inst_idx c.bb_instructions = xs ++ ct /\
  (!s t Rt Rs. bo_block_states mask f g b c s t /\
    DROP s.vs_inst_idx b.bb_instructions = bt /\ DROP t.vs_inst_idx c.bb_instructions = ct ==>
    bo_end_map (dyn_kept kept) Rt Rs (frame_visits p (trace_block p d fuel X f b s))
      (frame_visits p (trace_block p e fuel X g c t))) ==>
  bo_end_map (dyn_kept kept) Rt Rs (frame_visits p (trace_block p d fuel X f b s))
    (frame_visits p (trace_block p e fuel X g c t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  match_mp_tac (Q.SPECL [`xs`,`s`,`t`,`Rt`,`Rs`]
    (MP_CANON (Q.INST [`A` |-> `bo_block_states mask f g b c`,
      `B` |-> `state_equiv mask`,`E` |-> `execution_equiv mask`,`V` |-> `dyn_kept kept`] bo_common_prefix_visit_map))) >>
  BETA_TAC >> asm_simp_tac bool_ss [] >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
      `MEM i b.bb_instructions` by
        (qpat_x_assum `get_instruction b _ = SOME i` mp_tac >>
         simp_tac (srw_ss()) [get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
      qpat_assum `!i. MEM i b.bb_instructions ==> _` (drule_then strip_assume_tac) >>
      conj_tac
      >- (rpt gen_tac >>
          rename1 `bo_end_map _ _ _ [((p,src_id,i.inst_id),f,i,u)] [((p,tar_id,i.inst_id),g,i,v)]` >>
          `!j x. MEM j b.bb_instructions /\ MEM (Var x) j.inst_operands ==> x NOTIN mask` by metis_tac[] >>
          `(decode_read_at f i u ==> decode_read_at g i v) /\
            (in_revert_forward f u ==> in_revert_forward g v)`
            by (match_mp_tac bo_common_exempt >> asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
          mp_tac (BETA_RULE (Q.INST [`s` |-> `u`,`t` |-> `v`,
            `d` |-> `(p,src_id,i.inst_id)`,`e` |-> `(p,tar_id,i.inst_id)`,
            `Rt` |-> `visit_roots Rt ((p,tar_id,i.inst_id),g,i,v)`,
            `Rs` |-> `visit_roots Rs ((p,src_id,i.inst_id),f,i,u)`] bo_common_pair)) >>
          impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
          irule (BETA_RULE bo_end_map_single) >> asm_simp_tac bool_ss [] >>
          irule (BETA_RULE bo_empty_gap) >>
          `u.vs_inst_idx = v.vs_inst_idx /\ u.vs_prev_bb = v.vs_prev_bb`
            by fs[state_equiv_def] >>
          simp[] >> metis_tac[]) >>
      irule execEquivParamPropsTheory.step_inst_preserves_R >>
      simp[state_equiv_execution_equiv_valid_state_rel] >> metis_tac[state_equiv_lookup]) >>
  rpt strip_tac >> imp_res_tac venomInstPropsTheory.step_preserves_control_flow >>
  fs[] >> metis_tac[execEquivProofsTheory.state_equiv_inst_idx,state_equiv_def]
QED

val bo_tail_visit_map_term = ``
  !mask f g b c s t i j kept Rt Rs p d e fuel C.
    bo_block_states mask f g b c s t /\
    (!i v. MEM i b.bb_instructions /\ MEM (Var v) i.inst_operands ==> v IN kept) /\
    phi_prefix_length b.bb_instructions = phi_prefix_length c.bb_instructions /\
    TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions =
      TAKE (phi_prefix_length c.bb_instructions) c.bb_instructions /\
    i.inst_opcode = JNZ /\ j.inst_opcode = JNZ /\
    i.inst_outputs = [] /\ j.inst_outputs = [] /\
    DROP s.vs_inst_idx b.bb_instructions = [i] /\
    (DROP t.vs_inst_idx c.bb_instructions = [j] \/
     ?iz tmp. DROP t.vs_inst_idx c.bb_instructions = [iz;j] /\
       iz.inst_opcode = ISZERO /\ iz.inst_outputs = [tmp] /\ tmp NOTIN kept) ==>
    bo_end_map (dyn_kept kept) Rt Rs (frame_visits p (trace_block p d fuel C f b s))
      (frame_visits p (trace_block p e fuel C g c t))
``

Triviality bo_jnz_visit:
  i.inst_opcode = JNZ /\ get_instruction b s.vs_inst_idx = SOME i ==>
  frame_visits p (trace_block p d fuel C f b s) = [((p,d,i.inst_id),f,i,s)]
Proof
  strip_tac >>
  drule_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] SUBST1_TAC)
    o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  Cases_on `step_inst fuel C i s` >> simp[is_terminator_def]
QED

Triviality bo_iszero_jnz_pair:
  i.inst_opcode = JNZ /\ i.inst_outputs = [] /\
  iz.inst_opcode = ISZERO /\ iz.inst_outputs = [tmp] /\ tmp NOTIN kept ==>
  visit_pair_roots_ok (dyn_kept kept) Rt Rs (e,g,iz,t) (d,f,i,s)
Proof
  strip_tac >>
  simp[visit_pair_roots_ok_def,dyn_alloc_site_def,mem_read_ops_def,mem_write_ops_def,
    gen_derived_root_def,env_corr_def,FLOOKUP_set_prov] >>
  metis_tac[]
QED

Theorem bo_tail_visit_map[local]:
  ^bo_tail_visit_map_term
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  `s.vs_inst_idx = t.vs_inst_idx /\ s.vs_prev_bb = t.vs_prev_bb` by fs[state_equiv_def] >>
  `!a. visit_gap_ok (dyn_kept kept) [] ((p,e,a.inst_id),g,a,t) [] ((p,d,i.inst_id),f,i,s)` by
    (rpt gen_tac >> irule (BETA_RULE bo_empty_gap) >> simp[] >> first_assum ACCEPT_TAC) >>
  imp_res_tac get_instruction_drop >>
  qpat_x_assum `DROP t.vs_inst_idx _ = _ \/ _` strip_assume_tac
  >- (imp_res_tac get_instruction_drop >>
      mp_tac bo_jnz_visit >>
      mp_tac (Q.INST [`b` |-> `c`,`s` |-> `t`,`i` |-> `j`,
        `d` |-> `e`,`f` |-> `g`] bo_jnz_visit) >> asm_simp_tac bool_ss [] >>
      disch_then SUBST1_TAC >> disch_then SUBST1_TAC >>
      irule (BETA_RULE bo_end_map_single) >>
      simp[bo_jnz_pair,visit_stutter_ok_def,dyn_alloc_site_def,mem_read_ops_def,mem_write_ops_def]) >>
  imp_res_tac get_instruction_drop >>
  `get_instruction c (SUC t.vs_inst_idx) = SOME j` by metis_tac[get_instruction_drop] >>
  mp_tac (Q.INST [`bb` |-> `b`,`tb` |-> `c`] bo_inserted_jnz_visits) >> asm_simp_tac bool_ss [] >>
  disch_then (map_every SUBST1_TAC o CONJUNCTS) >>
  Cases_on `step_inst fuel C iz t` >> simp_tac bool_ss [exec_result_case_def]
  >- (rename1 `step_inst fuel C iz t = OK u` >>
      `phi_prefix_length c.bb_instructions <= t.vs_inst_idx` by
        (irule blockPrefixEquivTheory.phi_prefix_length_non_phi >> fs[get_instruction_def,AllCaseEqs()]) >>
      `u.vs_current_bb = t.vs_current_bb` by
        (drule venomInstPropsTheory.step_preserves_control_flow >> simp[is_terminator_def]) >>
      `~block_entry_visit g (u with vs_inst_idx := SUC t.vs_inst_idx)` by
        (simp[block_entry_visit_def] >> decide_tac) >>
      `dyn_visit_map_V (dyn_kept kept) Rt Rs [((p,d,i.inst_id),f,i,s)]
        [((p,e,iz.inst_id),g,iz,t); ((p,e,j.inst_id),g,j,u with vs_inst_idx := SUC t.vs_inst_idx)]
        ($= 0) (K 0)` by
        (irule (BETA_RULE bo_inserted_jnz_visit_map) >> asm_simp_tac bool_ss [] >> simp[]) >>
      qexistsl_tac [`($= 0)`,`K 0`] >>
      simp[]) >>
  irule (BETA_RULE bo_end_map_single) >>
  simp[bo_iszero_jnz_pair,visit_stutter_ok_def,dyn_alloc_site_def,mem_read_ops_def,mem_write_ops_def]
QED

Triviality bo_empty_block_visits:
  DROP s.vs_inst_idx b.bb_instructions = [] ==>
  frame_visits p (trace_block p d fuel C f b s) = []
Proof
  strip_tac >>
  `get_instruction b s.vs_inst_idx = NONE` by
    (simp[get_instruction_def] >> fs[DROP_EQ_NIL]) >>
  simp[Once dftGasFromListTraceDefsTheory.trace_defs,frame_visits_def]
QED

Theorem bo_rewrite_block_visit_map[local]:
  bo_block_states mask f g b c s t /\ bb_well_formed b /\
  (!i. MEM i b.bb_instructions ==> inst_wf i /\ i.inst_opcode <> DRET /\
    set i.inst_outputs SUBSET kept /\
    !v. MEM (Var v) i.inst_operands ==> v IN kept /\ v NOTIN mask) /\
  DISJOINT mask kept /\ bo_block_rewrite f mask b c /\
  s.vs_inst_idx = phi_prefix_length b.bb_instructions ==>
  bo_end_map (dyn_kept kept) Rt Rs (frame_visits p (trace_block p d fuel C f b s))
    (frame_visits p (trace_block p e fuel C g c t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_equiv_def] >>
  drule bo_rewrite_phi_prefix >> strip_tac >>
  `TAKE (phi_prefix_length b.bb_instructions) b.bb_instructions =
    TAKE (phi_prefix_length c.bb_instructions) c.bb_instructions` by
    (simp[LIST_EQ_REWRITE,LENGTH_TAKE_EQ,phi_prefix_length_le,EL_TAKE] >> metis_tac[]) >>
  Cases_on `c = b`
  >- (gvs[] >> mp_tac (BETA_RULE (Q.INST [`xs` |-> `DROP s.vs_inst_idx b.bb_instructions`,
        `bt` |-> `[]:instruction list`,`ct` |-> `[]:instruction list`,`c` |-> `b`, `X` |-> `C`]
        bo_common_block_visit_map)) >>
      impl_tac >- (asm_simp_tac bool_ss [APPEND_NIL] >> rpt gen_tac >> strip_tac >>
        simp[bo_empty_block_visits,dyn_visit_sim_roots_def] >> metis_tac[]) >> simp[]) >>
  qpat_x_assum `bo_block_rewrite _ _ _ _` mp_tac >> simp[bo_block_rewrite_def] >>
  strip_tac >>
  qabbrev_tac `pre = FRONT b.bb_instructions` >>
  qabbrev_tac `i = LAST b.bb_instructions` >>
  `b.bb_instructions = pre ++ [i]` by fs[Abbr `pre`,Abbr `i`,APPEND_FRONT_LAST,NULL_EQ] >>
  `i.inst_outputs = []` by
    (qpat_x_assum `!i. MEM i b.bb_instructions ==> _` (qspec_then `i` mp_tac) >>
     simp[inst_wf_def]) >>
  `phi_prefix_length b.bb_instructions <= LENGTH pre` by
    (fs[] >> irule blockPrefixEquivTheory.phi_prefix_length_non_phi >> simp[EL_APPEND_EQN]) >>
  qmatch_asmsub_abbrev_tac `c = b with bb_instructions := pre ++ ys` >>
  `c.bb_instructions = pre ++ ys` by fs[] >>
  `?j. j.inst_opcode = JNZ /\ j.inst_outputs = [] /\
    (ys = [j] \/ ?iz tmp. ys = [iz;j] /\ iz.inst_opcode = ISZERO /\
        iz.inst_outputs = [tmp] /\ tmp NOTIN kept)` by
    (fs[Abbr `ys`,pred_setTheory.IN_DISJOINT] >> metis_tac[]) >>
  `phi_prefix_length (pre ++ [i]) <= LENGTH pre` by metis_tac[] >>
  `t.vs_inst_idx = phi_prefix_length b.bb_instructions` by metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`xs` |-> `DROP (phi_prefix_length b.bb_instructions) pre`,
    `bt` |-> `[i]`,`ct` |-> `ys`,`X` |-> `C`] bo_common_block_visit_map)) >>
  (impl_tac
   >- (asm_simp_tac bool_ss [] >> simp[DROP_APPEND1] >> rpt conj_tac
       >- (rpt strip_tac >> fs[] >> metis_tac[]) >>
       rpt gen_tac >> strip_tac >> irule (BETA_RULE (SPEC_ALL bo_tail_visit_map)) >>
       asm_simp_tac bool_ss [] >> metis_tac[]) >>
   simp[])
QED

val bo_function_visit_map_term = ``
  !fuel C f g s t mask Rt Rs p d e.
    wf_ssa f /\ wf_function f /\ fn_inst_wf f /\
    EVERY (\i. i.inst_opcode <> DRET) (fn_insts f) /\
    DISJOINT mask (set (fn_ir_vars f)) /\
    LIST_REL (bo_block_rewrite f mask) f.fn_blocks g.fn_blocks /\
    boundary_state f (bo_iszero_fact f) s /\ state_equiv mask s t ==>
    bo_end_map (dyn_kept (set (fn_ir_vars f))) Rt Rs
      (frame_visits p (trace_blocks p d fuel C f s))
      (frame_visits p (trace_blocks p e fuel C g t))
``

Triviality bo_source_vars:
  DISJOINT mask (set (fn_ir_vars f)) /\
  MEM b f.fn_blocks /\ MEM i b.bb_instructions ==>
  set i.inst_outputs SUBSET set (fn_ir_vars f) /\
  !v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars f) /\ v NOTIN mask
Proof
  simp[pred_setTheory.SUBSET_DEF,pred_setTheory.IN_DISJOINT] >>
  metis_tac[fn_ir_vars_member,operand_var_in_inst_uses]
QED

Theorem bo_function_visit_map[local]:
  ^bo_function_visit_map_term
Proof
  Induct >- simp[frame_visits_def,dyn_visit_sim_roots_def] >>
  rpt gen_tac >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by fs[state_equiv_def] >>
  qspecl_then [`f.fn_blocks`,`g.fn_blocks`,`bo_block_rewrite f mask`,`s.vs_current_bb`] mp_tac
    branchOptCheckProofsTheory.lookup_block_LIST_REL >>
  impl_tac >- (simp[] >> metis_tac[bo_block_rewrite_label]) >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      fs[frame_visits_def,dyn_visit_sim_roots_def]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  qpat_x_assum `!b. SOME _ = SOME b ==> _` (qspec_then `b` mp_tac) >> simp[] >> strip_tac >>
  rename1 `bo_block_rewrite f mask b c` >>
  `!bb i v. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
      v NOTIN mask` by metis_tac[bo_source_vars] >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==> x NOTIN mask)
    b.bb_instructions` by (simp[EVERY_MEM] >> metis_tac[]) >>
  drule bo_rewrite_phi_prefix >> strip_tac >>
  `eval_phis t c.bb_instructions = eval_phis t b.bb_instructions` by
    (irule eval_phis_same_phi_prefix >> simp[]) >>
  qspecl_then [`s`,`b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >| [ALL_TAC,
      qspecl_then [`t`,`b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
      >- metis_tac[eval_phis_state_equiv,state_equiv_sym,exec_result_distinct] >>
      PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[frame_visits_def,dyn_visit_sim_roots_def]] >>
  rename1 `eval_phis s b.bb_instructions = OK u` >>
  drule_all eval_phis_state_equiv >> strip_tac >>
  rename1 `eval_phis t b.bb_instructions = OK v` >>
  qabbrev_tac `u' = u with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  qabbrev_tac `v' = v with vs_inst_idx := phi_prefix_length c.bb_instructions` >>
  mp_tac (BETA_RULE (Q.INST [`kept` |-> `set (fn_ir_vars f)`,`s` |-> `u'`,
    `t` |-> `v'`,`d` |-> `SUC d`,`e` |-> `SUC e`] bo_rewrite_block_visit_map)) >>
  impl_tac >-
    (fs[Abbr `u'`,Abbr `v'`,execEquivProofsTheory.state_equiv_inst_idx] >> rpt conj_tac
     >- metis_tac[eval_phis_preserves_current_bb]
     >- metis_tac[eval_phis_preserves_current_bb]
     >~ [`bb_well_formed b`] >- metis_tac[wf_function_bb_well_formed] >>
     gen_tac >> disch_tac >> rpt conj_tac
     >- (qpat_x_assum `fn_inst_wf f` mp_tac >> simp[fn_inst_wf_def] >> metis_tac[])
     >- (`MEM i (fn_insts f)` by
           (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> qexists_tac `b` >> simp[]) >>
         fs[EVERY_MEM]) >>
     drule_all bo_source_vars >> simp[]) >>
  disch_then ASSUME_TAC >>
  `lift_result (state_equiv mask) (execution_equiv mask) (execution_equiv mask)
    (run_block fuel C b s) (run_block fuel C c t)` by
    (irule bo_run_block_cross_sim >> simp[] >> qexists_tac `f` >> simp[] >> first_assum ACCEPT_TAC) >>
  `run_block fuel C b s = exec_block fuel C b u' /\
    run_block fuel C c t = exec_block fuel C c v'` by
    (conj_tac >> simp[Once run_block_def,Abbr `u'`,Abbr `v'`]) >>
  mp_tac (Q.INST [`fn` |-> `f`,`bb` |-> `b`,`n` |-> `fuel`,`ctx` |-> `C`,
    `t` |-> `u'`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered) >>
  impl_tac >- simp[Abbr `u'`] >> disch_then SUBST1_TAC >>
  mp_tac (Q.INST [`fn` |-> `g`,`bb` |-> `c`,`n` |-> `fuel`,`ctx` |-> `C`,
    `s` |-> `t`,`d` |-> `e`,`u` |-> `v`,`t` |-> `v'`]
    o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered) >>
  impl_tac >- simp[Abbr `v'`] >> disch_then SUBST1_TAC >>
  qpat_x_assum `run_block fuel C b s = _` (PURE_REWRITE_TAC o single o GSYM) >>
  qpat_x_assum `run_block fuel C c t = _` (PURE_REWRITE_TAC o single o GSYM) >>
  Cases_on `run_block fuel C b s` >> Cases_on `run_block fuel C c t` >>
  qpat_x_assum `lift_result _ _ _ _ _` (mp_tac o REWRITE_RULE [lift_result_def]) >>
  simp_tac bool_ss [exec_result_case_def,APPEND_NIL] >> REPEAT DISCH_TAC
  >- (rename1 `run_block fuel C b s = OK w` >>
    rename1 `run_block fuel C c t = OK z` >>
    `~w.vs_halted /\ ~z.vs_halted` by metis_tac[run_block_OK_not_halted] >>
    `fn_local_fact f (bo_iszero_fact f)` by simp[bo_iszero_local_fact] >>
    `boundary_state f (bo_iszero_fact f) w` by (drule_all boundary_state_block >> simp[]) >>
    asm_simp_tac bool_ss [] >> irule (BETA_RULE bo_end_map_append) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    first_x_assum irule >> simp[] >> qexists_tac `mask` >> simp[]) >>
  first_assum ACCEPT_TAC
QED

(* A separate visit projection for accesses and calls. *)
Overload bo_access[local] = ``\i u. source_memory_read_ranges i u <> [] \/
  source_memory_write_ranges i u <> [] \/ i.inst_opcode = INVOKE``

Overload bo_access_visits[local] = ``\mask f g vs ws.
  !e i u. MEM (e,g,i,u) ws /\ bo_access i u ==>
    ?d v. MEM (d,f,i,v) vs /\ state_equiv mask v u /\
      (mem_check_exempt f i v ==> mem_check_exempt g i u)``

Triviality bo_accessless_tail:
  !xs t. DROP t.vs_inst_idx c.bb_instructions = xs /\
    EVERY (\i. !u. ~bo_access i u) xs ==>
    !e i u. MEM (e,g,i,u) (frame_visits p (trace_block p d fuel C g c t)) ==>
    ~bo_access i u
Proof
  Induct >- simp[bo_empty_block_visits] >> rpt gen_tac >> strip_tac >>
  drule get_instruction_drop >> strip_tac >>
  qpat_assum `get_instruction c _ = SOME h`
    (fn th => PURE_ONCE_REWRITE_TAC [MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block th]) >>
  Cases_on `step_inst fuel C h t` >> simp[] >>
  Cases_on `is_terminator h.inst_opcode` >> simp[] >> rpt strip_tac >>
  gvs[] >> rename1 `step_inst fuel C h t = OK w` >>
  qpat_x_assum `!t'. _ ==> _` (qspec_then `w with vs_inst_idx := SUC t.vs_inst_idx` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality bo_access_prefix:
  bb_well_formed b /\
  (!i v. MEM i b.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN mask) /\
  (b = c \/ ?pre j ys. b.bb_instructions = pre ++ [j] /\ j.inst_opcode = JNZ /\
    c.bb_instructions = pre ++ ys) /\
  EVERY (\i. !u. ~bo_access i u) ct ==>
  !xs s t. bo_block_states mask f g b c s t /\
    DROP s.vs_inst_idx b.bb_instructions = xs ++ bt /\
    DROP t.vs_inst_idx c.bb_instructions = xs ++ ct ==>
    bo_access_visits mask f g (frame_visits p (trace_block p d fuel C f b s))
      (frame_visits p (trace_block p e fuel C g c t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Induct >- (simp[] >> metis_tac[bo_accessless_tail]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  RULE_ASSUM_TAC (REWRITE_RULE [APPEND]) >> qpat_x_assum `DROP s.vs_inst_idx b.bb_instructions = h::_` (strip_assume_tac o MATCH_MP get_instruction_drop) >>
  qpat_x_assum `DROP t.vs_inst_idx c.bb_instructions = h::_` (strip_assume_tac o MATCH_MP get_instruction_drop) >>
  `MEM h b.bb_instructions` by
    (qpat_assum `get_instruction b _ = SOME h` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `(decode_read_at f h s ==> decode_read_at g h t) /\
    (in_revert_forward f s ==> in_revert_forward g t)` by metis_tac[bo_common_exempt] >>
  `mem_check_exempt f h s ==> mem_check_exempt g h t` by (simp[mem_check_exempt_def] >> metis_tac[]) >>
  `lift_result (state_equiv mask) (execution_equiv mask) (execution_equiv mask)
    (step_inst fuel C h s) (step_inst fuel C h t)` by
    (irule execEquivParamPropsTheory.step_inst_preserves_R >>
     simp[state_equiv_execution_equiv_valid_state_rel] >> metis_tac[state_equiv_lookup]) >>
  mp_tac (Q.INST [`bb` |-> `b`,`s` |-> `s`,`fn` |-> `f`,`ctx` |-> `C`,
    `inst` |-> `h`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  mp_tac (Q.INST [`bb` |-> `c`,`s` |-> `t`,`fn` |-> `g`,`ctx` |-> `C`,`d` |-> `e`,
    `inst` |-> `h`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
  impl_tac >- metis_tac[] >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  Cases_on `step_inst fuel C h s` >> Cases_on `step_inst fuel C h t` >>
  fs[lift_result_def] >> Cases_on `is_terminator h.inst_opcode` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  FIRST [qexistsl_tac [`(p,d,h.inst_id)`,`s`] >> simp[] >> NO_TAC,
    qexists_tac `s` >> simp[] >> NO_TAC,
    (rename1 `step_inst fuel C h s = OK w` >> rename1 `step_inst fuel C h t = OK z` >>
     qpat_x_assum `!s'' t'. _ ==> _`
       (qspecl_then [`w with vs_inst_idx := SUC s.vs_inst_idx`,
         `z with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
     impl_tac >- (imp_res_tac venomInstPropsTheory.step_preserves_control_flow >>
       fs[execEquivProofsTheory.state_equiv_inst_idx,state_equiv_def,execution_equiv_def,lookup_var_def,stateFrameTheory.execution_frame_def] >> metis_tac[]) >>
     simp[] >> metis_tac[])]
QED

Triviality bo_access_block:
  bo_block_states mask f g b c s t /\ bb_well_formed b /\
  (!i v. MEM i b.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN mask) /\
  bo_block_rewrite f mask b c /\
  s.vs_inst_idx = phi_prefix_length b.bb_instructions ==>
  bo_access_visits mask f g (frame_visits p (trace_block p d fuel C f b s))
    (frame_visits p (trace_block p e fuel C g c t))
Proof
  disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[state_equiv_def] >>
  Cases_on `c = b`
  >- (gvs[] >> mp_tac (BETA_RULE (Q.INST [`bt` |-> `[]:instruction list`,
          `ct` |-> `[]:instruction list`,`c` |-> `b`] bo_access_prefix)) >>
      impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`DROP s.vs_inst_idx b.bb_instructions`,`s`,`t`] mp_tac) >> simp[]) >>
  qpat_x_assum `bo_block_rewrite _ _ _ _` mp_tac >> simp[bo_block_rewrite_def] >> strip_tac >>
  qabbrev_tac `pre = FRONT b.bb_instructions` >>
  qabbrev_tac `i = LAST b.bb_instructions` >>
  `b.bb_instructions = pre ++ [i]` by fs[Abbr `pre`,Abbr `i`,APPEND_FRONT_LAST,NULL_EQ] >>
  `phi_prefix_length b.bb_instructions <= LENGTH pre` by
    (fs[] >> irule blockPrefixEquivTheory.phi_prefix_length_non_phi >> simp[EL_APPEND_EQN]) >>
  qmatch_asmsub_abbrev_tac `c = b with bb_instructions := pre ++ ys` >>
  `c.bb_instructions = pre ++ ys` by fs[] >>
  `EVERY (\i. !u. ~bo_access i u) ys` by
    fs[Abbr `ys`,source_memory_read_ranges_def,source_memory_write_ranges_def] >>
  `phi_prefix_length (pre ++ [i]) <= LENGTH pre` by metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`bt` |-> `[i]`,`ct` |-> `ys`] bo_access_prefix)) >>
  (impl_tac >- (fs[] >> metis_tac[]) >>
   disch_then (qspecl_then [`DROP s.vs_inst_idx pre`,`s`,`t`] mp_tac) >>
   fs[DROP_APPEND1])
QED

Theorem bo_function_access_visits:
  !fuel C f g s t mask p d e.
    wf_ssa f /\ wf_function f /\ fn_inst_wf f /\
    EVERY (\i. i.inst_opcode <> DRET) (fn_insts f) /\
    DISJOINT mask (set (fn_ir_vars f)) /\
    LIST_REL (bo_block_rewrite f mask) f.fn_blocks g.fn_blocks /\
    boundary_state f (bo_iszero_fact f) s /\ state_equiv mask s t ==>
    bo_access_visits mask f g (frame_visits p (trace_blocks p d fuel C f s))
      (frame_visits p (trace_blocks p e fuel C g t))
Proof
  Induct >- simp[frame_visits_def] >> rpt gen_tac >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by fs[state_equiv_def] >>
  qspecl_then [`f.fn_blocks`,`g.fn_blocks`,`bo_block_rewrite f mask`,`s.vs_current_bb`] mp_tac
    branchOptCheckProofsTheory.lookup_block_LIST_REL >>
  impl_tac >- (simp[] >> metis_tac[bo_block_rewrite_label]) >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >> fs[frame_visits_def]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  qpat_x_assum `!b. SOME _ = SOME b ==> _` (qspec_then `b` mp_tac) >> simp[] >> strip_tac >>
  rename1 `bo_block_rewrite f mask b c` >>
  `!bb i v. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
      v NOTIN mask` by metis_tac[bo_source_vars] >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==> x NOTIN mask)
    b.bb_instructions` by (simp[EVERY_MEM] >> metis_tac[]) >>
  drule bo_rewrite_phi_prefix >> strip_tac >>
  `eval_phis t c.bb_instructions = eval_phis t b.bb_instructions` by
    (irule eval_phis_same_phi_prefix >> simp[]) >>
  qspecl_then [`s`,`b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >| [ALL_TAC,
      qspecl_then [`t`,`b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
      >- metis_tac[eval_phis_state_equiv,state_equiv_sym,exec_result_distinct] >>
      PURE_ONCE_REWRITE_TAC [cj 3 dftGasFromListTraceDefsTheory.trace_defs] >> simp[frame_visits_def]] >>
  rename1 `eval_phis s b.bb_instructions = OK u` >>
  drule_all eval_phis_state_equiv >> strip_tac >>
  rename1 `eval_phis t b.bb_instructions = OK v` >>
  qabbrev_tac `u' = u with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  qabbrev_tac `v' = v with vs_inst_idx := phi_prefix_length c.bb_instructions` >>
  mp_tac (BETA_RULE (Q.INST [`s` |-> `u'`,`t` |-> `v'`,`d` |-> `SUC d`,`e` |-> `SUC e`]
    bo_access_block)) >>
  impl_tac >- (fs[Abbr `u'`,Abbr `v'`,execEquivProofsTheory.state_equiv_inst_idx] >>
    rpt conj_tac >> metis_tac[eval_phis_preserves_current_bb,wf_function_bb_well_formed]) >>
  disch_then ASSUME_TAC >>
  `lift_result (state_equiv mask) (execution_equiv mask) (execution_equiv mask)
    (run_block fuel C b s) (run_block fuel C c t)` by
    (irule bo_run_block_cross_sim >> simp[] >> qexists_tac `f` >> simp[] >> first_assum ACCEPT_TAC) >>
  `run_block fuel C b s = exec_block fuel C b u' /\
    run_block fuel C c t = exec_block fuel C c v'` by
    (conj_tac >> simp[Once run_block_def,Abbr `u'`,Abbr `v'`]) >>
  mp_tac (Q.INST [`fn` |-> `f`,`bb` |-> `b`,`n` |-> `fuel`,`ctx` |-> `C`,
    `t` |-> `u'`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered) >>
  impl_tac >- simp[Abbr `u'`] >> disch_then SUBST1_TAC >>
  mp_tac (Q.INST [`fn` |-> `g`,`bb` |-> `c`,`n` |-> `fuel`,`ctx` |-> `C`,
    `s` |-> `t`,`d` |-> `e`,`u` |-> `v`,`t` |-> `v'`]
    o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered) >>
  impl_tac >- simp[Abbr `v'`] >> disch_then SUBST1_TAC >>
  qpat_x_assum `run_block fuel C b s = _` (PURE_REWRITE_TAC o single o GSYM) >>
  qpat_x_assum `run_block fuel C c t = _` (PURE_REWRITE_TAC o single o GSYM) >>
  Cases_on `run_block fuel C b s` >> Cases_on `run_block fuel C c t` >>
  qpat_x_assum `lift_result _ _ _ _ _` (mp_tac o REWRITE_RULE [lift_result_def]) >>
  simp_tac bool_ss [exec_result_case_def,APPEND_NIL] >> REPEAT DISCH_TAC
  >- (rename1 `run_block fuel C b s = OK w` >>
    rename1 `run_block fuel C c t = OK z` >>
    `~w.vs_halted /\ ~z.vs_halted` by metis_tac[run_block_OK_not_halted] >>
    `fn_local_fact f (bo_iszero_fact f)` by simp[bo_iszero_local_fact] >>
    `boundary_state f (bo_iszero_fact f) w` by (drule_all boundary_state_block >> simp[]) >>
    asm_simp_tac bool_ss [] >>
    first_x_assum (qspecl_then [`C`,`f`,`g`,`w`,`z`,`mask`,`p`,`SUC d`,`SUC e`] mp_tac) >>
    impl_tac >- simp[] >> simp[MEM_APPEND] >> metis_tac[]) >>
  qpat_assum `bo_access_visits _ _ _ _ _` (mp_tac o BETA_RULE) >> simp[]
QED

Theorem bo_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_BranchOptimization) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >> drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> strip_tac >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` (mp_tac o cj 2 o REWRITE_RULE [o1PassContractTheory.fn_pass_step_def]) >>
  simp[venomPassDispatcherTheory.execute_configured_fn_pass_def,
    branchOptDefsTheory.branch_opt_function_supply_def,AllCaseEqs()] >> strip_tac >>
  drule bo_supply_blocks_rewrite >> strip_tac >>
  qabbrev_tac `mask = set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars` >>
  `DISJOINT mask (set (fn_ir_vars f))` by
    (fs[Abbr `mask`,pred_setTheory.IN_DISJOINT,venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >>
     gen_tac >> Cases_on `MEM x (fn_ir_vars f)` >> simp[] >> res_tac) >>
  `LIST_REL (bo_block_rewrite f mask) f.fn_blocks f'.fn_blocks` by
    gvs[Abbr `mask`,venomPassDispatcherTheory.fn_pass_output_def] >>
  `fn_entry_label f' = fn_entry_label f` by
    (Cases_on `f.fn_blocks` >> Cases_on `f'.fn_blocks` >>
     gvs[fn_entry_label_def,entry_block_def] >> metis_tac[bo_block_rewrite_label]) >>
  match_mp_tac (Q.INST [`V` |-> `dyn_kept (set (fn_ir_vars f))`,`X` |-> `X`,
    `f` |-> `f`,`s` |-> `s`] dyn_sep_guard_transport) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >> gen_tac >>
  `frame_visits [] (trace_function fuel' X f' s) = frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  drule boundary_state_entry >> disch_then (qspec_then `bo_iszero_fact f` assume_tac) >>
  fs[o2PassContractTheory.o1_fn_shape_at_def,dretDesugarDefsTheory.no_dret_def,fn_entry_state_def] >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def,venom_state_component_equality] >>
  mp_tac (Q.SPECL [`fuel'`,`X`,`f`,`f'`,`s`,`s`,`mask`,`empty_roots`,`empty_roots`,
    `[]`,`0`,`0`] bo_function_visit_map) >>
  simp[state_equiv_refl,EVERY_MEM] >> strip_tac >> qexistsl_tac [`fuel'`,`St`,`m`] >> first_assum ACCEPT_TAC
QED
