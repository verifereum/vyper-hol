Theory concretizeStaticBudget
Ancestors
  concretizeLayoutInterference concretizeAnalysisMetadata
  concretizePtrLayoutOutput staticLayoutFoldProofs
  concretizeMemLocDefs staticLayoutDefs staticLayoutAllocatorProofs
  staticLayoutCompletionProofs
  venomInst venomFnInstsProofs sorting arithmetic list finite_map option pair pred_set combin words

Theorem first_fit_pos_upper_bound[local]:
  !occupied sz start limit.
    start <= limit /\ EVERY (\(p,n). p + n <= limit) occupied ==>
    first_fit_pos occupied sz start <= limit
Proof
  Induct >- simp[Once first_fit_pos_def] >>
  gen_tac >> PairCases_on `h` >> rw[Once first_fit_pos_def] >>
  first_x_assum irule >> simp[]
QED

Theorem allocate_one_endpoint_bound[local]:
  allocate_one occupied sz = (pos,occupied') /\
  EVERY (\(p,n). p + n <= limit) occupied ==>
  pos + sz <= limit + sz
Proof
  simp[allocate_one_def] >> strip_tac >> gvs[] >>
  irule first_fit_pos_upper_bound >>
  fs[EVERY_MEM, QSORT_MEM]
QED

Theorem checked_first_fit_scan_upper_bound[local]:
  !occupied sz start pos limit.
    checked_first_fit_scan occupied sz start = SOME pos /\
    start <= limit /\ EVERY (\(p,n). p + n <= limit) occupied ==>
    pos <= limit
Proof
  Induct
  >- simp[checked_first_fit_scan_def, AllCaseEqs()]
  >> gen_tac >> PairCases_on `h` >>
  rw[checked_first_fit_scan_def, AllCaseEqs()] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem checked_first_fit_endpoint_bound[local]:
  checked_first_fit occupied sz = SOME pos /\
  EVERY (\(p,n). p + n <= limit) occupied ==>
  pos + sz <= limit + sz
Proof
  simp[checked_first_fit_def, AllCaseEqs()] >> strip_tac >>
  irule checked_first_fit_scan_upper_bound >>
  qexistsl [`sort_reserved_by_pos occupied`,`0`,`sz`] >>
  fs[EVERY_MEM, MEM_sort_reserved_by_pos]
QED

Theorem is_alloca_op_opcode[local]:
  is_alloca_op op <=> op = ALLOCA
Proof
  Cases_on `op` >> simp[is_alloca_op_def]
QED

Theorem collect_static_allocas_lookup[local]:
  !insts items aid.
    collect_static_allocas insts = SOME items /\
    MEM (Allocation aid,sz) items ==>
    ?inst. FIND (\i. is_alloca_op i.inst_opcode /\ i.inst_id = aid)
              insts = SOME inst /\
           exact_static_alloca inst = SOME (Allocation aid,sz)
Proof
  Induct >> simp[collect_static_allocas_def] >>
  rpt gen_tac >>
  simp[is_alloca_op_opcode, FIND_thm, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  gvs[exact_static_alloca_def, AllCaseEqs(), MEM_MAP, is_alloca_op_opcode] >> metis_tac[FST]
QED

Theorem static_item_get_alloca_size[local]:
  static_alloca_items fn = SOME items /\ MEM (key,sz) items ==>
  get_alloca_size fn key = sz
Proof
  Cases_on `key` >> strip_tac >>
  fs[static_alloca_items_def] >> drule_all collect_static_allocas_lookup >>
  strip_tac >>
  fs[exact_static_alloca_def, exact_static_alloca_size_def, AllCaseEqs()] >>
  gvs[get_alloca_size_def, GSYM fn_insts_blocks_flat, GSYM fn_insts_def]
QED

Theorem allocate_with_livesets_dom[local]:
  !todo reserved placed positions.
    FDOM (allocate_with_livesets reserved placed todo positions) =
    FDOM positions UNION set (MAP (\(a,_,_). a) todo)
Proof
  Induct >- simp[allocate_with_livesets_def] >>
  gen_tac >> PairCases_on `h` >> simp[allocate_with_livesets_def]
  >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `allocate_one occupied h2` >>
  Cases_on `allocate_one occupied h2` >> gvs[EXTENSION] >> metis_tac[]
QED

Theorem distinct_items_size[local]:
  !items a n m.
    ALL_DISTINCT (MAP FST items) /\
    MEM (a,n) items /\ MEM (a,m) items ==> n = m
Proof
  Induct >- simp[] >>
  gen_tac >> PairCases_on `h` >> simp[MEM_MAP] >> metis_tac[FST]
QED

Theorem updated_endpoints[local]:
  ALL_DISTINCT (MAP FST items) /\
  MEM (key,sz) items /\ pos+sz <= (limit:num)+sz /\
  (!a n p. MEM (a,n) items /\ FLOOKUP positions a = SOME p ==>
           p+n <= limit) ==>
  !a n p. MEM (a,n) items /\ FLOOKUP (positions |+ (key,pos)) a = SOME p ==>
          p+n <= limit+sz
Proof
  strip_tac >> rpt gen_tac >> simp[FLOOKUP_UPDATE] >>
  Cases_on `key = a` >> strip_tac >> gvs[]
  >- (imp_res_tac distinct_items_size >> decide_tac) >>
  res_tac >> decide_tac
QED

Theorem allocate_with_livesets_endpoints[local]:
  !todo reserved placed positions items limit.
    EVERY (\(p,n). p+n <= limit) reserved /\
    EVERY (\(_,_,p,n). p+n <= limit) placed /\
    EVERY (\(a,_,n). MEM (a,n) items) todo /\
    ALL_DISTINCT (MAP FST items) /\
    (!a n p. MEM (a,n) items /\ FLOOKUP positions a = SOME p ==>
             p+n <= limit) ==>
    !a n p. MEM (a,n) items /\
      FLOOKUP (allocate_with_livesets reserved placed todo positions) a = SOME p ==>
      p+n <= limit + SUM (MAP (\(_,_,n). n) todo)
Proof
  Induct >- (simp[allocate_with_livesets_def] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >>
  simp[allocate_with_livesets_def] >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `allocate_one occupied h2` >>
  Cases_on `allocate_one occupied h2` >> simp[] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `EVERY (\(p,n). p+n <= limit) occupied` by
    (simp[Abbr`occupied`, EVERY_MAP, EVERY_MEM, MEM_FILTER] >>
     fs[EVERY_MEM, FORALL_PROD] >> metis_tac[]) >>
  rename1 `allocate_one occupied h2 = (pos,_)` >>
  `pos + h2 <= limit + h2` by metis_tac[allocate_one_endpoint_bound] >>
  last_x_assum (qspecl_then
    [`reserved`, `placed ++ [(h0,h1,pos,h2)]`,
     `positions |+ (h0,pos)`, `items`, `limit+h2`] mp_tac) >>
  impl_tac
  >- (fs[EVERY_MEM, FORALL_PROD, FLOOKUP_UPDATE, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >>
      imp_res_tac distinct_items_size >> res_tac >> decide_tac) >>
  disch_then drule_all >> decide_tac
QED

Theorem preserved_intervals_endpoints[local]:
  !items positions reserved occupied added limit.
    checked_preserved_intervals_aux items positions reserved occupied =
      SOME added /\
    EVERY (\(p,n). p+n <= limit) occupied /\
    (!a n p. MEM (a,n) items /\ FLOOKUP positions a = SOME p ==>
             p+n <= limit) ==>
    EVERY (\(p,n). p+n <= limit) added
Proof
  Induct >- simp[checked_preserved_intervals_aux_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[checked_preserved_intervals_aux_def, AllCaseEqs()] >>
  rpt strip_tac >> fs[] >> first_x_assum irule
  >- (qexistsl [`occupied`, `positions`, `reserved`] >> metis_tac[])
  >- (qexistsl [`occupied`, `positions`, `reserved`] >> metis_tac[])
  >> rename1 `FLOOKUP positions h0 = SOME pos` >>
  qexistsl [`(pos,h1)::occupied`, `positions`, `reserved`] >>
  simp[] >> metis_tac[]
QED

Theorem filter_unplaced_update[local]:
  ~MEM key (MAP FST items) ==>
  FILTER (\(a,_). FLOOKUP (positions |+ (key,pos)) a = NONE) items =
  FILTER (\(a,_). FLOOKUP positions a = NONE) items
Proof
  Induct_on `items` >- simp[] >>
  gen_tac >> PairCases_on `h` >> simp[FLOOKUP_UPDATE] >> metis_tac[]
QED

(* Completion only spends the sizes of source keys missing from its input map. *)
Theorem complete_alloc_positions_aux_endpoints[local]:
  !insts pending positions occupied completed items limit.
    collect_static_allocas insts = SOME pending /\
    (!x. MEM x pending ==> MEM x items) /\
    ALL_DISTINCT (MAP FST items) /\
    complete_alloc_positions_aux insts positions occupied = SOME completed /\
    EVERY (\(p,n). p+n <= limit) occupied /\
    (!a n p. MEM (a,n) items /\ FLOOKUP positions a = SOME p ==>
             p+n <= limit) ==>
    !a n p. MEM (a,n) items /\ FLOOKUP completed a = SOME p ==>
      p+n <= limit +
        SUM (MAP SND (FILTER (\(a,_). FLOOKUP positions a = NONE) pending))
Proof
  Induct
  >- (simp[collect_static_allocas_def, complete_alloc_positions_aux_def] >> metis_tac[]) >>
  rpt gen_tac >>
  Cases_on `collect_static_allocas insts` >>
  Cases_on `h.inst_opcode = ALLOCA` >>
  gvs[collect_static_allocas_def, complete_alloc_positions_aux_def]
  >- (Cases_on `exact_static_alloca_size h` >> gvs[exact_static_alloca_def] >>
      rename1 `exact_static_alloca_size h = SOME sz` >>
      rename1 `collect_static_allocas insts = SOME remaining` >>
      Cases_on `MEM (Allocation h.inst_id) (MAP FST remaining)` >> gvs[] >>
      Cases_on `FLOOKUP positions (Allocation h.inst_id)` >> simp[]
      >- (Cases_on `checked_first_fit occupied sz` >> simp[] >>
          rename1 `checked_first_fit occupied sz = SOME pos` >>
          strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
          `pos + sz <= limit + sz` by
            (irule checked_first_fit_endpoint_bound >> qexists_tac `occupied` >> fs[]) >>
          last_x_assum (qspecl_then
            [`positions |+ (Allocation h.inst_id,pos)`,
             `if sz = 0 then occupied else (pos,sz)::occupied`,
             `completed`, `items`, `limit+sz`] mp_tac) >>
          impl_tac
          >- (simp[] >> conj_tac
              >- (Cases_on `sz = 0` >>
                  fs[EVERY_MEM, FORALL_PROD] >> rpt strip_tac >>
                  res_tac >> decide_tac) >>
              mp_tac (Q.INST [`key` |-> `Allocation h.inst_id`,
                  `positions` |-> `positions`, `items` |-> `items`,
                  `limit` |-> `limit`, `pos` |-> `pos`, `sz` |-> `sz`]
                (INST_TYPE [``:'a`` |-> ``:allocation``] updated_endpoints)) >>
              fs[] >> metis_tac[]) >>
          disch_then drule_all >>
          simp[filter_unplaced_update] >> decide_tac)
      >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
      first_x_assum irule >> simp[] >> metis_tac[])
  >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

(* The candidate map and completion partition the checked source items. *)
Theorem selected_static_charge[local]:
  ALL_DISTINCT (MAP FST selected) /\ ALL_DISTINCT (MAP FST items) /\
  (!x. MEM x selected ==> MEM x items) /\ FDOM positions = set (MAP FST selected) ==>
  SUM (MAP SND selected) +
  SUM (MAP SND (FILTER (\(a,_). FLOOKUP positions a = NONE) items)) =
  SUM (MAP SND items)
Proof
  strip_tac >>
  qabbrev_tac `unplaced = FILTER (\(a,_). FLOOKUP positions a = NONE) items` >>
  `ALL_DISTINCT selected /\ ALL_DISTINCT items` by metis_tac[ALL_DISTINCT_MAP] >>
  `ALL_DISTINCT unplaced` by (qunabbrev_tac `unplaced` >> irule FILTER_ALL_DISTINCT >> simp[]) >>
  qsuff_tac `PERM (MAP SND (selected ++ unplaced)) (MAP SND items)`
  >- (disch_then (mp_tac o MATCH_MP PERM_SUM) >> simp[SUM_APPEND]) >>
  irule PERM_MAP >> irule PERM_ALL_DISTINCT >>
  simp[ALL_DISTINCT_APPEND] >>
  simp[Abbr`unplaced`, MEM_FILTER, FORALL_PROD, flookup_thm, MEM_MAP] >>
  metis_tac[distinct_items_size]
QED

Theorem filter_prod_const[local]:
  FILTER (\(a,b). truth) xs = if truth then xs else []
Proof
  Cases_on `truth` >> simp[ELIM_UNCURRY]
QED

Theorem context_candidate_budget[local]:
  !fuel bpr cfg.
  static_alloca_items fn = SOME items /\
  EVERY (\(p,sz). p+sz <= limit) reserved /\
  EVERY (\(_,p,sz). p+sz <= limit) (imported_mems_used ctx fn) /\
  candidate = compute_alloc_map_fuel_in_context fuel ctx fn bpr cfg FEMPTY reserved ==>
  ?spent.
    (!a n p. MEM (a,n) items /\ FLOOKUP candidate a = SOME p ==>
             p+n <= limit + spent) /\
    spent + SUM (MAP SND (FILTER (\(a,_). FLOOKUP candidate a = NONE) items)) =
      SUM (MAP SND items)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `candidate = _` mp_tac >>
  simp[compute_alloc_map_fuel_in_context_def, filter_prod_const] >>
  qabbrev_tac `ls = context_mem_livesets fuel ctx fn bpr cfg` >>
  qmatch_goalsub_abbrev_tac `sort_alloc_liveset_items key ordered` >>
  qabbrev_tac `sorted = sort_alloc_liveset_items key ordered` >>
  qabbrev_tac `todo = MAP (\(a,live). (a,live,get_alloca_size fn a)) sorted` >>
  strip_tac >>
  qabbrev_tac `selected = MAP (\(a,_,sz). (a,sz)) todo` >>
  `MAP FST selected = MAP FST sorted` by
    simp[Abbr`selected`, Abbr`todo`, MAP_MAP_o, o_DEF, UNCURRY, ETA_AX] >>
  `ALL_DISTINCT (MAP FST selected)` by
    simp[Abbr`sorted`, Abbr`ordered`, ALL_DISTINCT_MAP_sort_alloc_liveset_items,
         alloc_liveset_items_ordered_distinct] >>
  `ALL_DISTINCT (MAP FST items)` by metis_tac[static_alloca_items_ALL_DISTINCT] >>
  `!a live. MEM (a,live) sorted ==> ?n. MEM (a,n) items` by
    (simp[Abbr`sorted`, Abbr`ordered`, MEM_sort_alloc_liveset_items,
          alloc_liveset_items_ordered_def, ml_complete_order_mem, MEM_MAP,
          MEM_FILTER, is_alloca_op_opcode] >>
     rpt strip_tac >>
     drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
     drule static_alloca_items_MEM >> strip_tac >>
     metis_tac[]) >>
  `!a live n. MEM (a,live,n) todo ==> MEM (a,n) items` by
    (simp[Abbr`todo`, MEM_MAP, EXISTS_PROD] >>
     metis_tac[static_item_get_alloca_size]) >>
  qexists_tac `SUM (MAP (\(_,_,n). n) todo)` >>
  conj_tac
  >- (gvs[] >>
      qsuff_tac `!a n p. MEM (a,n) items /\
        FLOOKUP (allocate_with_livesets reserved
          (imported_liveset_info (imported_mems_used ctx fn) ls) todo FEMPTY) a = SOME p ==>
        p+n <= limit + SUM (MAP (\(_,_,n). n) todo)` >- simp[] >>
      match_mp_tac allocate_with_livesets_endpoints >>
      fs[EVERY_MEM, FORALL_PROD, imported_liveset_info_MEM] >> metis_tac[]) >>
  `FDOM candidate = set (MAP FST selected)` by
    simp[Abbr`selected`, Abbr`todo`, allocate_with_livesets_dom, MAP_MAP_o, o_DEF, UNCURRY, ETA_AX] >>
  `MAP SND selected = MAP (\(_,_,n). n) todo` by
    simp[Abbr`selected`, MAP_MAP_o, o_DEF, ELIM_UNCURRY, ETA_AX] >>
  pop_assum (rewrite_tac o single o SYM) >>
  irule selected_static_charge >>
  fs[Abbr`selected`, MEM_MAP, EXISTS_PROD, FORALL_PROD] >> metis_tac[]
QED

Theorem budget_after_completion[local]:
  !candidate occupied imported spent reserved.
  static_alloca_items fn = SOME items /\
  checked_preserved_intervals items candidate reserved = SOME occupied /\
  complete_alloc_positions_aux (fn_insts fn) candidate
    (reserved ++ occupied ++ imported) = SOME completed /\
  EVERY (\(p,n). p+n <= limit) (reserved ++ imported) /\
  (!a n p. MEM (a,n) items /\ FLOOKUP candidate a = SOME p ==>
           p+n <= limit + spent) /\
  spent + SUM (MAP SND (FILTER (\(a,_). FLOOKUP candidate a = NONE) items)) =
    SUM (MAP SND items) ==>
  !a n p. MEM (a,n) items /\ FLOOKUP completed a = SOME p ==>
          n+p <= limit + SUM (MAP SND items)
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (\(p,n). p+n <= limit+spent) occupied` by
    (fs[checked_preserved_intervals_def, AllCaseEqs()] >>
     qspecl_then [`items`, `candidate`, `reserved`, `[]`, `occupied`, `limit+spent`]
       mp_tac preserved_intervals_endpoints >> fs[] >> metis_tac[]) >>
  `EVERY (\(p,n). p+n <= limit+spent) (reserved ++ occupied ++ imported)` by
    (fs[EVERY_MEM, FORALL_PROD] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `(limit + spent) + SUM (MAP SND (FILTER (\(a,_). FLOOKUP candidate a = NONE) items)) =
    limit + SUM (MAP SND items)` by decide_tac >>
  rpt strip_tac >>
  qpat_x_assum `_ = limit + SUM _` (rewrite_tac o single o SYM) >>
  qspecl_then [`fn_insts fn`, `items`, `candidate`, `reserved ++ occupied ++ imported`,
               `completed`, `items`, `limit+spent`] mp_tac
    complete_alloc_positions_aux_endpoints >>
  fs[static_alloca_items_def] >>
  metis_tac[collect_static_allocas_ALL_DISTINCT, ADD_COMM]
QED

Theorem layout_static_budget[local]:
  !occupied completed.
  static_alloca_items fn = SOME items /\
  mk_concretize_layout occupied completed fn = SOME layout /\
  EVERY (\(p,n). p+n <= limit) occupied /\
  (!a p sz. MEM (a,p,sz) (imported_mems_used ctx fn) ==>
            (p = 0 /\ sz = 0) \/ MEM (p,sz) occupied) /\
  (!a n p. MEM (a,n) items /\ FLOOKUP completed a = SOME p ==>
           p+n <= limit + SUM (MAP SND items)) ==>
  layout.cl_eom <= limit + SUM (MAP SND items) /\
  EVERY (\(_,p,sz). p+sz <= layout.cl_eom)
    (apply_context_concretize_layout ctx layout fn).fn_mems_used
Proof
  rpt gen_tac >> simp[mk_concretize_layout_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `global_reserved_end occupied 0 = SOME global_eom` >>
  drule global_reserved_end_success >> strip_tac >>
  drule allocation_eom_fold_success >> strip_tac >>
  conj_tac
  >- (`global_eom <= limit` by fs[EVERY_MEM, FORALL_PROD] >>
      `global_eom <= limit + SUM (MAP SND items)` by decide_tac >>
      first_x_assum irule >> simp[] >> rpt strip_tac >>
      drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
      rename1 `inst.inst_operands = [Lit alloc_size]` >>
      `MEM (Allocation inst.inst_id,w2n alloc_size) items` by
        (drule static_alloca_items_MEM >> metis_tac[]) >>
      gvs[allocation_end_def, AllCaseEqs()] >> metis_tac[ADD_COMM]) >>
  simp[apply_context_concretize_layout_def] >> irule unique_mems_used_every >>
  simp[EVERY_MEM, FORALL_PROD, MEM_MAP, EXISTS_PROD] >>
  conj_tac
  >- (rpt strip_tac >> rename1 `MEM (key,n) items` >>
      drule static_alloca_items_MEM >>
      disch_then (qspec_then `(key,n)` mp_tac) >> simp[] >> strip_tac >>
      qpat_x_assum `!inst. _ ==> ?alloc_end. allocation_end _ _ = _ /\ _`
        drule_all >> strip_tac >>
      gvs[allocation_end_def, exact_static_alloca_def,
          exact_static_alloca_size_def, AllCaseEqs()] >>
      decide_tac) >>
  rpt strip_tac >>
  qpat_x_assum `!a p sz. MEM (a,p,sz) (imported_mems_used ctx fn) ==> _` drule >>
  strip_tac >> gvs[] >> res_tac >> decide_tac
QED

Theorem concretize_function_fuel_in_context_static_bound:
  concretize_function_fuel_in_context fuel ctx reserved fn = SOME out /\
  fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
  static_alloca_items fn = SOME items /\
  EVERY (\(p,sz). p + sz <= limit) reserved /\
  EVERY (\(_,p,sz). p + sz <= limit) (imported_mems_used ctx fn) ==>
  ?eom. out.fn_eom = SOME eom /\
        eom <= limit + SUM (MAP SND items) /\
        EVERY (\(_,p,sz). p + sz <= eom) out.fn_mems_used
Proof
  strip_tac >>
  drule_all ptr_fresh_layout_representation >>
  simp[forced_candidate_positions_empty] >> strip_tac >> gvs[] >>
  `layout.cl_eom <= limit + SUM (MAP SND items) /\
   EVERY (\(_,p,sz). p+sz <= layout.cl_eom)
     (apply_context_concretize_layout ctx layout fn).fn_mems_used` by
    (Cases_on `fn_needs_liveness_allocation fn \/ imported_mems_used ctx fn <> []` >>
     gvs[]
     >- (qmatch_asmsub_abbrev_tac `complete_alloc_positions_with_imports _ _ _ imported _ candidate` >>
         rename1 `mk_concretize_layout (reserved ++ imported) completed fn = SOME layout` >>
         match_mp_tac (Q.SPECL [`reserved ++ imported`,`completed`] layout_static_budget) >>
         simp[] >>
         `EVERY (\(p,n). p+n <= limit) (reserved ++ imported)` by
           (fs[Abbr`imported`, EVERY_MEM, MEM_FILTER, MEM_MAP, FORALL_PROD, EXISTS_PROD] >>
            metis_tac[ADD_COMM]) >>
         fs[] >> conj_tac >-
           (simp[Abbr`imported`, MEM_FILTER, MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
         qpat_x_assum `complete_alloc_positions_with_imports _ _ _ _ _ _ = _` mp_tac >>
         simp[complete_alloc_positions_with_imports_def, merge_forced_positions_empty,
              AllCaseEqs()] >> strip_tac >>
         rename1 `checked_preserved_intervals items candidate reserved = SOME occupied` >>
         `?spent.
            (!a n p. MEM (a,n) items /\ FLOOKUP candidate a = SOME p ==>
                     p+n <= limit + spent) /\
            spent + SUM (MAP SND (FILTER (\(a,_). FLOOKUP candidate a = NONE) items)) =
              SUM (MAP SND items)` by
           (match_mp_tac (Q.SPECL
              [`fuel`, `bp_analyze_fuel fuel (cfg_analyze fn) fn`, `cfg_analyze fn`]
              context_candidate_budget) >> simp[Abbr`candidate`]) >>
         match_mp_tac (Q.SPECL [`candidate`,`occupied`,`imported`,`spent`,`reserved`]
           budget_after_completion) >> fs[] >> metis_tac[])
     >> rename1 `mk_concretize_layout reserved completed fn = SOME layout` >>
     match_mp_tac (Q.SPECL [`reserved`,`completed`] layout_static_budget) >> simp[] >>
     qpat_x_assum `complete_alloc_positions _ _ _ _ = _` mp_tac >>
     simp[complete_alloc_positions_def, complete_alloc_positions_with_items_def,
          merge_forced_positions_empty, AllCaseEqs()] >> strip_tac >>
     rename1 `checked_preserved_intervals items FEMPTY reserved = SOME occupied` >>
     match_mp_tac (Q.SPECL [`FEMPTY`, `occupied`, `[]`, `0`, `reserved`]
       budget_after_completion) >> simp[filter_prod_const]) >>
  qexists_tac `layout.cl_eom` >>
  Cases_on `ctx.ctx_entry = SOME fn.fn_name` >>
  qpat_x_assum `EVERY _ (apply_context_concretize_layout _ _ _).fn_mems_used` mp_tac >>
  simp[apply_context_concretize_layout_def, apply_concretize_layout_def]
QED
