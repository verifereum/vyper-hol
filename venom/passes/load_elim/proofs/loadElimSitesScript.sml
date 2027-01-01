Theory loadElimSites
Ancestors
  loadElimDynRooted loadElimBPWriteHistory o2DynRootsDefs
  loadElimTraceOccurrences loadElimRootDominance loadElimReachedNormalize
  loadElimOccurrence loadElimLastWriter loadElimReachableSSA loadElimReachableNormalize
  loadElimExitCurrentness loadElimConfiguredGeneration venomMemProps
  loadElimTransferProvenance
  loadElimKeyShapeInvariant loadElimDefs loadElimOccurrenceRead
  loadElimSingletonCurrentness loadElimOperandValidity loadElimKeyReadOperational
  basePtrDefs dfgDefs dfgAnalysisProps cfgDefs contextCodegenRel codegenRel memLocDefs venomMemDefs
  venomExecSemantics venomExecProofs venomInst venomState venomWf finite_map words arithmetic rich_list
  dftGasFromListTraceDefs dftGasFromListTracePrefix list
  concretizePtrBPOrigins concretizeMemLocDefs basePtrConvergence
  pointerConfinedDefs lowerDloadPtrClosure pred_set
  loadElimOccurrenceCoverage o2HistoryTraceBridge loadElimSingletonAvailability
  simplifyCfgAvailability venomWfProps o2FmpLoweringHandoffDefs

Triviality le_frame_visits_fuel_prefix:
  n <= m ==>
  ?suffix. frame_visits [] (trace_function m C fn s0) =
    frame_visits [] (trace_function n C fn s0) ++ suffix
Proof
  Cases_on `fn_entry_label fn` >> simp[trace_function_def] >>
  strip_tac >>
  mp_tac (Q.SPECL [`[]`, `0`, `n`, `C`, `fn`,
    `s0 with <| vs_current_bb := x; vs_inst_idx := 0 |>`, `m`] (cj 3 trace_prefix)) >>
  simp[] >> strip_tac >>
  simp[o2DynRootsDefsTheory.frame_visits_def, FILTER_APPEND_DISTRIB]
QED

Triviality le_roots_at_append:
  k < LENGTH vs ==>
  EL k (vs ++ later) = EL k vs /\ roots_at (vs ++ later) k = roots_at vs k
Proof
  strip_tac >> simp[roots_at_def, EL_APPEND1, TAKE_APPEND1]
QED

Theorem le_frame_visits_index_agree:
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  ws = frame_visits [] (trace_function other C fn s0) /\
  k < LENGTH vs /\ k < LENGTH ws ==>
  EL k vs = EL k ws /\ roots_at vs k = roots_at ws k
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `fuel <= other`
  >- (drule (Q.INST [`n` |-> `fuel`, `m` |-> `other`, `C` |-> `C`,
        `fn` |-> `fn`, `s0` |-> `s0`] le_frame_visits_fuel_prefix) >>
      strip_tac >> metis_tac[le_roots_at_append]) >>
  `other <= fuel` by decide_tac >>
  drule (Q.INST [`n` |-> `other`, `m` |-> `fuel`, `C` |-> `C`,
    `fn` |-> `fn`, `s0` |-> `s0`] le_frame_visits_fuel_prefix) >>
  strip_tac >> metis_tac[le_roots_at_append]
QED

Theorem le_occ_prefix_trace_roots_at:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  LENGTH (le_occ_visits es) < LENGTH vs ==>
  (?e. EL (LENGTH (le_occ_visits es)) vs = (e,fn,i,s)) /\
  roots_at vs (LENGTH (le_occ_visits es)) = FOLDL (le_occ_root_step fn) empty_roots es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_occ_prefix_trace_visits >>
  disch_then (qx_choosel_then [`n`, `pre`, `trace_rest`] strip_assume_tac) >>
  qabbrev_tac `witness = frame_visits [] (trace_function n C fn s0)` >>
  qabbrev_tac `k = LENGTH (le_occ_visits es)` >>
  `(?e. EL k witness = (e,fn,i,s)) /\
    roots_at witness k = FOLDL (le_occ_root_step fn) empty_roots es /\ k < LENGTH witness` by
    (mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `i` |-> `i`, `s` |-> `s`,
       `es` |-> `es`, `fuel` |-> `n`, `vs` |-> `witness`, `rest` |-> `[]`,
       `prefix` |-> `pre`, `suffix` |-> `trace_rest`] le_occ_prefix_roots_at_in_history) >>
     SIMP_TAC (srw_ss()) [GSYM (ASSUME ``Abbrev (k = LENGTH (le_occ_visits es))``
       |> REWRITE_RULE [markerTheory.Abbrev_def])] >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, fs[Abbr `witness`]]) >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `k < LENGTH vs` by fs[Abbr `k`] >>
  `EL k vs = EL k witness /\ roots_at vs k = roots_at witness k` by
    (mp_tac (Q.INST [`ws` |-> `witness`, `other` |-> `n`, `vs` |-> `vs`,
       `fuel` |-> `fuel`, `C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`]
       le_frame_visits_index_agree) >> simp[Abbr `witness`]) >>
  asm_rewrite_tac[] >> qexists_tac `e` >> REFL_TAC
QED

Theorem le_occ_prefix_trace_visit_at:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  LENGTH (le_occ_visits es) < LENGTH vs ==>
  ?e. EL (LENGTH (le_occ_visits es)) vs = (e,fn,i,s)
Proof
  strip_tac >> drule_all le_occ_prefix_trace_roots_at >> simp[]
QED

Theorem le_occ_available_value:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  def_available_at fn bb (SOME inst) v ==>
  ?w. lookup_var v s = SOME w
Proof
  strip_tac >>
  `frame_reach C fn s0 inst s` by metis_tac[le_occ_prefix_forget] >>
  drule_all scfg_frame_path_defined >> strip_tac >>
  `scfg_path_defined fn path bb s.vs_inst_idx s` by metis_tac[optionTheory.SOME_11] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `def_on_all_paths fn bb (SOME inst) v` by metis_tac[def_available_on_all_paths] >>
  drule_all scfg_path_use_defined >> Cases_on `lookup_var v s` >> simp[]
QED

Theorem le_occ_memory_load_range:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es inst s /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [Var src] ==>
  ?ops w. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var src /\
          eval_operand (Var src) s = SOME w /\
          source_memory_read_ranges inst s = [(w2n w,32)]
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  pop_assum strip_assume_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\ fn_reachable fn bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label, EL_MEM, le_occ_prefix_reachable] >>
  `def_available_at fn bb (SOME inst) src` by
    (irule le_reachable_ssa_ordinary_available >> simp[]) >>
  drule_all le_occ_available_value >> strip_tac >>
  simp[mem_read_ops_def, source_memory_read_ranges_def, eval_operand_def]
QED

Theorem le_occ_nonexempt_visits:
  !es. EVERY (le_occ_nonexempt ex fn) es <=>
       EVERY (\(inst,s). ~ex fn inst s) (le_occ_visits es)
Proof
  Induct >> simp[le_occ_visits_def] >>
  Cases_on `h` >> simp[le_occ_visits_def, le_occ_nonexempt_def]
QED

Triviality first_failing_occurrence:
  !es. ~EVERY P es ==> ?pre e tail. es = pre ++ e::tail /\ EVERY P pre /\ ~P e
Proof
  gen_tac >> strip_tac >> Cases_on `SPLITP ($~ o P) es` >>
  rename1 `SPLITP _ _ = (pre,rest)` >>
  Cases_on `rest`
  >- (fs[SPLITP_NIL_SND_EVERY, combinTheory.o_DEF, EVERY_MEM, EXISTS_MEM] >> metis_tac[]) >>
  drule SPLITP_IMP >> simp[combinTheory.o_DEF, SF ETA_ss] >> strip_tac >>
  drule SPLITP_JOIN >> strip_tac >> qexistsl [`pre`, `h`, `t`] >> simp[]
QED

Theorem le_occ_prefix_first_exemption:
  le_occ_prefix C fn s0 es i s /\ ~EVERY (le_occ_nonexempt ex fn) es ==>
  ?pre bb n fuel u v tail.
    es = pre ++ StepOcc bb n fuel u v :: tail /\ EVERY (le_occ_nonexempt ex fn) pre /\
    le_occ_prefix C fn s0 pre (EL n bb.bb_instructions) u /\
    ex fn (EL n bb.bb_instructions) u
Proof
  strip_tac >> drule first_failing_occurrence >> strip_tac >>
  namedCases_on `e` ["bb n fuel u v", "bb u v"] >> gvs[le_occ_nonexempt_def] >>
  drule le_occ_prefix_step_split >> metis_tac[]
QED

Definition le_site_at_def:
  le_site_at dfg (vs : list_visit list) k aid =
    if allocation_is_dynamic dfg (Allocation aid) then
      OPTION_BIND (FLOOKUP (roots_at vs k).re_counts aid)
        (\n. FLOOKUP (roots_at vs k).re_sites (aid,n))
    else
      case EL k vs of (e,f,inst,s) => FLOOKUP s.vs_allocas aid
End

Definition le_occ_site_def:
  le_occ_site dfg fn h s aid =
    if allocation_is_dynamic dfg (Allocation aid) then
      let env = FOLDL (le_occ_root_step fn) empty_roots h in
      OPTION_BIND (FLOOKUP env.re_counts aid) (\n. FLOOKUP env.re_sites (aid,n))
    else FLOOKUP s.vs_allocas aid
End

Overload le_occ_allocation_agree[local] =
  “\e d. case (e,d) of
     (StepOcc bb n _ s _, StepOcc tb m _ t _) =>
       dyn_alloc_site (EL n bb.bb_instructions) s =
         dyn_alloc_site (EL m tb.bb_instructions) t /\
       (dyn_alloc_site (EL n bb.bb_instructions) s <> NONE ==>
         (EL n bb.bb_instructions).inst_id = (EL m tb.bb_instructions).inst_id)
   | (PhiOcc _ _ _, PhiOcc _ _ _) => T
   | _ => F”

Triviality le_occ_root_step_agree:
  R.re_counts = R2.re_counts /\ R.re_sites = R2.re_sites /\
  le_occ_allocation_agree e d ==>
  (le_occ_root_step fn R e).re_counts = (le_occ_root_step out R2 d).re_counts /\
  (le_occ_root_step fn R e).re_sites = (le_occ_root_step out R2 d).re_sites
Proof
  namedCases_on `e` ["bb n k s u", "bb s u"] >>
  namedCases_on `d` ["tb m l t v", "tb t v"] >>
  simp[le_occ_root_step_def] >> strip_tac
  >- (Cases_on `dyn_alloc_site (EL m tb.bb_instructions) t` >>
      gvs[gen_step_def]) >>
  simp[entry_roots_def] >> rpt CASE_TAC >> simp[]
QED

Triviality le_occ_root_fold_agree:
  !h hs R R2.
  LIST_REL le_occ_allocation_agree h hs /\
  R.re_counts = R2.re_counts /\ R.re_sites = R2.re_sites ==>
  (FOLDL (le_occ_root_step fn) R h).re_counts =
    (FOLDL (le_occ_root_step out) R2 hs).re_counts /\
  (FOLDL (le_occ_root_step fn) R h).re_sites =
    (FOLDL (le_occ_root_step out) R2 hs).re_sites
Proof
  Induct >> Cases_on `hs` >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> simp[] >> irule (BETA_RULE le_occ_root_step_agree) >> simp[]
QED

Theorem le_occ_site_agree:
  LIST_REL le_occ_allocation_agree h hs /\ s.vs_allocas = t.vs_allocas ==>
  le_occ_site dfg fn h s = le_occ_site dfg out hs t
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`h`, `hs`, `empty_roots`, `empty_roots`] le_occ_root_fold_agree) >>
  simp[FUN_EQ_THM, le_occ_site_def]
QED

Theorem le_occ_site_at_visit:
  EL k vs = (e,fn,inst,s) /\
  roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots h ==>
  le_occ_site dfg fn h s = le_site_at dfg vs k
Proof
  simp[FUN_EQ_THM, le_occ_site_def, le_site_at_def]
QED

Theorem le_occ_step_site_at_visit:
  h = front ++ StepOcc bb n k s t :: tail /\ le_occ_prefix C fn s0 h i u /\
  wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ vs = prefix ++ suffix /\
  LIST_REL (\(j,x) (e,g,l,y). g = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,u)]) prefix ==>
  le_occ_prefix C fn s0 front (EL n bb.bb_instructions) s /\
  LENGTH (le_occ_visits front) < LENGTH vs /\
  (?e. EL (LENGTH (le_occ_visits front)) vs = (e,fn,EL n bb.bb_instructions,s)) /\
  roots_at vs (LENGTH (le_occ_visits front)) =
    FOLDL (le_occ_root_step fn) empty_roots front /\
  le_occ_site dfg fn front s = le_site_at dfg vs (LENGTH (le_occ_visits front))
Proof
  strip_tac >>
  `le_occ_prefix C fn s0 front (EL n bb.bb_instructions) s` by
    metis_tac[le_occ_prefix_step_split] >>
  `LIST_REL (\(j,x) (e,g,l,y). g = fn /\ j = l /\ x = y)
    ((le_occ_visits front ++ [(EL n bb.bb_instructions,s)]) ++
      (le_occ_visits tail ++ [(i,u)])) prefix` by
    (qpat_assum `h = _` (fn eq =>
       qpat_x_assum `LIST_REL _ (le_occ_visits h ++ _) _` (mp_tac o REWRITE_RULE [eq])) >>
     PURE_REWRITE_TAC[le_occ_visits_append, le_occ_visits_def, GSYM APPEND_ASSOC, APPEND] >>
     simp[]) >>
  drule_all (Q.INST [`es` |-> `front`, `i` |-> `EL n bb.bb_instructions`, `s` |-> `s`]
    le_occ_prefix_roots_at_in_history) >> strip_tac >> simp[] >>
  metis_tac[le_occ_site_at_visit]
QED

Theorem le_occ_site_phi:
  eval_phis u bb.bb_instructions = OK p ==>
  le_occ_site dfg fn (h ++ [PhiOcc bb u p]) p = le_occ_site dfg fn h u
Proof
  strip_tac >>
  `p.vs_allocas = u.vs_allocas` by
    (drule eval_phis_only_updates_vs_vars >> simp[venom_state_component_equality]) >>
  Cases_on `lookup_block p.vs_current_bb fn.fn_blocks` >>
  simp[FUN_EQ_THM, le_occ_site_def, FOLDL_APPEND, le_occ_root_step_def, entry_roots_def]
QED

Theorem le_occ_phi_site_at_visit:
  h = pre ++ PhiOcc bb u p :: suffix /\ le_occ_prefix C fn s0 h i s /\
  wf_function fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ LENGTH (le_occ_visits h) < LENGTH vs ==>
  LENGTH (le_occ_visits pre) < LENGTH vs /\
  le_occ_site dfg fn pre u = le_site_at dfg vs (LENGTH (le_occ_visits pre)) /\
  (roots_at vs (LENGTH (le_occ_visits pre))).re_counts =
    (FOLDL (le_occ_root_step fn) empty_roots pre).re_counts
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `le_occ_valid C fn (PhiOcc bb u p)` by
    (irule le_occ_prefix_member >> qexistsl [`h`, `i`, `s`, `s0`] >> simp[]) >>
  `eval_phis u bb.bb_instructions = OK p` by fs[le_occ_valid_def] >>
  `?j. le_occ_prefix C fn s0 (pre ++ [PhiOcc bb u p]) j
    (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[le_occ_prefix_phi_split] >>
  pop_assum strip_assume_tac >>
  `LENGTH (le_occ_visits (pre ++ [PhiOcc bb u p])) = LENGTH (le_occ_visits pre) /\
   LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by
    simp[le_occ_visits_append, le_occ_visits_def] >>
  `LENGTH (le_occ_visits pre) < LENGTH vs` by decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`es` |-> `pre ++ [PhiOcc bb u p]`, `i` |-> `j`,
    `s` |-> `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`]
    le_occ_prefix_trace_roots_at) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  `le_occ_site dfg fn (pre ++ [PhiOcc bb u p])
     (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
   le_occ_site dfg fn pre u` by
    (mp_tac (Q.INST [`dfg` |-> `dfg`, `fn` |-> `fn`, `h` |-> `pre`] le_occ_site_phi) >>
     simp[FUN_EQ_THM, le_occ_site_def]) >>
  conj_tac
  >- metis_tac[le_occ_site_at_visit] >>
  gvs[FOLDL_APPEND, le_occ_root_step_def, entry_roots_def] >>
  rpt CASE_TAC >> simp[]
QED

Theorem le_occ_site_no_alloca[local]:
  inst = EL n bb.bb_instructions /\ t.vs_allocas = s.vs_allocas /\
  dyn_alloc_site inst s = NONE ==>
  le_occ_site dfg fn (h ++ [StepOcc bb n fuel s t]) t = le_occ_site dfg fn h s
Proof
  strip_tac >>
  PURE_REWRITE_TAC[FUN_EQ_THM, le_occ_site_def, FOLDL_APPEND, FOLDL, le_occ_root_step_def] >>
  qpat_x_assum `inst = EL n bb.bb_instructions` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  simp[gen_step_def]
QED

Theorem le_occ_site_terminator:
  inst = EL n bb.bb_instructions /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst s = OK t ==>
  le_occ_site dfg fn (h ++ [StepOcc bb n fuel s t]) t = le_occ_site dfg fn h s
Proof
  strip_tac >> drule_all le_terminator_allocas >> strip_tac >>
  `dyn_alloc_site inst s = NONE` by
    (Cases_on `inst.inst_opcode` >> gvs[is_terminator_def, dyn_alloc_site_def]) >>
  metis_tac[le_occ_site_no_alloca]
QED

Theorem le_occ_terminator_counts:
  is_terminator (EL n bb.bb_instructions).inst_opcode ==>
  (FOLDL (le_occ_root_step fn) R (h ++ [StepOcc bb n fuel s t])).re_counts =
  (FOLDL (le_occ_root_step fn) R h).re_counts
Proof
  strip_tac >>
  `dyn_alloc_site (EL n bb.bb_instructions) s = NONE` by
    (Cases_on `(EL n bb.bb_instructions).inst_opcode` >>
     gvs[is_terminator_def, dyn_alloc_site_def]) >>
  simp[FOLDL_APPEND, le_occ_root_step_def, gen_step_def]
QED

Theorem le_occ_site_generator:
  inst = EL n bb.bb_instructions /\ le_configured_context ctx /\
  le_transfer_generates ctx inst key op /\ step_inst fuel C inst s = OK t ==>
  le_occ_site dfg fn (h ++ [StepOcc bb n fuel s t]) t = le_occ_site dfg fn h s
Proof
  strip_tac >>
  `~is_alloca_op inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
   dyn_alloc_site inst s = NONE` by
    (fs[le_transfer_generates_def] >>
     imp_res_tac le_configured_load_opcode >>
     imp_res_tac le_configured_store_opcode >>
     gvs[is_alloca_op_def, dyn_alloc_site_def]) >>
  metis_tac[step_inst_non_alloca_preserves_allocas, le_occ_site_no_alloca]
QED

Definition le_static_ids_def:
  le_static_ids fn =
    {inst.inst_id | MEM inst (fn_insts fn) /\ inst.inst_opcode = ALLOCA}
End

Definition le_static_sites_ok_def:
  le_static_sites_ok fn vs k <=>
    !aid b z. aid IN le_static_ids fn /\
      (case EL k vs of (e,f,inst,t) => FLOOKUP t.vs_allocas aid) = SOME (b,z) ==>
      b + z < dimword (:256) /\
      (!aid' b' z'. aid' IN le_static_ids fn /\ aid' <> aid /\
         (case EL k vs of (e,f,inst,t) => FLOOKUP t.vs_allocas aid') = SOME (b',z') ==>
         b + z <= b' \/ b' + z' <= b) /\
      (!a n b' z'. FLOOKUP (roots_at vs k).re_sites (a,n) = SOME (b',z') ==>
         b + z <= b')
End

Definition le_static_access_ok_def:
  le_static_access_ok fn inst t <=>
    ~mem_check_exempt fn inst t ==>
    !ops v aid off len.
      (mem_write_ops inst = SOME ops /\ MEM (off,len) (source_memory_write_ranges inst t) \/
       inst.inst_opcode <> ILOAD /\
       mem_read_ops inst = SOME ops /\ MEM (off,len) (source_memory_read_ranges inst t)) /\
      len <> 0 /\ ops.iao_ofst = Var v /\
      (?delta. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v =
               [Ptr (Allocation aid) delta]) /\
      ~bp_may_include_untracked_root (dfg_build_function fn)
        (bp_analyze (cfg_analyze fn) fn) [] v /\
      ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
      ?b z. FLOOKUP t.vs_allocas aid = SOME (b,z) /\ b <= off /\ off + len <= b + z
End

Definition le_sites_ok_def:
  le_sites_ok X fn s <=>
    !fuel.
      let vs = frame_visits [] (trace_function fuel X fn s) in
      dyn_sep vs /\
      (!k. k < LENGTH vs ==> le_static_sites_ok fn vs k) /\
      EVERY (\(e,f,inst,t). le_static_access_ok fn inst t) vs
End

Definition le_static_access_at_def:
  le_static_access_at ex fn inst t <=>
    ~ex fn inst t ==>
    !ops v aid off len.
      (mem_write_ops inst = SOME ops /\ MEM (off,len) (source_memory_write_ranges inst t) \/
       inst.inst_opcode <> ILOAD /\
       mem_read_ops inst = SOME ops /\ MEM (off,len) (source_memory_read_ranges inst t)) /\
      len <> 0 /\ ops.iao_ofst = Var v /\
      (?delta. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v =
               [Ptr (Allocation aid) delta]) /\
      ~bp_may_include_untracked_root (dfg_build_function fn)
        (bp_analyze (cfg_analyze fn) fn) [] v /\
      ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
      ?b z. FLOOKUP t.vs_allocas aid = SOME (b,z) /\ b <= off /\ off + len <= b + z
End

Theorem le_static_access_at_landed:
  le_static_access_at mem_check_exempt fn inst t <=> le_static_access_ok fn inst t
Proof
  simp[le_static_access_at_def, le_static_access_ok_def]
QED

Definition le_sites_at_def:
  le_sites_at ex X fn s <=>
    !fuel.
      let vs = frame_visits [] (trace_function fuel X fn s) in
      dyn_sep_at ex vs /\
      (!k. k < LENGTH vs ==> le_static_sites_ok fn vs k) /\
      EVERY (\(e,f,inst,t). le_static_access_at ex fn inst t) vs
End

Theorem le_sites_at_landed:
  le_sites_at mem_check_exempt X fn s <=> le_sites_ok X fn s
Proof
  simp[le_sites_at_def, le_sites_ok_def, dyn_sep_at_landed,
       le_static_access_at_landed]
QED

Theorem le_sites_at_mono:
  (!f i t. ex f i t ==> ex' f i t) /\ le_sites_at ex X fn s ==>
  le_sites_at ex' X fn s
Proof
  strip_tac >>
  `!p : list_visit. (\(e,f,i,t). ex f i t) p ==> (\(e,f,i,t). ex' f i t) p` by
    simp[pairTheory.FORALL_PROD] >>
  `!vs k g. gen_demanded_at ex' vs k g ==> gen_demanded_at ex vs k g` by
    (simp[gen_demanded_at_def] >> metis_tac[]) >>
  `!vs. dyn_sep_at ex vs ==> dyn_sep_at ex' vs` by
    (simp[dyn_sep_at_def] >> metis_tac[]) >>
  `!fn i t. le_static_access_at ex fn i t ==> le_static_access_at ex' fn i t` by
    (simp[le_static_access_at_def] >> metis_tac[]) >>
  fs[le_sites_at_def, EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]
QED

Definition le_key_demanded_def:
  le_key_demanded ex ctx vs k key <=>
    case (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca of
      NONE => T
    | SOME (Allocation aid) =>
        if allocation_is_dynamic ctx.lctx_dfg (Allocation aid) then
          ?n j r. FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
            k <= j /\ j < LENGTH vs /\ ~((\(e,f,i,t). ex f i t) (EL j vs)) /\
            gen_access (roots_at vs j) (EL j vs) (aid,n) r
        else T
End

Theorem le_key_demanded_earlier_dynamic:
  k <= j /\ le_key_demanded ex ctx vs j key /\
  (!aid. (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
         SOME (Allocation aid) /\ allocation_is_dynamic ctx.lctx_dfg (Allocation aid) ==>
    FLOOKUP (roots_at vs k).re_counts aid = FLOOKUP (roots_at vs j).re_counts aid) ==>
  le_key_demanded ex ctx vs k key
Proof
  Cases_on `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca`
  >- simp[le_key_demanded_def] >>
  rename1 `_ = SOME alloc` >> Cases_on `alloc` >>
  simp[le_key_demanded_def] >>
  metis_tac[LESS_EQ_TRANS]
QED

Theorem le_key_demanded_earlier:
  k <= j /\ le_key_demanded ex ctx vs j key /\
  (!aid. (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca =
         SOME (Allocation aid) ==>
    FLOOKUP (roots_at vs k).re_counts aid = FLOOKUP (roots_at vs j).re_counts aid) ==>
  le_key_demanded ex ctx vs k key
Proof
  metis_tac[le_key_demanded_earlier_dynamic]
QED

Theorem le_key_demanded_append:
  k < LENGTH vs /\ le_key_demanded ex ctx vs k key ==>
  le_key_demanded ex ctx (vs ++ rest) k key
Proof
  Cases_on `(load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca`
  >- simp[le_key_demanded_def] >>
  rename1 `_ = SOME alloc` >> Cases_on `alloc` >>
  simp[le_key_demanded_def] >> rw[] >>
  first_x_assum drule >> strip_tac >>
  rename1 `gen_access (roots_at vs j) (EL j vs) (aid,count_j) r` >>
  qexistsl_tac [`count_j`, `j`, `r`] >>
  drule le_roots_at_append >> disch_then (qspec_then `rest` strip_assume_tac) >>
  `j < LENGTH rest + LENGTH vs` by simp[] >>
  metis_tac[le_roots_at_append]
QED

Theorem le_occ_prefix_demand_trace:
  wf_function fn /\ fn_entry_state fn s0 /\ le_occ_prefix C fn s0 h i s /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ k < LENGTH vs /\
  le_key_demanded ex ctx vs k key /\ (!j. j < k ==> ~((\(e,f,i,t). ex f i t) (EL j vs))) ==>
  ?m ws pre rest.
    ws = frame_visits [] (trace_function m C fn s0) /\ ws = pre ++ rest /\
    LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
      (le_occ_visits h ++ [(i,s)]) pre /\
    le_key_demanded ex ctx ws k key /\
    (!j. j < k ==> ~((\(e,f,i,t). ex f i t) (EL j ws)))
Proof
  strip_tac >>
  drule_all le_occ_prefix_trace_visits >>
  disch_then (qx_choosel_then [`other`, `pre`, `rest`] strip_assume_tac) >>
  qabbrev_tac `m = MAX fuel other` >>
  `fuel <= m /\ other <= m` by simp[Abbr `m`] >>
  qabbrev_tac `ws = frame_visits [] (trace_function m C fn s0)` >>
  `?more. ws = vs ++ more` by metis_tac[le_frame_visits_fuel_prefix, markerTheory.Abbrev_def] >>
  `?tail. ws = pre ++ (rest ++ tail)` by
    metis_tac[le_frame_visits_fuel_prefix, APPEND_ASSOC, markerTheory.Abbrev_def] >>
  qexistsl_tac [`m`, `ws`, `pre`, `rest ++ tail`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[Abbr `ws`]
  >- metis_tac[le_key_demanded_append] >>
  rpt strip_tac >> `j < LENGTH vs` by decide_tac >>
  metis_tac[le_roots_at_append]
QED

Theorem le_occ_nonexempt_from_trace:
  vs = pre ++ rest /\ LENGTH (le_occ_visits es) <= k /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits es ++ later) pre /\
  (!j. j < k ==> ~((\(e,f,i,t). ex f i t) (EL j vs))) ==>
  EVERY (le_occ_nonexempt ex fn) es
Proof
  strip_tac >> simp[le_occ_nonexempt_visits, EVERY_EL] >> rpt strip_tac >>
  `n < k /\ n < LENGTH (le_occ_visits es ++ later)` by simp[] >>
  drule_all frame_history_trace_prefix_index >>
  disch_then (qspec_then `rest` strip_assume_tac) >>
  `EL n (le_occ_visits es ++ later) = EL n (le_occ_visits es)` by simp[EL_APPEND1] >>
  qpat_x_assum `!j. _ ==> ~((\(e,f,i,t). ex f i t) _)` (qspec_then `n` mp_tac) >>
  asm_simp_tac (srw_ss()) [] >>
  Cases_on `EL n (le_occ_visits es)` >> simp[]
QED

Theorem le_occ_trace_nonexempt:
  vs = pre ++ rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits es ++ later) pre /\
  EVERY (le_occ_nonexempt ex fn) es ==>
  !j. j < LENGTH (le_occ_visits es) ==> ~((\(e,f,i,t). ex f i t) (EL j vs))
Proof
  strip_tac >> qx_gen_tac `j` >> disch_tac >>
  `j < LENGTH (le_occ_visits es ++ later)` by simp[] >>
  drule_all frame_history_trace_prefix_index >>
  disch_then (qspec_then `rest` strip_assume_tac) >>
  `EL j (le_occ_visits es ++ later) = EL j (le_occ_visits es)` by simp[EL_APPEND1] >>
  qpat_x_assum `EVERY (le_occ_nonexempt ex fn) es` mp_tac >>
  PURE_REWRITE_TAC[le_occ_nonexempt_visits, EVERY_EL] >>
  disch_then (qspec_then `j` mp_tac) >>
  asm_simp_tac (srw_ss()) [] >>
  Cases_on `EL j (le_occ_visits es)` >> simp[]
QED

Theorem le_dynamic_sites_disjoint:
  dyn_sep_at ex vs /\ k < LENGTH vs /\
  allocation_is_dynamic dfg (Allocation aid) /\
  allocation_is_dynamic dfg (Allocation bid) /\ aid <> bid /\
  FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
  FLOOKUP (roots_at vs k).re_counts bid = SOME m /\
  gen_demanded_at ex vs k (aid,n) /\ gen_demanded_at ex vs k (bid,m) /\
  le_site_at dfg vs k aid = SOME (a,z) /\ le_site_at dfg vs k bid = SOME (b,w) /\
  0 < z /\ 0 < w ==>
  regions_disjoint (a,z) (b,w)
Proof
  strip_tac >> gvs[le_site_at_def] >>
  qpat_x_assum `dyn_sep_at ex vs` (mp_tac o REWRITE_RULE [dyn_sep_at_def]) >>
  disch_then (qspec_then `k` mp_tac) >> simp[regions_disjoint_def] >>
  metis_tac[pairTheory.PAIR_EQ]
QED

Theorem le_static_site_disjoint:
  le_static_sites_ok fn vs k /\
  aid IN le_static_ids fn /\ ~allocation_is_dynamic dfg (Allocation aid) /\
  (bid IN le_static_ids fn \/ allocation_is_dynamic dfg (Allocation bid)) /\
  aid <> bid /\
  le_site_at dfg vs k aid = SOME (b,z) /\
  le_site_at dfg vs k bid = SOME (b',z') ==>
  regions_disjoint (b,z) (b',z')
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  qabbrev_tac `visit = EL k vs` >> PairCases_on `visit` >>
  gvs[markerTheory.Abbrev_def, le_static_sites_ok_def, le_site_at_def] >>
  first_x_assum (qspecl_then [`aid`, `b`, `z`] mp_tac) >> simp[] >>
  Cases_on `allocation_is_dynamic dfg (Allocation bid)` >>
  gvs[AllCaseEqs(), regions_disjoint_def] >> metis_tac[]
QED

Theorem le_demanded_sites_disjoint:
  dyn_sep_at ex vs /\ k < LENGTH vs /\ le_static_sites_ok fn vs k /\
  aid <> bid /\ le_site_at dfg vs k aid = SOME (a,z) /\ le_site_at dfg vs k bid = SOME (b,w) /\
  0 < z /\ 0 < w /\
  (!id. id = aid \/ id = bid ==>
    if allocation_is_dynamic dfg (Allocation id) then
      ?n. FLOOKUP (roots_at vs k).re_counts id = SOME n /\ gen_demanded_at ex vs k (id,n)
    else id IN le_static_ids fn) ==>
  regions_disjoint (a,z) (b,w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!id. _ ==> _` (qspec_then `bid` mp_tac) >>
  qpat_x_assum `!id. _ ==> _` (qspec_then `aid` mp_tac) >>
  Cases_on `allocation_is_dynamic dfg (Allocation aid)` >>
  Cases_on `allocation_is_dynamic dfg (Allocation bid)` >>
  ASM_SIMP_TAC bool_ss [] >> rpt strip_tac
  >- metis_tac[le_dynamic_sites_disjoint]
  >- (mp_tac (Q.INST [`aid` |-> `bid`, `bid` |-> `aid`, `b` |-> `b`, `z` |-> `w`,
         `b'` |-> `a`, `z'` |-> `z`] le_static_site_disjoint) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
      simp[regions_disjoint_def] >> metis_tac[]) >>
  metis_tac[le_static_site_disjoint]
QED

Theorem le_dynamic_site_value_at:
  le_dyn_rooted fn vs /\ k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  def_available_at fn bb (SOME inst) v /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  allocation_is_dynamic dfg (Allocation aid) /\ lookup_var v s = SOME w ==>
  ?n b z. FLOOKUP (roots_at vs k).re_vars v = SOME (aid,n) /\
    FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
    le_site_at dfg vs k aid = SOME (b,z) /\
    (!d. off = SOME d ==> w = n2w (b + d))
Proof
  simp[le_dyn_rooted_def, le_site_at_def] >> strip_tac >>
  first_x_assum drule >>
  simp[le_dyn_value_def, le_dyn_fresh_def] >> strip_tac >>
  `?n b z. FLOOKUP (roots_at vs k).re_vars v = SOME (aid,n) /\
     FLOOKUP (roots_at vs k).re_sites (aid,n) = SOME (b,z) /\
     (!d. off = SOME d ==> w = n2w (b + d))` by metis_tac[] >>
  `FLOOKUP (roots_at vs k).re_counts aid = SOME n` by metis_tac[] >>
  qexistsl_tac [`n`, `b`, `z`] >> simp[]
QED

Theorem le_fixed_offset_within_site:
  ssa_form fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME d)) /\
  w = (n2w (b + d) : 256 word) /\ b <= w2n w /\
  w2n w + len <= b + z /\ b + z <= dimword (:256) ==>
  w2n w = b + d /\ d + len <= z
Proof
  strip_tac >>
  `MEM (Ptr (Allocation aid) (SOME d)) (bp_get_ptrs bp v)` by
    (qpat_x_assum `bp_ptr_from_op _ _ = _` mp_tac >>
     simp[bp_ptr_from_op_def, AllCaseEqs()]) >>
  `d < dimword (:256)` by metis_tac[le_bp_fixed_offset_in_word] >>
  qabbrev_tac `limit = dimword (:256)` >>
  `w2n w = (b + d) MOD limit` by simp[Abbr `limit`] >>
  `b + d < limit` by
    (CCONTR_TAC >>
     `(b + d) MOD limit = b + d - limit` by
       (irule MOD_UNIQUE >> qexists_tac `1` >> simp[] >> decide_tac) >>
     decide_tac) >>
  fs[LESS_MOD] >> decide_tac
QED

Theorem le_dynamic_access_contained:
  dyn_sep_at ex vs /\ k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  ~((\(e,f,i,t). ex f i t) (EL k vs)) /\
  (mem_write_ops inst = SOME ops /\ MEM (off,len) (source_memory_write_ranges inst s) \/
   mem_read_ops inst = SOME ops /\ MEM (off,len) (source_memory_read_ranges inst s)) /\
  len <> 0 /\ ops.iao_ofst = Var src /\
  FLOOKUP (roots_at vs k).re_vars src = SOME (aid,n) /\
  FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
  allocation_is_dynamic dfg (Allocation aid) ==>
  gen_access (roots_at vs k) (EL k vs) (aid,n) (off,len) /\
  ?b z. le_site_at dfg vs k aid = SOME (b,z) /\
        b <= off /\ off + len <= b + z /\ b + z <= dimword (:256)
Proof
  strip_tac >>
  `gen_access (roots_at vs k) (EL k vs) (aid,n) (off,len)` by
    (simp[gen_access_def] >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `dyn_sep_at ex vs` (mp_tac o REWRITE_RULE [dyn_sep_at_def]) >>
  disch_then (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >>
  simp[le_site_at_def] >> metis_tac[]
QED

Theorem le_occ_normalize_address_root:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inst.inst_opcode <> PHI /\ MEM addr inst.inst_operands /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  R = FOLDL (le_occ_root_step fn) empty_roots es /\
  normalize_operand dfg [] addr = Var v ==>
  def_available_at fn bb (SOME inst) v /\
  eval_operand (Var v) s = eval_operand addr s /\
  ?src. addr = Var src /\ bp_get_ptrs bp src = bp_get_ptrs bp v /\
        FLOOKUP R.re_vars src = FLOOKUP R.re_vars v
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label` by
    metis_tac[lookup_block_MEM, le_occ_prefix_reachable] >>
  `?j. j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = inst` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `!u. addr = Var u ==> def_available_at fn bb (SOME inst) u` by
    (rpt strip_tac >> irule le_reachable_ssa_ordinary_available >> metis_tac[]) >>
  `def_available_at fn bb (SOME inst) v` by
    metis_tac[le_reachable_normalize_ordinary_use_available] >>
  `eval_operand (Var v) s = eval_operand addr s` by
    (mp_tac (Q.INST [`i` |-> `inst`, `op` |-> `addr`, `visited` |-> `[]`]
       le_occ_available_normalize_eval) >>
     metis_tac[]) >>
  simp[] >>
  drule_all le_available_normalize_ptrs >> strip_tac >>
  `normalize_operand (dfg_build_function fn) [] addr = Var v` by metis_tac[] >>
  drule_all le_occ_available_normalize_roots >> strip_tac >>
  gvs[]
QED

Theorem le_dynamic_reached_address_site:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ le_occ_prefix C fn s0 es inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inst.inst_opcode <> PHI /\ MEM addr inst.inst_operands /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\ le_dyn_rooted fn vs /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  normalize_operand dfg [] addr = Var v /\ eval_operand addr s = SOME w /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\ allocation_is_dynamic dfg (Allocation aid) ==>
  ?src n b z. addr = Var src /\
    FLOOKUP (roots_at vs k).re_vars src = SOME (aid,n) /\
    FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
    le_site_at dfg vs k aid = SOME (b,z) /\
    (!d. delta = SOME d ==> w = n2w (b + d))
Proof
  strip_tac >>
  drule_all (Q.INST [`R` |-> `roots_at vs k`] le_occ_normalize_address_root) >>
  strip_tac >>
  `lookup_var v s = SOME w` by fs[eval_operand_def] >>
  drule_all le_dynamic_site_value_at >> strip_tac >>
  qexistsl [`src`, `n`, `b`, `z`] >> metis_tac[]
QED

Theorem le_dynamic_original_address_site:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ le_occ_prefix C fn s0 es inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inst.inst_opcode <> PHI /\ MEM addr inst.inst_operands /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\ le_dyn_rooted fn vs /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  (addr = Var v \/ normalize_operand dfg [] addr = Var v) /\
  eval_operand addr s = SOME w /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\ allocation_is_dynamic dfg (Allocation aid) ==>
  ?src n b z. addr = Var src /\
    FLOOKUP (roots_at vs k).re_vars src = SOME (aid,n) /\
    FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
    le_site_at dfg vs k aid = SOME (b,z) /\
    (!d. delta = SOME d ==> w = n2w (b + d))
Proof
  strip_tac
  >- (`MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label` by
        metis_tac[lookup_block_MEM, le_occ_prefix_reachable] >>
      `MEM inst bb.bb_instructions` by
        metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11, EL_MEM] >>
      `def_available_at fn bb (SOME inst) v` by
        (irule le_reachable_ssa_ordinary_available >> metis_tac[]) >>
      `lookup_var v s = SOME w` by gvs[eval_operand_def] >>
      drule_all le_dynamic_site_value_at >> strip_tac >>
      qexistsl [`v`, `n`, `b`, `z`] >> metis_tac[]) >>
  metis_tac[le_dynamic_reached_address_site]
QED

Theorem le_occ_dynamic_memory_load_site:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es inst s /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\ le_dyn_rooted fn vs /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [addr] /\
  (addr = Var v \/ normalize_operand dfg [] addr = Var v) /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\ allocation_is_dynamic dfg (Allocation aid) ==>
  ?src ops w n b z. addr = Var src /\
    mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var src /\
    eval_operand addr s = SOME w /\ source_memory_read_ranges inst s = [(w2n w,32)] /\
    FLOOKUP (roots_at vs k).re_vars src = SOME (aid,n) /\
    FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
    le_site_at dfg vs k aid = SOME (b,z) /\
    (!d. delta = SOME d ==> w = n2w (b + d))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?raw. addr = Var raw` by (Cases_on `addr` >> fs[normalize_operand_def]) >>
  pop_assum strip_assume_tac >>
  `inst.inst_operands = [Var raw]` by simp[] >>
  drule_all le_occ_memory_load_range >> strip_tac >>
  `eval_operand addr s = SOME w` by simp[] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  pop_assum strip_assume_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `s0` |-> `s0`, `es` |-> `es`,
    `inst` |-> `inst`, `s` |-> `s`, `bb` |-> `bb`, `addr` |-> `addr`,
    `k` |-> `k`, `e` |-> `e`, `vs` |-> `vs`, `dfg` |-> `dfg`, `bp` |-> `bp`,
    `v` |-> `v`, `w` |-> `w`, `aid` |-> `aid`, `delta` |-> `delta`]
    le_dynamic_original_address_site) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  strip_tac >>
  qexistsl [`raw`, `ops`, `w`, `n`, `b`, `z`] >> gvs[]
QED

Theorem le_unbounded_bp_origins:
  ssa_form fn ==> ptr_bp_origins fn (bp_analyze cfg fn)
Proof
  strip_tac >> irule (BETA_RULE (Q.SPECL
    [`cfg`, `fn`, `ptr_bp_origins fn`] bp_analyze_invariant)) >>
  simp[ptr_bp_origins_empty] >> rpt strip_tac >>
  drule (Q.INST [`order` |-> `cfg.cfg_dfs_pre`] ptr_bp_iterate_origins) >>
  disch_then (qspecl_then [`cfg`, `SUC 0`] mp_tac) >>
  Cases_on `bp_one_pass fn cfg.cfg_dfs_pre r` >> simp[bp_iterate_fuel_def]
QED

Theorem le_ptr_closure:
  ssa_form fn /\ FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  MEM (Ptr (Allocation aid) off) (bp_get_ptrs (bp_analyze cfg fn) v) ==>
  v IN pointer_derived_vars fn R
Proof
  strip_tac >> drule le_unbounded_bp_origins >>
  simp[ptr_bp_origins_def] >> strip_tac >>
  `v IN pointer_derived_vars fn (ptr_bp_alloc_roots fn aid)` by metis_tac[] >>
  `ptr_bp_alloc_roots fn aid SUBSET R` by
    (simp[SUBSET_DEF, ptr_bp_alloc_roots_def] >> rpt strip_tac >>
     rename1 `bp_inst_output inst = SOME out` >>
     `?rest. inst.inst_outputs = out::rest` by
       (Cases_on `inst.inst_outputs` >>
        gvs[bp_inst_output_def, inst_output_def, oHD_def] >>
        Cases_on `t` >> gvs[]) >>
     metis_tac[]) >>
  mp_tac (Q.SPECL [`ptr_bp_alloc_roots fn aid`, `R`] pointer_derived_vars_mono) >>
  simp[ptr_bp_alloc_roots_finite, SUBSET_DEF] >> metis_tac[]
QED

Theorem le_nonmemory_address_untracked:
  ssa_form fn /\ FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  (* no tracked memory pointer is the address operand of a storage, transient,
     calldata or data-section load or store *)
  (!inst v rest.
     MEM inst (fn_insts fn) /\
     MEM inst.inst_opcode le_nonmemory_opcodes /\
     inst.inst_operands = Var v :: rest ==>
     v NOTIN pointer_derived_vars fn R) /\
  MEM inst (fn_insts fn) /\
  MEM inst.inst_opcode le_nonmemory_opcodes /\
  inst.inst_operands = Var v :: rest ==>
  bp_get_ptrs (bp_analyze cfg fn) v = []
Proof
  strip_tac >> Cases_on `bp_get_ptrs (bp_analyze cfg fn) v` >> simp[] >>
  `MEM h (bp_get_ptrs (bp_analyze cfg fn) v)` by simp[] >>
  Cases_on `h` >> rename1 `Ptr alloc off` >> Cases_on `alloc` >>
  drule_all le_ptr_closure >> metis_tac[]
QED

Theorem le_normalize_pointer_derived:
  !dfg visited op v.
    dfg = dfg_build_function fn /\ wf_function fn /\ FINITE R /\
    normalize_operand dfg visited op = Var v /\ v IN pointer_derived_vars fn R ==>
    ?u. op = Var u /\ u IN pointer_derived_vars fn R
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `MEM v visited` >- gvs[Once normalize_operand_def] >>
      Cases_on `FLOOKUP dfg.dfg_defs v` >- gvs[Once normalize_operand_def] >>
      rename1 `FLOOKUP dfg.dfg_defs v = SOME di` >>
      reverse (Cases_on `di.inst_opcode = ASSIGN`)
      >- gvs[Once normalize_operand_def] >>
      Cases_on `di.inst_operands` >- gvs[Once normalize_operand_def] >>
      Cases_on `t` >> gvs[Once normalize_operand_def] >>
      `dfg_get_def (dfg_build_function fn) v = SOME di` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      irule pointer_derived_vars_edge >> simp[] >>
      qexistsl [`di`, `u`] >> simp[is_pointer_preserving_op_def])
  >- simp[normalize_operand_def]
  >- simp[normalize_operand_def]
QED

Theorem le_nonmemory_normalized_address_untracked:
  wf_function fn /\ ssa_form fn /\ FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
     MEM inst (fn_insts fn) /\
     MEM inst.inst_opcode le_nonmemory_opcodes /\
     inst.inst_operands = Var v :: rest ==>
     v NOTIN pointer_derived_vars fn R) /\
  MEM inst (fn_insts fn) /\
  MEM inst.inst_opcode le_nonmemory_opcodes /\
  inst.inst_operands = addr :: rest /\
  normalize_operand (dfg_build_function fn) [] addr = Var v ==>
  bp_get_ptrs (bp_analyze cfg fn) v = []
Proof
  strip_tac >> Cases_on `bp_get_ptrs (bp_analyze cfg fn) v` >> simp[] >>
  `MEM h (bp_get_ptrs (bp_analyze cfg fn) v)` by simp[] >>
  Cases_on `h` >> rename1 `Ptr alloc off` >> Cases_on `alloc` >>
  drule_all le_ptr_closure >> strip_tac >>
  mp_tac (Q.SPECL [`dfg_build_function fn`, `[]`, `addr`, `v`]
    le_normalize_pointer_derived) >> simp[] >> metis_tac[]
QED

Triviality le_operand_memloc_untracked:
  (!v. op = Var v ==> bp_get_ptrs bp v = []) ==>
  (operand_to_memloc dfg bp space op).ml_alloca = NONE
Proof
  Cases_on `op` >> simp[operand_to_memloc_def, bp_segment_from_ops_def,
    bp_ptr_from_op_def, ml_undefined_def]
QED

Theorem le_nonmemory_generation_untracked:
  wf_function fn /\ ssa_form fn /\ FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
     MEM inst (fn_insts fn) /\
     MEM inst.inst_opcode le_nonmemory_opcodes /\
     inst.inst_operands = Var v :: rest ==>
     v NOTIN pointer_derived_vars fn R) /\
  MEM inst (fn_insts fn) /\
  ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze cfg fn /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  le_transfer_generates ctx inst key op ==>
  (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key).ml_alloca = NONE
Proof
  strip_tac >>
  drule_all le_configured_generation_key_memloc >> strip_tac >>
  `MEM inst.inst_opcode le_nonmemory_opcodes /\ ?a rest. inst.inst_operands = a::rest` by
    (fs[le_transfer_generates_def] >>
     imp_res_tac le_configured_load_opcode >>
     imp_res_tac le_configured_store_opcode >>
     gvs[le_nonmemory_opcodes_def]) >>
  qpat_x_assum `load_key_to_memloc _ _ _ _ = _` SUBST1_TAC >>
  irule le_operand_memloc_untracked >> simp[] >> rpt strip_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `inst`, `R` |-> `R`,
                      `rest` |-> `rest`, `cfg` |-> `cfg`, `v` |-> `v`]
        le_nonmemory_address_untracked) >> simp[] >>
      disch_then irule >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `inst`, `R` |-> `R`,
                  `rest` |-> `rest`, `cfg` |-> `cfg`, `v` |-> `v`, `addr` |-> `a`]
    le_nonmemory_normalized_address_untracked) >> simp[] >>
  disch_then irule >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem le_nonmemory_retained_step_keeps:
  wf_function fn /\ ssa_form fn /\ FINITE R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  (!inst v rest.
     MEM inst (fn_insts fn) /\
     MEM inst.inst_opcode le_nonmemory_opcodes /\
     inst.inst_operands = Var v :: rest ==>
     v NOTIN pointer_derived_vars fn R) /\
  MEM inst (fn_insts fn) /\ inst = EL n bb.bb_instructions /\ inst_wf inst /\
  ctx.lctx_dfg = dfg_build_function fn /\ ctx.lctx_bp = bp_analyze cfg fn /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  wf_alias_sets ctx.lctx_aliases /\ le_inst_operands_valid ctx.lctx_dfg inst s /\
  FLOOKUP (unwrap_load_lattice (load_transfer ctx inst initial)) key = SOME ops /\
  (!op. ops = [op] ==> ~le_transfer_generates ctx inst key op) /\
  le_location_range sites
    (load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp ctx.lctx_addr_space key)
    a (addr_space_word_scale ctx.lctx_addr_space) ==>
  le_occ_keeps ctx.lctx_addr_space a (StepOcc bb n fuel s t)
Proof
  strip_tac >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  irule le_configured_retained_step_keeps >>
  qexistsl [`ctx`, `initial`, `EL n bb.bb_instructions`, `key`, `ops`] >> simp[] >>
  qexists_tac `sites` >> simp[] >> rpt strip_tac >>
  gvs[] >>
  drule_all le_configured_store_write_generation >> strip_tac >>
  drule_all le_nonmemory_generation_untracked >> strip_tac >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) s` by fs[] >>
  drule_all le_configured_unrooted_generation_range >>
  gvs[w2n_n2w, LESS_MOD]
QED
