(*
 * The shared transport of the dynamic separation fact along
 * O2 passes and its SimplifyCFG instance.
 *)
Theory o2DynSepTransport
Ancestors
  o2FmpLoweringHandoffDefs o2DynRootsDefs o2MiddleStretchDefs o2MiddleStretch
  ctxLookupAgree ctxLookupAgreeHelpers o1PassContract venomPassSchedule venomWf list
  o1FrameLockstep simplifyCfgPhiBlockSemantics venomWfProps finite_map
  o2FmpHandoffDynRoots o2ScfgDjumpInvariantDefs rich_list arithmetic o1ContractSimplifyCfgSrcFrame
  o2FmpHandoffDynTrace dftGasFromListTraceDefs
  o2ScfgDjumpStickyShape simplifyCfgWfssa o1ContractSimplifyCfg o2PassContract
  o1PassLift simplifyCfgPhiRepair simplifyCfgStruct simplifyCfgDefs
  simplifyCfgMergePaths simplifyCfgReachuses o2UnitShapeDefs
  o2ScfgDjumpMergeRun o2ScfgDjumpMergeEntry o2ScfgDjumpRoundPhi o2ScfgDjumpRoundShape
  o2ScfgDjumpBypassRun o2ScfgDjumpBypassEntry simplifyCfgBypassPhiClosure simplifyCfgBypassShape
  simplifyCfgMergeSegment simplifyCfgMergeSemantics simplifyCfgAvailability simplifyCfgControl
  o2ScfgDjumpPhiFixups venomExecSemantics instIdxIndep simplifyCfgFragments simplifyCfgControlExec
  simplifyCfgPhiLabels

(* Related variables agree on their roots both ways: the source root of u is
   the target root of v mapped through a generation map.  Source variables
   with no partner are free. *)
Definition env_corr_def:
  env_corr V (G : num # num -> num # num) (E' : (string, num # num) fmap) E <=>
    !v u. V v u ==> FLOOKUP E u = OPTION_MAP G (FLOOKUP E' v)
End

(* A target visit matched to a source visit, both read after their block
   entry roots: the same allocation, its roots respected once G relates the
   new generations, derived roots respected, every target access outside a
   decode read covered by one outside a decode read, revert forwarding only
   where the target forwards. *)
Definition visit_pair_ok_def:
  visit_pair_ok V ((e',f',i',u') : list_visit) ((e,f,i,u) : list_visit) <=>
    dyn_alloc_site i' u' = dyn_alloc_site i u /\
    (IS_SOME (dyn_alloc_site i u) ==>
       i'.inst_id = i.inst_id /\
       !G R' R.
         env_corr V G R'.re_vars R.re_vars /\
         G (i'.inst_id, SUC (option_CASE (FLOOKUP R'.re_counts i'.inst_id) 0 I)) =
           (i.inst_id, SUC (option_CASE (FLOOKUP R.re_counts i.inst_id) 0 I)) ==>
         env_corr V G (gen_step i' u' R').re_vars (gen_step i u R).re_vars) /\
    (dyn_alloc_site i u = NONE ==>
       !G E' E. env_corr V G E' E ==>
         env_corr V G (set_prov E' i'.inst_outputs (gen_derived_root E' i'))
           (set_prov E i.inst_outputs (gen_derived_root E i))) /\
    !ops' v' r.
      ((mem_write_ops i' = SOME ops' /\ MEM r (source_memory_write_ranges i' u')) \/
       (mem_read_ops i' = SOME ops' /\ MEM r (source_memory_read_ranges i' u'))) /\
      ops'.iao_ofst = Var v' /\ ~decode_read_at f' i' u' ==>
      ?ops v. V v' v /\ ~decode_read_at f i u /\
        (in_revert_forward f u ==> in_revert_forward f' u') /\ ops.iao_ofst = Var v /\
        ((mem_write_ops i = SOME ops /\ MEM r (source_memory_write_ranges i u)) \/
         (mem_read_ops i = SOME ops /\ MEM r (source_memory_read_ranges i u)))
End

(* A target-only visit neither allocates nor touches memory. *)
Definition visit_stutter_ok_def:
  visit_stutter_ok ((e',f',i',u') : list_visit) <=>
    dyn_alloc_site i' u' = NONE /\ mem_write_ops i' = NONE /\ mem_read_ops i' = NONE
End

(* Between two matched visits: from related roots after the earlier pair's
   steps, the target-only and source-only visits in between and the block
   entry roots of the later pair give related roots again. *)
Definition visit_gap_ok_def:
  visit_gap_ok V (ws : list_visit list) (w : list_visit) (vs : list_visit list) (v : list_visit) <=>
    !G R' R. env_corr V G R'.re_vars R.re_vars ==>
      env_corr V G (visit_roots (FOLDL visit_step R' ws) w).re_vars
        (visit_roots (FOLDL visit_step R vs) v).re_vars
End

(* Target visits ws against source visits vs: m is monotone and strict on the
   matched visits (outside St), each matched pair and each gap before a
   matched visit is related. *)
Definition dyn_visit_sim_def:
  dyn_visit_sim V St m (vs : list_visit list) (ws : list_visit list) <=>
    (!j. j < LENGTH ws ==> m j < LENGTH vs) /\
    (!i j. i <= j /\ j < LENGTH ws ==> m i <= m j) /\
    (!i j. i < j /\ j < LENGTH ws /\ ~St i /\ ~St j ==> m i < m j) /\
    (!j. j < LENGTH ws /\ ~St j ==> visit_pair_ok V (EL j ws) (EL (m j) vs)) /\
    (!j. j < LENGTH ws /\ St j ==> visit_stutter_ok (EL j ws)) /\
    (!j. j < LENGTH ws /\ ~St j /\ (!k. k < j ==> St k) ==>
       visit_gap_ok V (TAKE j ws) (EL j ws) (TAKE (m j) vs) (EL (m j) vs)) /\
    !i j. i < j /\ j < LENGTH ws /\ ~St i /\ ~St j /\ (!k. i < k /\ k < j ==> St k) ==>
      visit_gap_ok V (TAKE (j - SUC i) (DROP (SUC i) ws)) (EL j ws)
        (TAKE (m j - SUC (m i)) (DROP (SUC (m i)) vs)) (EL (m j) vs)
End


(* visit_pair_ok with its derived-root clause and its memory clause read at
   the pair's own root maps R' and R, the other clauses verbatim: a pass
   that rewrites a use to the variable it copies (AssignElimination) keeps
   the root only at the roots its run reaches, where the two agree. *)
Definition visit_pair_roots_ok_def:
  visit_pair_roots_ok V (R':root_env) (R:root_env)
      ((e',f',i',u') : list_visit) ((e,f,i,u) : list_visit) <=>
    dyn_alloc_site i' u' = dyn_alloc_site i u /\
    (IS_SOME (dyn_alloc_site i u) ==>
       i'.inst_id = i.inst_id /\
       !G R1' R1.
         env_corr V G R1'.re_vars R1.re_vars /\
         G (i'.inst_id, SUC (option_CASE (FLOOKUP R1'.re_counts i'.inst_id) 0 I)) =
           (i.inst_id, SUC (option_CASE (FLOOKUP R1.re_counts i.inst_id) 0 I)) ==>
         env_corr V G (gen_step i' u' R1').re_vars (gen_step i u R1).re_vars) /\
    (dyn_alloc_site i u = NONE ==>
       !G. env_corr V G R'.re_vars R.re_vars ==>
         env_corr V G
           (set_prov R'.re_vars i'.inst_outputs (gen_derived_root R'.re_vars i'))
           (set_prov R.re_vars i.inst_outputs (gen_derived_root R.re_vars i))) /\
    !ops' v' r.
      ((mem_write_ops i' = SOME ops' /\ MEM r (source_memory_write_ranges i' u')) \/
       (mem_read_ops i' = SOME ops' /\ MEM r (source_memory_read_ranges i' u'))) /\
      ops'.iao_ofst = Var v' /\ ~decode_read_at f' i' u' ==>
      ?ops v. (V v' v \/ ?x. V v' x /\ FLOOKUP R.re_vars v = FLOOKUP R.re_vars x) /\
        ~decode_read_at f i u /\
        (in_revert_forward f u ==> in_revert_forward f' u') /\ ops.iao_ofst = Var v /\
        ((mem_write_ops i = SOME ops /\ MEM r (source_memory_write_ranges i u)) \/
         (mem_read_ops i = SOME ops /\ MEM r (source_memory_read_ranges i u)))
End

(* A target-only visit that allocates nothing and writes nothing, and each of
   whose non-decode reads through a variable is of a range the nearest earlier
   matched visit wrote through a variable with the same root, roots read from
   the target start environment R0'. *)
Definition dyn_stutter_weak_def:
  dyn_stutter_weak R0' St (ws : list_visit list) j <=>
    case EL j ws of (e',f',i',u') =>
      dyn_alloc_site i' u' = NONE /\ mem_write_ops i' = NONE /\
      !ops' v' r.
        mem_read_ops i' = SOME ops' /\ ops'.iao_ofst = Var v' /\
        MEM r (source_memory_read_ranges i' u') /\ ~decode_read_at f' i' u' ==>
        ?h e f inst s ops v.
          h < j /\ ~St h /\ (!k. h < k /\ k < j ==> St k) /\
          EL h ws = (e,f,inst,s) /\ dyn_alloc_site inst s = NONE /\
          mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
          MEM r (source_memory_write_ranges inst s) /\
          FLOOKUP (visit_roots (FOLDL visit_step R0' (TAKE h ws)) (EL h ws)).re_vars v =
            FLOOKUP (visit_roots (FOLDL visit_step R0' (TAKE j ws)) (EL j ws)).re_vars v' /\
          ~decode_read_at f inst s /\
          (in_revert_forward f s ==> in_revert_forward f' u')
End

(* dyn_visit_sim over visit_pair_roots_ok, each pair read at the roots its
   run reaches from a start environment (R0' target, R0 source).  From
   empty_roots these are roots_at; the start environments let pieces
   compose by append.  A target-only visit may read under dyn_stutter_weak. *)
Definition dyn_visit_sim_roots_def:
  dyn_visit_sim_roots V R0' R0 St m (vs : list_visit list) (ws : list_visit list) <=>
    (!j. j < LENGTH ws ==> m j < LENGTH vs) /\
    (!i j. i <= j /\ j < LENGTH ws ==> m i <= m j) /\
    (!i j. i < j /\ j < LENGTH ws /\ ~St i /\ ~St j ==> m i < m j) /\
    (!j. j < LENGTH ws /\ ~St j ==>
       visit_pair_roots_ok V
         (visit_roots (FOLDL visit_step R0' (TAKE j ws)) (EL j ws))
         (visit_roots (FOLDL visit_step R0 (TAKE (m j) vs)) (EL (m j) vs))
         (EL j ws) (EL (m j) vs)) /\
    (!j. j < LENGTH ws /\ St j ==>
       visit_stutter_ok (EL j ws) \/ dyn_stutter_weak R0' St ws j) /\
    (!j. j < LENGTH ws /\ ~St j /\ (!k. k < j ==> St k) ==>
       visit_gap_ok V (TAKE j ws) (EL j ws) (TAKE (m j) vs) (EL (m j) vs)) /\
    !i j. i < j /\ j < LENGTH ws /\ ~St i /\ ~St j /\ (!k. i < k /\ k < j ==> St k) ==>
      visit_gap_ok V (TAKE (j - SUC i) (DROP (SUC i) ws)) (EL j ws)
        (TAKE (m j - SUC (m i)) (DROP (SUC (m i)) vs)) (EL (m j) vs)
End


(* Root updates for a repaired PHI read the block-entry snapshot. *)
Triviality scfg_phi_roots_set_prov_commute:
  !ps E.
    EVERY (\i. !x. MEM x outs ==>
      ~MEM x i.inst_outputs /\ resolve_phi p i.inst_operands <> SOME (Var x)) ps ==>
    phis_roots (SOME p) (set_prov E outs k) ps =
    set_prov (phis_roots (SOME p) E ps) outs k
Proof
  Induct >> simp[phis_roots_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_roots_def] >>
  `phi_root (SOME p) (set_prov E outs k) h = phi_root (SOME p) E h` by
    (simp[phi_root_def] >> Cases_on `resolve_phi p h.inst_operands` >> simp[] >>
     Cases_on `x` >> gvs[op_root_def,FLOOKUP_set_prov] >> metis_tac[]) >>
  simp[] >> rw[fmap_eq_flookup,FLOOKUP_set_prov] >> metis_tac[]
QED

Triviality scfg_phi_assign_root_step:
  phi_well_formed i.inst_operands /\ i.inst_opcode = PHI /\
  MEM p actual_preds /\ resolve_phi p i.inst_operands = SOME op0 /\
  (fix_phi_inst actual_preds i).inst_opcode = ASSIGN ==>
  (gen_step (fix_phi_inst actual_preds i) s R).re_vars =
  set_prov R.re_vars i.inst_outputs (phi_root (SOME p) R.re_vars i)
Proof
  strip_tac >> drule_all (cj 3 scfg_fix_phi_covered_shape) >>
  simp[simplifyCfgDefsTheory.fix_phi_inst_def,gen_step_def,dyn_alloc_site_def,gen_derived_root_def,phi_root_def]
QED

Triviality scfg_phi_gap_fold:
  !ps ws R.
    LIST_REL (\i (e,f,j,s). j = fix_phi_inst actual_preds i /\
       !r. (visit_roots r (e,f,j,s)).re_vars = r.re_vars) ps ws /\
    EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
      (?op0. resolve_phi p i.inst_operands = SOME op0) /\
      (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\ MEM p actual_preds /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
    (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
       resolve_phi p j.inst_operands <> SOME (Var x)) ==>
    (FOLDL visit_step R ws).re_vars = phis_roots (SOME p) R.re_vars ps
Proof
  Induct >> simp[phis_roots_def] >> rpt gen_tac >> namedCases_on `ws` ["", "w ws"] >> simp[] >>
  PairCases_on `w` >> simp[] >> strip_tac >>
  simp[visit_step_def] >>
  rename1 `LIST_REL _ ps tail` >>
  qmatch_goalsub_abbrev_tac `FOLDL visit_step root tail` >>
  `root.re_vars = set_prov R.re_vars h.inst_outputs (phi_root (SOME p) R.re_vars h)` by
    (simp[Abbr `root`] >> metis_tac[scfg_phi_assign_root_step]) >>
  `(FOLDL visit_step root tail).re_vars = phis_roots (SOME p) root.re_vars ps` by
    (first_x_assum irule >> fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  simp[] >>
  irule scfg_phi_roots_set_prov_commute >>
  fs[EVERY_MEM,ALL_DISTINCT_APPEND,MEM_FLAT,MEM_MAP] >> metis_tac[]
QED

Triviality scfg_phi_roots_env_corr:
  !ps E' E. env_corr $= G E' E ==>
    env_corr $= G (phis_roots prev E' ps) (phis_roots prev E ps)
Proof
  Induct >> simp[phis_roots_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_roots_def] >>
  `phi_root prev E h = OPTION_MAP G (phi_root prev E' h)` by
    (Cases_on `prev` >> simp[phi_root_def] >>
     Cases_on `resolve_phi x h.inst_operands` >> simp[] >>
     Cases_on `x'` >> fs[op_root_def,env_corr_def]) >>
  `env_corr $= G (phis_roots prev E' ps) (phis_roots prev E ps)` by metis_tac[] >>
  fs[env_corr_def,FLOOKUP_set_prov] >> rw[] >> simp[]
QED


Theorem phis_roots_take_prefix:
  !ps. phis_roots prev E ps = phis_roots prev E (TAKE (phi_prefix_length ps) ps)
Proof
  Induct >- simp[phi_prefix_length_def] >> gen_tac >>
  Cases_on `h.inst_opcode = PHI` >>
  simp[phi_prefix_length_def,phis_roots_def,TAKE_def]
QED

Triviality scfg_phi_roots_append:
  !ps. EVERY (\i. i.inst_opcode <> PHI) rest ==>
    phis_roots prev E (ps ++ rest) = phis_roots prev E ps
Proof
  Induct >> simp[phis_roots_def]
  >- (Cases_on `rest` >> simp[phis_roots_def]) >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_roots_def]
QED

(* The converted PHIs are target visits, while the corresponding source
   root updates take place at the next matched visit's block entry. *)
Theorem scfg_phi_repair_gap:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  fn_reachable f bb.bb_label /\ s.vs_prev_bb = SOME p /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  actual_preds = pred_labels f bb.bb_label /\ MEM p actual_preds /\
  (!pb. MEM pb f.fn_blocks /\ MEM bb.bb_label (bb_succs pb) ==>
        fn_reachable f pb.bb_label) /\
  bb.bb_instructions = ps ++ rest /\
  EVERY (\i. i.inst_opcode = PHI /\ (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
  EVERY (\i. i.inst_opcode <> PHI) rest /\
  LIST_REL (\i (a,h,j,u). j = fix_phi_inst actual_preds i /\
      lookup_block u.vs_current_bb h.fn_blocks = SOME bb' /\
      (~block_entry_visit h u \/ EVERY (\i. i.inst_opcode <> PHI) bb'.bb_instructions)) ps ws /\
  lookup_block t.vs_current_bb f'.fn_blocks = SOME bb' /\
  (~block_entry_visit f' t \/ EVERY (\i. i.inst_opcode <> PHI) bb'.bb_instructions) /\
  (!r. (FOLDL visit_step r vs).re_vars = r.re_vars) ==>
  visit_gap_ok $= ws (ev',f',i',t) vs (ev,f,i,s)
Proof
  strip_tac >>
  `MEM bb f.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `!j. MEM j ps ==> MEM j bb.bb_instructions /\ j.inst_opcode = PHI /\
     phi_well_formed j.inst_operands /\
     EVERY (\q. ?op0. resolve_phi q j.inst_operands = SOME op0) actual_preds` by
    (gen_tac >> strip_tac >>
     `MEM j bb.bb_instructions` by simp[] >>
     `j.inst_opcode = PHI` by fs[EVERY_MEM] >>
     `inst_wf j` by (fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[]) >>
     `phi_well_formed j.inst_operands` by gvs[inst_wf_def] >>
     simp[] >> gvs[] >> irule scfg_reachable_pred_coverage >> simp[]) >>
  `ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) ps))` by
    (`EVERY (\j. j.inst_opcode = PHI) ps` by fs[EVERY_MEM] >>
     `TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions = ps` by
       simp[simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append,TAKE_LENGTH_APPEND] >>
     drule_all simplifyCfgPhiSemanticsTheory.scfg_phi_prefix_outputs_distinct >> simp[]) >>
  `!j k x. MEM j ps /\ MEM k ps /\ MEM x j.inst_outputs ==>
      resolve_phi p k.inst_operands <> SOME (Var x)` by
    (rpt strip_tac >>
     `MEM j bb.bb_instructions /\ MEM k bb.bb_instructions /\
      j.inst_opcode = PHI /\ k.inst_opcode = PHI` by metis_tac[] >>
     mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `i` |-> `k`,
       `j` |-> `j`, `p` |-> `p`, `v` |-> `x`] scfg_covered_conversion_source_separate) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `!r a h j u. lookup_block u.vs_current_bb h.fn_blocks = SOME bb' /\
     (~block_entry_visit h u \/ EVERY (\i. i.inst_opcode <> PHI) bb'.bb_instructions) ==>
     (visit_roots r (a,h,j,u)).re_vars = r.re_vars` by
    (rpt gen_tac >> strip_tac >> simp[visit_roots_def,entry_roots_def] >>
     Cases_on `block_entry_visit h u` >> gvs[] >>
     Cases_on `bb'.bb_instructions` >> fs[phis_roots_def]) >>
  `LIST_REL (\i (a,h,j,u). j = fix_phi_inst actual_preds i /\
      !r. (visit_roots r (a,h,j,u)).re_vars = r.re_vars) ps ws` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     rpt gen_tac >> PairCases_on `y` >> simp[] >> metis_tac[]) >>
  `!r. (FOLDL visit_step r ws).re_vars = phis_roots (SOME p) r.re_vars ps` by
    (gen_tac >> irule scfg_phi_gap_fold >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!r. (visit_roots r (ev',f',i',t)).re_vars = r.re_vars` by metis_tac[] >>
  `!r. (visit_roots r (ev,f,i,s)).re_vars = phis_roots (SOME p) r.re_vars ps` by
    simp[visit_roots_def,entry_roots_def,block_entry_visit_def,scfg_phi_roots_append] >>
  simp[visit_gap_ok_def] >> rpt strip_tac >>
  irule scfg_phi_roots_env_corr >> simp[]
QED

Triviality visit_pair_roots_of:
  visit_pair_ok V w' w ==> visit_pair_roots_ok V R' R w' w
Proof
  PairCases_on `w'` >> PairCases_on `w` >>
  simp[visit_pair_ok_def,visit_pair_roots_ok_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!ops' v' r. _ ==> _`
    (qspecl_then [`ops'`,`v'`,`r`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[]
QED

Triviality dyn_sim_stutter_noalloc:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  j < LENGTH ws /\ St j /\ EL j ws = (e,f,i,s) ==> dyn_alloc_site i s = NONE
Proof
  strip_tac >>
  `visit_stutter_ok (EL j ws) \/ dyn_stutter_weak empty_roots St ws j` by
    (fs[dyn_visit_sim_roots_def] >> metis_tac[])
  >- (qpat_x_assum `visit_stutter_ok _` mp_tac >>
      qpat_assum `EL j ws = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[visit_stutter_ok_def]) >>
  qpat_x_assum `dyn_stutter_weak _ _ _ _` mp_tac >>
  simp[dyn_stutter_weak_def]
QED

Triviality dyn_sim_matched_alloc:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\ j < LENGTH ws /\ EL j ws = (e',f',i',s') /\
  dyn_alloc_site i' s' = SOME site ==>
  ~St j /\ m j < LENGTH vs /\
  ?e f i s. EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i s = SOME site /\ i.inst_id = i'.inst_id
Proof
  strip_tac >> `~St j` by (strip_tac >> drule_all dyn_sim_stutter_noalloc >> simp[]) >>
  fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >>
  `visit_pair_roots_ok V (roots_at ws j) (roots_at vs (m j)) (EL j ws) (EL (m j) vs)` by metis_tac[] >>
  qabbrev_tac `v = EL (m j) vs` >> PairCases_on `v` >>
  fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `visit_pair_roots_ok _ _ _ _ _` mp_tac >>
  qpat_assum `EL j ws = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  qpat_assum `_ = EL (m j) vs` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[visit_pair_roots_ok_def] >> strip_tac >>
  qpat_assum `SOME site = dyn_alloc_site _ _` (assume_tac o SYM) >> fs[]
QED

Triviality dyn_sim_generation_map:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws ==>
  ?G. !j e f i s e' f' i' s' site.
    j < LENGTH ws /\ EL j ws = (e',f',i',s') /\ EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i' s' = SOME site ==>
    G (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) =
      (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at vs (m j)).re_counts i.inst_id) 0 I))
Proof
  strip_tac >>
  qabbrev_tac `fresh = \xs j. case EL j xs of (e,f,i,s) =>
    (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at xs j).re_counts i.inst_id) 0 I))` >>
  qabbrev_tac `alloc = \j. case EL j ws of (e,f,i,s) => IS_SOME (dyn_alloc_site i s)` >>
  `!a b. a < b /\ b < LENGTH ws /\ alloc a ==> fresh ws a <> fresh ws b` by
    (rpt strip_tac >> qabbrev_tac `va = EL a ws` >> PairCases_on `va` >>
     qabbrev_tac `vb = EL b ws` >> PairCases_on `vb` >>
     qpat_x_assum `fresh ws a = fresh ws b` mp_tac >>
     qpat_x_assum `alloc a` mp_tac >>
     simp[Abbr `fresh`, Abbr `alloc`, markerTheory.Abbrev_def] >>
     fs[markerTheory.Abbrev_def] >>
     qpat_assum `_ = EL a ws` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `_ = EL b ws` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     simp[optionTheory.IS_SOME_EXISTS] >> rpt strip_tac >>
     metis_tac[fmp_dyn_fresh_distinct]) >>
  `!a b. a < LENGTH ws /\ b < LENGTH ws /\ alloc a /\ alloc b /\
      fresh ws a = fresh ws b ==> a = b` by
    (rpt strip_tac >> Cases_on `a < b` >> Cases_on `b < a` >>
     res_tac >> fs[] >> decide_tac) >>
  qexists_tac `\g. fresh vs (m (@j. j < LENGTH ws /\ alloc j /\ fresh ws j = g))` >>
  rpt strip_tac >>
  `fresh ws j = (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) /\
   alloc j` by simp[Abbr `fresh`,Abbr `alloc`] >>
  `(@a. a < LENGTH ws /\ alloc a /\ fresh ws a = fresh ws j) = j` by
    (irule SELECT_UNIQUE >> metis_tac[]) >>
  qpat_assum `fresh ws j = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[] >>
  simp[Abbr `fresh`]
QED

Triviality dyn_prev_match:
  !j. (?i. i < j /\ ~St i) ==> ?i. i < j /\ ~St i /\ !k. i < k /\ k < j ==> St k
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `St j`
  >- (`i <> j` by metis_tac[] >>
      `i < j` by decide_tac >>
      `?p. p < j /\ ~St p /\ !k. p < k /\ k < j ==> St k` by metis_tac[] >>
      qexists_tac `p` >> simp[] >>
      rpt strip_tac >> Cases_on `k = j` >> fs[] >>
      `k < j` by decide_tac >> metis_tac[]) >>
  qexists_tac `j` >> simp[]
QED

Triviality dyn_roots_gap:
  i < j /\ j < LENGTH vs /\ EL i vs = (e,f,inst,s) ==>
  roots_at vs j = visit_roots
    (FOLDL visit_step (gen_step inst s (roots_at vs i))
      (TAKE (j - SUC i) (DROP (SUC i) vs))) (EL j vs)
Proof
  strip_tac >> `SUC i <= j /\ i < LENGTH vs` by decide_tac >>
  simp[roots_at_def] >>
  `TAKE (SUC i) vs ++ TAKE (j - SUC i) (DROP (SUC i) vs) = TAKE j vs` by
    simp[take_drop_partition] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[FOLDL_APPEND,TAKE_SUC_BY_TAKE,SNOC_APPEND,visit_step_def]
QED

Triviality dyn_pair_step_corr:
  visit_pair_roots_ok V R' R (e',f',i',s') (e,f,i,s) /\ env_corr V G R'.re_vars R.re_vars /\
  (IS_SOME (dyn_alloc_site i' s') ==>
   G (i'.inst_id,SUC (option_CASE (FLOOKUP R'.re_counts i'.inst_id) 0 I)) =
   (i.inst_id,SUC (option_CASE (FLOOKUP R.re_counts i.inst_id) 0 I))) ==>
  env_corr V G (gen_step i' s' R').re_vars (gen_step i s R).re_vars
Proof
  strip_tac >> fs[visit_pair_roots_ok_def] >>
  Cases_on `dyn_alloc_site i s` >> fs[]
  >- simp[gen_step_def] >>
  metis_tac[]
QED

Triviality dyn_sim_roots_corr:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  (!j e f i s e' f' i' s' site.
    j < LENGTH ws /\ EL j ws = (e',f',i',s') /\ EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i' s' = SOME site ==>
    G (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) =
      (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at vs (m j)).re_counts i.inst_id) 0 I))) ==>
  !j. j < LENGTH ws /\ ~St j ==>
    env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars
Proof
  strip_tac >> Induct_on `j` using COMPLETE_INDUCTION >> rpt strip_tac >>
  fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >>
  Cases_on `!k. k < j ==> St k`
  >- (`visit_gap_ok V (TAKE j ws) (EL j ws) (TAKE (m j) vs) (EL (m j) vs)` by metis_tac[] >>
      `env_corr V G empty_roots.re_vars empty_roots.re_vars` by simp[env_corr_def,empty_roots_def] >>
      fs[visit_gap_ok_def,roots_at_def] >> metis_tac[]) >>
  `?i. i < j /\ ~St i /\ !k. i < k /\ k < j ==> St k` by
    (irule dyn_prev_match >> metis_tac[]) >>
  `m i < m j /\ m j < LENGTH vs /\ i < LENGTH ws` by
    (`i < LENGTH ws` by decide_tac >> metis_tac[]) >>
  `env_corr V G (roots_at ws i).re_vars (roots_at vs (m i)).re_vars` by metis_tac[] >>
  `visit_pair_roots_ok V (roots_at ws i) (roots_at vs (m i)) (EL i ws) (EL (m i) vs)` by metis_tac[] >>
  `visit_gap_ok V (TAKE (j - SUC i) (DROP (SUC i) ws)) (EL j ws)
       (TAKE (m j - SUC (m i)) (DROP (SUC (m i)) vs)) (EL (m j) vs)` by metis_tac[] >>
  qabbrev_tac `w = EL i ws` >> PairCases_on `w` >>
  qabbrev_tac `v = EL (m i) vs` >> PairCases_on `v` >>
  `EL i ws = ((w0,w1,w2),w3,w4,w5) /\ EL (m i) vs = ((v0,v1,v2),v3,v4,v5)` by
    fs[markerTheory.Abbrev_def,EQ_SYM_EQ] >>
  `env_corr V G (gen_step w4 w5 (roots_at ws i)).re_vars
                  (gen_step v4 v5 (roots_at vs (m i))).re_vars` by
    (irule dyn_pair_step_corr >> simp[] >> conj_tac
     >- metis_tac[optionTheory.IS_SOME_EXISTS] >>
     metis_tac[]) >>
  `roots_at ws j = visit_roots
    (FOLDL visit_step (gen_step w4 w5 (roots_at ws i)) (TAKE (j-SUC i) (DROP (SUC i) ws)))
    (EL j ws)` by metis_tac[dyn_roots_gap] >>
  `roots_at vs (m j) = visit_roots
    (FOLDL visit_step (gen_step v4 v5 (roots_at vs (m i)))
      (TAKE (m j-SUC (m i)) (DROP (SUC (m i)) vs))) (EL (m j) vs)` by metis_tac[dyn_roots_gap] >>
  simp[] >> fs[visit_gap_ok_def] >> metis_tac[]
QED

Triviality dyn_pair_access:
  visit_pair_roots_ok V R' R (e',f',i',s') (e,f,i,s) /\
  env_corr V G R'.re_vars R.re_vars /\ gen_access R' (e',f',i',s') g r /\
  ~decode_read_at f' i' s' ==>
  gen_access R (e,f,i,s) (G g) r /\ ~decode_read_at f i s /\
  (in_revert_forward f s ==> in_revert_forward f' s')
Proof
  Cases_on `r` >> rename1 `gen_access _ _ _ (off,len)` >> strip_tac >>
  qpat_x_assum `gen_access _ _ _ _` mp_tac >> simp[gen_access_def] >>
  strip_tac >>
  qpat_x_assum `visit_pair_roots_ok _ _ _ _ _` mp_tac >> simp[visit_pair_roots_ok_def] >>
  strip_tac >>
  qpat_x_assum `!ops' v' r. _ ==> _`
    (qspecl_then [`ops`,`v`,`(off,len)`] mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `env_corr _ _ _ _` (strip_assume_tac o REWRITE_RULE [env_corr_def]) >>
  qpat_x_assum `!v u. V v u ==> _` (drule_then assume_tac) >>
  fs[] >> metis_tac[]
QED

Triviality dyn_sim_access:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\ j < LENGTH ws /\ ~St j /\
  env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars /\
  gen_access (roots_at ws j) (EL j ws) g r /\ EL j ws = (e',f',i',s') /\
  ~decode_read_at f' i' s' ==>
  m j < LENGTH vs /\
  ?e f i s. EL (m j) vs = (e,f,i,s) /\
    gen_access (roots_at vs (m j)) (EL (m j) vs) (G g) r /\
    ~decode_read_at f i s /\ (in_revert_forward f s ==> in_revert_forward f' s')
Proof
  strip_tac >> fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >>
  `visit_pair_roots_ok V (roots_at ws j) (roots_at vs (m j)) (EL j ws) (EL (m j) vs)` by metis_tac[] >>
  qabbrev_tac `v = EL (m j) vs` >> PairCases_on `v` >>
  fs[markerTheory.Abbrev_def] >>
  `EL (m j) vs = ((v0,v1,v2),v3,v4,v5)` by metis_tac[] >>
  qpat_x_assum `_ = EL (m j) vs` kall_tac >>
  `visit_pair_roots_ok V (roots_at ws j) (roots_at vs (m j)) (e',f',i',s') ((v0,v1,v2),v3,v4,v5) /\
   gen_access (roots_at ws j) (e',f',i',s') g r` by metis_tac[] >>
  drule_all dyn_pair_access >> simp[] >> metis_tac[]
QED

Triviality dyn_sim_site_origins:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  (!j e f i s e' f' i' s' site.
    j < LENGTH ws /\ EL j ws = (e',f',i',s') /\ EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i' s' = SOME site ==>
    G (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) =
    (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at vs (m j)).re_counts i.inst_id) 0 I))) /\
  k < LENGTH ws /\ FLOOKUP (roots_at ws k).re_sites g = SOME site ==>
  ?j e f i s e' f' i' s'. j < k /\ ~St j /\ m j < LENGTH vs /\
    EL j ws = (e',f',i',s') /\ EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i s = SOME site /\
    g = (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) /\
    G g = (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at vs (m j)).re_counts i.inst_id) 0 I))
Proof
  PairCases_on `g` >> PairCases_on `site` >> strip_tac >>
  drule_all fmp_dyn_site_origin >> strip_tac >>
  `j < LENGTH ws` by decide_tac >>
  drule_all dyn_sim_matched_alloc >> strip_tac >>
  qexists_tac `j` >> simp[] >> metis_tac[]
QED

Triviality dyn_sim_site_image:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  (!j e f i s e' f' i' s' site.
    j < LENGTH ws /\ EL j ws = (e',f',i',s') /\ EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i' s' = SOME site ==>
    G (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) =
    (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at vs (m j)).re_counts i.inst_id) 0 I))) /\
  k <= j /\ j < LENGTH ws /\ ~St j /\ FLOOKUP (roots_at ws k).re_sites g = SOME site ==>
  FLOOKUP (roots_at vs (m j)).re_sites (G g) = SOME site
Proof
  strip_tac >> `k < LENGTH ws` by decide_tac >>
  drule_all dyn_sim_site_origins >> strip_tac >>
  `j' < j` by decide_tac >>
  `m j' < m j /\ m j < LENGTH vs` by fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >>
  metis_tac[fmp_dyn_site_created]
QED

Triviality dyn_sim_site_injective:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  (!j e f i s e' f' i' s' site.
    j < LENGTH ws /\ EL j ws = (e',f',i',s') /\ EL (m j) vs = (e,f,i,s) /\
    dyn_alloc_site i' s' = SOME site ==>
    G (i'.inst_id,SUC (option_CASE (FLOOKUP (roots_at ws j).re_counts i'.inst_id) 0 I)) =
    (i.inst_id,SUC (option_CASE (FLOOKUP (roots_at vs (m j)).re_counts i.inst_id) 0 I))) /\
  k < LENGTH ws /\ FLOOKUP (roots_at ws k).re_sites g1 = SOME site1 /\
  FLOOKUP (roots_at ws k).re_sites g2 = SOME site2 /\ G g1 = G g2 ==>
  g1 = g2
Proof
  strip_tac >>
  mp_tac (Q.INST [`g` |-> `g1`, `site` |-> `site1`] dyn_sim_site_origins) >>
  simp[] >> strip_tac >> rename1 `j1 < k` >>
  mp_tac (Q.INST [`g` |-> `g2`, `site` |-> `site2`] dyn_sim_site_origins) >>
  simp[] >> strip_tac >> rename1 `j2 < k` >>
  Cases_on `j1 = j2`
  >- (qpat_x_assum `j1 = j2` SUBST_ALL_TAC >>
      `i' = i'''` by metis_tac[pairTheory.PAIR_EQ] >>
      metis_tac[]) >>
  `j1 < LENGTH ws /\ j2 < LENGTH ws` by decide_tac >>
  `j1 < j2 \/ j2 < j1` by decide_tac >>
  pop_assum strip_assume_tac
  >- (`m j1 < m j2` by
        (fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >>
         qpat_assum `!i j. _ ==> m i < m j` (qspecl_then [`j1`,`j2`] mp_tac) >> simp[]) >>
      mp_tac (Q.INST [`j` |-> `m (j1:num)`,`k` |-> `m (j2:num)`,`i` |-> `i`,
        `i'` |-> `i''`,`e'` |-> `e''`,`f'` |-> `f''`,`s'` |-> `s''`,
        `site` |-> `site1`] fmp_dyn_fresh_distinct) >> simp[]) >>
  `m j2 < m j1` by
    (fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >>
     qpat_assum `!i j. _ ==> m i < m j` (qspecl_then [`j2`,`j1`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`j` |-> `m (j2:num)`,`k` |-> `m (j1:num)`,`i` |-> `i''`,
    `e` |-> `e''`,`f` |-> `f''`,`s` |-> `s''`,
    `i'` |-> `i`,`e'` |-> `e`,`f'` |-> `f`,`s'` |-> `s`,
    `site` |-> `site2`] fmp_dyn_fresh_distinct) >> simp[]
QED

Triviality dyn_access_has_site:
  k < LENGTH vs /\ gen_access (roots_at vs k) (EL k vs) g r ==>
  ?site. FLOOKUP (roots_at vs k).re_sites g = SOME site
Proof
  qabbrev_tac `v = EL k vs` >> PairCases_on `v` >> Cases_on `r` >>
  simp[gen_access_def] >> rpt strip_tac >> metis_tac[fmp_dyn_root_has_site]
QED

(* Roots gain no allocation site over visits that allocate nothing. *)
Triviality dyn_roots_sites_noalloc:
  a <= b /\ b < LENGTH ws /\
  (!l e f i s. a <= l /\ l < b /\ EL l ws = (e,f,i,s) ==> dyn_alloc_site i s = NONE) ==>
  (roots_at ws b).re_sites = (roots_at ws a).re_sites
Proof
  Induct_on `b` >> simp[] >> rpt strip_tac >> Cases_on `a = SUC b` >> simp[] >>
  `a <= b /\ b < LENGTH ws` by decide_tac >>
  `(roots_at ws b).re_sites = (roots_at ws a).re_sites` by
    (first_x_assum irule >> simp[] >> rpt strip_tac >>
     `l < SUC b` by decide_tac >> metis_tac[]) >>
  qabbrev_tac `v = EL b ws` >> PairCases_on `v` >>
  `EL b ws = ((v0,v1,v2),v3,v4,v5)` by
    (qpat_assum `Abbrev (_ = EL b ws)` (ACCEPT_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  `b < SUC b` by simp[] >>
  `dyn_alloc_site v4 v5 = NONE` by metis_tac[] >>
  simp[fmp_dyn_roots_at_suc,gen_step_def]
QED

Triviality gen_demanded_mono:
  k <= k' /\ gen_demanded vs k' g ==> gen_demanded vs k g
Proof
  simp[gen_demanded_def] >> metis_tac[LESS_EQ_TRANS]
QED

(* A stutter read has a matched representative of the same range and root. *)
Triviality dyn_sim_access_anchor:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  k < LENGTH ws /\ gen_access (roots_at ws k) (EL k ws) g r /\
  ~visit_exempt (EL k ws) ==>
  ?j. j <= k /\ ~St j /\ gen_access (roots_at ws j) (EL j ws) g r /\
    ~visit_exempt (EL j ws) /\
    (j = k \/
     (!l. j < l /\ l <= k ==> St l) /\
     !e f i s. EL j ws = (e,f,i,s) ==> dyn_alloc_site i s = NONE)
Proof
  strip_tac >> Cases_on `St k`
  >- (qabbrev_tac `w = EL k ws` >> PairCases_on `w` >>
      `EL k ws = ((w0,w1,w2),w3,w4,w5)` by fs[markerTheory.Abbrev_def,EQ_SYM_EQ] >>
      `~visit_stutter_ok (EL k ws)` by
        (strip_tac >> qpat_x_assum `visit_stutter_ok _` mp_tac >>
         qpat_assum `EL k ws = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
         simp[visit_stutter_ok_def] >> metis_tac[fmp_dyn_no_gen_access]) >>
      `dyn_stutter_weak empty_roots St ws k` by
        (fs[dyn_visit_sim_roots_def] >> metis_tac[]) >>
      `~decode_read_at w3 w4 w5 /\ ~in_revert_forward w3 w5` by
        fs[visit_exempt_def,contextCodegenRelTheory.mem_check_exempt_def] >>
      qpat_x_assum `dyn_stutter_weak _ _ _ _` mp_tac >>
      simp[dyn_stutter_weak_def,GSYM roots_at_def] >> strip_tac >>
      Cases_on `r` >> rename1 `gen_access _ _ _ (off,len)` >>
      fs[gen_access_def] >>
      qpat_x_assum `!ops' v' r. _ ==> _`
        (qspecl_then [`ops`,`v`,`(off,len)`] mp_tac) >>
      simp[] >> strip_tac >>
      qexists_tac `h` >> simp[gen_access_def,visit_exempt_def,
        contextCodegenRelTheory.mem_check_exempt_def] >>
      rpt strip_tac >> Cases_on `l = k` >> fs[] >>
      `l < k` by decide_tac >> metis_tac[]) >>
  qexists_tac `k` >> simp[]
QED

Triviality dyn_sim_demanded:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  (!j. j < LENGTH ws /\ ~St j ==>
       env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars) /\
  gen_demanded ws k g ==>
  ?j. j < LENGTH ws /\ ~St j /\ gen_demanded vs (m j) (G g) /\
    (k <= j \/
     (!l. j < l /\ l <= k ==> St l) /\
     !e f i s. EL j ws = (e,f,i,s) ==> dyn_alloc_site i s = NONE)
Proof
  simp[gen_demanded_def] >> rpt strip_tac >>
  drule_all dyn_sim_access_anchor >>
  disch_then (qx_choose_then `h` (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  `h < LENGTH ws` by decide_tac >>
  `env_corr V G (roots_at ws h).re_vars (roots_at vs (m h)).re_vars` by metis_tac[] >>
  qabbrev_tac `w = EL h ws` >> PairCases_on `w` >>
  `EL h ws = ((w0,w1,w2),w3,w4,w5)` by
    (qpat_assum `Abbrev (_ = EL h ws)` (ACCEPT_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  `~decode_read_at w3 w4 w5 /\ ~in_revert_forward w3 w5` by
    fs[visit_exempt_def,contextCodegenRelTheory.mem_check_exempt_def] >>
  mp_tac (Q.INST [`j` |-> `h`, `e'` |-> `(w0,w1,w2)`, `f'` |-> `w3`,
      `i'` |-> `w4`, `s'` |-> `w5`] dyn_sim_access) >> simp[] >> strip_tac >>
  `~visit_exempt (EL (m h) vs)` by
    (simp[visit_exempt_def,contextCodegenRelTheory.mem_check_exempt_def] >> metis_tac[]) >>
  qexists_tac `h` >> simp[] >> conj_tac
  >- (qexists_tac `m h` >> simp[] >> metis_tac[]) >>
  Cases_on `k <= h` >> simp[] >>
  `h < j` by decide_tac >>
  qpat_x_assum `h = j \/ _` strip_assume_tac >> fs[] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality dyn_sim_anchor_sites:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\
  k < LENGTH ws /\ j < k /\
  (!l. j < l /\ l <= k ==> St l) /\
  (!e f i s. EL j ws = (e,f,i,s) ==> dyn_alloc_site i s = NONE) ==>
  (roots_at ws k).re_sites = (roots_at ws j).re_sites
Proof
  strip_tac >> irule dyn_roots_sites_noalloc >> simp[] >> rpt strip_tac >>
  Cases_on `l = j` >> fs[] >>
  `St l /\ l < LENGTH ws` by (`j < l /\ l <= k /\ l < LENGTH ws` by decide_tac >> metis_tac[]) >>
  metis_tac[dyn_sim_stutter_noalloc]
QED

Triviality dyn_sim_bounds:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\ dyn_sep vs /\
  (!j. j < LENGTH ws /\ ~St j ==>
       env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars) /\
  (!k j g site. k <= j /\ j < LENGTH ws /\ ~St j /\
       FLOOKUP (roots_at ws k).re_sites g = SOME site ==>
       FLOOKUP (roots_at vs (m j)).re_sites (G g) = SOME site) /\
  k < LENGTH ws /\ gen_access (roots_at ws k) (EL k ws) g (off,len) /\
  ~visit_exempt (EL k ws) ==>
  ?b z. FLOOKUP (roots_at ws k).re_sites g = SOME (b,z) /\
    b <= off /\ off+len <= b+z /\ b+z <= dimword(:256)
Proof
  strip_tac >> drule_all dyn_access_has_site >> strip_tac >> PairCases_on `site` >>
  drule_all dyn_sim_access_anchor >>
  disch_then (qx_choose_then `j` (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  `j < LENGTH ws` by decide_tac >>
  `(roots_at ws k).re_sites = (roots_at ws j).re_sites` by
    (Cases_on `j = k` >> simp[] >> `j < k` by decide_tac >>
     irule dyn_sim_anchor_sites >> metis_tac[]) >>
  `env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars` by metis_tac[] >>
  qabbrev_tac `w = EL j ws` >> PairCases_on `w` >>
  `EL j ws = ((w0,w1,w2),w3,w4,w5)` by
    (qpat_assum `Abbrev (_ = EL j ws)` (ACCEPT_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  `~decode_read_at w3 w4 w5 /\ ~in_revert_forward w3 w5` by
    fs[visit_exempt_def,contextCodegenRelTheory.mem_check_exempt_def] >>
  mp_tac (Q.INST [`j` |-> `j`, `r` |-> `(off,len)`, `e'` |-> `(w0,w1,w2)`, `f'` |-> `w3`,
      `i'` |-> `w4`, `s'` |-> `w5`] dyn_sim_access) >> simp[] >> strip_tac >>
  `~visit_exempt (EL (m j) vs)` by
    (simp[visit_exempt_def,contextCodegenRelTheory.mem_check_exempt_def] >> metis_tac[]) >>
  `FLOOKUP (roots_at vs (m j)).re_sites (G g) = SOME (site0,site1)` by
    metis_tac[LESS_EQ_REFL] >>
  qpat_x_assum `dyn_sep vs` mp_tac >> simp[dyn_sep_def] >>
  disch_then (qspec_then `m j` mp_tac) >> simp[] >> strip_tac >>
  `gen_access (roots_at vs (m j)) (e,f,i,s) (G g) (off,len)` by metis_tac[] >>
  qpat_assum `!g off len. _ ==> ?b z. _`
    (qspecl_then [`G g`,`off`,`len`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> fs[]
QED

Triviality dyn_sim_separation:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\ dyn_sep vs /\
  (!j. j < LENGTH ws /\ ~St j ==>
       env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars) /\
  (!k j g site. k <= j /\ j < LENGTH ws /\ ~St j /\
       FLOOKUP (roots_at ws k).re_sites g = SOME site ==>
       FLOOKUP (roots_at vs (m j)).re_sites (G g) = SOME site) /\
  (!k g1 g2 site1 site2. k < LENGTH ws /\
       FLOOKUP (roots_at ws k).re_sites g1 = SOME site1 /\
       FLOOKUP (roots_at ws k).re_sites g2 = SOME site2 /\ G g1 = G g2 ==> g1 = g2) /\
  k < LENGTH ws /\ g1 <> g2 /\ gen_demanded ws k g1 /\ gen_demanded ws k g2 /\
  FLOOKUP (roots_at ws k).re_sites g1 = SOME (b1,z1) /\
  FLOOKUP (roots_at ws k).re_sites g2 = SOME (b2,z2) /\ 0<z1 /\ 0<z2 ==>
  b1+z1 <= b2 \/ b2+z2 <= b1
Proof
  strip_tac >>
  `G g1 <> G g2` by metis_tac[] >>
  mp_tac (Q.INST [`g` |-> `g1`] dyn_sim_demanded) >>
  simp[] >> disch_then (qx_choose_then `j1` (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  mp_tac (Q.INST [`g` |-> `g2`] dyn_sim_demanded) >>
  simp[] >> disch_then (qx_choose_then `j2` (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  qabbrev_tac `j = MIN j1 j2` >>
  `j < LENGTH ws /\ ~St j` by (simp[Abbr `j`,MIN_DEF] >> metis_tac[]) >>
  `m j < LENGTH vs /\ m j <= m j1 /\ m j <= m j2` by
    (`j <= j1 /\ j <= j2` by simp[Abbr `j`] >> fs[dyn_visit_sim_roots_def,GSYM roots_at_def] >> metis_tac[]) >>
  `gen_demanded vs (m j) (G g1) /\ gen_demanded vs (m j) (G g2)` by
    metis_tac[gen_demanded_mono] >>
  qabbrev_tac `q = MIN k j` >>
  `q <= j /\ (roots_at ws q).re_sites = (roots_at ws k).re_sites` by
    (simp[Abbr `q`,MIN_DEF] >> Cases_on `k < j` >> simp[] >> Cases_on `k = j` >> simp[] >>
     `j < k` by decide_tac >> `j = j1 \/ j = j2` by simp[Abbr `j`,MIN_DEF] >>
     irule EQ_SYM >> irule dyn_sim_anchor_sites >> metis_tac[NOT_LESS]) >>
  `FLOOKUP (roots_at vs (m j)).re_sites (G g1) = SOME (b1,z1) /\
    FLOOKUP (roots_at vs (m j)).re_sites (G g2) = SOME (b2,z2)` by metis_tac[] >>
  qpat_x_assum `dyn_sep vs` mp_tac >> simp[dyn_sep_def] >>
  disch_then (qspec_then `m j` mp_tac) >> simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`G g1`,`G g2`,`b1`,`z1`,`b2`,`z2`] mp_tac) >> simp[]
QED

(* The landed form implies the weak one at any start environments. *)
Theorem dyn_visit_sim_roots_of:
  dyn_visit_sim V St m vs ws ==> dyn_visit_sim_roots V R0' R0 St m vs ws
Proof
  rw[dyn_visit_sim_def,dyn_visit_sim_roots_def] >> metis_tac[visit_pair_roots_of]
QED

Theorem dyn_sep_visit_transport:
  dyn_visit_sim_roots V empty_roots empty_roots St m vs ws /\ dyn_sep vs ==>
  dyn_sep ws
Proof
  strip_tac >> drule dyn_sim_generation_map >> strip_tac >>
  `!j. j < LENGTH ws /\ ~St j ==>
    env_corr V G (roots_at ws j).re_vars (roots_at vs (m j)).re_vars` by
    (mp_tac dyn_sim_roots_corr >> simp[]) >>
  `!k j g site. k <= j /\ j < LENGTH ws /\ ~St j /\
       FLOOKUP (roots_at ws k).re_sites g = SOME site ==>
       FLOOKUP (roots_at vs (m j)).re_sites (G g) = SOME site` by
    (rpt strip_tac >> irule dyn_sim_site_image >> metis_tac[]) >>
  `!k g1 g2 site1 site2. k < LENGTH ws /\
       FLOOKUP (roots_at ws k).re_sites g1 = SOME site1 /\
       FLOOKUP (roots_at ws k).re_sites g2 = SOME site2 /\ G g1 = G g2 ==> g1 = g2` by
    (rpt strip_tac >> irule dyn_sim_site_injective >> metis_tac[]) >>
  simp[dyn_sep_def] >> rpt strip_tac
  >- (mp_tac dyn_sim_bounds >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  mp_tac dyn_sim_separation >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem dyn_sep_guard_transport:
  (!fuel'. ?fuel St m.
     dyn_visit_sim_roots V empty_roots empty_roots St m
       (frame_visits [] (trace_function fuel X f s))
       (frame_visits [] (trace_function fuel' X' f' t))) /\
  dyn_sep_guard X f s ==> dyn_sep_guard X' f' t
Proof
  rw[dyn_sep_guard_def] >> metis_tac[dyn_sep_visit_transport]
QED

Triviality scfg_derived_root_corr:
  env_corr $= G E' E ==>
  gen_derived_root E i = OPTION_MAP G (gen_derived_root E' i)
Proof
  strip_tac >>
  `!op. op_root E op = OPTION_MAP G (op_root E' op)` by
    (gen_tac >> Cases_on `op` >> fs[op_root_def,env_corr_def]) >>
  rw[gen_derived_root_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Triviality scfg_same_visit_pair:
  dyn_alloc_site i t = dyn_alloc_site i s /\
  source_memory_write_ranges i t = source_memory_write_ranges i s /\
  source_memory_read_ranges i t = source_memory_read_ranges i s /\
  (decode_read_at f i s ==> decode_read_at f' i t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) ==>
  visit_pair_ok $= (e',f',i,t) (e,f,i,s)
Proof
  strip_tac >> simp[visit_pair_ok_def] >> rpt conj_tac
  >- (Cases_on `dyn_alloc_site i s` >> simp[] >> rpt strip_tac >>
      Cases_on `i.inst_outputs` >>
      simp[gen_step_def,env_corr_def,FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
      fs[env_corr_def] >> rw[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
      rpt (COND_CASES_TAC >> gvs[]))
  >- (rpt strip_tac >> drule scfg_derived_root_corr >>
      disch_then (qspec_then `i` assume_tac) >>
      fs[env_corr_def,FLOOKUP_set_prov] >> rw[] >> simp[]) >>
  metis_tac[]
QED

Theorem scfg_aligned_visit_pair:
  scfg_payload s t /\
  (decode_read_at f i s ==> decode_read_at f' i t) /\
  (in_revert_forward f s ==> in_revert_forward f' t) ==>
  visit_pair_ok $= (e',f',i,t) (e,f,i,s)
Proof
  strip_tac >>
  `scfg_data_agree s t` by fs[scfg_data_agree_payload] >>
  irule scfg_same_visit_pair >>
  simp[scfg_data_agree_write_ranges,scfg_data_agree_read_ranges] >>
  `!op. eval_operand op s = eval_operand op t` by
    metis_tac[scfg_data_agree_eval_operand] >>
  `s.vs_fmp = t.vs_fmp` by
    (fs[scfg_data_agree_def] >> imp_res_tac execution_frame_fields >> simp[]) >>
  Cases_on `i.inst_opcode = BUMP` >> simp[dyn_alloc_site_def] >>
  namedCases_on `i.inst_operands` ["", "op1 ops"] >> simp[] >>
  namedCases_on `ops` ["", "op2 rest"] >> simp[] >>
  Cases_on `rest` >> simp[]
QED

Theorem scfg_chain_merge_visit_pair:
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  scfg_chain_segment a b s t ==>
  visit_pair_ok $= (e',scfg_chain f a b,i,t) (e,f,i,s)
Proof
  strip_tac >>
  `bb_succs a = [b.bb_label]` by fs[simplifyCfgDefsTheory.can_merge_blocks_def] >>
  `(LAST a.bb_instructions).inst_opcode = JMP` by
    metis_tac[o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2] >>
  irule scfg_aligned_visit_pair >> rpt conj_tac
  >~ [`in_revert_forward _ _ ==> _`]
  >- (strip_tac >> irule simplifyCfgFrameRfTheory.scfg_chain_segment_revert_forward_core >> simp[] >>
      qexists_tac `s` >> simp[])
  >~ [`decode_read_at _ _ _ ==> _`]
  >- (strip_tac >> irule simplifyCfgReadWindowTheory.scfg_chain_segment_decode_read_core >> simp[] >>
      qexists_tac `s` >> simp[]) >>
  metis_tac[simplifyCfgMergeSegmentTheory.scfg_chain_segment_payload]
QED

Theorem scfg_bypass_visit_pair:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ do_merge_jump f a b lm = SOME (g,lm') /\
  EVERY o2_label_positions_ok (fn_insts f) /\ scfg_bypass_aligned a b s t /\
  scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb i = i ==>
  visit_pair_ok $= (e',g,i,t) (e,f,i,s)
Proof
  strip_tac >>
  `!x. MEM x (fn_insts f) /\ x.inst_opcode = REVERT ==> scfg_label_positions x` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `o2_label_positions_ok x` by metis_tac[] >>
     qpat_x_assum `!e. MEM e (fn_insts f) ==> o2_label_positions_ok e` kall_tac >>
     qpat_x_assum `o2_label_positions_ok x` mp_tac >>
     simp[o2UnitShapeDefsTheory.o2_label_positions_ok_def,
          simplifyCfgShapeCoreTheory.scfg_label_positions_def]) >>
  irule scfg_aligned_visit_pair >> rpt conj_tac
  >~ [`in_revert_forward _ _ ==> _`]
  >- metis_tac[simplifyCfgFrameRfTheory.scfg_bypass_aligned_revert_forward_core]
  >~ [`decode_read_at _ _ _ ==> _`]
  >- metis_tac[simplifyCfgReadWindowTheory.scfg_bypass_aligned_decode_read_core] >>
  fs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,
     simplifyCfgControlTheory.scfg_payload_def,simplifyCfgControlTheory.scfg_ctrl_def]
QED

Theorem scfg_branch_visit_pair:
  MEM i.inst_opcode [JMP; JNZ] /\ MEM j.inst_opcode [JMP; JNZ] /\
  i.inst_outputs = [] /\ j.inst_outputs = [] ==>
  visit_pair_ok $= (e',f',j,t) (e,f,i,s)
Proof
  rw[] >>
  fs[visit_pair_ok_def,dyn_alloc_site_def,gen_derived_root_def,
     memLocDefsTheory.mem_read_ops_def,memLocDefsTheory.mem_write_ops_def,
     FLOOKUP_set_prov,env_corr_def]
QED

Triviality scfg_selected_phi_roots:
  !ps qs.
    LIST_REL (\i j. i.inst_opcode = PHI /\ j.inst_opcode = PHI /\
      i.inst_outputs = j.inst_outputs /\
      OPTION_BIND p (\l. resolve_phi l i.inst_operands) =
      OPTION_BIND q (\l. resolve_phi l j.inst_operands)) ps qs ==>
    phis_roots p (E : (string, num # num) fmap) ps = phis_roots q E qs
Proof
  Induct >> namedCases_on `qs` ["", "j js"] >> simp[] >> rpt strip_tac >>
  simp[phis_roots_def] >>
  `phi_root p E h = phi_root q E j` by
    (Cases_on `p` >> Cases_on `q` >> fs[phi_root_def]) >>
  metis_tac[]
QED


Theorem scfg_jump_visit_roots:
  i.inst_opcode = JMP /\ i.inst_outputs = [] /\
  (!b. lookup_block s.vs_current_bb f.fn_blocks = SOME b ==>
    no_phis b) ==>
  (visit_step R (e,f,i,s)).re_vars = R.re_vars
Proof
  strip_tac >>
  simp[visit_step_def,gen_step_def,dyn_alloc_site_def,gen_derived_root_def,
       visit_roots_def,ptrDisciplineTheory.set_prov_def,DRESTRICT_UNIV] >>
  Cases_on `block_entry_visit f s` >> simp[entry_roots_def] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME b` >>
  `no_phis b` by metis_tac[] >>
  Cases_on `b.bb_instructions` >> gvs[cfgTransformTheory.no_phis_def,phis_roots_def]
QED


Theorem dyn_visit_sim_no_stutter:
  LIST_REL (\w v. visit_pair_ok V w v /\ visit_gap_ok V [] w [] v) ws vs ==>
  dyn_visit_sim V (K F) I vs ws
Proof
  simp[LIST_REL_EL_EQN,dyn_visit_sim_def] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >>
      `j = 0` by (qpat_x_assum `!k. _` (qspec_then `0` mp_tac) >> simp[]) >>
      qpat_x_assum `!n. n < _ ==> _` (qspec_then `0` mp_tac) >> gvs[])
  >- (rpt strip_tac >>
      `j = SUC i` by
        (CCONTR_TAC >> `i < SUC i /\ SUC i < j` by decide_tac >>
         metis_tac[]) >>
      gvs[] >> metis_tac[])
QED

Theorem dyn_visit_sim_roots_no_stutter:
  LENGTH vs = LENGTH ws /\
  (!j. j < LENGTH ws ==>
    visit_pair_roots_ok V (roots_at ws j) (roots_at vs j) (EL j ws) (EL j vs) /\
    visit_gap_ok V [] (EL j ws) [] (EL j vs)) ==>
  dyn_visit_sim_roots V empty_roots empty_roots (K F) I vs ws
Proof
  simp[dyn_visit_sim_roots_def,GSYM roots_at_def] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >>
      `j = 0` by (qpat_x_assum `!k. _` (qspec_then `0` mp_tac) >> simp[]) >>
      qpat_x_assum `!n. n < _ ==> _` (qspec_then `0` mp_tac) >> gvs[]) >>
  rpt strip_tac >>
  `j = SUC i` by
    (CCONTR_TAC >> `i < SUC i /\ SUC i < j` by decide_tac >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED

Triviality scfg_restricted_visit:
  wf_function f /\ fn_reachable f s.vs_current_bb /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b ==>
  visit_pair_ok $= (e,remove_unreachable_blocks f,i,s) (e,f,i,s) /\
  visit_gap_ok $= [] (e,remove_unreachable_blocks f,i,s) [] (e,f,i,s)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `lookup_block s.vs_current_bb (remove_unreachable_blocks f).fn_blocks = SOME b` by
    metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable] >>
  conj_tac
  >- (irule scfg_aligned_visit_pair >>
      simp[simplifyCfgRestrictionTheory.scfg_restriction_decode_read,
           contextCodegenRelTheory.in_revert_forward_def,
           simplifyCfgControlTheory.scfg_payload_refl]) >>
  simp[visit_gap_ok_def,visit_roots_def,entry_roots_def,block_entry_visit_def] >>
  rw[] >> irule scfg_phi_roots_env_corr >> simp[]
QED

Triviality scfg_restriction_visits_block:
  !n s.
    n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ fn_reachable f s.vs_current_bb /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME b ==>
    LIST_REL (\w v. visit_pair_ok $= w v /\ visit_gap_ok $= [] w [] v /\
      (visit_stutter_ok v ==> visit_stutter_ok w))
      (frame_visits p (trace_block p d fuel X (remove_unreachable_blocks f) b s))
      (frame_visits p (trace_block p d fuel X f b s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 trace_defs] >> simp[frame_visits_def]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`remove_unreachable_blocks f`,`d`,`X`] SUBST1_TAC) >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X`] SUBST1_TAC) >> simp[] >>
  conj_tac >- (simp[visit_stutter_ok_def] >> metis_tac[scfg_restricted_visit]) >>
  Cases_on `step_inst fuel X i s` >> simp[] >>
  rename1 `step_inst fuel X i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `u.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH b.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]
QED

Theorem scfg_restriction_visits_full:
  !fuel s d.
    wf_function f /\ fn_inst_wf f /\ fn_reachable f s.vs_current_bb ==>
    LIST_REL (\w v. visit_pair_ok $= w v /\ visit_gap_ok $= [] w [] v /\
      (visit_stutter_ok v ==> visit_stutter_ok w))
      (frame_visits p (trace_blocks p d fuel X (remove_unreachable_blocks f) s))
      (frame_visits p (trace_blocks p d fuel X f s))
Proof
  Induct >- simp[frame_visits_def] >> rpt strip_tac >>
  `lookup_block s.vs_current_bb (remove_unreachable_blocks f).fn_blocks =
   lookup_block s.vs_current_bb f.fn_blocks` by
    metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable,wf_function_def] >>
  `!p. frame_visits p [] = []` by simp[frame_visits_def] >>
  pure_once_rewrite_tac[trace_defs] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  Cases_on `eval_phis s b.bb_instructions` >> simp[] >>
  rename1 `eval_phis s b.bb_instructions = OK sp` >>
  `sp.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  simp[fmp_dyn_frame_visits_append] >>
  irule LIST_REL_APPEND_suff >>
  conj_tac
  >- (irule scfg_restriction_visits_block >> simp[]) >>
  Cases_on `run_block_non_phis fuel X b
    (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >> simp[] >>
  rename1 `run_block_non_phis fuel X b _ = OK u` >>
  Cases_on `u.vs_halted` >> simp[] >>
  first_x_assum irule >> simp[] >>
  irule simplifyCfgRestrictionSemanticsTheory.scfg_exec_block_reachable >> metis_tac[]
QED

Theorem scfg_restriction_dyn_visits:
  !fuel s d.
    wf_function f /\ fn_inst_wf f /\ fn_reachable f s.vs_current_bb ==>
    LIST_REL (\w v. visit_pair_ok $= w v /\ visit_gap_ok $= [] w [] v)
      (frame_visits p (trace_blocks p d fuel X (remove_unreachable_blocks f) s))
      (frame_visits p (trace_blocks p d fuel X f s))
Proof
  rpt strip_tac >> drule_all scfg_restriction_visits_full >>
  disch_then (qspecl_then [`p`,`X`,`fuel`,`d`] mp_tac) >>
  simp[LIST_REL_EL_EQN]
QED

Theorem scfg_restriction_dyn_visit_sim:
  wf_function f /\ fn_inst_wf f ==>
  dyn_visit_sim $= (K F) I (frame_visits [] (trace_function fuel X f s))
    (frame_visits [] (trace_function fuel X (remove_unreachable_blocks f) s))
Proof
  strip_tac >> irule dyn_visit_sim_no_stutter >>
  simp[trace_function_def,simplifyCfgStructTheory.remove_unreachable_blocks_entry] >>
  Cases_on `fn_entry_label f` >> simp[frame_visits_def] >>
  rewrite_tac[GSYM frame_visits_def] >>
  irule scfg_restriction_dyn_visits >> simp[] >>
  fs[fn_reachable_def] >> metis_tac[relationTheory.RTC_REFL]
QED

Triviality scfg_frame_trace_block_ctx_agree:
  !n s. n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    ctx_agree R X X' /\ EVERY (inst_calls_within R) b.bb_instructions ==>
    frame_visits p (trace_block p d fuel X f b s) =
    frame_visits p (trace_block p d fuel X' f b s)
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 trace_defs] >> simp[]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  `inst_calls_within R i` by metis_tac[ctxLookupAgreeHelpersTheory.EVERY_get_instruction] >>
  `step_inst fuel X i s = step_inst fuel X' i s` by metis_tac[run_defs_ctx_agree] >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X`] SUBST1_TAC) >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X'`] SUBST1_TAC) >> simp[] >>
  Cases_on `step_inst fuel X' i s` >> simp[] >>
  rename1 `step_inst fuel X' i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH b.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]
QED

Triviality scfg_frame_trace_blocks_ctx_agree:
  !fuel s d. ctx_agree R X X' /\ fn_calls_within R f ==>
    frame_visits p (trace_blocks p d fuel X f s) =
    frame_visits p (trace_blocks p d fuel X' f s)
Proof
  Induct >- simp[] >> rpt strip_tac >>
  pure_once_rewrite_tac[trace_defs] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  `EVERY (inst_calls_within R) b.bb_instructions` by
    metis_tac[fn_calls_within_def,ctxLookupAgreeHelpersTheory.EVERY_fn_lookup_block] >>
  Cases_on `eval_phis s b.bb_instructions` >> simp[] >>
  rename1 `eval_phis s b.bb_instructions = OK sp` >>
  `run_block_non_phis fuel X b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions) =
   run_block_non_phis fuel X' b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` by
    metis_tac[run_defs_ctx_agree] >>
  `frame_visits p (trace_block p (SUC d) fuel X f b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)) =
   frame_visits p (trace_block p (SUC d) fuel X' f b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions))` by
    (irule scfg_frame_trace_block_ctx_agree >> metis_tac[]) >>
  simp[] >>
  Cases_on `run_block_non_phis fuel X' b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >> simp[] >>
  rename1 `run_block_non_phis fuel X' b _ = OK u` >>
  Cases_on `u.vs_halted` >> simp[]
QED

Theorem scfg_frame_trace_ctx_agree:
  ctx_agree R X X' /\ fn_calls_within R f ==>
  frame_visits [] (trace_function fuel X f s) =
  frame_visits [] (trace_function fuel X' f s)
Proof
  strip_tac >> simp[trace_function_def] >> Cases_on `fn_entry_label f` >> simp[] >>
  metis_tac[scfg_frame_trace_blocks_ctx_agree]
QED

(* Aligned fragments have matching visits through the target's last
   executed instruction, even when the source has more fuel. *)
Theorem scfg_aligned_trace_fragment:
  !n s t.
    scfg_payload s t /\ fuel' <= fuel /\
    (!k. k < n ==>
      get_instruction b' (t.vs_inst_idx + k) =
      get_instruction b (s.vs_inst_idx + k)) ==>
    LIST_REL (\(e',g',j,v) (e,g,i,u). j = i /\ scfg_payload u v)
      (TAKE n (frame_visits p (trace_block p d' fuel' X f' b' t)))
      (TAKE (LENGTH (TAKE n (frame_visits p (trace_block p d' fuel' X f' b' t))))
        (frame_visits p (trace_block p d fuel X f b s)))
Proof
  Induct >- simp[] >> rpt strip_tac >>
  `get_instruction b' t.vs_inst_idx = get_instruction b s.vs_inst_idx` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 trace_defs] >> simp[frame_visits_def]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  qpat_x_assum `get_instruction b' t.vs_inst_idx = SOME i` mp_tac >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X`] SUBST1_TAC) >>
  strip_tac >> qpat_x_assum `get_instruction b s.vs_inst_idx = SOME i` kall_tac >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel'`,`f'`,`d'`,`X`] SUBST1_TAC) >> simp[] >>
  Cases_on `step_inst fuel' X i t` >> simp[] >>
  rename1 `step_inst fuel' X i t = OK v` >>
  `?u. step_inst fuel X i s = OK u /\ scfg_payload u v` by
    (`step_inst fuel X i t = OK v` by
       (irule (cj 1 venomExecPropsTheory.fuel_mono) >> simp[] >> metis_tac[]) >>
     drule simplifyCfgControlExecTheory.scfg_payload_step >>
     disch_then (qspecl_then [`fuel`,`i`,`X`] mp_tac) >>
     Cases_on `step_inst fuel X i s` >> simp[simplifyCfgControlExecTheory.scfg_result_def]) >>
  simp[] >> Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  first_x_assum irule >> conj_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `SUC k` mp_tac) >>
      simp[arithmeticTheory.ADD_CLAUSES]) >>
  fs[simplifyCfgControlTheory.scfg_payload_def,simplifyCfgControlTheory.scfg_ctrl_def] >>
  qpat_assum `v = u with <|vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|>`
    (mp_tac o AP_TERM ``\w:venom_state. w with vs_inst_idx := SUC t.vs_inst_idx``) >>
  simp[]
QED

(* Coordinates in the projected block trace advance one slot for each
   visit.  Nested INVOKE visits have already been projected out. *)
Theorem scfg_frame_trace_block_coordinate:
  !k s. k < LENGTH (frame_visits p (trace_block p d fuel X f b s)) ==>
  ?i u. EL k (frame_visits p (trace_block p d fuel X f b s)) =
    ((p,d,i.inst_id),f,i,u) /\ u.vs_current_bb = s.vs_current_bb /\
    u.vs_inst_idx = s.vs_inst_idx + k
Proof
  Induct_on `k` >> rpt strip_tac
  >- (Cases_on `get_instruction b s.vs_inst_idx`
      >- (qpat_x_assum `_ < LENGTH _` mp_tac >>
          pure_once_rewrite_tac[cj 2 trace_defs] >> simp[frame_visits_def]) >>
      drule fmp_dyn_trace_block >>
      disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X`] assume_tac) >> gvs[]) >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (qpat_x_assum `_ < LENGTH _` mp_tac >>
      pure_once_rewrite_tac[cj 2 trace_defs] >> simp[frame_visits_def]) >>
  drule fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X`] assume_tac) >> gvs[] >>
  Cases_on `step_inst fuel X x s` >> gvs[] >>
  rename1 `step_inst fuel X x s = OK u` >>
  Cases_on `is_terminator x.inst_opcode` >> gvs[] >>
  `u.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[arithmeticTheory.ADD_CLAUSES] >> metis_tac[]
QED

Theorem scfg_chain_merge_fragment_pairs:
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  scfg_chain_segment a b s t /\ fuel' <= fuel /\
  (!k. k < n ==> get_instruction bb' (t.vs_inst_idx + k) =
    get_instruction bb (s.vs_inst_idx + k)) /\
  (s.vs_current_bb = a.bb_label ==> s.vs_inst_idx + n <= LENGTH (FRONT a.bb_instructions)) ==>
  LIST_REL (visit_pair_ok $=)
    (TAKE n (frame_visits p (trace_block p d' fuel' X (scfg_chain f a b) bb' t)))
    (TAKE (LENGTH (TAKE n (frame_visits p (trace_block p d' fuel' X (scfg_chain f a b) bb' t))))
      (frame_visits p (trace_block p d fuel X f bb s)))
Proof
  strip_tac >>
  `scfg_payload s t` by metis_tac[simplifyCfgMergeSegmentTheory.scfg_chain_segment_payload] >>
  `LIST_REL (\(e',g',j,v) (e,g,i,u). j = i /\ scfg_payload u v)
    (TAKE n (frame_visits p (trace_block p d' fuel' X (scfg_chain f a b) bb' t)))
    (TAKE (LENGTH (TAKE n (frame_visits p (trace_block p d' fuel' X (scfg_chain f a b) bb' t))))
      (frame_visits p (trace_block p d fuel X f bb s)))` by
    (irule scfg_aligned_trace_fragment >> simp[]) >>
  qabbrev_tac `xs = frame_visits p (trace_block p d fuel X f bb s)` >>
  qabbrev_tac `ys = frame_visits p (trace_block p d' fuel' X (scfg_chain f a b) bb' t)` >>
  qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  rename1 `h < LENGTH (TAKE n ys)` >>
  `h < n /\ h < LENGTH ys /\ h < LENGTH xs` by
    (fs[LENGTH_TAKE_EQ,AllCaseEqs()] >> decide_tac) >>
  `?i u. EL h xs = ((p,d,i.inst_id),f,i,u) /\
      u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = s.vs_inst_idx + h` by
    (qunabbrev_tac `xs` >> irule scfg_frame_trace_block_coordinate >> simp[]) >>
  `?j v. EL h ys = ((p,d',j.inst_id),scfg_chain f a b,j,v) /\
      v.vs_current_bb = t.vs_current_bb /\ v.vs_inst_idx = t.vs_inst_idx + h` by
    (qunabbrev_tac `ys` >> irule scfg_frame_trace_block_coordinate >> simp[]) >>
  qpat_x_assum `!n'. n' < LENGTH (TAKE n ys) ==> _` (qspec_then `h` mp_tac) >>
  simp[EL_TAKE] >> strip_tac >> simp[EL_TAKE] >>
  `scfg_chain_segment a b u v` by
    (fs[simplifyCfgMergeSegmentTheory.scfg_chain_segment_def] >> rfs[] >>
     disj1_tac >> decide_tac) >>
  metis_tac[scfg_chain_merge_visit_pair]
QED


(* Consecutive block fragments compose when the boundary gap agrees.
   The boundary absorbs the trailing unmatched visits of the first
   fragment and the initial stutters of the second. *)
Theorem dyn_visit_sim_append:
  dyn_visit_sim V St1 m us xs /\ dyn_visit_sim V St2 n vs ys /\
  (!j. j < LENGTH ys /\ ~St2 j /\ (!h. h < j ==> St2 h) /\
    (!h. h < LENGTH xs ==> St1 h) ==>
    visit_gap_ok V (xs ++ TAKE j ys) (EL j ys)
      (us ++ TAKE (n j) vs) (EL (n j) vs)) /\
  (!i j. i < LENGTH xs /\ j < LENGTH ys /\ ~St1 i /\ ~St2 j /\
    (!h. i < h /\ h < LENGTH xs ==> St1 h) /\ (!h. h < j ==> St2 h) ==>
    visit_gap_ok V (DROP (SUC i) xs ++ TAKE j ys) (EL j ys)
      (DROP (SUC (m i)) us ++ TAKE (n j) vs) (EL (n j) vs)) ==>
  dyn_visit_sim V
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
    (us ++ vs) (xs ++ ys)
Proof
  strip_tac >>
  qpat_x_assum `dyn_visit_sim V St1 m us xs`
    (strip_assume_tac o REWRITE_RULE [dyn_visit_sim_def]) >>
  qpat_x_assum `dyn_visit_sim V St2 n vs ys`
    (strip_assume_tac o REWRITE_RULE [dyn_visit_sim_def]) >>
  simp[dyn_visit_sim_def,LENGTH_APPEND] >> rpt conj_tac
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
  >- (rpt strip_tac >> Cases_on `j < LENGTH xs` >> fs[EL_APPEND_EQN] >>
      `j - LENGTH xs < LENGTH ys` by decide_tac >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `j < LENGTH xs` >> fs[EL_APPEND_EQN] >> metis_tac[])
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

Triviality env_corr_identity:
  env_corr $= I E' E <=> E' = E
Proof
  simp[env_corr_def,fmap_eq_flookup] >> metis_tac[]
QED

Theorem visit_pair_ok_eq_trans:
  visit_pair_ok $= w v /\ visit_pair_ok $= v u ==>
  visit_pair_ok $= w u
Proof
  PairCases_on `w` >> PairCases_on `v` >> PairCases_on `u` >>
  simp[visit_pair_ok_def] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >>
      `w4.inst_id = v4.inst_id /\ v4.inst_id = u4.inst_id` by metis_tac[] >>
      `env_corr $= I R'.re_vars R'.re_vars` by simp[env_corr_identity] >>
      `env_corr $= I (gen_step w4 w5 R').re_vars (gen_step v4 v5 R').re_vars` by
        (qpat_x_assum `IS_SOME (dyn_alloc_site v4 v5) ==> _` mp_tac >> simp[] >>
         disch_then (qspecl_then [`I`,`R'`,`R'`] mp_tac) >> simp[]) >>
      `env_corr $= G (gen_step v4 v5 R').re_vars (gen_step u4 u5 R).re_vars` by
        (qpat_x_assum `IS_SOME (dyn_alloc_site u4 u5) ==> _` mp_tac >> simp[] >>
         disch_then (qspecl_then [`G`,`R'`,`R`] mp_tac) >> simp[]) >>
      fs[env_corr_identity] >> metis_tac[])
  >- (rpt strip_tac >>
      `env_corr $= I E' E'` by simp[env_corr_identity] >>
      `env_corr $= I (set_prov E' w4.inst_outputs (gen_derived_root E' w4))
        (set_prov E' v4.inst_outputs (gen_derived_root E' v4))` by metis_tac[] >>
      `env_corr $= G (set_prov E' v4.inst_outputs (gen_derived_root E' v4))
        (set_prov E u4.inst_outputs (gen_derived_root E u4))` by metis_tac[] >>
      fs[env_corr_identity] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `!ops' v' r. (_ /\ _ /\ ~decode_read_at w3 w4 w5) ==> _`
    (qspecl_then [`ops'`,`v'`,`r`] mp_tac) >> impl_tac >- (fs[] >> metis_tac[]) >>
  disch_then (qx_choose_then `ops1` assume_tac) >>
  qpat_x_assum `!ops' v' r. (_ /\ _ /\ ~decode_read_at v3 v4 v5) ==> _`
    (qspecl_then [`ops1`,`v'`,`r`] mp_tac) >> impl_tac >- (fs[] >> metis_tac[]) >>
  disch_then (qx_choose_then `ops2` assume_tac) >>
  qexists_tac `ops2` >> simp[] >> metis_tac[]
QED

Theorem visit_gap_ok_eq_trans:
  visit_gap_ok $= ws w vs v /\ visit_gap_ok $= vs v us u ==>
  visit_gap_ok $= ws w us u
Proof
  simp[visit_gap_ok_def] >> strip_tac >> rpt strip_tac >>
  qpat_x_assum `!G R' R. _ ==> env_corr _ _ (visit_roots (FOLDL visit_step _ ws) w).re_vars _`
    (qspecl_then [`I`,`R'`,`R'`] mp_tac) >> simp[env_corr_identity] >>
  strip_tac >> metis_tac[]
QED

Theorem visit_gap_ok_join:
  visit_gap_ok V ws (e',f',i',s') vs (e,f,i,s) /\
  visit_pair_ok V (e',f',i',s') (e,f,i,s) /\
  dyn_alloc_site i' s' = NONE /\ visit_gap_ok V ws' w vs' v ==>
  visit_gap_ok V (ws ++ (e',f',i',s')::ws') w (vs ++ (e,f,i,s)::vs') v
Proof
  strip_tac >> simp[visit_gap_ok_def,FOLDL_APPEND,visit_step_def] >> rpt strip_tac >>
  `env_corr V G (visit_roots (FOLDL visit_step R' ws) (e',f',i',s')).re_vars
      (visit_roots (FOLDL visit_step R vs) (e,f,i,s)).re_vars` by
    metis_tac[visit_gap_ok_def] >>
  `env_corr V G
      (gen_step i' s' (visit_roots (FOLDL visit_step R' ws) (e',f',i',s'))).re_vars
      (gen_step i s (visit_roots (FOLDL visit_step R vs) (e,f,i,s))).re_vars` by
    (irule dyn_pair_step_corr >> simp[] >> metis_tac[visit_pair_roots_of]) >>
  metis_tac[visit_gap_ok_def]
QED

Triviality dyn_gap_partition:
  lo <= k /\ k < j /\ j <= LENGTH xs ==>
  TAKE (j-lo) (DROP lo xs) =
    TAKE (k-lo) (DROP lo xs) ++ EL k xs :: TAKE (j-SUC k) (DROP (SUC k) xs)
Proof
  strip_tac >>
  `SUC k - lo <= j - lo /\ SUC k - lo = SUC (k-lo) /\
   j-lo-(SUC k-lo) = j-SUC k /\ lo+(SUC k-lo) = SUC k` by decide_tac >>
  drule_then (qspec_then `DROP lo xs` mp_tac) take_drop_partition >>
  simp[DROP_DROP] >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  `k-lo < LENGTH (DROP lo xs)` by simp[] >>
  simp[TAKE_SUC_BY_TAKE,SNOC_APPEND,EL_DROP] >>
  `k-lo+lo = k /\ lo+SUC (k-lo) = SUC k` by decide_tac >> simp[]
QED

(* A gap can include matched non-allocating visits. The allocation case
   would need the generation map to respect its new generation. *)
Theorem dyn_visit_sim_gap_extend:
  dyn_visit_sim V St m vs ws /\
  (lo = 0 /\ low = 0 \/ ?i. lo = SUC i /\ low = SUC (m i) /\ ~St i) ==>
  !j. lo <= j /\ j < LENGTH ws /\ ~St j /\
    (!k. lo <= k /\ k < j /\ ~St k ==>
      case EL k ws of (e,f,inst,s) => dyn_alloc_site inst s = NONE) ==>
    visit_gap_ok V (TAKE (j-lo) (DROP lo ws)) (EL j ws)
      (TAKE (m j-low) (DROP low vs)) (EL (m j) vs)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  Induct_on `j` using COMPLETE_INDUCTION >> rpt strip_tac >>
  Cases_on `?k. lo <= k /\ k < j /\ ~St k`
  >- (`?k. k < j /\ ~St k /\ !h. k < h /\ h < j ==> St h` by
        (irule dyn_prev_match >> metis_tac[]) >>
      qpat_x_assum `?h. lo <= h /\ h < j /\ ~St h` (qx_choose_then `a` strip_assume_tac) >>
      `lo <= k` by (CCONTR_TAC >> `k < a` by decide_tac >> metis_tac[]) >>
      `k < LENGTH ws /\ m k < m j /\ m j < LENGTH vs` by
        (`k < LENGTH ws` by decide_tac >> fs[dyn_visit_sim_def]) >>
      `low <= m k` by
        (qpat_assum `(lo = 0 /\ low = 0) \/ _` strip_assume_tac >> simp[] >>
         `i < k` by decide_tac >> fs[dyn_visit_sim_def] >>
         `m i < m k` by metis_tac[] >> decide_tac) >>
      `visit_gap_ok V (TAKE (k-lo) (DROP lo ws)) (EL k ws)
        (TAKE (m k-low) (DROP low vs)) (EL (m k) vs)` by
        (qpat_x_assum `!m'. m' < j ==> _` (qspec_then `k` mp_tac) >>
         simp[] >> metis_tac[LESS_TRANS]) >>
      `visit_gap_ok V (TAKE (j-SUC k) (DROP (SUC k) ws)) (EL j ws)
        (TAKE (m j-SUC (m k)) (DROP (SUC (m k)) vs)) (EL (m j) vs) /\
       visit_pair_ok V (EL k ws) (EL (m k) vs)` by fs[dyn_visit_sim_def] >>
      `TAKE (j-lo) (DROP lo ws) = TAKE (k-lo) (DROP lo ws) ++
        EL k ws :: TAKE (j-SUC k) (DROP (SUC k) ws)` by
        (irule dyn_gap_partition >> decide_tac) >>
      `TAKE (m j-low) (DROP low vs) = TAKE (m k-low) (DROP low vs) ++
        EL (m k) vs :: TAKE (m j-SUC (m k)) (DROP (SUC (m k)) vs)` by
        (irule dyn_gap_partition >> decide_tac) >>
      qabbrev_tac `w = EL k ws` >> PairCases_on `w` >>
      qabbrev_tac `v = EL (m k) vs` >> PairCases_on `v` >>
      `EL k ws = ((w0,w1,w2),w3,w4,w5) /\
       EL (m k) vs = ((v0,v1,v2),v3,v4,v5)` by
        (qpat_assum `Abbrev (_ = EL k ws)` mp_tac >>
         qpat_assum `Abbrev (_ = EL (m k) vs)` mp_tac >>
         simp[markerTheory.Abbrev_def,EQ_SYM_EQ]) >>
      `dyn_alloc_site w4 w5 = NONE` by
        (qpat_assum `!k. lo <= k /\ k < j /\ ~St k ==> _` (qspec_then `k` mp_tac) >>
         impl_tac >- simp[] >>
         qpat_assum `EL k ws = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
      simp[] >> irule visit_gap_ok_join >> simp[]) >>
  qpat_assum `(lo = 0 /\ low = 0) \/ _` strip_assume_tac >> gvs[] >-
    (fs[dyn_visit_sim_def] >> metis_tac[]) >>
  `i < j` by decide_tac >>
  fs[dyn_visit_sim_def] >> `!k. i < k /\ k < j ==> St k` by
    (rpt strip_tac >> `~(k <= i)` by decide_tac >> metis_tac[]) >> metis_tac[]
QED

Triviality dyn_pair_noalloc:
  visit_pair_ok V w v ==>
  ((case w of (e,f,i,s) => dyn_alloc_site i s = NONE) <=>
   (case v of (e,f,i,s) => dyn_alloc_site i s = NONE))
Proof
  PairCases_on `w` >> PairCases_on `v` >> simp[visit_pair_ok_def]
QED

Triviality dyn_stutter_noalloc:
  visit_stutter_ok w ==> (case w of (e,f,i,s) => dyn_alloc_site i s = NONE)
Proof
  PairCases_on `w` >> simp[visit_stutter_ok_def]
QED

Triviality dyn_visit_sim_compose_gap:
  dyn_visit_sim $= St1 m us vs /\ dyn_visit_sim $= St2 n vs ws /\
  (!k j. j < LENGTH ws /\ ~St2 j /\ k < n j /\ k < LENGTH vs /\
    ~(case EL k vs of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St2 h /\ n h = k) /\
  (lo = 0 /\ mid = 0 /\ low = 0 \/
   ?i. lo = SUC i /\ mid = SUC (n i) /\ low = SUC (m (n i)) /\ ~St2 i /\ ~St1 (n i)) /\
  lo <= j /\ j < LENGTH ws /\ ~St2 j /\ ~St1 (n j) /\
  (!k. lo <= k /\ k < j ==> St2 k \/ St1 (n k)) ==>
  visit_gap_ok $= (TAKE (j-lo) (DROP lo ws)) (EL j ws)
    (TAKE (m (n j)-low) (DROP low us)) (EL (m (n j)) us)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n j < LENGTH vs` by fs[dyn_visit_sim_def] >>
  `mid <= n j` by
    (qpat_assum `(lo = 0 /\ mid = 0 /\ low = 0) \/ _` strip_assume_tac >> simp[] >>
     `i < j` by decide_tac >> `n i < n j` by fs[dyn_visit_sim_def] >> decide_tac) >>
  `!k. lo <= k /\ k < j /\ ~St2 k ==>
     case EL k ws of (e,f,i,s) => dyn_alloc_site i s = NONE` by
    (rpt strip_tac >> `k < LENGTH ws` by decide_tac >>
     `St1 (n k)` by metis_tac[] >> fs[dyn_visit_sim_def] >>
     `visit_stutter_ok (EL (n k) vs) /\ visit_pair_ok $= (EL k ws) (EL (n k) vs)` by metis_tac[] >>
     metis_tac[dyn_stutter_noalloc,dyn_pair_noalloc]) >>
  `!k. mid <= k /\ k < n j /\ ~St1 k ==>
     case EL k vs of (e,f,i,s) => dyn_alloc_site i s = NONE` by
    (rpt strip_tac >> CCONTR_TAC >> `k < LENGTH vs` by decide_tac >>
     `?h. h < LENGTH ws /\ ~St2 h /\ n h = k` by metis_tac[] >>
     `h < j` by
       (CCONTR_TAC >> `j <= h` by decide_tac >> fs[dyn_visit_sim_def] >>
        `n j <= n h` by metis_tac[] >> decide_tac) >>
     `lo <= h` by
       (qpat_assum `(lo = 0 /\ mid = 0 /\ low = 0) \/ _` strip_assume_tac >> simp[] >>
        CCONTR_TAC >> `h <= i /\ i < LENGTH ws` by decide_tac >>
        fs[dyn_visit_sim_def] >> `n h <= n i` by metis_tac[] >> decide_tac) >>
     metis_tac[]) >>
  irule visit_gap_ok_eq_trans >>
  qexistsl_tac [`EL (n j) vs`,`TAKE (n j-mid) (DROP mid vs)`] >> conj_tac
  >- (irule (Q.INST [`St` |-> `St1`] dyn_visit_sim_gap_extend) >> simp[] >> metis_tac[]) >>
  irule (Q.INST [`St` |-> `St2`] dyn_visit_sim_gap_extend) >> simp[] >> metis_tac[]
QED

Theorem dyn_visit_sim_eq_compose:
  dyn_visit_sim $= St1 m us vs /\ dyn_visit_sim $= St2 n vs ws /\
  (!i. i < LENGTH vs /\ ~St1 i /\ visit_stutter_ok (EL (m i) us) ==>
    visit_stutter_ok (EL i vs)) /\
  (!k i. i < LENGTH vs /\ ~St1 i /\ k < m i /\ k < LENGTH us /\
    ~(case EL k us of (e,f,inst,s) => dyn_alloc_site inst s = NONE) ==>
    ?h. h < LENGTH vs /\ ~St1 h /\ m h = k) /\
  (!j. j < LENGTH ws /\ ~St2 j /\ visit_stutter_ok (EL (n j) vs) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St2 j /\ k < n j /\ k < LENGTH vs /\
    ~(case EL k vs of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St2 h /\ n h = k) ==>
  dyn_visit_sim $= (\j. St2 j \/ St1 (n j)) (\j. m (n j)) us ws /\
  (!j. j < LENGTH ws /\ ~(St2 j \/ St1 (n j)) /\ visit_stutter_ok (EL (m (n j)) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~(St2 j \/ St1 (n j)) /\ k < m (n j) /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~(St2 h \/ St1 (n h)) /\ m (n h) = k)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac
  >- (simp[dyn_visit_sim_def] >> rpt conj_tac
  >- (fs[dyn_visit_sim_def] >> metis_tac[])
  >- (fs[dyn_visit_sim_def] >> metis_tac[])
  >- (fs[dyn_visit_sim_def] >> metis_tac[])
  >- (fs[dyn_visit_sim_def] >> metis_tac[visit_pair_ok_eq_trans])
  >- (fs[dyn_visit_sim_def] >> metis_tac[])
  >- (rpt strip_tac >>
      mp_tac (Q.INST [`lo` |-> `0`, `mid` |-> `0`, `low` |-> `0`] dyn_visit_sim_compose_gap) >>
      simp[] >> metis_tac[]) >>
  qx_genl_tac [`i0`,`j0`] >> strip_tac >>
  mp_tac (Q.INST [`lo` |-> `SUC i0`, `mid` |-> `SUC (n i0)`,
    `low` |-> `SUC (m (n i0))`, `j` |-> `j0`] dyn_visit_sim_compose_gap) >>
  simp[] >> `SUC i0 <= j0` by decide_tac >>
  `!k. SUC i0 <= k /\ k < j0 ==> St2 k \/ St1 (n k)` by
    (rpt strip_tac >> `i0 < k` by decide_tac >> metis_tac[]) >> metis_tac[])
  >- (rpt strip_tac >> fs[dyn_visit_sim_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `n j < LENGTH vs` by fs[dyn_visit_sim_def] >>
  `?h. h < LENGTH vs /\ ~St1 h /\ m h = k` by metis_tac[] >>
  `h < n j` by (CCONTR_TAC >> `n j <= h` by decide_tac >>
    fs[dyn_visit_sim_def] >> `m (n j) <= m h` by metis_tac[] >> decide_tac) >>
  `visit_pair_ok $= (EL h vs) (EL k us)` by (fs[dyn_visit_sim_def] >> metis_tac[]) >>
  `~(case EL h vs of (e,f,i,s) => dyn_alloc_site i s = NONE)` by
    metis_tac[dyn_pair_noalloc] >>
  metis_tac[]
QED

(* Local notation for the landed O2 collapse invariant, retaining SSA
   and reachability for PHI repair.  These are lambda terms, not constants. *)
Overload protected_scfg_label[local] = Term `\f P p.
  ?bb. lookup_block p f.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
    (bb_succs bb = [] \/
     (?c t e. (LAST bb.bb_instructions).inst_opcode = JNZ /\
        (LAST bb.bb_instructions).inst_operands = [c; Label t; Label e] /\
        !x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) \/
     (?i. MEM i (FRONT bb.bb_instructions) /\ i.inst_opcode = ASSERT) \/
     (?d n. d <> n /\ d <> p /\ djmp_lists f d p /\
        fn_entry_label f = SOME n /\ fn_succ f n p /\ fn_succ f n d))`
Overload scfg_table_protection[local] = Term `\f.
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  ?P. (!d bb l. is_djmp_block f d bb /\ LENGTH (bb_succs bb) = 2 /\
                djmp_lists f d l ==> l IN P) /\
      (!p. p IN P ==> protected_scfg_label f P p)`
Overload scfg_visit_static[local] = Term `\f.
  scfg_reachuses_inv f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  scfg_table_protection f /\ simplify_cfg_fn_ok f /\ fn_phis_cover_preds f /\
  (!bb inst. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
             inst.inst_opcode = PHI ==>
             ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)))`
Overload scfg_visit_normal[local] = Term `\f.
  (scfg_reachuses_inv f /\ EVERY o2_label_positions_ok (fn_insts f) /\
   scfg_table_protection f /\
   (!bb inst. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
              inst.inst_opcode = PHI ==>
              ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)))) /\
  scfg_phi_preds f /\ fn_phi_labels_preds f /\ all_reachable f`

Triviality scfg_visit_normal_static:
  scfg_visit_normal f ==> scfg_visit_static f
Proof
  BETA_TAC >> strip_tac >>
  `scfg_phi_safe f /\ fn_inst_wf f /\ fn_defs_reach_uses f` by fs[scfg_reachuses_inv_def] >>
  `fn_phis_cover_preds f` by
    (simp[fn_phis_cover_preds_def] >> rpt gen_tac >> strip_tac >>
     qpat_x_assum `fn_cfg_edge f pred bb.bb_label`
       (strip_assume_tac o REWRITE_RULE [fn_cfg_edge_def]) >>
     `fn_reachable f bb.bb_label` by fs[cfgWfTheory.all_reachable_def] >>
     `?op. resolve_phi pred inst.inst_operands = SOME op` by
       (fs[cfgWfTheory.all_reachable_def] >> metis_tac[scfg_phi_safe_coverage]) >>
     `inst_wf inst` by metis_tac[fn_inst_wf_def] >>
     `phi_well_formed inst.inst_operands` by
       (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def]) >>
     metis_tac[resolve_phi_well_formed,resolve_phi_pair]) >>
  simp[simplify_cfg_fn_ok_phi_safe] >> BETA_TAC >>
  rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
  qexists_tac `P` >> asm_rewrite_tac[]
QED

(* Both extra map clauses are those returned by dyn_visit_sim_eq_compose. *)
Overload scfg_visit_map[local] = Term `\us ws St m.
  dyn_visit_sim $= St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)`
Overload scfg_visit_relation[local] = Term `\f g.
  fn_entry_label g = fn_entry_label f /\
  !C s n. fn_entry_state f s ==> ?k St m.
    scfg_visit_map (frame_visits [] (trace_function k C f s))
      (frame_visits [] (trace_function n C g s)) St m`

Theorem scfg_visit_map_refl:
  scfg_visit_map vs vs (K F) I
Proof
  BETA_TAC >> simp[] >>
  irule dyn_visit_sim_no_stutter >> simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  qabbrev_tac `v = EL n vs` >>
  PairCases_on `v` >> simp[scfg_same_visit_pair,visit_gap_ok_def] >>
  simp[visit_roots_def,entry_roots_def] >>
  Cases_on `block_entry_visit v3 v5` >> simp[] >>
  Cases_on `lookup_block v5.vs_current_bb v3.fn_blocks` >> simp[] >>
  metis_tac[scfg_phi_roots_env_corr]
QED

Triviality scfg_visit_relation_refl:
  scfg_visit_relation f f
Proof
  BETA_TAC >> simp[] >> rpt strip_tac >>
  qexistsl_tac [`n`,`K F`,`I`] >> BETA_TAC >>
  ACCEPT_TAC (BETA_RULE (Q.INST [`vs` |->
    `frame_visits [] (trace_function n C f s)`] scfg_visit_map_refl))
QED

Triviality scfg_visit_relation_trans:
  scfg_visit_relation f g /\ scfg_visit_relation g h ==> scfg_visit_relation f h
Proof
  BETA_TAC >> strip_tac >> conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `fn_entry_state g s` by fs[fn_entry_state_def] >>
  qpat_x_assum `!C s n. fn_entry_state g s ==> _`
    (qspecl_then [`C`,`s`,`n`] mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!C s n. fn_entry_state f s ==> _`
    (qspecl_then [`C`,`s`,`k`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `dyn_visit_sim $= St1 m1 (frame_visits [] (trace_function k1 C f s))
    (frame_visits [] (trace_function k C g s))` >>
  drule_all dyn_visit_sim_eq_compose >> strip_tac >>
  qexistsl_tac [`k1`,`\j. St j \/ St1 (m j)`,`\j. m1 (m j)`] >>
  BETA_TAC >> fs[] >> first_assum ACCEPT_TAC
QED

Theorem scfg_visit_chain_normal:
  scfg_visit_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
  scfg_visit_normal (scfg_chain f a b) /\ (LAST a.bb_instructions).inst_opcode <> DJMP
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ scfg_phi_safe f /\
   fn_defs_reach_uses f /\ scfg_jnz_condition_ok f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def,simplify_cfg_fn_ok_phi_safe] >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >> `a.bb_instructions <> []` by (strip_tac >> fs[venomInstTheory.bb_succs_def]) >>
     `is_djmp_block f a.bb_label a` by simp[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs a)` by metis_tac[] >> pop_assum mp_tac >> simp[]) >>
  `scfg_reachuses_inv (scfg_chain f a b) /\ scfg_phi_preds (scfg_chain f a b)` by
    (simp[scfg_reachuses_inv_def] >> rpt conj_tac
     >- metis_tac[scfg_chain_def,chain_merge_wf]
     >- metis_tac[scfg_chain_def,simplifyCfgChainDataflowTheory.chain_merge_fn_inst_wf]
     >- metis_tac[scfg_chain_def,chain_merge_first_block_no_preds]
     >- metis_tac[scfg_chain_def,chain_merge_phi_safe]
     >- metis_tac[scfg_chain_def,simplifyCfgReachusesTheory.chain_merge_defs_reach_uses]
     >- metis_tac[scfg_chain_def,chain_merge_jnz_condition_ok] >>
     metis_tac[scfg_chain_def,simplifyCfgReachusesTheory.chain_merge_phi_preds]) >>
  `fn_phi_labels_preds (scfg_chain f a b)` by
    (simp[scfg_chain_def] >> metis_tac[chain_merge_phi_labels_preds]) >>
  `EVERY o2_label_positions_ok (fn_insts (scfg_chain f a b))` by
    (simp[scfg_chain_def] >> metis_tac[chain_merge_o2_label_positions_ok]) >>
  `all_reachable (scfg_chain f a b)` by
    metis_tac[scfg_chain_def,chain_merge_all_reachable] >>
  `!i. MEM i (fn_insts (scfg_chain f a b)) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (mp_tac (BETA_RULE (Q.INST [`f` |-> `f`,`a` |-> `a`,`b` |-> `b`]
      simplifyCfgPhiLabelsTheory.chain_merge_phi_distinct_relaxed)) >>
     simp[GSYM scfg_chain_def,pred_labels_edge] >>
     fs[wf_function_def,fn_inst_wf_def,fn_phi_labels_preds_def,EVERY_MEM,
        unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >> metis_tac[]) >>
  SUBGOAL_THEN (Term `scfg_table_protection (scfg_chain f a b)`) assume_tac
  >- (mp_tac (Q.INST [`g` |-> `scfg_chain f a b`] merge_table_protection) >>
      impl_tac >- (simp[scfg_chain_def] >> conj_tac >- first_assum ACCEPT_TAC >>
        qexists_tac `P` >> asm_rewrite_tac[]) >>
      disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  fs[unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >>
  qexists_tac `P'` >> simp[] >> rpt strip_tac >> res_tac
QED

(* Advance to a cut in a common instruction prefix, retaining the
   remaining projected traces and both block results. *)
Theorem scfg_aligned_trace_cut:
  !n s t.
    scfg_payload s t /\ ~s.vs_halted /\ fuel' <= fuel /\
    (!k. k < n ==> get_instruction bt (t.vs_inst_idx + k) =
                    get_instruction bs (s.vs_inst_idx + k)) /\
    n < LENGTH (frame_visits p (trace_block p d' fuel' C h bt t)) ==>
    ?u v. scfg_payload u v /\ ~u.vs_halted /\
      u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb /\
      u.vs_prev_bb = s.vs_prev_bb /\ v.vs_prev_bb = t.vs_prev_bb /\
      u.vs_inst_idx = s.vs_inst_idx + n /\ v.vs_inst_idx = t.vs_inst_idx + n /\
      DROP n (frame_visits p (trace_block p d fuel C f bs s)) =
        frame_visits p (trace_block p d fuel C f bs u) /\
      DROP n (frame_visits p (trace_block p d' fuel' C h bt t)) =
        frame_visits p (trace_block p d' fuel' C h bt v) /\
      exec_block fuel C bs s = exec_block fuel C bs u /\
      exec_block fuel' C bt t = exec_block fuel' C bt v
Proof
  Induct >- (rpt strip_tac >> qexistsl_tac [`s`,`t`] >> simp[]) >>
  rpt strip_tac >>
  `get_instruction bt t.vs_inst_idx = get_instruction bs s.vs_inst_idx` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  Cases_on `get_instruction bs s.vs_inst_idx`
  >- (qpat_x_assum `SUC n < LENGTH _` mp_tac >>
      simp[Once trace_defs,frame_visits_def]) >>
  rename1 `get_instruction bs s.vs_inst_idx = SOME i` >>
  `?v. step_inst fuel' C i t = OK v /\ ~is_terminator i.inst_opcode` by
    (qpat_x_assum `SUC n < LENGTH _` mp_tac >>
     mp_tac (Q.INST [`bb` |-> `bt`,`s` |-> `t`,`inst` |-> `i`,`fuel` |-> `fuel'`,
       `fn` |-> `h`,`d` |-> `d'`,`ctx` |-> `C`] fmp_dyn_trace_block) >>
     simp[] >> disch_then (fn th => pure_rewrite_tac[th]) >>
     Cases_on `step_inst fuel' C i t` >> simp[] >> Cases_on `is_terminator i.inst_opcode` >> simp[]) >>
  `?u. step_inst fuel C i s = OK u /\ scfg_payload u v` by
    (`step_inst fuel C i t = OK v` by
       (irule (cj 1 venomExecPropsTheory.fuel_mono) >> simp[] >> metis_tac[]) >>
     drule simplifyCfgControlExecTheory.scfg_payload_step >>
     disch_then (qspecl_then [`fuel`,`i`,`C`] mp_tac) >>
     Cases_on `step_inst fuel C i s` >> simp[simplifyCfgControlExecTheory.scfg_result_def]) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `v1 = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `scfg_payload u1 v1` by
    (fs[Abbr `u1`,Abbr `v1`,simplifyCfgControlTheory.scfg_payload_def,
        simplifyCfgControlTheory.scfg_ctrl_def] >>
     qpat_assum `v = u with <|vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|>`
       (mp_tac o AP_TERM ``\w:venom_state. w with vs_inst_idx := SUC t.vs_inst_idx``) >> simp[]) >>
  `~u1.vs_halted` by
    (simp[Abbr `u1`] >> metis_tac[venomStepPropsTheory.step_inst_ok_halted]) >>
  `u1.vs_current_bb = s.vs_current_bb /\ v1.vs_current_bb = t.vs_current_bb /\
    u1.vs_prev_bb = s.vs_prev_bb /\ v1.vs_prev_bb = t.vs_prev_bb` by
    (simp[Abbr `u1`,Abbr `v1`] >> metis_tac[venomInstProofsTheory.step_preserves_control_flow]) >>
  `exec_block fuel C bs s = exec_block fuel C bs u1 /\
   exec_block fuel' C bt t = exec_block fuel' C bt v1` by
    (simp[Once venomExecSemanticsTheory.exec_block_def,Abbr `u1`,Abbr `v1`] >>
     simp[Once venomExecSemanticsTheory.exec_block_def]) >>
  `DROP (SUC n) (frame_visits p (trace_block p d fuel C f bs s)) =
     DROP n (frame_visits p (trace_block p d fuel C f bs u1)) /\
   DROP (SUC n) (frame_visits p (trace_block p d' fuel' C h bt t)) =
     DROP n (frame_visits p (trace_block p d' fuel' C h bt v1)) /\
   n < LENGTH (frame_visits p (trace_block p d' fuel' C h bt v1))` by
    (qpat_x_assum `SUC n < LENGTH _` mp_tac >>
     mp_tac (Q.INST [`bb` |-> `bt`,`s` |-> `t`,`inst` |-> `i`,`fuel` |-> `fuel'`,
       `fn` |-> `h`,`d` |-> `d'`,`ctx` |-> `C`] fmp_dyn_trace_block) >>
     mp_tac (Q.INST [`bb` |-> `bs`,`inst` |-> `i`,`fn` |-> `f`,`ctx` |-> `C`] fmp_dyn_trace_block) >>
     simp[Abbr `u1`,Abbr `v1`] >>
     disch_then (fn th => pure_rewrite_tac[th]) >>
     disch_then (fn th => pure_rewrite_tac[th]) >> simp[]) >>
  first_x_assum (qspecl_then [`u1`,`v1`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
     fs[Abbr `u1`,Abbr `v1`] >> first_x_assum (qspec_then `SUC k` mp_tac) >> simp[ADD_CLAUSES]) >>
  strip_tac >> qexistsl_tac [`u'`,`v'`] >> fs[Abbr `u1`,Abbr `v1`,ADD_CLAUSES]
QED

(* A completed target block ends at a matched visit. Source-only
   trailing visits preserve roots and allocate nothing. *)
Triviality scfg_visit_fold_root_identity:
  EVERY (\w. !R. (visit_step R w).re_vars = R.re_vars) ws ==>
  !R. (FOLDL visit_step R ws).re_vars = R.re_vars
Proof
  Induct_on `ws` >> simp[] >> metis_tac[]
QED

Theorem scfg_visit_map_append:
  scfg_visit_map us xs St1 m /\ scfg_visit_map vs ys St2 n /\
  xs <> [] /\ ~St1 (LENGTH xs - 1) /\
  EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
    (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
    (DROP (SUC (m (LENGTH xs - 1))) us) ==>
  scfg_visit_map (us ++ vs) (xs ++ ys)
    (\j. if j < LENGTH xs then St1 j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + n (j - LENGTH xs))
Proof
  BETA_TAC >> strip_tac >>
  `LENGTH xs - 1 < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
  `!R. (FOLDL visit_step R (DROP (SUC (m (LENGTH xs - 1))) us)).re_vars = R.re_vars` by
    (irule scfg_visit_fold_root_identity >> fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`V` |-> `$=`] dyn_visit_sim_append) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
      >- metis_tac[] >>
      rpt strip_tac >>
      `i = LENGTH xs - 1` by
        (Cases_on `i = LENGTH xs - 1` >> simp[] >>
         qpat_x_assum `!h. i < h /\ h < LENGTH xs ==> St1 h`
           (qspec_then `LENGTH xs - 1` mp_tac) >> simp[] >> decide_tac) >>
      qpat_x_assum `i = _` SUBST_ALL_TAC >>
      `DROP (SUC (LENGTH xs - 1)) xs = []` by simp[DROP_LENGTH_TOO_LONG] >>
      fs[dyn_visit_sim_def] >>
      qpat_x_assum `!j. j < LENGTH ys /\ ~St2 j /\ _ ==> visit_gap_ok _ _ _ _ _`
        (qspec_then `j` mp_tac) >> simp[] >>
      simp[visit_gap_ok_def,FOLDL_APPEND] >> strip_tac >> rpt strip_tac >>
      qpat_x_assum `!G R' R. _ ==> env_corr _ _ (visit_roots _ _).re_vars _`
        (qspecl_then [`G`,`FOLDL visit_step R' (DROP (SUC (LENGTH xs - 1)) xs)`,
          `FOLDL visit_step R (DROP (SUC (m (LENGTH xs - 1))) us)`] mp_tac) >>
      impl_tac >- (`SUC (LENGTH xs - 1) = LENGTH xs` by decide_tac >> simp[]) >> simp[]) >>
  fs[dyn_visit_sim_def] >> simp[EL_APPEND_EQN] >> rpt conj_tac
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
      `k - SUC (m (LENGTH xs - 1)) < LENGTH (DROP (SUC (m (LENGTH xs - 1))) us)` by
        (simp[LENGTH_DROP] >> decide_tac) >>
      qpat_assum `EVERY _ (DROP _ us)` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
      disch_then (qspec_then `k - SUC (m (LENGTH xs - 1))` mp_tac) >>
      simp[EL_DROP] >> `SUC (m (LENGTH xs - 1)) <= k` by decide_tac >>
      simp[ASSUME ``SUC (m (LENGTH xs - 1)) <= k``]) >>
  `k - LENGTH us < n (j - LENGTH xs) /\ k - LENGTH us < LENGTH vs /\
    j - LENGTH xs < LENGTH ys` by decide_tac >>
  `?h. h < LENGTH ys /\ ~St2 h /\ n h = k - LENGTH us` by metis_tac[] >>
  qexists_tac `LENGTH xs + h` >> simp[]
QED

Triviality scfg_visit_map_single_skip:
  (!j. j < LENGTH xs ==>
    (if j < cut then j else SUC j) < LENGTH us /\
    visit_pair_ok $= (EL j xs) (EL (if j < cut then j else SUC j) us) /\
    (visit_stutter_ok (EL (if j < cut then j else SUC j) us) ==>
     visit_stutter_ok (EL j xs)) /\
    visit_gap_ok $= [] (EL j xs) (if j = cut then [EL cut us] else [])
      (EL (if j < cut then j else SUC j) us)) /\
  (cut < LENGTH xs ==> case EL cut us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
  scfg_visit_map us xs (K F) (\j. if j < cut then j else SUC j)
Proof
  BETA_TAC >> strip_tac >> simp[dyn_visit_sim_def] >> rpt conj_tac
  >- (rpt strip_tac >> `j = 0` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
      qpat_x_assum `!j. j < LENGTH xs ==> _` (qspec_then `j` mp_tac) >> simp[] >>
      Cases_on `cut` >> gvs[] >> Cases_on `us` >> fs[])
  >- (qx_genl_tac [`i`,`j`] >> strip_tac >> `j = SUC i` by
        (first_x_assum (qspec_then `SUC i` mp_tac) >> simp[]) >>
      qpat_x_assum `!j. j < LENGTH xs ==> _` (qspec_then `j` mp_tac) >> simp[] >>
      Cases_on `SUC i = cut` >> fs[] >>
      Cases_on `i < cut` >> fs[] >> Cases_on `SUC i < cut` >> fs[]) >>
  rpt strip_tac >> Cases_on `k = cut` >> fs[] >>
  Cases_on `k < cut`
  >- (qexists_tac `k` >> fs[] >> decide_tac) >>
  qexists_tac `k-1` >> fs[] >> decide_tac
QED

Theorem scfg_trace_block_length:
  !N s. N = LENGTH bb.bb_instructions - s.vs_inst_idx /\ bb_well_formed bb ==>
  LENGTH (frame_visits p (trace_block p d fuel C f bb s)) <= N /\
  (!u. exec_block fuel C bb s = OK u ==>
       LENGTH (frame_visits p (trace_block p d fuel C f bb s)) = N)
Proof
  Induct >> gen_tac >> strip_tac
  >- (`get_instruction bb s.vs_inst_idx = NONE` by fs[venomInstTheory.get_instruction_def] >>
      pure_once_rewrite_tac[cj 2 trace_defs] >> simp[frame_visits_def]) >>
  `?i. get_instruction bb s.vs_inst_idx = SOME i` by fs[venomInstTheory.get_instruction_def] >>
  drule fmp_dyn_trace_block >> disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] SUBST1_TAC) >>
  simp[] >> pure_once_rewrite_tac[venomExecSemanticsTheory.exec_block_def] >> simp[] >>
  Cases_on `step_inst fuel C i s` >> simp[] >>
  rename1 `step_inst fuel C i s = OK v` >> Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (fs[venomInstTheory.get_instruction_def,bb_well_formed_def] >>
      `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >> decide_tac) >>
  first_x_assum (qspec_then `v with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]
QED

Triviality scfg_chain_phi_roots:
  scfg_visit_normal f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block l f.fn_blocks = SOME bb /\ l <> b.bb_label /\
  (case prev of NONE => fn_entry_label f = SOME l | SOME p => fn_cfg_edge f p l) ==>
  phis_roots (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) prev) (E : (string, num # num) fmap)
    (scfg_chain_block a b bb).bb_instructions = phis_roots prev E bb.bb_instructions
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def,simplify_cfg_fn_ok_phi_safe] >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ MEM bb f.fn_blocks /\ bb.bb_label = l` by
    metis_tac[lookup_block_member_label] >>
  `bb_well_formed bb /\ bb_well_formed a` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed] >>
  qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  `n < LENGTH bb.bb_instructions` by metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP n bb.bb_instructions)` by
    (qunabbrev_tac `n` >> irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  `n = phi_prefix_length (scfg_chain_block a b bb).bb_instructions` by
    (qunabbrev_tac `n` >> simp[] >>
     mp_tac (Q.INST [`s` |-> `ARB with <|vs_current_bb := l; vs_prev_bb := prev|>`]
       scfg_djmp_chain_eval_phis) >> simp[] >>
     fs[o2ScfgDjumpPhiFixupsTheory.fn_phi_labels_preds_def] >> metis_tac[]) >>
  `bb_well_formed (scfg_chain_block a b bb)` by
    (`wf_function (scfg_chain f a b)` by
       (mp_tac scfg_visit_chain_normal >> impl_tac
        >- (BETA_TAC >> rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
            qexists_tac `P` >> asm_rewrite_tac[]) >>
        simp[scfg_reachuses_inv_def]) >>
     `lookup_block l (scfg_chain f a b).fn_blocks = SOME (scfg_chain_block a b bb)` by
       (`b.bb_instructions <> []` by metis_tac[venomExecProofsTheory.wf_function_bb_well_formed,bb_well_formed_def] >>
        `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >> simp[scfg_djmp_chain_lookup]) >>
     fs[scfg_reachuses_inv_def] >> metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP n (scfg_chain_block a b bb).bb_instructions)` by
    (qpat_x_assum `n = phi_prefix_length _` SUBST1_TAC >>
     irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >>
     qpat_assum `bb_well_formed (scfg_chain_block a b bb)` (strip_assume_tac o REWRITE_RULE [bb_well_formed_def]) >> first_assum ACCEPT_TAC) >>
  `TAKE n (scfg_chain_block a b bb).bb_instructions =
    MAP (scfg_phi_image a b l) (TAKE n bb.bb_instructions)` by
    (qpat_x_assum `n = phi_prefix_length _` kall_tac >>
     simp[scfg_chain_block_def,GSYM MAP_TAKE] >> Cases_on `l = a.bb_label` >> simp[] >>
     `bb = a` by metis_tac[optionTheory.SOME_11] >> qpat_x_assum `bb = a` SUBST_ALL_TAC >>
     `n <= LENGTH (FRONT a.bb_instructions)` by (Cases_on `a.bb_instructions` >> fs[LENGTH_FRONT] >> decide_tac) >>
     AP_TERM_TAC >> `TAKE n (FRONT a.bb_instructions ++ b.bb_instructions) = TAKE n (FRONT a.bb_instructions)` by
       (irule listTheory.TAKE_APPEND1 >> first_assum ACCEPT_TAC) >> pop_assum SUBST1_TAC >>
     irule TAKE_FRONT >> Cases_on `a.bb_instructions` >> fs[]) >>
  qspecl_then [`n`,`bb.bb_instructions`] mp_tac TAKE_DROP >>
  qspecl_then [`n`,`(scfg_chain_block a b bb).bb_instructions`] mp_tac TAKE_DROP >>
  disch_then (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  disch_then (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `n = phi_prefix_length _` kall_tac >>
  simp[scfg_phi_roots_append] >>
  irule EQ_SYM >> irule scfg_selected_phi_roots >>
  simp[LIST_REL_EL_EQN,LENGTH_TAKE_EQ,EL_MAP,EL_TAKE] >> rpt strip_tac >>
  `n' < n /\ n' < LENGTH bb.bb_instructions` by fs[AllCaseEqs()] >>
  simp[EL_TAKE] >>
  qabbrev_tac `i = EL n' bb.bb_instructions` >>
  `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
    (simp[Abbr `i`,EL_MEM] >> metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  simp[] >> Cases_on `prev` >> fs[] >>
  irule EQ_SYM >> qpat_assum `bb.bb_label = l` (SUBST1_TAC o SYM) >>
  match_mp_tac (Q.INST [`f` |-> `f`,`bb` |-> `bb`] chain_phi_resolve) >> fs[can_merge_blocks_def,o2ScfgDjumpPhiFixupsTheory.fn_phi_labels_preds_def] >>
  conj_tac >- (`inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[]) >>
    pop_assum mp_tac >> simp[inst_wf_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >> qpat_assum `!bb inst l. _ ==> fn_cfg_edge f l bb.bb_label`
    (qspecl_then [`bb`,`i`,`l'`] mp_tac) >> simp[]
QED

Theorem scfg_chain_nonphi_fetch:
  bb_well_formed bb /\ phi_prefix_length bb.bb_instructions <= j /\
  (bb.bb_label = a.bb_label ==> bb = a /\ j < LENGTH (FRONT a.bb_instructions)) ==>
  get_instruction (scfg_chain_block a b bb) j = get_instruction bb j
Proof
  strip_tac >> Cases_on `j < LENGTH bb.bb_instructions`
  >- (`(EL j bb.bb_instructions).inst_opcode <> PHI` by
        (`EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
           (irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
         fs[EVERY_EL] >> first_x_assum (qspec_then `j - phi_prefix_length bb.bb_instructions` mp_tac) >> simp[EL_DROP]) >>
      Cases_on `bb.bb_label = a.bb_label` >> fs[]
      >- (qpat_x_assum `bb = a` SUBST_ALL_TAC >> simp[simplifyCfgMergeExecTheory.scfg_chain_instruction_left_nonphi,venomInstTheory.get_instruction_def]) >>
      simp[venomInstTheory.get_instruction_def,scfg_chain_block_def,EL_MAP,scfg_phi_image_nonphi]) >>
  Cases_on `bb.bb_label = a.bb_label` >> fs[]
  >- (qpat_x_assum `bb = a` SUBST_ALL_TAC >> Cases_on `a.bb_instructions` >> fs[LENGTH_FRONT]) >>
  simp[scfg_chain_block_def,venomInstTheory.get_instruction_def]
QED

Theorem scfg_chain_right_fetch:
  no_phis b ==>
  get_instruction (scfg_chain_block a b a) (LENGTH (FRONT a.bb_instructions) + j) =
    get_instruction b j
Proof
  strip_tac >> Cases_on `j < LENGTH b.bb_instructions` >>
  simp[venomInstTheory.get_instruction_def,scfg_chain_block_def,EL_MAP,EL_APPEND] >>
  irule scfg_phi_image_nonphi >> fs[cfgTransformTheory.no_phis_def,EVERY_EL]
QED

Theorem scfg_chain_cross_cut:
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  scfg_payload s t /\ ~s.vs_halted /\ s.vs_current_bb = a.bb_label /\ t.vs_current_bb = a.bb_label /\
  s.vs_inst_idx = phi_prefix_length a.bb_instructions /\ t.vs_inst_idx = s.vs_inst_idx /\
  fuel' <= fuel /\ cut = LENGTH (FRONT a.bb_instructions) - s.vs_inst_idx /\
  cut < LENGTH (frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) (scfg_chain_block a b a) t)) ==>
  ?u v. DROP cut (frame_visits p (trace_block p d fuel C f a s)) =
          [((p,d,(LAST a.bb_instructions).inst_id),f,LAST a.bb_instructions,u)] /\
    LENGTH (frame_visits p (trace_block p d fuel C f a s)) = SUC cut /\
    exec_block fuel C a s = OK (jump_to b.bb_label u) /\
    u.vs_prev_bb = s.vs_prev_bb /\ v.vs_prev_bb = t.vs_prev_bb /\
    scfg_chain_splice a u v /\ scfg_chain_segment a b (jump_to b.bb_label u) v /\
    DROP cut (frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) (scfg_chain_block a b a) t)) =
      frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) (scfg_chain_block a b a) v)
Proof
  strip_tac >>
  `bb_well_formed a` by metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `a.bb_instructions <> [] /\ phi_prefix_length a.bb_instructions < LENGTH a.bb_instructions` by
    metis_tac[bb_well_formed_def,venomExecProofsTheory.phi_prefix_length_lt_wf] >>
  `s.vs_inst_idx <= LENGTH (FRONT a.bb_instructions)` by
    (Cases_on `a.bb_instructions` >> fs[LENGTH_FRONT]) >>
  mp_tac (Q.SPECL [`cut`,`s`,`t`] (Q.INST [`bs` |-> `a`,`bt` |-> `scfg_chain_block a b a`,`h` |-> `scfg_chain f a b`] scfg_aligned_trace_cut)) >>
  impl_tac >- (simp[] >> rpt strip_tac >> irule scfg_chain_nonphi_fetch >> simp[] >> decide_tac) >>
  strip_tac >>
  `u.vs_inst_idx = LENGTH (FRONT a.bb_instructions) /\ v.vs_inst_idx = LENGTH (FRONT a.bb_instructions)` by decide_tac >>
  `scfg_chain_splice a u v` by simp[simplifyCfgMergeSegmentTheory.scfg_chain_splice_def] >>
  `get_instruction a u.vs_inst_idx = SOME (LAST a.bb_instructions)` by
    (simp[venomInstTheory.get_instruction_def,LENGTH_FRONT,EL_PRE_LENGTH]) >>
  `bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  drule_all (Q.INST [`bb` |-> `a`,`k` |-> `fuel`,`s` |-> `u`,`C` |-> `C`]
    o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2) >> strip_tac >>
  `frame_visits p (trace_block p d fuel C f a u) =
      [((p,d,(LAST a.bb_instructions).inst_id),f,LAST a.bb_instructions,u)]` by
    (drule fmp_dyn_trace_block >> disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] SUBST1_TAC) >> simp[venomInstTheory.is_terminator_def]) >>
  `exec_block fuel C a u = OK (jump_to b.bb_label u)` by
    simp[Once venomExecSemanticsTheory.exec_block_def,venomInstTheory.is_terminator_def,venomStateTheory.jump_to_def] >>
  qexistsl_tac [`u`,`v`] >> simp[simplifyCfgMergeSegmentTheory.scfg_chain_splice_segment] >>
  qpat_assum `DROP cut (frame_visits p (trace_block p d fuel C f a s)) = _`
    (mp_tac o AP_TERM ``LENGTH : list_visit list -> num``) >>
  simp[] >> decide_tac
QED

(* For the common instruction prefix, recover both the index and the
   no-access property needed by the composition map. *)
Triviality scfg_chain_fragment_index:
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  scfg_chain_segment a b s t /\ fuel' <= fuel /\
  (!k. k < n ==> get_instruction bt (t.vs_inst_idx + k) =
    get_instruction bb (s.vs_inst_idx + k)) /\
  (s.vs_current_bb = a.bb_label ==> s.vs_inst_idx + n <= LENGTH (FRONT a.bb_instructions)) /\
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) bt t) /\
  j < n /\ j < LENGTH ys ==>
  j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
  (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys))
Proof
  strip_tac >>
  qpat_x_assum `xs = _` (assume_tac o SYM) >> qpat_x_assum `ys = _` (assume_tac o SYM) >>
  drule_all (Q.INST [`bb'` |-> `bt`,`X` |-> `C`] scfg_chain_merge_fragment_pairs) >>
  disch_then (qspecl_then [`p`,`d'`,`d`,`C`] mp_tac) >> simp[] >> strip_tac >>
  `scfg_payload s t` by metis_tac[simplifyCfgMergeSegmentTheory.scfg_chain_segment_payload] >>
  mp_tac (Q.SPECL [`n`,`s`,`t`] (Q.INST [`b` |-> `bb`,`b'` |-> `bt`,`X` |-> `C`,`f'` |-> `scfg_chain f a b`] scfg_aligned_trace_fragment)) >>
  simp[] >> strip_tac >>
  fs[LIST_REL_EL_EQN] >>
  `j < LENGTH (TAKE n ys) /\ j < LENGTH xs` by
    (fs[LENGTH_TAKE_EQ,AllCaseEqs()] >> decide_tac) >>
  qpat_x_assum `!n'. n' < LENGTH (TAKE n ys) ==> visit_pair_ok _ _ _` (qspec_then `j` mp_tac) >>
  qpat_x_assum `!n'. n' < LENGTH (TAKE n ys) ==> (case _ of _ => _)` (qspec_then `j` mp_tac) >>
  simp[EL_TAKE] >> qabbrev_tac `vx = EL j xs` >> qabbrev_tac `vy = EL j ys` >>
  PairCases_on `vx` >> PairCases_on `vy` >>
  fs[visit_stutter_ok_def,visit_pair_ok_def]
QED

Triviality scfg_chain_entry_gap:
  scfg_visit_normal f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block l f.fn_blocks = SOME bb /\ l <> b.bb_label /\
  (case prev of NONE => fn_entry_label f = SOME l | SOME p => fn_cfg_edge f p l) /\
  lookup_block l (scfg_chain f a b).fn_blocks = SOME (scfg_chain_block a b bb) /\
  s.vs_current_bb = l /\ t.vs_current_bb = l /\ s.vs_prev_bb = prev /\
  t.vs_prev_bb = OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) prev /\
  (block_entry_visit f s <=> block_entry_visit (scfg_chain f a b) t) ==>
  visit_gap_ok $= [] (e',scfg_chain f a b,i',t) [] (e,f,i,s)
Proof
  strip_tac >> simp[visit_gap_ok_def,visit_roots_def,entry_roots_def] >>
  rpt strip_tac >> Cases_on `block_entry_visit f s` >> gvs[] >>
  `phis_roots t.vs_prev_bb R'.re_vars (scfg_chain_block a b bb).bb_instructions =
     phis_roots s.vs_prev_bb R'.re_vars bb.bb_instructions` by
    (simp[] >> match_mp_tac (BETA_RULE (Q.INST [`l` |-> `s.vs_current_bb`] scfg_chain_phi_roots)) >> simp[] >>
     BETA_TAC >> rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
     qexists_tac `P` >> asm_rewrite_tac[]) >>
  qpat_x_assum `phis_roots _ _ _ = _` mp_tac >> simp[] >>
  disch_then SUBST1_TAC >> irule scfg_phi_roots_env_corr >> simp[]
QED

Triviality scfg_chain_jump_gap:
  i.inst_opcode = JMP /\ i.inst_outputs = [] /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME a /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME b /\ no_phis b /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bb /\
  (block_entry_visit f u <=> block_entry_visit g t) /\
  (!E:(string,num#num) fmap. phis_roots t.vs_prev_bb E bb.bb_instructions = phis_roots u.vs_prev_bb E a.bb_instructions) ==>
  visit_gap_ok $= [] (e',g,k',t) [(e,f,i,u)] (e0,f,k,s)
Proof
  strip_tac >> simp[visit_gap_ok_def] >> rpt strip_tac >>
  `!R0. (visit_roots R0 (e0,f,k,s)).re_vars = R0.re_vars` by
    (gen_tac >> simp[visit_roots_def,entry_roots_def] >>
     Cases_on `block_entry_visit f s` >> simp[] >>
     Cases_on `b.bb_instructions` >> fs[cfgTransformTheory.no_phis_def,phis_roots_def]) >>
  simp[visit_step_def,gen_step_def,dyn_alloc_site_def,gen_derived_root_def,
       visit_roots_def,entry_roots_def,ptrDisciplineTheory.set_prov_def,DRESTRICT_UNIV] >>
  Cases_on `block_entry_visit f u` >> gvs[] >>
  qpat_assum `!E:(string,num#num) fmap. phis_roots _ E _ = phis_roots _ E _` (qspec_then `R'.re_vars` SUBST1_TAC) >>
  irule scfg_phi_roots_env_corr >> simp[]
QED

Triviality scfg_trace_prefix_gap:
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C g bt t) /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bt /\
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  phi_prefix_length bt.bb_instructions <= t.vs_inst_idx /\
  (!e e' i k. visit_gap_ok $= [] (e',g,k,t) [] (e,f,i,s)) /\
  j < LENGTH xs /\ j < LENGTH ys ==>
  visit_gap_ok $= [] (EL j ys) [] (EL j xs)
Proof
  strip_tac >> Cases_on `j = 0`
  >- (gvs[] >> Cases_on `get_instruction bb s.vs_inst_idx` >>
      Cases_on `get_instruction bt t.vs_inst_idx` >>
      fs[Once trace_defs,frame_visits_def] >> fs[Once trace_defs,frame_visits_def] >> metis_tac[]) >>
  `?i u. EL j xs = ((p,d,i.inst_id),f,i,u) /\ u.vs_current_bb = s.vs_current_bb /\
     u.vs_inst_idx = s.vs_inst_idx + j` by metis_tac[scfg_frame_trace_block_coordinate] >>
  `?k v. EL j ys = ((p,d',k.inst_id),g,k,v) /\ v.vs_current_bb = t.vs_current_bb /\
     v.vs_inst_idx = t.vs_inst_idx + j` by metis_tac[scfg_frame_trace_block_coordinate] >>
  `s.vs_inst_idx + j <> phi_prefix_length bb.bb_instructions /\
   t.vs_inst_idx + j <> phi_prefix_length bt.bb_instructions` by decide_tac >>
  simp[visit_gap_ok_def,visit_roots_def,block_entry_visit_def]
QED

Triviality scfg_chain_prefix_map:
  scfg_visit_normal f /\ wf_function f /\ fn_inst_wf f /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ s.vs_current_bb <> b.bb_label /\
  bt = scfg_chain_block a b bb /\ lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
  s.vs_current_bb = t.vs_current_bb /\ scfg_payload s t /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  t.vs_inst_idx = s.vs_inst_idx /\ phi_prefix_length bt.bb_instructions = s.vs_inst_idx /\
  t.vs_prev_bb = OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb /\
  (case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb | SOME p => fn_cfg_edge f p s.vs_current_bb) /\
  fuel' <= fuel /\
  cut = (if s.vs_current_bb = a.bb_label then LENGTH (FRONT a.bb_instructions) else LENGTH bb.bb_instructions) - s.vs_inst_idx /\
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) bt t) /\
  j < cut /\ j < LENGTH ys ==>
  j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
  (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys)) /\
  visit_gap_ok $= [] (EL j ys) [] (EL j xs)
Proof
  strip_tac >>
  `bb.bb_label = s.vs_current_bb /\ bb_well_formed bb` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `phi_prefix_length bb.bb_instructions <= LENGTH (FRONT bb.bb_instructions)` by
    (`phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\ bb.bb_instructions <> []` by
        metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf,bb_well_formed_def] >> simp[LENGTH_FRONT]) >>
  `scfg_chain_segment a b s t` by
    (fs[simplifyCfgMergeSegmentTheory.scfg_chain_segment_def] >> Cases_on `bb.bb_label = a.bb_label` >> gvs[] >> decide_tac) >>
  `!k. k < cut ==> get_instruction bt (t.vs_inst_idx + k) = get_instruction bb (s.vs_inst_idx + k)` by
    (rpt strip_tac >> qpat_x_assum `bt = _` SUBST1_TAC >> asm_rewrite_tac[] >> irule scfg_chain_nonphi_fetch >> simp[] >>
      rpt strip_tac >> `bb = a` by metis_tac[optionTheory.SOME_11] >> gvs[] >> decide_tac) >>
  `j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
   (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys))` by
    (match_mp_tac (Q.INST [`n` |-> `cut`,`p` |-> `p`,`d` |-> `d`,`d'` |-> `d'`,`C` |-> `C`,
       `s` |-> `s`,`t` |-> `t`,`bt` |-> `bt`,`bb` |-> `bb`,`a` |-> `a`,`b` |-> `b`,
       `f` |-> `f`,`fuel` |-> `fuel`,`fuel'` |-> `fuel'`] scfg_chain_fragment_index) >> simp[] >>
     strip_tac >> `bb = a` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `bb = a` SUBST_ALL_TAC >> fs[] >> decide_tac) >> simp[] >>
  match_mp_tac (Q.INST [`p` |-> `p`,`d` |-> `d`,`d'` |-> `d'`,`C` |-> `C`,
       `s` |-> `s`,`t` |-> `t`,`bt` |-> `bt`,`bb` |-> `bb`,
       `f` |-> `f`,`g` |-> `scfg_chain f a b`,`fuel` |-> `fuel`,`fuel'` |-> `fuel'`,
       `xs` |-> `xs`,`ys` |-> `ys`] scfg_trace_prefix_gap) >>
  simp[] >> conj_tac >- (
  rpt gen_tac >> match_mp_tac (BETA_RULE (Q.INST [`l` |-> `s.vs_current_bb`,`bb` |-> `bb`,
    `prev` |-> `s.vs_prev_bb`,`a` |-> `a`,`b` |-> `b`] scfg_chain_entry_gap)) >>
  simp[block_entry_visit_def] >> BETA_TAC >> conj_tac
  >- (rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
      qexists_tac `P` >> asm_rewrite_tac[]) >>
  qpat_assum `bt = _` (SUBST1_TAC o SYM) >> metis_tac[]) >>
  metis_tac[]
QED

Theorem scfg_visit_map_source_append:
  scfg_visit_map us xs St m ==> scfg_visit_map (us ++ vs) xs St m
Proof
  BETA_TAC >> simp[dyn_visit_sim_def] >> strip_tac >> simp[EL_APPEND_EQN] >>
  rpt conj_tac >> rpt strip_tac >> `m j < LENGTH us` by metis_tac[] >> simp[]
  >- (`m j <= LENGTH us` by decide_tac >> simp[TAKE_APPEND1] >> metis_tac[])
  >- (`m i < m j` by metis_tac[] >>
      `SUC (m i) <= LENGTH us /\ m j - SUC (m i) <= LENGTH us - SUC (m i)` by decide_tac >>
      simp[DROP_APPEND1,TAKE_APPEND1,LENGTH_DROP] >> metis_tac[])
  >- metis_tac[] >>
  `k < LENGTH us` by decide_tac >> fs[] >> metis_tac[]
QED

Triviality scfg_chain_right_index:
  scfg_visit_normal f /\ wf_function f /\ fn_inst_wf f /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block a.bb_label (scfg_chain f a b).fn_blocks = SOME (scfg_chain_block a b a) /\
  scfg_chain_splice a u v /\ w = jump_to b.bb_label u /\
  v.vs_prev_bb = OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) u.vs_prev_bb /\
  (case u.vs_prev_bb of NONE => fn_entry_label f = SOME a.bb_label | SOME p => fn_cfg_edge f p a.bb_label) /\
  phi_prefix_length (scfg_chain_block a b a).bb_instructions = phi_prefix_length a.bb_instructions /\
  fuel' <= fuel /\ xs = frame_visits p (trace_block p d fuel C f b w) /\
  ys = frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) (scfg_chain_block a b a) v) /\
  j < LENGTH ys ==>
  j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
  (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys)) /\
  visit_gap_ok $= [] (EL j ys)
    (if j = 0 then [(e,f,LAST a.bb_instructions,u)] else []) (EL j xs)
Proof
  strip_tac >>
  `no_phis b /\ a.bb_label <> b.bb_label /\ bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  `bb_well_formed b /\ bb_well_formed a` by metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `phi_prefix_length a.bb_instructions <= LENGTH (FRONT a.bb_instructions)` by
    (`phi_prefix_length a.bb_instructions < LENGTH a.bb_instructions /\ a.bb_instructions <> []` by
      metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf,bb_well_formed_def] >> simp[LENGTH_FRONT]) >>
  `scfg_chain_segment a b w v` by metis_tac[simplifyCfgMergeSegmentTheory.scfg_chain_splice_segment] >>
  `w.vs_current_bb = b.bb_label /\ w.vs_inst_idx = 0` by simp[venomStateTheory.jump_to_def] >>
  `u.vs_current_bb = a.bb_label /\ v.vs_current_bb = a.bb_label /\
   u.vs_inst_idx = LENGTH (FRONT a.bb_instructions) /\ v.vs_inst_idx = LENGTH (FRONT a.bb_instructions)` by
     fs[simplifyCfgMergeSegmentTheory.scfg_chain_splice_def] >>
  `bb_well_formed (scfg_chain_block a b a)` by
    (`wf_function (scfg_chain f a b)` by
      (mp_tac (BETA_RULE scfg_visit_chain_normal) >> simp[] >>
        impl_tac >- (BETA_TAC >> rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
                     qexists_tac `P` >> asm_rewrite_tac[]) >>
        simp[scfg_reachuses_inv_def]) >> metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed]) >>
  `LENGTH ys <= LENGTH b.bb_instructions` by
     (mp_tac (Q.SPECL [`LENGTH b.bb_instructions`,`v`] (Q.INST [`bb` |-> `scfg_chain_block a b a`,`f` |-> `scfg_chain f a b`,`fuel` |-> `fuel'`,`d` |-> `d'`] scfg_trace_block_length)) >>
      simp[scfg_chain_block_def] >> metis_tac[]) >>
  `j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
   (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys))` by
    (match_mp_tac (Q.INST [`n` |-> `LENGTH b.bb_instructions`,`p` |-> `p`,`d` |-> `d`,`d'` |-> `d'`,`C` |-> `C`,
       `s` |-> `w`,`t` |-> `v`,`bt` |-> `scfg_chain_block a b a`,`bb` |-> `b`,`a` |-> `a`,`b` |-> `b`,
       `f` |-> `f`,`fuel` |-> `fuel`,`fuel'` |-> `fuel'`] scfg_chain_fragment_index) >> simp[] >> rpt strip_tac >> ONCE_REWRITE_TAC[ADD_COMM] >> irule scfg_chain_right_fetch >> simp[]) >> simp[] >>
  Cases_on `j = 0`
  >- (qpat_x_assum `j = 0` SUBST_ALL_TAC >>
      `b.bb_instructions <> []` by metis_tac[bb_well_formed_def] >>
      `?i. get_instruction b w.vs_inst_idx = SOME i` by simp[venomInstTheory.get_instruction_def] >>
      `get_instruction (scfg_chain_block a b a) v.vs_inst_idx = SOME i` by
        (mp_tac (Q.INST [`j` |-> `0`] scfg_chain_right_fetch) >> simp[] >> metis_tac[]) >>
      `EL 0 xs = ((p,d,i.inst_id),f,i,w)` by
        (qpat_x_assum `xs = _` SUBST1_TAC >>
         mp_tac (Q.INST [`bb` |-> `b`,`s` |-> `w`,`inst` |-> `i`,`ctx` |-> `C`,`fn` |-> `f`] fmp_dyn_trace_block) >> simp[]) >>
      `EL 0 ys = ((p,d',i.inst_id),scfg_chain f a b,i,v)` by
        (qpat_x_assum `ys = _` SUBST1_TAC >>
         mp_tac (Q.INST [`bb` |-> `scfg_chain_block a b a`,`s` |-> `v`,`inst` |-> `i`,`fuel` |-> `fuel'`,
           `ctx` |-> `C`,`fn` |-> `scfg_chain f a b`,`d` |-> `d'`] fmp_dyn_trace_block) >> simp[]) >>
      qpat_assum `EL 0 xs = _` (fn th => PURE_REWRITE_TAC [th,SIMP_RULE (srw_ss()) [] th]) >>
      qpat_assum `EL 0 ys = _` (fn th => PURE_REWRITE_TAC [th,SIMP_RULE (srw_ss()) [] th]) >> simp[] >>
      ` (LAST a.bb_instructions).inst_opcode = JMP` by metis_tac[o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2] >>
      `(LAST a.bb_instructions).inst_outputs = []` by
        (`inst_wf (LAST a.bb_instructions)` by metis_tac[fn_inst_wf_def,lookup_block_member_label,LAST_MEM,bb_well_formed_def] >> pop_assum mp_tac >> simp[inst_wf_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
      qpat_assum `w = _` (SUBST1_TAC o SYM) >>
      qpat_assum `xs = _` (SUBST1_TAC o SYM) >> qpat_assum `ys = _` (SUBST1_TAC o SYM) >>
      qpat_assum `EL 0 xs = _` (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
      qpat_assum `EL 0 ys = _` (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
      match_mp_tac (Q.INST [`a` |-> `a`,`b` |-> `b`,`bb` |-> `scfg_chain_block a b a`] scfg_chain_jump_gap) >>
      simp[block_entry_visit_def,venomExecProofsTheory.no_phis_phi_prefix_length_zero] >> gen_tac >>
      match_mp_tac (BETA_RULE (Q.INST [`l` |-> `a.bb_label`,`bb` |-> `a`] scfg_chain_phi_roots)) >>
      simp[] >> BETA_TAC >> rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
      qexists_tac `P` >> asm_rewrite_tac[]) >>
  `?i s0. EL j xs = ((p,d,i.inst_id),f,i,s0) /\ s0.vs_current_bb = w.vs_current_bb /\
    s0.vs_inst_idx = w.vs_inst_idx + j` by metis_tac[scfg_frame_trace_block_coordinate] >>
  `?k t0. EL j ys = ((p,d',k.inst_id),scfg_chain f a b,k,t0) /\ t0.vs_current_bb = v.vs_current_bb /\
    t0.vs_inst_idx = v.vs_inst_idx + j` by metis_tac[scfg_frame_trace_block_coordinate] >>
  `phi_prefix_length b.bb_instructions = 0` by (irule venomExecProofsTheory.no_phis_phi_prefix_length_zero >> fs[cfgTransformTheory.no_phis_def]) >>
  `LENGTH (FRONT a.bb_instructions) + j <> phi_prefix_length a.bb_instructions` by decide_tac >>
  qpat_assum `w = _` (SUBST1_TAC o SYM) >>
  qpat_assum `xs = _` (SUBST1_TAC o SYM) >> qpat_assum `ys = _` (SUBST1_TAC o SYM) >>
  qpat_assum `EL j xs = _` SUBST1_TAC >> qpat_assum `EL j ys = _` SUBST1_TAC >>
  simp[visit_gap_ok_def,visit_roots_def,block_entry_visit_def]
QED

Triviality scfg_chain_block_visits:
  scfg_visit_normal f /\ wf_function f /\ fn_inst_wf f /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ s.vs_current_bb <> b.bb_label /\
  bt = scfg_chain_block a b bb /\ lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
  s.vs_current_bb = t.vs_current_bb /\ scfg_payload s t /\ ~s.vs_halted /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  t.vs_inst_idx = s.vs_inst_idx /\ phi_prefix_length bt.bb_instructions = s.vs_inst_idx /\
  t.vs_prev_bb = OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) s.vs_prev_bb /\
  (case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb | SOME p => fn_cfg_edge f p s.vs_current_bb) /\
  fuel' <= fuel /\ fuel' <= fuel2 /\
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) bt t) /\
  zs = (if s.vs_current_bb = a.bb_label then
      case exec_block fuel C bb s of
        OK w => xs ++ frame_visits p (trace_block p (SUC d) fuel2 C f b w)
      | _ => xs else xs) ==>
  ?m. m = (\j. if j < (if s.vs_current_bb = a.bb_label then LENGTH (FRONT a.bb_instructions)
                       else LENGTH bb.bb_instructions) - s.vs_inst_idx then j else SUC j) /\
      scfg_visit_map zs ys (K F) m
Proof
  strip_tac >>
  SUBGOAL_THEN (Term `scfg_visit_normal f`) assume_tac
  >- (BETA_TAC >> rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
      qexists_tac `P` >> asm_rewrite_tac[]) >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  qabbrev_tac `cut = (if s.vs_current_bb = a.bb_label then LENGTH (FRONT a.bb_instructions) else LENGTH bb.bb_instructions) - s.vs_inst_idx` >>
  `!j. j < cut /\ j < LENGTH ys ==> j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
    (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys)) /\ visit_gap_ok $= [] (EL j ys) [] (EL j xs)` by
    (gen_tac >> strip_tac >> mp_tac (BETA_RULE (Q.INST [`f` |-> `f`,`a` |-> `a`,`b` |-> `b`, `bb` |-> `bb`,`bt` |-> `bt`,
      `C` |-> `C`,`p` |-> `p`,`d` |-> `d`,`d'` |-> `d'`,`fuel` |-> `fuel`,`fuel'` |-> `fuel'`,
      `s` |-> `s`,`t` |-> `t`,`cut` |-> `cut`,`xs` |-> `xs`,`ys` |-> `ys`] scfg_chain_prefix_map)) >>
     impl_tac >- (simp[Abbr `cut`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  Cases_on `LENGTH ys <= cut`
  >- (SUBGOAL_THEN (Term `scfg_visit_map xs ys (K F) (\j. if j < cut then j else SUC j)`) assume_tac
      >- (qpat_x_assum `xs = _` kall_tac >> qpat_x_assum `ys = _` kall_tac >>
          irule scfg_visit_map_single_skip >> rpt strip_tac >>
          `j < cut` by decide_tac >>
          qpat_x_assum `!j. j < cut /\ _ ==> _` (qspec_then `j` mp_tac) >> simp[] >> strip_tac >> fs[]) >>
      qexists_tac `\j. if j < cut then j else SUC j` >> conj_tac >- REFL_TAC >>
      `?vs. zs = xs ++ vs` by
        (qpat_x_assum `zs = _` SUBST1_TAC >> Cases_on `s.vs_current_bb = a.bb_label` >>
         ASM_SIMP_TAC bool_ss [] >> Cases_on `exec_block fuel C bb s` >> simp_tac (srw_ss()) [] >>
         metis_tac[APPEND_NIL]) >>
      qpat_x_assum `zs = xs ++ _` SUBST1_TAC >>
      match_mp_tac (BETA_RULE scfg_visit_map_source_append) >> first_assum ACCEPT_TAC) >>
  `s.vs_current_bb = a.bb_label` by
    (CCONTR_TAC >> `bb_well_formed bt` by
      (`wf_function (scfg_chain f a b)` by
        (mp_tac (BETA_RULE scfg_visit_chain_normal) >>
         impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> ASM_REWRITE_TAC[]) >>
         simp[scfg_reachuses_inv_def]) >> metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed]) >>
     mp_tac (Q.SPECL [`cut`,`t`] (Q.INST [`bb` |-> `bt`,`f` |-> `scfg_chain f a b`,`fuel` |-> `fuel'`,`d` |-> `d'`] scfg_trace_block_length)) >>
     impl_tac >- (simp[Abbr `cut`,scfg_chain_block_def] >> metis_tac[]) >>
     disch_then (mp_tac o CONJUNCT1) >> qpat_assum `ys = _` (SUBST1_TAC o SYM) >> decide_tac) >>
  `bb = a` by metis_tac[optionTheory.SOME_11] >> qpat_x_assum `bb = a` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`f` |-> `f`,`a` |-> `a`,`b` |-> `b`,`C` |-> `C`,`p` |-> `p`,`d` |-> `d`,`d'` |-> `d'`,
    `fuel` |-> `fuel`,`fuel'` |-> `fuel'`,`s` |-> `s`,`t` |-> `t`,`cut` |-> `cut`] scfg_chain_cross_cut) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
    >- metis_tac[] >- simp_tac bool_ss [Abbr `cut`,ASSUME ``s.vs_current_bb = a.bb_label``] >>
    qpat_assum `bt = _` (SUBST1_TAC o SYM) >> qpat_assum `ys = _` (SUBST1_TAC o SYM) >> decide_tac) >> strip_tac >>
  qabbrev_tac `ws = frame_visits p (trace_block p (SUC d) fuel2 C f b (jump_to b.bb_label u))` >>
  `zs = xs ++ ws` by
    (qpat_assum `zs = _` SUBST1_TAC >> simp_tac (srw_ss()) [Abbr `ws`,ASSUME ``s.vs_current_bb = a.bb_label``,ASSUME ``exec_block fuel C a s = OK (jump_to b.bb_label u)``]) >>
  `LENGTH xs = SUC cut` by (qpat_assum `xs = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `EL cut xs = ((p,d,(LAST a.bb_instructions).inst_id),f,LAST a.bb_instructions,u)` by
    (`cut < LENGTH xs` by decide_tac >> qpat_assum `DROP cut (frame_visits p (trace_block p d fuel C f a s)) = _` (mp_tac o Q.AP_TERM `HD`) >>
      qpat_assum `xs = _` (SUBST1_TAC o SYM) >> qpat_assum `cut < LENGTH xs` (fn th => REWRITE_TAC [MATCH_MP HD_DROP th,HD])) >>
  `!j. j < LENGTH (DROP cut ys) ==> j < LENGTH ws /\ visit_pair_ok $= (EL j (DROP cut ys)) (EL j ws) /\
    (visit_stutter_ok (EL j ws) ==> visit_stutter_ok (EL j (DROP cut ys))) /\
    visit_gap_ok $= [] (EL j (DROP cut ys)) (if j = 0 then [EL cut xs] else []) (EL j ws)` by
    (gen_tac >> strip_tac >> mp_tac (BETA_RULE (Q.INST [`f` |-> `f`,`a` |-> `a`,`b` |-> `b`,`u` |-> `u`,`v` |-> `v`,
       `w` |-> `jump_to b.bb_label u`,`p` |-> `p`,`C` |-> `C`,`d` |-> `SUC d`,`d'` |-> `d'`,`fuel` |-> `fuel2`,
       `fuel'` |-> `fuel'`,`e` |-> `(p,d,(LAST a.bb_instructions).inst_id)`,`xs` |-> `ws`,`ys` |-> `DROP cut ys`] scfg_chain_right_index)) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
        >- (qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC)
        >- metis_tac[] >- REWRITE_TAC[] >- metis_tac[] >- metis_tac[] >- metis_tac[]
        >- simp_tac bool_ss [Abbr `ws`] >> metis_tac[]) >>
      qpat_assum `EL cut xs = _` (SUBST1_TAC o SYM) >> disch_then ACCEPT_TAC) >>
  `(LAST a.bb_instructions).inst_opcode = JMP` by
    metis_tac[can_merge_blocks_def,o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2] >>
  qpat_x_assum `xs = _` kall_tac >> qpat_x_assum `ys = _` kall_tac >>
  qexists_tac `\j. if j < cut then j else SUC j` >> conj_tac >- REFL_TAC >> irule scfg_visit_map_single_skip >>
  qpat_x_assum `Abbrev (ws = _)` kall_tac >> qpat_x_assum `Abbrev (cut = _)` kall_tac >>
  qpat_x_assum `zs = xs ++ ws` SUBST1_TAC >> conj_tac
  >- (gen_tac >> strip_tac >> Cases_on `j < cut`
      >- (`j < LENGTH xs /\ j <> cut` by decide_tac >>
          qpat_x_assum `!j. j < cut /\ _ ==> _` (qspec_then `j` mp_tac) >> simp[EL_APPEND_EQN]) >>
      `SUC j - LENGTH xs = j-cut /\ ~(SUC j < LENGTH xs)` by decide_tac >>
      `cut + (j-cut) = j /\ (j-cut = 0 <=> j = cut) /\ j-cut < LENGTH (DROP cut ys)` by simp[LENGTH_DROP] >>
      qpat_x_assum `!j. j < LENGTH (DROP cut ys) ==> _` (qspec_then `j-cut` mp_tac) >>
      simp[EL_APPEND_EQN,EL_DROP,ADD_COMM] >> decide_tac) >>
  strip_tac >> `cut < LENGTH xs` by decide_tac >> simp[EL_APPEND_EQN,dyn_alloc_site_def]
QED

Triviality scfg_visit_bypass_normal:
  scfg_visit_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  try_bypass f lm a succs = (g,lm',T) ==>
  scfg_visit_normal g /\
  ?b dest. lookup_block b.bb_label f.fn_blocks = SOME b /\
    lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
    phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
    can_bypass_jump f a b /\ do_merge_jump f a b lm = SOME (g,lm') /\
    (LAST a.bb_instructions).inst_opcode <> DJMP /\
    (LAST b.bb_instructions).inst_opcode <> DJMP
Proof
  strip_tac >> drule try_bypass_phi_choice >> strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def,simplify_cfg_fn_ok_phi_safe] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `a.bb_instructions <> []` by
       (strip_tac >> fs[can_bypass_jump_def,cfgTransformTheory.num_succs_def,venomInstTheory.bb_succs_def]) >>
     `is_djmp_block f a.bb_label a` by simp[is_djmp_block_def] >>
     mp_tac scfg_bypass_avoids_djmp >> asm_rewrite_tac[] >> simp[]) >>
  `(LAST b.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >> `LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def,cfgTransformTheory.num_succs_def] >>
     `b.bb_instructions <> []` by (strip_tac >> fs[venomInstTheory.bb_succs_def]) >>
     `is_djmp_block f b.bb_label b` by simp[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs b)` by metis_tac[] >> decide_tac) >>
  `scfg_collapse_inv g` by metis_tac[do_merge_jump_collapse_inv,scfg_collapse_inv_def] >>
  `fn_phi_labels_preds g` by metis_tac[do_merge_jump_phi_labels_preds_o2] >>
  `EVERY o2_label_positions_ok (fn_insts g)` by metis_tac[o2ScfgDjumpBypassShapeTheory.do_merge_jump_o2_label_positions_ok,lookup_block_member_label] >>
  `all_reachable g` by metis_tac[do_merge_jump_all_reachable_jnz,scfg_reachuses_inv_def] >>
  `!i. MEM i (fn_insts g) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (mp_tac (BETA_RULE (Q.INST [`f` |-> `f`,`g` |-> `g`,`a` |-> `a`,
       `b` |-> `b`,`lm` |-> `lm`,`lm'` |-> `lm'`]
       simplifyCfgPhiLabelsTheory.do_merge_jump_phi_distinct_relaxed)) >>
     fs[wf_function_def,fn_inst_wf_def,EVERY_MEM,
        unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >> metis_tac[]) >>
  SUBGOAL_THEN (Term `scfg_table_protection g`) assume_tac
  >- (mp_tac bypass_table_protection >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac
  >- (fs[scfg_collapse_inv_def,unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >>
      qexists_tac `P'` >> simp[] >> rpt strip_tac >> res_tac) >>
  qexistsl_tac [`b`,`dest`] >> simp[]
QED

(* For the root map, the selected operands themselves agree, including
   when two incoming edges have been coalesced. *)
Triviality scfg_bypass_phi_roots:
  scfg_visit_normal f /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  lookup_block l f.fn_blocks = SOME bb /\ l <> b.bb_label /\
  (case prev of NONE => fn_entry_label f = SOME l | SOME p => fn_cfg_edge f p l) ==>
  phis_roots (OPTION_MAP (\p. if p = b.bb_label then a.bb_label else p) prev) (E : (string, num # num) fmap)
    (scfg_bypass_block a b bb).bb_instructions = phis_roots prev E bb.bb_instructions
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def,simplify_cfg_fn_ok_phi_safe] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = l /\ bb_well_formed bb` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `a.bb_label <> b.bb_label /\ LENGTH (bb_succs b) = 1` by
    metis_tac[simplifyCfgDataflowTheory.can_bypass_jump_labels_distinct,can_bypass_jump_def,cfgTransformTheory.num_succs_def] >>
  `bb_succs b = [HD (bb_succs b)]` by (Cases_on `bb_succs b` >> gvs[LENGTH_EQ_NUM_compute]) >>
  qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  `n <= LENGTH bb.bb_instructions` by simp[Abbr `n`,venomExecProofsTheory.phi_prefix_length_le] >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP n bb.bb_instructions)` by
    (qunabbrev_tac `n` >> irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  simp[simplifyCfgBypassClosureTheory.scfg_bypass_block_def] >>
  qspecl_then [`n`,`bb.bb_instructions`] (fn th => ONCE_REWRITE_TAC[GSYM th]) TAKE_DROP >>
  simp[MAP_APPEND,scfg_phi_roots_append,EVERY_MAP] >>
  irule EQ_SYM >> irule scfg_selected_phi_roots >>
  simp[LIST_REL_EL_EQN,EL_MAP,EL_TAKE] >> rpt strip_tac >>
  qabbrev_tac `i = EL n' bb.bb_instructions` >>
  `n' < n /\ n' < LENGTH bb.bb_instructions` by fs[LENGTH_TAKE_EQ,AllCaseEqs()] >>
  `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
    (simp[Abbr `i`,EL_MEM] >> metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi]) >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[]) >>
  simp[scfg_bypass_image_phi,update_phi_bypass_shape] >>
  Cases_on `prev` >> fs[] >>
  Cases_on `l = HD (bb_succs b)` >> fs[]
  >- (`bb = dest` by metis_tac[optionTheory.SOME_11] >>
      `?v. resolve_phi x i.inst_operands = SOME v` by
        (fs[simplify_cfg_fn_ok_def,fn_cfg_edge_def,cfgWfTheory.all_reachable_def] >> metis_tac[]) >>
      irule EQ_SYM >> qpat_assum `resolve_phi x i.inst_operands = SOME v` SUBST1_TAC >>
      irule simplifyCfgBypassPhiTheory.scfg_update_phi_bypass_selected >> simp[] >> conj_tac
      >- (qpat_assum `inst_wf i` mp_tac >> simp_tac (srw_ss()) [inst_wf_def,ASSUME ``i.inst_opcode = PHI``]) >>
      qexists_tac `bb` >> simp[]) >>
  `x <> b.bb_label` by
    (strip_tac >> `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
     mp_tac (Q.INST [`fn` |-> `f`,`target` |-> `HD (bb_succs b)`,`y` |-> `l`] simplifyCfgBypassPathsTheory.scfg_bypass_outgoing) >>
     impl_tac >- (ASM_REWRITE_TAC[] >> Cases_on `bb_succs b` >> fs[LENGTH_EQ_NUM_compute]) >> metis_tac[]) >> simp[]
QED

Theorem scfg_visit_run_fold_pair:
  (!us St m. Q St m us []) /\
  (!n k d d' s t. 2 * SUC n <= k /\ A s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      scfg_visit_map us xs St m /\
      ((frame_visits p (trace_blocks p d' (SUC n) C g t) = xs /\
        Q St m (us ++ vs) xs) \/
       ?k' ds u v.
         2 * n <= k' /\ A u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us) /\
         !ys St2 m2.
           ys = frame_visits p (trace_blocks p (SUC d') n C g v) /\
           scfg_visit_map vs ys St2 m2 /\ Q St2 m2 vs ys ==>
           Q (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
             (\j. if j < LENGTH xs then m j
                  else LENGTH us + m2 (j - LENGTH xs))
             (us ++ vs) (xs ++ ys))) ==>
  !n k d d' s t. 2 * n <= k /\ A s t ==>
    ?St m.
      scfg_visit_map (frame_visits p (trace_blocks p d k C f s))
        (frame_visits p (trace_blocks p d' n C g t)) St m /\
      Q St m (frame_visits p (trace_blocks p d k C f s))
        (frame_visits p (trace_blocks p d' n C g t))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> Induct
  >- (rpt strip_tac >> qexistsl_tac [`K F`,`I`] >>
      simp[trace_blocks_zero,frame_visits_def,dyn_visit_sim_def]) >>
  rpt strip_tac >>
  qpat_assum `!n k d d' s t. _ ==> _` (qspecl_then [`n`,`k`,`d`,`d'`,`s`,`t`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `frame_visits p (trace_blocks p d k C f s) = _` SUBST1_TAC
  >- (qexistsl_tac [`St`,`m`] >> asm_rewrite_tac[] >> irule scfg_visit_map_source_append >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!k d d' s t. _ ==> _` (qspecl_then [`k'`,`ds`,`SUC d'`,`u`,`v`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `vs = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` SUBST1_TAC >>
  rename1 `dyn_visit_sim $= St2 m2 vs _` >>
  qexistsl_tac [`\j. if j < LENGTH xs then St j else St2 (j-LENGTH xs)`,
    `\j. if j < LENGTH xs then m j else LENGTH us + m2 (j-LENGTH xs)`] >>
  conj_tac >- (irule scfg_visit_map_append >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  first_x_assum irule >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem scfg_visit_run_fold:
  (!n k d d' s t. 2 * SUC n <= k /\ A s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      scfg_visit_map us xs St m /\
      (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
       ?k' ds u v.
         2 * n <= k' /\ A u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us))) ==>
  !n k d d' s t. 2 * n <= k /\ A s t ==>
    ?St m. scfg_visit_map (frame_visits p (trace_blocks p d k C f s))
      (frame_visits p (trace_blocks p d' n C g t)) St m
Proof
  disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `\St m us ws. T`] scfg_visit_run_fold_pair)) >>
  simp[]
QED

Theorem scfg_chain_visit_step_geometry:
  scfg_visit_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  2 * SUC n <= k ==>
  ?us xs vs m.
    frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
    scfg_visit_map us xs (K F) m /\
    (xs = [] \/ ?bb bt u0 v0 fuel fuel2.
      lookup_block u0.vs_current_bb f.fn_blocks = SOME bb /\
      lookup_block v0.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
      bt = scfg_chain_block a b bb /\ u0.vs_current_bb <> b.bb_label /\
      u0.vs_current_bb = v0.vs_current_bb /\ scfg_payload u0 v0 /\ ~u0.vs_halted /\
      u0.vs_inst_idx = phi_prefix_length bb.bb_instructions /\ v0.vs_inst_idx = u0.vs_inst_idx /\
      n <= fuel /\ n <= fuel2 /\
      xs = frame_visits p (trace_block p (SUC d') n C (scfg_chain f a b) bt v0) /\
      us = (if u0.vs_current_bb = a.bb_label then
        case exec_block fuel C bb u0 of
          OK w => frame_visits p (trace_block p (SUC d) fuel C f bb u0) ++
                  frame_visits p (trace_block p (SUC (SUC d)) fuel2 C f b w)
        | _ => frame_visits p (trace_block p (SUC d) fuel C f bb u0)
        else frame_visits p (trace_block p (SUC d) fuel C f bb u0)) /\
      m = (\j. if j < (if u0.vs_current_bb = a.bb_label then LENGTH (FRONT a.bb_instructions)
                       else LENGTH bb.bb_instructions) - u0.vs_inst_idx then j else SUC j)) /\
    (frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) = xs \/
     ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
       scfg_chain_exit a b u v /\ vs = frame_visits p (trace_blocks p ds k' C f u) /\
       frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) =
         xs ++ frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v) /\
       xs <> [] /\
       EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
         (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
         (DROP (SUC (m (LENGTH xs - 1))) us) /\
       m (LENGTH xs - 1) = LENGTH us - 1 /\
       ?hs ds0 bs st fuel bt v0.
         us = hs ++ frame_visits p (trace_block p ds0 fuel C f bs st) /\
         exec_block fuel C bs st = OK u /\
         xs = frame_visits p (trace_block p (SUC d') n C (scfg_chain f a b) bt v0) /\
         exec_block n C bt v0 = OK v)
Proof
  strip_tac >> Cases_on `k` >> fs[] >> Cases_on `n'` >> fs[] >>
  rename1 `2 * SUC n <= SUC (SUC q)` >>
  `n <= q /\ 2 * n <= q` by decide_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def,simplify_cfg_fn_ok_phi_safe] >>
  `a.bb_label <> b.bb_label /\ no_phis b` by metis_tac[can_merge_blocks_distinct,can_merge_blocks_def] >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ bb_well_formed b` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `b.bb_instructions <> [] /\ phi_prefix_length b.bb_instructions = 0` by
    metis_tac[bb_well_formed_def,venomExecProofsTheory.no_phis_phi_prefix_length_zero,cfgTransformTheory.no_phis_def] >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_current_bb <> b.bb_label` by fs[scfg_chain_exit_def] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (`lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = NONE` by
        (qpat_assum `s.vs_current_bb = t.vs_current_bb` (SUBST1_TAC o SYM) >> simp[scfg_djmp_chain_lookup]) >>
      qexistsl_tac [`[]`,`[]`,`[]`,`I`] >>
      simp[Once trace_defs,frame_visits_def,dyn_visit_sim_def] >>
      simp[Once trace_defs,frame_visits_def]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  `MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\ bb_well_formed bb` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  qabbrev_tac `bt = scfg_chain_block a b bb` >>
  `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt` by
    (qpat_assum `s.vs_current_bb = t.vs_current_bb` (SUBST1_TAC o SYM) >> simp[Abbr `bt`,scfg_djmp_chain_lookup]) >>
  `case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
      | SOME l0 => fn_cfg_edge f l0 s.vs_current_bb` by
    (drule_all scfg_bprefix_incoming >> strip_tac >- gvs[fn_entry_state_def] >> simp[] >>
     metis_tac[]) >>
  `!i l. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
      MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label` by
    (fs[fn_phi_labels_preds_def] >> metis_tac[]) >>
  drule_all scfg_djmp_chain_eval_phis >>
  disch_then (qspec_then `0` strip_assume_tac) >>
  `t = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\l0. if l0 = b.bb_label then a.bb_label else l0) s.vs_prev_bb) 0 s` by
    metis_tac[scfg_chain_exit_ctrl] >>
  qpat_assum `t = scfg_ctrl _ _ 0 s` (fn eq =>
    qpat_x_assum `eval_phis (scfg_ctrl _ _ 0 s) _ = _` (assume_tac o REWRITE_RULE [GSYM eq])) >>
  qpat_assum `Abbrev (bt = _)` (fn th =>
    let val eq = GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th) in
      qpat_x_assum `phi_prefix_length (scfg_chain_block _ _ _).bb_instructions = _`
        (assume_tac o REWRITE_RULE [eq]) >>
      qpat_x_assum `eval_phis t _ = _` (assume_tac o REWRITE_RULE [eq])
    end) >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >~ [`eval_phis s bb.bb_instructions = Error e`]
  >- (`eval_phis t bt.bb_instructions = Error e` by
        (qpat_assum `eval_phis t _ = _` SUBST1_TAC >> simp_tac (srw_ss()) [ASSUME ``eval_phis s bb.bb_instructions = Error e``,exec_result_map_def]) >>
      qexistsl_tac [`[]`,`[]`,`[]`,`I`] >>
      simp_tac (srw_ss()) [dyn_visit_sim_def] >> conj_tac >>
      pure_once_rewrite_tac[cj 3 trace_defs] >>
      simp_tac (srw_ss()) [frame_visits_def,ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``,
       ASSUME ``lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt``,
       ASSUME ``eval_phis s bb.bb_instructions = Error e``,ASSUME ``eval_phis t bt.bb_instructions = Error e``]) >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  qabbrev_tac `u0 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v0 = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\l0. if l0 = b.bb_label then a.bb_label else l0) s.vs_prev_bb)
    (phi_prefix_length bb.bb_instructions) sp` >>
  `scfg_payload u0 v0 /\ ~u0.vs_halted /\ u0.vs_current_bb = s.vs_current_bb /\
   v0.vs_current_bb = t.vs_current_bb /\ u0.vs_prev_bb = s.vs_prev_bb /\
   v0.vs_prev_bb = t.vs_prev_bb /\ u0.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
   v0.vs_inst_idx = u0.vs_inst_idx` by
    (qpat_assum `t = scfg_ctrl _ _ _ _` SUBST1_TAC >>
     simp_tac (srw_ss()) [Abbr `v0`,Abbr `u0`,scfg_ctrl_def,scfg_payload_def] >>
     drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [ASSUME ``~s.vs_halted``]) >>
  `run_block (SUC q) C bb s = exec_block (SUC q) C bb u0 /\
   run_block n C bt t = exec_block n C bt v0` by
    (qpat_assum `eval_phis t _ = _` (fn th => simp_tac (srw_ss()) [run_block_def,exec_result_map_def,th,
      ASSUME ``eval_phis s bb.bb_instructions = OK sp``, Abbr `v0`,Abbr `u0`,scfg_ctrl_def,
      ASSUME ``phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions``])) >>
  qabbrev_tac `ys = frame_visits p (trace_block p (SUC d') n C (scfg_chain f a b) bt v0)` >>
  qabbrev_tac `xs = frame_visits p (trace_block p (SUC d) (SUC q) C f bb u0)` >>
  qabbrev_tac `zs = if s.vs_current_bb = a.bb_label then
      case exec_block (SUC q) C bb u0 of OK w =>
        xs ++ frame_visits p (trace_block p (SUC (SUC d)) q C f b w) | _ => xs else xs` >>
  `v0.vs_prev_bb = OPTION_MAP (\l0. if l0 = b.bb_label then a.bb_label else l0) u0.vs_prev_bb` by
    (qpat_assum `t = scfg_ctrl _ _ _ _` (fn th =>
      simp_tac (srw_ss()) [Abbr `v0`,scfg_ctrl_def,ASSUME ``u0.vs_prev_bb = s.vs_prev_bb``])) >>
  mp_tac (BETA_RULE (Q.INST [`s` |-> `u0`,`t` |-> `v0`,`fuel` |-> `SUC q`,`fuel2` |-> `q`,
    `fuel'` |-> `n`,`d` |-> `SUC d`,`d'` |-> `SUC d'`] scfg_chain_block_visits)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
    >- (qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
    simp_tac (srw_ss()) [Abbr `xs`,Abbr `ys`,Abbr `zs`,
      ASSUME ``u0.vs_current_bb = s.vs_current_bb``,ASSUME ``v0.vs_current_bb = t.vs_current_bb``,
      ASSUME ``u0.vs_prev_bb = s.vs_prev_bb``,GSYM (ASSUME ``s.vs_current_bb = t.vs_current_bb``),
      ASSUME ``s.vs_current_bb <> b.bb_label``,ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``,
      ASSUME ``phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions``,
      ASSUME ``u0.vs_inst_idx = phi_prefix_length bb.bb_instructions``,ASSUME ``n <= q``] >>
    TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    TRY (simp_tac (srw_ss()) [Abbr `bt`] >> NO_TAC)
    >~ [`lookup_block s.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt`]
    >- (qpat_assum `s.vs_current_bb = t.vs_current_bb` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
    decide_tac) >> strip_tac >>
  `?rest. frame_visits p (trace_blocks p d (SUC (SUC q)) C f s) = zs ++ rest /\
    (!w. s.vs_current_bb <> a.bb_label /\ exec_block (SUC q) C bb u0 = OK w ==>
      rest = frame_visits p (trace_blocks p (SUC d) (SUC q) C f w)) /\
    (!w u. s.vs_current_bb = a.bb_label /\ exec_block (SUC q) C bb u0 = OK w /\
       exec_block q C b w = OK u ==>
      rest = frame_visits p (trace_blocks p (SUC (SUC d)) q C f u))` by
    (mp_tac (Q.INST [`t` |-> `u0`,`u` |-> `sp`,`n` |-> `SUC q`,`ctx` |-> `C`,`fn` |-> `f`]
      fmp_dyn_trace_blocks_entered) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp_tac (srw_ss()) [Abbr `u0`]) >>
     qpat_assum `Abbrev (xs = _)` (fn th =>
       disch_then (SUBST1_TAC o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
     Cases_on `exec_block (SUC q) C bb u0` >> simp_tac (srw_ss()) [Abbr `zs`] >>
     qpat_assum `exec_block (SUC q) C bb u0 = _` (fn th => simp_tac (srw_ss()) [th]) >>
     rename1 `exec_block (SUC q) C bb u0 = OK w` >>
     `~w.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
     simp_tac (srw_ss()) [ASSUME ``~w.vs_halted``] >>
     Cases_on `s.vs_current_bb <> a.bb_label`
     >- (qpat_assum `s.vs_current_bb <> a.bb_label` (fn th => simp_tac (srw_ss()) [th]) >>
         qexists_tac `frame_visits p (trace_blocks p (SUC d) (SUC q) C f w)` >> simp_tac (srw_ss()) []) >>
     `s.vs_current_bb = a.bb_label` by metis_tac[] >>
     qpat_assum `s.vs_current_bb = a.bb_label` (fn th => simp_tac (srw_ss()) [th]) >>
     `bb = a` by
       (qpat_assum `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` mp_tac >>
        simp_tac (srw_ss()) [ASSUME ``s.vs_current_bb = a.bb_label``,
          ASSUME ``lookup_block a.bb_label f.fn_blocks = SOME a``] >> simp_tac (srw_ss()) [EQ_SYM_EQ]) >>
     `w.vs_current_bb = b.bb_label` by
       (mp_tac (Q.INST [`n` |-> `SUC q`,`u` |-> `w`] chain_run_a_next) >>
        impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
          qpat_assum `bb = a` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) []) >>
     `w.vs_inst_idx = 0` by metis_tac[venomExecPropsTheory.run_block_OK_inst_idx_0] >>
     `eval_phis w b.bb_instructions = OK w` by
       (irule venomExecProofsTheory.eval_phis_no_phis >>
        qpat_assum `no_phis b` (ACCEPT_TAC o REWRITE_RULE [cfgTransformTheory.no_phis_def])) >>
     mp_tac (Q.INST [`s` |-> `w`,`bb` |-> `b`,`u` |-> `w`,`t` |-> `w`,`n` |-> `q`,
        `d` |-> `SUC d`,`fn` |-> `f`,`ctx` |-> `C`] fmp_dyn_trace_blocks_entered) >>
     impl_tac >- (simp_tac (srw_ss()) [ASSUME ``w.vs_current_bb = b.bb_label``,ASSUME ``w.vs_inst_idx = 0``,
       ASSUME ``phi_prefix_length b.bb_instructions = 0``] >> conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then SUBST1_TAC >>
     Cases_on `exec_block q C b w` >> simp_tac (srw_ss()) [] >>
     metis_tac[venomExecProofsTheory.exec_block_OK_not_halted]) >>
  `frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) =
    ys ++ (case exec_block n C bt v0 of OK v =>
      if v.vs_halted then [] else frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v)
    | _ => [])` by
    (mp_tac (Q.INST [`s` |-> `t`,`bb` |-> `bt`,`u` |-> `scfg_ctrl s.vs_current_bb
        (OPTION_MAP (\l0. if l0 = b.bb_label then a.bb_label else l0) s.vs_prev_bb) 0 sp`,
      `t` |-> `v0`,`fn` |-> `scfg_chain f a b`,`d` |-> `d'`,`ctx` |-> `C`] fmp_dyn_trace_blocks_entered) >>
     impl_tac >- (qpat_assum `eval_phis t _ = _` (fn th =>
        simp_tac (srw_ss()) [th,ASSUME ``eval_phis s bb.bb_instructions = OK sp``,
          ASSUME ``phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions``,
          exec_result_map_def,Abbr `v0`,scfg_ctrl_def]) >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [Abbr `ys`]) >>
  qexistsl_tac [`zs`,`ys`,`rest`,`m`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (RULE_ASSUM_TAC (SIMP_RULE bool_ss [combinTheory.K_THM]) >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [] >> conj_tac
  >- (disj2_tac >> qexistsl_tac [`bb`,`u0`,`v0`,`SUC q`,`q`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      simp_tac (srw_ss()) [Abbr `xs`,Abbr `ys`,Abbr `zs`,Abbr `bt`,
        ASSUME ``u0.vs_current_bb = s.vs_current_bb``,ASSUME ``v0.vs_current_bb = t.vs_current_bb``,
        GSYM (ASSUME ``s.vs_current_bb = t.vs_current_bb``)] >>
      TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      TRY (qpat_assum `s.vs_current_bb = t.vs_current_bb` SUBST1_TAC >>
        first_assum ACCEPT_TAC >> NO_TAC) >> decide_tac) >>
  qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) = _` SUBST1_TAC >>
  Cases_on `exec_block n C bt v0` >> simp_tac (srw_ss()) [] >>
  rename1 `exec_block n C bt v0 = OK v` >>
  `~v.vs_halted` by metis_tac[venomExecPropsTheory.run_block_OK_not_halted] >>
  simp_tac (srw_ss()) [ASSUME ``~v.vs_halted``] >>
  SUBGOAL_THEN (Term `?r. (run_block n C bb s = r /\ (bb.bb_label <> a.bb_label \/ (!u. r <> OK u))) \/
    (?w. bb.bb_label = a.bb_label /\ run_block n C bb s = OK w /\ ~w.vs_halted /\
      w.vs_current_bb = b.bb_label /\ run_block n C b w = r)`) (qx_choose_then `r` assume_tac)
  >-
    (match_mp_tac (Q.INST [`f` |-> `f`] chain_block_source_exists) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`N` |-> `n`] chain_block_match) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qpat_assum `fn_phi_labels_preds f` (ACCEPT_TAC o REWRITE_RULE [fn_phi_labels_preds_def])) >>
  strip_tac >>
  rename1 `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt1` >>
  `bt1 = bt` by
    (qpat_assum `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt` mp_tac >>
     qpat_assum `lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt1`
       (fn th => simp_tac (srw_ss()) [th])) >>
  qpat_x_assum `bt1 = bt` SUBST_ALL_TAC >>
  rename1 `scfg_result r res` >>
  `res = OK v` by
    (qpat_assum `run_block n C bt t = res` mp_tac >>
     simp_tac (srw_ss()) [ASSUME ``run_block n C bt t = OK v``]) >>
  `?u. r = OK u /\ scfg_chain_exit a b u v` by
    (qpat_assum `scfg_result r res` mp_tac >> qpat_assum `res = OK v` SUBST1_TAC >>
     Cases_on `r` >> simp_tac (srw_ss()) [scfg_result_def] >> metis_tac[]) >>
  `scfg_bprefix C f s0 u` by
    (irule scfg_bprefix_trans >> qexists_tac `s` >> conj_tac >- first_assum ACCEPT_TAC >>
     irule chain_block_source_prefix >> qexistsl_tac [`a`,`b`,`bb`,`n`] >>
     qpat_assum `r = OK u` (SUBST1_TAC o SYM) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `~u.vs_halted` by
    (qpat_assum `scfg_chain_exit a b u v` mp_tac >>
     simp_tac (srw_ss()) [scfg_chain_exit_def,scfg_payload_def] >> strip_tac >>
     qpat_assum `~v.vs_halted` mp_tac >> qpat_assum `v = scfg_ctrl _ _ _ u` SUBST1_TAC >>
     simp_tac (srw_ss()) [scfg_ctrl_def]) >>
  `bb_well_formed bt` by
    (`wf_function (scfg_chain f a b)` by
      (mp_tac (BETA_RULE scfg_visit_chain_normal) >>
       impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) [scfg_reachuses_inv_def]) >>
     metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed]) >>
  `LENGTH ys = LENGTH bt.bb_instructions - v0.vs_inst_idx` by
    (mp_tac (Q.SPECL [`LENGTH bt.bb_instructions - v0.vs_inst_idx`,`v0`]
      (Q.INST [`bb` |-> `bt`,`f` |-> `scfg_chain f a b`,`fuel` |-> `n`,`d` |-> `SUC d'`] scfg_trace_block_length)) >>
     impl_tac >- (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `v` mp_tac o CONJUNCT2) >>
     simp_tac (srw_ss()) [Abbr `ys`,ASSUME ``exec_block n C bt v0 = OK v``]) >>
  `ys <> []` by
    (`phi_prefix_length bt.bb_instructions < LENGTH bt.bb_instructions` by
       metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
     `v0.vs_inst_idx = phi_prefix_length bt.bb_instructions` by metis_tac[] >>
     strip_tac >> qpat_x_assum `LENGTH ys = _` mp_tac >>
     qpat_assum `ys = []` SUBST1_TAC >> simp_tac (srw_ss()) [ASSUME ``v0.vs_inst_idx = phi_prefix_length bt.bb_instructions``] >>
     decide_tac) >>
  disj2_tac >>
  qpat_x_assum `(run_block n C bb s = r /\ _) \/ _`
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN assume_tac) strip_assume_tac)
  >- (
    `run_block (SUC q) C bb s = OK u` by
      (irule venomExecPropsTheory.run_block_fuel_mono_OK >> qexists_tac `n` >>
       rpt conj_tac >> TRY decide_tac >> metis_tac[]) >>
    `exec_block (SUC q) C bb u0 = OK u` by metis_tac[] >>
    `s.vs_current_bb <> a.bb_label /\ bb.bb_label <> a.bb_label` by metis_tac[] >>
    qexistsl_tac [`SUC q`,`SUC d`,`u`,`v`] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> TRY (REFL_TAC >> NO_TAC)
    >- decide_tac
    >- (qpat_x_assum `!w. s.vs_current_bb <> a.bb_label /\ _ ==> _`
          (qspec_then `u` mp_tac) >> simp_tac (srw_ss()) [ASSUME ``s.vs_current_bb <> a.bb_label``,
            ASSUME ``exec_block (SUC q) C bb u0 = OK u``]) >>
    `LENGTH xs = LENGTH bb.bb_instructions - u0.vs_inst_idx` by
      (mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - u0.vs_inst_idx`,`u0`]
        (Q.INST [`fuel` |-> `SUC q`,`d` |-> `SUC d`] scfg_trace_block_length)) >>
       impl_tac >- (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
       disch_then (qspec_then `u` mp_tac o CONJUNCT2) >>
       simp_tac (srw_ss()) [Abbr `xs`,ASSUME ``exec_block (SUC q) C bb u0 = OK u``]) >>
    `LENGTH ys = LENGTH xs` by
      (qpat_assum `LENGTH ys = _` SUBST1_TAC >> qpat_assum `LENGTH xs = _` SUBST1_TAC >>
       simp_tac (srw_ss()) [Abbr `bt`,scfg_chain_block_def,ASSUME ``bb.bb_label <> a.bb_label``,
         ASSUME ``v0.vs_inst_idx = u0.vs_inst_idx``]) >>
    qpat_assum `m = _` SUBST1_TAC >>
    simp_tac (srw_ss()) [Abbr `zs`,ASSUME ``s.vs_current_bb <> a.bb_label``,
      ASSUME ``u0.vs_current_bb = s.vs_current_bb``] >>
    qpat_assum `LENGTH ys = LENGTH xs` (fn th => simp_tac (srw_ss()) [th]) >>
    `0 < LENGTH xs` by (Cases_on `xs:list_visit list` >> fs[]) >>
    `LENGTH xs - 1 < LENGTH bb.bb_instructions - u0.vs_inst_idx` by decide_tac >>
    simp[ASSUME ``LENGTH (xs:list_visit list) - 1 < LENGTH bb.bb_instructions - u0.vs_inst_idx``,
      DROP_LENGTH_TOO_LONG] >> TRY (decide_tac >> NO_TAC) >>
    qexistsl_tac [`[]`,`SUC d`,`bb`,`u0`,`SUC q`,`bt`,`v0`] >>
    simp_tac (srw_ss()) [Abbr `xs`,Abbr `ys`] >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `run_block (SUC q) C bb s = OK w /\ run_block q C b w = OK u` by
    (conj_tac >> irule venomExecPropsTheory.run_block_fuel_mono_OK >>
     qexists_tac `n` >> rpt conj_tac >> TRY decide_tac >> metis_tac[]) >>
  `exec_block (SUC q) C bb u0 = OK w` by metis_tac[] >>
  `w.vs_inst_idx = 0` by metis_tac[venomExecPropsTheory.run_block_OK_inst_idx_0] >>
  `eval_phis w b.bb_instructions = OK w` by
    (irule venomExecProofsTheory.eval_phis_no_phis >>
     qpat_assum `no_phis b` (ACCEPT_TAC o REWRITE_RULE [cfgTransformTheory.no_phis_def])) >>
  `exec_block q C b w = OK u` by
    (qpat_assum `run_block q C b w = OK u` mp_tac >>
     simp_tac (srw_ss()) [run_block_def,ASSUME ``eval_phis w b.bb_instructions = OK w``,
       ASSUME ``phi_prefix_length b.bb_instructions = 0``,ASSUME ``w.vs_inst_idx = 0``]) >>
  `s.vs_current_bb = a.bb_label` by metis_tac[] >>
  qexistsl_tac [`q`,`SUC (SUC d)`,`u`,`v`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> TRY (REFL_TAC >> NO_TAC)
  >- (qpat_assum `!w u. s.vs_current_bb = a.bb_label /\ _ ==> _`
        (qspecl_then [`w`,`u`] mp_tac) >>
      simp_tac (srw_ss()) [ASSUME ``s.vs_current_bb = a.bb_label``,
        ASSUME ``exec_block (SUC q) C bb u0 = OK w``,ASSUME ``exec_block q C b w = OK u``]) >>
  `LENGTH xs = LENGTH bb.bb_instructions - u0.vs_inst_idx` by
    (mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - u0.vs_inst_idx`,`u0`]
      (Q.INST [`fuel` |-> `SUC q`,`d` |-> `SUC d`] scfg_trace_block_length)) >>
     impl_tac >- (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `w` mp_tac o CONJUNCT2) >>
     simp_tac (srw_ss()) [Abbr `xs`,ASSUME ``exec_block (SUC q) C bb u0 = OK w``]) >>
  `LENGTH (frame_visits p (trace_block p (SUC (SUC d)) q C f b w)) = LENGTH b.bb_instructions` by
    (mp_tac (Q.SPECL [`LENGTH b.bb_instructions - w.vs_inst_idx`,`w`]
      (Q.INST [`bb` |-> `b`,`fuel` |-> `q`,`d` |-> `SUC (SUC d)`] scfg_trace_block_length)) >>
     impl_tac >- (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `u` mp_tac o CONJUNCT2) >>
     simp_tac (srw_ss()) [ASSUME ``w.vs_inst_idx = 0``,ASSUME ``exec_block q C b w = OK u``]) >>
  `LENGTH zs = LENGTH xs + LENGTH b.bb_instructions` by
    (simp_tac (srw_ss()) [Abbr `zs`,ASSUME ``s.vs_current_bb = a.bb_label``,
       ASSUME ``exec_block (SUC q) C bb u0 = OK w``] >> first_assum ACCEPT_TAC) >>
  `bb = a` by
    (qpat_assum `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` mp_tac >>
     simp_tac (srw_ss()) [ASSUME ``s.vs_current_bb = a.bb_label``,
       ASSUME ``lookup_block a.bb_label f.fn_blocks = SOME a``,EQ_SYM_EQ]) >>
  `a.bb_instructions <> [] /\ u0.vs_inst_idx < LENGTH a.bb_instructions` by
    (qpat_assum `bb = a` (SUBST1_TAC o SYM) >>
     metis_tac[bb_well_formed_def,venomExecProofsTheory.phi_prefix_length_lt_wf]) >>
  `LENGTH ys = LENGTH (FRONT a.bb_instructions) + LENGTH b.bb_instructions - u0.vs_inst_idx` by
    (qpat_assum `LENGTH ys = _` SUBST1_TAC >>
     simp_tac (srw_ss()) [Abbr `bt`,scfg_chain_block_def,ASSUME ``bb.bb_label = a.bb_label``,
       ASSUME ``v0.vs_inst_idx = u0.vs_inst_idx``]) >>
  `LENGTH (FRONT a.bb_instructions) = LENGTH a.bb_instructions - 1` by
    simp[ASSUME ``a.bb_instructions <> []``,LENGTH_FRONT] >>
  `0 < LENGTH b.bb_instructions` by
    simp[LENGTH_NON_NIL, ASSUME ``b.bb_instructions <> []``] >>
  qpat_assum `m = _` SUBST1_TAC >>
  simp_tac (srw_ss()) [ASSUME ``u0.vs_current_bb = s.vs_current_bb``,ASSUME ``s.vs_current_bb = a.bb_label``] >>
  `LENGTH xs = LENGTH a.bb_instructions - u0.vs_inst_idx` by
    (qpat_assum `bb = a` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `0 < LENGTH ys` by simp[LENGTH_NON_NIL,ASSUME ``ys:list_visit list <> []``] >>
  `LENGTH zs = SUC (LENGTH ys)` by decide_tac
  >- (IF_CASES_TAC
      >- decide_tac >>
      `LENGTH zs <= SUC (SUC (LENGTH ys - 1))` by decide_tac >>
      qpat_assum `LENGTH zs <= SUC (SUC (LENGTH ys - 1))` (fn th =>
        simp_tac bool_ss [MATCH_MP (SPEC_ALL DROP_LENGTH_TOO_LONG) th,EVERY_DEF]))
  >- (IF_CASES_TAC
      >- (qpat_assum `LENGTH ys =
             LENGTH (FRONT a.bb_instructions) + LENGTH b.bb_instructions -
             u0.vs_inst_idx` mp_tac >>
          qpat_assum `0 < LENGTH b.bb_instructions` mp_tac >>
          qpat_assum `LENGTH ys < 1 + _ /\ 0 < _` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >>
          decide_tac) >>
      qpat_assum `LENGTH zs = SUC (LENGTH ys)` mp_tac >>
      qpat_assum `0 < LENGTH ys` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      decide_tac) >>
  qexistsl_tac [`xs`,`SUC (SUC d)`,`b`,`w`,`q`,`bt`,`v0`] >>
  simp_tac (srw_ss()) [Abbr `zs`,Abbr `ys`,ASSUME ``s.vs_current_bb = a.bb_label``,
    ASSUME ``exec_block (SUC q) C bb u0 = OK w``] >>
  qpat_assum `exec_block q C b w = OK u` (fn src =>
    qpat_assum `exec_block n C bt v0 = OK v` (fn dst =>
      PURE_REWRITE_TAC [src,dst])) >> conj_tac >> REFL_TAC
QED

Triviality scfg_chain_visit_step:
  scfg_visit_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  2 * SUC n <= k ==>
  ?us xs vs St m.
    frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
    scfg_visit_map us xs St m /\
    (frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) = xs \/
     ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
       scfg_chain_exit a b u v /\ vs = frame_visits p (trace_blocks p ds k' C f u) /\
       frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) =
         xs ++ frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v) /\
       xs <> [] /\ ~St (LENGTH xs - 1) /\
       EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
         (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
         (DROP (SUC (m (LENGTH xs - 1))) us))
Proof
  strip_tac >> mp_tac (BETA_RULE scfg_chain_visit_step_geometry) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> qexistsl_tac [`us`,`xs`,`vs`,`K F`,`m`] >>
  BETA_TAC >> simp_tac bool_ss [combinTheory.K_THM] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [combinTheory.K_THM]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (disj1_tac >> first_assum ACCEPT_TAC >> NO_TAC) >>
  disj2_tac >> qexistsl_tac [`k'`,`ds`,`u`,`v`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED


(* scfg_visit_relation with a clause P on the two functions and a clause Q,
   relative to the source function, on the visit map. *)
Overload scfg_visit_relation_with[local] = Term `\P Q f g.
  fn_entry_label g = fn_entry_label f /\ P f g /\
  !C s n. fn_entry_state f s ==> ?k St m.
    scfg_visit_map (frame_visits [] (trace_function k C f s))
      (frame_visits [] (trace_function n C g s)) St m /\
    Q f St m (frame_visits [] (trace_function k C f s))
      (frame_visits [] (trace_function n C g s))`

(* Wide form of scfg_visit_chain_clause.  The step
   hypothesis is scfg_chain_visit_step with Q, in the two arms
   scfg_visit_run_fold_pair reads.  It stands above scfg_chain_visit_relation
   because that text is its instance too, at g for f by reflexivity. *)
Theorem scfg_visit_chain_clause_rel:
  (!f us St m. Q f St m us []) /\
  (!f g h. scfg_visit_relation_with P Q f g /\ scfg_visit_relation_with P Q g h ==>
     scfg_visit_relation_with P Q f h) /\
  (!f a b. lookup_block a.bb_label f.fn_blocks = SOME a /\
     lookup_block b.bb_label f.fn_blocks = SOME b ==> P f (scfg_chain f a b)) /\
  (!f a b C s0 s t n k p d d'.
     scfg_visit_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
     lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
     (LAST a.bb_instructions).inst_opcode <> DJMP /\ fn_entry_state f s0 /\
     scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
     2 * SUC n <= k ==>
     ?us xs vs St m.
       frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
       scfg_visit_map us xs St m /\
       ((frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) = xs /\
         Q f St m (us ++ vs) xs) \/
        ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
          scfg_chain_exit a b u v /\ vs = frame_visits p (trace_blocks p ds k' C f u) /\
          frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) =
            xs ++ frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v) /\
          xs <> [] /\ ~St (LENGTH xs - 1) /\
          EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
            (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
            (DROP (SUC (m (LENGTH xs - 1))) us) /\
          !ys St2 m2.
            ys = frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v) /\
            scfg_visit_map vs ys St2 m2 /\ Q f St2 m2 vs ys ==>
            Q f
              (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
              (\j. if j < LENGTH xs then m j
                   else LENGTH us + m2 (j - LENGTH xs))
              (us ++ vs) (xs ++ ys))) ==>
  scfg_visit_normal g /\ scfg_visit_relation_with P Q f g /\
  lookup_block a.bb_label g.fn_blocks = SOME a /\
  lookup_block b.bb_label g.fn_blocks = SOME b /\ can_merge_blocks g a b ==>
  scfg_visit_normal (scfg_chain g a b) /\
  scfg_visit_relation_with P Q f (scfg_chain g a b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`f` |-> `g`] scfg_visit_chain_normal) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!f g h. _` (qspecl_then [`f`,`g`,`scfg_chain g a b`] match_mp_tac) >>
  conj_tac >- (BETA_TAC >> asm_rewrite_tac[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `first_block_no_preds g` by
    fs[scfg_reachuses_inv_def] >>
  `fn_entry_label g <> SOME b.bb_label` by metis_tac[simplifyCfgMergeStaticTheory.scfg_merge_not_entry] >>
  `fn_entry_label (scfg_chain g a b) = fn_entry_label g` by
    metis_tac[scfg_chain_def,simplifyCfgMergeStaticTheory.scfg_chain_entry] >>
  BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- metis_tac[] >> rpt strip_tac >>
  mp_tac ((Q.INST [`f` |-> `g`,`g` |-> `scfg_chain g a b`,`p` |-> `[]`,
    `A` |-> `\u v. scfg_bprefix C g s u /\ ~u.vs_halted /\ scfg_chain_exit a b u v`]
    (Q.GEN `Q` scfg_visit_run_fold_pair)) |> Q.SPEC `Q (g:ir_function)` |> BETA_RULE) >>
  impl_tac >-
    (conj_tac >- (rpt gen_tac >> first_x_assum MATCH_ACCEPT_TAC) >> map_every qx_gen_tac [`n1`,`k`,`d`,`d'`,`cur`,`t`] >> strip_tac >>
     qpat_assum `!f a b C s0 s t n k p d e. _` (qspecl_then
       [`g`,`a`,`b`,`C`,`s`,`cur`,`t`,`n1`,`k`,`[]:(num # num) list`,`d`,`d'`] mp_tac) >>
     impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[CONJ_ASSOC]) >>
  disch_then (qspecl_then [`n`,`2*n`,`0`,`0`,`s`,`s`] mp_tac) >>
  impl_tac >- (simp[scfg_bprefix_rules,scfg_chain_exit_def,scfg_payload_def,scfg_ctrl_def] >>
     fs[fn_entry_state_def]) >>
  strip_tac >> qexistsl_tac [`2*n`,`St`,`m`] >>
  `s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[fn_entry_state_def,venomStateTheory.venom_state_component_equality] >>
  `fn_entry_label g = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  `fn_entry_label (scfg_chain g a b) = SOME s.vs_current_bb` by metis_tac[] >>
  qpat_assum `fn_entry_label g = SOME s.vs_current_bb` (fn th =>
    qpat_assum `fn_entry_label (scfg_chain g a b) = SOME s.vs_current_bb` (fn th2 =>
      qpat_assum `s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s`
        (fn th3 => simp_tac (srw_ss()) [trace_function_def,th,th2,th3]))) >>
  BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality scfg_chain_visit_relation:
  scfg_visit_normal g /\ lookup_block a.bb_label g.fn_blocks = SOME a /\
  lookup_block b.bb_label g.fn_blocks = SOME b /\ can_merge_blocks g a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP ==>
  scfg_visit_relation g (scfg_chain g a b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> mp_tac (PURE_REWRITE_RULE [AND_CLAUSES,FORALL_SIMP,IMP_CLAUSES] (BETA_RULE (Q.INST
    [`f` |-> `g`,`P` |-> `\f g. T`,`Q` |-> `\f St m us ws. T`] scfg_visit_chain_clause_rel))) >>
  impl_tac >- (conj_tac >- MATCH_ACCEPT_TAC (BETA_RULE scfg_visit_relation_trans) >>
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (BETA_RULE scfg_chain_visit_step))) >>
  impl_tac >- (conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> conj_tac >- MATCH_ACCEPT_TAC (BETA_RULE scfg_visit_relation_refl) >> asm_rewrite_tac[]) >> simp[]
QED

Theorem scfg_visit_chain_clause:
  scfg_visit_normal g /\ scfg_visit_relation f g /\
  lookup_block a.bb_label g.fn_blocks = SOME a /\
  lookup_block b.bb_label g.fn_blocks = SOME b /\ can_merge_blocks g a b ==>
  scfg_visit_normal (scfg_chain g a b) /\ scfg_visit_relation f (scfg_chain g a b)
Proof
  mp_tac (PURE_REWRITE_RULE [AND_CLAUSES,FORALL_SIMP,IMP_CLAUSES] (BETA_RULE (Q.INST
    [`P` |-> `\f g. T`,`Q` |-> `\f St m us ws. T`] scfg_visit_chain_clause_rel))) >>
  impl_tac >- (conj_tac >- MATCH_ACCEPT_TAC (BETA_RULE scfg_visit_relation_trans) >>
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (BETA_RULE scfg_chain_visit_step))) >>
  disch_then ACCEPT_TAC
QED

Triviality scfg_bypass_block_visit_pair:
  wf_function f /\ fn_inst_wf f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  EVERY o2_label_positions_ok (fn_insts f) /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\ get_instruction bb u.vs_inst_idx = SOME i /\
  scfg_bypass_aligned a b u v /\ i.inst_opcode <> PHI /\
  j = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb.bb_label i ==>
  visit_pair_ok $= (e',g,j,v) (e,f,i,u) /\
  (visit_stutter_ok (e,f,i,u) ==> visit_stutter_ok (e',g,j,v))
Proof
  strip_tac >>
  `MEM bb f.fn_blocks /\ bb.bb_label = u.vs_current_bb /\ bb_well_formed bb` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `MEM i bb.bb_instructions` by (fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  Cases_on `bb.bb_label = a.bb_label /\ is_terminator i.inst_opcode`
  >- (`bb = a /\ i = LAST a.bb_instructions` by
        (`bb = a` by metis_tac[optionTheory.SOME_11] >>
         fs[venomInstTheory.get_instruction_def,AllCaseEqs(),bb_well_formed_def] >> metis_tac[LAST_EL]) >>
      `LENGTH (nub (get_successors i)) = 2` by
        (fs[can_bypass_jump_def,cfgTransformTheory.num_succs_def] >> Cases_on `a.bb_instructions` >> gvs[venomInstTheory.bb_succs_def]) >>
      `i.inst_opcode = JNZ` by
        (metis_tac[o2ScfgDjumpTransferTheory.o2_two_successors_jnz,unitLabelMapIdentityTheory.fn_insts_MEM,EVERY_MEM]) >>
      `MEM j.inst_opcode [JMP;JNZ] /\ j.inst_outputs = [] /\ i.inst_outputs = []` by
        (fs[inst_wf_def] >> metis_tac[simplifyCfgBypassShapeTheory.scfg_bypass_image_opcode,
          simplifyCfgBypassClosureTheory.scfg_bypass_image_fields,MEM]) >>
      conj_tac >- (irule scfg_branch_visit_pair >> simp[]) >>
      fs[visit_stutter_ok_def,dyn_alloc_site_def,memLocDefsTheory.mem_write_ops_def,
         memLocDefsTheory.mem_read_ops_def]) >>
  `j = i` by
    (Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
     simp[simplifyCfgBypassShapeTheory.scfg_bypass_image_ordinary,
       simplifyCfgBypassClosureTheory.scfg_bypass_image_def,
       simplifyCfgBypassClosureTheory.scfg_bypass_term_def,update_phi_bypass_def]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `visit_pair_ok $= (e',g,i,v) (e,f,i,u)` by
    (irule scfg_bypass_visit_pair >> simp[] >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `visit_pair_ok _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE [visit_pair_ok_def]) >>
  simp[visit_stutter_ok_def]
QED

Theorem scfg_bypass_block_visit_map:
  scfg_visit_normal f /\ (LAST a.bb_instructions).inst_opcode <> DJMP /\
  can_bypass_jump f a b /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  bt = scfg_bypass_block a b bb /\ lookup_block t.vs_current_bb g.fn_blocks = SOME bt /\
  bb_well_formed bt /\ ~s.vs_halted /\ scfg_bypass_aligned a b s t /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  (case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
    | SOME l => fn_cfg_edge f l s.vs_current_bb) /\ fuel' <= fuel /\
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C g bt t) ==>
  scfg_visit_map xs ys (K F) I
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f` by fs[scfg_reachuses_inv_def] >>
  `bb_well_formed bb /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_current_bb <> b.bb_label /\ scfg_payload s t /\
    t.vs_inst_idx = s.vs_inst_idx /\
    t.vs_prev_bb = OPTION_MAP (\l. if l = b.bb_label then a.bb_label else l) s.vs_prev_bb` by
    fs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,scfg_payload_def,scfg_ctrl_def,venomStateTheory.venom_state_component_equality] >>
  `phi_prefix_length bt.bb_instructions = s.vs_inst_idx /\
    LENGTH bt.bb_instructions = LENGTH bb.bb_instructions` by
    simp[simplifyCfgBypassEntryTheory.scfg_bypass_phi_prefix_length] >>
  `LENGTH ys <= LENGTH bb.bb_instructions - s.vs_inst_idx` by
    (mp_tac (Q.SPECL [`LENGTH bt.bb_instructions - t.vs_inst_idx`,`t`]
      (Q.INST [`bb` |-> `bt`,`f` |-> `g`,`fuel` |-> `fuel'`,`d` |-> `d'`] scfg_trace_block_length)) >>
     simp[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >> irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  `!k i. s.vs_inst_idx + k < LENGTH bb.bb_instructions /\
     get_instruction bb (s.vs_inst_idx + k) = SOME i ==> i.inst_opcode <> PHI` by
    (rpt strip_tac >> fs[EVERY_EL,venomInstTheory.get_instruction_def,EL_DROP] >>
     first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
  `!e e' i k. visit_gap_ok $= [] (e',g,k,t) [] (e,f,i,s)` by
    (simp[visit_gap_ok_def,visit_roots_def,entry_roots_def,block_entry_visit_def,
       simplifyCfgBypassEntryTheory.scfg_bypass_phi_prefix_length] >>
     rpt strip_tac >>
     `phis_roots t.vs_prev_bb R'.re_vars bt.bb_instructions =
       phis_roots s.vs_prev_bb R'.re_vars bb.bb_instructions` by
       (qpat_assum `bt = _` SUBST1_TAC >>
        qpat_assum `t.vs_prev_bb = _` SUBST1_TAC >>
        match_mp_tac (BETA_RULE (Q.INST [`l` |-> `s.vs_current_bb`,`prev` |-> `s.vs_prev_bb`] scfg_bypass_phi_roots)) >>
        BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `t.vs_prev_bb = _` (fn th =>
       qpat_assum `bt = _` (fn th2 => qpat_assum `phis_roots _ _ _ = _`
         (SUBST1_TAC o REWRITE_RULE [th,th2]))) >> irule scfg_phi_roots_env_corr >> simp[]) >>
  `!j. j < LENGTH ys ==> j < LENGTH xs /\ visit_pair_ok $= (EL j ys) (EL j xs) /\
     (visit_stutter_ok (EL j xs) ==> visit_stutter_ok (EL j ys)) /\
     visit_gap_ok $= [] (EL j ys) [] (EL j xs)` by
    (gen_tac >> disch_tac >>
     `!k. k < j ==> get_instruction bt (t.vs_inst_idx + k) = get_instruction bb (s.vs_inst_idx + k)` by
       (rpt strip_tac >> `s.vs_inst_idx + k < LENGTH bb.bb_instructions` by decide_tac >>
        `?i. get_instruction bb (s.vs_inst_idx + k) = SOME i` by simp[venomInstTheory.get_instruction_def] >>
        `~is_terminator i.inst_opcode` by
          (strip_tac >>
           `s.vs_inst_idx + k = PRE (LENGTH bb.bb_instructions)` by
             (qpat_assum `bb_well_formed bb` (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [bb_well_formed_def]) >>
              disch_then (qspec_then `s.vs_inst_idx+k` mp_tac) >>
              qpat_assum `get_instruction bb _ = SOME i` mp_tac >>
              simp_tac (srw_ss()) [venomInstTheory.get_instruction_def] >> metis_tac[]) >> decide_tac) >>
        qpat_assum `bt = _` SUBST1_TAC >> qpat_assum `t.vs_inst_idx = _` SUBST1_TAC >>
        qpat_assum `get_instruction bb _ = SOME i` SUBST1_TAC >>
        irule simplifyCfgBypassExecTheory.scfg_bypass_instruction_ordinary >> simp[] >> metis_tac[]) >>
     mp_tac (Q.SPECL [`j`,`s`,`t`] (Q.INST [`bs` |-> `bb`,`h` |-> `g`] scfg_aligned_trace_cut)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
       qpat_assum `ys = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >> strip_tac >>
     `?i. get_instruction bb u.vs_inst_idx = SOME i` by
       (`u.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >> simp[venomInstTheory.get_instruction_def]) >>
     qabbrev_tac `k = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb.bb_label i` >>
     `get_instruction bt v.vs_inst_idx = SOME k` by
       (`v.vs_inst_idx = u.vs_inst_idx` by decide_tac >>
        qpat_assum `v.vs_inst_idx = u.vs_inst_idx` SUBST1_TAC >> qpat_assum `bt = _` SUBST1_TAC >>
        simp_tac (srw_ss()) [Abbr `k`,simplifyCfgBypassExecTheory.scfg_bypass_instruction,
          ASSUME ``get_instruction bb u.vs_inst_idx = SOME i``]) >>
     `?us vs. DROP j xs = ((p,d,i.inst_id),f,i,u)::us /\
              DROP j ys = ((p,d',k.inst_id),g,k,v)::vs` by
       (qpat_assum `xs = _` SUBST1_TAC >> qpat_assum `ys = _` SUBST1_TAC >>
        qpat_assum `DROP j _ = frame_visits p (trace_block p d fuel C f bb u)` SUBST1_TAC >>
        qpat_assum `DROP j _ = frame_visits p (trace_block p d' fuel' C g bt v)` SUBST1_TAC >>
        qpat_assum `get_instruction bb u.vs_inst_idx = SOME i`
          (fn th => REWRITE_TAC [Q.INST [`fuel` |-> `fuel`,`ctx` |-> `C`,`fn` |-> `f`,`d` |-> `d`,`p` |-> `p`] (MATCH_MP fmp_dyn_trace_block th)]) >>
        qpat_assum `get_instruction bt v.vs_inst_idx = SOME k`
          (fn th => REWRITE_TAC [Q.INST [`fuel` |-> `fuel'`,`ctx` |-> `C`,`fn` |-> `g`,`d` |-> `d'`,`p` |-> `p`] (MATCH_MP fmp_dyn_trace_block th)]) >> simp[]) >>
     `j < LENGTH xs` by
       (qpat_assum `DROP j xs = _` (mp_tac o AP_TERM ``LENGTH : list_visit list -> num``) >>
        simp_tac (srw_ss()) [LENGTH_DROP,LENGTH] >> decide_tac) >>
     `EL j xs = ((p,d,i.inst_id),f,i,u) /\ EL j ys = ((p,d',k.inst_id),g,k,v)` by
       (conj_tac
        >- (qpat_assum `j < LENGTH xs` (fn th => REWRITE_TAC [GSYM (MATCH_MP HD_DROP th)]) >>
            qpat_assum `DROP j xs = _` SUBST1_TAC >> simp[]) >>
        qpat_assum `j < LENGTH ys` (fn th => REWRITE_TAC [GSYM (MATCH_MP HD_DROP th)]) >>
        qpat_assum `DROP j ys = _` SUBST1_TAC >> simp[]) >>
     `scfg_bypass_aligned a b u v` by
       (simp[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def] >>
        qpat_assum `scfg_payload u v` (mp_tac o REWRITE_RULE [scfg_payload_def]) >>
        simp[] >> metis_tac[]) >>
     `i.inst_opcode <> PHI` by
       (qpat_assum `!k i. _ ==> _` (qspecl_then [`j`,`i`] mp_tac) >>
        impl_tac >- (conj_tac >- decide_tac >>
          qpat_assum `u.vs_inst_idx = s.vs_inst_idx + j`
            (fn th => qpat_assum `get_instruction bb u.vs_inst_idx = SOME i` (ACCEPT_TAC o REWRITE_RULE [th]))) >> simp[]) >>
     `lookup_block u.vs_current_bb f.fn_blocks = SOME bb` by metis_tac[] >>
     `visit_pair_ok $= ((p,d',k.inst_id),g,k,v) ((p,d,i.inst_id),f,i,u) /\
      (visit_stutter_ok ((p,d,i.inst_id),f,i,u) ==> visit_stutter_ok ((p,d',k.inst_id),g,k,v))` by
       (match_mp_tac scfg_bypass_block_visit_pair >> simp[Abbr `k`] >> metis_tac[]) >>
     `visit_gap_ok $= [] (EL j ys) [] (EL j xs)` by
       (match_mp_tac (Q.INST [`p` |-> `p`,`d` |-> `d`,`d'` |-> `d'`,`C` |-> `C`,
          `s` |-> `s`,`t` |-> `t`,`bt` |-> `bt`,`bb` |-> `bb`,
          `f` |-> `f`,`g` |-> `g`,`fuel` |-> `fuel`,`fuel'` |-> `fuel'`] scfg_trace_prefix_gap) >>
        asm_rewrite_tac[] >> simp[]) >>
     asm_rewrite_tac[]) >>
  BETA_TAC >> simp_tac (srw_ss()) [dyn_visit_sim_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> qpat_assum `!j. j < LENGTH ys ==> _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> qpat_assum `!j. j < LENGTH ys ==> _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> `j = 0` by (qpat_assum `!k. ~(k < j)` (qspec_then `0` mp_tac) >> simp[]) >>
      qpat_assum `!j. j < LENGTH ys ==> _` (qspec_then `j` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> simp_tac (srw_ss()) [ASSUME ``j = 0``])
  >- (rpt strip_tac >> `j = SUC i` by
        (CCONTR_TAC >> `i < SUC i /\ SUC i < j` by decide_tac >> metis_tac[]) >>
      qpat_assum `!j. j < LENGTH ys ==> _` (qspec_then `j` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> simp_tac (srw_ss()) [ASSUME ``j = SUC i``])
  >- (rpt strip_tac >> qpat_assum `!j. j < LENGTH ys ==> _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qpat_assum `visit_stutter_ok (EL j xs) ==> _` irule >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> decide_tac)
QED

Theorem scfg_bypass_singleton_visits:
  fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  (LAST b.bb_instructions).inst_opcode <> DJMP /\
  w.vs_current_bb = b.bb_label /\ w.vs_inst_idx = 0 /\ ~w.vs_halted ==>
  run_block k C b w = OK (jump_to (HD (bb_succs b)) w) /\
  frame_visits p (trace_blocks p d (SUC k) C f w) =
    [((p,SUC d,(LAST b.bb_instructions).inst_id),f,LAST b.bb_instructions,w)] ++
    frame_visits p (trace_blocks p (SUC d) k C f (jump_to (HD (bb_succs b)) w)) /\
  (!R. (visit_step R ((p,SUC d,(LAST b.bb_instructions).inst_id),f,LAST b.bb_instructions,w)).re_vars = R.re_vars) /\
  dyn_alloc_site (LAST b.bb_instructions) w = NONE
Proof
  strip_tac >>
  `b.bb_instructions = [LAST b.bb_instructions] /\ bb_succs b = [HD (bb_succs b)]` by
    (fs[can_bypass_jump_def,cfgTransformTheory.num_succs_def] >>
     Cases_on `b.bb_instructions` >> Cases_on `bb_succs b` >> gvs[LENGTH_EQ_NUM_compute]) >>
  mp_tac (Q.INST [`bb` |-> `b`,`d` |-> `b.bb_label`,`l` |-> `HD (bb_succs b)`,
    `s` |-> `w`,`k` |-> `k`,`C` |-> `C`] o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `i = LAST b.bb_instructions` >>
  `b.bb_instructions = [i] /\ i.inst_opcode = JMP /\
    step_inst k C i w = OK (jump_to (HD (bb_succs b)) w)` by fs[Abbr `i`] >>
  `inst_wf i` by metis_tac[lookup_block_member_label,fn_inst_wf_def,MEM] >>
  `i.inst_outputs = []` by
    (qpat_assum `inst_wf i` mp_tac >> simp_tac (srw_ss()) [inst_wf_def,ASSUME ``i.inst_opcode = JMP``] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `no_phis b` by simp[cfgTransformTheory.no_phis_def] >>
  `eval_phis w b.bb_instructions = OK w /\ phi_prefix_length b.bb_instructions = 0` by
    metis_tac[venomExecProofsTheory.eval_phis_no_phis,venomExecProofsTheory.no_phis_phi_prefix_length_zero,cfgTransformTheory.no_phis_def] >>
  `w with vs_inst_idx := 0 = w` by fs[venomStateTheory.venom_state_component_equality] >>
  `get_instruction b w.vs_inst_idx = SOME i` by simp[venomInstTheory.get_instruction_def] >>
  `exec_block k C b w = OK (jump_to (HD (bb_succs b)) w)` by
    simp[Once venomExecSemanticsTheory.exec_block_def,venomInstTheory.is_terminator_def] >>
  `~(jump_to (HD (bb_succs b)) w).vs_halted` by simp[venomStateTheory.jump_to_def] >>
  qpat_assum `Abbrev (i = _)` (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[run_block_def] >> conj_tac
  >- (mp_tac (Q.INST [`s` |-> `w`,`bb` |-> `b`,`t` |-> `w`,`u` |-> `w`,
      `ctx` |-> `C`,`n` |-> `k`,`fn` |-> `f`] fmp_dyn_trace_blocks_entered) >>
      impl_tac >- simp[] >> simp[] >> disch_then SUBST1_TAC >>
      qpat_assum `get_instruction b w.vs_inst_idx = SOME i` (fn th =>
        REWRITE_TAC [MATCH_MP fmp_dyn_trace_block th]) >>
      simp[venomInstTheory.is_terminator_def]) >>
  simp[dyn_alloc_site_def] >> rpt strip_tac >> match_mp_tac scfg_jump_visit_roots >> simp[]
QED

Triviality scfg_bypass_visit_step:
  scfg_visit_normal f /\ wf_function g /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP /\
  lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\ ~s.vs_halted /\ s.vs_inst_idx = 0 /\
  scfg_bypass_aligned a b s t /\ 2 * SUC n <= k ==>
  ?us xs vs St m.
    frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
    scfg_visit_map us xs St m /\
    (frame_visits p (trace_blocks p d' (SUC n) C g t) = xs \/
     ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
       u.vs_inst_idx = 0 /\ scfg_bypass_aligned a b u v /\
       vs = frame_visits p (trace_blocks p ds k' C f u) /\
       frame_visits p (trace_blocks p d' (SUC n) C g t) =
         xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
       xs <> [] /\ ~St (LENGTH xs - 1) /\
       EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
         (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
         (DROP (SUC (m (LENGTH xs - 1))) us))
Proof
  strip_tac >> Cases_on `k` >> fs[] >> Cases_on `n'` >> fs[] >>
  rename1 `2 * SUC n <= SUC (SUC q)` >>
  `n <= SUC q /\ 2*n <= q` by decide_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def,simplify_cfg_fn_ok_phi_safe] >>
  `a.bb_label <> b.bb_label /\ LENGTH (bb_succs b) = 1` by
    metis_tac[simplifyCfgDataflowTheory.can_bypass_jump_labels_distinct,can_bypass_jump_def,cfgTransformTheory.num_succs_def] >>
  `bb_succs b = [HD (bb_succs b)]` by (Cases_on `bb_succs b` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_current_bb <> b.bb_label` by
    fs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,scfg_ctrl_def] >>
  `lookup_block t.vs_current_bb g.fn_blocks =
    OPTION_MAP (scfg_bypass_block a b) (lookup_block s.vs_current_bb f.fn_blocks)` by
    (mp_tac (Q.INST [`l` |-> `t.vs_current_bb`] scfg_djmp_bypass_lookup) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[] >> metis_tac[]) >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (qexistsl_tac [`[]`,`[]`,`[]`,`K F`,`I`] >>
      simp[Once trace_defs,frame_visits_def,dyn_visit_sim_def] >> simp[Once trace_defs,frame_visits_def]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  qabbrev_tac `bt = scfg_bypass_block a b bb` >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME bt` by fs[Abbr `bt`] >>
  `bb_well_formed bb /\ bb_well_formed bt` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
    | SOME l => fn_cfg_edge f l s.vs_current_bb` by
    (drule_all scfg_bprefix_incoming >> strip_tac >- gvs[fn_entry_state_def] >> simp[] >> `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >> fs[] >> metis_tac[]) >>
  `t = scfg_ctrl s.vs_current_bb (OPTION_MAP (\l. if l = b.bb_label then a.bb_label else l) s.vs_prev_bb) 0 s` by
    gvs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def] >>
  `phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions /\
    LENGTH bt.bb_instructions = LENGTH bb.bb_instructions` by
    simp[Abbr `bt`,simplifyCfgBypassEntryTheory.scfg_bypass_phi_prefix_length] >>
  drule_all scfg_djmp_bypass_eval_phis >> disch_then (qspec_then `0` mp_tac) >>
  qpat_assum `t = scfg_ctrl _ _ 0 s` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `Abbrev (bt = _)` (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >> qpat_x_assum `bb_succs b = [HD (bb_succs b)]` (K ALL_TAC) >> qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >~ [`eval_phis s bb.bb_instructions = Error e`]
  >- (`eval_phis t bt.bb_instructions = Error e` by
        (qpat_assum `eval_phis t _ = _` SUBST1_TAC >> simp_tac (srw_ss()) [exec_result_map_def,ASSUME ``eval_phis s bb.bb_instructions = Error e``]) >>
      qexistsl_tac [`[]`,`[]`,`[]`,`K F`,`I`] >>
      simp_tac (srw_ss()) [dyn_visit_sim_def] >> conj_tac >>
      pure_once_rewrite_tac[cj 3 trace_defs] >>
      simp_tac (srw_ss()) [frame_visits_def,ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``,
        ASSUME ``lookup_block t.vs_current_bb g.fn_blocks = SOME bt``,
        ASSUME ``eval_phis s bb.bb_instructions = Error e``,ASSUME ``eval_phis t bt.bb_instructions = Error e``]) >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  qabbrev_tac `tp = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\l. if l = b.bb_label then a.bb_label else l) s.vs_prev_bb) 0 sp` >>
  `eval_phis t bt.bb_instructions = OK tp` by
    (qpat_assum `eval_phis t _ = _` SUBST1_TAC >> simp_tac (srw_ss()) [Abbr `tp`,exec_result_map_def,ASSUME ``eval_phis s bb.bb_instructions = OK sp``]) >>
  qabbrev_tac `u0 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v0 = tp with vs_inst_idx := phi_prefix_length bt.bb_instructions` >>
  `scfg_bypass_aligned a b u0 v0 /\ ~u0.vs_halted /\ u0.vs_current_bb = s.vs_current_bb /\
    v0.vs_current_bb = t.vs_current_bb /\ u0.vs_prev_bb = s.vs_prev_bb /\
    u0.vs_inst_idx = phi_prefix_length bb.bb_instructions /\ v0.vs_inst_idx = u0.vs_inst_idx` by
    (qpat_assum `t = scfg_ctrl _ _ 0 s` SUBST1_TAC >>
     simp_tac (srw_ss()) [Abbr `u0`,Abbr `v0`,Abbr `tp`,
       simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,scfg_ctrl_def] >>
     qpat_assum `eval_phis s bb.bb_instructions = OK sp` (mp_tac o MATCH_MP (SPEC_ALL venomExecProofsTheory.eval_phis_only_updates_vs_vars)) >>
     disch_then SUBST1_TAC >> simp_tac (srw_ss()) [venomStateTheory.venom_state_component_equality,
       ASSUME ``s.vs_current_bb <> b.bb_label``,ASSUME ``~s.vs_halted``,
       ASSUME ``phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions``]) >>
  qabbrev_tac `xs = frame_visits p (trace_block p (SUC d) (SUC q) C f bb u0)` >>
  qabbrev_tac `ys = frame_visits p (trace_block p (SUC d') n C g bt v0)` >>
  `scfg_visit_map xs ys (K F) I` by
    (match_mp_tac (Q.INST [`s` |-> `u0`,`t` |-> `v0`,`fuel` |-> `SUC q`,`fuel'` |-> `n`,
      `d` |-> `SUC d`,`d'` |-> `SUC d'`] scfg_bypass_block_visit_map) >>
     BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >- (qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [Abbr `xs`,Abbr `ys`,
       ASSUME ``u0.vs_current_bb = s.vs_current_bb``,ASSUME ``v0.vs_current_bb = t.vs_current_bb``,
       ASSUME ``u0.vs_prev_bb = s.vs_prev_bb``,ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``,
       ASSUME ``lookup_block t.vs_current_bb g.fn_blocks = SOME bt``,ASSUME ``n <= SUC q``] >>
     TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp_tac (srw_ss()) [Abbr `bt`]) >>
  `frame_visits p (trace_blocks p d (SUC (SUC q)) C f s) =
    xs ++ (case exec_block (SUC q) C bb u0 of OK w => if w.vs_halted then [] else
      frame_visits p (trace_blocks p (SUC d) (SUC q) C f w) | _ => [])` by
    (mp_tac (Q.INST [`t` |-> `u0`,`u` |-> `sp`,`n` |-> `SUC q`,`ctx` |-> `C`,`fn` |-> `f`] fmp_dyn_trace_blocks_entered) >>
     simp[Abbr `u0`,Abbr `xs`]) >>
  `frame_visits p (trace_blocks p d' (SUC n) C g t) =
    ys ++ (case exec_block n C bt v0 of OK v => if v.vs_halted then [] else
      frame_visits p (trace_blocks p (SUC d') n C g v) | _ => [])` by
    (mp_tac (Q.INST [`s` |-> `t`,`bb` |-> `bt`,`u` |-> `tp`,`t` |-> `v0`,
      `fn` |-> `g`,`d` |-> `d'`,`ctx` |-> `C`] fmp_dyn_trace_blocks_entered) >>
     simp_tac (srw_ss()) [Abbr `v0`,Abbr `ys`,
      ASSUME ``lookup_block t.vs_current_bb g.fn_blocks = SOME bt``,ASSUME ``eval_phis t bt.bb_instructions = OK tp``]) >>
  Cases_on `exec_block n C bt v0` >>
  TRY (qexistsl_tac [`xs`,`ys`,`case exec_block (SUC q) C bb u0 of OK w =>
    if w.vs_halted then [] else frame_visits p (trace_blocks p (SUC d) (SUC q) C f w) | _ => []`,`K F`,`I`] >>
    BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
    >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disj1_tac >>
    qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` SUBST1_TAC >>
    simp_tac (srw_ss()) [] >> NO_TAC) >>
  rename1 `exec_block n C bt v0 = OK v` >>
  `~v.vs_halted` by metis_tac[venomExecProofsTheory.exec_block_OK_not_halted] >>
  `run_block n C bt t = OK v` by
    (simp_tac (srw_ss()) [run_block_def,ASSUME ``eval_phis t bt.bb_instructions = OK tp``] >>
     qpat_assum `Abbrev (v0 = _)` (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`k` |-> `n`,`r` |-> `run_block n C bb s`] bypass_block_match)) >>
  impl_tac >- (rpt conj_tac >> simp_tac (srw_ss()) [] >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
    >- (qexists_tac `dest` >> simp_tac (srw_ss()) [] >> conj_tac >> first_assum ACCEPT_TAC) >>
    qexistsl_tac [`lm`,`lm'`] >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `?w. run_block n C bb s = OK w /\ scfg_bypass_aligned a b
    (if w.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) w else w) v` by
    (qpat_assum `Abbrev (bt = _)` (fn th =>
      qpat_assum `run_block n C (scfg_bypass_block a b bb) t = _`
        (mp_tac o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
     simp_tac (srw_ss()) [ASSUME ``run_block n C bt t = OK v``] >> disch_then (SUBST_ALL_TAC o SYM) >>
     qpat_assum `scfg_result _ _` mp_tac >> Cases_on `run_block n C bb s` >>
     simp_tac (srw_ss()) [scfg_result_def] >> strip_tac >> rename1 `run_block n C bb s = OK w` >> qpat_assum `!u v. _ ==> scfg_bypass_aligned _ _ _ _` (qspecl_then [`w`,`v`] mp_tac) >> simp_tac (srw_ss()) []) >>
  `run_block (SUC q) C bb s = OK w` by
    (irule venomExecPropsTheory.run_block_fuel_mono_OK >> qexists_tac `n` >> simp[]) >>
  `exec_block (SUC q) C bb u0 = OK w` by
    (qpat_assum `run_block (SUC q) C bb s = OK w` mp_tac >>
     simp_tac (srw_ss()) [run_block_def,ASSUME ``eval_phis s bb.bb_instructions = OK sp``,Abbr `u0`]) >>
  `~w.vs_halted /\ w.vs_inst_idx = 0` by
    metis_tac[venomExecPropsTheory.run_block_OK_not_halted,venomExecPropsTheory.run_block_OK_inst_idx_0] >>
  `scfg_bprefix C f s0 w` by metis_tac[scfg_bprefix_single,scfg_bprefix_trans] >>
  `LENGTH xs = LENGTH bb.bb_instructions - u0.vs_inst_idx /\
    LENGTH ys = LENGTH bt.bb_instructions - v0.vs_inst_idx` by
    (conj_tac
     >- (mp_tac (Q.SPECL [`LENGTH bb.bb_instructions-u0.vs_inst_idx`,`u0`]
          (Q.INST [`fuel` |-> `SUC q`,`d` |-> `SUC d`] scfg_trace_block_length)) >>
         simp[Abbr `xs`] >> metis_tac[]) >>
     mp_tac (Q.SPECL [`LENGTH bt.bb_instructions-v0.vs_inst_idx`,`v0`]
        (Q.INST [`bb` |-> `bt`,`f` |-> `g`,`fuel` |-> `n`,`d` |-> `SUC d'`] scfg_trace_block_length)) >>
     simp[Abbr `ys`] >> metis_tac[]) >>
  `LENGTH ys = LENGTH xs /\ 0 < LENGTH ys` by
    (imp_res_tac venomExecProofsTheory.phi_prefix_length_lt_wf >> decide_tac) >>
  Cases_on `w.vs_current_bb = b.bb_label`
  >- (mp_tac (Q.INST [`k` |-> `q`,`d` |-> `SUC d`] scfg_bypass_singleton_visits) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qabbrev_tac `z = jump_to (HD (bb_succs b)) w` >>
      `scfg_bprefix C f w z` by
        (match_mp_tac (Q.INST [`bb` |-> `b`,`k` |-> `q`] scfg_bprefix_single) >>
         simp[Abbr `z`,venomStateTheory.jump_to_def]) >>
      `scfg_bprefix C f s0 z` by
        metis_tac[scfg_bprefix_trans] >>
      qexistsl_tac [`xs ++ [((p,SUC (SUC d),(LAST b.bb_instructions).inst_id),f,LAST b.bb_instructions,w)]`,
        `ys`,`frame_visits p (trace_blocks p (SUC (SUC d)) q C f z)`,`K F`,`I`] >>
      conj_tac >- fs[Abbr `z`] >> conj_tac
      >- (irule scfg_visit_map_source_append >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disj2_tac >> qexistsl_tac [`q`,`SUC (SUC d)`,`z`,`v`] >> BETA_TAC >>
      `SUC (LENGTH ys - 1) = LENGTH xs` by decide_tac >>
      qpat_assum `SUC (LENGTH ys - 1) = LENGTH xs` SUBST1_TAC >>
      simp_tac (srw_ss()) [DROP_APPEND,DROP_LENGTH_TOO_LONG,LENGTH_NIL] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
      >- simp_tac (srw_ss()) [Abbr `z`,venomStateTheory.jump_to_def,ASSUME ``~w.vs_halted``]
      >- simp_tac (srw_ss()) [Abbr `z`,venomStateTheory.jump_to_def]
      >- (qpat_assum `scfg_bypass_aligned a b (if _ then _ else _) v` mp_tac >>
          simp_tac (srw_ss()) [Abbr `z`,ASSUME ``w.vs_current_bb = b.bb_label``])
      >- (qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` mp_tac >>
          simp_tac (srw_ss()) [ASSUME ``~v.vs_halted``])
      >- (Cases_on `ys` >> fs[])
      >> qpat_assum `SUC (LENGTH ys - 1) = LENGTH xs` SUBST1_TAC >>
      simp_tac (srw_ss()) [DROP_LENGTH_TOO_LONG,
        ASSUME ``!R. (visit_step R ((p,SUC (SUC d),(LAST b.bb_instructions).inst_id),f,LAST b.bb_instructions,w)).re_vars = R.re_vars``,
        ASSUME ``dyn_alloc_site (LAST b.bb_instructions) w = NONE``]) >>
  qexistsl_tac [`xs`,`ys`,`frame_visits p (trace_blocks p (SUC d) (SUC q) C f w)`,`K F`,`I`] >>
  conj_tac >- fs[] >> conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> qexistsl_tac [`SUC q`,`SUC d`,`w`,`v`] >>
  `SUC (LENGTH ys - 1) = LENGTH xs` by decide_tac >>
  simp_tac (srw_ss()) [] >>
  qpat_assum `SUC (LENGTH ys - 1) = LENGTH xs` SUBST1_TAC >>
  simp_tac (srw_ss()) [DROP_LENGTH_TOO_LONG] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- decide_tac
  >- (qpat_assum `scfg_bypass_aligned a b (if _ then _ else _) v` mp_tac >>
      simp_tac (srw_ss()) [ASSUME ``w.vs_current_bb <> b.bb_label``])
  >- (qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` mp_tac >>
      simp_tac (srw_ss()) [ASSUME ``~v.vs_halted``])
  >> Cases_on `ys` >> fs[]
QED


(* Wide form of scfg_visit_bypass_clause.  The step
   hypothesis is scfg_bypass_visit_step with Q, in the same two arms. *)
Theorem scfg_visit_bypass_clause_rel:
  (!f us St m. Q f St m us []) /\
  (!f g h. scfg_visit_relation_with P Q f g /\ scfg_visit_relation_with P Q g h ==>
     scfg_visit_relation_with P Q f h) /\
  (!f g a b lm lm'. lookup_block a.bb_label f.fn_blocks = SOME a /\
     do_merge_jump f a b lm = SOME (g,lm') ==> P f g) /\
  (!f g a b lm lm' dest C s0 s t n k p d d'.
     scfg_visit_normal f /\ wf_function g /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
     lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
     do_merge_jump f a b lm = SOME (g,lm') /\
     (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP /\
     lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
     phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
     fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\ ~s.vs_halted /\ s.vs_inst_idx = 0 /\
     scfg_bypass_aligned a b s t /\ 2 * SUC n <= k ==>
     ?us xs vs St m.
       frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
       scfg_visit_map us xs St m /\
       ((frame_visits p (trace_blocks p d' (SUC n) C g t) = xs /\
         Q f St m (us ++ vs) xs) \/
        ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
          u.vs_inst_idx = 0 /\ scfg_bypass_aligned a b u v /\
          vs = frame_visits p (trace_blocks p ds k' C f u) /\
          frame_visits p (trace_blocks p d' (SUC n) C g t) =
            xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
          xs <> [] /\ ~St (LENGTH xs - 1) /\
          EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
            (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
            (DROP (SUC (m (LENGTH xs - 1))) us) /\
          !ys St2 m2.
            ys = frame_visits p (trace_blocks p (SUC d') n C g v) /\
            scfg_visit_map vs ys St2 m2 /\ Q f St2 m2 vs ys ==>
            Q f
              (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
              (\j. if j < LENGTH xs then m j
                   else LENGTH us + m2 (j - LENGTH xs))
              (us ++ vs) (xs ++ ys))) ==>
  scfg_visit_normal g /\ scfg_visit_relation_with P Q f g /\
  lookup_block a.bb_label g.fn_blocks = SOME a /\
  try_bypass g lm a succs = (h,lm',T) ==>
  scfg_visit_normal h /\ scfg_visit_relation_with P Q f h
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`f` |-> `g`,`g` |-> `h`] scfg_visit_bypass_normal) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!f g h. _` (qspecl_then [`f`,`g`,`h`] match_mp_tac) >>
  conj_tac >- (BETA_TAC >> asm_rewrite_tac[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `wf_function h /\ first_block_no_preds g` by fs[scfg_reachuses_inv_def] >>
  `fn_entry_label g <> SOME b.bb_label` by metis_tac[simplifyCfgBypassStaticTheory.scfg_bypass_not_entry] >>
  `fn_entry_label h = fn_entry_label g` by metis_tac[simplifyCfgBypassStaticTheory.scfg_bypass_entry] >>
  BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- metis_tac[] >> rpt strip_tac >>
  mp_tac ((Q.INST [`f` |-> `g`,`g` |-> `h`,`p` |-> `[]`,
    `A` |-> `\u v. scfg_bprefix C g s u /\ ~u.vs_halted /\ u.vs_inst_idx = 0 /\ scfg_bypass_aligned a b u v`]
    (Q.GEN `Q` scfg_visit_run_fold_pair)) |> Q.SPEC `Q (g:ir_function)` |> BETA_RULE) >>
  impl_tac >-
    (conj_tac >- (rpt gen_tac >> first_x_assum MATCH_ACCEPT_TAC) >> map_every qx_gen_tac [`n1`,`k`,`d`,`d'`,`cur`,`t`] >> strip_tac >>
     qpat_assum `!f g a b lm lm' dest C s0 s t n k p d e. _` (qspecl_then
       [`g`,`h`,`a`,`b`,`lm`,`lm'`,`dest`,`C`,`s`,`cur`,`t`,`n1`,`k`,`[]:(num # num) list`,`d`,`d'`] mp_tac) >>
     impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[CONJ_ASSOC]) >>
  disch_then (qspecl_then [`n`,`2*n`,`0`,`0`,`s`,`s`] mp_tac) >>
  impl_tac >- (simp[scfg_bprefix_rules,simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,scfg_ctrl_def] >>
    fs[fn_entry_state_def,venomStateTheory.venom_state_component_equality]) >>
  strip_tac >> qexistsl_tac [`2*n`,`St`,`m`] >>
  `s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[fn_entry_state_def,venomStateTheory.venom_state_component_equality] >>
  `fn_entry_label g = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  `fn_entry_label h = SOME s.vs_current_bb` by metis_tac[] >>
  qpat_assum `fn_entry_label g = SOME s.vs_current_bb` (fn th =>
    qpat_assum `fn_entry_label h = SOME s.vs_current_bb` (fn th2 =>
      qpat_assum `s with <| vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s`
        (fn th3 => simp_tac (srw_ss()) [trace_function_def,th,th2,th3]))) >>
  BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem scfg_visit_bypass_clause:
  scfg_visit_normal g /\ scfg_visit_relation f g /\
  lookup_block a.bb_label g.fn_blocks = SOME a /\
  try_bypass g lm a succs = (h,lm',T) ==>
  scfg_visit_normal h /\ scfg_visit_relation f h
Proof
  mp_tac (PURE_REWRITE_RULE [AND_CLAUSES,FORALL_SIMP,IMP_CLAUSES] (BETA_RULE (Q.INST
    [`P` |-> `\f g. T`,`Q` |-> `\f St m us ws. T`] scfg_visit_bypass_clause_rel))) >>
  impl_tac >- (conj_tac >- MATCH_ACCEPT_TAC (BETA_RULE scfg_visit_relation_trans) >>
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (BETA_RULE scfg_bypass_visit_step))) >>
  disch_then ACCEPT_TAC
QED

(* A successful non-INVOKE prefix contributes visits even if its
   continuation runs out of fuel or fails. *)
Triviality scfg_iprefix_trace_split:
  !C bb s t. scfg_iprefix C bb s t ==>
    !p d fuel f.
    (!j i. s.vs_inst_idx <= j /\ j < t.vs_inst_idx /\
      get_instruction bb j = SOME i ==> i.inst_opcode <> INVOKE) ==>
    ?ws. frame_visits p (trace_block p d fuel C f bb s) =
      ws ++ frame_visits p (trace_block p d fuel C f bb t) /\
      MAP (\(e,h,i,u). i) ws =
        TAKE (t.vs_inst_idx - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions)
Proof
  ho_match_mp_tac scfg_iprefix_strongind >> rpt strip_tac
  >- (qexists_tac `[]` >> simp[]) >>
  `SUC s.vs_inst_idx <= t.vs_inst_idx` by (drule scfg_iprefix_index >> simp[]) >>
  `i.inst_opcode <> INVOKE` by (first_x_assum irule >> qexists_tac `s.vs_inst_idx` >> simp[]) >>
  `step_inst fuel C i s = OK u` by metis_tac[step_inst_non_invoke] >>
  qpat_x_assum `!p d fuel f. _` (qspecl_then [`p`,`d`,`fuel`,`f`] mp_tac) >>
  impl_tac >- (rpt strip_tac >> fs[] >>
    qpat_x_assum `!j i. _` (qspecl_then [`j`,`i'`] mp_tac) >> simp[]) >>
  disch_then (qx_choose_then `ws` strip_assume_tac) >>
  qexists_tac `((p,d,i.inst_id),f,i,s)::ws` >>
  drule fmp_dyn_trace_block >> disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] SUBST1_TAC) >> simp[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >>
  `t.vs_inst_idx - s.vs_inst_idx = SUC (t.vs_inst_idx - SUC s.vs_inst_idx)` by decide_tac >>
  simp[Once DROP_CONS_EL,TAKE_def]
QED

Triviality scfg_fix_phi_snapshot_trace:
  bb.bb_instructions = ps ++ tail /\
  EVERY (\i. i.inst_opcode = PHI) ps /\ EVERY (\i. i.inst_opcode <> PHI) tail /\
  rs = FILTER (\i. (fix_phi_inst actual_preds i).inst_opcode = PHI) ps /\
  cs = FILTER (\i. (fix_phi_inst actual_preds i).inst_opcode <> PHI) ps /\
  eval_phis s ps = OK u /\ eval_phis s (MAP (fix_phi_inst actual_preds) rs) = OK v /\
  scfg_iprefix C (fix_phis_in_block actual_preds bb)
    (v with vs_inst_idx := LENGTH rs) (u with vs_inst_idx := LENGTH rs + LENGTH cs) ==>
  eval_phis s bb.bb_instructions = OK u /\
  eval_phis s (fix_phis_in_block actual_preds bb).bb_instructions = OK v /\
  run_block fuel C (fix_phis_in_block actual_preds bb) s = run_block fuel C bb s /\
  ?ws. frame_visits p (trace_block p d fuel C h (fix_phis_in_block actual_preds bb)
      (v with vs_inst_idx := phi_prefix_length (fix_phis_in_block actual_preds bb).bb_instructions)) =
      ws ++ frame_visits p (trace_block p d fuel C h (fix_phis_in_block actual_preds bb)
        (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
    MAP (\(e,f,i,t). i) ws = MAP (fix_phi_inst actual_preds) cs
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = PHI) (MAP (fix_phi_inst actual_preds) rs) /\
   EVERY (\i. i.inst_opcode <> PHI) (MAP (fix_phi_inst actual_preds) cs ++ tail) /\
   LENGTH rs + LENGTH cs = LENGTH ps` by
    (irule simplifyCfgFixupSemanticsTheory.scfg_fix_phis_prefix_shape >> metis_tac[]) >>
  `(fix_phis_in_block actual_preds bb).bb_instructions = MAP (fix_phi_inst actual_preds) rs ++
     (MAP (fix_phi_inst actual_preds) cs ++ tail)` by
    metis_tac[scfg_fix_phis_partition_instructions,APPEND_ASSOC] >>
  `!j i. LENGTH rs <= j /\ j < LENGTH rs + LENGTH cs /\
     venomInst$get_instruction (fix_phis_in_block actual_preds bb) j = SOME i ==> i.inst_opcode <> INVOKE` by
    (metis_tac[scfg_fix_phis_interval_non_invoke]) >>
  qpat_x_assum `rs = _` kall_tac >> qpat_x_assum `cs = _` kall_tac >>
  simp[Excl "APPEND_ASSOC",simplifyCfgFixupSemanticsTheory.scfg_eval_phis_append,
    simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append,run_block_def] >>
  conj_tac
  >- (drule scfg_iprefix_continue_same_fuel >> disch_then irule >> simp[] >> conj_tac >- metis_tac[] >>
      irule simplifyCfgFixupSemanticsTheory.scfg_fix_phis_exec_tail >> qexistsl_tac [`ps`,`tail`] >> simp[]) >>
  drule scfg_iprefix_trace_split >> disch_then (qspecl_then [`p`,`d`,`fuel`,`h`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  `LENGTH ps - LENGTH rs = LENGTH cs` by decide_tac >>
  `DROP (LENGTH rs) (MAP (fix_phi_inst actual_preds) rs ++ (MAP (fix_phi_inst actual_preds) cs ++ tail)) =
    MAP (fix_phi_inst actual_preds) cs ++ tail` by (`LENGTH rs - LENGTH ps = 0` by decide_tac >> simp[DROP_APPEND,GSYM MAP_DROP]) >>
  simp[Excl "APPEND_ASSOC",TAKE_APPEND1,TAKE_LENGTH_ID_rwt]
QED

Theorem scfg_rooted_fix_phi_trace:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ all_reachable f /\
  fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  fb = fix_phis_in_block (pred_labels f bb.bb_label) bb ==>
  ?u v ws. eval_phis s bb.bb_instructions = OK u /\
    eval_phis s fb.bb_instructions = OK v /\
    run_block fuel C fb s = run_block fuel C bb s /\
    frame_visits p (trace_block p d fuel C (fix_all_phis f) fb
      (v with vs_inst_idx := phi_prefix_length fb.bb_instructions)) =
    ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f) fb
      (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
    MAP (\(e,h,i,t). i) ws =
      MAP (fix_phi_inst (pred_labels f bb.bb_label))
        (FILTER (\i. (fix_phi_inst (pred_labels f bb.bb_label) i).inst_opcode <> PHI)
          (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions))
Proof
  strip_tac >> drule_all scfg_bprefix_incoming >> strip_tac
  >- (gvs[] >> drule_all simplifyCfgFixupSemanticsTheory.scfg_entry_block_no_phi >> strip_tac >>
      `fix_phis_in_block (pred_labels f bb.bb_label) bb = bb` by
        metis_tac[scfg_fix_phis_no_phi] >>
      `phi_prefix_length bb.bb_instructions = 0` by
        metis_tac[venomExecProofsTheory.no_phis_phi_prefix_length_zero] >>
      qexistsl_tac [`s`,`s`,`[]`] >> simp[venomExecProofsTheory.eval_phis_no_phis]) >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  qabbrev_tac `ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  qabbrev_tac `tail = DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  `bb.bb_instructions = ps ++ tail` by simp[Abbr `ps`,Abbr `tail`] >>
  `EVERY (\i. i.inst_opcode = PHI) ps` by metis_tac[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  `EVERY (\i. i.inst_opcode <> PHI) tail` by
    (irule (cj 2 simplifyCfgFixupStaticTheory.scfg_fn_fix_phis_parts) >>
      simp[Abbr `ps`,Abbr `tail`] >> fs[cfgWfTheory.all_reachable_def] >> metis_tac[]) >>
  qabbrev_tac `rs = FILTER (\i. (fix_phi_inst (pred_labels f bb.bb_label) i).inst_opcode = PHI) ps` >>
  qabbrev_tac `cs = FILTER (\i. (fix_phi_inst (pred_labels f bb.bb_label) i).inst_opcode <> PHI) ps` >>
  `fn_reachable f bb.bb_label /\
   (!qb. MEM qb f.fn_blocks /\ MEM bb.bb_label (bb_succs qb) ==> fn_reachable f qb.bb_label)` by
    fs[cfgWfTheory.all_reachable_def] >>
  `ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
   rs = FILTER (\i. (fix_phi_inst (pred_labels f bb.bb_label) i).inst_opcode = PHI) ps /\
   cs = FILTER (\i. (fix_phi_inst (pred_labels f bb.bb_label) i).inst_opcode <> PHI) ps` by
    simp[Abbr `ps`,Abbr `rs`,Abbr `cs`] >>
  drule_all simplifyCfgPhiConsumerTheory.scfg_fn_fix_phis_block >>
  disch_then (qspec_then `C` strip_assume_tac) >>
  drule_all scfg_fix_phi_snapshot_trace >>
  disch_then (qspecl_then [`p`,`fix_all_phis f`,`fuel`,`d`] strip_assume_tac) >>
  qexistsl_tac [`FOLDL (\t (x,w). update_var x w t) s (MAP snap ps)`,
    `FOLDL (\t (x,w). update_var x w t) s (MAP snap rs)`,`ws`] >>
  qpat_x_assum `fb = _` SUBST_ALL_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem scfg_fix_phi_tail_visits:
  !n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ bb.bb_instructions = ps ++ tail /\
    EVERY (\i. i.inst_opcode <> PHI) tail /\ LENGTH ps <= s.vs_inst_idx ==>
    LIST_REL (\w v. visit_pair_ok $= w v /\ (visit_stutter_ok v ==> visit_stutter_ok w))
      (frame_visits p (trace_block p d fuel C (fix_all_phis f)
        (fix_phis_in_block (pred_labels f bb.bb_label) bb) s))
      (frame_visits p (trace_block p d fuel C f bb s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  `get_instruction (fix_phis_in_block (pred_labels f bb.bb_label) bb) s.vs_inst_idx =
    get_instruction bb s.vs_inst_idx` by
    metis_tac[simplifyCfgFixupPrefixesTheory.scfg_fix_phis_tail_lookup] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 trace_defs] >> simp[frame_visits_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  mp_tac (Q.INST [`bb` |-> `bb`,`s` |-> `s`,`inst` |-> `i`,`fn` |-> `f`,
    `p` |-> `p`,`d` |-> `d`,`fuel` |-> `fuel`,`ctx` |-> `C`] fmp_dyn_trace_block) >>
  simp[] >> disch_then SUBST1_TAC >>
  mp_tac (Q.INST [`bb` |-> `fix_phis_in_block (pred_labels f bb.bb_label) bb`,
    `s` |-> `s`,`inst` |-> `i`,`fn` |-> `fix_all_phis f`,
    `p` |-> `p`,`d` |-> `d`,`fuel` |-> `fuel`,`ctx` |-> `C`] fmp_dyn_trace_block) >>
  simp[] >> disch_then SUBST1_TAC >>
  simp[] >> conj_tac
  >- (irule scfg_same_visit_pair >>
      simp[simplifyCfgReadWindowTheory.scfg_fix_all_phis_decode_read,simplifyCfgFrameRfTheory.scfg_fix_all_phis_revert_forward]) >>
  conj_tac >- simp[visit_stutter_ok_def] >>
  Cases_on `step_inst fuel C i s` >> simp[] >> rename1 `step_inst _ _ _ _ = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (`s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >> decide_tac) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[] >> metis_tac[LESS_EQ_SUC_REFL,LESS_EQ_TRANS]
QED

Triviality scfg_visit_initial_stutters:
  vs <> [] /\ EVERY visit_stutter_ok pre /\
  LIST_REL (\w v. visit_pair_ok $= w v /\ (visit_stutter_ok v ==> visit_stutter_ok w)) ws vs /\
  visit_gap_ok $= pre (HD ws) [] (HD vs) /\
  (!j. 0 < j /\ j < LENGTH ws ==> visit_gap_ok $= [] (EL j ws) [] (EL j vs)) ==>
  scfg_visit_map vs (pre ++ ws) (\j. j < LENGTH pre) (\j. j - LENGTH pre)
Proof
  simp[LIST_REL_EL_EQN,EVERY_EL] >> strip_tac >> BETA_TAC >>
  `0 < LENGTH vs` by (Cases_on `vs` >> fs[]) >>
  simp[dyn_visit_sim_def,LENGTH_APPEND] >> rpt conj_tac
  >- (rpt strip_tac >> simp[EL_APPEND] >>
      qpat_x_assum `!n. n < LENGTH ws ==> _` (qspec_then `j - LENGTH pre` mp_tac) >> simp[] >> decide_tac)
  >- (rpt strip_tac >> simp[EL_APPEND])
  >- (rpt strip_tac >> `j = LENGTH pre` by
        (CCONTR_TAC >> `LENGTH pre < j` by decide_tac >> qpat_x_assum `!k. k < j ==> _` (qspec_then `LENGTH pre` mp_tac) >> simp[]) >>
      gvs[TAKE_APPEND,EL_APPEND] >> Cases_on `ws` >> Cases_on `vs` >> gvs[])
  >- (rpt strip_tac >> `j' = SUC j` by
        (CCONTR_TAC >> `j < SUC j /\ SUC j < j' /\ ~(SUC j < LENGTH pre)` by decide_tac >> metis_tac[]) >>
      `SUC j - LENGTH pre = SUC (j - LENGTH pre)` by decide_tac >>
      `SUC j - (LENGTH pre + SUC (j - LENGTH pre)) = 0` by decide_tac >>
      simp[EL_APPEND] >> qpat_x_assum `!j. 0 < j /\ j < LENGTH ws ==> _`
        (qspec_then `SUC (j - LENGTH pre)` mp_tac) >> simp[] >> decide_tac)
  >- (rpt strip_tac >> simp[EL_APPEND] >> metis_tac[])
  >> rpt strip_tac >> qexists_tac `LENGTH pre + k` >> simp[] >> decide_tac
QED

Triviality scfg_restriction_visit_relation:
  wf_function f /\ fn_inst_wf f ==>
  scfg_visit_relation f (remove_unreachable_blocks f)
Proof
  BETA_TAC >> simp[simplifyCfgStructTheory.remove_unreachable_blocks_entry] >>
  rpt strip_tac >> qexistsl_tac [`n`,`K F`,`I`] >> BETA_TAC >> simp[] >>
  `dyn_visit_sim $= (K F) I (frame_visits [] (trace_function n C f s))
    (frame_visits [] (trace_function n C (remove_unreachable_blocks f) s))` by
    metis_tac[scfg_restriction_dyn_visit_sim] >> simp[] >>
  simp[trace_function_def,simplifyCfgStructTheory.remove_unreachable_blocks_entry] >>
      Cases_on `fn_entry_label f` >> simp[frame_visits_def] >>
      rewrite_tac[GSYM frame_visits_def] >>
      mp_tac (Q.INST [`p` |-> `[]`,`X` |-> `C`] scfg_restriction_visits_full) >>
      disch_then (qspecl_then [`n`,`s with <|vs_current_bb := x; vs_inst_idx := 0 |>`,`0`] mp_tac) >>
      impl_tac >- (simp[fn_reachable_def] >> metis_tac[relationTheory.RTC_REFL]) >>
      simp[LIST_REL_EL_EQN] >> metis_tac[]
QED

Triviality scfg_fix_phi_single_pred_assign:
  i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
  ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands)) /\
  resolve_phi p i.inst_operands = SOME op0 ==>
  (fix_phi_inst [p] i).inst_opcode = ASSIGN
Proof
  strip_tac >> mp_tac (Q.INST [`actual_preds` |-> `[p]`,`op` |-> `op0`] scfg_fix_phi_covered_shape) >>
  simp[] >> strip_tac >> gvs[] >>
  `ALL_DISTINCT (MAP FST (phi_pairs (fix_phi_inst [p] i).inst_operands))` by
    metis_tac[simplifyCfgPhiLabelsTheory.fix_phi_inst_phi_distinct] >>
  `phi_pairs (fix_phi_inst [p] i).inst_operands =
   FILTER (\x. FST x = p) (phi_pairs i.inst_operands)` by
    (drule_all fix_phi_inst_surviving_pairs >> simp[]) >>
  qabbrev_tac `xs = phi_pairs (fix_phi_inst [p] i).inst_operands` >> `2 <= LENGTH xs` by metis_tac[fix_phi_inst_phi_arity] >>
  `EVERY (\x. FST x = p) xs` by (simp[EVERY_MEM] >> fs[MEM_FILTER] >> metis_tac[]) >>
  Cases_on `xs` >> fs[] >> Cases_on `t` >> fs[]
QED

Theorem scfg_phi_uniform_repair:
  MEM p actual_preds /\ ALL_DISTINCT actual_preds /\
  (!i. MEM i ps ==> i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
    ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands)) /\
    EVERY (\q. ?op0. resolve_phi q i.inst_operands = SOME op0) actual_preds) ==>
  EVERY (\i. (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps \/
  EVERY (\i. (fix_phi_inst actual_preds i).inst_opcode = PHI) ps
Proof
  strip_tac >> Cases_on `actual_preds = [p]` >> fs[EVERY_MEM]
  >- (disj1_tac >> metis_tac[scfg_fix_phi_single_pred_assign]) >>
  `?q. MEM q actual_preds /\ q <> p` by
    (Cases_on `actual_preds` >> fs[] >> Cases_on `t` >> fs[] >> metis_tac[]) >>
  disj2_tac >> metis_tac[scfg_fix_phi_two_covered_retained]
QED

Triviality scfg_retained_phi_roots:
  !ps. MEM p actual_preds /\
    EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
      (fix_phi_inst actual_preds i).inst_opcode = PHI) ps ==>
    phis_roots (SOME p) E (MAP (fix_phi_inst actual_preds) ps) =
      phis_roots (SOME p) E ps
Proof
  Induct >> simp[phis_roots_def] >> rpt strip_tac >>
  simp[phis_roots_def,phi_root_def,scfg_fix_phi_outputs,
    simplifyCfgPhiSemanticsTheory.scfg_fix_phi_retained_resolve]
QED

Theorem scfg_fix_phi_visit_fold_pair:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ all_reachable f /\
  fn_entry_state f s0 /\
  (!s bb fuel d us ws St m.
     scfg_bprefix C f s0 s /\ lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
     scfg_visit_map us ws St m /\ Q St m us ws /\ E s St m us ws ==>
    ?u v St' m'.
      eval_phis s bb.bb_instructions = OK u /\
      eval_phis s (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions = OK v /\
      run_block fuel C (fix_phis_in_block (pred_labels f bb.bb_label) bb) s = run_block fuel C bb s /\
      scfg_visit_map
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) St' m' /\
      Q St' m'
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) /\
      (!z. run_block fuel C bb s = OK z ==> E z St' m'
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))))) ==>
  !fuel d s us ws St m.
    scfg_bprefix C f s0 s /\
    scfg_visit_map us ws St m /\ Q St m us ws /\ E s St m us ws ==>
    ?St' m'.
      scfg_visit_map (us ++ frame_visits p (trace_blocks p d fuel C f s))
        (ws ++ frame_visits p (trace_blocks p d fuel C (fix_all_phis f) s)) St' m' /\
      Q St' m' (us ++ frame_visits p (trace_blocks p d fuel C f s))
        (ws ++ frame_visits p (trace_blocks p d fuel C (fix_all_phis f) s))
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> qexistsl_tac [`St`,`m`] >> BETA_TAC >> simp[trace_blocks_zero,frame_visits_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `lookup_block s.vs_current_bb (fix_all_phis f).fn_blocks =
    OPTION_MAP (\bb. fix_phis_in_block (pred_labels f bb.bb_label) bb) (lookup_block s.vs_current_bb f.fn_blocks)` by
    metis_tac[simplifyCfgFixupSemanticsTheory.scfg_fix_all_phis_lookup] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (qexistsl_tac [`St`,`m`] >> BETA_TAC >>
      pure_once_rewrite_tac[cj 3 trace_defs] >> simp[frame_visits_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  qpat_x_assum `!s bb fuel d us ws St m. _ ==> _` (qspecl_then [`s`,`bb`,`fuel`,`SUC d`,`us`,`ws`,`St`,`m`] mp_tac) >>
  impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `fb = fix_phis_in_block (pred_labels f bb.bb_label) bb` >>
  pure_once_rewrite_tac[cj 3 trace_defs] >> simp[fmp_dyn_frame_visits_append,run_block_def] >>
  `run_block_non_phis fuel C fb (v with vs_inst_idx := phi_prefix_length fb.bb_instructions) =
    run_block_non_phis fuel C bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (qpat_assum `run_block fuel C fb s = _` mp_tac >> pure_rewrite_tac[run_block_def] >>
      asm_simp_tac (srw_ss()) []) >> simp[] >>
  `frame_visits p [] = []` by simp[frame_visits_def] >>
  Cases_on `run_block_non_phis fuel C bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> simp[] >>
  RULE_ASSUM_TAC BETA_RULE
  >- (rename1 `frame_visits p (if z.vs_halted then [] else _)` >> Cases_on `z.vs_halted` >> simp[]
  >- (qexistsl_tac [`St'`,`m'`] >> fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `run_block fuel C bb s = OK z` by simp[run_block_def] >>
  `scfg_bprefix C f s0 z` by metis_tac[scfg_bprefix_single,scfg_bprefix_trans] >>
  first_x_assum (qspecl_then [`SUC d`,`z`] mp_tac) >>
  disch_then (qspecl_then [
    `us ++ frame_visits p (trace_block p (SUC d) fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))`,
    `ws ++ frame_visits p (trace_block p (SUC d) fuel C (fix_all_phis f) fb (v with vs_inst_idx := phi_prefix_length fb.bb_instructions))`,
    `St'`,`m'`] mp_tac) >> impl_tac >- (fs[] >> metis_tac[]) >> simp[APPEND_ASSOC]) >>
  qexistsl_tac [`St'`,`m'`] >> fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality scfg_fix_phi_visit_fold:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ all_reachable f /\
  fn_entry_state f s0 /\
  (!s bb fuel d. scfg_bprefix C f s0 s /\ lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
    ?u v pre. eval_phis s bb.bb_instructions = OK u /\
      eval_phis s (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions = OK v /\
      run_block fuel C (fix_phis_in_block (pred_labels f bb.bb_label) bb) s = run_block fuel C bb s /\
      scfg_visit_map
        (frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (frame_visits p (trace_block p d fuel C (fix_all_phis f) (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions)))
        (\j. j < pre) (\j. j - pre) /\
      LENGTH (frame_visits p (trace_block p d fuel C (fix_all_phis f) (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) =
        pre + LENGTH (frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))) /\
      frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)) <> []) ==>
  !fuel d s. scfg_bprefix C f s0 s ==>
  ?St m. scfg_visit_map (frame_visits p (trace_blocks p d fuel C f s))
    (frame_visits p (trace_blocks p d fuel C (fix_all_phis f) s)) St m
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `\St m us ws. T`,
    `E` |-> `\s St m us ws. (us = [] /\ ws = []) \/
      (ws <> [] /\ ~St (LENGTH ws - 1) /\ SUC (m (LENGTH ws - 1)) = LENGTH us)`]
    scfg_fix_phi_visit_fold_pair)) >>
  impl_tac >- (
    simp[] >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
    first_x_assum (qspecl_then [`s`,`bb`,`fuel`,`d`] mp_tac) >>
    impl_tac >- fs[] >> strip_tac >>
    qexistsl_tac [`u`,`v`] >>
    qmatch_asmsub_abbrev_tac `dyn_visit_sim $= (\j. j < pre) _ xs ys` >>
    Cases_on `xs = []` >> fs[] >>
    `0 < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
    TRY (qexistsl_tac [`\j. j < pre`,`\j. j - pre`] >> fs[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> fs[] >> decide_tac >> NO_TAC) >>
    qexistsl_tac [`\j. if j < LENGTH ws then St j else j - LENGTH ws < pre`,
      `\j. if j < LENGTH ws then m j else LENGTH us + (j - LENGTH ws - pre)`] >>
    conj_tac >- (mp_tac (Q.INST [`us` |-> `us`,`xs` |-> `ws`,`vs` |-> `xs`,`ys` |-> `ys`,
      `St1` |-> `St`,`m` |-> `m`,`St2` |-> `\j. j < pre`,`n` |-> `\j. j - pre`] scfg_visit_map_append) >>
      BETA_TAC >> impl_tac >- (asm_rewrite_tac[DROP_LENGTH_NIL,EVERY_DEF] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> qpat_assum `LENGTH ys = _` (fn th => simp[th]) >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
    `ys <> []` by (strip_tac >> fs[]) >> simp[] >> decide_tac) >>
  disch_then (fn th => rpt strip_tac >>
    mp_tac (Q.SPECL [`fuel`,`d`,`s`,`[]`,`[]`,`K F`,`I`] th)) >>
  simp[dyn_visit_sim_def]
QED

Theorem scfg_fix_phi_block_visit_map:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==> ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) /\
  fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
  ?u v pre. eval_phis s bb.bb_instructions = OK u /\
    eval_phis s (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions = OK v /\
    run_block fuel C (fix_phis_in_block (pred_labels f bb.bb_label) bb) s = run_block fuel C bb s /\
    scfg_visit_map
      (frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
      (frame_visits p (trace_block p d fuel C (fix_all_phis f) (fix_phis_in_block (pred_labels f bb.bb_label) bb)
        (v with vs_inst_idx := phi_prefix_length (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions)))
      (\j. j < pre) (\j. j - pre) /\
    LENGTH (frame_visits p (trace_block p d fuel C (fix_all_phis f) (fix_phis_in_block (pred_labels f bb.bb_label) bb)
        (v with vs_inst_idx := phi_prefix_length (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) =
      pre + LENGTH (frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))) /\
    frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)) <> []
Proof
  strip_tac >>
  qabbrev_tac `fb = fix_phis_in_block (pred_labels f bb.bb_label) bb` >>
  mp_tac (Q.INST [`fb` |-> `fb`] scfg_rooted_fix_phi_trace) >>
  impl_tac >- (simp[Abbr `fb`]) >> strip_tac >>
  qabbrev_tac `ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  qabbrev_tac `tail = DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  `MEM bb f.fn_blocks /\ bb_well_formed bb` by metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `bb.bb_instructions = ps ++ tail /\ EVERY (\i. i.inst_opcode = PHI) ps` by
    simp[Abbr `ps`,Abbr `tail`,analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  `EVERY (\i. i.inst_opcode <> PHI) tail` by (simp[Abbr `tail`] >> irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >> fs[bb_well_formed_def]) >>
  qabbrev_tac `z = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `us = frame_visits p (trace_block p d fuel C f bb z)` >>
  qabbrev_tac `ys = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb z)` >>
  `LIST_REL (\w v. visit_pair_ok $= w v /\ (visit_stutter_ok v ==> visit_stutter_ok w)) ys us` by
    (simp[Abbr `ys`,Abbr `us`,Abbr `z`,Abbr `fb`] >> irule scfg_fix_phi_tail_visits >>
     simp[] >> qexistsl_tac [`ps`,`tail`] >> simp[simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append]) >>
  `?i. get_instruction bb z.vs_inst_idx = SOME i` by
    (`phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
     pop_assum mp_tac >> simp[Abbr `z`,venomInstTheory.get_instruction_def]) >>
  `us <> []` by (simp[Abbr `us`] >> drule fmp_dyn_trace_block >> disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] mp_tac) >> simp[]) >>
  qexistsl_tac [`u`,`v`,`LENGTH ws`] >> simp[] >>
  `LENGTH ys = LENGTH us` by metis_tac[LIST_REL_LENGTH] >>
  `z.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = s.vs_current_bb /\ z.vs_prev_bb = s.vs_prev_bb` by
    (qpat_assum `eval_phis s bb.bb_instructions = OK u` (mp_tac o MATCH_MP (SPEC_ALL venomExecProofsTheory.eval_phis_only_updates_vs_vars)) >>
     qpat_assum `eval_phis s fb.bb_instructions = OK v` (mp_tac o MATCH_MP (SPEC_ALL venomExecProofsTheory.eval_phis_only_updates_vs_vars)) >> simp[Abbr `z`] >> simp[venomStateTheory.venom_state_component_equality]) >>
  `lookup_block z.vs_current_bb f.fn_blocks = SOME bb /\ lookup_block z.vs_current_bb (fix_all_phis f).fn_blocks = SOME fb` by
    simp[simplifyCfgFixupSemanticsTheory.scfg_fix_all_phis_lookup,Abbr `fb`] >>
  `get_instruction fb z.vs_inst_idx = SOME i` by
    (mp_tac (Q.INST [`actual_preds` |-> `pred_labels f bb.bb_label`,`n` |-> `z.vs_inst_idx`,`ps` |-> `ps`,`tail` |-> `tail`] simplifyCfgFixupPrefixesTheory.scfg_fix_phis_tail_lookup) >>
     simp[Abbr `fb`,Abbr `z`,simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append] >> fs[Abbr `z`]) >>
  `HD us = ((p,d,i.inst_id),f,i,z) /\ HD ys = ((p,d,i.inst_id),fix_all_phis f,i,z)` by
    (simp[Abbr `us`,Abbr `ys`] >>
     qpat_assum `get_instruction bb z.vs_inst_idx = SOME i` (fn th => REWRITE_TAC[MATCH_MP fmp_dyn_trace_block th]) >>
     qpat_assum `get_instruction fb z.vs_inst_idx = SOME i` (fn th => REWRITE_TAC[MATCH_MP fmp_dyn_trace_block th]) >> simp[]) >>
  qabbrev_tac `aps = pred_labels f bb.bb_label` >>
  qabbrev_tac `rs = FILTER (\i. (fix_phi_inst aps i).inst_opcode = PHI) ps` >>
  qabbrev_tac `cs = FILTER (\i. (fix_phi_inst aps i).inst_opcode <> PHI) ps` >>
  `EVERY (\i. i.inst_opcode = PHI) (MAP (fix_phi_inst aps) rs) /\
   EVERY (\i. i.inst_opcode <> PHI) (MAP (fix_phi_inst aps) cs ++ tail) /\
   LENGTH rs + LENGTH cs = LENGTH ps` by
    (irule simplifyCfgFixupSemanticsTheory.scfg_fix_phis_prefix_shape >> simp[Abbr `rs`,Abbr `cs`]) >>
  `fb.bb_instructions = MAP (fix_phi_inst aps) rs ++ (MAP (fix_phi_inst aps) cs ++ tail)` by
    (simp[Abbr `fb`] >> irule scfg_fix_phis_partition_instructions >> simp[Abbr `rs`,Abbr `cs`]) >>
  `phi_prefix_length fb.bb_instructions = LENGTH rs` by
    simp[Excl "APPEND_ASSOC",simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append] >>
  `z.vs_inst_idx = LENGTH ps` by simp[Abbr `z`,Abbr `ps`,venomExecProofsTheory.phi_prefix_length_le] >>
  `lookup_block s.vs_current_bb (fix_all_phis f).fn_blocks = SOME fb` by metis_tac[] >>
  `(!j. 0 < j /\ j < LENGTH ys ==> visit_gap_ok $= [] (EL j ys) [] (EL j us))` by
    (rpt strip_tac >> `j < LENGTH us` by simp[] >>
     `?k t. EL j ys = ((p,d,k.inst_id),fix_all_phis f,k,t) /\ t.vs_current_bb = z.vs_current_bb /\ t.vs_inst_idx = z.vs_inst_idx + j` by
       (qunabbrev_tac `ys` >> irule scfg_frame_trace_block_coordinate >> simp[]) >>
     `?k t. EL j us = ((p,d,k.inst_id),f,k,t) /\ t.vs_current_bb = z.vs_current_bb /\ t.vs_inst_idx = z.vs_inst_idx + j` by
       (qunabbrev_tac `us` >> irule scfg_frame_trace_block_coordinate >> simp[]) >>
     `z.vs_inst_idx + j <> LENGTH rs /\ z.vs_inst_idx + j <> phi_prefix_length bb.bb_instructions` by
       (simp[Abbr `z`,simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append] >> decide_tac) >> simp[Excl "APPEND_ASSOC",visit_gap_ok_def,visit_roots_def,block_entry_visit_def,simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append]) >>
  `LENGTH ws = LENGTH cs` by (qpat_assum `MAP _ ws = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >> simp[]) >>
  SUBGOAL_THEN ``(ps:instruction list) = [] \/ ?pr. z.vs_prev_bb = SOME pr /\ MEM pr aps`` assume_tac
  >- (mp_tac (Q.INST [`fn` |-> `f`] scfg_bprefix_incoming) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac
      >- (disj1_tac >> `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
            metis_tac[simplifyCfgFixupSemanticsTheory.scfg_entry_block_no_phi] >>
          simp[Abbr `ps`,venomExecProofsTheory.no_phis_phi_prefix_length_zero]) >>
      disj2_tac >> qexists_tac `pb.bb_label` >> simp[Abbr `aps`,pred_labels_edge]) >>
  `EVERY visit_stutter_ok ws /\ visit_gap_ok $= ws (HD ys) [] (HD us)` by
    (Cases_on `ps = []` >- (gvs[Abbr `rs`,Abbr `cs`] >>
      simp[visit_gap_ok_def,visit_roots_def,block_entry_visit_def,entry_roots_def,
           scfg_phi_roots_append,phis_roots_def] >> metis_tac[scfg_phi_roots_env_corr]) >>
     `?pr. z.vs_prev_bb = SOME pr /\ MEM pr aps` by metis_tac[] >>
     `fn_reachable f bb.bb_label /\ (!pb. MEM pb f.fn_blocks /\ MEM bb.bb_label (bb_succs pb) ==> fn_reachable f pb.bb_label)` by fs[cfgWfTheory.all_reachable_def] >>
     `!h. MEM h ps ==> h.inst_opcode = PHI /\ phi_well_formed h.inst_operands /\
       ALL_DISTINCT (MAP FST (phi_pairs h.inst_operands)) /\
       EVERY (\lbl. ?op0. resolve_phi lbl h.inst_operands = SOME op0) aps` by
       (gen_tac >> strip_tac >> `MEM h bb.bb_instructions` by simp[] >>
        `h.inst_opcode = PHI` by (qpat_assum `EVERY _ ps` (mp_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >> disch_then (qspec_then `h` mp_tac) >> simp[]) >>
        `MEM h (fn_insts f)` by (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
        `inst_wf h` by (qpat_assum `fn_inst_wf f` (mp_tac o REWRITE_RULE [fn_inst_wf_def,EVERY_MEM]) >> disch_then (qspecl_then [`bb`,`h`] mp_tac) >> simp[]) >>
        `phi_well_formed h.inst_operands` by (qpat_x_assum `inst_wf h` mp_tac >> simp[inst_wf_def]) >> simp[] >> qunabbrev_tac `aps` >> irule scfg_reachable_pred_coverage >> metis_tac[]) >>
     SUBGOAL_THEN ``EVERY (\h. (fix_phi_inst aps h).inst_opcode = ASSIGN) ps \/
      EVERY (\h. (fix_phi_inst aps h).inst_opcode = PHI) ps`` strip_assume_tac
     >- (match_mp_tac (Q.INST [`p` |-> `pr`] scfg_phi_uniform_repair) >> simp[] >>
        simp[Abbr `aps`,scfg_pred_labels_distinct])
     >- (`rs = [] /\ cs = ps` by (simp[Abbr `rs`,Abbr `cs`,FILTER_EQ_ID,FILTER_EQ_NIL] >> qpat_x_assum `EVERY (\h. (fix_phi_inst aps h).inst_opcode = ASSIGN) ps` mp_tac >> simp[EVERY_MEM]) >>
         `EVERY (\h. h.inst_opcode <> PHI) fb.bb_instructions` by (simp[EVERY_MAP] >> qpat_x_assum `EVERY (\h. (fix_phi_inst aps h).inst_opcode = ASSIGN) ps` mp_tac >> simp[EVERY_MEM]) >>
         `LIST_REL (\h (e,g,k,t). k = fix_phi_inst aps h /\ lookup_block t.vs_current_bb g.fn_blocks = SOME fb) ps ws` by
           (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
            qpat_assum `frame_visits p _ = ws ++ ys` (fn th => mp_tac (Q.SPECL [`n`,`v with vs_inst_idx := phi_prefix_length fb.bb_instructions`] (Q.INST [`f` |-> `fix_all_phis f`,`b` |-> `fb`,`X` |-> `C`] scfg_frame_trace_block_coordinate)) >> simp[th,EL_APPEND]) >>
            strip_tac >> qpat_assum `MAP _ ws = _` (mp_tac o AP_TERM ``EL n : instruction list -> instruction``) >> simp[EL_MAP]) >>
         conj_tac >- (fs[LIST_REL_EL_EQN,EVERY_EL] >> rpt strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
            pairarg_tac >> simp[visit_stutter_ok_def,dyn_alloc_site_def,memLocDefsTheory.mem_write_ops_def,memLocDefsTheory.mem_read_ops_def] >> metis_tac[]) >>
         simp[] >> match_mp_tac (Q.INST [`bb` |-> `bb`,`bb'` |-> `fb`,`p` |-> `pr`,`ps` |-> `ps`,`rest` |-> `tail`,`actual_preds` |-> `aps`] scfg_phi_repair_gap) >>
         simp[simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append,Abbr `aps`] >>
         qpat_x_assum `EVERY (\h. (fix_phi_inst _ h).inst_opcode = ASSIGN) ps` mp_tac >> simp[EVERY_MEM]) >>
     `cs = [] /\ rs = ps` by (simp[Abbr `rs`,Abbr `cs`,FILTER_EQ_ID,FILTER_EQ_NIL] >> qpat_x_assum `EVERY (\h. (fix_phi_inst aps h).inst_opcode = PHI) ps` mp_tac >> simp[EVERY_MEM]) >>
     `ws = []` by metis_tac[LENGTH_NIL] >>
     simp[Excl "APPEND_ASSOC",visit_gap_ok_def,visit_roots_def,block_entry_visit_def,entry_roots_def,scfg_phi_roots_append] >>
     rpt strip_tac >> `EVERY (\h. h.inst_opcode = PHI /\ phi_well_formed h.inst_operands /\ (fix_phi_inst aps h).inst_opcode = PHI) ps` by (qpat_x_assum `EVERY (\h. (fix_phi_inst aps h).inst_opcode = PHI) ps` mp_tac >> simp[EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >> first_x_assum drule >> simp[] >> metis_tac[]) >>
     simp[scfg_retained_phi_roots,simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append] >> irule scfg_phi_roots_env_corr >> simp[]) >>
  conj_tac >- (mp_tac (BETA_RULE (Q.INST [`pre` |-> `ws`,`vs` |-> `us`,`ws` |-> `ys`] scfg_visit_initial_stutters)) >> impl_tac >- simp[] >> simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality scfg_fix_phi_visit_relation:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==> ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) ==>
  scfg_visit_relation f (fix_all_phis f)
Proof
  BETA_TAC >> strip_tac >> simp[fix_all_phis_entry] >> rpt strip_tac >>
  qexists_tac `n` >> fs[trace_function_def,fn_entry_state_def] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[venomStateTheory.venom_state_component_equality] >> simp[] >>
  mp_tac (Q.INST [`p` |-> `[]`,`s0` |-> `s`,`C` |-> `C`] scfg_fix_phi_visit_fold) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >- simp[fn_entry_state_def] >>
     qx_genl_tac [`q`,`bb`,`fuel`,`d`] >> strip_tac >>
     mp_tac (Q.INST [`p` |-> `[]`,`s0` |-> `s`,`s` |-> `q`] scfg_fix_phi_block_visit_map) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[fn_entry_state_def]) >>
     disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`n`,`0`,`s`] mp_tac) >> simp[scfg_bprefix_rules,fix_all_phis_entry] >> `s with vs_current_bb := s.vs_current_bb = s` by simp[venomStateTheory.venom_state_component_equality] >> simp[]
QED


Triviality scfg_visit_repair_normal:
  scfg_visit_static f ==>
  scfg_visit_normal (fix_all_phis (remove_unreachable_blocks f))
Proof
  BETA_TAC >> strip_tac >>
  fs[scfg_reachuses_inv_def] >>
  `f.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  qabbrev_tac `pruned = remove_unreachable_blocks f` >>
  `wf_function pruned /\ fn_inst_wf pruned /\ first_block_no_preds pruned /\
   scfg_phi_safe pruned /\ fn_defs_reach_uses pruned /\ scfg_jnz_condition_ok pruned /\
   all_reachable pruned` by
    (simp[Abbr `pruned`] >> rpt conj_tac
     >- simp[remove_unreachable_blocks_wf]
     >- simp[remove_unreachable_blocks_fn_inst_wf]
     >- simp[simplifyCfgGraphShapeTheory.remove_unreachable_blocks_first_no_preds]
     >- simp[remove_unreachable_blocks_phi_safe]
     >- simp[simplifyCfgDataflowTheory.remove_unreachable_blocks_defs_reach_uses]
     >- simp[remove_unreachable_blocks_jnz_condition_ok] >>
     simp[remove_unreachable_blocks_reachable]) >>
  `!i. MEM i (fn_insts pruned) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (simp[Abbr `pruned`] >>
     match_mp_tac (BETA_RULE simplifyCfgPhiLabelsTheory.remove_unreachable_blocks_phi_distinct) >>
     fs[unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >> rpt strip_tac >> res_tac) >>
  `!i. MEM i (fn_insts (fix_all_phis pruned)) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (match_mp_tac (BETA_RULE simplifyCfgPhiLabelsTheory.fix_all_phis_phi_distinct) >>
     fs[fn_inst_wf_def,EVERY_MEM,unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >>
     rpt strip_tac >> res_tac) >>
  SUBGOAL_THEN (Term `scfg_table_protection (fix_all_phis (remove_unreachable_blocks f))`) assume_tac
  >- (mp_tac (BETA_RULE scfg_fixup_table_protection) >>
      impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
        qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
      BETA_TAC >> disch_then ACCEPT_TAC) >>
  `EVERY o2_label_positions_ok (fn_insts (fix_all_phis pruned))` by
    (simp[Abbr `pruned`] >>
     metis_tac[fix_all_phis_o2_label_positions_ok,remove_unreachable_blocks_o2_label_positions_ok]) >>
  `scfg_reachuses_inv (fix_all_phis pruned)` by
    (simp[scfg_reachuses_inv_def] >> rpt conj_tac
     >- simp[fix_all_phis_wf]
     >- simp[fix_all_phis_fn_inst_wf]
     >- simp[fix_all_phis_first_block_no_preds]
     >- simp[simplifyCfgRepairDataflowTheory.fix_all_phis_phi_safe]
     >- simp[simplifyCfgRepairDataflowTheory.fix_all_phis_defs_reach_uses] >>
     simp[fix_all_phis_jnz_condition_ok]) >>
  qunabbrev_tac `pruned` >>
  fs[scfg_reachuses_inv_def,unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS,fix_all_phis_all_reachable,
     fix_all_phis_phi_labels_preds,simplifyCfgPhiPredsTheory.fix_all_phis_phi_preds] >>
  qexists_tac `P'` >> simp[] >> rpt strip_tac >> res_tac
QED

(* What a relation between a function and a later form of it needs for the PHI
   repair and for the collapse.  The last two clauses are the conclusions of
   scfg_visit_chain_clause_rel and scfg_visit_bypass_clause_rel. *)
Overload scfg_repair_closed[local] = Term `\V.
  (!f g h. V f g /\ V g h ==> V f h) /\
  (!f. wf_function f /\ fn_inst_wf f ==> V f (remove_unreachable_blocks f)) /\
  (!f. wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
       all_reachable f /\
       (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
            ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) ==>
       V f (fix_all_phis f))`
Overload scfg_collapse_closed[local] = Term `\V.
  (!f. V f f) /\
  (!f g a b. scfg_visit_normal g /\ V f g /\
     lookup_block a.bb_label g.fn_blocks = SOME a /\
     lookup_block b.bb_label g.fn_blocks = SOME b /\ can_merge_blocks g a b ==>
     scfg_visit_normal (scfg_chain g a b) /\ V f (scfg_chain g a b)) /\
  (!f g h a lm lm' succs. scfg_visit_normal g /\ V f g /\
     lookup_block a.bb_label g.fn_blocks = SOME a /\
     try_bypass g lm a succs = (h,lm',T) ==>
     scfg_visit_normal h /\ V f h)`

(* Wide form of scfg_visit_phi_repair. *)
Theorem scfg_visit_phi_repair_rel:
  scfg_repair_closed V /\ scfg_visit_static f ==>
  scfg_visit_normal (fix_all_phis (remove_unreachable_blocks f)) /\
  V f (fix_all_phis (remove_unreachable_blocks f))
Proof
  disch_then (CONJUNCTS_THEN2 strip_assume_tac assume_tac) >> conj_tac
  >- (match_mp_tac scfg_visit_repair_normal >> first_assum ACCEPT_TAC) >> pop_assum strip_assume_tac >>
  `wf_function f /\ fn_inst_wf f /\ scfg_phi_safe f /\ fn_defs_reach_uses f` by fs[scfg_reachuses_inv_def] >>
  `!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
    ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (fs[unitLabelMapIdentityTheory.fn_insts_MEM,PULL_EXISTS] >> rpt strip_tac >> res_tac) >>
  qpat_assum `!f g h. _` (qspec_then `f` (qspec_then `remove_unreachable_blocks f` match_mp_tac)) >>
  conj_tac >- (first_x_assum irule >> simp[]) >>
  first_x_assum irule >>
  simp[remove_unreachable_blocks_wf,remove_unreachable_blocks_fn_inst_wf,
    remove_unreachable_blocks_reachable,simplify_cfg_fn_ok_phi_safe,
    remove_unreachable_blocks_phi_safe,simplifyCfgDataflowTheory.remove_unreachable_blocks_defs_reach_uses] >>
  metis_tac[BETA_RULE simplifyCfgPhiLabelsTheory.remove_unreachable_blocks_phi_distinct]
QED

Theorem scfg_visit_phi_repair:
  scfg_visit_static f ==>
  scfg_visit_normal (fix_all_phis (remove_unreachable_blocks f)) /\
  scfg_visit_relation f (fix_all_phis (remove_unreachable_blocks f))
Proof
  disch_tac >> match_mp_tac (BETA_RULE (Q.INST [`V` |-> `scfg_visit_relation`] scfg_visit_phi_repair_rel)) >>
  rpt (FIRST (map (MATCH_ACCEPT_TAC o GEN_ALL o BETA_RULE)
    [scfg_visit_relation_trans,scfg_restriction_visit_relation,scfg_fix_phi_visit_relation,
     scfg_visit_relation_refl,scfg_visit_chain_clause,scfg_visit_bypass_clause]) ORELSE first_assum ACCEPT_TAC ORELSE conj_tac) >> asm_rewrite_tac[]
QED

(* Wide form of scfg_visit_collapse. *)
Theorem scfg_visit_collapse_rel:
  scfg_collapse_closed V /\ scfg_visit_normal f ==>
  scfg_visit_normal (FST (collapse_dfs f lm vis lbl)) /\
  V f (FST (collapse_dfs f lm vis lbl))
Proof
  disch_then (CONJUNCTS_THEN2 strip_assume_tac assume_tac) >>
  mp_tac (BETA_RULE (Q.SPEC `\g. scfg_visit_normal g /\ V (f:ir_function) g`
    collapse_property_joint)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> disch_tac >> pure_rewrite_tac[GSYM scfg_chain_def] >>
          qpat_assum `!f g a b. _ ==> _` (mp_tac o Q.SPECL [`f`,`func`,`a`,`b`]) >>
          impl_tac >- (pop_assum (mp_tac o BETA_RULE) >> pure_rewrite_tac[GSYM CONJ_ASSOC] >> disch_then ACCEPT_TAC) >> BETA_TAC >> disch_then ACCEPT_TAC) >>
      rpt gen_tac >> disch_tac >>
      qpat_assum `!f g h a lm lm2 succs. _ ==> _` (mp_tac o Q.SPECL [`f`,`func`,`func'`,`a`,`lm`,`lm'`,`succs`]) >>
      impl_tac >- (pop_assum (mp_tac o BETA_RULE) >> pure_rewrite_tac[GSYM CONJ_ASSOC] >> disch_then ACCEPT_TAC) >> BETA_TAC >> disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`f`,`lm`,`vis`,`lbl`] mp_tac o CONJUNCT1) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> first_x_assum MATCH_ACCEPT_TAC) >>
  simp[]
QED

Triviality scfg_visit_collapse:
  scfg_visit_normal f ==>
  scfg_visit_normal (FST (collapse_dfs f lm vis lbl)) /\
  scfg_visit_relation f (FST (collapse_dfs f lm vis lbl))
Proof
  disch_tac >> match_mp_tac (BETA_RULE (Q.INST [`V` |-> `scfg_visit_relation`] scfg_visit_collapse_rel)) >>
  rpt (FIRST (map (MATCH_ACCEPT_TAC o GEN_ALL o BETA_RULE)
    [scfg_visit_relation_trans,scfg_restriction_visit_relation,scfg_fix_phi_visit_relation,
     scfg_visit_relation_refl,scfg_visit_chain_clause,scfg_visit_bypass_clause]) ORELSE first_assum ACCEPT_TAC ORELSE conj_tac) >> asm_rewrite_tac[]
QED

(* Wide form of scfg_visit_round. *)
Theorem scfg_visit_round_rel:
  scfg_repair_closed V /\ scfg_collapse_closed V /\ scfg_visit_static f ==>
  scfg_visit_static (FST (simplify_cfg_round_with_labels f)) /\
  V f (FST (simplify_cfg_round_with_labels f))
Proof
  strip_tac >>
  `wf_function f` by metis_tac[scfg_reachuses_inv_def] >>
  qabbrev_tac `pre = fix_all_phis (remove_unreachable_blocks f)` >>
  SUBGOAL_THEN (Term `scfg_visit_normal pre /\ V (f:ir_function) (pre:ir_function)`)
    (CONJUNCTS_THEN2 assume_tac assume_tac)
  >- (qunabbrev_tac `pre` >> match_mp_tac scfg_visit_phi_repair_rel >> rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >> qexists_tac `P` >> asm_rewrite_tac[]) >>
  Cases_on `fn_entry_label f`
  >- (Cases_on `f.fn_blocks` >> fs[wf_function_def,fn_has_entry_def,venomInstTheory.fn_entry_label_def,venomInstTheory.entry_block_def]) >>
  rename1 `fn_entry_label f = SOME entry` >>
  Cases_on `collapse_dfs pre [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs pre [] [] entry = (post,lm,vis)` >>
  SUBGOAL_THEN (Term `scfg_visit_normal post /\ V (pre:ir_function) (post:ir_function)`)
    (CONJUNCTS_THEN2 assume_tac assume_tac)
  >- (mp_tac (Q.INST [`f` |-> `pre:ir_function`,`lm` |-> `[]`,`vis` |-> `[]`,`lbl` |-> `entry`]
      scfg_visit_collapse_rel) >> impl_tac >- (rpt (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
      qpat_assum `collapse_dfs pre [] [] entry = _`
        (fn th => pure_rewrite_tac[th,pairTheory.FST]) >> disch_then ACCEPT_TAC) >>
  `subst_block_labels_fn lm post = post` by
    (qpat_assum `scfg_visit_normal pre` (strip_assume_tac o BETA_RULE) >>
     qpat_assum `scfg_visit_normal post` (strip_assume_tac o BETA_RULE) >>
     `ALL_DISTINCT (fn_labels pre)` by
       (qpat_assum `scfg_reachuses_inv pre`
          (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [wf_function_def] o
           CONJUNCT1 o PURE_REWRITE_RULE [scfg_reachuses_inv_def])) >>
     `!l. MEM l (fn_labels post) ==> ~MEM l (MAP FST lm)` by
       (match_mp_tac (Q.INST [`fn` |-> `pre`,`lbl` |-> `entry`,
          `visited` |-> `[]`,`visited'` |-> `vis`]
          simplifyCfgStructTheory.collapse_dfs_sources_absent) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     irule subst_block_labels_fn_inactive >>
     qpat_assum `scfg_reachuses_inv post`
       (strip_assume_tac o PURE_REWRITE_RULE [scfg_reachuses_inv_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `FST (simplify_cfg_round_with_labels f) = fix_all_phis (remove_unreachable_blocks post)` by
    (pure_rewrite_tac[simplify_cfg_round_with_labels_def] >>
     qpat_assum `Abbrev (pre = _)`
       (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`f` |-> `post`] scfg_visit_phi_repair_rel) >>
  impl_tac >- (conj_tac >- (rpt (first_assum ACCEPT_TAC ORELSE conj_tac)) >> qpat_assum `scfg_visit_normal post`
    (ACCEPT_TAC o MATCH_MP (BETA_RULE scfg_visit_normal_static))) >>
  disch_then (fn th => conj_tac >-
    ACCEPT_TAC (MATCH_MP (BETA_RULE scfg_visit_normal_static) (CONJUNCT1 th)) >>
    assume_tac (CONJUNCT2 th)) >>
  qpat_assum `!f g h. V f g /\ V g h ==> V f h` (fn tr => mp_tac (Q.SPECL [`f`,`post`,`fix_all_phis (remove_unreachable_blocks post)`] tr)) >>
  impl_tac >- (conj_tac >-
    (qpat_assum `!f g h. V f g /\ V g h ==> V f h` (fn tr => mp_tac (Q.SPECL [`f`,`pre`,`post`] tr)) >>
     impl_tac >- (conj_tac >> qpat_assum `fn_entry_label f = SOME entry`
       (fn th => pure_rewrite_tac[th]) >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
    first_assum ACCEPT_TAC) >>
  qpat_assum `fn_entry_label f = SOME entry` (fn th => pure_rewrite_tac[th]) >>
  disch_then ACCEPT_TAC
QED

Triviality scfg_visit_round:
  scfg_visit_static f ==>
  scfg_visit_static (FST (simplify_cfg_round_with_labels f)) /\
  scfg_visit_relation f (FST (simplify_cfg_round_with_labels f))
Proof
  disch_tac >> match_mp_tac (BETA_RULE (Q.INST [`V` |-> `scfg_visit_relation`] scfg_visit_round_rel)) >>
  rpt (FIRST (map (MATCH_ACCEPT_TAC o GEN_ALL o BETA_RULE)
    [scfg_visit_relation_trans,scfg_restriction_visit_relation,scfg_fix_phi_visit_relation,
     scfg_visit_relation_refl,scfg_visit_chain_clause,scfg_visit_bypass_clause]) ORELSE first_assum ACCEPT_TAC ORELSE conj_tac) >> asm_rewrite_tac[]
QED

(* Wide form of scfg_visit_iter. *)
Theorem scfg_visit_iter_rel:
  scfg_repair_closed V /\ scfg_collapse_closed V ==>
  !n f. scfg_visit_static f ==>
  V f (FST (simplify_cfg_iter_with_labels n f))
Proof
  strip_tac >> Induct >- asm_rewrite_tac[simplify_cfg_iter_with_labels_def,pairTheory.FST] >>
  gen_tac >> disch_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (mid,lm)` >>
  Cases_on `mid.fn_blocks = f.fn_blocks`
  >- (qpat_assum `simplify_cfg_round_with_labels f = _` (fn th => pure_once_rewrite_tac[simplify_cfg_iter_with_labels_def] >> pure_rewrite_tac[th,LET_THM,pairTheory.FST,pairTheory.SND] >> BETA_TAC) >> pure_rewrite_tac[pairTheory.UNCURRY_DEF,pairTheory.FST,pairTheory.SND] >> BETA_TAC >> asm_rewrite_tac[] >> first_assum MATCH_ACCEPT_TAC) >>
  SUBGOAL_THEN (Term `scfg_visit_static mid /\ V (f:ir_function) (mid:ir_function)`)
    (CONJUNCTS_THEN2 assume_tac assume_tac)
  >- (mp_tac (Q.INST [`f` |-> `f`] scfg_visit_round_rel) >> impl_tac >- (rpt (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
      qpat_assum `simplify_cfg_round_with_labels f = _`
        (fn th => pure_rewrite_tac[th,pairTheory.FST]) >> disch_then ACCEPT_TAC) >>
  SUBGOAL_THEN (Term `(V:ir_function -> ir_function -> bool) (mid:ir_function) (FST (simplify_cfg_iter_with_labels n mid))`) assume_tac
  >- (qpat_assum `!g. scfg_visit_static g ==> _` (qspec_then `mid` match_mp_tac) >> first_assum ACCEPT_TAC) >>
  `FST (simplify_cfg_iter_with_labels (SUC n) f) =
   FST (simplify_cfg_iter_with_labels n mid)` by
    (qpat_assum `simplify_cfg_round_with_labels f = _` (fn th => pure_once_rewrite_tac[simplify_cfg_iter_with_labels_def] >> pure_rewrite_tac[th,LET_THM,pairTheory.UNCURRY_DEF,pairTheory.FST,pairTheory.SND] >> BETA_TAC) >>
     Cases_on `simplify_cfg_iter_with_labels n mid` >> simp[]) >>
  pop_assum SUBST1_TAC >>
  qpat_assum `!f g h. V f g /\ V g h ==> V f h` (fn tr => match_mp_tac (Q.SPECL [`f`,`mid`,`FST (simplify_cfg_iter_with_labels n mid)`] tr)) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality scfg_visit_iter:
  !n f. scfg_visit_static f ==>
  scfg_visit_relation f (FST (simplify_cfg_iter_with_labels n f))
Proof
  match_mp_tac (BETA_RULE (Q.INST [`V` |-> `scfg_visit_relation`] scfg_visit_iter_rel)) >>
  rpt (FIRST (map (MATCH_ACCEPT_TAC o GEN_ALL o BETA_RULE)
    [scfg_visit_relation_trans,scfg_restriction_visit_relation,scfg_fix_phi_visit_relation,
     scfg_visit_relation_refl,scfg_visit_chain_clause,scfg_visit_bypass_clause]) ORELSE first_assum ACCEPT_TAC ORELSE conj_tac) >> asm_rewrite_tac[]
QED

(* Wide form of the part of scfg_dyn_visit_sim before the change of context:
   the step's shape gives scfg_visit_static and the iteration. *)
Theorem scfg_visit_pass_step_rel:
  scfg_repair_closed V /\ scfg_collapse_closed V /\
  fn_pass_step rpolicy (CFP_Simple VP_SimplifyCFG) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ simplify_cfg_fn_ok f /\ fn_phis_cover_preds f /\
  (!bb inst. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
             inst.inst_opcode = PHI ==>
             ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands))) /\
  scfg_djmp_inv F f ==>
  V f f'
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac strip_assume_tac)) >>
  `f' = simplify_cfg_fn f` by metis_tac[simplify_cfg_pass_step_function] >>
  qpat_x_assum `o1_fn_shape_at _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [o1_fn_shape_at_def,fn_shape_ok_at_def]) >>
  `EVERY o2_label_positions_ok (fn_insts f)` by
    (qpat_assum `EVERY (inst_shape_ok_at ShapeO2) _` mp_tac >>
     PURE_REWRITE_TAC [EVERY_MEM,inst_shape_ok_at_def] >>
     rpt strip_tac >>
     qpat_x_assum `!e. MEM e (fn_insts f) ==> _ /\ _ /\ _`
       (drule_then strip_assume_tac) >>
     first_assum ACCEPT_TAC) >>
  `scfg_reachuses_inv f` by
    (qpat_assum `simplify_cfg_fn_ok f` (strip_assume_tac o REWRITE_RULE [simplify_cfg_fn_ok_phi_safe]) >>
     PURE_REWRITE_TAC [scfg_reachuses_inv_def] >>
     rpt (conj_tac ORELSE first_assum ACCEPT_TAC) >>
     irule o2_label_positions_ok_jnz_condition_ok >> first_assum ACCEPT_TAC) >>
  SUBGOAL_THEN (Term `scfg_table_protection f`) assume_tac
  >- (match_mp_tac (Q.INST [`local` |-> `F`] scfg_djmp_inv_table_protection) >> first_assum ACCEPT_TAC) >>
  SUBGOAL_THEN (Term `(V:ir_function -> ir_function -> bool) f f'`) assume_tac
  >- (qpat_assum `f' = simplify_cfg_fn f`
       (fn th => pure_rewrite_tac[th,simplify_cfg_fn_def,simplify_cfg_fn_with_labels_def]) >>
      mp_tac scfg_visit_iter_rel >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (match_mp_tac o SPEC_ALL) >> BETA_TAC >>
      rpt (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  first_assum ACCEPT_TAC
QED

(* Compose the elementary visit relations through the landed O2 collapse. *)
Theorem scfg_dyn_visit_sim:
  fn_pass_step rpolicy (CFP_Simple VP_SimplifyCFG) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ simplify_cfg_fn_ok f /\ fn_phis_cover_preds f /\
  (!bb inst. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
             inst.inst_opcode = PHI ==>
             ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands))) /\
  scfg_djmp_inv F f /\
  fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' ==>
  !fuel'. ?fuel St m.
    dyn_visit_sim $= St m (frame_visits [] (trace_function fuel X f s))
      (frame_visits [] (trace_function fuel' X' f' s))
Proof
  strip_tac >>
  `scfg_visit_relation f f'` by (
  match_mp_tac (BETA_RULE (Q.INST [`V` |-> `scfg_visit_relation`] scfg_visit_pass_step_rel)) >>
  rpt (FIRST (map (MATCH_ACCEPT_TAC o GEN_ALL o BETA_RULE)
    [scfg_visit_relation_trans,scfg_restriction_visit_relation,scfg_fix_phi_visit_relation,
     scfg_visit_relation_refl,scfg_visit_chain_clause,scfg_visit_bypass_clause]) ORELSE first_assum ACCEPT_TAC ORELSE conj_tac) >> asm_rewrite_tac[]) >>
  gen_tac >>
  `frame_visits [] (trace_function fuel' X' f' s) =
   frame_visits [] (trace_function fuel' X f' s)` by
    metis_tac[scfg_frame_trace_ctx_agree] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `!C s n. fn_entry_state f s ==> _` mp_tac >>
  disch_then (qspecl_then [`X`,`s`,`fuel'`] mp_tac) >> simp[] >>
  BETA_TAC >> metis_tac[]
QED
