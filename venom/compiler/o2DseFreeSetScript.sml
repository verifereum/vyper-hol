Theory o2DseFreeSet
Ancestors
  o2DseKeptStepTaint o2DseAccessSupplier o2DseOneStore
  o2PtrRow loadElimDynArith o2DynRootsDefs frameExecutionHistory
  ptrDiscipline deadStoreElimDefs deadStoreElimRefDefs o2PassContract o1PassContract
  dftGasFromListTraceDefs unitMemInv venomState pred_set finite_map list
  basePtrProofs arithmetic rich_list o2DseStale decodeStopReach venomWf

(* ===== S1, the pending invariant ===== *)

Definition dse_latest_events_def:
  dse_latest_events fn h j events <=>
    !aid. case events aid of
            NONE => allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
                    !k. k < j ==> (FST (EL k h)).inst_id <> aid
          | SOME i => allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
                      i < j /\ (FST (EL i h)).inst_id = aid /\
                      !k. i < k /\ k < j ==> (FST (EL k h)).inst_id <> aid
End

Definition dse_entry_dead_def:
  dse_entry_dead cfg bp dead_ids fn h s (loc,(a,n)) <=>
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    (!m. loc.ml_size = SOME m ==> n = m) /\
    ?j bbj events.
      let id = (FST (EL j h)).inst_id in
      j < LENGTH h /\
      lookup_block (SND (EL j h)).vs_current_bb fn.fn_blocks = SOME bbj /\
      (SND (EL j h)).vs_inst_idx < LENGTH bbj.bb_instructions /\
      FST (EL j h) = EL (SND (EL j h)).vs_inst_idx bbj.bb_instructions /\
      id IN dead_ids /\
      is_memory_def_opcode AddrSp_Memory (FST (EL j h)).inst_opcode /\
      ~dse_mem_def_live_with_rerun cfg FEMPTY bp loc AddrSp_Memory fn bbj
         (SND (EL j h)).vs_inst_idx /\
      dse_latest_events fn h j events /\
      dse_region_matches_history h events loc (SND (EL j h)) a n /\
      ((!k. j < k /\ SUC k < LENGTH h ==>
            ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
               (FST (EL k h))) /\
       (!aid k. dse_dynamic_root fn loc = SOME aid /\ j < k /\ k < LENGTH h ==>
                (FST (EL k h)).inst_id <> aid) /\
       (?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
             dse_suffix_dead_except cfg FEMPTY bp loc id AddrSp_Memory fn bb
               s.vs_inst_idx) \/
       ?aid r rbb.
         dse_dynamic_root fn loc = SOME aid /\
         j < r /\ r < LENGTH h /\ (FST (EL r h)).inst_id = aid /\
         (!k. j < k /\ k < r ==> (FST (EL k h)).inst_id <> aid) /\
         (!k. j < k /\ k < r ==>
              ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
                 (FST (EL k h))) /\
         lookup_block (SND (EL r h)).vs_current_bb fn.fn_blocks = SOME rbb /\
         ~dse_read_reachable cfg FEMPTY bp loc AddrSp_Memory fn id rbb
            (SND (EL r h)).vs_inst_idx)
End

Definition dse_pending_hist_def:
  dse_pending_hist cfg bp dead_ids fn h s P <=>
    EVERY (dse_entry_dead cfg bp dead_ids fn h s) P
End

Theorem dse_saved_entry_append:
  j < LENGTH h /\ dse_latest_events fn h j events /\
  dse_region_matches_history h events loc (SND (EL j h)) a n ==>
  dse_latest_events fn (h ++ rest) j events /\
  dse_region_matches_history (h ++ rest) events loc
    (SND (EL j (h ++ rest))) a n
Proof
  strip_tac >> simp[EL_APPEND1] >> conj_tac
  >- (fs[dse_latest_events_def] >> gen_tac >>
      first_x_assum (qspec_then `aid` mp_tac) >>
      Cases_on `events aid` >> simp[] >> rpt strip_tac >>
      imp_res_tac LESS_TRANS >> fs[EL_APPEND1] >>
      res_tac >> metis_tac[LESS_EQ_REFL]) >>
  rename1 `dse_region_matches_history h events loc saved a n` >>
  Cases_on `loc.ml_alloca` >> fs[dse_region_matches_history_def] >>
  rename1 `loc.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
  gvs[] >> strip_tac >>
  rename1 `loc.ml_alloca = SOME (Allocation aid)` >>
  qpat_x_assum `n <> 0 ==> _` drule >> strip_tac >>
  qexistsl_tac [`b`, `sz`] >> simp[] >>
  Cases_on `events aid` >>
  fs[dse_root_region_def, bp_root_base_def, bp_dynamic_root_event_def] >>
  gvs[EL_APPEND1] >> metis_tac[]
QED

(* ===== The third clause of the free set ===== *)

(* The site a history point runs, if any: the root-event statement's
   dyn_alloc_site for DALLOCA (o2_ptr_ok bans BUMP), and for a static
   ALLOCA its one run, the visit that finds its id unallocated, with the
   site the frame's map holds now. *)
Overload dse_site_run =
  ``\s (p:instruction # venom_state).
      if (FST p).inst_opcode = ALLOCA /\
         (FST p).inst_id NOTIN FDOM (SND p).vs_allocas
      then FLOOKUP s.vs_allocas (FST p).inst_id
      else dyn_alloc_site (FST p) (SND p)``

(* Every free byte lies in the span of a pending entry whose store, at
   history index j, came after the latest run of each site whose latest run
   holds the byte.  Runs are executed points of h (SUC k < LENGTH h): h's
   last point is the current instruction, not yet run. *)
Definition dse_free_fresh_def:
  dse_free_fresh fn dead_ids h s P Fr <=>
    !i. i IN Fr ==>
      ?loc a n j.
        MEM (loc,(a,n)) P /\ a <= i /\ i < a + n /\
        SUC j < LENGTH h /\ (FST (EL j h)).inst_id IN dead_ids /\
        MEM (a,n) (source_memory_write_ranges (FST (EL j h)) (SND (EL j h))) /\
        (?events.
           dse_latest_events fn h j events /\
           dse_region_matches_history h events loc (SND (EL j h)) a n) /\
        (!aid. dse_dynamic_root fn loc = SOME aid ==>
          ?ops v w. mem_write_ops (FST (EL j h)) = SOME ops /\ ops.iao_ofst = Var v /\
            bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v =
              [Ptr (Allocation aid) loc.ml_offset] /\
            ~bp_may_include_untracked_root (dfg_build_function fn)
              (bp_analyze (cfg_analyze fn) fn) [] v /\
            lookup_var v (SND (EL j h)) = SOME w /\ a = w2n w) /\
        !k b z.
          SUC k < LENGTH h /\ dse_site_run s (EL k h) = SOME (b,z) /\
          b <= i /\ i < b + z /\
          (!k'. k < k' /\ SUC k' < LENGTH h /\
                (FST (EL k' h)).inst_id = (FST (EL k h)).inst_id ==>
                dse_site_run s (EL k' h) = NONE) ==>
          k < j
End

Theorem dse_free_fresh_mask:
  dse_free_fresh fn dead_ids h s P Fr ==>
  Fr SUBSET {i | ?loc a n. MEM (loc,(a,n)) P /\ a <= i /\ i < a + n}
Proof
  rw[dse_free_fresh_def, SUBSET_DEF] >> res_tac >> metis_tac[]
QED
