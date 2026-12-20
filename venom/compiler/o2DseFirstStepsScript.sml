Theory o2DseFirstSteps
Ancestors
  o2DseFreeSet o2DynRootsDefs ptrDiscipline codegenRel venomMemProps
  frameExecutionHistory frameRawProjection unitMemInv unitTransformDefs
  dftPacketShapeFacts contextRawReachable
  venomExecSemantics venomLayout venomState words pred_set finite_map list rich_list
  fmpAlignment[qualified]

Theorem dse_free_fresh_step:
  dse_free_fresh fn dead_ids h s P Fr /\ h <> [] /\ LAST h = (inst,s) /\
  (!e. MEM e P' ==> MEM e P) /\
  (!loc a n i. MEM (loc,(a,n)) P /\ ~MEM (loc,(a,n)) P' /\
               a <= i /\ i < a + n ==> i IN Wr) /\
  (!b z i. dse_site_run s1 (inst,s) = SOME (b,z) /\ b <= i /\ i < b + z ==>
           i IN Tm) /\
  (!k. SUC k < LENGTH h /\
       dse_site_run s1 (EL k h) <> dse_site_run s (EL k h) ==>
       (FST (EL k h)).inst_id = inst.inst_id /\
       IS_SOME (dse_site_run s1 (inst,s))) ==>
  dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' ((Fr DIFF Wr) DIFF Tm)
Proof
  simp[dse_free_fresh_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  qexistsl [`loc`, `a`, `n`, `j`] >>
  `j < LENGTH h /\ PRE (LENGTH h) < LENGTH h` by
    (Cases_on `h` >> gvs[]) >>
  simp[EL_APPEND1] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (qexists_tac `events` >>
    drule_all_then mp_tac dse_saved_entry_append >> simp[EL_APPEND1]) >>
  rpt strip_tac >>
  `EL (PRE (LENGTH h)) h = (inst,s)` by (Cases_on `h` >> gvs[LAST_EL]) >>
  Cases_on `k = PRE (LENGTH h)`
  >- (qpat_x_assum `_ = SOME (b,z)` mp_tac >> simp[EL_APPEND1] >>
      metis_tac[]) >>
  `SUC k < LENGTH h /\ k < PRE (LENGTH h)` by decide_tac >>
  qpat_x_assum `_ = SOME (b,z)` mp_tac >> simp[EL_APPEND1] >> strip_tac >>
  `!k'. k < k' /\ SUC k' < LENGTH h /\
        (FST (EL k' h)).inst_id = (FST (EL k h)).inst_id ==>
        dse_site_run s1 (EL k' h) = NONE` by
    (BETA_TAC >> rpt strip_tac >>
     qpat_assum `!k'. k < k' /\ SUC k' < LENGTH h + 1 /\ _ ==> _`
       (qspec_then `k'` mp_tac) >> gvs[EL_APPEND1]) >>
  `(FST (EL k h)).inst_id = inst.inst_id ==>
   dse_site_run s1 (inst,s) = NONE` by
    (BETA_TAC >> rpt strip_tac >>
     qpat_assum `!k'. k < k' /\ SUC k' < LENGTH h + 1 /\ _ ==> _`
       (qspec_then `PRE (LENGTH h)` mp_tac) >>
     gvs[EL_APPEND1]) >>
  RULE_ASSUM_TAC (REWRITE_RULE [pairTheory.FST, pairTheory.SND] o BETA_RULE) >>
  `dse_site_run s1 (EL k h) = dse_site_run s (EL k h)` by
    (BETA_TAC >> CCONTR_TAC >>
     qpat_x_assum `!k. SUC k < LENGTH h /\ _ ==> _`
       (qspec_then `k` mp_tac) >>
     simp[] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!k'. k < k' /\ SUC k' < LENGTH h /\
        (FST (EL k' h)).inst_id = (FST (EL k h)).inst_id ==>
        dse_site_run s (EL k' h) = NONE` by
    (BETA_TAC >> rpt strip_tac >>
     `dse_site_run s1 (EL k' h) = dse_site_run s (EL k' h)` by
       (BETA_TAC >> CCONTR_TAC >>
        qpat_x_assum `!k. SUC k < LENGTH h /\ _ ==> _`
          (qspec_then `k'` mp_tac) >>
        simp[] >> metis_tac[]) >>
     RULE_ASSUM_TAC BETA_RULE >>
     metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `!k b z. _` (qspecl_then [`k`, `b`, `z`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  simp[]
QED

(* An allocation writes no memory, so its new site lies in the step's
   memory taint. *)
Theorem dse_alloc_new_site_tainted[local]:
  source_memory_write_ranges inst s = [] /\
  (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA) /\
  i IN new_site_bytes s s' ==>
  i IN (step_taint inst s s' tn).t_mem
Proof
  rw[step_taint_def, mem_taint_def, step_writes_def, range_bytes_def]
QED

(* Every point of a frame history is raw-reachable, the saved histories'
   too, so the packaged memory fact holds at each.  Points before the last
   are runs already taken; the last is the current state. *)
Theorem every_front_last[local]:
  h <> [] /\ EVERY P (FRONT h) /\ P (LAST h) ==> EVERY P h
Proof
  rpt strip_tac >> `h = SNOC (LAST h) (FRONT h)` by simp[SNOC_LAST_FRONT] >>
  pop_assum SUBST1_TAC >> simp[EVERY_SNOC]
QED

Theorem frame_history_raw_reachable_points[local]:
  !vs0 ctx stk PG G tn fn inst s hs h.
    frame_history vs0 ctx stk PG G tn fn inst s hs h ==>
    EVERY wf_function ctx.ctx_functions ==>
    EVERY (\p. raw_reachable vs0 ctx fn (FST p) (SND p)) (FRONT h) /\
    LIST_REL (\f h0. EVERY (\p. raw_reachable vs0 ctx f.cf_fn (FST p) (SND p)) h0)
      stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> disch_tac >> fs[FRONT_APPEND, FRONT_DEF] >>
  drule frame_history_current_endpoint >> strip_tac >>
  drule frame_history_erasure >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  irule every_front_last >> gvs[]
QED

Theorem frame_history_dalloca_no_wrap:
  o1_ctx_shape_at shape ctx /\ mem_inv raw_mem_ok ctx vs0 /\
  frame_history vs0 ctx stk PG G tn fn inst s hs h /\ MEM p h ==>
  dalloca_no_wrap (FST p) (SND p)
Proof
  strip_tac >>
  `EVERY wf_function ctx.ctx_functions` by
    (simp[EVERY_MEM] >> metis_tac[dft_packet_shape_member_wf]) >>
  drule frame_history_raw_reachable_points >> simp[] >> strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  drule frame_history_erasure >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `EVERY (\p. raw_reachable vs0 ctx fn (FST p) (SND p)) h` by
    (irule every_front_last >> gvs[]) >>
  fs[EVERY_MEM] >> res_tac >>
  metis_tac[mem_inv_raw_reachable, raw_mem_ok_def]
QED

(* A kept DALLOCA: its new site is tainted whole.  The site does not wrap,
   by the packaged memory fact at the visited state. *)
Theorem dse_free_fresh_dalloca_step:
  frame_history vs0 ctx stk PG G tn fn inst s hs h /\
  o1_ctx_shape_at ShapeO2 ctx /\ mem_inv raw_mem_ok ctx vs0 /\
  dse_free_fresh fn dead_ids h s P Fr /\
  inst.inst_opcode = DALLOCA /\ step_inst_base inst s = OK s' /\
  s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
  dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P
    ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
     (step_taint inst s s' tn).t_mem)
Proof
  strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  `dalloca_no_wrap inst s` by
    (`MEM (inst,s) h` by metis_tac[MEM_LAST_NOT_NIL] >>
     drule_all frame_history_dalloca_no_wrap >> simp[]) >>
  `s'.vs_allocas = s.vs_allocas` by
    (qspecl_then [`inst`, `s`, `s'`] mp_tac
       venomMemPropsTheory.step_inst_base_preserves_allocas >> gvs[]) >>
  `source_memory_write_ranges inst s = []` by
    simp[source_memory_write_ranges_def] >>
  irule dse_free_fresh_step >> conj_tac >- asm_rewrite_tac[] >>
  qexistsl_tac [`P`, `inst`, `s`] >> gvs[] >>
  gvs[step_inst_base_def, AllCaseEqs(), dyn_alloc_site_def,
      dalloca_no_wrap_def] >>
  `venomLayout$ceil32 (w2n sz) < dimword (:256)` by decide_tac >>
  `w2n (s.vs_fmp + n2w (venomLayout$ceil32 (w2n sz))) = w2n s.vs_fmp + venomLayout$ceil32 (w2n sz)`
    by gvs[word_add_def, w2n_n2w] >>
  rpt strip_tac >>
  irule dse_alloc_new_site_tainted >>
  gvs[new_site_bytes_def, update_var_def] >>
  disj2_tac >>
  fs[contractABITheory.ceil32_def, fmpAlignmentTheory.ceil32_div_mul,
     arithmeticTheory.MULT_COMM]
QED

(* The pending list's discharge rule for one written range: the entries
   the write covers leave the list, and their bytes are written. *)
Theorem dse_discharge_covered[local]:
  MEM (wa,wl) (step_writes inst s s') ==>
  (!e. MEM e (FILTER (\(loc,(b,n)). ~(wa <= b /\ b + n <= wa + wl)) P) ==>
       MEM e P) /\
  (!loc a n i.
     MEM (loc,(a,n)) P /\
     ~MEM (loc,(a,n))
        (FILTER (\(loc,(b,n)). ~(wa <= b /\ b + n <= wa + wl)) P) /\
     a <= i /\ i < a + n ==>
     i IN range_bytes (step_writes inst s s'))
Proof
  rw[MEM_FILTER, range_bytes_def] >> qexistsl [`wa`, `wl`] >> simp[]
QED

(* A kept write that allocates nothing: its written bytes leave the set,
   and the entries the write covers leave the list. *)
Theorem dse_free_fresh_discharge_step:
  dse_free_fresh fn dead_ids h s P Fr /\ h <> [] /\ LAST h = (inst,s) /\
  inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> DALLOCA /\
  inst.inst_opcode <> BUMP /\ inst.inst_opcode <> INVOKE /\
  step_inst_base inst s = OK s' /\
  MEM (wa,wl) (step_writes inst s s') /\
  s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
  dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1
    (FILTER (\(loc,(b,n)). ~(wa <= b /\ b + n <= wa + wl)) P)
    ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
     (step_taint inst s s' tn).t_mem)
Proof
  strip_tac >>
  `s'.vs_allocas = s.vs_allocas` by
    (qspecl_then [`inst`, `s`, `s'`] mp_tac
       venomMemPropsTheory.step_inst_base_preserves_allocas >> gvs[]) >>
  drule_then (qspec_then `P` strip_assume_tac) dse_discharge_covered >>
  irule dse_free_fresh_step >> conj_tac >- asm_rewrite_tac[] >>
  qexistsl_tac [`P`, `inst`, `s`] >> gvs[dyn_alloc_site_def] >>
  first_assum ACCEPT_TAC
QED

(* A kept static ALLOCA's first run.  Its site is new in the frame's map,
   so mem_taint taints it whole; no fact about the pending spans is
   needed.  Only an earlier point of this ALLOCA reads the map at its id,
   and the new run is later than it. *)
Theorem dse_free_fresh_alloca_first_step:
  dse_free_fresh fn dead_ids h s P Fr /\ h <> [] /\ LAST h = (inst,s) /\
  inst.inst_opcode = ALLOCA /\ inst.inst_id NOTIN FDOM s.vs_allocas /\
  step_inst_base inst s = OK s' /\
  s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
  dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P
    ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
     (step_taint inst s s' tn).t_mem)
Proof
  strip_tac >>
  `source_memory_write_ranges inst s = []` by
    simp[source_memory_write_ranges_def] >>
  `?sz. s'.vs_allocas =
        s.vs_allocas |+ (inst.inst_id, (s.vs_alloca_next, sz))` by
    (gvs[step_inst_base_def, AllCaseEqs(), exec_alloca_def, update_var_def,
         FLOOKUP_DEF] >> metis_tac[]) >>
  irule dse_free_fresh_step >> conj_tac >- asm_rewrite_tac[] >>
  qexistsl_tac [`P`, `inst`, `s`] >> gvs[] >>
  rpt strip_tac
  >- (irule dse_alloc_new_site_tainted >>
      gvs[new_site_bytes_def, FLOOKUP_UPDATE] >>
      disj1_tac >> qexistsl [`inst.inst_id`, `s.vs_alloca_next`, `sz`] >>
      simp[]) >>
  Cases_on `EL k h` >> gvs[] >>
  qpat_x_assum `_ <> _` mp_tac >>
  rw[FLOOKUP_UPDATE] >> gvs[]
QED
