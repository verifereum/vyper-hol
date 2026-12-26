Theory o2M2vNoEscapeSplitScratch
Ancestors
  o2ConcretizeCutScratch concretizeLayoutCutSafe[qualified] gasOracleReplay[qualified]
  o2PassContract o2FnRowCheck o2PtrRow unitTransformDefs mem2varDefs
  frameActivationSeparation taintAgreeReadWindow ptrDiscipline venomState
  frameAllocationOwnership decodeStopReach ptrDisciplineEmptyTaint ptrSafeRun
  o1FrameLockstep occurrenceOrigin contextActiveInstProps mem2varProofs
  venomExecSemantics venomInst venomWf finite_map list pred_set words
  dfgAnalysisProps runtimeProvenanceSources frameOriginCache venomMemProps
  venomFnInstsProofs execEquivParamBase livenessTransferProofs lowerDloadReachableFloor
  frameOriginReachable frameOriginHistory

val m2v_src_ok_back = ``!u v:venom_state.
  LENGTH v.vs_gas_readings <= LENGTH u.vs_gas_readings /\ src_ok v ==> src_ok u``;

val f1_hyps = ``
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s``

(* S5: with DALLOCA every cache of the current and suspended frames lies
   below the dynamic region; frame_reachable_caches_below at
   ptr_discipline_of.  S6 is ld_guarded_frame_sites (taintAgreeReadWindow,
   local), already at this form. *)
val prior_state_tac =
  `src_ok s` by
   (qpat_x_assum `!u v. LENGTH _ <= _ /\ _ ==> _` irule >>
    goal_assum (drule_at Any) >> simp[] >>
    metis_tac[concretizeLayoutCutSafeTheory.step_inst_noninvoke_readings_le,
              concretizeLayoutCutSafeTheory.return_readings_le])

fun filtered_induct entry =
  ho_match_mp_tac frame_reachable_while_strongind >> rpt conj_tac
  >- simp entry >>
  rpt gen_tac >> strip_tac >> strip_tac >> gvs[] >| [
    prior_state_tac,
    drule concretizeLayoutCutSafeTheory.enters_block_readings >> strip_tac >>
    `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
    prior_state_tac,
    drule concretizeLayoutCutSafeTheory.enters_block_readings >>
    drule gasOracleReplayTheory.gas_setup_callee_readings >> strip_tac >> strip_tac >>
    `src_ok s` by metis_tac[arithmeticTheory.LESS_EQ_REFL],
    prior_state_tac] >> fs[]

Theorem m2v_ne_caches_below_where:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 ctx stk PG G tn fn inst s /\
  ^m2v_src_ok_back /\ src_ok s /\
  ptr_run_where src_ok F lo ctx vs0 /\ ctx_has_dalloca ctx ==>
  (!aid b sz. FLOOKUP s.vs_allocas aid = SOME (b,sz) ==>
     b + sz <= w2n vs0.vs_initial_fmp) /\
  !f aid b sz. MEM f stk /\ FLOOKUP f.cf_state.vs_allocas aid = SOME (b,sz) ==>
    b + sz <= w2n vs0.vs_initial_fmp
Proof
  `!Guard vs0 ctx stk PG G tn fn inst s.
     frame_reachable_while F Guard vs0 ctx stk PG G tn fn inst s ==>
     Guard = (\G tn fn inst s. ~decode_stop G tn fn s) /\
     ^m2v_src_ok_back /\ src_ok s /\ ptr_run_where src_ok F lo ctx vs0 /\ ctx_has_dalloca ctx ==>
     EVERY (\f. allocas_below_fmp f.cf_state) stk`
    suffices_by
      (strip_tac >> strip_tac >> first_x_assum drule >> simp[] >>
       strip_tac >>
       `allocas_below_fmp s` by (fs[ptr_run_where_def] >> metis_tac[]) >>
       drule frame_reachable_while_unrestricted >>
       disch_then (strip_assume_tac o MATCH_MP frame_reachable_initial_fmp) >>
       fs[EVERY_MEM, allocas_below_fmp_def] >> metis_tac[]) >>
  filtered_induct [] >>
  fs[ptr_run_where_def] >> metis_tac[]
QED

Theorem m2v_ne_caches_below:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 ctx stk PG G tn fn inst s /\
  ptr_discipline_of F P lo ctx vs0 /\ ctx_has_dalloca ctx ==>
  (!aid b sz. FLOOKUP s.vs_allocas aid = SOME (b,sz) ==>
     b + sz <= w2n vs0.vs_initial_fmp) /\
  !f aid b sz. MEM f stk /\ FLOOKUP f.cf_state.vs_allocas aid = SOME (b,sz) ==>
    b + sz <= w2n vs0.vs_initial_fmp
Proof
  strip_tac >> irule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_ne_caches_below_where) >>
  simp[] >> goal_assum (drule_at (Pos last)) >> qexists_tac `lo` >>
  simp[ptr_run_where_def] >> fs[ptr_discipline_of_def] >> metis_tac[]
QED

(* S4: distinct allocas of suspended activations are disjoint. *)
Theorem m2v_ne_saved_disjoint:
  frame_cache_separated stk s /\ j < LENGTH stk /\ k < LENGTH stk /\
  FLOOKUP (EL j stk).cf_state.vs_allocas aid = SOME (b,sz) /\
  FLOOKUP (EL k stk).cf_state.vs_allocas aid' = SOME (b',sz') /\
  (j <> k \/ aid <> aid') ==>
  b + sz <= b' \/ b' + sz' <= b
Proof
  map_every qid_spec_tac [`sz'`,`b'`,`aid'`,`sz`,`b`,`aid`,`k`,`j`,`s`,`stk`] >>
  Induct >> simp[frame_cache_separated_def] >>
  rpt gen_tac >> Cases_on `j` >> Cases_on `k` >> gvs[] >> strip_tac
  >- (drule frame_cache_separated_local >>
      simp[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.allocas_non_overlapping_def] >>
      metis_tac[])
  >- metis_tac[frame_cache_current_saved_disjoint]
  >- metis_tac[frame_cache_current_saved_disjoint] >>
  metis_tac[]
QED

(* S2: every saved cache lies above the initial frontier. *)
Theorem m2v_ne_fixed_prefix:
  frame_reachable F vs C stk PG G tn fn inst s /\ vs.vs_allocas = FEMPTY /\
  MEM f stk /\ FLOOKUP f.cf_state.vs_allocas aid = SOME (b,sz) ==>
  vs.vs_alloca_next <= b
Proof
  strip_tac >> drule ld_frame_reachable_allocas_floor >>
  disch_then (qspec_then `vs.vs_alloca_next` mp_tac) >>
  `allocas_from vs.vs_alloca_next vs` by simp[allocas_from_def] >>
  simp[EVERY_MEM, allocas_from_def] >> metis_tac[]
QED

(* S3: cache separation along plain reachability. *)
Theorem m2v_ne_cache_separated:
  frame_reachable F vs C stk PG G tn fn inst s /\ vs.vs_allocas = FEMPTY ==>
  frame_cache_separated stk s
Proof
  strip_tac >> drule frame_reachable_has_origins >> strip_tac >>
  drule origin_frame_has_joint_history >> strip_tac >>
  metis_tac[joint_history_cache_separated]
QED

Theorem m2v_promoted_id_root[local]:
  wf_function fn /\ MEM a (fn_insts fn) /\
  a.inst_id IN m2v_promoted_ids fn ==>
  a.inst_opcode = ALLOCA /\
  ?v. a.inst_outputs = [v] /\
      m2v_can_promote_alloca v (dfg_get_uses (dfg_build_function fn) v)
Proof
  rw[m2v_promoted_ids_def] >>
  `a = inst` by metis_tac[wf_fn_inst_id_inj] >> gvs[]
QED

Theorem ld_guarded_frame_sites_where:
  !Guard vs C stk PG G tn fn inst s.
  frame_reachable_while F Guard vs C stk PG G tn fn inst s ==>
  Guard = (\G tn fn inst s. ~decode_stop G tn fn s) /\
  ^m2v_src_ok_back /\ src_ok s /\ ptr_run_where src_ok F lo C vs ==>
  frame_sites (dyn_site C vs) stk PG G s /\ saved_sites (dyn_site C vs) stk
Proof
  filtered_induct [frame_sites_def, param_sites_def, prov_sites_def, saved_sites_def]
  >- (
      `inst.inst_opcode = DALLOCA ==>
       !site. out_prov PG G inst s' = SOME site ==> dyn_site C vs site` by
        (rpt strip_tac >>
         `frame_reachable F vs C stk PG G tn fn inst s` by
           metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
         `ctx_has_dalloca C` by metis_tac[frame_reachable_dalloca] >>
         `allocas_below_fmp s` by (fs[ptr_run_where_def] >> metis_tac[]) >>
         `s.vs_initial_fmp = vs.vs_initial_fmp` by
           metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
         qpat_x_assum `out_prov _ _ _ _ = _` mp_tac >>
         simp[out_prov_def, dyn_site_def, AllCaseEqs()] >> rw[] >>
         simp[] >> metis_tac[resolved_dalloca_output, allocas_below_fmp_def]) >>
      metis_tac[frame_sites_step])
  >- (
      `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> ALLOCA` by
        (Cases_on `inst.inst_opcode` >> gvs[is_terminator_def]) >>
      `s'.vs_allocas = s.vs_allocas` by
        (gvs[step_inst_non_invoke] >> metis_tac[step_inst_base_preserves_allocas]) >>
      metis_tac[frame_sites_transport, frame_sites_entry])
  >- (fs[saved_sites_def] >> metis_tac[frame_sites_call]) >>
  fs[saved_sites_def] >> metis_tac[frame_sites_return]
QED

Theorem ld_guarded_frame_sites:
  !Guard vs C stk PG G tn fn inst s.
  frame_reachable_while F Guard vs C stk PG G tn fn inst s ==>
  Guard = (\G tn fn inst s. ~decode_stop G tn fn s) /\
  ptr_discipline_of F P lo C vs ==>
  frame_sites (dyn_site C vs) stk PG G s /\ saved_sites (dyn_site C vs) stk
Proof
  rpt gen_tac >> disch_tac >>
  drule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] ld_guarded_frame_sites_where) >>
  simp[ptr_run_where_def, ptr_discipline_of_def] >> metis_tac[]
QED

Theorem m2v_root_use[local]:
  m2v_can_promote_alloca v (dfg_get_uses (dfg_build_function fn) v) /\
  MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
  m2v_is_pointer_use v i
Proof
  strip_tac >>
  `MEM i (dfg_get_uses (dfg_build_function fn) v)` by
    (irule dfg_build_function_uses_complete >>
     simp[] >> qpat_x_assum `MEM (Var v) _` mp_tac >>
     qspec_tac (`i.inst_operands`, `ops`) >>
     Induct >> simp[venomInstTheory.operand_vars_def] >>
     Cases_on `h` >> simp[venomInstTheory.operand_var_def] >> metis_tac[]) >>
  gvs[m2v_can_promote_alloca_def, EVERY_MEM]
QED

Theorem m2v_root_no_propagating_use[local]:
  m2v_can_promote_alloca v (dfg_get_uses (dfg_build_function fn) v) /\
  MEM i (fn_insts fn) /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB \/
   i.inst_opcode = ASSIGN \/ i.inst_opcode = PHI) ==>
  ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> strip_tac >> drule_all m2v_root_use >>
  gvs[m2v_is_pointer_use_def]
QED

(* S8: a promotable alloca's output is never an INVOKE operand. *)
Theorem m2v_ne_root_not_invoke_operand:
  m2v_can_promote_alloca v (dfg_get_uses (dfg_build_function fn) v) /\
  MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE ==>
  ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> strip_tac >> drule_all m2v_root_use >>
  gvs[m2v_is_pointer_use_def]
QED

Triviality m2v_ne_old_site:
  frame_cache_separated stk t /\
  FLOOKUP t.vs_allocas aid = SOME (pb,32) /\
  (ctx_has_dalloca C ==> pb + 32 <= w2n vs.vs_initial_fmp) /\
  frame_sites (dyn_site C vs) stk PG G s /\
  step_inst fuel C inst s = OK t /\ inst.inst_opcode <> INVOKE ==>
  ~MEM (SOME (pb,32)) PG /\
  (!u. FLOOKUP G u = SOME (pb,32) ==>
       FLOOKUP s.vs_allocas aid = SOME (pb,32))
Proof
  strip_tac >>
  `~saved_has_site stk (pb,32)` by
    (simp[saved_has_site_def] >> rpt strip_tac >>
     drule_all frame_cache_current_saved_disjoint >> simp[]) >>
  `~dyn_site C vs (pb,32)` by (Cases_on `ctx_has_dalloca C` >> gvs[dyn_site_def] >> decide_tac) >>
  fs[frame_sites_def, param_sites_def, prov_sites_def] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `cache_has_site s (pb,32)` by metis_tac[] >>
  fs[cache_has_site_def] >>
  drule_all step_inst_cache_preserved >> strip_tac >>
  drule frame_cache_separated_local >> strip_tac >>
  metis_tac[alloca_inv_byte_unique, arithmeticTheory.LESS_EQ_REFL,
            DECIDE ``!n:num. n < n + 32``]
QED

Triviality m2v_ne_step_root:
  wf_function fn /\ MEM inst (fn_insts fn) /\
  frame_cache_separated stk t /\
  FLOOKUP t.vs_allocas aid = SOME (pb,32) /\ aid IN m2v_promoted_ids fn /\
  (ctx_has_dalloca C ==> pb + 32 <= w2n vs.vs_initial_fmp) /\
  (inst.inst_opcode = DALLOCA ==> ctx_has_dalloca C /\
      w2n vs.vs_initial_fmp <= w2n s.vs_fmp) /\
  frame_sites (dyn_site C vs) stk PG G s /\
  step_inst fuel C inst s = OK t /\ inst.inst_opcode <> INVOKE /\
  (!u. FLOOKUP s.vs_allocas aid = SOME (pb,32) /\
       FLOOKUP G u = SOME (pb,32) ==>
       ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
           a.inst_opcode = ALLOCA /\ a.inst_outputs = [u]) /\
  FLOOKUP (step_prov PG G inst t) v = SOME (pb,32) ==>
  ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
      a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]
Proof
  strip_tac >>
  drule_all m2v_ne_old_site >> strip_tac >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (qpat_x_assum `FLOOKUP (step_prov _ _ _ _) _ = _` mp_tac >>
      simp[step_prov_def] >> strip_tac >> drule set_prov_source >> strip_tac
      >- metis_tac[] >>
      gvs[out_prov_def, AllCaseEqs()] >>
      drule_all_then SUBST_ALL_TAC resolved_dalloca_output >>
      metis_tac[DECIDE ``!x y:num. x + 32 <= y ==> ~(y <= x)``]) >>
  drule_all step_prov_source >> strip_tac
  >- metis_tac[]
  >- (drule frame_cache_separated_local >> strip_tac >>
      `inst.inst_id = aid` by
        metis_tac[alloca_inv_byte_unique, arithmeticTheory.LESS_EQ_REFL,
                  DECIDE ``!n:num. n < n + 32``] >>
      qexists_tac `inst` >> simp[])
  >- metis_tac[MEM_EL] >>
  `FLOOKUP s.vs_allocas aid = SOME (pb,32)` by metis_tac[] >>
  `?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
       a.inst_opcode = ALLOCA /\ a.inst_outputs = [u]` by metis_tac[] >>
  rename1 `a.inst_outputs = [u]` >>
  `a.inst_id IN m2v_promoted_ids fn` by simp[] >>
  drule_all m2v_promoted_id_root >> strip_tac >> gvs[] >>
  metis_tac[m2v_root_no_propagating_use]
QED

Triviality m2v_ne_entry_root:
  wf_function fn /\ aid IN m2v_promoted_ids fn /\
  (!u. FLOOKUP G u = SOME (pb,32) ==>
       ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
           a.inst_opcode = ALLOCA /\ a.inst_outputs = [u]) /\
  FLOOKUP (entry_prov fn t G) v = SOME (pb,32) ==>
  ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
      a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]
Proof
  strip_tac >> Cases_on `lookup_block t.vs_current_bb fn.fn_blocks` >>
  gvs[entry_prov_def]
  >- (drule phis_prov_source >> strip_tac >- metis_tac[] >>
      Cases_on `op` >> gvs[op_prov_def] >>
      drule execEquivParamBaseTheory.resolve_phi_MEM >> strip_tac >>
      `MEM inst (fn_insts fn)` by
        metis_tac[livenessTransferProofsTheory.lookup_block_mem, MEM_fn_insts] >>
      first_x_assum drule >> strip_tac >>
      `a.inst_id IN m2v_promoted_ids fn` by simp[] >>
      drule_all m2v_promoted_id_root >> strip_tac >> gvs[] >>
      metis_tac[m2v_root_no_propagating_use]) >>
  metis_tac[]
QED

(* S7: in each frame only the ALLOCA's own output carries a promoted site
   of that frame's cache. *)
Theorem m2v_ne_own_promoted_root_where:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
  ptr_run_where src_ok F lo C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s ==>
  (!aid pb v.
     aid IN m2v_promoted_ids fn /\ FLOOKUP s.vs_allocas aid = SOME (pb,32) /\
     FLOOKUP G v = SOME (pb,32) ==>
     ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
         a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]) /\
  !f aid pb v.
    MEM f stk /\ aid IN m2v_promoted_ids f.cf_fn /\
    FLOOKUP f.cf_state.vs_allocas aid = SOME (pb,32) /\
    FLOOKUP f.cf_prov v = SOME (pb,32) ==>
    ?a. MEM a (fn_insts f.cf_fn) /\ a.inst_id = aid /\
        a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]
Proof
  `!Guard vs C stk PG G tn fn inst s.
     frame_reachable_while F Guard vs C stk PG G tn fn inst s ==>
     Guard = (\G tn fn inst s. ~decode_stop G tn fn s) /\
     o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
     o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\ ptr_run_where src_ok F lo C vs /\
     EVERY m2v_promotable_wf C.ctx_functions /\
     EVERY m2v_return_size_bounded C.ctx_functions ==>
     (!aid pb v.
        aid IN m2v_promoted_ids fn /\ FLOOKUP s.vs_allocas aid = SOME (pb,32) /\
        FLOOKUP G v = SOME (pb,32) ==>
        ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
            a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]) /\
     !f aid pb v.
        MEM f stk /\ aid IN m2v_promoted_ids f.cf_fn /\
        FLOOKUP f.cf_state.vs_allocas aid = SOME (pb,32) /\
        FLOOKUP f.cf_prov v = SOME (pb,32) ==>
        ?a. MEM a (fn_insts f.cf_fn) /\ a.inst_id = aid /\
            a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]`
    suffices_by (strip_tac >> strip_tac >> first_x_assum drule >> simp[] >> metis_tac[]) >>
  filtered_induct []
  >- (conj_tac >| [ALL_TAC, metis_tac[]] >> rpt gen_tac >> strip_tac >> gvs[] >>
      drule_then assume_tac frame_reachable_while_unrestricted >>
      drule_then strip_assume_tac frame_reachable_functions_member >>
      `wf_function fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
      `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
      `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
      `frame_cache_separated stk s'` by
        metis_tac[m2v_ne_cache_separated, frame_cache_separated_step] >>
      `frame_sites (dyn_site C vs) stk PG G s` by
        (drule ld_guarded_frame_sites_where >> simp[] >>
         disch_then (qspecl_then [`src_ok`,`lo`] mp_tac) >> simp[] >> metis_tac[]) >>
      `ctx_has_dalloca C ==> pb + 32 <= w2n vs.vs_initial_fmp` by
        (strip_tac >>
         `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
            vs C stk PG (step_prov PG G inst s') (mode_step_taint F inst s s' tn)
            fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
           (irule frame_reachable_while_next >> simp[] >> metis_tac[]) >>
         qpat_x_assum `frame_reachable_while _ _ _ _ _ _ G _ _ _ s` kall_tac >>
         drule m2v_ne_caches_below_where >> simp[] >>
         disch_then (qspecl_then [`src_ok`,`lo`] mp_tac) >> simp[] >> impl_tac >- first_assum ACCEPT_TAC >> metis_tac[]) >>
      `inst.inst_opcode = DALLOCA ==> ctx_has_dalloca C /\
         w2n vs.vs_initial_fmp <= w2n s.vs_fmp` by
        (strip_tac >>
         `ctx_has_dalloca C` by metis_tac[frame_reachable_dalloca] >>
         `allocas_below_fmp s` by (fs[ptr_run_where_def] >> metis_tac[]) >>
         `s.vs_initial_fmp = vs.vs_initial_fmp` by
           metis_tac[frame_reachable_initial_fmp] >>
         fs[allocas_below_fmp_def]) >>
      irule m2v_ne_step_root >> simp[] >>
      qexistsl_tac [`C`,`G`,`PG`,`fuel`,`inst`,`pb`,`s`,`stk`,`s'`,`vs`] >>
      simp[] >> metis_tac[])
  >- (conj_tac >| [ALL_TAC, metis_tac[]] >> rpt gen_tac >> strip_tac >>
      `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> ALLOCA` by
        (Cases_on `inst.inst_opcode` >> gvs[is_terminator_def]) >>
      `s'.vs_allocas = s.vs_allocas` by
        (gvs[step_inst_non_invoke] >> metis_tac[step_inst_base_preserves_allocas]) >>
      drule_then assume_tac enters_block_allocas >>
      drule_then assume_tac frame_reachable_while_unrestricted >>
      drule_then strip_assume_tac frame_reachable_functions_member >>
      `wf_function fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
      irule m2v_ne_entry_root >> simp[] >> qexistsl_tac [`G`,`pb`,`s'`] >> simp[] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> gvs[] >> metis_tac[])
  >> drule_then (qspec_then `0` assume_tac) return_bind_cache >>
  fs[FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem m2v_ne_own_promoted_root:
  ^f1_hyps ==>
  (!aid pb v.
     aid IN m2v_promoted_ids fn /\ FLOOKUP s.vs_allocas aid = SOME (pb,32) /\
     FLOOKUP G v = SOME (pb,32) ==>
     ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\
         a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]) /\
  !f aid pb v.
    MEM f stk /\ aid IN m2v_promoted_ids f.cf_fn /\
    FLOOKUP f.cf_state.vs_allocas aid = SOME (pb,32) /\
    FLOOKUP f.cf_prov v = SOME (pb,32) ==>
    ?a. MEM a (fn_insts f.cf_fn) /\ a.inst_id = aid /\
        a.inst_opcode = ALLOCA /\ a.inst_outputs = [v]
Proof
  strip_tac >> fs[src_inv_of_def] >>
  irule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_ne_own_promoted_root_where) >>
  simp[] >> goal_assum (drule_at (Pos last)) >> qexists_tac `lo` >>
  simp[ptr_run_where_def] >> fs[ptr_discipline_of_def] >> metis_tac[]
QED

Theorem m2v_ne_call_no_own_root_where:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
  ptr_run_where src_ok F lo C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\
  aid IN m2v_promoted_ids fn /\ FLOOKUP s.vs_allocas aid = SOME (pb,32) ==>
  ~MEM (SOME (pb,32)) (MAP (op_prov G) ops)
Proof
  strip_tac >> strip_tac >>
  drule_all decode_invoke_prov_mem >> strip_tac >>
  drule_all m2v_ne_own_promoted_root_where >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `wf_function fn` by
    (drule frame_reachable_while_unrestricted >> strip_tac >>
     drule frame_reachable_functions_member >> strip_tac >>
     fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def]) >>
  `a.inst_id IN m2v_promoted_ids fn` by simp[] >>
  drule_all m2v_promoted_id_root >> strip_tac >> gvs[] >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  metis_tac[m2v_ne_root_not_invoke_operand]
QED

Triviality m2v_ne_call_no_own_root:
  ^f1_hyps /\ active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\
  aid IN m2v_promoted_ids fn /\ FLOOKUP s.vs_allocas aid = SOME (pb,32) ==>
  ~MEM (SOME (pb,32)) (MAP (op_prov G) ops)
Proof
  strip_tac >> fs[src_inv_of_def] >>
  irule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_ne_call_no_own_root_where) >>
  simp[] >> fs[ptr_discipline_of_def] >> simp[ptr_run_where_def] >> metis_tac[]
QED

Theorem m2v_ne_next_excludes_saved_site_where:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  vs.vs_allocas = FEMPTY /\ ^m2v_src_ok_back /\ src_ok s /\
  ptr_run_where src_ok F lo C vs /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = OK t /\
  k < LENGTH stk /\ FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32) /\
  (!v. FLOOKUP G v <> SOME (pb,32)) /\ ~MEM (SOME (pb,32)) PG ==>
  !v. FLOOKUP (step_prov PG G inst t) v <> SOME (pb,32)
Proof
  strip_tac >>
  `out_prov PG G inst t <> SOME (pb,32)` by
    (Cases_on `inst.inst_opcode = ALLOCA`
     >- (drule_then assume_tac frame_reachable_while_unrestricted >>
         `frame_cache_separated stk t` by
           metis_tac[m2v_ne_cache_separated, frame_cache_separated_step] >>
         simp[out_prov_def] >> strip_tac >>
         drule_all frame_cache_current_saved_disjoint >> simp[]) >>
     Cases_on `inst.inst_opcode = DALLOCA`
     >- (strip_tac >>
         drule_then assume_tac frame_reachable_while_unrestricted >>
         `ctx_has_dalloca C` by metis_tac[frame_reachable_dalloca] >>
         `pb + 32 <= w2n vs.vs_initial_fmp` by
           metis_tac[m2v_ne_caches_below_where, MEM_EL] >>
         `allocas_below_fmp s` by (fs[ptr_run_where_def] >> metis_tac[]) >>
         `s.vs_initial_fmp = vs.vs_initial_fmp` by
           metis_tac[frame_reachable_initial_fmp] >>
         qpat_x_assum `out_prov _ _ _ _ = _` mp_tac >>
         simp[out_prov_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
         drule_all_then SUBST_ALL_TAC resolved_dalloca_output >>
         fs[allocas_below_fmp_def] >>
         decide_tac) >>
     simp[out_prov_def] >> Cases_on `inst.inst_opcode = PARAM`
     >- (simp[AllCaseEqs()] >> metis_tac[MEM_EL]) >>
     rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[first_prov_origin]) >>
  simp[step_prov_def, FLOOKUP_set_prov] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality m2v_ne_next_excludes_saved_site:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline_of F P lo C vs /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = OK t /\
  k < LENGTH stk /\ FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32) /\
  (!v. FLOOKUP G v <> SOME (pb,32)) /\ ~MEM (SOME (pb,32)) PG ==>
  !v. FLOOKUP (step_prov PG G inst t) v <> SOME (pb,32)
Proof
  strip_tac >>
  irule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_ne_next_excludes_saved_site_where) >>
  simp[] >> fs[ptr_discipline_of_def] >> simp[ptr_run_where_def] >> metis_tac[]
QED

(* S9: a suspended frame's promoted site is in no provenance map or
   parameter list above it. *)
Theorem m2v_ne_saved_promoted_not_in_prov_where:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
  ptr_run_where src_ok F lo C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  k < LENGTH stk /\ aid IN m2v_promoted_ids (EL k stk).cf_fn /\
  FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32) ==>
  (!v. FLOOKUP G v <> SOME (pb,32)) /\ ~MEM (SOME (pb,32)) PG /\
  !j. j < k ==>
    (!v. FLOOKUP (EL j stk).cf_prov v <> SOME (pb,32)) /\
    ~MEM (SOME (pb,32)) (EL j stk).cf_params
Proof
  `!Guard vs C stk PG G tn fn inst s.
     frame_reachable_while F Guard vs C stk PG G tn fn inst s ==>
     Guard = (\G tn fn inst s. ~decode_stop G tn fn s) /\
     o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
     o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\ ptr_run_where src_ok F lo C vs /\
     EVERY m2v_promotable_wf C.ctx_functions /\
     EVERY m2v_return_size_bounded C.ctx_functions ==>
     !k aid pb. k < LENGTH stk /\ aid IN m2v_promoted_ids (EL k stk).cf_fn /\
       FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32) ==>
       (!v. FLOOKUP G v <> SOME (pb,32)) /\ ~MEM (SOME (pb,32)) PG /\
       !j. j < k ==>
         (!v. FLOOKUP (EL j stk).cf_prov v <> SOME (pb,32)) /\
         ~MEM (SOME (pb,32)) (EL j stk).cf_params`
    suffices_by
      (strip_tac >> strip_tac >> first_x_assum drule >> simp[] >>
       disch_then (qspecl_then [`k`,`aid`,`pb`] mp_tac) >> simp[] >> metis_tac[]) >>
  filtered_induct [] >>
  (qpat_x_assum `(!u v. _) ==> _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac)
  >- (rpt gen_tac >> strip_tac >>
      gvs[] >> first_x_assum drule_all >> strip_tac >>
      simp[] >>
      irule m2v_ne_next_excludes_saved_site_where >>
      gvs[o1_initial_state_ok_def] >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      gvs[] >> first_x_assum drule_all >> strip_tac >>
      metis_tac[entry_prov_identity_absent])
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `k` >> gvs[]
      >- metis_tac[m2v_ne_call_no_own_root_where] >>
      rename1 `n < LENGTH stk` >>
      first_x_assum drule_all >> strip_tac >>
      conj_tac >- metis_tac[occurrence_call_identity_absent] >>
      rpt gen_tac >> Cases_on `j` >> simp[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> gvs[] >>
  rename1 `k < LENGTH stk` >>
  qpat_assum `!n id b. n < SUC (LENGTH stk) /\ _ ==> _`
    (qspecl_then [`SUC k`,`aid`,`pb`] mp_tac) >>
  simp[] >> strip_tac >>
  `(!v. FLOOKUP f.cf_prov v <> SOME (pb,32)) /\
   ~MEM (SOME (pb,32)) f.cf_params` by
    (qpat_assum `!j. j < SUC k ==> _` (qspec_then `0` assume_tac) >> fs[listTheory.EL]) >>
  `!j. j < k ==>
       (!v. FLOOKUP (EL j stk).cf_prov v <> SOME (pb,32)) /\
       ~MEM (SOME (pb,32)) (EL j stk).cf_params` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!j. j < SUC k ==> _` (qspec_then `SUC j` assume_tac) >> fs[listTheory.EL]) >>
  metis_tac[occurrence_return_identity_absent]
QED

Theorem m2v_ne_saved_promoted_not_in_prov:
  ^f1_hyps /\
  k < LENGTH stk /\ aid IN m2v_promoted_ids (EL k stk).cf_fn /\
  FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32) ==>
  (!v. FLOOKUP G v <> SOME (pb,32)) /\ ~MEM (SOME (pb,32)) PG /\
  !j. j < k ==>
    (!v. FLOOKUP (EL j stk).cf_prov v <> SOME (pb,32)) /\
    ~MEM (SOME (pb,32)) (EL j stk).cf_params
Proof
  strip_tac >> fs[src_inv_of_def] >>
  irule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_ne_saved_promoted_not_in_prov_where) >>
  simp[] >> fs[ptr_discipline_of_def] >> simp[ptr_run_where_def] >> metis_tac[]
QED

Triviality m2v_saved_other_site_disjoint:
  frame_cache_separated stk s /\ k < LENGTH stk /\
  FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32) /\
  (ctx_has_dalloca C ==> pb + 32 <= w2n vs.vs_initial_fmp) /\
  (cache_has_site s (b,sz) \/ saved_has_site stk (b,sz) \/ dyn_site C vs (b,sz)) /\
  (b,sz) <> (pb,32) ==>
  pb + 32 <= b \/ b + sz <= pb
Proof
  simp[cache_has_site_def, saved_has_site_def, dyn_site_def] >> strip_tac
  >- metis_tac[frame_cache_current_saved_disjoint]
  >- (rename1 `FLOOKUP (EL j stk).cf_state.vs_allocas other = SOME (b,sz)` >>
      `j <> k \/ other <> aid` by (spose_not_then strip_assume_tac >> gvs[]) >>
      metis_tac[m2v_ne_saved_disjoint]) >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

(* F1.  Non-escape across INVOKE: at a reachable point no provenance site of
   the current frame, variables or parameters, overlaps a promoted alloca
   of a suspended frame, and that alloca lies above the fixed prefix.  The
   endpoint may be a decode stop; the guard holds only on the way to it.
   On main's reachability form the port is the leading literal F.
   Sub-facts, as mailed (price in proof lines):
   - S1, landed: frame_reachable_while_unrestricted (decodeStopReach:500). 0.
   - S2, the fixed prefix, landed: ld_frame_reachable_allocas_floor
     (lowerDloadReachableFloor:125), allocas_from from
     o1_initial_state_ok's empty allocas.  5-15.
   - S3, new: cache separation along frame_reachable_while, by induction
     from frame_cache_separated_step/_entry/_push/_pop
     (frameActivationSeparation:63-107); landed only along
     joint_config_reachable (:177).  40-100.
   - S4, landed: byte uniqueness across caches,
     frame_cache_activation_byte_unique (:245),
     frame_cache_current_saved_disjoint (:204), alloca_inv_byte_unique
     (:17).  Glue 10-30.
   - S5, the static/dynamic boundary, and S6, site ownership: landed
     frame_reachable_caches_below (frameAllocationOwnership:258), dyn_site
     (:30), frame_dalloca_floor (:311), frame_provenance_owner (:433),
     frame_parameter_owner (:411), all under ptr_discipline lo ctx vs0
     (the fn_ptr_ok form); their proofs read only the run part
     (allocas_below_fmp).  New twin at ptr_discipline_of o2_ptr_ok, shared
     by both: 40-120.
   - S7, only ao carries a promoted site in its own frame: call-free form
     landed, m2v_static_origin / m2v_prov_origins (mem2varReach:309-457,
     [local]); with calls new.  120-300.
   - S8, the use filter: landed m2v_root_use [local] (mem2varReach:182)
     with m2v_is_pointer_use_def; ao is never an INVOKE operand.  Export
     5-20.
   - S9, new: a saved frame's promoted site never enters G or PG above it.
     Call by frame_sites_call (frameAllocationOwnership:161) through
     MAP (op_prov G) ops with S7 and S8; PARAM through out_prov
     (ptrDiscipline:306) from PG; ADD, SUB, ASSIGN and PHI by first_prov;
     ALLOCA fresh by S3, DALLOCA by S5; return by DRESTRICT.  150-350.
   - Assembly 30-80.  F1 total 400-1,015. *)
Theorem m2v_saved_promoted_no_escape_where:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
  ptr_run_where src_ok F lo C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  MEM f stk /\ aid IN m2v_promoted_ids f.cf_fn /\
  FLOOKUP f.cf_state.vs_allocas aid = SOME (pb, 32) ==>
  vs.vs_alloca_next <= pb /\
  (!v b sz. FLOOKUP G v = SOME (b, sz) ==> pb + 32 <= b \/ b + sz <= pb) /\
  EVERY (\p. !b sz. p = SOME (b, sz) ==> pb + 32 <= b \/ b + sz <= pb) PG
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `vs.vs_alloca_next <= pb` by metis_tac[m2v_ne_fixed_prefix] >>
  `frame_cache_separated stk s` by metis_tac[m2v_ne_cache_separated] >>
  `ctx_has_dalloca C ==> pb + 32 <= w2n vs.vs_initial_fmp` by
    metis_tac[m2v_ne_caches_below_where] >>
  `frame_sites (dyn_site C vs) stk PG G s` by
    (drule ld_guarded_frame_sites_where >> simp[] >>
     disch_then (qspecl_then [`src_ok`,`lo`] mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `MEM f stk` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[] >>
  rename1 `FLOOKUP (EL k stk).cf_state.vs_allocas aid = SOME (pb,32)` >>
  `(!v. FLOOKUP G v <> SOME (pb,32)) /\ ~MEM (SOME (pb,32)) PG` by
    (drule_all m2v_ne_saved_promoted_not_in_prov_where >> simp[]) >>
  `!b sz. (cache_has_site s (b,sz) \/ saved_has_site stk (b,sz) \/
            dyn_site C vs (b,sz)) /\ (b,sz) <> (pb,32) ==>
           pb + 32 <= b \/ b + sz <= pb` by
    (rpt gen_tac >> mp_tac m2v_saved_other_site_disjoint >> asm_rewrite_tac []) >>
  fs[frame_sites_def, prov_sites_def, param_sites_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem m2v_saved_promoted_no_escape:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  MEM f stk /\ aid IN m2v_promoted_ids f.cf_fn /\
  FLOOKUP f.cf_state.vs_allocas aid = SOME (pb, 32) ==>
  vs.vs_alloca_next <= pb /\
  (!v b sz. FLOOKUP G v = SOME (b, sz) ==> pb + 32 <= b \/ b + sz <= pb) /\
  EVERY (\p. !b sz. p = SOME (b, sz) ==> pb + 32 <= b \/ b + sz <= pb) PG
Proof
  strip_tac >> fs[src_inv_of_def] >>
  irule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_saved_promoted_no_escape_where) >>
  simp[] >> fs[ptr_discipline_of_def] >> simp[ptr_run_where_def] >> metis_tac[]
QED
