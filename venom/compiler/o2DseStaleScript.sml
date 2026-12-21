Theory o2DseStale
Ancestors
  o2PtrProvenance frameExecutionHistory ptrDiscipline venomExecSemantics
  contextCodegenRel codegenRel memLocDefs venomState venomInst
  finite_map pred_set list rich_list words o2PtrRow o2PassContract
  unitMemInv ptrSafeRun venomWf venomFnInstsProofs basePtrDefs venomExecProps
  basePtrProofs contextActiveInstProps frameHistoryDefinitions frameHistoryCfg
  lowerDloadPtrRawReachable dftGasFromListTraceDefs frameOriginHistoryPreservation o1FrameLockstep
  simplifyCfgSimTools frameCfgBoundary venomExecProofs

(* The stale set is local to this activation.  Arithmetic and copies propagate
   the mark on the operand that supplies their provenance. *)
Definition dse_stale_step_def:
  dse_stale_step G stale inst s =
    let remaining = stale DIFF set inst.inst_outputs in
    if inst.inst_opcode = DALLOCA then
      remaining UNION
      {v | v NOTIN set inst.inst_outputs /\
           ?b z. FLOOKUP G v = SOME (b,z) /\ z <> 0 /\
                 w2n s.vs_initial_fmp <= b /\ w2n s.vs_fmp < b + z}
    else if inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/
            inst.inst_opcode = ASSIGN
    then
      case (inst.inst_outputs,
            FIND (\op. IS_SOME (op_prov G op)) inst.inst_operands) of
        ([out],SOME (Var v)) => if v IN stale then out INSERT remaining else remaining
      | _ => remaining
    else remaining
End

(* Every PHI reads the same incoming set, using its selected predecessor. *)
Definition dse_stale_phis_def:
  dse_stale_phis prev stale [] = stale /\
  dse_stale_phis prev stale (inst::rest) =
    if inst.inst_opcode <> PHI then stale
    else
      let remaining = dse_stale_phis prev stale rest DIFF set inst.inst_outputs in
      case (inst.inst_outputs,
            OPTION_BIND prev (\lbl. resolve_phi lbl inst.inst_operands)) of
        ([out],SOME (Var v)) => if v IN stale then out INSERT remaining else remaining
      | _ => remaining
End

Definition dse_stale_observe_def:
  dse_stale_observe fn PG (prev,G,stale) (inst,s) =
    let (_,G') = frame_prov_observe fn PG (OPTION_MAP FST prev,G) (inst,s) in
    (SOME (inst,s),G',
      case prev of
        NONE => stale
      | SOME (old,pre) =>
          if is_terminator old.inst_opcode then
            case lookup_block s.vs_current_bb fn.fn_blocks of
              NONE => stale
            | SOME bb => dse_stale_phis s.vs_prev_bb stale bb.bb_instructions
          else dse_stale_step G stale old pre)
End

Definition dse_stale_vars_def:
  dse_stale_vars fn PG h =
    SND (SND (FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h))
End

Definition dse_stale_access_ok_def:
  dse_stale_access_ok stale inst s <=>
    (!ops off n v.
       mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
       MEM (off,n) (source_memory_read_ranges inst s) /\ n <> 0 ==>
       v NOTIN stale) /\
    (!ops off n v.
       mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
       MEM (off,n) (source_memory_write_ranges inst s) /\ n <> 0 ==>
       v NOTIN stale)
End

Definition o2_stale_run_ok_def:
  o2_stale_run_ok C vs <=>
    !stk PG G tn fn inst s hs h.
      frame_history vs C stk PG G tn fn inst s hs h /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s ==>
      dse_stale_access_ok (dse_stale_vars fn PG h) inst s
End

(* Per frame. A callee's SETFMP stays in the callee: merge_callee_state keeps
   the caller's vs_fmp, and adopt_return_fmp writes it only for RETFMP/DRET,
   which o2_ptr_ok forbids. *)
Definition o2_setfmp_run_ok_def:
  o2_setfmp_run_ok C vs <=>
    !stk PG G tn fn inst u fuel v.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst u /\ ~decode_stop G tn fn u /\
      inst.inst_opcode = SETFMP /\ step_inst fuel C inst u = OK v ==>
      w2n v.vs_fmp <= w2n u.vs_fmp
End

fun bool_statement tm =
  if type_of tm = bool then tm else raise Fail "statement is not a bool"

val dse_stale_vars_append_statement = bool_statement
  ``frame_history vs C stk PG G tn fn inst s hs h ==>
    dse_stale_vars fn PG (h ++ [(inst',s')]) =
    if is_terminator inst.inst_opcode then
      case lookup_block s'.vs_current_bb fn.fn_blocks of
        NONE => dse_stale_vars fn PG h
      | SOME bb =>
          dse_stale_phis s'.vs_prev_bb (dse_stale_vars fn PG h) bb.bb_instructions
    else dse_stale_step G (dse_stale_vars fn PG h) inst s``

val dse_stale_vars_append_endpoint_statement = bool_statement
  ``h <> [] /\ LAST h = (inst,s) /\
    FOLDL (frame_prov_observe fn PG) (NONE,FEMPTY) h = (SOME inst,G) ==>
    dse_stale_vars fn PG (h ++ [(inst',s')]) =
    if is_terminator inst.inst_opcode then
      case lookup_block s'.vs_current_bb fn.fn_blocks of
        NONE => dse_stale_vars fn PG h
      | SOME bb =>
          dse_stale_phis s'.vs_prev_bb (dse_stale_vars fn PG h) bb.bb_instructions
    else dse_stale_step G (dse_stale_vars fn PG h) inst s``

val dse_stale_vars_resume_statement = bool_statement
  ``frame_history vs C (f::stk) PG G tn fn inst s (caller_h::hs) h ==>
    dse_stale_vars f.cf_fn f.cf_params (caller_h ++ [(inst',s')]) =
    dse_stale_vars f.cf_fn f.cf_params caller_h DIFF set f.cf_inst.inst_outputs``

Triviality dse_stale_observe_projection:
  !h. (OPTION_MAP FST
          (FST (FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h)),
        FST (SND (FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h))) =
       FOLDL (frame_prov_observe fn PG) (NONE,FEMPTY) h /\
       FST (FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h) =
         if h = [] then NONE else SOME (LAST h)
Proof
  ho_match_mp_tac listTheory.SNOC_INDUCT >> conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  qx_gen_tac `point` >> PairCases_on `point` >>
  Cases_on `FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h` >>
  rename1 `FOLDL _ _ _ = (prev,rest)` >> PairCases_on `rest` >>
  gvs[FOLDL_SNOC, SNOC_APPEND, LAST_APPEND, dse_stale_observe_def] >>
  pairarg_tac >> simp[] >>
  qpat_x_assum `frame_prov_observe _ _ _ _ = _` mp_tac >>
  Cases_on `FOLDL (frame_prov_observe fn PG) (NONE,FEMPTY) h` >>
  simp[frame_prov_observe_def]
QED

Triviality dse_stale_vars_append_endpoint:
  ^dse_stale_vars_append_endpoint_statement
Proof
  strip_tac >>
  mp_tac (Q.SPEC `h` dse_stale_observe_projection) >>
  Cases_on `FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h` >>
  rename1 `FOLDL _ _ _ = (prev,rest)` >> PairCases_on `rest` >>
  gvs[] >> strip_tac >>
  simp[dse_stale_vars_def, FOLDL_APPEND, dse_stale_observe_def] >>
  pairarg_tac >> simp[]
QED

Theorem dse_stale_vars_append:
  ^dse_stale_vars_append_statement
Proof
  strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  drule frame_history_provenance_replay >> strip_tac >>
  irule dse_stale_vars_append_endpoint >> metis_tac[]
QED

Theorem dse_stale_vars_resume:
  ^dse_stale_vars_resume_statement
Proof
  strip_tac >>
  drule frame_history_suspended_endpoints >> simp[] >> strip_tac >>
  drule frame_history_provenance_replay >> simp[] >> strip_tac >>
  drule frame_history_local_structure_stack >> simp[] >> strip_tac >>
  drule_all dse_stale_vars_append_endpoint >>
  simp[is_terminator_def, dse_stale_step_def]
QED

(* A tracked pointer can outlive a reallocation only while it is stale.
   The geometry alone cannot identify its root when a later event reuses it. *)
Overload dse_stale_tracked[local] =
  ``\fn PG G h.
     wf_ssa fn ==>
     !q b z aid v off visited.
       SUC q < LENGTH h /\ (FST (EL q h)).inst_opcode = DALLOCA /\
       w2n (SND (EL q h)).vs_initial_fmp <= b /\ z <> 0 /\
       w2n (SND (EL q h)).vs_fmp < b + z /\
       (!r. q <= r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid) /\
       bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
       ~bp_may_include_untracked_root (dfg_build_function fn)
          (bp_analyze (cfg_analyze fn) fn) visited v /\
       allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
       FLOOKUP G v = SOME (b,z) ==>
       v IN dse_stale_vars fn PG h``

val dse_stale_tracked_history_statement = bool_statement
  ``!vs C stk PG G tn fn inst s hs h.
      frame_history vs C stk PG G tn fn inst s hs h ==>
      o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
      EVERY (o2_ptr_ok P) C.ctx_functions ==>
      dse_stale_tracked fn PG G h /\
      LIST_REL (\f h0. dse_stale_tracked f.cf_fn f.cf_params f.cf_prov h0) stk hs``

val dse_stale_phis_selected_statement = bool_statement
  ``!insts.
      ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) /\
      MEM phi (TAKE (phi_prefix_length insts) insts) /\ phi.inst_outputs = [v] /\
      resolve_phi lbl phi.inst_operands = SOME (Var src) /\ src IN stale ==>
      v IN dse_stale_phis (SOME lbl) stale insts``

val dse_stale_phis_unwritten_statement = bool_statement
  ``!insts. v NOTIN frameOriginHistoryPreservation$origin_phi_writes insts ==>
      (v IN dse_stale_phis prev stale insts <=> v IN stale)``

Triviality dse_stale_phis_selected:
  ^dse_stale_phis_selected_statement
Proof
  Induct >> simp[phi_prefix_length_def] >>
  qx_gen_tac `i` >> Cases_on `i.inst_opcode = PHI` >>
  simp[phi_prefix_length_def, dse_stale_phis_def, ALL_DISTINCT_APPEND] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `phi = i \/ _` strip_assume_tac
  >- gvs[] >>
  `v NOTIN set i.inst_outputs` by
    (simp[] >> strip_tac >>
     qpat_assum `!e. MEM e i.inst_outputs ==> _` (qspec_then `v` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then MATCH_MP_TAC >> simp_tac (srw_ss()) [MEM_FLAT, MEM_MAP] >>
     qexists_tac `phi.inst_outputs` >> simp[] >> metis_tac[MEM_TAKE]) >>
  `v IN dse_stale_phis (SOME lbl) stale insts` by metis_tac[] >>
  rpt (CASE_TAC >> gvs[])
QED

Triviality dse_stale_phis_unwritten:
  ^dse_stale_phis_unwritten_statement
Proof
  Induct >> simp[dse_stale_phis_def, origin_phi_writes_def] >>
  qx_gen_tac `i` >> Cases_on `i.inst_opcode = PHI` >> simp[] >>
  strip_tac >>
  rpt (CASE_TAC >> gvs[])
QED

Theorem dse_stale_tracked_history:
  ^dse_stale_tracked_history_statement
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac
  >- (rpt strip_tac >> fs[])
  >- suspend "ordinary"
  >- suspend "block"
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      qpat_x_assum `o1_ctx_shape_at ShapeO2 C /\ _ ==> _` mp_tac >>
      impl_tac >- simp[] >>
      simp_tac bool_ss [LIST_REL_def] >> simp[] >> rpt strip_tac >>
      first_assum ACCEPT_TAC)
  >- suspend "return"
QED

Resume dse_stale_tracked_history[return]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> strip_tac >>
  qpat_x_assum `o1_ctx_shape_at ShapeO2 C /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 kall_tac
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o BETA_RULE o PURE_REWRITE_RULE [LIST_REL_def])) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  drule frame_history_suspended_endpoints >> simp[] >> strip_tac >>
  drule frame_history_local_structure_stack >> simp[] >> strip_tac >>
  drule_then (once_rewrite_tac o single) dse_stale_vars_resume >>
  `EL (PRE (LENGTH caller_h)) caller_h = (f.cf_inst,f.cf_state)` by
    metis_tac[LAST_EL] >>
  strip_tac >> qx_genl_tac [`q`,`b`,`z`,`aid`,`v`,`off`,`visited`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `q < LENGTH caller_h` by fs[] >>
  `EL q (caller_h ++ [(inst',s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)]) =
   EL q caller_h` by simp[EL_APPEND1] >>
  `SUC q < LENGTH caller_h` by
    (CCONTR_TAC >> `q = PRE (LENGTH caller_h)` by decide_tac >> gvs[]) >>
  `~MEM v f.cf_inst.inst_outputs /\ FLOOKUP f.cf_prov v = SOME (b,z)` by
    (qpat_assum `FLOOKUP (DRESTRICT _ _) v = SOME (b,z)` mp_tac >>
     simp_tac (srw_ss()) [FLOOKUP_DRESTRICT] >> IF_CASES_TAC >> simp[]) >>
  simp[] >>
  qpat_assum `dse_stale_tracked f.cf_fn f.cf_params f.cf_prov caller_h` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`q`,`b`,`z`,`aid`,`v`,`off`,`visited`] MATCH_MP_TAC) >>
  fs[EL_APPEND1] >> rpt strip_tac >>
  `r < LENGTH caller_h` by decide_tac >>
  qpat_assum `!r. q <= r /\ _ ==> _` (qspec_then `r` mp_tac) >>
  simp[EL_APPEND1] >> decide_tac
QED

Resume dse_stale_tracked_history[ordinary]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> strip_tac >>
  qpat_x_assum `o1_ctx_shape_at ShapeO2 C /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `t = s' with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `new = h ++ [(inst',t)]` >>
  `dse_stale_vars fn PG new = dse_stale_step G (dse_stale_vars fn PG h) inst s` by
    (simp[Abbr `new`] >> drule dse_stale_vars_append >> simp[]) >>
  drule_then strip_assume_tac frame_history_current_endpoint >>
  `EL (PRE (LENGTH h)) h = (inst,s)` by metis_tac[LAST_EL] >>
  strip_tac >> qx_genl_tac [`q`,`b`,`z`,`aid`,`v`,`off`,`visited`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `SUC (PRE (LENGTH h)) = LENGTH h` by (Cases_on `h` >> fs[]) >>
  `q < LENGTH h` by fs[Abbr `new`] >>
  `EL q new = EL q h` by simp[Abbr `new`, EL_APPEND1] >>
  `EL (PRE (LENGTH h)) new = (inst,s)` by
    (`PRE (LENGTH h) < LENGTH h` by decide_tac >>
     simp[Abbr `new`, EL_APPEND1]) >>
  `inst.inst_id <> aid` by
    (qpat_assum `!r. q <= r /\ _ ==> _` (qspec_then `PRE (LENGTH h)` mp_tac) >>
     impl_tac >- (simp[Abbr `new`] >> decide_tac) >>
     qpat_assum `EL (PRE (LENGTH h)) new = _` (once_rewrite_tac o single) >>
     simp_tac (srw_ss()) []) >>
  `!r. q <= r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid` by
    (gen_tac >> strip_tac >>
     `r < LENGTH h` by decide_tac >>
     qpat_assum `!r. q <= r /\ SUC r < LENGTH new ==> _` (qspec_then `r` mp_tac) >>
     impl_tac >- (simp[Abbr `new`] >> decide_tac) >>
     qpat_assum `r < LENGTH h`
       (fn th => simp_tac (srw_ss()) [Abbr `new`, EL_APPEND1, th])) >>
  qpat_assum `dse_stale_vars fn PG new = _` (once_rewrite_tac o single) >>
  Cases_on `MEM v inst.inst_outputs`
  >- suspend "write" >>
  `FLOOKUP G v = SOME (b,z)` by
    (qpat_assum `FLOOKUP (step_prov PG G inst s') v = _`
       (mp_tac o REWRITE_RULE [step_prov_def, FLOOKUP_set_prov]) >> simp[]) >>
  Cases_on `q = PRE (LENGTH h)`
  >- (qpat_x_assum `q = PRE (LENGTH h)` SUBST_ALL_TAC >>
      qpat_assum `EL (PRE (LENGTH h)) new = (inst,s)`
        (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
      qpat_assum `EL (PRE (LENGTH h)) h = (inst,s)`
        (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
      fs[dse_stale_step_def]) >>
  `SUC q < LENGTH h` by decide_tac >>
  `v IN dse_stale_vars fn PG h` by
    (qpat_assum `dse_stale_tracked fn PG G h` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`q`,`b`,`z`,`aid`,`v`,`off`,`visited`] MATCH_MP_TAC) >>
     fs[]) >>
  simp[dse_stale_step_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Resume dse_stale_tracked_history[write]:
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `EVERY wf_function C.ctx_functions /\ wf_function fn /\
   fn_inst_wf fn /\ o2_ptr_ok P fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst_wf inst` by metis_tac[active_inst_wf] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  drule_all_then strip_assume_tac bp_dfg_writer >>
  `MEM inst (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre)` by
    (drule_all_then assume_tac bp_frame_history_cfg_label >>
     qpat_assum `active_inst fn inst s` (mp_tac o REWRITE_RULE [active_inst_def]) >>
     strip_tac >> irule bp_scan_reachable_instruction >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `bb` >> simp[] >> metis_tac[EL_MEM]) >>
  mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`]
    bp_tracked_dalloca_and_assign) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `inst.inst_outputs = [v] /\ out_prov PG G inst s' = SOME (b,z)` by
    (qpat_assum `FLOOKUP (step_prov PG G inst s') v = _`
       (mp_tac o REWRITE_RULE [step_prov_def, FLOOKUP_set_prov]) >>
     Cases_on `inst.inst_outputs = [v]` >> simp[]) >>
  `MEM inst.inst_opcode [ASSIGN;ADD;SUB]` by
    (qpat_assum `MEM inst.inst_opcode _` mp_tac >>
     qpat_assum `MEM inst.inst_opcode [ALLOCA;DALLOCA] ==> _` mp_tac >>
     qpat_assum `inst.inst_id <> aid` mp_tac >>
     qpat_assum `out_prov PG G inst s' = SOME (b,z)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> rpt strip_tac >> gvs[out_prov_def]) >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> DALLOCA` by
    (qpat_assum `MEM inst.inst_opcode [ASSIGN;ADD;SUB]`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >> simp[]) >>
  `SUC q < LENGTH h` by
    (CCONTR_TAC >> `q = PRE (LENGTH h)` by decide_tac >>
     qpat_x_assum `q = PRE (LENGTH h)` SUBST_ALL_TAC >>
     qpat_assum `EL (PRE (LENGTH h)) new = (inst,s)`
       (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >> fs[]) >>
  `?src src_off. MEM (Var src) inst.inst_operands /\
     bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) src = [Ptr (Allocation aid) src_off] /\
     ~bp_may_include_untracked_root (dfg_build_function fn)
        (bp_analyze (cfg_analyze fn) fn) (v::visited) src` by
    (Cases_on `inst.inst_opcode = ASSIGN` >- metis_tac[MEM] >>
     `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB` by fs[] >>
     `bp_inst_output inst = SOME v` by simp[bp_inst_output_def, inst_output_def] >>
     `bp_write inst (bp_analyze (cfg_analyze fn) fn)
        (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by
       metis_tac[bp_tracked_affine_write, NOT_CONS_NIL] >>
     mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`,
       `bp` |-> `bp_analyze (cfg_analyze fn) fn`] bp_tracked_affine_source) >>
     impl_tac >- simp[] >> metis_tac[]) >>
  `?site. FLOOKUP G src = SOME site` by
    (drule_all (Q.INST [`v` |-> `src`, `visited` |-> `v::visited`]
       bp_tracked_definition_since_latest_dalloca) >> strip_tac >>
     drule bp_latest_dynamic_root_event_spec >> strip_tac >>
     drule_all bp_dalloca_event_provenance_seed >> strip_tac >>
     `bp_dynamic_root_event h i aid (w2n pre.vs_fmp)` by
       (simp[bp_dynamic_root_event_def, bp_inst_output_def, inst_output_def] >> metis_tac[n2w_w2n]) >>
     drule_all bp_frame_history_replay >> strip_tac >>
     qpat_assum `bp_tracked_replay_at fn G s h`
       (mp_tac o REWRITE_RULE [bp_tracked_replay_at_def]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`i`,`aid`,`w2n pre.vs_fmp`,
       `venomLayout$ceil32 (w2n size_word)`,`root`,`pre`,`size_op`,`size_word`,
       `src`,`src_off`,`v::visited`] mp_tac) >>
     simp[w2n_lt] >> metis_tac[]) >>
  `FIND (\op. IS_SOME (op_prov G op)) inst.inst_operands = SOME (Var src) /\
   first_prov G inst.inst_operands = SOME site` by
    (Cases_on `inst.inst_opcode = ASSIGN`
     >- (`inst.inst_operands = [Var src]` by
           (fs[inst_wf_def, LENGTH_EQ_NUM_compute] >> gvs[]) >>
         simp[first_prov_def, op_prov_def, FIND_thm]) >>
     `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB` by fs[] >>
     `?lhs rhs. inst.inst_operands = [lhs;rhs]` by
       (qpat_assum `MEM inst.inst_opcode [ASSIGN;ADD;SUB]`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
        fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
     mp_tac (Q.INST [`a` |-> `lhs`, `b` |-> `rhs`] o2_frame_affine_provenance_exclusions) >>
     impl_tac >- simp[] >>
     simp[op_prov_def, first_prov_def, FIND_thm] >> strip_tac >>
     `Var src = lhs \/ Var src = rhs` suffices_by
       (strip_tac >> gvs[op_prov_def, first_prov_def, FIND_thm]) >>
     fs[]) >>
  `FLOOKUP G src = SOME (b,z)` by
    (qpat_assum `out_prov PG G inst s' = SOME (b,z)`
       (mp_tac o REWRITE_RULE [out_prov_def]) >>
     qpat_assum `MEM inst.inst_opcode [ASSIGN;ADD;SUB]`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >> simp[]) >>
  `src IN dse_stale_vars fn PG h` by
    (qpat_assum `dse_stale_tracked fn PG G h` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`q`,`b`,`z`,`aid`,`src`,`src_off`,`v::visited`]
       MATCH_MP_TAC) >> fs[]) >>
  qpat_assum `MEM inst.inst_opcode [ASSIGN;ADD;SUB]`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
  simp[dse_stale_step_def]
QED

Resume dse_stale_tracked_history[block]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> strip_tac >>
  qpat_x_assum `o1_ctx_shape_at ShapeO2 C /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  rename1 `enters_block fn post t` >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `EVERY wf_function C.ctx_functions /\ wf_function fn /\
   fn_inst_wf fn /\ o2_ptr_ok P fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all_then strip_assume_tac active_terminator_cfg_transition >>
  drule_then strip_assume_tac enters_block_control_labels >>
  `fn_reachable fn t.vs_current_bb` by
    metis_tac[bp_frame_history_cfg_label, fn_reachable_step] >>
  `?dest. lookup_block t.vs_current_bb fn.fn_blocks = SOME dest` by
    (qpat_assum `enters_block fn post t` mp_tac >>
     simp_tac (srw_ss()) [enters_block_def, AllCaseEqs()] >>
     strip_tac >> metis_tac[]) >>
  `MEM dest fn.fn_blocks /\ dest.bb_label = t.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `post.vs_prev_bb = SOME s.vs_current_bb /\ lookup_block post.vs_current_bb fn.fn_blocks = SOME dest` by
    metis_tac[] >>
  qabbrev_tac `new = h ++ [(inst',t)]` >>
  `dse_stale_vars fn PG new =
   dse_stale_phis (SOME s.vs_current_bb) (dse_stale_vars fn PG h) dest.bb_instructions` by
    (simp[Abbr `new`] >> drule dse_stale_vars_append >> simp[]) >>
  drule_then strip_assume_tac frame_history_current_endpoint >>
  strip_tac >> qx_genl_tac [`q`,`b`,`z`,`aid`,`v`,`off`,`visited`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `q < LENGTH h` by fs[Abbr `new`] >>
  `EL q new = EL q h` by simp[Abbr `new`, EL_APPEND1] >>
  `SUC q < LENGTH h` by
    (CCONTR_TAC >> `q = PRE (LENGTH h)` by decide_tac >>
     `EL q h = (inst,s)` by metis_tac[LAST_EL] >>
     `inst.inst_opcode = DALLOCA` by metis_tac[pairTheory.FST] >>
     fs[is_terminator_def]) >>
  `!r. q <= r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid` by
    (gen_tac >> strip_tac >>
     `r < LENGTH h` by decide_tac >>
     qpat_assum `!r. q <= r /\ SUC r < LENGTH new ==> _` (qspec_then `r` mp_tac) >>
     impl_tac >- (simp[Abbr `new`] >> decide_tac) >>
     qpat_assum `r < LENGTH h`
       (fn th => simp_tac (srw_ss()) [Abbr `new`, EL_APPEND1, th])) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  qpat_assum `dse_stale_vars fn PG new = _` (once_rewrite_tac o single) >>
  Cases_on `?phi. MEM phi (TAKE (phi_prefix_length dest.bb_instructions) dest.bb_instructions) /\
                  MEM v phi.inst_outputs`
  >- suspend "phi" >>
  `v NOTIN origin_phi_writes dest.bb_instructions` by
    (qpat_x_assum `~(?phi. MEM phi (TAKE _ _) /\ _)` mp_tac >>
     qspec_tac (`dest.bb_instructions`,`insts`) >> Induct >>
     simp[origin_phi_writes_def, phi_prefix_length_def] >>
     qx_gen_tac `ins` >> Cases_on `ins.inst_opcode = PHI` >> simp[] >>
     metis_tac[]) >>
  `FLOOKUP G v = SOME (b,z)` by
    (drule bp_entered_phi_lookup_frame >>
     disch_then (qspecl_then [`v`,`G`] mp_tac) >> simp[] >> metis_tac[]) >>
  simp[dse_stale_phis_unwritten] >>
  qpat_assum `dse_stale_tracked fn PG G h` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`q`,`b`,`z`,`aid`,`v`,`off`,`visited`] MATCH_MP_TAC) >>
  fs[]
QED

Resume dse_stale_tracked_history[phi]:
  pop_assum strip_assume_tac >>
  `MEM phi dest.bb_instructions` by metis_tac[MEM_TAKE] >>
  `phi.inst_opcode = PHI` by
    (qpat_assum `MEM phi (TAKE _ _)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `n < phi_prefix_length dest.bb_instructions` by fs[LENGTH_TAKE, phi_prefix_length_le] >>
     `phi = EL n dest.bb_instructions` by fs[EL_TAKE] >>
     metis_tac[phi_prefix_length_el_phi]) >>
  `MEM phi (fn_insts fn)` by metis_tac[fn_insts_def, mem_fn_insts_blocks] >>
  `inst_wf phi` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `phi.inst_outputs = [v]` by
    (qpat_assum `inst_wf phi` (mp_tac o REWRITE_RULE [inst_wf_def]) >>
     simp[LENGTH_EQ_NUM_compute] >> metis_tac[MEM]) >>
  `dfg_get_def (dfg_build_function fn) v = SOME phi` by metis_tac[bp_dfg_writer] >>
  `2 * LENGTH (phi_pairs phi.inst_operands) = LENGTH phi.inst_operands` by
    (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
     simp[Once bp_may_include_untracked_root_def]) >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) dest.bb_instructions))` by
    metis_tac[ssa_form_def, fn_insts_def, ssa_block_outputs_all_distinct] >>
  `?src. resolve_phi s.vs_current_bb phi.inst_operands = SOME (Var src)` by
    (`eval_one_phi post phi <> NONE` suffices_by
       (Cases_on `resolve_phi s.vs_current_bb phi.inst_operands` >>
        simp[eval_one_phi_def] >> drule_all resolve_tracked_phi_var >> metis_tac[]) >>
     qpat_assum `enters_block fn post t` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
     gvs[] >>
     `MEM v phi.inst_outputs` by simp[] >>
     drule_all eval_phis_lookup_output >> strip_tac >> fs[]) >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`, `bb` |-> `dest`,
    `lbl` |-> `s.vs_current_bb`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`]
    bp_tracked_selected_phi_source) >>
  impl_tac >-
    (simp[] >>
     qpat_assum `t.vs_current_bb = post.vs_current_bb` (once_rewrite_tac o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  strip_tac >>
  `FLOOKUP G src = SOME (b,z)` by
    (drule_all bp_entered_phi_lookup_selected >> disch_then (qspec_then `G` mp_tac) >> simp[]) >>
  irule dse_stale_phis_selected >>
  simp[] >> qexistsl_tac [`phi`,`src`] >> simp[] >>
  qpat_assum `dse_stale_tracked fn PG G h` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`q`,`b`,`z`,`aid`,`src`,`src_off`,`v::visited`]
    MATCH_MP_TAC) >> fs[]
QED

Finalise dse_stale_tracked_history
