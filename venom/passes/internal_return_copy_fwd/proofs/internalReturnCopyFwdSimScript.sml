(*
 * Internal Return Copy Forwarding — the simulation
 *
 * The source runs MCOPY d <- s and later reads d; the target skips the
 * copy and reads s. Pointer discipline keeps the two buffers in
 * agreement while the block and its calls continue. The forwarded
 * destination is dead on continuing paths. A decoder read may touch
 * it when the remainder of the block fails for every returned word.
 *
 * ircf_R relates block-boundary states: taint agreement outside the
 * dead buffers (with the taint before the block's PHIs: the boundary's
 * ghost taint is the one after them), and the cross fact for the
 * forwards suspended callers have done so far in their blocks.
 *
 * TOP-LEVEL:
 *   ircf_R, ircf_R_ret  — the relations handed to reachable_fn_sim_ctx_sim
 *)

Theory internalReturnCopyFwdSim
Ancestors
  decodeAbortBlock[qualified] taintAgreeReadWindow taintAgreeInternalReturn
  frameOriginReachable[qualified] frameOriginHistory[qualified]
  frameActivationSeparation[qualified] frameAllocationOwnership[qualified]
  ptrDisciplineEmptyTaint[qualified]
  internalReturnCopyFwdPlan internalReturnCopyFwdDefs invokeCopyFwdCommonDefs contextActiveInstProps
  internalReturnCopyFwdAlias reachableFnSim
  taintAgree decodeStopReach o1LowerDloadShared o1PassContract ptrDiscipline passSharedDefs decodeAbortDefs
  venomExecSemantics venomInst venomWf venomState finite_map pred_set list
  rangeAnalysisProofs stepWriteFootprintBase o1LowerDloadOccurrence occurrenceGeometry
  venomExecProps fnRunFields ptrTaintClean internalReturnCopyFwdAbort
  o1LowerDloadForwardInversion reachableNonhalted calleeTransport

(* The transformed block, before NOPs are cleared *)
(* Original proof-support definition before the scratch arity adaptation.
Definition ircf_tbb_def:
  ircf_tbb fn_meta rma C fn bb =
    SND (ircf_transform_block
           (icf_build_ctx fn_meta C.ctx_functions rma fn) bb)
End
*)
Definition ircf_tbb_def:
  ircf_tbb fn_meta rma C fn bb =
    let k = THE (findi ($= bb) fn.fn_blocks) in
    SND (SND (ircf_transform_block
      (icf_build_ctx fn_meta C.ctx_functions rma fn)
      fn (TAKE k fn.fn_blocks) (DROP (SUC k) fn.fn_blocks) bb))
End

(* inst ids of the ALLOCAs whose buffers are forwarded destinations *)
Definition ircf_dst_ids_def:
  ircf_dst_ids fn_meta rma C =
    {id | ?fn bb k d s sz ai.
            MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks /\
            k IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) /\
            ircf_copy_roots fn (EL k bb.bb_instructions) = SOME (d,s,sz) /\
            MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\
            ai.inst_outputs = [d] /\ id = ai.inst_id}
End

Definition site_bytes_def:
  site_bytes ids (allocas : (num, num # num) fmap) =
    {i | ?id b sz. id IN ids /\ FLOOKUP allocas id = SOME (b,sz) /\
                   b <= i /\ i < b + sz}
End

(* The dead bytes: forwarded destination buffers of this frame and of
   every suspended caller *)
Definition ircf_dead_def:
  ircf_dead ids s stk =
    site_bytes ids s.vs_allocas UNION
    BIGUNION (set (MAP (\f. site_bytes ids f.cf_state.vs_allocas) stk))
End

(* (destination base, source base, size) of each forward of bb before
   index n whose buffers are allocated *)
Definition ircf_gam_def:
  ircf_gam fn_meta rma C fn bb allocas n =
    {x | ?k d s szw dai sai db sb sz1 sz2.
           k < n /\ k IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) /\
           ircf_copy_roots fn (EL k bb.bb_instructions) = SOME (d,s,szw) /\
           MEM dai (fn_insts fn) /\ dai.inst_opcode = ALLOCA /\
           dai.inst_outputs = [d] /\
           MEM sai (fn_insts fn) /\ sai.inst_opcode = ALLOCA /\
           sai.inst_outputs = [s] /\
           FLOOKUP allocas dai.inst_id = SOME (db,sz1) /\
           FLOOKUP allocas sai.inst_id = SOME (sb,sz2) /\
           x = (db, sb, w2n szw)}
End

(* The forwards done so far in fn's current block at state s *)
Definition ircf_gam_cur_def:
  ircf_gam_cur fn_meta rma C fn s =
    {x | ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
              x IN ircf_gam fn_meta rma C fn bb s.vs_allocas s.vs_inst_idx}
End

(* The forwards each suspended caller did before its INVOKE *)
Definition ircf_gam_stk_def:
  ircf_gam_stk fn_meta rma C stk =
    BIGUNION (set (MAP (\f. ircf_gam_cur fn_meta rma C f.cf_fn f.cf_state)
                       stk))
End

(* Source destination bytes equal target source bytes, taint included *)
Definition ircf_cross_def:
  ircf_cross tn gam s t <=>
    !db sb sz k.
      (db,sb,sz) IN gam /\ k < sz ==>
      (db + k IN tn.t_mem <=> sb + k IN tn.t_mem) /\
      (db + k NOTIN tn.t_mem ==>
       read_byte (db + k) s.vs_memory = read_byte (sb + k) t.vs_memory)
End

Theorem ircf_cross_subset:
  ircf_cross tn gam s t /\ sub SUBSET gam ==> ircf_cross tn sub s t
Proof
  simp[ircf_cross_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem ircf_cross_source_mcopy:
  (db+len <= sb \/ sb+len <= db) /\
  (!q. q < len /\ sb+q NOTIN tn.t_mem ==>
       read_byte (sb+q) s.vs_memory = read_byte (sb+q) t.vs_memory) ==>
  ircf_cross
    (tn with t_mem := (tn.t_mem DIFF {i | db <= i /\ i < db+len}) UNION
                       {db+q | q < len /\ sb+q IN tn.t_mem})
    {(db,sb,len)} (mcopy db sb len s) t
Proof
  strip_tac >> rw[ircf_cross_def] >>
  `~(db <= sb+k /\ sb+k < db+len)` by decide_tac >>
  `db <= db+k /\ db+k < db+len` by decide_tac >>
  `!q. q < len ==> sb+k <> db+q` by (rpt strip_tac >> decide_tac) >>
  simp[arithmeticTheory.ADD_COMM] >>
  simp[mcopy_def, GSYM read_memory_def,
       regularCallEmitSimTheory.read_byte_write_memory_with_expansion,
       o1LowerDloadRangeTransportTheory.ld_read_memory_length,
       o1LowerDloadRangeTransportTheory.ld_read_memory_element] >>
  metis_tac[arithmeticTheory.ADD_SYM]
QED

Definition ircf_R_def:
  ircf_R D fn_meta rma C stk (PG : (num # num) option list)
         (G : (string, num # num) fmap) tn fn s t <=>
    (?tn0. tn = (if s.vs_prev_bb = NONE then tn0
                 else entry_taint_vars fn s tn0) /\
           taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk)
             tn0 s t) /\
    ircf_cross tn (ircf_gam_stk fn_meta rma C stk) s t
End

Definition ircf_R_ret_def:
  ircf_R_ret D fn_meta rma C stk (PG : (num # num) option list)
             (G : (string, num # num) fmap) tn fn (v : internal_return) s t <=>
    taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s
      (t with vs_inst_idx := s.vs_inst_idx) /\
    ircf_cross tn (ircf_gam_stk fn_meta rma C stk) s t
End

(* The return certificate couples semantic agreement and reachability at
   the same ghosts; the public return relation remains unchanged. *)
Definition ircf_R_ret_reachable_def:
  ircf_R_ret_reachable vs D fn_meta rma C stk PG G tn fn v s t <=>
    ircf_R_ret D fn_meta rma C stk PG G tn fn v s t /\
    ?ri sr j. frame_reachable vs C stk PG G tn fn ri sr /\
              active_inst fn ri sr /\ step_inst j C ri sr = IntRet v s
End

Theorem ircf_R_ret_reachable_forget:
  ircf_R_ret_reachable vs D fn_meta rma C stk PG G tn fn v s t ==>
  ircf_R_ret D fn_meta rma C stk PG G tn fn v s t
Proof
  simp[ircf_R_ret_reachable_def]
QED

Theorem ircf_R_ret_reachable_resume:
  ircf_R_ret_reachable vs D fn_meta rma C (f::stk) PG G tn fn ret se te /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state se)) = SOME s' /\
  active_inst f.cf_fn inst'
    (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  ircf_R_ret D fn_meta rma C (f::stk) PG G tn fn ret se te /\
  frame_reachable vs C stk f.cf_params
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
    f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
Proof
  strip_tac >> gvs[ircf_R_ret_reachable_def] >>
  irule frame_reachable_ret >> metis_tac[]
QED

(* ===== The transformed context, structurally ===== *)

Theorem ircf_transform_block_label[simp]:
  !ctx fn pre post bb.
    (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_label = bb.bb_label
Proof
  rpt gen_tac >> simp[ircf_transform_block_def] >>
  qmatch_goalsub_abbrev_tac
    `FOLDL fold_block (F,ctx,bb) (COUNT_LIST (LENGTH bb.bb_instructions))` >>
  `!ks acc. (SND (SND (FOLDL fold_block acc ks))).bb_label =
            (SND (SND acc)).bb_label` suffices_by simp[] >>
  Induct >> simp[] >> rpt gen_tac >>
  first_x_assum (qspec_then `fold_block acc h` (fn th => rewrite_tac[th])) >>
  PairCases_on `acc` >> simp[Abbr `fold_block`] >>
  rpt (CASE_TAC >> simp[])
QED

Theorem ircf_transform_function_blocks:
  !fn_meta fns rma fn.
    (ircf_transform_function fn_meta fns rma fn).fn_name = fn.fn_name /\
    MAP (\bb. bb.bb_label)
      (ircf_transform_function fn_meta fns rma fn).fn_blocks =
    MAP (\bb. bb.bb_label) fn.fn_blocks
Proof
  rpt gen_tac >> simp[ircf_transform_function_def, pairTheory.UNCURRY, LET_THM] >>
  qmatch_goalsub_abbrev_tac
    `FOLDL fold_function (F,icf_build_ctx fn_meta fns rma fn,[])
       (COUNT_LIST (LENGTH fn.fn_blocks))` >>
  `!ks acc. MAP (\bb. bb.bb_label) (SND (SND (FOLDL fold_function acc ks))) =
            MAP (\bb. bb.bb_label) (SND (SND acc)) ++
            MAP (\k. (EL k fn.fn_blocks).bb_label) ks` by
    (Induct >> simp[] >> rpt gen_tac >>
     first_x_assum (qspec_then `fold_function acc h` (fn th => rewrite_tac[th])) >>
     PairCases_on `acc` >>
     simp[Abbr `fold_function`, pairTheory.UNCURRY, LET_THM, MAP_APPEND]) >>
  simp[] >>
  irule LIST_EQ >>
  simp[EL_MAP, rich_listTheory.LENGTH_COUNT_LIST, rich_listTheory.EL_COUNT_LIST]
QED

Theorem ircf_transform_function_entry_label:
  !fn_meta fns rma fn.
    fn_entry_label (ircf_transform_function fn_meta fns rma fn) =
    fn_entry_label fn
Proof
  rpt gen_tac >>
  qspecl_then [`fn_meta`, `fns`, `rma`, `fn`] strip_assume_tac
    ircf_transform_function_blocks >>
  Cases_on `fn.fn_blocks` >>
  Cases_on `(ircf_transform_function fn_meta fns rma fn).fn_blocks` >>
  gvs[fn_entry_label_def, entry_block_def]
QED

Theorem ircf_transform_ctx_lookup:
  !fn_meta rma C fn.
    ctx_wf C /\ MEM fn C.ctx_functions ==>
    lookup_function fn.fn_name (ircf_transform_ctx fn_meta rma C).ctx_functions =
    SOME (ircf_transform_function fn_meta C.ctx_functions rma fn)
Proof
  rw[ircf_transform_ctx_def] >>
  qmatch_goalsub_abbrev_tac `MAP g _` >>
  qspecl_then [`fn.fn_name`, `C.ctx_functions`, `g`] mp_tac
    lookup_function_map >>
  impl_tac >- simp[Abbr `g`, ircf_transform_function_blocks] >>
  disch_then SUBST1_TAC >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` suffices_by
    simp[Abbr `g`] >>
  gvs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  qpat_x_assum `MEM _ _` mp_tac >> qpat_x_assum `ALL_DISTINCT _` mp_tac >>
  qspec_tac (`C.ctx_functions`, `fns`) >>
  Induct >> rw[lookup_function_def, FIND_thm] >> gvs[MEM_MAP] >>
  gvs[lookup_function_def] >> metis_tac[]
QED

Theorem ircf_forward_destination_hidden:
  MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks /\
  k IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) /\
  ircf_copy_roots fn (EL k bb.bb_instructions) = SOME (d,sr,sz) /\
  MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [d] /\
  FLOOKUP s.vs_allocas ai.inst_id = SOME (db,z) ==>
  {i | db <= i /\ i < db+z} SUBSET ircf_dead (ircf_dst_ids fn_meta rma C) s stk
Proof
  strip_tac >>
  `ai.inst_id IN ircf_dst_ids fn_meta rma C` by
    (simp[ircf_dst_ids_def] >> metis_tac[]) >>
  rw[SUBSET_DEF, ircf_dead_def, site_bytes_def] >> metis_tac[]
QED

Theorem ircf_dst_ids_owned:
  ctx_inst_ids_distinct C /\ MEM fn C.ctx_functions /\
  MEM ai (fn_insts fn) /\ ai.inst_id IN ircf_dst_ids fn_meta rma C ==>
  ?bb k d sr sz.
    MEM bb fn.fn_blocks /\
    k IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) /\
    ircf_copy_roots fn (EL k bb.bb_instructions) = SOME (d,sr,sz) /\
    ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [d]
Proof
  strip_tac >> fs[ircf_dst_ids_def] >>
  `ALL_DISTINCT (FLAT (MAP (\f. MAP (\i. i.inst_id) (fn_insts f))
     C.ctx_functions))` by
    fs[ctx_inst_ids_distinct_def, fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  `fn' = fn` by
    (irule (venomWfPropsTheory.all_distinct_flat_map_inj |> INST_TYPE [alpha |-> ``:num``]) >> simp[] >>
     qexists_tac `\f. MAP (\i. i.inst_id) (fn_insts f)` >>
     qexists_tac `C.ctx_functions` >> simp[MEM_MAP] >> metis_tac[]) >>
  gvs[] >>
  `ai' = ai` by
    (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> simp[] >> qexists_tac `fn` >>
     metis_tac[allocaFrontierBoundTheory.ctx_inst_ids_distinct_fn,
               fn_inst_ids_distinct_def, fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
               MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]) >>
  gvs[] >> metis_tac[]
QED

(* A current allocation whose id is not hidden cannot overlap a hidden
   current allocation or any saved-frame allocation. *)
Theorem ircf_dead_current_site_exclusion:
  occurrence_annotation_ok (dimword (:256)) n a U B HP H stk PG G s /\
  occurrence_natural_geometry lo a U B stk s /\
  ALL_DISTINCT (a::MAP (\u. u.of_owner) U) /\
  FLOOKUP s.vs_allocas aid = SOME (b,z) /\ aid NOTIN ids /\
  b <= p /\ p < b+z ==>
  p NOTIN ircf_dead ids s stk
Proof
  strip_tac >> strip_tac >>
  `FLOOKUP B (a,aid) = SOME (b,z)` by
    fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >>
  `0 < z` by decide_tac >>
  qpat_x_assum `_ IN ircf_dead _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [ircf_dead_def, site_bytes_def, pred_setTheory.IN_BIGUNION, MEM_MAP])
  >- (`FLOOKUP B (a,id) = SOME (b',sz)` by
        fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >>
      `aid <> id` by metis_tac[] >>
      `0 < sz` by decide_tac >>
      `b+z <= b' \/ b'+sz <= b` by
        metis_tac[occurrence_geometry_sites_disjoint, pairTheory.PAIR_EQ] >>
      decide_tac) >>
  gvs[] >> rename1 `FLOOKUP f.cf_state.vs_allocas did = SOME (c,w)` >>
  `?j. j < LENGTH stk /\ EL j stk = f` by metis_tac[MEM_EL] >>
  `FLOOKUP B ((EL j U).of_owner,did) = SOME (c,w)` by
    (fs[occurrence_annotation_ok_def] >>
     metis_tac[occurrence_saved_ok_allocas]) >>
  `LENGTH U = LENGTH stk` by fs[occurrence_natural_geometry_def] >>
  `a <> (EL j U).of_owner` by
    (fs[ALL_DISTINCT, MEM_MAP] >> metis_tac[EL_MEM]) >>
  `0 < z /\ 0 < w` by decide_tac >>
  `b+z <= c \/ c+w <= b` by
    metis_tac[occurrence_geometry_sites_disjoint, pairTheory.PAIR_EQ] >>
  decide_tac
QED


Theorem ircf_cross_base_frame:
  ircf_cross tn gam s t /\
  step_inst_base inst s = OK s' /\
  step_inst_base ti t = OK t' /\
  (!op j. MEM op inst.inst_operands /\ j IN op_taint tn op ==> j < 32) /\
  (!db sb sz k. (db,sb,sz) IN gam /\ k < sz ==>
     db+k NOTIN new_site_bytes s s' /\
     sb+k NOTIN new_site_bytes s s' /\
     db+k NOTIN range_bytes (source_memory_write_ranges inst s) /\
     sb+k NOTIN range_bytes (source_memory_write_ranges inst s) /\
     sb+k NOTIN range_bytes (source_memory_write_ranges ti t)) ==>
  ircf_cross (step_taint inst s s' tn) gam s' t'
Proof
  strip_tac >> rw[ircf_cross_def] >>
  `db+k NOTIN new_site_bytes s s' /\
   sb+k NOTIN new_site_bytes s s' /\
   db+k NOTIN range_bytes (source_memory_write_ranges inst s) /\
   sb+k NOTIN range_bytes (source_memory_write_ranges inst s) /\
   sb+k NOTIN range_bytes (source_memory_write_ranges ti t)` by metis_tac[] >>
  `db+k IN mem_taint tn inst s s' <=> db+k IN tn.t_mem` by
    (irule mem_taint_frame_source_range >> metis_tac[]) >>
  `sb+k IN mem_taint tn inst s s' <=> sb+k IN tn.t_mem` by
    (irule mem_taint_frame_source_range >> metis_tac[]) >>
  qpat_x_assum `ircf_cross _ _ _ _`
    (mp_tac o REWRITE_RULE [ircf_cross_def]) >>
  disch_then (qspecl_then [`db`, `sb`, `sz`, `k`] mp_tac) >>
  simp[] >> strip_tac >>
  fs[step_taint_def] >>
  `read_byte (db+k) s'.vs_memory = read_byte (db+k) s.vs_memory` by
    (irule step_inst_base_OK_byte_frame >>
     gvs[range_bytes_def] >> metis_tac[]) >>
  `read_byte (sb+k) t'.vs_memory = read_byte (sb+k) t.vs_memory` by
    (irule step_inst_base_OK_byte_frame >>
     gvs[range_bytes_def] >> metis_tac[]) >>
  gvs[]
QED

Theorem ircf_block_plan_write_ranges:
  ircf_block_plan fn bb bb2 /\ MEM bb fn.fn_blocks /\
  fn_inst_ids_distinct fn /\ ircf_no_dst_write_alias fn /\
  i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode <> DRET /\
  taint_ok fn tn (EL i bb.bb_instructions) s /\ taint_agree dyn D X tn s t ==>
  range_bytes (source_memory_write_ranges (EL i bb2.bb_instructions) t) SUBSET
  range_bytes (source_memory_write_ranges (EL i bb.bb_instructions) s)
Proof
  strip_tac >> Cases_on `i IN ircf_fwds bb bb2`
  >- (fs[ircf_block_plan_def] >>
      simp[mk_nop_inst_def, codegenRelTheory.source_memory_write_ranges_def, range_bytes_def]) >>
  Cases_on `mem_write_ops (EL i bb.bb_instructions) = NONE`
  >- (fs[ircf_block_plan_def] >>
      Cases_on `(EL i bb.bb_instructions).inst_opcode = ASSIGN`
      >- simp[codegenRelTheory.source_memory_write_ranges_def, range_bytes_def] >>
      `source_memory_write_ranges
         ((EL i bb.bb_instructions) with inst_operands :=
           MAP (ircf_redirect_op fn bb bb2) (EL i bb.bb_instructions).inst_operands)
         t = []` by (irule codegenRelTheory.source_memory_write_ranges_nonwriter >> simp[]) >>
      simp[range_bytes_def]) >>
  `EL i bb2.bb_instructions = EL i bb.bb_instructions` by
    (drule_all ircf_block_plan_writer >> simp[]) >>
  drule_all taint_agree_write_ranges >> simp[]
QED

Theorem ircf_gam_phi_prefix:
  ircf_gam fn_meta rma C fn bb allocas
    (phi_prefix_length bb.bb_instructions) = {}
Proof
  rw[EXTENSION, ircf_gam_def, NOT_IN_EMPTY] >>
  spose_not_then strip_assume_tac >>
  fs[ircf_fwds_def] >>
  drule venomExecProofsTheory.phi_prefix_length_el_phi >> simp[]
QED

Theorem ircf_gam_stk_cons[simp]:
  ircf_gam_stk fn_meta rma C (f::stk) =
  ircf_gam_cur fn_meta rma C f.cf_fn f.cf_state UNION
  ircf_gam_stk fn_meta rma C stk
Proof
  simp[ircf_gam_stk_def]
QED

Theorem ircf_dead_cons[simp]:
  ircf_dead ids s (f::stk) =
  site_bytes ids f.cf_state.vs_allocas UNION ircf_dead ids s stk
Proof
  simp[ircf_dead_def] >> SET_TAC[]
QED

Theorem ircf_gam_mono:
  a SUBMAP b /\ n <= m ==>
  ircf_gam fn_meta rma C fn bb a n SUBSET
  ircf_gam fn_meta rma C fn bb b m
Proof
  rw[SUBSET_DEF, ircf_gam_def] >>
  fs[SUBMAP_FLOOKUP_EQN] >>
  qexistsl_tac [`k`, `d`, `s`, `dai`, `sai`, `sz1`, `sz2`] >>
  simp[] >> decide_tac
QED

Theorem ircf_gam_suc:
  ircf_gam fn_meta rma C fn bb a (SUC n) =
  ircf_gam fn_meta rma C fn bb a n UNION
  {x | ?d s szw dai sai db sb sz1 sz2.
    n IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) /\
    ircf_copy_roots fn (EL n bb.bb_instructions) = SOME (d,s,szw) /\
    MEM dai (fn_insts fn) /\ dai.inst_opcode = ALLOCA /\ dai.inst_outputs = [d] /\
    MEM sai (fn_insts fn) /\ sai.inst_opcode = ALLOCA /\ sai.inst_outputs = [s] /\
    FLOOKUP a dai.inst_id = SOME (db,sz1) /\
    FLOOKUP a sai.inst_id = SOME (sb,sz2) /\ x = (db,sb,w2n szw)}
Proof
  simp[EXTENSION, ircf_gam_def, arithmeticTheory.LT] >> metis_tac[]
QED

Theorem ircf_gam_suc_forward:
  ssa_form fn /\
  n IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) /\
  ircf_copy_roots fn (EL n bb.bb_instructions) = SOME (d,root,szw) /\
  MEM dai (fn_insts fn) /\ dai.inst_opcode = ALLOCA /\ dai.inst_outputs = [d] /\
  MEM sai (fn_insts fn) /\ sai.inst_opcode = ALLOCA /\ sai.inst_outputs = [root] /\
  FLOOKUP a dai.inst_id = SOME (db,dsz) /\
  FLOOKUP a sai.inst_id = SOME (sb,ssz) ==>
  ircf_gam fn_meta rma C fn bb a (SUC n) =
  ircf_gam fn_meta rma C fn bb a n UNION {(db,sb,w2n szw)}
Proof
  strip_tac >> rewrite_tac[ircf_gam_suc] >> AP_TERM_TAC >>
  simp[EXTENSION] >> gen_tac >> eq_tac
  >- (strip_tac >> gvs[] >>
      `dai' = dai /\ sai' = sai` by
        (fs[venomInstTheory.fn_insts_def] >>
         metis_tac[venomWfPropsTheory.ssa_outputs_same_inst, MEM]) >>
      gvs[]) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem ircf_gam_suc_no_forward:
  n NOTIN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) ==>
  ircf_gam fn_meta rma C fn bb a (SUC n) =
  ircf_gam fn_meta rma C fn bb a n
Proof
  strip_tac >>
  `!k. k < SUC n /\ k IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) <=>
       k < n /\ k IN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb)` by
    (gen_tac >> Cases_on `k = n` >> simp[arithmeticTheory.LT]) >>
  simp[EXTENSION, ircf_gam_def] >> metis_tac[]
QED

Theorem ircf_gam_cur_control:
  ircf_gam_cur fn_meta rma C fn
    (s with <|vs_current_bb := label; vs_inst_idx := n|>) =
  {x | ?bb. lookup_block label fn.fn_blocks = SOME bb /\
    x IN ircf_gam fn_meta rma C fn bb s.vs_allocas n}
Proof
  simp[ircf_gam_cur_def]
QED

Theorem ircf_gam_cur_suc_no_forward:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx NOTIN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb) ==>
  ircf_gam_cur fn_meta rma C fn (s with vs_inst_idx := SUC s.vs_inst_idx) =
  ircf_gam_cur fn_meta rma C fn s
Proof
  strip_tac >> simp[ircf_gam_cur_def, ircf_gam_suc_no_forward]
QED

Theorem ircf_dead_control[simp]:
  ircf_dead ids (s with <|vs_current_bb := label; vs_inst_idx := n|>) stk =
  ircf_dead ids s stk
Proof
  simp[ircf_dead_def]
QED

Theorem site_bytes_mono:
  ids SUBSET ids' /\ a SUBMAP b ==>
  site_bytes ids a SUBSET site_bytes ids' b
Proof
  rw[site_bytes_def, SUBSET_DEF] >>
  fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[SUBSET_DEF]
QED

Theorem ircf_dead_allocas_mono:
  s.vs_allocas SUBMAP s'.vs_allocas ==>
  ircf_dead ids s stk SUBSET ircf_dead ids s' stk
Proof
  strip_tac >>
  `site_bytes ids s.vs_allocas SUBSET site_bytes ids s'.vs_allocas` by
    (irule site_bytes_mono >> simp[]) >>
  simp[ircf_dead_def] >> ASM_SET_TAC[]
QED

Theorem ircf_dead_noninvoke_mono:
  inst.inst_opcode <> INVOKE /\ step_inst fuel C inst s = OK s' ==>
  ircf_dead ids s stk SUBSET ircf_dead ids s' stk
Proof
  strip_tac >> irule ircf_dead_allocas_mono >>
  metis_tac[step_inst_noninvoke_allocas_submap]
QED

Theorem ircf_dead_step_agree:
  inst.inst_opcode <> INVOKE /\ step_inst fuel C inst s = OK s' /\
  taint_agree (ctx_has_dalloca C) D (ircf_dead ids s stk) tn' s' t' ==>
  taint_agree (ctx_has_dalloca C) D (ircf_dead ids s' stk) tn' s' t'
Proof
  strip_tac >> irule taint_agree_hidden_mono >>
  qexists_tac `ircf_dead ids s stk` >>
  simp[] >> metis_tac[ircf_dead_noninvoke_mono]
QED

Theorem ircf_R_ret_reachable_caller_memory:
  ircf_R_ret_reachable vs D fn_meta rma C (f::stk) PG G tn fn ret se te /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\ ~ctx_has_dalloca C /\
  i < f.cf_state.vs_alloca_next /\
  i NOTIN ircf_dead (ircf_dst_ids fn_meta rma C) f.cf_state stk /\
  i NOTIN tn.t_mem ==>
  read_byte i se.vs_memory = read_byte i te.vs_memory
Proof
  strip_tac >> gvs[ircf_R_ret_reachable_def] >>
  drule_all frame_reachable_intret_saved_frontier >> strip_tac >>
  `i NOTIN site_bytes (ircf_dst_ids fn_meta rma C) se.vs_allocas` by
    (simp[site_bytes_def] >> rpt strip_tac >>
     `f.cf_state.vs_alloca_next <= b` by metis_tac[] >>
     decide_tac) >>
  `i NOTIN ircf_dead (ircf_dst_ids fn_meta rma C) se (f::stk)` by
    (fs[ircf_dead_def] >> ASM_SET_TAC[]) >>
  qpat_x_assum `ircf_R_ret _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[ircf_R_ret_def] >> strip_tac >>
  `i < se.vs_alloca_next` by decide_tac >>
  drule_then (qspec_then `i` mp_tac) taint_agree_memory >> simp[]
QED

Theorem ircf_cross_memory_transport:
  ircf_cross tn gam s t /\ s'.vs_memory = s.vs_memory /\
  t'.vs_memory = t.vs_memory /\ tn'.t_mem = tn.t_mem ==>
  ircf_cross tn' gam s' t'
Proof
  simp[ircf_cross_def] >> metis_tac[]
QED

Triviality saved_frontier_bounds:
  frame_reachable vs C (f::stk) PG G tn fn inst s /\ vs.vs_allocas = FEMPTY ==>
  f.cf_state.vs_alloca_next <= s.vs_alloca_next /\
  (!aid b z. FLOOKUP s.vs_allocas aid = SOME (b,z) ==>
             f.cf_state.vs_alloca_next <= b)
Proof
  strip_tac >>
  drule frameOriginReachableTheory.frame_reachable_has_origins >> strip_tac >>
  drule frameOriginHistoryTheory.origin_frame_has_joint_history >> strip_tac >>
  drule frameActivationSeparationTheory.joint_history_cache_separated >>
  simp[frameActivationSeparationTheory.frame_cache_separated_def, allocas_from_def] >>
  strip_tac >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem ircf_R_ret_reachable_restore:
  ircf_R_ret_reachable vs D fn_meta rma C (f::stk) PG G tn fn ret se te /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  taint_agree (ctx_has_dalloca C) D X0 saved f.cf_state t /\ saved.t_var = f.cf_tvar /\
  f.cf_state.vs_call_ctx.cc_address = se.vs_call_ctx.cc_address /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state se)) = SOME s' /\
  active_inst f.cf_fn inst'
    (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  ircf_gam_cur fn_meta rma C f.cf_fn
    (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) =
    ircf_gam_cur fn_meta rma C f.cf_fn f.cf_state ==>
  ?t'. bind_outputs f.cf_inst.inst_outputs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state t te)) = SOME t' /\
    frame_reachable vs C stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) f.cf_state stk)
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      (t' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    ircf_cross
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      (ircf_gam_cur fn_meta rma C f.cf_fn
         (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) UNION
       ircf_gam_stk fn_meta rma C stk)
      (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      (t' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
Proof
  strip_tac >> gvs[ircf_R_ret_reachable_def, ircf_R_ret_def] >>
  `step_inst_base ri sr = IntRet ret se` by
    (imp_res_tac ptrSafeRunTheory.step_inst_intret_not_invoke >>
     fs[step_inst_non_invoke]) >>
  `ri.inst_opcode <> DRET` by
    (drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
     `MEM ri (fn_insts fn)` by
       metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
     fs[ptr_discipline_def, EVERY_MEM] >>
     `fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)` by metis_tac[] >>
     CCONTR_TAC >> fs[] >>
     `ri.inst_opcode <> SETFMP` by simp[] >>
     drule_all fn_ptr_ok_non_setfmp >> fs[]) >>
  `se = sr` by
    (drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  drule_all saved_frontier_bounds >> strip_tac >>
  `f.cf_state.vs_initial_fmp = se.vs_initial_fmp` by
    (drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> simp[]) >>
  `ctx_has_dalloca C ==>
    !aid b z. FLOOKUP se.vs_allocas aid = SOME (b,z) ==>
              b + z <= w2n se.vs_initial_fmp` by
    (strip_tac >>
     mp_tac (Q.INST [`vs0` |-> `vs`, `ctx` |-> `C`, `stk` |-> `f::stk`,
                     `inst` |-> `ri`, `s` |-> `sr`]
       frameAllocationOwnershipTheory.frame_reachable_caches_below) >>
     impl_tac >- simp[] >>
     disch_then (qspec_then `0` mp_tac) >> gvs[]) >>
  `!i. i NOTIN ircf_dead (ircf_dst_ids fn_meta rma C) f.cf_state stk /\
       i NOTIN tn.t_mem /\
       (i < f.cf_state.vs_alloca_next \/
        (ctx_has_dalloca C /\ w2n f.cf_state.vs_initial_fmp <= i)) ==>
       i NOTIN ircf_dead (ircf_dst_ids fn_meta rma C) se (f::stk)` by
    (rpt strip_tac >>
     `i NOTIN site_bytes (ircf_dst_ids fn_meta rma C) se.vs_allocas` by
       (simp[site_bytes_def] >> rpt strip_tac >>
        `f.cf_state.vs_alloca_next <= b` by metis_tac[] >>
        `ctx_has_dalloca C ==> b + sz <= w2n se.vs_initial_fmp` by metis_tac[] >>
        gvs[] >> decide_tac) >>
     fs[ircf_dead_def] >> ASM_SET_TAC[]) >>
  qpat_x_assum `se = sr` (SUBST_ALL_TAC o SYM) >>
  RULE_ASSUM_TAC (REWRITE_RULE [ircf_dead_cons]) >>
  drule_all taint_agree_resume_from_callee >>
  simp[merge_callee_state_def] >>
  simp[GSYM merge_callee_state_def] >> strip_tac >>
  qexists_tac `tb` >> simp[] >> rpt conj_tac
  >- (irule frame_reachable_ret >> metis_tac[])
  >- (irule taint_agree_inst_idx >> gvs[]) >>
  `s'.vs_memory = se.vs_memory /\ tb.vs_memory = te.vs_memory` by
    (imp_res_tac o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only >>
     Cases_on `ret.iret_adopt_fmp` >>
     gvs[adopt_return_fmp_def, merge_callee_state_def,
         venom_state_component_equality]) >>
  irule ircf_cross_memory_transport >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem ircf_R_boundary:
  s.vs_prev_bb <> NONE /\
  taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s t /\
  ircf_cross tn (ircf_gam_stk fn_meta rma C stk) s t ==>
  ircf_R D fn_meta rma C stk PG G (entry_taint_vars fn s tn) fn s t
Proof
  strip_tac >> simp[ircf_R_def] >> conj_tac
  >- (qexists_tac `tn` >> simp[]) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  gvs[ircf_cross_def, entry_taint_vars_def] >> gvs[]
QED

Theorem ircf_R_eval_phis:
  ircf_R D fn_meta rma C stk PG G tn fn s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK s1 ==>
  ?t1. eval_phis t bb.bb_instructions = OK t1 /\
    taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s1 stk) tn s1 t1 /\
    ircf_cross tn (ircf_gam_stk fn_meta rma C stk) s1 t1
Proof
  strip_tac >>
  qpat_x_assum `ircf_R _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ircf_R_def]) >>
  `tn = tn0 with t_var := phis_taint s.vs_prev_bb tn0 bb.bb_instructions` by
    (Cases_on `s.vs_prev_bb = NONE`
     >- (gvs[] >> Cases_on `bb.bb_instructions` >>
         gvs[eval_phis_def, eval_one_phi_def, phis_taint_def, AllCaseEqs()]) >>
     gvs[entry_taint_vars_def]) >>
  qpat_x_assum `tn = if _ then _ else _` kall_tac >>
  drule_all taint_agree_eval_phis >> strip_tac >>
  qexists_tac `t1` >> simp[] >>
  `s1.vs_allocas = s.vs_allocas /\ s1.vs_memory = s.vs_memory` by
    (qpat_x_assum `eval_phis s _ = _`
       (mp_tac o MATCH_MP venomExecProofsTheory.eval_phis_only_updates_vs_vars) >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `t1.vs_memory = t.vs_memory` by
    (qpat_x_assum `eval_phis t _ = _`
       (mp_tac o MATCH_MP venomExecProofsTheory.eval_phis_only_updates_vs_vars) >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  fs[ircf_dead_def, ircf_cross_def, entry_taint_vars_def] >> gvs[]
QED

Theorem ircf_gam_cur_phi_prefix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions ==>
  ircf_gam_cur fn_meta rma C fn s = {}
Proof
  strip_tac >> simp[ircf_gam_cur_def, ircf_gam_phi_prefix, EXTENSION]
QED

Theorem ircf_runner_entry:
  ircf_R D fn_meta rma C stk PG G tn fn s t /\
  block_reach vs C stk PG G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp ==>
  ?s1 t1.
    s1 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions /\
    (?tp. eval_phis t (ircf_tbb fn_meta rma C fn bb).bb_instructions = OK tp /\
      t1 = tp with vs_inst_idx := phi_prefix_length
        (ircf_tbb fn_meta rma C fn bb).bb_instructions) /\
    (!inst. active_inst fn inst s1 ==>
      frame_reachable vs C stk PG G tn fn inst s1) /\
    s1.vs_current_bb = t1.vs_current_bb /\ s1.vs_inst_idx = t1.vs_inst_idx /\
    taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s1 stk) tn s1 t1 /\
    ircf_cross tn (ircf_gam_cur fn_meta rma C fn s1 UNION
      ircf_gam_stk fn_meta rma C stk) s1 t1
Proof
  strip_tac >> drule_all ircf_R_eval_phis >> strip_tac >>
  qexistsl_tac [`sp with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
    `t1 with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  simp[ircf_tbb_def, ircf_transform_block_phis] >>
  conj_tac
  >- (rpt strip_tac >> fs[block_reach_def] >> first_x_assum irule >>
      simp[contextCodegenRelTheory.enters_block_def] >> metis_tac[]) >>
  `sp.vs_current_bb = s.vs_current_bb` by
    (qpat_assum `eval_phis s _ = _`
       (mp_tac o MATCH_MP venomExecProofsTheory.eval_phis_only_updates_vs_vars) >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `ircf_gam_cur fn_meta rma C fn
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) = {}` by
    (irule ircf_gam_cur_phi_prefix >> simp[]) >>
  conj_tac >- (fs[taint_agree_def, venom_state_component_equality] >> gvs[]) >>
  conj_tac
  >- (simp[ircf_dead_def] >> irule taint_agree_inst_idx >>
      fs[ircf_dead_def]) >>
  fs[ircf_cross_def] >> gvs[]
QED

(* ===== One block, and the pass ===== *)

Theorem ircf_jump_boundary:
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  fn_inst_ids_distinct fn /\ ircf_no_dst_write_alias fn /\
  ptr_discipline lo C vs /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  inst = EL s.vs_inst_idx bb.bb_instructions /\
  ti = EL s.vs_inst_idx (ircf_tbb fn_meta rma C fn bb).bb_instructions /\
  ircf_block_plan fn bb (ircf_tbb fn_meta rma C fn bb) /\
  MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
  taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s t /\
  ircf_cross tn (ircf_gam_stk fn_meta rma C stk) s t /\
  step_inst_base inst s = OK s' /\ ~s'.vs_halted ==>
  ?t'. step_inst_base ti t = OK t' /\ ~t'.vs_halted /\
    block_reach vs C stk PG (entry_prov fn s' G)
      (entry_taint_vars fn s' tn) fn s' /\
    ircf_R D fn_meta rma C stk PG (entry_prov fn s' G)
      (entry_taint_vars fn s' tn) fn s' t'
Proof
  strip_tac >>
  `ssa_form fn /\ inst.inst_opcode <> INVOKE` by
    gvs[wf_ssa_def, MEM] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `s.vs_inst_idx NOTIN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb)` by
    (strip_tac >>
     `?d sr sz. ircf_fwd_ok fn bb s.vs_inst_idx d sr sz` by
       metis_tac[ircf_block_plan_fwd_ok, ircf_block_plan_def] >>
     gvs[ircf_fwd_ok_def, MEM]) >>
  `ti = inst` by
    (spose_not_then assume_tac >>
     `MEM inst.inst_opcode [MLOAD; SHA3; LOG; CREATE; CREATE2; RETURN; REVERT]` by
       metis_tac[ircf_block_plan_changed_opcode] >> gvs[MEM]) >>
  `inst.inst_outputs = []` by
    (`inst_wf inst` by (fs[fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
     qpat_x_assum `inst_wf inst` mp_tac >>
     gvs[MEM] >> simp[inst_wf_def] >> metis_tac[]) >>
  `taint_ok fn tn inst s` by
    (`~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
      ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT` by
       fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     drule_all_then strip_assume_tac decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     metis_tac[ptr_discipline_def, ptr_state_ok_def]) >>
  drule_all taint_agree_jump >> strip_tac >>
  `step_inst 0 C inst s = OK s' /\ step_inst 0 C inst t = OK t'` by
    simp[step_inst_non_invoke] >>
  `s' = s with <|vs_current_bb := s'.vs_current_bb;
     vs_prev_bb := s'.vs_prev_bb; vs_inst_idx := s'.vs_inst_idx|> /\
   t' = t with <|vs_current_bb := t'.vs_current_bb;
     vs_prev_bb := t'.vs_prev_bb; vs_inst_idx := t'.vs_inst_idx|>` by
    metis_tac[o1LowerDloadPhiEntryTheory.ld_branch_noncontrol] >>
  `s'.vs_memory = s.vs_memory /\ t'.vs_memory = t.vs_memory /\
   s'.vs_allocas = s.vs_allocas` by
    (qpat_assum `s' = _` (fn th =>
       mp_tac (Q.AP_TERM `\x. x.vs_memory` th) >>
       mp_tac (Q.AP_TERM `\x. x.vs_allocas` th)) >>
     qpat_assum `t' = _`
       (mp_tac o Q.AP_TERM `\x. x.vs_memory`) >> simp[]) >>
  `step_taint inst s s' tn = tn /\ s'.vs_prev_bb <> NONE` by
    metis_tac[step_taint_jump] >>
  `~t'.vs_halted` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\x. x.vs_halted`) >> simp[]) >>
  `block_reach vs C stk PG (entry_prov fn s' G)
     (entry_taint_vars fn s' tn) fn s'` by
    metis_tac[frame_reachable_block_reach, is_terminator_def, MEM] >>
  qexists_tac `t'` >> conj_tac >- metis_tac[] >> simp[] >>
  irule ircf_R_boundary >> gvs[ircf_dead_def, ircf_cross_def] >> gvs[]
QED

Theorem ircf_ret_result:
  inst.inst_opcode = RET /\ taint_ok fn tn inst s /\
  taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s t /\
  ircf_cross tn (ircf_gam_cur fn_meta rma C fn s UNION
                 ircf_gam_stk fn_meta rma C stk) s t /\
  step_inst_base inst s = IntRet v s' ==>
  ?t'. step_inst_base inst t = IntRet v t' /\
    taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s' stk) tn s' t' /\
    ircf_cross tn (ircf_gam_stk fn_meta rma C stk) s' t'
Proof
  strip_tac >>
  drule_all taint_agree_ret >> strip_tac >>
  `s' = s /\ t' = t` by
    gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  qexists_tac `t'` >> gvs[ircf_cross_def] >> metis_tac[IN_UNION]
QED

Theorem ircf_invoke_arguments:
  taint_agree dyn D X tn s t /\ taint_ok fn tn inst s /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) ==>
  eval_operands ops s = eval_operands ops t
Proof
  strip_tac >> irule taint_agree_operands_clean >>
  qpat_assum `taint_agree _ _ _ _ _ _` (irule_at Any) >> simp[] >>
  gvs[decode_invoke_def, AllCaseEqs()] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  irule taint_ok_invoke_operand >> metis_tac[MEM]
QED

Theorem ircf_setup_entry:
  frame_reachable vs C stk PG G tn caller inst s /\ active_inst caller inst s /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\ lookup_function nm
  C.ctx_functions = SOME callee /\ eval_operands ops s = SOME args /\ setup_callee callee args s
  = SOME cs /\ taint_ok caller tn inst s /\ taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma
  C) s stk) tn s t /\ ircf_cross tn (ircf_gam_cur fn_meta rma C caller s UNION ircf_gam_stk
  fn_meta rma C stk) s t ==> ?ct. eval_operands ops t = SOME args /\ setup_callee
  (ircf_transform_function fn_meta C.ctx_functions rma callee) args t = SOME ct /\ ircf_R D
  fn_meta rma C ((<| cf_fn := caller; cf_inst := inst; cf_state := s; cf_params := PG; cf_prov
  := G; cf_tvar := tn.t_var |>)::stk) (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY)
  callee cs ct /\ block_reach vs C ((<| cf_fn := caller; cf_inst := inst; cf_state := s;
  cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |>)::stk) (MAP (op_prov G) ops) FEMPTY (tn
  with t_var := FEMPTY) callee cs
Proof
  strip_tac >>
  `eval_operands ops t = SOME args` by
    (drule_all ircf_invoke_arguments >> simp[]) >>
  drule_all frame_reachable_call_block_reach >> strip_tac >>
  qmatch_goalsub_abbrev_tac `setup_callee callee'` >>
  `callee.fn_blocks <> []` by
    (qpat_x_assum `setup_callee callee args s = SOME cs` mp_tac >>
     Cases_on `callee.fn_blocks = []` >> simp[setup_callee_def, NULL_EQ]) >>
  `fn_entry_label callee' = fn_entry_label callee` by
    simp[Abbr `callee'`, ircf_transform_function_entry_label] >>
  `callee'.fn_blocks <> [] /\
   (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (qpat_x_assum `fn_entry_label callee' = fn_entry_label callee` mp_tac >>
     Cases_on `callee'.fn_blocks = []` >>
     simp[fn_entry_label_def, entry_block_def, NULL_EQ]) >>
  drule_all taint_agree_setup_callee >>
  disch_then (qx_choose_then `ct` strip_assume_tac) >>
  qexists_tac `ct` >> simp[] >>
  `cs.vs_prev_bb = NONE /\ cs.vs_allocas = FEMPTY` by
    (qpat_x_assum `setup_callee callee args s = SOME cs` mp_tac >>
     simp[setup_callee_def, NULL_EQ] >>
     disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  simp[ircf_R_def] >> conj_tac
  >- (qpat_x_assum `taint_agree (ctx_has_dalloca C) D _ (tn with t_var := FEMPTY) cs ct` mp_tac >>
      simp[ircf_dead_def, site_bytes_def]) >>
  `cs.vs_memory = s.vs_memory` by
    (qpat_assum `setup_callee callee args s = SOME cs`
       (mp_tac o MATCH_MP setup_callee_shared_fields) >> simp[]) >>
  `ct.vs_memory = t.vs_memory` by
    (qpat_assum `setup_callee callee' args t = SOME ct`
       (mp_tac o MATCH_MP setup_callee_shared_fields) >> simp[]) >>
  qpat_x_assum `ircf_cross _ _ s t` mp_tac >>
  simp[ircf_cross_def, ircf_gam_stk_def]
QED

Theorem ircf_invoke_restore_gam:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = INVOKE /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s' ==>
  ircf_gam_cur fn_meta rma C fn (s' with vs_inst_idx := SUC s.vs_inst_idx) =
    ircf_gam_cur fn_meta rma C fn s /\
  ircf_dead ids (s' with vs_inst_idx := SUC s.vs_inst_idx) stk =
    ircf_dead ids s stk
Proof
  strip_tac >>
  `s'.vs_allocas = s.vs_allocas /\ s'.vs_current_bb = s.vs_current_bb` by
    (drule o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only >>
     Cases_on `ret.iret_adopt_fmp` >>
     gvs[adopt_return_fmp_def, merge_callee_state_def,
         venom_state_component_equality]) >>
  `s.vs_inst_idx NOTIN ircf_fwds bb (ircf_tbb fn_meta rma C fn bb)` by
    gvs[get_instruction_def, ircf_fwds_def] >>
  drule ircf_gam_suc_no_forward >> strip_tac >>
  simp[ircf_gam_cur_def, ircf_dead_def] >>
  irule ircf_gam_suc_no_forward >> simp[]
QED

Theorem ircf_invoke_return_restore:
  f = <| cf_fn := caller; cf_inst := inst; cf_state := s;
         cf_params := params; cf_prov := prov; cf_tvar := saved.t_var |> /\
  ircf_R_ret_reachable vs D fn_meta rma C (f::stk) PG G tn fn ret se te /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  taint_agree (ctx_has_dalloca C) D X0 saved s t /\
  setup_callee fn args s = SOME cs /\ run_blocks k C fn cs = IntRet ret se /\
  lookup_block s.vs_current_bb caller.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ inst.inst_opcode = INVOKE /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s' /\
  active_inst caller inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?t'. bind_outputs inst.inst_outputs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state t te)) = SOME t' /\
    frame_reachable vs C stk params
      (DRESTRICT prov (COMPL (set inst.inst_outputs)))
      (tn with t_var := DRESTRICT saved.t_var (COMPL (set inst.inst_outputs)))
      caller inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
    taint_agree (ctx_has_dalloca C) D
      (ircf_dead (ircf_dst_ids fn_meta rma C)
         (s' with vs_inst_idx := SUC s.vs_inst_idx) stk)
      (tn with t_var := DRESTRICT saved.t_var (COMPL (set inst.inst_outputs)))
      (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC s.vs_inst_idx) /\
    ircf_cross
      (tn with t_var := DRESTRICT saved.t_var (COMPL (set inst.inst_outputs)))
      (ircf_gam_cur fn_meta rma C caller
         (s' with vs_inst_idx := SUC s.vs_inst_idx) UNION
       ircf_gam_stk fn_meta rma C stk)
      (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `s.vs_call_ctx.cc_address = se.vs_call_ctx.cc_address` by
    (drule run_blocks_intret_fields >>
     gvs[setup_callee_def, NULL_EQ]) >>
  drule_all ircf_invoke_restore_gam >> strip_tac >>
  gvs[] >>
  drule ircf_R_ret_reachable_restore >> simp[] >>
  metis_tac[]
QED

Theorem ircf_invoke_recursive_result:
  ctx_wf C /\ fn_sim_below D vs C (ircf_transform_ctx fn_meta rma C) (ircf_R D fn_meta rma C)
  (ircf_R_ret_reachable vs D fn_meta rma C) (SUC k) /\ frame_reachable vs C stk PG G tn caller
  inst s /\ active_inst caller inst s /\ inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME
  (nm,ops) /\ lookup_function nm C.ctx_functions = SOME callee /\ eval_operands ops s = SOME
  args /\ setup_callee callee args s = SOME cs /\ taint_ok caller tn inst s /\ taint_agree (ctx_has_dalloca C) D
  (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s t /\ ircf_cross tn (ircf_gam_cur fn_meta
  rma C caller s UNION ircf_gam_stk fn_meta rma C stk) s t /\ terminates (step_inst k C inst s)
  ==> ?ct m. eval_operands ops t = SOME args /\ setup_callee (ircf_transform_function fn_meta
  C.ctx_functions rma callee) args t = SOME ct /\ fn_run_rel D (ircf_R_ret_reachable vs D
  fn_meta rma C) ((<| cf_fn := caller; cf_inst := inst; cf_state := s; cf_params := PG; cf_prov
  := G; cf_tvar := tn.t_var |>)::stk) (MAP (op_prov G) ops) callee (run_blocks k C callee cs)
  (run_blocks m (ircf_transform_ctx fn_meta rma C) (ircf_transform_function fn_meta
  C.ctx_functions rma callee) ct)
Proof
  simp[] >> strip_tac >>
  `terminates (run_blocks k C callee cs)` by
    (drule_at (Pat `terminates _`) ld_terminating_invoke_inversion >>
     disch_then (qspecl_then [`s`, `k`, `inst`, `C`] mp_tac) >>
     simp[] >> strip_tac >> gvs[]) >>
  drule_all ircf_setup_entry >> simp[] >> strip_tac >>
  `MEM callee C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  drule_all ircf_transform_ctx_lookup >>
  disch_then (qspecl_then [`fn_meta`, `rma`] assume_tac) >>
  `k < SUC k` by simp[] >>
  qpat_x_assum `fn_sim_below _ _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[fn_sim_below_def] >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem ircf_invoke_step_transport:
  ctx_wf C /\ vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  fn_sim_below D vs C (ircf_transform_ctx fn_meta rma C)
    (ircf_R D fn_meta rma C) (ircf_R_ret_reachable vs D fn_meta rma C) (SUC k) /\
  frame_reachable vs C stk PG G tn caller inst s /\
  active_inst caller inst s /\ inst.inst_opcode = INVOKE /\
  lookup_block s.vs_current_bb caller.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  taint_ok caller tn inst s /\
  taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s t /\
  ircf_cross tn (ircf_gam_cur fn_meta rma C caller s UNION
                ircf_gam_stk fn_meta rma C stk) s t /\
  terminates (step_inst k C inst s) ==>
  ?m. case step_inst k C inst s of
    OK s' => ?t'. step_inst m (ircf_transform_ctx fn_meta rma C) inst t = OK t' /\
      !inst'. active_inst caller inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
        ?tn'. frame_reachable vs C stk PG
          (DRESTRICT G (COMPL (set inst.inst_outputs))) tn'
          caller inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
        taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C)
          (s' with vs_inst_idx := SUC s.vs_inst_idx) stk) tn'
          (s' with vs_inst_idx := SUC s.vs_inst_idx)
          (t' with vs_inst_idx := SUC s.vs_inst_idx) /\
        ircf_cross tn'
          (ircf_gam_cur fn_meta rma C caller
             (s' with vs_inst_idx := SUC s.vs_inst_idx) UNION
           ircf_gam_stk fn_meta rma C stk)
          (s' with vs_inst_idx := SUC s.vs_inst_idx)
          (t' with vs_inst_idx := SUC s.vs_inst_idx)
  | _ => dead_result_rel D (step_inst k C inst s)
           (step_inst m (ircf_transform_ctx fn_meta rma C) inst t)
Proof
  strip_tac >>
  drule_at (Pat `terminates _`) ld_terminating_invoke_inversion >>
  disch_then (qspecl_then [`s`, `k`, `inst`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all ircf_invoke_recursive_result >> simp[] >> strip_tac >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  drule ctxLookupAgreeHelpersTheory.lookup_function_selected_name >> strip_tac >>
  `lookup_function callee.fn_name
     (ircf_transform_ctx fn_meta rma C).ctx_functions =
     SOME (ircf_transform_function fn_meta C.ctx_functions rma callee)` by
    (irule ircf_transform_ctx_lookup >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  Cases_on `run_blocks m (ircf_transform_ctx fn_meta rma C)
    (ircf_transform_function fn_meta C.ctx_functions rma callee) ct` >>
  gvs[fn_run_rel_def] >>
  qexists_tac `m` >>
  simp[Once step_inst_def] >>
  rename1 `ircf_R_ret_reachable _ _ _ _ _ _ _ _ _ _ ret se te` >>
  Cases_on `bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t te))`
  >- (gvs[bind_outputs_def, AllCaseEqs()]) >>
  simp[] >> rpt strip_tac >>
  drule_at (Pat `ircf_R_ret_reachable _ _ _ _ _ _ _ _ _ _ _ _ _`)
    ircf_invoke_return_restore >> simp[] >>
  disch_then (qspecl_then [`t`, `tn`] mp_tac) >> simp[] >>
  disch_then drule_all >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality ircf_decode_prefix_identity:
  decode_prefix_reloc_ok G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  taint_agree dyn D X tn s t ==>
  if s.vs_inst_idx < LENGTH bb.bb_instructions /\
     MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
  then
    ?m t' out.
      read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
      step_inst_base (EL s.vs_inst_idx bb.bb_instructions) t = OK t' /\
      (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
      !v. pure_decode_run
        (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
        (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
  else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) t
Proof
  strip_tac >>
  `!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==> lookup_var v t = lookup_var v s` by
    (rpt gen_tac >> strip_tac >>
     drule_all (Q.INST [`op` |-> `Var v`] taint_agree_operand_clean) >>
     simp[eval_operand_def]) >>
  `!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)` by
    (rpt gen_tac >> strip_tac >>
     drule taint_agree_operand_defined >>
     disch_then (qspec_then `Var v` mp_tac) >> fs[eval_operand_def]) >>
  mp_tac (SPEC_ALL decodeStopReachTheory.decode_prefix_reloc_ok_identity) >>
  impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      drule taint_agree_frame >>
      disch_then (fn th =>
        let
          val fields = [``\u:venom_state. u.vs_labels``, ``\u:venom_state. u.vs_call_ctx``,
                        ``\u:venom_state. u.vs_returndata``, ``\u:venom_state. u.vs_code``,
                        ``\u:venom_state. u.vs_data_section``]
        in
          simp (map (fn field => SIMP_RULE (srw_ss()) [] (AP_TERM field th)) fields)
        end)) >>
  disch_then ACCEPT_TAC
QED

Triviality ircf_pure_decode_plan_inst:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  fn_inst_ids_distinct fn /\ ircf_no_dst_write_alias fn /\
  MEM bb fn.fn_blocks /\ ircf_block_plan fn bb tb /\
  i < LENGTH bb.bb_instructions /\
  (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
   (EL i bb.bb_instructions).inst_opcode = ASSERT) ==>
  EL i tb.bb_instructions = EL i bb.bb_instructions
Proof
  strip_tac >>
  `i NOTIN ircf_fwds bb tb` by
    gvs[ircf_fwds_def,pure_decode_opcode_def,operand_only_opcode_def] >>
  CCONTR_TAC >> drule_all ircf_block_plan_changed_opcode >>
  gvs[pure_decode_opcode_def,operand_only_opcode_def]
QED

Triviality ircf_decode_read_updates_output:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK u ==>
  IS_SOME (eval_operands inst.inst_operands s) /\
  (?w. u = update_var out w s)
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs,exec_read1_def,eval_operands_def,AllCaseEqs()] >>
  metis_tac[]
QED

Triviality ircf_decode_read_redirect_updates_output:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK u /\
  IS_SOME (eval_operands (MAP redirect inst.inst_operands) t) ==>
  ?w. step_inst_base (inst with inst_operands := MAP redirect inst.inst_operands) t =
      OK (update_var out w t)
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs,exec_read1_def,eval_operands_def,AllCaseEqs()]
  >- (Cases_on `eval_operand (redirect op1) t` >> fs[] >> metis_tac[])
  >- (Cases_on `eval_operand (redirect op1) t` >> fs[] >> metis_tac[]) >>
  Cases_on `eval_operand (redirect op_offset) t` >>
  Cases_on `eval_operand (redirect op_size) t` >> fs[] >> metis_tac[]
QED

Triviality ircf_decode_read_exec_block:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  step_inst_base inst s = OK u /\
  pure_decode_run instrs (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  SUC s.vs_inst_idx + LENGTH instrs <= LENGTH bb.bb_instructions /\
  (!j. j < LENGTH instrs /\
       (pure_decode_opcode (EL j instrs).inst_opcode \/ (EL j instrs).inst_opcode = ASSERT) ==>
       EL (SUC s.vs_inst_idx + j) bb.bb_instructions = EL j instrs) ==>
  ?post. exec_block k C bb s = Abort Revert_abort post
Proof
  strip_tac >>
  `!i. i < LENGTH instrs /\
       (pure_decode_opcode (EL i instrs).inst_opcode \/ (EL i instrs).inst_opcode = ASSERT) ==>
       get_instruction bb (SUC s.vs_inst_idx + i) = SOME (EL i instrs)` by
    (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `SUC s.vs_inst_idx + i < LENGTH bb.bb_instructions` by decide_tac >>
     qpat_assum `!j. j < LENGTH instrs /\ _ ==> _` (qspec_then `i` mp_tac) >>
     (impl_tac >- asm_rewrite_tac[]) >>
     disch_tac >> pure_rewrite_tac[get_instruction_def] >> asm_rewrite_tac[]) >>
  drule_all (Q.INST [`fuel` |-> `k`, `ctx` |-> `C`, `suffix` |-> `instrs`]
    decodeAbortBlockTheory.decode_read_block_observations) >>
  metis_tac[]
QED

Triviality ircf_decode_read_window_exec_block:
  get_instruction tb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  step_inst_base inst s = OK u /\
  read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
  pure_decode_run
    (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
    (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  LENGTH tb.bb_instructions = LENGTH bb.bb_instructions /\
  (!i. SUC s.vs_inst_idx <= i /\ i <= m /\
       (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
        (EL i bb.bb_instructions).inst_opcode = ASSERT) ==>
       EL i tb.bb_instructions = EL i bb.bb_instructions) ==>
  ?post. exec_block k C tb s = Abort Revert_abort post
Proof
  strip_tac >>
  `s.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions` by
    fs[read_window_anchored_def] >>
  irule ircf_decode_read_exec_block >>
  qexistsl_tac [`inst`,`TAKE (m - s.vs_inst_idx)
    (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`,`u`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (PURE_REWRITE_TAC [LENGTH_TAKE_EQ,LENGTH_DROP] >>
      gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
      `j < m - s.vs_inst_idx /\ j + SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
        (qpat_assum `j < (if _ then _ else _)` mp_tac >>
         IF_CASES_TAC >> simp[] >> decide_tac) >>
      qpat_assum `pure_decode_opcode _ \/ _` mp_tac >>
      qpat_assum `j < m - s.vs_inst_idx` (fn th =>
        qpat_assum `j + SUC s.vs_inst_idx < LENGTH bb.bb_instructions` (fn bound =>
          simp_tac bool_ss [EL_TAKE,EL_DROP,th,bound])) >>
      disch_then assume_tac >>
      qpat_assum `!i. SUC s.vs_inst_idx <= i /\ _ ==> _`
        (qspec_then `j + SUC s.vs_inst_idx` mp_tac) >>
      impl_tac >- (conj_tac >- decide_tac >> conj_tac >- decide_tac >>
                   first_assum ACCEPT_TAC) >>
      simp_tac bool_ss [Q.SPECL [`SUC s.vs_inst_idx`,`j`] arithmeticTheory.ADD_COMM])
  >- (PURE_REWRITE_TAC [LENGTH_TAKE_EQ,LENGTH_DROP] >>
      IF_CASES_TAC >> fs[] >> decide_tac)
QED

Theorem ircf_runner_halted_ok:
  !D lo vs C fn_meta rma k stk PG G tn fn s t bb inst u.
    o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
    EVERY ircf_no_dst_write_alias C.ctx_functions /\
    ptr_discipline lo C vs /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
    ~ctx_has_dalloca C /\ taint_within D C vs /\ dead_wf D /\
    fn_sim_below D vs C (ircf_transform_ctx fn_meta rma C)
      (ircf_R D fn_meta rma C)
      (ircf_R_ret_reachable vs D fn_meta rma C) (SUC k) /\
    MEM fn C.ctx_functions /\
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
    taint_agree (ctx_has_dalloca C) D (ircf_dead (ircf_dst_ids fn_meta rma C) s stk) tn s t /\
    ircf_cross tn (ircf_gam_cur fn_meta rma C fn s UNION
      ircf_gam_stk fn_meta rma C stk) s t /\
    terminates (step_inst k C inst s) /\
    (!u. step_inst k C inst s = OK u ==> is_terminator inst.inst_opcode) /\
    step_inst k C inst s = OK u /\ u.vs_halted ==>
    ?m. block_step_rel D vs C (ircf_R D fn_meta rma C)
      (ircf_R_ret_reachable vs D fn_meta rma C) stk PG fn
      (exec_block k C bb s)
      (exec_block m (ircf_transform_ctx fn_meta rma C)
        (ircf_tbb fn_meta rma C fn bb) t)
Proof
  rpt gen_tac >> strip_tac >>
  `~s.vs_halted` by metis_tac[frame_reachable_not_halted] >>
  drule venomStepPropsTheory.step_inst_ok_halted >> simp[]
QED

Theorem ircf_R_ret_execution_transport:
  ircf_R_ret D fm rma C stk PG G tn fn v s t /\
  execution_equiv {} t u /\ t.vs_current_bb = u.vs_current_bb /\
  t.vs_prev_bb = u.vs_prev_bb ==>
  ircf_R_ret D fm rma C stk PG G tn fn v s u
Proof
  strip_tac >>
  `(t with vs_inst_idx := s.vs_inst_idx) =
   (u with vs_inst_idx := s.vs_inst_idx)` by
    metis_tac[passSharedPropsTheory.execution_equiv_normalize_index] >>
  gvs[ircf_R_ret_def] >>
  fs[ircf_cross_def, stateEquivTheory.execution_equiv_def,
     stateFrameTheory.execution_frame_eq_reconstruct] >>
  qpat_x_assum `_ = u` (SUBST1_TAC o SYM) >> simp[] >> metis_tac[]
QED

Theorem ircf_block_step_clear_nops:
  bb_well_formed tb /\
  block_step_rel D vs C (ircf_R D fm rma C)
    (ircf_R_ret_reachable vs D fm rma C) stk PG fn r
    (run_block m tc tb t) ==>
  block_step_rel D vs C (ircf_R D fm rma C)
    (ircf_R_ret_reachable vs D fm rma C) stk PG fn r
    (run_block m tc (clear_nops_block tb) t)
Proof
  strip_tac >>
  drule passSharedPropsTheory.clear_nops_run_block_equiv >>
  disch_then (qspecl_then [`m`, `tc`, `t`] mp_tac) >>
  Cases_on `run_block m tc tb t` >>
  Cases_on `run_block m tc (clear_nops_block tb) t` >>
  Cases_on `r` >>
  gvs[stateEquivTheory.result_equiv_def, block_step_rel_def, fn_run_rel_def]
  >- metis_tac[stateEquivPropsTheory.state_equiv_empty_eq]
  >- (fs[dead_result_rel_def, stateEquivTheory.execution_equiv_def,
         stateFrameTheory.execution_frame_eq_reconstruct] >>
      strip_tac >> qpat_x_assum `_ = v'` (SUBST1_TAC o SYM) >> gvs[])
  >- (strip_tac >> gvs[dead_result_rel_def])
  >> rpt strip_tac >>
  `v'.vs_current_bb = v.vs_current_bb /\ v'.vs_prev_bb = v.vs_prev_bb` by
    metis_tac[passSharedPropsTheory.run_block_IntRet_control] >>
  fs[ircf_R_ret_reachable_def] >>
  qexistsl_tac [`G`, `tn`] >> conj_tac
  >- (irule ircf_R_ret_execution_transport >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ircf_try_forward_well_formed[local]:
  ircf_try_forward ctx bb k = SOME ins /\ bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions := ins)
Proof
  strip_tac >>
  drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  drule ircf_try_forward_inst_fields >> strip_tac >>
  irule passSharedPropsTheory.bb_well_formed_transfer >>
  qexists_tac `bb.bb_instructions` >> simp[] >>
  conj_tac >> rpt strip_tac >>
  Cases_on `i = k` >> gvs[mk_nop_inst_def, is_terminator_def]
QED

Theorem ircf_tbb_well_formed:
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY ircf_no_dst_write_alias C.ctx_functions /\
  MEM fn C.ctx_functions /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
  bb_well_formed (ircf_tbb fm rma C fn bb)
Proof
  strip_tac >>
  `bb_well_formed bb` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM, wf_function_def] >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM]) >>
  simp[ircf_tbb_def, ircf_transform_block_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL fold_block (F,_,bb) _` >>
  `!ks acc. bb_well_formed (SND (SND acc)) ==>
     bb_well_formed (SND (SND (FOLDL fold_block acc ks)))` suffices_by simp[] >>
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >>
  PairCases_on `acc` >> gvs[Abbr `fold_block`] >>
  Cases_on `h >= LENGTH acc2.bb_instructions` >> simp[] >>
  Cases_on `(EL h acc2.bb_instructions).inst_opcode <> MCOPY` >> simp[] >>
  Cases_on `ircf_try_forward acc1 acc2 h` >> simp[] >>
  metis_tac[ircf_try_forward_well_formed]
QED
