(*
 * FmpLowering's stage simulation relation, between a source state of the
 * raw context (run at fmp, including certified scratch restores) and a
 * target state of the
 * lowered context (threads a runner through BUMP and INVOKE, reclaims at
 * the restores).  Definitions only: establishing and preserving the
 * relation are the later pieces' obligations.
 *
 * A site map sm sends each live nonempty source DALLOCA site (b,z), as the
 * ghost provenance G names it, to its target address c and the inst_id of
 * the DALLOCA that made it.  sm is one map for the whole call stack: a
 * callee's sites are added above its entry and dropped at its RET.
 * Variables are related only while live. Memory agrees below eom and on
 * the sites of sm.
 *
 * TOP-LEVEL:
 *   fmp_ld_sites      - sm as LowerDload's site triples
 *   fmp_sites_ok      - geometry of sm
 *   fmp_value_rel     - one value
 *   fmp_env_rel       - a frame's variables
 *   fmp_params_rel    - a frame's parameters
 *   fmp_frame_covers  - base coverage of a frame's own sites
 *   fmp_ledger_link   - a frame's own sites are its ledger's regions
 *   fmp_stage_lowered - the target function is FmpLowering's output
 *   fmp_stage_plan    - its reclaim plan
 *   fmp_stage_root    - where its root instruction counts
 *   fmp_stage_tidx    - the control map, source index to target index
 *   fmp_frame_base    - a frame's source entry fmp
 *   fmp_frame_lo      - a frame's target entry runner
 *   fmp_frame_rel     - one frame, before or after its point's restores
 *   fmp_saved_rel     - the saved caller frames
 *   fmp_stage_rel     - the joint relation
 *   fmp_stage_ctx     - the stage theorems' premises
 *   fmp_target_run    - the next n target instructions of a block
 *   fmp_stage_result  - related exec_block results
 *   fmp_invoke_sim    - an INVOKE step is simulated
 *)
Theory fmpStageRel
Ancestors
  fmpLowerSequenceExec fmpLowerReclaimPlan fmpLedgerProps fmpLowerDefs
  fmpEntryRootPhase
  fmpReclaimDefs fmpAliasDefs fmpAnalysisDefs livenessDefs analysisSimDefs
  o1LowerDloadRelocationKernel o1LowerDloadShared ptrDiscipline
  o1PassContract venomPassSchedule venomCompilerTypes unitShapeDefs
  venomPassDispatcher fmpRestoreErase rich_list
  passSimulationDefs contextCodegenRel venomExecSemantics venomState
  venomInst cfgDefs alist finite_map words list relation arithmetic

(* ===== The site map ===== *)

(* Why: the LowerDload kernels (ld_value_agree, ld_memory_agree) and their
   per-op lemmas take sites as (source base, target base, size). *)
Definition fmp_ld_sites_def:
  fmp_ld_sites (sm : (num # num) |-> (num # num)) =
    FMAP_MAP2 (\(k,v). (FST k, FST v, SND k)) sm
End

Theorem FLOOKUP_fmp_ld_sites:
  FLOOKUP (fmp_ld_sites sm) (b,z) =
    case FLOOKUP sm (b,z) of
      NONE => NONE
    | SOME (c,id) => SOME (b,c,z)
Proof
  simp[fmp_ld_sites_def, FLOOKUP_DEF, FMAP_MAP2_THM] >>
  rw[] >> Cases_on `sm ' (b,z)` >> simp[]
QED

(* Why: memory reasoning needs the sites nonempty and disjoint on both
   sides, the source ones below the raw frontier raw_fmp, and the target
   ones in [fmp0, lo), so a BUMP from the runner lo overlaps none. *)
Definition fmp_sites_ok_def:
  fmp_sites_ok sm fmp0 raw0 lo (raw_fmp : bytes32) <=>
    (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
       0 < z /\ raw0 <= b /\ b + z <= w2n raw_fmp /\
       fmp0 <= c /\ c + z <= lo /\ c <= b) /\
    (!b z c id d w e jd.
       FLOOKUP sm (b,z) = SOME (c,id) /\ FLOOKUP sm (d,w) = SOME (e,jd) /\
       (b,z) <> (d,w) ==>
       (b + z <= d \/ d + w <= b) /\ (c + z <= e \/ e + w <= c))
End

(* ===== Values, variables and parameters ===== *)

(* Zero-size sites can share a key with different targets. Their base
   moves down independently in the decode-abort relocation certificate. *)
Definition fmp_value_rel_def:
  fmp_value_rel sm (h : (num # num) option) m x y <=>
    case h of
      NONE => ld_value_agree (fmp_ld_sites sm) h m x y
    | SOME (b,z) =>
        if z = 0 then ?c. c <= b /\ y = x + n2w c - n2w b
        else ld_value_agree (fmp_ld_sites sm) h m x y
End

Theorem fmp_dalloca_value_extend:
  (!k v. FLOOKUP sm k = SOME v ==> FLOOKUP sm' k = SOME v) /\
  fmp_value_rel sm h m x y ==> fmp_value_rel sm' h m x y
Proof
  Cases_on `h` >- simp[fmp_value_rel_def, ld_value_agree_def] >>
  rename1 `SOME site` >> PairCases_on `site` >>
  Cases_on `site1 = 0` >> simp[fmp_value_rel_def] >>
  simp[ld_value_agree_pointer, FLOOKUP_fmp_ld_sites] >>
  strip_tac >>
  `FLOOKUP sm' (site0,site1) = FLOOKUP sm (site0,site1)` by
    (Cases_on `FLOOKUP sm (site0,site1)` >> gvs[AllCaseEqs()]) >>
  gvs[]
QED

(* Why: the target defines every variable the source does (it runs the
   same definitions), so a PHI reading a dead operand still succeeds.
   Values are related only for live variables: nothing else is read
   again, and a reclaim frees only sites no live variable points into, so
   a restore can drop them from sm.  The return-pc variable differs (the
   target's token is the runner), but RET drops it. *)
Definition fmp_env_rel_def:
  fmp_env_rel sm fn live G tv s t <=>
    !v x. FLOOKUP s.vs_vars v = SOME x ==>
      ?y. FLOOKUP t.vs_vars v = SOME y /\
          (MEM v live /\ ~retpc_var fn v ==>
           fmp_value_rel sm (FLOOKUP G v)
             (op_taint (entry_taint with t_var := tv) (Var v)) x y)
End

(* Why: PARAM reads the user arguments, which the target passes in the
   same positions; a callee taking the FMP gets the runner after them. *)
Definition fmp_params_rel_def:
  fmp_params_rel sm PG s t <=>
    LENGTH s.vs_params <= LENGTH t.vs_params /\
    !k. k < LENGTH s.vs_params ==>
      fmp_value_rel sm (if k < LENGTH PG then EL k PG else NONE) {}
        (EL k s.vs_params) (EL k t.vs_params)
End

(* Why: fmp_restore_contract needs fmp_base_covers for the provenance "v
   points into an own site of sm made by DALLOCA id".  Only the frame's
   own sites are covered, those at or above its entry fmp eb and below
   its runner lo: a callee receives its caller's pointers through PARAM,
   which its own analysis doesn't trace, and its sites lie above its
   caller's lo. *)
Definition fmp_frame_covers_def:
  fmp_frame_covers (sm : (num # num) |-> (num # num)) env (eb:num) (lo:num) G <=>
    !v b z c id.
      FLOOKUP G v = SOME (b,z) /\ FLOOKUP sm (b,z) = SOME (c,id) /\
      eb <= b /\ c < lo ==>
      MEM id (fmp_bases env v)
End

(* Why: each own site of sm at or above the ledger's bottom is a region of
   the ledger with the same DALLOCA, so the sites a restore must drop
   (those at or above its new runner) are exactly the popped regions'.
   Own sites below the bottom are the ones a join dropped from the
   analysis stack; they end at or below the bottom, so no restore of this
   frame reaches them. *)
Definition fmp_ledger_link_def:
  fmp_ledger_link (sm : (num # num) |-> (num # num)) (eb:num) (lo:num) regions <=>
    !b z c id.
      FLOOKUP sm (b,z) = SOME (c,id) /\ eb <= b /\ c < lo ==>
      ((if regions = [] then lo else (LAST regions).fr_lo) <= c ==>
       ?r. MEM r regions /\ r.fr_lo = c /\ r.fr_hi = c + z /\ r.fr_site = id) /\
      (c < (if regions = [] then lo else (LAST regions).fr_lo) ==>
       c + z <= (if regions = [] then lo else (LAST regions).fr_lo))
End

(* ===== The lowered function and the control map ===== *)

(* Why: each target function is FmpLowering's output for its source
   function in some observed context (ctx_pass_stage), and runner is the
   variable that output threads. *)
Definition fmp_stage_lowered_def:
  fmp_stage_lowered infos ctx runner fn fn' <=>
    let erased = strip_dalloca_restores fn in
    let erased_ctx = strip_ctx_dalloca_restores ctx in
    lookup_function fn.fn_name ctx.ctx_functions = SOME fn /\
    pre_fmp_syntax_ok fn /\
    analyze_fmp_context erased_ctx = SOME infos /\
    erase_dalloca_restores infos fn = erased /\
    ?sp sp'. ir_supply_covers_fn sp fn /\
             fmp_lower_function_with_info infos erased_ctx sp erased =
               SOME (fn',sp') /\
             runner = FST (fresh_ir_var sp)
End

(* The pass computes its plan on the erased function. Keep its points
   in raw coordinates for the stage relation. *)
Definition fmp_stage_plan_def:
  fmp_stage_plan infos ctx fn =
    case analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
           (strip_dalloca_restores fn) of
      NONE => FEMPTY
    | SOME plan =>
        alist_to_fmap (FLAT (MAP (\bb.
          FLAT (MAPi (\idx i.
            if i.inst_opcode = SETFMP then [] else
              case FLOOKUP plan
                (bb.bb_label,fmp_erased_index bb.bb_instructions idx) of
                NONE => []
              | SOME mark => [((bb.bb_label,idx),mark)])
            bb.bb_instructions)) fn.fn_blocks))
End

(* Why: a function taking the FMP gets one root instruction in its entry
   block (fmp_install_root), counted in the control map from source index
   rp on.  Elsewhere it sits before RETPC_PARAM (at LENGTH users), and the
   source step of RETPC_PARAM runs both, so rp is one past it.  In the
   context entry it sits after the parameters (none, by o1_fn_shape), and
   runs before the frame's first related point.  NONE when there is no
   runner. *)
Definition fmp_stage_root_def:
  fmp_stage_root infos ctx fn =
    if fn.fn_fmp_signature = NONE /\
       (case FLOOKUP infos fn.fn_name of
          SOME info => info.fi_needs_fmp
        | NONE => F)
    then
      case (split_fmp_entry fn, fn.fn_blocks) of
        (SOME (FmpEntryLayout users retpc rest), bb::bbs) =>
          SOME (bb.bb_label,
                if fn_is_context_entry ctx fn
                then LENGTH users + LENGTH (OPTION_TO_LIST retpc)
                else SUC (LENGTH users))
      | _ => NONE
    else NONE
End

(* The positions count source indices up to each installed root. *)
Definition fmp_stage_roots_def:
  fmp_stage_roots infos ctx fn =
    case fmp_stage_root infos ctx fn of
      NONE => []
    | SOME (entry,rp) =>
        if fn_is_context_entry ctx fn then
          MAP (\lbl. (lbl,
            if lbl = entry then rp
            else case lookup_block lbl fn.fn_blocks of
                   SOME bb => phi_prefix_length bb.bb_instructions
                 | NONE => 0))
            (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
               SOME labels => labels | NONE => [])
        else [(entry,rp)]
End

Definition fmp_stage_root_at_def:
  fmp_stage_root_at infos ctx fn lbl =
    OPTION_MAP (\rp. (lbl,rp)) (ALOOKUP (fmp_stage_roots infos ctx fn) lbl)
End

Definition fmp_stage_entry_phase_def:
  fmp_stage_entry_phase infos ctx fn lbl idx =
    fmp_entry_phase infos (strip_dalloca_restores fn) lbl
      (case fmp_stage_root_at infos ctx fn lbl of
         SOME (rl,rp) => rp <= idx
       | NONE => F)
End

Definition fmp_stage_before_root_def:
  fmp_stage_before_root infos ctx fn lbl idx <=>
    if fn_is_context_entry ctx fn then
      fmp_stage_entry_phase infos ctx fn lbl idx = FmpBeforeUse
    else
      case fmp_stage_root_at infos ctx fn lbl of
        SOME (rl,rp) => idx < rp
      | NONE => F
End

(* Why: the control map.  Source index idx of block lbl sits at this target
   index, the start of its restores: each earlier point contributes its
   restore (one if the plan has one there) and its expansion (four for
   DALLOCA, one otherwise), plus the root from its position on. The
   pre-FMP row permits only certified SETFMPs, which contribute zero. *)
Definition fmp_stage_tidx_def:
  fmp_stage_tidx (plan : fmp_reclaim_plan) root lbl insts idx =
    SUM (GENLIST (\j. let op = (EL j insts).inst_opcode in
                      if op = SETFMP then 0
                      else (if (lbl,j) IN FDOM plan then 1 else 0) +
                           (if op = DALLOCA then 4 else 1))
                 idx) +
    (case root of
       SOME (rl,rp) => if lbl = rl /\ rp <= idx then 1 else 0
     | NONE => 0)
End

(* ===== Frames ===== *)

(* Why: a frame's own sites are the ones at or above the source FMP it was
   entered with (the caller's at its INVOKE, setup_callee). *)
Definition fmp_frame_base_def:
  fmp_frame_base raw0 [] = raw0 /\
  fmp_frame_base raw0 (f::stk) = w2n f.cf_state.vs_fmp
End

(* Why: likewise on the target, the runner it was entered with: the
   initial fmp at the root, else the caller's runner at its INVOKE. *)
Definition fmp_frame_lo_def:
  fmp_frame_lo fmp0 [] = fmp0 /\
  fmp_frame_lo fmp0 ((t:venom_state,lo:num)::ts) = lo
End

Definition fmp_entry_floor_witness_def:
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl floor <=>
    ?rl ri bb id bound.
      fmp_stage_root_at infos ctx fn rl = SOME (rl,ri) /\
      RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) rl lbl /\
      (IS_SOME (fmp_stage_root_at infos ctx fn lbl) ==> rl = lbl) /\
      lookup_block rl fn'.fn_blocks = SOME bb /\
      get_instruction bb ri = SOME (mk_inst id INITIAL_FMP [Lit bound] [runner]) /\
      floor = venomLayout$initial_fmp_value fmp0 (w2n bound) /\
      (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) rl l ==>
        ?ending. FLOOKUP fn.fn_bb_eom l = SOME ending /\ ending <= floor)
End

(* A certified source restore can leave its dead region at the top
   of the target ledger until FmpLowering's next reclaim point. *)
Definition fmp_stage_frontier_def:
  fmp_stage_frontier infos fn erased env live sm seed raw_base lo regions raw_fmp <=>
    fmp_frontier_rel seed raw_base lo raw_fmp \/
    ?r rs block idx bb restore.
      regions = r::rs /\
      fmp_frontier_rel seed raw_base r.fr_lo raw_fmp /\
      oEL block fn.fn_blocks = SOME bb /\
      get_instruction bb idx = SOME restore /\
      MEM (block,idx) (certified_dalloca_restores infos fn) /\
      restore.inst_operands = [Var r.fr_mark] /\
      ~fmp_allocation_live env (fn_insts erased) live r.fr_site /\
      (!b z. FLOOKUP sm (b,z) <> SOME (r.fr_lo,r.fr_site))
End

Definition fmp_ledger_source_marks_def:
  fmp_ledger_source_marks seed raw_base s regions <=>
    !r. MEM r regions ==> ?u. lookup_var r.fr_mark s = SOME u /\
                             fmp_frontier_rel seed raw_base r.fr_lo u
End

(* Why: one frame of fn, source state s and target state t of fn', with
   entry fmp eb, entry runner elo and runner lo.  With restored = F, t is
   at the start of the source point's restores; with restored = T (an
   INVOKE, a terminator, or a DALLOCA about to step, and every saved
   frame) it is past them, with the popped stack.  Past the root the
   runner holds lo, the ledger tiles the analysis stack's regions up to lo
   and links them to sm, and the own sites are covered.  Before the root
   the entry runner is where the root reads it. *)
Definition fmp_frame_rel_def:
  fmp_frame_rel sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t <=>
    ?infos ctx runner.
      let lbl = s.vs_current_bb in
      let idx = s.vs_inst_idx in
      let insts = (case lookup_block lbl fn.fn_blocks of
                     SOME bb => bb.bb_instructions | NONE => []) in
      let erased = strip_dalloca_restores fn in
      let eidx = fmp_erased_index insts idx in
      let live = liveness_analyze erased in
      let plan = fmp_stage_plan infos ctx fn in
      let roots = fmp_stage_roots infos ctx fn in
      fmp_stage_lowered infos ctx runner fn fn' /\
      lbl = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
      t.vs_inst_idx =
        fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl) lbl insts idx +
        (if restored /\ (lbl,idx) IN FDOM plan then 1 else 0) /\
      fmp_env_rel sm fn (live_vars_at live lbl eidx) G tv s t /\
      fmp_params_rel sm PG s t /\
      s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
      s.vs_block_ctx = t.vs_block_ctx /\
      s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
      s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
      w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
      (fn_is_context_entry ctx fn /\
       (roots = [] \/ fmp_stage_before_root infos ctx fn lbl idx) ==>
         fmp_frontier_rel fmp0 raw0 lo s.vs_fmp) /\
      elo <= lo /\
      eb <= w2n s.vs_fmp /\
      (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
         (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
      (case roots of
         [] => lo = elo
       | _ =>
         ?env states st stack.
           fmp_base_analyze (fn_insts erased) = SOME env /\
           fmp_reclaim_states infos erased = SOME states /\
           df_at NONE states lbl eidx = SOME st /\
           stack = (if restored /\
                       (EL idx insts).inst_opcode <> SETFMP
                    then SND (fmp_pop_at infos erased live env
                                (lbl,eidx) (EL idx insts) st)
                    else st.frs_stack) /\
           fmp_frame_covers sm env eb lo
             (DRESTRICT G (set (live_vars_at live lbl eidx))) /\
           (if fmp_stage_before_root infos ctx fn lbl idx then
              lo = elo /\ stack = [] /\
              (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
              (~fn_is_context_entry ctx fn ==>
                 fmp_frontier_rel elo eb lo s.vs_fmp /\
                 LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
                 LENGTH s.vs_params < LENGTH t.vs_params /\
                 EL (LENGTH s.vs_params) t.vs_params = n2w elo)
            else
              lookup_var runner t = SOME (n2w lo) /\
              ?regions.
                fmp_ledger_ok (fn_insts fn) env t lo regions /\
                MAP (\r. r.fr_mark) regions = stack /\
                EVERY (\r. elo <= r.fr_lo) regions /\
                fmp_ledger_link sm eb lo regions /\
                (if fn_is_context_entry ctx fn then
                   ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
                          fmp_stage_frontier infos fn erased env (live_vars_at live lbl eidx)
                            sm seed raw0 lo regions s.vs_fmp /\
                          EVERY (\r. seed <= r.fr_lo) regions /\
                          fmp_ledger_source_marks seed raw0 s regions
                 else
                   fmp_stage_frontier infos fn erased env (live_vars_at live lbl eidx)
                     sm elo eb lo regions s.vs_fmp /\
                   fmp_ledger_source_marks elo eb s regions)))
End

Theorem fmp_frame_frontier_le:
  fmp_frame_rel sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t ==>
  lo <= w2n s.vs_fmp \/
  (lo = elo /\ eb < elo) \/
  ?infos r block idx bb restore.
    r.fr_hi = lo /\ r.fr_lo <= w2n s.vs_fmp /\
    oEL block fn.fn_blocks = SOME bb /\
    get_instruction bb idx = SOME restore /\
    MEM (block,idx) (certified_dalloca_restores infos fn) /\
    restore.inst_operands = [Var r.fr_mark]
Proof
  simp[fmp_frame_rel_def] >> strip_tac >>
  Cases_on `fn_is_context_entry ctx fn` >> gvs[] >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  Cases_on `fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` >>
  gvs[fmp_stage_frontier_def] >>
  rpt (qpat_x_assum `fmp_frontier_rel _ _ _ _ \/ _` strip_assume_tac) >>
  gvs[fmp_ledger_ok_def] >>
  imp_res_tac fmp_frontier_rel_le >> gvs[] >>
  `elo <= w2n s.vs_fmp \/ eb < elo` by decide_tac >> gvs[] >>
  qpat_assum `oEL _ _.fn_blocks = SOME _` mp_tac >>
  qpat_assum `get_instruction _ _ = SOME _` mp_tac >>
  qpat_assum `MEM (_,_) (certified_dalloca_restores _ _)` mp_tac >>
  qpat_assum `_.inst_operands = [Var _.fr_mark]` mp_tac >>
  qpat_assum `fmp_frontier_rel _ _ _ _` (mp_tac o MATCH_MP fmp_frontier_rel_le) >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]
QED

Theorem fmp_frame_frontier_bound:
  fmp_frame_rel sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t ==>
  lo = elo \/ lo < dimword (:256)
Proof
  simp[fmp_frame_rel_def] >> strip_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  Cases_on `fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` >>
  gvs[] >> Cases_on `fn_is_context_entry ctx fn` >> gvs[] >>
  Cases_on `regions` >> gvs[fmp_stage_frontier_def, fmp_ledger_ok_def] >>
  drule fmp_frontier_rel_le >> strip_tac >> disj2_tac >>
  irule LESS_EQ_LESS_TRANS >> goal_assum (drule_at Any) >> simp[w2n_lt]
QED

(* Why: the saved caller frames, innermost first, each with its target
   state at the INVOKE and its runner there, which is its callee's entry
   runner. *)
Definition fmp_saved_rel_def:
  (fmp_saved_rel C' sm fmp0 raw0 [] [] <=> T) /\
  (fmp_saved_rel C' sm fmp0 raw0 (f::stk) ((t,lo)::ts) <=>
     (?fn'. lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fn' /\
        fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
          (fmp_frame_lo fmp0 ts) lo T f.cf_fn fn' f.cf_params f.cf_prov
          f.cf_tvar f.cf_state t) /\
     f.cf_state.vs_halted = t.vs_halted /\
     fmp_saved_rel C' sm fmp0 raw0 stk ts) /\
  (fmp_saved_rel C' sm fmp0 raw0 [] (_::_) <=> F) /\
  (fmp_saved_rel C' sm fmp0 raw0 (_::_) [] <=> F)
End

Triviality fmp_saved_rel_frontier_bound:
  !ts stk. fmp0 < dimword (:256) /\ fmp_saved_rel C' sm fmp0 raw0 stk ts ==>
  fmp_frame_lo fmp0 ts < dimword (:256)
Proof
  Induct >> simp[fmp_frame_lo_def] >>
  map_every qx_gen_tac [`saved`, `stk`] >>
  Cases_on `stk` >> PairCases_on `saved` >>
  gvs[fmp_saved_rel_def, fmp_frame_lo_def] >>
  metis_tac[fmp_frame_frontier_bound]
QED

Definition fmp_entry_snapshot_def:
  (fmp_entry_snapshot fn s lo [] [] = SOME (fn,s,lo)) /\
  (fmp_entry_snapshot fn s lo (f::stk) ((t,n)::ts) =
     fmp_entry_snapshot f.cf_fn f.cf_state n stk ts) /\
  (fmp_entry_snapshot fn s lo [] ((t,n)::ts) = NONE) /\
  (fmp_entry_snapshot fn s lo (f::stk) [] = NONE)
Termination
  WF_REL_TAC `measure (\(fn,s,lo,stk,ts). LENGTH stk)` >> simp[]
End

Definition fmp_locked_floor_def:
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor <=>
    ?entry src elo entry' infos ctx runner.
      fmp_entry_snapshot fn s lo stk ts = SOME (entry,src,elo) /\
      lookup_function entry.fn_name C'.ctx_functions = SOME entry' /\
      fmp_stage_lowered infos ctx runner entry entry' /\
      fn_is_context_entry ctx entry /\
      case fmp_stage_entry_phase infos ctx entry src.vs_current_bb src.vs_inst_idx of
        FmpBeforeUse => floor = NONE
      | FmpPendingRoot => floor = NONE /\
          fmp_entry_floor_witness infos ctx runner entry entry' fmp0
            src.vs_current_bb elo /\
          fmp_frontier_rel elo raw0 elo src.vs_fmp
      | FmpAfterUse =>
          ?seed. floor = SOME seed /\
            fmp_entry_floor_witness infos ctx runner entry entry' fmp0
              src.vs_current_bb seed /\
            seed <= raw0 /\ seed <= elo /\ raw0 <= w2n src.vs_fmp
End

Definition fmp_memory_ceiling_def:
  (fmp_memory_ceiling eom NONE = eom) /\
  (fmp_memory_ceiling eom (SOME floor) = MIN eom floor)
End

Theorem fmp_entry_after_use_has_no_root:
  fn_is_context_entry ctx fn /\
  MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn)) ==>
  fmp_stage_entry_phase infos ctx fn lbl idx = FmpAfterUse /\
  fmp_stage_root_at infos ctx fn lbl = NONE
Proof
  strip_tac >>
  simp[fmp_stage_entry_phase_def, fmp_entry_phase_def, fmp_stage_root_at_def,
       fmp_stage_roots_def] >>
  Cases_on `fmp_stage_root infos ctx fn` >> simp[alistTheory.ALOOKUP_def] >>
  rename1 `SOME p` >> PairCases_on `p` >>
  Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >>
  simp[alistTheory.ALOOKUP_def, alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF] >>
  metis_tac[fmp_entry_roots_before_use]
QED

Theorem fmp_entry_lock_successor:
  fn_is_context_entry ctx fn /\
  fmp_stage_entry_phase infos ctx fn lbl idx = FmpAfterUse /\
  MEM next (cfg_succs_of (cfg_analyze fn) lbl) ==>
  fmp_stage_entry_phase infos ctx fn next next_idx = FmpAfterUse /\
  fmp_stage_root_at infos ctx fn next = NONE
Proof
  strip_tac >>
  drule fmp_strip_cfg_edge >> strip_tac >>
  irule fmp_entry_after_use_has_no_root >> simp[] >>
  fs[fmp_stage_entry_phase_def, fmp_entry_phase_def, AllCaseEqs(), EXISTS_MEM]
  >- (irule fmp_entry_after_use_closed >> qexists_tac `lbl` >> simp[RTC_SINGLE]) >>
  metis_tac[fmp_entry_touch_locks]
QED

Theorem fmp_entry_floor_witness_block_end:
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed ==>
  ?ending. FLOOKUP fn.fn_bb_eom lbl = SOME ending /\ ending <= seed
Proof
  simp[fmp_entry_floor_witness_def] >> metis_tac[]
QED

Theorem fmp_entry_snapshot_source:
  !stk fn s lo ts entry src elo.
    fmp_entry_snapshot fn s lo stk ts = SOME (entry,src,elo) ==>
    (entry,src) = if stk = [] then (fn,s)
                  else ((LAST stk).cf_fn,(LAST stk).cf_state)
Proof
  Induct >> rpt gen_tac >> Cases_on `ts`
  >- simp[fmp_entry_snapshot_def]
  >- (rename1 `fmp_entry_snapshot _ _ _ [] (p::ps) = _ ==> _` >>
      PairCases_on `p` >> simp[fmp_entry_snapshot_def])
  >- simp[fmp_entry_snapshot_def] >>
  rename1 `fmp_entry_snapshot _ _ _ (_::stk) (p::ps) = _ ==> _` >>
  PairCases_on `p` >> simp[fmp_entry_snapshot_def] >>
  Cases_on `stk` >> fs[LAST_DEF] >> metis_tac[]
QED

Theorem fmp_entry_floor_successor:
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
  MEM next (cfg_succs_of (cfg_analyze fn) lbl) /\
  fmp_stage_root_at infos ctx fn next = NONE ==>
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 next seed
Proof
  simp[fmp_entry_floor_witness_def] >> strip_tac >>
  qexistsl_tac [`rl`, `ri`, `bb`, `id`, `bound`] >> simp[] >>
  irule RTC_TRANS >> qexists_tac `lbl` >> simp[] >>
  irule RTC_SINGLE >> simp[]
QED

(* Why: the joint relation at a source point (stk PG G tn fn s, as
   frame_reachable names them) and the target state t with saved frames
   ts: the geometry of sm, the active frame, the saved frames, and the
   state all frames share (memory, ld_shared_agree's fields, the return
   data, the halt flag). *)
Definition fmp_stage_rel_def:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts <=>
    fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
    (?fn'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
       fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
         (fmp_frame_lo fmp0 ts) lo restored fn fn' PG G tn.t_var s t) /\
    fmp_saved_rel C' sm fmp0 raw0 stk ts /\
    (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
       (case floor of
          NONE => sm = FEMPTY
        | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
       ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
         tn.t_mem s.vs_memory t.vs_memory) /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
    s.vs_returndata = t.vs_returndata /\ s.vs_halted = t.vs_halted
End

Theorem fmp_mem_frontier_bound:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  lo < dimword (:256)
Proof
  simp[fmp_stage_rel_def] >> strip_tac >>
  drule fmp_frame_frontier_bound >> strip_tac >> simp[] >>
  irule fmp_saved_rel_frontier_bound >> conj_tac
  >- (fs[fmp_frame_rel_def] >>
      qpat_x_assum `w2n t.vs_initial_fmp = fmp0` (SUBST1_TAC o SYM) >>
      simp[w2n_lt]) >>
  qexistsl_tac [`C'`, `raw0`, `sm`, `stk`] >> simp[]
QED

Definition fmp_stage_point_rel_def:
  fmp_stage_point_rel inst D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts <=>
    fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
    ?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
       (case floor of
          NONE => sm = FEMPTY
        | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
       access_ok (fmp_memory_ceiling eom floor) G fn inst s /\
       ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
         tn.t_mem s.vs_memory t.vs_memory
End

Theorem fmp_memory_ceiling_access:
  access_ok eom G fn inst s /\
  (!seed. floor = SOME seed /\ seed < eom ==>
    ?ending. ending <= seed /\ access_ok ending G fn inst s) ==>
  access_ok (fmp_memory_ceiling eom floor) G fn inst s
Proof
  strip_tac >> Cases_on `floor` >> simp[fmp_memory_ceiling_def] >>
  rename1 `MIN eom seed` >> Cases_on `seed < eom` >>
  fs[arithmeticTheory.MIN_DEF, arithmeticTheory.NOT_LESS] >>
  fs[access_ok_def] >> rpt strip_tac >>
  imp_res_tac arithmeticTheory.LESS_EQ_LESS_TRANS >> metis_tac[]
QED

Theorem fmp_locked_floor_entry_bound:
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts (SOME seed) ==>
  ?entry src elo ending.
    fmp_entry_snapshot fn s lo stk ts = SOME (entry,src,elo) /\
    FLOOKUP entry.fn_bb_eom src.vs_current_bb = SOME ending /\ ending <= seed
Proof
  simp[fmp_locked_floor_def] >> strip_tac >>
  Cases_on `fmp_stage_entry_phase infos ctx entry src.vs_current_bb src.vs_inst_idx` >>
  gvs[] >> drule fmp_entry_floor_witness_block_end >> metis_tac[]
QED

Theorem fmp_locked_floor_access:
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
  access_ok eom G fn inst s /\
  (!entry src elo ending.
    fmp_entry_snapshot fn s lo stk ts = SOME (entry,src,elo) /\
    FLOOKUP entry.fn_bb_eom src.vs_current_bb = SOME ending ==>
    ending <= eom /\ access_ok ending G fn inst s) ==>
  access_ok (fmp_memory_ceiling eom floor) G fn inst s
Proof
  strip_tac >> irule fmp_memory_ceiling_access >> simp[] >>
  rpt strip_tac >> qpat_x_assum `floor = SOME seed` SUBST_ALL_TAC >>
  drule fmp_locked_floor_entry_bound >> metis_tac[]
QED

Theorem fmp_stage_point_from_access:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  (!floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor ==>
    access_ok (fmp_memory_ceiling eom floor) G fn inst s) ==>
  fmp_stage_point_rel inst D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts
Proof
  simp[fmp_stage_point_rel_def] >> strip_tac >>
  fs[fmp_stage_rel_def] >> metis_tac[]
QED

(* ===== Shapes of the step statements ===== *)

(* Why: the frozen stage theorems' premises, at the raw source state vs,
   which every piece of the simulation assumes. *)
Definition fmp_stage_ctx_def:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom <=>
    ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
      (o1_walk_view rpolicy 3) C C' /\
    o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\
    o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
    code_layout_valid vs' /\
    vs = vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |> /\
    o1_inv D 3 C vs /\ fmp_variant_room (SOME fmp) C' vs' /\
    max_live_eom C = SOME eom
End

Definition fmp_stage_context_def:
  fmp_stage_context shape walk rows D C C' vs vs' fmp eom <=>
    walk C C' /\ dead_wf D /\ shape C /\
    o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
    code_layout_valid vs' /\
    vs = vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |> /\
    rows D C C' vs /\ fmp_variant_room (SOME fmp) C' vs' /\
    max_live_eom C = SOME eom
End

Theorem fmp_stage_ctx_instance:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom <=>
  fmp_stage_context o1_ctx_shape
    (ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
      (o1_walk_view rpolicy 3))
    (\dt src dst st. o1_pre 3 src dst /\ o1_inv dt 3 src st)
    D C C' vs vs' fmp eom
Proof
  simp[fmp_stage_ctx_def, fmp_stage_context_def] >> metis_tac[]
QED

(* Why: one source step is matched by the next n instructions of the
   target's block (restores, an expansion, the root), run straight-line;
   t' is past them. *)
Definition fmp_target_run_def:
  fmp_target_run fuel C' name t n t' <=>
    ?fn' bb' t1.
      lookup_function name C'.ctx_functions = SOME fn' /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      t.vs_inst_idx + n <= LENGTH bb'.bb_instructions /\
      run_insts fuel C' (TAKE n (DROP t.vs_inst_idx bb'.bb_instructions)) t =
        OK t1 /\
      t' = t1 with vs_inst_idx := t.vs_inst_idx + n
End

(* Why: what exec_block of a related point gives, as run_blocks and the
   INVOKE step consume it: a halt or abort related by dead_result_rel; a
   RET at a related point, returning the same values (they carry no
   provenance, so the relation makes them equal) in its unchanged state;
   or a jump from a related point, past its restores, to the same block. *)
Definition fmp_stage_result_def:
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' <=>
    case r of
      Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r' /\
        (ab = Revert_abort /\ se.vs_returndata = [] ==>
         !ab' te. r' = Abort ab' te ==> te.vs_returndata = []) /\
        !ab' te. r' = Abort ab' te ==>
          LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | Error e => F
    | IntRet ir se =>
        ?ri sr G tn sm lo tr fn' ri' kr jr.
          ri.inst_opcode = RET /\ active_inst fn ri sr /\
          frame_reachable F vs C stk PG G tn fn ri sr /\
          fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sr lo tr ts /\
          lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
          active_inst fn' ri' tr /\
          step_inst kr C ri sr = IntRet ir se /\ se = sr /\
          step_inst kr C' ri' tr = IntRet jr tr /\ r' = IntRet jr tr /\
          jr.iret_values = ir.iret_values /\
          ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE
    | OK se =>
        ?bi sb G tn sm lo tb fn' bi' kb te.
          MEM bi.inst_opcode [JMP; JNZ; DJMP] /\ active_inst fn bi sb /\
          frame_reachable F vs C stk PG G tn fn bi sb /\
          fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
          lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
          active_inst fn' bi' tb /\
          step_inst kb C bi sb = OK se /\ step_inst kb C' bi' tb = OK te /\
          r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
          se.vs_current_bb = te.vs_current_bb /\
          se.vs_prev_bb = te.vs_prev_bb
End

(* Why: the INVOKE case of the runner induction (run_defs_ind's step_inst
   predicate): from a related point past the INVOKE's restores, the target
   INVOKE matches the source one, returning to a related point with the
   same runner, on the source's fuel; the site map may change across the
   call. *)
Definition fmp_invoke_sim_def:
  fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k inv s <=>
    !stk PG G tn fn sm lo t ts fn' inv' r.
      fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ ~s.vs_halted /\
      frame_reachable F vs C stk PG G tn fn inv s /\ active_inst fn inv s /\
      inv.inst_opcode = INVOKE /\
      fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
        stk PG G tn fn s lo t ts /\
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
      active_inst fn' inv' t /\
      step_inst k C inv s = r /\ terminates r ==>
      ?r'.
        step_inst k C' inv' t = r' /\
        case r of
          OK s1 =>
            ?t1 tn1 next sm1.
              r' = OK t1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable F vs C stk PG
                (DRESTRICT G (COMPL (set inv.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_stage_rel D C' sm1 (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
                stk PG (DRESTRICT G (COMPL (set inv.inst_outputs))) tn1 fn
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
        | Halt se => dead_result_rel D r r'
        | Abort ab se => dead_result_rel D r r' /\
            (ab = Revert_abort /\ se.vs_returndata = [] ==>
             !ab' te. r' = Abort ab' te ==> te.vs_returndata = []) /\
            !ab' te. r' = Abort ab' te ==>
              LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F
End

Theorem fmp_value_rel_add_same[local]:
  fmp_value_rel sm h {} x y ==>
  fmp_value_rel sm h {} (x + u) (y + u)
Proof
  Cases_on `h`
  >- (simp[fmp_value_rel_def] >> strip_tac >> imp_res_tac ld_value_agree_clean >>
      gvs[ld_value_agree_scalar, word_agree_except_def]) >>
  rename1 `SOME site` >> PairCases_on `site` >>
  Cases_on `site1 = 0` >>
  simp[fmp_value_rel_def, ld_value_agree_pointer] >>
  strip_tac
  >- (qexists_tac `c` >> simp[WORD_ADD_SUB_ASSOC, AC WORD_ADD_ASSOC WORD_ADD_COMM]) >>
  qexistsl [`b`, `c`, `z`] >> simp[WORD_ADD_SUB_ASSOC, AC WORD_ADD_ASSOC WORD_ADD_COMM]
QED

Theorem fmp_value_rel_add:
  fmp_value_rel sm h1 {} x1 y1 /\ fmp_value_rel sm h2 {} x2 y2 /\
  (h1 = NONE \/ h2 = NONE) /\
  h = (case h1 of NONE => h2 | SOME id => h1) ==>
  fmp_value_rel sm h {} (x1 + x2) (y1 + y2)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> Cases_on `h1` >> fs[]
  >- (`x1 = y1` by (fs[fmp_value_rel_def] >> metis_tac[ld_value_agree_clean]) >>
      metis_tac[fmp_value_rel_add_same, WORD_ADD_COMM]) >>
  `x2 = y2` by (fs[fmp_value_rel_def] >> metis_tac[ld_value_agree_clean]) >>
  metis_tac[fmp_value_rel_add_same]
QED

Theorem fmp_value_rel_sub:
  fmp_value_rel sm h {} x1 y1 /\ fmp_value_rel sm NONE {} x2 y2 ==>
  fmp_value_rel sm h {} (x1 - x2) (y1 - y2)
Proof
  strip_tac >> `x2 = y2` by (fs[fmp_value_rel_def] >> metis_tac[ld_value_agree_clean]) >>
  rewrite_tac[GSYM (CONJUNCT1 (CONJUNCT2 WORD_SUB_INTRO))] >>
  metis_tac[fmp_value_rel_add_same]
QED
