(* O2 dead-store stage at positions 30 and 31. *)
Theory o2DseKeyRound
Ancestors
  o2DseCandidates While
  o2DsePair o2DseAccessSupplier o2DseStale o2PtrRow o2PtrRunDriver
  o2PassContract o1RequestContract o1PassContract ptrDiscipline pointerConfinedDefs
  unitMemInv unitShapeDefs venomRetProps ctxLookupAgreeHelpers passSimulationDefs
  passTransform deadStoreElimLocal deadStoreElimSafety deadStoreElimPending
  deadStoreElimLiveness deadStoreElimStructure deadStoreElimDefs basePtrDefs cfgDefs
  dfgDefs venomExecSemantics venomInst venomState arithmetic combin pred_set list finite_map
  ptrStaticDiscipline

fun bnorm tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm))

(* ===== The skeleton's relations, generic in the space and the terminal
   relation TR ===== *)

val dse_block_pair_g =
  ``\sp ids (A:call_frame list -> call_frame list -> (num # num) option list ->
           (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
           venom_state -> venom_state -> bool) stk stk' PG fn s t.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?t1 G tn tg. enters_block (dse_single_pass (ids fn) sp fn) t t1 /\
                  A stk stk' PG G tn tg fn inst s1 t1``

val dse_return_pair_g =
  ``\(A:call_frame list -> call_frame list -> (num # num) option list ->
           (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
           venom_state -> venom_state -> bool) stk stk' PG fn ret se te.
    ?G tn tg inst s t.
      A stk stk' PG G tn tg fn inst s t /\
      inst.inst_opcode = RET /\ ~decode_stop G tn fn s /\
      step_inst_base inst s = IntRet ret se /\ step_inst_base inst t = IntRet ret te``

val dse_run_result_g =
  ``\A TR stk stk' PG fn r r'.
    case r of
      IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair_g) A stk stk' PG fn ret se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | OK _ => F
    | Error _ => F``

val dse_block_result_g =
  ``\sp ids A TR stk stk' PG fn r r'.
    case r of
      OK se => ?te. r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
        (^dse_block_pair_g) sp ids A stk stk' PG fn se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val dse_step_result_g =
  ``\sp ids A TR stk stk' PG fn inst s t r r'.
    case r of
      OK se =>
        if is_terminator inst.inst_opcode then
          (^dse_block_result_g) sp ids A TR stk stk' PG fn r r'
        else ?te. r' = OK te /\
          !inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
            ?G1 tn1 tg1. A stk stk' PG G1 tn1 tg1 fn inst1
              (se with vs_inst_idx := SUC s.vs_inst_idx)
              (te with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val dse_round_selection_g =
  ``\sp C ids.
    !fn bb idx inst.
      MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks /\
      idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
      inst.inst_id IN ids fn ==>
      is_memory_def_opcode sp inst.inst_opcode /\
      effects_in_space sp inst /\
      (ml_is_fixed (bp_get_write_location (dfg_build_function fn)
                      (bp_analyze (cfg_analyze fn) fn) inst sp) \/
       IS_SOME (bp_get_write_location (dfg_build_function fn)
                  (bp_analyze (cfg_analyze fn) fn) inst sp).ml_alloca) /\
      ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
        (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
          inst sp) sp fn bb idx``

(* Saved frames, generic in the space and the saved-state relation Q: the
   saved taints are existential, the target's below the source's, each
   frame's cf_tvar its own side's. *)
val dse_saved_frames_agree_g =
  ``\sp ids (Q:taint -> venom_state -> venom_state -> bool).
    LIST_REL (\f g.
      g.cf_fn = dse_single_pass (ids f.cf_fn) sp f.cf_fn /\
      g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
      ?saved saved_tg.
        Q saved f.cf_state g.cf_state /\ taint_below_free {} saved_tg saved /\
        saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar)``

val dse_saved_frames_agree =
  ``\ids (R:dead -> (num -> bool) -> taint -> venom_state -> venom_state -> bool) D.
    LIST_REL (\f g.
      g.cf_fn = dse_single_pass (ids f.cf_fn) AddrSp_Memory f.cf_fn /\
      g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
      ?saved saved_tg.
        R D {} saved f.cf_state g.cf_state /\ taint_below_free {} saved_tg saved /\
        saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar)``

val dse_joint_pair =
  ``\vs C C' ids R D stk' PG G tg fn' j t.
    ?stk tn fn inst s hs h hs' h' P Fr.
      fn' = dse_single_pass (ids fn) AddrSp_Memory fn /\
      j = dse_inst (ids fn) AddrSp_Memory inst /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      frame_history vs C stk PG G tn fn inst s hs h /\
      frame_history vs C' stk' PG G tg fn' j t hs' h' /\
      (^dse_saved_frames_agree) ids R D stk stk' /\
      R D Fr tn s t /\ taint_below_free Fr tg tn /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn) fn h s P /\
      EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn (ids fn) h s P Fr``

(* The run on whole contexts, for any instance. *)

val dse_round_context_lift_statement =
  ``C' = C with ctx_functions := MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\
    RunRel = (^dse_run_result_g) A TR /\
    B = (^dse_block_pair_g) sp ids A /\
    (!fuel ctx fn s. ctx = C ==> !stk stk' PG t.
      wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks fuel C fn s) ==>
      RunRel stk stk' PG fn (run_blocks fuel C fn s)
         (run_blocks fuel C' (dse_single_pass (ids fn) sp fn) t)) /\
    (!name fn lbl.
      C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl ==>
      B [] [] [] fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ==>
    !fuel. terminates (run_context fuel C vs) ==>
      TR (run_context fuel C vs) (run_context fuel C' vs)``

Theorem dse_round_context_lift:
  ^(bnorm dse_round_context_lift_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt strip_tac >>
  `!ret se. run_context fuel C vs <> IntRet ret se` by
    (rpt gen_tac >> irule venomRetPropsTheory.run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def, entry_fn_no_return_def] >>
     metis_tac[]) >>
  Cases_on `C.ctx_entry` >- gvs[run_context_def, terminates_def] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >- gvs[run_context_def, terminates_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >- gvs[run_context_def, run_function_def, terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `fn' = dse_single_pass (ids fn) sp fn` >>
  `C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl` by
    (conj_tac >- simp[] >> conj_tac
     >- (mp_tac (Q.SPECL [`name`, `C.ctx_functions`,
          `\f. dse_single_pass (ids f) sp f`] lookup_function_map) >>
         simp[Abbr `fn'`, dse_single_pass_def, function_map_transform_def]) >>
     Cases_on `fn.fn_blocks` >>
     gvs[Abbr `fn'`, fn_entry_label_def, entry_block_def, dse_single_pass_def,
         function_map_transform_def, block_map_transform_def]) >>
  `run_context fuel C vs = run_blocks fuel C fn s0` by
    simp[run_context_def, run_function_def, Abbr `s0`] >>
  `run_context fuel C' vs = run_blocks fuel C' fn' s0` by
    (qpat_x_assum `C' = _` kall_tac >>
     simp[run_context_def, run_function_def, Abbr `s0`]) >>
  `wf_function fn` by
    (qpat_assum `lookup_function name C.ctx_functions = SOME fn`
       (assume_tac o MATCH_MP (SPEC_ALL lookup_function_MEM)) >>
     qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (strip_assume_tac o REWRITE_RULE [o1_ctx_shape_at_def]) >>
     qpat_assum `EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >> simp[o1_fn_shape_at_def]) >>
  `B [] [] [] fn s0 s0` by
    (qpat_x_assum `!n f l. _ ==> B [] [] [] f _ _`
       (qspecl_then [`name`, `fn`, `lbl`] mp_tac) >>
     asm_rewrite_tac[] >> simp_tac bool_ss [Abbr `s0`]) >>
  qpat_x_assum `!fuel ctx fn s. ctx = C ==> _` (qspecl_then [`fuel`, `C`, `fn`, `s0`] mp_tac) >>
  simp_tac bool_ss [] >>
  disch_then (qspecl_then [`[]`, `[]`, `[]`, `s0`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  qpat_assum `Abbrev (fn' = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `run_context fuel C vs = _` (SUBST1_TAC o SYM) >>
  qpat_assum `run_context fuel C' vs = _` (SUBST1_TAC o SYM) >>
  qpat_x_assum `RunRel = _` SUBST1_TAC >> BETA_TAC >>
  Cases_on `run_context fuel C vs` >> fs[terminates_def]
QED

(* ===== 4. The keyed round ===== *)

(* Saved frames: at an internal call nothing is pending, so the target
   frame is the source frame with the transformed function. *)
val dse_key_saved_frames =
  ``\ids sp. LIST_REL (\f g. g = f with cf_fn := dse_single_pass (ids f.cf_fn) sp f.cf_fn)``

(* The keyed active pair: the landed local agreement and pending invariant
   of the old pass, at a reachable source point. *)
val dse_key_pair =
  ``\vs C ids sp stk stk' PG G tn (tg:taint) fn inst s t.
    ?P bb.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      (^dse_key_saved_frames) ids sp stk stk' /\
      dse_local_agrees sp P s t /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) sp fn bb
        s.vs_inst_idx P s``

(* The keyed terminal relation: main's at a halt; at an abort the same
   kind, return data, requests and memory. *)
val dse_key_terminal =
  ``\D r r'. case (r, r') of
      (Halt s, Halt t) => dead_result_rel D r r'
    | (Abort a s, Abort a' t) =>
        a' = a /\ t.vs_returndata = s.vs_returndata /\
        t.vs_requests = s.vs_requests /\ t.vs_memory = s.vs_memory
    | _ => F``

(* The source's taint widened at the pending keys of the round's own
   space, as memory's is widened by its free set: the target's pairs at
   keys outside P are in the source's.  The other space and the
   immutables are not widened. *)
val dse_key_slack =
  ``\sp (P:(mem_loc # (num # num)) list) (tn:taint).
    tn with <| t_stor := if sp = AddrSp_Storage
                         then tn.t_stor UNION {(k,b) | (k,b) | MEM k (dse_pending_keys P)}
                         else tn.t_stor;
               t_trans := if sp = AddrSp_Transient
                          then tn.t_trans UNION {(k,b) | (k,b) | MEM k (dse_pending_keys P)}
                          else tn.t_trans |>``

(* A reachable target point of the keyed round and its source point.  The
   target's stack is its own: its frames hold the target's variable taints,
   only below the source's; the saved states are equal (P is empty at an
   INVOKE). *)
val dse_key_joint =
  ``\vs C (C':venom_context) ids sp stk' PG G tg fn' j t.
    ?stk tn fn inst s P bb.
      fn' = dse_single_pass (ids fn) sp fn /\ j = dse_inst (ids fn) sp inst /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      (^dse_saved_frames_agree_g) sp ids (\saved s t. s = t) stk stk' /\
      taint_below_free {} tg ((^dse_key_slack) sp P tn) /\
      dse_local_agrees sp P s t /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) sp fn bb
        s.vs_inst_idx P s``

(* Pointer-derived variables are excluded at keyed addresses. *)
val dse_key_untracked =
  ``\C. !fn. MEM fn C.ctx_functions ==>
      ?R. FINITE R /\
        (!inst out rest.
           MEM inst (fn_insts fn) /\
           (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
            inst.inst_opcode = BUMP) /\
           inst.inst_outputs = out::rest ==> out IN R) /\
        (!inst v rest.
           MEM inst (fn_insts fn) /\
           MEM inst.inst_opcode [SLOAD; SSTORE; TLOAD; TSTORE; CALLDATALOAD; DLOAD] /\
           inst.inst_operands = Var v :: rest ==>
           v NOTIN pointer_derived_vars fn R)``

val dse_key_round_hyps =
  ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    C' = C with ctx_functions := MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    (^dse_round_selection_g) sp C ids /\
    (^dse_key_untracked) C``

val dse_key_rel_eqs =
  ``A = (^dse_key_pair) vs C ids sp /\ TR = (^dse_key_terminal) D``

(* The four obligations of the skeleton, and the entry, at the keyed
   relations.  The deleted-store step's non-static fact comes from
   o1_run_state_ok vs through frame_reachable_while_unrestricted,
   frame_reachable_raw (frameRawProjection) and raw_reachable_call_ctx. *)
val dse_key_frame_statement =
  ``^dse_key_round_hyps /\ ^dse_key_rel_eqs ==>
    !stk stk' PG G tn tg fn inst s t.
      A stk stk' PG G tn tg fn inst s t ==>
      MEM fn C.ctx_functions /\ active_inst fn inst s /\
      t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx``

val dse_key_step_statement =
  ``^dse_key_round_hyps /\ ^dse_key_rel_eqs /\
    StepRel = (^dse_step_result_g) sp ids A TR ==>
    !stk stk' PG G tn tg fn inst s t r.
      A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
      inst.inst_opcode <> INVOKE /\ step_inst_base inst s = r /\ (!e. r <> Error e) ==>
      StepRel stk stk' PG fn inst s t r (step_inst_base (dse_inst (ids fn) sp inst) t)``

val dse_key_stop_statement =
  ``^dse_key_round_hyps /\ ^dse_key_rel_eqs /\
    BlockRel = (^dse_block_result_g) sp ids A TR ==>
    !fuel stk stk' PG G tn tg fn bb inst s t.
      A stk stk' PG G tn tg fn inst s t /\ decode_stop G tn fn s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb s.vs_inst_idx = SOME inst /\
      terminates (exec_block fuel C bb s) ==>
      BlockRel stk stk' PG fn (exec_block fuel C bb s)
        (exec_block fuel C' (block_map_transform (dse_inst (ids fn) sp) bb) t)``

val dse_key_invoke_statement =
  ``^dse_key_round_hyps /\ ^dse_key_rel_eqs /\
    StepRel = (^dse_step_result_g) sp ids A TR /\
    B = (^dse_block_pair_g) sp ids A ==>
    !stk stk' PG G tn tg fn inst s t name ops callee args cs.
      A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
      inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
      lookup_function name C.ctx_functions = SOME callee /\
      eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
      dse_inst (ids fn) sp inst = inst /\ wf_function callee /\
      ?f g CP ct.
        eval_operands ops t = SOME args /\
        setup_callee (dse_single_pass (ids callee) sp callee) args t = SOME ct /\
        B (f::stk) (g::stk') CP callee cs ct /\
        !ret se te u.
          (^dse_return_pair_g) A (f::stk) (g::stk') CP callee ret se te /\
          bind_outputs inst.inst_outputs ret.iret_values
            (adopt_return_fmp ret (merge_callee_state s se)) = SOME u ==>
          ?u'. bind_outputs inst.inst_outputs ret.iret_values
                 (adopt_return_fmp ret (merge_callee_state t te)) = SOME u' /\
               StepRel stk stk' PG fn inst s t (OK u) (OK u')``

val dse_key_entry_statement =
  ``^dse_key_round_hyps /\ ^dse_key_rel_eqs /\
    B = (^dse_block_pair_g) sp ids A ==>
    !name fn lbl.
      C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl ==>
      B [] [] [] fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)``

Theorem dse_key_frame:
  ^(bnorm dse_key_frame_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `A = _` SUBST_ALL_TAC >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >>
  strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  fs[dse_local_agrees_def, dse_operational_agrees_def]
QED

Theorem dse_key_bp_untracked[local]:
  ^(bnorm ``(^dse_key_untracked) C /\ EVERY wf_ssa C.ctx_functions /\
    MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
    MEM inst.inst_opcode [SLOAD; SSTORE; TLOAD; TSTORE; CALLDATALOAD; DLOAD] /\
    inst.inst_operands = Var v :: rest ==>
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!fn. MEM fn C.ctx_functions ==> ?R. _` drule >> strip_tac >>
  `v NOTIN pointer_derived_vars fn R` by metis_tac[] >>
  `ssa_form fn` by fs[EVERY_MEM, venomWfTheory.wf_ssa_def] >>
  irule concretizeAnalysisSupportTheory.bp_supported_outside >>
  qexists_tac `pointer_derived_vars fn R` >> simp[] >>
  irule basePtrConvergenceTheory.bp_analyze_invariant >> simp[] >> conj_tac
  >- simp[concretizeAnalysisSupportTheory.bp_supported_def, bp_get_ptrs_def] >>
  rpt strip_tac >>
  simp[bp_one_pass_def] >>
  irule concretizeAnalysisSupportTheory.bp_supported_pass_aux >> simp[] >>
  rpt strip_tac >>
  irule concretizeAnalysisSupportTheory.bp_supported_inst >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `?out tail. i.inst_outputs = out::tail /\ out = v'` by
        (Cases_on `i.inst_outputs` >> gvs[bp_inst_output_def, inst_output_def, AllCaseEqs()]) >>
      `v' IN R` by metis_tac[MEM] >>
      metis_tac[pointerClosureTheory.pointer_derived_vars_roots, SUBSET_DEF]) >>
  qexists_tac `fn` >> simp[] >>
  metis_tac[pointerClosureTheory.pointer_derived_vars_closed]
QED

(* For a key-space definition the excepted id is a store, which reads no
   location of its own space, so the exception is vacuous. *)
Theorem dse_suffix_dead_except_key:
  MEM space [AddrSp_Storage; AddrSp_Transient] /\ MEM bb fn.fn_blocks /\
  (!i. MEM i (fn_insts fn) /\ i.inst_id = id ==> i.inst_opcode IN {SSTORE; TSTORE}) /\
  dse_suffix_dead_except cfg FEMPTY bp loc id space fn bb idx ==>
  dse_suffix_dead cfg FEMPTY bp loc space fn bb idx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_id = id ==>
       ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc i` by
    (rpt strip_tac >>
     `i.inst_opcode IN {SSTORE; TSTORE}` by metis_tac[] >>
     fs[MEM, dse_inst_reads_alias_def, bp_get_read_location_def,
        memAliasDefsTheory.ma_may_alias_def, memLocDefsTheory.ml_empty_def, memLocDefsTheory.may_overlap_def] >>
     gvs[]) >>
  `!bb j. MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
          (EL j bb.bb_instructions).inst_id = id ==>
     ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc
       (EL j bb.bb_instructions)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, EL_MEM] >>
  fs[dse_suffix_dead_def, dse_suffix_dead_except_def,
     block_has_unclobbered_read_def, dse_block_has_unclobbered_read_except_def] >>
  metis_tac[]
QED

Theorem dse_key_selected_opcode[local]:
  MEM sp [AddrSp_Storage; AddrSp_Transient] /\
  is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i ==>
  (sp = AddrSp_Storage /\ i.inst_opcode = SSTORE) \/
  (sp = AddrSp_Transient /\ i.inst_opcode = TSTORE)
Proof
  simp[] >> metis_tac[deadStoreElimProofsTheory.effects_in_space_storage_is_sstore,
                     deadStoreElimProofsTheory.effects_in_space_transient_is_tstore]
QED

Theorem dse_key_store_shape[local]:
  inst_wf i /\ i.inst_opcode IN {SSTORE; TSTORE} ==>
  i.inst_outputs = [] /\ ?addr value. i.inst_operands = [addr; value]
Proof
  simp[] >> strip_tac >> gvs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Theorem dse_key_selected_stores[local]:
  ^(bnorm ``^(dse_round_selection_g) sp C ids /\ (^dse_key_untracked) C /\
    EVERY wf_ssa C.ctx_functions /\ MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    MEM fn C.ctx_functions /\ fn_inst_wf fn ==>
    all_dead_stores (ids fn INTER IMAGE (\i. i.inst_id) (set (fn_insts fn)))
      (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn) sp fn``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[all_dead_stores_def, PULL_EXISTS] >> rpt strip_tac >>
  drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  qpat_x_assum `MEM _ bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `idx < LENGTH bb.bb_instructions` >>
  qexistsl_tac [`bb`, `idx`] >>
  qpat_assum `i = EL idx bb.bb_instructions` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  simp[] >>
  Q.SUBGOAL_THEN `is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i /\
   (ml_is_fixed (bp_get_write_location (dfg_build_function fn)
       (bp_analyze (cfg_analyze fn) fn) i sp) \/
    IS_SOME (bp_get_write_location (dfg_build_function fn)
       (bp_analyze (cfg_analyze fn) fn) i sp).ml_alloca) /\
   ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY
      (bp_analyze (cfg_analyze fn) fn) (bp_get_write_location (dfg_build_function fn)
       (bp_analyze (cfg_analyze fn) fn) i sp) sp fn bb idx` (map_every assume_tac o CONJUNCTS)
  >- metis_tac[] >>
  `i.inst_opcode IN {SSTORE; TSTORE}` by (simp[] >> metis_tac[dse_key_selected_opcode]) >>
  `inst_wf i` by
    metis_tac[venomWfTheory.fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
  drule_all dse_key_store_shape >> strip_tac >>
  `!j. MEM j (fn_insts fn) /\ j.inst_id = i.inst_id ==>
        j.inst_opcode IN {SSTORE; TSTORE}` by
    (rpt strip_tac >>
     qpat_assum `MEM j (fn_insts fn)`
       (strip_assume_tac o MATCH_MP venomFnInstsProofsTheory.fn_insts_mem_block) >>
     rename1 `MEM bbj fn.fn_blocks` >>
     qpat_x_assum `MEM j bbj.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `k < LENGTH bbj.bb_instructions` >>
     `is_memory_def_opcode sp j.inst_opcode /\ effects_in_space sp j` by metis_tac[] >>
     simp[] >> metis_tac[dse_key_selected_opcode]) >>
  qabbrev_tac `loc = bp_get_write_location (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) i sp` >>
  `dse_suffix_dead (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
     loc sp fn bb (SUC idx)` by
    (irule dse_suffix_dead_except_key >> simp[] >>
     qexists_tac `i.inst_id` >> simp[] >>
     drule o2DseArmBTheory.dse_suffix_dead_except_after_store >>
     qpat_x_assum `i = EL idx bb.bb_instructions` (SUBST_ALL_TAC o SYM) >>
     fs[IN_INSERT, NOT_IN_EMPTY] >> metis_tac[]) >>
  `!v. addr = Var v ==> bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []` by
    (rpt strip_tac >> irule dse_key_bp_untracked >>
     conj_tac >- (qexists_tac `C` >> simp[]) >>
     qexistsl_tac [`i`, `[value]`] >> fs[]) >>
  `loc = bp_segment_from_ops (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      <|iao_ofst := addr; iao_size := SOME (Lit 1w); iao_max_size := SOME (Lit 1w)|>` by
    (simp[Abbr `loc`] >>
     irule (Q.SPEC `dfg_build_function fn` deadStoreElimStoreStepsTheory.dse_key_store_write_location) >>
     metis_tac[dse_key_selected_opcode]) >>
  `ml_is_fixed loc /\ ~loc.ml_volatile /\ loc.ml_size <> SOME 0` by
    (Cases_on `addr` >> gvs[bp_segment_from_ops_def, bp_ptr_from_op_def,
       memLocDefsTheory.ml_is_fixed_def, memLocDefsTheory.ml_undefined_def]) >>
  qpat_x_assum `loc = bp_segment_from_ops _ _ _` kall_tac >>
  qpat_x_assum `i = EL idx bb.bb_instructions` (SUBST_ALL_TAC o SYM) >>
  fs[outputs_unused_def, Abbr `loc`, deadStoreElimLivenessTheory.dse_suffix_dead_after_store]
QED

Theorem dse_key_enter_agrees[local]:
  enters_block fn s s1 /\ dse_local_agrees sp P s t /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    dse_pending_at (cfg_analyze fn) bp sp fn bb 0 P s) ==>
  ?t1 bb. enters_block (dse_single_pass ids sp fn) t t1 /\
    lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
    dse_local_agrees sp P s1 t1 /\
    dse_pending_at (cfg_analyze fn) bp sp fn bb s1.vs_inst_idx P s1
Proof
  strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by metis_tac[ptrDisciplineControlTheory.enters_block_current_bb] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[dse_local_agrees_def, dse_operational_agrees_def] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >> simp[contextCodegenRelTheory.enters_block_def] >> strip_tac >>
  `dse_pending_at (cfg_analyze fn) bp sp fn bb 0 P s` by metis_tac[] >>
  drule_all dse_local_agrees_eval_phis >> strip_tac >>
  qexistsl_tac [`t1 with vs_inst_idx := phi_prefix_length bb.bb_instructions`, `bb`] >>
  simp[contextCodegenRelTheory.enters_block_def, lookup_block_dse_single_pass, block_map_transform_def,
       eval_phis_dse, phi_prefix_length_dse] >>
  metis_tac[deadStoreElimContinuationTheory.dse_pending_at_inst_idx]
QED

Theorem dse_key_inst_retained[local]:
  ^(bnorm ``(^dse_round_selection_g) sp C ids /\ MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_opcode NOTIN {SSTORE; TSTORE} ==>
    dse_inst (ids fn) sp i = i``)
Proof
  strip_tac >> Cases_on `i.inst_id IN ids fn` >- (
    drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
    qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
    `is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i` by metis_tac[] >>
    drule_all dse_key_selected_opcode >> fs[]) >>
  simp[dse_inst_def]
QED

Theorem dse_key_step:
  ^(bnorm dse_key_step_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `StepRel = _` SUBST_ALL_TAC >>
  qpat_x_assum `TR = _` SUBST_ALL_TAC >>
  qpat_x_assum `A = _` SUBST_ALL_TAC >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions /\ wf_function fn /\ fn_inst_wf fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[venomWfTheory.wf_function_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >> gvs[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `alloca_inv s /\ ~s.vs_call_ctx.cc_static /\ ~s.vs_halted` by
    (`vs.vs_allocas = FEMPTY /\ ~vs.vs_call_ctx.cc_static /\ ~vs.vs_halted` by
       fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
     `raw_reachable vs C fn inst s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
     metis_tac[o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv,
       dftGasInvOracleFrameTheory.raw_reachable_call_ctx, reachableNonhaltedTheory.frame_reachable_not_halted]) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `dead_ids = ids fn INTER IMAGE (\i. i.inst_id) (set (fn_insts fn))` >>
  `all_dead_stores dead_ids (cfg_analyze fn) FEMPTY bp sp fn` by
    (unabbrev_all_tac >> MATCH_MP_TAC dse_key_selected_stores >>
     rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `dse_inst dead_ids sp inst = dse_inst (ids fn) sp inst` by
    (simp[Abbr `dead_ids`, dse_inst_def, PULL_EXISTS] >> metis_tac[]) >>
  Q.SUBGOAL_THEN `sp IN {AddrSp_Storage; AddrSp_Transient} /\ sp IN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient}` (map_every assume_tac o CONJUNCTS)
  >- (qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> simp[] >> metis_tac[]) >>
  `sp <> AddrSp_Memory` by (qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> simp[] >> strip_tac >> gvs[]) >>
  `!v rest. inst.inst_opcode IN {SLOAD; TLOAD; SSTORE; TSTORE} /\ inst.inst_operands = Var v::rest ==>
     bp_get_ptrs bp v = []` by
    (rpt strip_tac >> simp[Abbr `bp`] >> irule dse_key_bp_untracked >>
     conj_tac >- (qexists_tac `C` >> simp[]) >>
     qexistsl_tac [`inst`, `rest`] >> fs[]) >>
  `(dse_inst (ids fn) sp inst).inst_opcode <> INVOKE` by
    (simp[dse_inst_def] >> IF_CASES_TAC >> simp[passSharedDefsTheory.mk_nop_inst_def]) >>
  Cases_on `step_inst_base inst s` >> simp[]
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret" >> fs[]
QED

Resume dse_key_step[ok]:
  rename1 `step_inst_base inst s = OK se` >>
  `step_inst 0 C inst s = OK se` by simp[step_inst_non_invoke] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[]
  >- suspend "jump" >>
  Q.SUBGOAL_THEN `(bp_ptr_sound bp s /\ bp_accesses_in_own_alloca bp inst s) \/
    (sp <> AddrSp_Memory /\ (!v rest. inst.inst_opcode IN {SLOAD; TLOAD; SSTORE; TSTORE} /\
       inst.inst_operands = Var v::rest ==> bp_get_ptrs bp v = []))` assume_tac >- simp[] >>
  drule_all deadStoreElimStepSimulationTheory.dse_nonterminator_step >> strip_tac >>
  qexists_tac `t1` >>
  `step_inst_base (dse_inst (ids fn) sp inst) t = OK t1` by
    metis_tac[step_inst_non_invoke] >> simp[] >> rpt strip_tac >>
  rename1 `active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qexistsl_tac [`step_prov PG G inst se`, `step_taint inst s se tn`] >>
  qexistsl_tac [`P1`, `bb`] >> simp[] >>
  conj_tac
  >- (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
      simp[] >> qexists_tac `0` >> simp[step_inst_non_invoke]) >>
  conj_tac
  >- (drule_all venomInstProofsTheory.step_preserves_control_flow >> simp[step_inst_non_invoke]) >>
  simp[deadStoreElimContinuationTheory.dse_pending_at_inst_idx]
QED

Resume dse_key_step[jump]:
  `inst.inst_opcode IN {JMP; JNZ; DJMP}` by
    (simp[] >> metis_tac[venomExecProofsTheory.step_inst_ok_terminator_jump]) >>
  `dse_inst (ids fn) sp inst = inst` by metis_tac[deadStoreElimJumpStepsTheory.dse_jump_retained] >>
  drule_all deadStoreElimJumpStepsTheory.dse_jump_local_step >> strip_tac >>
  `~t.vs_halted` by
    (`dse_frame sp s = dse_frame sp t` by fs[dse_local_agrees_def, dse_pending_space_def, deadStoreElimFrameTheory.dse_equiv_def] >>
     qpat_x_assum `dse_frame sp s = dse_frame sp t`
       (mp_tac o AP_TERM ``\s. s.vs_halted``) >> simp[deadStoreElimFrameTheory.dse_frame_def]) >>
  `~se.vs_halted /\ ~t1.vs_halted` by
    metis_tac[venomExecProofsTheory.step_inst_base_OK_preserves_halted, step_inst_non_invoke] >>
  `step_inst_base inst t = OK t1` by metis_tac[step_inst_non_invoke] >>
  qexists_tac `t1` >> simp[] >> rpt strip_tac >>
  rename1 `enters_block fn se s1` >>
  rename1 `active_inst fn inst1 s1` >>
  `!bb1. lookup_block se.vs_current_bb fn.fn_blocks = SOME bb1 ==>
     dse_pending_at (cfg_analyze fn) bp sp fn bb1 0 P se` by
    (rpt strip_tac >> irule deadStoreElimJumpStepsTheory.dse_jump_pending_step >>
     simp[] >> qexistsl_tac [`bb`, `C`, `0`, `inst`, `s`] >>
     simp[] >> conj_tac >- metis_tac[venomExecPropsTheory.lookup_block_MEM] >> fs[]) >>
  drule_all dse_key_enter_agrees >> disch_then (qspec_then `ids fn` strip_assume_tac) >>
  rename1 `enters_block (dse_single_pass (ids fn) sp fn) t1 te` >>
  rename1 `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb1` >>
  qexistsl_tac [`te`, `entry_prov fn se G`, `entry_taint_vars fn se tn`] >> simp[] >>
  qexists_tac `P` >> simp[] >>
  irule frame_reachable_while_block >> simp[] >> qexistsl_tac [`0`, `inst`, `s`] >> simp[]
QED

Resume dse_key_step[halt]:
  rename1 `step_inst_base inst s = Halt se` >>
  `step_inst 0 C inst s = Halt se` by simp[step_inst_non_invoke] >>
  `dse_barrier_case sp inst.inst_opcode` by
    metis_tac[deadStoreElimStepSimulationTheory.dse_key_nonbarrier_not_terminal] >>
  `dse_inst dead_ids sp inst = inst` by metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_retained] >>
  `s = t` by metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_inputs] >>
  `dse_inst (ids fn) sp inst = inst` by metis_tac[] >>
  qpat_x_assum `s = t` SUBST_ALL_TAC >>
  simp[] >> simp[dead_result_rel_def, accounts_agree_except_def, transient_agree_except_def,
    imms_agree_except_def, storage_agree_except_def, word_agree_except_def,
    LIST_REL_refl, o1RequestContractTheory.request_agree_except_refl]
QED

Resume dse_key_step[abort]:
  rename1 `step_inst_base inst s = Abort a se` >>
  `step_inst 0 C inst s = Abort a se` by simp[step_inst_non_invoke] >>
  Q.SUBGOAL_THEN `(bp_ptr_sound bp s /\ bp_accesses_in_own_alloca bp inst s) \/ sp <> AddrSp_Memory` assume_tac
    >- simp[] >>
  `~(?u. step_inst 0 C inst s = OK u)` by simp[] >>
  drule_all deadStoreElimStepSimulationTheory.dse_non_ok_step >> simp[] >> strip_tac >>
  `step_inst 0 C (dse_inst (ids fn) sp inst) t = step_inst_base (dse_inst (ids fn) sp inst) t` by
    (irule step_inst_non_invoke >> simp[]) >>
  qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
  Cases_on `step_inst_base (dse_inst (ids fn) sp inst) t` >>
  simp[stateEquivTheory.lift_result_def] >>
  strip_tac >>
  `dse_frame sp se = dse_frame sp v` by fs[deadStoreElimFrameTheory.dse_equiv_def] >>
  qpat_x_assum `dse_frame sp se = dse_frame sp v`
    (mp_tac o AP_TERM ``\s. (s.vs_returndata,s.vs_requests,s.vs_memory)``) >>
  simp[deadStoreElimFrameTheory.dse_frame_def]
QED

Resume dse_key_step[intret]:
  rename1 `step_inst_base inst s = IntRet ret se` >>
  `step_inst 0 C inst s = IntRet ret se` by simp[step_inst_non_invoke] >>
  `dse_barrier_case sp inst.inst_opcode` by
    metis_tac[deadStoreElimStepSimulationTheory.dse_key_nonbarrier_not_terminal] >>
  `dse_inst dead_ids sp inst = inst` by metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_retained] >>
  `s = t` by metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_inputs] >>
  `dse_inst (ids fn) sp inst = inst` by metis_tac[] >>
  qpat_x_assum `s = t` SUBST_ALL_TAC >>
  `pre_fmp_syntax_ok fn` by
    (fs[src_inv_of_def, o1PassContractTheory.fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  `inst.inst_opcode = RET` by
    (drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >> simp[] >>
     qpat_x_assum `pre_fmp_syntax_ok fn`
       (assume_tac o SIMP_RULE bool_ss [fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (qspec_then `inst` mp_tac) >>
     simp[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  simp[] >> metis_tac[]
QED

Finalise dse_key_step

Theorem dse_key_stop:
  ^(bnorm dse_key_stop_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `BlockRel = _` SUBST_ALL_TAC >>
  qpat_x_assum `TR = _` SUBST_ALL_TAC >>
  qpat_x_assum `A = _` SUBST_ALL_TAC >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `t.vs_inst_idx = s.vs_inst_idx /\ t.vs_labels = s.vs_labels /\
   !v. lookup_var v t = lookup_var v s` by
    fs[dse_local_agrees_def, dse_operational_agrees_def, deadStoreElimSafetyTheory.dse_safety_agrees_def] >>
  drule deadStoreElimFrameReadStepsTheory.dse_local_agrees_frame >> strip_tac >>
  `s.vs_memory = t.vs_memory /\ s.vs_requests = t.vs_requests` by
    (`dse_frame sp s = dse_frame sp t` by fs[dse_local_agrees_def, dse_pending_space_def, deadStoreElimFrameTheory.dse_equiv_def] >>
     qpat_x_assum `dse_frame sp s = dse_frame sp t`
       (mp_tac o AP_TERM ``\s. (s.vs_memory,s.vs_requests)``) >>
     qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >>
     strip_tac >> simp[deadStoreElimFrameTheory.dse_frame_def]) >>
  drule_all decodeStopReachTheory.decode_stop_at_block >> strip_tac >>
  `decode_abort_prefix_at bb t` by
    (mp_tac (Q.INST [`t` |-> `t`] decodeStopReachTheory.decode_prefix_reloc_ok_identity) >>
     simp[decodeAbortDefsTheory.decode_abort_prefix_at_def]) >>
  qabbrev_tac `tbb = block_map_transform (dse_inst (ids fn) sp) bb` >>
  `!i j. get_instruction bb i = SOME j /\
    (pure_decode_opcode j.inst_opcode \/ MEM j.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
    get_instruction tbb i = SOME j` by
    (rpt strip_tac >> simp[Abbr `tbb`, get_instruction_dse] >>
     `MEM j (fn_insts fn)` by
       (`MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
        fs[get_instruction_def, AllCaseEqs()] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, EL_MEM]) >>
     MATCH_MP_TAC dse_key_inst_retained >>
     rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC,
       fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]]) >>
  mp_tac (Q.INST [`tb` |-> `bb`, `ctx` |-> `C`, `fuel` |-> `fuel`]
    decodeAbortBlockTheory.decode_abort_prefix_block_replay) >> simp[] >>
  disch_then (qx_choose_then `se` strip_assume_tac) >>
  mp_tac (Q.INST [`s` |-> `t`, `tb` |-> `tbb`, `ctx` |-> `C'`, `fuel` |-> `fuel`]
    decodeAbortBlockTheory.decode_abort_prefix_block_replay) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choose_then `te` strip_assume_tac) >>
  `se.vs_returndata = [] /\ se.vs_requests = s.vs_requests /\ se.vs_memory = s.vs_memory` by
    (qpat_x_assum `se = _` (mp_tac o AP_TERM ``\s. (s.vs_returndata,s.vs_requests,s.vs_memory)``) >>
     simp[revert_state_def, set_returndata_def]) >>
  `te.vs_returndata = [] /\ te.vs_requests = t.vs_requests /\ te.vs_memory = t.vs_memory` by
    (qpat_x_assum `te = _` (mp_tac o AP_TERM ``\s. (s.vs_returndata,s.vs_requests,s.vs_memory)``) >>
     simp[revert_state_def, set_returndata_def]) >>
  qpat_x_assum `C' = _` SUBST_ALL_TAC >> simp[]
QED

Theorem dse_key_enter_self[local]:
  enters_block fn s s1 ==>
  enters_block (dse_single_pass ids sp fn) s s1 /\
  ?bb. lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb
Proof
  strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by metis_tac[ptrDisciplineControlTheory.enters_block_current_bb] >>
  fs[contextCodegenRelTheory.enters_block_def] >>
  simp[lookup_block_dse_single_pass, block_map_transform_def, eval_phis_dse, phi_prefix_length_dse]
QED

Theorem dse_key_frame_at[local]:
  EVERY wf_function C.ctx_functions /\ frame_reachable_while F Q vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  active_inst fn inst s /\ MEM fn C.ctx_functions /\ get_instruction bb s.vs_inst_idx = SOME inst
Proof
  strip_tac >> drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, venomWfTheory.wf_function_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >> gvs[]
QED

Theorem dse_key_invoke:
  ^(bnorm dse_key_invoke_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `StepRel = _` SUBST_ALL_TAC >>
  qpat_x_assum `TR = _` SUBST_ALL_TAC >>
  qpat_x_assum `B = _` SUBST_ALL_TAC >>
  qpat_x_assum `A = _` SUBST_ALL_TAC >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dse_key_frame_at >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function callee` by fs[EVERY_MEM] >>
  `dse_inst (ids fn) sp inst = inst` by
    (MATCH_MP_TAC dse_key_inst_retained >> rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[]]) >>
  `dse_barrier_case sp inst.inst_opcode` by
    (qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> simp[deadStoreElimBarrierStepsTheory.dse_barrier_case_def]) >>
  `s = t` by metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_inputs] >>
  qpat_x_assum `s = t` (SUBST_ALL_TAC o SYM) >>
  `setup_callee (dse_single_pass (ids callee) sp callee) args s = SOME cs` by
    (Cases_on `callee.fn_blocks` >>
     gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def, block_map_transform_def]) >>
  qabbrev_tac `f = <|cf_fn := fn; cf_inst := inst; cf_state := s;
                      cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `g = f with cf_fn := dse_single_pass (ids fn) sp fn` >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qexistsl_tac [`f`, `g`, `MAP (op_prov G) ops`, `cs`] >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      rename1 `enters_block callee cs cs1` >>
      rename1 `active_inst callee ci cs1` >>
      drule dse_key_enter_self >> disch_then (qspecl_then [`sp`, `ids callee`] strip_assume_tac) >>
      qexistsl_tac [`cs1`, `FEMPTY`, `tn with t_var := FEMPTY`] >> simp[] >>
      qexists_tac `[]` >> simp[dse_local_agrees_refl, dse_pending_at_empty, Abbr `g`, Abbr `f`] >>
      irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  rename1 `step_inst_base ri rs = IntRet ret se` >>
  rename1 `step_inst_base ri rt = IntRet ret te` >>
  `active_inst callee ri rs /\ get_instruction bb' rs.vs_inst_idx = SOME ri` by
    metis_tac[dse_key_frame_at] >>
  `dse_barrier_case sp ri.inst_opcode` by
    (qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> simp[deadStoreElimBarrierStepsTheory.dse_barrier_case_def]) >>
  `rs = rt` by metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_inputs] >>
  `se = te` by (qpat_x_assum `rs = rt` SUBST_ALL_TAC >> gvs[]) >>
  qpat_x_assum `se = te` (SUBST_ALL_TAC o SYM) >>
  `~is_terminator inst.inst_opcode` by simp[is_terminator_def] >>
  qexists_tac `u` >> simp[is_terminator_def] >> rpt strip_tac >>
  rename1 `active_inst fn ni (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
  rename1 `frame_reachable_while F _ vs C (f::stk) _ rG rtn callee ri rs` >>
  qexistsl_tac [`DRESTRICT G (COMPL (set inst.inst_outputs))`,
    `rtn with t_var := DRESTRICT tn.t_var (COMPL (set inst.inst_outputs))`, `[]`] >>
  simp[dse_local_agrees_refl, dse_pending_at_empty] >>
  `u.vs_current_bb = s.vs_current_bb` by
    metis_tac[ptrDisciplineControlTheory.bind_return_current_bb] >>
  simp[] >>
  mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `f`, `stk`,
    `MAP (op_prov G) ops`, `rG`, `rtn`, `callee`, `ri`, `rs`, `ret`, `se`, `u`, `ni`, `0`]
    frame_reachable_while_ret) >> fs[Abbr `f`, step_inst_non_invoke]
QED

Theorem dse_key_entry:
  ^(bnorm dse_key_entry_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `B = _` SUBST_ALL_TAC >> qpat_x_assum `A = _` SUBST_ALL_TAC >>
  simp[] >> rpt strip_tac >>
  rename1 `active_inst fn inst s1` >>
  drule dse_key_enter_self >> disch_then (qspecl_then [`sp`, `ids fn`] strip_assume_tac) >>
  qexistsl_tac [`s1`, `FEMPTY`, `entry_taint`] >> simp[] >>
  qexists_tac `[]` >> simp[dse_local_agrees_refl, dse_pending_at_empty] >>
  irule frame_reachable_while_entry >> metis_tac[]
QED

Theorem dse_key_terminal_dead:
  ^(bnorm ``(^dse_key_terminal) D r r' ==> dead_result_rel D r r'``)
Proof
  Cases_on `r` >> Cases_on `r'` >> simp[dead_result_rel_def]
QED

val key_pair_tm = bnorm ``(^dse_key_pair) vs C ids sp``
val key_terminal_tm = bnorm ``(^dse_key_terminal) D``
val step_rel_tm = bnorm ``(^dse_step_result_g) sp ids A TR``
val block_rel_tm = bnorm ``(^dse_block_result_g) sp ids A TR``
val run_rel_tm = bnorm ``(^dse_run_result_g) A TR``
val block_pair_tm = bnorm ``(^dse_block_pair_g) sp ids A``
val key_joint_tm = bnorm ``(^dse_key_joint) vs C C' ids sp``

val accept_hyp_tac = FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
fun leaf_tac th =
  mp_tac th >> impl_tac >- (rpt conj_tac >> accept_hyp_tac) >> disch_then ACCEPT_TAC

(* The skeleton at the keyed relations, lifted to whole contexts. *)
Theorem dse_key_run:
  ^(bnorm ``^dse_key_round_hyps ==>
    !fuel. terminates (run_context fuel C vs) ==>
      (^dse_key_terminal) D (run_context fuel C vs) (run_context fuel C' vs)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `A = ^key_pair_tm` >> qabbrev_tac `TR = ^key_terminal_tm` >>
  qabbrev_tac `StepRel = ^step_rel_tm` >> qabbrev_tac `BlockRel = ^block_rel_tm` >>
  qabbrev_tac `RunRel = ^run_rel_tm` >> qabbrev_tac `B = ^block_pair_tm` >>
  mp_tac dse_round_skeleton >> impl_tac >-
    (rpt conj_tac >>
     FIRST [accept_hyp_tac,
            leaf_tac dse_key_frame, leaf_tac dse_key_step,
            leaf_tac dse_key_stop, leaf_tac dse_key_invoke,
            (rpt gen_tac >> Cases_on `r'` >> simp[Abbr `TR`])]) >>
  disch_then (assume_tac o CONJUNCT2 o CONJUNCT2) >>
  mp_tac dse_round_context_lift >> impl_tac >-
    (rpt conj_tac >> FIRST [accept_hyp_tac, leaf_tac dse_key_entry]) >>
  simp[Abbr `TR`]
QED

val dse_key_results_concl =
  ``ctx_sim_fuel I D C C' vs vs /\ ctx_abort_rq D C C' vs vs /\
    (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
       ?t. run_context fuel C' vs = Abort Revert_abort t /\
           t.vs_returndata = s.vs_returndata)``

(* Main's stage relation, the abort-request match and the revert payload:
   corollaries of the keyed terminal relation. *)
Theorem dse_key_results:
  ^(bnorm ``^dse_key_round_hyps ==> ^dse_key_results_concl``)
Proof
  disch_then (fn th => assume_tac (MATCH_MP dse_key_run th)) >>
  rpt conj_tac
  >- (simp_tac (srw_ss()) [ctx_sim_fuel_def] >> rpt strip_tac >>
      irule dse_key_terminal_dead >> first_x_assum irule >> first_assum ACCEPT_TAC)
  >- (simp_tac (srw_ss()) [ctx_abort_rq_def] >> rpt strip_tac >>
      qexists_tac `fuel` >>
      first_x_assum (qspec_then `fuel` mp_tac) >>
      asm_simp_tac (srw_ss()) [terminates_def] >>
      Cases_on `run_context fuel C' vs` >> simp_tac (srw_ss()) [] >>
      rpt strip_tac >> asm_simp_tac (srw_ss()) [request_prefix_rel_refl]) >>
  rpt strip_tac >> first_x_assum (qspec_then `fuel` mp_tac) >>
  asm_simp_tac (srw_ss()) [terminates_def] >>
  Cases_on `run_context fuel C' vs` >> simp_tac (srw_ss()) []
QED

(* ===== 5. The output context's rows ===== *)

(* The pair line's row suppliers, generalised in place over the space.
   Each lands under the pair line's name; the memory statement is its
   instance at AddrSp_Memory (the checks below), or its memory disjunct. *)
val dse_single_pass_context_shape_statement =
  ``o1_ctx_shape_at ShapeO2 C /\
    EVERY wf_ssa C.ctx_functions /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
        i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       i.inst_id IN ids fn /\ is_memory_def_opcode sp i.inst_opcode ==>
       effects_in_space sp i) /\
    C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions ==>
    o1_ctx_shape_at ShapeO2 C' /\ EVERY wf_ssa C'.ctx_functions /\
    (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
        i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)``

val dse_single_pass_ptr_code_statement =
  ``o2_ptr_ok ptrs fn /\ fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids ==>
       is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i) ==>
    o2_ptr_ok ptrs (dse_single_pass ids sp fn)``

val dse_single_pass_ptr_context_statement =
  ``o1_ctx_shape_at ShapeO2 C /\
    EVERY (\fn. o2_ptr_ok ptrs fn /\ o2_ptr_ok ptrs (reachable_fn fn)) C.ctx_functions /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==> i.inst_opcode <> DLOAD) /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_id IN ids fn ==>
       is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i) /\
    C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions ==>
    EVERY (\fn. o2_ptr_ok ptrs fn /\ o2_ptr_ok ptrs (reachable_fn fn)) C'.ctx_functions /\
    (ctx_has_dalloca C' <=> ctx_has_dalloca C)``

val dse_single_pass_static_row_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    reserved_intervals_wf C.ctx_global_reserved /\
    fixed_region_reserved lo C /\ EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    fmp_free_ctx C /\ EVERY (o2_ptr_ok ptrs) C'.ctx_functions ==>
    reserved_intervals_wf C'.ctx_global_reserved /\
    fixed_region_reserved lo C' /\ EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C'``

val dse_single_pass_raw_mem_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    mem_inv raw_mem_ok C vs /\
    (!stk PG G tn fn inst s.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk PG G tn fn inst s ==> raw_mem_ok C' fn inst s) ==>
    mem_inv raw_mem_ok C' vs``

(* Memory's relation is the first disjunct, the keyed one the second. *)
val dse_single_pass_ptr_state_sp_statement =
  ``fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids /\
      is_memory_def_opcode sp i.inst_opcode ==>
      effects_in_space sp i) /\
    inst.inst_opcode <> DRET /\ ptr_state_ok lo G tn fn inst s /\
    ((sp = AddrSp_Memory /\ taint_agree dyn D Fr tn s t /\ taint_below_free Fr tg tn /\
      (dse_inst ids sp inst = inst ==> dse_reads_none Fr inst s)) \/
     (MEM sp [AddrSp_Storage; AddrSp_Transient] /\ dse_local_agrees sp P s t /\
      taint_below_free {} tg ((^dse_key_slack) sp P tn))) ==>
    ptr_state_ok lo G tg (dse_single_pass ids sp fn) (dse_inst ids sp inst) t /\
    t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas``

val dse_single_pass_taint_sp_statement =
  ``o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (^dse_round_selection_g) sp C ids /\
    ((sp = AddrSp_Memory /\ o2_stale_run_ok C vs /\
      R = taint_agree (ctx_has_dalloca C) /\ B = (^dse_joint_pair) vs C C' ids R D) \/
     (MEM sp [AddrSp_Storage; AddrSp_Transient] /\ B = (^dse_key_joint) vs C C' ids sp)) /\
    (!stk' PG G tg fn' j t.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk' PG G tg fn' j t ==> B stk' PG G tg fn' j t) ==>
    taint_within F D C' vs``

Theorem dse_single_pass_ptr_state_sp:
  ^(bnorm dse_single_pass_ptr_state_sp_statement)
Proof
  strip_tac
  >- (gvs[] >> mp_tac dse_single_pass_ptr_state >> simp[] >> metis_tac[]) >>
  qpat_x_assum `MEM sp _` kall_tac >>
  `!op. eval_operand op s = eval_operand op t` by
    (fs[dse_local_agrees_def] >> metis_tac[dse_safety_agrees_eval_operand]) >>
  `t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas /\
   s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
   s.vs_call_entry_fmp = t.vs_call_entry_fmp` by
    fs[dse_local_agrees_def, dse_safety_agrees_def, dse_operational_agrees_def] >>
  simp[] >>
  Cases_on `dse_inst ids sp inst = inst` >> simp[]
  >| [ALL_TAC,
      Cases_on `inst.inst_id IN ids /\ is_memory_def_opcode sp inst.inst_opcode` >>
      gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, ptr_state_ok_def,
          access_ok_def, taint_ok_def, contextCodegenRelTheory.source_memory_read_ranges_def,
          codegenRelTheory.source_memory_write_ranges_def]] >>
  `source_memory_read_ranges inst s = source_memory_read_ranges inst t /\
   source_memory_write_ranges inst s = source_memory_write_ranges inst t` by
    (conj_tac >- (irule o1ContractCfgNormTheory.supply_read_ranges_cong >> simp[]) >>
     irule o1ContractCfgNormTheory.supply_write_ranges_cong >> simp[]) >>
  `in_revert_forward fn s ==> in_revert_forward (dse_single_pass ids sp fn) t` by
    (strip_tac >> irule dse_single_pass_revert_forward >> simp[] >> qexists_tac `s` >> simp[]) >>
  fs[ptr_state_ok_def] >> conj_tac
  >- (fs[access_ok_def] >> conj_tac
      >- (strip_tac >> `~in_revert_forward fn s` by metis_tac[] >> fs[] >> conj_tac >> first_assum ACCEPT_TAC) >>
      rpt strip_tac >> qpat_x_assum `!u w. _ ==> ?b sz x y. _`
        (qspecl_then [`u`, `w`] mp_tac) >> simp[]) >>
  `!op. op_taint tg op SUBSET op_taint tn op` by
    (gen_tac >> Cases_on `op` >> fs[op_taint_def]) >>
  `!op. op_taint tn op = {} ==> op_taint tg op = {}` by metis_tac[SUBSET_EMPTY] >>
  fs[taint_ok_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `op_taint tn op <> {}` by metis_tac[] >>
      qpat_x_assum `!op. MEM op inst.inst_operands /\ _ ==> _` drule_all >>
      strip_tac >> simp[] >> metis_tac[]) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED



local
  fun same (name, statement, proved) =
    if aconv statement (concl proved) then ()
    else raise Fail (name ^ ": generalised statement changed")
in
  val _ = List.app same
    [("dse_single_pass_context_shape", dse_single_pass_context_shape_statement, dse_single_pass_context_shape),
     ("dse_single_pass_ptr_code", dse_single_pass_ptr_code_statement, dse_single_pass_ptr_code),
     ("dse_single_pass_ptr_context", dse_single_pass_ptr_context_statement, dse_single_pass_ptr_context),
     ("dse_single_pass_static_row", dse_single_pass_static_row_statement, dse_single_pass_static_row),
     ("dse_single_pass_raw_mem", dse_single_pass_raw_mem_statement, dse_single_pass_raw_mem)]
end

(* Labels survive a round. *)
Theorem dse_single_pass_label_operands:
  MEM i (fn_insts (dse_single_pass ids space fn)) /\
  MEM (Label l) (inst_value_operands i) ==>
  ?i0. MEM i0 (fn_insts fn) /\ MEM (Label l) (inst_value_operands i0)
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, dse_single_pass_def,
       function_map_transform_def, block_map_transform_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM i0 b.bb_instructions` >>
  Cases_on `i0.inst_id IN ids /\ is_memory_def_opcode space i0.inst_opcode` >>
  gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, o2DataLabelRefsTheory.inst_value_operands_def] >>
  metis_tac[]
QED

(* The five uses of the slack in dse_key_reach, statements only (no
   theorems).  The target's ghost over the deleted store's NOP is tg
   itself, as in the pair line's dse_pair_kept_ok proof. *)
local
  fun statement tm =
    let val tm' = bnorm tm in
      if type_of tm' = bool then tm' else raise Fail "use is not a bool"
    end
  val key_store =
    ``(inst.inst_opcode = SSTORE /\ sp = AddrSp_Storage) \/
      (inst.inst_opcode = TSTORE /\ sp = AddrSp_Transient)``
in
(* (a) A deleted store adds its key: P becomes the landed insert
   (loc,(w2n k,1))::FILTER .. P of dse_local_agrees_key_insert_cover and
   dse_key_store_pending_insert. *)
val dse_key_slack_deleted_statement = statement
  ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\ ^key_store /\ inst_wf inst /\
    inst.inst_operands = [a; v] /\ eval_operand a s = SOME k /\
    step_inst_base inst s = OK s' /\
    taint_below_free {} tg ((^dse_key_slack) sp P tn) ==>
    taint_below_free {} tg
      ((^dse_key_slack) sp ((loc,(w2n k,1))::FILTER (\(l,(b,n)). n2w b <> k) P)
         (step_taint inst s s' tn))``

(* (b) A kept store of the key on both sides restores the clause there and
   the key leaves: P becomes FILTER .. P of dse_local_agrees_key_overwrite
   and dse_key_store_pending_step. *)
val dse_key_slack_kept_store_statement = statement
  ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\ ^key_store /\ inst_wf inst /\
    inst.inst_operands = [a; v] /\ eval_operand a s = SOME k /\ eval_operand a t = SOME k /\
    step_inst_base inst s = OK s' /\ step_inst_base inst t = OK t' /\
    taint_below_free {} tg ((^dse_key_slack) sp P tn) ==>
    taint_below_free {} (step_taint inst t t' tg)
      ((^dse_key_slack) sp (FILTER (\(l,(b,n)). n2w b <> k) P) (step_taint inst s s' tn))``

(* (c) A load: a key loaded in the round's own space is not pending
   (dse_key_load_read_region, dse_pending_at_key_read), so the widened
   source gives the load's output the source's own taint. *)
val dse_key_slack_load_statement = statement
  ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) sp fn bb idx P s /\
    idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
    allocas_non_overlapping s /\
    (inst.inst_opcode = SLOAD \/ inst.inst_opcode = TLOAD) /\ inst.inst_operands = [op] /\
    (!v. op = Var v ==> bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []) /\
    eval_operand op s = SOME w ==>
    (((inst.inst_opcode = SLOAD /\ sp = AddrSp_Storage) \/
      (inst.inst_opcode = TLOAD /\ sp = AddrSp_Transient)) ==>
     ~MEM w (dse_pending_keys P)) /\
    out_taint ((^dse_key_slack) sp P tn) inst s = out_taint tn inst s``

(* (d) Nothing is pending at a barrier (INVOKE, RET and the calls among
   them) or a halting or returning step (dse_key_nonbarrier_not_terminal,
   dse_barrier_read_location, dse_pending_at_undefined_read), so the slack
   is empty: the halt, the requests and the pushed frame see plain SUBSET. *)
val dse_key_slack_barrier_statement = statement
  ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) sp fn bb idx P s /\
    idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
    ~s.vs_call_ctx.cc_static /\
    (dse_barrier_case sp inst.inst_opcode \/ step_inst fuel ctx inst s = Halt s1 \/
     step_inst fuel ctx inst s = IntRet rv s1) ==>
    P = [] /\ (^dse_key_slack) sp P tn = tn``

(* (e) The aborting exit reads no taint: taint_within reads it only at an OK
   request step and at a Halt (final_taint), and an aborting step is
   neither, so the slack may be non-empty there. *)
val dse_key_slack_abort_statement = statement
  ``inst.inst_opcode <> INVOKE /\ step_inst fuel ctx inst s = Abort a s1 ==>
    (!fuel' s_h. step_inst fuel' ctx inst s <> Halt s_h) /\
    (!fuel' s'. step_inst fuel' ctx inst s <> OK s')``
end

(* Keyed reachability: every reachable target point has a reachable source
   point, the two agreeing but for the pending keys. *)
Theorem dse_key_slack_empty[local]:
  ^(bnorm ``(^dse_key_slack) sp [] tn = tn``)
Proof
  simp[dse_pending_keys_def, taint_component_equality]
QED

Theorem dse_key_slack_barrier:
  ^dse_key_slack_barrier_statement
Proof
  strip_tac >>
  `sp IN {AddrSp_Storage; AddrSp_Transient}` by fs[] >>
  `dse_barrier_case sp inst.inst_opcode` by
    metis_tac[deadStoreElimStepSimulationTheory.dse_key_nonbarrier_not_terminal] >>
  `P = []` by
    (irule dse_pending_at_undefined_read >> simp[] >>
     metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_read_location]) >>
  simp[dse_key_slack_empty]
QED

Theorem dse_key_slack_abort:
  ^dse_key_slack_abort_statement
Proof
  strip_tac >> `step_inst_base inst s = Abort a s1` by metis_tac[step_inst_non_invoke] >>
  rpt strip_tac >> `step_inst fuel' ctx inst s = Abort a s1` by metis_tac[step_inst_non_invoke] >> gvs[]
QED

Theorem dse_key_slack_load:
  ^dse_key_slack_load_statement
Proof
  strip_tac >>
  `((inst.inst_opcode = SLOAD /\ sp = AddrSp_Storage) \/
    (inst.inst_opcode = TLOAD /\ sp = AddrSp_Transient)) ==> ~MEM w (dse_pending_keys P)` by
    (strip_tac >>
     `dse_region_matches (bp_get_read_location (dfg_build_function fn)
       (bp_analyze (cfg_analyze fn) fn) inst sp) s (w2n w) 1` by
       metis_tac[deadStoreElimReadStepsTheory.dse_key_load_read_region] >>
     simp[dse_pending_keys_def, MEM_MAP] >> strip_tac >> PairCases_on `y` >> gvs[] >>
     metis_tac[deadStoreElimReadStepsTheory.dse_pending_at_key_read]) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> strip_tac >>
  gvs[out_taint_def, key_taint_def, EXTENSION]
QED

Theorem dse_key_store_taint[local]:
  inst_wf inst /\ inst.inst_opcode IN {SSTORE; TSTORE} /\
  inst.inst_operands = [a; v] /\ eval_operand a s = SOME k /\ step_inst_base inst s = OK se ==>
  step_taint inst s se tn = tn with <|
    t_stor := if inst.inst_opcode = SSTORE then key_update tn.t_stor k (op_taint tn v) else tn.t_stor;
    t_trans := if inst.inst_opcode = TSTORE then key_update tn.t_trans k (op_taint tn v) else tn.t_trans |>
Proof
  strip_tac >>
  `inst.inst_outputs = []` by metis_tac[dse_key_store_shape] >>
  `se.vs_allocas = s.vs_allocas /\ se.vs_fmp = s.vs_fmp` by
    (`inst.inst_opcode <> INVOKE` by (qpat_assum `inst.inst_opcode IN _` mp_tac >> simp[] >> strip_tac >> gvs[]) >>
     `step_inst 0 C inst s = OK se` by simp[step_inst_non_invoke] >>
     drule_all deadStoreElimStoreStepsTheory.dse_key_store_ok_shape >> strip_tac >>
     qpat_assum `inst.inst_opcode IN _` mp_tac >> simp[] >> strip_tac >> gvs[sstore_def, tstore_def]) >>
  `new_site_bytes s se = {}` by (simp[new_site_bytes_def, EXTENSION] >> rpt strip_tac >>
    Cases_on `aid IN FDOM s.vs_allocas` >> fs[FLOOKUP_DEF]) >>
  qpat_x_assum `inst.inst_opcode IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  simp[step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
       codegenRelTheory.source_memory_write_ranges_def, range_bytes_def, set_var_taint_def,
       store_taint_def, imm_taint_def, adopt_reset_def, DRESTRICT_UNIV, taint_component_equality]
QED

Theorem dse_key_slack_deleted:
  ^dse_key_slack_deleted_statement
Proof
  strip_tac >>
  `inst.inst_opcode IN {SSTORE; TSTORE}` by simp[] >>
  drule_all dse_key_store_taint >> disch_then (qspec_then `tn` SUBST1_TAC) >>
  gvs[op_taint_def, key_update_def, dse_pending_keys_def, MEM_MAP, MEM_FILTER, SUBSET_DEF] >>
  rpt strip_tac >> PairCases_on `x` >> gvs[] >> Cases_on `x0 = k` >> simp[] >>
  qpat_x_assum `!x. x IN _ ==> x IN _ \/ _` (mp_tac o Q.SPEC `(x0,x1)`) >>
  simp[] >> strip_tac >> simp[] >> PairCases_on `y` >> gvs[] >> disj2_tac >> qexists_tac `(y0,y1,y2)` >> simp[]
QED

Theorem dse_key_slack_kept_store:
  ^dse_key_slack_kept_store_statement
Proof
  strip_tac >>
  `inst.inst_opcode IN {SSTORE; TSTORE}` by simp[] >>
  `!g. step_taint inst s s' g = g with <|
    t_stor := if inst.inst_opcode = SSTORE then key_update g.t_stor k (op_taint g v) else g.t_stor;
    t_trans := if inst.inst_opcode = TSTORE then key_update g.t_trans k (op_taint g v) else g.t_trans |>` by
     metis_tac[dse_key_store_taint] >>
  `!g. step_taint inst t t' g = g with <|
    t_stor := if inst.inst_opcode = SSTORE then key_update g.t_stor k (op_taint g v) else g.t_stor;
    t_trans := if inst.inst_opcode = TSTORE then key_update g.t_trans k (op_taint g v) else g.t_trans |>` by
     metis_tac[dse_key_store_taint] >>
  simp[] >>
  `op_taint tg v SUBSET op_taint tn v` by (Cases_on `v` >> gvs[op_taint_def]) >>
  gvs[op_taint_def, key_update_def, dse_pending_keys_def, MEM_MAP, MEM_FILTER, SUBSET_DEF] >>
  rpt strip_tac >> gvs[] >>
  rename1 `(key,byte) IN _` >>
  qpat_x_assum `!x. x IN _ ==> x IN _ \/ _` (mp_tac o Q.SPEC `(key,byte)`) >>
  simp[] >> strip_tac >> simp[] >> PairCases_on `y` >> gvs[] >>
  disj2_tac >> qexists_tac `(y0,y1,y2)` >> simp[]
QED

Theorem dse_key_active_pullback[local]:
  active_inst (dse_single_pass ids sp fn) j t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx ==>
  ?inst. active_inst fn inst s /\ j = dse_inst ids sp inst
Proof
  simp[contextCodegenRelTheory.active_inst_def, dse_single_pass_def, function_map_transform_def, MEM_MAP] >>
  strip_tac >> gvs[block_map_transform_def, EL_MAP] >> metis_tac[]
QED

Theorem dse_key_enter_pullback[local]:
  enters_block (dse_single_pass ids sp fn) s t ==>
  enters_block fn s t /\ ?bb. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb
Proof
  strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by metis_tac[ptrDisciplineControlTheory.enters_block_current_bb] >>
  fs[contextCodegenRelTheory.enters_block_def, lookup_block_dse_single_pass] >>
  gvs[AllCaseEqs(), block_map_transform_def, eval_phis_dse, phi_prefix_length_dse]
QED

Theorem dse_key_reach_entry:
  ^(bnorm ``C' = C with ctx_functions := MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    enters_block fn' (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
    active_inst fn' j t ==>
    (^dse_key_joint) vs C C' ids sp [] [] FEMPTY entry_taint fn' j t``)
Proof
  strip_tac >>
  `?fn. lookup_function name C.ctx_functions = SOME fn /\
        fn' = dse_single_pass (ids fn) sp fn` by
    (qpat_x_assum `lookup_function name C'.ctx_functions = _` mp_tac >>
     simp[lookup_function_map, dse_single_pass_def, function_map_transform_def, AllCaseEqs()] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `fn_entry_label fn = SOME lbl /\ C.ctx_entry = SOME name` by
    (qpat_x_assum `fn_entry_label fn' = _` mp_tac >>
     qpat_x_assum `C'.ctx_entry = _` mp_tac >> Cases_on `fn.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def, dse_single_pass_def,
          function_map_transform_def, block_map_transform_def]) >>
  qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
  drule dse_key_enter_pullback >> strip_tac >>
  `?inst. active_inst fn inst t /\ j = dse_inst (ids fn) sp inst` by
    metis_tac[dse_key_active_pullback] >>
  qexistsl_tac [`[]`, `entry_taint`, `fn`, `inst`, `t`, `[]`, `bb`] >>
  simp[dse_local_agrees_refl, dse_pending_at_empty, dse_pending_keys_def, op_taint_def] >>
  irule frame_reachable_while_entry >> metis_tac[]
QED

Theorem dse_key_local_sym[local]:
  sp <> AddrSp_Memory /\ dse_local_agrees sp P s t ==>
  dse_local_agrees sp P t s
Proof
  simp[dse_local_agrees_def, dse_pending_space_def, deadStoreElimFrameTheory.dse_equiv_def,
       deadStoreElimSafetyTheory.dse_safety_agrees_def, dse_operational_agrees_def] >>
  metis_tac[]
QED

Theorem dse_key_kept_pullback:
  MEM sp [AddrSp_Storage; AddrSp_Transient] /\ wf_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  dse_local_agrees sp P s t /\
  dse_pending_at (cfg_analyze fn) bp sp fn bb s.vs_inst_idx P s /\
  alloca_inv s /\
  (!v rest. inst.inst_opcode IN {SLOAD; TLOAD; SSTORE; TSTORE} /\
     inst.inst_operands = Var v::rest ==> bp_get_ptrs bp v = []) /\
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  step_inst_base inst t = OK te ==>
  ?se P1. step_inst_base inst s = OK se /\
    dse_local_agrees sp P1 (se with vs_inst_idx := SUC s.vs_inst_idx)
      (te with vs_inst_idx := SUC t.vs_inst_idx) /\
    dse_pending_at (cfg_analyze fn) bp sp fn bb (SUC s.vs_inst_idx) P1 se
Proof
  strip_tac >>
  `sp <> AddrSp_Memory /\ sp IN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient}` by
    (qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> strip_tac >> gvs[]) >>
  `dse_local_agrees sp P t s` by metis_tac[dse_key_local_sym] >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\ t.vs_allocas = s.vs_allocas /\ alloca_inv t` by
    (fs[dse_local_agrees_def, dse_operational_agrees_def] >>
     drule deadStoreElimSafetyTheory.dse_safety_agrees_alloca_inv >>
     fs[deadStoreElimSafetyTheory.dse_safety_agrees_def]) >>
  `dse_pending_at (cfg_analyze fn) bp sp fn bb t.vs_inst_idx P t` by
    (irule deadStoreElimPendingTheory.dse_pending_at_allocas_extend >> metis_tac[]) >>
  mp_tac (Q.INST [`ids` |-> `{}`, `s` |-> `t`, `t` |-> `s`, `fuel` |-> `0`, `ctx` |-> `C`, `s1` |-> `te`]
     deadStoreElimStepSimulationTheory.dse_nonterminator_step) >>
  simp[all_dead_stores_def, dse_inst_def, step_inst_non_invoke] >> strip_tac >>
  qexistsl_tac [`t1`, `P1`] >> simp[] >>
  `dse_local_agrees sp P1 (t1 with vs_inst_idx := SUC s.vs_inst_idx)
      (te with vs_inst_idx := SUC t.vs_inst_idx)` by metis_tac[dse_key_local_sym] >>
  conj_tac >- metis_tac[] >> irule deadStoreElimPendingTheory.dse_pending_at_allocas_extend >>
  qexists_tac `te` >>
  fs[dse_local_agrees_def, deadStoreElimSafetyTheory.dse_safety_agrees_def]
QED

Theorem dse_key_jump_pullback:
  MEM sp [AddrSp_Storage; AddrSp_Transient] /\ wf_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  dse_local_agrees sp P s t /\
  dse_pending_at (cfg_analyze fn) bp sp fn bb s.vs_inst_idx P s /\
  inst.inst_opcode IN {JMP; JNZ; DJMP} /\
  step_inst_base inst t = OK te /\ enters_block (dse_single_pass ids sp fn) te t1 ==>
  ?se s1 bb1. step_inst_base inst s = OK se /\ enters_block fn se s1 /\
    dse_local_agrees sp P s1 t1 /\ lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb1 /\
    dse_pending_at (cfg_analyze fn) bp sp fn bb1 s1.vs_inst_idx P s1
Proof
  strip_tac >>
  `sp <> AddrSp_Memory` by (qpat_assum `MEM sp _` (mp_tac o REWRITE_RULE [MEM]) >> strip_tac >> gvs[]) >>
  `dse_local_agrees sp P t s` by metis_tac[dse_key_local_sym] >>
  `inst.inst_opcode <> INVOKE` by (qpat_assum `inst.inst_opcode IN _` mp_tac >> simp[] >> strip_tac >> gvs[]) >>
  `step_inst 0 C inst t = OK te` by simp[step_inst_non_invoke] >>
  drule_all deadStoreElimJumpStepsTheory.dse_jump_local_step >> strip_tac >>
  rename1 `step_inst 0 C inst s = OK se` >>
  `step_inst_base inst s = OK se` by metis_tac[step_inst_non_invoke] >>
  `te.vs_current_bb = se.vs_current_bb /\ te.vs_allocas = se.vs_allocas` by
    fs[dse_local_agrees_def, dse_operational_agrees_def, deadStoreElimSafetyTheory.dse_safety_agrees_def] >>
  `!bb1. lookup_block se.vs_current_bb fn.fn_blocks = SOME bb1 ==>
     dse_pending_at (cfg_analyze fn) bp sp fn bb1 0 P se` by
    (rpt strip_tac >> irule deadStoreElimJumpStepsTheory.dse_jump_pending_step >>
     simp[] >> qexistsl_tac [`bb`, `C`, `0`, `inst`, `s`] >>
     simp[] >> conj_tac >- metis_tac[venomExecPropsTheory.lookup_block_MEM] >> fs[]) >>
  `!bb1. lookup_block te.vs_current_bb fn.fn_blocks = SOME bb1 ==>
     dse_pending_at (cfg_analyze fn) bp sp fn bb1 0 P te` by
    (rpt strip_tac >> irule deadStoreElimPendingTheory.dse_pending_at_allocas_extend >>
     qexists_tac `se` >> metis_tac[]) >>
  `enters_block fn te t1` by metis_tac[dse_key_enter_pullback] >>
  mp_tac (Q.INST [`s` |-> `te`, `t` |-> `se`, `s1` |-> `t1`] dse_key_enter_agrees) >>
  simp[] >> strip_tac >>
  rename1 `enters_block (dse_single_pass ids sp fn) se s1` >>
  `enters_block fn se s1` by metis_tac[dse_key_enter_pullback] >>
  qexistsl_tac [`s1`, `bb'`] >> simp[] >>
  `dse_local_agrees sp P s1 t1` by metis_tac[dse_key_local_sym] >>
  `s1.vs_current_bb = t1.vs_current_bb /\ s1.vs_allocas = t1.vs_allocas /\ s1.vs_inst_idx = t1.vs_inst_idx` by
    fs[dse_local_agrees_def, dse_operational_agrees_def, deadStoreElimSafetyTheory.dse_safety_agrees_def] >>
  qpat_assum `s1.vs_current_bb = t1.vs_current_bb` SUBST1_TAC >>
  qpat_assum `s1.vs_inst_idx = t1.vs_inst_idx` SUBST1_TAC >>
  simp[] >> irule deadStoreElimPendingTheory.dse_pending_at_allocas_extend >>
  qexists_tac `t1` >> metis_tac[]
QED

Theorem dse_key_kept_ghosts:
  dse_local_agrees sp P s t /\
  dse_local_agrees sp P1 (se with vs_inst_idx := i) (te with vs_inst_idx := j) /\
  inst.inst_opcode <> DRET /\ taint_ok fn tn inst s /\
  (!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)) ==>
  step_prov PG G inst te = step_prov PG G inst se /\
  step_taint inst t te tg = step_taint inst s se tg
Proof
  strip_tac >>
  `!op. eval_operand op t = eval_operand op s` by
    (fs[dse_local_agrees_def] >> metis_tac[deadStoreElimSafetyTheory.dse_safety_agrees_eval_operand]) >>
  `(!v. lookup_var v te = lookup_var v se) /\ te.vs_allocas = se.vs_allocas /\ te.vs_fmp = se.vs_fmp /\
    t.vs_allocas = s.vs_allocas /\ t.vs_fmp = s.vs_fmp /\
    t.vs_call_entry_fmp = s.vs_call_entry_fmp` by
    fs[dse_local_agrees_def, dse_operational_agrees_def, deadStoreElimSafetyTheory.dse_safety_agrees_def, lookup_var_def] >>
  conj_tac >- simp[step_prov_def, out_prov_def] >>
  `source_memory_write_ranges inst t = source_memory_write_ranges inst s` by
    (irule o1ContractCfgNormTheory.supply_write_ranges_cong >> simp[]) >>
  `t.vs_call_ctx = s.vs_call_ctx /\ t.vs_outcomes = s.vs_outcomes /\ t.vs_requests = s.vs_requests /\
    te.vs_returndata = se.vs_returndata /\ te.vs_outcomes = se.vs_outcomes /\ te.vs_requests = se.vs_requests` by
    (fs[dse_local_agrees_def, dse_pending_space_def, deadStoreElimFrameTheory.dse_equiv_def] >>
     qpat_x_assum `dse_frame sp se = _`
       (mp_tac o AP_TERM ``\s. (s.vs_returndata,s.vs_outcomes,s.vs_requests)``) >>
     qpat_x_assum `dse_frame sp s = _`
       (mp_tac o AP_TERM ``\s. (s.vs_call_ctx,s.vs_outcomes,s.vs_requests)``) >>
     simp[deadStoreElimFrameTheory.dse_frame_def] >> metis_tac[]) >>
  irule step_taint_state_agree >> simp[] >> qexistsl_tac [`fn`, `tn`] >> simp[]
QED

Theorem dse_key_block_ghosts:
  dse_local_agrees sp P s t ==>
  entry_prov (dse_single_pass ids sp fn) t G = entry_prov fn s G /\
  entry_taint_vars (dse_single_pass ids sp fn) t tg = entry_taint_vars fn s tg
Proof
  strip_tac >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb` by
    fs[dse_local_agrees_def, dse_operational_agrees_def] >>
  `!is. phis_prov s.vs_prev_bb G (MAP (dse_inst ids sp) is) =
         phis_prov s.vs_prev_bb G is /\
        phis_taint s.vs_prev_bb tg (MAP (dse_inst ids sp) is) =
         phis_taint s.vs_prev_bb tg is` by
    (Induct >> simp[phis_prov_def, phis_taint_def] >> gen_tac >>
     Cases_on `h.inst_opcode = PHI`
     >- gvs[dse_inst_phi, phis_prov_def, phis_taint_def] >>
     Cases_on `h.inst_id IN ids /\ is_memory_def_opcode sp h.inst_opcode` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, phis_prov_def, phis_taint_def]) >>
  simp[entry_taint_vars_def, entry_prov_def, lookup_block_dse_single_pass, block_map_transform_def] >>
  Cases_on `lookup_block t.vs_current_bb fn.fn_blocks` >> simp[block_map_transform_def] >>
  qpat_x_assum `!is. _` (mp_tac o Q.SPEC `x.bb_instructions`) >> simp[]
QED

Theorem dse_key_decode_stop:
  ^(bnorm ``(^dse_round_selection_g) sp C ids /\ MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    MEM fn C.ctx_functions /\ wf_function fn /\ fn_inst_wf fn /\
    active_inst fn inst s /\ decode_stop G tn fn s /\ dse_local_agrees sp P s t /\
    (!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)) ==>
    decode_stop G tg (dse_single_pass (ids fn) sp fn) t``)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[venomWfTheory.wf_function_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
    t.vs_labels = s.vs_labels /\ !v. lookup_var v t = lookup_var v s` by
    fs[dse_local_agrees_def, dse_operational_agrees_def, deadStoreElimSafetyTheory.dse_safety_agrees_def] >>
  drule deadStoreElimFrameReadStepsTheory.dse_local_agrees_frame >> strip_tac >>
  qabbrev_tac `fn' = dse_single_pass (ids fn) sp fn` >>
  qabbrev_tac `bt = block_map_transform (dse_inst (ids fn) sp) bb` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` by
    simp[Abbr `fn'`, Abbr `bt`, lookup_block_dse_single_pass] >>
  `!i. MEM i bb.bb_instructions /\
       (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
       dse_inst (ids fn) sp i = i` by
    (rpt strip_tac >> MATCH_MP_TAC dse_key_inst_retained >>
     rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC,
       metis_tac[venomFnInstsProofsTheory.MEM_fn_insts],
       fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]]) >>
  `!i. MEM i bb.bb_instructions ==> (dse_inst (ids fn) sp i).inst_outputs = i.inst_outputs` by
    (rpt strip_tac >> Cases_on `i.inst_id IN ids fn /\ is_memory_def_opcode sp i.inst_opcode` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
     `MEM i (fn_insts fn) /\ inst_wf i` by
       metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, venomWfTheory.fn_inst_wf_def] >>
     `effects_in_space sp i` by
       (qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> metis_tac[]) >>
     `i.inst_opcode IN {SSTORE; TSTORE}` by (simp[] >> metis_tac[dse_key_selected_opcode]) >>
     metis_tac[dse_key_store_shape]) >>
  `get_instruction bt t.vs_inst_idx = SOME inst` by
    (drule_all decodeStopReachTheory.decode_stop_head_opcode >> strip_tac >>
     `MEM inst bb.bb_instructions` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
     simp[Abbr `bt`, get_instruction_dse] >> metis_tac[MEM]) >>
  `!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
       read_window_anchored bt.bb_instructions t.vs_inst_idx (t.vs_inst_idx + (m - s.vs_inst_idx))` by
    (rpt strip_tac >>
     `s.vs_inst_idx + (m - s.vs_inst_idx) = m` by
       (fs[decodeAbortDefsTheory.read_window_anchored_def] >> decide_tac) >>
     simp[Abbr `bt`, block_map_transform_def] >>
     irule readWindowTransportTheory.read_window_anchored_map >> metis_tac[]) >>
  `!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/ pure_decode_opcode i.inst_opcode \/
       i.inst_opcode = ASSERT \/ i.inst_opcode = NOP) prefix ==>
     ?tail'. DROP t.vs_inst_idx bt.bb_instructions = prefix ++ tail'` by
    (rpt strip_tac >>
     `!i. MEM i prefix ==> MEM i bb.bb_instructions` by metis_tac[MEM_APPEND, rich_listTheory.MEM_DROP_IMP] >>
     `MAP (dse_inst (ids fn) sp) prefix = prefix` by
       (simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
        rename1 `k < LENGTH prefix` >> `MEM (EL k prefix) prefix` by simp[EL_MEM] >>
        fs[EVERY_MEM] >> metis_tac[MEM]) >>
     qexists_tac `MAP (dse_inst (ids fn) sp) tail` >>
     simp[Abbr `bt`, block_map_transform_def, GSYM MAP_DROP, MAP_APPEND]) >>
  `!v. retpc_var fn' v ==> retpc_var fn v` by
    (simp[retpc_var_def] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`RETPC_PARAM`, `fn'`, `v`] o1DftRetpcTheory.copy_phi_var_special_mono) >>
     simp[] >> disch_then irule >> simp[Abbr `fn'`] >> rpt strip_tac >>
     qpat_x_assum `MEM i (fn_insts _)` mp_tac >>
     simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
          dse_single_pass_def, function_map_transform_def, MEM_MAP, block_map_transform_def] >>
     rpt strip_tac >>
     qpat_x_assum `_ = _ with bb_instructions := _` SUBST_ALL_TAC >>
     qpat_x_assum `MEM i _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP]) >>
     rename1 `MEM src b.bb_instructions` >>
     Cases_on `src.inst_id IN ids fn /\ is_memory_def_opcode sp src.inst_opcode` >>
     gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >> metis_tac[]) >>
  `!v. op_taint tn (Var v) = {} ==> op_taint tg (Var v) = {}` by
    metis_tac[SUBSET_EMPTY] >>
  `decode_prefix_reloc_ok G tg fn' t` by
    (simp[decode_prefix_reloc_ok_def, Excl "EXP"] >> qx_genl_tac [`move`, `u`] >> strip_tac >>
     mp_tac (Q.INST [`bbt` |-> `bt`, `kt` |-> `t.vs_inst_idx`, `t` |-> `u`]
       concretizeDecodeRunTheory.decode_stop_relocated_aligned) >>
     simp[Excl "EXP"] >> impl_tac >- (rpt strip_tac >> metis_tac[]) >> simp[]) >>
  `wf_function fn'` by simp[Abbr `fn'`, dse_single_pass_preserves_wf] >>
  `decode_abort_prefix_at bt t` by metis_tac[decodeStopReachTheory.decode_prefix_reloc_ok_abort_prefix] >>
  simp[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  metis_tac[venomExecProofsTheory.wf_lookup_block, optionTheory.SOME_11]
QED

Theorem dse_key_source_store_ok:
  ^(bnorm ``^dse_key_round_hyps /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst s /\
    inst.inst_opcode IN {SSTORE; TSTORE} ==> ?se. step_inst_base inst s = OK se``)
Proof
  strip_tac >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule contextRawReachableTheory.raw_reachable_members >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `inst_wf inst` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts,
      venomWfTheory.fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block,
      contextRawReachableTheory.raw_reachable_active] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ ~vs.vs_call_ctx.cc_static` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `~s.vs_call_ctx.cc_static /\ s.vs_labels = vs.vs_labels` by
    metis_tac[dftGasInvOracleFrameTheory.raw_reachable_call_ctx, o1PassLiftTheory.raw_reachable_labels] >>
  drule dse_raw_frame_entry >> simp[] >> strip_tac >>
  `inst_value_operands inst = inst.inst_operands /\ inst.inst_opcode <> PHI` by
    (qpat_x_assum `inst.inst_opcode IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     simp[o2DataLabelRefsTheory.inst_value_operands_def]) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) inst.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[eval_operand_def] >> strip_tac
     >- (simp[lookup_var_def, FLOOKUP_DEF] >>
         metis_tac[o1ContractSueTheory.sue_frame_reach_operand_defined]) >>
     metis_tac[]) >>
  drule_all dse_key_store_shape >> strip_tac >>
  qpat_x_assum `inst.inst_opcode IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, eval_operands_def, optionTheory.IS_SOME_EXISTS]
QED

Theorem dse_accounts_normalize_append[local]:
  !ks ls A c. dse_accounts_normalize c (ks ++ ls) A =
       dse_accounts_normalize c ks (dse_accounts_normalize c ls A)
Proof
  Induct >> simp[] >> rpt gen_tac >> ONCE_REWRITE_TAC [dse_accounts_normalize_cons] >> simp[]
QED

Theorem dse_transient_normalize_append[local]:
  !ks ls A c. dse_transient_normalize c (ks ++ ls) A =
       dse_transient_normalize c ks (dse_transient_normalize c ls A)
Proof
  Induct >> simp[] >> rpt gen_tac >> ONCE_REWRITE_TAC [dse_transient_normalize_cons] >> simp[]
QED

Theorem dse_key_agrees_append[local]:
  MEM sp [AddrSp_Storage; AddrSp_Transient] /\ dse_local_agrees sp P s t ==>
  dse_local_agrees sp (Q ++ P) s t
Proof
  strip_tac >>
  `s.vs_call_ctx = t.vs_call_ctx` by metis_tac[deadStoreElimFrameReadStepsTheory.dse_local_agrees_frame] >>
  Cases_on `sp` >> gvs[dse_local_agrees_def, dse_pending_space_def, dse_pending_keys_def, MAP_APPEND,
    dse_accounts_normalize_append, dse_transient_normalize_append]
QED

Theorem dse_key_pending_idx[local]:
  dse_pending_at cfg bp sp fn bb idx P (s with vs_inst_idx := next) <=>
  dse_pending_at cfg bp sp fn bb idx P s
Proof
  eq_tac >> strip_tac >> irule dse_pending_at_allocas_extend
  >- (qexists_tac `s with vs_inst_idx := next` >> simp[]) >>
  qexists_tac `s` >> simp[]
QED

Theorem dse_key_append_slack:
  ^(bnorm ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    dse_local_agrees sp P s t /\
    dse_pending_at cfg bp sp fn bb idx P s /\ dse_pending_at cfg bp sp fn bb idx Q s /\
    taint_below_free {} tg ((^dse_key_slack) sp Q tn) ==>
    dse_local_agrees sp (Q ++ P) s t /\ dse_pending_at cfg bp sp fn bb idx (Q ++ P) s /\
    taint_below_free {} tg ((^dse_key_slack) sp (Q ++ P) tn)``)
Proof
  strip_tac >> conj_tac >- metis_tac[dse_key_agrees_append] >>
  conj_tac >- fs[dse_pending_at_def, key_ok_def, EVERY_APPEND] >>
  qpat_x_assum `MEM sp _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  gvs[dse_pending_keys_def, MAP_APPEND, MEM_APPEND, SUBSET_DEF, op_taint_def] >> metis_tac[]
QED

Theorem dse_key_other_pending[local]:
  MEM sp [AddrSp_Storage; AddrSp_Transient] /\
  ~dse_barrier_case sp inst.inst_opcode /\
  ~(inst.inst_opcode = SSTORE /\ sp = AddrSp_Storage) /\
  ~(inst.inst_opcode = TSTORE /\ sp = AddrSp_Transient) /\
  EL idx bb.bb_instructions = inst /\ dse_pending_at cfg bp sp fn bb idx P s ==>
  dse_pending_at cfg bp sp fn bb (SUC idx) P s
Proof
  strip_tac >>
  `bp_get_write_location (dfg_build_function fn) bp inst sp = ml_empty` by
    (Cases_on `sp` >> gvs[bp_get_write_location_def, deadStoreElimBarrierStepsTheory.dse_barrier_case_def]) >>
  irule dse_pending_at_step >> simp[] >> rpt strip_tac >>
  drule_all dse_pending_at_member >> strip_tac >>
  qpat_assum `bp_get_write_location _ _ _ _ = ml_empty` (fn th =>
    fs[dse_inst_clobbers_def, th, memLocDefsTheory.ml_empty_def, memLocDefsTheory.completely_contains_def])
QED

Theorem dse_key_out_other[local]:
  ^(bnorm ``inst.inst_opcode <> SLOAD /\ inst.inst_opcode <> TLOAD ==>
    out_taint ((^dse_key_slack) sp P tn) inst s = out_taint tn inst s``)
Proof
  strip_tac >> simp[out_taint_def] >> rpt CASE_TAC >> gvs[op_taint_def]
QED

Theorem dse_key_other_ghost[local]:
  ^(bnorm ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    ~dse_barrier_case sp inst.inst_opcode /\
    ~(inst.inst_opcode = SSTORE /\ sp = AddrSp_Storage) /\
    ~(inst.inst_opcode = TSTORE /\ sp = AddrSp_Transient) /\
    out_taint ((^dse_key_slack) sp P tn) inst s = out_taint tn inst s ==>
    step_taint inst s se ((^dse_key_slack) sp P tn) =
      (^dse_key_slack) sp P (step_taint inst s se tn)``)
Proof
  strip_tac >>
  SUBGOAL_THEN (bnorm ``mem_taint ((^dse_key_slack) sp P tn) inst s se = mem_taint tn inst s se``) ASSUME_TAC
  >- (simp[mem_taint_def, written_taint_def] >> rpt CASE_TAC >> gvs[op_taint_def]) >>
  Cases_on `sp` >> gvs[step_taint_def, deadStoreElimBarrierStepsTheory.dse_barrier_case_def, adopt_reset_def,
    store_taint_def, imm_taint_def, taint_component_equality] >> rpt CASE_TAC >> gvs[op_taint_def]
QED

Theorem dse_key_entry_slack[local]:
  ^(bnorm ``entry_taint_vars fn s ((^dse_key_slack) sp P tn) =
    (^dse_key_slack) sp P (entry_taint_vars fn s tn)``)
Proof
  SUBGOAL_THEN (bnorm ``!is. phis_taint s.vs_prev_bb ((^dse_key_slack) sp P tn) is = phis_taint s.vs_prev_bb tn is``) ASSUME_TAC
  >- (Induct >> simp[phis_taint_def, phi_taint_def] >> rpt gen_tac >>
     rpt CASE_TAC >> gvs[op_taint_def]) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[entry_taint_vars_def, taint_component_equality]
QED

Theorem dse_key_kept_slack_next[local]:
  ^(bnorm ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\ inst_wf inst /\
    dse_local_agrees sp P s t /\
    dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) sp fn bb idx P s /\
    idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
    alloca_inv s /\ ~s.vs_call_ctx.cc_static /\ inst.inst_opcode <> INVOKE /\
    (!v rest. inst.inst_opcode IN {SLOAD; TLOAD; SSTORE; TSTORE} /\
      inst.inst_operands = Var v::rest ==> bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []) /\
    step_inst_base inst s = OK se /\ step_inst_base inst t = OK te /\
    step_taint inst t te tg = step_taint inst s se tg /\
    taint_below_free {} tg ((^dse_key_slack) sp P tn) ==>
    ?Q. dse_pending_at (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) sp fn bb (SUC idx) Q se /\
    taint_below_free {} (step_taint inst t te tg) ((^dse_key_slack) sp Q (step_taint inst s se tn))``)
Proof
  strip_tac >>
  `step_inst 0 C inst s = OK se` by simp[step_inst_non_invoke] >>
  Cases_on `dse_barrier_case sp inst.inst_opcode`
  >- (`P = []` by metis_tac[dse_key_slack_barrier] >>
      qpat_x_assum `EL idx bb.bb_instructions = inst` kall_tac >>
      qpat_x_assum `P = []` SUBST_ALL_TAC >>
      fs[dse_pending_keys_def, op_taint_def] >>
      qexists_tac `[]` >> simp[dse_pending_at_empty, dse_pending_keys_def] >>
      mp_tac (Q.INST [`tn'` |-> `tg`, `s'` |-> `se`] ptrTaintMonotonicityTheory.step_taint_mono) >>
      simp[op_taint_def]) >>
  Cases_on `(inst.inst_opcode = SSTORE /\ sp = AddrSp_Storage) \/
            (inst.inst_opcode = TSTORE /\ sp = AddrSp_Transient)`
  >- (`inst.inst_opcode IN {SSTORE; TSTORE}` by fs[] >>
      drule_all deadStoreElimStoreStepsTheory.dse_key_store_ok_shape >> strip_tac >>
      `eval_operand addr t = SOME k` by metis_tac[deadStoreElimSafetyTheory.dse_safety_agrees_eval_operand, dse_local_agrees_def] >>
      `!u. addr = Var u ==> bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) u = []` by
        (rpt strip_tac >> qpat_assum `!v rest. _ ==> _` (mp_tac o Q.SPECL [`u`, `value`]) >> fs[]) >>
      qexists_tac `FILTER (\(loc,(b,n)). n2w b <> k) P` >> conj_tac
      >- (irule dse_pending_at_allocas_extend >> qexists_tac `s` >>
          conj_tac >- (gvs[] >> simp[sstore_def, tstore_def]) >>
          irule deadStoreElimStoreStepsTheory.dse_key_store_pending_step >> metis_tac[]) >>
      mp_tac (Q.INST [`a` |-> `addr`, `v` |-> `value`, `s'` |-> `se`, `t'` |-> `te`] dse_key_slack_kept_store) >> simp[]) >>
  qexists_tac `P` >> conj_tac
  >- (irule dse_pending_at_allocas_extend >> qexists_tac `s` >>
      conj_tac >- metis_tac[concretizePtrActivationSupportTheory.ptr_step_allocas_extend] >>
      metis_tac[dse_key_other_pending]) >>
  SUBGOAL_THEN (bnorm ``out_taint ((^dse_key_slack) sp P tn) inst s = out_taint tn inst s``) ASSUME_TAC
  >- (Cases_on `inst.inst_opcode = SLOAD \/ inst.inst_opcode = TLOAD`
      >- (`?op. inst.inst_operands = [op]` by
            (gvs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]) >>
          Cases_on `eval_operand op s` >- simp[out_taint_def] >>
          `allocas_non_overlapping s` by fs[venomMemDefsTheory.alloca_inv_def] >>
          `!v. op = Var v ==> bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []` by
            (rpt strip_tac >> qpat_assum `!v rest. _ ==> _` (mp_tac o Q.SPECL [`v`, `[]`]) >> fs[]) >>
          mp_tac (Q.INST [`w` |-> `x`] dse_key_slack_load) >> simp[]) >>
      metis_tac[dse_key_out_other]) >>
  mp_tac dse_key_other_ghost >> impl_tac >- (rpt conj_tac >> fs[]) >> strip_tac >>
  mp_tac (INST [``tn:taint`` |-> bnorm ``(^dse_key_slack) sp P tn``]
    (Q.INST [`tn'` |-> `tg`, `s'` |-> `se`] ptrTaintMonotonicityTheory.step_taint_mono)) >>
  impl_tac >- gvs[op_taint_def] >> simp[op_taint_def]
QED

Theorem dse_key_reach:
  ^(bnorm ``^dse_key_round_hyps ==>
    !stk' PG G tg fn' j t.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C' stk' PG G tg fn' j t ==>
      (^dse_key_joint) vs C C' ids sp stk' PG G tg fn' j t``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  SUBGOAL_THEN (bnorm ``!Q vs0 ctx stk' PG G tg fn' j t.
      frame_reachable_while F Q vs0 ctx stk' PG G tg fn' j t ==>
      Q = (\G tn fn inst s. ~decode_stop G tn fn s) /\ vs0 = vs /\ ctx = C' ==>
      (^dse_key_joint) vs C C' ids sp stk' PG G tg fn' j t``)
    (fn th => mp_tac (Q.SPECL [`\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C'`] th) >> simp[]) >>
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV))
  >- (mp_tac dse_key_reach_entry >> simp[]) >>
  qpat_x_assum `_ ==> ?stk tn fn inst s P bb. _` (strip_assume_tac o SIMP_RULE bool_ss []) >>
  rename1 `frame_reachable_while F _ vs C stk PG G tn fn inst s` >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dse_key_frame_at >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ no_dret fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `MEM bb fn.fn_blocks /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[venomExecPropsTheory.lookup_block_MEM]) >>
  `inst_wf inst` by metis_tac[venomWfTheory.fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
  `!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)` by fs[op_taint_def] >>
  `~decode_stop G tn fn s` by metis_tac[dse_key_decode_stop] >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    fs[dse_local_agrees_def, dse_operational_agrees_def] >>
  `alloca_inv s /\ ~s.vs_call_ctx.cc_static /\ ~s.vs_halted` by
    (`vs.vs_allocas = FEMPTY /\ ~vs.vs_call_ctx.cc_static /\ ~vs.vs_halted` by
       fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
     drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
     `raw_reachable vs C fn inst s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
     metis_tac[o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv,
       dftGasInvOracleFrameTheory.raw_reachable_call_ctx, reachableNonhaltedTheory.frame_reachable_not_halted]) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  `!v rest. inst.inst_opcode IN {SLOAD; TLOAD; SSTORE; TSTORE} /\
       inst.inst_operands = Var v::rest ==> bp_get_ptrs bp v = []` by
    (rpt strip_tac >> simp[Abbr `bp`] >> irule dse_key_bp_untracked >>
     conj_tac >- (qexists_tac `C` >> simp[]) >> qexistsl_tac [`inst`, `rest`] >> fs[]) >>
  `inst.inst_id IN ids fn ==> is_memory_def_opcode sp inst.inst_opcode /\
      ((sp = AddrSp_Storage /\ inst.inst_opcode = SSTORE) \/
       (sp = AddrSp_Transient /\ inst.inst_opcode = TSTORE))` by
    (strip_tac >>
     `is_memory_def_opcode sp inst.inst_opcode /\ effects_in_space sp inst` by
       (qpat_assum `!fn bb idx inst. _ ==> _` (mp_tac o Q.SPECL [`fn`, `bb`, `s.vs_inst_idx`, `inst`]) >> simp[]) >>
     metis_tac[dse_key_selected_opcode]) >>
  qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC
  >- (rename1 `step_inst fuel C' j t = OK te` >>
     rename1 `active_inst _ j1 (te with vs_inst_idx := SUC t.vs_inst_idx)` >>
     `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
       (qpat_x_assum `j = _` SUBST_ALL_TAC >> Cases_on `inst.inst_id IN ids fn /\ is_memory_def_opcode sp inst.inst_opcode` >>
        gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, is_terminator_def]) >>
     `step_inst_base j t = OK te` by metis_tac[step_inst_non_invoke] >>
     SUBGOAL_THEN (bnorm ``?se P1. step_inst_base inst s = OK se /\
       dse_local_agrees sp P1 (se with vs_inst_idx := SUC s.vs_inst_idx) (te with vs_inst_idx := SUC t.vs_inst_idx) /\
       dse_pending_at (cfg_analyze fn) bp sp fn bb (SUC s.vs_inst_idx) P1 se /\
       step_prov PG G j te = step_prov PG G inst se /\
       taint_below_free {} (step_taint j t te tg) ((^dse_key_slack) sp P1 (step_taint inst s se tn))``) STRIP_ASSUME_TAC
     >- (Cases_on `inst.inst_id IN ids fn`
        >- (`inst.inst_opcode IN {SSTORE; TSTORE} /\ is_memory_def_opcode sp inst.inst_opcode` by fs[] >>
           `j = mk_nop_inst inst` by simp[dse_inst_def] >>
           `te = t` by fs[passSharedDefsTheory.mk_nop_inst_def, step_inst_base_opcode_eqs] >>
           qpat_x_assum `te = t` SUBST_ALL_TAC >>
           qpat_x_assum `j = mk_nop_inst inst` SUBST_ALL_TAC >>
           mp_tac dse_key_source_store_ok >> impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> strip_tac >>
           `step_inst 0 C inst s = OK se` by simp[step_inst_non_invoke] >>
           drule_all deadStoreElimStoreStepsTheory.dse_key_store_ok_shape >> strip_tac >>
           `inst.inst_outputs = []` by metis_tac[dse_key_store_shape] >>
           `se = if sp = AddrSp_Storage then sstore k v s else tstore k v s` by
             (qpat_assum `se = _` SUBST1_TAC >> Cases_on `sp` >> gvs[]) >>
           qpat_x_assum `se = if inst.inst_opcode = SSTORE then _ else _` kall_tac >>
           `step_taint (mk_nop_inst inst) t t tg = tg` by
             (POP_ASSUM_LIST (K ALL_TAC) >> simp[passSharedDefsTheory.mk_nop_inst_def, step_taint_def, mem_taint_def,
                   step_writes_def, codegenRelTheory.source_memory_write_ranges_def, new_site_bytes_def,
                   range_bytes_def, FLOOKUP_DEF, written_taint_def, set_var_taint_def, DRESTRICT_UNIV,
                   adopt_reset_def, store_taint_def, imm_taint_def, taint_component_equality] >> pred_setLib.SET_TAC[]) >>
           `step_prov PG G (mk_nop_inst inst) t = step_prov PG G inst se` by
             (qpat_assum `inst.inst_outputs = []` (fn th => PURE_REWRITE_TAC [step_prov_def, passSharedDefsTheory.mk_nop_inst_def, th]) >>
              simp[set_prov_def, DRESTRICT_UNIV]) >>
           qabbrev_tac `loc = bp_get_write_location (dfg_build_function fn) bp inst sp` >>
           qabbrev_tac `dead_ids = ids fn INTER IMAGE (\i. i.inst_id) (set (fn_insts fn))` >>
           `all_dead_stores dead_ids (cfg_analyze fn) FEMPTY bp sp fn` by
             (simp[Abbr `dead_ids`, Abbr `bp`] >> MATCH_MP_TAC dse_key_selected_stores >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
           `inst.inst_id IN dead_ids` by (simp[Abbr `dead_ids`, PULL_EXISTS] >> metis_tac[]) >>
           `ml_is_fixed loc /\ dse_suffix_dead (cfg_analyze fn) FEMPTY bp loc sp fn bb (SUC s.vs_inst_idx)` by
             (simp[Abbr `loc`] >> conj_tac >- metis_tac[deadStoreElimStructureTheory.all_dead_stores_at] >>
              metis_tac[deadStoreElimPositionalTheory.all_dead_stores_suffix]) >>
           `!u. addr = Var u ==> bp_get_ptrs bp u = []` by
             (rpt strip_tac >> qpat_assum `!v rest. _ ==> _` (mp_tac o Q.SPECL [`u`, `value`]) >> fs[]) >>
           qexistsl_tac [`se`, `(loc,(w2n k,1))::FILTER (\(l,(b,n)). n2w b <> k) P`] >>
           simp[] >> conj_tac
           >- (`key_ok P` by fs[dse_pending_at_def] >>
               qpat_assum `se = if sp = AddrSp_Storage then _ else _` SUBST1_TAC >>
               qpat_assum `t.vs_inst_idx = s.vs_inst_idx` SUBST1_TAC >>
               irule dse_local_agrees_inst_idx >>
               mp_tac (Q.INST [`v` |-> `v`, `loc` |-> `loc`, `k` |-> `k`] deadStoreElimStoreStepsTheory.dse_local_agrees_key_insert_cover) >>
               simp[] >> fs[]) >>
           conj_tac
           >- (irule dse_pending_at_allocas_extend >> qexists_tac `s` >>
               conj_tac >- metis_tac[concretizePtrActivationSupportTheory.ptr_step_allocas_extend] >>
               simp[Abbr `loc`] >> irule deadStoreElimStoreStepsTheory.dse_key_store_pending_insert >> metis_tac[]) >>
           mp_tac (Q.INST [`a` |-> `addr`, `v` |-> `value`, `s'` |-> `se`] dse_key_slack_deleted) >> impl_tac >- (rpt conj_tac >> fs[op_taint_def] >> gvs[]) >> simp[]) >>
        `j = inst` by simp[dse_inst_def] >> qpat_x_assum `j = inst` SUBST_ALL_TAC >>
        mp_tac dse_key_kept_pullback >> simp[] >> strip_tac >>
        `taint_ok fn tn inst s` by
          (fs[src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
        `inst.inst_opcode <> DRET` by (strip_tac >> fs[is_terminator_def]) >>
        `step_prov PG G inst te = step_prov PG G inst se /\ step_taint inst t te tg = step_taint inst s se tg` by
          metis_tac[dse_key_kept_ghosts] >>
        mp_tac (Q.INST [`idx` |-> `s.vs_inst_idx`] dse_key_kept_slack_next) >> simp[Abbr `bp`] >> strip_tac >>
        qexists_tac `Q ++ P1` >> simp[] >>
        mp_tac (Q.INST [`P` |-> `P1`, `s` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
                `t` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `idx` |-> `SUC s.vs_inst_idx`,
                `cfg` |-> `cfg_analyze fn`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`, `tg` |-> `step_taint inst t te tg`, `tn` |-> `step_taint inst s se tn`]
          dse_key_append_slack) >> simp[dse_key_pending_idx]) >>
     `se.vs_current_bb = s.vs_current_bb` by
       (mp_tac (Q.SPECL [`0`, `C`, `inst`, `s`, `se`] venomInstProofsTheory.step_preserves_control_flow) >> simp[step_inst_non_invoke]) >>
     `?inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) /\ j1 = dse_inst (ids fn) sp inst1` by
       (irule dse_key_active_pullback >> qexists_tac `te with vs_inst_idx := SUC t.vs_inst_idx` >>
        fs[dse_local_agrees_def, dse_operational_agrees_def]) >>
     qexistsl_tac [`stk`, `step_taint inst s se tn`, `fn`, `inst1`, `se with vs_inst_idx := SUC s.vs_inst_idx`, `P1`, `bb`] >>
     simp[dse_key_pending_idx] >> conj_tac
     >- (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
         simp[] >> qexists_tac `0` >> simp[step_inst_non_invoke]) >>
     qpat_assum `j = dse_inst _ _ _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
     fs[])
  >- (rename1 `step_inst fuel C' j t = OK te` >>
     rename1 `enters_block _ te t1` >> rename1 `active_inst _ j1 t1` >>
     `is_terminator inst.inst_opcode` by metis_tac[dse_inst_is_terminator] >>
     `inst.inst_id NOTIN ids fn` by metis_tac[memory_def_opcode_not_terminator] >>
     `j = inst` by simp[dse_inst_def] >> qpat_x_assum `j = inst` SUBST_ALL_TAC >>
     `inst.inst_opcode IN {JMP; JNZ; DJMP}` by
       (mp_tac (Q.SPECL [`fuel`, `C'`, `inst`, `t`, `te`] venomExecProofsTheory.step_inst_ok_terminator_jump) >> simp[]) >>
     `inst.inst_opcode <> INVOKE` by fs[is_terminator_def] >>
     `step_inst_base inst t = OK te` by metis_tac[step_inst_non_invoke] >>
     mp_tac (INST [``ids:num set`` |-> ``ids (fn:ir_function):num set``] dse_key_jump_pullback) >> simp[] >> strip_tac >>
     `step_inst 0 C inst s = OK se /\ step_inst 0 C inst t = OK te` by simp[step_inst_non_invoke] >>
     `dse_local_agrees sp P se te` by
       (mp_tac (Q.INST [`fuel` |-> `0`, `ctx` |-> `C`, `s1` |-> `se`] deadStoreElimJumpStepsTheory.dse_jump_local_step) >> simp[]) >>
     `~se.vs_halted` by metis_tac[venomExecProofsTheory.step_inst_base_OK_preserves_halted] >>
     `?inst1. active_inst fn inst1 s1 /\ j1 = dse_inst (ids fn) sp inst1` by
       (irule dse_key_active_pullback >> qexists_tac `t1` >> fs[dse_local_agrees_def, dse_operational_agrees_def]) >>
     mp_tac (INST [``ids:num set`` |-> ``ids (fn:ir_function):num set``] (Q.INST [`s` |-> `se`, `t` |-> `te`] dse_key_block_ghosts)) >> simp[] >> strip_tac >>
     qexistsl_tac [`stk`, `entry_taint_vars fn se tn`, `fn`, `inst1`, `s1`, `P`, `bb1`] >>
     qpat_assum `LIST_REL _ stk stk'` (assume_tac o SIMP_RULE (srw_ss()) []) >> simp[] >>
     conj_tac >- (irule frame_reachable_while_block >> simp[] >> qexistsl_tac [`0`, `inst`, `s`] >> simp[]) >>
     mp_tac (INST [``tn:taint`` |-> bnorm ``(^dse_key_slack) sp P tn``]
       (Q.INST [`tn'` |-> `tg`, `s` |-> `se`] ptrTaintMonotonicityTheory.entry_taint_vars_mono)) >>
     impl_tac >- gvs[op_taint_def] >>
     rewrite_tac[dse_key_entry_slack] >> simp[])
  >- (`inst.inst_opcode = INVOKE /\ j = inst` by
       (Cases_on `inst.inst_id IN ids fn` >> fs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
     qpat_x_assum `j = inst` SUBST_ALL_TAC >>
     `dse_barrier_case sp inst.inst_opcode` by fs[deadStoreElimBarrierStepsTheory.dse_barrier_case_def] >>
     `P = []` by metis_tac[dse_key_slack_barrier] >>
     `s = t` by metis_tac[dse_local_agrees_empty] >>
     qpat_x_assum `s = t` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `P = []` SUBST_ALL_TAC >>
     rename1 `lookup_function nm C'.ctx_functions = SOME callee'` >>
     `?callee. lookup_function nm C.ctx_functions = SOME callee /\ callee' = dse_single_pass (ids callee) sp callee` by
       (qpat_assum `C' = _` (fn th => fs[th, lookup_function_map, dse_single_pass_def, function_map_transform_def, AllCaseEqs()]) >> metis_tac[]) >>
     qpat_x_assum `callee' = _` SUBST_ALL_TAC >>
     rename1 `setup_callee (dse_single_pass (ids callee) sp callee) args s = SOME cs` >>
     `setup_callee callee args s = SOME cs` by
       (Cases_on `callee.fn_blocks` >> gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def, block_map_transform_def]) >>
     rename1 `enters_block _ cs s1` >>
     rename1 `active_inst (dse_single_pass (ids callee) sp callee) j1 s1` >>
     drule dse_key_enter_pullback >> strip_tac >>
     `?inst1. active_inst callee inst1 s1 /\ j1 = dse_inst (ids callee) sp inst1` by metis_tac[dse_key_active_pullback] >>
     qexistsl_tac [`<|cf_fn := fn; cf_inst := inst; cf_state := s; cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk`,
       `tn with t_var := FEMPTY`, `callee`, `inst1`, `s1`, `[]`, `bb'`] >>
     qpat_assum `LIST_REL _ stk stk'` (assume_tac o SIMP_RULE (srw_ss()) []) >>
     simp[dse_pending_keys_def, dse_local_agrees_refl, dse_pending_at_empty, op_taint_def] >>
     conj_tac >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[]) >>
     conj_tac >- (qexistsl_tac [`tn`, `tg`] >> fs[dse_pending_keys_def, op_taint_def]) >>
     fs[dse_pending_keys_def, op_taint_def])
  >- (rename1 `step_inst fuel C' j t = IntRet ret te` >>
     `MEM j.inst_opcode [RET; RETFMP; DRET]` by drule_then ACCEPT_TAC o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >>
     `inst.inst_id NOTIN ids fn /\ j = inst` by
       (Cases_on `inst.inst_id IN ids fn` >> gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
     qpat_x_assum `j = inst` SUBST_ALL_TAC >>
     `dse_barrier_case sp inst.inst_opcode` by fs[deadStoreElimBarrierStepsTheory.dse_barrier_case_def] >>
     `P = []` by metis_tac[dse_key_slack_barrier] >>
     `s = t` by metis_tac[dse_local_agrees_empty] >>
     qpat_x_assum `s = t` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `P = []` SUBST_ALL_TAC >>
     `inst.inst_opcode <> INVOKE` by fs[] >>
     `step_inst fuel C inst s = IntRet ret te` by metis_tac[step_inst_non_invoke] >>
     rename1 `LIST_REL _ stk (g::rest')` >>
     Cases_on `stk` >>
     qpat_x_assum `LIST_REL _ _ (g::rest')` (strip_assume_tac o SIMP_RULE bool_ss [LIST_REL_def]) >>
     rename1 `frame_reachable_while F _ vs C (f::rest) PG G tn fn inst s` >>
     rename1 `bind_outputs _ _ _ = SOME resumed` >>
     rename1 `active_inst _ j1 (resumed with vs_inst_idx := SUC g.cf_state.vs_inst_idx)` >>
     `bind_outputs f.cf_inst.inst_outputs ret.iret_values
         (adopt_return_fmp ret (merge_callee_state f.cf_state te)) = SOME resumed` by
       (qpat_assum `g.cf_inst = f.cf_inst` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        qpat_assum `f.cf_state = g.cf_state` (fn th => PURE_REWRITE_TAC [th]) >> FIRST_ASSUM ACCEPT_TAC) >>
     qabbrev_tac `s1 = resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >>
     `?inst1. active_inst f.cf_fn inst1 s1 /\ j1 = dse_inst (ids f.cf_fn) sp inst1` by
       (irule dse_key_active_pullback >> qexists_tac `resumed with vs_inst_idx := SUC g.cf_state.vs_inst_idx` >>
        qpat_assum `g.cf_fn = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        qpat_assum `active_inst g.cf_fn j1 _` (fn th => PURE_REWRITE_TAC [th]) >> simp[Abbr `s1`]) >>
     `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C rest f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))) f.cf_fn inst1 s1` by
       (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `f`, `rest`,
           `PG`, `G`, `tn`, `fn`, `inst`, `s`, `ret`, `te`, `resumed`, `inst1`, `fuel`] frame_reachable_while_ret) >>
        simp[Abbr `s1`]) >>
     `MEM f.cf_fn C.ctx_functions` by
       (drule decodeStopReachTheory.frame_reachable_while_unrestricted >>
        metis_tac[ptrSafeRunTheory.frame_reachable_functions_member]) >>
     `ALL_DISTINCT (fn_labels f.cf_fn)` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, venomWfTheory.wf_function_def] >>
     drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
     rename1 `lookup_block s1.vs_current_bb f.cf_fn.fn_blocks = SOME bb1` >>
     qexistsl_tac [`rest`, `tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`, `f.cf_fn`, `inst1`, `s1`, `[]`, `bb1`] >>
     qpat_assum `LIST_REL _ rest rest'` (assume_tac o SIMP_RULE (srw_ss()) []) >>
     simp[Abbr `s1`, dse_pending_at_empty, dse_local_agrees_refl, dse_pending_keys_def, op_taint_def, FLOOKUP_DRESTRICT] >>
     gvs[dse_pending_keys_def, op_taint_def, FLOOKUP_DRESTRICT] >> rpt strip_tac >>
     CASE_TAC >> simp[] >>
     qpat_assum `!v. _ (FLOOKUP _ v) SUBSET _` (mp_tac o Q.SPEC `v`) >> simp[])
QED

Theorem dse_key_selection_insts[local]:
  ^(bnorm ``(^dse_round_selection_g) sp C ids ==>
    !fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_id IN ids fn ==>
      is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i``)
Proof
  rpt strip_tac >> qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> strip_tac >>
  rename1 `MEM i b.bb_instructions` >>
  qpat_x_assum `MEM i b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `i = EL n b.bb_instructions` >>
  qpat_assum `!f bb idx inst. _ ==> _` (mp_tac o Q.SPECL [`fn`, `b`, `n`, `i`]) >> simp[]
QED

(* The pointer row and allocation fields at a reachable target point, from
   its source point (dse_key_reach and dse_single_pass_ptr_state_sp). *)
Theorem dse_key_boundary:
  ^(bnorm ``^dse_key_round_hyps ==>
    !stk' PG G tg fn' j t.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C' stk' PG G tg fn' j t ==>
      ?stk tn fn inst s.
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C stk PG G tn fn inst s /\
        (!lo. ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s ==>
              ptr_state_ok lo G tg fn' j t \/ decode_stop G tg fn' t) /\
        (!lo. allocas_from lo t <=> allocas_from lo s) /\
        (allocas_below_fmp t <=> allocas_below_fmp s) /\
        t.vs_alloca_next = s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac dse_key_reach >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dse_key_frame_at >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ no_dret fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn) /\ inst.inst_opcode <> DRET` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts, dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >>
  `EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!fn i. _ ==> i.inst_opcode <> DLOAD /\ _` (mp_tac o Q.SPECL [`fn`, `i`]) >> simp[]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_id IN ids fn /\
     is_memory_def_opcode sp i.inst_opcode ==> effects_in_space sp i` by
    (drule dse_key_selection_insts >> metis_tac[]) >>
  `!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)` by fs[op_taint_def] >>
  `t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas` by
    fs[dse_local_agrees_def, dse_safety_agrees_def, dse_operational_agrees_def] >>
  qexistsl_tac [`stk`, `tn`, `fn`, `inst`, `s`] >>
  asm_rewrite_tac[allocas_from_def, allocas_below_fmp_def] >>
  gen_tac >> strip_tac
  >- (disj1_tac >> qpat_x_assum `fn' = _` SUBST_ALL_TAC >> qpat_x_assum `j = _` SUBST_ALL_TAC >>
      mp_tac (INST [``ids:num set`` |-> ``ids (fn:ir_function):num set``] dse_single_pass_ptr_state_sp) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, DISJ2_TAC >> asm_rewrite_tac[]]) >>
      simp[]) >>
  disj2_tac >> qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  mp_tac dse_key_decode_stop >> asm_rewrite_tac[]
QED

(* The raw-memory row at a reachable target point (dse_key_reach). *)
Theorem dse_key_raw_mem_point:
  ^(bnorm ``^dse_key_round_hyps ==>
    !stk PG G tn fn inst s.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C' stk PG G tn fn inst s ==> raw_mem_ok C' fn inst s``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac dse_key_reach >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!stk' PG G tg fn' j t. _ ==> _` (drule_then strip_assume_tac) >>
  rename1 `frame_reachable_while F _ vs C stk0 PG G tg0 fn0 j0 t0` >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dse_key_frame_at >> strip_tac >>
  `wf_function fn0 /\ fn_inst_wf fn0 /\ no_dret fn0` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_mem_ok C fn0 j0 t0` by
    (drule decodeStopReachTheory.frame_reachable_while_unrestricted >>
     fs[src_inv_of_def] >> metis_tac[frameRawEndpointsTheory.frame_reachable_mem_inv]) >>
  `!op. eval_operand op t0 = eval_operand op s` by
    (fs[dse_local_agrees_def] >> metis_tac[dse_safety_agrees_eval_operand]) >>
  `s.vs_fmp = t0.vs_fmp /\ s.vs_initial_fmp = t0.vs_initial_fmp /\
   s.vs_alloca_next = t0.vs_alloca_next /\ s.vs_call_entry_fmp = t0.vs_call_entry_fmp /\
   s.vs_current_bb = t0.vs_current_bb /\ s.vs_inst_idx = t0.vs_inst_idx` by
    fs[dse_local_agrees_def, dse_safety_agrees_def, dse_operational_agrees_def] >>
  `s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    fs[unitMemInvTheory.raw_mem_ok_def] >>
  qpat_x_assum `fn = _` SUBST_ALL_TAC >> qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  Cases_on `j0.inst_id IN ids fn0 /\ is_memory_def_opcode sp j0.inst_opcode`
  >- gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, unitMemInvTheory.raw_mem_ok_def,
         unitTransformDefsTheory.inst_mem_ok_in_fn_def, unitTransformDefsTheory.dalloca_no_wrap_def,
         unitTransformDefsTheory.inst_mem_below_frontiers_def, contextCodegenRelTheory.source_memory_read_ranges_def,
         codegenRelTheory.source_memory_write_ranges_def] >>
  `dse_inst (ids fn0) sp j0 = j0` by simp[dse_inst_def] >>
  asm_rewrite_tac[unitMemInvTheory.raw_mem_ok_def] >>
  `dalloca_no_wrap j0 s` by fs[unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.dalloca_no_wrap_def] >>
  simp[unitTransformDefsTheory.inst_mem_ok_in_fn_def, GSYM contextCodegenRelTheory.in_revert_forward_def] >>
  `source_memory_read_ranges j0 t0 = source_memory_read_ranges j0 s /\
   source_memory_write_ranges j0 t0 = source_memory_write_ranges j0 s` by
    (conj_tac >- (irule o1ContractCfgNormTheory.supply_read_ranges_cong >> simp[]) >>
     irule o1ContractCfgNormTheory.supply_write_ranges_cong >> simp[]) >>
  `inst_mem_below_frontiers j0 s = inst_mem_below_frontiers j0 t0` by
    simp[unitTransformDefsTheory.inst_mem_below_frontiers_def] >>
  Cases_on `inst_mem_below_frontiers j0 t0` >> simp[] >>
  Cases_on `in_revert_forward fn0 t0`
  >- (disj1_tac >> irule dse_single_pass_revert_forward >> simp[] >> rpt conj_tac
      >- (drule dse_key_selection_insts >> metis_tac[])
      >- (simp[EVERY_MEM] >> rpt strip_tac >>
          qpat_assum `!fn i. _ ==> i.inst_opcode <> DLOAD /\ _` (mp_tac o Q.SPECL [`fn0`, `i`]) >> simp[]) >>
      qexists_tac `t0` >> simp[]) >>
  `decode_read_at fn0 j0 t0` by
    (qpat_assum `raw_mem_ok C fn0 j0 t0` mp_tac >>
     PURE_REWRITE_TAC [unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.inst_mem_ok_in_fn_def,
                       GSYM contextCodegenRelTheory.in_revert_forward_def] >> simp[]) >>
  Cases_on `decode_stop G tg0 fn0 t0`
  >- (`!v. op_taint tn (Var v) SUBSET op_taint tg0 (Var v)` by fs[op_taint_def] >>
      `decode_stop G tn (dse_single_pass (ids fn0) sp fn0) s` by metis_tac[dse_key_decode_stop] >>
      disj2_tac >>
      `lookup_block s.vs_current_bb (dse_single_pass (ids fn0) sp fn0).fn_blocks =
       SOME (block_map_transform (dse_inst (ids fn0) sp) bb)` by simp[lookup_block_dse_single_pass] >>
      `get_instruction (block_map_transform (dse_inst (ids fn0) sp) bb) s.vs_inst_idx = SOME j0` by
        simp[get_instruction_dse] >>
      drule_all decodeStopReachTheory.decode_stop_at_block >> strip_tac >>
      fs[decodeAbortDefsTheory.decode_read_at_def] >> metis_tac[]) >>
  `source_memory_write_ranges j0 t0 = []` by
    (fs[decodeAbortDefsTheory.decode_read_at_def, MEM] >> gvs[codegenRelTheory.source_memory_write_ranges_def]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `?lo. taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs /\ access_ok lo G fn0 j0 t0` by
    (fs[src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `inst_mem_below_frontiers j0 t0` suffices_by simp[] >>
  qpat_x_assum `~inst_mem_below_frontiers j0 t0` kall_tac >>
  simp[unitTransformDefsTheory.inst_mem_below_frontiers_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  `MEM (p_1,p_2) (source_memory_read_ranges j0 t0)` by simp[] >>
  drule_all_then strip_assume_tac taintAgreeReadWindowTheory.ld_frame_reachable_access_read_range >> simp[]
QED

Theorem dse_ret_taint_mono[local]:
  tg.t_mem SUBSET tn.t_mem ==> ret_taint tg inst t SUBSET ret_taint tn inst t
Proof
  strip_tac >> simp[ret_taint_def] >> rpt CASE_TAC >> fs[SUBSET_DEF]
QED

Theorem dse_single_pass_taint_sp:
  ^(bnorm dse_single_pass_taint_sp_statement)
Proof
  strip_tac
  >- (qpat_x_assum `R = _` SUBST_ALL_TAC >>
      qpat_assum `B = _` (fn eq => mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV)
        (INST [lhs (concl eq) |-> rhs (concl eq),
               Lib.first (fn v => fst (dest_var v) = "R") (free_vars (concl dse_single_pass_taint)) |->
               ``taint_agree (ctx_has_dalloca C)``] dse_single_pass_taint))) >> gvs[] >>
      impl_tac >- (rpt conj_tac >> rpt strip_tac >> res_tac >> fs[]) >> simp[]) >>
  qpat_x_assum `B = _` SUBST_ALL_TAC >> RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  irule (Q.INST [`C` |-> `C'`] dse_taint_within_after_decode) >>
  conj_tac >> rpt gen_tac >> strip_tac >>
  rename1 `frame_reachable_while F _ vs C' stk' PG G tg fn' j target` >|
  [rename1 `step_inst_base j target = OK te` >>
   rename1 `step_inst_base j t = OK te` >>
   `step_inst 0 C' j t = OK te` by simp[step_inst_non_invoke] >>
   drule_all_then assume_tac lowerDloadRequestObservationTheory.ld_request_growth_external >>
   `j.inst_opcode <> NOP` by fs[MEM] >>
   `dse_barrier_case sp j.inst_opcode` by fs[deadStoreElimBarrierStepsTheory.dse_barrier_case_def, MEM],
   rename1 `step_inst_base j target = Halt te` >>
   rename1 `step_inst_base j t = Halt te` >>
   drule_then assume_tac opcodeClassTheory.step_inst_base_halt_opcodes >>
   `j.inst_opcode <> NOP /\ j.inst_opcode <> INVOKE` by fs[] >>
   `dse_barrier_case sp j.inst_opcode` by fs[deadStoreElimBarrierStepsTheory.dse_barrier_case_def, MEM]] >>
  qpat_assum `!stk' PG G tg fn' j t. _ ==> _` (drule_then strip_assume_tac) >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dse_key_frame_at >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `j = inst` by
    (qpat_x_assum `j = _` SUBST_ALL_TAC >>
     Cases_on `inst.inst_id IN ids fn /\ is_memory_def_opcode sp inst.inst_opcode` >>
     gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
  `P = []` by
    (irule dse_pending_at_undefined_read >> simp[] >>
     `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
       fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[deadStoreElimBarrierStepsTheory.dse_barrier_read_location]) >>
  qpat_x_assum `P = []` SUBST_ALL_TAC >>
  `taint_below_free {} tg tn` by
    fs[dse_key_slack_empty, dse_pending_keys_def, op_taint_def] >>
  `s = t` by metis_tac[dse_local_agrees_empty] >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >> qpat_x_assum `s = t` SUBST_ALL_TAC >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  `taint_within F D C vs` by fs[src_inv_of_def]
  >- (`tn.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
       (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address (t.vs_transient t.vs_call_ctx.cc_address)` by
        (qpat_assum `taint_within F D C vs` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_within_def]) >>
         disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `t`, `0`, `te`] mp_tac) >>
         simp[step_inst_non_invoke]) >>
      conj_tac
      >- (irule SUBSET_TRANS >> qexists_tac `tn.t_stor` >> simp[]) >>
      irule SUBSET_TRANS >> qexists_tac `tn.t_trans` >> simp[]) >>
  `final_taint F vs C te (step_taint inst t te tn) (ret_taint tn inst t)` by
    metis_tac[taintAgreeTheory.taint_agree_final_taint] >>
  qpat_assum `taint_within F D C vs` (mp_tac o CONJUNCT2 o REWRITE_RULE [taint_within_def]) >>
  disch_then (qspecl_then [`te`, `step_taint inst t te tn`, `ret_taint tn inst t`] mp_tac) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`tn'` |-> `tg`, `s` |-> `t`, `s'` |-> `te`]
    ptrTaintMonotonicityTheory.step_taint_mono) >> impl_tac >- fs[] >> strip_tac >>
  `ret_taint tg inst t SUBSET ret_taint tn inst t` by
    (irule dse_ret_taint_mono >> fs[]) >>
  rpt conj_tac
  >- (irule SUBSET_TRANS >> qexists_tac `(step_taint inst t te tn).t_stor` >> simp[])
  >- (irule SUBSET_TRANS >> qexists_tac `(step_taint inst t te tn).t_trans` >> simp[])
  >- (irule SUBSET_TRANS >> qexists_tac `(step_taint inst t te tn).t_imm` >> simp[]) >>
  irule SUBSET_TRANS >> qexists_tac `ret_taint tn inst t` >> simp[]
QED

val dse_key_rows_concl =
  ``src_inv_of F o2_ptr_ok D C' vs /\ o1_ctx_shape_at ShapeO2 C' /\
    EVERY wf_ssa C'.ctx_functions /\
    (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    (!lo. ptr_run_ok F lo C vs ==> ptr_run_ok F lo C' vs)``

Theorem dse_key_rows:
  ^(bnorm ``^dse_key_round_hyps ==> ^dse_key_rows_concl``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_id IN ids fn ==>
       is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> strip_tac >>
     rename1 `MEM i b.bb_instructions` >>
     qpat_x_assum `MEM i b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `i = EL n b.bb_instructions` >>
     qpat_assum `!f bb idx inst. _ ==> _`
       (mp_tac o Q.SPECL [`fn`, `b`, `n`, `i`]) >> simp[]) >>
  `o1_ctx_shape_at ShapeO2 C' /\ EVERY wf_ssa C'.ctx_functions /\
    (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)` by
    (mp_tac dse_single_pass_context_shape >> impl_tac
     >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC >- metis_tac[] >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
  `EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions /\
     (ctx_has_dalloca C' <=> ctx_has_dalloca C)` by
    (mp_tac (Q.INST [`ptrs` |-> `P`] dse_single_pass_ptr_context) >> impl_tac
     >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
         >- metis_tac[] >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `EVERY (o2_ptr_ok P) C'.ctx_functions` by fs[EVERY_MEM] >>
  `reserved_intervals_wf C'.ctx_global_reserved /\ fixed_region_reserved lo C' /\
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'` by
    (mp_tac (Q.INST [`ptrs` |-> `P`] dse_single_pass_static_row) >> impl_tac
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac dse_key_boundary >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `!lo. ptr_run_ok F lo C vs ==> ptr_run_ok F lo C' vs` by
    (gen_tac >> REWRITE_TAC [ptr_run_ok_def] >> strip_tac >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!stk' PG G tg fn' j t. frame_reachable_while F _ vs C' _ _ _ _ _ _ _ ==> _`
       (drule_then strip_assume_tac) >>
     qpat_x_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C _ _ _ _ _ _ _ ==> _`
       (drule_then strip_assume_tac) >>
     metis_tac[]) >>
  `ptr_run_ok F lo C' vs` by metis_tac[] >>
  `mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs` by
    (mp_tac dse_key_raw_mem_point >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >>
     `mem_inv raw_mem_ok C' vs` by
       (mp_tac dse_single_pass_raw_mem >> impl_tac
        >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
     mp_tac dse_single_pass_dload_memory >> impl_tac
     >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC >- metis_tac[] >- first_assum ACCEPT_TAC >>
         rpt strip_tac >>
         qpat_assum `!stk' PG G tg fn' j t. frame_reachable_while F _ vs C' _ _ _ _ _ _ _ ==> _`
           (drule_then strip_assume_tac) >>
         metis_tac[LESS_EQ_REFL]) >>
     disch_then ACCEPT_TAC) >>
  mp_tac dse_key_raw_mem_point >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `mem_inv raw_mem_ok C' vs` by
    (mp_tac dse_single_pass_raw_mem >> impl_tac
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac dse_key_reach >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `taint_within F D C' vs` by
    (mp_tac (BETA_RULE (INST [mk_var ("B", type_of key_joint_tm) |-> key_joint_tm]
       dse_single_pass_taint_sp)) >> impl_tac
     >- (rpt conj_tac >>
         FIRST [first_assum ACCEPT_TAC,
                DISJ2_TAC >> conj_tac >- first_assum ACCEPT_TAC >> REFL_TAC]) >>
     disch_then ACCEPT_TAC) >>
  `!fn i l. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)` by
    (rpt strip_tac >>
     qpat_x_assum `MEM fn C'.ctx_functions` mp_tac >>
     qpat_assum `C' = _` SUBST1_TAC >> simp_tac (srw_ss()) [MEM_MAP] >> strip_tac >>
     qpat_x_assum `fn = _` SUBST_ALL_TAC >>
     drule_all_then strip_assume_tac dse_single_pass_label_operands >>
     metis_tac[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [src_inv_of_def, ptr_discipline_of_run_ok] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `lo` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `P` >> first_assum ACCEPT_TAC
QED

(* The keyed round: main's stage relation, the abort-request match, the
   revert payload, and the rows the next round and the stage read. *)
Theorem dse_key_round:
  ^(bnorm ``^dse_key_round_hyps ==> ^dse_key_results_concl /\ ^dse_key_rows_concl``)
Proof
  disch_then (fn th =>
    ACCEPT_TAC (CONJ (MATCH_MP dse_key_results th) (MATCH_MP dse_key_rows th)))
QED

(* The storage-key hypothesis from the O2 pointer row's use clause, the
   lemma LoadElimination's O2 stage reads too.  The shape row gives
   fn_inst_wf, so ALLOCA and DALLOCA have one output and alloca_roots'
   inst_output form meets the root clause; o2_ptr_ok bans BUMP.  Caller:
   dse_store_stage_run, once per round, with the row at that round's input
   (the stage's premise for the first, dse_key_round's output after). *)
Theorem o2_ptr_ok_fn_key_untracked:
  o2_ptr_ok P fn /\ fn_inst_wf fn ==>
    FINITE (ptr_roots P fn) /\
    (!inst out rest.
       MEM inst (fn_insts fn) /\
       (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
        inst.inst_opcode = BUMP) /\
       inst.inst_outputs = out::rest ==> out IN ptr_roots P fn) /\
    (!inst v rest.
       MEM inst (fn_insts fn) /\
       MEM inst.inst_opcode [SLOAD; SSTORE; TLOAD; TSTORE; CALLDATALOAD; DLOAD] /\
       inst.inst_operands = Var v :: rest ==>
       v NOTIN pointer_derived_vars fn (ptr_roots P fn))
Proof
  strip_tac >>
  simp[o1ContractMakeSsaPtrOkTheory.mssa_ptr_roots_finite] >>
  conj_tac
  >- (rpt strip_tac >>
      `inst.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
      `inst_wf inst` by
        metis_tac[venomWfTheory.fn_inst_wf_def,
                  venomFnInstsProofsTheory.fn_insts_mem_block] >>
      `inst_output inst = SOME out` by
        gvs[venomWfTheory.inst_wf_def, inst_output_def] >>
      fs[ptr_roots_def, alloca_roots_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `ptr_use_o2_ok P (fn_pv P fn) inst` by
    (fs[o2_ptr_ok_def] >> res_tac >> gvs[]) >>
  `v IN fn_pv P fn` by simp[fn_pv_def] >>
  `ptr_addr_only v inst` by
    (fs[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >> metis_tac[]) >>
  gvs[ptr_addr_only_def, memLocDefsTheory.mem_write_ops_def,
      memLocDefsTheory.mem_read_ops_def]
QED

Theorem o2_ptr_ok_key_untracked:
  ^(bnorm ``o1_ctx_shape_at ShapeO2 C /\ src_inv_of F o2_ptr_ok D C vs /\
    EVERY wf_ssa C.ctx_functions ==> (^dse_key_untracked) C``)
Proof
  strip_tac >>
  fs[src_inv_of_def, ptr_discipline_of_run_ok, EVERY_MEM] >>
  rpt strip_tac >>
  rename1 `MEM fn C.ctx_functions` >>
  `o2_ptr_ok P fn` by metis_tac[] >>
  `fn_inst_wf fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  qexists_tac `ptr_roots P fn` >>
  mp_tac (Q.INST [`P` |-> `P`, `fn` |-> `fn`] o2_ptr_ok_fn_key_untracked) >>
  simp[] >> strip_tac >> conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

(* ===== 6. The stage ===== *)

val dse_fn_selected =
  ``\sp fn ids. !bb idx inst.
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    EL idx bb.bb_instructions = inst /\ inst.inst_id IN ids ==>
    is_memory_def_opcode sp inst.inst_opcode /\ effects_in_space sp inst /\
    (ml_is_fixed (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn) inst sp) \/
      IS_SOME (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn) inst sp).ml_alloca) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
       (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn) inst sp) sp fn bb idx``

val dse_fn_round = bnorm ``\sp fn next. ?ids.
  next = dse_single_pass ids sp fn /\ (^dse_fn_selected) sp fn ids``
val round_rel_tm = bnorm ``(^dse_fn_round) sp``

Theorem dse_empty_round[local]:
  dse_single_pass {} sp fn = fn
Proof
  `dse_inst {} sp = I` by simp[FUN_EQ_THM, dse_inst_def] >>
  `block_map_transform (dse_inst {} sp) = I` by
    simp[FUN_EQ_THM, block_map_transform_def, dse_inst_def, combinTheory.I_THM] >>
  simp[dse_single_pass_def, function_map_transform_def]
QED

Theorem dse_fn_round_refl[local]:
  ^(bnorm ``!fn. (^dse_fn_round) sp fn fn``)
Proof
  gen_tac >> qexists_tac `{}` >> simp[dse_empty_round]
QED

Theorem dse_ref_function_space_rounds[local]:
  ^(bnorm ``wf_function fn /\ fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] ==>
    RTC ((^dse_fn_round) sp) fn (dse_ref_function_space sp fn)``)
Proof
  strip_tac >>
  simp[deadStoreElimRefDefsTheory.dse_ref_function_space_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >- simp[] >>
  rename1 `OWHILE guard advance start = SOME finished` >>
  mp_tac (Q.SPECL [`guard`, `advance`, `start`]
    (WhileTheory.OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function # mem_loc list # bool``] |>
      Q.INST [`P` |-> `\state. wf_function (FST state) /\ fn_inst_wf (FST state) /\
        EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts (FST state)) /\ FST (SND state) = [] /\
        cfg_analyze (FST state) = cfg_analyze fn /\
        bp_analyze (cfg_analyze fn) (FST state) = bp_analyze (cfg_analyze fn) fn /\
        RTC (^round_rel_tm) fn (FST state)`])) >>
  impl_tac
  >- (simp[Abbr `start`] >> rpt strip_tac >> rename1 `guard current` >> PairCases_on `current` >>
      qpat_x_assum `MEM sp _` (fn th => gvs[Abbr `advance`, Abbr `guard`] >> assume_tac th) >>
      mp_tac (Q.INST [`fn` |-> `current0`, `cfg` |-> `cfg_analyze fn`,
        `dom` |-> `dom_analyze (cfg_analyze fn) fn`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`,
        `space` |-> `sp`, `changed` |-> `T`] o2DseCandidatesTheory.dse_ref_round_adapter) >>
      impl_tac >- (rpt conj_tac >> simp[]) >>
      strip_tac >> qpat_x_assum `next = _` SUBST_ALL_TAC >> simp[] >> irule relationTheory.RTC_TRANS >> qexists_tac `current0` >>
      simp[] >> irule relationTheory.RTC_SINGLE >> BETA_TAC >> qexists_tac `ids` >> gvs[] >> rpt strip_tac >> res_tac >> fs[]) >>
  disch_then (qspec_then `finished` mp_tac) >> simp[] >> PairCases_on `finished` >> simp[]
QED

Theorem dse_rtc_lift[local]:
  !R rel f. (!x y. R x y ==> rel (f x) (f y)) ==> !x y. RTC R x y ==> RTC rel (f x) (f y)
Proof
  rpt gen_tac >> strip_tac >> ho_match_mp_tac relationTheory.RTC_INDUCT >>
  simp[] >> metis_tac[relationTheory.RTC_RULES]
QED

Theorem dse_rtc_list_rel[local]:
  !R. (!x. R x x) ==> !xs ys. LIST_REL (RTC R) xs ys ==> RTC (LIST_REL R) xs ys
Proof
  gen_tac >> strip_tac >> ho_match_mp_tac LIST_REL_ind >> simp[] >> rpt strip_tac >>
  irule relationTheory.RTC_TRANS >> qexists_tac `h2::xs` >> conj_tac
  >- (mp_tac (ISPECL [``R:'a -> 'a -> bool``, ``LIST_REL (R:'a -> 'a -> bool)``, ``\x:'a. x::xs``] dse_rtc_lift) >>
      simp[LIST_REL_refl] >> metis_tac[]) >>
  mp_tac (ISPECL [``LIST_REL (R:'a -> 'a -> bool)``, ``LIST_REL (R:'a -> 'a -> bool)``, ``\xs:'a list. h2::xs``] dse_rtc_lift) >>
  simp[] >> metis_tac[]
QED

Theorem dse_list_round_names[local]:
  ^(bnorm ``!xs ys. LIST_REL (^round_rel_tm) xs ys ==>
    MAP (\f. f.fn_name) ys = MAP (\f. f.fn_name) xs``)
Proof
  ho_match_mp_tac LIST_REL_ind >> simp[dse_single_pass_def, function_map_transform_def] >>
  rpt strip_tac >> simp[]
QED

Theorem dse_list_round_selection[local]:
  ^(bnorm ``!xs ys. LIST_REL (^round_rel_tm) xs ys ==>
    ALL_DISTINCT (MAP (\f. f.fn_name) xs) ==>
    ?sel. ys = MAP (\f. dse_single_pass (sel f) sp f) xs /\
       !f. MEM f xs ==> (^dse_fn_selected) sp f (sel f)``)
Proof
  ho_match_mp_tac LIST_REL_ind >> simp[MEM_MAP] >> rpt gen_tac >> strip_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `\f. if f.fn_name = fn.fn_name then ids else sel f` >>
  simp[] >> conj_tac
  >- (irule MAP_CONG >> simp[] >> rpt strip_tac >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem dse_list_round_path[local]:
  ^(bnorm ``!xs ys. RTC (LIST_REL (^round_rel_tm)) xs ys ==>
    ALL_DISTINCT (MAP (\f. f.fn_name) xs) ==>
    ?n Fs sels. 0 < n /\ Fs 0 = xs /\ Fs n = ys /\
      !k. k < n ==>
        Fs (SUC k) = MAP (\f. dse_single_pass (sels k f) sp f) (Fs k) /\
        !f. MEM f (Fs k) ==> (^dse_fn_selected) sp f (sels k f)``)
Proof
  ho_match_mp_tac relationTheory.RTC_INDUCT >> conj_tac
  >- (rpt strip_tac >> qexistsl_tac [`1`, `\k. xs`, `\k f. {}`] >> simp[dse_empty_round, MAP_ID]) >>
  rpt strip_tac >> drule_then assume_tac dse_list_round_names >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) xs')` by simp[] >>
  qpat_x_assum `ALL_DISTINCT _ ==> _` (drule_then strip_assume_tac) >>
  drule_all dse_list_round_selection >> strip_tac >>
  qexistsl_tac [`SUC n`, `\k. if k = 0 then xs else Fs (PRE k)`,
                `\k. if k = 0 then sel else sels (PRE k)`] >>
  simp[] >> gen_tac >> Cases_on `k`
  >- (simp[] >> rpt strip_tac >> rename1 `idx < LENGTH bb.bb_instructions` >>
      qpat_assum `!f. MEM f xs ==> _`
        (drule_then (qspecl_then [`bb`, `idx`, `EL idx bb.bb_instructions`] mp_tac)) >>
      simp[]) >>
  simp[] >> strip_tac >>
  rename1 `sels j` >>
  qpat_assum `!k. k < n ==> _`
    (qspec_then `j` (fn th => qpat_assum `j < n` (strip_assume_tac o MATCH_MP th))) >>
  simp[] >> rpt strip_tac >> rename1 `idx < LENGTH bb.bb_instructions` >>
  qpat_assum `!f. MEM f (Fs j) ==> _`
    (drule_then (qspecl_then [`bb`, `idx`, `EL idx bb.bb_instructions`] mp_tac)) >>
  simp[]
QED

(* The reference pass at storage or transient storage as rounds of single
   passes, each selection meeting the round condition on its input; an
   empty round (no selection) keeps 0 < n. *)
Theorem dse_stage_rounds:
  ^(bnorm ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    ctx_pass_stage rpolicy (CFP_DeadStoreElimination sp) view C C' /\
    o1_ctx_shape_at ShapeO2 C /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) ==>
    ?n Cs sels. 0 < n /\ Cs 0 = C /\ Cs n = C' /\
      !k. k < n ==>
        Cs (SUC k) = Cs k with ctx_functions :=
          MAP (\fn. dse_single_pass (sels k fn) sp fn) (Cs k).ctx_functions /\
        (^dse_round_selection_g) sp (Cs k) (sels k)``)
Proof
  strip_tac >>
  `C'.ctx_functions = MAP (dse_ref_function_space sp) C.ctx_functions /\
   C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved` by
    (fs[ctx_pass_stage_def] >>
     qpat_x_assum `LIST_REL _ _ _` mp_tac >>
     simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_dead_store,
          venomPassScheduleTheory.configured_fn_pass_wf_def, venomPassDispatcherTheory.fn_pass_output_def] >>
     simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
    fs[o1_ctx_shape_at_def, venomWfTheory.ctx_wf_def, venomWfTheory.ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  SUBGOAL_THEN (bnorm ``LIST_REL (RTC (^round_rel_tm)) C.ctx_functions C'.ctx_functions``) ASSUME_TAC
  >- (simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >> rpt strip_tac >>
      rename1 `idx < LENGTH C.ctx_functions` >>
      `MEM (EL idx C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
      simp[EL_MAP] >> mp_tac (Q.INST [`fn` |-> `EL idx C.ctx_functions`] dse_ref_function_space_rounds) >>
      impl_tac >- (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
      simp[]) >>
  mp_tac (ISPEC round_rel_tm dse_rtc_list_rel) >> impl_tac >- (BETA_TAC >> ACCEPT_TAC dse_fn_round_refl) >>
  disch_then (qspecl_then [`C.ctx_functions`, `C'.ctx_functions`] mp_tac) >> simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`C.ctx_functions`, `C'.ctx_functions`] dse_list_round_path) >> simp[] >> strip_tac >>
  qexistsl_tac [`n`, `\k. C with ctx_functions := Fs k`, `sels`] >> simp[] >>
  conj_tac >- simp[venom_context_component_equality] >>
  rpt strip_tac >> qpat_assum `!k. k < n ==> _` (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]
QED

fun rows_at X =
  ``o1_ctx_shape_at ShapeO2 ^X /\ EVERY wf_ssa (^X).ctx_functions /\
    (!fn i. MEM fn (^X).ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn (^X).ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    src_inv_of F o2_ptr_ok D ^X vs /\ ptr_run_ok F lo ^X vs``

fun results_to X =
  ``ctx_sim_fuel I D C ^X vs vs /\ ctx_abort_rq D C ^X vs vs /\
    (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
       ?t. run_context fuel ^X vs = Abort Revert_abort t /\
           t.vs_returndata = s.vs_returndata)``

val Cs_v = mk_var ("Cs", ``:num -> venom_context``)
val ids_v = Lib.first (fn v => fst (dest_var v) = "ids") (free_vars (concl dse_key_round))
val sels_v = mk_var ("sels", ``:num`` --> type_of ids_v)
val k_v = ``k:num``
val Cs_k = mk_comb (Cs_v, k_v)
val Cs_sk = mk_comb (Cs_v, ``SUC k``)

(* Positions 30 and 31, with the payload and abort-request lines the O2
   contract carries.  o2_stale_run_ok, a memory-pass row, is neither read
   nor carried here. *)
Theorem dse_store_stage_run:
  ^(bnorm ``MEM sp [AddrSp_Storage; AddrSp_Transient] /\
    ctx_pass_stage rpolicy (CFP_DeadStoreElimination sp) view C C' /\
    o1_run_state_ok vs /\ dead_wf D /\ ^(rows_at ``C:venom_context``) ==>
    ^(results_to ``C':venom_context``) /\ ^(rows_at ``C':venom_context``)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac dse_stage_rounds >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `!k. k <= n ==> ^(rows_at Cs_k) /\ (0 < k ==> ^(results_to Cs_k))` by
    (Induct
     >- (strip_tac >> qpat_assum `Cs 0 = C` SUBST1_TAC >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
     disch_tac >>
     qpat_x_assum `k <= n ==> _` mp_tac >> impl_tac >- decide_tac >> strip_tac >>
     qpat_assum `!k. k < n ==> _` (qspec_then `k` mp_tac) >> impl_tac >- decide_tac >>
     strip_tac >>
     mp_tac (INST [``C:venom_context`` |-> Cs_k] o2_ptr_ok_key_untracked) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     mp_tac (INST [``C:venom_context`` |-> Cs_k, ``C':venom_context`` |-> Cs_sk,
                   ids_v |-> mk_comb (sels_v, k_v)] dse_key_round) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     conj_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         qpat_x_assum `!lo. ptr_run_ok F lo (Cs k) vs ==> _` irule >> first_assum ACCEPT_TAC) >>
     strip_tac >> Cases_on `k = 0`
     >- (qpat_x_assum `k = 0` SUBST_ALL_TAC >> qpat_x_assum `Cs 0 = C` SUBST_ALL_TAC >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `0 < k` by decide_tac >>
     qpat_x_assum `0 < k ==> _` (fn th => qpat_assum `0 < k` (strip_assume_tac o MATCH_MP th)) >>
     rpt conj_tac
     >- (qpat_assum `ctx_sim_fuel I D C (Cs k) vs vs` (fn t1 =>
           qpat_assum `ctx_sim_fuel I D (Cs k) _ vs vs` (fn t2 =>
           qpat_assum `dead_wf D` (fn t0 =>
             mp_tac (MATCH_MP ctx_sim_fuel_trans (LIST_CONJ [t0, t1, t2]))))) >>
         simp_tac bool_ss [combinTheory.I_o_ID])
     >- (qpat_assum `ctx_abort_rq D C (Cs k) vs vs` (fn t1 =>
           qpat_assum `ctx_abort_rq D (Cs k) _ vs vs` (fn t2 =>
           qpat_assum `dead_wf D` (fn t0 =>
             ACCEPT_TAC (MATCH_MP ctx_abort_rq_trans (LIST_CONJ [t0, t1, t2])))))) >>
     metis_tac[]) >>
  qpat_x_assum `!k. k <= n ==> _` (qspec_then `n` mp_tac) >>
  qpat_x_assum `Cs n = C'` SUBST1_TAC >>
  disch_then (fn th => strip_assume_tac (MP th (SPEC ``n:num`` LESS_EQ_REFL))) >>
  qpat_x_assum `0 < n ==> _` (fn th => qpat_assum `0 < n` (strip_assume_tac o MATCH_MP th)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* ===== 7. The old pass's region lemmas and the except-to-plain step ===== *)

(* A free variable the parser would read as a constant was meant as that
   constant; as a variable it would range over everything. *)
local
  fun constant_named v =
    is_const (Parse.Term [QUOTE (fst (dest_var v))]) handle HOL_ERR _ => false
  fun check th =
    case List.filter constant_named (free_vars (concl th)) of
      [] => ()
    | vs => raise Fail ("free variables the parser reads as constants: " ^
                        String.concatWith ", " (map (fst o dest_var) vs))
in
  val _ = List.app check
    [dse_round_skeleton, dse_round_context_lift,
     dse_key_frame, dse_key_step, dse_key_stop, dse_key_invoke, dse_key_entry,
     dse_key_terminal_dead, dse_key_run, dse_key_results,
     dse_single_pass_context_shape, dse_single_pass_ptr_code,
     dse_single_pass_ptr_context, dse_single_pass_static_row,
     dse_single_pass_raw_mem, dse_single_pass_ptr_state_sp, dse_single_pass_taint_sp,
     dse_single_pass_label_operands, dse_key_reach, dse_key_boundary,
     dse_key_raw_mem_point, dse_key_rows, dse_key_round, o2_ptr_ok_key_untracked,
     dse_stage_rounds, dse_store_stage_run, dse_suffix_dead_except_key]
end
