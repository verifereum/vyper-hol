(* Scratch, statement only: MakeSSA's parameter reorder as its own instance of
   the history bundle, from the pre-sort context C0 to ordered_ctx C0.  The
   obligations are hist_thread_walk's own antecedent, instantiated.  The
   Theorem is admitted. *)
Theory o2MssaOrderHistHeaderScratch
Ancestors
  o2RunStagesScratch o1ContractMakeSsaPresortDefs paramLayout o2UnitShapeDefs
  makeSsaOrderCtx makeSsaOrderCuts makeSsaOrderFrame decodeAbortDefs
  frameExecutionHistory o2DseStale ptrDiscipline decodeStopReach
  o1MakeSsaOrderPtr o1ContractMakeSsaPresort o2MssaHistHeadersScratch
  makeSsaOrderDecodeStop makeSsaOrder venomExecProofs o2PtrRunDriver
  contextCodegenRel venomWf venomInst venomState list
  makeSsaOrderControl makeSsaOrderExec makeSsaSortedBoundary makeSsaOrderBasic
  frameCfgBoundary dftPacketShapeFacts o2PassContract frameHistoryDefinitions
  unitShapeDefs venomInstIdsProps sorting
  o2DsePair[qualified,ignore_grammar]

Theorem make_ssa_order_wf_function:
  wf_function fn ==> wf_function (ordered_fn fn)
Proof
  simp[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       make_ssa_order_block_label, fn_has_entry_def, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> conj_tac >- metis_tac[make_ssa_order_block_well_formed] >>
  conj_tac
  >- (fs[fn_succs_closed_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
         make_ssa_order_block_label, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> rename1 `MEM succ (bb_succs (make_ssa_order_block bb))` >>
      `bb_well_formed bb` by metis_tac[] >>
      `bb_succs (make_ssa_order_block bb) = bb_succs bb` by
        metis_tac[bb_well_formed_def, bb_succs_make_ssa_order_block] >>
      metis_tac[]) >>
  fs[fn_inst_ids_distinct_def, GSYM fn_insts_blocks_map_id] >>
  mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] make_ssa_order_insts_perm) >>
  metis_tac[PERM_MAP, ALL_DISTINCT_PERM]
QED

val (hist_obligations, _) = dest_imp (concl hist_thread_walk);

fun hist_inst pairs =
  let
    val fvs = free_vars hist_obligations
    fun bind (n, r) =
      case List.filter (fn v => fst (dest_var v) = n) fvs of
        [v] => v |-> Term.inst (match_type (type_of r) (type_of v)) r
      | _ => raise mk_HOL_ERR "o2MssaOrderHistHeaderScratch" "hist_inst" n
  in
    rhs (concl (QCONV (DEPTH_CONV BETA_CONV)
      (subst (map bind pairs) hist_obligations)))
  end;

val no_stop = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

(* The earlier-stop arm of the other bundles, by name. *)
val prior_stop = ``\stk PG G tn fn j t hs (h:(instruction # venom_state) list).
  ?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))``;

(* ps: the parameters the target has run and the source has not. *)
val order_pair_B = ``\stk PG G tn fn (i:instruction) s
    stk' PG' G' tn' fn' (j:instruction) t.
  PG' = PG /\ MEM fn C0.ctx_functions /\ fn' = ordered_fn fn /\
  (?ps. make_ssa_order_cut fn s t ps /\
        G' = make_ssa_param_provenance ps PG G /\
        tn' = make_ssa_param_taint ps tn) /\
  LIST_REL (make_ssa_order_suspended C0) stk stk'``;

(* The pair with histories: equal stale sets in the frame and at every saved
   caller, empty while the two orders differ. *)
val order_pair_P = ``\stk PG G tn fn (i:instruction) s hs h
    stk' PG' G' tn' fn' (j:instruction) t hs' h'.
  (PG' = PG /\ MEM fn C0.ctx_functions /\ fn' = ordered_fn fn) /\
  (?ps. make_ssa_order_cut fn s t ps /\
        G' = make_ssa_param_provenance ps PG G /\
        tn' = make_ssa_param_taint ps tn /\
        (ps <> [] \/ is_param_opcode j.inst_opcode ==>
         dse_stale_vars fn PG h = {})) /\
  dse_stale_vars fn' PG' h' = dse_stale_vars fn PG h /\
  LIST_REL (\(f,h0) (f',h0').
      make_ssa_order_suspended C0 f f' /\
      dse_stale_vars f'.cf_fn f'.cf_params h0' =
      dse_stale_vars f.cf_fn f.cf_params h0)
    (ZIP (stk,hs)) (ZIP (stk',hs'))``;

val order_steps = hist_inst
  [("C", ``C0:venom_context``), ("C'", ``ordered_ctx C0``),
   ("vs'", ``vs:venom_state``), ("Qsrc", no_stop), ("Qtgt", no_stop),
   ("B", order_pair_B),
   ("X", ``\G tn fn (j:instruction) (t:venom_state). F``),
   ("Ex", prior_stop), ("P", order_pair_P)];

Theorem decode_stop_in_abort_prefix[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_stop G tn fn s ==> in_decode_abort_prefix fn s
Proof
  simp[in_decode_abort_prefix_def] >> metis_tac[decode_stop_at_block]
QED

Theorem make_ssa_order_replay_param_prefix_history[local]:
  (!G tn fn i s. active_inst fn i s /\ is_param_opcode i.inst_opcode ==> Q G tn fn i s) ==>
  !ps s G tn i h.
    ALL_DISTINCT (fn_labels fn) /\
    frame_history vs C stk PG G tn fn i s hs h /\
    frame_reachable_while F Q vs C stk PG G tn fn i s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP s.vs_inst_idx bb.bb_instructions = ps ++ j::tail /\
    make_ssa_params_ready ps s /\
    (ps <> [] ==> dse_stale_vars fn PG h = {}) ==>
    frame_reachable_while F Q vs C stk PG (make_ssa_param_provenance ps PG G)
      (make_ssa_param_taint ps tn) fn j
      (make_ssa_param_updates (make_ssa_param_reads ps s) s with
        vs_inst_idx := s.vs_inst_idx + LENGTH ps) /\
    ?extra. frame_history vs C stk PG (make_ssa_param_provenance ps PG G)
      (make_ssa_param_taint ps tn) fn j
      (make_ssa_param_updates (make_ssa_param_reads ps s) s with
        vs_inst_idx := s.vs_inst_idx + LENGTH ps) hs (h ++ extra) /\
      dse_stale_vars fn PG (h ++ extra) = dse_stale_vars fn PG h
Proof
  strip_tac >> Induct >- (
    simp[make_ssa_params_ready_def] >> rpt strip_tac >>
    `i = j` suffices_by (strip_tac >> gvs[] >> qexists_tac `[]` >> simp[]) >>
    `active_inst fn j s` by metis_tac[make_ssa_order_drop_active] >>
    metis_tac[frameHistoryDefinitionsTheory.frame_history_active, dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11]) >>
  rpt gen_tac >> simp[make_ssa_params_ready_def] >> strip_tac >>
  rename1 `is_param_opcode p.inst_opcode` >>
  `i = p` by
    (imp_res_tac make_ssa_order_drop_active >>
     metis_tac[frameHistoryDefinitionsTheory.frame_history_active, dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11]) >>
  qpat_x_assum `i = p` SUBST_ALL_TAC >>
  `?idx out. p.inst_operands = [Lit idx] /\ p.inst_outputs = [out]` by
    metis_tac[make_ssa_order_param_shape] >>
  qabbrev_tac `st = update_var out
    (if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
     else EL (w2n idx) s.vs_params) s` >>
  `step_inst 0 C p s = OK st` by simp[makeSsaOrderExecTheory.make_ssa_order_param_ok, Abbr `st`] >>
  `~is_terminator p.inst_opcode /\ p.inst_opcode <> INVOKE` by
    gvs[is_param_opcode_iff, is_terminator_def] >>
  `DROP (SUC s.vs_inst_idx) bb.bb_instructions = ps ++ j::tail` by
    (drule make_ssa_order_drop_suc >> simp[]) >>
  `ps ++ j::tail <> []` by simp[] >>
  Cases_on `ps ++ j::tail` >> gvs[] >>
  rename1 `DROP (SUC s.vs_inst_idx) bb.bb_instructions = i'::is` >>
  rename1 `frame_history vs C stk PG G tn fn p s hs hist0` >>
  qabbrev_tac `t = st with vs_inst_idx := SUC s.vs_inst_idx` >>
  `active_inst fn i' t` by
    (irule make_ssa_order_drop_active >> simp[Abbr `t`, Abbr `st`, update_var_def] >>
     metis_tac[]) >>
  `frame_reachable_while F Q vs C stk PG (step_prov PG G p st) (step_taint p s st tn) fn i' t` by
    (simp[Abbr `t`] >>
     irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_while_next)) >>
     simp[] >> metis_tac[frameHistoryDefinitionsTheory.frame_history_active]) >>
  `frame_history vs C stk PG (step_prov PG G p st) (step_taint p s st tn) fn i' t hs (hist0 ++ [(i',t)])` by
    (simp[Abbr`t`] >> irule frame_history_next >> metis_tac[frameHistoryDefinitionsTheory.frame_history_active]) >>
  `dse_stale_vars fn PG (hist0 ++ [(i',t)]) = {}` by
    (qpat_assum `frame_history vs C stk PG G tn fn p s hs hist0`
      (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >>
     fs[dse_stale_step_def,is_param_opcode_iff]) >>
  `make_ssa_params_ready ps t` by simp[make_ssa_params_ready_def, Abbr `t`, Abbr `st`, update_var_def] >>
  `step_prov PG G p st = step_prov PG G p ARB` by
    (drule_all make_ssa_order_param_ghost >> simp[]) >>
  `make_ssa_param_reads ps t = make_ssa_param_reads ps s` by
    simp[Abbr `t`, Abbr `st`, update_var_def] >>
  `make_ssa_param_updates (make_ssa_param_reads ps t) t =
    make_ssa_param_updates (make_ssa_param_reads ps s) st with
      vs_inst_idx := SUC s.vs_inst_idx` by
    (asm_rewrite_tac[] >> qunabbrev_tac `t` >>
     simp[make_ssa_order_param_updates_index]) >>
  first_x_assum (qspecl_then [`t`, `step_prov PG G p st`, `step_taint p s st tn`, `i'`, `hist0 ++ [(i',t)]`] mp_tac) >>
  `step_taint p s st tn = tn with t_var := tn.t_var |+ (out,{})` by
    (drule_all make_ssa_order_param_ghost >> simp[Abbr `st`]) >>
  asm_simp_tac (srw_ss()) [] >>
  simp[Abbr `t`, venom_state_accfupds, Abbr `st`, update_var_def,
       arithmeticTheory.ADD_CLAUSES] >> strip_tac >> simp[] >>
  qexists_tac `[(i',update_var out (if p.inst_opcode = RETPC_PARAM then s.vs_return_pc_token
                    else EL (w2n idx) s.vs_params) s with vs_inst_idx := SUC s.vs_inst_idx)] ++ extra` >>
  fs[update_var_def,venom_state_accfupds]
QED

Theorem make_ssa_order_cut_align_history[local]:
  (!G tn fn i s. active_inst fn i s /\ is_param_opcode i.inst_opcode ==> Q G tn fn i s) /\
  wf_function fn /\ wf_ssa fn /\
  frame_history vs C stk PG G tn fn j s hs h /\
  frame_reachable_while F Q vs C stk PG G tn fn j s /\
  active_inst (ordered_fn fn) i t /\ ~is_param_opcode i.inst_opcode /\
  make_ssa_order_cut fn s t ps /\
  (ps <> [] ==> dse_stale_vars fn PG h = {}) ==>
  ?u G0 tn0 rest extra.
    frame_history vs C stk PG G0 tn0 fn i u hs (h ++ extra) /\
    frame_reachable_while F Q vs C stk PG G0 tn0 fn i u /\
    make_ssa_order_cut fn u t rest /\
    make_ssa_param_provenance ps PG G = make_ssa_param_provenance rest PG G0 /\
    make_ssa_param_taint ps tn = make_ssa_param_taint rest tn0 /\
    (!p x. MEM p rest /\ MEM x p.inst_outputs ==>
      ~MEM (Var x) i.inst_operands /\ ~MEM x i.inst_outputs) /\
    dse_stale_vars fn PG (h ++ extra) = dse_stale_vars fn PG h /\
    (rest <> [] ==> dse_stale_vars fn PG (h ++ extra) = {})
Proof
  rpt strip_tac >>
  drule make_ssa_order_cut_control >> strip_tac >>
  qpat_x_assum `make_ssa_order_cut fn s t ps`
    (strip_assume_tac o REWRITE_RULE [make_ssa_order_cut_def]) >>
  `lookup_block t.vs_current_bb (ordered_fn fn).fn_blocks = SOME (make_ssa_order_block bb)` by
    simp[lookup_function_map, passSimulationPropsTheory.lookup_block_map, makeSsaOrderTheory.make_ssa_order_block_label] >>
  `ALL_DISTINCT (fn_labels (ordered_fn fn)) /\ ALL_DISTINCT (fn_labels fn)` by
    fs[wf_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       makeSsaOrderTheory.make_ssa_order_block_label] >>
  drule_all make_ssa_order_active_drop >> strip_tac >> fs[] >>
  drule_all make_ssa_order_tail_ordinary >> strip_tac >>
  `make_ssa_params_ready prefix s /\ make_ssa_params_ready (order_params tail) s` by
    fs[make_ssa_params_ready_def, EVERY_APPEND] >>
  `prefix <> [] ==> dse_stale_vars fn PG h = {}` by fs[] >>
  qpat_assum `!G tn fn i s. active_inst fn i s /\ is_param_opcode i.inst_opcode ==> Q G tn fn i s`
    (mp_tac o Q.SPECL [`prefix`,`s`,`G`,`tn`,`j`,`h`] o MP (Q.INST [`C` |-> `C`, `j` |-> `i`]
      make_ssa_order_replay_param_prefix_history)) >>
  impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `u = make_ssa_param_updates (make_ssa_param_reads prefix s) s with
                    vs_inst_idx := s.vs_inst_idx + LENGTH prefix` >>
  `u.vs_params = s.vs_params /\ u.vs_return_pc_token = s.vs_return_pc_token /\
    u.vs_current_bb = s.vs_current_bb` by
    (simp[Abbr `u`, makeSsaCurrentRuntimeTheory.current_runtime_fold_frame] >>
     mp_tac (Q.SPECL [`make_ssa_param_reads prefix s`, `s`] makeSsaCurrentRuntimeTheory.current_runtime_fold_frame) >>
     simp[stateFrameTheory.execution_frame_def, venom_state_component_equality]) >>
  `DROP u.vs_inst_idx bb.bb_instructions = i::tail` by
    (simp[Abbr `u`] >>
     qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _`
       (mp_tac o Q.AP_TERM `DROP (LENGTH prefix)`) >>
     `LENGTH prefix - (LENGTH prefix + 1) = 0` by decide_tac >>
     simp[rich_listTheory.DROP_DROP_T, DROP_APPEND, arithmeticTheory.ADD_COMM]) >>
  qpat_x_assum `ps = prefix ++ order_params tail` SUBST_ALL_TAC >>
  qexistsl_tac [`u`, `make_ssa_param_provenance prefix PG G`,
    `make_ssa_param_taint prefix tn`, `order_params tail`,`extra`] >>
  simp[make_ssa_order_cut_def, rich_listTheory.FOLDL_APPEND] >> rpt conj_tac
  >- fs[make_ssa_params_ready_def]
  >- (simp[Abbr `u`, make_ssa_order_param_updates_index, MAP_APPEND, rich_listTheory.FOLDL_APPEND] >>
      qpat_x_assum `t = make_ssa_param_updates (make_ssa_param_reads _ s) s with
                      vs_inst_idx := t.vs_inst_idx` mp_tac >>
      simp[MAP_APPEND, rich_listTheory.FOLDL_APPEND])
  >- fs[EVERY_APPEND]
  >- fs[EVERY_APPEND]
  >- fs[make_ssa_order_tail_def]
  >- (rpt gen_tac >> strip_tac >>
  irule make_ssa_order_pending_disjoint >>
  conj_tac >- (`i.inst_opcode <> PHI` by fs[EVERY_APPEND] >>
      `!opc. opc <> PHI /\ ~is_param_opcode opc ==> ~is_pseudo opc` by
        (Cases >> simp[is_pseudo_def,is_param_opcode_iff]) >> metis_tac[]) >>
  qexistsl_tac [`bb`, `fn`, `p`,
    `TAKE s.vs_inst_idx bb.bb_instructions ++ prefix`, `tail`] >>
  fs[MEM_FILTER] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  conj_tac >- (
    qpat_assum `DROP s.vs_inst_idx bb.bb_instructions = _` (fn th =>
      qspecl_then [`s.vs_inst_idx`, `bb.bb_instructions`]
        (mp_tac o REWRITE_RULE [th] o SYM) TAKE_DROP) >>
    simp_tac pure_ss [APPEND_ASSOC, APPEND] >> DISCH_THEN ACCEPT_TAC) >>
  simp[]) >> fs[]
QED

Theorem make_ssa_order_cut_no_pending_after_barrier[local]:
  wf_function fn /\ param_layout_ok fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  (i.inst_opcode = INVOKE \/ i.inst_opcode = DALLOCA) ==>
  ps = []
Proof
  strip_tac >>
  fs[make_ssa_order_cut_def] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all make_ssa_order_active_drop >> strip_tac >>
  rename1 `DROP s.vs_inst_idx bb.bb_instructions = i::tail` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  qabbrev_tac `pre = TAKE s.vs_inst_idx bb.bb_instructions` >>
  `bb.bb_instructions = pre ++ i::tail` by metis_tac[TAKE_DROP,Abbr`pre`] >>
  `no_param_insts (i::tail)` by
    (Cases_on `fn.fn_blocks` >> fs[param_layout_ok_def] >>
     rename1 `fn.fn_blocks = entry::others`
     >- (gvs[] >> qpat_x_assum `no_param_insts (dropWhile _ _)` mp_tac >>
         Cases_on `EVERY (\j. j.inst_opcode <> INVOKE /\ j.inst_opcode <> DALLOCA) pre`
         >- (PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
             asm_simp_tac std_ss [dropWhile_APPEND_EVERY,dropWhile_def] >> simp[]) >>
         `EXISTS ($~ o (\j. j.inst_opcode <> INVOKE /\ j.inst_opcode <> DALLOCA)) pre` by
           (qpat_x_assum `~EVERY _ pre` mp_tac >>
            simp[EVERY_MEM,EXISTS_MEM,combinTheory.o_DEF]) >>
         PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
         asm_simp_tac std_ss [dropWhile_APPEND_EXISTS,callLayoutDefsTheory.no_param_insts_def,EVERY_APPEND] >> simp[]) >>
     `no_param_insts bb.bb_instructions` by
       (qpat_x_assum `EVERY _ others` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        disch_then (qspec_then `bb` mp_tac) >> simp[]) >>
     qpat_assum `bb.bb_instructions = _` (fn th => fs[th,callLayoutDefsTheory.no_param_insts_def,EVERY_APPEND])) >>
  fs[make_ssa_order_tail_def,callLayoutDefsTheory.no_param_insts_def,FILTER_EQ_NIL,EVERY_MEM] >>
  `order_params tail = []` by simp[FILTER_EQ_NIL,EVERY_MEM] >> gvs[]
QED

Theorem make_ssa_order_stale_phis_block[local]:
  bb_well_formed bb ==>
  dse_stale_phis prev stale (make_ssa_order_block bb).bb_instructions =
  dse_stale_phis prev stale bb.bb_instructions
Proof
  strip_tac >> drule make_ssa_order_block_parts >> strip_tac >>
  qabbrev_tac `sorted = FILTER (\i. is_param_opcode i.inst_opcode) rest ++
                         FILTER (\i. ~is_param_opcode i.inst_opcode) rest` >>
  `EVERY (\i. i.inst_opcode <> PHI) sorted` by
    (simp[Abbr `sorted`, EVERY_APPEND, EVERY_MEM, MEM_FILTER] >>
     qpat_x_assum `EVERY _ rest` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> metis_tac[]) >>
  qpat_assum `(make_ssa_order_block bb).bb_instructions = _` SUBST1_TAC >>
  qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
  qsuff_tac `!prefix. dse_stale_phis prev stale (prefix ++ sorted) =
                     dse_stale_phis prev stale (prefix ++ rest)`
  >- (disch_then (qspec_then `phis` mp_tac) >> simp[Abbr `sorted`, APPEND_ASSOC]) >>
  Induct
  >- (Cases_on `sorted` >> Cases_on `rest` >> fs[dse_stale_phis_def]) >>
  simp[dse_stale_phis_def]
QED

Theorem make_ssa_order_block_no_param[local]:
  o1_ctx_shape_at ShapeO2 C /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  MEM fn C0.ctx_functions /\ param_layout_ok fn /\
  frame_history vs C0 stk PG G tn fn i s hs h /\
  is_terminator i.inst_opcode /\ step_inst fuel C0 i s = OK v /\
  ~v.vs_halted /\ enters_block fn v z /\ active_inst (ordered_fn fn) j z ==>
  ~is_param_opcode j.inst_opcode
Proof
  strip_tac >> drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `make_ssa_presort_run source fn` >>
  `o1_fn_shape_at ShapeO2 C source` by metis_tac[dft_packet_shape_member_fn] >>
  `wf_function source /\ first_block_no_preds source` by fs[o1_fn_shape_at_def] >>
  `wf_function fn /\ first_block_no_preds (ordered_fn fn)` by
    (qpat_x_assum `make_ssa_presort_run source fn` mp_tac >>
     simp[make_ssa_presort_run_def] >> strip_tac >>
     metis_tac[make_ssa_sorted_first_block_no_preds]) >>
  `active_inst fn i s` by metis_tac[frame_history_active] >>
  drule_all active_terminator_cfg_transition >> strip_tac >>
  qpat_x_assum `fn_cfg_edge fn _ _` mp_tac >> simp[fn_cfg_edge_def] >> strip_tac >>
  rename1 `MEM z.vs_current_bb (bb_succs frombb)` >>
  `MEM z.vs_current_bb (bb_succs (make_ssa_order_block frombb))` by
    metis_tac[bb_succs_make_ssa_order_block_mono] >>
  qpat_x_assum `active_inst (ordered_fn fn) j z` mp_tac >>
  simp[active_inst_def, MEM_MAP, PULL_EXISTS, make_ssa_order_block_label] >> rpt strip_tac >>
  rename1 `z.vs_inst_idx < LENGTH (make_ssa_order_block bb).bb_instructions` >>
  `MEM j bb.bb_instructions` by
    (drule EL_MEM >> strip_tac >>
     metis_tac[make_ssa_order_block_insts_perm, PERM_MEM_EQ]) >>
  Cases_on `fn.fn_blocks` >> fs[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::others` >>
  `z.vs_current_bb <> entry.bb_label` by
    (qpat_x_assum `first_block_no_preds _` mp_tac >>
     simp[first_block_no_preds_def, EVERY_MEM, MEM_MAP, PULL_EXISTS,
          make_ssa_order_block_label] >>
     metis_tac[]) >>
  `MEM bb others` by metis_tac[] >>
  qpat_x_assum `EVERY _ others` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `bb` mp_tac) >>
  simp[callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >> metis_tac[]
QED

(* The premises are make_ssa_presort_param_layout's: C0's layout, its
   well-formedness and its once-visited entry block come from them. *)
Theorem make_ssa_order_hist_thread_steps:
  o1_ctx_shape_at ShapeO2 C /\ EVERY param_layout_ok C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ^order_steps
Proof
  strip_tac >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  `EVERY param_layout_ok C0.ctx_functions` by metis_tac[make_ssa_presort_param_layout] >>
  `EVERY wf_function (ordered_ctx C0).ctx_functions` by
    (simp[EVERY_MEM,MEM_MAP,PULL_EXISTS] >> rpt strip_tac >>
     irule make_ssa_order_wf_function >> fs[EVERY_MEM]) >>
  rpt conj_tac
  >- (rpt strip_tac >> simp[pullback_at_def] >>
      drule make_ssa_order_frame_reachable_while >>
      disch_then (qspec_then `C0` mp_tac) >>
      impl_tac
      >- (simp[] >> conj_tac
          >- metis_tac[make_ssa_order_param_no_stop] >>
          metis_tac[make_ssa_order_decode_stop]) >>
      strip_tac >> metis_tac[])
  >- (rpt strip_tac >> simp[] >>
      `frame_reachable_while F ^no_stop vs (ordered_ctx C0) [] [] FEMPTY entry_taint fn inst s1` by
        (irule frame_reachable_while_entry >> metis_tac[]) >>
      simp[] >>
      `!f. (ordered_fn f).fn_name = f.fn_name` by simp[] >>
      gvs[lookup_function_map] >>
      rename1 `lookup_function name C0.ctx_functions = SOME f` >>
      `MEM f C0.ctx_functions` by metis_tac[lookup_function_MEM] >>
      `wf_function f` by fs[EVERY_MEM] >>
      drule_all make_ssa_order_cut_enter >> strip_tac >>
      rename1 `active_inst f k s1` >>
      `frame_history vs C0 [] [] FEMPTY entry_taint f k s1 [] [(k,s1)]` by
        (irule frame_history_entry >> simp[] >> metis_tac[]) >>
      `frame_reachable_while F ^no_stop vs C0 [] [] FEMPTY entry_taint f k s1` by
        (irule frame_reachable_while_entry >> simp[] >> metis_tac[]) >>
      simp[o2RunStagesScratchTheory.hist_thread_def] >>
      qexistsl_tac [`[]`,`FEMPTY`,`entry_taint`,`f`,`k`,`s1`,`[]`,`[(k,s1)]`] >>
      simp[dse_stale_vars_def,dse_stale_observe_def,pairTheory.ELIM_UNCURRY] >>
      qexists_tac `[]` >> simp[])
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      Cases_on `?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))`
      >- (pop_assum strip_assume_tac >> disj1_tac >> qexists_tac `k` >>
          `k < LENGTH h` by decide_tac >> simp[rich_listTheory.EL_APPEND1] >> decide_tac) >>
      Cases_on `decode_stop G tn fn s`
      >- (`?f. MEM f C0.ctx_functions /\ fn = ordered_fn f` by
            (fs[hist_thread_def] >> metis_tac[]) >>
          `ALL_DISTINCT (fn_labels fn)` by
            (fs[EVERY_MEM,wf_function_def,fn_labels_def,MAP_MAP_o,
                combinTheory.o_DEF,makeSsaOrderTheory.make_ssa_order_block_label]) >>
          `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
            metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
          `in_decode_abort_prefix fn s` by metis_tac[decode_stop_in_abort_prefix] >>
          `h <> [] /\ LAST h = (inst,s)` by metis_tac[frame_history_current_endpoint] >>
          `PRE (LENGTH h) < LENGTH h` by (Cases_on `h` >> fs[]) >>
          `EL (PRE (LENGTH h)) h = (inst,s)` by metis_tac[LAST_EL] >>
          disj1_tac >> qexists_tac `PRE (LENGTH h)` >>
          simp[rich_listTheory.EL_APPEND1] >> metis_tac[]) >>
      `frame_reachable_while F ^no_stop vs (ordered_ctx C0) stk PG
        (step_prov PG G inst s') (step_taint inst s s' tn) fn inst'
        (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
        (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
         metis_tac[]) >>
      gvs[hist_thread_def] >>
      `wf_function fn' /\ fn_inst_wf fn' /\ wf_ssa fn'` by fs[EVERY_MEM] >>
      Cases_on `is_param_opcode inst.inst_opcode`
      >- (`inst_wf inst` by metis_tac[make_ssa_order_active_wf] >>
          drule_all make_ssa_order_cut_param_step >> strip_tac >>
          `dse_stale_vars fn' PG h' = {}` by fs[] >>
          `dse_stale_vars (ordered_fn fn') PG
             (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)]) = {}` by
            (qpat_assum `frame_history vs (ordered_ctx C0) stk PG _ _ _ inst s hs h`
              (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >>
             fs[dse_stale_step_def,is_param_opcode_iff]) >>
          disj2_tac >>
          qexistsl_tac [`stk'`,`G'`,`tn'`,`fn'`,`i`,`s''`,`hs'`,`h'`] >>
          simp[] >> qexists_tac `ps ++ [inst]` >> simp[]) >>
      `!G tn f i s. active_inst f i s /\ is_param_opcode i.inst_opcode ==> ~decode_stop G tn f s` by
        metis_tac[make_ssa_order_param_no_stop] >>
      `ps <> [] ==> dse_stale_vars fn' PG h' = {}` by fs[] >>
      drule_all (BETA_RULE (Q.INST [`Q` |-> `^no_stop`] make_ssa_order_cut_align_history)) >>
      strip_tac >>
      `active_inst fn' inst u` by metis_tac[frameHistoryDefinitionsTheory.frame_history_active] >>
      `~decode_stop G0 tn0 fn' u` by metis_tac[make_ssa_order_decode_stop] >>
      drule_all make_ssa_order_cut_ordinary_step >>
      disch_then (qspecl_then [`tn0`,`PG`,`G0`,`C0`] strip_assume_tac) >>
      rename1 `step_inst fuel C0 inst u = OK u1` >>
      rename1 `active_inst fn' k (u1 with vs_inst_idx := SUC u.vs_inst_idx)` >>
      qabbrev_tac `u2 = u1 with vs_inst_idx := SUC u.vs_inst_idx` >>
      `frame_history vs C0 stk' PG (step_prov PG G0 inst u1) (step_taint inst u u1 tn0)
        fn' k u2 hs' ((h' ++ extra) ++ [(k,u2)])` by
        (simp[Abbr`u2`] >> irule frame_history_next >> metis_tac[]) >>
      `frame_reachable_while F ^no_stop vs C0 stk' PG (step_prov PG G0 inst u1)
         (step_taint inst u u1 tn0) fn' k u2` by
        (simp[Abbr`u2`] >> irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
         metis_tac[]) >>
      `param_layout_ok fn'` by fs[EVERY_MEM] >>
      `rest <> [] ==> inst.inst_opcode <> DALLOCA` by
        metis_tac[make_ssa_order_cut_no_pending_after_barrier] >>
      `dse_stale_vars fn' PG ((h' ++ extra) ++ [(k,u2)]) =
        dse_stale_step G0 (dse_stale_vars fn' PG h') inst u` by
        (qpat_assum `frame_history vs C0 stk' PG G0 tn0 fn' inst u hs' (h' ++ extra)`
          (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >> simp[]) >>
      `dse_stale_vars (ordered_fn fn') PG (h ++ [(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)]) =
        dse_stale_step (make_ssa_param_provenance rest PG G0) (dse_stale_vars fn' PG h') inst s` by
        (qpat_assum `frame_history vs (ordered_ctx C0) stk PG _ _ _ inst s hs h`
          (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >> simp[]) >>
      `dse_stale_step (make_ssa_param_provenance rest PG G0) (dse_stale_vars fn' PG h') inst s =
        dse_stale_step G0 (dse_stale_vars fn' PG h') inst u` by
        (Cases_on `rest = []`
         >- (`s = u with vs_inst_idx := s.vs_inst_idx` by fs[make_ssa_order_cut_def] >>
             pop_assum (once_rewrite_tac o single) >> simp[dse_stale_step_def]) >>
         `dse_stale_vars fn' PG h' = {} /\ inst.inst_opcode <> DALLOCA` by metis_tac[] >>
         simp[dse_stale_step_def] >> rpt (CASE_TAC >> simp[])) >>
      `?bb tail. lookup_block u.vs_current_bb fn'.fn_blocks = SOME bb /\
         DROP s.vs_inst_idx (make_ssa_order_block bb).bb_instructions = inst::tail` by
        metis_tac[make_ssa_order_cut_sorted_location] >>
      pop_assum strip_assume_tac >>
      `make_ssa_order_tail (DROP u.vs_inst_idx bb.bb_instructions) (inst::tail) rest` by
        fs[make_ssa_order_cut_def] >>
      `EVERY (\i. ~is_param_opcode i.inst_opcode) tail` by
        (drule_all make_ssa_order_tail_ordinary >> strip_tac >>
         fs[make_ssa_order_tail_def,EVERY_MEM,MEM_FILTER]) >>
      `s'.vs_current_bb = s.vs_current_bb` by
        metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
      `s.vs_current_bb = u.vs_current_bb` by metis_tac[make_ssa_order_cut_control] >>
      `lookup_block (s' with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb
        (ordered_fn fn').fn_blocks = SOME (make_ssa_order_block bb)` by
        simp[passSimulationPropsTheory.lookup_block_map,makeSsaOrderTheory.make_ssa_order_block_label] >>
      `ALL_DISTINCT (fn_labels (ordered_fn fn'))` by
        fs[wf_function_def,fn_labels_def,MAP_MAP_o,combinTheory.o_DEF,makeSsaOrderTheory.make_ssa_order_block_label] >>
      `?tail'. DROP (SUC s.vs_inst_idx) (make_ssa_order_block bb).bb_instructions = inst'::tail'` by
        (drule_all make_ssa_order_active_drop >> simp[]) >>
      pop_assum strip_assume_tac >>
      `~is_param_opcode inst'.inst_opcode` by
        (qpat_assum `DROP s.vs_inst_idx _ = inst::tail`
           (strip_assume_tac o MATCH_MP make_ssa_order_drop_suc) >> fs[]) >>
      `rest <> [] ==> dse_stale_vars fn' PG ((h' ++ extra) ++ [(k,u2)]) = {}` by
        (strip_tac >> fs[] >> simp[dse_stale_step_def] >> rpt (CASE_TAC >> simp[])) >>
      disj2_tac >>
      qexistsl_tac [`stk'`,`step_prov PG G0 inst u1`,`step_taint inst u u1 tn0`,
                    `fn'`,`k`,`u2`,`hs'`,`(h' ++ extra) ++ [(k,u2)]`] >>
      simp[] >> qexists_tac `rest` >> simp[] >>
      strip_tac >>
      `dse_stale_vars fn' PG ((h' ++ extra) ++ [(k,u2)]) = {}` by metis_tac[] >>
      metis_tac[])
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      Cases_on `?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))`
      >- (pop_assum strip_assume_tac >> disj1_tac >> qexists_tac `k` >>
          `k < LENGTH h` by decide_tac >> simp[rich_listTheory.EL_APPEND1] >> decide_tac) >>
      Cases_on `decode_stop G tn fn s`
      >- (`?f. MEM f C0.ctx_functions /\ fn = ordered_fn f` by (fs[hist_thread_def] >> metis_tac[]) >>
          `ALL_DISTINCT (fn_labels fn)` by
            fs[EVERY_MEM,wf_function_def,fn_labels_def,MAP_MAP_o,combinTheory.o_DEF,makeSsaOrderTheory.make_ssa_order_block_label] >>
          `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
            metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
          `in_decode_abort_prefix fn s` by metis_tac[decode_stop_in_abort_prefix] >>
          `h <> [] /\ LAST h = (inst,s)` by metis_tac[frame_history_current_endpoint] >>
          `PRE (LENGTH h) < LENGTH h` by (Cases_on `h` >> fs[]) >>
          `EL (PRE (LENGTH h)) h = (inst,s)` by metis_tac[LAST_EL] >>
          disj1_tac >> qexists_tac `PRE (LENGTH h)` >> simp[rich_listTheory.EL_APPEND1] >> metis_tac[]) >>
      `frame_reachable_while F ^no_stop vs (ordered_ctx C0) stk PG
         (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn inst' s1` by
        (irule (Q.SPEC `F` frame_reachable_while_block) >> simp[] >> metis_tac[]) >>
      gvs[hist_thread_def] >>
      `wf_function fn' /\ fn_inst_wf fn' /\ wf_ssa fn' /\ param_layout_ok fn'` by fs[EVERY_MEM] >>
      `~is_param_opcode inst.inst_opcode` by (simp[is_param_opcode_iff] >> rpt strip_tac >> gvs[is_terminator_def]) >>
      `!G tn f i s. active_inst f i s /\ is_param_opcode i.inst_opcode ==> ~decode_stop G tn f s` by
        metis_tac[make_ssa_order_param_no_stop] >>
      `ps <> [] ==> dse_stale_vars fn' PG h' = {}` by fs[] >>
      drule_all (BETA_RULE (Q.INST [`Q` |-> `^no_stop`] make_ssa_order_cut_align_history)) >> strip_tac >>
      `active_inst fn' inst u` by metis_tac[frameHistoryDefinitionsTheory.frame_history_active] >>
      `~decode_stop G0 tn0 fn' u` by metis_tac[make_ssa_order_decode_stop] >>
      drule_all make_ssa_order_block_step >> disch_then (qspecl_then [`tn0`,`G0`,`C0`] strip_assume_tac) >>
      rename1 `step_inst fuel C0 inst u = OK v` >> rename1 `active_inst fn' k s1` >>
      `frame_history vs C0 stk' PG (entry_prov fn' v G0) (entry_taint_vars fn' v tn0)
        fn' k s1 hs' ((h' ++ extra) ++ [(k,s1)])` by (irule frame_history_block >> metis_tac[]) >>
      `frame_reachable_while F ^no_stop vs C0 stk' PG (entry_prov fn' v G0) (entry_taint_vars fn' v tn0)
         fn' k s1` by (irule (Q.SPEC `F` frame_reachable_while_block) >> simp[] >> metis_tac[]) >>
      `~is_param_opcode inst'.inst_opcode` by metis_tac[make_ssa_order_block_no_param] >>
      `?bb. lookup_block s1.vs_current_bb fn'.fn_blocks = SOME bb /\ bb_well_formed bb` by
        (fs[make_ssa_order_cut_def,wf_function_def] >> metis_tac[lookup_block_MEM]) >>
      pop_assum strip_assume_tac >>
      `lookup_block s1.vs_current_bb (ordered_fn fn').fn_blocks = SOME (make_ssa_order_block bb)` by
        simp[passSimulationPropsTheory.lookup_block_map,makeSsaOrderTheory.make_ssa_order_block_label] >>
      `dse_stale_vars fn' PG ((h' ++ extra) ++ [(k,s1)]) =
         dse_stale_phis s1.vs_prev_bb (dse_stale_vars fn' PG h') bb.bb_instructions` by
        (qpat_assum `frame_history vs C0 stk' PG G0 tn0 fn' inst u hs' (h' ++ extra)`
          (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >> simp[]) >>
      `dse_stale_vars (ordered_fn fn') PG (h ++ [(inst',s1)]) =
         dse_stale_vars fn' PG ((h' ++ extra) ++ [(k,s1)])` by
        (qpat_assum `frame_history vs (ordered_ctx C0) stk PG _ _ _ inst s hs h`
          (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >>
         simp[make_ssa_order_stale_phis_block]) >>
      disj2_tac >> qexistsl_tac [`stk'`,`entry_prov fn' v G0`,`entry_taint_vars fn' v tn0`,
         `fn'`,`k`,`s1`,`hs'`,`(h' ++ extra) ++ [(k,s1)]`] >>
      fs[] >> qexists_tac `[]` >> simp[])
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_x_assum `(?k. SUC k < LENGTH h /\ in_decode_abort_prefix caller (SND (EL k h))) \/ _` strip_assume_tac
      >- metis_tac[o2DsePairTheory.dse_hist_prior_stop] >>
      `~decode_stop G tn caller s` by metis_tac[o2DsePairTheory.dse_hist_prior_stop] >>
      rename1 `call.inst_opcode = INVOKE` >> fs[] >>
      `frame_reachable_while F ^no_stop vs (ordered_ctx C0)
         (<|cf_fn := caller; cf_inst := call; cf_state := s; cf_params := PG;
            cf_prov := G; cf_tvar := tn.t_var |> :: stk) (MAP (op_prov G) ops)
         FEMPTY (tn with t_var := FEMPTY) callee inst s1` by
        (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[]) >>
      gvs[hist_thread_def] >>
      `!f. (ordered_fn f).fn_name = f.fn_name` by simp[] >>
      `?f. lookup_function nm C0.ctx_functions = SOME f /\ callee = ordered_fn f` by
        (qpat_x_assum `lookup_function nm _ = SOME callee` mp_tac >>
         simp[lookup_function_map] >> Cases_on `lookup_function nm C0.ctx_functions` >> simp[]) >>
      rename1 `lookup_function nm C0.ctx_functions = SOME calleeS` >>
      `MEM calleeS C0.ctx_functions` by metis_tac[lookup_function_MEM] >>
      `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ param_layout_ok fn /\ wf_function calleeS` by fs[EVERY_MEM] >>
      `~is_param_opcode call.inst_opcode` by simp[is_param_opcode_iff] >>
      `!G tn f i s. active_inst f i s /\ is_param_opcode i.inst_opcode ==> ~decode_stop G tn f s` by
        metis_tac[make_ssa_order_param_no_stop] >>
      `ps <> [] ==> dse_stale_vars fn PG h' = {}` by fs[] >>
      drule_all (BETA_RULE (Q.INST [`Q` |-> `^no_stop`] make_ssa_order_cut_align_history)) >> strip_tac >>
      `active_inst fn call u` by metis_tac[frameHistoryDefinitionsTheory.frame_history_active] >>
      `rest = []` by metis_tac[make_ssa_order_cut_no_pending_after_barrier] >>
      `~decode_stop G0 tn0 fn u` by metis_tac[make_ssa_order_decode_stop] >>
      `!p x. MEM p rest /\ MEM x p.inst_outputs ==> ~MEM (Var x) call.inst_operands` by metis_tac[] >>
      drule_all make_ssa_order_call_setup >>
      disch_then (qspecl_then [`calleeS`,`args`,`PG`,`G0`] strip_assume_tac) >>
      `enters_block (ordered_fn calleeS) cs s1 /\ active_inst (ordered_fn calleeS) inst s1` by metis_tac[] >>
      drule_all make_ssa_order_cut_enter >> strip_tac >>
      rename1 `active_inst calleeS k s1` >>
      qabbrev_tac `frm = <|cf_fn := fn; cf_inst := call; cf_state := u;
                          cf_params := PG; cf_prov := G0; cf_tvar := tn0.t_var|>` >>
      `frame_history vs C0 (frm::stk') (MAP (op_prov G0) ops) FEMPTY
         (tn0 with t_var := FEMPTY) calleeS k s1 ((h' ++ extra)::hs') [(k,s1)]` by
        (simp[Abbr`frm`] >> irule frame_history_call >> metis_tac[]) >>
      `frame_reachable_while F ^no_stop vs C0 (frm::stk') (MAP (op_prov G0) ops) FEMPTY
         (tn0 with t_var := FEMPTY) calleeS k s1` by
        (simp[Abbr`frm`] >> irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
         simp[] >> metis_tac[]) >>
      qexistsl_tac [`frm::stk'`,`FEMPTY`,`tn0 with t_var := FEMPTY`,`calleeS`,`k`,`s1`,
                    `(h' ++ extra)::hs'`,`[(k,s1)]`] >>
      fs[Abbr`frm`,make_ssa_order_suspended_def,dse_stale_vars_def,dse_stale_observe_def,
         pairTheory.ELIM_UNCURRY,taint_component_equality] >>
      conj_tac >> qexists_tac `[]` >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_raw_return_opcode rinst.inst_opcode` by metis_tac[venomRetPropsTheory.step_inst_IntRet_opcode] >>
  `is_terminator rinst.inst_opcode /\ ~is_param_opcode rinst.inst_opcode` by
    (fs[callLayoutDefsTheory.is_raw_return_opcode_def,is_terminator_def,is_param_opcode_iff]) >>
  qpat_x_assum `(?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))) \/ _` strip_assume_tac
  >- metis_tac[o2DsePairTheory.dse_hist_prior_stop] >>
  `~decode_stop G tn fn s` by metis_tac[o2DsePairTheory.dse_hist_prior_stop] >>
  qabbrev_tac `out = s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >>
  `frame_reachable_while F ^no_stop vs (ordered_ctx C0) stk f.cf_params
     (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
     (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))) f.cf_fn inst' out` by
    (simp[Abbr`out`] >> irule (Q.SPEC `F` frame_reachable_while_ret) >> simp[] >> metis_tac[]) >>
  gvs[hist_thread_def] >>
  `wf_function fn' /\ fn_inst_wf fn' /\ wf_ssa fn'` by fs[EVERY_MEM] >>
  `!G tn f i s. active_inst f i s /\ is_param_opcode i.inst_opcode ==> ~decode_stop G tn f s` by
    metis_tac[make_ssa_order_param_no_stop] >>
  `ps <> [] ==> dse_stale_vars fn' PG h' = {}` by fs[] >>
  drule_all (BETA_RULE (Q.INST [`Q` |-> `^no_stop`] make_ssa_order_cut_align_history)) >> strip_tac >>
  `active_inst fn' rinst u` by metis_tac[frameHistoryDefinitionsTheory.frame_history_active] >>
  `~decode_stop G0 tn0 fn' u` by metis_tac[make_ssa_order_decode_stop] >>
  drule_all make_ssa_order_cut_last >> strip_tac >>
  `rinst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
  `?e. step_inst fuel C0 rinst u = IntRet ret e /\
       s_end with vs_inst_idx := 0 = e with vs_inst_idx := 0` by
    (mp_tac (Q.SPECL [`rinst`,`u`,`s.vs_inst_idx`] instIdxIndepTheory.terminator_step_inst_base_idx_norm0) >>
     qpat_assum `s = u with vs_inst_idx := s.vs_inst_idx` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     fs[venomExecSemanticsTheory.step_inst_non_invoke] >> Cases_on `step_inst_base rinst u` >> simp[instIdxIndepTheory.exec_result_map_def]) >>
  `merge_callee_state f.cf_state s_end = merge_callee_state f.cf_state e` by
    metis_tac[calleeTransportTheory.merge_callee_state_callee_inst_idx] >>
  `LENGTH hs' = LENGTH stk'` by metis_tac[frame_history_stack_length] >>
  Cases_on `stk'` >> Cases_on `hs'` >> gvs[] >>
  rename1 `make_ssa_order_suspended C0 fS f` >>
  fs[make_ssa_order_suspended_def] >>
  rename1 `make_ssa_order_cut fS.cf_fn fS.cf_state f.cf_state pending` >>
  `param_layout_ok fS.cf_fn` by fs[EVERY_MEM] >>
  `pending = []` by metis_tac[make_ssa_order_cut_no_pending_after_barrier] >>
  fs[Abbr`out`] >>
  mp_tac (Q.INST [`fn` |-> `fS.cf_fn`,`s` |-> `fS.cf_state`,`t` |-> `f.cf_state`,
                  `ps` |-> `[]`,`call` |-> `fS.cf_inst`,`e` |-> `e`,
                  `ret` |-> `ret`,`t1` |-> `s'`,`j` |-> `inst'`] make_ssa_order_resume) >>
  impl_tac >- (fs[] >> metis_tac[]) >> strip_tac >>
  rename1 `frame_history vs C0 (fS::stkS) PG _ _ fn' rinst u (callerS::hsS) (h' ++ extra)` >>
  rename1 `active_inst fS.cf_fn k (s1 with vs_inst_idx := SUC fS.cf_state.vs_inst_idx)` >>
  qabbrev_tac `resumeState = s1 with vs_inst_idx := SUC fS.cf_state.vs_inst_idx` >>
  qabbrev_tac `resumeG = DRESTRICT fS.cf_prov (COMPL (set fS.cf_inst.inst_outputs))` >>
  qabbrev_tac `resumeTn = tn' with t_var := DRESTRICT fS.cf_tvar (COMPL (set fS.cf_inst.inst_outputs))` >>
  `frame_history vs C0 stkS fS.cf_params resumeG resumeTn fS.cf_fn k resumeState hsS (callerS ++ [(k,resumeState)])` by
    (mp_tac (Q.SPECL [`vs`,`C0`,`fS`,`stkS`,`PG`,`make_ssa_param_provenance ps PG G'`,
       `make_ssa_param_taint ps tn'`,`fn'`,`rinst`,`u`,`ret`,`e`,`s1`,`k`,`fuel`,`hsS`,`h' ++ extra`,`callerS`] frame_history_ret) >>
     simp[Abbr`resumeG`,Abbr`resumeTn`,Abbr`resumeState`,taint_component_equality]) >>
  `frame_reachable_while F ^no_stop vs C0 stkS fS.cf_params resumeG resumeTn fS.cf_fn k resumeState` by
    (mp_tac (Q.SPECL [`F`,`^no_stop`,`vs`,`C0`,`fS`,`stkS`,`PG`,`make_ssa_param_provenance ps PG G'`,
       `make_ssa_param_taint ps tn'`,`fn'`,`rinst`,`u`,`ret`,`e`,`s1`,`k`,`fuel`] frame_reachable_while_ret) >>
     simp[Abbr`resumeG`,Abbr`resumeTn`,Abbr`resumeState`,taint_component_equality]) >>
  `~is_param_opcode inst'.inst_opcode` by
    (`s'.vs_current_bb = f.cf_state.vs_current_bb` by metis_tac[frameHistoryCfgTheory.return_binding_current_bb] >>
     `ALL_DISTINCT (fn_labels (ordered_fn fS.cf_fn))` by
       metis_tac[make_ssa_order_wf_function,wf_function_def] >>
     `active_inst (ordered_fn fS.cf_fn) fS.cf_inst f.cf_state` by metis_tac[] >>
     `?bb. lookup_block f.cf_state.vs_current_bb (ordered_fn fS.cf_fn).fn_blocks = SOME bb /\
           get_instruction bb f.cf_state.vs_inst_idx = SOME fS.cf_inst /\
           get_instruction bb (SUC f.cf_state.vs_inst_idx) = SOME inst'` by
       (mp_tac (Q.SPECL [`ordered_fn fS.cf_fn`,`fS.cf_inst`,`f.cf_state`] dftGasToListReachBoundaryTheory.active_inst_lookup_distinct) >>
        mp_tac (Q.SPECL [`ordered_fn fS.cf_fn`,`inst'`,`s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx`] dftGasToListReachBoundaryTheory.active_inst_lookup_distinct) >>
        simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `pseudos_prefix bb` by (drule lookup_block_MEM >> simp[MEM_MAP] >> metis_tac[make_ssa_order_block_pseudos_prefix]) >>
     fs[get_instruction_def,AllCaseEqs(),pseudos_prefix_def] >>
     `~is_pseudo fS.cf_inst.inst_opcode` by simp[is_pseudo_def] >>
     metis_tac[is_param_opcode_iff,is_pseudo_def,DECIDE ``n < SUC n``]) >>
  disj2_tac >>
  qexistsl_tac [`stkS`,`resumeG`,`resumeTn`,`fS.cf_fn`,`k`,`resumeState`,`hsS`,`callerS ++ [(k,resumeState)]`] >>
  simp[] >> conj_tac
  >- (qexists_tac `[]` >> simp[taint_component_equality]) >>
  qpat_assum `frame_history vs (ordered_ctx C0) (f::stk) PG _ _ _ rinst s (caller_h::hs) h`
    (assume_tac o GEN_ALL o MATCH_MP dse_stale_vars_resume) >>
  qpat_assum `frame_history vs C0 (fS::stkS) PG _ _ fn' rinst u (callerS::hsS) (h' ++ extra)`
    (once_rewrite_tac o single o MATCH_MP dse_stale_vars_resume) >>
  fs[] >> metis_tac[]
QED

(* Instance line: matching the walk's antecedent against the conclusion gives
   back the choices above. *)
val () =
  let
    val tm = snd (dest_imp (concl make_ssa_order_hist_thread_steps))
  in
    if aconv tm order_steps then
      print ("INSTANCE make_ssa_order_hist_thread_steps\n" ^
             term_to_string (concl make_ssa_order_hist_thread_steps) ^ "\n")
    else raise mk_HOL_ERR "o2MssaOrderHistHeaderScratch"
           "make_ssa_order_hist_thread_steps" "not the bundle's term"
  end;
